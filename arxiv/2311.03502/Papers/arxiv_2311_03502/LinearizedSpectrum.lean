module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael
   Morales, Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502,
   https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Empirical Fixed Points, Cluster Matrices, Zero-Mean Subspace, and Linearized Stability

This module develops the measure-support, spectral-matrix, Euclidean orthogonal-decomposition, and
discrete-time linearized-stability foundations for iterated discrete mean field games:

1. **Empirical measure support and strictly monotone pushforward fixed points**: exact equality
   `(MeasureTheory.uniformProbMeasure x).support = Set.range x` and pointwise identity `y a = a` on
   the support of `MeasureTheory.uniformProbMeasure x` whenever `(uniformProbMeasure x).map y =
   uniformProbMeasure x` for a strictly monotone map `y : ℝ → ℝ`.
2. **Cluster matrix $C_n$, positive semidefiniteness, and kernel**: the $n \times n$ cluster
   Laplacian matrix `Papers.arxiv_2311_03502.clusterMatrix n` with diagonal entries $n - 1$ and
   off-diagonal entries $-1$, its pairwise-difference and recursive quadratic form identities,
   positive semidefiniteness for all $n \in \mathbb{N}$, strict positivity off the constant
   diagonal, one-dimensional kernel $\mathrm{span}\{(1, \dots, 1)\}$, and eigenvalue $n$ on
   zero-sum vectors.
3. **Zero-mean subspace $W = [\mathrm{span}\{(1, \dots, 1)\}]^\perp$**: the Euclidean all-ones
   vector `Papers.arxiv_2311_03502.onesVec n`, its orthogonal complement
   `Papers.arxiv_2311_03502.zeroMeanSubspace n`, coordinate-sum characterization, unique
   orthogonal decomposition `x = zeroMeanPart x + meanCoord x • onesVec n`,
   `Submodule.starProjection` identification, Pythagorean norm identity, and dimension `n - 1` for
   `1 ≤ n`.
4. **Linearized discrete-time asymptotic stability and local contraction**: coordinate `ContDiff ℝ
   2` and open-domain `ContDiffOn ℝ 2` Schur-spectrum criteria for
   `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, together with normed-space `HasFDerivAt`
   contraction theorems yielding exponential iterate decay, strict one-step contraction
   `‖F y - ystar‖ < ‖y - ystar‖` for `y ≠ ystar` near `ystar`, and local asymptotic stability.

## Main declarations

All declarations live in `namespace Papers.arxiv_2311_03502`:

- `support_uniformProbMeasure`, `eq_self_of_map_uniformProbMeasure_eq_of_strictMono_fintype`,
  `apply_eq_of_map_uniformProbMeasure_eq_of_strictMono_fintype`,
  `eq_self_of_map_uniformProbMeasure_eq_of_strictMono`,
  `apply_eq_of_map_uniformProbMeasure_eq_of_strictMono`.
- `clusterMatrix`, `clusterMatrix_def`, `clusterMatrix_apply`, `clusterMatrix_apply_diag`,
  `clusterMatrix_apply_of_ne`, `isSymm_clusterMatrix`, `transpose_clusterMatrix`,
  `isHermitian_clusterMatrix`, `clusterMatrix_mulVec_apply`,
  `clusterMatrix_mulVec_apply_eq_sum_sub`, `dotProduct_clusterMatrix_mulVec`,
  `dotProduct_clusterMatrix_succ_mulVec`, `posSemidef_clusterMatrix`,
  `dotProduct_clusterMatrix_mulVec_nonneg`, `dotProduct_clusterMatrix_mulVec_eq_zero_iff`,
  `dotProduct_clusterMatrix_mulVec_pos_iff`, `exists_pos_dotProduct_clusterMatrix_of_two_le`,
  `clusterMatrix_mulVec_ones`, `clusterMatrix_mulVec_eq_zero_iff`, `ker_clusterMatrix_eq_span_ones`,
  `finrank_ker_clusterMatrix`, `clusterMatrix_mulVec_of_sum_eq_zero`,
  `dotProduct_clusterMatrix_mulVec_of_sum_eq_zero`, `sum_clusterMatrix_mulVec`,
  `clusterMatrix_mul_self`.
- `onesVec`, `onesVec_def`, `onesVec_apply`, `norm_onesVec_sq`, `norm_onesVec`, `onesVec_ne_zero`,
  `inner_onesVec_left`, `inner_onesVec_right`, `zeroMeanSubspace`, `zeroMeanSubspace_def`,
  `mem_zeroMeanSubspace_iff`, `zero_mem_zeroMeanSubspace`, `span_onesVec_inf_zeroMeanSubspace`,
  `meanCoord`, `meanCoord_def`, `meanCoord_zero`, `meanCoord_add`, `meanCoord_sub`,
  `meanCoord_smul`, `meanCoord_onesVec`, `meanCoord_smul_onesVec`,
  `meanCoord_eq_zero_of_mem_zeroMeanSubspace`, `meanCoord_add_smul_onesVec`, `zeroMeanPart`,
  `zeroMeanPart_def`, `zeroMeanPart_apply`, `zeroMeanPart_zero`, `zeroMeanPart_add`,
  `zeroMeanPart_sub`, `zeroMeanPart_smul`, `zeroMeanPart_onesVec`, `zeroMeanPart_smul_onesVec`,
  `zeroMeanPart_eq_self_of_mem_zeroMeanSubspace`, `zeroMeanPart_add_smul_onesVec`,
  `zeroMeanPart_idem`, `zeroMeanPart_mem_zeroMeanSubspace`, `eq_zeroMeanPart_add_smul_onesVec`,
  `eq_zeroMeanPart_and_eq_meanCoord_of_mem_zeroMeanSubspace`, `starProjection_zeroMeanSubspace`,
  `norm_add_smul_onesVec_sq_of_mem_zeroMeanSubspace`, `norm_sq_eq_norm_zeroMeanPart_sq_add`,
  `finrank_zeroMeanSubspace`, `nontrivial_zeroMeanSubspace_iff`.
- `isDiscreteLocallyAsymptoticallyStable_of_contDiff_two_of_spectrum_lt_one`,
  `isDiscreteLocallyAsymptoticallyStable_of_contDiffOn_two_of_spectrum_lt_one`,
  `isDiscreteLocallyAsymptoticallyStableIn_of_contDiffOn_two_of_spectrum_lt_one`,
  `exists_norm_sub_le_of_hasFDerivAt_of_norm_lt_one`,
  `exists_norm_sub_lt_of_hasFDerivAt_of_norm_lt_one`,
  `exists_norm_iterate_sub_le_of_hasFDerivAt_of_norm_lt_one`,
  `isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_norm_lt_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.03502v1`), Section 3:
- `\label{prop:fixpt}` (Proposition 3.2, lines 497–511): `support_uniformProbMeasure`,
  `eq_self_of_map_uniformProbMeasure_eq_of_strictMono`,
  `apply_eq_of_map_uniformProbMeasure_eq_of_strictMono`,
  `eq_self_of_map_uniformProbMeasure_eq_of_strictMono_fintype`,
  `apply_eq_of_map_uniformProbMeasure_eq_of_strictMono_fintype`.
- `\label{lem:Bpos}` and `\label{eq:decomp}` (Lemma 3.5, lines 668–737): `clusterMatrix`,
  `dotProduct_clusterMatrix_mulVec`, `dotProduct_clusterMatrix_succ_mulVec`,
  `posSemidef_clusterMatrix`, `dotProduct_clusterMatrix_mulVec_pos_iff`,
  `exists_pos_dotProduct_clusterMatrix_of_two_le`.
- `\label{cor:eig0}` (Corollary 3.6, lines 739–788): `clusterMatrix_mulVec_ones`,
  `clusterMatrix_mulVec_eq_zero_iff`, `ker_clusterMatrix_eq_span_ones`,
  `finrank_ker_clusterMatrix`, `clusterMatrix_mulVec_of_sum_eq_zero`.
- Zero-mean orthogonal complement $W = [\mathrm{span}\{(1, \dots, 1)\}]^\perp$ (lines 822–830):
  `onesVec`, `zeroMeanSubspace`, `mem_zeroMeanSubspace_iff`, `meanCoord`, `zeroMeanPart`,
  `zeroMeanPart_mem_zeroMeanSubspace`, `eq_zeroMeanPart_add_smul_onesVec`,
  `eq_zeroMeanPart_and_eq_meanCoord_of_mem_zeroMeanSubspace`,
  `starProjection_zeroMeanSubspace`, `norm_add_smul_onesVec_sq_of_mem_zeroMeanSubspace`,
  `finrank_zeroMeanSubspace`, `nontrivial_zeroMeanSubspace_iff`.
- `\label{thm:stability}` (Theorem 3.9, citing Stuart and Humphries 1998, Theorem 1.3.7,
  lines 831–840) and `\label{eq:fixpt estimate}` (lines 878–898):
  `isDiscreteLocallyAsymptoticallyStable_of_contDiff_two_of_spectrum_lt_one`,
  `isDiscreteLocallyAsymptoticallyStable_of_contDiffOn_two_of_spectrum_lt_one`,
  `isDiscreteLocallyAsymptoticallyStableIn_of_contDiffOn_two_of_spectrum_lt_one`,
  `exists_norm_sub_le_of_hasFDerivAt_of_norm_lt_one`,
  `exists_norm_sub_lt_of_hasFDerivAt_of_norm_lt_one`,
  `exists_norm_iterate_sub_le_of_hasFDerivAt_of_norm_lt_one`,
  `isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_norm_lt_one`.

## Formalization Notes

Formalization and terminology notes relative to `main.tex`:
- In `\label{prop:fixpt}`, the proof prose writes $x_1 < x_2 < \dots < x_n$ while clustered
  empirical measures allow repeated coordinates $x_i = x_j$; `support_uniformProbMeasure` and
  `eq_self_of_map_uniformProbMeasure_eq_of_strictMono` hold without assuming injectivity of `x`
  and for all `n : ℕ` (as well as arbitrary finite index types `[Fintype ι]`).
- In `\label{lem:Bpos}`, "positive matrix" means positive semidefinite ($\mathbf{v}^\top C_n
  \mathbf{v} \ge 0$ for all $\mathbf{v} \in \mathbb{R}^n$, with nontrivial kernel spanned by
  $(1, \dots, 1)$ in `\label{cor:eig0}`). Positive semidefiniteness (`posSemidef_clusterMatrix`)
  and $\ker C_n = \mathrm{span}\{(1, \dots, 1)\}$ (`ker_clusterMatrix_eq_span_ones`) hold for all
  `n : ℕ`, $\dim_{\mathbb{R}} \ker C_n = 1$ holds for `1 ≤ n`, and `2 ≤ n` is the threshold for
  existence of vectors with strictly positive quadratic form
  (`exists_pos_dotProduct_clusterMatrix_of_two_le`).
- In `\label{thm:stability}`, "asymptotically stable" refers to local asymptotic stability
  (`Dynamics.IsDiscreteLocallyAsymptoticallyStable`), and for the local-domain statement
  $F : D \to \mathbb{R}^n$ on $D \subseteq \mathbb{R}^n$ one requires `IsOpen D` (so $D$ is a
  neighborhood of $\mathbf{y}^*$) and `ystar ∈ D`. Both global `ContDiff ℝ 2 F` and open-domain
  `ContDiffOn ℝ 2 F D` versions are formalized alongside the normed-space `HasFDerivAt` operator
  contraction theorems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix ENNReal

namespace Papers.arxiv_2311_03502

/-! ### 1. Empirical measure support and strictly monotone pushforward fixed points -/

section EmpiricalSupport

/-- The topological support of the uniform empirical measure `MeasureTheory.uniformProbMeasure x`
on `ℝ` over any finite index type `ι` is `Set.range x`. -/
@[simp, grind =]
theorem support_uniformProbMeasure {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (MeasureTheory.uniformProbMeasure x).support = Set.range x := by
  ext a
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun ha ↦ ?_, fun ⟨i₀, hi₀⟩ U hU ↦ ?_⟩
  · by_contra hmem
    have hopen : IsOpen (Set.range x)ᶜ := (Set.finite_range x).isClosed.isOpen_compl
    have hpos := ha (Set.range x)ᶜ (hopen.mem_nhds hmem)
    have hzero : MeasureTheory.uniformProbMeasure x (Set.range x)ᶜ = 0 := by
      rw [MeasureTheory.uniformProbMeasure_def,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      exact Finset.sum_eq_zero fun i _ ↦ by simp
    exact hpos.ne' hzero
  · subst hi₀
    have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hw_pos : 0 < ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_pos]
      positivity
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    have hle := Finset.single_le_sum
      (f := fun i : ι ↦
        ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) * Set.indicator U (1 : ℝ → ℝ≥0∞) (x i))
      (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
    rw [Set.indicator_of_mem (mem_of_mem_nhds hU), Pi.one_apply, mul_one] at hle
    exact hw_pos.trans_le hle

private lemma eq_self_of_finset_image_subset_of_strictMono {y : ℝ → ℝ} (hy : StrictMono y) :
    ∀ (k : ℕ) (S : Finset ℝ), S.card = k → Finset.image y S ⊆ S → ∀ a ∈ S, y a = a
  | 0, S, hk, _ => by
    rw [Finset.card_eq_zero.mp hk]
    intro a ha
    exact absurd ha (Finset.notMem_empty a)
  | k + 1, S, hk, hsub => by
    classical
    have hne : S.Nonempty := Finset.card_pos.mp (hk ▸ Nat.succ_pos k)
    have hcard_eq : (Finset.image y S).card = S.card :=
      Finset.card_image_of_injective S hy.injective
    have himg_eq : Finset.image y S = S :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    let m : ℝ := S.max' hne
    have hm_mem : m ∈ S := S.max'_mem hne
    have hym_le : y m ≤ m := S.le_max' (y m) (hsub (Finset.mem_image_of_mem y hm_mem))
    obtain ⟨b, hb_mem, hyb⟩ := Finset.mem_image.mp (himg_eq ▸ hm_mem)
    have hybm : y b ≤ y m := hy.monotone (S.le_max' b hb_mem)
    have hm_le : m ≤ y m := by rwa [hyb] at hybm
    have hym_eq : y m = m := le_antisymm hym_le hm_le
    let S' : Finset ℝ := S.erase m
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hk]
      rfl
    have hS'_sub : Finset.image y S' ⊆ S' := by
      intro z hz
      obtain ⟨a, ha_mem', rfl⟩ := Finset.mem_image.mp hz
      have ha_ne : a ≠ m := (Finset.mem_erase.mp ha_mem').1
      have ha_mem : a ∈ S := (Finset.mem_erase.mp ha_mem').2
      refine Finset.mem_erase.mpr ⟨fun h_eq ↦ ha_ne (hy.injective (h_eq.trans hym_eq.symm)), ?_⟩
      exact hsub (Finset.mem_image_of_mem y ha_mem)
    have ih := eq_self_of_finset_image_subset_of_strictMono hy k S' hS'_card hS'_sub
    intro a ha
    by_cases ham : a = m
    · exact ham ▸ hym_eq
    · exact ih a (Finset.mem_erase.mpr ⟨ham, ha⟩)

/-- If a strictly monotone map `y : ℝ → ℝ` preserves the empirical measure
`MeasureTheory.uniformProbMeasure x` over a finite index type `ι` under pushforward, then `y` fixes
every point in `(MeasureTheory.uniformProbMeasure x).support`. -/
theorem eq_self_of_map_uniformProbMeasure_eq_of_strictMono_fintype {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {y : ℝ → ℝ}
    (hy_map : (MeasureTheory.uniformProbMeasure x).map y = MeasureTheory.uniformProbMeasure x)
    (hy_mono : StrictMono y) :
    ∀ a ∈ (MeasureTheory.uniformProbMeasure x).support, y a = a := by
  classical
  have hsupp : Set.range (y ∘ x) = Set.range x := by
    have h := congrArg Measure.support hy_map
    rwa [MeasureTheory.map_uniformProbMeasure x hy_mono.monotone.measurable,
      support_uniformProbMeasure, support_uniformProbMeasure] at h
  let S : Finset ℝ := Finset.univ.image x
  have hsub : Finset.image y S ⊆ S := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hmem : (y ∘ x) i ∈ Set.range x := hsupp ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hfix := eq_self_of_finset_image_subset_of_strictMono hy_mono S.card S rfl hsub
  rw [support_uniformProbMeasure]
  rintro a ⟨i, rfl⟩
  exact hfix (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))

/-- Indexwise form of `eq_self_of_map_uniformProbMeasure_eq_of_strictMono_fintype`: if a strictly
monotone map `y : ℝ → ℝ` preserves `MeasureTheory.uniformProbMeasure x` over `[Fintype ι]`, then
`y (x i) = x i` for every `i : ι`. -/
theorem apply_eq_of_map_uniformProbMeasure_eq_of_strictMono_fintype {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {y : ℝ → ℝ}
    (hy_map : (MeasureTheory.uniformProbMeasure x).map y = MeasureTheory.uniformProbMeasure x)
    (hy_mono : StrictMono y) (i : ι) :
    y (x i) = x i :=
  eq_self_of_map_uniformProbMeasure_eq_of_strictMono_fintype hy_map hy_mono (x i)
    (by rw [support_uniformProbMeasure]; exact Set.mem_range_self i)

/-- If a strictly monotone map `y : ℝ → ℝ` preserves the $n$-agent empirical measure
`MeasureTheory.uniformProbMeasure x` (`x : Fin n → ℝ`) under pushforward, then `y a = a` for all
`a ∈ (MeasureTheory.uniformProbMeasure x).support`. -/
theorem eq_self_of_map_uniformProbMeasure_eq_of_strictMono {n : ℕ} {x : Fin n → ℝ} {y : ℝ → ℝ}
    (hy_map : (MeasureTheory.uniformProbMeasure x).map y = MeasureTheory.uniformProbMeasure x)
    (hy_mono : StrictMono y) :
    ∀ a ∈ (MeasureTheory.uniformProbMeasure x).support, y a = a :=
  eq_self_of_map_uniformProbMeasure_eq_of_strictMono_fintype hy_map hy_mono

/-- Indexwise form of `eq_self_of_map_uniformProbMeasure_eq_of_strictMono`: if a strictly monotone
map `y : ℝ → ℝ` preserves `MeasureTheory.uniformProbMeasure x` (`x : Fin n → ℝ`), then
`y (x i) = x i` for all `i : Fin n`. -/
theorem apply_eq_of_map_uniformProbMeasure_eq_of_strictMono {n : ℕ} {x : Fin n → ℝ} {y : ℝ → ℝ}
    (hy_map : (MeasureTheory.uniformProbMeasure x).map y = MeasureTheory.uniformProbMeasure x)
    (hy_mono : StrictMono y) (i : Fin n) :
    y (x i) = x i :=
  apply_eq_of_map_uniformProbMeasure_eq_of_strictMono_fintype hy_map hy_mono i

end EmpiricalSupport

/-! ### 2. Cluster matrix $C_n$, positive semidefiniteness, and kernel -/

section ClusterMatrix

/-- The $n \times n$ **cluster matrix** $C_n$ with diagonal entries $(n : ℝ) - 1$ and off-diagonal
entries $-1$, i.e., the Laplacian matrix $n I_n - \mathbf{1}\mathbf{1}^\top$ of the complete graph
on `Fin n`. -/
def clusterMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then (n : ℝ) - 1 else -1

/-- Definitional unfolding of `Papers.arxiv_2311_03502.clusterMatrix`. -/
theorem clusterMatrix_def (n : ℕ) :
    clusterMatrix n = Matrix.of fun i j ↦ if i = j then (n : ℝ) - 1 else -1 :=
  rfl

/-- Entrywise formula for `Papers.arxiv_2311_03502.clusterMatrix`. -/
theorem clusterMatrix_apply (n : ℕ) (i j : Fin n) :
    clusterMatrix n i j = if i = j then (n : ℝ) - 1 else -1 :=
  rfl

@[simp, grind =]
theorem clusterMatrix_apply_diag (n : ℕ) (i : Fin n) :
    clusterMatrix n i i = (n : ℝ) - 1 := by
  simp [clusterMatrix_apply]

@[simp, grind =]
theorem clusterMatrix_apply_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    clusterMatrix n i j = -1 := by
  simp [clusterMatrix_apply, h]

/-- `Papers.arxiv_2311_03502.clusterMatrix n` is symmetric for every `n : ℕ`. -/
theorem isSymm_clusterMatrix (n : ℕ) : (clusterMatrix n).IsSymm := by
  ext i j
  simp [clusterMatrix_apply, eq_comm]

@[simp]
theorem transpose_clusterMatrix (n : ℕ) : (clusterMatrix n)ᵀ = clusterMatrix n :=
  (isSymm_clusterMatrix n).eq

/-- `Papers.arxiv_2311_03502.clusterMatrix n` is Hermitian over `ℝ` for every `n : ℕ`. -/
theorem isHermitian_clusterMatrix (n : ℕ) : (clusterMatrix n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_clusterMatrix n)

/-- Coordinate formula for `clusterMatrix n *ᵥ v` in terms of `v i` and the coordinate sum. -/
theorem clusterMatrix_mulVec_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (clusterMatrix n *ᵥ v) i = (n : ℝ) * v i - ∑ j : Fin n, v j := by
  have hentry : ∀ j : Fin n,
      clusterMatrix n i j * v j = (if i = j then (n : ℝ) * v j else 0) - v j := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  simp only [Matrix.mulVec, dotProduct, hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Pairwise-difference coordinate formula `(clusterMatrix n *ᵥ v) i = ∑ j, (v i - v j)`. -/
theorem clusterMatrix_mulVec_apply_eq_sum_sub (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (clusterMatrix n *ᵥ v) i = ∑ j : Fin n, (v i - v j) := by
  rw [clusterMatrix_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Exact pairwise-squared-difference identity for the quadratic form of `clusterMatrix n`. -/
theorem dotProduct_clusterMatrix_mulVec (n : ℕ) (v : Fin n → ℝ) :
    v ⬝ᵥ (clusterMatrix n *ᵥ v) = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2 := by
  have h1 : v ⬝ᵥ (clusterMatrix n *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, v i * (v i - v j) := by
    simp only [dotProduct, clusterMatrix_mulVec_apply_eq_sum_sub, Finset.mul_sum]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, v i * (v i - v j)) =
      ∑ i : Fin n, ∑ j : Fin n, (-v j * (v i - v j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, v i * (v i - v j)) +
          ∑ i : Fin n, ∑ j : Fin n, (-v j * (v i - v j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, hsum, ← h2]
  ring

/-- Recursive block decomposition of the quadratic form of `clusterMatrix (n + 1)` into the leading
`Fin n` quadratic form plus the squared differences with `v (Fin.last n)`. -/
theorem dotProduct_clusterMatrix_succ_mulVec (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (clusterMatrix (n + 1) *ᵥ v) =
      (v ∘ Fin.castSucc) ⬝ᵥ (clusterMatrix n *ᵥ (v ∘ Fin.castSucc)) +
        ∑ k : Fin n, (v k.castSucc - v (Fin.last n)) ^ 2 := by
  rw [dotProduct_clusterMatrix_mulVec, dotProduct_clusterMatrix_mulVec, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Function.comp_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Finset.sum_add_distrib]
  have hsymm :
      (∑ j : Fin n, (v (Fin.last n) - v j.castSucc) ^ 2) =
        ∑ k : Fin n, (v k.castSucc - v (Fin.last n)) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsymm]
  ring

/-- The quadratic form `v ⬝ᵥ (clusterMatrix n *ᵥ v)` is nonnegative for all `n : ℕ` and
`v : Fin n → ℝ`. -/
theorem dotProduct_clusterMatrix_mulVec_nonneg (n : ℕ) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (clusterMatrix n *ᵥ v) := by
  rw [dotProduct_clusterMatrix_mulVec]
  positivity

/-- The cluster matrix `clusterMatrix n` is positive semidefinite for every `n : ℕ`. -/
theorem posSemidef_clusterMatrix (n : ℕ) : (clusterMatrix n).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_clusterMatrix n) fun v ↦ by
    simpa using dotProduct_clusterMatrix_mulVec_nonneg n v

/-- The quadratic form `v ⬝ᵥ (clusterMatrix n *ᵥ v)` vanishes if and only if all coordinates of `v`
are equal. -/
theorem dotProduct_clusterMatrix_mulVec_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} :
    v ⬝ᵥ (clusterMatrix n *ᵥ v) = 0 ↔ ∀ i j : Fin n, v i = v j := by
  rw [dotProduct_clusterMatrix_mulVec]
  refine ⟨fun h0 i j ↦ ?_, fun heq ↦ ?_⟩
  · have hsum_zero : ∑ a : Fin n, ∑ b : Fin n, (v a - v b) ^ 2 = 0 := by linarith
    have hrow_zero : ∑ b : Fin n, (v i - v b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg (v a - v b)).mp hsum_zero i (Finset.mem_univ i)
    have hterm_zero : (v i - v j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (v i - v b)).mp
        hrow_zero j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm_zero)
  · have hsub : ∀ i j : Fin n, v i - v j = 0 := fun i j ↦ sub_eq_zero.mpr (heq i j)
    simp [hsub]

/-- Strict positivity of `v ⬝ᵥ (clusterMatrix n *ᵥ v)` holds if and only if `v` is non-constant
(`∃ i j, v i ≠ v j`). -/
theorem dotProduct_clusterMatrix_mulVec_pos_iff {n : ℕ} {v : Fin n → ℝ} :
    0 < v ⬝ᵥ (clusterMatrix n *ᵥ v) ↔ ∃ i j : Fin n, v i ≠ v j := by
  have hnn := dotProduct_clusterMatrix_mulVec_nonneg n v
  have hpos_iff : 0 < v ⬝ᵥ (clusterMatrix n *ᵥ v) ↔ v ⬝ᵥ (clusterMatrix n *ᵥ v) ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne hnn hne.symm⟩
  rw [hpos_iff, Ne, dotProduct_clusterMatrix_mulVec_eq_zero_iff]
  push Not
  rfl

/-- Whenever `2 ≤ n`, there exists `v : Fin n → ℝ` with `0 < v ⬝ᵥ (clusterMatrix n *ᵥ v)`. -/
theorem exists_pos_dotProduct_clusterMatrix_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Fin n → ℝ, 0 < v ⬝ᵥ (clusterMatrix n *ᵥ v) := by
  refine ⟨fun i : Fin n ↦ (i : ℝ), dotProduct_clusterMatrix_mulVec_pos_iff.mpr ?_⟩
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  norm_num

@[simp]
theorem clusterMatrix_mulVec_ones (n : ℕ) :
    clusterMatrix n *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
  ext i
  simp [clusterMatrix_mulVec_apply_eq_sum_sub]

/-- `clusterMatrix n *ᵥ v = 0` if and only if all coordinates of `v` are equal. -/
theorem clusterMatrix_mulVec_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} :
    clusterMatrix n *ᵥ v = 0 ↔ ∀ i j : Fin n, v i = v j := by
  refine ⟨fun h0 ↦ dotProduct_clusterMatrix_mulVec_eq_zero_iff.mp (by rw [h0, dotProduct_zero]),
    fun heq ↦ ?_⟩
  ext i
  have hsub : ∀ j : Fin n, v i - v j = 0 := fun j ↦ sub_eq_zero.mpr (heq i j)
  simp [clusterMatrix_mulVec_apply_eq_sum_sub, hsub]

/-- The kernel (0-eigenspace) of `clusterMatrix n` is spanned by the all-ones vector
`fun _ : Fin n ↦ (1 : ℝ)`. -/
theorem ker_clusterMatrix_eq_span_ones (n : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (clusterMatrix n)) =
      Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, clusterMatrix_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ i j ↦ ?_⟩
  · cases n with
    | zero =>
      refine ⟨0, ?_⟩
      ext i
      exact Fin.elim0 i
    | succ m =>
      refine ⟨v 0, ?_⟩
      ext i
      simp [heq i 0]
  · subst hc
    simp

/-- For `1 ≤ n`, the kernel (0-eigenspace) of `clusterMatrix n` has dimension `1`. -/
theorem finrank_ker_clusterMatrix {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (clusterMatrix n))) = 1 := by
  rw [ker_clusterMatrix_eq_span_ones]
  refine finrank_span_singleton ?_
  intro h0
  have h1 : (1 : ℝ) = 0 := congr_fun h0 ⟨0, hn⟩
  norm_num at h1

/-- Every zero-sum vector `v : Fin n → ℝ` (`∑ j, v j = 0`) satisfies
`clusterMatrix n *ᵥ v = (n : ℝ) • v`. -/
theorem clusterMatrix_mulVec_of_sum_eq_zero {n : ℕ} {v : Fin n → ℝ}
    (hv : ∑ j : Fin n, v j = 0) :
    clusterMatrix n *ᵥ v = (n : ℝ) • v := by
  ext i
  simp [clusterMatrix_mulVec_apply, hv]

/-- On zero-sum vectors `v : Fin n → ℝ` (`∑ j, v j = 0`), the quadratic form of `clusterMatrix n`
equals `(n : ℝ) * (v ⬝ᵥ v)`. -/
theorem dotProduct_clusterMatrix_mulVec_of_sum_eq_zero {n : ℕ} {v : Fin n → ℝ}
    (hv : ∑ j : Fin n, v j = 0) :
    v ⬝ᵥ (clusterMatrix n *ᵥ v) = (n : ℝ) * (v ⬝ᵥ v) := by
  rw [clusterMatrix_mulVec_of_sum_eq_zero hv, dotProduct_smul, smul_eq_mul]

/-- Every vector in the image of `clusterMatrix n` has coordinate sum `0`. -/
@[simp]
theorem sum_clusterMatrix_mulVec (n : ℕ) (v : Fin n → ℝ) :
    ∑ i : Fin n, (clusterMatrix n *ᵥ v) i = 0 := by
  simp only [clusterMatrix_mulVec_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]

/-- Polynomial identity `(clusterMatrix n) ^ 2 = n • clusterMatrix n` in matrix multiplication
form. -/
@[simp]
theorem clusterMatrix_mul_self (n : ℕ) :
    clusterMatrix n * clusterMatrix n = (n : ℝ) • clusterMatrix n := by
  ext i j
  have hcol : ∑ k : Fin n, clusterMatrix n k j = 0 := by
    have hv := sum_clusterMatrix_mulVec n (Pi.single j 1)
    simpa using hv
  calc (clusterMatrix n * clusterMatrix n) i j
      = (clusterMatrix n *ᵥ fun k ↦ clusterMatrix n k j) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = ((n : ℝ) • fun k ↦ clusterMatrix n k j) i := by
          rw [clusterMatrix_mulVec_of_sum_eq_zero hcol]
    _ = ((n : ℝ) • clusterMatrix n) i j := rfl

end ClusterMatrix

/-! ### 3. Zero-mean subspace $W = [\mathrm{span}\{(1, \dots, 1)\}]^\perp$ -/

section ZeroMeanSubspace

/-- The all-ones vector $(1, \dots, 1)$ in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2311_03502.onesVec`. -/
theorem onesVec_def (n : ℕ) :
    onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 :=
  rfl

/-- Squared Euclidean norm `‖onesVec n‖ ^ 2 = n`. -/
theorem norm_onesVec_sq (n : ℕ) : ‖onesVec n‖ ^ 2 = n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- Euclidean norm `‖onesVec n‖ = √n`. -/
theorem norm_onesVec (n : ℕ) : ‖onesVec n‖ = √n := by
  rw [← Real.sqrt_sq (norm_nonneg (onesVec n)), norm_onesVec_sq]

/-- For `1 ≤ n`, `onesVec n` is nonzero. -/
theorem onesVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : onesVec n ≠ 0 := by
  intro h0
  have h1 : onesVec n ⟨0, hn⟩ = 0 := by simp [h0]
  simp at h1

/-- Inner product `inner ℝ (onesVec n) x` equals the coordinate sum `∑ i : Fin n, x i`. -/
theorem inner_onesVec_left (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (onesVec n) x = ∑ i : Fin n, x i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Inner product `inner ℝ x (onesVec n)` equals the coordinate sum `∑ i : Fin n, x i`. -/
theorem inner_onesVec_right (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (onesVec n) = ∑ i : Fin n, x i := by
  rw [real_inner_comm, inner_onesVec_left]

/-- The **zero-mean subspace** $W = [\mathrm{span}\{(1, \dots, 1)\}]^\perp$ of
`EuclideanSpace ℝ (Fin n)`. -/
def zeroMeanSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ {onesVec n})ᗮ

/-- Definitional unfolding of `Papers.arxiv_2311_03502.zeroMeanSubspace`. -/
theorem zeroMeanSubspace_def (n : ℕ) :
    zeroMeanSubspace n = (Submodule.span ℝ {onesVec n})ᗮ :=
  rfl

@[simp, grind =]
theorem mem_zeroMeanSubspace_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ zeroMeanSubspace n ↔ ∑ i : Fin n, w i = 0 := by
  rw [zeroMeanSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_onesVec_right]

/-- `0` belongs to `zeroMeanSubspace n`. -/
theorem zero_mem_zeroMeanSubspace (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ zeroMeanSubspace n :=
  (zeroMeanSubspace n).zero_mem

/-- The span of `onesVec n` and `zeroMeanSubspace n` have trivial intersection. -/
@[simp]
theorem span_onesVec_inf_zeroMeanSubspace (n : ℕ) :
    Submodule.span ℝ {onesVec n} ⊓ zeroMeanSubspace n = ⊥ :=
  Submodule.inf_orthogonal_eq_bot (Submodule.span ℝ {onesVec n})

/-- Arithmetic mean `(∑ i : Fin n, x i) / n` of the coordinates of `x : EuclideanSpace ℝ (Fin n)`.
For `n = 0`, division by `0` takes the default value `0`. -/
def meanCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, x i) / n

/-- Definitional unfolding of `Papers.arxiv_2311_03502.meanCoord`. -/
theorem meanCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    meanCoord x = (∑ i : Fin n, x i) / n :=
  rfl

@[simp]
theorem meanCoord_zero (n : ℕ) : meanCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [meanCoord_def]

/-- `meanCoord` is additive. -/
theorem meanCoord_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    meanCoord (x + y) = meanCoord x + meanCoord y := by
  simp only [meanCoord_def, PiLp.add_apply, Finset.sum_add_distrib, add_div]

/-- `meanCoord` preserves subtraction. -/
theorem meanCoord_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    meanCoord (x - y) = meanCoord x - meanCoord y := by
  simp only [meanCoord_def, PiLp.sub_apply, Finset.sum_sub_distrib, sub_div]

/-- `meanCoord` is homogeneous with respect to scalar multiplication. -/
theorem meanCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meanCoord (c • x) = c * meanCoord x := by
  simp only [meanCoord_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- For `0 < n`, `meanCoord (onesVec n) = 1`. -/
theorem meanCoord_onesVec {n : ℕ} (hn : 0 < n) : meanCoord (onesVec n) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [meanCoord_def, hn_ne]

/-- For `0 < n`, `meanCoord (α • onesVec n) = α`. -/
theorem meanCoord_smul_onesVec {n : ℕ} (hn : 0 < n) (α : ℝ) :
    meanCoord (α • onesVec n) = α := by
  rw [meanCoord_smul, meanCoord_onesVec hn, mul_one]

/-- Every vector in `zeroMeanSubspace n` has `meanCoord` equal to `0`. -/
theorem meanCoord_eq_zero_of_mem_zeroMeanSubspace {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ zeroMeanSubspace n) :
    meanCoord w = 0 := by
  rw [meanCoord_def, mem_zeroMeanSubspace_iff.mp hw, zero_div]

/-- For `0 < n`, translating by `α • onesVec n` shifts `meanCoord` by `α`. -/
theorem meanCoord_add_smul_onesVec {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    meanCoord (x + α • onesVec n) = meanCoord x + α := by
  rw [meanCoord_add, meanCoord_smul_onesVec hn]

/-- Centered zero-mean component `x - meanCoord x • onesVec n` of `x : EuclideanSpace ℝ (Fin n)`. -/
def zeroMeanPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - meanCoord x • onesVec n

/-- Definitional unfolding of `Papers.arxiv_2311_03502.zeroMeanPart`. -/
theorem zeroMeanPart_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zeroMeanPart x = x - meanCoord x • onesVec n :=
  rfl

@[simp, grind =]
theorem zeroMeanPart_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    zeroMeanPart x i = x i - meanCoord x := by
  simp [zeroMeanPart_def]

@[simp]
theorem zeroMeanPart_zero (n : ℕ) : zeroMeanPart (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [zeroMeanPart_def]

/-- `zeroMeanPart` is additive. -/
theorem zeroMeanPart_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    zeroMeanPart (x + y) = zeroMeanPart x + zeroMeanPart y := by
  ext i
  simp only [zeroMeanPart_apply, PiLp.add_apply, meanCoord_add]
  ring

/-- `zeroMeanPart` preserves subtraction. -/
theorem zeroMeanPart_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    zeroMeanPart (x - y) = zeroMeanPart x - zeroMeanPart y := by
  ext i
  simp only [zeroMeanPart_apply, PiLp.sub_apply, meanCoord_sub]
  ring

/-- `zeroMeanPart` commutes with scalar multiplication. -/
theorem zeroMeanPart_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    zeroMeanPart (c • x) = c • zeroMeanPart x := by
  ext i
  simp only [zeroMeanPart_apply, PiLp.smul_apply, smul_eq_mul, meanCoord_smul]
  ring

@[simp]
theorem zeroMeanPart_onesVec (n : ℕ) : zeroMeanPart (onesVec n) = 0 := by
  ext i
  have hn : 0 < n := Fin.pos i
  simp [meanCoord_onesVec hn]

@[simp]
theorem zeroMeanPart_smul_onesVec (n : ℕ) (α : ℝ) : zeroMeanPart (α • onesVec n) = 0 := by
  rw [zeroMeanPart_smul, zeroMeanPart_onesVec, smul_zero]

/-- `zeroMeanPart` fixes every vector in `zeroMeanSubspace n`. -/
theorem zeroMeanPart_eq_self_of_mem_zeroMeanSubspace {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ zeroMeanSubspace n) :
    zeroMeanPart w = w := by
  rw [zeroMeanPart_def, meanCoord_eq_zero_of_mem_zeroMeanSubspace hw, zero_smul, sub_zero]

@[simp]
theorem zeroMeanPart_add_smul_onesVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    zeroMeanPart (x + α • onesVec n) = zeroMeanPart x := by
  rw [zeroMeanPart_add, zeroMeanPart_smul_onesVec, add_zero]

/-- For `0 < n` (guarding division by `n` in `meanCoord`), `zeroMeanPart x` belongs to
`zeroMeanSubspace n`. -/
theorem zeroMeanPart_mem_zeroMeanSubspace {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    zeroMeanPart x ∈ zeroMeanSubspace n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mem_zeroMeanSubspace_iff]
  simp only [zeroMeanPart_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, meanCoord_def]
  rw [mul_div_cancel₀ _ hn_ne, sub_self]

@[simp]
theorem zeroMeanPart_idem {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zeroMeanPart (zeroMeanPart x) = zeroMeanPart x := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    exact zeroMeanPart_eq_self_of_mem_zeroMeanSubspace
      (zeroMeanPart_mem_zeroMeanSubspace (Nat.succ_pos m) x)

/-- Orthogonal decomposition `x = zeroMeanPart x + meanCoord x • onesVec n`. -/
theorem eq_zeroMeanPart_add_smul_onesVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x = zeroMeanPart x + meanCoord x • onesVec n := by
  rw [zeroMeanPart_def, sub_add_cancel]

/-- Uniqueness of the orthogonal decomposition `x = w + α • onesVec n` for `w ∈ zeroMeanSubspace n`
when `0 < n`. -/
theorem eq_zeroMeanPart_and_eq_meanCoord_of_mem_zeroMeanSubspace {n : ℕ} (hn : 0 < n)
    {x w : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hw : w ∈ zeroMeanSubspace n)
    (hx : x = w + α • onesVec n) :
    w = zeroMeanPart x ∧ α = meanCoord x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ i : Fin n, x i = α * n := by
    rw [hx]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      Finset.sum_add_distrib, mem_zeroMeanSubspace_iff.mp hw, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hα : α = meanCoord x := by
    rw [meanCoord_def, hsum, mul_div_cancel_right₀ α hn_ne]
  refine ⟨?_, hα⟩
  rw [zeroMeanPart_def, ← hα, hx, add_sub_cancel_right]

/-- For `0 < n`, `Submodule.starProjection (zeroMeanSubspace n)` coincides with `zeroMeanPart`. -/
theorem starProjection_zeroMeanSubspace {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    Submodule.starProjection (zeroMeanSubspace n) x = zeroMeanPart x := by
  refine Submodule.eq_starProjection_of_mem_orthogonal'
    (zeroMeanPart_mem_zeroMeanSubspace hn x) ?_ (eq_zeroMeanPart_add_smul_onesVec n x)
  rw [zeroMeanSubspace_def, Submodule.orthogonal_orthogonal]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Pythagorean Euclidean norm identity `‖w + α • onesVec n‖ ^ 2 = ‖w‖ ^ 2 + n * α ^ 2` for
`w ∈ zeroMeanSubspace n` and `α : ℝ`. -/
theorem norm_add_smul_onesVec_sq_of_mem_zeroMeanSubspace {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ zeroMeanSubspace n) (α : ℝ) :
    ‖w + α • onesVec n‖ ^ 2 = ‖w‖ ^ 2 + n * α ^ 2 := by
  have horth : inner ℝ w (α • onesVec n) = 0 := by
    rw [inner_smul_right, inner_onesVec_right, mem_zeroMeanSubspace_iff.mp hw, mul_zero]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_onesVec_sq, mul_comm]

/-- Pythagorean Euclidean norm identity for `x = zeroMeanPart x + meanCoord x • onesVec n` when
`0 < n`. -/
theorem norm_sq_eq_norm_zeroMeanPart_sq_add {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖zeroMeanPart x‖ ^ 2 + n * meanCoord x ^ 2 := by
  conv_lhs => rw [eq_zeroMeanPart_add_smul_onesVec n x]
  exact norm_add_smul_onesVec_sq_of_mem_zeroMeanSubspace
    (zeroMeanPart_mem_zeroMeanSubspace hn x) (meanCoord x)

/-- For `1 ≤ n`, `zeroMeanSubspace n` has real dimension `n - 1`. -/
theorem finrank_zeroMeanSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (zeroMeanSubspace n) = n - 1 := by
  have hsum :=
    Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {onesVec n})
  rw [ ← zeroMeanSubspace_def, finrank_span_singleton (onesVec_ne_zero hn),
    finrank_euclideanSpace_fin] at hsum
  omega

/-- `zeroMeanSubspace n` is nontrivial if and only if `2 ≤ n`. -/
theorem nontrivial_zeroMeanSubspace_iff {n : ℕ} :
    Nontrivial (zeroMeanSubspace n) ↔ 2 ≤ n := by
  refine ⟨fun hnt ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hlt
    interval_cases n
    · exact not_subsingleton (zeroMeanSubspace 0) inferInstance
    · have hsub : Subsingleton (zeroMeanSubspace 1) := ⟨fun u v ↦ by
        ext i
        rw [Subsingleton.elim i 0]
        have hu := mem_zeroMeanSubspace_iff.mp u.2
        have hv := mem_zeroMeanSubspace_iff.mp v.2
        simp only [Fin.sum_univ_one] at hu hv
        exact hu.trans hv.symm⟩
      exact not_subsingleton (zeroMeanSubspace 1) hsub
  · refine (Module.finrank_pos_iff (R := ℝ)).mp ?_
    have hfr := finrank_zeroMeanSubspace (by omega : 1 ≤ n)
    omega

end ZeroMeanSubspace

/-! ### 4. Linearized discrete-time asymptotic stability and local contraction -/

section LinearizedStability

/-- **Linearized discrete-time asymptotic stability (`ContDiff ℝ 2` coordinate form)**: if
`F : (Fin n → ℝ) → (Fin n → ℝ)` is $C^2$, fixes `ystar`, and every complex eigenvalue of the
Jacobian matrix `LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap` has modulus strictly less than
`1`, then `ystar` is discrete-time locally asymptotically stable under `F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_contDiff_two_of_spectrum_lt_one {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {ystar : Fin n → ℝ} (hF : ContDiff ℝ 2 F)
    (hfix : F ystar = ystar)
    (hspec :
      ∀ μ ∈ spectrum ℂ
        ((LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap).map Complex.ofRealHom),
        ‖μ‖ < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F ystar := by
  have hf : HasFDerivAt F (fderiv ℝ F ystar) ystar :=
    (hF.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hschur : (LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap).IsSchurStable :=
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix' hfix hf hschur

/-- **Linearized discrete-time asymptotic stability (open-domain `ContDiffOn ℝ 2` form)**: if
`D ⊆ (Fin n → ℝ)` is open, `ystar ∈ D`, `F` is $C^2$ on `D`, `F ystar = ystar`, and every complex
eigenvalue of `LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap` has modulus strictly less than
`1`, then `ystar` is discrete-time locally asymptotically stable under `F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_contDiffOn_two_of_spectrum_lt_one {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {D : Set (Fin n → ℝ)} {ystar : Fin n → ℝ}
    (hD : IsOpen D) (hystar : ystar ∈ D) (hF : ContDiffOn ℝ 2 F D) (hfix : F ystar = ystar)
    (hspec :
      ∀ μ ∈ spectrum ℂ
        ((LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap).map Complex.ofRealHom),
        ‖μ‖ < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F ystar := by
  have hf : HasFDerivAt F (fderiv ℝ F ystar) ystar :=
    ((hF.contDiffAt (hD.mem_nhds hystar)).differentiableAt (by decide)).hasFDerivAt
  have hschur : (LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap).IsSchurStable :=
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix' hfix hf hschur

/-- Relative-domain corollary of
`isDiscreteLocallyAsymptoticallyStable_of_contDiffOn_two_of_spectrum_lt_one` on an open domain
`D ⊆ (Fin n → ℝ)`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_of_contDiffOn_two_of_spectrum_lt_one {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {D : Set (Fin n → ℝ)} {ystar : Fin n → ℝ}
    (hD : IsOpen D) (hystar : ystar ∈ D) (hF : ContDiffOn ℝ 2 F D) (hfix : F ystar = ystar)
    (hspec :
      ∀ μ ∈ spectrum ℂ
        ((LinearMap.toMatrix' (fderiv ℝ F ystar).toLinearMap).map Complex.ofRealHom),
        ‖μ‖ < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn F D ystar :=
  (isDiscreteLocallyAsymptoticallyStable_of_contDiffOn_two_of_spectrum_lt_one
    hD hystar hF hfix hspec).isDiscreteLocallyAsymptoticallyStableIn D

end LinearizedStability

section NormedSpaceContraction

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Quantitative one-step normed-space contraction**: if `F : H → H` fixes `ystar` and has Fréchet
derivative `L` at `ystar` with operator norm `‖L‖ < 1`, then there exist `δ > 0` and
`γ ∈ Set.Ioo 0 1` such that `‖F y - ystar‖ ≤ γ * ‖y - ystar‖` whenever `‖y - ystar‖ < δ`. -/
theorem exists_norm_sub_le_of_hasFDerivAt_of_norm_lt_one {F : H → H} {ystar : H} {L : H →L[ℝ] H}
    (hfix : F ystar = ystar) (hF : HasFDerivAt F L ystar) (hL : ‖L‖ < 1) :
    ∃ δ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y : H, ‖y - ystar‖ < δ → ‖F y - ystar‖ ≤ γ * ‖y - ystar‖ := by
  let ε : ℝ := (1 - ‖L‖) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let γ : ℝ := (‖L‖ + 1) / 2
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> (dsimp [γ]; linarith [norm_nonneg L])
  obtain ⟨δ, hδ_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hF.isLittleO.bound hε_pos)
  refine ⟨δ, hδ_pos, γ, hγ_mem, fun y hy ↦ ?_⟩
  have hdist : dist y ystar < δ := by rwa [dist_eq_norm]
  have hr : ‖F y - F ystar - L (y - ystar)‖ ≤ ε * ‖y - ystar‖ := hrem hdist
  have hsplit : F y - ystar = L (y - ystar) + (F y - F ystar - L (y - ystar)) := by
    rw [hfix]; abel
  calc ‖F y - ystar‖
      = ‖L (y - ystar) + (F y - F ystar - L (y - ystar))‖ := by rw [hsplit]
    _ ≤ ‖L (y - ystar)‖ + ‖F y - F ystar - L (y - ystar)‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖y - ystar‖ + ε * ‖y - ystar‖ := add_le_add (L.le_opNorm (y - ystar)) hr
    _ = γ * ‖y - ystar‖ := by dsimp [ε, γ]; ring

/-- **Strict one-step fixed-point contraction**: if `F : H → H` fixes `ystar` and has Fréchet
derivative `L` at `ystar` with `‖L‖ < 1`, then there exists `δ > 0` such that every `y ≠ ystar`
with `‖y - ystar‖ < δ` satisfies `‖F y - ystar‖ < ‖y - ystar‖`. -/
theorem exists_norm_sub_lt_of_hasFDerivAt_of_norm_lt_one {F : H → H} {ystar : H} {L : H →L[ℝ] H}
    (hfix : F ystar = ystar) (hF : HasFDerivAt F L ystar) (hL : ‖L‖ < 1) :
    ∃ δ > 0, ∀ y : H, ‖y - ystar‖ < δ → y ≠ ystar → ‖F y - ystar‖ < ‖y - ystar‖ := by
  obtain ⟨δ, hδ_pos, γ, hγ_mem, hstep⟩ :=
    exists_norm_sub_le_of_hasFDerivAt_of_norm_lt_one hfix hF hL
  refine ⟨δ, hδ_pos, fun y hy hne ↦ ?_⟩
  have hpos : 0 < ‖y - ystar‖ := norm_sub_pos_iff.mpr hne
  calc ‖F y - ystar‖
      ≤ γ * ‖y - ystar‖ := hstep y hy
    _ < 1 * ‖y - ystar‖ := mul_lt_mul_of_pos_right hγ_mem.2 hpos
    _ = ‖y - ystar‖ := one_mul _

/-- **Quantitative exponential iterate contraction**: if `F : H → H` fixes `ystar` and has Fréchet
derivative `L` at `ystar` with `‖L‖ < 1`, then there exist `δ > 0` and `γ ∈ Set.Ioo 0 1` such that
`‖F^[k] y - ystar‖ ≤ γ ^ k * ‖y - ystar‖` for all `y` with `‖y - ystar‖ < δ` and all `k : ℕ`. -/
theorem exists_norm_iterate_sub_le_of_hasFDerivAt_of_norm_lt_one {F : H → H} {ystar : H}
    {L : H →L[ℝ] H} (hfix : F ystar = ystar) (hF : HasFDerivAt F L ystar) (hL : ‖L‖ < 1) :
    ∃ δ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y : H, ‖y - ystar‖ < δ → ∀ k : ℕ, ‖F^[k] y - ystar‖ ≤ γ ^ k * ‖y - ystar‖ := by
  obtain ⟨δ, hδ_pos, γ, hγ_mem, hstep⟩ :=
    exists_norm_sub_le_of_hasFDerivAt_of_norm_lt_one hfix hF hL
  refine ⟨δ, hδ_pos, γ, hγ_mem, fun y hy k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hγk_le : γ ^ k ≤ 1 := pow_le_one₀ hγ_mem.1.le hγ_mem.2.le
    have hfk_lt : ‖F^[k] y - ystar‖ < δ :=
      (ih.trans (mul_le_of_le_one_left (norm_nonneg _) hγk_le)).trans_lt hy
    rw [Function.iterate_succ_apply', pow_succ']
    exact (hstep (F^[k] y) hfk_lt).trans
      ((mul_le_mul_of_nonneg_left ih hγ_mem.1.le).trans_eq (mul_assoc _ _ _).symm)

/-- **Normed-space discrete local asymptotic stability**: if `F : H → H` fixes `ystar` and has
Fréchet derivative `L` at `ystar` with `‖L‖ < 1`, then `ystar` is discrete-time locally
asymptotically stable under `F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_norm_lt_one {F : H → H}
    {ystar : H} {L : H →L[ℝ] H} (hfix : F ystar = ystar) (hF : HasFDerivAt F L ystar)
    (hL : ‖L‖ < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F ystar := by
  obtain ⟨δ, hδ_pos, γ, hγ_mem, horbit⟩ :=
    exists_norm_iterate_sub_le_of_hasFDerivAt_of_norm_lt_one hfix hF hL
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ⟨min δ ε, lt_min hδ_pos hε, fun y hy k ↦ ?_⟩, ⟨δ, hδ_pos, fun y hy ↦ ?_⟩⟩
  · have hyδ : ‖y - ystar‖ < δ := hy.trans_le (min_le_left _ _)
    have hyε : ‖y - ystar‖ < ε := hy.trans_le (min_le_right _ _)
    have hγk_le : γ ^ k ≤ 1 := pow_le_one₀ hγ_mem.1.le hγ_mem.2.le
    exact (horbit y hyδ k).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hγk_le).trans_lt hyε)
  · have hlim : Tendsto (fun k : ℕ ↦ ‖y - ystar‖ * γ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).const_mul
        ‖y - ystar‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (horbit y hy k).trans_eq (mul_comm _ _)) hlim

end NormedSpaceContraction

end Papers.arxiv_2311_03502
