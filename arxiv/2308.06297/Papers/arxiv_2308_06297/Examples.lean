module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2308_06297.CantorDirichlet
public import Papers.arxiv_2308_06297.Defs
public import Papers.arxiv_2308_06297.SpecialFunctions

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.RatLemmas
import Papers.arxiv_2308_06297.Partition
import Papers.arxiv_2308_06297.Preliminaries

/-!
# Constructive Block Representatives (Theorem 3.3, Table 3, and Remarks 3.5–3.6)

This module formalizes Section 3.1's constructive existence theorem,
all 28 block representative functions of Table 3, and Remarks 3.5–3.6 of
`arXiv:2308.06297v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_06297.repFun`: the 28 parameterized representative functions $f_{i+1, n}$
  ($i \in \{0, \dots, 27\}$, $n \ge 1$) of Table 3.
* `Papers.arxiv_2308_06297.repFun_mem_funcBlock`: membership `repFun i n ∈ funcBlock i` for
  all `i : Fin 28` and `1 ≤ n`.
* `exists_constructive_block_example`: Theorem 3.3, constructive existence of a representative
  in `funcBlock i` for every
  `i : Fin 28`.
* `Papers.arxiv_2308_06297.cantorSetRepresentativeBlocks`,
  `Papers.arxiv_2308_06297.proportion_cantorSetRepresentativeBlocks`: Remark 3.5 ($5/28$).
* `Papers.arxiv_2308_06297.bigFourRepresentativeBlocks`,
  `Papers.arxiv_2308_06297.proportion_bigFourRepresentativeBlocks`,
  `Papers.arxiv_2308_06297.repFun_bigFour_decomposition`: Remark 3.6 ($18/28$).

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{thm.examples}`, `\label{Table3}`: `repFun`, `repFun_mem_funcBlock`,
    `exists_constructive_block_example`.
  - Remarks at lines 290–298 (Remarks 3.5 and 3.6): `cantorSetRepresentativeBlocks`,
    `proportion_cantorSetRepresentativeBlocks`, `bigFourRepresentativeBlocks`,
    `proportion_bigFourRepresentativeBlocks`, `repFun_bigFour_decomposition`.

## Formalization Notes

Rows 7 and 10 (`i = 6, 9`, and the derived Rows 8 and 9 at `i = 7, 8`) use the repaired
periodic-complement Cantor–Dirichlet functions `cantorTentDirichletFun` and
`cantorCosDirichletFun` from `Papers/arxiv_2308_06297/CantorDirichlet.lean`; see
`README.md#formalization-notes`.
-/

public section

open Filter Function Set Topology
open scoped Cardinal

namespace Papers.arxiv_2308_06297

/-! ### The 28 Representative Functions of Table 3 -/

/-- The 28 constructive representative functions of Table 3, indexed by
`i : Fin 28` (`i.val = 0..27` corresponding to rows `# = 1..28`) and parameterized by `n : ℕ`
(intended for `1 ≤ n`). -/
noncomputable def repFun (i : Fin 28) (n : ℕ) (x : ℝ) : ℝ :=
  match i.val with
  | 0 => dirichletFun x
  | 1 => (∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ))) * dirichletFun x
  | 2 => (∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ)) ^ 2) * dirichletFun x
  | 3 => Real.sin (Real.pi * x) * dirichletFun x
  | 4 => (Real.sin (Real.pi * x) * ∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ))) * dirichletFun x
  | 5 => Real.sin (Real.pi * x) ^ 2 * dirichletFun x
  | 6 => cantorTentDirichletFun x
  | 7 => (∏ k ∈ Finset.Icc 1 n, (x - (1 / 3 : ℝ) ^ k) ^ 2) * cantorTentDirichletFun x
  | 8 => Real.sin (Real.pi / x) ^ 2 * cantorTentDirichletFun x
  | 9 => cantorCosDirichletFun x
  | 10 => thomaeFun x
  | 11 => (∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ)) ^ 2) * thomaeFun x
  | 12 => Real.sin (Real.pi * x) ^ 2 * thomaeFun x
  | 13 => thomaeFun x * Set.indicator (Set.Icc (0 : ℝ) 1) 1 x
  | 14 => ∑' m : ℕ, (Real.pi : ℝ) ^ (m + 1) * Set.indicator {(Real.pi : ℝ) ^ (m + 1)} 1 x
  | 15 => weierstrassFun x +
      ∑ k ∈ Finset.Icc 1 n, (Real.pi : ℝ) ^ k * Set.indicator {(Real.pi : ℝ) ^ k} 1 x
  | 16 => (∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ)) ^ 2) *
      (weierstrassFun x +
        ∑ k ∈ Finset.Icc 1 n, (Real.pi : ℝ) ^ k * Set.indicator {(Real.pi : ℝ) ^ k} 1 x)
  | 17 => Real.sin (Real.pi * x) ^ 2 *
      (weierstrassFun x +
        ∑ k ∈ Finset.Icc 1 n, (Real.pi : ℝ) ^ k * Set.indicator {(Real.pi : ℝ) ^ k} 1 x)
  | 18 => (weierstrassFun x +
        ∑ k ∈ Finset.Icc 1 n,
          (Real.pi : ℝ) ^ (-(k : ℤ)) * Set.indicator {(Real.pi : ℝ) ^ (-(k : ℤ))} 1 x) *
      Set.indicator (Set.Icc (0 : ℝ) 1) 1 x
  | 19 => |Real.sin (Real.pi * x)| +
      ∑ k ∈ Finset.Icc 1 n, (Real.pi : ℝ) ^ k * Set.indicator {(Real.pi : ℝ) ^ k} 1 x
  | 20 => ∑ k ∈ Finset.Icc 1 n, (Real.pi : ℝ) ^ k * Set.indicator {(Real.pi : ℝ) ^ k} 1 x
  | 21 => weierstrassFun x
  | 22 => (∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ)) ^ 2) * weierstrassFun x
  | 23 => Real.sin (Real.pi * x) ^ 2 * weierstrassFun x
  | 24 => cantorFun x
  | 25 => |Real.sin (Real.pi * x)|
  | 26 => |∏ k ∈ Finset.Icc 1 n, (x - (k : ℝ))|
  | _ => x

/-! ### Reusable Local Continuity and Differentiability Lemmas -/

private lemma continuousAt_congr {f g : ℝ → ℝ} {x₀ : ℝ} (h : f =ᶠ[𝓝 x₀] g) :
    ContinuousAt f x₀ ↔ ContinuousAt g x₀ := by
  suffices aux : ∀ {u v : ℝ → ℝ}, u =ᶠ[𝓝 x₀] v → ContinuousAt u x₀ → ContinuousAt v x₀ from
    ⟨aux h, aux h.symm⟩
  intro u v huv hc
  rw [Metric.continuousAt_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hc ε hε
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp huv
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  rw [← hb₂ (lt_of_lt_of_le hy (min_le_right _ _)), ← huv.eq_of_nhds]
  exact hb₁ (lt_of_lt_of_le hy (min_le_left _ _))

private lemma continuousAt_mul_of_differentiableAt_zero_of_bounded {h g : ℝ → ℝ} {x₀ : ℝ}
    (hh : DifferentiableAt ℝ h x₀) (hh0 : h x₀ = 0)
    (hg : ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |g y| ≤ M) :
    ContinuousAt (fun y ↦ h y * g y) x₀ := by
  obtain ⟨M, hM, hgb⟩ := hg
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hh.continuousAt (ε / M) (div_pos hε hM)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hgb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, hh0, zero_mul, sub_zero, abs_mul]
  have h1 : |h y| < ε / M := by
    simpa [Real.dist_eq, hh0] using hb₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have h2 : |g y| ≤ M := hb₂ (lt_of_lt_of_le hy (min_le_right _ _))
  calc |h y| * |g y| ≤ |h y| * M := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right h1 hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

private lemma differentiableAt_mul_of_deriv_zero_of_bounded {h g : ℝ → ℝ} {x₀ : ℝ}
    (hh : DifferentiableAt ℝ h x₀) (hh0 : h x₀ = 0) (hh' : deriv h x₀ = 0)
    (hg : ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |g y| ≤ M) :
    DifferentiableAt ℝ (fun y ↦ h y * g y) x₀ := by
  obtain ⟨M, hM, hgb⟩ := hg
  have hsl : Tendsto (slope h x₀) (𝓝[≠] x₀) (𝓝 0) := by
    simpa [hh'] using hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
  suffices HasDerivAt (fun y ↦ h y * g y) 0 x₀ from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl (ε / M) (div_pos hε hM)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hgb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hyne hy ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, slope_def_field, hh0, zero_mul, sub_zero, abs_div, abs_mul]
  have h1 : |slope h x₀ y| < ε / M := by
    simpa [Real.dist_eq] using hb₁ hyne (lt_of_lt_of_le hy (min_le_left _ _))
  rw [slope_def_field, hh0, sub_zero, abs_div] at h1
  have h2 : |g y| ≤ M := hb₂ (lt_of_lt_of_le hy (min_le_right _ _))
  calc |h y| * |g y| / |y - x₀| = (|h y| / |y - x₀|) * |g y| := by ring
    _ ≤ (|h y| / |y - x₀|) * M :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg _) (abs_nonneg _))
    _ < (ε / M) * M := mul_lt_mul_of_pos_right h1 hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

private lemma continuousAt_mul_iff_of_ne_zero {h g : ℝ → ℝ} {x₀ : ℝ}
    (hh : ContinuousAt h x₀) (hh0 : h x₀ ≠ 0) :
    ContinuousAt (fun y ↦ h y * g y) x₀ ↔ ContinuousAt g x₀ := by
  refine ⟨fun hmul ↦ ?_, fun hg ↦ hh.mul hg⟩
  have hev : g =ᶠ[𝓝 x₀] fun y ↦ (h y * g y) / h y :=
    (hh.eventually_ne hh0).mono fun y hy ↦ (mul_div_cancel_left₀ (g y) hy).symm
  exact (continuousAt_congr hev).mpr (hmul.div hh hh0)

private lemma differentiableAt_mul_iff_of_ne_zero {h g : ℝ → ℝ} {x₀ : ℝ}
    (hh : DifferentiableAt ℝ h x₀) (hh0 : h x₀ ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ h y * g y) x₀ ↔ DifferentiableAt ℝ g x₀ := by
  refine ⟨fun hmul ↦ ?_, fun hg ↦ hh.mul hg⟩
  have hev : g =ᶠ[𝓝 x₀] fun y ↦ (h y * g y) / h y :=
    (hh.continuousAt.eventually_ne hh0).mono fun y hy ↦ (mul_div_cancel_left₀ (g y) hy).symm
  exact (Filter.EventuallyEq.differentiableAt_iff hev).mpr (hmul.div hh hh0)

private lemma continuitySet_mul_of_deriv_zero_locus {h g : ℝ → ℝ} {Z : Set ℝ}
    (hh : Differentiable ℝ h) (hZ : ∀ x, h x = 0 ↔ x ∈ Z)
    (hg_bdd : ∀ x₀ ∈ Z, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |g y| ≤ M) :
    continuitySet (fun x ↦ h x * g x) = Z ∪ continuitySet g := by
  ext x; simp only [mem_continuitySet_iff, Set.mem_union]
  by_cases hx : x ∈ Z
  · simp only [hx, true_or, iff_true]
    exact continuousAt_mul_of_differentiableAt_zero_of_bounded (hh x) ((hZ x).mpr hx) (hg_bdd x hx)
  · simp only [hx, false_or]
    exact continuousAt_mul_iff_of_ne_zero (hh x).continuousAt (mt (hZ x).mp hx)

private lemma differentiabilitySet_mul_of_deriv_zero_locus {h g : ℝ → ℝ} {Z : Set ℝ}
    (hh : Differentiable ℝ h) (hZ : ∀ x, h x = 0 ↔ x ∈ Z) (hZ' : ∀ x ∈ Z, deriv h x = 0)
    (hg_bdd : ∀ x₀ ∈ Z, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |g y| ≤ M) :
    differentiabilitySet (fun x ↦ h x * g x) = Z ∪ differentiabilitySet g := by
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_union]
  by_cases hx : x ∈ Z
  · simp only [hx, true_or, iff_true]
    exact differentiableAt_mul_of_deriv_zero_of_bounded
      (hh x) ((hZ x).mpr hx) (hZ' x hx) (hg_bdd x hx)
  · simp only [hx, false_or]
    exact differentiableAt_mul_iff_of_ne_zero (hh x) (mt (hZ x).mp hx)

private lemma deriv_sq_eq_zero_of_eq_zero {h : ℝ → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hh0 : h x = 0) :
    deriv (fun y ↦ h y ^ 2) x = 0 := by
  have hpow : HasDerivAt (fun y ↦ h y ^ 2) (2 * h x ^ (2 - 1) * deriv h x) x :=
    hh.hasDerivAt.pow 2
  rw [hpow.deriv, hh0]; ring

private lemma continuity_and_diff_sq_mul {h g : ℝ → ℝ} {Z : Set ℝ}
    (hh : Differentiable ℝ h) (hZ : ∀ x, h x = 0 ↔ x ∈ Z)
    (hg_bdd : ∀ x₀ ∈ Z, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |g y| ≤ M) :
    continuitySet (fun x ↦ h x ^ 2 * g x) = Z ∪ continuitySet g ∧
    differentiabilitySet (fun x ↦ h x ^ 2 * g x) = Z ∪ differentiabilitySet g := by
  have hsq : Differentiable ℝ (fun x ↦ h x ^ 2) := fun x ↦ (hh x).pow 2
  have hZsq : ∀ x, h x ^ 2 = 0 ↔ x ∈ Z := fun x ↦ sq_eq_zero_iff.trans (hZ x)
  exact ⟨continuitySet_mul_of_deriv_zero_locus hsq hZsq hg_bdd,
    differentiabilitySet_mul_of_deriv_zero_locus hsq hZsq
      (fun x hx ↦ deriv_sq_eq_zero_of_eq_zero (hh x) ((hZ x).mpr hx)) hg_bdd⟩

private lemma tendsto_nhdsNE_of_btwn_add_inv {x₀ : ℝ} {u : ℕ → ℝ}
    (hu1 : ∀ m : ℕ, x₀ < u m) (hu2 : ∀ m : ℕ, u m < x₀ + 1 / ((m : ℝ) + 1)) :
    Tendsto u atTop (𝓝[≠] x₀) := by
  have htend_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ x₀)
    (h := fun m : ℕ ↦ x₀ + 1 / ((m : ℝ) + 1)) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add htend_inv)
    (fun m ↦ (hu1 m).le) (fun m ↦ (hu2 m).le), Eventually.of_forall fun m ↦ (hu1 m).ne'⟩

private lemma not_differentiableAt_mul_dirichletFun_of_deriv_ne_zero {h : ℝ → ℝ} {x₀ : ℝ}
    (hh : DifferentiableAt ℝ h x₀) (hh0 : h x₀ = 0) (hh' : deriv h x₀ ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ h y * dirichletFun y) x₀ := by
  intro hd
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  choose w hw_irr hw1 hw2 using fun m : ℕ ↦
    exists_irrational_btwn (lt_add_of_pos_right x₀ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  choose q hq1 hq2 using fun m : ℕ ↦
    exists_rat_btwn (lt_add_of_pos_right x₀ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  have hL0 : deriv (fun y ↦ h y * dirichletFun y) x₀ = 0 := by
    have hcomp : Tendsto (fun m : ℕ ↦ slope (fun y ↦ h y * dirichletFun y) x₀ (w m))
        atTop (𝓝 0) := by
      have hw0 : (fun m : ℕ ↦ slope (fun y ↦ h y * dirichletFun y) x₀ (w m)) = fun _ ↦ 0 := by
        ext m; rw [slope_def_field, hh0, zero_mul, sub_zero, dirichletFun_irrational (hw_irr m),
          mul_zero, zero_div]
      rw [hw0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hsl.comp (tendsto_nhdsNE_of_btwn_add_inv hw1 hw2)) hcomp
  have hLh : deriv (fun y ↦ h y * dirichletFun y) x₀ = deriv h x₀ := by
    have hqtend := tendsto_nhdsNE_of_btwn_add_inv hq1 hq2
    have hcomp : Tendsto (fun m : ℕ ↦ slope h x₀ (q m : ℝ)) atTop (𝓝 (deriv h x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt).comp hqtend
    have heq : (fun m : ℕ ↦ slope (fun y ↦ h y * dirichletFun y) x₀ (q m : ℝ)) =
        fun m : ℕ ↦ slope h x₀ (q m : ℝ) := by ext m; simp [slope_def_field, hh0]
    rw [← heq] at hcomp; exact tendsto_nhds_unique (hsl.comp hqtend) hcomp
  exact hh' (hLh.symm.trans hL0)

private lemma not_differentiableAt_abs_of_deriv_ne_zero {h : ℝ → ℝ} {x₀ : ℝ}
    (hh : DifferentiableAt ℝ h x₀) (hh0 : h x₀ = 0) (hh' : deriv h x₀ ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ |h y|) x₀ := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
  have hL : Tendsto (slope (fun y ↦ |h y|) x₀) (𝓝[<] x₀) (𝓝 (-|deriv h x₀|)) := by
    refine (((hsl.mono_left (nhdsWithin_lt_le_ne x₀)).norm).neg).congr'
      (eventually_nhdsWithin_of_forall fun y (hy : y < x₀) ↦ ?_)
    rw [slope_def_field, slope_def_field, hh0, abs_zero, sub_zero, sub_zero, Real.norm_eq_abs,
      abs_div, abs_of_neg (sub_neg.mpr hy), div_eq_mul_inv, div_eq_mul_inv, ← neg_inv]; ring
  have hR : Tendsto (slope (fun y ↦ |h y|) x₀) (𝓝[>] x₀) (𝓝 |deriv h x₀|) := by
    refine ((hsl.mono_left (nhdsWithin_gt_le_ne x₀)).norm).congr'
      (eventually_nhdsWithin_of_forall fun y (hy : x₀ < y) ↦ ?_)
    rw [slope_def_field, slope_def_field, hh0, abs_zero, sub_zero, sub_zero, Real.norm_eq_abs,
      abs_div, abs_of_pos (sub_pos.mpr hy)]
  have hpos : 0 < |deriv h x₀| := abs_pos.mpr hh'
  exact not_differentiableAt_of_slope_ne hL hR (by linarith)

private lemma continuity_and_diff_abs_of_simpleZero {h : ℝ → ℝ} {Z : Set ℝ}
    (hh : Differentiable ℝ h) (hZ : ∀ x, h x = 0 ↔ x ∈ Z) (hZ' : ∀ x ∈ Z, deriv h x ≠ 0) :
    continuitySet (fun x ↦ |h x|) = Set.univ ∧ differentiabilitySet (fun x ↦ |h x|) = Zᶜ := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_continuitySet_iff, Set.mem_univ, iff_true]
    exact (hh x).continuousAt.abs
  · ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff]
    by_cases hx : x ∈ Z
    · simp only [hx, not_true_eq_false, iff_false]
      exact not_differentiableAt_abs_of_deriv_ne_zero (hh x) ((hZ x).mpr hx) (hZ' x hx)
    · simp only [hx, not_false_eq_true, iff_true]
      exact (hh x).abs (mt (hZ x).mp hx)

private lemma mul_indicator_Icc_eventuallyEq_zero_of_lt (f : ℝ → ℝ) {x : ℝ} (hx0 : x < 0) :
    (fun y ↦ f y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Iio_mem_nhds hx0] with y hy
  rw [Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ not_le_of_gt hy h.1),
    mul_zero, Pi.zero_apply]

private lemma mul_indicator_Icc_eventuallyEq_zero_of_gt (f : ℝ → ℝ) {x : ℝ} (hx1 : 1 < x) :
    (fun y ↦ f y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Ioi_mem_nhds hx1] with y hy
  rw [Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ not_le_of_gt hy h.2),
    mul_zero, Pi.zero_apply]

private lemma mul_indicator_Icc_eventuallyEq_self_of_Ioo (f : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (fun y ↦ f y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
  rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy.1.le, hy.2.le⟩), Pi.one_apply, mul_one]

private lemma continuitySet_mul_indicator_Icc {f : ℝ → ℝ} (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0) :
    continuitySet (fun y ↦ f y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =
      Set.Iio (0 : ℝ) ∪ Set.Ioi (1 : ℝ) ∪ (Set.Ioo (0 : ℝ) 1 ∩ continuitySet f) := by
  ext x
  simp only [mem_continuitySet_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
    Set.mem_inter_iff, Set.mem_Ioo]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · simp only [hx0, true_or, iff_true]
    exact (continuousAt_congr (mul_indicator_Icc_eventuallyEq_zero_of_lt f hx0)).mpr
      continuousAt_const
  · simp only [lt_irrefl, zero_lt_one, not_lt_of_ge zero_le_one, false_and, or_self, iff_false]
    intro hc
    have h0 : f 0 * Set.indicator (Set.Icc (0 : ℝ) 1) 1 0 = f 0 := by
      rw [Set.indicator_of_mem (Set.left_mem_Icc.mpr zero_le_one), Pi.one_apply, mul_one]
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hc (|f 0| / 2) (half_pos (abs_pos.mpr hf0))
    have hlt := hball (show dist (-δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]; linarith)
    have hneg : f (-δ / 2) * Set.indicator (Set.Icc (0 : ℝ) 1) 1 (-δ / 2) = 0 := by
      rw [Set.indicator_of_notMem (fun h : -δ / 2 ∈ Set.Icc (0 : ℝ) 1 ↦ by linarith [h.1]),
        mul_zero]
    rw [Real.dist_eq, hneg, h0, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hf0]
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [continuousAt_congr (mul_indicator_Icc_eventuallyEq_self_of_Ioo f hx0 hx1)]
      exact ⟨fun hcf ↦ Or.inr ⟨⟨hx0, hx1⟩, hcf⟩,
        fun h ↦ by rcases h with (h | h) | ⟨_, hcf⟩ <;> [linarith; linarith; exact hcf]⟩
    · simp only [lt_irrefl, not_lt_of_ge zero_le_one, and_false, or_self]
      refine ⟨fun hc ↦ ?_, fun h ↦ by rcases h with h | ⟨h, _⟩ <;> exact h.elim⟩
      have h1 : f 1 * Set.indicator (Set.Icc (0 : ℝ) 1) 1 1 = f 1 := by
        rw [Set.indicator_of_mem (Set.right_mem_Icc.mpr zero_le_one), Pi.one_apply, mul_one]
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp hc (|f 1| / 2) (half_pos (abs_pos.mpr hf1))
      have hlt := hball (show dist (1 + δ / 2) 1 < δ by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
      have hpos : f (1 + δ / 2) * Set.indicator (Set.Icc (0 : ℝ) 1) 1 (1 + δ / 2) = 0 := by
        rw [Set.indicator_of_notMem (fun h : 1 + δ / 2 ∈ Set.Icc (0 : ℝ) 1 ↦ by linarith [h.2]),
          mul_zero]
      rw [Real.dist_eq, hpos, h1, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hf1]
    · simp only [hx1, or_true, true_or, iff_true]
      exact (continuousAt_congr (mul_indicator_Icc_eventuallyEq_zero_of_gt f hx1)).mpr
        continuousAt_const

private lemma differentiabilitySet_mul_indicator_Icc {f : ℝ → ℝ} (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0)
    (hnd_open : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ¬ DifferentiableAt ℝ f x) :
    differentiabilitySet (fun y ↦ f y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =
      Set.Iio (0 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
  by_cases hcc : x ∈ Set.Icc (0 : ℝ) 1
  · have hnot_or : ¬ (x < 0 ∨ 1 < x) := by rintro (h | h) <;> linarith [hcc.1, hcc.2]
    simp only [hnot_or, iff_false]
    rcases eq_or_lt_of_le hcc.1 with rfl | hx0
    · intro hd
      have hc := mem_continuitySet_iff.mpr hd.continuousAt
      rw [continuitySet_mul_indicator_Icc hf0 hf1] at hc
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ioo] at hc
      rcases hc with (h | h) | ⟨⟨h, _⟩, _⟩ <;> linarith
    · rcases eq_or_lt_of_le hcc.2 with rfl | hx1
      · intro hd
        have hc := mem_continuitySet_iff.mpr hd.continuousAt
        rw [continuitySet_mul_indicator_Icc hf0 hf1] at hc
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ioo] at hc
        rcases hc with (h | h) | ⟨⟨_, h⟩, _⟩ <;> linarith
      · rw [Filter.EventuallyEq.differentiableAt_iff
          (mul_indicator_Icc_eventuallyEq_self_of_Ioo f hx0 hx1)]
        exact hnd_open x ⟨hx0, hx1⟩
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hcc
    simp only [hcc, iff_true]
    rcases hcc with hx0 | hx1
    · exact (Filter.EventuallyEq.differentiableAt_iff
        (mul_indicator_Icc_eventuallyEq_zero_of_lt f hx0)).mpr (differentiableAt_const 0)
    · exact (Filter.EventuallyEq.differentiableAt_iff
        (mul_indicator_Icc_eventuallyEq_zero_of_gt f hx1)).mpr (differentiableAt_const 0)

/-! ### Bounds, Roots, and Derivatives of Building-Block Factors -/

private lemma bounded_dirichletFun (x₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |dirichletFun y| ≤ M := by
  refine ⟨1, zero_lt_one, Eventually.of_forall fun y ↦ ?_⟩
  by_cases h : ∃ q : ℚ, (q : ℝ) = y
  · rcases h with ⟨q, rfl⟩; simp
  · rw [dirichletFun_irrational (fun ⟨q, hq⟩ ↦ h ⟨q, hq⟩)]; norm_num

private lemma bounded_thomaeFun (x₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |thomaeFun y| ≤ M :=
  ⟨1, zero_lt_one, Eventually.of_forall fun y ↦ by
    rw [thomaeFun_apply, abs_of_nonneg (Real.thomaeFunction_nonneg y)]
    exact Real.thomaeFunction_le_one y⟩

private lemma bounded_weierstrassFun (x₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |weierstrassFun y| ≤ M := by
  refine ⟨3 / 2, by norm_num, Eventually.of_forall fun y ↦ ?_⟩
  rw [weierstrassFun_apply]
  have h := Real.abs_weierstrassCosineSeries_le (a := 1 / 3) (b := 21) (by norm_num) (by norm_num) y
  norm_num at h; exact h

private lemma bounded_cantorTentDirichletFun (x₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |cantorTentDirichletFun y| ≤ M :=
  ⟨1, zero_lt_one, Eventually.of_forall fun y ↦ by
    rw [abs_of_nonneg (cantorTentDirichletFun_nonneg y)]
    exact cantorTentDirichletFun_le_one y⟩

private noncomputable def finJumpSet (a : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k ∈ Finset.Icc 1 n, x = a k}

private lemma finJumpSet_finite (a : ℕ → ℝ) (n : ℕ) : (finJumpSet a n).Finite := by
  have heq : finJumpSet a n = a '' (Finset.Icc 1 n : Set ℕ) := by ext x; simp [finJumpSet, eq_comm]
  rw [heq]; exact (Finset.finite_toSet _).image _

private noncomputable def natSeq (k : ℕ) : ℝ := (k : ℝ)
private noncomputable def thirdPowSeq (k : ℕ) : ℝ := (1 / 3 : ℝ) ^ k
private noncomputable def piSeq (k : ℕ) : ℝ := (Real.pi : ℝ) ^ k
private noncomputable def piNegSeq (k : ℕ) : ℝ := (Real.pi : ℝ) ^ (-(k : ℤ))

private noncomputable def linPoly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (x - a k)

private lemma differentiable_linPoly (a : ℕ → ℝ) (n : ℕ) : Differentiable ℝ (linPoly a n) :=
  fun _ ↦ by unfold linPoly; fun_prop

private lemma linPoly_eq_zero_iff (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    linPoly a n x = 0 ↔ x ∈ finJumpSet a n := by
  simp only [linPoly, finJumpSet, Finset.prod_eq_zero_iff, sub_eq_zero, Set.mem_ofPred_eq]

private lemma linPoly_sq_eq_prod_sq (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    linPoly a n x ^ 2 = ∏ k ∈ Finset.Icc 1 n, (x - a k) ^ 2 := by
  simp only [linPoly, Finset.prod_pow]

private lemma deriv_linPoly_natSeq_ne_zero {n : ℕ} {x : ℝ} (hx : x ∈ finJumpSet natSeq n) :
    deriv (linPoly natSeq n) x ≠ 0 := by
  obtain ⟨k₀, hk₀, rfl⟩ := hx
  dsimp only [natSeq]
  let Q : ℝ → ℝ := fun y ↦ ∏ k ∈ (Finset.Icc 1 n).erase k₀, (y - (k : ℝ))
  have hQ_diff : DifferentiableAt ℝ Q (k₀ : ℝ) := by dsimp only [Q]; fun_prop
  have hfac : linPoly natSeq n = fun y ↦ (y - (k₀ : ℝ)) * Q y := by
    ext y
    simpa [linPoly, natSeq, Q] using
      (Finset.mul_prod_erase (Finset.Icc 1 n) (fun k ↦ y - (k : ℝ)) hk₀).symm
  have hd_prod : HasDerivAt (linPoly natSeq n)
      (1 * Q (k₀ : ℝ) + ((k₀ : ℝ) - (k₀ : ℝ)) * deriv Q (k₀ : ℝ)) (k₀ : ℝ) := by
    rw [hfac]; exact ((hasDerivAt_id (k₀ : ℝ)).sub_const (k₀ : ℝ)).mul hQ_diff.hasDerivAt
  rw [hd_prod.deriv]
  simp only [one_mul, sub_self, zero_mul, add_zero, Q, Finset.prod_ne_zero_iff, Finset.mem_erase]
  exact fun k hk ↦ sub_ne_zero.mpr (fun heq ↦ hk.1 (Nat.cast_injective heq.symm))

private lemma finJumpSet_thirdPowSeq_subset_periodicCantorSet (n : ℕ) :
    finJumpSet thirdPowSeq n ⊆ periodicCantorSet := by
  rintro _ ⟨k, _, rfl⟩
  exact cantorSet_subset_periodicCantorSet (one_third_pow_mem_cantorSet k)

private def intSet : Set ℝ := Set.range (Int.cast : ℤ → ℝ)

private lemma sin_pi_mul_eq_zero_iff (x : ℝ) : Real.sin (Real.pi * x) = 0 ↔ x ∈ intSet := by
  rw [Real.sin_eq_zero_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hm]; ring⟩⟩

private lemma deriv_sin_pi_mul_ne_zero {x : ℝ} (hx : x ∈ intSet) :
    deriv (fun t ↦ Real.sin (Real.pi * t)) x ≠ 0 := by
  rcases hx with ⟨m, rfl⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (m : ℝ) := by
    simpa using (hasDerivAt_id (m : ℝ)).const_mul Real.pi
  have hc : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * (m : ℝ)) * Real.pi) (m : ℝ) :=
    (Real.hasDerivAt_sin (Real.pi * (m : ℝ))).comp (m : ℝ) h1
  rw [hc.deriv, mul_comm Real.pi (m : ℝ), Real.cos_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero m (by norm_num)) Real.pi_ne_zero

/-! ### Finite and Denumerable Jump Sums at Powers of $\pi$ -/

private noncomputable def finJumpSum (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, a k * Set.indicator {a k} 1 x

private lemma finJumpSum_eq_zero_of_notMem {a : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∉ finJumpSet a n) : finJumpSum a n x = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by
    have hne : x ≠ a k := fun heq ↦ hx ⟨k, hk, heq⟩
    rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]

private lemma finJumpSum_eventuallyEq_zero {a : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∉ finJumpSet a n) : finJumpSum a n =ᶠ[𝓝 x] 0 := by
  filter_upwards [(finJumpSet_finite a n).isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact finJumpSum_eq_zero_of_notMem hy

private lemma not_continuousAt_of_countable_support {f : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    {x₀ : ℝ} (hpos : 0 < f x₀) (hzero : ∀ y ∉ S, f y = 0) :
    ¬ ContinuousAt f x₀ := by
  intro hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (f x₀ / 2) (half_pos hpos)
  have hnot_sub : ¬ (Set.Ioo x₀ (x₀ + δ) ⊆ S) := fun hsub ↦ by
    have hcard : #(Set.Ioo x₀ (x₀ + δ) : Set ℝ) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr (hS.mono hsub)
    rw [Cardinal.mk_Ioo_real (by linarith)] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  obtain ⟨y, hyIoo, hynot⟩ := Set.not_subset.mp hnot_sub
  have hlt := hball (show dist y x₀ < δ by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyIoo.1)]; linarith [hyIoo.2])
  rw [Real.dist_eq, hzero y hynot, zero_sub, abs_neg, abs_of_pos hpos] at hlt; linarith

private lemma not_continuousAt_finJumpSum {a : ℕ → ℝ} (ha_inj : Function.Injective a)
    (ha_pos : ∀ k, 0 < a k) {n : ℕ} {x : ℝ} (hx : x ∈ finJumpSet a n) :
    ¬ ContinuousAt (finJumpSum a n) x := by
  obtain ⟨k₀, hk₀, rfl⟩ := hx
  have hval : finJumpSum a n (a k₀) = a k₀ := by
    dsimp only [finJumpSum]; rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hne
      rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (ha_inj.ne hne.symm)), mul_zero]
    · intro hnot; exact absurd hk₀ hnot
  exact not_continuousAt_of_countable_support (finJumpSet_finite a n).countable
    (by rw [hval]; exact ha_pos k₀) (fun _ hy ↦ finJumpSum_eq_zero_of_notMem hy)

private lemma bounded_finJumpSum {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (n : ℕ) (x₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |finJumpSum a n y| ≤ M := by
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k := Finset.sum_nonneg fun k _ ↦ (ha_pos k).le
  refine ⟨∑ k ∈ Finset.Icc 1 n, a k + 1, by linarith, Eventually.of_forall fun y ↦ ?_⟩
  have hnonneg : 0 ≤ finJumpSum a n y := Finset.sum_nonneg fun k _ ↦ by
    by_cases h : y = a k
    · subst h; simp [(ha_pos k).le]
    · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h), mul_zero]
  rw [abs_of_nonneg hnonneg]
  have hle : finJumpSum a n y ≤ ∑ k ∈ Finset.Icc 1 n, a k := Finset.sum_le_sum fun k _ ↦ by
    by_cases h : y = a k
    · subst h; simp
    · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h), mul_zero]; exact (ha_pos k).le
  linarith

private lemma piSeq_inj : Function.Injective piSeq :=
  (pow_right_strictMono₀ (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)).injective

private lemma piNegSeq_inj : Function.Injective piNegSeq := fun a b hab ↦ by
  have h := (zpow_right_strictMono₀
    (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)).injective hab
  omega

private lemma finJumpSet_piNegSeq_subset_Ioo (n : ℕ) :
    finJumpSet piNegSeq n ⊆ Set.Ioo (0 : ℝ) 1 := by
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : 1 ≤ (k : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hk).1
  refine ⟨zpow_pos Real.pi_pos _, ?_⟩
  rw [piNegSeq, zpow_neg, inv_lt_one₀ (zpow_pos Real.pi_pos _)]
  exact one_lt_zpow₀ (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi) (by omega)

private noncomputable def piInfJumpSum (x : ℝ) : ℝ :=
  ∑' m : ℕ, (Real.pi : ℝ) ^ (m + 1) * Set.indicator {(Real.pi : ℝ) ^ (m + 1)} 1 x

private noncomputable def piPowNatSet : Set ℝ :=
  Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))

private lemma piInfJumpSum_eq_zero_of_notMem {x : ℝ} (hx : x ∉ piPowNatSet) :
    piInfJumpSum x = 0 := by
  have hterm : ∀ m : ℕ,
      (Real.pi : ℝ) ^ (m + 1) * Set.indicator {(Real.pi : ℝ) ^ (m + 1)} 1 x = 0 := fun m ↦ by
    rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (fun heq ↦ hx ⟨m, heq.symm⟩)),
      mul_zero]
  dsimp only [piInfJumpSum]; simp_rw [hterm]; exact tsum_zero

private lemma piInfJumpSum_eventuallyEq_zero {x : ℝ} (hx : x ∉ piPowNatSet) :
    piInfJumpSum =ᶠ[𝓝 x] 0 := by
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hlim : Tendsto (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hpi1).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hlim (x + 1)).exists
  let F : Set ℝ := ↑((Finset.range (N + 1)).image (fun m ↦ (Real.pi : ℝ) ^ (m + 1)))
  have hopen : IsOpen (Set.Iio ((Real.pi : ℝ) ^ (N + 1)) \ F) :=
    isOpen_Iio.sdiff (Finset.finite_toSet _).isClosed
  have hx_mem : x ∈ Set.Iio ((Real.pi : ℝ) ^ (N + 1)) \ F := by
    rw [Set.mem_sdiff, Set.mem_Iio]
    refine ⟨by linarith, fun hxF ↦ hx ?_⟩
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hxF
    obtain ⟨m, _, rfl⟩ := hxF; exact ⟨m, rfl⟩
  filter_upwards [hopen.mem_nhds hx_mem] with y hy
  rw [Set.mem_sdiff, Set.mem_Iio] at hy
  refine piInfJumpSum_eq_zero_of_notMem ?_
  rintro ⟨m, hm_eq⟩
  by_cases hm : m ≤ N
  · apply hy.2; simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨m, Nat.lt_succ_of_le hm, hm_eq⟩
  · have hlt : (Real.pi : ℝ) ^ (N + 1) < (Real.pi : ℝ) ^ (m + 1) :=
      pow_lt_pow_right₀ hpi1 (by omega)
    linarith [hy.1, hm_eq]

private lemma not_continuousAt_piInfJumpSum {x : ℝ} (hx : x ∈ piPowNatSet) :
    ¬ ContinuousAt piInfJumpSum x := by
  obtain ⟨m₀, rfl⟩ := hx
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hval : piInfJumpSum (Real.pi ^ (m₀ + 1)) = Real.pi ^ (m₀ + 1) := by
    dsimp only [piInfJumpSum]; rw [tsum_eq_single m₀]
    · simp
    · intro m hne
      have hpow_ne : (Real.pi : ℝ) ^ (m₀ + 1) ≠ (Real.pi : ℝ) ^ (m + 1) :=
        (pow_right_strictMono₀ hpi1).injective.ne (by omega)
      rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hpow_ne), mul_zero]
  exact not_continuousAt_of_countable_support (Set.countable_range _)
    (by rw [hval]; exact pow_pos Real.pi_pos (m₀ + 1))
    (fun _ hy ↦ piInfJumpSum_eq_zero_of_notMem hy)

private lemma continuity_and_diff_add_finJumpSum_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    {a : ℕ → ℝ} (ha_inj : Function.Injective a) (ha_pos : ∀ k, 0 < a k) (n : ℕ) :
    continuitySet (fun x ↦ g x + finJumpSum a n x) = (finJumpSet a n)ᶜ ∧
    differentiabilitySet (fun x ↦ g x + finJumpSum a n x) =
      differentiabilitySet g \ finJumpSet a n := by
  have hc : continuitySet (fun x ↦ g x + finJumpSum a n x) = (finJumpSet a n)ᶜ := by
    ext x; simp only [mem_continuitySet_iff, Set.mem_compl_iff]
    by_cases hx : x ∈ finJumpSet a n
    · simp only [hx, not_true_eq_false, iff_false]
      intro hcx
      have hsub : ContinuousAt (finJumpSum a n) x := by
        have hs := hcx.sub (hg.continuousAt (x := x))
        convert hs using 1; ext y; simp [add_sub_cancel_left]
      exact not_continuousAt_finJumpSum ha_inj ha_pos hx hsub
    · simp only [hx, not_false_eq_true, iff_true]
      have hev : (fun y ↦ g y + finJumpSum a n y) =ᶠ[𝓝 x] g := by
        filter_upwards [finJumpSum_eventuallyEq_zero hx] with y hy; simp [hy]
      exact (continuousAt_congr hev).mpr hg.continuousAt
  refine ⟨hc, ?_⟩
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_sdiff]
  by_cases hx : x ∈ finJumpSet a n
  · simp only [hx, not_true_eq_false, and_false, iff_false]
    intro hdx
    have hcx : x ∈ continuitySet (fun y ↦ g y + finJumpSum a n y) :=
      mem_continuitySet_iff.mpr hdx.continuousAt
    rw [hc, Set.mem_compl_iff] at hcx; exact hcx hx
  · simp only [hx, not_false_eq_true, and_true]
    have hev : (fun y ↦ g y + finJumpSum a n y) =ᶠ[𝓝 x] g := by
      filter_upwards [finJumpSum_eventuallyEq_zero hx] with y hy; simp [hy]
    exact Filter.EventuallyEq.differentiableAt_iff hev

private lemma continuous_weierstrassFun : Continuous weierstrassFun :=
  continuous_iff_continuousAt.mpr fun _ ↦
    mem_continuitySet_iff.mp (continuitySet_weierstrassFun ▸ trivial)

private lemma continuitySet_weierstrass_add_finJumpSum {a : ℕ → ℝ}
    (ha_inj : Function.Injective a) (ha_pos : ∀ k, 0 < a k) (n : ℕ) :
    continuitySet (fun x ↦ weierstrassFun x + finJumpSum a n x) = (finJumpSet a n)ᶜ :=
  (continuity_and_diff_add_finJumpSum_of_continuous continuous_weierstrassFun
    ha_inj ha_pos n).1

private lemma differentiabilitySet_weierstrass_add_jump (n : ℕ) :
    differentiabilitySet (fun x ↦ weierstrassFun x + finJumpSum piSeq n x) = ∅ := by
  rw [(continuity_and_diff_add_finJumpSum_of_continuous continuous_weierstrassFun
    piSeq_inj (fun k ↦ pow_pos Real.pi_pos k) n).2,
    differentiabilitySet_weierstrassFun, Set.empty_sdiff]

private lemma bounded_weierstrass_add_jump (n : ℕ) (x₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |weierstrassFun y + finJumpSum piSeq n y| ≤ M := by
  obtain ⟨M₁, hM₁, hb₁⟩ := bounded_weierstrassFun x₀
  obtain ⟨M₂, hM₂, hb₂⟩ := bounded_finJumpSum (fun k ↦ pow_pos Real.pi_pos k) n x₀
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [hb₁, hb₂] with y hy₁ hy₂; exact (abs_add_le _ _).trans (add_le_add hy₁ hy₂)

private lemma continuity_and_diff_simpleZero_mul_dirichlet {h : ℝ → ℝ} {Z : Set ℝ}
    (hh : Differentiable ℝ h) (hZ : ∀ x, h x = 0 ↔ x ∈ Z) (hZ' : ∀ x ∈ Z, deriv h x ≠ 0) :
    continuitySet (fun x ↦ h x * dirichletFun x) = Z ∧
    differentiabilitySet (fun x ↦ h x * dirichletFun x) = ∅ := by
  have hc : continuitySet (fun x ↦ h x * dirichletFun x) = Z := by
    rw [continuitySet_mul_of_deriv_zero_locus hh hZ (fun x _ ↦ bounded_dirichletFun x),
      continuitySet_dirichletFun, Set.union_empty]
  refine ⟨hc, ?_⟩
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_empty_iff_false, iff_false]
  intro hdx
  have hcx : x ∈ continuitySet (fun y ↦ h y * dirichletFun y) :=
    mem_continuitySet_iff.mpr hdx.continuousAt
  rw [hc] at hcx
  exact not_differentiableAt_mul_dirichletFun_of_deriv_ne_zero
    (hh x) ((hZ x).mpr hcx) (hZ' x hcx) hdx

/-! ### Cardinality Class Helpers for the Representative Loci -/

private lemma cardClass_empty : cardClass (∅ : Set ℝ) = .empty := (cardClass_eq_empty_iff _).mpr rfl
private lemma cardClass_univ : cardClass (Set.univ : Set ℝ) = .uncountable :=
  (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ
private lemma cardClass_empty_compl : cardClass (∅ : Set ℝ)ᶜ = .uncountable := by
  rw [Set.compl_empty]; exact cardClass_univ
private lemma cardClass_univ_compl : cardClass (Set.univ : Set ℝ)ᶜ = .empty := by
  rw [Set.compl_univ]; exact cardClass_empty

private lemma cardClass_compl_of_countable {A : Set ℝ} (hA : A.Countable) :
    cardClass Aᶜ = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hAc
  have huniv : (A ∪ Aᶜ).Countable := hA.union hAc
  rw [Set.union_compl_self] at huniv; exact Set.not_countable_univ huniv

private lemma cardClass_uncountable_of_superset {A B : Set ℝ} (hAB : A ⊆ B)
    (hA : cardClass A = .uncountable) : cardClass B = .uncountable := by
  rw [cardClass_eq_uncountable_iff] at hA ⊢; exact fun hB ↦ hA (hB.mono hAB)

private lemma cardClass_uncountable_of_Ioo {a b : ℝ} (hab : a < b) :
    cardClass (Set.Ioo a b) = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hcnt
  have hle : #(Set.Ioo a b : Set ℝ) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

private lemma cardClass_uncountable_of_Ioi (a : ℝ) : cardClass (Set.Ioi a) = .uncountable :=
  cardClass_uncountable_of_superset Set.Ioo_subset_Ioi_self
    (cardClass_uncountable_of_Ioo (lt_add_one a))

private lemma cardClass_uncountable_of_Icc {a b : ℝ} (hab : a < b) :
    cardClass (Set.Icc a b) = .uncountable :=
  cardClass_uncountable_of_superset Set.Ioo_subset_Icc_self (cardClass_uncountable_of_Ioo hab)

private lemma cardClass_finJumpSet (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cardClass (finJumpSet a n) = .nonemptyFinite :=
  (cardClass_eq_nonemptyFinite_iff _).mpr
    ⟨⟨a 1, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, rfl⟩⟩, finJumpSet_finite a n⟩

private lemma cardClass_finJumpSet_piSeq_sdiff {S : Set ℝ} (hpi : Real.pi ∉ S)
    {n : ℕ} (hn : 1 ≤ n) : cardClass (finJumpSet piSeq n \ S) = .nonemptyFinite :=
  (cardClass_eq_nonemptyFinite_iff _).mpr
    ⟨⟨Real.pi, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simp [piSeq]⟩, hpi⟩,
      (finJumpSet_finite piSeq n).sdiff⟩

private lemma cardClass_finJumpSet_sdiff_natSeq {n : ℕ} (hn : 1 ≤ n) :
    cardClass (finJumpSet piSeq n \ finJumpSet natSeq n) = .nonemptyFinite :=
  cardClass_finJumpSet_piSeq_sdiff (fun h ↦ by
    obtain ⟨k, _, hk⟩ := h; exact irrational_pi ⟨(k : ℚ), by simpa [natSeq] using hk.symm⟩) hn

private lemma cardClass_finJumpSet_sdiff_intSet {n : ℕ} (hn : 1 ≤ n) :
    cardClass (finJumpSet piSeq n \ intSet) = .nonemptyFinite :=
  cardClass_finJumpSet_piSeq_sdiff (fun h ↦ by
    obtain ⟨m, hm⟩ := h; exact irrational_pi ⟨(m : ℚ), by exact_mod_cast hm⟩) hn

private lemma cardClass_zero_one_union_finJumpSet_piNegSeq (n : ℕ) :
    cardClass ({(0 : ℝ), 1} ∪ finJumpSet piNegSeq n) = .nonemptyFinite := by
  have hfin01 : ({(0 : ℝ), 1} : Set ℝ).Finite := Set.Finite.insert 0 (Set.finite_singleton 1)
  exact (cardClass_eq_nonemptyFinite_iff _).mpr
    ⟨⟨0, Or.inl (Or.inl rfl)⟩, hfin01.union (finJumpSet_finite piNegSeq n)⟩

private lemma intSet_countable : intSet.Countable := Set.countable_range _
private lemma cardClass_intSet : cardClass intSet = .denumerable :=
  (cardClass_eq_denumerable_iff _).mpr
    ⟨intSet_countable, Set.infinite_range_of_injective Int.cast_injective⟩

private lemma cardClass_piPowNatSet : cardClass piPowNatSet = .denumerable := by
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hinj : Function.Injective (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1)) := fun a b hab ↦ by
    have h := (pow_right_strictMono₀ hpi1).injective hab; omega
  exact (cardClass_eq_denumerable_iff _).mpr
    ⟨Set.countable_range _, Set.infinite_range_of_injective hinj⟩

private def ratSet : Set ℝ := Set.range (Rat.cast : ℚ → ℝ)
private lemma ratSet_countable : ratSet.Countable := Set.countable_range _
private lemma ratSet_compl_eq_irrational : ratSetᶜ = {x : ℝ | Irrational x} := by
  ext x; simp [ratSet, Irrational]

private lemma cardClass_irrational : cardClass {x : ℝ | Irrational x} = .uncountable := by
  rw [← ratSet_compl_eq_irrational]; exact cardClass_compl_of_countable ratSet_countable

private lemma cardClass_ratSet : cardClass ratSet = .denumerable :=
  (cardClass_eq_denumerable_iff _).mpr
    ⟨ratSet_countable, Set.infinite_range_of_injective Rat.cast_injective⟩

private lemma unitFraction_mem_Ioo (k : ℕ) :
    (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hkpos]
  have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  linarith

private lemma cardClass_ratSet_inter_of_unitFractions {S : Set ℝ}
    (hS : ∀ k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ∈ S) :
    cardClass (ratSet ∩ S) = .denumerable := by
  have hinf : (Set.range (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ))).Infinite := by
    refine Set.infinite_range_of_injective fun a b hab ↦ ?_
    have ha : ((a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((b + 2 : ℕ) : ℝ) = ((a + 2 : ℕ) : ℝ) := by
      have := (div_eq_div_iff ha hb).mp hab; linarith
    have h2 : b + 2 = a + 2 := Nat.cast_injective h1; omega
  refine (cardClass_eq_denumerable_iff _).mpr
    ⟨ratSet_countable.mono Set.inter_subset_left, hinf.mono ?_⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨1 / ((k + 2 : ℕ) : ℚ), by push_cast; rfl⟩, hS k⟩

private lemma cardClass_ratSet_sdiff_of_not_Ioo {S : Set ℝ}
    (hS : ∀ x ∈ S, x ∉ Set.Ioo (0 : ℝ) 1) : cardClass (ratSet \ S) = .denumerable := by
  rw [Set.sdiff_eq]
  exact cardClass_ratSet_inter_of_unitFractions fun k hx ↦
    hS _ hx (unitFraction_mem_Ioo k)

private lemma cardClass_ratSet_inter_Icc :
    cardClass (ratSet ∩ Set.Icc (0 : ℝ) 1) = .denumerable :=
  cardClass_ratSet_inter_of_unitFractions fun k ↦ Set.Ioo_subset_Icc_self (unitFraction_mem_Ioo k)

private lemma cardClass_intSet_union_finJumpSet (n : ℕ) :
    cardClass (intSet ∪ finJumpSet piSeq n) = .denumerable :=
  (cardClass_eq_denumerable_iff _).mpr
    ⟨intSet_countable.union (finJumpSet_finite piSeq n).countable,
      (Set.infinite_range_of_injective Int.cast_injective).mono Set.subset_union_left⟩

private lemma continuity_and_diff_jumpSum_only {f : ℝ → ℝ} {S : Set ℝ}
    (h0 : ∀ x ∉ S, f =ᶠ[𝓝 x] 0) (hdisc : ∀ x ∈ S, ¬ ContinuousAt f x) :
    continuitySet f = Sᶜ ∧ differentiabilitySet f = Sᶜ := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_continuitySet_iff, Set.mem_compl_iff]
    by_cases hx : x ∈ S
    · simp [hx, hdisc x hx]
    · simp only [hx, not_false_eq_true, iff_true]
      exact (continuousAt_congr (h0 x hx)).mpr continuousAt_const
  · ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff]
    by_cases hx : x ∈ S
    · exact ⟨fun hdx ↦ absurd hdx.continuousAt (hdisc x hx), fun hnot ↦ absurd hx hnot⟩
    · simp only [hx, not_false_eq_true, iff_true]
      exact (Filter.EventuallyEq.differentiableAt_iff (h0 x hx)).mpr (differentiableAt_const 0)

/-! ### Block Membership for Table 3 Representatives (All 28 Blocks) -/

private lemma cardClass_finJumpSet_compl (a : ℕ → ℝ) (n : ℕ) :
    cardClass (finJumpSet a n)ᶜ = .uncountable :=
  cardClass_compl_of_countable (finJumpSet_finite a n).countable

private def invNonzeroIntSet : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, k ≠ 0 ∧ x = 1 / (k : ℝ)}

private lemma invNonzeroIntSet_countable : invNonzeroIntSet.Countable := by
  refine (Set.countable_range (fun k : ℤ ↦ 1 / (k : ℝ))).mono ?_
  rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩

private lemma invNonzeroIntSet_infinite : invNonzeroIntSet.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) := fun a b hab ↦ by
    have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((b + 1 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) := by
      have := (div_eq_div_iff ha hb).mp hab; linarith
    have h2 : b + 1 = a + 1 := Nat.cast_injective h1; omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨((m + 1 : ℕ) : ℤ), by positivity, by push_cast; rfl⟩

private lemma differentiableAt_sin_pi_div {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun t ↦ Real.sin (Real.pi / t)) x :=
  ((differentiableAt_const Real.pi).div differentiableAt_id hx).sin

private lemma sin_pi_div_eq_zero_iff {x : ℝ} (hx : x ≠ 0) :
    Real.sin (Real.pi / x) = 0 ↔ x ∈ invNonzeroIntSet := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [Int.cast_zero, zero_mul] at hk
      exact absurd hk.symm (div_ne_zero Real.pi_ne_zero hx)
    · refine ⟨k, hk0, ?_⟩
      have h1 : Real.pi = (k : ℝ) * Real.pi * x := (div_eq_iff hx).mp hk.symm
      have h2 : (1 : ℝ) = (k : ℝ) * x := mul_left_cancel₀ Real.pi_ne_zero
        (by linarith [show (k : ℝ) * Real.pi * x = Real.pi * ((k : ℝ) * x) by ring])
      exact eq_one_div_of_mul_eq_one_right h2.symm
  · rintro ⟨k, _, rfl⟩; exact ⟨k, by field_simp⟩

private lemma sin_pi_div_sq_mul_cantorTentDirichletFun_mem :
    (fun x ↦ Real.sin (Real.pi / x) ^ 2 * cantorTentDirichletFun x) ∈ funcBlock ⟨8, by omega⟩ := by
  let f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi / x) ^ 2 * cantorTentDirichletFun x
  have hc_ne : ∀ {x : ℝ}, x ≠ 0 →
      (x ∈ continuitySet f ↔ x ∈ invNonzeroIntSet ∪ periodicCantorSet) := by
    intro x hx
    simp only [f, mem_continuitySet_iff, Set.mem_union]
    by_cases hinv : x ∈ invNonzeroIntSet
    · simp only [hinv, true_or, iff_true]
      exact continuousAt_mul_of_differentiableAt_zero_of_bounded
        ((differentiableAt_sin_pi_div hx).pow 2)
        (sq_eq_zero_iff.mpr ((sin_pi_div_eq_zero_iff hx).mpr hinv))
        (bounded_cantorTentDirichletFun x)
    · simp only [hinv, false_or]
      have hne : Real.sin (Real.pi / x) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mt (sin_pi_div_eq_zero_iff hx).mp hinv)
      rw [continuousAt_mul_iff_of_ne_zero (h := fun t ↦ Real.sin (Real.pi / t) ^ 2)
        ((differentiableAt_sin_pi_div hx).pow 2).continuousAt hne,
        ← mem_continuitySet_iff, continuitySet_cantorTentDirichletFun]
  have hd_ne : ∀ {x : ℝ}, x ≠ 0 → (x ∈ differentiabilitySet f ↔ x ∈ invNonzeroIntSet) := by
    intro x hx
    simp only [f, mem_differentiabilitySet_iff]
    by_cases hinv : x ∈ invNonzeroIntSet
    · simp only [hinv, iff_true]
      have hs0 : Real.sin (Real.pi / x) = 0 := (sin_pi_div_eq_zero_iff hx).mpr hinv
      exact differentiableAt_mul_of_deriv_zero_of_bounded
        ((differentiableAt_sin_pi_div hx).pow 2) (sq_eq_zero_iff.mpr hs0)
        (deriv_sq_eq_zero_of_eq_zero (differentiableAt_sin_pi_div hx) hs0)
        (bounded_cantorTentDirichletFun x)
    · simp only [hinv, iff_false]
      have hne : Real.sin (Real.pi / x) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mt (sin_pi_div_eq_zero_iff hx).mp hinv)
      rw [differentiableAt_mul_iff_of_ne_zero (h := fun t ↦ Real.sin (Real.pi / t) ^ 2)
        ((differentiableAt_sin_pi_div hx).pow 2) hne,
        ← mem_differentiabilitySet_iff, differentiabilitySet_cantorTentDirichletFun]
      exact Set.notMem_empty x
  have hc_sub : periodicCantorSet \ {0} ⊆ continuitySet f := fun _ ⟨hxK, hx0⟩ ↦
    (hc_ne hx0).mpr (Or.inr hxK)
  have hc_sup : continuitySet f ⊆ insert 0 (invNonzeroIntSet ∪ periodicCantorSet) := fun x hcx ↦
    if hx0 : x = 0 then Or.inl hx0 else Or.inr ((hc_ne hx0).mp hcx)
  have hc_unc : cardClass (continuitySet f) = .uncountable := by
    rw [cardClass_eq_uncountable_iff]; intro hcnt
    have hcnt' : periodicCantorSet.Countable :=
      ((hcnt.mono hc_sub).insert 0).mono fun x hx ↦ by
        by_cases hx0 : x = 0 <;> simp [hx0, hx]
    exact (cardClass_eq_uncountable_iff _).mp cardClass_periodicCantorSet.1 hcnt'
  have hc_compl_unc : cardClass (continuitySet f)ᶜ = .uncountable := by
    refine cardClass_uncountable_of_superset (Set.compl_subset_compl.mpr hc_sup) ?_
    rw [cardClass_eq_uncountable_iff]; intro hcnt
    have hsub : periodicCantorSetᶜ ⊆
        (insert (0 : ℝ) (invNonzeroIntSet ∪ periodicCantorSet))ᶜ ∪ insert 0 invNonzeroIntSet := by
      intro x hxK
      by_cases hx0 : x = 0
      · exact Or.inr (Or.inl hx0)
      · by_cases hinv : x ∈ invNonzeroIntSet
        · exact Or.inr (Or.inr hinv)
        · refine Or.inl ?_
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_union, not_or]
          exact ⟨hx0, hinv, hxK⟩
    have hcnt' : periodicCantorSetᶜ.Countable :=
      (hcnt.union (invNonzeroIntSet_countable.insert 0)).mono hsub
    exact (cardClass_eq_uncountable_iff _).mp cardClass_periodicCantorSet.2 hcnt'
  have hd_sub : invNonzeroIntSet ⊆ differentiabilitySet f := by
    intro x hinv
    refine (hd_ne ?_).mpr hinv
    rintro rfl; obtain ⟨k, hk, h0⟩ := hinv
    exact one_div_ne_zero (Int.cast_ne_zero.mpr hk) h0.symm
  have hd_sup : differentiabilitySet f ⊆ insert 0 invNonzeroIntSet := fun x hdx ↦
    if hx0 : x = 0 then Or.inl hx0 else Or.inr ((hd_ne hx0).mp hdx)
  rw [mem_funcBlock_iff]
  exact ⟨hc_unc, hc_compl_unc,
    (cardClass_eq_denumerable_iff _).mpr
      ⟨(invNonzeroIntSet_countable.insert 0).mono hd_sup, invNonzeroIntSet_infinite.mono hd_sub⟩,
    cardClass_compl_of_countable ((invNonzeroIntSet_countable.insert 0).mono hd_sup)⟩

/-- Every Table 3 representative `repFun i n` (`1 ≤ n`) lies in `funcBlock i` for all 28 blocks
`i : Fin 28`. -/
theorem repFun_mem_funcBlock (i : Fin 28) {n : ℕ} (hn : 1 ≤ n) :
    repFun i n ∈ funcBlock i := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv
  · -- Row 1 (1-1): dirichletFun
    change dirichletFun ∈ funcBlock _
    rw [mem_funcBlock_iff, continuitySet_dirichletFun, differentiabilitySet_dirichletFun]
    exact ⟨cardClass_empty, cardClass_empty_compl, cardClass_empty, cardClass_empty_compl⟩
  · -- Row 2 (2-1): linPoly natSeq n * dirichletFun
    change (fun x ↦ linPoly natSeq n x * dirichletFun x) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_simpleZero_mul_dirichlet
      (differentiable_linPoly natSeq n) (linPoly_eq_zero_iff natSeq n)
      (fun _ hx ↦ deriv_linPoly_natSeq_ne_zero hx)
    rw [mem_funcBlock_iff, hc, hd]
    exact ⟨cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n,
      cardClass_empty, cardClass_empty_compl⟩
  · -- Row 3 (2-2): (linPoly natSeq n)^2 * dirichletFun
    have hfun : repFun ⟨2, by omega⟩ n = fun x ↦ linPoly natSeq n x ^ 2 * dirichletFun x := by
      ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq]
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (differentiable_linPoly natSeq n)
      (linPoly_eq_zero_iff natSeq n) (fun x _ ↦ bounded_dirichletFun x)
    rw [mem_funcBlock_iff, hfun, hc, hd, continuitySet_dirichletFun,
      differentiabilitySet_dirichletFun, Set.union_empty]
    exact ⟨cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n,
      cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n⟩
  · -- Row 4 (3-1): sin(π x) * dirichletFun
    change (fun x ↦ Real.sin (Real.pi * x) * dirichletFun x) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_simpleZero_mul_dirichlet
      (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun _ hx ↦ deriv_sin_pi_mul_ne_zero hx)
    rw [mem_funcBlock_iff, hc, hd]
    exact ⟨cardClass_intSet, cardClass_compl_of_countable intSet_countable,
      cardClass_empty, cardClass_empty_compl⟩
  · -- Row 5 (3-2): sin(π x) * linPoly natSeq n * dirichletFun
    have hfun : repFun ⟨4, by omega⟩ n =
        fun x ↦ (Real.sin (Real.pi * x) * linPoly natSeq n x) * dirichletFun x := by ext x; rfl
    have hsin_diff : Differentiable ℝ (fun y ↦ Real.sin (Real.pi * y)) := fun _ ↦ by fun_prop
    have hprod_diff : Differentiable ℝ (fun y ↦ Real.sin (Real.pi * y) * linPoly natSeq n y) :=
      fun y ↦ (hsin_diff y).mul (differentiable_linPoly natSeq n y)
    have hprod_zero :
        ∀ x, Real.sin (Real.pi * x) * linPoly natSeq n x = 0 ↔ x ∈ intSet := by
      intro x; rw [mul_eq_zero, sin_pi_mul_eq_zero_iff, linPoly_eq_zero_iff]
      refine ⟨fun h ↦ h.elim id ?_, fun h ↦ Or.inl h⟩
      rintro ⟨k, _, rfl⟩; exact ⟨(k : ℤ), by simp [natSeq]⟩
    have hc : continuitySet (repFun ⟨4, by omega⟩ n) = intSet := by
      rw [hfun, continuitySet_mul_of_deriv_zero_locus hprod_diff hprod_zero
        (fun x _ ↦ bounded_dirichletFun x), continuitySet_dirichletFun, Set.union_empty]
    have hd : differentiabilitySet (repFun ⟨4, by omega⟩ n) = finJumpSet natSeq n := by
      have hderiv_prod : ∀ z : ℝ,
          deriv (fun y ↦ Real.sin (Real.pi * y) * linPoly natSeq n y) z =
            deriv (fun y ↦ Real.sin (Real.pi * y)) z * linPoly natSeq n z +
              Real.sin (Real.pi * z) * deriv (linPoly natSeq n) z := fun z ↦
        ((hsin_diff z).hasDerivAt.mul (differentiable_linPoly natSeq n z).hasDerivAt).deriv
      ext x; simp only [mem_differentiabilitySet_iff, hfun]
      by_cases hx_root : x ∈ finJumpSet natSeq n
      · simp only [hx_root, iff_true]
        have hx_int : x ∈ intSet := by
          obtain ⟨k, _, rfl⟩ := hx_root; exact ⟨(k : ℤ), by simp [natSeq]⟩
        refine differentiableAt_mul_of_deriv_zero_of_bounded (hprod_diff x) ?_ ?_
          (bounded_dirichletFun x)
        · rw [(sin_pi_mul_eq_zero_iff x).mpr hx_int, zero_mul]
        · rw [hderiv_prod, (linPoly_eq_zero_iff natSeq n x).mpr hx_root,
            (sin_pi_mul_eq_zero_iff x).mpr hx_int, mul_zero, zero_mul, add_zero]
      · simp only [hx_root, iff_false]
        by_cases hx_int : x ∈ intSet
        · refine not_differentiableAt_mul_dirichletFun_of_deriv_ne_zero (hprod_diff x) ?_ ?_
          · rw [(sin_pi_mul_eq_zero_iff x).mpr hx_int, zero_mul]
          · rw [hderiv_prod, (sin_pi_mul_eq_zero_iff x).mpr hx_int, zero_mul, add_zero]
            exact mul_ne_zero (deriv_sin_pi_mul_ne_zero hx_int)
              (mt (linPoly_eq_zero_iff natSeq n x).mp hx_root)
        · have hne : Real.sin (Real.pi * x) * linPoly natSeq n x ≠ 0 :=
            mt (hprod_zero x).mp hx_int
          rw [differentiableAt_mul_iff_of_ne_zero (hprod_diff x) hne,
            ← mem_differentiabilitySet_iff]
          exact Set.eq_empty_iff_forall_notMem.mp differentiabilitySet_dirichletFun x
    rw [mem_funcBlock_iff, hc, hd]
    exact ⟨cardClass_intSet, cardClass_compl_of_countable intSet_countable,
      cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n⟩
  · -- Row 6 (3-3): sin(π x)^2 * dirichletFun
    change (fun x ↦ Real.sin (Real.pi * x) ^ 2 * dirichletFun x) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun x _ ↦ bounded_dirichletFun x)
    rw [mem_funcBlock_iff, hc, hd, continuitySet_dirichletFun,
      differentiabilitySet_dirichletFun, Set.union_empty]
    exact ⟨cardClass_intSet, cardClass_compl_of_countable intSet_countable,
      cardClass_intSet, cardClass_compl_of_countable intSet_countable⟩
  · -- Row 7 (4-1): cantorTentDirichletFun
    change cantorTentDirichletFun ∈ funcBlock _
    rw [mem_funcBlock_iff, continuitySet_cantorTentDirichletFun,
      differentiabilitySet_cantorTentDirichletFun]
    exact ⟨cardClass_periodicCantorSet.1, cardClass_periodicCantorSet.2,
      cardClass_empty, cardClass_empty_compl⟩
  · -- Row 8 (4-2): (linPoly thirdPowSeq n)^2 * cantorTentDirichletFun
    have hfun : repFun ⟨7, by omega⟩ n =
        fun x ↦ linPoly thirdPowSeq n x ^ 2 * cantorTentDirichletFun x := by
      ext x; simp [repFun, linPoly_sq_eq_prod_sq, thirdPowSeq]
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (differentiable_linPoly thirdPowSeq n)
      (linPoly_eq_zero_iff thirdPowSeq n) (fun x _ ↦ bounded_cantorTentDirichletFun x)
    rw [mem_funcBlock_iff, hfun, hc, hd, continuitySet_cantorTentDirichletFun,
      differentiabilitySet_cantorTentDirichletFun,
      Set.union_eq_right.mpr (finJumpSet_thirdPowSeq_subset_periodicCantorSet n), Set.union_empty]
    exact ⟨cardClass_periodicCantorSet.1, cardClass_periodicCantorSet.2,
      cardClass_finJumpSet thirdPowSeq hn, cardClass_finJumpSet_compl thirdPowSeq n⟩
  · -- Row 9 (4-3): sin(π / x)^2 * cantorTentDirichletFun
    exact sin_pi_div_sq_mul_cantorTentDirichletFun_mem
  · -- Row 10 (4-4): cantorCosDirichletFun
    change cantorCosDirichletFun ∈ funcBlock _
    rw [mem_funcBlock_iff, continuitySet_cantorCosDirichletFun,
      differentiabilitySet_cantorCosDirichletFun]
    exact ⟨cardClass_periodicCantorSet.1, cardClass_periodicCantorSet.2,
      cardClass_periodicCantorSet.1, cardClass_periodicCantorSet.2⟩
  · -- Row 11 (5-1): thomaeFun
    change thomaeFun ∈ funcBlock _
    rw [mem_funcBlock_iff, continuitySet_thomaeFun, differentiabilitySet_thomaeFun,
      ← ratSet_compl_eq_irrational, compl_compl]
    exact ⟨cardClass_compl_of_countable ratSet_countable, cardClass_ratSet,
      cardClass_empty, cardClass_empty_compl⟩
  · -- Row 12 (5-2): (linPoly natSeq n)^2 * thomaeFun
    have hfun : repFun ⟨11, by omega⟩ n = fun x ↦ linPoly natSeq n x ^ 2 * thomaeFun x := by
      ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq]
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (differentiable_linPoly natSeq n)
      (linPoly_eq_zero_iff natSeq n) (fun x _ ↦ bounded_thomaeFun x)
    have hcompl : (finJumpSet natSeq n ∪ {x : ℝ | Irrational x})ᶜ =
        ratSet \ finJumpSet natSeq n := by
      rw [← ratSet_compl_eq_irrational, Set.compl_union, compl_compl, Set.sdiff_eq, Set.inter_comm]
    rw [mem_funcBlock_iff, hfun, hc, hd, continuitySet_thomaeFun,
      differentiabilitySet_thomaeFun, Set.union_empty, hcompl]
    exact ⟨cardClass_uncountable_of_superset Set.subset_union_right cardClass_irrational,
      cardClass_ratSet_sdiff_of_not_Ioo (fun _ ⟨m, hm, hval⟩ hIoo ↦ by
        have hm1 : (1 : ℝ) ≤ natSeq m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
        linarith [hIoo.2]),
      cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n⟩
  · -- Row 13 (5-3): sin(π x)^2 * thomaeFun
    change (fun x ↦ Real.sin (Real.pi * x) ^ 2 * thomaeFun x) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun x _ ↦ bounded_thomaeFun x)
    have hcompl : (intSet ∪ {x : ℝ | Irrational x})ᶜ = ratSet \ intSet := by
      rw [← ratSet_compl_eq_irrational, Set.compl_union, compl_compl, Set.sdiff_eq, Set.inter_comm]
    rw [mem_funcBlock_iff, hc, hd, continuitySet_thomaeFun,
      differentiabilitySet_thomaeFun, Set.union_empty, hcompl]
    exact ⟨cardClass_uncountable_of_superset Set.subset_union_right cardClass_irrational,
      cardClass_ratSet_sdiff_of_not_Ioo (fun _ ⟨m, hm⟩ hIoo ↦ by
        have hm_eq : (m : ℝ) = _ := hm
        have hm_gt : (0 : ℤ) < m := Int.cast_pos.mp (hm_eq.symm ▸ hIoo.1)
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
        linarith [hIoo.2]),
      cardClass_intSet, cardClass_compl_of_countable intSet_countable⟩
  · -- Row 14 (5-4): thomaeFun * indicator [0, 1]
    change (fun y ↦ thomaeFun y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) ∈ funcBlock _
    have h0 : thomaeFun 0 ≠ 0 := by
      have hz : ((0 : ℤ) : ℝ) = 0 := Int.cast_zero
      rw [thomaeFun_apply, ← hz, Real.thomaeFunction_int]; norm_num
    have h1 : thomaeFun 1 ≠ 0 := by
      have ho : ((1 : ℤ) : ℝ) = 1 := Int.cast_one
      rw [thomaeFun_apply, ← ho, Real.thomaeFunction_int]; norm_num
    have hcompl_c :
        (Set.Iio (0 : ℝ) ∪ Set.Ioi (1 : ℝ) ∪ (Set.Ioo (0 : ℝ) 1 ∩ continuitySet thomaeFun))ᶜ =
          ratSet ∩ Set.Icc (0 : ℝ) 1 := by
      rw [continuitySet_thomaeFun]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_inter_iff,
        Set.mem_Ioo, Set.mem_Icc, Set.mem_ofPred_eq, not_or, not_lt, not_and,
        ratSet, Set.mem_range, Irrational, not_exists]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hmid⟩
        refine ⟨?_, hx0, hx1⟩
        rcases eq_or_lt_of_le hx0 with rfl | hx0'
        · exact ⟨(0 : ℚ), by simp⟩
        · rcases eq_or_lt_of_le hx1 with rfl | hx1'
          · exact ⟨(1 : ℚ), by simp⟩
          · by_contra hnot; exact hmid ⟨hx0', hx1'⟩ fun q hq ↦ hnot ⟨q, hq⟩
      · rintro ⟨⟨q, hq⟩, hx0, hx1⟩; exact ⟨⟨hx0, hx1⟩, fun _ hall ↦ hall q hq⟩
    have hcompl_d : (Set.Iio (0 : ℝ) ∪ Set.Ioi (1 : ℝ))ᶜ = Set.Icc (0 : ℝ) 1 := by
      ext x; simp [Set.mem_Icc]
    rw [mem_funcBlock_iff, continuitySet_mul_indicator_Icc h0 h1,
      differentiabilitySet_mul_indicator_Icc h0 h1 (fun x _ hdx ↦
        Set.eq_empty_iff_forall_notMem.mp differentiabilitySet_thomaeFun x
          (mem_differentiabilitySet_iff.mpr hdx)),
      hcompl_c, hcompl_d]
    exact ⟨cardClass_uncountable_of_superset
        (Set.subset_union_left.trans' Set.subset_union_right) (cardClass_uncountable_of_Ioi 1),
      cardClass_ratSet_inter_Icc,
      cardClass_uncountable_of_superset Set.subset_union_right (cardClass_uncountable_of_Ioi 1),
      cardClass_uncountable_of_Icc zero_lt_one⟩
  · -- Row 15 (5-5): tsum π^{m+1} indicator {π^{m+1}}
    change piInfJumpSum ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_jumpSum_only
      (fun _ hx ↦ piInfJumpSum_eventuallyEq_zero hx) (fun _ hx ↦ not_continuousAt_piInfJumpSum hx)
    rw [mem_funcBlock_iff, hc, hd, compl_compl]
    exact ⟨cardClass_compl_of_countable (Set.countable_range _), cardClass_piPowNatSet,
      cardClass_compl_of_countable (Set.countable_range _), cardClass_piPowNatSet⟩
  · -- Row 16 (6-1): weierstrassFun + finJumpSum piSeq n
    change (fun x ↦ weierstrassFun x + finJumpSum piSeq n x) ∈ funcBlock _
    rw [mem_funcBlock_iff,
      continuitySet_weierstrass_add_finJumpSum piSeq_inj (fun k ↦ pow_pos Real.pi_pos k),
      differentiabilitySet_weierstrass_add_jump, compl_compl]
    exact ⟨cardClass_finJumpSet_compl piSeq n, cardClass_finJumpSet piSeq hn,
      cardClass_empty, cardClass_empty_compl⟩
  · -- Row 17 (6-2): (linPoly natSeq n)^2 * (weierstrassFun + finJumpSum piSeq n)
    have hfun : repFun ⟨16, by omega⟩ n =
        fun x ↦ linPoly natSeq n x ^ 2 * (weierstrassFun x + finJumpSum piSeq n x) := by
      ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq, finJumpSum, piSeq]
    obtain ⟨hc0, hd0⟩ := continuity_and_diff_sq_mul (differentiable_linPoly natSeq n)
      (linPoly_eq_zero_iff natSeq n) (fun x _ ↦ bounded_weierstrass_add_jump n x)
    have hc : continuitySet (fun x ↦ linPoly natSeq n x ^ 2 *
        (weierstrassFun x + finJumpSum piSeq n x)) =
        (finJumpSet piSeq n \ finJumpSet natSeq n)ᶜ := by
      rw [hc0, continuitySet_weierstrass_add_finJumpSum piSeq_inj (fun k ↦ pow_pos Real.pi_pos k)]
      ext x; simp [imp_iff_not_or, or_comm]
    rw [mem_funcBlock_iff, hfun, hc, hd0, differentiabilitySet_weierstrass_add_jump,
      Set.union_empty, compl_compl]
    exact ⟨cardClass_compl_of_countable (finJumpSet_finite piSeq n).sdiff.countable,
      cardClass_finJumpSet_sdiff_natSeq hn,
      cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n⟩
  · -- Row 18 (6-3): sin(π x)^2 * (weierstrassFun + finJumpSum piSeq n)
    change (fun x ↦ Real.sin (Real.pi * x) ^ 2 *
      (weierstrassFun x + finJumpSum piSeq n x)) ∈ funcBlock _
    obtain ⟨hc0, hd0⟩ := continuity_and_diff_sq_mul (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun x _ ↦ bounded_weierstrass_add_jump n x)
    have hc : continuitySet (fun x ↦ Real.sin (Real.pi * x) ^ 2 *
        (weierstrassFun x + finJumpSum piSeq n x)) = (finJumpSet piSeq n \ intSet)ᶜ := by
      rw [hc0, continuitySet_weierstrass_add_finJumpSum piSeq_inj (fun k ↦ pow_pos Real.pi_pos k)]
      ext x; simp [imp_iff_not_or, or_comm]
    rw [mem_funcBlock_iff, hc, hd0, differentiabilitySet_weierstrass_add_jump,
      Set.union_empty, compl_compl]
    exact ⟨cardClass_compl_of_countable (finJumpSet_finite piSeq n).sdiff.countable,
      cardClass_finJumpSet_sdiff_intSet hn,
      cardClass_intSet, cardClass_compl_of_countable intSet_countable⟩
  · -- Row 19 (6-4): (weierstrassFun + finJumpSum piNegSeq n) * indicator [0, 1]
    change (fun y ↦ (weierstrassFun y + finJumpSum piNegSeq n y) *
      Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) ∈ funcBlock _
    have h0 : weierstrassFun 0 + finJumpSum piNegSeq n 0 ≠ 0 := by
      have hnot : (0 : ℝ) ∉ finJumpSet piNegSeq n := fun h ↦
        lt_irrefl (0 : ℝ) (finJumpSet_piNegSeq_subset_Ioo n h).1
      rw [finJumpSum_eq_zero_of_notMem hnot, add_zero, weierstrassFun_apply,
        Real.weierstrassCosineSeries_zero (a := 1 / 3) 21 (by norm_num)]
      norm_num
    have h1 : weierstrassFun 1 + finJumpSum piNegSeq n 1 ≠ 0 := by
      have hnot : (1 : ℝ) ∉ finJumpSet piNegSeq n := fun h ↦
        lt_irrefl (1 : ℝ) (finJumpSet_piNegSeq_subset_Ioo n h).2
      rw [finJumpSum_eq_zero_of_notMem hnot, add_zero, weierstrassFun_apply]
      have hw1 :=
        Real.weierstrassCosineSeries_int (a := 1 / 3) (b := 21) (by norm_num) (by decide) 1
      norm_num at hw1; rw [hw1]; norm_num
    have hc : continuitySet (fun y ↦ (weierstrassFun y + finJumpSum piNegSeq n y) *
        Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) = ({(0 : ℝ), 1} ∪ finJumpSet piNegSeq n)ᶜ := by
      rw [continuitySet_mul_indicator_Icc h0 h1,
        continuitySet_weierstrass_add_finJumpSum piNegSeq_inj (fun k ↦ zpow_pos Real.pi_pos _),
        ← compl_inj_iff, compl_compl]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_inter_iff,
        Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_lt, not_and, not_not]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hmid⟩
        rcases eq_or_lt_of_le hx0 with rfl | hx0'
        · exact Or.inl (Or.inl rfl)
        · rcases eq_or_lt_of_le hx1 with rfl | hx1'
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (hmid ⟨hx0', hx1'⟩)
      · rintro ((rfl | rfl) | hjump)
        · exact ⟨⟨le_rfl, zero_le_one⟩, fun h ↦ absurd h.1 (lt_irrefl 0)⟩
        · exact ⟨⟨zero_le_one, le_rfl⟩, fun h ↦ absurd h.2 (lt_irrefl 1)⟩
        · have hIoo := finJumpSet_piNegSeq_subset_Ioo n hjump
          exact ⟨⟨hIoo.1.le, hIoo.2.le⟩, fun _ ↦ hjump⟩
    have hd : differentiabilitySet (fun y ↦ (weierstrassFun y + finJumpSum piNegSeq n y) *
        Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) = (Set.Icc (0 : ℝ) 1)ᶜ := by
      rw [differentiabilitySet_mul_indicator_Icc h0 h1 (fun x _ hdx ↦ by
        have hcx : x ∈ continuitySet (fun y ↦ weierstrassFun y + finJumpSum piNegSeq n y) :=
          mem_continuitySet_iff.mpr hdx.continuousAt
        rw [continuitySet_weierstrass_add_finJumpSum piNegSeq_inj (fun k ↦ zpow_pos Real.pi_pos _),
          Set.mem_compl_iff] at hcx
        have hev : weierstrassFun =ᶠ[𝓝 x] fun y ↦ weierstrassFun y + finJumpSum piNegSeq n y := by
          filter_upwards [finJumpSum_eventuallyEq_zero hcx] with y hy; simp [hy]
        have hdw : x ∈ differentiabilitySet weierstrassFun :=
          mem_differentiabilitySet_iff.mpr ((Filter.EventuallyEq.differentiableAt_iff hev).mpr hdx)
        exact Set.eq_empty_iff_forall_notMem.mp differentiabilitySet_weierstrassFun x hdw)]
      ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_Icc]
      constructor
      · rintro (h | h) ⟨h0', h1'⟩ <;> linarith
      · intro h; by_cases hx0 : x < 0
        · exact Or.inl hx0
        · exact Or.inr (lt_of_not_ge fun hx1 ↦ h ⟨not_lt.mp hx0, hx1⟩)
    have hfin01 : ({(0 : ℝ), 1} : Set ℝ).Finite := Set.Finite.insert 0 (Set.finite_singleton 1)
    rw [mem_funcBlock_iff, hc, hd, compl_compl, compl_compl]
    exact ⟨cardClass_compl_of_countable (hfin01.union (finJumpSet_finite piNegSeq n)).countable,
      cardClass_zero_one_union_finJumpSet_piNegSeq n,
      cardClass_uncountable_of_superset (A := Set.Ioi (1 : ℝ))
        (fun x (hx : 1 < x) (hc : x ∈ Set.Icc (0 : ℝ) 1) ↦ not_le_of_gt hx hc.2)
        (cardClass_uncountable_of_Ioi 1),
      cardClass_uncountable_of_Icc zero_lt_one⟩
  · -- Row 20 (6-5): |sin(π x)| + finJumpSum piSeq n
    change (fun x ↦ |Real.sin (Real.pi * x)| + finJumpSum piSeq n x) ∈ funcBlock _
    obtain ⟨_, hd_abs⟩ := continuity_and_diff_abs_of_simpleZero
      (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun _ hx ↦ deriv_sin_pi_mul_ne_zero hx)
    obtain ⟨hc, hd⟩ := continuity_and_diff_add_finJumpSum_of_continuous
      (g := fun t ↦ |Real.sin (Real.pi * t)|) (by fun_prop)
      piSeq_inj (fun k ↦ pow_pos Real.pi_pos k) n
    rw [hd_abs, Set.sdiff_eq, ← Set.compl_union] at hd
    rw [mem_funcBlock_iff, hc, hd, compl_compl, compl_compl]
    exact ⟨cardClass_finJumpSet_compl piSeq n, cardClass_finJumpSet piSeq hn,
      cardClass_compl_of_countable (intSet_countable.union (finJumpSet_finite piSeq n).countable),
      cardClass_intSet_union_finJumpSet n⟩
  · -- Row 21 (6-6): finJumpSum piSeq n
    change finJumpSum piSeq n ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_jumpSum_only
      (fun _ hx ↦ finJumpSum_eventuallyEq_zero hx)
      (fun _ hx ↦ not_continuousAt_finJumpSum piSeq_inj (fun k ↦ pow_pos Real.pi_pos k) hx)
    rw [mem_funcBlock_iff, hc, hd, compl_compl]
    exact ⟨cardClass_finJumpSet_compl piSeq n, cardClass_finJumpSet piSeq hn,
      cardClass_finJumpSet_compl piSeq n, cardClass_finJumpSet piSeq hn⟩
  · -- Row 22 (7-1): weierstrassFun
    change weierstrassFun ∈ funcBlock _
    rw [mem_funcBlock_iff, continuitySet_weierstrassFun, differentiabilitySet_weierstrassFun]
    exact ⟨cardClass_univ, cardClass_univ_compl, cardClass_empty, cardClass_empty_compl⟩
  · -- Row 23 (7-2): (linPoly natSeq n)^2 * weierstrassFun
    have hfun : repFun ⟨22, by omega⟩ n = fun x ↦ linPoly natSeq n x ^ 2 * weierstrassFun x := by
      ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq]
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (differentiable_linPoly natSeq n)
      (linPoly_eq_zero_iff natSeq n) (fun x _ ↦ bounded_weierstrassFun x)
    rw [mem_funcBlock_iff, hfun, hc, hd, continuitySet_weierstrassFun,
      differentiabilitySet_weierstrassFun, Set.union_univ, Set.union_empty]
    exact ⟨cardClass_univ, cardClass_univ_compl,
      cardClass_finJumpSet natSeq hn, cardClass_finJumpSet_compl natSeq n⟩
  · -- Row 24 (7-3): sin(π x)^2 * weierstrassFun
    change (fun x ↦ Real.sin (Real.pi * x) ^ 2 * weierstrassFun x) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_sq_mul (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun x _ ↦ bounded_weierstrassFun x)
    rw [mem_funcBlock_iff, hc, hd, continuitySet_weierstrassFun,
      differentiabilitySet_weierstrassFun, Set.union_univ, Set.union_empty]
    exact ⟨cardClass_univ, cardClass_univ_compl,
      cardClass_intSet, cardClass_compl_of_countable intSet_countable⟩
  · -- Row 25 (7-4): cantorFun
    change cantorFun ∈ funcBlock _
    have hcantor_unc : cardClass cantorSet = .uncountable := by
      rw [cardClass_eq_uncountable_iff]; intro hcnt
      have hle : #cantorSet ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
      rw [card_cantorSet] at hle; exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
    have hcantor_compl_unc : cardClass cantorSetᶜ = .uncountable :=
      cardClass_uncountable_of_superset (A := Set.Ioi (1 : ℝ))
        (fun x (hx : 1 < x) hc ↦ not_le_of_gt hx (cantorSet_subset_unitInterval hc).2)
        (cardClass_uncountable_of_Ioi 1)
    rw [mem_funcBlock_iff, continuitySet_cantorFun, differentiabilitySet_cantorFun, compl_compl]
    exact ⟨cardClass_univ, cardClass_univ_compl, hcantor_compl_unc, hcantor_unc⟩
  · -- Row 26 (7-5): |sin(π x)|
    change (fun x ↦ |Real.sin (Real.pi * x)|) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_abs_of_simpleZero
      (h := fun t ↦ Real.sin (Real.pi * t))
      (by fun_prop) sin_pi_mul_eq_zero_iff (fun _ hx ↦ deriv_sin_pi_mul_ne_zero hx)
    rw [mem_funcBlock_iff, hc, hd, compl_compl]
    exact ⟨cardClass_univ, cardClass_univ_compl,
      cardClass_compl_of_countable intSet_countable, cardClass_intSet⟩
  · -- Row 27 (7-6): |linPoly natSeq n|
    change (fun x ↦ |linPoly natSeq n x|) ∈ funcBlock _
    obtain ⟨hc, hd⟩ := continuity_and_diff_abs_of_simpleZero (differentiable_linPoly natSeq n)
      (linPoly_eq_zero_iff natSeq n) (fun _ hx ↦ deriv_linPoly_natSeq_ne_zero hx)
    rw [mem_funcBlock_iff, hc, hd, compl_compl]
    exact ⟨cardClass_univ, cardClass_univ_compl,
      cardClass_finJumpSet_compl natSeq n, cardClass_finJumpSet natSeq hn⟩
  · -- Row 28 (7-7): id
    change id ∈ funcBlock _
    exact differentiable_mem_funcBlock_27 differentiable_id

/-- Theorem 3.3: every one of the 28 partition blocks of
$F(\mathbb{R}, \mathbb{R})$ admits a constructive representative function `repFun i 1`. -/
theorem exists_constructive_block_example (i : Fin 28) :
    ∃ f : ℝ → ℝ, f ∈ funcBlock i :=
  ⟨repFun i 1, repFun_mem_funcBlock i le_rfl⟩

/-! ### Remarks 3.5 and 3.6: Frequency of the Cantor Set and the Big Four in Table 3 -/

/-- The 5 blocks in Table 3 (`# = 7, 8, 9, 10, 25`, i.e., `i ∈ {6, 7, 8, 9, 24}`) whose
representative constructions directly involve the ternary Cantor set $C$ (Remark 3.5). -/
def cantorSetRepresentativeBlocks : Finset (Fin 28) :=
  {⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨24, by omega⟩}

/-- Remark 3.5: the ternary Cantor set $C$ appears in the representative constructions of
$5/28$ ($\approx 17.9\%$) of the blocks. -/
theorem proportion_cantorSetRepresentativeBlocks :
    (cantorSetRepresentativeBlocks.card : ℚ) / (Fintype.card (Fin 28) : ℚ) = 5 / 28 := by
  have hcard : cantorSetRepresentativeBlocks.card = 5 := by decide
  rw [hcard]; norm_num

/-- The 18 blocks in Table 3 (`i ∈ {0..5, 10..13, 15..18, 21..24}`) whose representative formulas
explicitly involve one of the Big Four functions $C, D, T, W$ (Remark 3.6). -/
def bigFourRepresentativeBlocks : Finset (Fin 28) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
   ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩,
   ⟨15, by omega⟩, ⟨16, by omega⟩, ⟨17, by omega⟩, ⟨18, by omega⟩,
   ⟨21, by omega⟩, ⟨22, by omega⟩, ⟨23, by omega⟩, ⟨24, by omega⟩}

/-- Remark 3.6 (frequency): the Big Four functions $C, D, T, W$ appear in $18/28$
($\approx 64.3\%$) of the block representatives in Table 3. -/
theorem proportion_bigFourRepresentativeBlocks :
    (bigFourRepresentativeBlocks.card : ℚ) / (Fintype.card (Fin 28) : ℚ) = 18 / 28 := by
  have hcard : bigFourRepresentativeBlocks.card = 18 := by decide
  rw [hcard]; norm_num

/-- Remark 3.6 (structural form): every representative in `bigFourRepresentativeBlocks` has the
form $x \mapsto (h_1(x) + h_2(x)) h_3(x)$ where at least one of $h_1, h_2, h_3$ is `cantorFun`,
`dirichletFun`, `thomaeFun`, or `weierstrassFun`. -/
theorem repFun_bigFour_decomposition {i : Fin 28} (hi : i ∈ bigFourRepresentativeBlocks)
    (n : ℕ) :
    ∃ h₁ h₂ h₃ : ℝ → ℝ,
      (repFun i n = fun x ↦ (h₁ x + h₂ x) * h₃ x) ∧
      ((h₁ = cantorFun ∨ h₁ = dirichletFun ∨ h₁ = thomaeFun ∨ h₁ = weierstrassFun) ∨
       (h₂ = cantorFun ∨ h₂ = dirichletFun ∨ h₂ = thomaeFun ∨ h₂ = weierstrassFun) ∨
       (h₃ = cantorFun ∨ h₃ = dirichletFun ∨ h₃ = thomaeFun ∨ h₃ = weierstrassFun)) := by
  fin_cases i <;> simp only [bigFourRepresentativeBlocks, Finset.mem_insert,
    Finset.mem_singleton] at hi
  all_goals try (exfalso; revert hi; decide)
  · exact ⟨fun _ ↦ 1, fun _ ↦ 0, dirichletFun, by ext x; simp [repFun], by simp⟩
  · exact ⟨linPoly natSeq n, fun _ ↦ 0, dirichletFun, by ext x; simp [repFun, linPoly, natSeq],
      by simp⟩
  · exact ⟨fun x ↦ linPoly natSeq n x ^ 2, fun _ ↦ 0, dirichletFun,
      by ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq], by simp⟩
  · exact ⟨fun x ↦ Real.sin (Real.pi * x), fun _ ↦ 0, dirichletFun, by ext x; simp [repFun],
      by simp⟩
  · exact ⟨fun x ↦ Real.sin (Real.pi * x) * linPoly natSeq n x, fun _ ↦ 0, dirichletFun,
      by ext x; simp [repFun, linPoly, natSeq], by simp⟩
  · exact ⟨fun x ↦ Real.sin (Real.pi * x) ^ 2, fun _ ↦ 0, dirichletFun, by ext x; simp [repFun],
      by simp⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ 0, thomaeFun, by ext x; simp [repFun], by simp⟩
  · exact ⟨fun x ↦ linPoly natSeq n x ^ 2, fun _ ↦ 0, thomaeFun,
      by ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq], by simp⟩
  · exact ⟨fun x ↦ Real.sin (Real.pi * x) ^ 2, fun _ ↦ 0, thomaeFun, by ext x; simp [repFun],
      by simp⟩
  · exact ⟨thomaeFun, fun _ ↦ 0, Set.indicator (Set.Icc (0 : ℝ) 1) 1, by ext x; simp [repFun],
      by simp⟩
  · exact ⟨weierstrassFun, finJumpSum piSeq n, fun _ ↦ 1,
      by ext x; simp [repFun, finJumpSum, piSeq], by simp⟩
  · exact ⟨weierstrassFun, finJumpSum piSeq n, fun x ↦ linPoly natSeq n x ^ 2,
      by ext x; simp [repFun, finJumpSum, piSeq, linPoly_sq_eq_prod_sq, natSeq, mul_comm], by simp⟩
  · exact ⟨weierstrassFun, finJumpSum piSeq n, fun x ↦ Real.sin (Real.pi * x) ^ 2,
      by ext x; simp [repFun, finJumpSum, piSeq, mul_comm], by simp⟩
  · exact ⟨weierstrassFun, finJumpSum piNegSeq n, Set.indicator (Set.Icc (0 : ℝ) 1) 1,
      by ext x; simp [repFun, finJumpSum, piNegSeq], by simp⟩
  · exact ⟨weierstrassFun, fun _ ↦ 0, fun _ ↦ 1, by ext x; simp [repFun], by simp⟩
  · exact ⟨fun x ↦ linPoly natSeq n x ^ 2, fun _ ↦ 0, weierstrassFun,
      by ext x; simp [repFun, linPoly_sq_eq_prod_sq, natSeq], by simp⟩
  · exact ⟨fun x ↦ Real.sin (Real.pi * x) ^ 2, fun _ ↦ 0, weierstrassFun, by ext x; simp [repFun],
      by simp⟩
  · exact ⟨cantorFun, fun _ ↦ 0, fun _ ↦ 1, by ext x; simp [repFun], by simp⟩

end Papers.arxiv_2308_06297
