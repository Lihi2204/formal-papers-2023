module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConvexity
public import PaperLib.LinearAlgebra.Matrix.IsospectralStaircase
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Estimation.Isotonic.MonotoneCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Matrix.Mul

/-!
# Probability Simplex, Monotone and Majorization Cones, Ordered Risk, and Distortion Risk

Core geometric and algebraic structures for ordered risk minimization (`arXiv:2303.09196`), built
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Convexity.StdSimplex`,
`ProbabilityTheory.IsProbDist`, `Convex.IsPermInvariant`, `ProbabilityTheory.monotoneCone`,
`TauCeti.MajorizedBy`, `Optimization.polarCone`, `TauCeti.orderStatistic`,
`Matrix.permutohedron`, and `ProbabilityTheory.discreteOrderSRM`):

- Probability simplex `simplex n` and permutation invariance `Convex.IsPermInvariant`.
- Monotone cone `monotoneCone n`, majorization cone `majorizationCone n`,
  equivalence with `TauCeti.MajorizedBy`, polar cone `polarCone` bridged to
  `Optimization.polarCone`, bipolar duality `polarCone_polarCone`, and
  `polarCone_monotoneCone_eq_majorizationCone`.
- Extended-real ordered risk `orderedRisk A x`, its robust (`simplex`) and sample-average
  (`{barycenter}`) endpoints, invariance under addition of `majorizationCone n` on monotone
  vectors, and permutation invariance under `Convex.IsPermInvariant A`.
- Representation of `ProbabilityTheory.discreteOrderSRM μ x` as the support function of
  `Matrix.permutohedron μ` when `μ ∈ monotoneCone n`, and characterization of
  convexity of `ProbabilityTheory.discreteOrderSRM μ` on `Fin n → ℝ` as
  `μ ∈ monotoneCone n`.

## Source correspondence

- `content/intro.tex`, Notation (lines 43–52) and Section `\label{sec:problem}` (lines 75–82):
  `simplex`, `Convex.IsPermInvariant`, `monotoneCone`, `polarCone`,
  `orderedRisk`, `orderedRisk_simplex`, `orderedRisk_singleton_barycenter`.
- `content/statistics.tex`, `\label{eq:majorization-cone}` (line 48) and proof steps of
  `\label{prop:mean-bound-main}` (lines 84–95): `majorizationCone`,
  `incSort_sub_mem_majorizationCone_iff_majorizedBy`, `orderedRisk_add_majorizationCone`,
  `orderedRisk_comp_perm`.
- `content/preliminaries.tex`, Appendix A, Lemma `\label{prop:dual-monotone-cone}` (lines 8–32):
  `polarCone_monotoneCone_eq_majorizationCone`, `polarCone_majorizationCone_eq_monotoneCone`.
- `content/statistics.tex`, Section `\label{sec:calibration}`, proof step of
  `\label{cor:simple-distortion}` (lines 287–288) and distortion-risk convexity characterization
  (lines 301–302): `discreteOrderSRM_eq_sSup_permutohedron`, `convexOn_discreteOrderSRM_iff`.
-/

@[expose] public section

noncomputable section

open Convexity Finset Function Set
open scoped Matrix Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Probability simplex and permutation invariance -/

section SimplexAndPerm

/-- The standard probability simplex $\Delta^n = \{\mu \in \mathbb{R}^n : \mu_i \ge 0,\;
\sum_{i=1}^n \mu_i = 1\}$, realized as the weight-vector range of `Convexity.StdSimplex`. -/
public abbrev simplex (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun p : Convexity.StdSimplex ℝ (Fin n) ↦ (p.weights : Fin n → ℝ))

/-- Definitional unfolding of `simplex` in coordinates. -/
lemma simplex_def (n : ℕ) :
    simplex n = {μ : Fin n → ℝ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1} := by
  ext μ
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Membership characterization of `simplex`. -/
lemma mem_simplex_iff {n : ℕ} {μ : Fin n → ℝ} :
    μ ∈ simplex n ↔ (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Equivalence between membership in `simplex n` and `ProbabilityTheory.IsProbDist`. -/
lemma mem_simplex_iff_isProbDist {n : ℕ} {μ : Fin n → ℝ} :
    μ ∈ simplex n ↔ ProbabilityTheory.IsProbDist μ :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.symm

/-- Equivalence between `simplex n` and the image of `Convexity.StdSimplex ℝ (Fin n)`. -/
theorem simplex_eq_range_stdSimplex (n : ℕ) :
    simplex n = Set.range (fun p : StdSimplex ℝ (Fin n) ↦ (p.weights : Fin n → ℝ)) :=
  rfl

/-- `simplex n` is closed in `Fin n → ℝ`. -/
theorem isClosed_simplex (n : ℕ) : IsClosed (simplex n) :=
  (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin n)).isClosed_range

/-- `simplex n` is compact in `Fin n → ℝ`. -/
theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous

/-- `simplex n` is convex. -/
theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin n)

/-- Every coordinate of a vector in `simplex n` lies in `[0, 1]`. -/
lemma mem_Icc_of_mem_simplex {n : ℕ} {μ : Fin n → ℝ} (hμ : μ ∈ simplex n) (i : Fin n) :
    μ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_simplex_iff] at hμ
  exact ⟨hμ.1 i, hμ.2 ▸ Finset.single_le_sum (fun j _ ↦ hμ.1 j) (Finset.mem_univ i)⟩

/-- For positive `n`, the uniform barycenter `i ↦ (n : ℝ)⁻¹` lies in `simplex n`. -/
theorem barycenter_mem_simplex {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ simplex n := by
  rw [mem_simplex_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n), ?_⟩
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Every standard basis vector `Pi.single i 1` lies in `simplex n`. -/
theorem single_mem_simplex {n : ℕ} (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ simplex n := by
  classical
  rw [mem_simplex_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The probability simplex `simplex n` is permutation invariant. -/
theorem isPermInvariant_simplex (n : ℕ) : Convex.IsPermInvariant (simplex n) := by
  rw [Convex.isPermInvariant_def]
  intro μ hμ σ
  rw [mem_simplex_iff] at hμ ⊢
  refine ⟨fun i ↦ hμ.1 (σ i), ?_⟩
  simpa only [Function.comp_apply, Equiv.sum_comp] using hμ.2

/-- The permutohedron `Matrix.permutohedron μ` is permutation invariant. -/
theorem isPermInvariant_permutohedron {n : ℕ} (μ : Fin n → ℝ) :
    Convex.IsPermInvariant (Matrix.permutohedron μ) := by
  rw [Convex.isPermInvariant_def]
  intro ν hν σ
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ v ∘ σ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change ν ∈ L ⁻¹' Matrix.permutohedron μ
  rw [Matrix.permutohedron_def]
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage L) hν
  rintro _ ⟨τ, rfl⟩
  exact subset_convexHull ℝ _ ⟨τ * σ, rfl⟩

end SimplexAndPerm

/-! ### Majorization cone, `TauCeti.MajorizedBy` bridge, and polar cone duality -/

section Cones

/-- The monotone cone $\mathbb{R}^n_\uparrow = \{x \in \mathbb{R}^n : x_1 \le x_2 \le \dots \le
x_n\}$. -/
def monotoneCone (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone x}

/-- Definitional unfolding of `monotoneCone`. -/
lemma monotoneCone_def (n : ℕ) :
    monotoneCone n = {x : Fin n → ℝ | Monotone x} :=
  rfl

/-- Membership characterization of `monotoneCone`. -/
lemma mem_monotoneCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ monotoneCone n ↔ Monotone x :=
  Iff.rfl

/-- `monotoneCone n` is nonempty. -/
lemma nonempty_monotoneCone (n : ℕ) : (monotoneCone n).Nonempty :=
  ⟨0, fun _ _ _ ↦ le_rfl⟩

/-- `monotoneCone n` is closed in `Fin n → ℝ`. -/
theorem isClosed_monotoneCone (n : ℕ) : IsClosed (monotoneCone n) := by
  have heq : monotoneCone n = ⋂ (i : Fin n) (j : Fin n),
      if i ≤ j then {x : Fin n → ℝ | x i ≤ x j} else Set.univ := by
    ext x
    simp only [mem_monotoneCone_iff, Set.mem_iInter]
    constructor
    · intro hx i j
      split_ifs with hij
      · exact hx hij
      · exact Set.mem_univ x
    · intro hx i j hij
      have h := hx i j
      simpa [hij] using h
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  split_ifs
  · exact isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_univ

/-- `monotoneCone n` is convex. -/
theorem convex_monotoneCone (n : ℕ) : Convex ℝ (monotoneCone n) := by
  intro x hx y hy a b ha hb _ i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hb)

/-- `monotoneCone n` is closed under nonnegative scalar multiplication. -/
lemma smul_mem_monotoneCone {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ monotoneCone n) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ monotoneCone n := fun _ _ hij ↦
  mul_le_mul_of_nonneg_left (hx hij) hc

/-- The majorization cone $\mathcal{M}^n = \{x \in \mathbb{R}^n : \forall k,\,
\sum_{j \le k} x_j \ge 0 \text{ and } \sum_{j=1}^n x_j = 0\}$. -/
def majorizationCone (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ k : Fin n, 0 ≤ ∑ j ∈ Finset.Iic k, x j) ∧ ∑ j : Fin n, x j = 0}

/-- Definitional unfolding of `majorizationCone`. -/
lemma majorizationCone_def (n : ℕ) :
    majorizationCone n =
      {x : Fin n → ℝ | (∀ k : Fin n, 0 ≤ ∑ j ∈ Finset.Iic k, x j) ∧ ∑ j : Fin n, x j = 0} :=
  rfl

/-- Membership characterization of `majorizationCone`. -/
lemma mem_majorizationCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ majorizationCone n ↔
      (∀ k : Fin n, 0 ≤ ∑ j ∈ Finset.Iic k, x j) ∧ ∑ j : Fin n, x j = 0 :=
  Iff.rfl

/-- On `Fin (m + 1) → ℝ`, checking prefix nonnegativity at the first `m` indices (`k.castSucc`)
together with total sum zero is equivalent to `x ∈ majorizationCone (m + 1)`. -/
theorem mem_majorizationCone_succ_iff {m : ℕ} {x : Fin (m + 1) → ℝ} :
    x ∈ majorizationCone (m + 1) ↔
      (∀ k : Fin m, 0 ≤ ∑ j ∈ Finset.Iic k.castSucc, x j) ∧ ∑ j : Fin (m + 1), x j = 0 := by
  refine ⟨fun hx ↦ ⟨fun k ↦ hx.1 k.castSucc, hx.2⟩, fun ⟨hk, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  induction i using Fin.lastCases with
  | last =>
    have huniv : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
    rw [huniv, hsum]
  | cast k => exact hk k

/-- `majorizationCone n` is convex. -/
theorem convex_majorizationCone (n : ℕ) : Convex ℝ (majorizationCone n) := by
  intro x hx y hy a b ha hb _
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]

/-- `majorizationCone n` is closed in `Fin n → ℝ`. -/
theorem isClosed_majorizationCone (n : ℕ) : IsClosed (majorizationCone n) := by
  have heq : majorizationCone n =
      (⋂ k : Fin n, {x : Fin n → ℝ | 0 ≤ ∑ j ∈ Finset.Iic k, x j}) ∩
        {x : Fin n → ℝ | ∑ j : Fin n, x j = 0} := by ext x; simp [mem_majorizationCone_iff]
  rw [heq]
  exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Zero belongs to `majorizationCone n`. -/
@[simp]
lemma zero_mem_majorizationCone (n : ℕ) : (0 : Fin n → ℝ) ∈ majorizationCone n := by
  simp [majorizationCone]

/-- `majorizationCone n` is closed under vector addition. -/
lemma add_mem_majorizationCone {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ majorizationCone n) (hy : y ∈ majorizationCone n) :
    x + y ∈ majorizationCone n := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa [Finset.sum_add_distrib] using add_nonneg (hx.1 k) (hy.1 k)
  · simpa [Finset.sum_add_distrib] using congrArg₂ (· + ·) hx.2 hy.2

/-- `majorizationCone n` is closed under nonnegative scalar multiplication. -/
lemma smul_mem_majorizationCone {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ majorizationCone n) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ majorizationCone n := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa [Finset.mul_sum] using mul_nonneg hc (hx.1 k)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2, mul_zero]

/-- **Majorization cone bridge**: `TauCeti.incSort μ - TauCeti.incSort ν ∈ majorizationCone n`
if and only if `μ` is majorized by `ν` (`TauCeti.MajorizedBy μ ν`). -/
theorem incSort_sub_mem_majorizationCone_iff_majorizedBy {n : ℕ} (μ ν : Fin n → ℝ) :
    TauCeti.incSort μ - TauCeti.incSort ν ∈ majorizationCone n ↔ TauCeti.MajorizedBy μ ν := by
  rw [mem_majorizationCone_iff, TauCeti.majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq,
    TauCeti.weaklySupermajorizedBy_iff_forall_fin]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_nonneg, sub_eq_zero,
    TauCeti.sum_incSort]

/-- For monotone vectors `μ, ν : Fin n → ℝ`, `μ - ν ∈ majorizationCone n` if and only if
`TauCeti.MajorizedBy μ ν`. -/
theorem sub_mem_majorizationCone_iff_majorizedBy_of_monotone {n : ℕ} {μ ν : Fin n → ℝ}
    (hμ : Monotone μ) (hν : Monotone ν) :
    μ - ν ∈ majorizationCone n ↔ TauCeti.MajorizedBy μ ν := by
  have h1 : μ - ν = TauCeti.incSort μ - TauCeti.incSort ν := by
    rw [TauCeti.incSort_eq_self_of_monotone hμ, TauCeti.incSort_eq_self_of_monotone hν]
  rw [h1]
  exact incSort_sub_mem_majorizationCone_iff_majorizedBy μ ν

/-- Polar cone $\mathcal{K}^\circ = \{y \in \mathbb{R}^n : \forall x \in \mathcal{K},\;
\langle x, y \rangle \le 0\}$ in coordinate space `Fin n → ℝ`, defined via
`Optimization.polarCone` on `EuclideanSpace ℝ (Fin n)`. -/
public abbrev polarCone {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (WithLp.toLp 2) ⁻¹' Optimization.polarCone ((WithLp.toLp 2) '' K)

/-- Membership characterization of `polarCone`. -/
lemma mem_polarCone_iff {n : ℕ} {K : Set (Fin n → ℝ)} {y : Fin n → ℝ} :
    y ∈ polarCone K ↔ ∀ x ∈ K, x ⬝ᵥ y ≤ 0 := by
  simp only [Set.mem_preimage, Optimization.mem_polarCone_iff, Set.forall_mem_image,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Definitional unfolding of `polarCone`. -/
lemma polarCone_def {n : ℕ} (K : Set (Fin n → ℝ)) :
    polarCone K = {y : Fin n → ℝ | ∀ x ∈ K, x ⬝ᵥ y ≤ 0} := by
  ext y
  exact mem_polarCone_iff

private lemma lpImage_isClosed {n : ℕ} {S : Set (Fin n → ℝ)} (hcl : IsClosed S) :
    IsClosed (WithLp.toLp 2 '' S) := by
  have heq : WithLp.toLp 2 '' S = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' S := by
    ext x
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩
  exact heq ▸ hcl.preimage (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)

private lemma lpImage_convex {n : ℕ} {S : Set (Fin n → ℝ)} (hconv : Convex ℝ S) :
    Convex ℝ (WithLp.toLp 2 '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hconv hx hy ha hb hab, rfl⟩

/-- **Bipolar cone theorem** on `Fin n → ℝ`: for any nonempty closed convex cone `K ⊆ ℝⁿ`,
`(Kᵒ)ᵒ = K`, bridged from `Optimization.polarCone_polarCone`. -/
theorem polarCone_polarCone {n : ℕ} {K : Set (Fin n → ℝ)}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) :
    polarCone (polarCone K) = K := by
  have himg : (WithLp.toLp 2) '' polarCone K =
      Optimization.polarCone ((WithLp.toLp 2) '' K) := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
    intro u hu
    exact ⟨WithLp.ofLp u, hu, rfl⟩
  have hcone' : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ (WithLp.toLp 2) '' K, c • u ∈ (WithLp.toLp 2) '' K := by
    rintro c hc _ ⟨u, hu, rfl⟩
    exact ⟨c • u, hcone c hc u hu, rfl⟩
  rw [polarCone, himg, Optimization.polarCone_polarCone (hne.image _) (lpImage_isClosed hclosed)
    (lpImage_convex hconv) hcone']
  exact Set.preimage_image_eq K (fun _ _ h ↦ congrArg WithLp.ofLp h)

private lemma sum_Iic_diff_eq_dot {m : ℕ} (lam : Fin m → ℝ) (x : Fin (m + 1) → ℝ) :
    (∑ k : Fin m, lam k * (x k.castSucc - x k.succ)) =
      x ⬝ᵥ (fun j : Fin (m + 1) ↦
        (if h : j.1 < m then lam ⟨j.1, h⟩ else 0) -
          if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0) := by
  have hsplit : (∑ k : Fin m, lam k * (x k.castSucc - x k.succ)) =
      (∑ k : Fin m, x k.castSucc * lam k) - ∑ k : Fin m, x k.succ * lam k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 : (∑ j : Fin (m + 1), x j * if h : j.1 < m then lam ⟨j.1, h⟩ else 0) =
      ∑ k : Fin m, x k.castSucc * lam k := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : (∑ j : Fin (m + 1), x j * if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0) =
      ∑ k : Fin m, x k.succ * lam k := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hsplit, ← h1, ← h2]
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_Iic_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (r : Fin m) :
    (∑ j ∈ Finset.Iic r.succ, f j) = f r.succ + ∑ j ∈ Finset.Iic r.castSucc, f j := by
  have hset : Finset.Iic r.succ = insert r.succ (Finset.Iic r.castSucc) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hnot : r.succ ∉ Finset.Iic r.castSucc := by simp [Fin.le_iff_val_le_val]
  rw [hset, Finset.sum_insert hnot]

private lemma sum_Iic_diff_apply {m : ℕ} (lam : Fin m → ℝ) (k : Fin m) :
    (∑ j ∈ Finset.Iic k.castSucc,
      ((if h : j.1 < m then lam ⟨j.1, h⟩ else 0) -
        if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0)) = lam k := by
  have hsum : ∀ i ≤ k.castSucc,
      (∑ j ∈ Finset.Iic i,
        ((if h : j.1 < m then lam ⟨j.1, h⟩ else 0) -
          if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0)) =
        if h : i.1 < m then lam ⟨i.1, h⟩ else 0 := by
    intro i hi
    induction i using Fin.induction with
    | zero =>
      have h0 : (Finset.Iic (0 : Fin (m + 1))) = {0} := by ext j; simp
      rw [h0, Finset.sum_singleton]; simp
    | succ r ih =>
      rw [sum_Iic_succ, ih ((Fin.castSucc_lt_succ).le.trans hi)]
      have heq : (⟨r.succ.1 - 1, by simp⟩ : Fin m) = ⟨r.1, r.2⟩ := by ext; simp
      split_ifs <;> simp_all
  simpa [k.2] using hsum k.castSucc le_rfl

private lemma sum_univ_diff_eq_zero {m : ℕ} (lam : Fin m → ℝ) :
    (∑ j : Fin (m + 1),
      ((if h : j.1 < m then lam ⟨j.1, h⟩ else 0) -
        if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0)) = 0 := by
  have h := sum_Iic_diff_eq_dot lam (fun _ ↦ 1)
  simp only [sub_self, mul_zero, Finset.sum_const_zero, dotProduct, one_mul] at h
  exact h.symm

/-- **Appendix A (`prop:dual-monotone-cone`)**: the polar cone of the monotone cone
`monotoneCone n` equals the majorization cone `majorizationCone n`. -/
theorem polarCone_monotoneCone_eq_majorizationCone (n : ℕ) :
    polarCone (monotoneCone n) = majorizationCone n := by
  cases n with
  | zero =>
    ext y
    simp only [mem_polarCone_iff, mem_majorizationCone_iff, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact ⟨fun _ ↦ ⟨fun k ↦ Fin.elim0 k, trivial⟩, fun _ x _ ↦ by simp⟩
  | succ m =>
    let M : Matrix (Fin m) (Fin (m + 1)) ℝ := Matrix.of fun k j ↦
      if j = k.castSucc then 1 else if j = k.succ then -1 else 0
    have hM_mul (x : Fin (m + 1) → ℝ) (k : Fin m) :
        (M *ᵥ x) k = x k.castSucc - x k.succ := by
      have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, neg_mul,
        zero_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.castSucc),
        ← Finset.add_sum_erase (Finset.univ.erase k.castSucc) _
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      have hrest : (∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
          if j = k.castSucc then x j else if j = k.succ then -x j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp only [Finset.mem_erase] at hj
          simp [hj.1, hj.2.1]
      simp [hne, hrest, sub_eq_add_neg]
    have hM_le (x : Fin (m + 1) → ℝ) :
        x ∈ monotoneCone (m + 1) ↔ M *ᵥ x ≤ 0 := by
      rw [mem_monotoneCone_iff, Fin.monotone_iff_le_succ]
      simp only [Pi.le_def, Pi.zero_apply, hM_mul, sub_nonpos]
    have hM_tr (lam : Fin m → ℝ) (j : Fin (m + 1)) :
        (Mᵀ *ᵥ lam) j =
          (if h : j.1 < m then lam ⟨j.1, h⟩ else 0) -
            if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0 := by
      have hdot : ∀ x : Fin (m + 1) → ℝ, x ⬝ᵥ (Mᵀ *ᵥ lam) =
          x ⬝ᵥ (fun j : Fin (m + 1) ↦
            (if h : j.1 < m then lam ⟨j.1, h⟩ else 0) -
              if h : 0 < j.1 then lam ⟨j.1 - 1, by omega⟩ else 0) := fun x ↦ by
        rw [← sum_Iic_diff_eq_dot lam x]
        calc x ⬝ᵥ (Mᵀ *ᵥ lam)
            = lam ⬝ᵥ (M *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          _ = ∑ k : Fin m, lam k * (x k.castSucc - x k.succ) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hM_mul]
      simpa only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using hdot (Pi.single j 1)
    ext y
    rw [mem_polarCone_iff]
    have hiff : (∀ x : Fin (m + 1) → ℝ, x ∈ monotoneCone (m + 1) → x ⬝ᵥ y ≤ 0) ↔
        (∀ x : Fin (m + 1) → ℝ, M *ᵥ x ≤ 0 → y ⬝ᵥ x ≤ 0) :=
      forall_congr' fun x ↦ by rw [hM_le x, dotProduct_comm]
    rw [hiff, ← M.farkas_homogeneous y, mem_majorizationCone_succ_iff]
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      refine ⟨fun k ↦ ?_, ?_⟩
      · simp_rw [hM_tr, sum_Iic_diff_apply]; exact hlam k
      · simp_rw [hM_tr, sum_univ_diff_eq_zero]
    · rintro ⟨hk, hsum⟩
      refine ⟨fun k ↦ ∑ j ∈ Finset.Iic k.castSucc, y j, hk, ?_⟩
      ext i
      rw [hM_tr]
      induction i using Fin.induction with
      | zero =>
        by_cases hlt : (0 : Fin (m + 1)).1 < m
        · have hIic : Finset.Iic (0 : Fin (m + 1)) = {0} := by
            ext r; simp only [Finset.mem_Iic, Finset.mem_singleton]; exact Fin.le_zero_iff
          have hcast : (⟨(0 : Fin (m + 1)).1, hlt⟩ : Fin m).castSucc = 0 := by ext; simp
          simp only [hlt, ↓reduceDIte, hcast, hIic, Finset.sum_singleton]
          simp
        · have hm0 : m = 0 := by simpa using hlt
          subst hm0; simpa using hsum.symm
      | succ r _ =>
        have hpos : 0 < r.succ.1 := by simp
        have hprev : (⟨r.succ.1 - 1, by simp⟩ : Fin m).castSucc = r.castSucc := by ext; simp
        simp only [hpos, ↓reduceDIte, hprev]
        by_cases hlt : r.succ.1 < m
        · have hcast : (⟨r.succ.1, hlt⟩ : Fin m).castSucc = r.succ := by ext; rfl
          simp only [hlt, ↓reduceDIte, hcast, sum_Iic_succ]
          ring
        · have hrlast : r.succ = Fin.last m := Fin.ext (by simp at hlt ⊢; omega)
          have huniv : Finset.univ = insert (Fin.last m) (Finset.Iic r.castSucc) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iic,
              Fin.le_iff_val_le_val, Fin.val_castSucc, true_iff, Fin.ext_iff, Fin.val_last]
            have := congrArg Fin.val hrlast; simp at this; omega
          have hnot : Fin.last m ∉ Finset.Iic r.castSucc := by
            simp [Finset.mem_Iic, Fin.le_iff_val_le_val, r.2]
          simp only [hlt, ↓reduceDIte]
          have hs := hsum; rw [huniv, Finset.sum_insert hnot] at hs; rw [hrlast]; linarith

/-- **Polar of the majorization cone**: `(ℳⁿ)ᵒ = ℝⁿ_↑`. -/
theorem polarCone_majorizationCone_eq_monotoneCone (n : ℕ) :
    polarCone (majorizationCone n) = monotoneCone n := by
  rw [← polarCone_monotoneCone_eq_majorizationCone n]
  exact polarCone_polarCone (nonempty_monotoneCone n)
    (isClosed_monotoneCone n) (convex_monotoneCone n)
    (fun _ hc _ hu ↦ smul_mem_monotoneCone hu hc)

end Cones

/-! ### Ordered risk and distortion risk -/

section OrderedAndDistortionRisk

/-- The extended-real **ordered risk** proxy cost $\sup_{\mu \in \mathcal{A}} \langle \mu, x
\rangle$ (`EReal` protects against empty $\mathcal{A}$ returning `0`). -/
def orderedRisk {n : ℕ} (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) : EReal :=
  ⨆ μ ∈ A, ((μ ⬝ᵥ x : ℝ) : EReal)

/-- Definitional unfolding of `orderedRisk`. -/
lemma orderedRisk_def {n : ℕ} (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    orderedRisk A x = ⨆ μ ∈ A, ((μ ⬝ᵥ x : ℝ) : EReal) :=
  rfl

/-- Guarded real-valued ordered risk on a nonempty bounded ambiguity set `A`. -/
def orderedRiskReal {n : ℕ} (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun μ ↦ μ ⬝ᵥ x) '' A)

/-- Definitional unfolding of `orderedRiskReal`. -/
lemma orderedRiskReal_def {n : ℕ} (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    orderedRiskReal A x = sSup ((fun μ ↦ μ ⬝ᵥ x) '' A) :=
  rfl

/-- On any nonempty bounded set `A ⊆ Fin n → ℝ`, `orderedRisk A x` equals `(orderedRiskReal A x :
EReal)`. -/
theorem orderedRisk_eq_coe_orderedRiskReal {n : ℕ} {A : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hAne : A.Nonempty) (hAbdd : BddAbove ((fun μ ↦ μ ⬝ᵥ x) '' A)) :
    orderedRisk A x = (orderedRiskReal A x : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ EReal.coe_le_coe_iff.mpr (le_csSup hAbdd ⟨μ, hμ, rfl⟩)
  · obtain ⟨μ₀, hμ₀⟩ := hAne
    have hbot : orderedRisk A x ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le μ₀ hμ₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hAbdd
    have htop : orderedRisk A x ≠ ⊤ := by
      have hle : orderedRisk A x ≤ (B : EReal) :=
        iSup₂_le fun μ hμ ↦ EReal.coe_le_coe_iff.mpr (hB ⟨μ, hμ, rfl⟩)
      exact (lt_of_le_of_lt hle (EReal.coe_lt_top B)).ne
    have hm : ((orderedRisk A x).toReal : EReal) = orderedRisk A x := EReal.coe_toReal htop hbot
    rw [← hm, orderedRiskReal_def]
    refine EReal.coe_le_coe_iff.mpr (csSup_le ⟨μ₀ ⬝ᵥ x, μ₀, hμ₀, rfl⟩ ?_)
    rintro _ ⟨μ, hμ, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le μ hμ le_rfl).trans_eq hm.symm)

/-- On any `A ⊆ simplex n`, `(fun μ ↦ μ ⬝ᵥ x) '' A` is bounded above. -/
theorem bddAbove_dotProduct_of_subset_simplex {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ simplex n) (x : Fin n → ℝ) :
    BddAbove ((fun μ ↦ μ ⬝ᵥ x) '' A) := by
  refine ⟨∑ i : Fin n, |x i|, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := mem_Icc_of_mem_simplex (hA hμ) i
  calc μ i * x i ≤ μ i * |x i| := mul_le_mul_of_nonneg_left (le_abs_self _) hi.1
    _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right hi.2 (abs_nonneg _)
    _ = |x i| := one_mul _

/-- For `A = simplex (m + 1)`, `orderedRisk (simplex (m + 1)) x` recovers the robust maximum cost
$\max_i x_i$. -/
theorem orderedRisk_simplex {m : ℕ} (x : Fin (m + 1) → ℝ) :
    orderedRisk (simplex (m + 1)) x =
      ((Finset.univ.sup' Finset.univ_nonempty x : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_simplex_iff] at hμ
    calc μ ⬝ᵥ x = ∑ i : Fin (m + 1), μ i * x i := rfl
      _ ≤ ∑ i : Fin (m + 1), μ i * Finset.univ.sup' Finset.univ_nonempty x :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) (hμ.1 i)
      _ = Finset.univ.sup' Finset.univ_nonempty x := by
          rw [← Finset.sum_mul, hμ.2, one_mul]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    refine le_iSup₂_of_le (Pi.single i₀ (1 : ℝ)) (single_mem_simplex i₀) ?_
    classical
    simp [hi₀]

/-- For the singleton ambiguity set `{barycenter}`, `orderedRisk` recovers the uniform sample
average $\frac{1}{n} \sum_{i=1}^n x_i$. -/
theorem orderedRisk_singleton_barycenter (n : ℕ) (x : Fin n → ℝ) :
    orderedRisk {fun _ : Fin n ↦ (n : ℝ)⁻¹} x =
      (((n : ℝ)⁻¹ * ∑ i : Fin n, x i : ℝ) : EReal) := by
  simp [orderedRisk_def, dotProduct, Finset.mul_sum]

/-- When `x ∈ monotoneCone n`, replacing `A` by `A + majorizationCone n` leaves
`orderedRisk` unchanged. -/
theorem orderedRisk_add_majorizationCone {n : ℕ} (A : Set (Fin n → ℝ)) {x : Fin n → ℝ}
    (hx : x ∈ monotoneCone n) :
    orderedRisk (A + majorizationCone n) x = orderedRisk A x := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨μ, hμ, s, hs, rfl⟩
    have hdot : (μ + s) ⬝ᵥ x ≤ μ ⬝ᵥ x := by
      have hs_polar : s ∈ polarCone (monotoneCone n) := by
        rwa [polarCone_monotoneCone_eq_majorizationCone]
      have hsx : s ⬝ᵥ x ≤ 0 := by
        rw [dotProduct_comm]
        exact mem_polarCone_iff.mp hs_polar x hx
      rw [add_dotProduct]
      linarith
    exact (EReal.coe_le_coe_iff.mpr hdot).trans (le_iSup₂_of_le μ hμ le_rfl)
  · refine iSup₂_le fun μ hμ ↦ ?_
    refine le_iSup₂_of_le (μ + 0) ⟨μ, hμ, 0, zero_mem_majorizationCone n, rfl⟩ ?_
    simp

/-- When `A` is permutation invariant, `orderedRisk A` is invariant under coordinate permutations
of `x`. -/
theorem orderedRisk_comp_perm {n : ℕ} {A : Set (Fin n → ℝ)} (hA : Convex.IsPermInvariant A)
    (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderedRisk A (x ∘ σ) = orderedRisk A x := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ le_iSup₂_of_le (μ ∘ σ.symm) (hA.comp_perm hμ σ.symm) ?_
    have hdot : μ ⬝ᵥ (x ∘ σ) = (μ ∘ σ.symm) ⬝ᵥ x :=
      Fintype.sum_equiv σ (fun i ↦ μ i * x (σ i)) (fun j ↦ μ (σ.symm j) * x j) fun i ↦ by simp
    rw [hdot]
  · refine iSup₂_le fun μ hμ ↦ le_iSup₂_of_le (μ ∘ σ) (hA.comp_perm hμ σ) ?_
    have hdot : μ ⬝ᵥ x = (μ ∘ σ) ⬝ᵥ (x ∘ σ) :=
      (Fintype.sum_equiv σ (fun i ↦ μ (σ i) * x (σ i)) (fun j ↦ μ j * x j) fun _ ↦ rfl).symm
    rw [hdot]

private lemma dotProduct_le_discreteOrderSRM_of_mem_permutohedron {m : ℕ} {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ monotoneCone (m + 1)) (x : Fin (m + 1) → ℝ) :
    ∀ ν ∈ Matrix.permutohedron μ, ν ⬝ᵥ x ≤ ProbabilityTheory.discreteOrderSRM μ x := by
  let τ : Equiv.Perm (Fin (m + 1)) := Tuple.sort x
  have hmono_sort : Monotone (x ∘ τ) := Tuple.monotone_sort x
  let S : Set (Fin (m + 1) → ℝ) :=
    {ν | ν ⬝ᵥ x ≤ ProbabilityTheory.discreteOrderSRM μ x}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v) ⬝ᵥ x ≤ ProbabilityTheory.discreteOrderSRM μ x
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc a * (u ⬝ᵥ x) + b * (v ⬝ᵥ x)
        ≤ a * ProbabilityTheory.discreteOrderSRM μ x +
            b * ProbabilityTheory.discreteOrderSRM μ x :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = ProbabilityTheory.discreteOrderSRM μ x := by rw [← add_mul, hab, one_mul]
  intro ν hν
  refine convexHull_min ?_ hS_conv hν
  rintro _ ⟨σ, rfl⟩
  change (μ ∘ σ) ⬝ᵥ x ≤ ProbabilityTheory.discreteOrderSRM μ x
  have hmono_rearr : Monovary μ (x ∘ τ) := fun i j hij ↦
    (mem_monotoneCone_iff.mp hμ) ((hmono_sort.reflect_lt hij).le)
  have hsum_eq : (μ ∘ σ) ⬝ᵥ x = ∑ i : Fin (m + 1), μ i * (x ∘ τ) ((τ.symm * σ.symm) i) := by
    simp only [dotProduct, Function.comp_apply]
    calc ∑ j : Fin (m + 1), μ (σ j) * x j
        = ∑ i : Fin (m + 1), μ i * x (σ.symm i) :=
          Fintype.sum_equiv σ (fun j ↦ μ (σ j) * x j) (fun i ↦ μ i * x (σ.symm i))
            fun j ↦ by simp
      _ = ∑ i : Fin (m + 1), μ i * x (τ ((τ.symm * σ.symm) i)) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.Perm.mul_apply]
  have hrhs : ProbabilityTheory.discreteOrderSRM μ x = ∑ i : Fin (m + 1), μ i * (x ∘ τ) i := by
    simp only [ProbabilityTheory.discreteOrderSRM_apply, TauCeti.orderStatistic_def,
      Function.comp_apply, τ]
  rw [hsum_eq, hrhs]
  simpa only [smul_eq_mul] using
    hmono_rearr.sum_smul_comp_perm_le_sum_smul (σ := τ.symm * σ.symm)

private lemma bddAbove_dotProduct_of_mem_permutohedron {m : ℕ} {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ monotoneCone (m + 1)) (x : Fin (m + 1) → ℝ) :
    BddAbove ((fun ν ↦ ν ⬝ᵥ x) '' Matrix.permutohedron μ) :=
  ⟨ProbabilityTheory.discreteOrderSRM μ x, by
    rintro _ ⟨ν, hν, rfl⟩; exact dotProduct_le_discreteOrderSRM_of_mem_permutohedron hμ x ν hν⟩

/-- For `μ ∈ monotoneCone (m + 1)`, the discrete order-statistic spectral risk
measure $\sum_{i=1}^n \mu_i x_{(i)}$ equals the support function of the permutohedron
`Matrix.permutohedron μ`. -/
theorem discreteOrderSRM_eq_sSup_permutohedron {m : ℕ} {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ monotoneCone (m + 1)) (x : Fin (m + 1) → ℝ) :
    ProbabilityTheory.discreteOrderSRM μ x =
      sSup ((fun ν ↦ ν ⬝ᵥ x) '' Matrix.permutohedron μ) := by
  let τ : Equiv.Perm (Fin (m + 1)) := Tuple.sort x
  have horder : ProbabilityTheory.discreteOrderSRM μ x = (μ ∘ τ.symm) ⬝ᵥ x := by
    rw [ProbabilityTheory.discreteOrderSRM_apply]
    simp only [TauCeti.orderStatistic_def, dotProduct, Function.comp_apply]
    exact Fintype.sum_equiv τ (fun k ↦ μ k * x (τ k)) (fun i ↦ μ (τ.symm i) * x i)
      fun k ↦ by simp
  have hmem : μ ∘ τ.symm ∈ Matrix.permutohedron μ := subset_convexHull ℝ _ ⟨τ.symm, rfl⟩
  refine le_antisymm ?_ ?_
  · exact le_csSup (bddAbove_dotProduct_of_mem_permutohedron hμ x) ⟨μ ∘ τ.symm, hmem, horder.symm⟩
  · refine csSup_le ⟨(μ ∘ τ.symm) ⬝ᵥ x, μ ∘ τ.symm, hmem, rfl⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩; exact dotProduct_le_discreteOrderSRM_of_mem_permutohedron hμ x ν hν

/-- **Extended-real permutohedron ordered-risk bridge**: for
`μ ∈ monotoneCone (m + 1)`,
`orderedRisk (Matrix.permutohedron μ) x = (ProbabilityTheory.discreteOrderSRM μ x : EReal)`. -/
theorem orderedRisk_permutohedron_eq_discreteOrderSRM {m : ℕ} {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ monotoneCone (m + 1)) (x : Fin (m + 1) → ℝ) :
    orderedRisk (Matrix.permutohedron μ) x =
      (ProbabilityTheory.discreteOrderSRM μ x : EReal) := by
  have hne : (Matrix.permutohedron μ).Nonempty := ⟨μ, subset_convexHull ℝ _ ⟨1, rfl⟩⟩
  rw [orderedRisk_eq_coe_orderedRiskReal hne (bddAbove_dotProduct_of_mem_permutohedron hμ x),
    orderedRiskReal_def, discreteOrderSRM_eq_sSup_permutohedron hμ x]

/-- When `μ ∈ simplex n`, the permutohedron `Matrix.permutohedron μ` is a subset of `simplex n`. -/
theorem permutohedron_subset_simplex {n : ℕ} {μ : Fin n → ℝ} (hμ : μ ∈ simplex n) :
    Matrix.permutohedron μ ⊆ simplex n := by
  refine convexHull_min ?_ (convex_simplex n)
  rintro _ ⟨σ, rfl⟩
  exact (isPermInvariant_simplex n).comp_perm hμ σ

/-- **Compactness of permutohedron**: for any `μ : Fin n → ℝ`, `Matrix.permutohedron μ` is
compact. -/
theorem isCompact_permutohedron {n : ℕ} (μ : Fin n → ℝ) : IsCompact (Matrix.permutohedron μ) := by
  rw [Matrix.permutohedron_def]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ)
    (Set.finite_range fun σ : Equiv.Perm (Fin n) ↦ μ ∘ σ)

/-- **Closedness of permutohedron**: for any `μ : Fin n → ℝ`, `Matrix.permutohedron μ` is
closed. -/
theorem isClosed_permutohedron {n : ℕ} (μ : Fin n → ℝ) : IsClosed (Matrix.permutohedron μ) :=
  (isCompact_permutohedron μ).isClosed

/-- **Convexity characterization of distortion risk** (`sec:calibration`, lines 301–302):
the distortion risk `x ↦ ProbabilityTheory.discreteOrderSRM μ x = ∑ i, μ i * x_{(i)}` is convex
on `Fin n → ℝ` if and only if `μ ∈ monotoneCone n`. -/
theorem convexOn_discreteOrderSRM_iff {n : ℕ} (μ : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (ProbabilityTheory.discreteOrderSRM μ) ↔
      μ ∈ monotoneCone n := by
  constructor
  · intro hconv
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ m =>
      rw [mem_monotoneCone_iff, Fin.monotone_iff_le_succ]
      intro k
      let v : Fin (m + 1) → ℝ := fun t ↦ (t.1 : ℝ)
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k.castSucc k.succ
      let u : Fin (m + 1) → ℝ := v ∘ σ
      let mid : Fin (m + 1) → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
      have hmid_eq (i : Fin (m + 1)) :
          mid i = if i = k.castSucc ∨ i = k.succ then (k.1 : ℝ) + 1 / 2 else (i.1 : ℝ) := by
        simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v, Function.comp_apply]
        by_cases h1 : i = k.castSucc
        · subst h1; simp [σ, Equiv.swap_apply_left]; ring
        · by_cases h2 : i = k.succ
          · subst h2; simp [σ, Equiv.swap_apply_right, h1]; ring
          · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]; ring
      have hmid_mono : Monotone mid := by
        rw [Fin.monotone_iff_le_succ]
        intro j
        simp only [hmid_eq]
        by_cases h1 : j.castSucc = k.castSucc ∨ j.castSucc = k.succ
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j.succ = k.castSucc ∨ j.succ = k.succ
          · simp only [h2, ↓reduceIte, le_rfl]
          · simp only [h2, ↓reduceIte]
            rcases h1 with e | e
            · have hv : j.1 = k.1 := by simpa using congrArg Fin.val e
              exfalso; apply h2; right; exact Fin.ext (by simp [hv])
            · have hv : j.1 = k.1 + 1 := by simpa using congrArg Fin.val e
              have : (j.1 : ℝ) = k.1 + 1 := by exact_mod_cast hv
              simp; linarith
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j.succ = k.castSucc ∨ j.succ = k.succ
          · simp only [h2, ↓reduceIte]
            rcases h2 with e | e
            · have hv : j.1 + 1 = k.1 := by simpa using congrArg Fin.val e
              have : (j.1 : ℝ) + 1 = k.1 := by exact_mod_cast hv
              simp; linarith
            · have hv : j.1 + 1 = k.1 + 1 := by simpa using congrArg Fin.val e
              exfalso; apply h1; left; exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
          · simp only [h2, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            linarith
      have hval_of_mono (z : Fin (m + 1) → ℝ) (hz : Monotone z) :
          ProbabilityTheory.discreteOrderSRM μ z = ∑ i : Fin (m + 1), μ i * z i := by
        rw [ProbabilityTheory.discreteOrderSRM_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsort : z ∘ Tuple.sort z = z ∘ Equiv.refl (Fin (m + 1)) :=
          Tuple.unique_monotone (Tuple.monotone_sort z) hz
        have hi : z (Tuple.sort z i) = z i := congrFun hsort i
        rw [TauCeti.orderStatistic_def, hi]
      have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ v)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change ProbabilityTheory.discreteOrderSRM μ mid ≤
          (1 / 2 : ℝ) • ProbabilityTheory.discreteOrderSRM μ u +
            (1 / 2 : ℝ) • ProbabilityTheory.discreteOrderSRM μ v at hineq
      rw [ProbabilityTheory.discreteOrderSRM_comp_perm μ v σ,
        hval_of_mono v (fun _ _ hij ↦ Nat.cast_le.mpr hij), hval_of_mono mid hmid_mono] at hineq
      have hmid_val : (∑ i : Fin (m + 1), μ i * mid i) - (∑ i : Fin (m + 1), μ i * v i) =
          (1 / 2 : ℝ) * (μ k.castSucc - μ k.succ) := by
        rw [← Finset.sum_sub_distrib]
        have hterm (i : Fin (m + 1)) :
            μ i * mid i - μ i * v i =
              (if i = k.castSucc then (1 / 2 : ℝ) * μ k.castSucc else 0) +
                (if i = k.succ then -((1 / 2 : ℝ) * μ k.succ) else 0) := by
          rw [hmid_eq i]
          by_cases hi1 : i = k.castSucc
          · subst hi1; simp [v, Fin.castSucc_lt_succ.ne]; ring
          · by_cases hi2 : i = k.succ
            · subst hi2; simp [v, hi1]; ring
            · simp [v, hi1, hi2]
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      simp only [smul_eq_mul] at hineq
      linarith
  · intro hμ
    cases n with
    | zero =>
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp [ProbabilityTheory.discreteOrderSRM_apply]
    | succ m =>
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      rw [discreteOrderSRM_eq_sSup_permutohedron hμ]
      have hne : ((fun ν ↦ ν ⬝ᵥ (a • x + b • y)) '' Matrix.permutohedron μ).Nonempty :=
        ⟨μ ⬝ᵥ (a • x + b • y), μ, subset_convexHull ℝ _ ⟨1, rfl⟩, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨ν, hν, rfl⟩
      have hx_le := dotProduct_le_discreteOrderSRM_of_mem_permutohedron hμ x ν hν
      have hy_le := dotProduct_le_discreteOrderSRM_of_mem_permutohedron hμ y ν hν
      change ν ⬝ᵥ (a • x + b • y) ≤
        a * ProbabilityTheory.discreteOrderSRM μ x + b * ProbabilityTheory.discreteOrderSRM μ y
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

end OrderedAndDistortionRisk

end Papers.arxiv_2303_09196
