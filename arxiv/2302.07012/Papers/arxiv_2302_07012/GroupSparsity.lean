module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07012.RegularizedGaussian

import PaperLib.Analysis.Convex.ScalarLagrangian
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Group-Sparsity Regularized Gaussian Distributions

This module formalizes Subsection 2.2 (*Sparsity*, lines 322–355) of Jasper M. Everink, Yiqiu Dong,
and Martin S. Andersen, *Sparse Bayesian Inference with Regularized Gaussian Distributions*
(`arXiv:2302.07012v1`), under standard Lean axioms.

For $p \ge 1$, group sizes $c_i \in \mathbb{N}$, matrices $D_i \in \mathbb{R}^{c_i \times n}$, and
shifts $d_i \in \mathbb{R}^{c_i}$, the group-sparsity regularizer is
$f(x) = \sum_{i = 1}^k \|D_i x - d_i\|_p$, with active flat
$\mathcal{A}_I = \{x \mid \forall i \in I,\, D_i x - d_i = 0\}$ and strict stratum
$\mathcal{S}_I = \{x \in \mathcal{A}_I \mid \forall i \notin I,\, D_i x - d_i \neq 0\}$.

## Main declarations

- `Papers.arxiv_2302_07012.groupSparsityFun`, `Papers.arxiv_2302_07012.groupSparsityFun_def`,
  `Papers.arxiv_2302_07012.toReal_groupSparsityFun`,
  `Papers.arxiv_2302_07012.inGamma0_groupSparsityFun`.
- `Papers.arxiv_2302_07012.groupActiveFlat`, `Papers.arxiv_2302_07012.groupStratum` (with `_def`
  and `@[simp]`
  membership lemmas).
- `Papers.arxiv_2302_07012.lpNormGrad`,
  `Papers.arxiv_2302_07012.hasGradientAt_lpNorm_of_ne_zero`,
  `Papers.arxiv_2302_07012.exists_ball_subdifferential_lpNorm_zero`.
- `Papers.arxiv_2302_07012.regularizedGaussian_groupSparsity_pos`,
  `Papers.arxiv_2302_07012.prob_variableMetricProx_groupSparsity_pos`,
  `Papers.arxiv_2302_07012.groupSparsity_singleton_eq_zero`.

## Source correspondence

- `\eqref{eq:group_sparsity}` (`arXiv:2302.07012v1`, `main.tex:327–330`):
  `Papers.arxiv_2302_07012.groupSparsityFun`,
  `Papers.arxiv_2302_07012.inGamma0_groupSparsityFun`.
- `\eqref{eq:group_sparsity_decomposition}` (`arXiv:2302.07012v1`, `main.tex:339–352`):
  `Papers.arxiv_2302_07012.hasGradientAt_lpNorm_of_ne_zero`,
  `Papers.arxiv_2302_07012.exists_ball_subdifferential_lpNorm_zero`.
- Theorem 2.5 (`\label{thm:group_sparsity}`, `arXiv:2302.07012v1`, `main.tex:326–352`):
  `Papers.arxiv_2302_07012.regularizedGaussian_groupSparsity_pos`,
  `Papers.arxiv_2302_07012.prob_variableMetricProx_groupSparsity_pos`,
  `Papers.arxiv_2302_07012.groupSparsity_singleton_eq_zero`.

## Formalization Notes

1. **Relative-interior nonemptiness in Theorem 2.5 (`arXiv:2302.07012v1`, `main.tex:331–350`)**:
   For $n = 2, k = 1, p = 2$, $D_1 = [1\;\;0]$, $d_1 = 0$, $F_I = \{0\} \subset \{0\} \times
   \mathbb{R}$ satisfies all printed hypotheses with probability zero
   (`Papers.arxiv_2302_07012.groupSparsity_singleton_eq_zero`). Requiring a relative open ball
   $B(x_0, r) \cap \mathcal{A}_I \subseteq F_I$ ($r > 0$) yields the sharp statement for all
   $p \ge 1$ (`Papers.arxiv_2302_07012.regularizedGaussian_groupSparsity_pos`).
2. **Coordinate-refinement subtlety for $p = 1$ (`arXiv:2302.07012v1`, `main.tex:351`)**: Splitting
   $\|z\|_1 = \sum_j \|z_j\|_2$ creates scalar rows on which $x \in F_I$ with $D_i x - d_i \neq 0$
   may still vanish coordinatewise; choosing $x_1 \in B(x_0, r) \cap \mathcal{A}_I$ off those proper
   affine hyperplanes reduces $p = 1$ cleanly to $p = 2$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Topology
namespace Papers.arxiv_2302_07012

open ProbabilityTheory

/-! ### Group-sparsity regularizer, active flat, and strict stratum -/
section Definitions

/-- The group-sparsity regularizer `f(x) = ∑ i, ‖D_i x - d_i‖_p` on `EuclideanSpace ℝ (Fin n)`. -/
def groupSparsityFun {n k : ℕ} (p : ℝ) (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ)
    (d : ∀ i, Fin (c i) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin k, ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec x.ofLp - d i)‖ : ℝ) : EReal)

/-- Unfolded formula for `Papers.arxiv_2302_07012.groupSparsityFun`. -/
theorem groupSparsityFun_def {n k : ℕ} (p : ℝ) (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : groupSparsityFun p c D d x = ((∑ i : Fin k,
      ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec x.ofLp - d i)‖ : ℝ) : EReal) := by
  rw [groupSparsityFun]

@[simp, grind =]
theorem toReal_groupSparsityFun {n k : ℕ} (p : ℝ) (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (groupSparsityFun p c D d x).toReal =
      ∑ i : Fin k, ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec x.ofLp - d i)‖ := by
  rw [groupSparsityFun_def, EReal.toReal_coe]

@[simp]
theorem groupSparsityFun_ne_top {n k : ℕ} (p : ℝ) (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : groupSparsityFun p c D d x ≠ ⊤ := by
  rw [groupSparsityFun_def]; exact EReal.coe_ne_top _

@[simp]
theorem groupSparsityFun_ne_bot {n k : ℕ} (p : ℝ) (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : groupSparsityFun p c D d x ≠ ⊥ := by
  rw [groupSparsityFun_def]; exact EReal.coe_ne_bot _

/-- The active affine flat `{x | ∀ i ∈ I, D_i x - d_i = 0}` associated with `I ⊆ Fin k`. -/
def groupActiveFlat {n k : ℕ} (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ)
    (d : ∀ i, Fin (c i) → ℝ) (I : Set (Fin k)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i ∈ I, (D i).mulVec x.ofLp - d i = 0}

/-- Unfolded formula for `Papers.arxiv_2302_07012.groupActiveFlat`. -/
theorem groupActiveFlat_def {n k : ℕ} (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ)
    (d : ∀ i, Fin (c i) → ℝ) (I : Set (Fin k)) :
    groupActiveFlat c D d I = {x | ∀ i ∈ I, (D i).mulVec x.ofLp - d i = 0} := by
  rw [groupActiveFlat]

@[simp, grind =]
theorem mem_groupActiveFlat_iff {n k : ℕ} {c : Fin k → ℕ} {D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ}
    {d : ∀ i, Fin (c i) → ℝ} {I : Set (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ groupActiveFlat c D d I ↔ ∀ i ∈ I, (D i).mulVec x.ofLp - d i = 0 := by
  rw [groupActiveFlat_def]; rfl

/-- The strict stratum `{x | (∀ i ∈ I, D_i x - d_i = 0) ∧ (∀ i ∉ I, D_i x - d_i ≠ 0)}`. -/
def groupStratum {n k : ℕ} (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ)
    (d : ∀ i, Fin (c i) → ℝ) (I : Set (Fin k)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i ∈ I, (D i).mulVec x.ofLp - d i = 0) ∧ (∀ i ∉ I, (D i).mulVec x.ofLp - d i ≠ 0)}

/-- Unfolded formula for `Papers.arxiv_2302_07012.groupStratum`. -/
theorem groupStratum_def {n k : ℕ} (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ)
    (d : ∀ i, Fin (c i) → ℝ) (I : Set (Fin k)) :
    groupStratum c D d I = {x | (∀ i ∈ I, (D i).mulVec x.ofLp - d i = 0) ∧
      (∀ i ∉ I, (D i).mulVec x.ofLp - d i ≠ 0)} := by rw [groupStratum]

@[simp, grind =]
theorem mem_groupStratum_iff {n k : ℕ} {c : Fin k → ℕ} {D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ}
    {d : ∀ i, Fin (c i) → ℝ} {I : Set (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ groupStratum c D d I ↔
      (∀ i ∈ I, (D i).mulVec x.ofLp - d i = 0) ∧ (∀ i ∉ I, (D i).mulVec x.ofLp - d i ≠ 0) := by
  rw [groupStratum_def]; rfl

/-- Every point of `groupStratum c D d I` belongs to `groupActiveFlat c D d I`. -/
theorem groupStratum_subset_groupActiveFlat {n k : ℕ} (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ) (I : Set (Fin k)) :
    groupStratum c D d I ⊆ groupActiveFlat c D d I := fun _ hx ↦ (mem_groupStratum_iff.mp hx).1

private lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr hp⟩

private lemma convexOn_lpNorm_term {n m : ℕ} {p : ℝ} (hp : 1 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖WithLp.toLp (ENNReal.ofReal p) (A.mulVec x.ofLp - b)‖) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  refine ⟨convex_univ, fun x _ y _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  have hlin : A.mulVec (a₁ • x + a₂ • y).ofLp - b =
      a₁ • (A.mulVec x.ofLp - b) + a₂ • (A.mulVec y.ofLp - b) := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add,
      WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    calc a₁ * A.mulVec x.ofLp j + a₂ * A.mulVec y.ofLp j - b j
        = a₁ * A.mulVec x.ofLp j + a₂ * A.mulVec y.ofLp j - (a₁ + a₂) * b j := by rw [hab, one_mul]
      _ = a₁ * (A.mulVec x.ofLp j - b j) + a₂ * (A.mulVec y.ofLp j - b j) := by ring
  dsimp only [smul_eq_mul]; rw [hlin, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂])

/-- For `1 ≤ p`, `groupSparsityFun p c D d` belongs to `Γ₀(EuclideanSpace ℝ (Fin n))`. -/
theorem inGamma0_groupSparsityFun {n k : ℕ} {p : ℝ} (hp : 1 ≤ p) (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ) :
    TauCeti.InGamma0 (groupSparsityFun p c D d) := by
  rw [funext (groupSparsityFun_def p c D d)]
  exact TauCeti.inGamma0_coe_of_convexOn_finiteDimensional
    ⟨convex_univ, fun x _ y _ a₁ a₂ ha₁ ha₂ hab ↦ by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        (convexOn_lpNorm_term hp (D i) (d i)).2 trivial trivial ha₁ ha₂ hab⟩
end Definitions

/-! ### Smoothness of the `ℓ_p` norm off `0` and subdifferential ball at `0` -/
section LpSmoothAndSubdiff
private def signedPow (q t : ℝ) : ℝ := if 0 ≤ t then t ^ q else -((-t) ^ q)

private lemma continuous_signedPow {q : ℝ} (hq : 0 < q) : Continuous (signedPow q) := by
  rw [continuous_iff_continuousAt]; intro a
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · refine ContinuousAt.congr
      (((Real.continuous_rpow_const hq.le).comp continuous_neg).neg.continuousAt) ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht; exact (ite_eq_right (not_le.mpr ht)).symm
  · rw [ContinuousAt, show signedPow q 0 = 0 by simp [signedPow, Real.zero_rpow hq.ne'],
      tendsto_zero_iff_norm_tendsto_zero, show (fun t ↦ ‖signedPow q t‖) = fun t ↦ |t| ^ q from
        funext fun t ↦ by
          simp only [signedPow, Real.norm_eq_abs]; split_ifs with ht
          · rw [abs_of_nonneg (Real.rpow_nonneg ht q), abs_of_nonneg ht]
          · push Not at ht
            rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht.le) q), abs_of_neg ht]]
    have hlim : ContinuousAt (fun t : ℝ ↦ |t| ^ q) 0 :=
      ((Real.continuous_rpow_const hq.le).comp continuous_abs).continuousAt
    simpa [ContinuousAt, Real.zero_rpow hq.ne'] using hlim
  · refine ContinuousAt.congr (Real.continuous_rpow_const hq.le).continuousAt ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht; exact (ite_eq_left ht.le).symm

private lemma hasDerivAt_abs_rpow_signedPow {p : ℝ} (hp : 1 < p) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPow (p - 1) a) a :=
  (TauCeti.hasDerivAt_abs_rpow hp a).congr_deriv (by simp only [signedPow]; split_ifs <;> ring)

/-- Explicit gradient vector of `y ↦ ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖` at `y ≠ 0`. -/
def lpNormGrad {m : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖ ^ (1 - p) * signedPow (p - 1) (y j)

/-- For `1 < p` and `y ≠ 0`, `z ↦ ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖` has gradient
`lpNormGrad p y` at `y`, and `lpNormGrad p` is continuous at `y`. -/
theorem hasGradientAt_lpNorm_of_ne_zero {m : ℕ} {p : ℝ} (hp : 1 < p)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦
      ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖) (lpNormGrad p y) y ∧
      ContinuousAt (lpNormGrad p) y := by
  have hp0 : 0 < p := by linarith
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hp0
  have hnorm_eq (z : EuclideanSpace ℝ (Fin m)) :
      ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ = (∑ j : Fin m, |z j| ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum hp_pos, hp_toReal]; simp only [Real.norm_eq_abs]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, y j ≠ 0 := by by_contra! hall; exact hy (by ext j; exact hall j)
  let S : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ ∑ j : Fin m, |z j| ^ p
  have hSy_pos : 0 < S y := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hj₀) p)
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j₀))
  let gS : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ p * signedPow (p - 1) (y j)
  have hS_fderiv : HasFDerivAt S (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) gS) y := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ by
      have h1 := (hasDerivAt_abs_rpow_signedPow hp (y j)).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
      rwa [show ((fun t : ℝ ↦ |t| ^ p) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) =
        fun z : EuclideanSpace ℝ (Fin m) ↦ |z j| ^ p from rfl] at h1
    have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) gS =
        ∑ j : Fin m, (p * signedPow (p - 1) (y j)) • (EuclideanSpace.proj (𝕜 := ℝ) j) := by
      ext v; rw [InnerProductSpace.toDual_apply_apply, sum_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [gS, EuclideanSpace.proj, RCLike.inner_apply, mul_comm]
    rwa [← hclm] at hsum
  have hcomp_fderiv : HasFDerivAt (fun z ↦ (S z) ^ (1 / p))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (lpNormGrad p y)) y := by
    have hc := (Real.hasDerivAt_rpow_const (x := S y) (p := 1 / p)
      (Or.inl hSy_pos.ne')).comp_hasFDerivAt y hS_fderiv
    have hpow : (S y) ^ (1 / p - 1) = ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖ ^ (1 - p) := by
      rw [hnorm_eq y, ← Real.rpow_mul hSy_pos.le]; congr 1; field_simp
    have hsmul : (1 / p * (S y) ^ (1 / p - 1)) • gS = lpNormGrad p y := by
      ext j; simp only [lpNormGrad, gS, PiLp.smul_apply, smul_eq_mul, hpow]; field_simp
    rwa [show ((fun x : ℝ ↦ x ^ (1 / p)) ∘ S) = fun z ↦ (S z) ^ (1 / p) from rfl,
      ← LinearIsometryEquiv.map_smul, hsmul] at hc
  refine ⟨by rw [funext hnorm_eq, hasGradientAt_iff_hasFDerivAt]; exact hcomp_fderiv, ?_⟩
  have hnorm_pos : 0 < ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖ :=
    hnorm_eq y ▸ Real.rpow_pos_of_pos hSy_pos _
  have hnorm_cont : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
      ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖) := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
    exact continuous_norm.comp ((PiLp.continuous_toLp _ _).comp (PiLp.continuous_ofLp _ _))
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp <| continuousAt_pi.mpr fun j ↦
    (hnorm_cont.continuousAt.rpow_const (Or.inl hnorm_pos.ne')).mul
      ((continuous_signedPow (sub_pos.mpr hp)).comp (PiLp.continuous_apply 2 _ j)).continuousAt

/-- For `1 ≤ p` and `m : ℕ`, there is `r > 0` such that every `w` with `‖w‖ ≤ r` satisfies
`⟪z, w⟫ ≤ ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖` for all `z`. -/
theorem exists_ball_subdifferential_lpNorm_zero {m : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ∃ r > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ r →
      ∀ z : EuclideanSpace ℝ (Fin m), ⟪z, w⟫_ℝ ≤ ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ := by
  refine ⟨((m : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), fun w hw z ↦ ?_⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hcoord (j : Fin m) : |z j| ≤ ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) z.ofLp) j
  have hw_coord (j : Fin m) : |w j| ≤ ((m : ℝ) + 1)⁻¹ :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j : |w j| ≤ ‖w‖).trans hw
  rw [PiLp.inner_apply]
  calc ∑ j : Fin m, inner ℝ (z j) (w j)
      ≤ ∑ j : Fin m, |z j| * |w j| := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.inner_apply]; exact (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
    _ ≤ ∑ _j : Fin m, ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ * ((m : ℝ) + 1)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul (hcoord j) (hw_coord j) (abs_nonneg _)
          ((abs_nonneg _).trans (hcoord j))
    _ = ((m : ℝ) * ((m : ℝ) + 1)⁻¹) * ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ := by
        simp [Finset.sum_const, mul_comm, mul_assoc]
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ := by
        have hle1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
end LpSmoothAndSubdiff

/-! ### Positive probability on group-sparse strata (Theorem 2.5) and singleton counterexample -/
section MainTheorem

private lemma mulVec_apply_eq_toEuclideanLin {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (A.mulVec x.ofLp) j = (A.toEuclideanLin x) j := congrFun (Matrix.ofLp_toLpLin 2 2 A x).symm j

private lemma toLp_mulVec_sub_eq {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 (A.mulVec w.ofLp - b) : EuclideanSpace ℝ (Fin m))) =
      fun w ↦ A.toEuclideanLin w - WithLp.toLp 2 b := by
  ext w j; rw [PiLp.sub_apply, ← mulVec_apply_eq_toEuclideanLin]; rfl

private lemma activeFlat_add_mem_iff_mem_ker {n k : ℕ} {c : Fin k → ℕ}
    {D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ} {d : ∀ i, Fin (c i) → ℝ} {I : Set (Fin k)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ groupActiveFlat c D d I)
    (z : EuclideanSpace ℝ (Fin n)) :
    x₀ + z ∈ groupActiveFlat c D d I ↔ z ∈ ⨅ i ∈ I, LinearMap.ker (D i).toEuclideanLin := by
  rw [mem_groupActiveFlat_iff, Submodule.mem_iInf]; refine forall_congr' fun i ↦ ?_
  rw [Submodule.mem_iInf]; refine forall_congr' fun hi ↦ ?_
  rw [LinearMap.mem_ker]; have hx₀_i := mem_groupActiveFlat_iff.mp hx₀ i hi
  refine ⟨fun hz ↦ ?_, fun hz ↦ funext fun j ↦ ?_⟩
  · ext j; have hzj := congrFun hz j; have hx₀j := congrFun hx₀_i j
    simp only [Pi.sub_apply, Pi.zero_apply, WithLp.ofLp_add, Matrix.mulVec_add,
      Pi.add_apply] at hzj hx₀j
    rw [← mulVec_apply_eq_toEuclideanLin]; change ((D i).mulVec z.ofLp) j = 0; linarith
  · have hx₀j := congrFun hx₀_i j
    have hzj : ((D i).mulVec z.ofLp) j = 0 := by rw [mulVec_apply_eq_toEuclideanLin, hz]; rfl
    simp only [Pi.sub_apply, Pi.zero_apply, WithLp.ofLp_add, Matrix.mulVec_add,
      Pi.add_apply] at hx₀j ⊢; linarith

private lemma continuousAt_finset_sum {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) {f : ι → X → Y} {x₀ : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i₀ s hi₀ ih =>
    rw [show (fun x ↦ ∑ i ∈ insert i₀ s, f i x) = fun x ↦ f i₀ x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma activeSubspace_orthogonal_eq_biSup_range {n k : ℕ} (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (s : Finset (Fin k)) :
    (⨅ i ∈ s, LinearMap.ker (D i).toEuclideanLin)ᗮ =
      ⨆ i ∈ s, LinearMap.range (D i)ᵀ.toEuclideanLin := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    rw [Finset.iInf_insert, Finset.iSup_insert]
    have hker : (LinearMap.ker (D i₀).toEuclideanLin)ᗮ =
        LinearMap.range (D i₀)ᵀ.toEuclideanLin := by
      have hadj : (D i₀)ᵀ.toEuclideanLin.adjoint = (D i₀).toEuclideanLin := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial (D i₀),
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]
      have horth := LinearMap.orthogonal_range (D i₀)ᵀ.toEuclideanLin
      rw [hadj] at horth; rw [← horth, Submodule.orthogonal_orthogonal]
    have h := Submodule.inf_orthogonal (LinearMap.ker (D i₀).toEuclideanLin)ᗮ
      (⨅ i ∈ s, LinearMap.ker (D i).toEuclideanLin)ᗮ
    rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h
    rw [(congrArg Submodule.orthogonal h).trans (Submodule.orthogonal_orthogonal _), hker, ih]

private lemma exists_radius_active_orth {n k : ℕ} {p : ℝ} (hp : 1 ≤ p) (c : Fin k → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (I : Set (Fin k)) :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ i ∈ I, LinearMap.ker (D i).toEuclideanLin
    ∃ r_V > (0 : ℝ), ∀ w ∈ (Wᗮ : Set (EuclideanSpace ℝ (Fin n))), ‖w‖ ≤ r_V →
      ∃ y : ∀ i, EuclideanSpace ℝ (Fin (c i)), (∀ i ∉ I, y i = 0) ∧
        (∀ i ∈ I, ∀ z : EuclideanSpace ℝ (Fin (c i)),
          ⟪z, y i⟫_ℝ ≤ ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖) ∧
        w = ∑ i : Fin k, (D i)ᵀ.toEuclideanLin (y i) := by
  classical
  intro W; let sI : Finset (Fin k) := Finset.univ.filter (· ∈ I)
  have hW_eq : W = ⨅ i ∈ sI, LinearMap.ker (D i).toEuclideanLin := by ext x; simp [W, sI]
  choose r_i hr_pos hr_sub using fun i : Fin k ↦
    exists_ball_subdifferential_lpNorm_zero (m := c i) hp
  let E_sub : ∀ i : Fin k, Submodule ℝ (EuclideanSpace ℝ (Fin (c i))) :=
    fun i ↦ if i ∈ I then ⊤ else ⊥
  let T : (PiLp 2 fun i : Fin k ↦ ↥(E_sub i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ ∑ i : Fin k, (D i)ᵀ.toEuclideanLin (y i).1
      map_add' := fun y₁ y₂ ↦ (Finset.sum_congr rfl fun i _ ↦ map_add _ (y₁ i).1 (y₂ i).1).trans
        Finset.sum_add_distrib
      map_smul' := fun a y ↦ (Finset.sum_congr rfl fun i _ ↦ map_smul _ a (y i).1).trans
        Finset.smul_sum.symm }
  have hrange : LinearMap.range T = Wᗮ := by
    rw [hW_eq, activeSubspace_orthogonal_eq_biSup_range]
    refine le_antisymm ?_ (iSup₂_le fun i his ↦ ?_)
    · rintro _ ⟨y, rfl⟩; change ∑ i ∈ Finset.univ, (D i)ᵀ.toEuclideanLin (y i).1 ∈ _
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (LinearMap.mem_range_self _ (y i).1))
      · have hy0 : (y i).1 = 0 := by have hm := (y i).2; simpa [E_sub, hi] using hm
        simp [hy0]
    · have hi : i ∈ I := (Finset.mem_filter.mp his).2
      rintro _ ⟨u, rfl⟩
      let yi : ∀ j : Fin k, ↥(E_sub j) :=
        fun j ↦ if hj : j = i then ⟨hj ▸ u, by simp [E_sub, hj, hi]⟩ else 0
      refine ⟨WithLp.toLp 2 yi, ?_⟩; change ∑ j : Fin k, (D j)ᵀ.toEuclideanLin (yi j).1 = _
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        simp only [yi, hji, ↓reduceDIte, Submodule.coe_zero, map_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp only [yi, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, zero_lt_one, fun w hw _ ↦ ⟨fun _ ↦ 0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩⟩
    obtain ⟨y, rfl⟩ := hrange.ge hw
    change ∑ i : Fin 0, (D i)ᵀ.toEuclideanLin (y i).1 = ∑ i : Fin 0, (D i)ᵀ.toEuclideanLin 0
    exact Finset.sum_congr rfl fun i _ ↦ i.elim0
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let T_surj := T.codRestrict Wᗮ fun y ↦ hrange ▸ LinearMap.mem_range_self T y
  have hopen_map : IsOpenMap T_surj := T_surj.isOpenMap_of_finiteDimensional fun w ↦
    let ⟨y, hy⟩ := hrange.ge w.2; ⟨y, Subtype.ext hy⟩
  have hρ : 0 < Finset.inf' Finset.univ hne r_i :=
    (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hr_pos i
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hopen_map _ isOpen_ball) 0
    ⟨0, mem_ball_self hρ, map_zero T_surj⟩
  refine ⟨δ / 2, half_pos hδ_pos, fun w hw hwnorm ↦ ?_⟩
  have hw_ball : (⟨w, hw⟩ : Wᗮ) ∈ ball 0 δ := by
    rw [mem_ball_zero_iff]; exact hwnorm.trans_lt (half_lt_self hδ_pos)
  obtain ⟨y, hy_ball, hy_eq⟩ := hδ_sub hw_ball; rw [mem_ball_zero_iff] at hy_ball
  refine ⟨fun i ↦ (y i).1, fun i hi ↦ by have hm := (y i).2; simpa [E_sub, hi] using hm,
    fun i _ ↦ hr_sub i _ ?_, (congrArg Subtype.val hy_eq).symm⟩
  have hle1 : ‖(y i).1‖ ≤ ‖y‖ := by simpa only [Submodule.norm_coe] using PiLp.norm_apply_le y i
  exact hle1.trans (hy_ball.le.trans (Finset.inf'_le r_i (Finset.mem_univ i)))

private lemma offTerm_grad_mem_subdiff {n m : ℕ} {p : ℝ} (hp : 1 < p)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hne : WithLp.toLp 2 (A.mulVec x.ofLp - b) ≠ (0 : EuclideanSpace ℝ (Fin m)))
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp (ENNReal.ofReal p) (A.mulVec x.ofLp - b)‖ +
      ⟪z - x, Aᵀ.toEuclideanLin (lpNormGrad p (WithLp.toLp 2 (A.mulVec x.ofLp - b)))⟫_ℝ ≤
      ‖WithLp.toLp (ENNReal.ofReal p) (A.mulVec z.ofLp - b)‖ := by
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun w ↦
    ((‖WithLp.toLp (ENNReal.ofReal p) (A.mulVec w.ofLp - b)‖ : ℝ) : EReal)
  have hφ_gamma :=
    TauCeti.inGamma0_coe_of_convexOn_finiteDimensional (convexOn_lpNorm_term hp.le A b)
  have hbase := (hasGradientAt_lpNorm_of_ne_zero hp hne).1
  have hφ_grad : HasGradientAt (fun w ↦ (φ w).toReal)
      (Aᵀ.toEuclideanLin (lpNormGrad p (WithLp.toLp 2 (A.mulVec x.ofLp - b)))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hbase ⊢
    have haff : HasFDerivAt
        (fun w ↦ (WithLp.toLp 2 (A.mulVec w.ofLp - b) : EuclideanSpace ℝ (Fin m)))
        A.toEuclideanLin.toContinuousLinearMap x := by
      rw [toLp_mulVec_sub_eq A b]
      simpa using A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.sub_const (WithLp.toLp 2 b)
    convert hbase.comp x haff using 1
    · ext w; simp [φ]
    · ext v; simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        InnerProductSpace.toDual_apply_apply]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hmem : Aᵀ.toEuclideanLin (lpNormGrad p (WithLp.toLp 2 (A.mulVec x.ofLp - b))) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x := by
    rw [← hφ_grad.gradient]
    exact TauCeti.gradient_toReal_mem_subdifferential hφ_gamma.convex_epigraph
      hφ_gamma.isProper.ne_bot (EReal.coe_ne_top _) hφ_grad.differentiableAt
  have hφ_z : φ z ≠ ⊤ := EReal.coe_ne_top _
  simpa only [φ, EReal.toReal_coe, innerₗ_apply_apply] using
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin n))) hmem hφ_z

private lemma regularizedGaussian_groupSparsity_pos_of_one_lt {n k : ℕ} {p : ℝ} (hp : 1 < p)
    (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (I : Set (Fin k)) {F_I : Set (EuclideanSpace ℝ (Fin n))} (hF_meas : MeasurableSet F_I)
    (hF_sub : F_I ⊆ groupStratum c D d I)
    (hrel : ∃ x₀ ∈ F_I, ∃ r > 0, ball x₀ r ∩ groupActiveFlat c D d I ⊆ F_I) :
    0 < regularizedGaussian μ S (groupSparsityFun p c D d) F_I := by
  classical
  obtain ⟨x₀, hx₀F, r₀, hr₀_pos, hball_sub⟩ := hrel
  have hx₀_flat := groupStratum_subset_groupActiveFlat c D d I (hF_sub hx₀F)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ i ∈ I, LinearMap.ker (D i).toEuclideanLin
  have hflat_mem (z : W) : x₀ + z.1 ∈ groupActiveFlat c D d I :=
    (activeFlat_add_mem_iff_mem_ker hx₀_flat z.1).mpr z.2
  set m := finrank ℝ W
  have hm_le : m ≤ n := by simpa [m, finrank_euclideanSpace, Fintype.card_fin] using W.finrank_le
  have hm_orth : finrank ℝ Wᗮ = n - m := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace, Fintype.card_fin] at hsum; omega
  let eW : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] W := (stdOrthonormalBasis ℝ W).repr.symm
  let eW_orth : EuclideanSpace ℝ (Fin (n - m)) ≃ₗᵢ[ℝ] Wᗮ :=
    ((stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hm_orth)).repr.symm
  let s : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ x₀ + (eW u).1
  let U : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 (r₀ / 2)
  have hU_comp : IsCompact U := isCompact_closedBall 0 (r₀ / 2)
  have hU_int : (interior U).Nonempty :=
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (half_pos hr₀_pos))⟩
  have hs_cont : Continuous s := continuous_const.add (continuous_subtype_val.comp eW.continuous)
  have hs_inj : Injective s := fun _ _ heq ↦ eW.injective (Subtype.ext (add_left_cancel heq))
  have hsU_sub : s '' U ⊆ F_I := by
    rintro _ ⟨u, hu, rfl⟩; refine hball_sub ⟨?_, hflat_mem (eW u)⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; change ‖(eW u : W)‖ < r₀; rw [eW.norm_map]
    exact (mem_closedBall_zero_iff.mp hu).trans_lt (half_lt_self hr₀_pos)
  obtain ⟨r_V, hrV_pos, hrV_sub⟩ := exists_radius_active_orth hp.le c D I
  let V : Set (EuclideanSpace ℝ (Fin (n - m))) := closedBall 0 r_V
  have hV_int : (interior V).Nonempty :=
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hrV_pos)⟩
  let g_grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    ∑ i ∈ Finset.univ.filter (· ∉ I),
      (D i)ᵀ.toEuclideanLin (lpNormGrad p (WithLp.toLp 2 ((D i).mulVec x.ofLp - d i)))
  let d_map : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)) →
      EuclideanSpace ℝ (Fin n) := fun q ↦ (eW_orth q.2).1 + g_grad (s q.1)
  have hne_off : ∀ u ∈ U, ∀ i ∉ I,
      WithLp.toLp 2 ((D i).mulVec (s u).ofLp - d i) ≠ (0 : EuclideanSpace ℝ (Fin (c i))) :=
    fun u hu i hi h0 ↦ (mem_groupStratum_iff.mp (hF_sub (hsU_sub (mem_image_of_mem s hu)))).2
      i hi (congrArg WithLp.ofLp h0)
  have hg_cont : ContinuousOn g_grad (s '' U) := by
    rintro _ ⟨u, hu, rfl⟩; refine (continuousAt_finset_sum _ fun i hi ↦ ?_).continuousWithinAt
    rw [Finset.mem_filter] at hi
    let aff : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (c i)) :=
      fun x ↦ WithLp.toLp 2 ((D i).mulVec x.ofLp - d i)
    have haff_cont : Continuous aff := by
      rw [show aff = _ from toLp_mulVec_sub_eq (D i) (d i)]
      exact (D i).toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const
    exact ContinuousAt.comp (g := ⇑(D i)ᵀ.toEuclideanLin.toContinuousLinearMap)
      (f := fun x ↦ lpNormGrad p (aff x))
      (D i)ᵀ.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt
      (ContinuousAt.comp (g := lpNormGrad p) (f := aff)
        (hasGradientAt_lpNorm_of_ne_zero hp (hne_off u hu i hi.2)).2 haff_cont.continuousAt)
  have hd_cont : ContinuousOn d_map (U ×ˢ V) :=
    ((continuous_subtype_val.comp eW_orth.continuous).comp continuous_snd).continuousOn.add
      (hg_cont.comp (hs_cont.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1)
        fun q hq ↦ mem_image_of_mem s hq.1)
  have hd_inj : ∀ u ∈ U, InjOn (fun v ↦ d_map (u, v)) V := fun _ _ _ _ _ _ heq ↦
    eW_orth.injective (Subtype.ext (add_right_cancel heq))
  have hf_gamma := inGamma0_groupSparsityFun hp.le c D d
  have hd_sub : ∀ u ∈ U, ∀ v ∈ V,
      d_map (u, v) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (groupSparsityFun p c D d) (s u) := by
    intro u hu v hv
    have hnorm_v : ‖(eW_orth v).1‖ ≤ r_V := by
      change ‖(eW_orth v : Wᗮ)‖ ≤ r_V; rw [eW_orth.norm_map]; exact mem_closedBall_zero_iff.mp hv
    obtain ⟨y, hy_off, hy_in, hy_eq⟩ := hrV_sub (eW_orth v).1 (eW_orth v).2 hnorm_v
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin n))) (groupSparsityFun_ne_bot p c D d)
      (groupSparsityFun_ne_top p c D d (s u))).mpr fun z _ ↦ ?_
    rw [toReal_groupSparsityFun, toReal_groupSparsityFun, innerₗ_apply_apply]
    have hsplit (w : EuclideanSpace ℝ (Fin n)) := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ I) (fun i ↦ ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec w.ofLp - d i)‖)).symm
    have hsu_in : ∑ i ∈ Finset.univ.filter (· ∈ I),
        ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec (s u).ofLp - d i)‖ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have h0 := mem_groupActiveFlat_iff.mp (hflat_mem (eW u)) i (Finset.mem_filter.mp hi).2
        have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
        rw [h0, WithLp.toLp_zero, norm_zero]
    have hin_bound : ⟪z - s u, (eW_orth v).1⟫_ℝ ≤
        ∑ i ∈ Finset.univ.filter (· ∈ I),
          ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec z.ofLp - d i)‖ := by
      rw [hy_eq, inner_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I),
        Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ I)) (fun i hi ↦ by
          simp [hy_off i (Finset.mem_filter.mp hi).2]), add_zero]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiI := (Finset.mem_filter.mp hi).2
      have hsu0 := mem_groupActiveFlat_iff.mp (hflat_mem (eW u)) i hiI
      have hdiff : (D i).toEuclideanLin (z - s u) = WithLp.toLp 2 ((D i).mulVec z.ofLp - d i) := by
        ext j; have hsu_j := sub_eq_zero.mp (congrFun hsu0 j)
        rw [map_sub, PiLp.sub_apply, ← mulVec_apply_eq_toEuclideanLin,
          ← mulVec_apply_eq_toEuclideanLin, hsu_j]; rfl
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (D i),
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hdiff]
      exact hy_in i hiI (WithLp.toLp 2 ((D i).mulVec z.ofLp - d i))
    have hoff_bound : (∑ i ∈ Finset.univ.filter (· ∉ I),
          ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec (s u).ofLp - d i)‖) +
        ⟪z - s u, g_grad (s u)⟫_ℝ ≤
        ∑ i ∈ Finset.univ.filter (· ∉ I),
          ‖WithLp.toLp (ENNReal.ofReal p) ((D i).mulVec z.ofLp - d i)‖ := by
      dsimp only [g_grad]; rw [inner_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi ↦
        offTerm_grad_mem_subdiff hp (D i) (d i) (hne_off u hu i (Finset.mem_filter.mp hi).2) z
    rw [hsplit (s u), hsplit z, hsu_in, zero_add,
      show ⟪z - s u, d_map (u, v)⟫_ℝ = ⟪z - s u, (eW_orth v).1⟫_ℝ + ⟪z - s u, g_grad (s u)⟫_ℝ from
        inner_add_right _ _ _]
    linarith
  have hpos := regularizedGaussian_pos_of_subdiff_param hm_le μ hS hf_gamma
    hU_comp hU_int hs_cont.continuousOn hs_inj.injOn (isCompact_closedBall 0 r_V)
    hV_int hd_cont hd_inj hd_sub
  have hm_prox := measurable_variableMetricProx hS.inv hf_gamma
  rw [regularizedGaussian_def, Measure.map_apply hm_prox
    (hU_comp.image hs_cont).isClosed.measurableSet] at hpos
  rw [regularizedGaussian_def, Measure.map_apply hm_prox hF_meas]
  exact hpos.trans_le (measure_mono (preimage_mono hsU_sub))

private lemma exists_not_mem_hyperplanes_in_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Finite ι] {r : ℝ} (hr : 0 < r)
    {φ : ι → E →ₗ[ℝ] ℝ} {α : ι → ℝ} (hne : ∀ q, ∃ w : E, φ q w ≠ α q) :
    ∃ z ∈ ball (0 : E) r, ∀ q, φ q z ≠ α q := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∃ z ∈ ball (0 : E) r, ∀ q ∈ s, φ q z ≠ α q from
    let ⟨z, hz, hall⟩ := this Finset.univ; ⟨z, hz, fun q ↦ hall q (Finset.mem_univ q)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨0, mem_ball_self hr, by simp⟩
  | @insert q₀ s hq₀ ih =>
    obtain ⟨z₀, hz₀_ball, hz₀_s⟩ := ih
    by_cases h0 : φ q₀ z₀ ≠ α q₀
    · exact ⟨z₀, hz₀_ball, (Finset.forall_mem_insert q₀ s _).2 ⟨h0, hz₀_s⟩⟩
    push Not at h0; obtain ⟨w, hw⟩ := hne q₀
    have hv : φ q₀ (w - z₀) ≠ 0 := by rw [map_sub, h0]; exact sub_ne_zero.mpr hw
    let v := w - z₀
    have hcont (q : ι) : Continuous (fun t : ℝ ↦ φ q (z₀ + t • v)) := by
      rw [show (fun t : ℝ ↦ φ q (z₀ + t • v)) = fun t ↦ φ q z₀ + t * φ q v by
        ext t; simp [map_add, map_smul]]; fun_prop
    have hev_s : ∀ᶠ t : ℝ in 𝓝 0, ∀ q ∈ s, φ q (z₀ + t • v) ≠ α q := by
      rw [Finset.eventually_all]
      exact fun q hqs ↦ (isOpen_ne_fun (hcont q) continuous_const).mem_nhds
        (by simpa using hz₀_s q hqs)
    have hev_ball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + t • v ∈ ball (0 : E) r :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa using isOpen_ball.mem_nhds hz₀_ball)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_s.and hev_ball)
    have ht₁_dist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; exact half_lt_self hδ_pos
    refine ⟨z₀ + (δ / 2) • v, (hδ ht₁_dist).2,
      (Finset.forall_mem_insert q₀ s _).2 ⟨?_, (hδ ht₁_dist).1⟩⟩
    rw [map_add, map_smul, smul_eq_mul, h0]; intro heq
    exact mul_ne_zero (half_pos hδ_pos).ne' hv (add_left_cancel (heq.trans (add_zero _).symm))

/-- **Positive regularized Gaussian probability on group-sparse strata.** For `1 ≤ p`, `S.PosDef`,
`I ⊆ Fin k`, and compact `F_I ⊆ groupStratum c D d I` containing
`ball x₀ r ∩ groupActiveFlat c D d I` (`x₀ ∈ F_I`, `r > 0`),
`0 < regularizedGaussian μ S (groupSparsityFun p c D d) F_I`. -/
theorem regularizedGaussian_groupSparsity_pos {n k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (I : Set (Fin k)) {F_I : Set (EuclideanSpace ℝ (Fin n))} (hF_comp : IsCompact F_I)
    (hF_sub : F_I ⊆ groupStratum c D d I)
    (hrel : ∃ x₀ ∈ F_I, ∃ r > 0, ball x₀ r ∩ groupActiveFlat c D d I ⊆ F_I) :
    0 < regularizedGaussian μ S (groupSparsityFun p c D d) F_I := by
  classical
  rcases lt_or_eq_of_le hp with hp_gt | rfl
  · exact regularizedGaussian_groupSparsity_pos_of_one_lt hp_gt c D d μ hS I
      hF_comp.isClosed.measurableSet hF_sub hrel
  let Q := Σ i : Fin k, Fin (c i); let N := Fintype.card Q
  let eqv : Fin N ≃ Q := (Fintype.equivFin Q).symm; let c' : Fin N → ℕ := fun _ ↦ 1
  let R : ∀ m : Fin N, Matrix (Fin (c' m)) (Fin n) ℝ :=
    fun m ↦ Matrix.of fun _ j ↦ D (eqv m).1 (eqv m).2 j
  let δ : ∀ m : Fin N, Fin (c' m) → ℝ := fun m _ ↦ d (eqv m).1 (eqv m).2
  have hrow_eval (m : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
      (R m).mulVec x.ofLp 0 - δ m 0 = ((D (eqv m).1).mulVec x.ofLp - d (eqv m).1) (eqv m).2 := by
    simp [R, δ, Matrix.mulVec, dotProduct]
  have hfun_eq : groupSparsityFun 1 c D d = groupSparsityFun 2 c' R δ := by
    ext x; rw [groupSparsityFun_def, groupSparsityFun_def]; congr 1
    have hlhs (i : Fin k) : ‖WithLp.toLp (ENNReal.ofReal (1 : ℝ)) ((D i).mulVec x.ofLp - d i)‖ =
        ∑ j : Fin (c i), |((D i).mulVec x.ofLp - d i) j| := by
      rw [PiLp.norm_eq_sum (by simp : 0 < (ENNReal.ofReal (1 : ℝ)).toReal)]; simp [Real.norm_eq_abs]
    have hrhs (m : Fin N) : ‖WithLp.toLp (ENNReal.ofReal (2 : ℝ)) ((R m).mulVec x.ofLp - δ m)‖ =
        |((D (eqv m).1).mulVec x.ofLp - d (eqv m).1) (eqv m).2| := by
      rw [PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal (2 : ℝ)).toReal),
        show (ENNReal.ofReal (2 : ℝ)).toReal = 2 by norm_num, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, Pi.sub_apply, hrow_eval m x]
      rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_abs]
    simp_rw [hlhs, hrhs]
    rw [Equiv.sum_comp eqv (fun q : Q ↦ |((D q.1).mulVec x.ofLp - d q.1) q.2|)]
    exact (Fintype.sum_sigma (f := fun q : Q ↦ |((D q.1).mulVec x.ofLp - d q.1) q.2|)).symm
  obtain ⟨x₀, hx₀F, r₀, hr₀_pos, hball_sub⟩ := hrel
  have hx₀_flat := groupStratum_subset_groupActiveFlat c D d I (hF_sub hx₀F)
  let I' : Set (Fin N) :=
    {m : Fin N | ∀ x ∈ groupActiveFlat c D d I, (R m).mulVec x.ofLp - δ m = 0}
  have hflat_eq : groupActiveFlat c' R δ I' = groupActiveFlat c D d I := Set.ext fun x ↦ by
    simp only [mem_groupActiveFlat_iff]
    refine ⟨fun hx i hi ↦ funext fun j ↦ ?_, fun hx m hmI' ↦ hmI' x hx⟩
    let m := eqv.symm ⟨i, j⟩
    have hmI' : m ∈ I' := fun y hy ↦ funext fun r ↦ by
      fin_cases r; change (R m).mulVec y.ofLp 0 - δ m 0 = 0
      rw [hrow_eval m y, show eqv m = ⟨i, j⟩ from eqv.apply_symm_apply ⟨i, j⟩]
      exact congrFun (hy i hi) j
    have hx_m : (R m).mulVec x.ofLp 0 - δ m 0 = 0 := congrFun (hx m hmI') 0
    rwa [hrow_eval m x, show eqv m = ⟨i, j⟩ from eqv.apply_symm_apply ⟨i, j⟩] at hx_m
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ i ∈ I, LinearMap.ker (D i).toEuclideanLin
  have hW_iff := activeFlat_add_mem_iff_mem_ker hx₀_flat
  let J := {m : Fin N // m ∉ I'}
  let φ : J → W →ₗ[ℝ] ℝ := fun m ↦
    ((EuclideanSpace.proj (0 : Fin (c' m.1))).toLinearMap.comp (R m.1).toEuclideanLin).comp
      W.subtype
  let α : J → ℝ := fun m ↦ δ m.1 0 - ((R m.1).mulVec x₀.ofLp) 0
  have hφ_eval (m : J) (w : W) : φ m w = ((R m.1).mulVec w.1.ofLp) 0 :=
    (mulVec_apply_eq_toEuclideanLin (R m.1) w.1 0).symm
  have hne_J (m : J) : ∃ w : W, φ m w ≠ α m := by
    by_contra! hall; apply m.2; intro x hx
    have h0 := hall ⟨x - x₀, (hW_iff (x - x₀)).mp (by simpa using hx)⟩
    rw [hφ_eval] at h0; simp only [α, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply] at h0
    ext r; fin_cases r; change (R m.1).mulVec x.ofLp 0 - δ m.1 0 = 0; linarith
  obtain ⟨z₁, hz₁_ball, hz₁_ne⟩ := exists_not_mem_hyperplanes_in_ball (half_pos hr₀_pos) hne_J
  let x₁ : EuclideanSpace ℝ (Fin n) := x₀ + z₁.1
  have hx₁_flat : x₁ ∈ groupActiveFlat c D d I := (hW_iff z₁.1).mpr z₁.2
  have hx₁_ball : x₁ ∈ ball x₀ (r₀ / 2) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [mem_ball_zero_iff, Submodule.norm_coe] using hz₁_ball
  have hx₁_off (m : Fin N) (hm : m ∉ I') : (R m).mulVec x₁.ofLp - δ m ≠ 0 := fun h0 ↦ by
    have h00 : (R m).mulVec x₁.ofLp 0 - δ m 0 = 0 := congrFun h0 0
    simp only [x₁, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply] at h00
    have hne := hz₁_ne ⟨m, hm⟩; rw [hφ_eval] at hne; exact hne (by dsimp only [α]; linarith)
  have hopen_off : IsOpen {x : EuclideanSpace ℝ (Fin n) |
      ∀ m : Fin N, m ∉ I' → (R m).mulVec x.ofLp - δ m ≠ 0} := by
    rw [show {x : EuclideanSpace ℝ (Fin n) |
        ∀ m : Fin N, m ∉ I' → (R m).mulVec x.ofLp - δ m ≠ 0} =
        ⋂ m ∈ Finset.univ.filter (· ∉ I'),
          {x : EuclideanSpace ℝ (Fin n) | ((R m).mulVec x.ofLp) 0 ≠ δ m 0} by
      ext x; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun m ↦ forall_congr' fun _ ↦
        ⟨fun h h0 ↦ h (by ext r; fin_cases r; exact sub_eq_zero.mpr h0),
          fun h h0 ↦ h (sub_eq_zero.mp (congrFun h0 0))⟩]
    refine isOpen_biInter_finset fun m _ ↦ isOpen_ne_fun ?_ continuous_const
    rw [funext fun x ↦ mulVec_apply_eq_toEuclideanLin (R m) x 0]
    exact (PiLp.continuous_apply 2 _ 0).comp (R m).toEuclideanLin.toContinuousLinearMap.continuous
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hopen_off x₁ hx₁_off
  let r₁ := min (r₀ / 4) (r₂ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (half_pos hr₂_pos)
  let F' : Set (EuclideanSpace ℝ (Fin n)) := closedBall x₁ r₁ ∩ groupActiveFlat c' R δ I'
  have hflat_closed : IsClosed (groupActiveFlat c' R δ I') := by
    rw [groupActiveFlat_def, show {x : EuclideanSpace ℝ (Fin n) |
        ∀ m ∈ I', (R m).mulVec x.ofLp - δ m = 0} =
        ⋂ m ∈ I', {x | (R m).toEuclideanLin x - WithLp.toLp 2 (δ m) = 0} by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun m ↦ forall_congr' fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · ext r; rw [PiLp.sub_apply, ← mulVec_apply_eq_toEuclideanLin]; exact congrFun h r
      · ext r; have hr := congrArg (fun u : EuclideanSpace ℝ (Fin (c' m)) ↦ u r) h
        simp only [PiLp.sub_apply, PiLp.zero_apply, ← mulVec_apply_eq_toEuclideanLin] at hr
        exact hr]
    exact isClosed_biInter fun m _ ↦ isClosed_eq
      ((R m).toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const) continuous_const
  have hF'_meas : MeasurableSet F' := (isClosed_closedBall.inter hflat_closed).measurableSet
  have hF'_sub_F : F' ⊆ F_I := by
    rintro x ⟨hx_cb, hx_fl⟩; refine hball_sub ⟨?_, hflat_eq ▸ hx_fl⟩; rw [mem_ball]
    have hr1 : r₁ ≤ r₀ / 4 := min_le_left _ _
    linarith [dist_triangle x x₁ x₀, mem_closedBall.mp hx_cb, mem_ball.mp hx₁_ball]
  have hF'_stratum : F' ⊆ groupStratum c' R δ I' := fun x ⟨hx_cb, hx_fl⟩ ↦
    mem_groupStratum_iff.mpr ⟨mem_groupActiveFlat_iff.mp hx_fl, hr₂_sub <| mem_ball.mpr <|
      (mem_closedBall.mp hx_cb).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))⟩
  have hF'_rel : ∃ y₀ ∈ F', ∃ ρ > 0, ball y₀ ρ ∩ groupActiveFlat c' R δ I' ⊆ F' :=
    ⟨x₁, ⟨mem_closedBall_self hr₁_pos.le, hflat_eq.symm ▸ hx₁_flat⟩, r₁, hr₁_pos,
      fun _ ⟨hy_b, hy_fl⟩ ↦ ⟨ball_subset_closedBall hy_b, hy_fl⟩⟩
  have hpos_F' := regularizedGaussian_groupSparsity_pos_of_one_lt one_lt_two c' R δ μ hS I'
    hF'_meas hF'_stratum hF'_rel
  have hm_prox := measurable_variableMetricProx hS.inv (inGamma0_groupSparsityFun one_le_two c' R δ)
  rw [regularizedGaussian_def, Measure.map_apply hm_prox hF'_meas] at hpos_F'
  rw [hfun_eq, regularizedGaussian_def, Measure.map_apply hm_prox hF_comp.isClosed.measurableSet]
  exact hpos_F'.trans_le (measure_mono (preimage_mono hF'_sub_F))

/-- Random-variable event probability form of `regularizedGaussian_groupSparsity_pos`. -/
theorem prob_variableMetricProx_groupSparsity_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {n k : ℕ} {X : Ω₀ → EuclideanSpace ℝ (Fin n)} {p : ℝ} (hp : 1 ≤ p)
    (c : Fin k → ℕ) (D : ∀ i, Matrix (Fin (c i)) (Fin n) ℝ) (d : ∀ i, Fin (c i) → ℝ)
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian μ S) P) (I : Set (Fin k))
    {F_I : Set (EuclideanSpace ℝ (Fin n))} (hF_comp : IsCompact F_I)
    (hF_sub : F_I ⊆ groupStratum c D d I)
    (hrel : ∃ x₀ ∈ F_I, ∃ r > 0, ball x₀ r ∩ groupActiveFlat c D d I ⊆ F_I) :
    0 < P {ω | TauCeti.variableMetricProx S⁻¹ (groupSparsityFun p c D d) (X ω) ∈ F_I} := by
  have hlaw := hasLaw_variableMetricProx hS (inGamma0_groupSparsityFun hp c D d) hX
  have hpos := regularizedGaussian_groupSparsity_pos hp c D d μ hS I hF_comp hF_sub hrel
  rwa [← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hF_comp.isClosed.measurableSet] at hpos

/-- Planar counterexample (`n = 2, k = 1, p = 2`) to Theorem 2.5 without relative-interior
nonemptiness: `F_I = {0}` inside `groupStratum c D d I` (`= {0} × ℝ`) has probability `0`. -/
theorem groupSparsity_singleton_eq_zero :
    let c : Fin 1 → ℕ := fun _ ↦ 1
    let D : ∀ i : Fin 1, Matrix (Fin (c i)) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let d : ∀ i : Fin 1, Fin (c i) → ℝ := fun _ _ ↦ 0
    let I : Set (Fin 1) := {0}
    let F_I : Set (EuclideanSpace ℝ (Fin 2)) := {0}
    (1 : ℝ) ≤ 2 ∧ F_I.Nonempty ∧ IsCompact F_I ∧ F_I ⊆ groupStratum c D d I ∧
      regularizedGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (groupSparsityFun 2 c D d) F_I = 0 := by
  intro c D d I F_I; have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hF_comp : IsCompact F_I := isCompact_singleton
  have hF_sub : F_I ⊆ groupStratum c D d I := fun x hx ↦ by
    rw [mem_singleton_iff.mp hx, mem_groupStratum_iff]
    exact ⟨fun i _ ↦ by ext j; simp [d],
      fun i hi ↦ by fin_cases i; exact absurd (mem_singleton 0) hi⟩
  have hf_eq (x : EuclideanSpace ℝ (Fin 2)) : (groupSparsityFun 2 c D d x).toReal = |x 0| := by
    rw [toReal_groupSparsityFun, Fin.sum_univ_one,
      PiLp.norm_eq_sum (show 0 < (ENNReal.ofReal (2 : ℝ)).toReal by norm_num),
      show (ENNReal.ofReal (2 : ℝ)).toReal = 2 by norm_num, Fin.sum_univ_one, WithLp.ofLp_toLp,
      show ((D 0).mulVec x.ofLp - d 0) 0 = x 0 by simp [D, d, Matrix.mulVec, dotProduct],
      Real.norm_eq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_abs]
  have hprob0 : regularizedGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (groupSparsityFun 2 c D d) F_I = 0 := by
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hmem : WithLp.toLp 2 ![(0 : ℝ), 1] ∈ H := htop ▸ Submodule.mem_top
      simp [H, EuclideanSpace.proj] at hmem
    have hf_gamma := inGamma0_groupSparsityFun h12 c D d
    have hpre_sub : (TauCeti.variableMetricProx (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        (groupSparsityFun 2 c D d)) ⁻¹' F_I ⊆ (H : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx; rw [inv_one] at hx
      have hz0 : TauCeti.variableMetricProx (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (groupSparsityFun 2 c D d) x = 0 := mem_singleton_iff.mp hx
      have hsub := TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential
        Matrix.PosDef.one hf_gamma.isProper hf_gamma.convex_epigraph hf_gamma.lowerSemicontinuous x
      rw [hz0, sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hsub
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hpos := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin 2))) hsub (groupSparsityFun_ne_top 2 c D d e₁)
      have hneg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin 2))) hsub (groupSparsityFun_ne_top 2 c D d (-e₁))
      have he₁_in : ⟪e₁ - 0, x⟫_ℝ = x 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, e₁, dotProduct]
      have hne₁_in : ⟪-e₁ - 0, x⟫_ℝ = -x 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, e₁, dotProduct]
      rw [innerₗ_apply_apply, he₁_in, hf_eq 0, hf_eq e₁,
        show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl, show e₁ 0 = 0 from rfl,
        abs_zero] at hpos
      rw [innerₗ_apply_apply, hne₁_in, hf_eq 0, hf_eq (-e₁),
        show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl, show (-e₁) 0 = 0 by simp [e₁],
        abs_zero] at hneg
      simpa [H, EuclideanSpace.proj] using (by linarith : x 1 = 0)
    have hgauss_ac : multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≪ volume := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
      exact withDensity_absolutelyContinuous volume _
    rw [regularizedGaussian_def, Measure.map_apply
      (measurable_variableMetricProx Matrix.PosDef.one.inv hf_gamma)
      hF_comp.isClosed.measurableSet]
    exact measure_mono_null hpre_sub (hgauss_ac (Measure.addHaar_submodule volume H hH_ne))
  exact ⟨h12, singleton_nonempty 0, hF_comp, hF_sub, hprob0⟩
end MainTheorem
end Papers.arxiv_2302_07012
