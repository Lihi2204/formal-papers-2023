module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2306_12534.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Probability.Moments.HansonWright

/-!
# Concentration Inequalities for Rademacher and Sub-Gaussian Projections (Appendix A.1–A.3)

This module proves Lemmas A.1–A.3 of Appendix A of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`), unconditionally
under standard Lean axioms, together with explicit counterexamples to the missing factor of `2`
in the literal two-sided displays:

- **Lemma A.1 (`lem:khintchine`, `main.tex:1595-1601`)**: `khintchine_inequality`,
  `rademacher_inner_tail`, `rademacherSphere_inner_tail_of_norm_le_one`,
  `rademacherSphere_inner_tail_mul_norm`, `rademacher_sum_norm_tail`, and
  `khintchine_literal_counterexample`.
- **Lemma A.2 (Sub-Gaussian projection, `main.tex:1604-1614`)**: `subGaussianNorm`,
  `hasSubgaussianMGF_of_subGaussianNorm_le`, `subgaussian_projection_concentration` (via
  `TauCeti.Probability.Moments.HansonWright`), and
  `subgaussian_projection_literal_counterexample`.
- **Lemma A.3 (`lem:projection-prob`, `main.tex:1618-1624`)**:
  `rademacher_projection_concentration` and `rademacher_projection_literal_counterexample`.
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2306_12534

/-! ### 1. Uniform Rademacher Measure Bridge and Khintchine's Inequality (Lemma A.1) -/

/-- Bridging `uniformProb` on `J → Bool` to `rademacherProductMeasure J`. -/
theorem uniformProb_eq_rademacherProductMeasure_real {J : Type*} [Fintype J] [DecidableEq J]
    (p : (J → Bool) → Prop) :
    uniformProb p = (rademacherProductMeasure J).real {ω : J → Bool | p ω} := by
  classical
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hμ₀_real : ∀ b : Bool, μ₀.real {b} = 1 / 2 := by
    intro b
    rw [← integral_indicator_one (MeasurableSet.singleton b)]
    cases b <;> simp [μ₀, integral_bernoulliMeasure]; norm_num
  have hmeas_sing : ∀ ω : J → Bool,
      rademacherProductMeasure J {ω} = ENNReal.ofReal (1 / 2) ^ Fintype.card J := by
    intro ω
    have hpi_sing : ({ω} : Set (J → Bool)) = Set.univ.pi (fun j : J => {ω j}) := by
      ext x; simp [Set.mem_pi, funext_iff]
    rw [rademacherProductMeasure_def, hpi_sing, Measure.pi_pi]
    change ∏ j : J, μ₀ {ω j} = _
    have hprod : ∏ j : J, μ₀ {ω j} = ∏ _j : J, ENNReal.ofReal (1 / 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ {ω j})]
      exact congrArg ENNReal.ofReal (hμ₀_real (ω j))
    rw [hprod, Finset.prod_const, Finset.card_univ]
  let S : Finset (J → Bool) := Finset.univ.filter p
  have hS : (S : Set (J → Bool)) = {ω : J → Bool | p ω} := by
    ext ω; simp [S]
  have hS_union : (S : Set (J → Bool)) = ⋃ ω ∈ S, ({ω} : Set (J → Bool)) := by
    ext ω; simp
  have hmeas_S : rademacherProductMeasure J (S : Set (J → Bool)) =
      (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ^ Fintype.card J := by
    rw [hS_union, measure_biUnion_finset
      (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun ω _ => by
        have hpi : ({ω} : Set (J → Bool)) = Set.univ.pi (fun j : J => {ω j}) := by
          ext x; simp [Set.mem_pi, funext_iff]
        rw [hpi]
        exact MeasurableSet.univ_pi fun j => MeasurableSet.singleton (ω j))]
    simp_rw [hmeas_sing]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hS, measureReal_def, hmeas_S, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    uniformProb_eq_div, countPred_eq_card_filter p]
  simp only [S, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- Two-sided Rademacher inner-product tail bound for arbitrary `x ∈ ℝ^n` and `u ≥ 0`:
$\Pr_{\sigma \sim \{-1, 1\}^n}[|\langle \sigma, x \rangle| \ge u] \le
2 \exp(-u^2 / (2 \|x\|_2^2))$. -/
theorem rademacher_inner_tail {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {u : ℝ} (hu : 0 ≤ u) :
    uniformProb (fun σ : Fin n → Bool =>
      u ≤ |⟪rademacherEuclideanVec (Fin n) σ, x⟫_ℝ|) ≤
      2 * Real.exp (-(u ^ 2 / (2 * ‖x‖ ^ 2))) := by
  rw [uniformProb_eq_rademacherProductMeasure_real]
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_right, abs_zero, norm_zero, sq, mul_zero, div_zero, neg_zero, exp_zero,
      mul_one]
    by_cases hu0 : u = 0
    · subst hu0
      have := ProbabilityTheory.instIsProbabilityMeasureRademacherProductMeasure (Fin n)
      have hle : (rademacherProductMeasure (Fin n)).real {ω : Fin n → Bool | (0 : ℝ) ≤ 0} ≤ 1 := by
        simp
      linarith
    · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hempty : {ω : Fin n → Bool | u ≤ 0} = ∅ := by
        ext ω; simp [not_le.mpr hpos]
      rw [hempty]; norm_num
  · have hsub : HasSubgaussianMGF (fun σ => ⟪x, rademacherEuclideanVec (Fin n) σ⟫_ℝ)
        (‖x‖₊ ^ 2 * 1) (rademacherProductMeasure (Fin n)) :=
      (isSubgaussianVec_rademacherEuclideanVec (Fin n)).hasSubgaussianMGF_inner x
    have hc_pos : (0 : ℝ≥0) < ‖x‖₊ ^ 2 * 1 := by
      rw [mul_one]
      exact pow_pos (nnNorm_pos.mpr hx) 2
    have htail := hsub.measure_abs_ge_le hc_pos hu
    have hset : {ω : Fin n → Bool | u ≤ |⟪rademacherEuclideanVec (Fin n) ω, x⟫_ℝ|} =
        {ω : Fin n → Bool | u ≤ |⟪x, rademacherEuclideanVec (Fin n) ω⟫_ℝ|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [real_inner_comm]
    rw [hset]
    refine htail.trans_eq ?_
    congr 2
    simp only [mul_one, NNReal.coe_pow, coe_nnNorm]
    ring

/-- **Khintchine's / Hoeffding's inequality** (repaired Lemma \ref{lem:khintchine},
`main.tex:1595-1601`, with the standard two-sided prefactor `2` and explicit constants `c₁ = 1`,
`c₂ = 1/2`): for any nonzero `x ∈ ℝ^n` and `t ≥ 0`,
$\Pr_{\sigma \sim \{-1,1\}^n}[|\langle \sigma, x \rangle| \ge t \|x\|_2] \le 2 \exp(-t^2 / 2)$. -/
theorem khintchine_inequality {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    uniformProb (fun σ : Fin n → Bool =>
      t * ‖x‖ ≤ |⟪rademacherEuclideanVec (Fin n) σ, x⟫_ℝ|) ≤
      2 * Real.exp (-(t ^ 2 / 2)) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := rademacher_inner_tail x (mul_nonneg ht (norm_nonneg x))
  refine h.trans_eq ?_
  congr 2
  field_simp [hnorm]

/-- **Counterexample to the literal statement of Lemma \ref{lem:khintchine} (`main.tex:1599`)**:
without the two-sided prefactor `2`, no constants `c₁, c₂ > 0` satisfy
$\Pr[|\sum \sigma_i x_i| \ge c_1 t \|x\|_2] \le \exp(-c_2 t^2)$ for all `n, x, t > 0`
(witness: `n = 1`, `x = (1)`, `t = 1 / (2 c₁)`). -/
theorem khintchine_literal_counterexample :
    ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      ∃ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        x ≠ 0 ∧ 0 < t ∧
        Real.exp (-(c₂ * t ^ 2)) <
          uniformProb (fun σ : Fin n → Bool =>
            c₁ * t * ‖x‖ ≤ |⟪rademacherEuclideanVec (Fin n) σ, x⟫_ℝ|) := by
  intro c₁ c₂ hc₁ hc₂
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  refine ⟨1, e₀, 1 / (2 * c₁), ?_, by positivity, ?_⟩
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
    simp [e₀] at this
  · have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    have hinner : ∀ σ : Fin 1 → Bool,
        |⟪rademacherEuclideanVec (Fin 1) σ, e₀⟫_ℝ| = 1 := by
      intro σ
      simp only [e₀, EuclideanSpace.inner_single_right, rademacherEuclideanVec_apply]
      cases σ 0 <;> norm_num
    have htrue : ∀ σ : Fin 1 → Bool,
        (c₁ * (1 / (2 * c₁)) * ‖e₀‖ ≤
          |⟪rademacherEuclideanVec (Fin 1) σ, e₀⟫_ℝ|) ↔ True := by
      intro σ
      rw [hnorm, hinner σ]
      have hhalf : c₁ * (1 / (2 * c₁)) * 1 = 1 / 2 := by field_simp [hc₁.ne']
      rw [hhalf]; norm_num
    rw [uniformProb_congr htrue, uniformProb_const_true]
    have hneg : -(c₂ * (1 / (2 * c₁)) ^ 2) < 0 := by
      have : 0 < c₂ * (1 / (2 * c₁)) ^ 2 := by positivity
      linarith
    exact Real.exp_lt_one_iff.mpr hneg

/-- Tail bound for the inner product of a uniform scaled hypercube vector
$\mathbf{v} \sim \frac{1}{\sqrt{d}}\{-1, 1\}^d$ with any fixed vector `x ∈ ℝ^d` (`‖x‖ ≤ 1`). -/
theorem rademacherSphere_inner_tail_of_norm_le_one {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    uniformProb (fun v : Fin d → Bool =>
      t ≤ |⟪rademacherSphereVec d v, x⟫_ℝ|) ≤
      2 * Real.exp (-(d * t ^ 2 / 2)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have heq : uniformProb (fun v : Fin d → Bool =>
      t ≤ |⟪rademacherSphereVec d v, x⟫_ℝ|) =
      uniformProb (fun v : Fin d → Bool =>
        Real.sqrt d * t ≤ |⟪rademacherEuclideanVec (Fin d) v, x⟫_ℝ|) := by
    refine uniformProb_congr fun v => ?_
    rw [rademacherSphereVec_def, inner_smul_left, starRingEnd_apply, star_trivial, abs_mul,
      abs_of_pos (inv_pos.mpr hsqrt_pos), inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
  rw [heq]
  by_cases hx0 : x = 0
  · subst hx0
    by_cases ht0 : t = 0
    · subst ht0
      simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, exp_zero, mul_one]
      have hle := uniformProb_le_one (fun v : Fin d → Bool =>
        (0 : ℝ) ≤ |⟪rademacherEuclideanVec (Fin d) v, 0⟫_ℝ|)
      linarith
    · have ht_pos : 0 < Real.sqrt d * t := mul_pos hsqrt_pos (lt_of_le_of_ne ht (Ne.symm ht0))
      have hfalse : ∀ v : Fin d → Bool,
          (Real.sqrt d * t ≤ |⟪rademacherEuclideanVec (Fin d) v, 0⟫_ℝ|) ↔ False := by
        intro v; simp [not_le.mpr ht_pos]
      rw [uniformProb_congr hfalse, uniformProb_const_false]
      positivity
  · have h := rademacher_inner_tail x (mul_nonneg hsqrt_pos.le ht)
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hnorm_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hsq : (Real.sqrt d * t) ^ 2 = d * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]
    have hnum_nonneg : 0 ≤ (d : ℝ) * t ^ 2 := by positivity
    have hdiv : (d : ℝ) * t ^ 2 / 2 ≤ (Real.sqrt d * t) ^ 2 / (2 * ‖x‖ ^ 2) := by
      rw [hsq]
      exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) (by linarith)
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdiv)) (by norm_num))

/-- Tail bound for the inner product of `rademacherSphereVec d v` with an arbitrary `x ∈ ℝ^d`
at threshold `t * ‖x‖` (`t > 0`). -/
theorem rademacherSphere_inner_tail_mul_norm {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    uniformProb (fun v : Fin d → Bool =>
      t * ‖x‖ < |⟪rademacherSphereVec d v, x⟫_ℝ|) ≤
      2 * Real.exp (-(d * t ^ 2 / 2)) := by
  by_cases hx : x = 0
  · subst hx
    have hfalse : ∀ v : Fin d → Bool,
        (t * ‖(0 : EuclideanSpace ℝ (Fin d))‖ < |⟪rademacherSphereVec d v, 0⟫_ℝ|) ↔ False := by
      intro v; simp
    rw [uniformProb_congr hfalse, uniformProb_const_false]
    positivity
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin d) := (‖x‖)⁻¹ • x
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have hle := rademacherSphere_inner_tail_of_norm_le_one hd hu ht.le
    refine (uniformProb_mono fun v hv => ?_).trans hle
    have hrew : |⟪rademacherSphereVec d v, u⟫_ℝ| = |⟪rademacherSphereVec d v, x⟫_ℝ| / ‖x‖ := by
      simp only [u, inner_smul_right, inv_mul_eq_div]
      rw [abs_div, abs_of_pos hnx]
    rw [hrew, le_div_iff₀ hnx]
    exact hv.le

/-- Coordinate-wise Hoeffding norm tail for the sum of `m` i.i.d. uniform scaled Rademacher
vectors $\sum_{i=1}^m \mathbf{v}_i$ (`1 ≤ d`, `1 ≤ m`):
$\Pr[\|\sum_{i=1}^m \mathbf{v}_i\|_2 \ge t] \le 2 d \exp(-t^2 / (2 m))$. -/
theorem rademacher_sum_norm_tail {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    uniformProb (fun V : Fin m → Fin d → Bool =>
      t ≤ ‖∑ i : Fin m, rademacherSphereVec d (V i)‖) ≤
      2 * (d : ℝ) * Real.exp (-(t ^ 2 / (2 * m))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hcoord : ∀ V : Fin m → Fin d → Bool,
      t ≤ ‖∑ i : Fin m, rademacherSphereVec d (V i)‖ →
      ∃ j : Fin d, j ∈ (Finset.univ : Finset (Fin d)) ∧
        t / Real.sqrt d ≤ |(∑ i : Fin m, rademacherSphereVec d (V i)) j| := by
    intro V hV
    by_contra hall
    push Not at hall
    have hlt_sq : ∀ j : Fin d,
        ‖(∑ i : Fin m, rademacherSphereVec d (V i)) j‖ ^ 2 < (t / Real.sqrt d) ^ 2 := by
      intro j
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ (hall j (Finset.mem_univ j)) (abs_nonneg _) (by norm_num)
    have hsum_lt : ∑ j : Fin d, ‖(∑ i : Fin m, rademacherSphereVec d (V i)) j‖ ^ 2 <
        ∑ _j : Fin d, (t / Real.sqrt d) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun j _ => hlt_sq j)
    have hrhs : ∑ _j : Fin d, (t / Real.sqrt d) ^ 2 = t ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']
    have hlhs : ∑ j : Fin d, ‖(∑ i : Fin m, rademacherSphereVec d (V i)) j‖ ^ 2 =
        ‖∑ i : Fin m, rademacherSphereVec d (V i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hlhs, hrhs] at hsum_lt
    have hsq_le : t ^ 2 ≤ ‖∑ i : Fin m, rademacherSphereVec d (V i)‖ ^ 2 :=
      pow_le_pow_left₀ ht hV 2
    linarith
  have hunion := (uniformProb_mono hcoord).trans
    (uniformProb_exists_le (Finset.univ : Finset (Fin d))
      (fun j (V : Fin m → Fin d → Bool) =>
        t / Real.sqrt d ≤ |(∑ i : Fin m, rademacherSphereVec d (V i)) j|))
  refine hunion.trans ?_
  have heach : ∀ j : Fin d,
      uniformProb (fun V : Fin m → Fin d → Bool =>
        t / Real.sqrt d ≤ |(∑ i : Fin m, rademacherSphereVec d (V i)) j|) ≤
        2 * Real.exp (-(t ^ 2 / (2 * m))) := by
    intro j
    let e : (Fin m → Fin d → Bool) ≃ ((Fin m → Bool) × (Fin m → {k : Fin d // k ≠ j} → Bool)) :=
      { toFun := fun V => (fun i => V i j, fun i k => V i k.1)
        invFun := fun p i k => if h : k = j then p.1 i else p.2 i ⟨k, h⟩
        left_inv := fun V => by
          funext i k; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun p => by
          ext i
          · simp
          · next k => simp [k.2] }
    have hcoord_eq : ∀ V : Fin m → Fin d → Bool,
        |(∑ i : Fin m, rademacherSphereVec d (V i)) j| =
          (Real.sqrt d)⁻¹ * |⟪rademacherEuclideanVec (Fin m) (fun i => V i j),
            WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))⟫_ℝ| := by
      intro V
      have hsum_apply : ∀ (s : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin d)),
          (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      have hsum : (∑ i : Fin m, rademacherSphereVec d (V i)) j =
          (Real.sqrt d)⁻¹ *
            ⟪rademacherEuclideanVec (Fin m) (fun i => V i j),
              WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))⟫_ℝ := by
        rw [hsum_apply]
        simp only [rademacherSphereVec_apply, PiLp.inner_apply, rademacherEuclideanVec_apply,
          RCLike.inner_apply, conj_trivial, one_mul, Finset.mul_sum]
      rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_d)]
    have hprob_eq : uniformProb (fun V : Fin m → Fin d → Bool =>
        t / Real.sqrt d ≤ |(∑ i : Fin m, rademacherSphereVec d (V i)) j|) =
        uniformProb (fun σ : Fin m → Bool =>
          t ≤ |⟪rademacherEuclideanVec (Fin m) σ,
            WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))⟫_ℝ|) := by
      classical
      let q : (Fin m → Bool) → Prop := fun σ =>
        t ≤ |⟪rademacherEuclideanVec (Fin m) σ, WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))⟫_ℝ|
      have hp : ∀ V : Fin m → Fin d → Bool,
          (t / Real.sqrt d ≤ |(∑ i : Fin m, rademacherSphereVec d (V i)) j|) ↔ q (e V).1 := by
        intro V
        rw [hcoord_eq V, div_eq_inv_mul, mul_comm (Real.sqrt d)⁻¹ t, mul_comm (Real.sqrt d)⁻¹]
        exact mul_le_mul_iff_left₀ (inv_pos.mpr hsqrt_d)
      rw [uniformProb_congr hp, uniformProb_eq_div, uniformProb_eq_div,
        countPred_eq_card_filter, countPred_eq_card_filter]
      have hcard_bij : (Finset.univ.filter fun V : Fin m → Fin d → Bool => q (e V).1).card =
          (Finset.univ.filter q).card * Fintype.card (Fin m → {k : Fin d // k ≠ j} → Bool) := by
        rw [← Finset.card_univ (α := Fin m → {k : Fin d // k ≠ j} → Bool), ← Finset.card_product]
        refine Finset.card_bij (fun V _ => e V) (fun V hV => ?_)
          (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩,
            Finset.mem_univ _⟩
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1⟩,
            e.apply_symm_apply p⟩
      rw [hcard_bij, Fintype.card_congr e, Fintype.card_prod]
      push_cast
      have hne : (Fintype.card (Fin m → {k : Fin d // k ≠ j} → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hq_eq : (Finset.univ.filter q).card =
          (Finset.univ.filter fun σ : Fin m → Bool =>
            t ≤ |⟪rademacherEuclideanVec (Fin m) σ,
              WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))⟫_ℝ|).card := rfl
      rw [hq_eq]
      field_simp [hne]
    rw [hprob_eq]
    have hones_norm : ‖WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))‖ ^ 2 = (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have htail := rademacher_inner_tail (WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))) ht
    rwa [hones_norm] at htail
  calc
    ∑ j : Fin d, uniformProb (fun V : Fin m → Fin d → Bool =>
        t / Real.sqrt d ≤ |(∑ i : Fin m, rademacherSphereVec d (V i)) j|)
        ≤ ∑ _j : Fin d, (2 * Real.exp (-(t ^ 2 / (2 * m)))) :=
          Finset.sum_le_sum fun j _ => heach j
    _ = 2 * (d : ℝ) * Real.exp (-(t ^ 2 / (2 * m))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-! ### 2. Sub-Gaussian Orlicz Norm and Quadratic Projection Concentration (Lemmas A.2 & A.3) -/

/-- The sub-Gaussian $\psi_2$-norm $\|X\|_{\psi_2} := \inf \{K > 0 : \mathbb{E}[\exp(X^2/K^2)]
\le 2\}$ valued in `ℝ≥0∞` (`main.tex:1606`), using the Lebesgue integral `lintegral` so that
non-integrability yields $\infty$ rather than the totalized Bochner default `0`. -/
def subGaussianNorm {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ K = ENNReal.ofReal r ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / r ^ 2)) ∂P ≤ 2}

private lemma exp_le_one_add_add_sq_mul_exp_sq (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp (u ^ 2) := by
  by_cases hu0 : u ≤ 0
  · have h1 : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      have hmono : AntitoneOn (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x) (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact ((continuous_const.add continuous_id).add
            ((continuous_id.pow 2).div_const 2)).sub Real.continuous_exp |>.continuousOn
        · intro x _
          exact (((differentiableAt_const _).add differentiableAt_id).add
            ((differentiableAt_id.pow 2).div_const 2)).sub
              Real.differentiableAt_exp |>.differentiableWithinAt
        · intro x _
          have hd : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x)
              (1 + x - Real.exp x) x := by
            have ha : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) x :=
              (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
            have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
              (hasDerivAt_pow 2 x).div_const 2
            convert (ha.add hb).sub (Real.hasDerivAt_exp x) using 1
            ring
          rw [hd.deriv]
          linarith [Real.add_one_le_exp x]
      have hge := hmono hu0 (le_rfl : (0 : ℝ) ≤ 0) hu0
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        exp_zero, sub_self] at hge
      linarith
    have h2 : u ^ 2 / 2 ≤ u ^ 2 * Real.exp (u ^ 2) := by
      have hexp : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (sq_nonneg u)
      nlinarith [sq_nonneg u]
    linarith
  · push Not at hu0
    by_cases hu1 : u ≤ 1
    · have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by
        have h3 := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_pos hu0]; exact hu1)
          (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
          div_one, zero_add] at h3
        rw [abs_le] at h3
        have hrem : |u| ^ 2 * (3 / (2 * 2)) ≤ u ^ 2 := by
          rw [sq_abs]; nlinarith [sq_nonneg u]
        linarith [h3.2]
      have h2 : u ^ 2 ≤ u ^ 2 * Real.exp (u ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp (sq_nonneg u))
      linarith
    · push Not at hu1
      have hsq : u ≤ u ^ 2 := by nlinarith
      have h1 : Real.exp u ≤ Real.exp (u ^ 2) := Real.exp_le_exp.mpr hsq
      have h2 : Real.exp (u ^ 2) ≤ u ^ 2 * Real.exp (u ^ 2) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
      linarith

/-- Bridge from finite Orlicz $\psi_2$-norm to `HasSubgaussianMGF` (Vershynin, Prop. 2.5.2):
if `X` is a.e. measurable, has mean zero under a probability measure `P`, and satisfies
`∫⁻ ω, ofReal (exp (X ω ^ 2 / r ^ 2)) ∂P ≤ 2` for `r > 0`, then `X` has sub-Gaussian MGF
with variance proxy `8 * r ^ 2`. -/
private theorem hasSubgaussianMGF_of_lintegral_exp_sq_le_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hX_mean : ∫ ω, X ω ∂P = 0) {r : ℝ} (hr : 0 < r)
    (hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / r ^ 2)) ∂P ≤ 2) :
    HasSubgaussianMGF X ⟨8 * r ^ 2, by positivity⟩ P := by
  have hexp_int : Integrable (fun ω => Real.exp (X ω ^ 2 / r ^ 2)) P := by
    refine ⟨(Real.measurable_exp.comp_aemeasurable
      ((hX_meas.pow_const 2).div_const (r ^ 2))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hEq : (fun ω => ‖Real.exp (X ω ^ 2 / r ^ 2)‖ₑ) =
        fun ω => ENNReal.ofReal (Real.exp (X ω ^ 2 / r ^ 2)) :=
      funext fun ω => Real.eNorm_eq_ofReal (Real.exp_pos _).le
    rw [hEq]
    exact hlint.trans_lt (by norm_num)
  have hexp_le : ∫ ω, Real.exp (X ω ^ 2 / r ^ 2) ∂P ≤ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2),
      ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ => (Real.exp_pos _).le)]
    simpa using hlint
  have hX_int : Integrable X P := by
    refine (hexp_int.const_mul r).mono' hX_meas.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    set y : ℝ := |X ω| / r
    have hy0 : 0 ≤ y := div_nonneg (abs_nonneg _) hr.le
    have hy_sq : y ^ 2 = X ω ^ 2 / r ^ 2 := by simp only [y, div_pow, sq_abs]
    have hy_le : y ≤ Real.exp (y ^ 2) := by
      by_cases hy1 : y ≤ 1
      · exact hy1.trans (Real.one_le_exp (sq_nonneg y))
      · push Not at hy1
        have : y ≤ y ^ 2 := by nlinarith
        linarith [Real.add_one_le_exp (y ^ 2)]
    rw [← hy_sq]
    have hmul := mul_le_mul_of_nonneg_left hy_le hr.le
    simpa [y, mul_div_cancel₀ _ hr.ne'] using hmul
  have hint_exp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P := fun t => by
    refine (hexp_int.const_mul (Real.exp (t ^ 2 * r ^ 2))).mono'
      (Real.measurable_exp.comp_aemeasurable (hX_meas.const_mul t)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t * r - X ω / (2 * r)) ^ 2 := sq_nonneg _
    have hmul : (t * r - X ω / (2 * r)) ^ 2 =
        t ^ 2 * r ^ 2 - t * X ω + X ω ^ 2 / (4 * r ^ 2) := by
      field_simp [hr.ne']; ring
    have h2 : X ω ^ 2 / (4 * r ^ 2) ≤ X ω ^ 2 / r ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr) (by linarith [sq_pos_of_pos hr])
    linarith
  refine ⟨hint_exp, fun t => ?_⟩
  change mgf X P t ≤ Real.exp ((8 * r ^ 2 : ℝ) * t ^ 2 / 2)
  have htarget : (8 * r ^ 2 : ℝ) * t ^ 2 / 2 = 4 * t ^ 2 * r ^ 2 := by ring
  rw [htarget]
  by_cases hsmall : |t| * r ≤ 1 / 2
  · have hpt : ∀ ω, Real.exp (t * X ω) ≤
        1 + t * X ω + 2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2) := by
      intro ω
      have h1 := exp_le_one_add_add_sq_mul_exp_sq (t * X ω)
      have htsq : t ^ 2 * r ^ 2 ≤ 1 / 4 := by
        have : (|t| * r) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsmall 2
        rw [mul_pow, sq_abs] at this
        linarith
      have htx2 : (t * X ω) ^ 2 ≤ X ω ^ 2 / (4 * r ^ 2) := by
        rw [mul_pow, le_div_iff₀ (by positivity : 0 < 4 * r ^ 2)]
        nlinarith [sq_nonneg (X ω)]
      have hz_le_exp : X ω ^ 2 / (2 * r ^ 2) ≤ Real.exp (X ω ^ 2 / (2 * r ^ 2)) := by
        linarith [Real.add_one_le_exp (X ω ^ 2 / (2 * r ^ 2))]
      have hexp_prod : Real.exp (X ω ^ 2 / (2 * r ^ 2)) * Real.exp ((t * X ω) ^ 2) ≤
          Real.exp (X ω ^ 2 / r ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ X ω ^ 2 / r ^ 2 := by positivity
        have heq1 : X ω ^ 2 / (2 * r ^ 2) = (1 / 2) * (X ω ^ 2 / r ^ 2) := by ring
        have heq2 : X ω ^ 2 / (4 * r ^ 2) = (1 / 4) * (X ω ^ 2 / r ^ 2) := by ring
        linarith
      have h3 : (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2) ≤
          2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2) := by
        have hrew : (t * X ω) ^ 2 = (2 * t ^ 2 * r ^ 2) * (X ω ^ 2 / (2 * r ^ 2)) := by
          field_simp [hr.ne']
        calc
          (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2)
              = (2 * t ^ 2 * r ^ 2) * ((X ω ^ 2 / (2 * r ^ 2)) * Real.exp ((t * X ω) ^ 2)) := by
                rw [hrew, mul_assoc]
          _ ≤ (2 * t ^ 2 * r ^ 2) *
                (Real.exp (X ω ^ 2 / (2 * r ^ 2)) * Real.exp ((t * X ω) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hz_le_exp (Real.exp_pos _).le) (by positivity)
          _ ≤ (2 * t ^ 2 * r ^ 2) * Real.exp (X ω ^ 2 / r ^ 2) :=
                mul_le_mul_of_nonneg_left hexp_prod (by positivity)
      linarith
    have hint_rhs : Integrable (fun ω =>
        (1 + t * X ω) + 2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add (hX_int.const_mul t)).add
        (hexp_int.const_mul (2 * t ^ 2 * r ^ 2))
    have hmgf : mgf X P t ≤
        ∫ ω, ((1 + t * X ω) + 2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2)) ∂P :=
      integral_mono (hint_exp t) hint_rhs hpt
    have hsplit : ∫ ω, ((1 + t * X ω) + 2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2)) ∂P =
        1 + 2 * t ^ 2 * r ^ 2 * ∫ ω, Real.exp (X ω ^ 2 / r ^ 2) ∂P := by
      have h1 : ∫ ω, ((1 + t * X ω) + 2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2)) ∂P =
          (∫ ω, (1 + t * X ω) ∂P) +
            ∫ ω, (2 * t ^ 2 * r ^ 2 * Real.exp (X ω ^ 2 / r ^ 2)) ∂P :=
        integral_add ((integrable_const (1 : ℝ)).add (hX_int.const_mul t))
          (hexp_int.const_mul _)
      have h2 : ∫ ω, (1 + t * X ω) ∂P = (∫ _ω, (1 : ℝ) ∂P) + ∫ ω, (t * X ω) ∂P :=
        integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul t)
      rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, hX_mean, mul_zero, add_zero, integral_const_mul]
    rw [hsplit] at hmgf
    have h1 : 1 + 2 * t ^ 2 * r ^ 2 * ∫ ω, Real.exp (X ω ^ 2 / r ^ 2) ∂P ≤
        1 + 4 * t ^ 2 * r ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 2 * t ^ 2 * r ^ 2)
      linarith
    exact hmgf.trans (h1.trans (by linarith [Real.add_one_le_exp (4 * t ^ 2 * r ^ 2)]))
  · push Not at hsmall
    have htsq : 1 / 4 < t ^ 2 * r ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 < (|t| * r) ^ 2 :=
        pow_lt_pow_left₀ hsmall (by norm_num) (by norm_num)
      rw [mul_pow, sq_abs] at this
      linarith
    have hpt : ∀ ω, Real.exp (t * X ω) ≤
        Real.exp (t ^ 2 * r ^ 2) * Real.exp (X ω ^ 2 / r ^ 2) := by
      intro ω
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (t * r - X ω / (2 * r)) ^ 2 := sq_nonneg _
      have hmul : (t * r - X ω / (2 * r)) ^ 2 =
          t ^ 2 * r ^ 2 - t * X ω + X ω ^ 2 / (4 * r ^ 2) := by
        field_simp [hr.ne']; ring
      have h2 : X ω ^ 2 / (4 * r ^ 2) ≤ X ω ^ 2 / r ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr) (by linarith [sq_pos_of_pos hr])
      linarith
    have hmgf : mgf X P t ≤ Real.exp (t ^ 2 * r ^ 2) * ∫ ω, Real.exp (X ω ^ 2 / r ^ 2) ∂P := by
      simpa [mgf, integral_const_mul] using
        integral_mono (hint_exp t) (hexp_int.const_mul (Real.exp (t ^ 2 * r ^ 2))) hpt
    have h2_le : (2 : ℝ) ≤ Real.exp (3 * t ^ 2 * r ^ 2) := by
      have hlog2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
      exact (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm.le.trans
        (Real.exp_le_exp.mpr (by linarith))
    calc
      mgf X P t ≤ Real.exp (t ^ 2 * r ^ 2) * 2 :=
        hmgf.trans (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
      _ ≤ Real.exp (t ^ 2 * r ^ 2) * Real.exp (3 * t ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left h2_le (Real.exp_pos _).le
      _ = Real.exp (4 * t ^ 2 * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Bridge from `subGaussianNorm X P ≤ ENNReal.ofReal K` (`0 < K`) and zero mean to
`HasSubgaussianMGF X (8 * K ^ 2) P`. -/
theorem hasSubgaussianMGF_of_subGaussianNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hX_mean : ∫ ω, X ω ∂P = 0) {K : ℝ} (hK : 0 < K)
    (hnorm : subGaussianNorm X P ≤ ENNReal.ofReal K) :
    HasSubgaussianMGF X ⟨8 * K ^ 2, by positivity⟩ P := by
  have hex : ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < K + ε ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / r ^ 2)) ∂P ≤ 2 := by
    intro ε hε
    have hlt : subGaussianNorm X P < ENNReal.ofReal (K + ε) :=
      hnorm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    unfold subGaussianNorm at hlt
    rw [sInf_lt_iff] at hlt
    obtain ⟨M, ⟨r, hr, rfl, hlint⟩, hMlt⟩ := hlt
    have hrlt : r < K + ε := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hMlt
    exact ⟨r, hr, hrlt, hlint⟩
  obtain ⟨r₁, hr₁, _, hlint₁⟩ := hex 1 zero_lt_one
  have h1 := hasSubgaussianMGF_of_lintegral_exp_sq_le_two hX_meas hX_mean hr₁ hlint₁
  refine ⟨h1.integrable_exp_mul, fun t => ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hcont : ContinuousAt (fun x : ℝ => Real.exp (8 * x ^ 2 * t ^ 2 / 2)) K := by fun_prop
  obtain ⟨η, hη, hηball⟩ := (Metric.continuousAt_iff.mp hcont) δ hδ
  obtain ⟨r, hr, hrlt, hlint⟩ := hex (η / 2) (half_pos hη)
  have hr_sub := hasSubgaussianMGF_of_lintegral_exp_sq_le_two hX_meas hX_mean hr hlint
  have hmgf_r : mgf X P t ≤ Real.exp (8 * r ^ 2 * t ^ 2 / 2) := hr_sub.mgf_le t
  change mgf X P t ≤ Real.exp (8 * K ^ 2 * t ^ 2 / 2) + δ
  by_cases hrK : r ≤ K
  · have hle : Real.exp (8 * r ^ 2 * t ^ 2 / 2) ≤ Real.exp (8 * K ^ 2 * t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have : r ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hr.le hrK 2
      nlinarith [sq_nonneg t]
    linarith
  · push Not at hrK
    have hdist : dist r K < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrK)]
      linarith
    have hball := hηball hdist
    rw [Real.dist_eq, abs_lt] at hball
    linarith [hball.2]

/-- Trace, Frobenius norm squared, and `L2` operator norm of `U * Uᵀ` for an orthonormal matrix
`U ∈ ℝ^{d × r}` (`Uᵀ * U = 1`). -/
private lemma projMatrix_frob_and_opNorm {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) :
    (∑ i : Fin d, (U * Uᵀ) i i = (r : ℝ)) ∧
    (∑ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2 = (r : ℝ)) ∧
    ‖U * Uᵀ‖ ≤ 1 := by
  have hsymm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
  have hidem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    calc
      (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᵀ := by rw [hU]
      _ = U * Uᵀ := by rw [Matrix.mul_one]
  have htr : ∑ i : Fin d, (U * Uᵀ) i i = (r : ℝ) := by
    change Matrix.trace (U * Uᵀ) = (r : ℝ)
    rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]
  have hfrob : ∑ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2 = (r : ℝ) := by
    have hsq : ∀ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2 = ((U * Uᵀ) * (U * Uᵀ)) i i := by
      intro i
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : (U * Uᵀ) j i = (U * Uᵀ) i j := by
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hsymm
        simpa [Matrix.transpose_apply] using this
      rw [hji, sq]
    simp_rw [hsq, hidem]
    exact htr
  have hop : ‖U * Uᵀ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    set y : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm ((U * Uᵀ) *ᵥ x.ofLp)
    change ‖y‖ ≤ ‖x‖
    have hnorm_sq : ‖y‖ ^ 2 = ⟪y, x⟫_ℝ := by
      have h1 : ‖y‖ ^ 2 = (y.ofLp) ⬝ᵥ (y.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have h2 : ⟪y, x⟫_ℝ = (y.ofLp) ⬝ᵥ (x.ofLp) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [h1, h2]
      have hy : y.ofLp = (U * Uᵀ) *ᵥ x.ofLp := rfl
      rw [hy]
      have hstep : ((U * Uᵀ) *ᵥ x.ofLp) ⬝ᵥ ((U * Uᵀ) *ᵥ x.ofLp) =
          (((U * Uᵀ)ᵀ * (U * Uᵀ)) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      rw [hstep, hsymm, hidem]
    have hcs : ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm y x)
    nlinarith [norm_nonneg y, norm_nonneg x]
  exact ⟨htr, hfrob, hop⟩

/-- Quadratic form identity: `‖Uᵀ *ᵥ x‖₂² = x ⬝ᵥ (U * Uᵀ) *ᵥ x`. -/
private lemma norm_sq_transpose_mulVec {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (x : Fin d → ℝ) :
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ x)‖ ^ 2 = x ⬝ᵥ (U * Uᵀ) *ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ j : Fin r, ‖(Uᵀ *ᵥ x) j‖ ^ 2 = x ⬝ᵥ (U * Uᵀ) *ᵥ x
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    ∑ j : Fin r, (Uᵀ *ᵥ x) j ^ 2
        = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by simp [dotProduct, sq]
    _ = ((U * Uᵀ) *ᵥ x) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (U * Uᵀ) *ᵥ x := dotProduct_comm _ _

/-- Upgrading a strict-tail bound (`s < |Z|`) with continuous RHS to a non-strict bound
(`t ≤ |Z|`) for `t ≥ 0`. -/
private lemma measureReal_ge_le_of_forall_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hgt : ∀ s : ℝ, 0 ≤ s → P.real {ω | s < |Z ω|} ≤ f s)
    (hf0 : 1 ≤ f 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Z ω|} ≤ f t := by
  by_cases ht0 : t = 0
  · subst ht0
    exact (measureReal_mono (Set.subset_univ _)).trans (by simpa using hf0)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf_cont t ht) ε hε
    let s : ℝ := max 0 (t - min (t / 2) (δ / 2))
    have hs0 : 0 ≤ s := le_max_left _ _
    have hslt : s < t := max_lt ht_pos (by linarith [lt_min (half_pos ht_pos) (half_pos hδ)])
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hslt), neg_sub]
      have hge : t - min (t / 2) (δ / 2) ≤ s := le_max_right _ _
      linarith [min_le_right (t / 2) (δ / 2)]
    have hfs := hball hs0 hdist
    rw [Real.dist_eq, abs_lt] at hfs
    calc
      P.real {ω | t ≤ |Z ω|} ≤ P.real {ω | s < |Z ω|} :=
        measureReal_mono fun _ hω => hslt.trans_le hω
      _ ≤ f s := hgt s hs0
      _ ≤ f t + ε := by linarith [hfs.2]

/-- **Projection of sub-Gaussian random variables** (repaired Lemma A.2 / Lemma 40 of
Marsden et al. 2022, `main.tex:1609-1614`, with the standard two-sided prefactor `2` and
explicit constant `c = 1 / 204800`): for independent mean-zero coordinates `X_i` with
`‖X_i‖_{ψ₂} ≤ K`, `E[X_i²] = s²`, and orthonormal `U ∈ ℝ^{d × r}` (`1 ≤ r`),
$\Pr[|\|\mathbf{U}^\top \mathbf{x}\|_2^2 - r s^2| \ge t] \le
2 \exp(-c \min(t^2 / (r K^4), t / K^2))$. -/
theorem subgaussian_projection_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d r : ℕ} (hr : 1 ≤ r)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {K s : ℝ} (hK : 0 < K) (hnorm : ∀ i, subGaussianNorm (X i) P ≤ ENNReal.ofReal K)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = s ^ 2)
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : Uᵀ * U = 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ fun i => X i ω)‖ ^ 2 -
        (r : ℝ) * s ^ 2|} ≤
      2 * Real.exp (-(1 / 204800 : ℝ) * min (t ^ 2 / ((r : ℝ) * K ^ 4)) (t / K ^ 2)) := by
  have hsub : ∀ i, HasSubgaussianMGF (X i) ⟨8 * K ^ 2, by positivity⟩ P :=
    fun i => hasSubgaussianMGF_of_subGaussianNorm_le (hmeas i) (hmean i) hK (hnorm i)
  obtain ⟨htr, hfrob, hop⟩ := projMatrix_frob_and_opNorm U hU
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hop_pos : 0 < ‖U * Uᵀ‖ := by
    by_contra hle
    have h0 : U * Uᵀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    rw [h0] at htr
    have hz : ∑ i : Fin d, (0 : Matrix (Fin d) (Fin d) ℝ) i i = 0 := by simp
    rw [hz] at htr
    linarith
  have hint_eq : ∫ ω', (fun i => X i ω') ⬝ᵥ (U * Uᵀ) *ᵥ (fun i => X i ω') ∂P =
      (r : ℝ) * s ^ 2 := by
    rw [(hindep.integral_dotProduct_mulVec_eq_sum_diag hsub (U * Uᵀ)).2]
    simp_rw [hvar, ← Finset.sum_mul, htr]
  have hgt : ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u < |‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ fun i => X i ω)‖ ^ 2 -
          (r : ℝ) * s ^ 2|} ≤
        2 * Real.exp (-(1 / 204800 : ℝ) * min (u ^ 2 / ((r : ℝ) * K ^ 4)) (u / K ^ 2)) := by
    intro u hu
    have hhw := hindep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hsub (U * Uᵀ) hu
    rw [hint_eq] at hhw
    simp_rw [← norm_sq_transpose_mulVec U] at hhw
    refine hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hmin_le : (1 / 64 : ℝ) * min (u ^ 2 / ((r : ℝ) * K ^ 4)) (u / K ^ 2) ≤
        min (u ^ 2 / ((8 * K ^ 2) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2))
          (u / ((8 * K ^ 2) * ‖U * Uᵀ‖)) := by
      rw [hfrob]
      refine le_min ?_ ?_
      · calc
          (1 / 64 : ℝ) * min (u ^ 2 / ((r : ℝ) * K ^ 4)) (u / K ^ 2)
              ≤ (1 / 64 : ℝ) * (u ^ 2 / ((r : ℝ) * K ^ 4)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          _ = u ^ 2 / ((8 * K ^ 2) ^ 2 * r) := by ring
      · calc
          (1 / 64 : ℝ) * min (u ^ 2 / ((r : ℝ) * K ^ 4)) (u / K ^ 2)
              ≤ (1 / 64 : ℝ) * (u / K ^ 2) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ = u / (64 * K ^ 2) := by ring
          _ ≤ u / (8 * K ^ 2 * ‖U * Uᵀ‖) :=
                div_le_div_of_nonneg_left hu (by positivity) (by nlinarith [sq_pos_of_pos hK])
    change -(1 / 3200 : ℝ) *
        min (u ^ 2 / ((8 * K ^ 2) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2))
          (u / ((8 * K ^ 2) * ‖U * Uᵀ‖)) ≤
        -(1 / 204800 : ℝ) * min (u ^ 2 / ((r : ℝ) * K ^ 4)) (u / K ^ 2)
    have : (1 / 204800 : ℝ) = (1 / 3200 : ℝ) * (1 / 64 : ℝ) := by norm_num
    rw [this]
    linarith [mul_le_mul_of_nonneg_left hmin_le (by norm_num : (0 : ℝ) ≤ 1 / 3200)]
  have hcont : ContinuousOn (fun u : ℝ =>
      2 * Real.exp (-(1 / 204800 : ℝ) * min (u ^ 2 / ((r : ℝ) * K ^ 4)) (u / K ^ 2)))
      (Set.Ici 0) := by fun_prop
  have hf0 : 1 ≤ 2 * Real.exp
      (-(1 / 204800 : ℝ) * min ((0 : ℝ) ^ 2 / ((r : ℝ) * K ^ 4)) (0 / K ^ 2)) := by norm_num
  exact measureReal_ge_le_of_forall_gt_le hcont hgt hf0 ht

/-- **Projection of random vectors in $\frac{1}{\sqrt{d}}\mathcal{H}_d$** (repaired Lemma
\ref{lem:projection-prob}, `main.tex:1618-1624`, with the standard two-sided prefactor `2` and
explicit constant `c = 1 / 3200`): for `1 ≤ d`, `1 ≤ r`, orthonormal `U ∈ ℝ^{d × r}`, and
`t ≥ 0`,
$\Pr_{\mathbf{v} \sim \frac{1}{\sqrt{d}}\mathcal{H}_d}[|\|\mathbf{U}^\top \mathbf{v}\|_2^2 -
r/d| \ge t] \le 2 \exp(-(1/3200) \min(d^2 t^2 / (16 r), d t / 4))$. -/
theorem rademacher_projection_concentration {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : Uᵀ * U = 1) {t : ℝ} (ht : 0 ≤ t) :
    uniformProb (fun v : Fin d → Bool =>
      t ≤ |‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 - (r : ℝ) / (d : ℝ)|) ≤
      2 * Real.exp (-(1 / 3200 : ℝ) * min ((d : ℝ) ^ 2 * t ^ 2 / (16 * r)) ((d : ℝ) * t / 4)) := by
  rw [uniformProb_eq_rademacherProductMeasure_real]
  have := ProbabilityTheory.instIsProbabilityMeasureRademacherProductMeasure (Fin d)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let φ : Bool → ℝ := fun b => (Real.sqrt d)⁻¹ * if b then (1 : ℝ) else -1
  have hφ_meas : Measurable φ := Measurable.of_discrete
  let X : Fin d → (Fin d → Bool) → ℝ := fun i v => φ (v i)
  have hX_eq : ∀ v : Fin d → Bool, (fun i => X i v) = (rademacherSphereVec d v).ofLp := by
    intro v; funext i; simp [X, φ, rademacherSphereVec_apply]
  have hindep : iIndepFun X (rademacherProductMeasure (Fin d)) := by
    rw [rademacherProductMeasure_def]
    exact iIndepFun_pi fun _ => hφ_meas.aemeasurable
  have hX_mean : ∀ i, ∫ v, X i v ∂rademacherProductMeasure (Fin d) = 0 := by
    intro i
    rw [rademacherProductMeasure_def]
    have hint : ∫ v : Fin d → Bool, φ (v i) ∂Measure.pi (fun _ : Fin d => μ₀) =
        ∫ b, φ b ∂μ₀ := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin d => μ₀) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable).symm
    rw [hint]; simp only [μ₀, φ, integral_bernoulliMeasure, ↓reduceIte, Bool.false_eq_true]; ring
  have hX_sub : ∀ i, HasSubgaussianMGF (X i) ⟨(d : ℝ)⁻¹, by positivity⟩
      (rademacherProductMeasure (Fin d)) := by
    intro i
    have hmeas_i : AEMeasurable (X i) (rademacherProductMeasure (Fin d)) :=
      (hφ_meas.comp (measurable_pi_apply i)).aemeasurable
    have hIcc : ∀ᵐ v ∂rademacherProductMeasure (Fin d),
        X i v ∈ Set.Icc (-(Real.sqrt d)⁻¹) (Real.sqrt d)⁻¹ :=
      .of_forall fun v => by
        simp only [X, φ, Set.mem_Icc]
        cases v i <;> simp [inv_nonneg.mpr hsqrt_pos.le]
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas_i hIcc (hX_mean i)
    have hparam : (‖(Real.sqrt d)⁻¹ - -(Real.sqrt d)⁻¹‖₊ / 2) ^ 2 = ⟨(d : ℝ)⁻¹, by positivity⟩ := by
      apply NNReal.coe_injective
      change ((‖(Real.sqrt d)⁻¹ - -(Real.sqrt d)⁻¹‖₊ : ℝ) / 2) ^ 2 = (d : ℝ)⁻¹
      rw [coe_nnNorm, show (Real.sqrt d)⁻¹ - -(Real.sqrt d)⁻¹ = 2 * (Real.sqrt d)⁻¹ by ring,
        Real.norm_of_nonneg (by positivity), mul_div_cancel_left₀ _ two_ne_zero, inv_pow,
        Real.sq_sqrt hd_pos.le]
    rwa [hparam] at hsub
  have hX_sq : ∀ i, ∫ v, X i v ^ 2 ∂rademacherProductMeasure (Fin d) = (d : ℝ)⁻¹ := by
    intro i
    have hconst : (fun v : Fin d → Bool => X i v ^ 2) = fun _ => (d : ℝ)⁻¹ := by
      funext v
      simp only [X, φ]
      cases v i <;> simp [inv_pow, Real.sq_sqrt hd_pos.le]
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨htr, hfrob, hop⟩ := projMatrix_frob_and_opNorm U hU
  have hint_eq : ∫ v', (fun i => X i v') ⬝ᵥ (U * Uᵀ) *ᵥ (fun i => X i v')
      ∂rademacherProductMeasure (Fin d) = (r : ℝ) / (d : ℝ) := by
    rw [(hindep.integral_dotProduct_mulVec_eq_sum_diag hX_sub (U * Uᵀ)).2]
    simp_rw [hX_sq, ← Finset.sum_mul, htr, div_eq_mul_inv]
  have hop_pos : 0 < ‖U * Uᵀ‖ := by
    by_contra hle
    have hm0 : U * Uᵀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    rw [hm0] at htr
    have hz : ∑ i : Fin d, (0 : Matrix (Fin d) (Fin d) ℝ) i i = 0 := by simp
    rw [hz] at htr
    linarith
  have hgt : ∀ u : ℝ, 0 ≤ u →
      (rademacherProductMeasure (Fin d)).real {v | u <
        |‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 -
          (r : ℝ) / (d : ℝ)|} ≤
        2 * Real.exp (-(1 / 3200 : ℝ) *
          min ((d : ℝ) ^ 2 * u ^ 2 / (16 * r)) ((d : ℝ) * u / 4)) := by
    intro u hu
    have hhw := hindep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hX_sub (U * Uᵀ) hu
    rw [hint_eq] at hhw
    simp_rw [← norm_sq_transpose_mulVec U, hX_eq] at hhw
    refine hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hmin_le : min ((d : ℝ) ^ 2 * u ^ 2 / (16 * r)) ((d : ℝ) * u / 4) ≤
        min (u ^ 2 / (((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2))
          (u / ((d : ℝ)⁻¹ * ‖U * Uᵀ‖)) := by
      rw [hfrob]
      refine le_min ?_ ?_
      · calc
          min ((d : ℝ) ^ 2 * u ^ 2 / (16 * r)) ((d : ℝ) * u / 4)
              ≤ (d : ℝ) ^ 2 * u ^ 2 / (16 * r) := min_le_left _ _
          _ ≤ u ^ 2 / (((d : ℝ)⁻¹) ^ 2 * r) := by
                have heq : u ^ 2 / (((d : ℝ)⁻¹) ^ 2 * r) = (d : ℝ) ^ 2 * u ^ 2 / r := by
                  field_simp [hd_pos.ne', hr_pos.ne']
                rw [heq]
                exact div_le_div_of_nonneg_left (by positivity) hr_pos (by linarith)
      · calc
          min ((d : ℝ) ^ 2 * u ^ 2 / (16 * r)) ((d : ℝ) * u / 4)
              ≤ (d : ℝ) * u / 4 := min_le_right _ _
          _ ≤ u / ((d : ℝ)⁻¹ * ‖U * Uᵀ‖) := by
                have hden : (d : ℝ)⁻¹ * ‖U * Uᵀ‖ ≤ 4 * (d : ℝ)⁻¹ := by
                  have := inv_pos.mpr hd_pos
                  nlinarith
                have heq : (d : ℝ) * u / 4 = u / (4 * (d : ℝ)⁻¹) := by
                  field_simp [hd_pos.ne']
                rw [heq]
                exact div_le_div_of_nonneg_left hu (by positivity) hden
    change -(1 / 3200 : ℝ) *
        min (u ^ 2 / (((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (U * Uᵀ) i j ^ 2))
          (u / ((d : ℝ)⁻¹ * ‖U * Uᵀ‖)) ≤
        -(1 / 3200 : ℝ) * min ((d : ℝ) ^ 2 * u ^ 2 / (16 * r)) ((d : ℝ) * u / 4)
    linarith [mul_le_mul_of_nonneg_left hmin_le (by norm_num : (0 : ℝ) ≤ 1 / 3200)]
  have hcont : ContinuousOn (fun u : ℝ =>
      2 * Real.exp (-(1 / 3200 : ℝ) *
        min ((d : ℝ) ^ 2 * u ^ 2 / (16 * r)) ((d : ℝ) * u / 4))) (Set.Ici 0) := by fun_prop
  have hf0 : 1 ≤ 2 * Real.exp (-(1 / 3200 : ℝ) *
      min ((d : ℝ) ^ 2 * (0 : ℝ) ^ 2 / (16 * r)) ((d : ℝ) * 0 / 4)) := by norm_num
  exact measureReal_ge_le_of_forall_gt_le hcont hgt hf0 ht

/-- **Counterexample to the literal statement of Lemma \ref{lem:projection-prob}
(`main.tex:1622`)**: without the prefactor `2`, no constant `c > 0` satisfies
$\Pr[|\|\mathbf{U}^\top \mathbf{v}\|_2^2 - r/d| \ge t] \le \exp(-c \min(d^2 t^2/(16r), dt/4))$
for all `d, r, U, t ≥ 0` (witness: `d = 2, r = 1, U = [1/√2, 1/√2]ᵀ, t = 1/2`). -/
theorem rademacher_projection_literal_counterexample :
    ∀ c : ℝ, 0 < c →
      ∃ (U : Matrix (Fin 2) (Fin 1) ℝ), Uᵀ * U = 1 ∧
        Real.exp (-c * min ((2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / (16 * 1))
            ((2 : ℝ) * (1 / 2 : ℝ) / 4)) <
          uniformProb (fun v : Fin 2 → Bool =>
            (1 / 2 : ℝ) ≤ |‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
                (Uᵀ *ᵥ (rademacherSphereVec 2 v).ofLp)‖ ^ 2 - (1 : ℝ) / (2 : ℝ)|) := by
  intro c hc
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => (Real.sqrt 2)⁻¹
  refine ⟨U, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, U, Matrix.of_apply,
      Fin.sum_univ_two]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · have halways : ∀ v : Fin 2 → Bool,
        ((1 / 2 : ℝ) ≤ |‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
            (Uᵀ *ᵥ (rademacherSphereVec 2 v).ofLp)‖ ^ 2 - (1 : ℝ) / (2 : ℝ)|) ↔ True := by
      intro v
      simp only [iff_true]
      have hsq : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
          (Uᵀ *ᵥ (rademacherSphereVec 2 v).ofLp)‖ ^ 2 =
          ((Uᵀ *ᵥ (rademacherSphereVec 2 v).ofLp) 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [hsq]
      have hentry : (Uᵀ *ᵥ (rademacherSphereVec 2 v).ofLp) 0 =
          ((if v 0 then (1 : ℝ) else -1) + (if v 1 then (1 : ℝ) else -1)) / 2 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply,
          Fin.sum_univ_two, rademacherSphereVec_apply, Nat.cast_ofNat]
        have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h3 : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * if v 0 then (1 : ℝ) else -1) =
            (2 : ℝ)⁻¹ * if v 0 then 1 else -1 := by rw [← mul_assoc, h2]
        have h4 : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * if v 1 then (1 : ℝ) else -1) =
            (2 : ℝ)⁻¹ * if v 1 then 1 else -1 := by rw [← mul_assoc, h2]
        rw [h3, h4]; ring
      rw [hentry]
      cases v 0 <;> cases v 1 <;> norm_num
    rw [uniformProb_congr halways, uniformProb_const_true]
    have hmin : min ((2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / (16 * 1))
        ((2 : ℝ) * (1 / 2 : ℝ) / 4) = 1 / 16 := by norm_num
    rw [hmin]
    exact Real.exp_lt_one_iff.mpr (by linarith)

/-- **Counterexample to the literal statement of Lemma A.2 (`main.tex:1612`)**: without the
prefactor `2`, no constant `c > 0` works for all sub-Gaussian random vectors with `K = 2, s = 1`
(same `d = 2, r = 1` Rademacher witness). -/
theorem subgaussian_projection_literal_counterexample :
    ∀ c : ℝ, 0 < c →
      ∃ (U : Matrix (Fin 2) (Fin 1) ℝ), Uᵀ * U = 1 ∧
        let P := rademacherProductMeasure (Fin 2)
        let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i v => if v i then 1 else -1
        (iIndepFun X P) ∧
        (∀ i, ∫ v, X i v ∂P = 0) ∧
        (∀ i, subGaussianNorm (X i) P ≤ ENNReal.ofReal 2) ∧
        (∀ i, ∫ v, X i v ^ 2 ∂P = 1 ^ 2) ∧
        Real.exp (-c * min ((1 : ℝ) ^ 2 / (1 * (2 : ℝ) ^ 4)) ((1 : ℝ) / (2 : ℝ) ^ 2)) <
          P.real {v | (1 : ℝ) ≤ |‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
              (Uᵀ *ᵥ fun i => X i v)‖ ^ 2 - (1 : ℝ) * 1 ^ 2|} := by
  intro c hc
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => (Real.sqrt 2)⁻¹
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, U, Matrix.of_apply,
      Fin.sum_univ_two]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have := ProbabilityTheory.instIsProbabilityMeasureRademacherProductMeasure (Fin 2)
  let φ : Bool → ℝ := fun b => if b then 1 else -1
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i v => φ (v i)
  refine ⟨U, hU, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rademacherProductMeasure_def (Fin 2)]
    exact iIndepFun_pi fun _ => (Measurable.of_discrete (f := φ)).aemeasurable
  · intro i
    let μ₀ := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    have hint : ∫ v : Fin 2 → Bool, φ (v i) ∂Measure.pi (fun _ : Fin 2 => μ₀) =
        ∫ b, φ b ∂μ₀ := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 => μ₀) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete (f := φ)).aestronglyMeasurable).symm
    change ∫ v, φ (v i) ∂rademacherProductMeasure (Fin 2) = 0
    rw [rademacherProductMeasure_def, hint]
    simp only [μ₀, φ, integral_bernoulliMeasure]; norm_num
  · intro i
    refine sInf_le ⟨2, by norm_num, rfl, ?_⟩
    have hle : ∀ v : Fin 2 → Bool,
        ENNReal.ofReal (Real.exp (X i v ^ 2 / (2 : ℝ) ^ 2)) ≤ ENNReal.ofReal 2 := by
      intro v
      apply ENNReal.ofReal_le_ofReal
      have hsq : X i v ^ 2 = 1 := by simp only [X, φ]; cases v i <;> norm_num
      rw [hsq]
      have h14 : (1 : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
      rw [h14]
      have hlog : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by norm_num))
    calc
      ∫⁻ v, ENNReal.ofReal (Real.exp (X i v ^ 2 / (2 : ℝ) ^ 2))
          ∂rademacherProductMeasure (Fin 2)
          ≤ ∫⁻ _v, ENNReal.ofReal 2 ∂rademacherProductMeasure (Fin 2) := lintegral_mono hle
      _ = ENNReal.ofReal 2 * rademacherProductMeasure (Fin 2) Set.univ := lintegral_const _
      _ = 2 := by simp
  · intro i
    have h1 : (fun v : Fin 2 → Bool => X i v ^ 2) = fun _ => (1 : ℝ) := by
      funext v; simp only [X, φ]; cases v i <;> norm_num
    rw [h1, integral_const, probReal_univ]; norm_num
  · have huniv : {v : Fin 2 → Bool | (1 : ℝ) ≤ |‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
        (Uᵀ *ᵥ fun i => X i v)‖ ^ 2 - (1 : ℝ) * 1 ^ 2|} = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hsq : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (Uᵀ *ᵥ fun i => X i v)‖ ^ 2 =
          ((Uᵀ *ᵥ fun i => X i v) 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [hsq]
      have hentry : (Uᵀ *ᵥ fun i => X i v) 0 =
          (Real.sqrt 2)⁻¹ * ((if v 0 then (1 : ℝ) else -1) + (if v 1 then (1 : ℝ) else -1)) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply,
          Fin.sum_univ_two, X, φ]
        ring
      rw [hentry, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      cases v 0 <;> cases v 1 <;> norm_num
    rw [huniv, probReal_univ]
    have hmin : min ((1 : ℝ) ^ 2 / (1 * (2 : ℝ) ^ 4)) ((1 : ℝ) / (2 : ℝ) ^ 2) = 1 / 16 := by
      norm_num
    rw [hmin]
    exact Real.exp_lt_one_iff.mpr (by linarith)

end Papers.arxiv_2306_12534
