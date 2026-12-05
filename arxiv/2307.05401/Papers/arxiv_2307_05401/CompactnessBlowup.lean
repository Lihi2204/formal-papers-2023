module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.IntegralEq

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Diffeomorphism.Sphere

/-!
# Rotation Normalization and Blow-Up Regime Contradiction for GJMS Solutions

This module develops the first half of the uniform lower-bound proof (Lemma 3.2) of
Hyder–Ngô:

1. Orthogonal rotation normalization `exists_rot_min_at_southPole`, placing the global minimum of a
   positive smooth GJMS solution on `Sⁿ` at the south pole so its north-pole stereographic pullback
   `uNorth m n v'` achieves its global minimum at `0 ∈ ℝⁿ`.
2. The blow-up regime contradiction `not_tendsto_zero_of_blowup_regime`, ruling out vanishing
   minima `u_k(0) → 0` for sequences of positive integral-equation solutions with
   `α_k → α_∞ ≤ 2m / (2m - n)` via blow-up rescaling `η_k(x) = u_k(r_k x) / u_k(0)`, uniform
   weighted `L¹` and local Lipschitz bounds, diagonal subsequence extraction, Fatou's lemma, and
   dyadic-shell divergence of `∫_{‖y‖ ≥ 1} ‖y‖^{-n} dy = ∞`.

All declarations live inside `namespace Papers.arxiv_2307_05401` and depend strictly on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_05401.exists_rot_min_at_southPole`: `O(n + 1)`-rotation placing the minimum
  of a positive smooth `GjmsEq` solution at `southPole n` and the minimum of `uNorth` at `0`.
* `Papers.arxiv_2307_05401.not_tendsto_zero_of_blowup_regime`: blow-up regime contradiction for
  `α_k → α_∞ ≤ 2m / (2m - n)` (uniform in `α_k` and `ε_k`).

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Lemma 3.2 (rotation setup, lines 670–677):
  `Papers.arxiv_2307_05401.exists_rot_min_at_southPole`.
* Lemma 3.2 (Case `0 < α ≤ 1` and its uniform extension `α_∞ ≤ 2m / (2m - n)`,
  (3.11)–(3.15), lines 847–878):
  `Papers.arxiv_2307_05401.not_tendsto_zero_of_blowup_regime`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open Filter MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Orthogonal Rotation Placing the Minimum at the South Pole -/

/-- Given a positive smooth solution `v` of `GjmsEq m n ε α` on `Sⁿ` (`n < 2m`), there exists an
`O(n + 1)`-rotated positive smooth solution `v'` attaining its global minimum (equal to the global
minimum of `v`) at `southPole n`, whose north-pole stereographic pullback `uNorth m n v'` attains
its global minimum at `0 ∈ ℝⁿ` with value `2^{(n - 2m) / 2} v'(southPole n)`. -/
theorem exists_rot_min_at_southPole {m n : ℕ} (hnm : n < 2 * m) {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    ∃ v' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v' ∧
      (∀ p, 0 < v' p) ∧
      GjmsEq m n ε α v' ∧
      (∀ p, v' (southPole n) ≤ v' p) ∧
      (∃ p₀, v' (southPole n) = v p₀) ∧
      (∀ p, v' (southPole n) ≤ v p) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), uNorth m n v' 0 ≤ uNorth m n v' x) ∧
      uNorth m n v' 0 = (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * v' (southPole n) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hne : (Set.univ : Set S).Nonempty := ⟨southPole n, trivial⟩
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMinOn hne hv.continuous.continuousOn
  have hnorm_eq :
      ‖(southPole n : EuclideanSpace ℝ (Fin (n + 1)))‖ =
        ‖(p₀ : EuclideanSpace ℝ (Fin (n + 1)))‖ := by
    rw [mem_sphere_zero_iff_norm.mp (southPole n).2, mem_sphere_zero_iff_norm.mp p₀.2]
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ℝ ∙ ((southPole n : EuclideanSpace ℝ (Fin (n + 1))) -
      (p₀ : EuclideanSpace ℝ (Fin (n + 1)))))ᗮ.reflection
  have he_south : e.unitSphereEquiv (southPole n) = p₀ := by
    apply Subtype.ext
    rw [e.coe_unitSphereEquiv_apply]
    exact Submodule.reflection_sub hnorm_eq
  let v' : S → ℝ := v ∘ e.unitSphereEquiv
  have hv'_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v' :=
    hv.comp (e.contMDiff_unitSphereEquiv (n := n) (k := n) (m := ∞))
  have hv'_pos : ∀ p, 0 < v' p := fun p ↦ hv_pos (e.unitSphereEquiv p)
  have hv'_sol : GjmsEq m n ε α v' := gjmsEq_comp_unitSphereEquiv e hv hsol
  have hv'_south : v' (southPole n) = v p₀ := by
    simp only [v', Function.comp_apply, he_south]
  have hv'_le_v : ∀ p, v' (southPole n) ≤ v p := fun p ↦ by
    rw [hv'_south]; exact hp₀ trivial
  have hv'_min : ∀ p, v' (southPole n) ≤ v' p := fun p ↦ hv'_le_v (e.unitSphereEquiv p)
  have hu_zero : uNorth m n v' 0 = (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * v' (southPole n) := by
    rw [uNorth_apply, stereoConformalFactor_zero, stereoNorthInv_zero]
  have hu_min : ∀ x : EuclideanSpace ℝ (Fin n), uNorth m n v' 0 ≤ uNorth m n v' x := fun x ↦ by
    rw [hu_zero, uNorth_apply]
    have hexp_nonpos : (((n : ℝ) - 2 * m) / 2) ≤ 0 := by
      have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
      linarith
    have hf_le : (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) ≤
        stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) :=
      Real.rpow_le_rpow_of_nonpos (stereoConformalFactor_pos x)
        (stereoConformalFactor_le_two x) hexp_nonpos
    exact mul_le_mul hf_le (hv'_min (stereoNorthInv n x))
      (hv'_pos (southPole n)).le (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _).le
  exact ⟨v', hv'_smooth, hv'_pos, hv'_sol, hv'_min, ⟨p₀, hv'_south⟩, hv'_le_v, hu_min, hu_zero⟩

/-! ### Section 2: Algebraic, Compactness, and Dyadic-Shell Helpers -/

private lemma add_pow_le_two_pow_mul_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ k ≤ (2 * b) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * b ^ k := mul_pow 2 b k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := by gcongr; linarith [pow_nonneg ha k]
  · calc (a + b) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow 2 a k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := by gcongr; linarith [pow_nonneg hb k]

private lemma abs_pow_sub_pow_le_local {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) (k : ℕ) :
    |a ^ k - b ^ k| ≤ |a - b| * ((k : ℝ) * M ^ (k - 1)) := by
  rcases k with _ | k
  · simp
  · have hM : 0 ≤ M := ha.trans haM
    have hfac : a ^ (k + 1) - b ^ (k + 1) =
        (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
      simpa [mul_comm] using (geom_sum₂_mul a b (k + 1)).symm
    rw [hfac, abs_mul]
    gcongr
    calc |∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)|
        ≤ ∑ i ∈ Finset.range (k + 1), |a ^ i * b ^ (k - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), M ^ k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha i) (pow_nonneg hb (k - i)))]
          calc a ^ i * b ^ (k - i) ≤ M ^ i * M ^ (k - i) := by gcongr
            _ = M ^ (i + (k - i)) := (pow_add M i (k - i)).symm
            _ = M ^ k := by rw [Nat.add_sub_of_le hik]
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp

private lemma integrable_weighted_of_pos_riesz {n p : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ y, 0 < g y)
    (hint : ∀ x : EuclideanSpace ℝ (Fin n), Integrable (fun y ↦ ‖x - y‖ ^ p * g y) volume) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ p) * g y) volume := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
  have h0 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p * g y) volume :=
    (hint 0).congr (Eventually.of_forall fun y ↦ by simp)
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖e₀ - y‖ ^ p * g y) volume := hint e₀
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ p) * g y) volume :=
    ((continuous_const.add (continuous_norm.pow p)).mul hg_cont).aestronglyMeasurable
  refine ((h0.add h1).const_mul (2 ^ p + 1)).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  have hgy : 0 ≤ g y := (hg_pos y).le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hgy)]
  have htri : (1 : ℝ) ≤ ‖e₀ - y‖ + ‖y‖ := by
    calc (1 : ℝ) = ‖e₀‖ := he₀.symm
      _ = ‖(e₀ - y) + y‖ := by abel_nf
      _ ≤ ‖e₀ - y‖ + ‖y‖ := norm_add_le _ _
  have hone : (1 : ℝ) ≤ 2 ^ p * (‖e₀ - y‖ ^ p + ‖y‖ ^ p) :=
    calc (1 : ℝ) = 1 ^ p := (one_pow p).symm
      _ ≤ (‖e₀ - y‖ + ‖y‖) ^ p := pow_le_pow_left₀ zero_le_one htri p
      _ ≤ 2 ^ p * (‖e₀ - y‖ ^ p + ‖y‖ ^ p) :=
          add_pow_le_two_pow_mul_local (norm_nonneg _) (norm_nonneg _) p
  have hbound : 1 + ‖y‖ ^ p ≤ (2 ^ p + 1) * (‖y‖ ^ p + ‖e₀ - y‖ ^ p) := by
    nlinarith [pow_nonneg (norm_nonneg y) p, pow_nonneg (norm_nonneg (e₀ - y)) p,
      show (0 : ℝ) ≤ 2 ^ p by positivity]
  calc (1 + ‖y‖ ^ p) * g y ≤ ((2 ^ p + 1) * (‖y‖ ^ p + ‖e₀ - y‖ ^ p)) * g y :=
        mul_le_mul_of_nonneg_right hbound hgy
    _ = (2 ^ p + 1) * (‖y‖ ^ p * g y + ‖e₀ - y‖ ^ p * g y) := by ring

private lemma exists_subseq_pointwise_of_locally_lipschitz {n : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {B : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_bds : ∀ k x, 0 ≤ f k x ∧ f k x ≤ B x)
    (hf_lip : ∀ R : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |f k x - f k y| ≤ L * ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (f_lim : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono φ ∧ ∀ x, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (f_lim x)) := by
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n))
  let F : ℕ → ∀ i : ℕ, Set.Icc (0 : ℝ) (B (d i)) :=
    fun k i ↦ ⟨f k (d i), (hf_bds k (d i)).1, (hf_bds k (d i)).2⟩
  have : ∀ i : ℕ, CompactSpace (Set.Icc (0 : ℝ) (B (d i))) :=
    fun i ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨a, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq F
  have hdense_lim : ∀ i : ℕ, Tendsto (fun k ↦ f (φ k) (d i)) atTop (𝓝 (a i : ℝ)) := fun i ↦
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) i)
  have hcauchy : ∀ x : EuclideanSpace ℝ (Fin n), CauchySeq (fun k ↦ f (φ k) x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let R : ℕ := Nat.ceil ‖x‖ + 1
    have hx_lt_R : ‖x‖ < (R : ℝ) := by
      have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      push_cast [R]; linarith
    have hx_ball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_closedBall_zero_iff]; exact hx_lt_R.le
    obtain ⟨L, hL0, hL⟩ := hf_lip R
    set δ : ℝ := min ((R : ℝ) - ‖x‖) (ε / (3 * (L + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    obtain ⟨y, hy_ball, hy_range⟩ :=
      hd_dense.inter_open_nonempty (Metric.ball x δ) isOpen_ball ⟨x, mem_ball_self hδ⟩
    obtain ⟨i, rfl⟩ := hy_range
    have hdist_xy : ‖x - d i‖ < δ := by
      simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hy_ball
    have hdi_ball : d i ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_closedBall_zero_iff]
      calc ‖d i‖ = ‖x - (x - d i)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - d i‖ := norm_sub_le x (x - d i)
        _ ≤ ‖x‖ + δ := by linarith
        _ ≤ ‖x‖ + ((R : ℝ) - ‖x‖) := by gcongr; exact min_le_left _ _
        _ = (R : ℝ) := by ring
    have hL_bound : L * ‖x - d i‖ < ε / 3 := by
      have h1 : ‖x - d i‖ < ε / (3 * (L + 1)) := lt_of_lt_of_le hdist_xy (min_le_right _ _)
      have h2 : L * ‖x - d i‖ ≤ L * (ε / (3 * (L + 1))) := by gcongr
      have h3 : L * (ε / (3 * (L + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith
      exact lt_of_le_of_lt h2 h3
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hdense_lim i).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj l hl ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hL (φ j) x hx_ball (d i) hdi_ball
    have h2 := hL (φ l) x hx_ball (d i) hdi_ball
    have h3 : |f (φ j) (d i) - f (φ l) (d i)| < ε / 3 := by
      simpa [Real.dist_eq] using hN j hj l hl
    have htri : |f (φ j) x - f (φ l) x| ≤
        |f (φ j) x - f (φ j) (d i)| + |f (φ j) (d i) - f (φ l) (d i)| +
          |f (φ l) x - f (φ l) (d i)| := by
      calc |f (φ j) x - f (φ l) x|
          = |(f (φ j) x - f (φ j) (d i)) + (f (φ j) (d i) - f (φ l) (d i)) +
              (f (φ l) (d i) - f (φ l) x)| := by ring_nf
        _ ≤ |(f (φ j) x - f (φ j) (d i)) + (f (φ j) (d i) - f (φ l) (d i))| +
              |f (φ l) (d i) - f (φ l) x| := abs_add_le _ _
        _ ≤ |f (φ j) x - f (φ j) (d i)| + |f (φ j) (d i) - f (φ l) (d i)| +
              |f (φ l) x - f (φ l) (d i)| := by
            rw [abs_sub_comm (f (φ l) (d i))]
            linarith [abs_add_le (f (φ j) x - f (φ j) (d i)) (f (φ j) (d i) - f (φ l) (d i))]
    linarith
  choose f_lim hf_lim using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  exact ⟨φ, f_lim, hφ_mono, hf_lim⟩

private lemma lintegral_norm_rpow_neg_dim_eq_top {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
        ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h
    simp at h0⟩⟩
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (j + 1)) \
      ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ j)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have h1 : ‖y‖ < (2 : ℝ) ^ (i + 1) := mem_ball_zero_iff.mp hyi.1
      have h2 : (2 : ℝ) ^ j ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hyj.2)
      linarith
    · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      have h1 : ‖y‖ < (2 : ℝ) ^ (j + 1) := mem_ball_zero_iff.mp hyj.1
      have h2 : (2 : ℝ) ^ i ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hyi.2)
      linarith
  have hA_sub : ⋃ j : ℕ, A j ⊆ {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖} := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨j, hyj⟩
    have h2 : (2 : ℝ) ^ j ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hyj.2)
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h2
  have hvol1_pos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol1_lt : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ := measure_ball_lt_top
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) *
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hc₀_pos : 0 < c₀ := by
    have hnum : (0 : ℝ) < ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
      have h2n : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
      positivity
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hnum).ne' hvol1_pos.ne'
  have hshell_ge : ∀ j : ℕ,
      c₀ ≤ ∫⁻ y in A j, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := fun j ↦ by
    have hvol_Aj : volume (A j) =
        ENNReal.ofReal (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ j) ^ n) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ j) ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (j + 1)) :=
        Metric.ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        Measure.addHaar_ball volume 0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1)),
        Measure.addHaar_ball volume 0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j),
        finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ ↦ hvol1_lt.ne),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 2
      rw [pow_succ', mul_pow]; ring
    have hlow : ∀ y ∈ A j,
        ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ (-(n : ℝ))) ≤ ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) :=
      fun y hy ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hy_ge : (2 : ℝ) ^ j ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy.2)
        have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy_ge
        have hy_lt : ‖y‖ ≤ (2 : ℝ) ^ (j + 1) := (mem_ball_zero_iff.mp hy.1).le
        exact Real.rpow_le_rpow_of_nonpos hy_pos hy_lt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc c₀
        = ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ (-(n : ℝ))) * volume (A j) := by
            dsimp only [c₀]
            rw [hvol_Aj, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_succ', mul_pow, mul_inv]
            have h2j : ((2 : ℝ) ^ j) ^ n ≠ 0 := by positivity
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2j, h2n]
      _ = ∫⁻ _y in A j, ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ (-(n : ℝ))) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in A j, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) :=
            setLIntegral_mono_ae
              (ENNReal.continuous_ofReal.measurable.comp (measurable_norm.pow_const _)).aemeasurable
              (Eventually.of_forall hlow)
  have hge_tsum : ∑' j : ℕ, c₀ ≤
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
        ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := by
    calc ∑' j : ℕ, c₀
        ≤ ∑' j : ℕ, ∫⁻ y in A j, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := tsum_le_tsum hshell_ge
      _ = ∫⁻ y in ⋃ j : ℕ, A j, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) :=
            (lintegral_iUnion hA_meas hA_disj _).symm
      _ ≤ ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
            ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := lintegral_mono_set hA_sub
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hc₀_pos.ne'] at hge_tsum
  exact top_unique hge_tsum

/-! ### Section 3: Blow-Up Rescaling, A Priori Estimates, and Fatou Contradiction -/

private lemma rpow_scale_cancel {u α : ℝ} {m : ℕ} (hu : 0 < u) (hm : 1 ≤ m) :
    ((u ^ ((1 + α) / (2 * m : ℝ))) ^ (2 * m) / u) * u ^ (-α) = 1 := by
  have h2m : (2 * m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [← Real.rpow_natCast (u ^ ((1 + α) / (2 * m : ℝ))) (2 * m), ← Real.rpow_mul hu.le]
  have hexp : ((1 + α) / (2 * m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 + α := by
    push_cast; field_simp [h2m]
  rw [hexp, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one u, ← Real.rpow_add hu,
    ← Real.rpow_add hu]
  have hexp2 : 1 + α + (-1 + -α) = 0 := by ring
  rw [hexp2, Real.rpow_zero]

private lemma blowup_rescale_ie {m n : ℕ} (hnm : n < 2 * m) {ε α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_pos : ∀ x, 0 < u x)
    (hu_ie : ∀ x, u x = gammaConst m n *
      ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y) :
    let r : ℝ := (u 0) ^ ((1 + α) / (2 * m : ℝ))
    let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u (r • x) / u 0
    ∀ x, η x = gammaConst m n *
      ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) *
        (ε * r ^ (2 * m) * stereoConformalFactor (r • y) ^ (2 * m) * η y +
          stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α)) := by
  dsimp only
  intro x
  have hm1 : 1 ≤ m := by omega
  let r : ℝ := (u 0) ^ ((1 + α) / (2 * m : ℝ))
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u (r • x) / u 0
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (hu_pos 0) _
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (f := fun z : EuclideanSpace ℝ (Fin n) ↦
      ‖r • x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u z)
    r (hR := hr_pos.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hscale :
      ∫ z, ‖r • x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u z =
        r ^ n * ∫ y, ‖r • x - r • y‖ ^ (2 * m - n : ℕ) *
          gjmsNonlinearRHS m n ε α u (r • y) := by
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hrn, one_mul]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      (r ^ n / u 0) * (‖r • x - r • y‖ ^ (2 * m - n : ℕ) *
          gjmsNonlinearRHS m n ε α u (r • y)) =
        ‖x - y‖ ^ (2 * m - n : ℕ) *
          (ε * r ^ (2 * m) * stereoConformalFactor (r • y) ^ (2 * m) * η y +
            stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α)) := fun y ↦ by
    have hnorm : ‖r • x - r • y‖ ^ (2 * m - n : ℕ) =
        r ^ (2 * m - n : ℕ) * ‖x - y‖ ^ (2 * m - n : ℕ) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
    have hpow_add : r ^ n * r ^ (2 * m - n : ℕ) = r ^ (2 * m) := by
      rw [← pow_add, show n + (2 * m - n) = 2 * m by omega]
    have hu_eq : u (r • y) = u 0 * η y := by dsimp only [η]; field_simp [(hu_pos 0).ne']
    have hrpow_u : (u (r • y)) ^ (-α) = (u 0) ^ (-α) * (η y) ^ (-α) := by
      rw [hu_eq, Real.mul_rpow (hu_pos 0).le (div_pos (hu_pos _) (hu_pos 0)).le]
    rw [hnorm, gjmsNonlinearRHS_def, hrpow_u]
    have h1 : (r ^ (2 * m) / u 0) * (ε * stereoConformalFactor (r • y) ^ (2 * m) * u (r • y)) =
        ε * r ^ (2 * m) * stereoConformalFactor (r • y) ^ (2 * m) * η y := by
      dsimp only [η]; field_simp [(hu_pos 0).ne']
    have h2 : (r ^ (2 * m) / u 0) *
        (stereoConformalFactor (r • y) ^ (-cAlpha m n α) * ((u 0) ^ (-α) * (η y) ^ (-α))) =
        stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α) := by
      calc (r ^ (2 * m) / u 0) *
            (stereoConformalFactor (r • y) ^ (-cAlpha m n α) * ((u 0) ^ (-α) * (η y) ^ (-α)))
          = ((r ^ (2 * m) / u 0) * (u 0) ^ (-α)) *
              (stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α)) := by ring
        _ = 1 * (stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α)) := by
            dsimp only [r]; rw [rpow_scale_cancel (hu_pos 0) hm1]
        _ = stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α) := one_mul _
    calc (r ^ n / u 0) *
          (r ^ (2 * m - n : ℕ) * ‖x - y‖ ^ (2 * m - n : ℕ) *
            (ε * stereoConformalFactor (r • y) ^ (2 * m) * u (r • y) +
              stereoConformalFactor (r • y) ^ (-cAlpha m n α) *
                ((u 0) ^ (-α) * (η y) ^ (-α))))
        = ‖x - y‖ ^ (2 * m - n : ℕ) * ((r ^ n * r ^ (2 * m - n : ℕ)) / u 0 *
            (ε * stereoConformalFactor (r • y) ^ (2 * m) * u (r • y) +
              stereoConformalFactor (r • y) ^ (-cAlpha m n α) *
                ((u 0) ^ (-α) * (η y) ^ (-α)))) := by ring
      _ = ‖x - y‖ ^ (2 * m - n : ℕ) *
            (ε * r ^ (2 * m) * stereoConformalFactor (r • y) ^ (2 * m) * η y +
              stereoConformalFactor (r • y) ^ (-cAlpha m n α) * (η y) ^ (-α)) := by
          rw [hpow_add, mul_add, h1, h2]
  rw [hu_ie (r • x), hscale]
  calc gammaConst m n * (r ^ n * ∫ y, ‖r • x - r • y‖ ^ (2 * m - n : ℕ) *
          gjmsNonlinearRHS m n ε α u (r • y)) / u 0
      = gammaConst m n * ((r ^ n / u 0) * ∫ y, ‖r • x - r • y‖ ^ (2 * m - n : ℕ) *
          gjmsNonlinearRHS m n ε α u (r • y)) := by ring
    _ = gammaConst m n * ∫ y, (r ^ n / u 0) * (‖r • x - r • y‖ ^ (2 * m - n : ℕ) *
          gjmsNonlinearRHS m n ε α u (r • y)) := by rw [integral_const_mul]
    _ = _ := by congr 1; exact integral_congr_ae (Eventually.of_forall hpt)

private lemma blowup_growth_and_lipschitz {n p : ℕ} {γ C₃ : ℝ} (hγ : 0 < γ)
    {η G : EuclideanSpace ℝ (Fin n) → ℝ} (hG_pos : ∀ y, 0 < G y)
    (hG_riesz : ∀ x, Integrable (fun y ↦ ‖x - y‖ ^ p * G y) volume)
    (hG_wt : Integrable (fun y ↦ (1 + ‖y‖ ^ p) * G y) volume)
    (hG_le : ∫ y, (1 + ‖y‖ ^ p) * G y ≤ C₃)
    (hη_ie : ∀ x, η x = γ * ∫ y, ‖x - y‖ ^ p * G y) :
    (∀ x, η x ≤ (γ * 2 ^ p * C₃) * (1 + ‖x‖ ^ p)) ∧
    (∀ R : ℕ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      |η x - η x'| ≤ (γ * (p : ℝ) * 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * C₃) * ‖x - x'‖) := by
  constructor
  · intro x
    rw [hη_ie x]
    have h1 : ∫ y, ‖x - y‖ ^ p * G y ≤
        ∫ y, (2 ^ p * (1 + ‖x‖ ^ p)) * ((1 + ‖y‖ ^ p) * G y) := by
      refine integral_mono (hG_riesz x) (hG_wt.const_mul _) fun y ↦ ?_
      have htri : ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) p).trans
          (add_pow_le_two_pow_mul_local (norm_nonneg x) (norm_nonneg y) p)
      have hprod : ‖x‖ ^ p + ‖y‖ ^ p ≤ (1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p) := by
        nlinarith [pow_nonneg (norm_nonneg x) p, pow_nonneg (norm_nonneg y) p]
      have hker : ‖x - y‖ ^ p ≤ 2 ^ p * (1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p) :=
        calc ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := htri
          _ ≤ 2 ^ p * ((1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p)) := by gcongr
          _ = 2 ^ p * (1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p) := by ring
      calc ‖x - y‖ ^ p * G y ≤ (2 ^ p * (1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p)) * G y :=
            mul_le_mul_of_nonneg_right hker (hG_pos y).le
        _ = (2 ^ p * (1 + ‖x‖ ^ p)) * ((1 + ‖y‖ ^ p) * G y) := by ring
    rw [integral_const_mul] at h1
    calc γ * ∫ y, ‖x - y‖ ^ p * G y
        ≤ γ * ((2 ^ p * (1 + ‖x‖ ^ p)) * ∫ y, (1 + ‖y‖ ^ p) * G y) :=
          mul_le_mul_of_nonneg_left h1 hγ.le
      _ ≤ γ * ((2 ^ p * (1 + ‖x‖ ^ p)) * C₃) := by gcongr
      _ = (γ * 2 ^ p * C₃) * (1 + ‖x‖ ^ p) := by ring
  · intro R x hx x' hx'
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hx'R : ‖x'‖ ≤ R := mem_closedBall_zero_iff.mp hx'
    rw [hη_ie x, hη_ie x', ← mul_sub, ← integral_sub (hG_riesz x) (hG_riesz x'),
      abs_mul, abs_of_pos hγ]
    have hnorm_le :
        |∫ y, (‖x - y‖ ^ p * G y - ‖x' - y‖ ^ p * G y)| ≤
          ∫ y, ((p : ℝ) * 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * ‖x - x'‖) *
            ((1 + ‖y‖ ^ p) * G y) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono ((hG_riesz x).sub (hG_riesz x')).abs (hG_wt.const_mul _) fun y ↦ ?_
      have hfac : ‖x - y‖ ^ p * G y - ‖x' - y‖ ^ p * G y = (‖x - y‖ ^ p - ‖x' - y‖ ^ p) * G y := by
        ring
      rw [hfac, abs_mul, abs_of_pos (hG_pos y)]
      have hM : ‖x - y‖ ≤ (R : ℝ) + 1 + ‖y‖ := by linarith [norm_sub_le x y]
      have hM' : ‖x' - y‖ ≤ (R : ℝ) + 1 + ‖y‖ := by linarith [norm_sub_le x' y]
      have hdiff : |‖x - y‖ ^ p - ‖x' - y‖ ^ p| ≤
          ‖x - x'‖ * ((p : ℝ) * ((R : ℝ) + 1 + ‖y‖) ^ (p - 1)) := by
        have h1 := abs_pow_sub_pow_le_local (norm_nonneg (x - y)) (norm_nonneg (x' - y)) hM hM' p
        have h2 : |‖x - y‖ - ‖x' - y‖| ≤ ‖x - x'‖ := by
          simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - y) (x' - y)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hpow_le : ((R : ℝ) + 1 + ‖y‖) ^ (p - 1) ≤
          2 ^ p * (((R : ℝ) + 1) ^ p + 1) * (1 + ‖y‖ ^ p) := by
        have h1 : ((R : ℝ) + 1 + ‖y‖) ^ (p - 1) ≤ ((R : ℝ) + 1 + ‖y‖) ^ p :=
          pow_le_pow_right₀ (by linarith [norm_nonneg y, Nat.cast_nonneg (α := ℝ) R])
            (Nat.sub_le p 1)
        have h2 : ((R : ℝ) + 1 + ‖y‖) ^ p ≤ 2 ^ p * (((R : ℝ) + 1) ^ p + ‖y‖ ^ p) :=
          add_pow_le_two_pow_mul_local (by positivity) (norm_nonneg y) p
        have h3 : ((R : ℝ) + 1) ^ p + ‖y‖ ^ p ≤ (((R : ℝ) + 1) ^ p + 1) * (1 + ‖y‖ ^ p) := by
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ (R : ℝ) + 1 by positivity) p,
            pow_nonneg (norm_nonneg y) p]
        calc ((R : ℝ) + 1 + ‖y‖) ^ (p - 1) ≤ 2 ^ p * (((R : ℝ) + 1) ^ p + ‖y‖ ^ p) := h1.trans h2
          _ ≤ 2 ^ p * ((((R : ℝ) + 1) ^ p + 1) * (1 + ‖y‖ ^ p)) := by gcongr
          _ = 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * (1 + ‖y‖ ^ p) := by ring
      have hker : |‖x - y‖ ^ p - ‖x' - y‖ ^ p| ≤
          ‖x - x'‖ * ((p : ℝ) * (2 ^ p * (((R : ℝ) + 1) ^ p + 1) * (1 + ‖y‖ ^ p))) :=
        hdiff.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg p)) (norm_nonneg _))
      calc |‖x - y‖ ^ p - ‖x' - y‖ ^ p| * G y
          ≤ (‖x - x'‖ * ((p : ℝ) * (2 ^ p * (((R : ℝ) + 1) ^ p + 1) * (1 + ‖y‖ ^ p)))) *
              G y := mul_le_mul_of_nonneg_right hker (hG_pos y).le
        _ = ((p : ℝ) * 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * ‖x - x'‖) *
              ((1 + ‖y‖ ^ p) * G y) := by ring
    rw [integral_const_mul] at hnorm_le
    calc γ * |∫ y, (‖x - y‖ ^ p * G y - ‖x' - y‖ ^ p * G y)|
        ≤ γ * (((p : ℝ) * 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * ‖x - x'‖) *
            ∫ y, (1 + ‖y‖ ^ p) * G y) := mul_le_mul_of_nonneg_left hnorm_le hγ.le
      _ ≤ γ * (((p : ℝ) * 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * ‖x - x'‖) * C₃) := by gcongr
      _ = (γ * (p : ℝ) * 2 ^ p * (((R : ℝ) + 1) ^ p + 1) * C₃) * ‖x - x'‖ := by ring

private lemma blowup_uniform_weighted_bound {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ : ℝ} (hγ : 0 < γ) {ε α r : ℕ → ℝ} {η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hε : ∀ k, 0 ≤ ε k ∧ ε k ≤ 1)
    (hα : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hr_pos : ∀ k, 0 < r k) (hr_zero : Tendsto r atTop (𝓝 0))
    (hη_cont : ∀ k, Continuous (η k)) (hη_zero : ∀ k, η k 0 = 1)
    (hη_ge : ∀ k x, 1 ≤ η k x)
    (hη_ie : ∀ k x, η k x = γ *
      ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) *
        (ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) * η k y +
          stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k))) :
    let G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
      ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) * η k y +
        stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k)
    (∀ k x, Integrable (fun y ↦ ‖x - y‖ ^ (2 * m - n : ℕ) * G k y) volume) ∧
    (∀ k, Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * G k y) volume) ∧
    (∀ k, Integrable (fun y ↦ ‖y‖ ^ (2 * m - n : ℕ) *
        (stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k))) volume) ∧
    (∀ k, ∫ y, ‖y‖ ^ (2 * m - n : ℕ) *
        (stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k)) ≤ γ⁻¹) ∧
    ∃ K₁ : ℕ, ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ k ≥ K₁, ∫ y, (1 + ‖y‖ ^ (2 * m - n : ℕ)) * G k y ≤ C₃ := by
  let p : ℕ := 2 * m - n
  have hη_pos : ∀ k x, 0 < η k x := fun k x ↦ lt_of_lt_of_le zero_lt_one (hη_ge k x)
  let G₁ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
    ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) * η k y
  let G₂ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
    stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k)
  let G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦ G₁ k y + G₂ k y
  have hG₁_nonneg : ∀ k y, 0 ≤ G₁ k y := fun k y ↦ by
    have hε0 := (hε k).1
    have hr0 := (hr_pos k).le
    have hf0 := (stereoConformalFactor_pos (r k • y)).le
    have hη0 := (hη_pos k y).le
    dsimp only [G₁]; positivity
  have hG₂_pos : ∀ k y, 0 < G₂ k y := fun k y ↦
    mul_pos (Real.rpow_pos_of_pos (stereoConformalFactor_pos _) _)
      (Real.rpow_pos_of_pos (hη_pos k y) _)
  have hG_pos : ∀ k y, 0 < G k y := fun k y ↦
    add_pos_of_nonneg_of_pos (hG₁_nonneg k y) (hG₂_pos k y)
  have hG₁_cont : ∀ k, Continuous (G₁ k) := fun k ↦
    ((continuous_const.mul
      ((continuous_stereoConformalFactor.comp (continuous_const_smul (r k))).pow _)).mul
      (hη_cont k))
  have hG₂_cont : ∀ k, Continuous (G₂ k) := fun k ↦
    ((continuous_stereoConformalFactor.comp (continuous_const_smul (r k))).rpow_const
      fun y ↦ Or.inl (stereoConformalFactor_pos _).ne').mul
      ((hη_cont k).rpow_const fun y ↦ Or.inl (hη_pos k y).ne')
  have hG_cont : ∀ k, Continuous (G k) := fun k ↦ (hG₁_cont k).add (hG₂_cont k)
  have hG_riesz : ∀ k x, Integrable (fun y ↦ ‖x - y‖ ^ p * G k y) volume := fun k x ↦ by
    by_contra hnot
    have h0 : η k x = 0 := by rw [hη_ie k x, integral_undef hnot, mul_zero]
    linarith [hη_pos k x]
  have hG_wt : ∀ k, Integrable (fun y ↦ (1 + ‖y‖ ^ p) * G k y) volume := fun k ↦
    integrable_weighted_of_pos_riesz hn (hG_cont k) (hG_pos k) (hG_riesz k)
  have hG₁_wt : ∀ k, Integrable (fun y ↦ (1 + ‖y‖ ^ p) * G₁ k y) volume := fun k ↦
    (hG_wt k).mono'
      (((continuous_const.add (continuous_norm.pow p)).mul (hG₁_cont k)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG₁_nonneg k y))]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hG₂_pos k y).le) (by positivity))
  have hG₂_wt : ∀ k, Integrable (fun y ↦ (1 + ‖y‖ ^ p) * G₂ k y) volume := fun k ↦
    (hG_wt k).mono'
      (((continuous_const.add (continuous_norm.pow p)).mul (hG₂_cont k)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG₂_pos k y).le)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hG₁_nonneg k y)) (by positivity))
  have hG₁_pow : ∀ k, Integrable (fun y ↦ ‖y‖ ^ p * G₁ k y) volume := fun k ↦
    (hG₁_wt k).mono' (((continuous_norm.pow p).mul (hG₁_cont k)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG₁_nonneg k y))]
        exact mul_le_mul_of_nonneg_right (by linarith) (hG₁_nonneg k y))
  have hG₂_pow : ∀ k, Integrable (fun y ↦ ‖y‖ ^ p * G₂ k y) volume := fun k ↦
    (hG₂_wt k).mono' (((continuous_norm.pow p).mul (hG₂_cont k)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG₂_pos k y).le)]
        exact mul_le_mul_of_nonneg_right (by linarith) (hG₂_pos k y).le)
  have hG₁_int : ∀ k, Integrable (G₁ k) volume := fun k ↦
    (hG₁_wt k).mono' (hG₁_cont k).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hG₁_nonneg k y)]
      nlinarith [hG₁_nonneg k y, pow_nonneg (norm_nonneg y) p])
  have hG₂_int : ∀ k, Integrable (G₂ k) volume := fun k ↦
    (hG₂_wt k).mono' (hG₂_cont k).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hG₂_pos k y).le]
      nlinarith [(hG₂_pos k y).le, pow_nonneg (norm_nonneg y) p])
  have hmom_eq : ∀ k, ∫ y, ‖y‖ ^ p * G k y = γ⁻¹ := fun k ↦ by
    have h0 := hη_ie k 0
    rw [hη_zero k] at h0
    have hsimp : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ p * G k y) = fun y ↦ ‖y‖ ^ p * G k y := by
      ext y; simp
    rw [hsimp] at h0
    exact eq_inv_of_mul_eq_one_right h0.symm
  have hmom₁ : ∀ k, ∫ y, ‖y‖ ^ p * G₁ k y ≤ γ⁻¹ := fun k ↦ by
    rw [← hmom_eq k]
    refine integral_mono (hG₁_pow k) (by simpa using hG_riesz k 0) fun y ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hG₂_pos k y).le) (by positivity)
  have hmom₂ : ∀ k, ∫ y, ‖y‖ ^ p * G₂ k y ≤ γ⁻¹ := fun k ↦ by
    rw [← hmom_eq k]
    refine integral_mono (hG₂_pow k) (by simpa using hG_riesz k 0) fun y ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hG₁_nonneg k y)) (by positivity)
  set V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  set M₂ : ℝ := (2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2)
  have hG₂_le_M₂ : ∀ k y, G₂ k y ≤ M₂ := fun k y ↦ by
    have hc_nonneg : 0 ≤ -cAlpha m n (α k) := neg_nonneg.mpr (cAlpha_nonpos hnm (hα k).2)
    have hc_le : -cAlpha m n (α k) ≤ ((n : ℝ) + 2 * m) / 2 := by
      rw [neg_cAlpha_eq]
      have hα0 := (hα k).1
      have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
      nlinarith
    have hf_le : stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) ≤ M₂ :=
      (Real.rpow_le_rpow (stereoConformalFactor_pos _).le (stereoConformalFactor_le_two _)
        hc_nonneg).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le)
    have hη_le : (η k y) ^ (-α k) ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (hη_ge k y) (by linarith [(hα k).1])
    dsimp only [G₂]
    calc stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k)
        ≤ M₂ * 1 := mul_le_mul hf_le hη_le (Real.rpow_nonneg (hη_pos k y).le _) (by positivity)
      _ = M₂ := mul_one _
  set C₂ : ℝ := M₂ * V + 2 * γ⁻¹
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  have hG₂_wt_le : ∀ k, ∫ y, (1 + ‖y‖ ^ p) * G₂ k y ≤ C₂ := fun k ↦ by
    have hsplit : ∫ y, G₂ k y =
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, G₂ k y) +
          ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, G₂ k y :=
      (integral_add_compl measurableSet_ball (hG₂_int k)).symm
    have hB1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, G₂ k y ≤ M₂ * V := by
      have h1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, G₂ k y ≤
          ∫ _y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, M₂ :=
        setIntegral_mono_on (hG₂_int k).integrableOn
          (integrableOn_const (by simp [measure_ball_lt_top.ne])) measurableSet_ball
          (fun y _ ↦ hG₂_le_M₂ k y)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1
    have hB1c : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, G₂ k y ≤ γ⁻¹ := by
      have h1 : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, G₂ k y ≤
          ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖y‖ ^ p * G₂ k y :=
        setIntegral_mono_on (hG₂_int k).integrableOn (hG₂_pow k).integrableOn
          measurableSet_ball.compl fun y hy ↦ by
            have hy1 : 1 ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy)
            have hpow1 : (1 : ℝ) ≤ ‖y‖ ^ p := one_le_pow₀ hy1
            nlinarith [(hG₂_pos k y).le]
      have h2 := setIntegral_le_integral (s := (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ)
        (hG₂_pow k) (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hG₂_pos k y).le)
      exact (h1.trans h2).trans (hmom₂ k)
    have hadd : ∫ y, (1 + ‖y‖ ^ p) * G₂ k y = (∫ y, G₂ k y) + ∫ y, ‖y‖ ^ p * G₂ k y := by
      rw [← integral_add (hG₂_int k) (hG₂_pow k)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [hadd, hsplit]
    dsimp only [C₂]; linarith [hmom₂ k]
  set C_A : ℝ := γ * (2 ^ (p + 1) * γ⁻¹ + 2 ^ p * C₂)
  have hC_A_nonneg : 0 ≤ C_A := by positivity
  have hη_B1_pt : ∀ k, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      η k x ≤ (γ * 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m)) *
          (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y) + C_A := fun k x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
    have hker₁_int : Integrable (fun y ↦ ‖x - y‖ ^ p * G₁ k y) volume := by
      refine ((hG₁_wt k).const_mul (2 ^ p * 2)).mono'
        ((((continuous_const.sub continuous_id).norm.pow p).mul (hG₁_cont k)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG₁_nonneg k y))]
      have htri : ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) p).trans
          (add_pow_le_two_pow_mul_local (norm_nonneg x) (norm_nonneg y) p)
      have hxpow : ‖x‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
      have hle : ‖x - y‖ ^ p ≤ 2 ^ p * 2 * (1 + ‖y‖ ^ p) := by
        nlinarith [pow_nonneg (norm_nonneg y) p, show (0 : ℝ) ≤ 2 ^ p by positivity]
      calc ‖x - y‖ ^ p * G₁ k y ≤ (2 ^ p * 2 * (1 + ‖y‖ ^ p)) * G₁ k y :=
            mul_le_mul_of_nonneg_right hle (hG₁_nonneg k y)
        _ = 2 ^ p * 2 * ((1 + ‖y‖ ^ p) * G₁ k y) := by ring
    have hker₂_int : Integrable (fun y ↦ ‖x - y‖ ^ p * G₂ k y) volume := by
      refine ((hG₂_wt k).const_mul (2 ^ p)).mono'
        ((((continuous_const.sub continuous_id).norm.pow p).mul (hG₂_cont k)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG₂_pos k y).le)]
      have htri : ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) p).trans
          (add_pow_le_two_pow_mul_local (norm_nonneg x) (norm_nonneg y) p)
      have hxpow : ‖x‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
      have hle : ‖x - y‖ ^ p ≤ 2 ^ p * (1 + ‖y‖ ^ p) := by
        nlinarith [show (0 : ℝ) ≤ 2 ^ p by positivity]
      calc ‖x - y‖ ^ p * G₂ k y ≤ (2 ^ p * (1 + ‖y‖ ^ p)) * G₂ k y :=
            mul_le_mul_of_nonneg_right hle (hG₂_pos k y).le
        _ = 2 ^ p * ((1 + ‖y‖ ^ p) * G₂ k y) := by ring
    have hsplitG : ∫ y, ‖x - y‖ ^ p * G k y =
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x - y‖ ^ p * G₁ k y) +
          (∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖x - y‖ ^ p * G₁ k y) +
          (∫ y, ‖x - y‖ ^ p * G₂ k y) := by
      have hadd : ∫ y, ‖x - y‖ ^ p * G k y =
          (∫ y, ‖x - y‖ ^ p * G₁ k y) + ∫ y, ‖x - y‖ ^ p * G₂ k y := by
        rw [← integral_add hker₁_int hker₂_int]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [G]; ring)
      rw [hadd, ← integral_add_compl measurableSet_ball hker₁_int]
    have hη_B1_int : IntegrableOn (η k) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
      ((hη_cont k).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hT1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x - y‖ ^ p * G₁ k y ≤
        2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m) *
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hker₁_int.integrableOn (hη_B1_int.const_mul _)
        measurableSet_ball fun y hy ↦ ?_
      have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
      have hxy : ‖x - y‖ ^ p ≤ 2 ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) p
      have hε0 := (hε k).1
      have hε1 := (hε k).2
      have hr0 := (hr_pos k).le
      have hf0 := (stereoConformalFactor_pos (r k • y)).le
      have hf2 : stereoConformalFactor (r k • y) ^ (2 * m) ≤ 2 ^ (2 * m) :=
        pow_le_pow_left₀ hf0 (stereoConformalFactor_le_two _) (2 * m)
      have h1 : ε k * (r k) ^ (2 * m) ≤ (r k) ^ (2 * m) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 (pow_nonneg hr0 (2 * m))
      have h2 : ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) ≤
          2 ^ (2 * m) * (r k) ^ (2 * m) := by
        calc ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m)
            ≤ (r k) ^ (2 * m) * 2 ^ (2 * m) :=
              mul_le_mul h1 hf2 (pow_nonneg hf0 _) (pow_nonneg hr0 _)
          _ = 2 ^ (2 * m) * (r k) ^ (2 * m) := mul_comm _ _
      have hG₁_le : G₁ k y ≤ 2 ^ (2 * m) * (r k) ^ (2 * m) * η k y :=
        mul_le_mul_of_nonneg_right h2 (hη_pos k y).le
      calc ‖x - y‖ ^ p * G₁ k y ≤ 2 ^ p * (2 ^ (2 * m) * (r k) ^ (2 * m) * η k y) :=
            mul_le_mul hxy hG₁_le (hG₁_nonneg k y) (by positivity)
        _ = 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m) * η k y := by ring
    have hT2 : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖x - y‖ ^ p * G₁ k y ≤
        2 ^ (p + 1) * γ⁻¹ := by
      have h1 : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖x - y‖ ^ p * G₁ k y ≤
          ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, 2 ^ (p + 1) * (‖y‖ ^ p * G₁ k y) :=
        setIntegral_mono_on hker₁_int.integrableOn ((hG₁_pow k).const_mul _).integrableOn
          measurableSet_ball.compl fun y hy ↦ by
            have hy1 : 1 ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy)
            have htri : ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
              (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) p).trans
                (add_pow_le_two_pow_mul_local (norm_nonneg x) (norm_nonneg y) p)
            have hxy_le : ‖x‖ ^ p ≤ ‖y‖ ^ p := pow_le_pow_left₀ (norm_nonneg x) (hx1.trans hy1) p
            have hxy : ‖x - y‖ ^ p ≤ 2 ^ (p + 1) * ‖y‖ ^ p :=
              calc ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := htri
                _ ≤ 2 ^ p * (‖y‖ ^ p + ‖y‖ ^ p) := by gcongr
                _ = 2 ^ (p + 1) * ‖y‖ ^ p := by rw [pow_succ]; ring
            calc ‖x - y‖ ^ p * G₁ k y ≤ (2 ^ (p + 1) * ‖y‖ ^ p) * G₁ k y :=
                  mul_le_mul_of_nonneg_right hxy (hG₁_nonneg k y)
              _ = 2 ^ (p + 1) * (‖y‖ ^ p * G₁ k y) := by ring
      have h2 : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, 2 ^ (p + 1) * (‖y‖ ^ p * G₁ k y) ≤
          2 ^ (p + 1) * ∫ y, ‖y‖ ^ p * G₁ k y := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (hG₁_pow k)
            (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hG₁_nonneg k y)))
          (by positivity)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (hmom₁ k) (by positivity))
    have hT3 : ∫ y, ‖x - y‖ ^ p * G₂ k y ≤ 2 ^ p * C₂ := by
      have h1 : ∫ y, ‖x - y‖ ^ p * G₂ k y ≤ ∫ y, 2 ^ p * ((1 + ‖y‖ ^ p) * G₂ k y) :=
        integral_mono hker₂_int ((hG₂_wt k).const_mul _) fun y ↦ by
          have htri : ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
            (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) p).trans
              (add_pow_le_two_pow_mul_local (norm_nonneg x) (norm_nonneg y) p)
          have hxpow : ‖x‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
          have hle : ‖x - y‖ ^ p ≤ 2 ^ p * (1 + ‖y‖ ^ p) := by
            nlinarith [show (0 : ℝ) ≤ 2 ^ p by positivity]
          calc ‖x - y‖ ^ p * G₂ k y ≤ (2 ^ p * (1 + ‖y‖ ^ p)) * G₂ k y :=
                mul_le_mul_of_nonneg_right hle (hG₂_pos k y).le
            _ = 2 ^ p * ((1 + ‖y‖ ^ p) * G₂ k y) := by ring
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hG₂_wt_le k) (by positivity))
    rw [hη_ie k x, hsplitG]
    dsimp only [C_A]; nlinarith
  have hr_pow_zero : Tendsto (fun k ↦ (r k) ^ (2 * m)) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : 2 * m ≠ 0)] using hr_zero.pow (2 * m)
  have hcoeff_zero :
      Tendsto (fun k ↦ (γ * 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m)) * V) atTop (𝓝 0) := by
    simpa using (hr_pow_zero.const_mul (γ * 2 ^ p * 2 ^ (2 * m))).mul_const V
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((hr_zero.eventually (Iic_mem_nhds zero_lt_one)).and
      (hcoeff_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  have hη_B1_le : ∀ k ≥ K₁, ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k x ≤ 2 * C_A * V := by
    intro k hk
    have hη_int : IntegrableOn (η k) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
      ((hη_cont k).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hint_le :
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k x ≤
          ∫ _x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ((γ * 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m)) *
              (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y) + C_A) :=
      setIntegral_mono_on hη_int
        (integrableOn_const (by simp [measure_ball_lt_top.ne])) measurableSet_ball (hη_B1_pt k)
    rw [setIntegral_const, smul_eq_mul] at hint_le
    have hI_nonneg : 0 ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y :=
      setIntegral_nonneg measurableSet_ball fun y _ ↦ (hη_pos k y).le
    have hmul : V * ((γ * 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m)) *
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y) ≤
        (1 / 2) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y :=
      calc V * ((γ * 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m)) *
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y)
          = ((γ * 2 ^ p * 2 ^ (2 * m) * (r k) ^ (2 * m)) * V) *
              ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y := by ring
        _ ≤ (1 / 2) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, η k y :=
              mul_le_mul_of_nonneg_right (hK₁ k hk).2 hI_nonneg
    dsimp only [V] at hint_le hmul ⊢
    linarith
  set C₃ : ℝ := 2 ^ (2 * m) * (2 * C_A * V) + 2 * γ⁻¹ + C₂
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨hG_riesz, hG_wt, hG₂_pow, hmom₂, K₁, C₃, hC₃_pos, fun k hk ↦ ?_⟩
  have hG₁_B1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, G₁ k y ≤
      2 ^ (2 * m) * (2 * C_A * V) := by
    have hη_int : IntegrableOn (η k) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
      ((hη_cont k).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have h1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, G₁ k y ≤
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, 2 ^ (2 * m) * η k y :=
      setIntegral_mono_on (hG₁_int k).integrableOn (hη_int.const_mul _) measurableSet_ball
        fun y _ ↦ by
          have hε0 := (hε k).1
          have hε1 := (hε k).2
          have hr0 := (hr_pos k).le
          have hr1 : (r k) ^ (2 * m) ≤ 1 := pow_le_one₀ hr0 (hK₁ k hk).1
          have hf0 := (stereoConformalFactor_pos (r k • y)).le
          have hf2 : stereoConformalFactor (r k • y) ^ (2 * m) ≤ 2 ^ (2 * m) :=
            pow_le_pow_left₀ hf0 (stereoConformalFactor_le_two _) _
          have ha : ε k * (r k) ^ (2 * m) ≤ 1 := by
            simpa only [one_mul] using mul_le_mul hε1 hr1 (pow_nonneg hr0 _) zero_le_one
          have hb : ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) ≤
              2 ^ (2 * m) := by
            simpa only [one_mul] using mul_le_mul ha hf2 (pow_nonneg hf0 _) zero_le_one
          exact mul_le_mul_of_nonneg_right hb (hη_pos k y).le
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hη_B1_le k hk) (by positivity))
  have hG₁_B1c : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, G₁ k y ≤ γ⁻¹ := by
    have h1 : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, G₁ k y ≤
        ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖y‖ ^ p * G₁ k y :=
      setIntegral_mono_on (hG₁_int k).integrableOn (hG₁_pow k).integrableOn
        measurableSet_ball.compl fun y hy ↦ by
          have hy1 : 1 ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy)
          have hpow1 : (1 : ℝ) ≤ ‖y‖ ^ p := one_le_pow₀ hy1
          nlinarith [hG₁_nonneg k y]
    have h2 := setIntegral_le_integral (s := (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ)
      (hG₁_pow k) (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hG₁_nonneg k y))
    exact (h1.trans h2).trans (hmom₁ k)
  have hG₁_tot : ∫ y, (1 + ‖y‖ ^ p) * G₁ k y ≤ 2 ^ (2 * m) * (2 * C_A * V) + 2 * γ⁻¹ := by
    have hadd : ∫ y, (1 + ‖y‖ ^ p) * G₁ k y = (∫ y, G₁ k y) + ∫ y, ‖y‖ ^ p * G₁ k y := by
      rw [← integral_add (hG₁_int k) (hG₁_pow k)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have hsplit : ∫ y, G₁ k y =
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, G₁ k y) +
          ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, G₁ k y :=
      (integral_add_compl measurableSet_ball (hG₁_int k)).symm
    rw [hadd, hsplit]; linarith [hmom₁ k]
  have hsum : ∫ y, (1 + ‖y‖ ^ p) * G k y =
      (∫ y, (1 + ‖y‖ ^ p) * G₁ k y) + ∫ y, (1 + ‖y‖ ^ p) * G₂ k y := by
    rw [← integral_add (hG₁_wt k) (hG₂_wt k)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [G]; ring)
  rw [hsum]; dsimp only [C₃]; linarith [hG₂_wt_le k]

private lemma blowup_fatou_contradiction {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ C₄ α_inf : ℝ} (hC₄ : 0 < C₄) (hα_nonneg : 0 ≤ α_inf)
    (hα_inf : α_inf ≤ (2 * m : ℝ) / ((2 * m : ℝ) - n))
    {α r : ℕ → ℝ} {η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {η_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα_lim : Tendsto α atTop (𝓝 α_inf)) (hr_zero : Tendsto r atTop (𝓝 0))
    (hη_cont : ∀ k, Continuous (η k)) (hη_pos : ∀ k x, 0 < η k x)
    (hη_lim : ∀ x, Tendsto (fun k ↦ η k x) atTop (𝓝 (η_lim x)))
    (hη_lim_ge : ∀ x, 1 ≤ η_lim x)
    (hη_lim_le : ∀ x, η_lim x ≤ C₄ * (1 + ‖x‖ ^ (2 * m - n : ℕ)))
    (hg_int : ∀ k, Integrable (fun y ↦ ‖y‖ ^ (2 * m - n : ℕ) *
      (stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k))) volume)
    (hg_le : ∀ k, ∫ y, ‖y‖ ^ (2 * m - n : ℕ) *
      (stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k)) ≤ γ⁻¹) :
    False := by
  let p : ℕ := 2 * m - n
  have hp_cast : (p : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
    ‖y‖ ^ p * (stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k))
  let g_lim : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖y‖ ^ p * (2 : ℝ) ^ (-cAlpha m n α_inf) * (η_lim y) ^ (-α_inf)
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦
    (continuous_norm.pow p).mul
      (((continuous_stereoConformalFactor.comp (continuous_const_smul (r k))).rpow_const
        fun y ↦ Or.inl (stereoConformalFactor_pos _).ne').mul
        ((hη_cont k).rpow_const fun y ↦ Or.inl (hη_pos k y).ne'))
  have hg_tendsto : ∀ y,
      Tendsto (fun k ↦ ENNReal.ofReal (g k y)) atTop (𝓝 (ENNReal.ofReal (g_lim y))) := fun y ↦ by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hsmul : Tendsto (fun k ↦ r k • y) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
      simpa only [zero_smul] using hr_zero.smul_const y
    have hf_sub : Tendsto (fun k ↦ stereoConformalFactor (r k • y)) atTop (𝓝 2) := by
      simpa only [Function.comp_def, stereoConformalFactor_zero] using
        continuous_stereoConformalFactor.continuousAt.tendsto.comp hsmul
    have hc_sub : Tendsto (fun k ↦ -cAlpha m n (α k)) atTop (𝓝 (-cAlpha m n α_inf)) := by
      simp_rw [cAlpha_def]
      exact ((hα_lim.mul_const _).sub_const _).neg
    have h1 : Tendsto (fun k ↦ stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)))
        atTop (𝓝 ((2 : ℝ) ^ (-cAlpha m n α_inf))) :=
      hf_sub.rpow hc_sub (Or.inl (by norm_num))
    have h2 : Tendsto (fun k ↦ (η k y) ^ (-α k)) atTop (𝓝 ((η_lim y) ^ (-α_inf))) :=
      (hη_lim y).rpow hα_lim.neg (Or.inl (lt_of_lt_of_le zero_lt_one (hη_lim_ge y)).ne')
    simpa only [g, g_lim, mul_assoc] using (tendsto_const_nhds (x := ‖y‖ ^ p)).mul (h1.mul h2)
  have hfatou : ∫⁻ y, ENNReal.ofReal (g_lim y) ≤ ENNReal.ofReal γ⁻¹ := by
    have hliminf_eq : (fun y ↦ ENNReal.ofReal (g_lim y)) =
        fun y ↦ liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop :=
      funext fun y ↦ (hg_tendsto y).liminf_eq.symm
    rw [hliminf_eq]
    refine (lintegral_liminf_le fun k ↦
      ENNReal.continuous_ofReal.measurable.comp (hg_cont k).measurable).trans ?_
    have hle_k : ∀ k, ∫⁻ y, ENNReal.ofReal (g k y) ≤ ENNReal.ofReal γ⁻¹ := fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int k)
        (Eventually.of_forall fun y ↦ mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (stereoConformalFactor_pos _).le _)
            (Real.rpow_nonneg (hη_pos k y).le _)))]
      exact ENNReal.ofReal_le_ofReal (hg_le k)
    calc liminf (fun k ↦ ∫⁻ y, ENNReal.ofReal (g k y)) atTop
        ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal γ⁻¹) atTop :=
          liminf_le_liminf (Eventually.of_forall hle_k)
      _ = ENNReal.ofReal γ⁻¹ := liminf_const _
  set c₅ : ℝ := (2 : ℝ) ^ (-cAlpha m n α_inf) * (2 * C₄) ^ (-α_inf)
  have hc₅_pos : 0 < c₅ := by positivity
  have hexp_ge : -(n : ℝ) ≤ (p : ℝ) * (1 - α_inf) := by
    have hp_pos : (0 : ℝ) < (2 * m : ℝ) - n := by
      have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
      linarith
    have hmul : α_inf * ((2 * m : ℝ) - n) ≤ 2 * m := (le_div_iff₀ hp_pos).mp hα_inf
    rw [hp_cast]; nlinarith
  have hlow_glim : ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
      ENNReal.ofReal c₅ * ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) ≤ ENNReal.ofReal (g_lim y) := by
    intro y hy
    have hy1 : (1 : ℝ) ≤ ‖y‖ := hy
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy1
    rw [← ENNReal.ofReal_mul hc₅_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hη_ub : η_lim y ≤ (2 * C₄) * ‖y‖ ^ p := by
      have h1 : (1 : ℝ) ≤ ‖y‖ ^ p := one_le_pow₀ hy1
      calc η_lim y ≤ C₄ * (1 + ‖y‖ ^ p) := hη_lim_le y
        _ ≤ C₄ * (‖y‖ ^ p + ‖y‖ ^ p) := by gcongr
        _ = (2 * C₄) * ‖y‖ ^ p := by ring
    have hη_rpow : ((2 * C₄) * ‖y‖ ^ p) ^ (-α_inf) ≤ (η_lim y) ^ (-α_inf) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (hη_lim_ge y)) hη_ub
        (neg_nonpos.mpr hα_nonneg)
    have hsplit_rpow : ((2 * C₄) * ‖y‖ ^ p) ^ (-α_inf) =
        (2 * C₄) ^ (-α_inf) * ‖y‖ ^ ((p : ℝ) * (-α_inf)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖y‖ p,
        ← Real.rpow_mul hy_pos.le]
    have hpow_comb : ‖y‖ ^ p * ‖y‖ ^ ((p : ℝ) * (-α_inf)) = ‖y‖ ^ ((p : ℝ) * (1 - α_inf)) := by
      rw [← Real.rpow_natCast ‖y‖ p, ← Real.rpow_add hy_pos]; congr 1; ring
    have hpow_ge : ‖y‖ ^ (-(n : ℝ)) ≤ ‖y‖ ^ ((p : ℝ) * (1 - α_inf)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 hexp_ge
    dsimp only [g_lim, c₅]
    calc (2 : ℝ) ^ (-cAlpha m n α_inf) * (2 * C₄) ^ (-α_inf) * ‖y‖ ^ (-(n : ℝ))
        ≤ (2 : ℝ) ^ (-cAlpha m n α_inf) * (2 * C₄) ^ (-α_inf) *
            ‖y‖ ^ ((p : ℝ) * (1 - α_inf)) := by gcongr
      _ = ‖y‖ ^ p * (2 : ℝ) ^ (-cAlpha m n α_inf) *
            ((2 * C₄) ^ (-α_inf) * ‖y‖ ^ ((p : ℝ) * (-α_inf))) := by rw [← hpow_comb]; ring
      _ = ‖y‖ ^ p * (2 : ℝ) ^ (-cAlpha m n α_inf) * ((2 * C₄) * ‖y‖ ^ p) ^ (-α_inf) := by
            rw [hsplit_rpow]
      _ ≤ ‖y‖ ^ p * (2 : ℝ) ^ (-cAlpha m n α_inf) * (η_lim y) ^ (-α_inf) := by gcongr
  have htop_le : ⊤ ≤ ENNReal.ofReal γ⁻¹ :=
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal c₅ *
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
              ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := by
            rw [lintegral_norm_rpow_neg_dim_eq_top hn,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₅_pos).ne']
      _ = ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
            ENNReal.ofReal c₅ * ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) :=
            (lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
              (measurable_norm.pow_const _))).symm
      _ ≤ ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ ‖y‖},
            ENNReal.ofReal (g_lim y) :=
            setLIntegral_mono_ae' (measurableSet_le measurable_const measurable_norm)
              (Eventually.of_forall hlow_glim)
      _ ≤ ∫⁻ y, ENNReal.ofReal (g_lim y) := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal γ⁻¹ := hfatou
  exact ENNReal.ofReal_ne_top (top_unique htop_le)

/-- Blow-up regime contradiction (Case 1 of Lemma 3.2, extended uniformly to varying
`α_k → α_∞ ≤ 2m / (2m - n)` and `ε_k ∈ [0, εStar]` with `εStar < 1`): a sequence of positive
continuous solutions `u_k` of the Euclidean GJMS integral equation attaining their global minima at
`0` cannot satisfy `u_k(0) → 0`. -/
theorem not_tendsto_zero_of_blowup_regime {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar α_inf : ℝ} (hεStar : εStar < 1)
    {ε α : ℕ → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hε : ∀ k, 0 ≤ ε k ∧ ε k ≤ εStar)
    (hα : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hα_lim : Tendsto α atTop (𝓝 α_inf))
    (hα_inf : α_inf ≤ (2 * m : ℝ) / ((2 * m : ℝ) - n))
    (hu_cont : ∀ k, Continuous (u k))
    (hu_pos : ∀ k x, 0 < u k x)
    (hu_min : ∀ k x, u k 0 ≤ u k x)
    (hu_ie : ∀ k x, u k x =
      gammaConst m n *
        ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n (ε k) (α k) (u k) y)
    (hu_zero : Tendsto (fun k ↦ u k 0) atTop (𝓝 0)) :
    False := by
  have hn1 : 1 ≤ n := by omega
  have hγ : 0 < gammaConst m n := gammaConst_pos hodd hn hnm
  let r : ℕ → ℝ := fun k ↦ (u k 0) ^ ((1 + α k) / (2 * m : ℝ))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ Real.rpow_pos_of_pos (hu_pos k 0) _
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hq_pos : (0 : ℝ) < 1 / (2 * m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      positivity
    have hupper : Tendsto (fun k ↦ (u k 0) ^ (1 / (2 * m : ℝ))) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hq_pos.ne']
      exact (Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp hu_zero
    refine squeeze_zero' (Eventually.of_forall fun k ↦ (hr_pos k).le) ?_ hupper
    filter_upwards [hu_zero.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    have h2m : (0 : ℝ) < 2 * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      positivity
    exact Real.rpow_le_rpow_of_exponent_ge (hu_pos k 0) hk.le
      (div_le_div_of_nonneg_right (by linarith [(hα k).1]) h2m.le)
  let η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ u k (r k • x) / u k 0
  have hη_cont : ∀ k, Continuous (η k) := fun k ↦
    ((hu_cont k).comp (continuous_const_smul (r k))).div_const (u k 0)
  have hη_zero : ∀ k, η k 0 = 1 := fun k ↦ by
    simp only [η, smul_zero, div_self (hu_pos k 0).ne']
  have hη_ge : ∀ k x, 1 ≤ η k x := fun k x ↦
    (one_le_div (hu_pos k 0)).mpr (hu_min k (r k • x))
  have hη_pos : ∀ k x, 0 < η k x := fun k x ↦ lt_of_lt_of_le zero_lt_one (hη_ge k x)
  have hη_ie := fun k ↦ blowup_rescale_ie hnm (hu_pos k) (hu_ie k)
  obtain ⟨hG_riesz, hG_wt, hG₂_pow, hmom₂, K₁, C₃, hC₃_pos, hG_wt_le⟩ :=
    blowup_uniform_weighted_bound hn1 hnm hγ
      (fun k ↦ ⟨(hε k).1, (hε k).2.trans hεStar.le⟩) hα hr_pos hr_zero
      hη_cont hη_zero hη_ge hη_ie
  have hG_pos : ∀ k y, 0 <
      ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) * η k y +
        stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k) := fun k y ↦ by
    have hε0 := (hε k).1
    have hr0 := (hr_pos k).le
    have hf0 := stereoConformalFactor_pos (r k • y)
    have hη0 := hη_pos k y
    have h1 : 0 ≤ ε k * (r k) ^ (2 * m) * stereoConformalFactor (r k • y) ^ (2 * m) * η k y := by
      positivity
    have h2 : 0 < stereoConformalFactor (r k • y) ^ (-cAlpha m n (α k)) * (η k y) ^ (-α k) := by
      positivity
    linarith
  have hbounds := fun k (hk : K₁ ≤ k) ↦ blowup_growth_and_lipschitz hγ (hG_pos k)
    (hG_riesz k) (hG_wt k) (hG_wt_le k hk) (hη_ie k)
  let C₄ : ℝ := gammaConst m n * 2 ^ (2 * m - n : ℕ) * C₃
  have hC₄_pos : 0 < C₄ := by positivity
  obtain ⟨ψ, η_lim, hψ_mono, hψ_lim⟩ := exists_subseq_pointwise_of_locally_lipschitz
    (f := fun k ↦ η (k + K₁)) (B := fun x ↦ C₄ * (1 + ‖x‖ ^ (2 * m - n : ℕ)))
    (fun k x ↦ ⟨(hη_pos (k + K₁) x).le, (hbounds (k + K₁) (Nat.le_add_left K₁ k)).1 x⟩)
    (fun R ↦ ⟨gammaConst m n * ((2 * m - n : ℕ) : ℝ) * 2 ^ (2 * m - n : ℕ) *
        (((R : ℝ) + 1) ^ (2 * m - n : ℕ) + 1) * C₃, by positivity,
      fun k x hx x' hx' ↦ (hbounds (k + K₁) (Nat.le_add_left K₁ k)).2 R x hx x' hx'⟩)
  let φ : ℕ → ℕ := fun k ↦ ψ k + K₁
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) K₁
  exact blowup_fatou_contradiction hn1 hnm hC₄_pos
    (ge_of_tendsto hα_lim (Eventually.of_forall fun k ↦ (hα k).1.le)) hα_inf
    (hα_lim.comp hφ_mono.tendsto_atTop) (hr_zero.comp hφ_mono.tendsto_atTop)
    (fun k ↦ hη_cont (φ k)) (fun k ↦ hη_pos (φ k)) hψ_lim
    (fun x ↦ ge_of_tendsto (hψ_lim x) (Eventually.of_forall fun k ↦ hη_ge (φ k) x))
    (fun x ↦ le_of_tendsto (hψ_lim x)
      (Eventually.of_forall fun k ↦ (hbounds (φ k) (Nat.le_add_left K₁ (ψ k))).1 x))
    (fun k ↦ hG₂_pow (φ k)) (fun k ↦ hmom₂ (φ k))

end Papers.arxiv_2307_05401

end
