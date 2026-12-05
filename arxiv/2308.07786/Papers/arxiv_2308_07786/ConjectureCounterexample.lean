module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs
public import Papers.arxiv_2308_07786.FIFExistence
public import Papers.arxiv_2308_07786.BoxDimOsc

import Papers.arxiv_2308_07786.MatrixMonotonicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexample Disproving the Section 6.2 Conjecture

This module formalizes and disproves the Section 6.2 conjecture of Jiang and Ruan
(`arXiv:2308.07786v2`), constructing an explicit $5$-piece generalized affine fractal
interpolation function $f$ on $[0, 1]$ satisfying all standing conditions (A1)–(A3) such that:

- $\rho_* = \rho^* = 8 / 5 > 1$;
- $\mathrm{Var}(f, [0, 1]) = \infty$;
- $\dim_B(\Gamma f) = 1 + \log(3 / 2) / \log 5 < 1 + \log(8 / 5) / \log 5$.

All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_07786.conjS`, `Papers.arxiv_2308_07786.conjQ`,
  `Papers.arxiv_2308_07786.conjCounterexampleFIF`: the $5$-piece counterexample FIF system.
- `Papers.arxiv_2308_07786.conjCounterexampleFIF_valid`: non-vacuity and parameter witness for
  the counterexample system.
- `Papers.arxiv_2308_07786.conjCounterexampleFIF_rhoInf_eq_rhoSup`: proof that
  $\rho_* = \rho^* = 8 / 5$.
- `Papers.arxiv_2308_07786.conjCounterexampleFIF_eVariationOn_eq_top`: proof that
  $\mathrm{Var}(f, [0, 1]) = \infty$.
- `Papers.arxiv_2308_07786.conjCounterexampleFIF_hasBoxDim`: exact box dimension
  $\dim_B(\Gamma f) = 1 + \log(3 / 2) / \log 5$.
- `Papers.arxiv_2308_07786.section_6_2_conjecture_false`: disproof of the Section 6.2
  conjecture.
-/

public section

open Set Metric Filter Topology Matrix
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_07786

/-! ### Bounded-Variation and Clamping Helpers -/

private lemma boundedVariationOn_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) (a b : ℝ) : BoundedVariationOn g (Icc a b) := by
  rw [BoundedVariationOn, eVariationOn]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top :
      (K : ℝ≥0∞) * ENNReal.ofReal (b - a) < ⊤))
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      ≤ ∑ i ∈ Finset.range n, (K : ℝ≥0∞) * ENNReal.ofReal (u (i + 1) - u i) :=
        Finset.sum_le_sum fun i _ ↦ (hg (u (i + 1)) (u i)).trans_eq (by
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))])
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i)) := by
        rw [← Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ i))]
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
        rw [Finset.sum_range_sub u n]
        exact mul_le_mul' le_rfl
          (ENNReal.ofReal_le_ofReal (by linarith [(hu_mem 0).1, (hu_mem n).2]))

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h1 : ∀ u v : ℝ, max 0 u - max 0 v ≤ |u - v| := fun u v ↦ by
    have h0 : 0 ≤ |u - v| := abs_nonneg _
    have huv : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have hmax : max 0 u ≤ max 0 v + |u - v| :=
      max_le (by linarith [le_max_left 0 v]) (huv.trans (by linarith [le_max_right 0 v]))
    linarith
  rw [abs_le]
  exact ⟨by have := h1 b a; rw [abs_sub_comm] at this; linarith, h1 a b⟩

private lemma abs_min_one_max_zero_sub_le (a b : ℝ) :
    |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have h1 : ∀ u v : ℝ, min 1 (max 0 u) - min 1 (max 0 v) ≤ |u - v| := fun u v ↦ by
    have h0 : 0 ≤ |u - v| := abs_nonneg _
    have hmax : max 0 u ≤ max 0 v + |u - v| := by
      have := abs_max_zero_sub_le u v
      linarith [le_abs_self (max 0 u - max 0 v)]
    have hmin : min 1 (max 0 u) ≤ min 1 (max 0 v) + |u - v| := by
      rcases le_total 1 (max 0 v) with hv | hv
      · rw [min_eq_left hv]; linarith [min_le_left 1 (max 0 u)]
      · rw [min_eq_right hv]; exact (min_le_right 1 (max 0 u)).trans hmax
    linarith
  rw [abs_le]
  exact ⟨by have := h1 b a; rw [abs_sub_comm] at this; linarith, h1 a b⟩

/-! ### Concrete 5-Piece Counterexample FIF System -/

/-- Vertical scaling functions of the 5-piece counterexample FIF:
$S_0(x) = S_1(x) = \frac{4}{5} \min(1, \max(0, 9 - 20 x))$, $S_2(x) = 0$, and
$S_3(x) = S_4(x) = \frac{3}{4} \min(1, \max(0, 20 x - 11))$. -/
noncomputable def conjS (i : Fin 5) (x : ℝ) : ℝ :=
  if i.1 < 2 then (4 / 5 : ℝ) * min 1 (max 0 (9 - 20 * x))
  else if i.1 = 2 then 0
  else (3 / 4 : ℝ) * min 1 (max 0 (20 * x - 11))

lemma conjS_def (i : Fin 5) :
    conjS i = fun x ↦
      if i.1 < 2 then (4 / 5 : ℝ) * min 1 (max 0 (9 - 20 * x))
      else if i.1 = 2 then 0
      else (3 / 4 : ℝ) * min 1 (max 0 (20 * x - 11)) := by rfl

@[simp]
lemma conjS_apply (i : Fin 5) (x : ℝ) :
    conjS i x =
      if i.1 < 2 then (4 / 5 : ℝ) * min 1 (max 0 (9 - 20 * x))
      else if i.1 = 2 then 0
      else (3 / 4 : ℝ) * min 1 (max 0 (20 * x - 11)) := by rfl

/-- Forcing functions of the 5-piece counterexample FIF: $q_3(x) = \max(0, 1 - |50 x / 3 - 11|)$
and $q_i(x) = 0$ for $i \neq 3$. -/
noncomputable def conjQ (i : Fin 5) (x : ℝ) : ℝ :=
  if i.1 = 3 then max 0 (1 - |50 * x / 3 - 11|) else 0

lemma conjQ_def (i : Fin 5) :
    conjQ i = fun x ↦ if i.1 = 3 then max 0 (1 - |50 * x / 3 - 11|) else 0 := by rfl

@[simp]
lemma conjQ_apply (i : Fin 5) (x : ℝ) :
    conjQ i x = if i.1 = 3 then max 0 (1 - |50 * x / 3 - 11|) else 0 := by rfl

private lemma lipschitzWith_conjS (i : Fin 5) : LipschitzWith 16 (conjS i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, conjS_apply, conjS_apply]
  split_ifs with h1 h2
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have hclamp := abs_min_one_max_zero_sub_le (9 - 20 * x) (9 - 20 * y)
    have hlin : |(9 - 20 * x) - (9 - 20 * y)| = 20 * |x - y| := by
      rw [show (9 - 20 * x) - (9 - 20 * y) = (-20) * (x - y) by ring, abs_mul]
      norm_num
    rw [hlin] at hclamp
    push_cast
    linarith
  · simp only [sub_self, abs_zero]
    positivity
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have hclamp := abs_min_one_max_zero_sub_le (20 * x - 11) (20 * y - 11)
    have hlin : |(20 * x - 11) - (20 * y - 11)| = 20 * |x - y| := by
      rw [show (20 * x - 11) - (20 * y - 11) = 20 * (x - y) by ring, abs_mul]
      norm_num
    rw [hlin] at hclamp
    push_cast
    linarith [abs_nonneg (x - y)]

private lemma lipschitzWith_conjQ (i : Fin 5) : LipschitzWith 17 (conjQ i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, conjQ_apply, conjQ_apply]
  split_ifs with h
  · have h1 := abs_max_zero_sub_le (1 - |50 * x / 3 - 11|) (1 - |50 * y / 3 - 11|)
    have h2 : |(1 - |50 * x / 3 - 11|) - (1 - |50 * y / 3 - 11|)| ≤
        |(50 * y / 3 - 11) - (50 * x / 3 - 11)| := by
      rw [show (1 - |50 * x / 3 - 11|) - (1 - |50 * y / 3 - 11|) =
        |50 * y / 3 - 11| - |50 * x / 3 - 11| by ring]
      exact abs_abs_sub_abs_le_abs_sub _ _
    have h3 : |(50 * y / 3 - 11) - (50 * x / 3 - 11)| = (50 / 3 : ℝ) * |x - y| := by
      rw [show (50 * y / 3 - 11) - (50 * x / 3 - 11) = -(50 / 3) * (x - y) by ring, abs_mul]
      norm_num
    push_cast
    linarith [abs_nonneg (x - y)]
  · simp only [sub_self, abs_zero]
    positivity

private lemma conjS_nonneg (i : Fin 5) (x : ℝ) : 0 ≤ conjS i x := by
  rw [conjS_apply]
  split_ifs
  · exact mul_nonneg (by norm_num) (le_min zero_le_one (le_max_left _ _))
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (le_min zero_le_one (le_max_left _ _))

private lemma conjS_le_four_fifths (i : Fin 5) (x : ℝ) : conjS i x ≤ 4 / 5 := by
  rw [conjS_apply]
  split_ifs
  · nlinarith [min_le_left (1 : ℝ) (max 0 (9 - 20 * x))]
  · norm_num
  · nlinarith [min_le_left (1 : ℝ) (max 0 (20 * x - 11))]

private lemma conjS_le_three_fourths {i : Fin 5} (hi : 2 < i.1) (x : ℝ) :
    conjS i x ≤ 3 / 4 := by
  have h1 : ¬ i.1 < 2 := by omega
  have h2 : i.1 ≠ 2 := by omega
  simp only [conjS_apply, h1, h2, ↓reduceIte]
  nlinarith [min_le_left (1 : ℝ) (max 0 (20 * x - 11))]

private lemma conjS_eq_four_fifths {i : Fin 5} (hi : i.1 < 2) {x : ℝ} (hx : x ≤ 2 / 5) :
    conjS i x = 4 / 5 := by
  simp only [conjS_apply, hi, ↓reduceIte]
  have h1 : (1 : ℝ) ≤ max 0 (9 - 20 * x) := le_trans (by linarith) (le_max_right 0 (9 - 20 * x))
  rw [min_eq_left h1, mul_one]

private lemma conjS_eq_zero_of_lt_two {i : Fin 5} (hi : i.1 < 2) {x : ℝ} (hx : 9 / 20 ≤ x) :
    conjS i x = 0 := by
  simp only [conjS_apply, hi, ↓reduceIte]
  have h0 : max (0 : ℝ) (9 - 20 * x) = 0 := max_eq_left (by linarith)
  rw [h0, min_eq_right zero_le_one, mul_zero]

private lemma conjS_two (x : ℝ) : conjS 2 x = 0 := by
  simp [conjS_apply]

private lemma conjS_eq_zero_of_two_lt {i : Fin 5} (hi : 2 < i.1) {x : ℝ} (hx : x ≤ 11 / 20) :
    conjS i x = 0 := by
  have h1 : ¬ i.1 < 2 := by omega
  have h2 : i.1 ≠ 2 := by omega
  simp only [conjS_apply, h1, h2, ↓reduceIte]
  have h0 : max (0 : ℝ) (20 * x - 11) = 0 := max_eq_left (by linarith)
  rw [h0, min_eq_right zero_le_one, mul_zero]

private lemma conjS_eq_three_fourths {i : Fin 5} (hi : 2 < i.1) {x : ℝ} (hx : 3 / 5 ≤ x) :
    conjS i x = 3 / 4 := by
  have h1 : ¬ i.1 < 2 := by omega
  have h2 : i.1 ≠ 2 := by omega
  simp only [conjS_apply, h1, h2, ↓reduceIte]
  have hge : (1 : ℝ) ≤ max 0 (20 * x - 11) := le_trans (by linarith) (le_max_right 0 (20 * x - 11))
  rw [min_eq_left hge, mul_one]

private lemma conjQ_eq_zero_of_ne_three {i : Fin 5} (hi : i.1 ≠ 3) (x : ℝ) : conjQ i x = 0 := by
  simp only [conjQ_apply, hi, ↓reduceIte]

private lemma conjQ_three_eq_zero_of_le {x : ℝ} (hx : x ≤ 3 / 5) : conjQ 3 x = 0 := by
  have hval : ((3 : Fin 5) : ℕ) = 3 := rfl
  simp only [conjQ_apply, hval, ↓reduceIte]
  have hle : 50 * x / 3 - 11 ≤ -1 := by linarith
  have habs : 1 ≤ |50 * x / 3 - 11| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact max_eq_left (by linarith)

private lemma conjQ_three_eq_zero_of_ge {x : ℝ} (hx : 18 / 25 ≤ x) : conjQ 3 x = 0 := by
  have hval : ((3 : Fin 5) : ℕ) = 3 := rfl
  simp only [conjQ_apply, hval, ↓reduceIte]
  have hge : 1 ≤ 50 * x / 3 - 11 := by linarith
  have habs : 1 ≤ |50 * x / 3 - 11| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact max_eq_left (by linarith)

private lemma conjQ_three_peak : conjQ 3 (33 / 50) = 1 := by
  have hval : ((3 : Fin 5) : ℕ) = 3 := rfl
  simp only [conjQ_apply, hval, ↓reduceIte]
  norm_num

/-- The 5-piece generalized affine FIF system on $[0, 1]$ with $y \equiv 0$, vertical scaling
functions `conjS`, and forcing functions `conjQ`, disproving the Section 6.2 conjecture of
`arXiv:2308.07786v2`. -/
noncomputable def conjCounterexampleFIF : GenAffineFIF where
  N := 5
  hN := by omega
  x₀ := 0
  xN := 1
  hx := zero_lt_one
  y := fun _ ↦ 0
  S := conjS
  q := conjQ
  hS_cont := fun i ↦ (lipschitzWith_conjS i).continuous.continuousOn
  hS_bv := fun i ↦ boundedVariationOn_of_lipschitzWith (lipschitzWith_conjS i) 0 1
  hS_lt_one := fun i x _ ↦ by
    rw [abs_of_nonneg (conjS_nonneg i x)]
    linarith [conjS_le_four_fifths i x]
  hq_cont := fun i ↦ (lipschitzWith_conjQ i).continuous.continuousOn
  hq_bv := fun i ↦ boundedVariationOn_of_lipschitzWith (lipschitzWith_conjQ i) 0 1
  h_left := fun i ↦ by
    simp only [mul_zero, zero_add]
    by_cases hi : i.1 = 3
    · have hi3 : i = 3 := Fin.ext hi
      rw [hi3]
      exact conjQ_three_eq_zero_of_le (by norm_num)
    · exact conjQ_eq_zero_of_ne_three hi 0
  h_right := fun i ↦ by
    simp only [mul_zero, zero_add]
    by_cases hi : i.1 = 3
    · have hi3 : i = 3 := Fin.ext hi
      rw [hi3]
      exact conjQ_three_eq_zero_of_ge (by norm_num)
    · exact conjQ_eq_zero_of_ne_three hi 1

@[simp]
lemma conjCounterexampleFIF_N : conjCounterexampleFIF.N = 5 := by rfl

@[simp]
lemma conjCounterexampleFIF_x₀ : conjCounterexampleFIF.x₀ = 0 := by rfl

@[simp]
lemma conjCounterexampleFIF_xN : conjCounterexampleFIF.xN = 1 := by rfl

lemma conjCounterexampleFIF_domainI : conjCounterexampleFIF.domainI = Icc 0 1 := by rfl

/-- Non-vacuity and parameter witness for `conjCounterexampleFIF`: it is a valid generalized
affine FIF system with $N = 5$, $x_0 = 0$, and $x_N = 1$. -/
theorem conjCounterexampleFIF_valid :
    conjCounterexampleFIF.N = 5 ∧
      conjCounterexampleFIF.x₀ = 0 ∧
      conjCounterexampleFIF.xN = 1 :=
  ⟨rfl, rfl, rfl⟩

/-! ### Exact Spectral Radius Limits $\rho_* = \rho^* = 8 / 5$ -/

private lemma conj_sUnder_one_eq_four_fifths {i : Fin conjCounterexampleFIF.N}
    {j : Fin (conjCounterexampleFIF.N ^ 1)} (hi : i.1 < 2) (hj : j.1 < 2) :
    conjCounterexampleFIF.sUnder 1 i j = 4 / 5 := by
  obtain ⟨x, hx, hEq⟩ := conjCounterexampleFIF.exists_eq_sUnder 1 i j
  rw [← hEq]
  have hx_le : x ≤ 2 / 5 := by
    rw [subIcc_def] at hx
    have h2 : x ≤ 0 + ((j.1 : ℝ) + 1) / (5 : ℝ) ^ 1 * (1 - 0) := hx.2
    have hj_le : (j.1 : ℝ) ≤ 1 := by exact_mod_cast (show j.1 ≤ 1 by omega)
    norm_num at h2
    linarith
  have hi' : (⟨i.1, i.2⟩ : Fin 5).1 < 2 := hi
  change |conjS ⟨i.1, i.2⟩ x| = 4 / 5
  rw [conjS_eq_four_fifths hi' hx_le]
  norm_num

private lemma eight_fifths_le_perronRoot_lowerMat_one_of_sUnder (G : GenAffineFIF)
    (hN : G.N = 5)
    (hs : ∀ (i : Fin G.N) (j : Fin (G.N ^ 1)), i.1 < 2 → j.1 < 2 → G.sUnder 1 i j = 4 / 5) :
    (8 / 5 : ℝ) ≤ Matrix.perronRoot (G.lowerMat 1 le_rfl) := by
  let v : Fin (G.N ^ 1) → ℝ := fun r ↦ if r.1 < 2 then 1 else 0
  have hv_nn : ∀ r, 0 ≤ v r := fun r ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hv_ne : v ≠ 0 := by
    intro h0
    have hpos : 0 < G.N ^ 1 := by rw [hN]; norm_num
    have hval := congrFun h0 ⟨0, hpos⟩
    simp [v] at hval
  have hle : (8 / 5 : ℝ) • v ≤ G.lowerMat 1 le_rfl *ᵥ v := by
    intro r
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    by_cases hr : r.1 < 2
    · have hvr : v r = 1 := by simp only [v, hr, ↓reduceIte]
      rw [hvr, mul_one]
      have hterm : ∀ j : Fin (G.N ^ 1),
          G.lowerMat 1 le_rfl r j * v j =
            if j.1 < 2 then (4 / 5 : ℝ) else 0 := fun j ↦ by
        dsimp only [v]
        split_ifs with hj
        · rw [mul_one, G.lowerMat_apply]
          have hcond : j.1 / G.N = r.1 % G.N ^ (1 - 1) := by
            have hjlt : j.1 < G.N := hj.trans_le G.hN
            rw [Nat.div_eq_of_lt hjlt, Nat.sub_self, pow_zero, Nat.mod_one]
          simp only [hcond, ↓reduceIte]
          have hr' : r.1 / G.N ^ (1 - 1) < 2 := by
            rw [Nat.sub_self, pow_zero, Nat.div_one]
            exact hr
          exact hs _ j hr' hj
        · rw [mul_zero]
      simp_rw [hterm]
      have hN1 : G.N ^ 1 = 5 := by rw [hN, pow_one]
      have heq : ∑ j : Fin (G.N ^ 1), (if j.1 < 2 then (4 / 5 : ℝ) else 0) =
          ∑ j : Fin 5, (if j.1 < 2 then (4 / 5 : ℝ) else 0) :=
        Fintype.sum_equiv (finCongr hN1) _ _ fun j ↦ by simp only [finCongr_apply, Fin.val_cast]
      rw [heq, Fin.sum_univ_five]
      norm_num
    · have hvr : v r = 0 := by simp only [v, hr, ↓reduceIte]
      rw [hvr, mul_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (G.lowerMat_nonneg 1 le_rfl r j) (hv_nn j)
  exact le_perronRoot_of_nonneg_smul_le_mulVec (G.lowerMat_nonneg 1 le_rfl) hv_nn hv_ne hle

private lemma eight_fifths_le_perronRoot_lowerMat_one :
    (8 / 5 : ℝ) ≤ Matrix.perronRoot (conjCounterexampleFIF.lowerMat 1 le_rfl) :=
  eight_fifths_le_perronRoot_lowerMat_one_of_sUnder conjCounterexampleFIF conjCounterexampleFIF_N
    fun _ _ hi hj ↦ conj_sUnder_one_eq_four_fifths hi hj

private lemma conj_sumFunc_le_eight_fifths {x : ℝ} (_hx : x ∈ conjCounterexampleFIF.domainI) :
    conjCounterexampleFIF.sumFunc x ≤ 8 / 5 := by
  rw [GenAffineFIF.sumFunc_apply]
  change ∑ i : Fin 5, |conjS i x| ≤ 8 / 5
  rw [Fin.sum_univ_five]
  have hnn : ∀ i : Fin 5, |conjS i x| = conjS i x := fun i ↦ abs_of_nonneg (conjS_nonneg i x)
  simp_rw [hnn]
  rw [conjS_two]
  rcases le_or_gt x (11 / 20) with hxle | hxgt
  · have h3 : conjS 3 x = 0 := conjS_eq_zero_of_two_lt (by decide) hxle
    have h4 : conjS 4 x = 0 := conjS_eq_zero_of_two_lt (by decide) hxle
    linarith [conjS_le_four_fifths 0 x, conjS_le_four_fifths 1 x]
  · have hxge : 9 / 20 ≤ x := by linarith
    have h0 : conjS 0 x = 0 := conjS_eq_zero_of_lt_two (by decide) hxge
    have h1 : conjS 1 x = 0 := conjS_eq_zero_of_lt_two (by decide) hxge
    linarith [conjS_le_three_fourths (i := 3) (by decide) x,
      conjS_le_three_fourths (i := 4) (by decide) x]

/-- Both spectral radius limits of `conjCounterexampleFIF` equal $8 / 5$:
$\rho_* = \rho^* = 8 / 5$. -/
theorem conjCounterexampleFIF_rhoInf_eq_rhoSup :
    conjCounterexampleFIF.rhoInf = 8 / 5 ∧ conjCounterexampleFIF.rhoSup = 8 / 5 := by
  have hlo : (8 / 5 : ℝ) ≤ conjCounterexampleFIF.rhoInf :=
    eight_fifths_le_perronRoot_lowerMat_one.trans
      (conjCounterexampleFIF.perronRoot_lowerMat_le_rhoInf 1 le_rfl)
  have hmid : conjCounterexampleFIF.rhoInf ≤ conjCounterexampleFIF.rhoSup :=
    conjCounterexampleFIF.rhoInf_le_rhoSup
  have hgam : conjCounterexampleFIF.gammaSup ≤ 8 / 5 := by
    obtain ⟨x, hx, hEq⟩ := conjCounterexampleFIF.exists_eq_gammaSup
    rw [← hEq]
    exact conj_sumFunc_le_eight_fifths hx
  have hhi : conjCounterexampleFIF.rhoSup ≤ 8 / 5 :=
    conjCounterexampleFIF.rhoSup_le_gammaSup.trans hgam
  exact ⟨by linarith, by linarith⟩

/-! ### Exact FIF Values and Oscillation Recurrence -/

private def conjIdx (i : Fin 5) : Fin conjCounterexampleFIF.N :=
  ⟨i.1, by rw [conjCounterexampleFIF_N]; exact i.2⟩

private lemma conj_LMap_eq (i : Fin 5) (x : ℝ) :
    conjCounterexampleFIF.LMap (conjIdx i) x = (x + (i.1 : ℝ)) / 5 := by
  rw [GenAffineFIF.LMap_apply, GenAffineFIF.knot_def]
  change (x - 0) / (5 : ℝ) + (0 + (i.1 : ℝ) * (1 - 0) / (5 : ℝ)) = (x + (i.1 : ℝ)) / 5
  ring

private lemma conj_S_eq (i : Fin 5) (x : ℝ) :
    conjCounterexampleFIF.S (conjIdx i) x = conjS i x := rfl

private lemma conj_q_eq (i : Fin 5) (x : ℝ) :
    conjCounterexampleFIF.q (conjIdx i) x = conjQ i x := rfl

private lemma conj_fif_eq_zero_on_Icc_three_fifths {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (3 / 5)) :
    conjCounterexampleFIF.fif x = 0 := by
  let G := conjCounterexampleFIF
  have hcomp : IsCompact (Icc (0 : ℝ) (3 / 5)) := isCompact_Icc
  have hne : (Icc (0 : ℝ) (3 / 5)).Nonempty := ⟨0, le_rfl, by norm_num⟩
  have hcont : ContinuousOn (fun t ↦ |G.fif t|) (Icc (0 : ℝ) (3 / 5)) :=
    G.continuous_fif.abs.continuousOn
  obtain ⟨xMax, hxMax, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  set M : ℝ := |G.fif xMax|
  have hM_le : M ≤ (4 / 5 : ℝ) * M := by
    have hM0 : 0 ≤ M := abs_nonneg _
    by_cases h1 : xMax ≤ 1 / 5
    · set t : ℝ := 5 * xMax
      have htI : t ∈ G.domainI := by
        rw [conjCounterexampleFIF_domainI]
        exact ⟨by linarith [hxMax.1], by linarith⟩
      have hLt : G.LMap (conjIdx 0) t = xMax := by
        rw [conj_LMap_eq]; dsimp only [t]; norm_num
      have hfeq := G.fif_LMap (conjIdx 0) htI
      rw [hLt, conj_S_eq, conj_q_eq, conjQ_eq_zero_of_ne_three (i := 0) (by decide) t,
        add_zero] at hfeq
      by_cases ht3 : t ≤ 3 / 5
      · have hleM : |G.fif t| ≤ M := hmax ⟨by linarith [hxMax.1], ht3⟩
        have hS : |conjS 0 t| ≤ 4 / 5 := by
          rw [abs_of_nonneg (conjS_nonneg 0 t)]
          exact conjS_le_four_fifths 0 t
        calc M = |conjS 0 t * G.fif t| := by rw [← hfeq]
          _ = |conjS 0 t| * |G.fif t| := abs_mul _ _
          _ ≤ (4 / 5 : ℝ) * M := mul_le_mul hS hleM (abs_nonneg _) (by norm_num)
      · have hS0 : conjS 0 t = 0 := conjS_eq_zero_of_lt_two (i := 0) (by decide) (by linarith)
        rw [hS0, zero_mul] at hfeq
        have hMzero : M = 0 := by dsimp only [M]; rw [hfeq, abs_zero]
        linarith
    · by_cases h2 : xMax ≤ 2 / 5
      · set t : ℝ := 5 * xMax - 1
        have htI : t ∈ G.domainI := by
          rw [conjCounterexampleFIF_domainI]
          exact ⟨by linarith, by linarith⟩
        have hLt : G.LMap (conjIdx 1) t = xMax := by
          rw [conj_LMap_eq]; dsimp only [t]; norm_num
        have hfeq := G.fif_LMap (conjIdx 1) htI
        rw [hLt, conj_S_eq, conj_q_eq, conjQ_eq_zero_of_ne_three (i := 1) (by decide) t,
          add_zero] at hfeq
        by_cases ht3 : t ≤ 3 / 5
        · have hleM : |G.fif t| ≤ M := hmax ⟨by linarith, ht3⟩
          have hS : |conjS 1 t| ≤ 4 / 5 := by
            rw [abs_of_nonneg (conjS_nonneg 1 t)]
            exact conjS_le_four_fifths 1 t
          calc M = |conjS 1 t * G.fif t| := by rw [← hfeq]
            _ = |conjS 1 t| * |G.fif t| := abs_mul _ _
            _ ≤ (4 / 5 : ℝ) * M := mul_le_mul hS hleM (abs_nonneg _) (by norm_num)
        · have hS0 : conjS 1 t = 0 := conjS_eq_zero_of_lt_two (i := 1) (by decide) (by linarith)
          rw [hS0, zero_mul] at hfeq
          have hMzero : M = 0 := by dsimp only [M]; rw [hfeq, abs_zero]
          linarith
      · set t : ℝ := 5 * xMax - 2
        have htI : t ∈ G.domainI := by
          rw [conjCounterexampleFIF_domainI]
          exact ⟨by linarith, by linarith [hxMax.2]⟩
        have hLt : G.LMap (conjIdx 2) t = xMax := by
          rw [conj_LMap_eq]; dsimp only [t]; norm_num
        have hfeq := G.fif_LMap (conjIdx 2) htI
        rw [hLt, conj_S_eq, conj_q_eq, conjS_two,
          conjQ_eq_zero_of_ne_three (i := 2) (by decide) t, zero_mul, add_zero] at hfeq
        have hMzero : M = 0 := by dsimp only [M]; rw [hfeq, abs_zero]
        linarith
  have hM0 : M = 0 := by nlinarith [abs_nonneg (G.fif xMax)]
  have hle : |G.fif x| ≤ 0 := hM0 ▸ hmax hx
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

private lemma conj_fif_eq_zero_on_Icc_eighteen_25 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (18 / 25)) :
    conjCounterexampleFIF.fif x = 0 := by
  by_cases h : x ≤ 3 / 5
  · exact conj_fif_eq_zero_on_Icc_three_fifths ⟨hx.1, h⟩
  · set t : ℝ := 5 * x - 3
    have ht3 : t ∈ Icc (0 : ℝ) (3 / 5) := ⟨by linarith, by linarith [hx.2]⟩
    have htI : t ∈ conjCounterexampleFIF.domainI := by
      rw [conjCounterexampleFIF_domainI]
      exact ⟨ht3.1, by linarith [ht3.2]⟩
    have hLt : conjCounterexampleFIF.LMap (conjIdx 3) t = x := by
      rw [conj_LMap_eq]; dsimp only [t]; norm_num
    have hfeq := conjCounterexampleFIF.fif_LMap (conjIdx 3) htI
    rw [hLt, conj_q_eq, conj_fif_eq_zero_on_Icc_three_fifths ht3, mul_zero, zero_add,
      conjQ_three_eq_zero_of_le ht3.2] at hfeq
    exact hfeq

private lemma conj_fif_LMap_three {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    conjCounterexampleFIF.fif (conjCounterexampleFIF.LMap (conjIdx 3) t) =
      (3 / 4 : ℝ) * conjCounterexampleFIF.fif t + conjQ 3 t := by
  have hfeq := conjCounterexampleFIF.fif_LMap (conjIdx 3) ht
  rw [hfeq, conj_S_eq, conj_q_eq]
  by_cases h3 : t ≤ 3 / 5
  · rw [conj_fif_eq_zero_on_Icc_three_fifths ⟨ht.1, h3⟩, mul_zero, mul_zero]
  · rw [conjS_eq_three_fourths (i := 3) (by decide) (by linarith)]

private lemma conj_fif_LMap_four {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    conjCounterexampleFIF.fif (conjCounterexampleFIF.LMap (conjIdx 4) t) =
      (3 / 4 : ℝ) * conjCounterexampleFIF.fif t := by
  have hfeq := conjCounterexampleFIF.fif_LMap (conjIdx 4) ht
  rw [hfeq, conj_S_eq, conj_q_eq, conjQ_eq_zero_of_ne_three (i := 4) (by decide) t, add_zero]
  by_cases h3 : t ≤ 3 / 5
  · rw [conj_fif_eq_zero_on_Icc_three_fifths ⟨ht.1, h3⟩, mul_zero, mul_zero]
  · rw [conjS_eq_three_fourths (i := 4) (by decide) (by linarith)]

private lemma osc_congr_on {g₁ g₂ : ℝ → ℝ} {U : Set ℝ} (h : EqOn g₁ g₂ U) :
    osc g₁ U = osc g₂ U := by
  rw [osc_def, osc_def, h.image_eq]

private lemma osc_const_zero (U : Set ℝ) : osc (fun _ ↦ (0 : ℝ)) U = 0 :=
  le_antisymm (osc_le_of_forall_abs_sub_le le_rfl fun _ _ _ _ ↦ by simp) (osc_nonneg _ _)

private lemma osc_const_mul_of_continuousOn {c : ℝ} (hc : 0 ≤ c) {g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsCompact U) (hg : ContinuousOn g U) :
    osc (fun x ↦ c * g x) U = c * osc g U := by
  have hbdd : Bornology.IsBounded (g '' U) := (hU.image_of_continuousOn hg).isBounded
  have hbdd' : Bornology.IsBounded ((fun x ↦ c * g x) '' U) :=
    (hU.image_of_continuousOn (continuousOn_const.mul hg)).isBounded
  refine le_antisymm ?_ ?_
  · refine osc_le_of_forall_abs_sub_le (mul_nonneg hc (osc_nonneg g U)) fun x hx y hy ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_osc hbdd hx hy) hc
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zero_mul]; exact osc_nonneg _ _
    · rw [← le_div_iff₀' hcpos]
      refine osc_le_of_forall_abs_sub_le (div_nonneg (osc_nonneg _ _) hcpos.le) fun x hx y hy ↦ ?_
      rw [le_div_iff₀' hcpos]
      calc c * |g x - g y| = |c * g x - c * g y| := by
            rw [← mul_sub, abs_mul, abs_of_pos hcpos]
        _ ≤ osc (fun z ↦ c * g z) U := abs_sub_le_osc hbdd' hx hy

private lemma oscSum_conj_succ_eq_sum_LMap (p : ℕ) :
    oscSum 5 conjCounterexampleFIF.fif 0 1 (p + 1) =
      ∑ i : Fin 5,
        oscSum 5 (conjCounterexampleFIF.fif ∘ conjCounterexampleFIF.LMap (conjIdx i)) 0 1 p := by
  rw [oscSum_def]
  simp only [oscSum_def]
  have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := pow_succ' 5 p
  let e : Fin 5 × Fin (5 ^ p) ≃ Fin (5 ^ (p + 1)) :=
    finProdFinEquiv.trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have he : e (i, m) = ⟨i.1 * 5 ^ p + m.1, by
      calc i.1 * 5 ^ p + m.1 < i.1 * 5 ^ p + 5 ^ p := Nat.add_lt_add_left m.isLt _
        _ = (i.1 + 1) * 5 ^ p := by ring
        _ ≤ 5 * 5 ^ p := Nat.mul_le_mul_right (5 ^ p) i.isLt
        _ = 5 ^ (p + 1) := by rw [pow_succ']⟩ := by
    ext
    simp [e, finProdFinEquiv]
    ring
  rw [he, ← osc_image_eq]
  congr 1
  exact (conjCounterexampleFIF.image_LMap_subIcc (conjIdx i) p m).symm

private lemma eVariationOn_le_of_monotoneOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : MonotoneOn g (Icc a b)) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (g b - g a) := by
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i + 1)) - g (u i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle : g (u i) ≤ g (u (i + 1)) :=
          hg (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          sub_nonneg.mpr (hg (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))]
    _ ≤ ENNReal.ofReal (g b - g a) := by
        rw [Finset.sum_range_sub (fun i ↦ g (u i)) n]
        have h0 : g a ≤ g (u 0) := hg ⟨le_rfl, hab⟩ (hu_mem 0) (hu_mem 0).1
        have hn : g (u n) ≤ g b := hg (hu_mem n) ⟨hab, le_rfl⟩ (hu_mem n).2
        exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma eVariationOn_le_of_antitoneOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AntitoneOn g (Icc a b)) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (g a - g b) := by
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u i) - g (u (i + 1))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle : g (u (i + 1)) ≤ g (u i) :=
          hg (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
        rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u i) - g (u (i + 1)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          sub_nonneg.mpr (hg (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))]
    _ ≤ ENNReal.ofReal (g a - g b) := by
        have htel : ∑ i ∈ Finset.range n, (g (u i) - g (u (i + 1))) = g (u 0) - g (u n) := by
          have := Finset.sum_range_sub' (fun i ↦ g (u i)) n
          linarith
        rw [htel]
        have h0 : g (u 0) ≤ g a := hg ⟨le_rfl, hab⟩ (hu_mem 0) (hu_mem 0).1
        have hn : g b ≤ g (u n) := hg (hu_mem n) ⟨hab, le_rfl⟩ (hu_mem n).2
        exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma oscSum_conjQ_three_le (p : ℕ) : oscSum 5 (conjQ 3) 0 1 p ≤ 2 := by
  have hmono : MonotoneOn (conjQ 3) (Icc (0 : ℝ) (33 / 50)) := by
    intro x hx y hy hxy
    have hval : ((3 : Fin 5) : ℕ) = 3 := rfl
    simp only [conjQ_apply, hval, ↓reduceIte]
    have hx' : |50 * x / 3 - 11| = 11 - 50 * x / 3 := by
      rw [abs_of_nonpos (by linarith [hx.2])]; ring
    have hy' : |50 * y / 3 - 11| = 11 - 50 * y / 3 := by
      rw [abs_of_nonpos (by linarith [hy.2])]; ring
    rw [hx', hy']
    exact max_le_max le_rfl (by linarith)
  have hanti : AntitoneOn (conjQ 3) (Icc (33 / 50 : ℝ) 1) := by
    intro x hx y hy hxy
    have hval : ((3 : Fin 5) : ℕ) = 3 := rfl
    simp only [conjQ_apply, hval, ↓reduceIte]
    have hx' : |50 * x / 3 - 11| = 50 * x / 3 - 11 := abs_of_nonneg (by linarith [hx.1])
    have hy' : |50 * y / 3 - 11| = 50 * y / 3 - 11 := abs_of_nonneg (by linarith [hy.1])
    rw [hx', hy']
    exact max_le_max le_rfl (by linarith)
  have hvar1 : eVariationOn (conjQ 3) (Icc (0 : ℝ) (33 / 50)) ≤ ENNReal.ofReal 1 := by
    have h := eVariationOn_le_of_monotoneOn (by norm_num : (0 : ℝ) ≤ 33 / 50) hmono
    rw [conjQ_three_peak, conjQ_three_eq_zero_of_le (by norm_num), sub_zero] at h
    exact h
  have hvar2 : eVariationOn (conjQ 3) (Icc (33 / 50 : ℝ) 1) ≤ ENNReal.ofReal 1 := by
    have h := eVariationOn_le_of_antitoneOn (by norm_num : (33 / 50 : ℝ) ≤ 1) hanti
    rw [conjQ_three_peak, conjQ_three_eq_zero_of_ge (by norm_num), sub_zero] at h
    exact h
  let E : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 33 / 50 else 1
  have hE_mono : Monotone E := by
    intro i j hij
    dsimp only [E]
    split_ifs <;> first | omega | norm_num
  have hsum := eVariationOn.sum' (conjQ 3) hE_mono (n := 2)
  have hE0 : E 0 = 0 := rfl
  have hE1 : E 1 = 33 / 50 := rfl
  have hE2 : E 2 = 1 := rfl
  rw [hE0, hE2, Finset.sum_range_succ, Finset.sum_range_one, hE0, hE1, hE2] at hsum
  have hvar : eVariationOn (conjQ 3) (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal 2 := by
    rw [← hsum]
    calc eVariationOn (conjQ 3) (Icc (0 : ℝ) (33 / 50)) +
          eVariationOn (conjQ 3) (Icc (33 / 50 : ℝ) 1)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := add_le_add hvar1 hvar2
      _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
  have hosc := oscSum_le_eVariationOn (by omega : 0 < 5) zero_le_one
    (lipschitzWith_conjQ 3).continuous.continuousOn p
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp (hosc.trans hvar)

private lemma oscSum_conj_succ_eq {p : ℕ} (hp : 2 ≤ p) :
    oscSum 5 conjCounterexampleFIF.fif 0 1 (p + 1) =
      (3 / 2 : ℝ) * oscSum 5 conjCounterexampleFIF.fif 0 1 p + oscSum 5 (conjQ 3) 0 1 p := by
  let G := conjCounterexampleFIF
  rw [oscSum_conj_succ_eq_sum_LMap p, Fin.sum_univ_five]
  have hzero_branch : ∀ i : Fin 5, i.1 ≤ 2 →
      oscSum 5 (G.fif ∘ G.LMap (conjIdx i)) 0 1 p = 0 := fun i hi ↦ by
    rw [oscSum_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hEq : EqOn (G.fif ∘ G.LMap (conjIdx i)) (fun _ ↦ 0) (subIcc 5 0 1 p m) := fun t ht ↦ by
      have htI : t ∈ Icc (0 : ℝ) 1 := subIcc_subset_Icc (by omega) zero_le_one p m ht
      have hL : G.LMap (conjIdx i) t ∈ Icc (0 : ℝ) (3 / 5) := by
        rw [conj_LMap_eq]
        have hiR : (i.1 : ℝ) ≤ 2 := by exact_mod_cast hi
        exact ⟨by linarith [htI.1, Nat.cast_nonneg (α := ℝ) i.1], by linarith [htI.2]⟩
      exact conj_fif_eq_zero_on_Icc_three_fifths hL
    rw [osc_congr_on hEq, osc_const_zero]
  have h0 := hzero_branch 0 (by decide)
  have h1 := hzero_branch 1 (by decide)
  have h2 := hzero_branch 2 (by decide)
  have h4 : oscSum 5 (G.fif ∘ G.LMap (conjIdx 4)) 0 1 p =
      (3 / 4 : ℝ) * oscSum 5 G.fif 0 1 p := by
    rw [oscSum_def, oscSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hEq : EqOn (G.fif ∘ G.LMap (conjIdx 4))
        (fun t ↦ (3 / 4 : ℝ) * G.fif t) (subIcc 5 0 1 p m) := fun t ht ↦
      conj_fif_LMap_four (subIcc_subset_Icc (by omega) zero_le_one p m ht)
    rw [osc_congr_on hEq,
      osc_const_mul_of_continuousOn (by norm_num) (isCompact_subIcc 5 0 1 p m)
        G.continuous_fif.continuousOn]
  have h3 : oscSum 5 (G.fif ∘ G.LMap (conjIdx 3)) 0 1 p =
      (3 / 4 : ℝ) * oscSum 5 G.fif 0 1 p + oscSum 5 (conjQ 3) 0 1 p := by
    rw [oscSum_def, oscSum_def, oscSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpow : (5 : ℝ) ^ p = 25 * (5 : ℝ) ^ (p - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_add]
      ring
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ (p - 2) := by positivity
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.1 < 18 * 5 ^ (p - 2)
    · have hsub : ∀ t ∈ subIcc 5 0 1 p m, t ≤ 18 / 25 := fun t ht ↦ by
        rw [subIcc_def] at ht
        have hle : ((m.1 : ℝ) + 1) ≤ 18 * (5 : ℝ) ^ (p - 2) := by
          exact_mod_cast (show m.1 + 1 ≤ 18 * 5 ^ (p - 2) by omega)
        have hdiv : ((m.1 : ℝ) + 1) / (5 : ℝ) ^ p ≤ 18 / 25 := by
          rw [hpow, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith [ht.2]
      have hEq1 : EqOn (G.fif ∘ G.LMap (conjIdx 3)) (conjQ 3)
          (subIcc 5 0 1 p m) := fun t ht ↦ by
        have htI := subIcc_subset_Icc (by omega) zero_le_one p m ht
        change G.fif (G.LMap (conjIdx 3) t) = conjQ 3 t
        rw [conj_fif_LMap_three htI,
          conj_fif_eq_zero_on_Icc_eighteen_25 ⟨htI.1, hsub t ht⟩, mul_zero, zero_add]
      have hEq2 : EqOn G.fif (fun _ ↦ 0) (subIcc 5 0 1 p m) := fun t ht ↦
        conj_fif_eq_zero_on_Icc_eighteen_25
          ⟨(subIcc_subset_Icc (by omega) zero_le_one p m ht).1, hsub t ht⟩
      rw [osc_congr_on hEq1, osc_congr_on hEq2, osc_const_zero, mul_zero, zero_add]
    · have hsub : ∀ t ∈ subIcc 5 0 1 p m, 18 / 25 ≤ t := fun t ht ↦ by
        rw [subIcc_def] at ht
        have hge : 18 * (5 : ℝ) ^ (p - 2) ≤ (m.1 : ℝ) := by
          exact_mod_cast (show 18 * 5 ^ (p - 2) ≤ m.1 by omega)
        have hdiv : 18 / 25 ≤ (m.1 : ℝ) / (5 : ℝ) ^ p := by
          rw [hpow, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith [ht.1]
      have hEq1 : EqOn (G.fif ∘ G.LMap (conjIdx 3))
          (fun t ↦ (3 / 4 : ℝ) * G.fif t) (subIcc 5 0 1 p m) := fun t ht ↦ by
        have htI := subIcc_subset_Icc (by omega) zero_le_one p m ht
        change G.fif (G.LMap (conjIdx 3) t) = (3 / 4 : ℝ) * G.fif t
        rw [conj_fif_LMap_three htI, conjQ_three_eq_zero_of_ge (hsub t ht), add_zero]
      have hEq2 : EqOn (conjQ 3) (fun _ ↦ 0) (subIcc 5 0 1 p m) := fun t ht ↦
        conjQ_three_eq_zero_of_ge (hsub t ht)
      rw [osc_congr_on hEq1, osc_congr_on hEq2, osc_const_zero, add_zero,
        osc_const_mul_of_continuousOn (by norm_num) (isCompact_subIcc 5 0 1 p m)
          G.continuous_fif.continuousOn]
  rw [h0, h1, h2, h3, h4]
  ring

private lemma one_le_oscSum_conj_two :
    (1 : ℝ) ≤ oscSum 5 conjCounterexampleFIF.fif 0 1 2 := by
  let G := conjCounterexampleFIF
  let j : Fin (5 ^ 2) := ⟨18, by decide⟩
  have h18 : (18 / 25 : ℝ) ∈ subIcc 5 0 1 2 j := by
    rw [subIcc_def]
    dsimp only [j]
    norm_num
  have h183 : (183 / 250 : ℝ) ∈ subIcc 5 0 1 2 j := by
    rw [subIcc_def]
    dsimp only [j]
    norm_num
  have hf18 : G.fif (18 / 25) = 0 :=
    conj_fif_eq_zero_on_Icc_eighteen_25 ⟨by norm_num, le_rfl⟩
  have hf183 : G.fif (183 / 250) = 1 := by
    have hL : G.LMap (conjIdx 3) (33 / 50) = 183 / 250 := by
      rw [conj_LMap_eq]; norm_num
    rw [← hL, conj_fif_LMap_three ⟨by norm_num, by norm_num⟩,
      conj_fif_eq_zero_on_Icc_eighteen_25 ⟨by norm_num, by norm_num⟩,
      conjQ_three_peak]
    ring
  have hbdd : Bornology.IsBounded (G.fif '' subIcc 5 0 1 2 j) :=
    ((isCompact_subIcc 5 0 1 2 j).image_of_continuousOn G.continuous_fif.continuousOn).isBounded
  have hosc : (1 : ℝ) ≤ osc G.fif (subIcc 5 0 1 2 j) := by
    have h := abs_sub_le_osc hbdd h183 h18
    rw [hf183, hf18, sub_zero, abs_one] at h
    exact h
  rw [oscSum_def]
  exact hosc.trans (Finset.single_le_sum (fun m _ ↦ osc_nonneg G.fif _) (Finset.mem_univ j))

private lemma pow_le_oscSum_conj (n : ℕ) :
    (3 / 2 : ℝ) ^ n ≤ oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n) := by
  induction n with
  | zero =>
    simpa only [pow_zero, add_zero] using one_le_oscSum_conj_two
  | succ n ih =>
    have hrec := oscSum_conj_succ_eq (p := 2 + n) (by omega)
    have hq : 0 ≤ oscSum 5 (conjQ 3) 0 1 (2 + n) := oscSum_nonneg _ _ _ _ _
    have hstep : (3 / 2 : ℝ) * oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n) ≤
        oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + (n + 1)) := by
      rw [show 2 + (n + 1) = (2 + n) + 1 by omega, hrec]
      linarith
    calc (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := by rw [pow_succ']
      _ ≤ (3 / 2 : ℝ) * oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + (n + 1)) := hstep

private lemma oscSum_conj_add_four_le (n : ℕ) :
    oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n) + 4 ≤
      (oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := oscSum_conj_succ_eq (p := 2 + n) (by omega)
    have hq := oscSum_conjQ_three_le (2 + n)
    have hstep : oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + (n + 1)) + 4 ≤
        (3 / 2 : ℝ) * (oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n) + 4) := by
      rw [show 2 + (n + 1) = (2 + n) + 1 by omega, hrec]
      linarith
    calc oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + (n + 1)) + 4
        ≤ (3 / 2 : ℝ) * (oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n) + 4) := hstep
      _ ≤ (3 / 2 : ℝ) * ((oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) * (3 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) * (3 / 2 : ℝ) ^ (n + 1) := by
          rw [pow_succ']; ring

private lemma oscSum_conj_le_pow {k : ℕ} (hk : 1 ≤ k) :
    oscSum 5 conjCounterexampleFIF.fif 0 1 k ≤
      (oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) * (3 / 2 : ℝ) ^ k := by
  have hC0 : 0 ≤ oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4 := by
    linarith [oscSum_nonneg 5 conjCounterexampleFIF.fif 0 1 2]
  by_cases hk2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1
    have hmono := oscSum_mono (by omega : 0 < 5) zero_le_one
      conjCounterexampleFIF.continuous_fif.continuousOn (show 1 ≤ 2 by omega)
    rw [pow_one]
    linarith
  · have hge : 2 ≤ k := by omega
    have hbound := oscSum_conj_add_four_le (k - 2)
    rw [Nat.add_sub_of_le hge] at hbound
    have hpow : (3 / 2 : ℝ) ^ (k - 2) ≤ (3 / 2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (Nat.sub_le k 2)
    calc oscSum 5 conjCounterexampleFIF.fif 0 1 k
        ≤ oscSum 5 conjCounterexampleFIF.fif 0 1 k + 4 := by linarith
      _ ≤ (oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) * (3 / 2 : ℝ) ^ (k - 2) := hbound
      _ ≤ (oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) * (3 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hpow hC0

/-- The counterexample FIF has infinite total variation on $[0, 1]$:
$\mathrm{Var}(f, [0, 1]) = \infty$. -/
theorem conjCounterexampleFIF_eVariationOn_eq_top :
    eVariationOn conjCounterexampleFIF.fif conjCounterexampleFIF.domainI = ⊤ := by
  rw [conjCounterexampleFIF_domainI]
  refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (B : ℝ)).exists
  calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hn
    _ ≤ ENNReal.ofReal (oscSum 5 conjCounterexampleFIF.fif 0 1 (2 + n)) :=
        ENNReal.ofReal_le_ofReal (pow_le_oscSum_conj n)
    _ ≤ eVariationOn conjCounterexampleFIF.fif (Icc 0 1) :=
        oscSum_le_eVariationOn (by omega : 0 < 5) zero_le_one
          conjCounterexampleFIF.continuous_fif.continuousOn (2 + n)

/-- Exact box dimension of the graph of `conjCounterexampleFIF.fif` on $[0, 1]$:
$\dim_B(\Gamma f) = 1 + \log(3 / 2) / \log 5$. -/
theorem conjCounterexampleFIF_hasBoxDim :
    HasBoxDim (graphSet conjCounterexampleFIF.fif 0 1)
      (ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 5)) := by
  have hlo : ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 5) ≤
      Metric.lowerBoxDim (graphSet conjCounterexampleFIF.fif 0 1) := by
    simpa only [one_mul, Nat.cast_ofNat] using
      lowerBoxDim_graphSet_ge_of_oscSum_ge_pow (N := 5) (by omega) zero_lt_one
        conjCounterexampleFIF.continuous_fif.continuousOn (τ := 3 / 2) (c := 1)
        (by norm_num) zero_lt_one 2 fun n ↦ by
          simpa only [one_mul] using pow_le_oscSum_conj n
  have hhi : Metric.upperBoxDim (graphSet conjCounterexampleFIF.fif 0 1) ≤
      ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 5) := by
    have hC0 : 0 ≤ oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4 := by
      linarith [oscSum_nonneg 5 conjCounterexampleFIF.fif 0 1 2]
    simpa only [Nat.cast_ofNat] using
      upperBoxDim_graphSet_le_of_oscSum_le_pow (N := 5) (by omega) zero_lt_one
        conjCounterexampleFIF.continuous_fif.continuousOn (r := 3 / 2)
        (C := oscSum 5 conjCounterexampleFIF.fif 0 1 2 + 4) (by norm_num) hC0
        fun k hk ↦ oscSum_conj_le_pow hk
  rw [hasBoxDim_iff]
  exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hhi) hlo,
    le_antisymm hhi (hlo.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-! ### Disproof of the Section 6.2 Conjecture -/

/-- Disproof of the Section 6.2 Conjecture (`arXiv:2308.07786v2`, line 1365): even when all
conditions (A1)–(A3) hold and $\rho_* = \rho^* > 1$ with $\mathrm{Var}(f, I) = \infty$, the
graph box dimension need not equal $1 + \log_N \rho_{\mathbf{S}}$. -/
theorem section_6_2_conjecture_false :
    ¬ (∀ G : GenAffineFIF,
      G.rhoInf = G.rhoSup ∧
      HasBoxDim (graphSet G.fif G.x₀ G.xN)
        (if eVariationOn G.fif G.domainI = ⊤ ∧ 1 < G.rhoSup then
          ENNReal.ofReal (1 + Real.log G.rhoSup / Real.log G.N)
        else 1)) := by
  intro hconj
  have hG := (hconj conjCounterexampleFIF).2
  have hrho : conjCounterexampleFIF.rhoSup = 8 / 5 := conjCounterexampleFIF_rhoInf_eq_rhoSup.2
  have hvar : eVariationOn conjCounterexampleFIF.fif conjCounterexampleFIF.domainI = ⊤ :=
    conjCounterexampleFIF_eVariationOn_eq_top
  have hcond : eVariationOn conjCounterexampleFIF.fif conjCounterexampleFIF.domainI = ⊤ ∧
      1 < conjCounterexampleFIF.rhoSup := ⟨hvar, by linarith⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hrho, conjCounterexampleFIF_N,
    conjCounterexampleFIF_x₀, conjCounterexampleFIF_xN, Nat.cast_ofNat] at hG
  have hdim := conjCounterexampleFIF_hasBoxDim
  rw [hasBoxDim_iff] at hG hdim
  have heq : ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 5) =
      ENNReal.ofReal (1 + Real.log (8 / 5) / Real.log 5) :=
    hdim.1.symm.trans hG.1
  have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hnn1 : 0 ≤ 1 + Real.log (3 / 2) / Real.log (5 : ℝ) :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg (by norm_num)) hlog5.le)
  have hnn2 : 0 ≤ 1 + Real.log (8 / 5) / Real.log (5 : ℝ) :=
    add_nonneg zero_le_one (div_nonneg (Real.log_nonneg (by norm_num)) hlog5.le)
  have hreal : 1 + Real.log (3 / 2) / Real.log (5 : ℝ) =
      1 + Real.log (8 / 5) / Real.log (5 : ℝ) :=
    (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq
  have hdiv : Real.log (3 / 2) / Real.log (5 : ℝ) = Real.log (8 / 5) / Real.log (5 : ℝ) := by
    linarith
  have hlog_eq : Real.log (3 / 2) = Real.log (8 / 5) :=
    (div_left_inj₀ hlog5.ne').mp hdiv
  have hlog_lt : Real.log (3 / 2 : ℝ) < Real.log (8 / 5 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2308_07786
