module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix Combinatorial, Analytic, and Probabilistic Lemmas

Formalization of Appendix A (`app:proofs`, `main.tex:462-514`) of Vitercik, Zampetakis, and
Zhang, *Sorting from Crowdsourced Comparisons using Expert Verifications* (`arXiv:2310.14113`).

## Main definitions

* `Papers.arxiv_2310_14113.deltaClosePairs`: ordered pairs `(i, j)` in `Fin n × Fin n` with
  `i < j` and `j - i ≤ δ`.

## Main results

* `Papers.arxiv_2310_14113.card_deltaClosePairs` and `card_deltaClosePairs_real`:
  Lemma A.1 (`discrete-num-delta-pairs`), proving that for `δ ≤ n` there are
  $\binom{\delta}{2} + (n - \delta)\delta = n\delta - (\delta^2 + \delta)/2$ pairs at distance
  at most $\delta$.
* `Papers.arxiv_2310_14113.log_binomial_expectation_sharp`,
  `log_binomial_expectation_repaired`, `log_binomial_expectation_seven_of_le`, and
  `log_binomial_expectation_seven_counterexample`: sharp form, repaired $1/8$-constant form,
  $p \le 4/5 \lor p = 1$ recovery, and concrete $p = 9/10$ counterexample to the literal $1/7$
  constant in Lemma A.2 (`log-binomial-expectation`).
* `Papers.arxiv_2310_14113.sum_log_le_mul_log_div` and `list_sum_log_le_mul_log_div`:
  Lemma A.3 (`uniform-upper-bound-verifications`), proving $\sum_{i=1}^n \log c_i \le
  n \log(M / n)$ for positive integers summing to $M$.
-/

public section

namespace Papers.arxiv_2310_14113

section DeltaClosePairs

/-- The set of unordered `δ`-close pairs on `Fin n`, represented canonically as ordered pairs
`(i, j)` with `i < j` and `j.val - i.val ≤ δ` (Section 3.2 and Appendix A, `main.tex:401,468`). -/
def deltaClosePairs (n δ : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2.val - p.1.val ≤ δ

/-- Membership characterization for `deltaClosePairs`. -/
theorem mem_deltaClosePairs {n δ : ℕ} {p : Fin n × Fin n} :
    p ∈ deltaClosePairs n δ ↔ p.1 < p.2 ∧ p.2.val - p.1.val ≤ δ := by
  simp [deltaClosePairs]

private lemma sum_range_id_eq_choose_two (δ : ℕ) :
    ∑ t ∈ Finset.range δ, t = δ.choose 2 := by
  induction δ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [hch, Nat.choose_one_right]
    omega

/-- **Lemma A.1** (`discrete-num-delta-pairs`, `main.tex:468-474`): for `δ ≤ n`, the number of
`δ`-close pairs among `n` elements equals $\binom{\delta}{2} + (n - \delta)\delta$. -/
theorem card_deltaClosePairs {n δ : ℕ} (hδ : δ ≤ n) :
    (deltaClosePairs n δ).card = δ.choose 2 + (n - δ) * δ := by
  have hfiber : (deltaClosePairs n δ).card =
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j.val - i.val ≤ δ).card := by
    rw [deltaClosePairs, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  have hrow : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j.val - i.val ≤ δ).card = min j.val δ := by
    intro j
    have hset : (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j.val - i.val ≤ δ) =
        Finset.Ico ⟨j.val - min j.val δ, by omega⟩ j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
        Fin.le_def, Fin.lt_def]
      omega
    rw [hset, Fin.card_Ico]
    dsimp only
    omega
  rw [hfiber]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ min t δ)]
  have hsplit : Finset.range n = Finset.range δ ∪ Finset.Ico δ n := by
    ext t
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range δ) (Finset.Ico δ n) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ t ∈ Finset.range δ, min t δ = δ.choose 2 := by
    rw [← sum_range_id_eq_choose_two δ]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_range] at ht
    omega
  have h2 : ∑ t ∈ Finset.Ico δ n, min t δ = (n - δ) * δ := by
    have hconst : ∑ t ∈ Finset.Ico δ n, min t δ = ∑ _t ∈ Finset.Ico δ n, δ := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [Finset.mem_Ico] at ht
      omega
    rw [hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [h1, h2]

/-- Natural-number identity equivalent to Lemma A.1:
`2 * (deltaClosePairs n δ).card + δ ^ 2 + δ = 2 * n * δ` for `δ ≤ n`. -/
theorem two_mul_card_deltaClosePairs {n δ : ℕ} (hδ : δ ≤ n) :
    2 * (deltaClosePairs n δ).card + δ ^ 2 + δ = 2 * n * δ := by
  rw [card_deltaClosePairs hδ]
  have hchoose : 2 * δ.choose 2 + δ = δ ^ 2 := by
    cases δ with
    | zero => simp
    | succ m =>
      have heven : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      have hmul : 2 * ((m + 1).choose 2) = (m + 1) * m := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' heven
      nlinarith
  have hmul_sub : (n - δ) * δ + δ ^ 2 = n * δ := by
    have h1 : (n - δ + δ) * δ = n * δ := by rw [Nat.sub_add_cancel hδ]
    nlinarith
  nlinarith

/-- Real-valued closed form of **Lemma A.1** (`discrete-num-delta-pairs`, `main.tex:470`):
for `δ ≤ n`, the number of `δ`-close pairs is $n\delta - (\delta^2 + \delta)/2$. -/
theorem card_deltaClosePairs_real {n δ : ℕ} (hδ : δ ≤ n) :
    ((deltaClosePairs n δ).card : ℝ) = (n : ℝ) * δ - ((δ : ℝ) ^ 2 + δ) / 2 := by
  have hnat : ((2 * (deltaClosePairs n δ).card + δ ^ 2 + δ : ℕ) : ℝ) =
      ((2 * n * δ : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_deltaClosePairs hδ
  push_cast at hnat
  linarith

/-- Upper bound `(deltaClosePairs n δ).card ≤ n * δ` for `δ ≤ n`. -/
theorem card_deltaClosePairs_le {n δ : ℕ} (hδ : δ ≤ n) :
    (deltaClosePairs n δ).card ≤ n * δ := by
  have h := two_mul_card_deltaClosePairs hδ
  nlinarith

end DeltaClosePairs

section UniformLogBound

/-- **Lemma A.3** (`uniform-upper-bound-verifications`, `main.tex:494-513`): if `n ≥ 1` and
positive integers `c₁, ..., cₙ` sum to `M`, then $\sum_{i=1}^n \log c_i \le n \log(M / n)$. -/
theorem sum_log_le_mul_log_div {n M : ℕ} (hn : 1 ≤ n) (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) (hsum : ∑ i : Fin n, c i = M) :
    ∑ i : Fin n, Real.log (c i : ℝ) ≤ (n : ℝ) * Real.log ((M : ℝ) / n) := by
  have hMn : n ≤ M := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, c i := Finset.sum_le_sum fun i _ ↦ hc i
      _ = M := hsum
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hMPos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  set μ : ℝ := (M : ℝ) / n
  have hμPos : 0 < μ := div_pos hMPos hnPos
  have hpt : ∀ i : Fin n, Real.log (c i : ℝ) - Real.log μ ≤ (c i : ℝ) / μ - 1 := by
    intro i
    have hciPos : (0 : ℝ) < c i := Nat.cast_pos.2 (by have := hc i; omega)
    rw [← Real.log_div (ne_of_gt hciPos) (ne_of_gt hμPos)]
    exact Real.log_le_sub_one_of_pos (div_pos hciPos hμPos)
  have hsumLe : ∑ i : Fin n, (Real.log (c i : ℝ) - Real.log μ) ≤
      ∑ i : Fin n, ((c i : ℝ) / μ - 1) :=
    Finset.sum_le_sum fun i _ ↦ hpt i
  have hL : ∑ i : Fin n, (Real.log (c i : ℝ) - Real.log μ) =
      (∑ i : Fin n, Real.log (c i : ℝ)) - (n : ℝ) * Real.log μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : ∑ i : Fin n, ((c i : ℝ) / μ - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsumR : (∑ i : Fin n, (c i : ℝ)) = (M : ℝ) := by exact_mod_cast hsum
    rw [hsumR]
    dsimp only [μ]
    field_simp [ne_of_gt hnPos, ne_of_gt hMPos]
    ring
  linarith

/-- List formulation of Lemma A.3 (`uniform-upper-bound-verifications`): for any nonempty list
`l` of positive natural numbers, $\sum_{x \in l} \log x \le |l| \log((\sum l) / |l|)$. -/
theorem list_sum_log_le_mul_log_div (l : List ℕ) (hl : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (l.map fun x : ℕ ↦ Real.log (x : ℝ)).sum ≤
      (l.length : ℝ) * Real.log ((l.sum : ℝ) / l.length) := by
  have hlen : 1 ≤ l.length := Nat.pos_of_ne_zero (List.length_pos_iff.2 hl |>.ne')
  let c : Fin l.length → ℕ := fun i ↦ l.get i
  have hc : ∀ i, 1 ≤ c i := fun i ↦ hpos (l.get i) (List.get_mem l i)
  have hsum : ∑ i : Fin l.length, c i = l.sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_get l
  have hmain := sum_log_le_mul_log_div hlen c hc hsum
  have hmap : ∑ i : Fin l.length, Real.log (c i : ℝ) =
      (l.map fun x : ℕ ↦ Real.log (x : ℝ)).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp [c, List.get_eq_getElem]
  rwa [hmap] at hmain

end UniformLogBound

section LogBinomialExpectation

private lemma log_one_add_le_cubic {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ioi (-1 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by
      have : -1 < t := ht
      linarith
    have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
      have d1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
      have d2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have d3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      exact (d1.sub d2).add d3
    have hl : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using hlin.log h1
    convert hp.sub hl using 1
    field_simp [h1]
    ring
  have hf0 : f 0 = 0 := by simp [f]
  suffices hnonneg : 0 ≤ f u by
    dsimp only [f] at hnonneg
    linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht ↦
          (hderiv t (Set.mem_Ioi.2 (by linarith [ht.1]))).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t
          (Set.mem_Ioi.2 (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hdt := (hderiv t (Set.mem_Ioi.2 (by linarith [ht.1]))).deriv
        rw [hdt]
        have ht0 : 0 ≤ t := le_of_lt ht.1
        have hpos : 0 < 1 + t := by linarith
        positivity
    rw [← hf0]
    exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  · have hanti : AntitoneOn f (Set.Icc u 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u 0)
      · exact fun t ht ↦
          (hderiv t (Set.mem_Ioi.2 (by linarith [ht.1]))).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t
          (Set.mem_Ioi.2 (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hdt := (hderiv t (Set.mem_Ioi.2 (by linarith [ht.1]))).deriv
        rw [hdt]
        have ht0 : t ≤ 0 := le_of_lt ht.2
        have hpos : 0 < 1 + t := by linarith [ht.1]
        have hcube : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
        exact div_nonpos_of_nonpos_of_nonneg hcube (le_of_lt hpos)
    rw [← hf0]
    exact hanti ⟨le_rfl, le_of_lt hu0⟩ ⟨le_of_lt hu0, le_rfl⟩ (le_of_lt hu0)

private lemma log_one_add_ge_quartic {u : ℝ} (hu : -1 / 2 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 2)
  have hderiv : ∀ t ∈ Set.Ici (-1 / 2 : ℝ), HasDerivAt g (t ^ 3 * (2 * t + 1) / (1 + t)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by
      have : -1 / 2 ≤ t := ht
      linarith
    have hp : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 2)
        (1 - t + t ^ 2 - 2 * t ^ 3) t := by
      have d1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
      have d2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have d3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have d4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 2) (2 * t ^ 3) t := by
        have h4 := (hasDerivAt_pow 4 t).div_const (2 : ℝ)
        convert h4 using 1
        ring
      exact ((d1.sub d2).add d3).sub d4
    have hl : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using hlin.log h1
    convert hl.sub hp using 1
    field_simp [h1]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  suffices hnonneg : 0 ≤ g u by
    dsimp only [g] at hnonneg
    linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht ↦
          (hderiv t (Set.mem_Ici.2 (by linarith [ht.1]))).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t
          (Set.mem_Ici.2 (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hdt := (hderiv t (Set.mem_Ici.2 (by linarith [ht.1]))).deriv
        rw [hdt]
        have ht0 : 0 ≤ t := le_of_lt ht.1
        have hpos : 0 < 1 + t := by linarith
        have h2 : 0 ≤ 2 * t + 1 := by linarith
        positivity
    rw [← hg0]
    exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  · have hanti : AntitoneOn g (Set.Icc u 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u 0)
      · exact fun t ht ↦
          (hderiv t (Set.mem_Ici.2 (by linarith [ht.1]))).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t
          (Set.mem_Ici.2 (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hdt := (hderiv t (Set.mem_Ici.2 (by linarith [ht.1]))).deriv
        rw [hdt]
        have ht0 : t ≤ 0 := le_of_lt ht.2
        have hlo : -1 / 2 ≤ t := by linarith [ht.1]
        have hpos : 0 < 1 + t := by linarith
        have h2 : 0 ≤ 2 * t + 1 := by linarith
        have hcube : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
        have hnum : t ^ 3 * (2 * t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcube h2
        exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hpos)
    rw [← hg0]
    exact hanti ⟨le_rfl, le_of_lt hu0⟩ ⟨le_of_lt hu0, le_rfl⟩ (le_of_lt hu0)

private def fallingPow (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => x * fallingPow (x - 1) r

private lemma fallingPow_zero_left (r : ℕ) : fallingPow 0 (r + 1) = 0 := by
  simp [fallingPow]

private lemma succ_mul_choose_succ (m k : ℕ) :
    (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hch1 : (m + 2).choose (k + 2) = (m + 1).choose (k + 1) + (m + 1).choose (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      have hch2 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
        Nat.choose_succ_succ m k
      have h1 := ih k
      have h2 := ih (k + 1)
      nlinarith

private lemma binomial_sum_fallingPow (p : ℝ) :
    ∀ r n : ℕ,
      ∑ k ∈ Finset.Iic n,
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * fallingPow (k : ℝ) r =
      fallingPow (n : ℝ) r * p ^ r := by
  have hIic : ∀ m : ℕ, Finset.Iic m = Finset.range (m + 1) := by
    intro m; ext k; simp
  intro r
  induction r with
  | zero =>
    intro n
    simp only [fallingPow, mul_one, pow_zero]
    rw [hIic n]
    have hpow := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hpow
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 1 := hpow.symm
  | succ r ih =>
    intro n
    cases n with
    | zero =>
      simp [fallingPow]
    | succ m =>
      rw [hIic (m + 1), Finset.sum_range_succ']
      have hzero : ((m + 1).choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (m + 1 - 0) *
          fallingPow ((0 : ℕ) : ℝ) (r + 1) = 0 := by
        simp [fallingPow]
      rw [hzero, add_zero]
      have hstep : ∀ k ∈ Finset.range (m + 1),
          ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) *
            fallingPow ((k + 1 : ℕ) : ℝ) (r + 1) =
          ((m + 1 : ℝ) * p) * (((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) *
            fallingPow (k : ℝ) r) := by
        intro k _
        have hch : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
          have hcast : (((k + 1) * (m + 1).choose (k + 1) : ℕ) : ℝ) =
              (((m + 1) * m.choose k : ℕ) : ℝ) := by exact_mod_cast succ_mul_choose_succ m k
          push_cast at hcast ⊢
          linarith
        have hdf : fallingPow ((k + 1 : ℕ) : ℝ) (r + 1) =
            ((k + 1 : ℕ) : ℝ) * fallingPow (k : ℝ) r := by
          simp [fallingPow]
        rw [hdf, Nat.succ_sub_succ_eq_sub, pow_succ]
        push_cast at hch ⊢
        calc ((m + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (m - k) *
              (((k : ℝ) + 1) * fallingPow (k : ℝ) r)
            = (((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) *
              (p ^ k * p * (1 - p) ^ (m - k) * fallingPow (k : ℝ) r) := by ring
          _ = (((m : ℝ) + 1) * (m.choose k : ℝ)) *
              (p ^ k * p * (1 - p) ^ (m - k) * fallingPow (k : ℝ) r) := by rw [hch]
          _ = ((m : ℝ) + 1) * p * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              fallingPow (k : ℝ) r) := by ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← hIic m, ih m]
      have hfm : fallingPow ((m + 1 : ℕ) : ℝ) (r + 1) =
          ((m + 1 : ℕ) : ℝ) * fallingPow (m : ℝ) r := by
        simp [fallingPow]
      rw [hfm, pow_succ]
      push_cast
      ring

private lemma binomial_central_moments (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (∫ x, ((x : ℝ) - n * p) ∂(ProbabilityTheory.binomial n p) = 0) ∧
    (∫ x, ((x : ℝ) - n * p) ^ 2 ∂(ProbabilityTheory.binomial n p) =
      (n : ℝ) * p * (1 - p)) ∧
    (∫ x, ((x : ℝ) - n * p) ^ 3 ∂(ProbabilityTheory.binomial n p) =
      (n : ℝ) * p * (1 - p) * (1 - 2 * p)) ∧
    (∫ x, ((x : ℝ) - n * p) ^ 4 ∂(ProbabilityTheory.binomial n p) =
      3 * ((n : ℝ) * p * (1 - p)) ^ 2 +
        (n : ℝ) * p * (1 - p) * (1 - 6 * p * (1 - p))) := by
  have h0 := binomial_sum_fallingPow (p : ℝ) 0 n
  have h1 := binomial_sum_fallingPow (p : ℝ) 1 n
  have h2 := binomial_sum_fallingPow (p : ℝ) 2 n
  have h3 := binomial_sum_fallingPow (p : ℝ) 3 n
  have h4 := binomial_sum_fallingPow (p : ℝ) 4 n
  simp only [fallingPow, pow_zero, pow_one, mul_one] at h0 h1 h2 h3 h4
  set w : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
  have hm0 : ∑ k ∈ Finset.Iic n, w k = 1 := h0
  have hm1 : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) = (n : ℝ) * p := h1
  have hm2 : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * p := by
    have hsub : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2 - ∑ k ∈ Finset.Iic n, w k * (k : ℝ) =
        ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [h2, hm1, hsub]
  have hm3 : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 3 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * p := by
    have hexp : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 3 -
        3 * ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2 +
        2 * ∑ k ∈ Finset.Iic n, w k * (k : ℝ) =
        ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 1 - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h3rhs : (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 1 - 1)) * (p : ℝ) ^ 3 =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 := by ring
    linarith [h3, h3rhs, hm1, hm2, hexp]
  have hm4 : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 4 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 4 +
        6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 +
        7 * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * p := by
    have hexp : ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 4 -
        6 * ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 3 +
        11 * ∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2 -
        6 * ∑ k ∈ Finset.Iic n, w k * (k : ℝ) =
        ∑ k ∈ Finset.Iic n,
          w k * ((k : ℝ) * (((k : ℝ) - 1) * (((k : ℝ) - 1 - 1) * ((k : ℝ) - 1 - 1 - 1)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h4rhs : (n : ℝ) * (((n : ℝ) - 1) * (((n : ℝ) - 1 - 1) * ((n : ℝ) - 1 - 1 - 1))) *
        (p : ℝ) ^ 4 =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 4 := by ring
    linarith [h4, h4rhs, hm1, hm2, hm3, hexp]
  simp only [ProbabilityTheory.integral_binomial, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) - (n : ℝ) * p) =
        (∑ k ∈ Finset.Iic n, w k * (k : ℝ)) - ((n : ℝ) * p) * ∑ k ∈ Finset.Iic n, w k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h, hm1, hm0]; ring
  · have h : ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) - (n : ℝ) * p) ^ 2 =
        (∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2) -
        2 * ((n : ℝ) * p) * (∑ k ∈ Finset.Iic n, w k * (k : ℝ)) +
        ((n : ℝ) * p) ^ 2 * ∑ k ∈ Finset.Iic n, w k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h, hm2, hm1, hm0]; ring
  · have h : ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) - (n : ℝ) * p) ^ 3 =
        (∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 3) -
        3 * ((n : ℝ) * p) * (∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2) +
        3 * ((n : ℝ) * p) ^ 2 * (∑ k ∈ Finset.Iic n, w k * (k : ℝ)) -
        ((n : ℝ) * p) ^ 3 * ∑ k ∈ Finset.Iic n, w k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h, hm3, hm2, hm1, hm0]; ring
  · have h : ∑ k ∈ Finset.Iic n, w k * ((k : ℝ) - (n : ℝ) * p) ^ 4 =
        (∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 4) -
        4 * ((n : ℝ) * p) * (∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 3) +
        6 * ((n : ℝ) * p) ^ 2 * (∑ k ∈ Finset.Iic n, w k * (k : ℝ) ^ 2) -
        4 * ((n : ℝ) * p) ^ 3 * (∑ k ∈ Finset.Iic n, w k * (k : ℝ)) +
        ((n : ℝ) * p) ^ 4 * ∑ k ∈ Finset.Iic n, w k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h, hm4, hm3, hm2, hm1, hm0]; ring

/-- Sharp form of **Lemma A.2** (`log-binomial-expectation`, `main.tex:478-490`):
for `X ~ Bin(n, p)` with `n ≥ 1` and `p ∈ [0, 1]`,
$\mathbb{E}[\log((X + n)/n)] \le \log(np + n) - \log n - \frac{p(1-p)}{2(1+p)^2 n} +
\frac{p(1-p)(1-2p)}{3(1+p)^3 n^2}$. -/
theorem log_binomial_expectation_sharp {n : ℕ} (hn : 1 ≤ n) (p : Set.Icc (0 : ℝ) 1) :
    ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) ≤
      Real.log ((n : ℝ) * p + n) - Real.log n -
        (p : ℝ) * (1 - p) / (2 * (1 + p) ^ 2 * n) +
        (p : ℝ) * (1 - p) * (1 - 2 * p) / (3 * (1 + p) ^ 3 * n ^ 2) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have h1pPos : (0 : ℝ) < 1 + p := by linarith
  have hdenPos : (0 : ℝ) < n * (1 + p) := mul_pos hnPos h1pPos
  set μ : ℝ := (n : ℝ) * p
  set D : ℝ := (n : ℝ) * (1 + p)
  have hD : D = (n : ℝ) * p + n := by dsimp only [D]; ring
  have hpt : ∀ x : ℕ, Real.log (((x : ℝ) + n) / n) ≤
      (Real.log D - Real.log n) + ((x : ℝ) - μ) / D -
        ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) + ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3) := by
    intro x
    have hxPos : (0 : ℝ) < (x : ℝ) + n := by positivity
    set u : ℝ := ((x : ℝ) - μ) / D
    have h1u : 1 + u = ((x : ℝ) + n) / D := by
      dsimp only [u, μ, D]
      field_simp [ne_of_gt hnPos, ne_of_gt h1pPos]
      ring
    have hu : -1 < u := by
      have : 0 < 1 + u := by rw [h1u]; exact div_pos hxPos hdenPos
      linarith
    have hlogeq : Real.log (((x : ℝ) + n) / n) = Real.log D - Real.log n + Real.log (1 + u) := by
      rw [h1u, Real.log_div (ne_of_gt hxPos) (ne_of_gt hnPos),
        Real.log_div (ne_of_gt hxPos) (ne_of_gt hdenPos)]
      ring
    have hcub := log_one_add_le_cubic hu
    have hpow : u - u ^ 2 / 2 + u ^ 3 / 3 =
        ((x : ℝ) - μ) / D - ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) +
          ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3) := by
      dsimp only [u]
      field_simp [ne_of_gt hdenPos]
    linarith
  have hle : ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) ≤
      ∫ x, ((Real.log D - Real.log n) + ((x : ℝ) - μ) / D -
        ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) + ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3))
        ∂(ProbabilityTheory.binomial n p) :=
    MeasureTheory.integral_mono
      (ProbabilityTheory.integrable_binomial _)
      (ProbabilityTheory.integrable_binomial _) hpt
  have hm := binomial_central_moments n p
  have hInt :
      ∫ x, ((Real.log D - Real.log n) + ((x : ℝ) - μ) / D -
        ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) + ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3))
        ∂(ProbabilityTheory.binomial n p) =
      (Real.log D - Real.log n) +
        (∫ x, ((x : ℝ) - μ) ∂(ProbabilityTheory.binomial n p)) / D -
        (∫ x, ((x : ℝ) - μ) ^ 2 ∂(ProbabilityTheory.binomial n p)) / (2 * D ^ 2) +
        (∫ x, ((x : ℝ) - μ) ^ 3 ∂(ProbabilityTheory.binomial n p)) / (3 * D ^ 3) := by
    rw [MeasureTheory.integral_add (ProbabilityTheory.integrable_binomial _)
          (ProbabilityTheory.integrable_binomial _),
        MeasureTheory.integral_sub (ProbabilityTheory.integrable_binomial _)
          (ProbabilityTheory.integrable_binomial _),
        MeasureTheory.integral_add (ProbabilityTheory.integrable_binomial _)
          (ProbabilityTheory.integrable_binomial _),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
        MeasureTheory.integral_div, MeasureTheory.integral_div, MeasureTheory.integral_div]
  rw [hInt, hm.1, hm.2.1, hm.2.2.1] at hle
  rw [← hD]
  have hsimp :
      (Real.log D - Real.log n) + 0 / D - (n : ℝ) * p * (1 - p) / (2 * D ^ 2) +
        (n : ℝ) * p * (1 - p) * (1 - 2 * p) / (3 * D ^ 3) =
      Real.log D - Real.log n - (p : ℝ) * (1 - p) / (2 * (1 + p) ^ 2 * n) +
        (p : ℝ) * (1 - p) * (1 - 2 * p) / (3 * (1 + p) ^ 3 * n ^ 2) := by
    dsimp only [D]
    field_simp [ne_of_gt hnPos, ne_of_gt h1pPos]
    ring
  linarith

/-- Repaired **Lemma A.2** (`log-binomial-expectation`, `main.tex:478-490`) valid for ALL
`p ∈ [0, 1]` and ALL `n ≥ 1`, with corrected constant `1 / 8` (since $2(1 + p)^2 \le 8$) and
explicit $1 / (3 n^2)$ remainder. -/
theorem log_binomial_expectation_repaired {n : ℕ} (hn : 1 ≤ n) (p : Set.Icc (0 : ℝ) 1) :
    ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) ≤
      Real.log ((n : ℝ) * p + n) - Real.log n -
        (p : ℝ) * (1 - p) / (8 * n) + 1 / (3 * n ^ 2) := by
  have hsharp := log_binomial_expectation_sharp hn p
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1pPos : (0 : ℝ) < 1 + (p : ℝ) := by linarith
  have hvar : (0 : ℝ) ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp0 (by linarith)
  have hterm1 : (p : ℝ) * (1 - (p : ℝ)) / (8 * n) ≤
      (p : ℝ) * (1 - (p : ℝ)) / (2 * (1 + (p : ℝ)) ^ 2 * n) := by
    apply div_le_div_of_nonneg_left hvar (by positivity)
    have hsq : 2 * (1 + (p : ℝ)) ^ 2 ≤ 8 := by nlinarith
    nlinarith
  have hterm2 : (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) / (3 * (1 + (p : ℝ)) ^ 3 * n ^ 2) ≤
      1 / (3 * n ^ 2) := by
    have hnum : (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) ≤ 1 := by nlinarith
    have hden : 3 * (n : ℝ) ^ 2 ≤ 3 * (1 + (p : ℝ)) ^ 3 * (n : ℝ) ^ 2 := by
      have hcube : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 3 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    calc (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) / (3 * (1 + (p : ℝ)) ^ 3 * (n : ℝ) ^ 2)
        ≤ 1 / (3 * (1 + (p : ℝ)) ^ 3 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 / (3 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  linarith

/-- The original `1 / 7` constant in **Lemma A.2** holds for all `p ≤ 4 / 5` or `p = 1`
(covering every JND probability `p = 2 ^ (1 - r)` with `r ≥ 1`). -/
theorem log_binomial_expectation_seven_of_le {n : ℕ} (hn : 1 ≤ n) (p : Set.Icc (0 : ℝ) 1)
    (hp : (p : ℝ) ≤ 4 / 5 ∨ (p : ℝ) = 1) :
    ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) ≤
      Real.log ((n : ℝ) * p + n) - Real.log n -
        (p : ℝ) * (1 - p) / (7 * n) + 1 / (3 * n ^ 2) := by
  have hsharp := log_binomial_expectation_sharp hn p
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1pPos : (0 : ℝ) < 1 + (p : ℝ) := by linarith
  have hvar : (0 : ℝ) ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp0 (by linarith)
  have hterm1 : (p : ℝ) * (1 - (p : ℝ)) / (7 * n) ≤
      (p : ℝ) * (1 - (p : ℝ)) / (2 * (1 + (p : ℝ)) ^ 2 * n) := by
    rcases hp with hle | heq
    · apply div_le_div_of_nonneg_left hvar (by positivity)
      have hsq : 2 * (1 + (p : ℝ)) ^ 2 ≤ 7 := by nlinarith
      nlinarith
    · rw [heq]; simp
  have hterm2 : (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) / (3 * (1 + (p : ℝ)) ^ 3 * n ^ 2) ≤
      1 / (3 * n ^ 2) := by
    have hnum : (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) ≤ 1 := by nlinarith
    have hden : 3 * (n : ℝ) ^ 2 ≤ 3 * (1 + (p : ℝ)) ^ 3 * (n : ℝ) ^ 2 := by
      have hcube : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 3 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    calc (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) / (3 * (1 + (p : ℝ)) ^ 3 * (n : ℝ) ^ 2)
        ≤ 1 / (3 * (1 + (p : ℝ)) ^ 3 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 / (3 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  linarith

/-- **Counterexample to literal Lemma A.2** (`log-binomial-expectation`, `main.tex:478-490`):
because the second-order Taylor term carries coefficient `1 / (2 (1 + p)^2)` rather than
`1 / (1 + p)^2`, for `p = 9 / 10` we have `2 (1 + p)^2 = 7.22 > 7`, so no constant `C` can
make the claimed `- p(1-p)/(7n) + C/n^2` upper bound hold for all `n ≥ 1`. -/
theorem log_binomial_expectation_seven_counterexample :
    ∃ p : Set.Icc (0 : ℝ) 1, ¬∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) ≤
        Real.log ((n : ℝ) * p + n) - Real.log n -
          (p : ℝ) * (1 - p) / (7 * n) + C / (n : ℝ) ^ 2 := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨9 / 10, by norm_num, by norm_num⟩
  refine ⟨p, ?_⟩
  rintro ⟨C, hC⟩
  have hlb : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n : ℝ) * p + n) - Real.log n -
        (p : ℝ) * (1 - p) / (2 * (1 + p) ^ 2 * n) - 2 / (n : ℝ) ^ 2 ≤
      ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) := by
    intro n hn
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have h1pPos : (0 : ℝ) < 1 + (p : ℝ) := by norm_num [p]
    have hdenPos : (0 : ℝ) < n * (1 + (p : ℝ)) := mul_pos hnPos h1pPos
    set μ : ℝ := (n : ℝ) * p
    set D : ℝ := (n : ℝ) * (1 + p)
    have hD : D = (n : ℝ) * p + n := by dsimp only [D]; ring
    have hpt : ∀ x : ℕ,
        (Real.log D - Real.log n) + ((x : ℝ) - μ) / D -
          ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) + ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3) -
          ((x : ℝ) - μ) ^ 4 / (2 * D ^ 4) ≤
        Real.log (((x : ℝ) + n) / n) := by
      intro x
      have hxPos : (0 : ℝ) < (x : ℝ) + n := by positivity
      set u : ℝ := ((x : ℝ) - μ) / D
      have h1u : 1 + u = ((x : ℝ) + n) / D := by
        dsimp only [u, μ, D]
        field_simp [ne_of_gt hnPos, ne_of_gt h1pPos]
        ring
      have hu : -1 / 2 ≤ u := by
        have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
        have hpval : (p : ℝ) = 9 / 10 := rfl
        have hstep : -1 / 2 * D ≤ (x : ℝ) - μ := by
          dsimp only [μ, D]
          rw [hpval]
          nlinarith
        exact (le_div_iff₀ hdenPos).2 hstep
      have hlogeq : Real.log (((x : ℝ) + n) / n) =
          Real.log D - Real.log n + Real.log (1 + u) := by
        rw [h1u, Real.log_div (ne_of_gt hxPos) (ne_of_gt hnPos),
          Real.log_div (ne_of_gt hxPos) (ne_of_gt hdenPos)]
        ring
      have hq := log_one_add_ge_quartic hu
      have hpow : u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 2 =
          ((x : ℝ) - μ) / D - ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) +
            ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3) - ((x : ℝ) - μ) ^ 4 / (2 * D ^ 4) := by
        dsimp only [u]; ring
      linarith
    have hge :
        ∫ x, ((Real.log D - Real.log n) + ((x : ℝ) - μ) / D -
          ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) + ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3) -
          ((x : ℝ) - μ) ^ 4 / (2 * D ^ 4)) ∂(ProbabilityTheory.binomial n p) ≤
        ∫ x, Real.log (((x : ℝ) + n) / n) ∂(ProbabilityTheory.binomial n p) :=
      MeasureTheory.integral_mono
        (ProbabilityTheory.integrable_binomial _)
        (ProbabilityTheory.integrable_binomial _) hpt
    have hm := binomial_central_moments n p
    have hInt :
        ∫ x, ((Real.log D - Real.log n) + ((x : ℝ) - μ) / D -
          ((x : ℝ) - μ) ^ 2 / (2 * D ^ 2) + ((x : ℝ) - μ) ^ 3 / (3 * D ^ 3) -
          ((x : ℝ) - μ) ^ 4 / (2 * D ^ 4))
          ∂(ProbabilityTheory.binomial n p) =
        (Real.log D - Real.log n) +
          (∫ x, ((x : ℝ) - μ) ∂(ProbabilityTheory.binomial n p)) / D -
          (∫ x, ((x : ℝ) - μ) ^ 2 ∂(ProbabilityTheory.binomial n p)) / (2 * D ^ 2) +
          (∫ x, ((x : ℝ) - μ) ^ 3 ∂(ProbabilityTheory.binomial n p)) / (3 * D ^ 3) -
          (∫ x, ((x : ℝ) - μ) ^ 4 ∂(ProbabilityTheory.binomial n p)) / (2 * D ^ 4) := by
      rw [MeasureTheory.integral_sub (ProbabilityTheory.integrable_binomial _)
            (ProbabilityTheory.integrable_binomial _),
          MeasureTheory.integral_add (ProbabilityTheory.integrable_binomial _)
            (ProbabilityTheory.integrable_binomial _),
          MeasureTheory.integral_sub (ProbabilityTheory.integrable_binomial _)
            (ProbabilityTheory.integrable_binomial _),
          MeasureTheory.integral_add (ProbabilityTheory.integrable_binomial _)
            (ProbabilityTheory.integrable_binomial _),
          MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
          MeasureTheory.integral_div, MeasureTheory.integral_div,
          MeasureTheory.integral_div, MeasureTheory.integral_div]
    rw [hInt, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2] at hge
    rw [← hD]
    have hpval : (p : ℝ) = 9 / 10 := rfl
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hrem :
        -2 / (n : ℝ) ^ 2 ≤
        (n : ℝ) * p * (1 - p) * (1 - 2 * p) / (3 * D ^ 3) -
          (3 * ((n : ℝ) * p * (1 - p)) ^ 2 +
            (n : ℝ) * p * (1 - p) * (1 - 6 * p * (1 - p))) / (2 * D ^ 4) := by
      dsimp only [D]
      rw [hpval]
      field_simp [ne_of_gt hnPos]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hmain : (n : ℝ) * p * (1 - p) / (2 * D ^ 2) =
        (p : ℝ) * (1 - p) / (2 * (1 + p) ^ 2 * n) := by
      dsimp only [D]
      field_simp [ne_of_gt hnPos, ne_of_gt h1pPos]
    rw [zero_div, add_zero] at hge
    rw [neg_div] at hrem
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (3000 * (|C| + 2))
  let n : ℕ := max N 1
  have hn : 1 ≤ n := le_max_right N 1
  have hnR : 3000 * (|C| + 2) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have h1 := hlb n hn
  have h2 := hC n hn
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpval : (p : ℝ) = 9 / 10 := rfl
  have hcomb : (p : ℝ) * (1 - p) / (7 * n) - (p : ℝ) * (1 - p) / (2 * (1 + p) ^ 2 * n) ≤
      (C + 2) / (n : ℝ) ^ 2 := by
    rw [add_div]
    linarith
  rw [hpval] at hcomb
  have hmul : (9 / 10 * (1 - 9 / 10) / 7 - 9 / 10 * (1 - 9 / 10) / (2 * (1 + 9 / 10) ^ 2)) *
      (n : ℝ) ≤ C + 2 := by
    have hmul' := mul_le_mul_of_nonneg_right hcomb (sq_nonneg (n : ℝ))
    have hL : (9 / 10 * (1 - 9 / 10) / (7 * (n : ℝ)) -
        9 / 10 * (1 - 9 / 10) / (2 * (1 + 9 / 10) ^ 2 * (n : ℝ))) * (n : ℝ) ^ 2 =
        (9 / 10 * (1 - 9 / 10) / 7 - 9 / 10 * (1 - 9 / 10) / (2 * (1 + 9 / 10) ^ 2)) *
          (n : ℝ) := by
      field_simp [ne_of_gt hnPos]
    have hR : (C + 2) / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = C + 2 := by
      field_simp [ne_of_gt hnPos]
    linarith
  have hgap : (1 : ℝ) / 3000 <
      9 / 10 * (1 - 9 / 10) / 7 - 9 / 10 * (1 - 9 / 10) / (2 * (1 + 9 / 10) ^ 2) := by
    norm_num
  have hCle : C + 2 ≤ |C| + 2 := by linarith [le_abs_self C]
  nlinarith

/-- Concavity / Jensen bound for the binomial log-expectation: for ANY `M : ℕ`, `p ∈ [0, 1]`,
and `a > 0`, $\mathbb{E}[\log((X + a)/a)] \le \log((Mp + a)/a)$. -/
theorem log_binomial_expectation_jensen (M : ℕ) (p : Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∫ x, Real.log (((x : ℝ) + a) / a) ∂(ProbabilityTheory.binomial M p) ≤
      Real.log (((M : ℝ) * p + a) / a) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hD : 0 < (M : ℝ) * p + a := by positivity
  have hpt : ∀ x : ℕ, Real.log (((x : ℝ) + a) / a) ≤
      Real.log (((M : ℝ) * p + a) / a) + ((x : ℝ) - M * p) / ((M : ℝ) * p + a) := by
    intro x
    have hxPos : 0 < (x : ℝ) + a := by positivity
    have hle := Real.log_le_sub_one_of_pos (div_pos hxPos hD)
    rw [Real.log_div (ne_of_gt hxPos) (ne_of_gt hD)] at hle
    rw [Real.log_div (ne_of_gt hxPos) (ne_of_gt ha),
      Real.log_div (ne_of_gt hD) (ne_of_gt ha)]
    have hdiff : ((x : ℝ) + a) / ((M : ℝ) * p + a) - 1 =
        ((x : ℝ) - M * p) / ((M : ℝ) * p + a) := by
      field_simp [ne_of_gt hD]
      ring
    linarith
  have hle :
      ∫ x, Real.log (((x : ℝ) + a) / a) ∂(ProbabilityTheory.binomial M p) ≤
      ∫ x, (Real.log (((M : ℝ) * p + a) / a) + ((x : ℝ) - M * p) / ((M : ℝ) * p + a))
        ∂(ProbabilityTheory.binomial M p) :=
    MeasureTheory.integral_mono
      (ProbabilityTheory.integrable_binomial _)
      (ProbabilityTheory.integrable_binomial _) hpt
  rw [MeasureTheory.integral_add (ProbabilityTheory.integrable_binomial _)
        (ProbabilityTheory.integrable_binomial _),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      MeasureTheory.integral_div, (binomial_central_moments M p).1, zero_div, add_zero] at hle
  exact hle

end LogBinomialExpectation

end Papers.arxiv_2310_14113
