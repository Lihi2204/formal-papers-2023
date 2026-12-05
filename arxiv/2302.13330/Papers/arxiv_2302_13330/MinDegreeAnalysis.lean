module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2302_13330.DifferentialEquationStrategy
public import Papers.arxiv_2302_13330.GreedyOptimality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2302_13330.PathSplicingBatch

/-!
# Analysis of the Optimal Minimum-Degree Strategy

Multi-phase ODE system `(4)–(5)`, invariant and exit-time analysis, closed-form benchmarks
($\ell \in \{0, 1, 2\}$ at $k = 1$), prefix-continuation factorization, and asymptotic threshold
$\tau_{\mathcal{P}_\ell}(k) = c_{\ell,k} \ge \ell/2$ (Theorem 3.2) under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `minDegPhaseProb`, `minDegPhaseField`, `minDegDomain`, `lipschitzOnWith_minDegPhaseField`:
  Phase `q` differential equation vector field and global Lipschitz bound on `minDegDomain ℓ`.
* `minDegPhaseInit`, `minDegPhaseDur`, `minDegPhaseEnd`, `minDegThreshold`,
  `minDegThreshold_ge`: recursive phase initial states, phase durations, exit times, threshold
  $c_{\ell,k}$, and deterministic deficit conservation lower bound $\ell / 2 \le c_{\ell,k}$.
* `minDegThreshold_zero`, `minDegThreshold_one_one`, `minDegThreshold_two_one`: exact
  closed-form benchmarks for $(\ell, k) \in \{(0, k), (1, 1), (2, 1)\}$.
* `SemiRandomStrategy.afterHist`, `SemiRandomStrategy.historyPMF_add_append`: prefix-continuation
  strategy and exact finite-horizon history factorization.
* `semiRandomTau_minDegreeProp_zero`, `semiRandomTau_minDegreeProp_eq`: Theorem 3.2 establishing
  $\tau_{\mathcal{P}_\ell}(k) = c_{\ell,k}$ for every $\ell \in \mathbb{N}$ and $k \ge 1$.

## Source correspondence

Source file: `main.tex`:
* Table 1 (lines 251--267) and Section 5 (line 540): `minDegThreshold_one_one`,
  `minDegThreshold_two_one`.
* Section 3.2 (`\label{sec:min_degree_analysis}`, lines 300--340): `minDegPhaseField`,
  `minDegThreshold`, `minDegThreshold_ge`, `semiRandomTau_minDegreeProp_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Multi-Phase ODE System `(4)–(5)` and Lipschitz Bound -/

section PhaseODEField

/-- Probability `P_j(y) = (1 - ∑_{a=q}^{j-1} y_a)^k - (1 - ∑_{a=q}^j y_a)^k` that the greedy
square lands on a vertex of degree `j` during Phase `q`. -/
def minDegPhaseProb (ℓ k q j : ℕ) (y : Fin ℓ → ℝ) : ℝ :=
  (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < j then y a else 0) ^ k -
    (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j then y a else 0) ^ k

theorem minDegPhaseProb_def (ℓ k q j : ℕ) (y : Fin ℓ → ℝ) :
    minDegPhaseProb ℓ k q j y =
      (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < j then y a else 0) ^ k -
        (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j then y a else 0) ^ k := (rfl)

/-- Phase `q` differential equation vector field `(5)` on `ℝ × (Fin ℓ → ℝ)` (`0` for `i < q`). -/
def minDegPhaseField (ℓ k q : ℕ) : Fin ℓ → ℝ × (Fin ℓ → ℝ) → ℝ := fun i p ↦
  if i.1 < q then 0
  else -(if i.1 = q then (1 : ℝ) else 0) + (if i.1 = q + 1 then (1 : ℝ) else 0) -
    minDegPhaseProb ℓ k q i.1 p.2 +
    if q + 1 ≤ i.1 then minDegPhaseProb ℓ k q (i.1 - 1) p.2 else 0

theorem minDegPhaseField_apply (ℓ k q : ℕ) (i : Fin ℓ) (p : ℝ × (Fin ℓ → ℝ)) :
    minDegPhaseField ℓ k q i p =
      if i.1 < q then 0
      else -(if i.1 = q then (1 : ℝ) else 0) + (if i.1 = q + 1 then (1 : ℝ) else 0) -
        minDegPhaseProb ℓ k q i.1 p.2 +
        if q + 1 ≤ i.1 then minDegPhaseProb ℓ k q (i.1 - 1) p.2 else 0 := (rfl)

/-- Open bounded domain `𝒟_ℓ = (-1, ℓ + 1) × (-1/2, 2)^ℓ` for the Phase `q` ODE system. -/
noncomputable def minDegDomain (ℓ : ℕ) : Set (ℝ × (Fin ℓ → ℝ)) :=
  Set.Ioo (-1 : ℝ) ((ℓ : ℝ) + 1) ×ˢ Set.pi Set.univ fun _ : Fin ℓ ↦ Set.Ioo (-1 / 2 : ℝ) 2

theorem minDegDomain_def (ℓ : ℕ) : minDegDomain ℓ =
    Set.Ioo (-1 : ℝ) ((ℓ : ℝ) + 1) ×ˢ Set.pi Set.univ fun _ : Fin ℓ ↦ Set.Ioo (-1 / 2 : ℝ) 2 :=
  (rfl)

@[simp, grind =]
theorem mem_minDegDomain_iff {ℓ : ℕ} {p : ℝ × (Fin ℓ → ℝ)} :
    p ∈ minDegDomain ℓ ↔
      (-1 : ℝ) < p.1 ∧ p.1 < (ℓ : ℝ) + 1 ∧ ∀ i : Fin ℓ, (-1 / 2 : ℝ) < p.2 i ∧ p.2 i < 2 := by
  simp only [minDegDomain_def, Set.mem_prod, Set.mem_Ioo, Set.mem_pi, Set.mem_univ,
    forall_const, and_assoc]

theorem isOpen_minDegDomain (ℓ : ℕ) : IsOpen (minDegDomain ℓ) :=
  isOpen_Ioo.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)

theorem isBounded_minDegDomain (ℓ : ℕ) : Bornology.IsBounded (minDegDomain ℓ) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × (Fin ℓ → ℝ)))
    (r := max ((ℓ : ℝ) + 1) 2)).subset fun p hp ↦ ?_
  obtain ⟨h1, h2, h3⟩ := mem_minDegDomain_iff.mp hp
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.fst_zero, Prod.snd_zero,
    Real.dist_eq, sub_zero, dist_pi_le_iff (by positivity)]
  have hR1 : (ℓ : ℝ) + 1 ≤ max ((ℓ : ℝ) + 1) 2 := le_max_left _ _
  have hR2 : (2 : ℝ) ≤ max ((ℓ : ℝ) + 1) 2 := le_max_right _ _
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun i ↦ by
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    exact abs_le.mpr ⟨by linarith [(h3 i).1], by linarith [(h3 i).2]⟩⟩

theorem le_infDist_frontier_minDegDomain {ℓ : ℕ} {s r : ℝ} {y : Fin ℓ → ℝ} (hr : 0 < r)
    (hs1 : -1 + r ≤ s) (hs2 : s ≤ (ℓ : ℝ) + 1 - r)
    (hy : ∀ i : Fin ℓ, -1 / 2 + r ≤ y i ∧ y i ≤ 2 - r) :
    r ≤ Metric.infDist (s, y) (frontier (minDegDomain ℓ)) := by
  have hmem : (s, y) ∈ minDegDomain ℓ := mem_minDegDomain_iff.mpr ⟨by linarith, by linarith,
    fun i ↦ ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩⟩
  rw [← infDist_compl_eq_infDist_frontier_of_isBounded (isBounded_minDegDomain ℓ) hmem]
  refine (Metric.le_infDist (compl_nonempty_of_isBounded (isBounded_minDegDomain ℓ))).mpr
    fun p hp ↦ ?_
  by_contra! hlt; rw [Prod.dist_eq, max_lt_iff] at hlt
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa only [Real.dist_eq] using hlt.1)
  refine hp ⟨⟨by linarith, by linarith⟩, fun i _ ↦ ?_⟩
  obtain ⟨_, _⟩ := abs_lt.mp (by
    simpa only [Real.dist_eq] using (dist_le_pi_dist y p.2 i).trans_lt hlt.2)
  exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

/-- Explicit global Lipschitz constant for `minDegPhaseField ℓ k q` on `minDegDomain ℓ`. -/
noncomputable def minDegPhaseLipConst (ℓ k : ℕ) : ℝ≥0 :=
  ⟨4 * (ℓ : ℝ) * (k : ℝ) * (1 + 2 * (ℓ : ℝ)) ^ (k - 1),
    mul_nonneg (by positivity) (pow_nonneg (by positivity) _)⟩

theorem minDegPhaseLipConst_coe (ℓ k : ℕ) :
    (minDegPhaseLipConst ℓ k : ℝ) = 4 * (ℓ : ℝ) * (k : ℝ) * (1 + 2 * (ℓ : ℝ)) ^ (k - 1) := (rfl)

/-- Explicit uniform magnitude bound for `minDegPhaseField ℓ k q` on `minDegDomain ℓ`. -/
noncomputable def minDegPhaseBound (ℓ k : ℕ) : ℝ := 1 + 4 * (1 + 2 * (ℓ : ℝ)) ^ k

theorem minDegPhaseBound_def (ℓ k : ℕ) :
    minDegPhaseBound ℓ k = 1 + 4 * (1 + 2 * (ℓ : ℝ)) ^ k := (rfl)

theorem one_le_minDegPhaseBound (ℓ k : ℕ) : 1 ≤ minDegPhaseBound ℓ k := by
  rw [minDegPhaseBound_def]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * ℓ) k]

private lemma abs_pow_sub_pow_le {x y B : ℝ} {k : ℕ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |x - y| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  rw [show x ^ k - y ^ k = (x - y) * ∑ m ∈ Finset.range k, x ^ m * y ^ (k - 1 - m) by
    simpa [mul_comm] using (geom_sum₂_mul x y k).symm, abs_mul]
  have hsum : |∑ m ∈ Finset.range k, x ^ m * y ^ (k - 1 - m)| ≤ (k : ℝ) * B ^ (k - 1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ B ^ (k - 1))
      fun m hm ↦ by
        have hm_lt : m < k := Finset.mem_range.mp hm; rw [abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx m)
          (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity) (by positivity)).trans_eq
          (by rw [← pow_add, show m + (k - 1 - m) = k - 1 by omega])).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)

private lemma abs_partialSum_le {ℓ : ℕ} {y : Fin ℓ → ℝ} (hy : ∀ a : Fin ℓ, |y a| ≤ 2)
    (P : Fin ℓ → Prop) [DecidablePred P] :
    |1 - ∑ a : Fin ℓ, if P a then y a else 0| ≤ 1 + 2 * (ℓ : ℝ) :=
  (abs_sub _ _).trans <| by
    have hle : ∑ a : Fin ℓ, |if P a then y a else 0| ≤ 2 * (ℓ : ℝ) :=
      (Finset.sum_le_sum fun a _ ↦ by split_ifs; exacts [hy a, by simp]).trans_eq
        (by simp [nsmul_eq_mul, mul_comm])
    rw [abs_one]
    linarith [Finset.abs_sum_le_sum_abs (fun a : Fin ℓ ↦ if P a then y a else 0) Finset.univ]

private lemma abs_minDegPhaseProb_le {ℓ k q j : ℕ} {y : Fin ℓ → ℝ} (hy : ∀ a : Fin ℓ, |y a| ≤ 2) :
    |minDegPhaseProb ℓ k q j y| ≤ 2 * (1 + 2 * (ℓ : ℝ)) ^ k := by
  rw [minDegPhaseProb_def]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_partialSum_le hy fun a ↦ q ≤ a.1 ∧ a.1 < j) k
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_partialSum_le hy fun a ↦ q ≤ a.1 ∧ a.1 ≤ j) k
  rw [← abs_pow] at h1 h2; exact (abs_sub _ _).trans (by linarith)

private lemma abs_minDegPhaseProb_sub_le {ℓ k q j : ℕ} {y₁ y₂ : Fin ℓ → ℝ}
    (hy₁ : ∀ a : Fin ℓ, |y₁ a| ≤ 2) (hy₂ : ∀ a : Fin ℓ, |y₂ a| ≤ 2) :
    |minDegPhaseProb ℓ k q j y₁ - minDegPhaseProb ℓ k q j y₂| ≤
      2 * (ℓ : ℝ) * (k : ℝ) * (1 + 2 * (ℓ : ℝ)) ^ (k - 1) * dist y₁ y₂ := by
  have hpart : ∀ (P : Fin ℓ → Prop) [DecidablePred P],
      |(1 - ∑ a : Fin ℓ, if P a then y₁ a else 0) ^ k -
        (1 - ∑ a : Fin ℓ, if P a then y₂ a else 0) ^ k| ≤
        (ℓ : ℝ) * (k : ℝ) * (1 + 2 * (ℓ : ℝ)) ^ (k - 1) * dist y₁ y₂ := fun P _ ↦ by
    have hdiff : |(1 - ∑ a : Fin ℓ, if P a then y₁ a else 0) -
        (1 - ∑ a : Fin ℓ, if P a then y₂ a else 0)| ≤ (ℓ : ℝ) * dist y₁ y₂ := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      split_ifs
      · simpa only [Real.dist_eq, abs_sub_comm] using dist_le_pi_dist y₁ y₂ a
      · rw [sub_self, abs_zero]; exact dist_nonneg
    exact (abs_pow_sub_pow_le (abs_partialSum_le hy₁ P) (abs_partialSum_le hy₂ P)).trans
      ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring))
  have h1 := hpart (fun a ↦ q ≤ a.1 ∧ a.1 < j); have h2 := hpart (fun a ↦ q ≤ a.1 ∧ a.1 ≤ j)
  rw [minDegPhaseProb_def, minDegPhaseProb_def, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_snd_le_two_of_mem {ℓ : ℕ} {p : ℝ × (Fin ℓ → ℝ)} (hp : p ∈ minDegDomain ℓ) :
    ∀ a : Fin ℓ, |p.2 a| ≤ 2 := fun a ↦ abs_le.mpr
  ⟨by linarith [(mem_minDegDomain_iff.mp hp).2.2 a |>.1],
   by linarith [(mem_minDegDomain_iff.mp hp).2.2 a |>.2]⟩

theorem abs_minDegPhaseField_le (ℓ k q : ℕ) (i : Fin ℓ) {p : ℝ × (Fin ℓ → ℝ)}
    (hp : p ∈ minDegDomain ℓ) : |minDegPhaseField ℓ k q i p| ≤ minDegPhaseBound ℓ k := by
  have hy := abs_snd_le_two_of_mem hp
  rw [minDegPhaseField_apply]; by_cases hiq : i.1 < q
  · simp only [hiq, ↓reduceIte, abs_zero]; linarith [one_le_minDegPhaseBound ℓ k]
  · simp only [hiq, ↓reduceIte]
    have hP1 := abs_minDegPhaseProb_le (ℓ := ℓ) (k := k) (q := q) (j := i.1) hy
    have hconst : |-(if i.1 = q then (1 : ℝ) else 0) +
        (if i.1 = q + 1 then (1 : ℝ) else 0)| ≤ 1 := by
      by_cases h1 : i.1 = q <;> by_cases h2 : i.1 = q + 1 <;> simp [h1, h2]
    have hP2 : |if q + 1 ≤ i.1 then minDegPhaseProb ℓ k q (i.1 - 1) p.2 else 0| ≤
        2 * (1 + 2 * (ℓ : ℝ)) ^ k := by
      by_cases h3 : q + 1 ≤ i.1 <;> simp only [h3, ↓reduceIte]
      exacts [abs_minDegPhaseProb_le hy, by rw [abs_zero]; positivity]
    have h1 := abs_add_le (-(if i.1 = q then (1 : ℝ) else 0) +
      (if i.1 = q + 1 then (1 : ℝ) else 0) - minDegPhaseProb ℓ k q i.1 p.2)
      (if q + 1 ≤ i.1 then minDegPhaseProb ℓ k q (i.1 - 1) p.2 else 0)
    have h2 := abs_sub (-(if i.1 = q then (1 : ℝ) else 0) + (if i.1 = q + 1 then (1 : ℝ) else 0))
      (minDegPhaseProb ℓ k q i.1 p.2)
    rw [minDegPhaseBound_def]; linarith

theorem lipschitzOnWith_minDegPhaseField (ℓ k q : ℕ) (i : Fin ℓ) :
    LipschitzOnWith (minDegPhaseLipConst ℓ k) (minDegPhaseField ℓ k q i) (minDegDomain ℓ) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  have hy₁ := abs_snd_le_two_of_mem hp₁; have hy₂ := abs_snd_le_two_of_mem hp₂
  rw [Real.dist_eq, minDegPhaseField_apply, minDegPhaseField_apply]; by_cases hiq : i.1 < q
  · simp only [hiq, ↓reduceIte, sub_self, abs_zero]; positivity
  · simp only [hiq, ↓reduceIte]
    let P := fun y : Fin ℓ → ℝ ↦ minDegPhaseProb ℓ k q i.1 y
    let Q := fun y : Fin ℓ → ℝ ↦ if q + 1 ≤ i.1 then minDegPhaseProb ℓ k q (i.1 - 1) y else 0
    have hP1 := abs_minDegPhaseProb_sub_le (ℓ := ℓ) (k := k) (q := q) (j := i.1) hy₁ hy₂
    have hP2 : |Q p₁.2 - Q p₂.2| ≤
        2 * (ℓ : ℝ) * (k : ℝ) * (1 + 2 * (ℓ : ℝ)) ^ (k - 1) * dist p₁.2 p₂.2 := by
      by_cases h3 : q + 1 ≤ i.1 <;> simp only [Q, h3, ↓reduceIte]
      exacts [abs_minDegPhaseProb_sub_le hy₁ hy₂, by rw [sub_self, abs_zero]; positivity]
    have hdist : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := by rw [Prod.dist_eq]; exact le_max_right _ _
    calc |((-(if i.1 = q then (1 : ℝ) else 0) + (if i.1 = q + 1 then (1 : ℝ) else 0) - P p₁.2 +
            Q p₁.2) -
          (-(if i.1 = q then (1 : ℝ) else 0) + (if i.1 = q + 1 then (1 : ℝ) else 0) - P p₂.2 +
            Q p₂.2))|
        = |-(P p₁.2 - P p₂.2) + (Q p₁.2 - Q p₂.2)| := by congr 1; ring
      _ ≤ |P p₁.2 - P p₂.2| + |Q p₁.2 - Q p₂.2| := (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ (minDegPhaseLipConst ℓ k : ℝ) * dist p₁.2 p₂.2 := by
          rw [minDegPhaseLipConst_coe]; linarith
      _ ≤ (minDegPhaseLipConst ℓ k : ℝ) * dist p₁ p₂ :=
          mul_le_mul_of_nonneg_left hdist (minDegPhaseLipConst ℓ k).2

end PhaseODEField

/-! ### Section 2: Recursive Phase Solutions, Invariants, and Threshold `c_{ℓ,k}` -/

section PhaseSolutions

private def IsValidPhaseInit (ℓ q : ℕ) (y₀ : Fin ℓ → ℝ) : Prop :=
  (∀ i : Fin ℓ, i.1 < q → y₀ i = 0) ∧ (∀ i : Fin ℓ, q ≤ i.1 → 0 ≤ y₀ i) ∧
  (∑ i : Fin ℓ, if q ≤ i.1 then y₀ i else 0) ≤ 1 ∧ (∀ hq : q < ℓ, 0 < y₀ ⟨q, hq⟩)

private lemma isValidPhaseInit_mem_domain {ℓ q : ℕ} {y₀ : Fin ℓ → ℝ}
    (hy₀ : IsValidPhaseInit ℓ q y₀) : (0, y₀) ∈ minDegDomain ℓ := by
  refine mem_minDegDomain_iff.mpr ⟨by norm_num, by positivity, fun i ↦ ?_⟩
  dsimp only; rcases lt_or_ge i.1 q with hi | hi
  · rw [hy₀.1 i hi]; norm_num
  · have hle : (if q ≤ i.1 then y₀ i else 0) ≤ ∑ a : Fin ℓ, if q ≤ a.1 then y₀ a else 0 :=
      Finset.single_le_sum (f := fun a : Fin ℓ ↦ if q ≤ a.1 then y₀ a else 0)
        (fun a _ ↦ by split_ifs with ha; exacts [hy₀.2.1 a ha, le_rfl]) (Finset.mem_univ i)
    simp only [hi, ↓reduceIte] at hle; exact ⟨by linarith [hy₀.2.1 i hi], by linarith [hy₀.2.2.1]⟩

private noncomputable def phaseSolRaw (ℓ k q : ℕ) (y₀ : Fin ℓ → ℝ) : ℝ × (ℝ → Fin ℓ → ℝ) := by
  classical
  exact if h : (0, y₀) ∈ minDegDomain ℓ then
    let hex := exists_maximal_ode_solution_of_lipschitzOnWith (isOpen_minDegDomain ℓ)
      (isBounded_minDegDomain ℓ) h (lipschitzOnWith_minDegPhaseField ℓ k q)
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  else (0, fun _ ↦ y₀)

private lemma phaseSolRaw_maximal {ℓ k q : ℕ} {y₀ : Fin ℓ → ℝ}
    (hy₀ : (0, y₀) ∈ minDegDomain ℓ) :
    IsMaximalODESystemSol (minDegPhaseField ℓ k q) (minDegDomain ℓ) y₀
      (phaseSolRaw ℓ k q y₀).1 (phaseSolRaw ℓ k q y₀).2 ∧
    (∀ s ∈ Set.Ioo 0 (phaseSolRaw ℓ k q y₀).1, ∀ i : Fin ℓ,
      HasDerivAt (fun u ↦ (phaseSolRaw ℓ k q y₀).2 u i)
        (minDegPhaseField ℓ k q i (s, (phaseSolRaw ℓ k q y₀).2 s)) s) := by
  classical
  have h := exists_maximal_ode_solution_of_lipschitzOnWith (isOpen_minDegDomain ℓ)
    (isBounded_minDegDomain ℓ) hy₀ (lipschitzOnWith_minDegPhaseField ℓ k q)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  simp only [phaseSolRaw, hy₀, ↓reduceDIte]; exact ⟨hspec.1, hspec.2.1⟩

private noncomputable def phaseDurRaw (ℓ k q : ℕ) (y₀ : Fin ℓ → ℝ) : ℝ := by
  classical
  exact if hq : q < ℓ then
    let sol := phaseSolRaw ℓ k q y₀
    if {s : ℝ | s ∈ Set.Ico 0 sol.1 ∧ sol.2 s ⟨q, hq⟩ ≤ 0}.Nonempty then
      sInf {s : ℝ | s ∈ Set.Ico 0 sol.1 ∧ sol.2 s ⟨q, hq⟩ ≤ 0}
    else 0
  else 0

private noncomputable def phaseNextInit (ℓ k q : ℕ) (y₀ : Fin ℓ → ℝ) : Fin ℓ → ℝ :=
  (phaseSolRaw ℓ k q y₀).2 (phaseDurRaw ℓ k q y₀)

/-- Recursively defined initial state `y^{(q)}(0)` of Phase `q` (`0 ≤ q ≤ ℓ`). -/
noncomputable def minDegPhaseInit (ℓ k : ℕ) : ℕ → Fin ℓ → ℝ
  | 0 => fun i ↦ if i.1 = 0 then 1 else 0
  | q + 1 => phaseNextInit ℓ k q (minDegPhaseInit ℓ k q)

/-- Maximal ODE solution `y^{(q)}` for Phase `q`. -/
noncomputable def minDegPhaseSol (ℓ k q : ℕ) : ℝ → Fin ℓ → ℝ :=
  (phaseSolRaw ℓ k q (minDegPhaseInit ℓ k q)).2

/-- Maximal domain-exit time of `minDegPhaseSol ℓ k q`. -/
noncomputable def minDegPhaseMaxTime (ℓ k q : ℕ) : ℝ :=
  (phaseSolRaw ℓ k q (minDegPhaseInit ℓ k q)).1

/-- Duration `Δx_q = x_q - x_{q-1}` of Phase `q` (`0` for `q ≥ ℓ`). -/
noncomputable def minDegPhaseDur (ℓ k q : ℕ) : ℝ :=
  phaseDurRaw ℓ k q (minDegPhaseInit ℓ k q)

/-- Cumulative exit time `x_q = ∑_{j ≤ q} Δx_j` at the end of Phase `q`. -/
noncomputable def minDegPhaseEnd (ℓ k : ℕ) : ℕ → ℝ
  | 0 => minDegPhaseDur ℓ k 0
  | q + 1 => minDegPhaseEnd ℓ k q + minDegPhaseDur ℓ k (q + 1)

/-- Cumulative start time `x_{q-1}` of Phase `q` (`0` for `q = 0`, `minDegPhaseEnd ℓ k (q-1)`). -/
noncomputable def minDegPhaseStart (ℓ k : ℕ) : ℕ → ℝ
  | 0 => 0
  | q + 1 => minDegPhaseEnd ℓ k q

/-- Optimal asymptotic threshold `c_{ℓ,k} = ∑_{q < ℓ} Δx_q` (`0` when `ℓ = 0`). -/
noncomputable def minDegThreshold (ℓ k : ℕ) : ℝ := ∑ q : Fin ℓ, minDegPhaseDur ℓ k q.1

theorem minDegThreshold_def (ℓ k : ℕ) :
    minDegThreshold ℓ k = ∑ q : Fin ℓ, minDegPhaseDur ℓ k q.1 := (rfl)

theorem minDegThreshold_zero (k : ℕ) : minDegThreshold 0 k = 0 := by simp [minDegThreshold_def]

theorem minDegPhaseInit_zero (ℓ k : ℕ) :
    minDegPhaseInit ℓ k 0 = fun i ↦ if i.1 = 0 then 1 else 0 := (rfl)

theorem minDegPhaseInit_succ (ℓ k q : ℕ) :
    minDegPhaseInit ℓ k (q + 1) = minDegPhaseSol ℓ k q (minDegPhaseDur ℓ k q) := (rfl)

theorem minDegPhaseStart_zero (ℓ k : ℕ) : minDegPhaseStart ℓ k 0 = 0 := (rfl)

theorem minDegPhaseStart_succ (ℓ k q : ℕ) :
    minDegPhaseStart ℓ k (q + 1) = minDegPhaseStart ℓ k q + minDegPhaseDur ℓ k q := by
  cases q <;> simp [minDegPhaseStart, minDegPhaseEnd]

theorem minDegPhaseStart_eq_sum (ℓ k q : ℕ) :
    minDegPhaseStart ℓ k q = ∑ j ∈ Finset.range q, minDegPhaseDur ℓ k j := by
  induction q with
  | zero => simp [minDegPhaseStart]
  | succ q ih => rw [minDegPhaseStart_succ, ih, Finset.sum_range_succ]

theorem minDegPhaseStart_self (ℓ k : ℕ) :
    minDegPhaseStart ℓ k ℓ = minDegThreshold ℓ k := by
  rw [minDegPhaseStart_eq_sum, minDegThreshold_def, Fin.sum_univ_eq_sum_range]

private lemma continuousOn_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (t : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_fin_Icc_q {ℓ : ℕ} (q : ℕ) (hq : q < ℓ) (f : Fin ℓ → ℝ) :
    (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ q then f a else 0) = f ⟨q, hq⟩ := by
  rw [Finset.sum_eq_single ⟨q, hq⟩
    (fun _ _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (le_antisymm h.2 h.1)) ha)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma sum_fin_Ico_q {ℓ : ℕ} (q : ℕ) (f : Fin ℓ → ℝ) :
    (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < q then f a else 0) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim

private lemma sum_fin_Icc_succ {ℓ : ℕ} {q m : ℕ} (hqm : q ≤ m) (hm1 : m + 1 < ℓ) (f : Fin ℓ → ℝ) :
    (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ m + 1 then f a else 0) =
      (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ m then f a else 0) + f ⟨m + 1, hm1⟩ := by
  have hsing : (∑ a : Fin ℓ, if a.1 = m + 1 then f a else 0) = f ⟨m + 1, hm1⟩ := by
    rw [Finset.sum_eq_single ⟨m + 1, hm1⟩
      (fun _ _ ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha (Fin.ext h)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  rw [← hsing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.1 = m + 1
  · simp [ha, show q ≤ m + 1 by omega, show ¬ m + 1 ≤ m by omega]
  · simp [ha, show a.1 ≤ m + 1 ↔ a.1 ≤ m by omega]

private lemma sum_fin_Ico_succ {ℓ : ℕ} (q m : ℕ) (f : Fin ℓ → ℝ) :
    (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < m + 1 then f a else 0) =
      ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ m then f a else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.lt_succ_iff]

private lemma minDegPhaseField_at_q {ℓ k q : ℕ} (hq : q < ℓ) (y : Fin ℓ → ℝ) :
    minDegPhaseField ℓ k q ⟨q, hq⟩ (0, y) = -2 + (1 - y ⟨q, hq⟩) ^ k := by
  rw [minDegPhaseField_apply]
  simp [show ¬ q + 1 ≤ q by omega, minDegPhaseProb_def, sum_fin_Ico_q, sum_fin_Icc_q q hq]; ring

private lemma sum_field_partial_eq {ℓ k q : ℕ} (y : Fin ℓ → ℝ) :
    ∀ j : ℕ, q ≤ j → j < ℓ →
      (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j then minDegPhaseField ℓ k q a (0, y) else 0) =
        (if j = q then -1 else 0) - minDegPhaseProb ℓ k q j y := by
  intro j hqj; induction j, hqj using Nat.le_induction with
  | base =>
    intro hq; rw [sum_fin_Icc_q q hq, minDegPhaseField_at_q hq, minDegPhaseProb_def,
      sum_fin_Ico_q, sum_fin_Icc_q q hq]; simp; ring
  | succ m hm ih =>
    intro hm1; rw [sum_fin_Icc_succ hm hm1, ih (by omega), minDegPhaseField_apply]
    simp only [show ¬ m + 1 < q by omega, ↓reduceIte, show m + 1 ≠ q by omega,
      show q + 1 ≤ m + 1 by omega, Nat.add_sub_cancel]
    by_cases hmq : m = q
    · subst hmq; simp; ring
    · simp only [hmq, show m + 1 ≠ q + 1 by omega, ↓reduceIte]; ring

private lemma exists_last_mem_of_continuousOn {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ContinuousOn f (Set.Icc 0 s)) {C : ℝ} (h0 : f 0 ≤ C) (hs_gt : C < f s) :
    ∃ s₀ ∈ Set.Ico 0 s, f s₀ ≤ C ∧ ∀ u ∈ Set.Ioo s₀ s, C < f u := by
  let S₀ : Set ℝ := Set.Icc 0 s ∩ f ⁻¹' Set.Iic C
  have hmem : sSup S₀ ∈ S₀ := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
    ⟨0, ⟨⟨le_rfl, hs⟩, h0⟩⟩ ⟨s, fun _ hx ↦ hx.1.2⟩
  refine ⟨sSup S₀, ⟨hmem.1.1, lt_of_le_of_ne hmem.1.2 fun heq ↦ ?_⟩, hmem.2, fun u hu ↦ ?_⟩
  · rw [heq] at hmem; exact absurd hmem.2 (not_le_of_gt hs_gt)
  · by_contra! hle
    exact absurd (le_csSup ⟨s, fun _ (hx : _ ∈ S₀) ↦ hx.1.2⟩
      ⟨⟨hmem.1.1.trans hu.1.le, hu.2.le⟩, hle⟩) (not_le_of_gt hu.1)

private lemma phase_sol_invariants_on_Icc {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    {y₀ : Fin ℓ → ℝ} (hy₀ : IsValidPhaseInit ℓ q y₀) {σ_max : ℝ} {y : ℝ → Fin ℓ → ℝ}
    (hmax : IsMaximalODESystemSol (minDegPhaseField ℓ k q) (minDegDomain ℓ) y₀ σ_max y)
    (hderivAt : ∀ s ∈ Set.Ioo 0 σ_max, ∀ i : Fin ℓ,
      HasDerivAt (fun u ↦ y u i) (minDegPhaseField ℓ k q i (s, y s)) s)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : T < σ_max) (hpos_q : ∀ s ∈ Set.Icc 0 T, 0 ≤ y s ⟨q, hq⟩) :
    (∀ s ∈ Set.Icc 0 T, ∀ i : Fin ℓ, i.1 < q → y s i = 0) ∧
    (∀ s ∈ Set.Icc 0 T, ∀ i : Fin ℓ, q ≤ i.1 → 0 ≤ y s i) ∧
    (∀ s ∈ Set.Icc 0 T, (∑ i : Fin ℓ, if q ≤ i.1 then y s i else 0) ≤ 1) ∧
    (∀ s ∈ Set.Icc 0 T, ∀ i : Fin ℓ, 0 ≤ y s i ∧ y s i ≤ 1) ∧
    AntitoneOn (fun u ↦ y u ⟨q, hq⟩ + u) (Set.Icc 0 T) := by
  obtain ⟨_, hy0_eq, hymem, hyderiv, _⟩ := isMaximalODESystemSol_iff.mp hmax
  have hcont_y : ContinuousOn y (Set.Ico 0 σ_max) :=
    continuousOn_pi.mpr fun j s hs ↦ (hyderiv s hs j).continuousWithinAt
  have hcont_i : ∀ i : Fin ℓ, ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      ContinuousOn (fun u ↦ y u i) (Set.Icc a b) := fun i a b ha hb ↦
    ((continuous_apply i).comp_continuousOn hcont_y).mono
      fun _ hu ↦ ⟨ha.trans hu.1, hu.2.trans_lt (hb.trans_lt hT)⟩
  have hderiv_ico : ∀ i : Fin ℓ, ∀ a b : ℝ, 0 ≤ a → b ≤ T → ∀ u ∈ Set.Ioo a b,
      HasDerivWithinAt (fun v ↦ y v i) (minDegPhaseField ℓ k q i (u, y u)) (Set.Ioo a b) u :=
    fun i a b ha hb u hu ↦
      (hderivAt u ⟨ha.trans_lt hu.1, hu.2.trans (hb.trans_lt hT)⟩ i).hasDerivWithinAt
  have hlt_q : ∀ s ∈ Set.Icc 0 T, ∀ i : Fin ℓ, i.1 < q → y s i = 0 := fun s hs i hiq ↦ by
    have hf0 : ∀ u ∈ Set.Ioo 0 T, minDegPhaseField ℓ k q i (u, y u) = 0 :=
      fun _ _ ↦ by simp [minDegPhaseField_apply, hiq]
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hcont_i i 0 T le_rfl le_rfl)
      (by rw [interior_Icc]; exact hderiv_ico i 0 T le_rfl le_rfl)
      (by rw [interior_Icc]; exact fun u hu ↦ (hf0 u hu).ge)
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hcont_i i 0 T le_rfl le_rfl)
      (by rw [interior_Icc]; exact hderiv_ico i 0 T le_rfl le_rfl)
      (by rw [interior_Icc]; exact fun u hu ↦ (hf0 u hu).le)
    have h0 : y 0 i = 0 := hy0_eq ▸ hy₀.1 i hiq
    exact le_antisymm ((ha ⟨le_rfl, hT0⟩ hs hs.1).trans_eq h0)
      (h0.symm.trans_le (hm ⟨le_rfl, hT0⟩ hs hs.1))
  have hq0_le1 : y 0 ⟨q, hq⟩ ≤ 1 := by
    rw [hy0_eq, ← sum_fin_Icc_q q hq y₀]
    exact (Finset.sum_le_sum fun a _ ↦ by
      by_cases h1 : q ≤ a.1 <;> by_cases h2 : a.1 ≤ q <;> simp [h1, h2, hy₀.2.1]).trans hy₀.2.2.1
  have hq_le1 : ∀ s ∈ Set.Icc 0 T, y s ⟨q, hq⟩ ≤ 1 := fun s hs ↦ by
    by_contra! hgt
    obtain ⟨s₀, hs₀, _, hs₀_gt⟩ :=
      exists_last_mem_of_continuousOn hs.1 (hcont_i ⟨q, hq⟩ 0 s le_rfl hs.2) hq0_le1 hgt
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ s)
      (hcont_i ⟨q, hq⟩ s₀ s hs₀.1 hs.2)
      (by rw [interior_Icc]; exact hderiv_ico ⟨q, hq⟩ s₀ s hs₀.1 hs.2) (by
        rw [interior_Icc]; intro u hu
        have hu_lt2 : y u ⟨q, hq⟩ < 2 := ((mem_minDegDomain_iff.mp
          (hymem u ⟨hs₀.1.trans hu.1.le, hu.2.trans (hs.2.trans_lt hT)⟩)).2.2 ⟨q, hq⟩).2
        have hpow : (1 - y u ⟨q, hq⟩) ^ k ≤ 1 := (le_abs_self _).trans <| by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith [hs₀_gt u hu]⟩)
        change minDegPhaseField ℓ k q ⟨q, hq⟩ (u, y u) ≤ 0
        rw [show minDegPhaseField ℓ k q ⟨q, hq⟩ (u, y u) =
          minDegPhaseField ℓ k q ⟨q, hq⟩ (0, y u) from rfl, minDegPhaseField_at_q hq]; linarith)
    linarith [hanti ⟨le_rfl, hs₀.2.le⟩ ⟨hs₀.2.le, le_rfl⟩ hs₀.2.le]
  have hind : ∀ m : ℕ, ∀ hm : q + m < ℓ,
      (∀ s ∈ Set.Icc 0 T, ∀ a : Fin ℓ, q ≤ a.1 → a.1 ≤ q + m → 0 ≤ y s a) ∧
      (∀ s ∈ Set.Icc 0 T, (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ q + m then y s a else 0) ≤ 1) := by
    intro m; induction m with
    | zero =>
      intro hm; refine ⟨fun s hs a hqa haq ↦ ?_, fun s hs ↦ ?_⟩
      · have hae : a = ⟨q, hm⟩ := Fin.ext (le_antisymm haq hqa); subst hae; exact hpos_q s hs
      · rw [show q + 0 = q by omega, sum_fin_Icc_q q hm (y s)]; exact hq_le1 s hs
    | succ m ih =>
      intro hm1; obtain ⟨ih_nn, ih_sum⟩ := ih (by omega)
      let j := q + m; have hj1 : j + 1 < ℓ := hm1
      have hnn_j1 : ∀ s ∈ Set.Icc 0 T, 0 ≤ y s ⟨j + 1, hj1⟩ := fun s hs ↦ by
        by_contra! hlt
        obtain ⟨s₀, hs₀, hs₀_le, hs₀_gt⟩ := exists_last_mem_of_continuousOn hs.1
          (hcont_i ⟨j + 1, hj1⟩ 0 s le_rfl hs.2).neg
          (show -(y 0 ⟨j + 1, hj1⟩) ≤ 0 by
            rw [hy0_eq]; exact neg_nonpos.mpr (hy₀.2.1 ⟨j + 1, hj1⟩ (by dsimp [j]; omega)))
          (show 0 < -y s ⟨j + 1, hj1⟩ by linarith)
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₀ s)
          (hcont_i ⟨j + 1, hj1⟩ s₀ s hs₀.1 hs.2)
          (by rw [interior_Icc]; exact hderiv_ico ⟨j + 1, hj1⟩ s₀ s hs₀.1 hs.2) (by
            rw [interior_Icc]; intro u hu
            have hu_T : u ∈ Set.Icc 0 T := ⟨hs₀.1.trans hu.1.le, hu.2.le.trans hs.2⟩
            change 0 ≤ minDegPhaseField ℓ k q ⟨j + 1, hj1⟩ (u, y u)
            rw [minDegPhaseField_apply]
            simp only [show ¬ j + 1 < q by omega, ↓reduceIte, show j + 1 ≠ q by omega,
              show q + 1 ≤ j + 1 by omega, Nat.add_sub_cancel]
            have hPj_nn : 0 ≤ minDegPhaseProb ℓ k q j (y u) := by
              rw [minDegPhaseProb_def]
              refine sub_nonneg.mpr (pow_le_pow_left₀ (by linarith [ih_sum u hu_T])
                (sub_le_sub_left (Finset.sum_le_sum fun a _ ↦ ?_) 1) k)
              by_cases h1 : q ≤ a.1 ∧ a.1 < j
              · simp [h1, h1.2.le]
              · split_ifs with h2; exacts [ih_nn u hu_T a h2.1 h2.2, le_rfl]
            have hPj1_np : minDegPhaseProb ℓ k q (j + 1) (y u) ≤ 0 := by
              rw [minDegPhaseProb_def, sum_fin_Ico_succ, sum_fin_Icc_succ (by omega : q ≤ j) hj1]
              have hu_le : y u ⟨j + 1, hj1⟩ ≤ 0 := by
                linarith [show 0 < -y u ⟨j + 1, hj1⟩ from hs₀_gt u hu]
              exact sub_nonpos.mpr (pow_le_pow_left₀ (by linarith [ih_sum u hu_T]) (by linarith) k)
            have hd_nn : 0 ≤ (if j + 1 = q + 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith)
        change -y s₀ ⟨j + 1, hj1⟩ ≤ 0 at hs₀_le
        linarith [hmono ⟨le_rfl, hs₀.2.le⟩ ⟨hs₀.2.le, le_rfl⟩ hs₀.2.le]
      have hsum_j1 : ∀ s ∈ Set.Icc 0 T,
          (∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j + 1 then y s a else 0) ≤ 1 := fun s hs ↦ by
        by_contra! hgt
        let Sfun : ℝ → ℝ := fun u ↦ ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j + 1 then y u a else 0
        have hScont : ∀ a b : ℝ, 0 ≤ a → b ≤ T → ContinuousOn Sfun (Set.Icc a b) := fun a b ha hb ↦
          continuousOn_sum_fin _ _ _ fun x _ ↦ by
            split_ifs; exacts [hcont_i x a b ha hb, continuousOn_const]
        have hS0 : Sfun 0 ≤ 1 := by
          dsimp only [Sfun]; rw [hy0_eq]
          exact (Finset.sum_le_sum fun a _ ↦ by
            by_cases h1 : q ≤ a.1 <;> by_cases h2 : a.1 ≤ j + 1 <;>
              simp [h1, h2, hy₀.2.1]).trans hy₀.2.2.1
        obtain ⟨s₀, hs₀, hs₀_le, hs₀_gt⟩ :=
          exists_last_mem_of_continuousOn hs.1 (hScont 0 s le_rfl hs.2) hS0 hgt
        let C : ℝ := (2 * (ℓ : ℝ)) ^ (k - 1)
        let g : ℝ → ℝ := fun u ↦ Real.exp (-C * u) * (Sfun u - 1)
        have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ s)
          ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((hScont s₀ s hs₀.1 hs.2).sub continuousOn_const))
          (by
            rw [interior_Icc]; intro u hu
            have hSder : HasDerivAt Sfun
                ((if j + 1 = q then (-1 : ℝ) else 0) - minDegPhaseProb ℓ k q (j + 1) (y u)) u :=
              (HasDerivAt.fun_sum (u := Finset.univ) (x := u)
                (A := fun a v ↦ if q ≤ a.1 ∧ a.1 ≤ j + 1 then y v a else 0)
                (A' := fun a ↦ if q ≤ a.1 ∧ a.1 ≤ j + 1 then
                  minDegPhaseField ℓ k q a (u, y u) else 0) fun a _ ↦ by
                split_ifs
                · exact hderivAt u ⟨hs₀.1.trans_lt hu.1, hu.2.trans (hs.2.trans_lt hT)⟩ a
                · exact hasDerivAt_const u (0 : ℝ)).congr_deriv
                (sum_field_partial_eq (y u) (j + 1) (by omega) hj1)
            have hexp : HasDerivAt (fun v ↦ Real.exp (-C * v)) (-C * Real.exp (-C * u)) u :=
              ((Real.hasDerivAt_exp (-C * u)).comp u
                ((hasDerivAt_id u).const_mul (-C))).congr_deriv (by ring)
            exact (hexp.mul (hSder.sub_const 1)).hasDerivWithinAt)
          (by
            rw [interior_Icc]; intro u hu
            have hu_T : u ∈ Set.Icc 0 T := ⟨hs₀.1.trans hu.1.le, hu.2.le.trans hs.2⟩
            have hu_mem := hymem u ⟨hu_T.1, hu_T.2.trans_lt hT⟩
            have hSu_bdd : Sfun u - 1 ≤ 2 * (ℓ : ℝ) := by
              have hle2 : Sfun u ≤ ∑ _a : Fin ℓ, (2 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
                split_ifs; exacts [((mem_minDegDomain_iff.mp hu_mem).2.2 a).2.le, by norm_num]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle2
              linarith
            have hSu_gt : 1 < Sfun u := hs₀_gt u hu
            have hpow_j1_le : (1 - Sfun u) ^ k ≤ C * (Sfun u - 1) := calc
              (1 - Sfun u) ^ k ≤ |1 - Sfun u| ^ k := (le_abs_self _).trans_eq (abs_pow _ _)
              _ = (Sfun u - 1) ^ (k - 1) * (Sfun u - 1) := by
                  rw [abs_of_neg (by linarith), neg_sub]
                  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
              _ ≤ C * (Sfun u - 1) := by gcongr; exact pow_le_pow_left₀ (by linarith) hSu_bdd _
            have hpow_j_nn :
                0 ≤ (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j then y u a else 0) ^ k :=
              pow_nonneg (by linarith [ih_sum u hu_T]) k
            have hfac : (-C * Real.exp (-C * u)) * (Sfun u - 1) + Real.exp (-C * u) *
                ((if j + 1 = q then (-1 : ℝ) else 0) - minDegPhaseProb ℓ k q (j + 1) (y u)) =
                Real.exp (-C * u) * (((1 - Sfun u) ^ k -
                  (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 ≤ j then y u a else 0) ^ k) -
                  C * (Sfun u - 1)) := by
              simp only [show j + 1 ≠ q by omega, ↓reduceIte, zero_sub, minDegPhaseProb_def, Sfun,
                sum_fin_Ico_succ]; ring
            rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
        have hg_le : g s ≤ g s₀ := hg_anti ⟨le_rfl, hs₀.2.le⟩ ⟨hs₀.2.le, le_rfl⟩ hs₀.2.le
        have hgs₀ : g s₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
        have hgs : 0 < g s := mul_pos (Real.exp_pos _) (by linarith)
        linarith
      exact ⟨fun s hs a hqa haq ↦ (lt_or_eq_of_le haq).elim
        (fun _ ↦ ih_nn s hs a hqa (by omega)) (fun heq ↦ by
          have hae : a = ⟨j + 1, hj1⟩ := Fin.ext heq; subst hae; exact hnn_j1 s hs), hsum_j1⟩
  have hge : ∀ s ∈ Set.Icc 0 T, ∀ i : Fin ℓ, q ≤ i.1 → 0 ≤ y s i := fun s hs i hi ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi; exact (hind m (by omega)).1 s hs i hi (by omega)
  have hsum_end : ∀ s ∈ Set.Icc 0 T, (∑ i : Fin ℓ, if q ≤ i.1 then y s i else 0) ≤ 1 :=
    fun s hs ↦ by
      have heq : (∑ i : Fin ℓ, if q ≤ i.1 then y s i else 0) =
          ∑ i : Fin ℓ, if q ≤ i.1 ∧ i.1 ≤ q + ((ℓ - 1) - q) then y s i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have := i.2; by_cases hi : q ≤ i.1 <;> simp [hi, show i.1 ≤ q + ((ℓ - 1) - q) by omega]
      exact heq ▸ (hind ((ℓ - 1) - q) (by omega)).2 s hs
  have hi_bd : ∀ s ∈ Set.Icc 0 T, ∀ i : Fin ℓ, 0 ≤ y s i ∧ y s i ≤ 1 := fun s hs i ↦ by
    rcases lt_or_ge i.1 q with hiq | hiq
    · rw [hlt_q s hs i hiq]; norm_num
    · have hle : (if q ≤ i.1 then y s i else 0) ≤ ∑ a : Fin ℓ, if q ≤ a.1 then y s a else 0 :=
        Finset.single_le_sum (f := fun a : Fin ℓ ↦ if q ≤ a.1 then y s a else 0)
          (fun a _ ↦ by split_ifs with ha; exacts [hge s hs a ha, le_rfl]) (Finset.mem_univ i)
      simp only [hiq, ↓reduceIte] at hle; exact ⟨hge s hs i hiq, hle.trans (hsum_end s hs)⟩
  have hanti : AntitoneOn (fun u ↦ y u ⟨q, hq⟩ + u) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((hcont_i ⟨q, hq⟩ 0 T le_rfl le_rfl).add continuousOn_id)
      (by rw [interior_Icc]; exact fun u hu ↦ ((hderivAt u ⟨hu.1, hu.2.trans hT⟩ ⟨q, hq⟩).add
        (hasDerivAt_id u)).hasDerivWithinAt)
      (by rw [interior_Icc]; intro u hu
          have h01 := hi_bd u ⟨hu.1.le, hu.2.le⟩ ⟨q, hq⟩
          have hpow : (1 - y u ⟨q, hq⟩) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          change minDegPhaseField ℓ k q ⟨q, hq⟩ (u, y u) + 1 ≤ 0
          rw [show minDegPhaseField ℓ k q ⟨q, hq⟩ (u, y u) =
            minDegPhaseField ℓ k q ⟨q, hq⟩ (0, y u) from rfl, minDegPhaseField_at_q hq]; linarith)
  exact ⟨hlt_q, hge, hsum_end, hi_bd, hanti⟩

private lemma single_phase_ode_props {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    {y₀ : Fin ℓ → ℝ} (hy₀ : IsValidPhaseInit ℓ q y₀) :
    let sol := phaseSolRaw ℓ k q y₀
    let Δx := phaseDurRaw ℓ k q y₀
    IsMaximalODESystemSol (minDegPhaseField ℓ k q) (minDegDomain ℓ) y₀ sol.1 sol.2 ∧
    (∀ s ∈ Set.Ioo 0 sol.1, ∀ i : Fin ℓ,
      HasDerivAt (fun u ↦ sol.2 u i) (minDegPhaseField ℓ k q i (s, sol.2 s)) s) ∧
    0 < Δx ∧ Δx ≤ 1 ∧ Δx < sol.1 ∧
    (∀ s ∈ Set.Ico 0 Δx, 0 < sol.2 s ⟨q, hq⟩) ∧ sol.2 Δx ⟨q, hq⟩ = 0 ∧
    (∀ s ∈ Set.Icc 0 Δx, Δx - s ≤ sol.2 s ⟨q, hq⟩) ∧
    (∀ s ∈ Set.Icc 0 Δx, (∀ i : Fin ℓ, i.1 < q → sol.2 s i = 0) ∧
      (∀ i : Fin ℓ, q ≤ i.1 → 0 ≤ sol.2 s i) ∧
      (∑ i : Fin ℓ, if q ≤ i.1 then sol.2 s i else 0) ≤ 1 ∧ (s, sol.2 s) ∈ minDegDomain ℓ ∧
      (1 / 2 : ℝ) ≤ Metric.infDist (s, sol.2 s) (frontier (minDegDomain ℓ))) ∧
    IsValidPhaseInit ℓ (q + 1) (sol.2 Δx) := by
  dsimp only
  obtain ⟨hmax, hderivAt⟩ := phaseSolRaw_maximal (k := k) (q := q) (isValidPhaseInit_mem_domain hy₀)
  obtain ⟨hσ_pos, hy0_eq, hymem, hyderiv, htend⟩ := isMaximalODESystemSol_iff.mp hmax
  set σ_max := (phaseSolRaw ℓ k q y₀).1; set y := (phaseSolRaw ℓ k q y₀).2
  have hcont_q : ContinuousOn (fun s ↦ y s ⟨q, hq⟩) (Set.Ico 0 σ_max) :=
    continuousOn_pi.mp (continuousOn_pi.mpr fun i s hs ↦
      (hyderiv s hs i).continuousWithinAt) ⟨q, hq⟩
  have hq0_le1 : y₀ ⟨q, hq⟩ ≤ 1 := by
    rw [← sum_fin_Icc_q q hq y₀]
    exact (Finset.sum_le_sum fun a _ ↦ by
      by_cases h1 : q ≤ a.1 <;> by_cases h2 : a.1 ≤ q <;> simp [h1, h2, hy₀.2.1]).trans hy₀.2.2.1
  let Z : Set ℝ := {s : ℝ | s ∈ Set.Ico 0 σ_max ∧ y s ⟨q, hq⟩ ≤ 0}
  have hZ_ne : Z.Nonempty := by
    by_contra! hZ_empty
    have hpos_all : ∀ s ∈ Set.Ico 0 σ_max, 0 < y s ⟨q, hq⟩ :=
      fun s hs ↦ lt_of_not_ge fun hle ↦ Set.notMem_empty s (hZ_empty ▸ ⟨hs, hle⟩)
    have hinv : ∀ s ∈ Set.Ico 0 σ_max,
        (∀ i : Fin ℓ, 0 ≤ y s i ∧ y s i ≤ 1) ∧ y s ⟨q, hq⟩ + s ≤ 1 := fun s hs ↦ by
      obtain ⟨_, _, _, hi_bd, hanti⟩ := phase_sol_invariants_on_Icc hk hq hy₀ hmax hderivAt hs.1
        hs.2 fun _ hu ↦ (hpos_all _ ⟨hu.1, hu.2.trans_lt hs.2⟩).le
      have hle : y s ⟨q, hq⟩ + s ≤ y 0 ⟨q, hq⟩ + 0 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      rw [add_zero, hy0_eq] at hle
      exact ⟨hi_bd s ⟨hs.1, le_rfl⟩, hle.trans hq0_le1⟩
    have hσ_le1 : σ_max ≤ 1 := by
      by_contra! hgt; linarith [(hinv 1 ⟨zero_le_one, hgt⟩).2, hpos_all 1 ⟨zero_le_one, hgt⟩]
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    obtain ⟨s, hs1, hs2⟩ := ((htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (Ioo_mem_nhdsLT hσ_pos)).exists
    exact absurd (le_infDist_frontier_minDegDomain (by norm_num) (by linarith [hs2.1])
      (by linarith [hs2.2.le.trans hσ_le1]) fun i ↦
        ⟨by linarith [(hinv s ⟨hs2.1.le, hs2.2⟩).1 i |>.1],
         by linarith [(hinv s ⟨hs2.1.le, hs2.2⟩).1 i |>.2]⟩) (not_le_of_gt hs1)
  have hΔx_eq : phaseDurRaw ℓ k q y₀ = sInf Z := by
    simp only [phaseDurRaw, hq, ↓reduceDIte, hZ_ne, ↓reduceIte, σ_max, y, Z]
  set Δx := phaseDurRaw ℓ k q y₀; obtain ⟨s₁, hs₁Z⟩ := hZ_ne
  let Z₁ : Set ℝ := Set.Icc 0 s₁ ∩ (fun u ↦ y u ⟨q, hq⟩) ⁻¹' Set.Iic 0
  have hZ₁_mem : sInf Z₁ ∈ Z₁ :=
    ((hcont_q.mono fun _ (hx : _ ∈ Set.Icc 0 s₁) ↦
      ⟨hx.1, hx.2.trans_lt hs₁Z.1.2⟩).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic).csInf_mem ⟨s₁, ⟨⟨hs₁Z.1.1, le_rfl⟩, hs₁Z.2⟩⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
  have hsInf_eq : sInf Z = sInf Z₁ := le_antisymm
    (le_csInf ⟨s₁, ⟨⟨hs₁Z.1.1, le_rfl⟩, hs₁Z.2⟩⟩ fun s hs ↦
      csInf_le ⟨0, fun _ (hx : _ ∈ Z) ↦ hx.1.1⟩ ⟨⟨hs.1.1, hs.1.2.trans_lt hs₁Z.1.2⟩, hs.2⟩)
    (le_csInf ⟨s₁, hs₁Z⟩ fun s hs ↦ (le_or_gt s s₁).elim
      (fun hle ↦ csInf_le ⟨0, fun _ (hx : _ ∈ Z₁) ↦ hx.1.1⟩ ⟨⟨hs.1.1, hle⟩, hs.2⟩)
      (fun hgt ↦ (csInf_le ⟨0, fun _ (hx : _ ∈ Z₁) ↦ hx.1.1⟩
        ⟨⟨hs₁Z.1.1, le_rfl⟩, hs₁Z.2⟩).trans hgt.le))
  have hΔx_mem : Δx ∈ Z := by
    rw [hΔx_eq, hsInf_eq]; exact ⟨⟨hZ₁_mem.1.1, hZ₁_mem.1.2.trans_lt hs₁Z.1.2⟩, hZ₁_mem.2⟩
  have hΔx_lt : Δx < σ_max := hΔx_mem.1.2
  have hpos_ico : ∀ s ∈ Set.Ico 0 Δx, 0 < y s ⟨q, hq⟩ := fun s hs ↦ by
    by_contra! hle
    exact absurd (hΔx_eq ▸ csInf_le ⟨0, fun _ (hx : _ ∈ Z) ↦ hx.1.1⟩
      ⟨⟨hs.1, hs.2.trans hΔx_lt⟩, hle⟩) (not_le_of_gt hs.2)
  have hΔx_pos : 0 < Δx := hΔx_mem.1.1.eq_or_lt.elim
    (fun h0 ↦ absurd (hy₀.2.2.2 hq)
      (not_lt_of_ge <| by have := hΔx_mem.2; rwa [← h0, hy0_eq] at this)) id
  have hy_Δx_eq0 : y Δx ⟨q, hq⟩ = 0 := le_antisymm hΔx_mem.2
    (ge_of_tendsto ((hcont_q Δx hΔx_mem.1).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hΔx_pos)
        fun _ hu ↦ ⟨hu.1.le, hu.2.trans hΔx_lt⟩)).tendsto
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hΔx_pos)
        fun _ hu ↦ (hpos_ico _ ⟨hu.1.le, hu.2⟩).le))
  obtain ⟨hinv_lt, hinv_ge, hsum_q_to_end, hi_bd, hanti_plus⟩ :=
    phase_sol_invariants_on_Icc hk hq hy₀ hmax hderivAt hΔx_pos.le hΔx_lt fun s hs ↦
      hs.2.eq_or_lt.elim (fun heq ↦ heq ▸ hy_Δx_eq0.ge) fun hlt ↦ (hpos_ico s ⟨hs.1, hlt⟩).le
  have hΔx_le1 : Δx ≤ 1 := by
    have hle : y Δx ⟨q, hq⟩ + Δx ≤ y 0 ⟨q, hq⟩ + 0 :=
      hanti_plus ⟨le_rfl, hΔx_pos.le⟩ ⟨hΔx_pos.le, le_rfl⟩ hΔx_pos.le
    rw [hy_Δx_eq0, zero_add, add_zero, hy0_eq] at hle; exact hle.trans hq0_le1
  have hΔx_sub_le : ∀ s ∈ Set.Icc 0 Δx, Δx - s ≤ y s ⟨q, hq⟩ := fun s hs ↦ by
    have hle : y Δx ⟨q, hq⟩ + Δx ≤ y s ⟨q, hq⟩ + s := hanti_plus hs ⟨hΔx_pos.le, le_rfl⟩ hs.2
    rw [hy_Δx_eq0, zero_add] at hle; linarith
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hdom_info : ∀ s ∈ Set.Icc 0 Δx,
      (∀ i : Fin ℓ, i.1 < q → y s i = 0) ∧ (∀ i : Fin ℓ, q ≤ i.1 → 0 ≤ y s i) ∧
      (∑ i : Fin ℓ, if q ≤ i.1 then y s i else 0) ≤ 1 ∧ (s, y s) ∈ minDegDomain ℓ ∧
      (1 / 2 : ℝ) ≤ Metric.infDist (s, y s) (frontier (minDegDomain ℓ)) := fun s hs ↦
    ⟨hinv_lt s hs, hinv_ge s hs, hsum_q_to_end s hs, hymem s ⟨hs.1, hs.2.trans_lt hΔx_lt⟩,
      le_infDist_frontier_minDegDomain (by norm_num) (by linarith [hs.1])
        (by linarith [hs.2, hΔx_le1, hℓ1])
        fun i ↦ ⟨by linarith [(hi_bd s hs i).1], by linarith [(hi_bd s hs i).2]⟩⟩
  have hnext_pos : ∀ hq1 : q + 1 < ℓ, 0 < y Δx ⟨q + 1, hq1⟩ := fun hq1 ↦
    (hinv_ge Δx ⟨hΔx_pos.le, le_rfl⟩ ⟨q + 1, hq1⟩ (by simp)).eq_or_lt.elim (fun heq0 ↦ by
      exfalso
      have hfield_ge1 : 1 ≤ minDegPhaseField ℓ k q ⟨q + 1, hq1⟩ (Δx, y Δx) := by
        rw [minDegPhaseField_apply]
        simp only [show ¬ q + 1 < q by omega, ↓reduceIte, show q + 1 ≠ q by omega, le_rfl,
          Nat.add_sub_cancel]
        have hP_q1 : minDegPhaseProb ℓ k q (q + 1) (y Δx) = 0 := by
          rw [minDegPhaseProb_def, sum_fin_Ico_succ, sum_fin_Icc_succ le_rfl hq1, ← heq0,
            add_zero, sub_self]
        have hP_q : minDegPhaseProb ℓ k q q (y Δx) = 0 := by
          rw [minDegPhaseProb_def, sum_fin_Ico_q, sum_fin_Icc_q q hq, hy_Δx_eq0, sub_zero, sub_self]
        linarith
      obtain ⟨u, hu1, hu2⟩ := (((hasDerivAt_iff_tendsto_slope_left_right.mp
        (hderivAt Δx ⟨hΔx_pos, hΔx_lt⟩ ⟨q + 1, hq1⟩)).1.eventually
        (lt_mem_nhds (by linarith : (0 : ℝ) < minDegPhaseField ℓ k q ⟨q + 1, hq1⟩ (Δx, y Δx)))).and
        (Ioo_mem_nhdsLT hΔx_pos)).exists
      rw [slope_def_field, ← heq0, sub_zero] at hu1
      have hmul := mul_lt_mul_of_neg_right hu1 (show u - Δx < 0 by linarith [hu2.2])
      rw [div_mul_cancel₀ _ (by linarith [hu2.2])] at hmul
      nlinarith [hinv_ge u ⟨hu2.1.le, hu2.2.le⟩ ⟨q + 1, hq1⟩ (by simp)]) id
  have hnext_valid : IsValidPhaseInit ℓ (q + 1) (y Δx) :=
    ⟨fun i hi ↦ (Nat.lt_succ_iff.mp hi).lt_or_eq.elim (hinv_lt Δx ⟨hΔx_pos.le, le_rfl⟩ i)
        fun heq ↦ by have hie : i = ⟨q, hq⟩ := Fin.ext heq; subst hie; exact hy_Δx_eq0,
      fun i hi ↦ hinv_ge Δx ⟨hΔx_pos.le, le_rfl⟩ i (by omega),
      (Finset.sum_le_sum fun a _ ↦ by
        by_cases h1 : q + 1 ≤ a.1
        · simp [h1, show q ≤ a.1 by omega]
        · by_cases h2 : q ≤ a.1
          · simp [h1, h2, hinv_ge Δx ⟨hΔx_pos.le, le_rfl⟩ a h2]
          · simp [h1, h2]).trans (hsum_q_to_end Δx ⟨hΔx_pos.le, le_rfl⟩), hnext_pos⟩
  exact ⟨hmax, hderivAt, hΔx_pos, hΔx_le1, hΔx_lt, hpos_ico, hy_Δx_eq0, hΔx_sub_le,
    hdom_info, hnext_valid⟩

private lemma minDegPhaseInit_valid (ℓ k : ℕ) (hk : 1 ≤ k) :
    ∀ q : ℕ, q ≤ ℓ → IsValidPhaseInit ℓ q (minDegPhaseInit ℓ k q) := by
  intro q; induction q with
  | zero =>
    intro _; refine ⟨fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun i _ ↦ by dsimp [minDegPhaseInit]; split_ifs <;> norm_num, ?_,
      fun h0 ↦ by dsimp [minDegPhaseInit]; norm_num⟩
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ; · simp
    dsimp only [minDegPhaseInit]
    rw [Finset.sum_eq_single ⟨0, hℓ⟩
      (fun a _ ha ↦ by simp [show a.1 ≠ 0 from fun h ↦ ha (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  | succ q ih =>
    intro hq1; exact (single_phase_ode_props hk (by omega) (ih (by omega))).2.2.2.2.2.2.2.2.2

theorem minDegPhase_ode_props {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ) :
    IsMaximalODESystemSol (minDegPhaseField ℓ k q) (minDegDomain ℓ)
      (minDegPhaseInit ℓ k q) (minDegPhaseMaxTime ℓ k q) (minDegPhaseSol ℓ k q) ∧
    0 < minDegPhaseDur ℓ k q ∧ minDegPhaseDur ℓ k q ≤ 1 ∧
    minDegPhaseDur ℓ k q < minDegPhaseMaxTime ℓ k q ∧
    (∀ s ∈ Set.Ico 0 (minDegPhaseDur ℓ k q), 0 < minDegPhaseSol ℓ k q s ⟨q, hq⟩) ∧
    minDegPhaseSol ℓ k q (minDegPhaseDur ℓ k q) ⟨q, hq⟩ = 0 ∧
    (∀ s ∈ Set.Icc 0 (minDegPhaseDur ℓ k q),
      minDegPhaseDur ℓ k q - s ≤ minDegPhaseSol ℓ k q s ⟨q, hq⟩) ∧
    (∀ s ∈ Set.Icc 0 (minDegPhaseDur ℓ k q),
      (∀ i : Fin ℓ, i.1 < q → minDegPhaseSol ℓ k q s i = 0) ∧
      (∀ i : Fin ℓ, q ≤ i.1 → 0 ≤ minDegPhaseSol ℓ k q s i) ∧
      (∑ i : Fin ℓ, if q ≤ i.1 then minDegPhaseSol ℓ k q s i else 0) ≤ 1 ∧
      (s, minDegPhaseSol ℓ k q s) ∈ minDegDomain ℓ ∧
      (1 / 2 : ℝ) ≤ Metric.infDist (s, minDegPhaseSol ℓ k q s) (frontier (minDegDomain ℓ))) := by
  have h := single_phase_ode_props hk hq (minDegPhaseInit_valid ℓ k hk q hq.le)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem minDegThreshold_nonneg (ℓ k : ℕ) (hk : 1 ≤ k) : 0 ≤ minDegThreshold ℓ k := by
  rw [minDegThreshold_def]
  exact Finset.sum_nonneg fun q _ ↦
    (single_phase_ode_props hk q.2 (minDegPhaseInit_valid ℓ k hk q.1 q.2.le)).2.2.1.le

end PhaseSolutions

/-! ### Section 3: Closed-Form Benchmarks (`Table 1` and `main.tex:540`) -/

section Benchmarks

private lemma phaseDur_eq_of_sol {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ) {σ₀ : ℝ}
    {z : ℝ → Fin ℓ → ℝ} (hz : IsODESystemSolOn (minDegPhaseField ℓ k q) (minDegDomain ℓ)
      (minDegPhaseInit ℓ k q) σ₀ z)
    (hσ₀_pos : 0 < σ₀) (hpos : ∀ s ∈ Set.Ico 0 σ₀, 0 < z s ⟨q, hq⟩)
    (hzero : z σ₀ ⟨q, hq⟩ = 0) (hmem : (σ₀, z σ₀) ∈ minDegDomain ℓ) :
    minDegPhaseDur ℓ k q = σ₀ ∧ minDegPhaseInit ℓ k (q + 1) = z σ₀ := by
  classical
  have hy₀ := isValidPhaseInit_mem_domain (minDegPhaseInit_valid ℓ k hk q hq.le)
  obtain ⟨σ_max, y, _, _, _, _, huniq_on, huniq_max⟩ := exists_maximal_ode_solution
    (isOpen_minDegDomain ℓ) (isBounded_minDegDomain ℓ) hy₀
    (fun i _ _ ↦ ⟨minDegPhaseLipConst ℓ k, minDegDomain ℓ, self_mem_nhdsWithin,
      lipschitzOnWith_minDegPhaseField ℓ k q i⟩)
  obtain ⟨hσ_eq, heq_max⟩ := huniq_max (minDegPhaseMaxTime ℓ k q) (minDegPhaseSol ℓ k q)
    (phaseSolRaw_maximal (k := k) (q := q) hy₀).1
  obtain ⟨hσ₀_le, heq_z⟩ := huniq_on σ₀ z hz
  have heq : Set.EqOn z (minDegPhaseSol ℓ k q) (Set.Ico 0 σ₀) := fun s hs ↦
    (heq_z hs).trans (heq_max ⟨hs.1, hs.2.trans_le (hσ_eq ▸ hσ₀_le)⟩).symm
  have hprops := single_phase_ode_props hk hq (minDegPhaseInit_valid ℓ k hk q hq.le)
  obtain ⟨_, _, _, hyderiv, htend⟩ := isMaximalODESystemSol_iff.mp hprops.1
  obtain ⟨_, _, hzcont, _, _⟩ := isODESystemSolOn_iff.mp hz
  set Δx := minDegPhaseDur ℓ k q; set ym := minDegPhaseSol ℓ k q
  have hcont_z_lt : ContinuousWithinAt z (Set.Iio σ₀) σ₀ :=
    (hzcont σ₀ ⟨hσ₀_pos.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hσ₀_pos) fun _ hu ↦ ⟨hu.1.le, hu.2.le⟩)
  have hlt_max : σ₀ < minDegPhaseMaxTime ℓ k q := by
    by_contra! hle
    have hσ_eq' : σ₀ = minDegPhaseMaxTime ℓ k q := le_antisymm (hσ_eq ▸ hσ₀_le) hle
    have hdist_pos : 0 < Metric.infDist (σ₀, z σ₀) (frontier (minDegDomain ℓ)) := by
      rw [← infDist_compl_eq_infDist_frontier_of_isBounded (isBounded_minDegDomain ℓ) hmem]
      exact (Metric.infDist_pos_iff_notMem_closure
        (compl_nonempty_of_isBounded (isBounded_minDegDomain ℓ))).mp
        (by rw [(isOpen_minDegDomain ℓ).isClosed_compl.closure_eq]; exact not_not.mpr hmem)
    have htend_z : Tendsto (fun s ↦ Metric.infDist (s, z s) (frontier (minDegDomain ℓ)))
        (𝓝[<] σ₀) (nhds 0) := by
      have ht' : Tendsto (fun s ↦ Metric.infDist (s, ym s) (frontier (minDegDomain ℓ)))
          (𝓝[<] σ₀) (nhds 0) := hσ_eq' ▸ htend
      exact ht'.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hσ₀_pos)
        fun _ hs ↦ by dsimp only; rw [heq ⟨hs.1.le, hs.2⟩])
    have hcont_inf := (Metric.continuous_infDist_pt
      (frontier (minDegDomain ℓ))).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk hcont_z_lt)
    linarith [tendsto_nhds_unique
      (by simpa only [Function.comp_def, id_eq] using hcont_inf.tendsto) htend_z]
  have hy_σ : ym σ₀ = z σ₀ := by
    have ht1 : Tendsto ym (𝓝[<] σ₀) (nhds (ym σ₀)) :=
      (((continuousOn_pi.mpr fun i s hs ↦ (hyderiv s hs i).continuousWithinAt)
        σ₀ ⟨hσ₀_pos.le, hlt_max⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hσ₀_pos)
          fun _ hu ↦ ⟨hu.1.le, hu.2.trans hlt_max⟩)).tendsto
    have ht2 : Tendsto z (𝓝[<] σ₀) (nhds (ym σ₀)) :=
      ht1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hσ₀_pos)
        fun _ hu ↦ (heq ⟨hu.1.le, hu.2⟩).symm)
    exact tendsto_nhds_unique ht2 hcont_z_lt.tendsto
  have hΔx_eq : Δx = σ₀ := le_antisymm
    (by
      by_contra! hgt
      have hpos_y : 0 < minDegPhaseSol ℓ k q σ₀ ⟨q, hq⟩ := hprops.2.2.2.2.2.1 σ₀ ⟨hσ₀_pos.le, hgt⟩
      change 0 < ym σ₀ ⟨q, hq⟩ at hpos_y; rw [hy_σ, hzero] at hpos_y; exact lt_irrefl 0 hpos_y)
    (by
      by_contra! hlt
      have hpos_z : 0 < z Δx ⟨q, hq⟩ := hpos Δx ⟨hprops.2.2.1.le, hlt⟩
      have heq_q : z Δx ⟨q, hq⟩ = minDegPhaseSol ℓ k q Δx ⟨q, hq⟩ :=
        congrFun (heq ⟨hprops.2.2.1.le, hlt⟩) ⟨q, hq⟩
      have hzero_y : minDegPhaseSol ℓ k q Δx ⟨q, hq⟩ = 0 := hprops.2.2.2.2.2.2.1
      rw [heq_q, hzero_y] at hpos_z; exact lt_irrefl 0 hpos_z)
  exact ⟨hΔx_eq, by change ym Δx = z σ₀; rw [hΔx_eq, hy_σ]⟩

private lemma exp_neg_inv_bounds {c s : ℝ} (hc : 1 < c) (hs : s ∈ Set.Ico 0 (Real.log c)) :
    c⁻¹ ≤ Real.exp (-s) ∧ Real.exp (-s) ≤ 1 :=
  ⟨by rw [Real.exp_neg, ← Real.exp_log (by linarith : 0 < c)]
      exact inv_anti₀ (Real.exp_pos s) (Real.exp_le_exp.mpr hs.2.le),
   Real.exp_le_one_iff.mpr (by linarith [hs.1])⟩

private lemma phaseDur_k1_last (q : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinit : minDegPhaseInit (q + 1) 1 q = fun i ↦ if i.1 = q then c else 0) :
    minDegPhaseDur (q + 1) 1 q = Real.log (1 + c) := by
  let σ := Real.log (1 + c)
  have hσ_pos : 0 < σ := Real.log_pos (by linarith)
  have hσ_lt1 : σ < 1 := by
    dsimp only [σ]; rw [Real.log_lt_iff_lt_exp (by linarith)]; linarith [Real.exp_one_gt_two]
  let z : ℝ → Fin (q + 1) → ℝ := fun s i ↦ if i.1 = q then (1 + c) * Real.exp (-s) - 1 else 0
  have hz : IsODESystemSolOn (minDegPhaseField (q + 1) 1 q) (minDegDomain (q + 1))
      (minDegPhaseInit (q + 1) 1 q) σ z := isODESystemSolOn_iff.mpr
    ⟨hσ_pos.le, by rw [hinit]; funext i; dsimp only [z]; split_ifs <;> simp,
      continuousOn_pi.mpr fun i ↦ by
        dsimp only [z]; split_ifs
        · exact ((continuous_const.mul (continuous_exp.comp continuous_neg)).sub
            continuous_const).continuousOn
        · exact continuousOn_const,
      fun s hs ↦ mem_minDegDomain_iff.mpr ⟨by linarith [hs.1], by push_cast; linarith [hs.2],
        fun i ↦ by
          obtain ⟨h1, _⟩ := exp_neg_inv_bounds (by linarith : (1 : ℝ) < 1 + c) hs
          dsimp only [z]; split_ifs
          · have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + c)
            rw [mul_inv_cancel₀ (by linarith)] at ha; exact ⟨by linarith, by nlinarith⟩
          · norm_num⟩,
      fun s _ i ↦ by
        by_cases hiq : i.1 = q
        · have hi_eq : i = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext hiq; subst hi_eq
          have hd : HasDerivAt (fun u ↦ z u ⟨q, Nat.lt_succ_self q⟩)
              (-(1 + c) * Real.exp (-s)) s := by
            have he := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
            simpa [z] using ((he.const_mul (1 + c)).sub_const 1).congr_deriv
              (by change (1 + c) * (Real.exp (-s) * -1) = _; ring)
          have hf : minDegPhaseField (q + 1) 1 q ⟨q, Nat.lt_succ_self q⟩ (s, z s) =
              -(1 + c) * Real.exp (-s) := by
            rw [show minDegPhaseField (q + 1) 1 q ⟨q, Nat.lt_succ_self q⟩ (s, z s) =
                minDegPhaseField (q + 1) 1 q ⟨q, Nat.lt_succ_self q⟩ (0, z s) from rfl,
              minDegPhaseField_at_q (Nat.lt_succ_self q)]; simp [z]; ring
          rw [hf]; exact hd.hasDerivWithinAt
        · simp [z, hiq, minDegPhaseField_apply, show i.1 < q by omega, hasDerivWithinAt_const]⟩
  exact (phaseDur_eq_of_sol (ℓ := q + 1) (k := 1) (q := q) le_rfl (Nat.lt_succ_self q) hz hσ_pos
    (fun s hs ↦ by
      have hlt : Real.exp s < 1 + c := by
        rw [← Real.exp_log (by linarith : 0 < 1 + c)]; exact Real.exp_lt_exp.mpr hs.2
      have hmul :=
        mul_lt_mul_of_pos_left (inv_strictAnti₀ (Real.exp_pos s) hlt) (by linarith : 0 < 1 + c)
      rw [mul_inv_cancel₀ (by linarith)] at hmul
      dsimp only [z]; simp only [↓reduceIte]; rw [Real.exp_neg]; linarith)
    (by dsimp only [z, σ]; simp only [↓reduceIte]
        rw [Real.exp_neg, Real.exp_log (by linarith), mul_inv_cancel₀ (by linarith), sub_self])
    (mem_minDegDomain_iff.mpr ⟨by linarith, by push_cast; linarith, fun i ↦ by
      dsimp only [z, σ]; split_ifs
      · rw [Real.exp_neg, Real.exp_log (by linarith), mul_inv_cancel₀ (by linarith)]; norm_num
      · norm_num⟩)).1

/-- Exact closed-form benchmark for `ℓ = 1, k = 1`: `minDegThreshold 1 1 = Real.log 2`. -/
theorem minDegThreshold_one_one : minDegThreshold 1 1 = Real.log 2 := by
  have hinit : minDegPhaseInit 1 1 0 = fun i : Fin 1 ↦ if i.1 = 0 then (1 : ℝ) else 0 := rfl
  rw [minDegThreshold_def, Fin.sum_univ_one]
  simpa only [Fin.val_zero, one_add_one_eq_two] using phaseDur_k1_last 0 one_pos le_rfl hinit

/-- Exact closed-form benchmark for `ℓ = 2, k = 1`:
`minDegThreshold 2 1 = Real.log 2 + Real.log (1 + Real.log 2)`. -/
theorem minDegThreshold_two_one :
    minDegThreshold 2 1 = Real.log 2 + Real.log (1 + Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact Real.exp_one_gt_two
  let z₀ : ℝ → Fin 2 → ℝ := fun s i ↦
    if i.1 = 0 then 2 * Real.exp (-s) - 1 else 2 * s * Real.exp (-s)
  have hexp2 : Real.exp (-Real.log 2) = 2⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hz₀ : IsODESystemSolOn (minDegPhaseField 2 1 0) (minDegDomain 2)
      (minDegPhaseInit 2 1 0) (Real.log 2) z₀ := isODESystemSolOn_iff.mpr
    ⟨hlog2_pos.le, funext fun i ↦ by fin_cases i <;> simp [z₀, minDegPhaseInit]; norm_num,
      continuousOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact ((continuous_const.mul (continuous_exp.comp continuous_neg)).sub
            continuous_const).continuousOn
        · exact ((continuous_const.mul continuous_id).mul
            (continuous_exp.comp continuous_neg)).continuousOn,
      fun s hs ↦ mem_minDegDomain_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2], fun i ↦ by
        obtain ⟨_, h2⟩ := exp_neg_inv_bounds (by norm_num : (1 : ℝ) < 2) hs
        fin_cases i <;> dsimp [z₀]
        · exact ⟨by linarith, by linarith⟩
        · have hnn : 0 ≤ 2 * s * Real.exp (-s) :=
            mul_nonneg (by linarith [hs.1]) (Real.exp_pos _).le
          have hle := mul_le_mul_of_nonneg_left h2 (by linarith [hs.1])
          exact ⟨by linarith, by linarith [hs.2]⟩⟩,
      fun s _ i ↦ by
        fin_cases i
        · have hd : HasDerivAt (fun u ↦ z₀ u 0) (-2 * Real.exp (-s)) s := by
            simpa [z₀] using
              ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s) |>.const_mul 2).sub_const 1
          have hf : minDegPhaseField 2 1 0 0 (s, z₀ s) = -2 * Real.exp (-s) := by
            simp [minDegPhaseField_apply, minDegPhaseProb_def, z₀]; ring
          change HasDerivWithinAt (fun u ↦ z₀ u 0) (minDegPhaseField 2 1 0 0 (s, z₀ s)) _ s
          rw [hf]; exact hd.hasDerivWithinAt
        · have hd : HasDerivAt (fun u ↦ z₀ u 1) ((2 - 2 * s) * Real.exp (-s)) s := by
            have he := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
            have hl : HasDerivAt (fun u ↦ 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
            exact (hl.mul he).congr_deriv
              (by change 2 * Real.exp (-s) + 2 * s * (Real.exp (-s) * -1) = _; ring)
          have hf : minDegPhaseField 2 1 0 1 (s, z₀ s) = (2 - 2 * s) * Real.exp (-s) := by
            simp [minDegPhaseField_apply, minDegPhaseProb_def, z₀, Fin.sum_univ_two]; ring
          change HasDerivWithinAt (fun u ↦ z₀ u 1) (minDegPhaseField 2 1 0 1 (s, z₀ s)) _ s
          rw [hf]; exact hd.hasDerivWithinAt⟩
  obtain ⟨hdur0, hinit1⟩ := phaseDur_eq_of_sol (ℓ := 2) (k := 1) (q := 0) le_rfl (by omega) hz₀
    hlog2_pos (fun s hs ↦ by
      have hlt : Real.exp s < 2 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr hs.2
      have hinv := inv_strictAnti₀ (Real.exp_pos s) hlt
      dsimp [z₀]; rw [Real.exp_neg]; linarith)
    (by dsimp [z₀]; rw [hexp2]; norm_num)
    (mem_minDegDomain_iff.mpr ⟨by linarith, by linarith, fun i ↦ by
      fin_cases i <;> dsimp only [z₀] <;> rw [hexp2]
      · norm_num
      · simp only [Nat.one_ne_zero, ↓reduceIte]; exact ⟨by linarith, by linarith⟩⟩)
  have hinit1' : minDegPhaseInit 2 1 1 = fun i : Fin 2 ↦ if i.1 = 1 then Real.log 2 else 0 := by
    rw [hinit1]; funext i; fin_cases i <;> dsimp only [z₀] <;> rw [hexp2]
    · norm_num
    · simp only [Nat.one_ne_zero, ↓reduceIte]; ring
  have hdur1 := phaseDur_k1_last 1 hlog2_pos hlog2_lt1.le hinit1'
  rw [minDegThreshold_def, Fin.sum_univ_two]
  change minDegPhaseDur 2 1 0 + minDegPhaseDur 2 1 1 = Real.log 2 + Real.log (1 + Real.log 2)
  rw [hdur0, hdur1]

end Benchmarks

/-! ### Section 4: Prefix Continuation and Exact Greedy One-Step Dynamics -/

section PrefixContinuationAndGreedy

/-- Continuation strategy executing `S` from round `t₀` onward conditioned on prefix `hist₀`. -/
def SemiRandomStrategy.afterHist {n k : ℕ} (S : SemiRandomStrategy n k) (t₀ : ℕ)
    (hist₀ : Fin t₀ → Fin n × Fin n) : SemiRandomStrategy n k where
  choose s hist₁ sq := S.choose (t₀ + s) (Fin.append hist₀ hist₁) sq

theorem SemiRandomStrategy.afterHist_def {n k : ℕ} (S : SemiRandomStrategy n k) (t₀ : ℕ)
    (hist₀ : Fin t₀ → Fin n × Fin n) :
    S.afterHist t₀ hist₀ =
      ⟨fun s hist₁ sq ↦ S.choose (t₀ + s) (Fin.append hist₀ hist₁) sq⟩ := (rfl)

@[simp, grind =]
theorem SemiRandomStrategy.afterHist_choose {n k : ℕ} (S : SemiRandomStrategy n k) (t₀ : ℕ)
    (hist₀ : Fin t₀ → Fin n × Fin n) (s : ℕ) (hist₁ : Fin s → Fin n × Fin n)
    (sq : Fin k → Fin n) :
    (S.afterHist t₀ hist₀).choose s hist₁ sq = S.choose (t₀ + s) (Fin.append hist₀ hist₁) sq :=
  (rfl)

private lemma historyPMF_congr {n k t₁ t₂ : ℕ} [NeZero n] (S : SemiRandomStrategy n k)
    (ht : t₁ = t₂) (h₁ : Fin t₁ → Fin n × Fin n) (h₂ : Fin t₂ → Fin n × Fin n)
    (heq : ∀ i : Fin t₁, h₁ i = h₂ (i.cast ht)) :
    S.historyPMF t₁ h₁ = S.historyPMF t₂ h₂ := by subst ht; obtain rfl : h₁ = h₂ := funext heq; rfl

private lemma historyPMF_succ_snoc {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k) {t : ℕ}
    (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    S.historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) =
      S.historyPMF t hist * ((uniformSquaresPMF n k).bind fun sq ↦
        (S.choose t hist sq).map fun iv ↦ (sq iv.1, iv.2)) uv := by
  classical
  rw [S.historyPMF_succ t, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single hist (fun h' _ hne ↦ mul_eq_zero_of_right _ (by
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun sq _ ↦ mul_eq_zero_of_right _ (by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun iv _ ↦ by
          split_ifs with h
          exacts [absurd (Fin.snoc_inj.mp h).1.symm hne, rfl])))
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  congr 1; rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun sq _ ↦ congrArg _ ?_
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  exact Finset.sum_congr rfl fun iv _ ↦ by split_ifs with h1 h2 h2 <;> simp_all [Fin.snoc_inj]

private lemma append_snoc {α : Type*} {m r : ℕ} (u : Fin m → α) (v : Fin r → α) (x : α) :
    Fin.append u (Fin.snoc (α := fun _ ↦ α) v x) =
      Fin.snoc (α := fun _ ↦ α) (Fin.append u v) x := by
  funext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd (r + 1) a = (Fin.castAdd r a).castSucc from Fin.ext rfl,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases (by
      rw [Fin.snoc_last, show Fin.natAdd m (Fin.last r) = Fin.last (m + r) from Fin.ext rfl,
        Fin.snoc_last]) (fun c ↦ by
      rw [Fin.snoc_castSucc, show Fin.natAdd m c.castSucc = (Fin.natAdd m c).castSucc from
        Fin.ext rfl, Fin.snoc_castSucc, Fin.append_right]) b

/-- Exact finite-horizon history factorization under prefix conditioning:
`S.historyPMF (t₀ + N) (Fin.append hist₀ hist₁) =
  S.historyPMF t₀ hist₀ * (S.afterHist t₀ hist₀).historyPMF N hist₁`. -/
theorem SemiRandomStrategy.historyPMF_add_append {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k)
    (t₀ N : ℕ) (hist₀ : Fin t₀ → Fin n × Fin n) (hist₁ : Fin N → Fin n × Fin n) :
    S.historyPMF (t₀ + N) (Fin.append hist₀ hist₁) =
      S.historyPMF t₀ hist₀ * (S.afterHist t₀ hist₀).historyPMF N hist₁ := by
  induction N with
  | zero =>
    rw [historyPMF_congr S (add_zero t₀) _ hist₀ fun i ↦ by
        have hi : i = Fin.castAdd 0 ⟨i.1, by omega⟩ := Fin.ext rfl
        rw [hi, Fin.append_left]; rfl, SemiRandomStrategy.historyPMF_zero]
    have h0 : hist₁ = Fin.elim0 := funext fun i ↦ i.elim0
    subst h0; change S.historyPMF t₀ hist₀ = S.historyPMF t₀ hist₀ * (PMF.pure Fin.elim0) Fin.elim0
    rw [PMF.pure_apply_self, mul_one]
  | succ r ih =>
    let v : Fin r → Fin n × Fin n := fun i ↦ hist₁ i.castSucc
    have hv : hist₁ = Fin.snoc (α := fun _ ↦ Fin n × Fin n) v (hist₁ (Fin.last r)) :=
      funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [v]) i
    rw [hv, append_snoc]; change S.historyPMF ((t₀ + r) + 1) _ = _
    rw [historyPMF_succ_snoc, historyPMF_succ_snoc, ih v, mul_assoc]; rfl

theorem historyPMF_measureReal_prefix_split {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k)
    (t₀ N : ℕ) (Start : (Fin t₀ → Fin n × Fin n) → Prop) [DecidablePred Start]
    (E : (Fin t₀ → Fin n × Fin n) → (Fin N → Fin n × Fin n) → Prop) :
    (S.historyPMF (t₀ + N)).toMeasure.real
        {h | Start (h ∘ Fin.castAdd N) ∧ E (h ∘ Fin.castAdd N) (h ∘ Fin.natAdd t₀)} =
      ∑ hist₀ : Fin t₀ → Fin n × Fin n, if Start hist₀ then
        (S.historyPMF t₀ hist₀).toReal *
          ((S.afterHist t₀ hist₀).historyPMF N).toMeasure.real {h₁ | E hist₀ h₁} else 0 := by
  classical
  have hreal : ∀ {α : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
      (p : PMF α) (A : Set α), p.toMeasure.real A = ∑ a : α, if a ∈ A then (p a).toReal else 0 := by
    intro α _ _ _ p A
    rw [Measure.real_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]
  rw [hreal]
  let Φ : (Fin t₀ → Fin n × Fin n) × (Fin N → Fin n × Fin n) ≃ (Fin (t₀ + N) → Fin n × Fin n) :=
    ⟨fun p ↦ Fin.append p.1 p.2, fun h ↦ (h ∘ Fin.castAdd N, h ∘ Fin.natAdd t₀),
      fun p ↦ Prod.ext (funext fun i ↦ Fin.append_left p.1 p.2 i)
        (funext fun j ↦ Fin.append_right p.1 p.2 j),
      fun h ↦ funext fun i ↦ Fin.addCases (fun a ↦ Fin.append_left _ _ a)
        (fun b ↦ Fin.append_right _ _ b) i⟩
  rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hist₀ _ ↦ ?_
  have hleft : ∀ h₁ : Fin N → Fin n × Fin n, Fin.append hist₀ h₁ ∘ Fin.castAdd N = hist₀ :=
    fun _ ↦ funext fun i ↦ Fin.append_left _ _ i
  have hright : ∀ h₁ : Fin N → Fin n × Fin n, Fin.append hist₀ h₁ ∘ Fin.natAdd t₀ = h₁ :=
    fun _ ↦ funext fun j ↦ Fin.append_right _ _ j
  by_cases hs : Start hist₀
  · simp only [Φ, Equiv.coe_fn_mk, Set.mem_ofPred_eq, hleft, hright, hs, true_and, ↓reduceIte,
      hreal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    by_cases he : E hist₀ h₁
    · simp only [he, ↓reduceIte, S.historyPMF_add_append t₀ N hist₀ h₁, ENNReal.toReal_mul]
    · simp only [he, ↓reduceIte, mul_zero]
  · simp only [Φ, Equiv.coe_fn_mk, Set.mem_ofPred_eq, hleft, hs, false_and, ↓reduceIte,
      Finset.sum_const_zero]

/-- Natural-number count of vertices of degree `i` after edge history `hist`. -/
noncomputable def minDegCountNat {n t : ℕ} (hist : Fin t → Fin n × Fin n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ (semiRandomGraphOfHist hist).degree v = i).card

theorem minDegCountNat_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) (i : ℕ) :
    minDegCountNat hist i =
      (Finset.univ.filter fun v : Fin n ↦ (semiRandomGraphOfHist hist).degree v = i).card := (rfl)

/-- Real-valued count of vertices of degree `i` after edge history `hist`. -/
noncomputable def minDegCountHist {n t : ℕ} (hist : Fin t → Fin n × Fin n) (i : ℕ) : ℝ :=
  (minDegCountNat hist i : ℝ)

theorem minDegCountHist_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) (i : ℕ) :
    minDegCountHist hist i = (minDegCountNat hist i : ℝ) := (rfl)

private lemma minDegCountHist_snoc_sub {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (uv : Fin n × Fin n) (i : ℕ) (hne : uv.1 ≠ uv.2) :
    minDegCountHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) i - minDegCountHist hist i =
      -(if (semiRandomGraphOfHist hist).degree uv.1 = i then (1 : ℝ) else 0) +
      (if (semiRandomGraphOfHist hist).degree uv.1 + 1 = i then (1 : ℝ) else 0) -
      (if (semiRandomGraphOfHist hist).degree uv.2 = i then (1 : ℝ) else 0) +
      (if (semiRandomGraphOfHist hist).degree uv.2 + 1 = i then (1 : ℝ) else 0) := by
  classical
  simp only [minDegCountHist, minDegCountNat, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have hpt : ∀ v : Fin n, ((if (semiRandomGraphOfHist
      (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)).degree v = i then 1 else 0 : ℕ) : ℝ) -
      ((if (semiRandomGraphOfHist hist).degree v = i then 1 else 0 : ℕ) : ℝ) =
      (if v = uv.1 then -(if (semiRandomGraphOfHist hist).degree uv.1 = i then (1 : ℝ) else 0) +
          (if (semiRandomGraphOfHist hist).degree uv.1 + 1 = i then 1 else 0) else 0) +
      (if v = uv.2 then -(if (semiRandomGraphOfHist hist).degree uv.2 = i then (1 : ℝ) else 0) +
          (if (semiRandomGraphOfHist hist).degree uv.2 + 1 = i then 1 else 0) else 0) := fun v ↦ by
    rw [degree_semiRandomGraphOfHist_snoc]
    by_cases h1 : v = uv.1 <;> by_cases h2 : v = uv.2 <;>
      simp [h1, h2, hne, Ne.symm] <;> split_ifs <;> norm_num
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

theorem abs_minDegCountHist_snoc_sub_le {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (uv : Fin n × Fin n) (i : ℕ) :
    |minDegCountHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) i -
      minDegCountHist hist i| ≤ 2 := by
  classical
  simp only [minDegCountHist, minDegCountNat, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun v ↦
      (if v = uv.1 then (1 : ℝ) else 0) + (if v = uv.2 then 1 else 0)) fun v _ ↦ ?_).trans_eq
    (by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num)
  rw [degree_semiRandomGraphOfHist_snoc]
  change |((if _ = i then 1 else 0 : ℕ) : ℝ) - ((if _ = i then 1 else 0 : ℕ) : ℝ)| ≤ _
  by_cases h1 : v = uv.1 <;> by_cases h2 : v = uv.2 <;>
    simp [h1, h2, Ne.symm] <;> split_ifs <;> norm_num

private lemma card_sq_deg_ge_eq {n k q j : ℕ} [NeZero n] {t : ℕ} {hist : Fin t → Fin n × Fin n}
    (hmin : minDegreeProp q (semiRandomGraphOfHist hist)) (_hqj : q ≤ j) {ℓ : ℕ} (hjℓ : j ≤ ℓ) :
    (((Finset.univ.filter fun sq : Fin k → Fin n ↦
        ∀ m : Fin k, j ≤ (semiRandomGraphOfHist hist).degree (sq m)).card : ℝ) /
      ((n : ℝ) ^ k)) =
      (1 - ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < j then minDegCountHist hist a.1 / n else 0) ^ k := by
  classical
  have hmin_all : ∀ w : Fin n, q ≤ (semiRandomGraphOfHist hist).degree w :=
    fun w ↦ (minDegreeProp_def q _).mp hmin w (by simp)
  let S : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ j ≤ (semiRandomGraphOfHist hist).degree v
  have hpi : (Finset.univ.filter fun sq : Fin k → Fin n ↦
      ∀ m : Fin k, j ≤ (semiRandomGraphOfHist hist).degree (sq m)) =
      Fintype.piFinset fun _ : Fin k ↦ S := by ext sq; simp [Fintype.mem_piFinset, S]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, ← div_pow]
  congr 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcomp : S.card + (Finset.univ.filter fun v : Fin n ↦
      (semiRandomGraphOfHist hist).degree v < j).card = n := by
    simpa [S, not_le] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun v : Fin n ↦ j ≤ (semiRandomGraphOfHist hist).degree v)
  have hbi : (Finset.univ.filter fun v : Fin n ↦ (semiRandomGraphOfHist hist).degree v < j) =
      (Finset.univ.filter fun a : Fin ℓ ↦ q ≤ a.1 ∧ a.1 < j).biUnion fun a ↦
        Finset.univ.filter fun v : Fin n ↦ (semiRandomGraphOfHist hist).degree v = a.1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hv ↦ ⟨⟨(semiRandomGraphOfHist hist).degree v, by omega⟩, ⟨hmin_all v, hv⟩, rfl⟩,
      fun ⟨a, ha, heq⟩ ↦ heq ▸ ha.2⟩
  have hlt_eq : ((Finset.univ.filter fun v : Fin n ↦
      (semiRandomGraphOfHist hist).degree v < j).card : ℝ) =
      ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < j then minDegCountHist hist a.1 else 0 := by
    rw [hbi, Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hab (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))),
      Nat.cast_sum, Finset.sum_filter]; rfl
  have hS_real : (S.card : ℝ) = (n : ℝ) -
      ∑ a : Fin ℓ, if q ≤ a.1 ∧ a.1 < j then minDegCountHist hist a.1 else 0 := by
    have hc : (S.card : ℝ) + ((Finset.univ.filter fun v : Fin n ↦
        (semiRandomGraphOfHist hist).degree v < j).card : ℝ) = n := by exact_mod_cast hcomp
    linarith
  rw [hS_real, sub_div, div_self hn_pos.ne', Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

theorem greedy_oneStepExp_eq_phaseField {n k ℓ q t₀ s : ℕ} [NeZero n] [NeZero k]
    (_hq : q < ℓ) (hist₀ : Fin t₀ → Fin n × Fin n) (hist₁ : Fin s → Fin n × Fin n)
    (hmin : minDegreeProp q (semiRandomGraphOfHist (Fin.append hist₀ hist₁)))
    (hge2 : 2 ≤ minDegCountNat (Fin.append hist₀ hist₁) q) (i : Fin ℓ) :
    ((greedyMinDegStrategy n k).afterHist t₀ hist₀).oneStepExp
        (fun h₁ ↦ minDegCountHist (Fin.append hist₀ h₁) i.1 -
          minDegCountHist (Fin.append hist₀ hist₁) i.1) hist₁ =
      minDegPhaseField ℓ k q i ((s : ℝ) / n, fun a ↦
        minDegCountHist (Fin.append hist₀ hist₁) a.1 / n) := by
  classical
  set H := Fin.append hist₀ hist₁
  have hmin_all : ∀ w : Fin n, q ≤ (semiRandomGraphOfHist H).degree w :=
    fun w ↦ (minDegreeProp_def q _).mp hmin w (by simp)
  have hdeg_ge : ∀ sq : Fin k → Fin n,
      q ≤ (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) :=
    fun sq ↦ hmin_all _
  have hstep : ∀ sq : Fin k → Fin n,
      minDegCountHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) H
          (sq (greedyMinDegChoice (t₀ + s) H sq).1, (greedyMinDegChoice (t₀ + s) H sq).2)) i.1 -
        minDegCountHist H i.1 =
      -(if i.1 = q then (1 : ℝ) else 0) + (if i.1 = q + 1 then (1 : ℝ) else 0) -
      (if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) = i.1
        then (1 : ℝ) else 0) +
      (if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) + 1 = i.1
        then (1 : ℝ) else 0) := fun sq ↦ by
    obtain ⟨hdeg2, hne2⟩ := greedyMinDegChoice_snd_degree_eq_of_two_le_card hmin_all hge2 (sq := sq)
    rw [minDegCountHist_snoc_sub H _ i.1 hne2.symm, hdeg2]
    simp only [show (q = i.1) ↔ (i.1 = q) from eq_comm,
      show (q + 1 = i.1) ↔ (i.1 = q + 1) from eq_comm]; ring
  rw [SemiRandomStrategy.oneStepExp_def]
  have hinner : ∀ sq : Fin k → Fin n,
      ∑ iv : Fin k × Fin n,
        (((greedyMinDegStrategy n k).afterHist t₀ hist₀).choose s hist₁ sq iv).toReal *
          (minDegCountHist (Fin.append hist₀
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist₁ (sq iv.1, iv.2))) i.1 -
            minDegCountHist H i.1) =
        minDegCountHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) H
          (sq (greedyMinDegChoice (t₀ + s) H sq).1, (greedyMinDegChoice (t₀ + s) H sq).2)) i.1 -
          minDegCountHist H i.1 := fun sq ↦ by
    rw [SemiRandomStrategy.afterHist_choose, greedyMinDegStrategy_choose,
      Finset.sum_eq_single (greedyMinDegChoice (t₀ + s) H sq)
        (fun iv _ hiv ↦ by
          rw [PMF.pure_apply, show (iv = greedyMinDegChoice (t₀ + s) (Fin.append hist₀ hist₁) sq) =
            False from eq_false hiv, ite_false, ENNReal.toReal_zero, zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [PMF.pure_apply, append_snoc, H]
  simp_rw [hinner, hstep]
  have hnk_ne : ((n : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hprob : ∀ j : ℕ, q ≤ j → j < ℓ →
      ((n : ℝ) ^ k)⁻¹ * (∑ sq : Fin k → Fin n,
        if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) = j
        then (1 : ℝ) else 0) =
      minDegPhaseProb ℓ k q j (fun a ↦ minDegCountHist H a.1 / n) := fun j hqj hjℓ ↦ by
    let B : ℕ → Finset (Fin k → Fin n) := fun r ↦
      Finset.univ.filter fun sq : Fin k → Fin n ↦
        ∀ m : Fin k, r ≤ (semiRandomGraphOfHist H).degree (sq m)
    have hsub : B (j + 1) ⊆ B j := fun sq hsq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun m ↦ (Nat.le_succ j).trans ((Finset.mem_filter.mp hsq).2 m)⟩
    have hdiff : (Finset.univ.filter fun sq : Fin k → Fin n ↦
        (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) = j) =
        B j \ B (j + 1) := by
      ext sq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, B]
      refine ⟨fun heq ↦ ⟨fun m ↦ heq ▸ greedyMinDegChoice_fst_degree_le (t₀ + s) H sq m, fun h1 ↦ by
        have := h1 (greedyMinDegChoice (t₀ + s) H sq).1; omega⟩, fun ⟨hge, hnot⟩ ↦ ?_⟩
      push Not at hnot; obtain ⟨m, hm⟩ := hnot
      have h1 := greedyMinDegChoice_fst_degree_le (t₀ + s) H sq m
      have h2 := hge (greedyMinDegChoice (t₀ + s) H sq).1; omega
    have hsum_card : (∑ sq : Fin k → Fin n,
        if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) = j
        then (1 : ℝ) else 0) = ((B j).card : ℝ) - ((B (j + 1)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdiff,
        Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hsum_card, mul_sub, ← div_eq_inv_mul, ← div_eq_inv_mul,
      card_sq_deg_ge_eq hmin hqj hjℓ.le, card_sq_deg_ge_eq hmin (by omega) hjℓ,
      minDegPhaseProb_def, sum_fin_Ico_succ]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hconst : ∀ c : ℝ, ((n : ℝ) ^ k)⁻¹ * (∑ _sq : Fin k → Fin n, c) = c := fun c ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hnk_ne]
  rw [minDegPhaseField_apply]
  by_cases hiq : i.1 < q
  · simp only [hiq, ↓reduceIte, show i.1 ≠ q by omega, show i.1 ≠ q + 1 by omega]
    have h01 : ∀ sq : Fin k → Fin n,
        (if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) = i.1
          then (1 : ℝ) else 0) = 0 := fun sq ↦
      ite_eq_right_iff.mpr fun h ↦ by have := hdeg_ge sq; omega
    have h02 : ∀ sq : Fin k → Fin n,
        (if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) + 1 = i.1
          then (1 : ℝ) else 0) = 0 := fun sq ↦
      ite_eq_right_iff.mpr fun h ↦ by have := hdeg_ge sq; omega
    simp [h01, h02]
  · simp only [hiq, ↓reduceIte]
    have hq_le : q ≤ i.1 := Nat.le_of_not_lt hiq
    rw [mul_add, mul_sub, mul_add, hconst, hconst, hprob i.1 hq_le i.2]; congr 1
    by_cases hi1 : q + 1 ≤ i.1
    · simp only [hi1, ↓reduceIte]
      have heq_pred : ∀ sq : Fin k → Fin n,
          ((semiRandomGraphOfHist H).degree
              (sq (greedyMinDegChoice (t₀ + s) H sq).1) + 1 = i.1) ↔
            ((semiRandomGraphOfHist H).degree
              (sq (greedyMinDegChoice (t₀ + s) H sq).1) = i.1 - 1) :=
        fun _ ↦ by omega
      simp_rw [heq_pred]; exact hprob (i.1 - 1) (by omega) (by omega)
    · simp only [hi1, ↓reduceIte]
      have h0 : ∀ sq : Fin k → Fin n,
          (if (semiRandomGraphOfHist H).degree (sq (greedyMinDegChoice (t₀ + s) H sq).1) + 1 = i.1
            then (1 : ℝ) else 0) = 0 := fun sq ↦
        ite_eq_right_iff.mpr fun h ↦ by have := hdeg_ge sq; omega
      simp [h0]

/-- Predicate that a continuation history `hist₁` after `hist₀` follows `greedyMinDegChoice`. -/
def IsGreedyHistPath {n k t₀ N : ℕ} [NeZero n] [NeZero k]
    (hist₀ : Fin t₀ → Fin n × Fin n) (hist₁ : Fin N → Fin n × Fin n) : Prop :=
  ∀ s : Fin N, ∃ sq : Fin k → Fin n,
    let H := Fin.append hist₀ (hist₁ ∘ Fin.castLE s.2.le)
    let iv := greedyMinDegChoice (t₀ + s.1) H sq
    hist₁ s = (sq iv.1, iv.2)

theorem isGreedyHistPath_of_historyPMF_ne_zero {n k t₀ : ℕ} [NeZero n] [NeZero k]
    (hist₀ : Fin t₀ → Fin n × Fin n) :
    ∀ {N : ℕ} (hist₁ : Fin N → Fin n × Fin n),
      ((greedyMinDegStrategy n k).afterHist t₀ hist₀).historyPMF N hist₁ ≠ 0 →
        IsGreedyHistPath (k := k) hist₀ hist₁ := by
  classical
  intro N; induction N with
  | zero => intro _ _ s; exact s.elim0
  | succ r ih =>
    intro hist₁ hne
    let v : Fin r → Fin n × Fin n := fun i ↦ hist₁ i.castSucc
    have hv : hist₁ = Fin.snoc (α := fun _ ↦ Fin n × Fin n) v (hist₁ (Fin.last r)) :=
      funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [v]) i
    rw [hv, historyPMF_succ_snoc] at hne
    have hstep_ne := right_ne_zero_of_mul hne
    rw [PMF.bind_apply, tsum_fintype] at hstep_ne
    obtain ⟨sq, _, hsq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hstep_ne
    have hmap_ne := right_ne_zero_of_mul hsq_ne
    rw [SemiRandomStrategy.afterHist_choose, greedyMinDegStrategy_choose, PMF.pure_map,
      PMF.pure_apply] at hmap_ne
    have hlast_eq : hist₁ (Fin.last r) =
        (sq (greedyMinDegChoice (t₀ + r) (Fin.append hist₀ v) sq).1,
          (greedyMinDegChoice (t₀ + r) (Fin.append hist₀ v) sq).2) := by
      by_contra hneq; simp [hneq] at hmap_ne
    intro s; refine Fin.lastCases ?_ (fun j ↦ ?_) s
    · refine ⟨sq, ?_⟩
      simpa only [Fin.val_last, show hist₁ ∘ Fin.castLE (Fin.last r).2.le = v from rfl] using
        hlast_eq
    · obtain ⟨sq', hsq'⟩ := ih v (left_ne_zero_of_mul hne) j
      refine ⟨sq', ?_⟩
      simpa only [Fin.val_castSucc, show hist₁ ∘ Fin.castLE j.castSucc.2.le =
        v ∘ Fin.castLE j.2.le from rfl] using hsq'

private lemma minDegCountNat_snoc_greedy_lt {n k t q : ℕ} [NeZero n] [NeZero k]
    {hist : Fin t → Fin n × Fin n} (hmin : minDegreeProp q (semiRandomGraphOfHist hist))
    (hpos : 1 ≤ minDegCountNat hist q) (sq : Fin k → Fin n) :
    let iv := greedyMinDegChoice t hist sq
    minDegCountNat (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)) q + 1 ≤
      minDegCountNat hist q ∧
    minDegreeProp q (semiRandomGraphOfHist
      (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2))) := by
  classical
  set iv := greedyMinDegChoice t hist sq
  set H' := semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2))
  have hmin_all : ∀ v : Fin n, q ≤ (semiRandomGraphOfHist hist).degree v :=
    fun v ↦ (minDegreeProp_def q _).mp hmin v (by simp)
  have hmin' : minDegreeProp q H' := (minDegreeProp_def q _).mpr fun v _ ↦ by
    change q ≤ (semiRandomGraphOfHist (Fin.snoc hist (sq iv.1, iv.2))).degree v
    rw [degree_semiRandomGraphOfHist_snoc]; have := hmin_all v; omega
  refine ⟨Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩),
    hmin'⟩
  · have h1 := (Finset.mem_filter.mp hv).2
    change (semiRandomGraphOfHist (Fin.snoc hist (sq iv.1, iv.2))).degree v = q at h1
    rw [degree_semiRandomGraphOfHist_snoc] at h1
    have h2 := hmin_all v; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hw_deg : (semiRandomGraphOfHist hist).degree w = q := (Finset.mem_filter.mp hw).2
    by_cases hw_eq : w = sq iv.1
    · have h1 := (Finset.mem_filter.mp (heq ▸ hw : w ∈ _)).2
      change (semiRandomGraphOfHist (Fin.snoc hist (sq iv.1, iv.2))).degree w = q at h1
      rw [degree_semiRandomGraphOfHist_snoc, hw_deg] at h1
      simp only [hw_eq.symm, ↓reduceIte] at h1; omega
    · obtain ⟨hdeg2, hne2⟩ := greedyMinDegChoice_snd_degree_eq_of_ne hmin_all ⟨w, hw_eq, hw_deg⟩
      have hiv_in : iv.2 ∈ Finset.univ.filter fun v : Fin n ↦ H'.degree v = q :=
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2⟩
      have h1 := (Finset.mem_filter.mp hiv_in).2
      change (semiRandomGraphOfHist (Fin.snoc hist (sq iv.1, iv.2))).degree iv.2 = q at h1
      rw [degree_semiRandomGraphOfHist_snoc, hdeg2] at h1
      by_cases he : sq iv.1 = iv.2
      · exact hne2 he.symm
      · simp [he] at h1

private lemma minDegreeProp_succ_iff_count_zero {n t q : ℕ} {hist : Fin t → Fin n × Fin n}
    (hmin : minDegreeProp q (semiRandomGraphOfHist hist)) :
    minDegreeProp (q + 1) (semiRandomGraphOfHist hist) ↔ minDegCountNat hist q = 0 := by
  have hmin_all : ∀ v : Fin n, q ≤ (semiRandomGraphOfHist hist).degree v :=
    fun v ↦ (minDegreeProp_def q _).mp hmin v (by simp)
  simp only [minDegreeProp_def, minDegCountNat, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies]
  exact ⟨fun h v hv ↦ by have := h v (by simp); omega,
    fun h v _ ↦ Nat.succ_le_of_lt (lt_of_le_of_ne (hmin_all v) (Ne.symm (@h v)))⟩

theorem greedy_drain_hits_succ {n k t₀ N q : ℕ} [NeZero n] [NeZero k]
    {hist₀ : Fin t₀ → Fin n × Fin n} {hist₁ : Fin N → Fin n × Fin n}
    (hgr : IsGreedyHistPath (k := k) hist₀ hist₁)
    (hmin0 : minDegreeProp q (semiRandomGraphOfHist hist₀))
    {s₀ : ℕ} (hs₀ : s₀ ≤ N)
    (hD : s₀ + minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) q ≤ N) :
    ∃ r, ∃ _hr : r ≤ minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) q,
      minDegreeProp (q + 1) (semiRandomGraphOfHist
        (Fin.append hist₀ (hist₁ ∘ Fin.castLE (by omega : s₀ + r ≤ N)))) := by
  have hmin_all : ∀ s (hs : s ≤ N),
      minDegreeProp q (semiRandomGraphOfHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs))) :=
    fun s hs ↦ (minDegreeProp_def q _).mpr fun v _ ↦ by
      have hsub := semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right t₀ s)
        (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs))
      have hcast : (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs)) ∘ Fin.castLE (Nat.le_add_right t₀ s) =
          hist₀ := funext fun i ↦ Fin.append_left hist₀ _ i
      rw [hcast] at hsub
      exact ((minDegreeProp_def q _).mp hmin0 v (by simp)).trans (degree_le_of_isSubgraph hsub.le v)
  have hdesc : ∀ r : ℕ, ∀ hr : s₀ + r ≤ N,
      minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr)) q ≤
        minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) q - r := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr1
      have hr : s₀ + r < N := by omega
      have hsnoc : hist₁ ∘ Fin.castLE hr1 =
          Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist₁ ∘ Fin.castLE hr.le)
            (hist₁ ⟨s₀ + r, hr⟩) := funext fun i ↦ Fin.lastCases
        (by simp [show Fin.castLE hr1 (Fin.last (s₀ + r)) = ⟨s₀ + r, hr⟩ from Fin.ext rfl])
        (fun _ ↦ by simp) i
      obtain ⟨sq, hsq⟩ := hgr ⟨s₀ + r, hr⟩
      have hih := ih hr.le
      by_cases h0 : minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr.le)) q = 0
      · have hsucc := (minDegreeProp_succ_iff_count_zero (hmin_all (s₀ + r) hr.le)).mpr h0
        have hsub : semiRandomGraphOfHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr.le)) ≤s
            semiRandomGraphOfHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr1)) := by
          rw [hsnoc, append_snoc]; exact semiRandomGraphOfHist_isSpanningSubgraph_snoc _ _
        have h0' := (minDegreeProp_succ_iff_count_zero (hmin_all (s₀ + (r + 1)) hr1)).mp
          ((isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp (q + 1)) hsub hsucc)
        omega
      · have hlt := (minDegCountNat_snoc_greedy_lt (hmin_all (s₀ + r) hr.le) (by omega) sq).1
        have hlt' : minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr1)) q + 1 ≤
            minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr.le)) q := by
          rw [hsnoc, append_snoc, hsq]; exact hlt
        omega
  refine ⟨minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) q, le_rfl, ?_⟩
  rw [minDegreeProp_succ_iff_count_zero (hmin_all _ hD)]
  have hle := hdesc (minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) q) hD
  omega

end PrefixContinuationAndGreedy

end Papers.arxiv_2302_13330
