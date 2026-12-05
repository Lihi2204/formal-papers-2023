module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fridolin Melong, Mahouton Norbert
   Hounkonnou, "Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions",
   arXiv:2305.18194 (v1), https://arxiv.org/abs/2305.18194. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18194.FermiDiracModel
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Laws, Moments, Variance, and Covariance of the $(p, q)$-Fermi--Dirac Model

This module formalizes the repaired Section 3.1 univariate and bivariate marginal distributions,
$(p, q)$-power moments, variance, and weighted covariance for the multivariate discrete
$(p, q)$-Fermi--Dirac distribution `pqFermiDiracPMF` from `arXiv:2305.18194v1`
(`main.tex:610-732`) using canonical `PMF`, `MeasureTheory.integral`,
`ProbabilityTheory.variance`, and `ProbabilityTheory.covariance` carriers under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2305.18194».pqBinom_pascal_alt`: alternate $(p, q)$-Pascal recurrence
  $\binom{m+1}{n+1}_{p,q} = p^{n+1}\binom{m}{n+1}_{p,q} + q^{m-n}\binom{m}{n}_{p,q}$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_marginal_fst`: exact univariate marginal of $X_1$ on
  `Fin (k + 1) → Fin 2` for $n \le k + 2$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_mean_fst`: exact $(p, q)$-moment
  $\mathbb{E}([X_1]_{p,q}^i) = q^{k + 2 - n} [n]_{p,q} / [k + 2]_{p,q}$ for $i \ge 1$,
  $n \le k + 2$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_var_fst`: exact variance
  $\mathrm{Var}([X_1]_{p,q}) = \mu (1 - \mu)$ with
  $\mu = q^{k + 2 - n} [n]_{p,q} / [k + 2]_{p,q}$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_bivariate_marginal`: exact joint marginal of
  $(X_1, X_2)$ on `Fin (k + 2) → Fin 2` for $n \le k + 3$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_weighted_snd`: exact weighted second-coordinate moment
  $\mathbb{E}((p/q)^{X_1} [X_2]_{p,q}^i) = p q^{k + 2 - n} [n]_{p,q} / [k + 3]_{p,q}$ for
  $i \ge 1$, $n \le k + 2$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_mixed_moment`: exact weighted mixed moment
  $\mathbb{E}((p/q)^{X_1} [X_1]_{p,q}^{i_1} [X_2]_{p,q}^{i_2})$ for $i_1, i_2 \ge 1$,
  $n \le k + 2$.
- `Papers.«arxiv-2305.18194».pq_fermiDirac_cov`: exact weighted covariance
  $\mathrm{Cov}([X_1]_{p,q}, (p/q)^{X_1} [X_2]_{p,q})$ for $n \le k + 2$ (alongside its
  explicit negative-correlation form).
-/

public section

open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2305_18194

section PqBinomAndNumberIdentities

private lemma pqBinom_zero_left_eval (q : ℝ) :
    ∀ m n : ℕ, pqBinom 0 q m n = if n ≤ m then q ^ (n * (m - n)) else 0
  | _, 0 => by simp
  | 0, n + 1 => by simp
  | m + 1, n + 1 => by
    rw [pqBinom_succ_succ, pqBinom_zero_left_eval q m n, pqBinom_zero_left_eval q m (n + 1)]
    rcases lt_or_ge m n with hlt | hle
    · have h1 : ¬ n ≤ m := by omega
      have h2 : ¬ n + 1 ≤ m := by omega
      have h3 : ¬ n + 1 ≤ m + 1 := by omega
      simp [h1, h2, h3]
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have h1 : m - n ≠ 0 := by omega
        have h2 : n + 1 ≤ m := hlt
        have h3 : n + 1 ≤ m + 1 := by omega
        have hexp : (n + 1) + (n + 1) * (m - (n + 1)) = (n + 1) * (m + 1 - (n + 1)) := by
          have hsub : m + 1 - (n + 1) = 1 + (m - (n + 1)) := by omega
          rw [hsub, mul_add, mul_one]
        simp only [h2, h3, ↓reduceIte, zero_pow h1, zero_mul, zero_add]
        rw [← pow_add, hexp]

/-- Alternate $(p, q)$-Pascal recurrence:
$\binom{m+1}{n+1}_{p,q} = p^{n+1} \binom{m}{n+1}_{p,q} + q^{m-n} \binom{m}{n}_{p,q}$. -/
theorem pqBinom_pascal_alt (p q : ℝ) (m n : ℕ) :
    pqBinom p q (m + 1) (n + 1) =
      p ^ (n + 1) * pqBinom p q m (n + 1) + q ^ (m - n) * pqBinom p q m n := by
  by_cases hp : p = 0
  · subst hp
    rw [pqBinom_zero_left_eval, pqBinom_zero_left_eval, pqBinom_zero_left_eval]
    rcases lt_or_ge m n with hlt | hle
    · have h1 : ¬ n ≤ m := by omega
      have h2 : ¬ n + 1 ≤ m := by omega
      have h3 : ¬ n + 1 ≤ m + 1 := by omega
      simp [h1, h2, h3]
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have h1 : n ≤ m := hle
        have h2 : n + 1 ≤ m := hlt
        have h3 : n + 1 ≤ m + 1 := by omega
        have hdiff : (n + 1) * (m - n) = (m - n) + n * (m - n) := by
          rw [Nat.succ_mul, add_comm]
        simp only [h1, h2, h3, ↓reduceIte, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_add,
          Nat.succ_sub_succ_eq_sub]
        rw [← pow_add, hdiff]
  · rw [pqBinom_eq_pow_mul_qBinom hp q (m + 1) (n + 1),
      pqBinom_eq_pow_mul_qBinom hp q m (n + 1), pqBinom_eq_pow_mul_qBinom hp q m n,
      qBinom_eq_qAnalogue_qBinom, qBinom_eq_qAnalogue_qBinom, qBinom_eq_qAnalogue_qBinom,
      QAnalogue.qBinom_succ_succ']
    rcases lt_or_ge m n with hlt | hle
    · simp [QAnalogue.qBinom_eq_zero_of_lt (q / p) hlt,
        QAnalogue.qBinom_eq_zero_of_lt (q / p) (Nat.lt_succ_of_lt hlt)]
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have hsub : m + 1 - (n + 1) = m - n := Nat.succ_sub_succ_eq_sub m n
        have h1 : (n + 1) * (m - n) = (n + 1) + (n + 1) * (m - (n + 1)) := by
          have hstep : m - n = 1 + (m - (n + 1)) := by omega
          conv_lhs => rw [hstep, mul_add, mul_one]
        have h2 : (n + 1) * (m - n) = (m - n) + n * (m - n) := by
          rw [Nat.succ_mul, add_comm]
        have hq : q ^ (m - n) = p ^ (m - n) * (q / p) ^ (m - n) := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hp)]
        rw [hsub, mul_add]
        congr 1
        · rw [h1, pow_add]; ring
        · rw [hq, h2, pow_add]; ring

/-- Ratio identity $\binom{m}{n - 1}_{p,q} / \binom{m + 1}{n}_{p,q} = [n]_{p,q} / [m + 1]_{p,q}$
for $0 < p$, $0 \le q$, and $1 \le n \le m + 1$. -/
lemma pqBinom_div_succ {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {m n : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m + 1) :
    pqBinom p q m (n - 1) / pqBinom p q (m + 1) n =
      pqNumber p q n / pqNumber p q (m + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hrm : r ≤ m := Nat.le_of_succ_le_succ hnm
  rw [pqBinom_eq_factorial_div hp hq hrm, pqBinom_eq_factorial_div hp hq hnm,
    Nat.succ_sub_succ_eq_sub, pqFactorial_succ p q m, pqFactorial_succ p q r]
  have hfm : pqFactorial p q m ≠ 0 := (pqFactorial_pos hp hq m).ne'
  have hfr : pqFactorial p q r ≠ 0 := (pqFactorial_pos hp hq r).ne'
  have hfd : pqFactorial p q (m - r) ≠ 0 := (pqFactorial_pos hp hq (m - r)).ne'
  have hnm_pos : pqNumber p q (m + 1) ≠ 0 := (pqNumber_pos hp hq (Nat.succ_pos m)).ne'
  have hnr_pos : pqNumber p q (r + 1) ≠ 0 := (pqNumber_pos hp hq (Nat.succ_pos r)).ne'
  field_simp

/-- Additive splitting of $(p, q)$-numbers:
$[n + r]_{p,q} = p^n [r]_{p,q} + q^r [n]_{p,q}$. -/
lemma pqNumber_add (p q : ℝ) (n r : ℕ) :
    pqNumber p q (n + r) = p ^ n * pqNumber p q r + q ^ r * pqNumber p q n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, pqNumber_succ, ih, pqNumber_succ, pow_add, pow_succ]
    ring

/-- Determinantal identity for $(p, q)$-numbers ($n \le d$):
$[n]_{p,q} [d + 1]_{p,q} - [n + 1]_{p,q} [d]_{p,q} = -(p q)^n [d - n]_{p,q}$. -/
lemma pqNumber_det_identity (p q : ℝ) {n d : ℕ} (hnd : n ≤ d) :
    pqNumber p q n * pqNumber p q (d + 1) - pqNumber p q (n + 1) * pqNumber p q d =
      -(p * q) ^ n * pqNumber p q (d - n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnd
  rw [Nat.add_sub_cancel_left, pqNumber_succ' p q (n + r), pqNumber_succ' p q n,
    pqNumber_add p q n r, mul_pow]
  ring

private lemma pqNumber_pow_finTwo {p q : ℝ} {i : ℕ} (hi : 1 ≤ i) (x : Fin 2) :
    (pqNumber p q (x : ℕ)) ^ i = if x = 1 then 1 else 0 := by
  fin_cases x
  · simp [Nat.ne_of_gt hi]
  · simp

private lemma pqNumber_finTwo (p q : ℝ) (x : Fin 2) :
    pqNumber p q (x : ℕ) = if x = 1 then 1 else 0 := by
  simpa using pqNumber_pow_finTwo (p := p) (q := q) le_rfl x

end PqBinomAndNumberIdentities

section UnivariateMarginalAndMoments

private lemma toReal_map_apply_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : PMF α) (g : α → β) (b : β) :
    ((μ.map g) b).toReal = ∑ a : α with g a = b, (μ a).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : b = g a
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a _
    split_ifs
    · exact μ.apply_ne_top a
    · simp

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    (∑ a : α, (μ a).toReal * f (g a)) = ∑ b : β, ((μ.map g) b).toReal * f b := by
  classical
  have hfib :
      ∑ a : α, (μ a).toReal * f (g a) =
        ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), (μ a).toReal * f (g a) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hfib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [toReal_map_apply_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2]

private lemma sum_filter_fst_finTwo {k : ℕ} (f : (Fin (k + 1) → Fin 2) → ℝ) (x₁ : Fin 2) :
    (∑ x : Fin (k + 1) → Fin 2 with x 0 = x₁, f x) =
      ∑ tl : Fin k → Fin 2, f (Fin.cons x₁ tl) := by
  rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single x₁]
  · refine Finset.sum_congr rfl fun tl _ ↦ ?_
    have h0 : (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2) (x₁, tl)) 0 = x₁ := rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    rfl
  · intro hd _ hne
    refine Finset.sum_eq_zero fun tl _ ↦ ?_
    have h0 : (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2) (hd, tl)) 0 ≠ x₁ := hne
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h h0)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma weightedDescSum_cons_finTwo {k : ℕ} (hd : Fin 2) (tl : Fin k → Fin 2) :
    weightedDescSum (fun j : Fin (k + 1) ↦
        (Fin.cons (α := fun _ ↦ Fin 2) hd tl j : ℕ)) =
      (k + 1) * (hd : ℕ) + weightedDescSum (fun j ↦ (tl j : ℕ)) := by
  have hcons :
      (fun j : Fin (k + 1) ↦ (Fin.cons (α := fun _ ↦ Fin 2) hd tl j : ℕ)) =
        Fin.cons (α := fun _ ↦ ℕ) (hd : ℕ) (fun j ↦ (tl j : ℕ)) := by
    ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
  rw [hcons, weightedDescSum_cons]

private lemma tri_succ_sub_tri (m : ℕ) :
    (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ r =>
    have heq : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [Nat.add_sub_cancel, heq, Nat.add_mul_div_left _ _ (by decide)]

/-- Exact univariate marginal of the first coordinate $X_1$ under `pqFermiDiracPMF` on
`Fin (k + 1) → Fin 2` for $0 < p$, $0 \le q$, and $n \le k + 2$ (`main.tex:651, 659` repaired). -/
theorem pq_fermiDirac_marginal_fst {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 2) (x₁ : Fin 2) :
    (((pqFermiDiracPMF hp hq hnk).map (fun x : Fin (k + 1) → Fin 2 ↦ x 0)) x₁).toReal =
      if (x₁ : ℕ) ≤ n then
        (if x₁ = 0 then p ^ n else q ^ (k + 2 - n)) *
          pqBinom p q (k + 1) (n - (x₁ : ℕ)) / pqBinom p q (k + 2) n
      else 0 := by
  rw [toReal_map_apply_sum, sum_filter_fst_finTwo]
  have hx₁ : x₁ = 0 ∨ x₁ = 1 := by fin_cases x₁ <;> simp
  rcases hx₁ with rfl | rfl
  · simp only [Nat.zero_le, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
    rcases le_or_gt n (k + 1) with hn_le | hn_gt
    · have hstep : ∀ tl : Fin k → Fin 2,
          ((pqFermiDiracPMF hp hq hnk) (Fin.cons (0 : Fin 2) tl)).toReal =
            if n - 1 ≤ binarySum tl ∧ binarySum tl ≤ n then
              (p ^ n * (p ^ (n * (k + 1 - n) -
                  (weightedDescSum (fun j ↦ (tl j : ℕ)) - n * (n - 1) / 2)) *
                q ^ (weightedDescSum (fun j ↦ (tl j : ℕ)) - n * (n - 1) / 2))) /
                pqBinom p q (k + 2) n
            else 0 := by
        intro tl
        rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
        have hbin : binarySum (Fin.cons (0 : Fin 2) tl) = binarySum tl := by
          simp [binarySum_cons]
        have hwt := weightedDescSum_cons_finTwo (0 : Fin 2) tl
        simp only [Fin.val_zero, mul_zero, zero_add] at hwt
        rw [hbin, hwt]
        split_ifs with hband
        · obtain ⟨_, hE_le⟩ := band_weightedDescSum_bounds hn_le tl hband
          set E := weightedDescSum (fun j ↦ (tl j : ℕ)) - n * (n - 1) / 2
          have hexp : n * (k + 1 + 1 - n) - E = n + (n * (k + 1 - n) - E) := by
            have hk : k + 1 + 1 - n = 1 + (k + 1 - n) := by omega
            rw [hk, mul_add, mul_one]; omega
          rw [hexp, pow_add]; ring
        · rfl
      simp_rw [hstep, ← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum,
        ← pq_hs1_band_repaired hp.ne' q hn_le]
    · have hk2 : n = k + 2 := by omega
      subst hk2
      rw [pqBinom_eq_zero_of_lt p q (Nat.lt_succ_self (k + 1)), mul_zero, zero_div]
      refine Finset.sum_eq_zero fun tl _ ↦ ?_
      rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
      have hbin_le : binarySum tl ≤ k := by
        rw [binarySum_def]
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
          fun j _ ↦ Nat.lt_succ_iff.mp (tl j).2
      have hbin : binarySum (Fin.cons (0 : Fin 2) tl) = binarySum tl := by
        simp [binarySum_cons]
      rw [hbin, ite_eq_right_iff]
      intro hband; omega
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hnot : ¬ ((1 : Fin 2) : ℕ) ≤ 0 := by decide
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      refine Finset.sum_eq_zero fun tl _ ↦ ?_
      rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
      have hbin : binarySum (Fin.cons (1 : Fin 2) tl) = 1 + binarySum tl := by
        simp [binarySum_cons]
      rw [hbin, ite_eq_right_iff]
      intro hband; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
      have hm_le : m ≤ k + 1 := Nat.le_of_succ_le_succ hnk
      have h1_le : ((1 : Fin 2) : ℕ) ≤ m + 1 := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1_le h)]
      simp only [Fin.val_one, Nat.add_sub_cancel]
      have hstep : ∀ tl : Fin k → Fin 2,
          ((pqFermiDiracPMF hp hq hnk) (Fin.cons (1 : Fin 2) tl)).toReal =
            if m - 1 ≤ binarySum tl ∧ binarySum tl ≤ m then
              (q ^ (k + 2 - (m + 1)) *
                (p ^ (m * (k + 1 - m) -
                    (weightedDescSum (fun j ↦ (tl j : ℕ)) - m * (m - 1) / 2)) *
                  q ^ (weightedDescSum (fun j ↦ (tl j : ℕ)) - m * (m - 1) / 2))) /
                pqBinom p q (k + 2) (m + 1)
            else 0 := by
        intro tl
        rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
        have hbin : binarySum (Fin.cons (1 : Fin 2) tl) = 1 + binarySum tl := by
          simp [binarySum_cons]
        have hiff :
            (m + 1 - 1 ≤ 1 + binarySum tl ∧ 1 + binarySum tl ≤ m + 1) ↔
              (m - 1 ≤ binarySum tl ∧ binarySum tl ≤ m) := by omega
        have hwt := weightedDescSum_cons_finTwo (1 : Fin 2) tl
        simp only [Fin.val_one, mul_one] at hwt
        rw [hbin]
        refine ite_congr (propext hiff) (fun hband ↦ ?_) (fun _ ↦ rfl)
        obtain ⟨hE_min, hE_le⟩ := band_weightedDescSum_bounds hm_le tl hband
        rw [Nat.add_sub_cancel, hwt, tri_succ_sub_tri m]
        set W := weightedDescSum (fun j ↦ (tl j : ℕ))
        set E := W - m * (m - 1) / 2
        have hq_exp : (k + 1 + W) - (m * (m - 1) / 2 + m) = (k + 2 - (m + 1)) + E := by omega
        have hp_exp :
            (m + 1) * (k + 1 + 1 - (m + 1)) - ((k + 2 - (m + 1)) + E) =
              m * (k + 1 - m) - E := by
          have hk : k + 1 + 1 - (m + 1) = k + 2 - (m + 1) := by omega
          have hk2 : k + 2 - (m + 1) = k + 1 - m := by omega
          rw [hk, hk2, Nat.add_mul, one_mul]; omega
        rw [hq_exp, hp_exp, pow_add]; ring
      simp_rw [hstep, ← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum,
        ← pq_hs1_band_repaired hp.ne' q hm_le]

/-- Exact mass at $X_1 = 1$ under `pqFermiDiracPMF` on `Fin (k + 1) → Fin 2` expressed via
$(p, q)$-numbers: $P(X_1 = 1) = q^{k + 2 - n} [n]_{p,q} / [k + 2]_{p,q}$. -/
lemma toReal_pqFermiDiracPMF_map_fst_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 2) :
    (((pqFermiDiracPMF hp hq hnk).map (fun x : Fin (k + 1) → Fin 2 ↦ x 0)) 1).toReal =
      q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 2) := by
  rw [pq_fermiDirac_marginal_fst hp hq hnk 1]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h1n : ((1 : Fin 2) : ℕ) ≤ n := by simp; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1n h), ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
    simp only [Fin.val_one]
    rw [mul_div_assoc, pqBinom_div_succ hp hq hn_pos hnk, ← mul_div_assoc]

/-- Exact $(p, q)$-power moment of $X_1$ under `pqFermiDiracPMF` on `Fin (k + 1) → Fin 2`
(repaired `main.tex:629`):
$\mathbb{E}([X_1]_{p,q}^i) = q^{k + 2 - n} [n]_{p,q} / [k + 2]_{p,q}$ for $i \ge 1$ and
$n \le k + 2$. -/
theorem pq_fermiDirac_mean_fst {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n i : ℕ}
    (hnk : n ≤ k + 2) (hi : 1 ≤ i) :
    ∫ x : Fin (k + 1) → Fin 2, (pqNumber p q (x 0 : ℕ)) ^ i
        ∂(pqFermiDiracPMF hp hq hnk).toMeasure =
      q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 2) := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  rw [sum_toReal_mul_comp (pqFermiDiracPMF hp hq hnk) (fun x : Fin (k + 1) → Fin 2 ↦ x 0)
    (fun a : Fin 2 ↦ (pqNumber p q (a : ℕ)) ^ i)]
  rw [Fin.sum_univ_two, pqNumber_pow_finTwo hi 0, pqNumber_pow_finTwo hi 1]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, mul_zero, zero_add, mul_one,
    toReal_pqFermiDiracPMF_map_fst_one hp hq hnk]

/-- Inverted-parameter $(p^{-1}, q^{-1})$ expression for the first-coordinate $(p, q)$-moment
of `pqFermiDiracPMF` when $0 < p, q$:
$\mathbb{E}([X_1]_{p,q}^i) = p^{-(k + 2 - n)} [n]_{p^{-1}, q^{-1}} / [k + 2]_{p^{-1}, q^{-1}}$
(repairing the spurious $\tau_1^{k n}$ factor in `main.tex:629`). -/
theorem pq_fermiDirac_mean_fst_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {k n i : ℕ}
    (hnk : n ≤ k + 2) (hi : 1 ≤ i) :
    ∫ x : Fin (k + 1) → Fin 2, (pqNumber p q (x 0 : ℕ)) ^ i
        ∂(pqFermiDiracPMF hp hq.le hnk).toMeasure =
      p⁻¹ ^ (k + 2 - n) * pqNumber p⁻¹ q⁻¹ n / pqNumber p⁻¹ q⁻¹ (k + 2) := by
  rw [pq_fermiDirac_mean_fst hp hq.le hnk hi]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · rw [pqNumber_inv hp.ne' hq.ne' n, pqNumber_inv hp.ne' hq.ne' (k + 2)]
    have hexp : (k + 2 - 1 : ℕ) = (k + 2 - n) + (n - 1) := by omega
    rw [hexp, pow_add, mul_inv, mul_pow, inv_pow, inv_pow]
    have hqp : (1 / (q * p)) ^ (k + 2 - n) = (q ^ (k + 2 - n) * p ^ (k + 2 - n))⁻¹ := by
      rw [one_div, inv_pow, mul_pow]
    have hp0 : p ≠ 0 := hp.ne'
    have hq0 : q ≠ 0 := hq.ne'
    have hden : pqNumber p q (k + 2) ≠ 0 := (pqNumber_pos hp hq.le (by omega)).ne'
    field_simp
    rw [hqp]
    field_simp

/-- Exact variance of $[X_1]_{p,q}$ under `pqFermiDiracPMF` on `Fin (k + 1) → Fin 2` for
$0 < p$, $0 \le q$, and $n \le k + 2$ (`main.tex:634` repaired):
$\mathrm{Var}([X_1]_{p,q}) = \mu (1 - \mu)$ with
$\mu = q^{k + 2 - n} [n]_{p,q} / [k + 2]_{p,q}$. -/
theorem pq_fermiDirac_var_fst {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 2) :
    ProbabilityTheory.variance
        (fun x : Fin (k + 1) → Fin 2 ↦ pqNumber p q (x 0 : ℕ))
        (pqFermiDiracPMF hp hq hnk).toMeasure =
      (q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 2)) *
        (1 - q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 2)) := by
  set P := pqFermiDiracPMF hp hq hnk
  set X : (Fin (k + 1) → Fin 2) → ℝ := fun x ↦ pqNumber p q (x 0 : ℕ)
  set μ : ℝ := q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 2)
  have hmeas : Measurable X := measurable_of_countable _
  have hE1 : ∫ x, X x ∂P.toMeasure = μ := by
    simpa [X, μ] using pq_fermiDirac_mean_fst hp hq hnk (i := 1) le_rfl
  have hXsq : ∀ x, X x ^ 2 = X x := fun x ↦ by
    dsimp [X]
    rw [pqNumber_finTwo]
    split_ifs <;> norm_num
  rw [ProbabilityTheory.variance_eq_integral hmeas.aemeasurable, hE1]
  have heq : (fun x ↦ (X x - μ) ^ 2) = fun x ↦ (1 - 2 * μ) * X x + μ ^ 2 := by
    ext x
    calc
      (X x - μ) ^ 2 = X x ^ 2 - 2 * μ * X x + μ ^ 2 := by ring
      _ = X x - 2 * μ * X x + μ ^ 2 := by rw [hXsq x]
      _ = (1 - 2 * μ) * X x + μ ^ 2 := by ring
  rw [heq, PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  have hsum :
      (∑ x : Fin (k + 1) → Fin 2, (P x).toReal * ((1 - 2 * μ) * X x + μ ^ 2)) =
        (1 - 2 * μ) * (∑ x : Fin (k + 1) → Fin 2, (P x).toReal * X x) +
          μ ^ 2 * ∑ x : Fin (k + 1) → Fin 2, (P x).toReal := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hE1_sum : ∑ x : Fin (k + 1) → Fin 2, (P x).toReal * X x = μ := by
    rw [← hE1, PMF.integral_eq_sum]
    simp only [smul_eq_mul]
  have htot : ∑ x : Fin (k + 1) → Fin 2, (P x).toReal = 1 := by
    simpa [PMF.toProbDist_apply] using (P.isProbDist_toProbDist).sum_eq_one
  rw [hsum, hE1_sum, htot]
  ring

end UnivariateMarginalAndMoments

section BivariateMarginalAndCovariance

private lemma sum_filter_fst_snd {k : ℕ} (f : (Fin (k + 2) → Fin 2) → ℝ) (x₁ x₂ : Fin 2) :
    (∑ x : Fin (k + 2) → Fin 2 with (x 0, x 1) = (x₁, x₂), f x) =
      ∑ tl : Fin k → Fin 2, f (Fin.cons x₁ (Fin.cons x₂ tl)) := by
  have hcons0 : ∀ (a : Fin 2) (r : Fin (k + 1) → Fin 2),
      Fin.cons (α := fun _ ↦ Fin 2) a r 0 = a := fun _ _ ↦ rfl
  have hcons1 : ∀ (a b : Fin 2) (tl : Fin k → Fin 2),
      Fin.cons (α := fun _ ↦ Fin 2) a (Fin.cons (α := fun _ ↦ Fin 2) b tl) 1 = b := by
    intro a b tl
    have h1 : (1 : Fin (k + 2)) = Fin.succ (0 : Fin (k + 1)) := by ext; simp
    rw [h1, Fin.cons_succ, Fin.cons_zero]
  rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (k + 2) ↦ Fin 2)).sum_comp,
    Fintype.sum_prod_type]
  dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single x₁]
  · rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).sum_comp, Fintype.sum_prod_type]
    dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single x₂]
    · refine Finset.sum_congr rfl fun tl _ ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦
        absurd (Prod.ext (hcons0 x₁ (Fin.cons x₂ tl)) (hcons1 x₁ x₂ tl)) h
    · intro hd₂ _ hne
      refine Finset.sum_eq_zero fun tl _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        absurd ((hcons1 x₁ hd₂ tl).symm.trans (Prod.mk.inj h).2) hne
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro hd₁ _ hne
    refine Finset.sum_eq_zero fun rest _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦
      absurd ((hcons0 hd₁ rest).symm.trans (Prod.mk.inj h).1) hne
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_bivariate_band_factor {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    {k n : ℕ} (hnk : n ≤ k + 3) (x₁ x₂ : Fin 2) (hyn : (x₁ : ℕ) + (x₂ : ℕ) ≤ n)
    (hm : n - ((x₁ : ℕ) + (x₂ : ℕ)) ≤ k + 1) (P Q : ℕ)
    (hQ : (k + 2) * (x₁ : ℕ) + (k + 1) * (x₂ : ℕ) +
        (n - ((x₁ : ℕ) + (x₂ : ℕ))) * (n - ((x₁ : ℕ) + (x₂ : ℕ)) - 1) / 2 =
      n * (n - 1) / 2 + Q)
    (hP : n * (k + 3 - n) = P + Q + (n - ((x₁ : ℕ) + (x₂ : ℕ))) *
        (k + 1 - (n - ((x₁ : ℕ) + (x₂ : ℕ))))) :
    (∑ tl : Fin k → Fin 2,
      ((pqFermiDiracPMF hp hq hnk) (Fin.cons x₁ (Fin.cons x₂ tl))).toReal) =
      (p ^ P * q ^ Q * pqBinom p q (k + 1) (n - ((x₁ : ℕ) + (x₂ : ℕ)))) /
        pqBinom p q (k + 3) n := by
  set m := n - ((x₁ : ℕ) + (x₂ : ℕ))
  have hstep : ∀ tl : Fin k → Fin 2,
      ((pqFermiDiracPMF hp hq hnk) (Fin.cons x₁ (Fin.cons x₂ tl))).toReal =
        if m - 1 ≤ binarySum tl ∧ binarySum tl ≤ m then
          (p ^ P * q ^ Q *
            (p ^ (m * (k + 1 - m) -
                (weightedDescSum (fun j ↦ (tl j : ℕ)) - m * (m - 1) / 2)) *
              q ^ (weightedDescSum (fun j ↦ (tl j : ℕ)) - m * (m - 1) / 2))) /
            pqBinom p q (k + 3) n
        else 0 := by
    intro tl
    rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
    have hbin :
        binarySum (Fin.cons x₁ (Fin.cons x₂ tl)) = (x₁ : ℕ) + (x₂ : ℕ) + binarySum tl := by
      rw [binarySum_cons, binarySum_cons, add_assoc]
    have hiff :
        (n - 1 ≤ (x₁ : ℕ) + (x₂ : ℕ) + binarySum tl ∧
            (x₁ : ℕ) + (x₂ : ℕ) + binarySum tl ≤ n) ↔
          (m - 1 ≤ binarySum tl ∧ binarySum tl ≤ m) := by omega
    have hwt :
        weightedDescSum (fun j : Fin (k + 2) ↦
            (Fin.cons (α := fun _ ↦ Fin 2) x₁ (Fin.cons x₂ tl) j : ℕ)) =
          (k + 2) * (x₁ : ℕ) + (k + 1) * (x₂ : ℕ) + weightedDescSum (fun j ↦ (tl j : ℕ)) := by
      rw [weightedDescSum_cons_finTwo x₁ (Fin.cons x₂ tl), weightedDescSum_cons_finTwo x₂ tl]
      ring
    rw [hbin, hwt]
    refine ite_congr (propext hiff) (fun hband ↦ ?_) (fun _ ↦ rfl)
    obtain ⟨hE_min, hE_le⟩ := band_weightedDescSum_bounds hm tl hband
    set W := weightedDescSum (fun j ↦ (tl j : ℕ))
    set E := W - m * (m - 1) / 2
    have hq_exp :
        (k + 2) * (x₁ : ℕ) + (k + 1) * (x₂ : ℕ) + W - n * (n - 1) / 2 = Q + E := by omega
    have hp_exp :
        n * (k + 2 + 1 - n) - (Q + E) = P + (m * (k + 1 - m) - E) := by
      have hk : k + 2 + 1 - n = k + 3 - n := by omega
      rw [hk]; omega
    rw [hq_exp, hp_exp, pow_add, pow_add]; ring
  simp_rw [hstep, ← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum,
    ← pq_hs1_band_repaired hp.ne' q hm]

/-- Exact bivariate marginal of $(X_1, X_2)$ under `pqFermiDiracPMF` on `Fin (k + 2) → Fin 2`
for $0 < p$, $0 \le q$, and $n \le k + 3$ (`main.tex:617` repaired). -/
theorem pq_fermiDirac_bivariate_marginal {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 3) (x₁ x₂ : Fin 2) :
    (((pqFermiDiracPMF hp hq hnk).map (fun x : Fin (k + 2) → Fin 2 ↦ (x 0, x 1)))
        (x₁, x₂)).toReal =
      if (x₁ : ℕ) + (x₂ : ℕ) ≤ n then
        (if x₁ = 0 then
          if x₂ = 0 then p ^ (2 * n) else p ^ n * q ^ (k + 2 - n)
         else
          if x₂ = 0 then p ^ (n - 1) * q ^ (k + 3 - n) else q ^ (2 * (k + 3 - n))) *
          pqBinom p q (k + 1) (n - ((x₁ : ℕ) + (x₂ : ℕ))) / pqBinom p q (k + 3) n
      else 0 := by
  rw [toReal_map_apply_sum, sum_filter_fst_snd]
  by_cases hyn : (x₁ : ℕ) + (x₂ : ℕ) ≤ n
  · simp only [hyn, ↓reduceIte]
    rcases le_or_gt (n - ((x₁ : ℕ) + (x₂ : ℕ))) (k + 1) with hm_le | hm_gt
    · have hx₁ : x₁ = 0 ∨ x₁ = 1 := by fin_cases x₁ <;> simp
      have hx₂ : x₂ = 0 ∨ x₂ = 1 := by fin_cases x₂ <;> simp
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
      · simp only [Fin.val_zero, add_zero, Nat.sub_zero, ↓reduceIte]
        have hm1 : n ≤ k + 1 := by simpa using hm_le
        refine (sum_bivariate_band_factor hp hq hnk 0 0 hyn hm_le (2 * n) 0
          (by simp) ?_).trans (by simp)
        simp only [Fin.val_zero, add_zero, Nat.sub_zero]
        have hk : k + 3 - n = 2 + (k + 1 - n) := by omega
        rw [hk, mul_add]; ring
      · have hn1 : 1 ≤ n := by simpa using hyn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
        have hm1 : m ≤ k + 1 := by simpa using hm_le
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.add_sub_cancel, ↓reduceIte, h10]
        refine (sum_bivariate_band_factor hp hq hnk 0 1 hyn hm_le (m + 1) (k + 2 - (m + 1))
          ?_ ?_).trans (by simp)
        · simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Nat.add_sub_cancel]
          rw [tri_succ_sub_tri m]
          omega
        · simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.add_sub_cancel]
          have hk1 : k + 3 - (m + 1) = 1 + (k + 1 - m) := by omega
          have hk2 : k + 2 - (m + 1) = k + 1 - m := by omega
          rw [hk1, hk2, mul_add, add_mul]
          ring
      · have hn1 : 1 ≤ n := by simpa using hyn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
        have hm1 : m ≤ k + 1 := by simpa using hm_le
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.val_one, Fin.val_zero, add_zero, Nat.add_sub_cancel, ↓reduceIte, h10]
        refine (sum_bivariate_band_factor hp hq hnk 1 0 hyn hm_le m (k + 3 - (m + 1))
          ?_ ?_).trans (by simp)
        · simp only [Fin.val_one, Fin.val_zero, mul_one, mul_zero, add_zero, Nat.add_sub_cancel]
          rw [tri_succ_sub_tri m]
          omega
        · simp only [Fin.val_one, Fin.val_zero, add_zero, Nat.add_sub_cancel]
          have hk1 : k + 3 - (m + 1) = 1 + (k + 1 - m) := by omega
          rw [hk1, mul_add, add_mul]
          ring
      · have hn2 : 2 ≤ n := by simpa using hyn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
        have hm1 : m ≤ k + 1 := by simpa using hm_le
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.val_one, ↓reduceIte, h10]
        rw [show m + 2 - (1 + 1) = m from rfl]
        refine (sum_bivariate_band_factor hp hq hnk 1 1 hyn hm_le 0 (2 * (k + 3 - (m + 2)))
          ?_ ?_).trans (by simp [show m + 2 - (1 + 1) = m from rfl])
        · simp only [Fin.val_one, mul_one]
          rw [show m + 2 - (1 + 1) = m from rfl, show m + 2 - 1 = m + 1 from rfl,
            tri_succ_sub_tri (m + 1), Nat.add_sub_cancel, tri_succ_sub_tri m]
          omega
        · simp only [Fin.val_one]
          rw [show m + 2 - (1 + 1) = m from rfl,
            show k + 3 - (m + 2) = k + 1 - m from by omega]
          ring
    · rw [pqBinom_eq_zero_of_lt p q hm_gt, mul_zero, zero_div]
      refine Finset.sum_eq_zero fun tl _ ↦ ?_
      rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
      have hbin :
          binarySum (Fin.cons x₁ (Fin.cons x₂ tl)) = (x₁ : ℕ) + (x₂ : ℕ) + binarySum tl := by
        rw [binarySum_cons, binarySum_cons, add_assoc]
      have hbin_le : binarySum tl ≤ k := by
        rw [binarySum_def]
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
          fun j _ ↦ Nat.lt_succ_iff.mp (tl j).2
      rw [hbin, ite_eq_right_iff]; intro hband; omega
  · simp only [hyn, ↓reduceIte]
    refine Finset.sum_eq_zero fun tl _ ↦ ?_
    rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def]
    have hbin :
        binarySum (Fin.cons x₁ (Fin.cons x₂ tl)) = (x₁ : ℕ) + (x₂ : ℕ) + binarySum tl := by
      rw [binarySum_cons, binarySum_cons, add_assoc]
    rw [hbin, ite_eq_right_iff]; intro hband; omega

/-- Exact weighted second-coordinate moment $\mathbb{E}((p/q)^{X_1} [X_2]_{p,q}^i)$ under
`pqFermiDiracPMF` on `Fin (k + 2) → Fin 2` for $0 < p, q$, $i \ge 1$, and $n \le k + 2$
(`main.tex:640` repaired): equals $p q^{k + 2 - n} [n]_{p,q} / [k + 3]_{p,q}$. -/
theorem pq_fermiDirac_weighted_snd {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {k n i : ℕ}
    (hnk : n ≤ k + 2) (hi : 1 ≤ i) :
    ∫ x : Fin (k + 2) → Fin 2,
        (p / q) ^ (x 0 : ℕ) * (pqNumber p q (x 1 : ℕ)) ^ i
        ∂(pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk)).toMeasure =
      p * q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 3) := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  rw [sum_toReal_mul_comp (pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk))
    (fun x : Fin (k + 2) → Fin 2 ↦ (x 0, x 1))
    (fun ab : Fin 2 × Fin 2 ↦ (p / q) ^ (ab.1 : ℕ) * (pqNumber p q (ab.2 : ℕ)) ^ i)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [pqNumber_pow_finTwo hi 0, pqNumber_pow_finTwo hi 1]
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01_ne, ↓reduceIte, mul_zero, zero_add, mul_one, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one]
  rw [pq_fermiDirac_bivariate_marginal hp hq.le (Nat.le_succ_of_le hnk) 0 1,
    pq_fermiDirac_bivariate_marginal hp hq.le (Nat.le_succ_of_le hnk) 1 1]
  rcases lt_or_ge n 2 with hn2 | hn2
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn1 : n = 1 := by omega
      subst hn1
      have h01 : ((0 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) ≤ 1 := by decide
      have h11 : ¬ (((1 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) ≤ 1) := by decide
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h11)]
      simp only [↓reduceIte, h10, Fin.val_zero, Fin.val_one, zero_add, Nat.sub_self,
        pqBinom_zero_right, mul_one, pow_one, zero_mul, add_zero]
      have hrat := pqBinom_div_succ hp hq.le (m := k + 2) (n := 1) le_rfl (by omega)
      rw [Nat.sub_self, pqBinom_zero_right] at hrat
      rw [← pqBinom_zero_right p q (k + 1), show k + 2 + 1 = k + 3 from rfl] at hrat
      calc
        p * q ^ (k + 2 - 1) / pqBinom p q (k + 3) 1
          = p * q ^ (k + 2 - 1) * (pqBinom p q (k + 1) 0 / pqBinom p q (k + 3) 1) := by
              rw [pqBinom_zero_right]; ring
        _ = p * q ^ (k + 2 - 1) * (pqNumber p q 1 / pqNumber p q (k + 3)) := by rw [hrat]
        _ = p * q ^ (k + 2 - 1) * pqNumber p q 1 / pqNumber p q (k + 3) := by ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have h01 : ((0 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) ≤ m + 2 := by simp
    have h11 : ((1 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) ≤ m + 2 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h11 h)]
    simp only [↓reduceIte, h10, Fin.val_zero, Fin.val_one, zero_add]
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - (1 + 1) = m := by omega
    have hq_exp1 : k + 2 - (m + 2) = k - m := by omega
    have hq_exp2 : 2 * (k + 3 - (m + 2)) = 1 + (k - m) + (k + 1 - m) := by omega
    have hq_pow : q ^ (2 * (k + 3 - (m + 2))) = q * q ^ (k - m) * q ^ (k + 1 - m) := by
      rw [hq_exp2, pow_add, pow_add, pow_one]
    rw [hsub1, hsub2, hq_exp1, hq_pow]
    have hq0 : q ≠ 0 := hq.ne'
    have hcomb :
        p ^ (m + 2) * q ^ (k - m) * pqBinom p q (k + 1) (m + 1) / pqBinom p q (k + 3) (m + 2) +
          (q * q ^ (k - m) * q ^ (k + 1 - m) * pqBinom p q (k + 1) m /
            pqBinom p q (k + 3) (m + 2)) * (p / q) =
          (p * q ^ (k - m) *
            (p ^ (m + 1) * pqBinom p q (k + 1) (m + 1) +
              q ^ (k + 1 - m) * pqBinom p q (k + 1) m)) / pqBinom p q (k + 3) (m + 2) := by
      have hpow_p : p ^ (m + 2) = p * p ^ (m + 1) := by rw [pow_succ']
      rw [hpow_p]
      field_simp [hq0]
    rw [hcomb, ← pqBinom_pascal_alt p q (k + 1) m]
    have hrat := pqBinom_div_succ hp hq.le (m := k + 2) (n := m + 2) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 from rfl, show k + 2 + 1 = k + 3 from rfl] at hrat
    calc
      p * q ^ (k - m) * pqBinom p q (k + 2) (m + 1) / pqBinom p q (k + 3) (m + 2)
        = p * q ^ (k - m) * (pqBinom p q (k + 2) (m + 1) / pqBinom p q (k + 3) (m + 2)) := by ring
      _ = p * q ^ (k - m) * (pqNumber p q (m + 2) / pqNumber p q (k + 3)) := by rw [hrat]
      _ = p * q ^ (k - m) * pqNumber p q (m + 2) / pqNumber p q (k + 3) := by ring

/-- Exact weighted mixed moment $\mathbb{E}((p/q)^{X_1} [X_1]_{p,q}^{i_1} [X_2]_{p,q}^{i_2})$
under `pqFermiDiracPMF` on `Fin (k + 2) → Fin 2` for $0 < p, q$, $i_1, i_2 \ge 1$, and
$n \le k + 2$ (`main.tex:720` repaired). -/
theorem pq_fermiDirac_mixed_moment {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {k n i₁ i₂ : ℕ}
    (hnk : n ≤ k + 2) (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂) :
    ∫ x : Fin (k + 2) → Fin 2,
        (p / q) ^ (x 0 : ℕ) * (pqNumber p q (x 0 : ℕ)) ^ i₁ * (pqNumber p q (x 1 : ℕ)) ^ i₂
        ∂(pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk)).toMeasure =
      p * q ^ (2 * (k + 2 - n) + 1) * (pqNumber p q n * pqNumber p q (n - 1)) /
        (pqNumber p q (k + 3) * pqNumber p q (k + 2)) := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  rw [sum_toReal_mul_comp (pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk))
    (fun x : Fin (k + 2) → Fin 2 ↦ (x 0, x 1))
    (fun ab : Fin 2 × Fin 2 ↦
      (p / q) ^ (ab.1 : ℕ) * (pqNumber p q (ab.1 : ℕ)) ^ i₁ * (pqNumber p q (ab.2 : ℕ)) ^ i₂)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [pqNumber_pow_finTwo hi₁ 0, pqNumber_pow_finTwo hi₁ 1,
    pqNumber_pow_finTwo hi₂ 0, pqNumber_pow_finTwo hi₂ 1]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one, Fin.val_one, pow_one]
  rw [pq_fermiDirac_bivariate_marginal hp hq.le (Nat.le_succ_of_le hnk) 1 1]
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hnot : ¬ (((1 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) ≤ n) := by simp; omega
    have hnm1 : n - 1 = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hnm1, pqNumber_zero]
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have h2_le : ((1 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) ≤ m + 2 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2_le h)]
    simp only [h10, ↓reduceIte, Fin.val_one]
    have hsub1 : m + 2 - (1 + 1) = m := by omega
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    have hq_exp : 2 * (k + 3 - (m + 2)) = (2 * (k + 2 - (m + 2)) + 1) + 1 := by omega
    rw [hsub1, hsub2, hq_exp, pow_add, pow_one]
    have hq0 : q ≠ 0 := hq.ne'
    have hrat1 := pqBinom_div_succ hp hq.le (m := k + 1) (n := m + 1) (Nat.succ_pos m) (by omega)
    have hrat2 := pqBinom_div_succ hp hq.le (m := k + 2) (n := m + 2) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hrat1
    rw [show k + 1 + 1 = k + 2 from rfl] at hrat1
    rw [show m + 2 - 1 = m + 1 from rfl, show k + 2 + 1 = k + 3 from rfl] at hrat2
    have hden : pqBinom p q (k + 2) (m + 1) ≠ 0 := (pqBinom_pos hp hq.le (by omega)).ne'
    have hrat :
        pqBinom p q (k + 1) m / pqBinom p q (k + 3) (m + 2) =
          (pqNumber p q (m + 2) * pqNumber p q (m + 1)) /
            (pqNumber p q (k + 3) * pqNumber p q (k + 2)) := by
      calc
        pqBinom p q (k + 1) m / pqBinom p q (k + 3) (m + 2)
          = (pqBinom p q (k + 1) m / pqBinom p q (k + 2) (m + 1)) *
              (pqBinom p q (k + 2) (m + 1) / pqBinom p q (k + 3) (m + 2)) := by field_simp [hden]
        _ = (pqNumber p q (m + 1) / pqNumber p q (k + 2)) *
              (pqNumber p q (m + 2) / pqNumber p q (k + 3)) := by rw [hrat1, hrat2]
        _ = (pqNumber p q (m + 2) * pqNumber p q (m + 1)) /
              (pqNumber p q (k + 3) * pqNumber p q (k + 2)) := by ring
    calc
      q ^ (2 * (k + 2 - (m + 2)) + 1) * q * pqBinom p q (k + 1) m /
          pqBinom p q (k + 3) (m + 2) * (p / q)
        = p * q ^ (2 * (k + 2 - (m + 2)) + 1) *
            (pqBinom p q (k + 1) m / pqBinom p q (k + 3) (m + 2)) := by field_simp [hq0]
      _ = p * q ^ (2 * (k + 2 - (m + 2)) + 1) *
            ((pqNumber p q (m + 2) * pqNumber p q (m + 1)) /
              (pqNumber p q (k + 3) * pqNumber p q (k + 2))) := by rw [hrat]
      _ = p * q ^ (2 * (k + 2 - (m + 2)) + 1) *
            (pqNumber p q (m + 2) * pqNumber p q (m + 1)) /
            (pqNumber p q (k + 3) * pqNumber p q (k + 2)) := by ring

/-- Exact weighted covariance $\mathrm{Cov}([X_1]_{p,q}, (p/q)^{X_1} [X_2]_{p,q})$ under
`pqFermiDiracPMF` on `Fin (k + 2) → Fin 2` for $0 < p, q$ and $n \le k + 2$
(`main.tex:644` repaired). -/
theorem pq_fermiDirac_cov {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {k n : ℕ}
    (hnk : n ≤ k + 2) :
    ProbabilityTheory.covariance
        (fun x : Fin (k + 2) → Fin 2 ↦ pqNumber p q (x 0 : ℕ))
        (fun x : Fin (k + 2) → Fin 2 ↦ (p / q) ^ (x 0 : ℕ) * pqNumber p q (x 1 : ℕ))
        (pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk)).toMeasure =
      (p * q ^ (2 * (k + 2 - n) + 1) * pqNumber p q n *
        (pqNumber p q (n - 1) * pqNumber p q (k + 3) -
          pqNumber p q n * pqNumber p q (k + 2))) /
        ((pqNumber p q (k + 3)) ^ 2 * pqNumber p q (k + 2)) := by
  set P := pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk)
  set X : (Fin (k + 2) → Fin 2) → ℝ := fun x ↦ pqNumber p q (x 0 : ℕ)
  set Y : (Fin (k + 2) → Fin 2) → ℝ := fun x ↦ (p / q) ^ (x 0 : ℕ) * pqNumber p q (x 1 : ℕ)
  have hmeasX : Measurable X := measurable_of_countable _
  have hmeasY : Measurable Y := measurable_of_countable _
  have hLpX : MeasureTheory.MemLp X 2 P.toMeasure := by
    refine MeasureTheory.MemLp.of_bound hmeasX.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp [X]
    rw [pqNumber_finTwo]
    split_ifs <;> norm_num
  have hLpY : MeasureTheory.MemLp Y 2 P.toMeasure := by
    refine MeasureTheory.MemLp.of_bound hmeasY.aestronglyMeasurable (max 1 (p / q)) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp [Y]
    rw [pqNumber_finTwo, abs_of_nonneg (by
      refine mul_nonneg (pow_nonneg (div_pos hp hq).le _) ?_
      split_ifs <;> norm_num)]
    have h0 : (x 0 : ℕ) = 0 ∨ (x 0 : ℕ) = 1 := by
      have := (x 0).2
      omega
    rcases h0 with h0 | h0 <;> split_ifs <;> simp [h0]
  rw [ProbabilityTheory.covariance_eq_sub hLpX hLpY]
  have hEX : ∫ x, X x ∂P.toMeasure =
      q ^ (k + 3 - n) * pqNumber p q n / pqNumber p q (k + 3) := by
    simpa [X] using
      pq_fermiDirac_mean_fst hp hq.le (k := k + 1) (Nat.le_succ_of_le hnk) (i := 1) le_rfl
  have hEY : ∫ x, Y x ∂P.toMeasure =
      p * q ^ (k + 2 - n) * pqNumber p q n / pqNumber p q (k + 3) := by
    simpa [Y] using pq_fermiDirac_weighted_snd hp hq hnk (i := 1) le_rfl
  have hEXY : ∫ x, (X * Y) x ∂P.toMeasure =
      p * q ^ (2 * (k + 2 - n) + 1) * (pqNumber p q n * pqNumber p q (n - 1)) /
        (pqNumber p q (k + 3) * pqNumber p q (k + 2)) := by
    have hfun : (fun x ↦ (X * Y) x) =
        fun x ↦ (p / q) ^ (x 0 : ℕ) * (pqNumber p q (x 0 : ℕ)) ^ 1 *
          (pqNumber p q (x 1 : ℕ)) ^ 1 := by
      ext x; dsimp [X, Y]; ring
    rw [hfun]
    exact pq_fermiDirac_mixed_moment hp hq hnk le_rfl le_rfl
  rw [hEXY, hEX, hEY]
  have hk2 : pqNumber p q (k + 2) ≠ 0 := (pqNumber_pos hp hq.le (by omega)).ne'
  have hk3 : pqNumber p q (k + 3) ≠ 0 := (pqNumber_pos hp hq.le (by omega)).ne'
  have hexp : q ^ (k + 3 - n) = q ^ (k + 2 - n) * q := by
    rw [show k + 3 - n = (k + 2 - n) + 1 from by omega, pow_succ]
  have h2exp : q ^ (2 * (k + 2 - n) + 1) = q ^ (k + 2 - n) * q ^ (k + 2 - n) * q := by
    rw [show 2 * (k + 2 - n) + 1 = (k + 2 - n) + (k + 2 - n) + 1 from by omega,
      pow_succ, pow_add]
  rw [hexp, h2exp]
  field_simp

/-- Simplified negative-correlation form of `pq_fermiDirac_cov` for $1 \le n \le k + 2$:
$\mathrm{Cov}([X_1]_{p,q}, (p/q)^{X_1} [X_2]_{p,q}) =
-\frac{p^n q^{2k + 4 - n} [n]_{p,q} [k + 3 - n]_{p,q}}{[k + 3]_{p,q}^2 [k + 2]_{p,q}}$. -/
theorem pq_fermiDirac_cov_eq_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {k n : ℕ}
    (hn : 1 ≤ n) (hnk : n ≤ k + 2) :
    ProbabilityTheory.covariance
        (fun x : Fin (k + 2) → Fin 2 ↦ pqNumber p q (x 0 : ℕ))
        (fun x : Fin (k + 2) → Fin 2 ↦ (p / q) ^ (x 0 : ℕ) * pqNumber p q (x 1 : ℕ))
        (pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk)).toMeasure =
      -(p ^ n * q ^ (2 * k + 4 - n) * pqNumber p q n * pqNumber p q (k + 3 - n)) /
        ((pqNumber p q (k + 3)) ^ 2 * pqNumber p q (k + 2)) := by
  rw [pq_fermiDirac_cov hp hq hnk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hdet := pqNumber_det_identity p q (n := m) (d := k + 2) (by omega)
  rw [show k + 2 + 1 = k + 3 from rfl] at hdet
  rw [hdet]
  have hp_pow : p ^ (m + 1) = p * p ^ m := pow_succ' p m
  have hexp_q : 2 * k + 4 - (m + 1) = (2 * (k + 2 - (m + 1)) + 1) + m := by omega
  have hq_pow : q ^ (2 * k + 4 - (m + 1)) = q ^ (2 * (k + 2 - (m + 1)) + 1) * q ^ m := by
    rw [hexp_q, pow_add]
  have hsub : k + 3 - (m + 1) = k + 2 - m := by omega
  rw [hsub, hp_pow, hq_pow, mul_pow]
  ring

/-- Nonpositivity of the weighted covariance
$\mathrm{Cov}([X_1]_{p,q}, (p/q)^{X_1} [X_2]_{p,q}) \le 0$ for $0 < p, q$ and $n \le k + 2$. -/
theorem pq_fermiDirac_cov_nonpos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {k n : ℕ}
    (hnk : n ≤ k + 2) :
    ProbabilityTheory.covariance
        (fun x : Fin (k + 2) → Fin 2 ↦ pqNumber p q (x 0 : ℕ))
        (fun x : Fin (k + 2) → Fin 2 ↦ (p / q) ^ (x 0 : ℕ) * pqNumber p q (x 1 : ℕ))
        (pqFermiDiracPMF hp hq.le (Nat.le_succ_of_le hnk)).toMeasure ≤ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pq_fermiDirac_cov hp hq hnk]
  · rw [pq_fermiDirac_cov_eq_neg hp hq hn hnk]
    have hnum : 0 ≤ p ^ n * q ^ (2 * k + 4 - n) * pqNumber p q n * pqNumber p q (k + 3 - n) := by
      have h1 : 0 ≤ pqNumber p q n := (pqNumber_pos hp hq.le hn).le
      have h2 : 0 ≤ pqNumber p q (k + 3 - n) := (pqNumber_pos hp hq.le (by omega)).le
      positivity
    have hden : 0 < (pqNumber p q (k + 3)) ^ 2 * pqNumber p q (k + 2) := by
      have h1 : 0 < pqNumber p q (k + 3) := pqNumber_pos hp hq.le (by omega)
      have h2 : 0 < pqNumber p q (k + 2) := pqNumber_pos hp hq.le (by omega)
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le

end BivariateMarginalAndCovariance

end Papers.arxiv_2305_18194
