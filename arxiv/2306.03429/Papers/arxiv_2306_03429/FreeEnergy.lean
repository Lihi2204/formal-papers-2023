module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_03429.AlternatingSystem
public import Papers.arxiv_2306_03429.CayleyTree
public import Papers.arxiv_2306_03429.HardCoreModel
public import Papers.arxiv_2306_03429.SplittingGibbsMeasure

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sphere Color Counts and Repaired Free Energy of Alternating Gibbs Measures

This module formalizes Section 5 and Theorem 7 of `arXiv:2306.03429v1` (`HC-2-AGM.tex`):
1. Sphere color-count recurrences $(\alpha_n, \beta_n)$, exact closed forms retaining the
   transient $(m + r - k)^n$ term, asymptotic sphere-to-ball densities for $0 < m + r < 2k$, and
   non-convergence at $m = r = 0$.
2. Closed-form alternating partition function $Z_{n+1}$, the repaired free-energy limit theorem
   for $0 < m + r < 2k$, and the odd/even subsequential limits and non-convergence at
   $m = r = 0$ when $h \ne l$.
3. Explicit counterexamples to the unconditioned Section 5 formulas and to the closed-form formula
   on $[\lambda_{\mathrm{cr}}^{(1)}, 1]$, $-\infty$ divergence claims, $m = r = 0$ boundary case,
   and $C_k^{m+1}\lambda_{\mathrm{cr}} \le 2^k$ condition of Theorem 7.

## Main declarations

* `Papers.arxiv_2306_03429.altAlpha`, `Papers.arxiv_2306_03429.altBeta`,
  `Papers.arxiv_2306_03429.freeEnergyApprox`: sphere color counts and finite-volume free
  energy per site.
* `Papers.arxiv_2306_03429.altAlpha_add_altBeta`, `Papers.arxiv_2306_03429.altAlpha_succ`,
  `Papers.arxiv_2306_03429.altBeta_succ`, `Papers.arxiv_2306_03429.altAlpha_cast_eq`,
  `Papers.arxiv_2306_03429.altBeta_cast_eq`: recurrences and exact closed forms.
* `Papers.arxiv_2306_03429.tendsto_mul_altAlpha_div`,
  `Papers.arxiv_2306_03429.tendsto_mul_altBeta_div`,
  `Papers.arxiv_2306_03429.not_exists_tendsto_mul_altAlpha_div_zero_zero`,
  `Papers.arxiv_2306_03429.not_exists_tendsto_mul_altBeta_div_zero_zero`: asymptotic
  sphere-to-ball densities for $0 < m + r < 2k$ and non-convergence at $m = r = 0$.
* `Papers.arxiv_2306_03429.halfPartitionFn_altField_eq`,
  `Papers.arxiv_2306_03429.tendsto_freeEnergyApprox_altField`: exact alternating partition
  function and repaired free-energy limit for $0 < m + r < 2k$.
* `Papers.arxiv_2306_03429.tendsto_freeEnergyApprox_zero_zero_odd`,
  `Papers.arxiv_2306_03429.tendsto_freeEnergyApprox_zero_zero_even`,
  `Papers.arxiv_2306_03429.tendsto_freeEnergyApprox_zero_zero_diag`,
  `Papers.arxiv_2306_03429.not_exists_tendsto_freeEnergyApprox_zero_zero_of_ne`: odd/even
  subsequential limits, diagonal convergence, and non-convergence for $h \ne l$ at $m = r = 0$.
* `Papers.arxiv_2306_03429.altBeta_one_zero_zero_ne`,
  `Papers.arxiv_2306_03429.altAlpha_zero_zero_even`,
  `Papers.arxiv_2306_03429.altAlpha_zero_zero_odd`,
  `Papers.arxiv_2306_03429.altBeta_zero_zero_even`,
  `Papers.arxiv_2306_03429.altBeta_zero_zero_odd`,
  `Papers.arxiv_2306_03429.freeEnergyApprox_altField_bounded_below`,
  `Papers.arxiv_2306_03429.not_tendsto_freeEnergyApprox_atBot`,
  `Papers.arxiv_2306_03429.theorem7a_zero_zero_counterexample`,
  `Papers.arxiv_2306_03429.theorem7b_zero_zero_counterexample`,
  `Papers.arxiv_2306_03429.theorem7a_finite_formula_counterexample`,
  `Papers.arxiv_2306_03429.theorem7b_hyp_counterexample`: refutations of the Section 5
  transient-free formulas and Theorem 7 closed-form, oscillation, divergence, and parameter claims.

## Source correspondence

Formalizes Section 5 (`HC-2-AGM.tex`, lines 931–1044, equations `\label{fe1}`, and Theorem 7) of
`arXiv:2306.03429v1`.

## Formalization Notes

Several statement discrepancies in Section 5 (`HC-2-AGM.tex`, lines 997–1043) of
`arXiv:2306.03429v1` are resolved formally:
1. Equations on lines 998–1006 omit the transient $(m + r - k)^n$ term in $(\alpha_n, \beta_n)$
   and conclude $\beta_1 = \frac{(k - m)k}{2k - m - r}$ (`altBeta_one_zero_zero_ne` refutes this
   at $m = r = 0$). The exact formulas (`altAlpha_cast_eq`, `altBeta_cast_eq`) retain
   $(m + r - k)^n$, which vanishes in density when $0 < m + r < 2k$ (`tendsto_mul_altAlpha_div`,
   `tendsto_mul_altBeta_div`), whereas at $m = r = 0$ the sphere-to-ball ratios oscillate between
   $0$ and $(k - 1)/k$ and fail to converge (`altAlpha_zero_zero_even`, `altAlpha_zero_zero_odd`,
   `not_exists_tendsto_mul_altAlpha_div_zero_zero`,
   `not_exists_tendsto_mul_altBeta_div_zero_zero`).
2. Equations `\label{new1}`–`\label{law}` and Theorem 7 replace the compatible tree partition
   function $Z_{n+1} = (1 + \lambda h) \prod_{j=0}^n (h^{-\alpha_j} l^{-\beta_j})$
   (`halfPartitionFn_altField_eq`) with $h^{\alpha_n} l^{\beta_n} \sum_{i=0}^{|V_n|}
   \lambda^{C_{|V_n|}^i}$, introducing a spurious $(k - 1)$ factor, a sign flip on $\ln l$, and a
   claimed $-\infty$ divergence for $\lambda > 1$. On $[\lambda_{\mathrm{cr}}^{(1)}, 1]$,
   Theorem 7a's finite closed-form formula has the wrong sign on non-diagonal solutions and fails
   already at $k = 8, m = r = 1, \lambda = \beta = 1$ (`theorem7a_finite_formula_counterexample`).
   For all $\lambda > 0$, $\beta > 0$, and $0 < m + r < 2k$, the finite-volume free energy
   converges to $\frac{(k - r)\ln h + (k - m)\ln l}{\beta k (2k - m - r)}$
   (`tendsto_freeEnergyApprox_altField`) and is uniformly bounded below for all $m, r$
   (`freeEnergyApprox_altField_bounded_below`, `not_tendsto_freeEnergyApprox_atBot`). At the
   included boundary $m = r = 0$, the odd and even subsequences converge to
   $\frac{k \ln h + \ln l}{\beta k (k + 1)}$ and $\frac{\ln h + k \ln l}{\beta k (k + 1)}$
   (`tendsto_freeEnergyApprox_zero_zero_odd`, `tendsto_freeEnergyApprox_zero_zero_even`), so the
   full limit exists when $h = l$ (`tendsto_freeEnergyApprox_zero_zero_diag`) but fails to exist
   whenever $h \ne l$ (`not_exists_tendsto_freeEnergyApprox_zero_zero_of_ne`,
   `theorem7a_zero_zero_counterexample`, `theorem7b_zero_zero_counterexample`).
3. Theorem 7b states the hypothesis $C_k^{m+1}\lambda_{\mathrm{cr}} \le 2^k$ (miscopied from
   $C_k^{m+1} < \lambda_{\mathrm{cr}} \le 2^k$ on line 743), which fails already at
   $k = 3, m = 1, r = 0, \lambda_{\mathrm{cr}} = 27/4$ (`theorem7b_hyp_counterexample`).
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2306_03429

/-! ### Section 1: Sphere Color-Count Recurrences and Exact Closed Forms -/

/-- Number $\alpha_n$ of depth-`n` vertices colored `true` (`h`) under `altColor k m r true`. -/
def altAlpha (k m r n : ℕ) : ℕ :=
  ((halfSphere k n).filter fun x ↦ altColor k m r true x = true).card

/-- Unfolding equation for `altAlpha`. -/
theorem altAlpha_def (k m r n : ℕ) :
    altAlpha k m r n = ((halfSphere k n).filter fun x ↦ altColor k m r true x = true).card := by
  rfl

/-- Number $\beta_n$ of depth-`n` vertices colored `false` (`l`) under `altColor k m r true`. -/
def altBeta (k m r n : ℕ) : ℕ :=
  ((halfSphere k n).filter fun x ↦ altColor k m r true x = false).card

/-- Unfolding equation for `altBeta`. -/
theorem altBeta_def (k m r n : ℕ) :
    altBeta k m r n = ((halfSphere k n).filter fun x ↦ altColor k m r true x = false).card := by
  rfl

/-- Finite-volume free energy per site $-\frac{\ln Z_n}{\beta |V_n|}$ on `halfBall k n` at activity
`lam` and inverse temperature `beta`. -/
noncomputable def freeEnergyApprox (k n : ℕ) (lam beta : ℝ) (z : HalfTree k → ℝ) : ℝ :=
  -(Real.log (halfPartitionFn k n lam z)) / (beta * ((halfBall k n).card : ℝ))

/-- Unfolding equation for `freeEnergyApprox`. -/
theorem freeEnergyApprox_def (k n : ℕ) (lam beta : ℝ) (z : HalfTree k → ℝ) :
    freeEnergyApprox k n lam beta z =
      -(Real.log (halfPartitionFn k n lam z)) / (beta * ((halfBall k n).card : ℝ)) := by
  rfl

/-- At depth `0`, the root `[]` has color `true`, so `altAlpha k m r 0 = 1`. -/
@[simp, grind =]
theorem altAlpha_zero (k m r : ℕ) : altAlpha k m r 0 = 1 := by
  rw [altAlpha_def, halfSphere_zero]
  have hfilt : (({[]} : Finset (HalfTree k)).filter fun x ↦ altColor k m r true x = true) =
      {[]} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact altColor_nil k m r true
  rw [hfilt, Finset.card_singleton]

/-- At depth `0`, no vertex has color `false`, so `altBeta k m r 0 = 0`. -/
@[simp, grind =]
theorem altBeta_zero (k m r : ℕ) : altBeta k m r 0 = 0 := by
  rw [altBeta_def, halfSphere_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rw [Finset.mem_singleton.1 hx, altColor_nil]
  decide

/-- Sphere partition identity $\alpha_n + \beta_n = k^n$. -/
theorem altAlpha_add_altBeta (k m r n : ℕ) :
    altAlpha k m r n + altBeta k m r n = k ^ n := by
  rw [altAlpha_def, altBeta_def]
  have hneg : ((halfSphere k n).filter fun x ↦ altColor k m r true x = false) =
      (halfSphere k n).filter fun x ↦ ¬ altColor k m r true x = true := by
    ext x
    simp
  rw [hneg, Finset.card_filter_add_card_filter_not, card_halfSphere]

private lemma card_fin_lt_nat {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < m).card = m := by
  have himg : (Finset.univ.filter fun i : Fin k ↦ i.1 < m) =
      Finset.univ.image (Fin.castLE hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private lemma card_fin_le_nat {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ r ≤ i.1).card = k - r := by
  have hcompl : (Finset.univ.filter fun i : Fin k ↦ r ≤ i.1) =
      (Finset.univ.filter fun i : Fin k ↦ i.1 < r)ᶜ := by
    ext i
    simp [not_lt]
  rw [hcompl, Finset.card_compl, card_fin_lt_nat hr, Fintype.card_fin]

/-- One-step recurrence $\alpha_{n+1} = m \alpha_n + (k - r) \beta_n$ for `m ≤ k` and `r ≤ k`. -/
theorem altAlpha_succ {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k) (n : ℕ) :
    altAlpha k m r (n + 1) = m * altAlpha k m r n + (k - r) * altBeta k m r n := by
  rw [altAlpha_def, halfSphere_succ, Finset.filter_biUnion]
  have hdisj : (halfSphere k n : Set (HalfTree k)).PairwiseDisjoint
      (fun x ↦ (halfSucc x).filter fun y ↦ altColor k m r true y = true) := by
    intro x _ y _ hxy
    exact (disjoint_halfSucc hxy).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_biUnion hdisj]
  have hstep : ∀ x : HalfTree k,
      ((halfSucc x).filter fun y ↦ altColor k m r true y = true).card =
        if altColor k m r true x = true then m else k - r := by
    intro x
    rw [halfSucc_def, Finset.filter_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1)]
    cases hx : altColor k m r true x
    · simp only [altColor_cons, hx, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact card_fin_le_nat hr
    · simp only [altColor_cons, hx, ↓reduceIte, decide_eq_true_eq]
      exact card_fin_lt_nat hm
  simp_rw [hstep]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ m,
    mul_comm _ (k - r), ← altAlpha_def]
  have hneg : ((halfSphere k n).filter fun x ↦ ¬ altColor k m r true x = true) =
      (halfSphere k n).filter fun x ↦ altColor k m r true x = false := by
    ext x
    simp
  rw [hneg, ← altBeta_def]

/-- One-step recurrence $\beta_{n+1} = (k - m) \alpha_n + r \beta_n$ for `m ≤ k` and `r ≤ k`. -/
theorem altBeta_succ {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k) (n : ℕ) :
    altBeta k m r (n + 1) = (k - m) * altAlpha k m r n + r * altBeta k m r n := by
  have hsum1 := altAlpha_add_altBeta k m r (n + 1)
  have hsum0 := altAlpha_add_altBeta k m r n
  have ha := altAlpha_succ hm hr n
  rw [pow_succ', ← hsum0] at hsum1
  zify [hm, hr] at hsum1 ha ⊢
  linarith

/-- At `m = r = 0` and `0 < k`, `altBeta k 0 0 1 = k ≠ k * k / (2 * k)`, showing that the
transient `(m + r - k)^n` term in `altBeta` does not vanish at `n = 1`. -/
theorem altBeta_one_zero_zero_ne {k : ℕ} (hk : 0 < k) :
    (altBeta k 0 0 1 : ℝ) ≠ ((k : ℝ) * (k : ℝ)) / ((2 * k : ℝ)) := by
  rw [altBeta_succ (Nat.zero_le k) (Nat.zero_le k) 0, altAlpha_zero, altBeta_zero,
    Nat.sub_zero, mul_one, zero_mul, add_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  intro heq
  have hden : 2 * (k : ℝ) ≠ 0 := by positivity
  have hmul : (k : ℝ) * (2 * (k : ℝ)) = (k : ℝ) * (k : ℝ) := (eq_div_iff hden).1 heq
  nlinarith

/-- At `m = r = 0`, even spheres are monochromatic of color `true`: $\alpha_{2j} = k^{2j}$. -/
theorem altAlpha_zero_zero_even (k j : ℕ) :
    altAlpha k 0 0 (2 * j) = k ^ (2 * j) := by
  rw [altAlpha_def]
  have hfilt : ((halfSphere k (2 * j)).filter fun x ↦ altColor k 0 0 true x = true) =
      halfSphere k (2 * j) := by
    refine Finset.filter_eq_self.2 fun x hx ↦ ?_
    rw [altColor_zero_zero, (mem_halfSphere k (2 * j) x).1 hx]
    simp
  rw [hfilt, card_halfSphere]

/-- At `m = r = 0`, odd spheres contain no `true`-colored vertices: $\alpha_{2j+1} = 0$. -/
theorem altAlpha_zero_zero_odd (k j : ℕ) :
    altAlpha k 0 0 (2 * j + 1) = 0 := by
  rw [altAlpha_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rw [altColor_zero_zero, (mem_halfSphere k (2 * j + 1) x).1 hx]
  simp [Nat.add_mod]

/-- At `m = r = 0`, even spheres contain no `false`-colored vertices: $\beta_{2j} = 0$. -/
theorem altBeta_zero_zero_even (k j : ℕ) :
    altBeta k 0 0 (2 * j) = 0 := by
  have h := altAlpha_add_altBeta k 0 0 (2 * j)
  rw [altAlpha_zero_zero_even] at h
  omega

/-- At `m = r = 0`, odd spheres are monochromatic of color `false`: $\beta_{2j+1} = k^{2j+1}$. -/
theorem altBeta_zero_zero_odd (k j : ℕ) :
    altBeta k 0 0 (2 * j + 1) = k ^ (2 * j + 1) := by
  have h := altAlpha_add_altBeta k 0 0 (2 * j + 1)
  rw [altAlpha_zero_zero_odd, zero_add] at h
  exact h

private lemma altAlpha_altBeta_cast_aux {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k)
    (hmr : m + r < 2 * k) (n : ℕ) :
    (altAlpha k m r n : ℝ) =
        (((k - r : ℕ) : ℝ) * (k : ℝ) ^ n +
          ((k - m : ℕ) : ℝ) * ((m : ℝ) + (r : ℝ) - (k : ℝ)) ^ n) /
          ((2 * k - m - r : ℕ) : ℝ) ∧
      (altBeta k m r n : ℝ) =
        ((k - m : ℕ) : ℝ) * ((k : ℝ) ^ n - ((m : ℝ) + (r : ℝ) - (k : ℝ)) ^ n) /
          ((2 * k - m - r : ℕ) : ℝ) := by
  have hD_nat : 0 < 2 * k - m - r := by omega
  have hD : (((2 * k - m - r : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hD_nat.ne'
  have hkr : (((k - r : ℕ) : ℝ)) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr
  have hkm : (((k - m : ℕ) : ℝ)) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hm
  have hD_eq : (((2 * k - m - r : ℕ) : ℝ)) = 2 * (k : ℝ) - (m : ℝ) - (r : ℝ) := by
    have h1 : m ≤ 2 * k := by omega
    have h2 : r ≤ 2 * k - m := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat]
  induction n with
  | zero =>
    simp only [altAlpha_zero, Nat.cast_one, pow_zero, mul_one, altBeta_zero, Nat.cast_zero,
      sub_self, mul_zero, zero_div, and_true]
    rw [eq_div_iff hD, one_mul, hkr, hkm, hD_eq]
    ring
  | succ n ih =>
    rcases ih with ⟨iha, ihb⟩
    rw [altAlpha_succ hm hr n, altBeta_succ hm hr n]
    push_cast
    rw [iha, ihb]
    constructor
    · field_simp [hD]
      rw [hkr, hkm, pow_succ, pow_succ]
      ring
    · field_simp [hD]
      rw [hkr, hkm, pow_succ, pow_succ]
      ring

/-- Exact closed form in `ℝ` for $\alpha_n$ when `m ≤ k`, `r ≤ k`, and `m + r < 2 * k`,
including the transient `(m + r - k)^n` term. -/
theorem altAlpha_cast_eq {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r < 2 * k)
    (n : ℕ) :
    (altAlpha k m r n : ℝ) =
      (((k - r : ℕ) : ℝ) * (k : ℝ) ^ n +
        ((k - m : ℕ) : ℝ) * ((m : ℝ) + (r : ℝ) - (k : ℝ)) ^ n) /
        ((2 * k - m - r : ℕ) : ℝ) :=
  (altAlpha_altBeta_cast_aux hm hr hmr n).1

/-- Exact closed form in `ℝ` for $\beta_n$ when `m ≤ k`, `r ≤ k`, and `m + r < 2 * k`,
including the transient `(m + r - k)^n` term. -/
theorem altBeta_cast_eq {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r < 2 * k)
    (n : ℕ) :
    (altBeta k m r n : ℝ) =
      ((k - m : ℕ) : ℝ) * ((k : ℝ) ^ n - ((m : ℝ) + (r : ℝ) - (k : ℝ)) ^ n) /
        ((2 * k - m - r : ℕ) : ℝ) :=
  (altAlpha_altBeta_cast_aux hm hr hmr n).2

/-! ### Section 2: Asymptotic Sphere Densities, Partition Function, and Free Energy -/

private lemma abs_add_sub_div_lt_one {k m r : ℕ} (hk : 1 ≤ k) (hmr_pos : 0 < m + r)
    (hmr_lt : m + r < 2 * k) :
    |((m : ℝ) + (r : ℝ) - (k : ℝ)) / (k : ℝ)| < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (m : ℝ) + (r : ℝ) := by exact_mod_cast hmr_pos
  have h2 : (m : ℝ) + (r : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have hle : m + r + 1 ≤ 2 * k := hmr_lt
    have hcast : ((m + r + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hcast
    linarith
  rw [abs_div, abs_of_pos hk_pos, div_lt_one hk_pos, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic sphere-to-ball ratio $\lim_{n \to \infty} \frac{(k - 1)\alpha_n}{k^{n+1} - 1} =
\frac{(k - 1)(k - r)}{k(2k - m - r)}$ when `2 ≤ k` and `0 < m + r < 2 * k`. -/
theorem tendsto_mul_altAlpha_div {k m r : ℕ} (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k)
    (hmr_pos : 0 < m + r) (hmr_lt : m + r < 2 * k) :
    Tendsto
      (fun n : ℕ ↦
        (((k - 1 : ℕ) : ℝ) * (altAlpha k m r n : ℝ)) / ((k : ℝ) ^ (n + 1) - 1))
      atTop
      (𝓝 ((((k - 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) /
        ((k : ℝ) * ((2 * k - m - r : ℕ) : ℝ)))) := by
  set q : ℝ := (m : ℝ) + (r : ℝ) - (k : ℝ)
  set D : ℝ := ((2 * k - m - r : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact Nat.cast_pos.2 (by omega)
  have hq : Tendsto (fun n : ℕ ↦ (q / (k : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (abs_add_sub_div_lt_one (by omega) hmr_pos hmr_lt)
  have hkinv : Tendsto (fun n : ℕ ↦ ((k : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  have hnum : Tendsto (fun n : ℕ ↦
      (((k - 1 : ℕ) : ℝ) * (((k - r : ℕ) : ℝ) + ((k - m : ℕ) : ℝ) * (q / (k : ℝ)) ^ n)))
      atTop (𝓝 ((((k - 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)))) := by
    have h1 := tendsto_const_nhds (x := ((k - 1 : ℕ) : ℝ)).mul
      (tendsto_const_nhds (x := ((k - r : ℕ) : ℝ)).add
        (tendsto_const_nhds (x := ((k - m : ℕ) : ℝ)).mul hq))
    rwa [mul_zero, add_zero] at h1
  have hden : Tendsto (fun n : ℕ ↦ ((k : ℝ) - ((k : ℝ)⁻¹) ^ n) * D)
      atTop (𝓝 ((k : ℝ) * D)) := by
    have h1 := (tendsto_const_nhds (x := (k : ℝ)).sub hkinv).mul
      (tendsto_const_nhds (x := D))
    rwa [sub_zero] at h1
  have hlim := hnum.div hden (mul_ne_zero hk_pos.ne' hD_pos.ne')
  refine hlim.congr fun n ↦ ?_
  rw [altAlpha_cast_eq hm hr hmr_lt n]
  have hkn : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n hk_pos.ne'
  have hqp : (q / (k : ℝ)) ^ n * (k : ℝ) ^ n = q ^ n := by
    rw [div_pow, div_mul_cancel₀ _ hkn]
  have hkp : ((k : ℝ)⁻¹) ^ n * (k : ℝ) ^ n = 1 := by
    rw [inv_pow, inv_mul_cancel₀ hkn]
  have hden_eq : ((k : ℝ) - ((k : ℝ)⁻¹) ^ n) * (k : ℝ) ^ n = (k : ℝ) ^ (n + 1) - 1 := by
    rw [sub_mul, hkp, pow_succ']
  calc
    (((k - 1 : ℕ) : ℝ) * (((k - r : ℕ) : ℝ) + ((k - m : ℕ) : ℝ) * (q / (k : ℝ)) ^ n)) /
        (((k : ℝ) - ((k : ℝ)⁻¹) ^ n) * D)
        = ((((k - 1 : ℕ) : ℝ) * (((k - r : ℕ) : ℝ) + ((k - m : ℕ) : ℝ) * (q / (k : ℝ)) ^ n)) *
            (k : ℝ) ^ n) /
          ((((k : ℝ) - ((k : ℝ)⁻¹) ^ n) * D) * (k : ℝ) ^ n) :=
          (mul_div_mul_right _ _ hkn).symm
    _ = (((k - 1 : ℕ) : ℝ) *
          ((((k - r : ℕ) : ℝ) * (k : ℝ) ^ n + ((k - m : ℕ) : ℝ) * q ^ n) / D)) /
        ((k : ℝ) ^ (n + 1) - 1) := by
          have h1 : (((k - r : ℕ) : ℝ) + ((k - m : ℕ) : ℝ) * (q / (k : ℝ)) ^ n) * (k : ℝ) ^ n =
              ((k - r : ℕ) : ℝ) * (k : ℝ) ^ n + ((k - m : ℕ) : ℝ) * q ^ n := by
            rw [add_mul, mul_assoc, hqp]
          have h2 : (((k : ℝ) - ((k : ℝ)⁻¹) ^ n) * D) * (k : ℝ) ^ n =
              D * ((k : ℝ) ^ (n + 1) - 1) := by
            rw [← hden_eq]
            ring
          rw [mul_assoc ((k - 1 : ℕ) : ℝ), h1, h2]
          field_simp [hD_pos.ne']

private lemma tendsto_mul_pow_div_pow_succ_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ n) / ((k : ℝ) ^ (n + 1) - 1))
      atTop (𝓝 (((k - 1 : ℕ) : ℝ) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkinv : Tendsto (fun n : ℕ ↦ ((k : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  have hden : Tendsto (fun n : ℕ ↦ (k : ℝ) - ((k : ℝ)⁻¹) ^ n) atTop (𝓝 (k : ℝ)) := by
    have h1 := tendsto_const_nhds (x := (k : ℝ)).sub hkinv
    rwa [sub_zero] at h1
  have h0 := (tendsto_const_nhds (x := ((k - 1 : ℕ) : ℝ))).div hden hk_pos.ne'
  refine h0.congr fun n ↦ ?_
  have hkn : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n hk_pos.ne'
  calc
    ((k - 1 : ℕ) : ℝ) / ((k : ℝ) - ((k : ℝ)⁻¹) ^ n)
        = (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ n) / (((k : ℝ) - ((k : ℝ)⁻¹) ^ n) * (k : ℝ) ^ n) :=
          (mul_div_mul_right _ _ hkn).symm
    _ = (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ n) / ((k : ℝ) ^ (n + 1) - 1) := by
          rw [sub_mul, inv_pow, inv_mul_cancel₀ hkn, pow_succ']

/-- Asymptotic sphere-to-ball ratio $\lim_{n \to \infty} \frac{(k - 1)\beta_n}{k^{n+1} - 1} =
\frac{(k - 1)(k - m)}{k(2k - m - r)}$ when `2 ≤ k` and `0 < m + r < 2 * k`. -/
theorem tendsto_mul_altBeta_div {k m r : ℕ} (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k)
    (hmr_pos : 0 < m + r) (hmr_lt : m + r < 2 * k) :
    Tendsto
      (fun n : ℕ ↦
        (((k - 1 : ℕ) : ℝ) * (altBeta k m r n : ℝ)) / ((k : ℝ) ^ (n + 1) - 1))
      atTop
      (𝓝 ((((k - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ)) /
        ((k : ℝ) * ((2 * k - m - r : ℕ) : ℝ)))) := by
  have hsum : ∀ n : ℕ,
      (((k - 1 : ℕ) : ℝ) * (altBeta k m r n : ℝ)) / ((k : ℝ) ^ (n + 1) - 1) =
        (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ n) / ((k : ℝ) ^ (n + 1) - 1) -
          (((k - 1 : ℕ) : ℝ) * (altAlpha k m r n : ℝ)) / ((k : ℝ) ^ (n + 1) - 1) := by
    intro n
    rw [← sub_div, ← mul_sub]
    have hab : (altBeta k m r n : ℝ) = (k : ℝ) ^ n - (altAlpha k m r n : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (altAlpha_add_altBeta k m r n)
      push_cast at h
      linarith
    rw [hab]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlim := (tendsto_mul_pow_div_pow_succ_sub_one hk).sub
    (tendsto_mul_altAlpha_div hk hm hr hmr_pos hmr_lt)
  simp_rw [hsum]
  have htarget : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) -
      ((((k - 1 : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) /
        ((k : ℝ) * ((2 * k - m - r : ℕ) : ℝ))) =
      ((((k - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ)) /
        ((k : ℝ) * ((2 * k - m - r : ℕ) : ℝ))) := by
    have hD_nat : 0 < 2 * k - m - r := by omega
    have hD : (((2 * k - m - r : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hD_nat.ne'
    have hkr : (((k - r : ℕ) : ℝ)) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr
    have hkm : (((k - m : ℕ) : ℝ)) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hm
    have hD_eq : (((2 * k - m - r : ℕ) : ℝ)) = 2 * (k : ℝ) - (m : ℝ) - (r : ℝ) := by
      have h1 : m ≤ 2 * k := by omega
      have h2 : r ≤ 2 * k - m := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hk_pos.ne', hD]
    rw [hkr, hkm, hD_eq]
    ring
  rwa [htarget] at hlim

private lemma tendsto_mul_two_atTop : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ by dsimp; omega) tendsto_id

private lemma tendsto_mul_two_add_one_atTop : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ by dsimp; omega) tendsto_id

/-- At `m = r = 0` and `2 ≤ k`, the sphere-to-ball ratio $\frac{(k - 1)\alpha_n}{k^{n+1} - 1}$
oscillates between `(k - 1) / k` along even `n` and `0` along odd `n`, hence has no limit. -/
theorem not_exists_tendsto_mul_altAlpha_div_zero_zero {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (altAlpha k 0 0 n : ℝ)) / ((k : ℝ) ^ (n + 1) - 1))
      atTop (𝓝 L) := by
  rintro ⟨L, htend⟩
  have hodd : Tendsto (fun j : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (altAlpha k 0 0 (2 * j + 1) : ℝ)) /
      ((k : ℝ) ^ (2 * j + 1 + 1) - 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun j ↦ by
      rw [altAlpha_zero_zero_odd, Nat.cast_zero, mul_zero, zero_div]
  have heven : Tendsto (fun j : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (altAlpha k 0 0 (2 * j) : ℝ)) /
      ((k : ℝ) ^ (2 * j + 1) - 1)) atTop (𝓝 (((k - 1 : ℕ) : ℝ) / (k : ℝ))) :=
    ((tendsto_mul_pow_div_pow_succ_sub_one hk).comp tendsto_mul_two_atTop).congr fun j ↦ by
      dsimp only [Function.comp_def]; rw [altAlpha_zero_zero_even, Nat.cast_pow]
  have hL0 := tendsto_nhds_unique (htend.comp tendsto_mul_two_add_one_atTop) hodd
  have hLpos := tendsto_nhds_unique (htend.comp tendsto_mul_two_atTop) heven
  have hquot_pos : 0 < ((k - 1 : ℕ) : ℝ) / (k : ℝ) :=
    div_pos (Nat.cast_pos.2 (by omega)) (by positivity)
  linarith

/-- At `m = r = 0` and `2 ≤ k`, the sphere-to-ball ratio $\frac{(k - 1)\beta_n}{k^{n+1} - 1}$
oscillates between `0` along even `n` and `(k - 1) / k` along odd `n`, hence has no limit. -/
theorem not_exists_tendsto_mul_altBeta_div_zero_zero {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (altBeta k 0 0 n : ℝ)) / ((k : ℝ) ^ (n + 1) - 1))
      atTop (𝓝 L) := by
  rintro ⟨L, htend⟩
  have heven : Tendsto (fun j : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (altBeta k 0 0 (2 * j) : ℝ)) /
      ((k : ℝ) ^ (2 * j + 1) - 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun j ↦ by
      rw [altBeta_zero_zero_even, Nat.cast_zero, mul_zero, zero_div]
  have hodd : Tendsto (fun j : ℕ ↦ (((k - 1 : ℕ) : ℝ) * (altBeta k 0 0 (2 * j + 1) : ℝ)) /
      ((k : ℝ) ^ (2 * j + 1 + 1) - 1)) atTop (𝓝 (((k - 1 : ℕ) : ℝ) / (k : ℝ))) :=
    ((tendsto_mul_pow_div_pow_succ_sub_one hk).comp
      tendsto_mul_two_add_one_atTop).congr fun j ↦ by
      dsimp only [Function.comp_def]; rw [altBeta_zero_zero_odd, Nat.cast_pow]
  have hL0 := tendsto_nhds_unique (htend.comp tendsto_mul_two_atTop) heven
  have hLpos := tendsto_nhds_unique (htend.comp tendsto_mul_two_add_one_atTop) hodd
  have hquot_pos : 0 < ((k - 1 : ℕ) : ℝ) / (k : ℝ) :=
    div_pos (Nat.cast_pos.2 (by omega)) (by positivity)
  linarith

/-- Exact partition function formula for an alternating `(m, r)` boundary field solving `AltSol`:
$Z_{n+1} = (1 + \lambda h) \prod_{j=0}^n (h^{-\alpha_j} l^{-\beta_j})$. -/
theorem halfPartitionFn_altField_eq {k m r : ℕ} {lam h l : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hsol : AltSol k m r lam h l) (n : ℕ) :
    halfPartitionFn k (n + 1) lam (altField k m r true h l) =
      (1 + lam * h) *
        ∏ j ∈ Finset.range (n + 1), (h⁻¹ ^ altAlpha k m r j * l⁻¹ ^ altBeta k m r j) := by
  rcases (altSol_iff k m r lam h l).1 hsol with ⟨hh, hl, heq_h, heq_l⟩
  have hz := isBoundaryField_altField (b := true) hm hr hh hl heq_h heq_l
  have hsph : ∀ j : ℕ,
      (∏ x ∈ halfSphere k j, (altField k m r true h l x)⁻¹) =
        h⁻¹ ^ altAlpha k m r j * l⁻¹ ^ altBeta k m r j := by
    intro j
    have hite : ∀ x : HalfTree k,
        (altField k m r true h l x)⁻¹ = if altColor k m r true x = true then h⁻¹ else l⁻¹ := by
      intro x
      rw [altField_def]
      split_ifs <;> rfl
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← altAlpha_def]
    have hneg : ((halfSphere k j).filter fun x ↦ ¬ altColor k m r true x = true) =
        (halfSphere k j).filter fun x ↦ altColor k m r true x = false := by
      ext x; simp
    rw [hneg, ← altBeta_def]
  rw [halfPartitionFn_eq hz, altField_nil, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  congr 1
  induction n with
  | zero =>
    rw [Finset.prod_range_one, ← hsph 0, halfBall_zero, halfSphere_zero]
  | succ n ih =>
    rw [halfBall_succ, Finset.prod_union (disjoint_halfBall_halfSphere k n), ih,
      hsph (n + 1), ← Finset.prod_range_succ]

private lemma sq_succ_le_two_pow_sub_one : ∀ n : ℕ, (n + 1) ^ 2 ≤ 2 ^ (n + 2) - 1
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have ih : (m + 2) ^ 2 ≤ 2 ^ (m + 3) - 1 := sq_succ_le_two_pow_sub_one (m + 1)
    have hpow4 : 4 ≤ 2 ^ (m + 3) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have ih' : (m + 2) ^ 2 + 1 ≤ 2 ^ (m + 3) := by omega
    have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by ring
    have hstep : (m + 3) ^ 2 ≤ 2 * 2 ^ (m + 3) - 1 := by
      have h3 : (m + 3) ^ 2 + 1 ≤ 2 * 2 ^ (m + 3) := by nlinarith
      omega
    simpa only [Nat.add_assoc, h2] using hstep

private lemma card_halfBall_eq_sum_pow (k n : ℕ) :
    (halfBall k n).card = ∑ j ∈ Finset.range (n + 1), k ^ j := by
  induction n with
  | zero => simp
  | succ n ih => rw [card_halfBall_succ, ih, ← Finset.sum_range_succ]

private lemma card_halfBall_ge_sq_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (n + 1) ^ 2 ≤ (halfBall k (n + 1)).card := by
  calc
    (n + 1) ^ 2 ≤ 2 ^ (n + 2) - 1 := sq_succ_le_two_pow_sub_one n
    _ = (halfBall 2 (n + 1)).card := by
          have hb := mul_card_halfBall (by decide : 1 ≤ 2) (n + 1)
          simpa using hb.symm
    _ ≤ (halfBall k (n + 1)).card := by
          rw [card_halfBall_eq_sum_pow, card_halfBall_eq_sum_pow]
          exact Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left hk j

private lemma tendsto_sum_pow_div_card_halfBall {k m r : ℕ} (hk : 2 ≤ k)
    (hmr_pos : 0 < m + r) (hmr_lt : m + r < 2 * k) :
    Tendsto
      (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1), ((m : ℝ) + (r : ℝ) - (k : ℝ)) ^ j) /
          ((halfBall k (n + 1)).card : ℝ))
      atTop (𝓝 0) := by
  set q : ℝ := (m : ℝ) + (r : ℝ) - (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (by omega)
  by_cases hq1 : q = 1
  · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [hq1]
      positivity
    · rw [hq1]
      have hsum : (∑ j ∈ Finset.range (n + 1), (1 : ℝ) ^ j) = (n : ℝ) + 1 := by
        simp
      have hcard_r : ((n : ℝ) + 1) ^ 2 ≤ ((halfBall k (n + 1)).card : ℝ) := by
        exact_mod_cast card_halfBall_ge_sq_succ hk n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hsum]
      calc
        ((n : ℝ) + 1) / ((halfBall k (n + 1)).card : ℝ)
            ≤ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2) :=
              div_le_div_of_nonneg_left hn1_pos.le (sq_pos_of_pos hn1_pos) hcard_r
        _ = 1 / ((n : ℝ) + 1) := by field_simp [hn1_pos.ne']
  · have hq_lim : Tendsto (fun n : ℕ ↦ (q / (k : ℝ)) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (abs_add_sub_div_lt_one (by omega) hmr_pos hmr_lt)).comp (tendsto_add_atTop_nat 1)
    have hkinv : Tendsto (fun n : ℕ ↦ ((k : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))).comp (tendsto_add_atTop_nat 1)
    have hq_sub : q - 1 ≠ 0 := sub_ne_zero.2 hq1
    have hnum : Tendsto (fun n : ℕ ↦
        (((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * ((k - 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have h1 := (hq_lim.sub hkinv).mul (tendsto_const_nhds (x := ((k - 1 : ℕ) : ℝ)))
      rwa [sub_zero, zero_mul] at h1
    have hden : Tendsto (fun n : ℕ ↦ (q - 1) * ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1)))
        atTop (𝓝 ((q - 1) * (k : ℝ))) := by
      have h1 := (tendsto_const_nhds (x := q - 1)).mul
        ((tendsto_const_nhds (x := (k : ℝ))).sub hkinv)
      rwa [sub_zero] at h1
    have hlim : Tendsto (fun n : ℕ ↦
        (((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * ((k - 1 : ℕ) : ℝ)) /
          ((q - 1) * ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1))))
        atTop (𝓝 0) := by
      have h1 := hnum.div hden (mul_ne_zero hq_sub hk_pos.ne')
      rwa [zero_div] at h1
    refine hlim.congr fun n ↦ ?_
    have hball := congrArg (Nat.cast (R := ℝ)) (mul_card_halfBall (by omega : 1 ≤ k) (n + 1))
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
      Nat.cast_one] at hball
    have hcard_eq : ((halfBall k (n + 1)).card : ℝ) =
        ((k : ℝ) ^ (n + 2) - 1) / ((k - 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hk1_pos.ne', mul_comm, hball]
    have hkn : (k : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hk_pos.ne'
    rw [geom_sum_eq hq1, hcard_eq]
    calc
      (((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * ((k - 1 : ℕ) : ℝ)) /
          ((q - 1) * ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1)))
          = ((((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * ((k - 1 : ℕ) : ℝ)) *
              (k : ℝ) ^ (n + 1)) /
            (((q - 1) * ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1))) * (k : ℝ) ^ (n + 1)) :=
            (mul_div_mul_right _ _ hkn).symm
      _ = ((q ^ (n + 1) - 1) / (q - 1)) / (((k : ℝ) ^ (n + 2) - 1) / ((k - 1 : ℕ) : ℝ)) := by
            have h1 : ((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * (k : ℝ) ^ (n + 1) =
                q ^ (n + 1) - 1 := by
              rw [sub_mul, div_pow, div_mul_cancel₀ _ hkn, inv_pow, inv_mul_cancel₀ hkn]
            have h2 : ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1)) * (k : ℝ) ^ (n + 1) =
                (k : ℝ) ^ (n + 2) - 1 := by
              rw [sub_mul, inv_pow, inv_mul_cancel₀ hkn]
              ring
            have hnum' :
                (((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * ((k - 1 : ℕ) : ℝ)) *
                  (k : ℝ) ^ (n + 1) = (q ^ (n + 1) - 1) * ((k - 1 : ℕ) : ℝ) := by
              calc
                (((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * ((k - 1 : ℕ) : ℝ)) *
                    (k : ℝ) ^ (n + 1)
                    = (((q / (k : ℝ)) ^ (n + 1) - ((k : ℝ)⁻¹) ^ (n + 1)) * (k : ℝ) ^ (n + 1)) *
                        ((k - 1 : ℕ) : ℝ) := by ring
                _ = (q ^ (n + 1) - 1) * ((k - 1 : ℕ) : ℝ) := by rw [h1]
            have hden' : ((q - 1) * ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1))) * (k : ℝ) ^ (n + 1) =
                (q - 1) * ((k : ℝ) ^ (n + 2) - 1) := by
              rw [mul_assoc, h2]
            have hkpow_ne : (k : ℝ) ^ (n + 2) - 1 ≠ 0 := by
              have : (1 : ℝ) < (k : ℝ) ^ (n + 2) :=
                one_lt_pow₀ (by exact_mod_cast hk) (by omega)
              linarith
            rw [hnum', hden']
            field_simp [hq_sub, hk1_pos.ne', hkpow_ne]

private lemma tendsto_one_div_card_halfBall_succ {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ 1 / ((halfBall k (n + 1)).card : ℝ)) atTop (𝓝 0) := by
  have hcard_ge : ∀ n : ℕ, n + 1 ≤ (halfBall k (n + 1)).card := by
    intro n
    have hsq := card_halfBall_ge_sq_succ hk n
    nlinarith
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · have hcast : (n : ℝ) + 1 ≤ ((halfBall k (n + 1)).card : ℝ) := by
      exact_mod_cast hcard_ge n
    exact one_div_le_one_div_of_le (by positivity) hcast

private lemma tendsto_const_div_card_halfBall_succ {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((halfBall k (n + 1)).card : ℝ)) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := c)).mul (tendsto_one_div_card_halfBall_succ hk)
  rw [mul_zero] at h1
  exact h1.congr fun n ↦ by ring

private lemma tendsto_card_halfBall_div_succ {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ ((halfBall k n).card : ℝ) / ((halfBall k (n + 1)).card : ℝ))
      atTop (𝓝 (1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hkinv1 : Tendsto (fun n : ℕ ↦ ((k : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))).comp (tendsto_add_atTop_nat 1)
  have hnum_r : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hkinv1
    rwa [sub_zero] at h1
  have hden_r : Tendsto (fun n : ℕ ↦ (k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 (k : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (k : ℝ))).sub hkinv1
    rwa [sub_zero] at h1
  have h0 := hnum_r.div hden_r hk_pos.ne'
  refine h0.congr fun n ↦ ?_
  have hb0 := congrArg (Nat.cast (R := ℝ)) (mul_card_halfBall (by omega : 1 ≤ k) n)
  have hb1 := congrArg (Nat.cast (R := ℝ)) (mul_card_halfBall (by omega : 1 ≤ k) (n + 1))
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
    Nat.cast_one] at hb0 hb1
  have hkn : (k : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hk_pos.ne'
  calc
    (1 - ((k : ℝ)⁻¹) ^ (n + 1)) / ((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1))
        = ((1 - ((k : ℝ)⁻¹) ^ (n + 1)) * (k : ℝ) ^ (n + 1)) /
          (((k : ℝ) - ((k : ℝ)⁻¹) ^ (n + 1)) * (k : ℝ) ^ (n + 1)) :=
          (mul_div_mul_right _ _ hkn).symm
    _ = ((k : ℝ) ^ (n + 1) - 1) / ((k : ℝ) ^ (n + 2) - 1) := by
          rw [sub_mul, one_mul, sub_mul, inv_pow, inv_mul_cancel₀ hkn]
          congr 1
          ring
    _ = (((k - 1 : ℕ) : ℝ) * ((halfBall k n).card : ℝ)) /
        (((k - 1 : ℕ) : ℝ) * ((halfBall k (n + 1)).card : ℝ)) := by rw [hb0, hb1]
    _ = ((halfBall k n).card : ℝ) / ((halfBall k (n + 1)).card : ℝ) :=
        mul_div_mul_left _ _ hk1_pos.ne'

private lemma freeEnergyApprox_succ_altField_eq {k m r : ℕ} {lam beta h l : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam) (hsol : AltSol k m r lam h l) (n : ℕ) :
    freeEnergyApprox k (n + 1) lam beta (altField k m r true h l) =
      (-Real.log (1 + lam * h) / ((halfBall k (n + 1)).card : ℝ) +
        ((∑ j ∈ Finset.range (n + 1), (altAlpha k m r j : ℝ)) /
            ((halfBall k (n + 1)).card : ℝ) * Real.log h +
          (∑ j ∈ Finset.range (n + 1), (altBeta k m r j : ℝ)) /
            ((halfBall k (n + 1)).card : ℝ) * Real.log l)) / beta := by
  rcases (altSol_iff k m r lam h l).1 hsol with ⟨hh, hl, _, _⟩
  rw [freeEnergyApprox_def, halfPartitionFn_altField_eq hm hr hsol n]
  have h1pos : 0 < 1 + lam * h := by nlinarith
  have hprod_pos : ∀ j ∈ Finset.range (n + 1),
      0 < h⁻¹ ^ altAlpha k m r j * l⁻¹ ^ altBeta k m r j := fun j _ ↦ by positivity
  rw [Real.log_mul h1pos.ne' (Finset.prod_pos hprod_pos).ne',
    Real.log_prod fun j hj ↦ (hprod_pos j hj).ne']
  have hlog_term : ∀ j : ℕ,
      Real.log (h⁻¹ ^ altAlpha k m r j * l⁻¹ ^ altBeta k m r j) =
        -((altAlpha k m r j : ℝ) * Real.log h + (altBeta k m r j : ℝ) * Real.log l) := fun j ↦ by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_inv, Real.log_inv]
    ring
  simp_rw [hlog_term, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- For `2 ≤ k`, `m ≤ k`, `r ≤ k`, `0 < m + r < 2 * k`, `lam > 0`, `beta > 0`, and any positive
solution `(h, l)` of `AltSol k m r lam h l`, the finite-volume free energy per site
`freeEnergyApprox k n lam beta (altField k m r true h l)` converges as `n → ∞` to the finite
limit $\frac{(k - r)\ln h + (k - m)\ln l}{\beta k (2k - m - r)}$. -/
theorem tendsto_freeEnergyApprox_altField {k m r : ℕ} {lam beta h l : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr_pos : 0 < m + r)
    (hmr_lt : m + r < 2 * k) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hsol : AltSol k m r lam h l) :
    Tendsto (fun n ↦ freeEnergyApprox k n lam beta (altField k m r true h l)) atTop
      (𝓝 ((((k - r : ℕ) : ℝ) * Real.log h + ((k - m : ℕ) : ℝ) * Real.log l) /
        (beta * (k : ℝ) * ((2 * k - m - r : ℕ) : ℝ)))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  set D : ℝ := ((2 * k - m - r : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hball_ratio := tendsto_card_halfBall_div_succ hk
  have hq_tend := tendsto_sum_pow_div_card_halfBall hk hmr_pos hmr_lt
  have hsum_alpha : Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), (altAlpha k m r j : ℝ)) /
        ((halfBall k (n + 1)).card : ℝ))
      atTop (𝓝 (((k - r : ℕ) : ℝ) / ((k : ℝ) * D))) := by
    have hcomb := ((tendsto_const_nhds (x := ((k - r : ℕ) : ℝ)).mul hball_ratio).add
      (tendsto_const_nhds (x := ((k - m : ℕ) : ℝ)).mul hq_tend)).div_const D
    have hval : ((((k - r : ℕ) : ℝ) * (1 / (k : ℝ)) + ((k - m : ℕ) : ℝ) * 0) / D) =
        ((k - r : ℕ) : ℝ) / ((k : ℝ) * D) := by field_simp [hk_pos.ne', hD_pos.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr fun n ↦ ?_
    simp_rw [altAlpha_cast_eq hm hr hmr_lt]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hball_sum : (∑ x ∈ Finset.range (n + 1), (k : ℝ) ^ x) = ((halfBall k n).card : ℝ) := by
      exact_mod_cast (card_halfBall_eq_sum_pow k n).symm
    rw [hball_sum]; ring
  have hsum_beta : Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), (altBeta k m r j : ℝ)) /
        ((halfBall k (n + 1)).card : ℝ))
      atTop (𝓝 (((k - m : ℕ) : ℝ) / ((k : ℝ) * D))) := by
    have hcomb :=
      (tendsto_const_nhds (x := ((k - m : ℕ) : ℝ)).mul (hball_ratio.sub hq_tend)).div_const D
    have hval : ((((k - m : ℕ) : ℝ) * (1 / (k : ℝ) - 0)) / D) =
        ((k - m : ℕ) : ℝ) / ((k : ℝ) * D) := by field_simp [hk_pos.ne', hD_pos.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr fun n ↦ ?_
    simp_rw [altBeta_cast_eq hm hr hmr_lt]
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hball_sum : (∑ x ∈ Finset.range (n + 1), (k : ℝ) ^ x) = ((halfBall k n).card : ℝ) := by
      exact_mod_cast (card_halfBall_eq_sum_pow k n).symm
    rw [hball_sum]; ring
  have hhead := tendsto_const_div_card_halfBall_succ hk (-Real.log (1 + lam * h))
  have htot := (hhead.add ((hsum_alpha.mul_const (Real.log h)).add
    (hsum_beta.mul_const (Real.log l)))).div_const beta
  have hlim_eq :
      ((0 + (((k - r : ℕ) : ℝ) / ((k : ℝ) * D) * Real.log h +
        ((k - m : ℕ) : ℝ) / ((k : ℝ) * D) * Real.log l)) / beta) =
      ((((k - r : ℕ) : ℝ) * Real.log h + ((k - m : ℕ) : ℝ) * Real.log l) /
        (beta * (k : ℝ) * D)) := by field_simp [hbeta.ne', hk_pos.ne', hD_pos.ne']; ring
  rw [hlim_eq] at htot
  exact htot.congr fun n ↦ (freeEnergyApprox_succ_altField_eq hm hr hlam hsol n).symm

/-! ### Section 3: Boundary Oscillation at `m = r = 0` and Theorem 7 Counterexamples -/

private lemma sum_altAlpha_add_sum_altBeta (k m r n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), altAlpha k m r j) +
      (∑ j ∈ Finset.range (n + 1), altBeta k m r j) = (halfBall k n).card := by
  rw [← Finset.sum_add_distrib, card_halfBall_eq_sum_pow]
  exact Finset.sum_congr rfl fun j _ ↦ altAlpha_add_altBeta k m r j

private lemma sum_altAlpha_cast_add_sum_altBeta_cast (k m r n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (altAlpha k m r j : ℝ)) +
      (∑ j ∈ Finset.range (n + 1), (altBeta k m r j : ℝ)) = ((halfBall k n).card : ℝ) := by
  exact_mod_cast sum_altAlpha_add_sum_altBeta k m r n

private lemma mul_sum_altAlpha_zero_zero_even (k N : ℕ) :
    (k + 1) * ∑ j ∈ Finset.range (2 * N + 1), altAlpha k 0 0 j =
      (halfBall k (2 * N + 1)).card := by
  induction N with
  | zero =>
    rw [Nat.mul_zero, Finset.sum_range_one, altAlpha_zero, mul_one,
      card_halfBall_eq_sum_pow, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, add_comm]
  | succ N ih =>
    have hsum : ∑ j ∈ Finset.range (2 * (N + 1) + 1), altAlpha k 0 0 j =
        (∑ j ∈ Finset.range (2 * N + 1), altAlpha k 0 0 j) + k ^ (2 * N + 2) := by
      have hr : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, altAlpha_zero_zero_odd k N,
        add_zero, show 2 * N + 1 + 1 = 2 * (N + 1) by omega,
        altAlpha_zero_zero_even k (N + 1)]
    have hball : (halfBall k (2 * (N + 1) + 1)).card =
        (halfBall k (2 * N + 1)).card + k ^ (2 * N + 2) + k ^ (2 * N + 2) * k := by
      have hr1 : 2 * (N + 1) + 1 = (2 * N + 2) + 1 := by omega
      have hr2 : 2 * N + 2 = (2 * N + 1) + 1 := by omega
      rw [hr1, card_halfBall_succ, pow_succ, hr2, card_halfBall_succ]
    rw [hsum, mul_add, ih, hball]
    ring

/-- For `2 ≤ k`, `lam > 0`, `beta > 0`, and any positive solution `(h, l)` of
`AltSol k 0 0 lam h l`, the odd-radius subsequence
`freeEnergyApprox k (2 * N + 1) lam beta (altField k 0 0 true h l)` converges as `N → ∞` to
$\frac{k \ln h + \ln l}{\beta k (k + 1)}$. -/
theorem tendsto_freeEnergyApprox_zero_zero_odd {k : ℕ} {lam beta h l : ℝ}
    (hk : 2 ≤ k) (hlam : 0 < lam) (hbeta : 0 < beta) (hsol : AltSol k 0 0 lam h l) :
    Tendsto
      (fun N : ℕ ↦ freeEnergyApprox k (2 * N + 1) lam beta (altField k 0 0 true h l))
      atTop
      (𝓝 (((k : ℝ) * Real.log h + Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hhead : Tendsto
      (fun N : ℕ ↦ -Real.log (1 + lam * h) / ((halfBall k (2 * N + 1)).card : ℝ))
      atTop (𝓝 0) :=
    (tendsto_const_div_card_halfBall_succ hk (-Real.log (1 + lam * h))).comp tendsto_mul_two_atTop
  have halpha_eq : ∀ N : ℕ,
      (∑ j ∈ Finset.range (2 * N + 1), (altAlpha k 0 0 j : ℝ)) /
        ((halfBall k (2 * N + 1)).card : ℝ) = 1 / ((k : ℝ) + 1) := by
    intro N
    have hm : ((k : ℝ) + 1) * ∑ j ∈ Finset.range (2 * N + 1), (altAlpha k 0 0 j : ℝ) =
        ((halfBall k (2 * N + 1)).card : ℝ) := by
      exact_mod_cast mul_sum_altAlpha_zero_zero_even k N
    have hcard_pos : (0 : ℝ) < ((halfBall k (2 * N + 1)).card : ℝ) :=
      Nat.cast_pos.2 (Finset.one_le_card.2 ⟨[], (mem_halfBall k (2 * N + 1) []).2 (by simp)⟩)
    rw [div_eq_div_iff hcard_pos.ne' hk1_pos.ne', one_mul, mul_comm, hm]
  have hsum_alpha : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (2 * N + 1),
      (altAlpha k 0 0 j : ℝ)) / ((halfBall k (2 * N + 1)).card : ℝ))
      atTop (𝓝 (1 / ((k : ℝ) + 1))) :=
    (tendsto_const_nhds (x := 1 / ((k : ℝ) + 1))).congr fun N ↦ (halpha_eq N).symm
  have hball_even : Tendsto (fun N : ℕ ↦ ((halfBall k (2 * N)).card : ℝ) /
      ((halfBall k (2 * N + 1)).card : ℝ)) atTop (𝓝 (1 / (k : ℝ))) :=
    (tendsto_card_halfBall_div_succ hk).comp tendsto_mul_two_atTop
  have hsum_beta : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (2 * N + 1),
      (altBeta k 0 0 j : ℝ)) / ((halfBall k (2 * N + 1)).card : ℝ))
      atTop (𝓝 (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) := by
    refine (hball_even.sub hsum_alpha).congr fun N ↦ ?_
    rw [← sub_div]; congr 1
    linarith [sum_altAlpha_cast_add_sum_altBeta_cast k 0 0 (2 * N)]
  have htot := (hhead.add ((hsum_alpha.mul_const (Real.log h)).add
    (hsum_beta.mul_const (Real.log l)))).div_const beta
  have hlim_eq :
      (0 + (1 / ((k : ℝ) + 1) * Real.log h +
        (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) * Real.log l)) / beta =
      ((k : ℝ) * Real.log h + Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)) := by
    field_simp [hbeta.ne', hk_pos.ne', hk1_pos.ne']; ring
  rw [hlim_eq] at htot
  exact htot.congr fun N ↦
    (freeEnergyApprox_succ_altField_eq (Nat.zero_le k) (Nat.zero_le k) hlam hsol (2 * N)).symm

/-- For `2 ≤ k`, `lam > 0`, `beta > 0`, and any positive solution `(h, l)` of
`AltSol k 0 0 lam h l`, the even-radius subsequence
`freeEnergyApprox k (2 * N) lam beta (altField k 0 0 true h l)` converges as `N → ∞` to
$\frac{\ln h + k \ln l}{\beta k (k + 1)}$. -/
theorem tendsto_freeEnergyApprox_zero_zero_even {k : ℕ} {lam beta h l : ℝ}
    (hk : 2 ≤ k) (hlam : 0 < lam) (hbeta : 0 < beta) (hsol : AltSol k 0 0 lam h l) :
    Tendsto
      (fun N : ℕ ↦ freeEnergyApprox k (2 * N) lam beta (altField k 0 0 true h l))
      atTop
      (𝓝 ((Real.log h + (k : ℝ) * Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hhead : Tendsto
      (fun N : ℕ ↦ -Real.log (1 + lam * h) / ((halfBall k (2 * N + 1 + 1)).card : ℝ))
      atTop (𝓝 0) :=
    (tendsto_const_div_card_halfBall_succ hk (-Real.log (1 + lam * h))).comp
      tendsto_mul_two_add_one_atTop
  have hball_odd : Tendsto (fun N : ℕ ↦ ((halfBall k (2 * N + 1)).card : ℝ) /
      ((halfBall k (2 * N + 1 + 1)).card : ℝ)) atTop (𝓝 (1 / (k : ℝ))) :=
    (tendsto_card_halfBall_div_succ hk).comp tendsto_mul_two_add_one_atTop
  have halpha_eq : ∀ N : ℕ,
      (∑ j ∈ Finset.range (2 * N + 1 + 1), (altAlpha k 0 0 j : ℝ)) =
        (1 / ((k : ℝ) + 1)) * ((halfBall k (2 * N + 1)).card : ℝ) := by
    intro N
    rw [Finset.sum_range_succ, altAlpha_zero_zero_odd, Nat.cast_zero, add_zero]
    have hm : ((k : ℝ) + 1) * ∑ j ∈ Finset.range (2 * N + 1), (altAlpha k 0 0 j : ℝ) =
        ((halfBall k (2 * N + 1)).card : ℝ) := by
      exact_mod_cast mul_sum_altAlpha_zero_zero_even k N
    field_simp [hk1_pos.ne']; linarith
  have hsum_alpha : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (2 * N + 1 + 1),
      (altAlpha k 0 0 j : ℝ)) / ((halfBall k (2 * N + 1 + 1)).card : ℝ))
      atTop (𝓝 ((1 / ((k : ℝ) + 1)) * (1 / (k : ℝ)))) := by
    refine ((tendsto_const_nhds (x := 1 / ((k : ℝ) + 1))).mul hball_odd).congr fun N ↦ ?_
    rw [halpha_eq N, mul_div_assoc]
  have hsum_beta : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (2 * N + 1 + 1),
      (altBeta k 0 0 j : ℝ)) / ((halfBall k (2 * N + 1 + 1)).card : ℝ))
      atTop (𝓝 (1 / (k : ℝ) - (1 / ((k : ℝ) + 1)) * (1 / (k : ℝ)))) := by
    refine (hball_odd.sub hsum_alpha).congr fun N ↦ ?_
    rw [← sub_div]; congr 1
    linarith [sum_altAlpha_cast_add_sum_altBeta_cast k 0 0 (2 * N + 1)]
  have htot := (hhead.add ((hsum_alpha.mul_const (Real.log h)).add
    (hsum_beta.mul_const (Real.log l)))).div_const beta
  have hlim_eq :
      (0 + ((1 / ((k : ℝ) + 1)) * (1 / (k : ℝ)) * Real.log h +
        (1 / (k : ℝ) - (1 / ((k : ℝ) + 1)) * (1 / (k : ℝ))) * Real.log l)) / beta =
      (Real.log h + (k : ℝ) * Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)) := by
    field_simp [hbeta.ne', hk_pos.ne', hk1_pos.ne']; ring
  rw [hlim_eq] at htot
  refine htot.congr fun N ↦ ?_
  have hidx : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
  rw [hidx, freeEnergyApprox_succ_altField_eq (Nat.zero_le k) (Nat.zero_le k) hlam hsol (2 * N + 1)]

/-- At `m = r = 0`, when `h = l` solves `AltSol k 0 0 lam h h` with `2 ≤ k`, `lam > 0`, and
`beta > 0`, the full sequence `freeEnergyApprox k n lam beta (altField k 0 0 true h h)` converges
as `n → ∞` to $\frac{\ln h}{\beta k}$. -/
theorem tendsto_freeEnergyApprox_zero_zero_diag {k : ℕ} {lam beta h : ℝ}
    (hk : 2 ≤ k) (hlam : 0 < lam) (hbeta : 0 < beta) (hsol : AltSol k 0 0 lam h h) :
    Tendsto
      (fun n : ℕ ↦ freeEnergyApprox k n lam beta (altField k 0 0 true h h))
      atTop
      (𝓝 (Real.log h / (beta * (k : ℝ)))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hhead := tendsto_const_div_card_halfBall_succ hk (-Real.log (1 + lam * h))
  have htot := (hhead.add ((tendsto_card_halfBall_div_succ hk).mul_const
    (Real.log h))).div_const beta
  have hlim_eq : (0 + 1 / (k : ℝ) * Real.log h) / beta = Real.log h / (beta * (k : ℝ)) := by
    field_simp [hbeta.ne', hk_pos.ne']; ring
  rw [hlim_eq] at htot
  refine htot.congr fun n ↦ ?_
  rw [freeEnergyApprox_succ_altField_eq (Nat.zero_le k) (Nat.zero_le k) hlam hsol n,
    ← add_mul, ← add_div, sum_altAlpha_cast_add_sum_altBeta_cast]

/-- At `m = r = 0`, for `2 ≤ k`, `lam > 0`, `beta > 0`, and any non-diagonal solution `(h, l)` of
`AltSol k 0 0 lam h l` with `h ≠ l`, the finite-volume free energy sequence
`freeEnergyApprox k n lam beta (altField k 0 0 true h l)` has distinct odd and even subsequential
limits and therefore fails to converge. -/
theorem not_exists_tendsto_freeEnergyApprox_zero_zero_of_ne {k : ℕ} {lam beta h l : ℝ}
    (hk : 2 ≤ k) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hsol : AltSol k 0 0 lam h l) (hne : h ≠ l) :
    ¬ ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ freeEnergyApprox k n lam beta (altField k 0 0 true h l))
      atTop (𝓝 L) := by
  rintro ⟨L, htend⟩
  have hL_odd : L = ((k : ℝ) * Real.log h + Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)) :=
    tendsto_nhds_unique (htend.comp tendsto_mul_two_add_one_atTop)
      (tendsto_freeEnergyApprox_zero_zero_odd hk hlam hbeta hsol)
  have hL_even : L = (Real.log h + (k : ℝ) * Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)) :=
    tendsto_nhds_unique (htend.comp tendsto_mul_two_atTop)
      (tendsto_freeEnergyApprox_zero_zero_even hk hlam hbeta hsol)
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < beta * (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have heq_div :
      ((k : ℝ) * Real.log h + Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)) =
        (Real.log h + (k : ℝ) * Real.log l) / (beta * (k : ℝ) * ((k : ℝ) + 1)) :=
    hL_odd.symm.trans hL_even
  have heq_num : (k : ℝ) * Real.log h + Real.log l = Real.log h + (k : ℝ) * Real.log l :=
    (div_left_inj₀ hden_pos.ne').1 heq_div
  have hmul_zero : ((k : ℝ) - 1) * (Real.log h - Real.log l) = 0 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hlog_eq : Real.log h = Real.log l :=
    sub_eq_zero.1 ((mul_eq_zero.1 hmul_zero).resolve_left hk1_ne)
  rcases (altSol_iff k 0 0 lam h l).1 hsol with ⟨hh, hl, _, _⟩
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log hh, Real.exp_log hl] at hexp
  exact hne hexp

/-- Uniform finite lower bound on `freeEnergyApprox` for any alternating solution `(h, l)` and any
`lam > 0, beta > 0` (including `lam > 1` and `m = r = 0`). -/
theorem freeEnergyApprox_altField_bounded_below {k m r : ℕ} {lam beta h l : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hsol : AltSol k m r lam h l) (n : ℕ) :
    -Real.log (2 * max 1 lam) / beta ≤
      freeEnergyApprox k n lam beta (altField k m r true h l) := by
  rcases (altSol_iff k m r lam h l).1 hsol with ⟨hh, hl, heq_h, heq_l⟩
  have hh_le_one : h ≤ 1 := by
    rw [heq_h]
    have h1 : (1 + lam * h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_pos hlam hh])
    have h2 : (1 + lam * l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_pos hlam hl])
    calc
      (1 + lam * h)⁻¹ ^ m * (1 + lam * l)⁻¹ ^ (k - m)
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) h1)
            (pow_le_one₀ (by positivity) h2) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hl_le_one : l ≤ 1 := by
    rw [heq_l]
    have h1 : (1 + lam * l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_pos hlam hl])
    have h2 : (1 + lam * h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_pos hlam hh])
    calc
      (1 + lam * l)⁻¹ ^ r * (1 + lam * h)⁻¹ ^ (k - r)
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) h1)
            (pow_le_one₀ (by positivity) h2) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  let z := altField k m r true h l
  have hz_nonneg : ∀ x, 0 ≤ z x := fun x ↦ by
    dsimp [z]; rw [altField_def]; split_ifs <;> linarith
  have hz_le_one : ∀ x, z x ≤ 1 := fun x ↦ by
    dsimp [z]; rw [altField_def]; split_ifs <;> assumption
  let M : ℝ := max 1 lam
  have hM_ge_one : 1 ≤ M := le_max_left 1 lam
  have hM_ge_lam : lam ≤ M := le_max_right 1 lam
  let Nv : ℕ := (halfBall k n).card
  have hNv_pos : 1 ≤ Nv :=
    Finset.one_le_card.2 ⟨[], (mem_halfBall k n []).2 (by simp)⟩
  have hw_le : ∀ σ : halfBall k n → Bool, halfConfigWeight k n lam z σ ≤ M ^ Nv := by
    intro σ
    rw [halfConfigWeight_def]
    split_ifs with hadm
    · have hocc_le : occupiedCount σ ≤ Nv := by
        rw [occupiedCount_def]
        exact (Finset.card_le_univ _).trans (by simp [Nv])
      have hlam_pow : lam ^ occupiedCount σ ≤ M ^ Nv := calc
        lam ^ occupiedCount σ ≤ M ^ occupiedCount σ := pow_le_pow_left₀ hlam.le hM_ge_lam _
        _ ≤ M ^ Nv := pow_le_pow_right₀ hM_ge_one hocc_le
      have hbd_le : (∏ x : halfSphere k n,
          if σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ then z x.1 else 1) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun x _ ↦ ?_) (fun x _ ↦ ?_)
        · split_ifs
          · exact hz_nonneg x.1
          · exact zero_le_one
        · split_ifs
          · exact hz_le_one x.1
          · exact le_rfl
      calc
        lam ^ occupiedCount σ * _ ≤ M ^ Nv * 1 :=
          mul_le_mul hlam_pow hbd_le
            (Finset.prod_nonneg fun x _ ↦ by split_ifs; exacts [hz_nonneg x.1, zero_le_one])
            (by positivity)
        _ = M ^ Nv := mul_one _
    · positivity
  have hZ_pos : 0 < halfPartitionFn k n lam z :=
    halfPartitionFn_pos_of_nonneg hlam.le hz_nonneg
  have hZ_le : halfPartitionFn k n lam z ≤ (2 * M) ^ Nv := by
    rw [halfPartitionFn_def]
    calc
      ∑ σ : halfBall k n → Bool, halfConfigWeight k n lam z σ
          ≤ ∑ _ : halfBall k n → Bool, M ^ Nv := Finset.sum_le_sum fun σ _ ↦ hw_le σ
      _ = 2 ^ Nv * M ^ Nv := by simp [Nv]
      _ = (2 * M) ^ Nv := (mul_pow 2 M Nv).symm
  have hlog_le : Real.log (halfPartitionFn k n lam z) ≤ (Nv : ℝ) * Real.log (2 * M) := by
    have h1 := Real.log_le_log hZ_pos hZ_le
    rwa [Real.log_pow] at h1
  have hNv_r : (0 : ℝ) < (Nv : ℝ) := by exact_mod_cast hNv_pos
  rw [freeEnergyApprox_def]
  change -Real.log (2 * M) / beta ≤ -Real.log (halfPartitionFn k n lam z) / (beta * (Nv : ℝ))
  rw [div_le_div_iff₀ hbeta (mul_pos hbeta hNv_r)]
  nlinarith

/-- For any `lam > 0`, `beta > 0`, and `AltSol k m r lam h l`, the finite-volume free energy
sequence `freeEnergyApprox k n lam beta (altField k m r true h l)` never diverges to `-∞`. -/
theorem not_tendsto_freeEnergyApprox_atBot {k m r : ℕ} {lam beta h l : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hsol : AltSol k m r lam h l) :
    ¬ Tendsto (fun n ↦ freeEnergyApprox k n lam beta (altField k m r true h l)) atTop atBot := by
  intro htend
  have hev := htend.eventually (eventually_lt_atBot (-Real.log (2 * max 1 lam) / beta))
  obtain ⟨n, hn⟩ := hev.exists
  linarith [freeEnergyApprox_altField_bounded_below hlam hbeta hsol n]

/-- At `k = 5, m = 0, r = 0, lam = 1, beta = 1`, the symmetric critical threshold satisfies
`0 < thm5CritLambda 5 0 < 1`, yet there exists a non-diagonal solution `(h, l)` of
`AltSol 5 0 0 1 h l` for which `freeEnergyApprox 5 n 1 1 (altField 5 0 0 true h l)` fails to
converge. -/
theorem theorem7a_zero_zero_counterexample :
    0 < thm5CritLambda 5 0 ∧ thm5CritLambda 5 0 < 1 ∧
      ∃ h l : ℝ, h ≠ l ∧ AltSol 5 0 0 1 h l ∧
        ¬ ∃ L : ℝ, Tendsto
          (fun n : ℕ ↦ freeEnergyApprox 5 n 1 1 (altField 5 0 0 true h l))
          atTop (𝓝 L) := by
  have hcrit0 : 0 < thm5CritLambda 5 0 := by rw [thm5CritLambda_def]; norm_num
  have hcrit1 : thm5CritLambda 5 0 < 1 := by rw [thm5CritLambda_def]; norm_num
  obtain ⟨h, l, hlt, _, _, hsol, _, _⟩ :=
    exists_three_altSol_of_eq_of_gt_crit (k := 5) (m := 0) (lam := 1) (by decide) (by decide) hcrit1
  exact ⟨hcrit0, hcrit1, h, l, hlt.ne, hsol,
    not_exists_tendsto_freeEnergyApprox_zero_zero_of_ne
      (by decide) zero_lt_one zero_lt_one hsol hlt.ne⟩

/-- At `k = 2, m = 0, r = 0, lam = 5, beta = 1`, where `m + r = k - 2` and
`lam > thm5CritLambda 2 0 = 4`, there exists a non-diagonal solution `(h, l)` of
`AltSol 2 0 0 5 h l` for which `freeEnergyApprox 2 n 5 1 (altField 2 0 0 true h l)` fails to
converge. -/
theorem theorem7b_zero_zero_counterexample :
    ∃ h l : ℝ, h ≠ l ∧ AltSol 2 0 0 5 h l ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun n : ℕ ↦ freeEnergyApprox 2 n 5 1 (altField 2 0 0 true h l))
        atTop (𝓝 L) := by
  have hcrit : thm5CritLambda 2 0 < 5 := by rw [thm5CritLambda_def]; norm_num
  obtain ⟨h, l, hlt, _, _, hsol, _, _⟩ :=
    exists_three_altSol_of_eq_of_gt_crit (k := 2) (m := 0) (lam := 5) (by decide) (by decide) hcrit
  exact ⟨h, l, hlt.ne, hsol,
    not_exists_tendsto_freeEnergyApprox_zero_zero_of_ne
      (by decide) (by norm_num) zero_lt_one hsol hlt.ne⟩

/-- At `k = 8, m = 1, r = 1, lam = 1, beta = 1`, the symmetric critical threshold satisfies
`0 < thm5CritLambda 8 1 < 1`, and there exists a non-diagonal solution `(h, l)` of
`AltSol 8 1 1 1 h l` whose free energy per site does not converge to
$-\frac{(8 - 1)(8 - 1)\ln h - (8^2 - 2 \cdot 8 + 1)\ln l}{8(2 \cdot 8 - 2)}$. -/
theorem theorem7a_finite_formula_counterexample :
    0 < thm5CritLambda 8 1 ∧ thm5CritLambda 8 1 < 1 ∧
      ∃ h l : ℝ, h ≠ l ∧ AltSol 8 1 1 1 h l ∧
        ¬ Tendsto (fun n ↦ freeEnergyApprox 8 n 1 1 (altField 8 1 1 true h l)) atTop
          (𝓝 (-((((8 : ℝ) - 1) * ((8 : ℝ) - 1) * Real.log h -
            ((8 : ℝ) ^ 2 - ((1 : ℝ) + 1) * 8 + 1) * Real.log l) /
            (1 * (8 : ℝ) * (2 * (8 : ℝ) - 1 - 1))))) := by
  have hcrit0 : 0 < thm5CritLambda 8 1 := by rw [thm5CritLambda_def]; norm_num
  have hcrit1 : thm5CritLambda 8 1 < 1 := by rw [thm5CritLambda_def]; norm_num
  obtain ⟨h, l, hlt, _, _, hsol, _, _⟩ :=
    exists_three_altSol_of_eq_of_gt_crit (k := 8) (m := 1) (lam := 1) (by decide) (by decide) hcrit1
  refine ⟨hcrit0, hcrit1, h, l, hlt.ne, hsol, fun hclaim ↦ ?_⟩
  rcases (altSol_iff 8 1 1 1 h l).1 hsol with ⟨hh, hl, _, heq_l⟩
  have hl_lt_one : l < 1 := by
    rw [heq_l, one_mul, one_mul, pow_one]
    have hinv_l : (1 + l)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hinv_h : (1 + h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpow_h : (1 + h)⁻¹ ^ (8 - 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_h
    calc
      (1 + l)⁻¹ * (1 + h)⁻¹ ^ (8 - 1) ≤ (1 + l)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hpow_h (by positivity)
      _ < 1 := by linarith
  have hlog_lt : Real.log h < Real.log l := Real.log_lt_log hh hlt
  have hlog_l_neg : Real.log l < 0 := Real.log_neg hl hl_lt_one
  have hlog_h_neg : Real.log h < 0 := Real.log_neg hh (hlt.trans hl_lt_one)
  have htrue := tendsto_freeEnergyApprox_altField (k := 8) (m := 1) (r := 1)
    (lam := 1) (beta := 1) (h := h) (l := l)
    (by decide) (by decide) (by decide) (by decide) (by decide) zero_lt_one zero_lt_one hsol
  have heq := tendsto_nhds_unique htrue hclaim
  norm_num at heq
  linarith

/-- At `k = 3, m = 1, r = 0` with critical activity $\lambda_{\mathrm{cr}} = 27/4$,
`(2/27, 8/27)` is a valid critical solution of `AltSol` while
$\binom{3}{2} \cdot \frac{27}{4} = \frac{81}{4} > 2^3$. -/
theorem theorem7b_hyp_counterexample :
    AltSol 3 1 0 (27 / 4) (2 / 27) (8 / 27) ∧
      (Nat.choose 3 2 : ℝ) * (27 / 4 : ℝ) > (2 : ℝ) ^ 3 := by
  refine ⟨?_, by norm_num [Nat.choose]⟩
  rw [altSol_iff]
  norm_num

end Papers.arxiv_2306_03429
