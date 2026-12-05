module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tom Meyerovitch and Omri Nisan Solan, "Automatic continuity of polynomial maps and cocycles",
arXiv:2306.15979, https://arxiv.org/abs/2306.15979 (DOI: https://doi.org/10.1090/proc/17069).
Original paper copyright (c) 2023 Tom Meyerovitch and Omri Nisan Solan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real Polynomial Characterization via Continuous Difference Operators

Algebraic and analytic lemmas characterizing real polynomials via finite difference operators
`f (x + t) - f x`, used to establish the polynomial representation of continuous functions
whose difference operators are polynomials of bounded degree.

## Main declarations

* `Polynomial.exists_comp_X_add_one_sub_eq`: surjectivity of the forward difference operator
  `P ↦ P(X + 1) - P(X)` on polynomials over a field of characteristic zero, with degree bound
  `P.natDegree ≤ q.natDegree + 1`.
* `Polynomial.natDegree_eq_zero_of_bdd_eval`: a real polynomial whose evaluation is uniformly
  bounded on `ℝ` has `natDegree = 0`.
* `Polynomial.exists_polynomial_of_continuous_sub_eq_eval`: a continuous function `f : ℝ → ℝ`
  whose forward differences `x ↦ f (x + t) - f x` agree with polynomials of degree at most `d`
  agrees with a polynomial of degree at most `d + 1`.
* `Polynomial.exists_fin_sum_pow_iff_exists_polynomial_natDegree_le`: equivalence between
  evaluation of a real polynomial of degree at most `d` and an explicit finite power sum
  `∑ i : Fin (d + 1), a i * x ^ (i : ℕ)`.
* `Polynomial.natDegree_comp_X_add_C_sub_le`: degree bound `(p.comp (X + C t) - p).natDegree ≤ d`
  for `p.natDegree ≤ d + 1`.

## Source correspondence

* Supports Theorem `thm:poly_R_diff` (`poly_cocycle_auto_cont.tex`, Section 1, lines 124–132),
  identifying continuous real-valued Leibman polynomials of degree at most `d` with ordinary
  real polynomials `∑ i : Fin (d + 1), a i * x ^ (i : ℕ)`.
-/

public section

open Filter Polynomial

namespace Papers.arxiv_2306_15979

namespace Polynomial

/-- For any polynomial `q` over a field `𝕜` of characteristic zero, there exists a polynomial
`P` with `P.natDegree ≤ q.natDegree + 1` such that `P.comp (X + 1) - P = q`. -/
theorem exists_comp_X_add_one_sub_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (q : Polynomial 𝕜) :
    ∃ P : Polynomial 𝕜, P.natDegree ≤ q.natDegree + 1 ∧ P.comp (X + 1) - P = q := by
  suffices h : ∀ n : ℕ, ∀ q : Polynomial 𝕜, q.natDegree ≤ n →
      ∃ P : Polynomial 𝕜, P.natDegree ≤ q.natDegree + 1 ∧ P.comp (X + 1) - P = q from
    h q.natDegree q le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq
    by_cases hq0 : q = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [hq0]
      · simp [hq0]
    · set m := q.natDegree with hm_def
      let c : 𝕜 := q.coeff m / ((m + 1 : ℕ) : 𝕜)
      let P₀ : Polynomial 𝕜 := C c * X ^ (m + 1)
      have hP₀_deg : P₀.natDegree ≤ m + 1 := by
        refine (natDegree_C_mul_le c _).trans ?_
        simp
      have hP₀_diff : P₀.comp (X + 1) - P₀ = C c * ((X + 1) ^ (m + 1) - X ^ (m + 1)) := by
        simp [P₀, mul_comp, pow_comp, mul_sub]
      have hcoeff_pow (k : ℕ) : ((X + 1 : Polynomial 𝕜) ^ (m + 1) - X ^ (m + 1)).coeff k =
          if k = m + 1 then 0 else ((m + 1).choose k : 𝕜) := by
        rw [coeff_sub, coeff_X_add_one_pow, coeff_X_pow]
        split_ifs with hk
        · subst hk
          simp
        · simp
      have hcoeff_P₀ (k : ℕ) : (P₀.comp (X + 1) - P₀).coeff k =
          c * (if k = m + 1 then 0 else ((m + 1).choose k : 𝕜)) := by
        rw [hP₀_diff, coeff_C_mul, hcoeff_pow]
      let q' : Polynomial 𝕜 := q - (P₀.comp (X + 1) - P₀)
      have hq'_coeff_ge (k : ℕ) (hk : m ≤ k) : q'.coeff k = 0 := by
        rw [coeff_sub, hcoeff_P₀]
        by_cases hkm : k = m
        · subst hkm
          have hne : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
          have hchoose : (m + 1).choose m = m + 1 := by
            rw [Nat.choose_succ_self_right]
          have hne0 : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          simp only [hne, ↓reduceIte, hchoose, c]
          rw [div_mul_cancel₀ _ hne0, sub_self]
        · have hgt : m < k := lt_of_le_of_ne hk (Ne.symm hkm)
          have hq_k : q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hgt
          rw [hq_k]
          by_cases hk1 : k = m + 1
          · simp [hk1]
          · have hgt1 : m + 1 < k := by omega
            simp [hk1, Nat.choose_eq_zero_of_lt hgt1]
      by_cases hq'0 : q' = 0
      · refine ⟨P₀, hP₀_deg, ?_⟩
        exact (sub_eq_zero.mp hq'0).symm
      · have hq'_deg_lt : q'.natDegree < m := by
          by_contra hge
          push Not at hge
          have hlead : q'.coeff q'.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq'0
          exact hlead (hq'_coeff_ge q'.natDegree hge)
        obtain ⟨P₁, hP₁_deg, hP₁_eq⟩ := ih q'.natDegree (lt_of_lt_of_le hq'_deg_lt hq) q' le_rfl
        refine ⟨P₀ + P₁, ?_, ?_⟩
        · refine (natDegree_add_le P₀ P₁).trans (max_le hP₀_deg ?_)
          omega
        · rw [add_comp, add_sub_add_comm, hP₁_eq]
          simp [q']

/-- If a real polynomial `r` is uniformly bounded on `ℝ`, then `r.natDegree = 0`. -/
theorem natDegree_eq_zero_of_bdd_eval {r : Polynomial ℝ}
    (hbdd : ∃ B : ℝ, ∀ x : ℝ, |r.eval x| ≤ B) : r.natDegree = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  have hbound : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ |r.eval x|) :=
    ⟨B, eventually_map.mpr (Eventually.of_forall hB)⟩
  have hdeg : r.degree ≤ 0 := (r.isBoundedUnder_abs_atTop_iff).mp hbound
  exact natDegree_eq_zero_iff_degree_le_zero.mpr hdeg

/-- Shifting a polynomial `p` of degree at most `d + 1` by a constant `t` drops the degree of
`p.comp (X + C t) - p` to at most `d`. -/
theorem natDegree_comp_X_add_C_sub_le {𝕜 : Type*} [CommRing 𝕜] {d : ℕ} {p : Polynomial 𝕜}
    (hp : p.natDegree ≤ d + 1) (t : 𝕜) :
    (p.comp (X + C t) - p).natDegree ≤ d := by
  have hpow (k : ℕ) (hk : k ≤ d + 1) : ((X + C t) ^ k - X ^ k).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_pow]
    by_cases hmk : m = k
    · subst hmk
      simp
    · have hkm : k < m := by omega
      simp [hmk, Nat.choose_eq_zero_of_lt hkm]
  have hdecomp : p.comp (X + C t) - p =
      ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * ((X + C t) ^ k - X ^ k) := by
    conv_lhs => rw [as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)]
    rw [sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_sub]
  rw [hdecomp]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_le : k ≤ d + 1 := by
    have : k < p.natDegree + 1 := Finset.mem_range.mp hk
    omega
  exact (natDegree_C_mul_le _ _).trans (hpow k hk_le)

/-- A continuous function `f : ℝ → ℝ` whose forward differences `x ↦ f (x + t) - f x` are
polynomials of degree at most `d` for every `t : ℝ` is itself a polynomial of degree at most
`d + 1`. -/
theorem exists_polynomial_of_continuous_sub_eq_eval {d : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f)
    (hdiff : ∀ t : ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ x : ℝ, f (x + t) - f x = q.eval x) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d + 1 ∧ ∀ x : ℝ, f x = p.eval x := by
  obtain ⟨q₁, hq₁_deg, hq₁_eq⟩ := hdiff 1
  obtain ⟨P, hP_deg, hP_diff⟩ := exists_comp_X_add_one_sub_eq q₁
  have hP_deg' : P.natDegree ≤ d + 1 := hP_deg.trans (Nat.add_le_add_right hq₁_deg 1)
  let g : ℝ → ℝ := fun x ↦ f x - P.eval x
  have hg_cont : Continuous g := hf.sub P.continuous
  have hg_per : Function.Periodic g 1 := by
    intro x
    have h1 : P.eval (x + 1) - P.eval x = q₁.eval x := by
      have h := congrArg (fun r ↦ r.eval x) hP_diff
      simpa [eval_sub, eval_comp] using h
    have h2 : f (x + 1) - f x = q₁.eval x := hq₁_eq x
    dsimp [g]
    linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hg_bdd : ∀ x : ℝ, |g x| ≤ M := by
    intro x
    have hfract_mem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hgx : g x = g (Int.fract x) := by
      have hper_k := hg_per.int_mul ⌊x⌋ (Int.fract x)
      simpa [mul_one, Int.fract_add_floor] using hper_k
    rw [hgx]
    simpa [Real.norm_eq_abs] using hM (Int.fract x) hfract_mem
  have hg_const : ∀ t : ℝ, g t = g 0 := by
    intro t
    obtain ⟨qt, _, hqt_eq⟩ := hdiff t
    let r : Polynomial ℝ := qt - (P.comp (X + C t) - P)
    have hr_eval (x : ℝ) : r.eval x = g (x + t) - g x := by
      have h1 : f (x + t) - f x = qt.eval x := hqt_eq x
      simp only [r, g, eval_sub, eval_comp, eval_add, eval_X, eval_C]
      linarith
    have hr_bdd : ∃ B : ℝ, ∀ x : ℝ, |r.eval x| ≤ B := by
      refine ⟨2 * M, fun x ↦ ?_⟩
      rw [hr_eval x]
      calc |g (x + t) - g x|
        _ ≤ |g (x + t)| + |g x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hg_bdd (x + t)) (hg_bdd x)
        _ = 2 * M := by ring
    have hr_deg : r.natDegree = 0 := natDegree_eq_zero_of_bdd_eval hr_bdd
    have hr_const (x : ℝ) : r.eval x = r.eval 0 := by
      rw [eq_C_of_natDegree_eq_zero hr_deg]
      simp
    have hstep (x : ℝ) : g (x + t) - g x = g t - g 0 := by
      have h := hr_const x
      rw [hr_eval x, hr_eval 0, zero_add] at h
      exact h
    have hiter (n : ℕ) : g (n * t) - g 0 = n * (g t - g 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := hstep (n * t)
        push_cast
        have hadd : (n : ℝ) * t + t = ((n : ℝ) + 1) * t := by ring
        rw [hadd] at h
        linarith
    have hmul_bdd (n : ℕ) : (n : ℝ) * |g t - g 0| ≤ 2 * M := by
      have h1 : |g (n * t) - g 0| ≤ 2 * M := by
        calc |g (n * t) - g 0|
          _ ≤ |g (n * t)| + |g 0| := abs_sub _ _
          _ ≤ M + M := add_le_add (hg_bdd _) (hg_bdd 0)
          _ = 2 * M := by ring
      rw [hiter n, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at h1
      exact h1
    have hdiff_zero : g t - g 0 = 0 := by
      by_contra hne
      have hpos : 0 < |g t - g 0| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * M / |g t - g 0|)
      have hlt : 2 * M < (n : ℝ) * |g t - g 0| := (div_lt_iff₀ hpos).mp hn
      linarith [hmul_bdd n]
    linarith
  refine ⟨P + C (g 0), ?_, fun x ↦ ?_⟩
  · refine (natDegree_add_le P (C (g 0))).trans (max_le hP_deg' ?_)
    simp
  · have hgx : f x - P.eval x = g 0 := hg_const x
    simp only [eval_add, eval_C]
    linarith

/-- A real-valued function agrees with a polynomial of degree at most `d` if and only if it can
be written as a finite linear combination `∑ i : Fin (d + 1), a i * x ^ (i : ℕ)`. -/
theorem exists_fin_sum_pow_iff_exists_polynomial_natDegree_le {d : ℕ} {f : ℝ → ℝ} :
    (∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ x : ℝ, f x = p.eval x) ↔
      ∃ a : Fin (d + 1) → ℝ, ∀ x : ℝ, f x = ∑ i : Fin (d + 1), a i * x ^ (i : ℕ) := by
  constructor
  · rintro ⟨p, hp_deg, hp_eq⟩
    refine ⟨fun i ↦ p.coeff i, fun x ↦ ?_⟩
    rw [hp_eq x, eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * x ^ k)]
  · rintro ⟨a, ha_eq⟩
    refine ⟨∑ i : Fin (d + 1), C (a i) * X ^ (i : ℕ), ?_, fun x ↦ ?_⟩
    · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      simp [Nat.lt_succ_iff.mp i.isLt]
    · rw [ha_eq x]
      have hsum := map_sum (evalRingHom x)
        (fun i : Fin (d + 1) ↦ C (a i) * X ^ (i : ℕ)) Finset.univ
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X] at hsum
      exact hsum.symm

end Polynomial

end Papers.arxiv_2306_15979
