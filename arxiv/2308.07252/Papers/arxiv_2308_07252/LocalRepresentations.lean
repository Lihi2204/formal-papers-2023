module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.TransducerDecomposition

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman

/-!
# Integers with Local Representations (`22`, `34`, Only-Local List, and `64`)

Formalization of Section 3 (*Integers with local representations*) of Katie Anders, Madeline Locus
Dawsey, Bruce Reznick, and Simone Sisneros-Thiry, *Representations of integers as quotients of
sums of distinct powers of three* (`arXiv:2308.07252v1`, https://arxiv.org/abs/2308.07252v1).

Section 3.1 establishes that all ternary quotient representations of $22$ and $34$ are local
(the former via direct polynomial coefficient equations, the latter via polynomial reversal
reducing to $22$), introduces a verified sliding-window certificate checker `checkNoUniversalCert`
and local trace verifier `isLocalRep_of_validTrace_eval_two`, and proves that all $31$ integers
listed in the preprint's only-local family have only local representations. Section 3.2 analyzes
$m = 64$, exhibiting a nontrivial universal representation, proving forward closure of the trap
$\{7, 2, 22\}$ in the transducer digraph, showing that any representation stepping up upon first
reaching carry $9$ must be local (in both coefficient and trace form), and verifying the explicit
example $22720 / 355$.

## Main declarations

- **Feasible-interval arithmetic helper**:
  - `Papers.arxiv_2308_07252.mem_feasibleInterval_nat_iff`.
- **Integers $22$ and $34$ (`OnlyLocalSection`)**:
  - `Papers.arxiv_2308_07252.hasOnlyLocalReps_of_rep_of_not_hasUniversalRep`,
    `Papers.arxiv_2308_07252.twentyTwo_not_hasUniversalRep`,
    `Papers.arxiv_2308_07252.twentyTwo_only_local`,
    `Papers.arxiv_2308_07252.thirtyFour_not_hasUniversalRep`,
    `Papers.arxiv_2308_07252.thirtyFour_only_local`.
- **Verified sliding-window certificate and local witness checker**:
  - `Papers.arxiv_2308_07252.bitsCode`, `Papers.arxiv_2308_07252.windowConvAux`,
    `Papers.arxiv_2308_07252.nextWindowCode`,
    `Papers.arxiv_2308_07252.isValidInvMask`, `Papers.arxiv_2308_07252.checkTreeAux`,
    `Papers.arxiv_2308_07252.checkNoUniversalCert`,
    `Papers.arxiv_2308_07252.not_hasUniversalRep_of_checkNoUniversalCert`,
    `Papers.arxiv_2308_07252.isLocalRep_of_validTrace_eval_two`,
    `Papers.arxiv_2308_07252.checkNoUniversalList`,
    `Papers.arxiv_2308_07252.not_hasUniversalRep_of_list_cert`,
    `Papers.arxiv_2308_07252.checkOnlyLocalEntry`,
    `Papers.arxiv_2308_07252.checkOnlyLocalList`,
    `Papers.arxiv_2308_07252.hasOnlyLocalReps_of_checkOnlyLocalEntry`,
    `Papers.arxiv_2308_07252.hasOnlyLocalReps_of_checkOnlyLocalList`.
- **All $31$ only-local integers**:
  - `Papers.arxiv_2308_07252.onlyLocal_list_line_1120`.
- **Case study $m = 64$ (`64Section`)**:
  - `Papers.arxiv_2308_07252.sixtyFour_nontrivial_universal`,
    `Papers.arxiv_2308_07252.sixtyFour_step_21_down_7_closed`,
    `Papers.arxiv_2308_07252.sixtyFour_local_of_stepUp_at_nine`,
    `Papers.arxiv_2308_07252.sixtyFour_local_of_stepUp_at_nine_trace`,
    `Papers.arxiv_2308_07252.example_64_local_stepUp_nine`.

## Source correspondence

- `arXiv:2308.07252v1`:
  - Section 3 and Section 3.1:
    - Theorem `\label{22allhard}` ↔ `Papers.arxiv_2308_07252.twentyTwo_not_hasUniversalRep`,
      `Papers.arxiv_2308_07252.twentyTwo_only_local`.
    - Corollary `\label{34allhard}` and Eq. (3.1) ↔
      `Papers.arxiv_2308_07252.thirtyFour_not_hasUniversalRep`,
      `Papers.arxiv_2308_07252.thirtyFour_only_local`.
    - List of $31$ only-local integers ↔ `Papers.arxiv_2308_07252.checkNoUniversalCert`,
      `Papers.arxiv_2308_07252.not_hasUniversalRep_of_checkNoUniversalCert`,
      `Papers.arxiv_2308_07252.onlyLocal_list_line_1120`.
  - Section 3.2 (`\label{64Section}` and Figure `\label{digraph for 64}`):
    - Nontrivial universal representation $256 / 4 = 64$ ↔
      `Papers.arxiv_2308_07252.sixtyFour_nontrivial_universal`.
    - Closed trap $\{7, 2, 22\}$ and forced prefix $0 \to 21 \to 28 \to 9$ ↔
      `Papers.arxiv_2308_07252.sixtyFour_step_21_down_7_closed`.
    - Theorem (step up at $9$ is local) ↔
      `Papers.arxiv_2308_07252.sixtyFour_local_of_stepUp_at_nine`,
      `Papers.arxiv_2308_07252.sixtyFour_local_of_stepUp_at_nine_trace`.
    - Example ($22720 / 355 = 64$) ↔ `Papers.arxiv_2308_07252.example_64_local_stepUp_nine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Feasible-Interval and Polynomial Quotient Helpers -/

section Helpers

/-- Integer characterization of membership in the feasible interval $\mathcal{I}_d$ for
$d \in \mathbb{N}$: $m \in \mathcal{I}_d$ if and only if $2 \cdot 3^d < 3 m$ and
$2 m < 3^{d+1}$. -/
theorem mem_feasibleInterval_nat_iff (m d : ℕ) :
    (m : ℝ) ∈ feasibleInterval (d : ℤ) ↔ 2 * 3 ^ d < 3 * m ∧ 2 * m < 3 ^ (d + 1) := by
  rw [mem_feasibleInterval_iff, zpow_natCast]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 : (2 : ℝ) * (3 : ℝ) ^ d < 3 * (m : ℝ) := by linarith
      exact_mod_cast h1
    · have h2 : 2 * (m : ℝ) < (3 : ℝ) ^ (d + 1) := by
        rw [pow_succ']
        linarith
      exact_mod_cast h2
  · rintro ⟨hlo, hhi⟩
    have hlo_r : (2 : ℝ) * (3 : ℝ) ^ d < 3 * (m : ℝ) := by exact_mod_cast hlo
    have hhi_r : 2 * (m : ℝ) < (3 : ℝ) ^ (d + 1) := by exact_mod_cast hhi
    rw [pow_succ'] at hhi_r
    exact ⟨by linarith, by linarith⟩

private lemma exists_quotientPoly_of_isUniversalRep {m : ℤ} {d : ℕ} {p q : ℤ[X]}
    (hrep : IsUniversalRep m p q) (hfeas : (m : ℝ) ∈ feasibleInterval (d : ℤ)) :
    ∃ g : ℤ[X], p = g * q ∧ g.natDegree = d ∧ g.coeff 0 = 1 ∧ g.coeff d = 1 ∧
      (∀ k, d < k → g.coeff k = 0) ∧ g.eval 3 = m := by
  obtain ⟨g, hg⟩ := hrep.dvd
  have hp_eq : p = g * q := by rw [hg, mul_comm]
  have hdeg_p : p.natDegree = q.natDegree + d := by
    have h := natDegree_eq_of_isTernaryQuotientRep_mem_feasibleInterval hrep.toRep hfeas
    simpa using h
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp_eq
    exact hrep.toRep.1.ne_zero hp_eq
  have hq_ne : q ≠ 0 := hrep.toRep.2.1.ne_zero
  have hg_deg : g.natDegree = d := by
    have hmul_deg := natDegree_mul hg_ne hq_ne
    rw [← hp_eq] at hmul_deg
    omega
  have hg0 : g.coeff 0 = 1 := by
    have h0 := congrArg (fun u : ℤ[X] ↦ u.coeff 0) hp_eq
    rw [hrep.toRep.1.coeff_zero_eq_one, mul_coeff_zero, hrep.toRep.2.1.coeff_zero_eq_one,
      mul_one] at h0
    exact h0.symm
  have hgd : g.coeff d = 1 := by
    have hlead := congrArg leadingCoeff hp_eq
    rw [hrep.toRep.1.monic.leadingCoeff, leadingCoeff_mul, hrep.toRep.2.1.monic.leadingCoeff,
      mul_one] at hlead
    rw [← hg_deg]
    exact hlead.symm
  have hgeval : g.eval 3 = m := by
    have hev := hrep.toRep.2.2
    rw [hp_eq, eval_mul] at hev
    have hq_pos : 0 < q.eval 3 := hrep.toRep.2.1.eval_pos (by decide)
    nlinarith
  exact ⟨g, hp_eq, hg_deg, hg0, hgd, fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega), hgeval⟩

private lemma not_dvd_of_eval_not_dvd {p q : ℤ[X]} (x : ℤ) (h : ¬ q.eval x ∣ p.eval x) :
    ¬ q ∣ p :=
  fun ⟨t, ht⟩ ↦ h ⟨t.eval x, by rw [ht, eval_mul]⟩

private lemma isNewmanPoly_of_eq_sum {p : ℤ[X]} {S : Finset ℕ} (h0 : 0 ∈ S)
    (hp : ∑ k ∈ S, (X : ℤ[X]) ^ k = p) : p.IsNewmanPoly := by
  classical
  rw [← hp, isNewmanPoly_iff]
  constructor
  · intro j
    rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    by_cases hj : j ∈ S
    · right
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        rw [ite_eq_right hkj.symm]
      · intro hnot
        exact absurd hj hnot
    · left
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ite_eq_right (by rintro rfl; exact hj hk)]
  · rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [ite_eq_right hk0.symm]
    · intro hnot
      exact absurd h0 hnot

/-- Combining any ternary quotient representation of $m$ with $\neg \mathrm{HasUniversalRep}\ m$
yields $\mathrm{HasOnlyLocalReps}\ m$. -/
theorem hasOnlyLocalReps_of_rep_of_not_hasUniversalRep {m : ℤ} {p₀ q₀ : ℤ[X]}
    (hrep₀ : IsTernaryQuotientRep m p₀ q₀) (hnuniv : ¬ HasUniversalRep m) :
    HasOnlyLocalReps m :=
  ⟨hrep₀.mem_ternaryQuotientSet, fun p q hrep ↦
    (isUniversalRep_or_isLocalRep hrep).resolve_left fun huniv ↦ hnuniv ⟨p, q, huniv⟩⟩

end Helpers

/-! ### Only-Local Proofs for 22 and 34 -/

section TwentyTwoAndThirtyFour

/-- Every representation of $22$ as a quotient of Newman polynomials at $3$ is local:
$22$ admits no universal representation. -/
theorem twentyTwo_not_hasUniversalRep : ¬ HasUniversalRep 22 := by
  rintro ⟨p, q, hrep⟩
  have hfeas : ((22 : ℕ) : ℝ) ∈ feasibleInterval (3 : ℤ) :=
    (mem_feasibleInterval_nat_iff 22 3).mpr (by decide)
  obtain ⟨g, hp_eq, hg_deg, hg0, hg3, hg_hi, hg_eval⟩ :=
    exists_quotientPoly_of_isUniversalRep (d := 3) hrep hfeas
  have hg_form : g = X ^ 3 + (g.coeff 2 : ℤ[X]) * X ^ 2 + (g.coeff 1 : ℤ[X]) * X + 1 := by
    have hrhs_deg :
        (X ^ 3 + (g.coeff 2 : ℤ[X]) * X ^ 2 + (g.coeff 1 : ℤ[X]) * X + 1).natDegree ≤ 3 := by
      compute_degree!
    ext k
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k
      · simp [hg0]
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [hg3, coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
    · rw [hg_hi k (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hsum_eval : 1 + 3 * g.coeff 1 + 9 * g.coeff 2 + 27 = 22 := by
    have he := congrArg (eval 3) hg_form
    rw [hg_eval] at he
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_intCast, Int.cast_id, eval_one] at he
    linarith
  have hp1_eq : p.coeff 1 = q.coeff 1 + g.coeff 1 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 1) hp_eq
    rw [hg_form] at hc
    simp only [add_mul, mul_assoc, one_mul, coeff_add, coeff_X_pow_mul', coeff_intCast_mul,
      coeff_X_mul, hrep.toRep.2.1.coeff_zero_eq_one] at hc
    norm_num at hc
    omega
  have hp1_01 : p.coeff 1 = 0 ∨ p.coeff 1 = 1 := hrep.toRep.1.coeff_eq_zero_or_one 1
  have hq1_01 : q.coeff 1 = 0 ∨ q.coeff 1 = 1 := hrep.toRep.2.1.coeff_eq_zero_or_one 1
  have he1 : g.coeff 1 = 1 := by omega
  have he2 : g.coeff 2 = -1 := by omega
  have hg_exact : g = X ^ 3 - X ^ 2 + X + 1 := by
    rw [hg_form, he1, he2]
    push_cast
    ring
  have hp_exact : p = (X ^ 3 - X ^ 2 + X + 1) * q := by rw [hp_eq, hg_exact]
  have hp2_eq : p.coeff 2 = q.coeff 2 + q.coeff 1 - 1 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 2) hp_exact
    simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_mul,
      hrep.toRep.2.1.coeff_zero_eq_one] at hc
    norm_num at hc
    omega
  have hp2_01 : p.coeff 2 = 0 ∨ p.coeff 2 = 1 := hrep.toRep.1.coeff_eq_zero_or_one 2
  have hq2_01 : q.coeff 2 = 0 ∨ q.coeff 2 = 1 := hrep.toRep.2.1.coeff_eq_zero_or_one 2
  have hq1_0 : q.coeff 1 = 0 := by omega
  have hq2_1 : q.coeff 2 = 1 := by omega
  have hp3_eq : p.coeff 3 = q.coeff 3 + 2 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 3) hp_exact
    simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_mul,
      hrep.toRep.2.1.coeff_zero_eq_one] at hc
    norm_num at hc
    omega
  have hp3_01 : p.coeff 3 = 0 ∨ p.coeff 3 = 1 := hrep.toRep.1.coeff_eq_zero_or_one 3
  have hq3_01 : q.coeff 3 = 0 ∨ q.coeff 3 = 1 := hrep.toRep.2.1.coeff_eq_zero_or_one 3
  omega

/-- The integer $22$ belongs to $\mathcal{A}/\mathcal{A}$ and has only local representations,
witnessed by the local representation $(X^6 + X^4 + X + 1)/(X^3 + X^2 + 1)$. -/
theorem twentyTwo_only_local : HasOnlyLocalReps 22 := by
  have hloc : IsLocalRep 22 (X ^ 6 + X ^ 4 + X + 1) (X ^ 3 + X ^ 2 + 1) :=
    ⟨example_22_indecomposable_reps.1.toRep, not_dvd_of_eval_not_dvd 2 (by
      norm_num [eval_add, eval_pow, eval_X, eval_one])⟩
  exact hasOnlyLocalReps_of_rep_of_not_hasUniversalRep hloc.toRep twentyTwo_not_hasUniversalRep

/-- Every representation of $34$ as a quotient of Newman polynomials at $3$ is local:
reversing $p, q$, and $X^3 + X^2 - X + 1$ produces a universal representation of $22$,
contradicting `Papers.arxiv_2308_07252.twentyTwo_not_hasUniversalRep`. -/
theorem thirtyFour_not_hasUniversalRep : ¬ HasUniversalRep 34 := by
  rintro ⟨p, q, hrep⟩
  have hfeas : ((34 : ℕ) : ℝ) ∈ feasibleInterval (3 : ℤ) :=
    (mem_feasibleInterval_nat_iff 34 3).mpr (by decide)
  obtain ⟨h, hp_eq, -, hh0, hh3, hh_hi, hh_eval⟩ :=
    exists_quotientPoly_of_isUniversalRep (d := 3) hrep hfeas
  have hh_form : h = X ^ 3 + (h.coeff 2 : ℤ[X]) * X ^ 2 + (h.coeff 1 : ℤ[X]) * X + 1 := by
    have hrhs_deg :
        (X ^ 3 + (h.coeff 2 : ℤ[X]) * X ^ 2 + (h.coeff 1 : ℤ[X]) * X + 1).natDegree ≤ 3 := by
      compute_degree!
    ext k
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k
      · simp [hh0]
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [hh3, coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
    · rw [hh_hi k (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hsum_eval : 1 + 3 * h.coeff 1 + 9 * h.coeff 2 + 27 = 34 := by
    have he := congrArg (eval 3) hh_form
    rw [hh_eval] at he
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_intCast, Int.cast_id, eval_one] at he
    linarith
  have hp1_eq : p.coeff 1 = q.coeff 1 + h.coeff 1 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 1) hp_eq
    rw [hh_form] at hc
    simp only [add_mul, mul_assoc, one_mul, coeff_add, coeff_X_pow_mul', coeff_intCast_mul,
      coeff_X_mul, hrep.toRep.2.1.coeff_zero_eq_one] at hc
    norm_num at hc
    omega
  have hp1_01 : p.coeff 1 = 0 ∨ p.coeff 1 = 1 := hrep.toRep.1.coeff_eq_zero_or_one 1
  have hq1_01 : q.coeff 1 = 0 ∨ q.coeff 1 = 1 := hrep.toRep.2.1.coeff_eq_zero_or_one 1
  have he1 : h.coeff 1 = -1 := by omega
  have he2 : h.coeff 2 = 1 := by omega
  have hh_exact : h = X ^ 3 + X ^ 2 - X + 1 := by
    rw [hh_form, he1, he2]
    push_cast
    ring
  have hp_exact : p = (X ^ 3 + X ^ 2 - X + 1) * q := by rw [hp_eq, hh_exact]
  have hrev_h : (X ^ 3 + X ^ 2 - X + 1 : ℤ[X]).reverse = X ^ 3 - X ^ 2 + X + 1 := by
    have hdeg : (X ^ 3 + X ^ 2 - X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
    have hdeg_rhs : (X ^ 3 - X ^ 2 + X + 1 : ℤ[X]).natDegree ≤ 3 := by compute_degree!
    ext k
    rcases k with _ | _ | _ | _ | k
    · rw [coeff_reverse, hdeg, revAt_le (by decide)]
      simp [coeff_X, coeff_one]
    · rw [coeff_reverse, hdeg, revAt_le (by decide)]
      simp [coeff_X_pow, coeff_X, coeff_one]
    · rw [coeff_reverse, hdeg, revAt_le (by decide)]
      simp [coeff_X_pow, coeff_X, coeff_one]
    · rw [coeff_reverse, hdeg, revAt_le (by decide)]
      simp [coeff_X_pow, coeff_X, coeff_one]
    · have hl : ((X ^ 3 + X ^ 2 - X + 1 : ℤ[X]).reverse).coeff (k + 4) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (reverse_natDegree_le _) (by rw [hdeg]; omega))
      have hr : (X ^ 3 - X ^ 2 + X + 1 : ℤ[X]).coeff (k + 4) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hl, hr]
  have hp_rev : p.reverse = (X ^ 3 - X ^ 2 + X + 1) * q.reverse := by
    have hmul := congrArg reverse hp_exact
    rwa [reverse_mul_of_domain, hrev_h] at hmul
  have huniv_22 : IsUniversalRep 22 p.reverse q.reverse := by
    refine ⟨⟨hrep.toRep.1.reverse_isNewmanPoly, hrep.toRep.2.1.reverse_isNewmanPoly, ?_⟩, ⟨X ^ 3 - X
    ^ 2 + X + 1, by
      rw [hp_rev, mul_comm]⟩⟩
    have he := congrArg (eval 3) hp_rev
    have hg22 : (X ^ 3 - X ^ 2 + X + 1 : ℤ[X]).eval 3 = 22 := by norm_num
    rw [eval_mul, hg22] at he
    exact he.symm
  exact twentyTwo_not_hasUniversalRep ⟨p.reverse, q.reverse, huniv_22⟩

/-- The integer $34$ belongs to $\mathcal{A}/\mathcal{A}$ and has only local representations,
witnessed by the local representation $(X^6 + X^5 + X^4 + 1)/(X^3 + X + 1)$. -/
theorem thirtyFour_only_local : HasOnlyLocalReps 34 := by
  let tr34 : List (Bool × Bool) :=
    [(true, true), (false, true), (false, false), (false, true), (true, false),
     (true, false), (true, false)]
  have hrep34 :
      IsIndecomposableRep 34 (X ^ 6 + X ^ 5 + X ^ 4 + 1) (X ^ 3 + X + 1) := by
    have hraw := isIndecomposableRep_of_validTrace_bool (by decide : 1 ≤ 34) (by decide) tr34
      (by decide)
    have hp : bitsToPoly (tr34.map Prod.fst) = X ^ 6 + X ^ 5 + X ^ 4 + 1 := by
      simp [tr34, bitsToPoly_cons, bitsToPoly_nil]
      ring
    have hq : bitsToPoly (tr34.map Prod.snd) = X ^ 3 + X + 1 := by
      simp [tr34, bitsToPoly_cons, bitsToPoly_nil]
      ring
    simpa [hp, hq] using hraw
  have hloc34 : IsLocalRep 34 (X ^ 6 + X ^ 5 + X ^ 4 + 1) (X ^ 3 + X + 1) :=
    ⟨hrep34.toRep, not_dvd_of_eval_not_dvd 2 (by
      norm_num [eval_add, eval_pow, eval_X, eval_one])⟩
  exact hasOnlyLocalReps_of_rep_of_not_hasUniversalRep hloc34.toRep thirtyFour_not_hasUniversalRep

end TwentyTwoAndThirtyFour

/-! ### Verified Sliding-Window Certificate and Local Trace Checker -/

section SlidingWindowCert

/-- Encode a little-endian list of Boolean digits as a natural number (`b₀ + 2 * b₁ + ...`). -/
def bitsCode : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsCode bs

/-- Unfolding equation for `Papers.arxiv_2308_07252.bitsCode`. -/
theorem bitsCode_def (bs : List Bool) :
    bitsCode bs = match bs with
      | [] => 0
      | b :: bs' => (if b then 1 else 0) + 2 * bitsCode bs' := by
  cases bs <;> rfl

/-- Empty bit list has code $0$. -/
@[simp, grind =] theorem bitsCode_nil : bitsCode [] = 0 := rfl

/-- Cons step for `Papers.arxiv_2308_07252.bitsCode`. -/
@[simp, grind =] theorem bitsCode_cons (b : Bool) (bs : List Bool) :
    bitsCode (b :: bs) = (if b then 1 else 0) + 2 * bitsCode bs := rfl

/-- Upper bound `bitsCode bs < 2 ^ bs.length`. -/
theorem bitsCode_lt_two_pow (bs : List Bool) : bitsCode bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsCode_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Concatenation formula for `Papers.arxiv_2308_07252.bitsCode`. -/
theorem bitsCode_append (xs ys : List Bool) :
    bitsCode (xs ++ ys) = bitsCode xs + 2 ^ xs.length * bitsCode ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, bitsCode_cons, ih, List.length_cons, pow_succ']
    ring

/-- A list of `false`s has code $0$. -/
@[simp] theorem bitsCode_replicate_false (k : ℕ) :
    bitsCode (List.replicate k false) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, bitsCode_cons, ih]; simp

/-- Bit extraction from `Papers.arxiv_2308_07252.bitsCode`. -/
@[simp] theorem testBit_bitsCode (bs : List Bool) (i : ℕ) :
    (bitsCode bs).testBit i = bs[i]?.getD false := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero =>
      rw [bitsCode_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [bitsCode_cons, Nat.testBit_add_one]
      have hdiv : ((if b then 1 else 0) + 2 * bitsCode bs) / 2 = bitsCode bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih, List.getElem?_cons_succ]

/-- Evaluation at $x = 2$ of `bitsToPoly bs` equals `(bitsCode bs : ℤ)`. -/
theorem eval_two_bitsToPoly (bs : List Bool) :
    (bitsToPoly bs).eval 2 = (bitsCode bs : ℤ) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [bitsToPoly_cons, bitsCode_cons, eval_add, eval_C, eval_mul, eval_X, ih]
    cases b <;> simp

/-- Convolution dot product $\sum_i e_i \cdot \mathrm{bit}(s, \mathrm{pos} - i)$ used in both the
coefficient-tree search and the sliding-window transition equation. -/
def windowConvAux (s : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | pos, e :: es => (if s.testBit pos then e else 0) + windowConvAux s (pos - 1) es

/-- Unfolding equation for `Papers.arxiv_2308_07252.windowConvAux`. -/
theorem windowConvAux_def (s pos : ℕ) (es : List ℤ) :
    windowConvAux s pos es = match es with
      | [] => 0
      | e :: es' => (if s.testBit pos then e else 0) + windowConvAux s (pos - 1) es' := by
  cases es <;> rfl

/-- Empty coefficient list gives convolution sum $0$. -/
@[simp, grind =] theorem windowConvAux_nil (s pos : ℕ) : windowConvAux s pos [] = 0 := rfl

/-- Cons step for `Papers.arxiv_2308_07252.windowConvAux`. -/
@[simp, grind =] theorem windowConvAux_cons (s pos : ℕ) (e : ℤ) (es : List ℤ) :
    windowConvAux s pos (e :: es) =
      (if s.testBit pos then e else 0) + windowConvAux s (pos - 1) es := rfl

private lemma windowConvAux_eq_sum (g q : ℤ[X]) (hq : q.IsNewmanPoly) (base : ℕ) :
    ∀ (eHist : List ℤ) (offset s : ℕ), 1 ≤ offset →
      (∀ i < eHist.length, eHist[i]? = some (g.coeff (offset + i))) →
      (∀ pos, 1 ≤ pos → pos ≤ eHist.length → s.testBit pos = decide (q.coeff (base + pos) = 1)) →
      windowConvAux s eHist.length eHist =
        ∑ j ∈ Finset.Ico offset (offset + eHist.length),
          g.coeff j * q.coeff (base + eHist.length + offset - j) := by
  intro eHist
  induction eHist with
  | nil =>
    intro offset s _ _ _
    simp
  | cons e es ih =>
    intro offset s hoff he hs
    rw [List.length_cons, windowConvAux_cons, Nat.add_sub_cancel]
    have he0 : e = g.coeff offset := by
      have h0 := he 0 (Nat.succ_pos _)
      simpa using h0
    have hbit_top : s.testBit (es.length + 1) = decide (q.coeff (base + (es.length + 1)) = 1) :=
      hs (es.length + 1) (Nat.succ_pos _) le_rfl
    have hq_top :
        (if s.testBit (es.length + 1) then e else 0) =
          g.coeff offset * q.coeff (base + (es.length + 1) + offset - offset) := by
      rw [hbit_top, he0, Nat.add_sub_cancel]
      rcases hq.coeff_eq_zero_or_one (base + (es.length + 1)) with hq0 | hq0
      · simp [hq0]
      · simp [hq0]
    have hih := ih (offset + 1) s (by omega)
      (fun i hi ↦ by
        have h := he (i + 1) (Nat.succ_lt_succ hi)
        rwa [show offset + (i + 1) = (offset + 1) + i by omega] at h)
      (fun pos hp1 hp2 ↦ hs pos hp1 (Nat.le_succ_of_le hp2))
    have hsum_tail :
        ∑ j ∈ Finset.Ico (offset + 1) (offset + 1 + es.length),
          g.coeff j * q.coeff (base + es.length + (offset + 1) - j) =
          ∑ j ∈ Finset.Ico (offset + 1) (offset + (es.length + 1)),
            g.coeff j * q.coeff (base + (es.length + 1) + offset - j) := by
      rw [show offset + 1 + es.length = offset + (es.length + 1) by omega]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show base + es.length + (offset + 1) - j = base + (es.length + 1) + offset - j by omega]
    have hsplit :
        ∑ j ∈ Finset.Ico offset (offset + (es.length + 1)),
          g.coeff j * q.coeff (base + (es.length + 1) + offset - j) =
          g.coeff offset * q.coeff (base + (es.length + 1) + offset - offset) +
            ∑ j ∈ Finset.Ico (offset + 1) (offset + (es.length + 1)),
              g.coeff j * q.coeff (base + (es.length + 1) + offset - j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [hq_top, hih, hsum_tail, hsplit]

/-- Shift a $d$-bit window code left by dropping bit $0$ and inserting `dNext` at bit `d - 1`. -/
def nextWindowCode (d s : ℕ) (dNext : Bool) : ℕ :=
  s / 2 + if dNext then 2 ^ (d - 1) else 0

/-- Unfolding equation for `Papers.arxiv_2308_07252.nextWindowCode`. -/
theorem nextWindowCode_def (d s : ℕ) (dNext : Bool) :
    nextWindowCode d s dNext = s / 2 + if dNext then 2 ^ (d - 1) else 0 := rfl

private lemma nextWindowCode_bitsCode {d : ℕ} {b : Bool} {rest : List Bool}
    (hlen : rest.length = d - 1) (dNext : Bool) :
    nextWindowCode d (bitsCode (b :: rest)) dNext = bitsCode (rest ++ [dNext]) := by
  rw [nextWindowCode_def, bitsCode_cons, bitsCode_append, hlen]
  have hdiv : ((if b then 1 else 0) + 2 * bitsCode rest) / 2 = bitsCode rest := by
    cases b
    · simp
    · simp; omega
  rw [hdiv]
  cases dNext <;> simp

/-- Check that `invMask` defines a forward-closed subset of $\mathrm{Fin}(2^d)$ containing
`bitsCode dInit`, excluding $0$, and closed under all `(cNext, dNext) ∈ {0, 1}^2` steps for the
quotient coefficients `eHist`. -/
def isValidInvMask (d : ℕ) (eHist : List ℤ) (dInit : List Bool) (invMask : ℕ) : Bool :=
  !(invMask.testBit 0) &&
  invMask.testBit (bitsCode dInit) &&
  (List.finRange (2 ^ d)).all fun s ↦
    !invMask.testBit s.val ||
    [false, true].all fun dNext ↦
      let cNext : ℤ :=
        (if dNext then 1 else 0) + windowConvAux s.val (d - 1) eHist +
          (if s.val.testBit 0 then 1 else 0)
      if cNext == 0 || cNext == 1 then invMask.testBit (nextWindowCode d s.val dNext) else true

/-- Unfolding equation for `Papers.arxiv_2308_07252.isValidInvMask`. -/
theorem isValidInvMask_def (d : ℕ) (eHist : List ℤ) (dInit : List Bool) (invMask : ℕ) :
    isValidInvMask d eHist dInit invMask =
      (!(invMask.testBit 0) &&
      invMask.testBit (bitsCode dInit) &&
      (List.finRange (2 ^ d)).all fun s ↦
        !invMask.testBit s.val ||
        [false, true].all fun dNext ↦
          let cNext : ℤ :=
            (if dNext then 1 else 0) + windowConvAux s.val (d - 1) eHist +
              (if s.val.testBit 0 then 1 else 0)
          if cNext == 0 || cNext == 1 then
            invMask.testBit (nextWindowCode d s.val dNext)
          else true) :=
  rfl

/-- Recursively traverse the depth-$(d - 1)$ quotient-coefficient tree and verify that every valid
leaf `(eHist, dInit)` with remaining evaluation `rem = 0` is witnessed in `certs`. -/
def checkTreeAux (d : ℕ) (certs : List (List ℤ × List Bool × ℕ)) :
    ℕ → ℤ → List ℤ → List Bool → Bool
  | 0, rem, eHist, dInit =>
    if rem == 0 then
      certs.any fun entry ↦
        entry.1 == eHist && entry.2.1 == dInit && isValidInvMask d eHist dInit entry.2.2
    else true
  | n + 1, rem, eHist, dHist =>
    let step := dHist.length
    let conv := windowConvAux (bitsCode dHist) (step - 1) eHist
    [(false, false), (false, true), (true, false), (true, true)].all fun (cBit, dBit) ↦
      let ei : ℤ := (if cBit then 1 else 0) - (if dBit then 1 else 0) - conv
      if (rem - ei) % 3 == 0 then
        checkTreeAux d certs n ((rem - ei) / 3) (eHist ++ [ei]) (dHist ++ [dBit])
      else true

/-- Unfolding equation for `Papers.arxiv_2308_07252.checkTreeAux`. -/
theorem checkTreeAux_def (d : ℕ) (certs : List (List ℤ × List Bool × ℕ))
    (n : ℕ) (rem : ℤ) (eHist : List ℤ) (dHist : List Bool) :
    checkTreeAux d certs n rem eHist dHist = match n with
      | 0 =>
        if rem == 0 then
          certs.any fun entry ↦
            entry.1 == eHist && entry.2.1 == dHist && isValidInvMask d eHist dHist entry.2.2
        else true
      | n' + 1 =>
        let step := dHist.length
        let conv := windowConvAux (bitsCode dHist) (step - 1) eHist
        [(false, false), (false, true), (true, false), (true, true)].all fun (cBit, dBit) ↦
          let ei : ℤ := (if cBit then 1 else 0) - (if dBit then 1 else 0) - conv
          if (rem - ei) % 3 == 0 then
            checkTreeAux d certs n' ((rem - ei) / 3) (eHist ++ [ei]) (dHist ++ [dBit])
          else true := by
  cases n <;> rfl

/-- Leaf case of `Papers.arxiv_2308_07252.checkTreeAux`. -/
@[simp, grind =] theorem checkTreeAux_zero (d : ℕ) (certs : List (List ℤ × List Bool × ℕ))
    (rem : ℤ) (eHist : List ℤ) (dInit : List Bool) :
    checkTreeAux d certs 0 rem eHist dInit =
      if rem == 0 then
        certs.any fun entry ↦
          entry.1 == eHist && entry.2.1 == dInit && isValidInvMask d eHist dInit entry.2.2
      else true := rfl

/-- Recursive branch step of `Papers.arxiv_2308_07252.checkTreeAux`. -/
@[simp, grind =] theorem checkTreeAux_succ (d : ℕ) (certs : List (List ℤ × List Bool × ℕ))
    (n : ℕ) (rem : ℤ) (eHist : List ℤ) (dHist : List Bool) :
    checkTreeAux d certs (n + 1) rem eHist dHist =
      let conv := windowConvAux (bitsCode dHist) (dHist.length - 1) eHist
      [(false, false), (false, true), (true, false), (true, true)].all fun (cBit, dBit) ↦
        let ei : ℤ := (if cBit then 1 else 0) - (if dBit then 1 else 0) - conv
        if (rem - ei) % 3 == 0 then
          checkTreeAux d certs n ((rem - ei) / 3) (eHist ++ [ei]) (dHist ++ [dBit])
        else true := rfl

/-- Computable sliding-window certificate checker for ruling out universal representations of
$m \in \mathcal{I}_d$ ($d \ge 1$). -/
def checkNoUniversalCert (m d : ℕ) (certs : List (List ℤ × List Bool × ℕ)) : Bool :=
  let rem0Num : ℤ := (m : ℤ) - 1 - (3 : ℤ) ^ d
  decide (1 ≤ d) && decide (rem0Num % 3 = 0) &&
    checkTreeAux d certs (d - 1) (rem0Num / 3) [] [true]

/-- Unfolding equation for `Papers.arxiv_2308_07252.checkNoUniversalCert`. -/
theorem checkNoUniversalCert_def (m d : ℕ) (certs : List (List ℤ × List Bool × ℕ)) :
    checkNoUniversalCert m d certs =
      (decide (1 ≤ d) && decide (((m : ℤ) - 1 - (3 : ℤ) ^ d) % 3 = 0) &&
        checkTreeAux d certs (d - 1) (((m : ℤ) - 1 - (3 : ℤ) ^ d) / 3) [] [true]) := rfl

private lemma coeff_mul_eq_sum_range_of_le (g q : ℤ[X]) {d k : ℕ}
    (hg_hi : ∀ j, d < j → g.coeff j = 0) :
    (g * q).coeff k = ∑ j ∈ Finset.range (min (k + 1) (d + 1)), g.coeff j * q.coeff (k - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g.coeff i * q.coeff j) k]
  rcases le_or_gt (k + 1) (d + 1) with hle | hgt
  · rw [min_eq_left hle]
  · rw [min_eq_right hgt.le]
    symm
    refine Finset.sum_subset (Finset.range_mono hgt.le) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    have hdj : d < j := by omega
    rw [hg_hi j hdj, zero_mul]

private lemma checkTreeAux_reach_leaf (d : ℕ) (certs : List (List ℤ × List Bool × ℕ))
    (p q g : ℤ[X]) (hp : p.IsNewmanPoly) (hq : q.IsNewmanPoly) (hpq : p = g * q)
    (hg0 : g.coeff 0 = 1) (hg_hi : ∀ j, d < j → g.coeff j = 0) :
    ∀ (t k : ℕ), t + k = d - 1 → 1 ≤ d →
      let rem := ∑ j ∈ Finset.Ico (k + 1) d, g.coeff j * (3 : ℤ) ^ (j - (k + 1))
      let eHist := (List.range k).map fun i ↦ g.coeff (i + 1)
      let dHist := (List.range (k + 1)).map fun i ↦ decide (q.coeff i = 1)
      checkTreeAux d certs t rem eHist dHist = true →
      ∃ invMask : ℕ, isValidInvMask d
        ((List.range (d - 1)).map fun i ↦ g.coeff (i + 1))
        ((List.range d).map fun i ↦ decide (q.coeff i = 1)) invMask = true := by
  intro t
  induction t with
  | zero =>
    intro k hk hd rem eHist dHist hcheck
    have hkd : k = d - 1 := by omega
    have hrem0 : rem = 0 := by
      dsimp [rem]
      rw [hkd, Nat.sub_add_cancel hd, Finset.Ico_self, Finset.sum_empty]
    rw [checkTreeAux_zero, hrem0] at hcheck
    simp only [beq_self_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hcheck
    obtain ⟨entry, _, ⟨he_eq, hd_eq⟩, hvalid⟩ := hcheck
    refine ⟨entry.2.2, ?_⟩
    have he_eq' : ((List.range (d - 1)).map fun i ↦ g.coeff (i + 1)) = eHist := by
      simp [eHist, hkd]
    have hd_eq' : ((List.range d).map fun i ↦ decide (q.coeff i = 1)) = dHist := by
      simp [dHist, hkd, Nat.sub_add_cancel hd]
    rwa [he_eq', hd_eq']
  | succ t ih =>
    intro k hk hd rem eHist dHist hcheck
    rw [checkTreeAux_succ, List.all_eq_true] at hcheck
    let cBit : Bool := decide (p.coeff (k + 1) = 1)
    let dBit : Bool := decide (q.coeff (k + 1) = 1)
    have hc_mem : (cBit, dBit) ∈
        [(false, false), (false, true), (true, false), (true, true)] := by
      cases cBit <;> cases dBit <;> simp
    have hbranch := hcheck (cBit, dBit) hc_mem
    dsimp only at hbranch
    have hlen_e : eHist.length = k := by simp [eHist]
    have hlen_d : dHist.length = k + 1 := by simp [dHist]
    have hconv :
        windowConvAux (bitsCode dHist) (dHist.length - 1) eHist =
          ∑ j ∈ Finset.Ico 1 (k + 1), g.coeff j * q.coeff (k + 1 - j) := by
      rw [hlen_d, Nat.add_sub_cancel, ← hlen_e]
      simpa [Nat.add_comm] using
        windowConvAux_eq_sum g q hq 0 eHist 1 (bitsCode dHist) le_rfl
          (fun i hi ↦ by
            rw [hlen_e] at hi
            simp [eHist, List.getElem?_map, List.getElem?_range hi, Nat.add_comm])
          (fun pos hp1 hp2 ↦ by
            rw [hlen_e] at hp2
            rw [testBit_bitsCode]
            simp [dHist, List.getElem?_map, List.getElem?_range (by omega : pos < k + 1)])
    have hk1_lt : k + 1 < d := by omega
    have hp_k1 :
        p.coeff (k + 1) =
          q.coeff (k + 1) + (∑ j ∈ Finset.Ico 1 (k + 1), g.coeff j * q.coeff (k + 1 - j)) +
            g.coeff (k + 1) := by
      have hc := congrArg (fun u : ℤ[X] ↦ u.coeff (k + 1)) hpq
      rw [coeff_mul_eq_sum_range_of_le g q hg_hi,
        min_eq_left (by omega : k + 2 ≤ d + 1)] at hc
      have hsplit1 :
          ∑ j ∈ Finset.range (k + 2), g.coeff j * q.coeff (k + 1 - j) =
            g.coeff 0 * q.coeff (k + 1) +
              ∑ j ∈ Finset.Ico 1 (k + 2), g.coeff j * q.coeff (k + 1 - j) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        simp
      have hsplit2 :
          ∑ j ∈ Finset.Ico 1 (k + 2), g.coeff j * q.coeff (k + 1 - j) =
            (∑ j ∈ Finset.Ico 1 (k + 1), g.coeff j * q.coeff (k + 1 - j)) +
              g.coeff (k + 1) * q.coeff 0 := by
        rw [Finset.sum_Ico_succ_top (by omega)]
        simp
      rw [hc, hsplit1, hsplit2, hg0, one_mul, hq.coeff_zero_eq_one, mul_one]
      ring
    have hc_val : (if cBit then (1 : ℤ) else 0) = p.coeff (k + 1) := by
      rcases hp.coeff_eq_zero_or_one (k + 1) with h0 | h0 <;> simp [cBit, h0]
    have hd_val : (if dBit then (1 : ℤ) else 0) = q.coeff (k + 1) := by
      rcases hq.coeff_eq_zero_or_one (k + 1) with h0 | h0 <;> simp [dBit, h0]
    have hei_eq :
        (if cBit then (1 : ℤ) else 0) - (if dBit then (1 : ℤ) else 0) -
            windowConvAux (bitsCode dHist) (dHist.length - 1) eHist =
          g.coeff (k + 1) := by
      rw [hc_val, hd_val, hconv, hp_k1]
      ring
    have hrem_split :
        rem =
          g.coeff (k + 1) +
            3 * ∑ j ∈ Finset.Ico (k + 2) d, g.coeff j * (3 : ℤ) ^ (j - (k + 2)) := by
      dsimp [rem]
      rw [Finset.sum_eq_sum_Ico_succ_bot hk1_lt, Nat.sub_self, pow_zero, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hexp : j - (k + 1) = (j - (k + 2)) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hmod : (rem - g.coeff (k + 1)) % 3 = 0 := by
      rw [hrem_split, add_sub_cancel_left]
      exact Int.mul_emod_right 3 _
    have hdiv :
        (rem - g.coeff (k + 1)) / 3 =
          ∑ j ∈ Finset.Ico (k + 2) d, g.coeff j * (3 : ℤ) ^ (j - (k + 2)) := by
      rw [hrem_split, add_sub_cancel_left]
      exact Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)
    rw [hei_eq] at hbranch
    simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv] at hbranch
    have he_next :
        eHist ++ [g.coeff (k + 1)] = (List.range (k + 1)).map fun i ↦ g.coeff (i + 1) := by
      simp [eHist, List.range_succ]
    have hd_next :
        dHist ++ [dBit] = (List.range (k + 2)).map fun i ↦ decide (q.coeff i = 1) := by
      simp [dHist, dBit, List.range_succ]
    rw [he_next, hd_next] at hbranch
    exact ih (k + 1) (by omega) hd hbranch

/-- Soundness of the sliding-window certificate checker
`Papers.arxiv_2308_07252.checkNoUniversalCert`:
if $d \ge 1$, $m \in \mathcal{I}_d$, and `checkNoUniversalCert m d certs = true`, then $m$ admits no
universal representation. -/
theorem not_hasUniversalRep_of_checkNoUniversalCert {m d : ℕ}
    (hd : 1 ≤ d) (hfeas : (m : ℝ) ∈ feasibleInterval (d : ℤ))
    (certs : List (List ℤ × List Bool × ℕ))
    (hcert : checkNoUniversalCert m d certs = true) : ¬ HasUniversalRep (m : ℤ) := by
  rintro ⟨p, q, hrep⟩
  obtain ⟨g, hp_eq, _, hg0, hgd, hg_hi, hg_eval⟩ :=
    exists_quotientPoly_of_isUniversalRep hrep hfeas
  rw [checkNoUniversalCert_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨_, hmod0⟩, htree⟩
  have hg_sum :
      g.eval 3 = 1 + (∑ j ∈ Finset.Ico 1 d, g.coeff j * (3 : ℤ) ^ j) + (3 : ℤ) ^ d := by
    rw [eval_eq_sum]
    have hsupp : g.support ⊆ Finset.range (d + 1) := fun j hj ↦ by
      rw [mem_support_iff] at hj
      rw [Finset.mem_range]
      by_contra hlt
      exact hj (hg_hi j (by omega))
    rw [sum_def, Finset.sum_subset hsupp (fun j _ hj ↦ by simp [notMem_support_iff.mp hj])]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1),
      Finset.sum_Ico_succ_top hd, hg0, hgd]
    simp [add_assoc]
  have hrem0_mul :
      3 * ∑ j ∈ Finset.Ico 1 d, g.coeff j * (3 : ℤ) ^ (j - 1) =
        (m : ℤ) - 1 - (3 : ℤ) ^ d := by
    rw [Finset.mul_sum]
    have hrew :
        ∑ j ∈ Finset.Ico 1 d, 3 * (g.coeff j * (3 : ℤ) ^ (j - 1)) =
          ∑ j ∈ Finset.Ico 1 d, g.coeff j * (3 : ℤ) ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hexp : j = (j - 1) + 1 := by omega
      conv_rhs => enter [2]; rw [hexp, pow_succ']
      ring
    rw [hrew]
    linarith [hg_eval, hg_sum]
  have hrem0_eq :
      ((m : ℤ) - 1 - (3 : ℤ) ^ d) / 3 =
        ∑ j ∈ Finset.Ico 1 d, g.coeff j * (3 : ℤ) ^ (j - 1) := by
    rw [← hrem0_mul]
    exact Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)
  have hd0_true :
      [(true : Bool)] = (List.range 1).map fun i ↦ decide (q.coeff i = 1) := by
    simp [hrep.toRep.2.1.coeff_zero_eq_one]
  rw [hrem0_eq, hd0_true] at htree
  obtain ⟨invMask, hvalid⟩ :=
    checkTreeAux_reach_leaf d certs p q g hrep.toRep.1 hrep.toRep.2.1 hp_eq hg0 hg_hi
      (d - 1) 0 (by omega) hd (by simpa using htree)
  rw [isValidInvMask_def, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true] at hvalid
  rcases hvalid with ⟨⟨hzero_false, hinit_true⟩, hclosed⟩
  let eHist : List ℤ := (List.range (d - 1)).map fun i ↦ g.coeff (i + 1)
  let w : ℕ → List Bool := fun k ↦ (List.range d).map fun j ↦ decide (q.coeff (k - d + j) = 1)
  have hw_len : ∀ k, (w k).length = d := fun k ↦ by simp [w]
  have hw_d : w d = (List.range d).map fun i ↦ decide (q.coeff i = 1) := by
    simp [w]
  have hw_inv : ∀ n : ℕ, invMask.testBit (bitsCode (w (d + n))) = true := by
    intro n
    induction n with
    | zero =>
      rw [Nat.add_zero, hw_d]
      exact hinit_true
    | succ n ih =>
      let k : ℕ := d + n
      have hdk : d ≤ k := Nat.le_add_right d n
      let s : Fin (2 ^ d) := ⟨bitsCode (w k), by
        have hlt := bitsCode_lt_two_pow (w k)
        rwa [hw_len k] at hlt⟩
      have hs_mem := hclosed s (List.mem_finRange s)
      rw [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hs_mem
      have hs_true : invMask.testBit s.val = true := ih
      rcases hs_mem with hfalse | hstep_all
      · rw [hs_true] at hfalse
        cases hfalse
      · let dNext : Bool := decide (q.coeff k = 1)
        have hstep := hstep_all dNext (by cases dNext <;> simp)
        dsimp only at hstep
        have he_len : eHist.length = d - 1 := by simp [eHist]
        have hconv :
            windowConvAux s.val (d - 1) eHist =
              ∑ j ∈ Finset.Ico 1 d, g.coeff j * q.coeff (k - j) := by
          have haux := windowConvAux_eq_sum g q hrep.toRep.2.1 (k - d) eHist 1 s.val le_rfl
            (fun i hi ↦ by
              rw [he_len] at hi
              simp [eHist, List.getElem?_map, List.getElem?_range hi, Nat.add_comm])
            (fun pos hp1 hp2 ↦ by
              rw [he_len] at hp2
              dsimp only [s]
              rw [testBit_bitsCode]
              simp [w, List.getElem?_map, List.getElem?_range (by omega : pos < d)])
          simpa [he_len, show k - d + (d - 1) + 1 = k by omega,
            show 1 + (d - 1) = d by omega] using haux
        have hs0 : (if s.val.testBit 0 then (1 : ℤ) else 0) = q.coeff (k - d) := by
          dsimp only [s]
          rw [testBit_bitsCode]
          have h0d : 0 < d := hd
          simp only [w, List.getElem?_map, List.getElem?_range h0d, Option.map_some,
            Option.getD_some, Nat.add_zero]
          rcases hrep.toRep.2.1.coeff_eq_zero_or_one (k - d) with h0 | h0 <;> simp [h0]
        have hdNext_eq : (if dNext then (1 : ℤ) else 0) = q.coeff k := by
          rcases hrep.toRep.2.1.coeff_eq_zero_or_one k with h0 | h0 <;> simp [dNext, h0]
        have hcNext_eq :
            (if dNext then (1 : ℤ) else 0) + windowConvAux s.val (d - 1) eHist +
                (if s.val.testBit 0 then (1 : ℤ) else 0) =
              p.coeff k := by
          rw [hdNext_eq, hconv, hs0]
          have hc := congrArg (fun u : ℤ[X] ↦ u.coeff k) hp_eq
          rw [coeff_mul_eq_sum_range_of_le g q hg_hi,
            min_eq_right (by omega : d + 1 ≤ k + 1)] at hc
          rw [hc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1),
            Finset.sum_Ico_succ_top hd, hg0, hgd]
          simp [add_comm, add_left_comm]
        have hc01 : p.coeff k = 0 ∨ p.coeff k = 1 := hrep.toRep.1.coeff_eq_zero_or_one k
        have hcond : ((p.coeff k == 0 || p.coeff k == 1) : Bool) = true := by
          rcases hc01 with h0 | h0 <;> simp [h0]
        rw [hcNext_eq, hcond] at hstep
        simp only [↓reduceIte] at hstep
        have hw_next :
            nextWindowCode d s.val dNext = bitsCode (w (k + 1)) := by
          let rest : List Bool :=
            (List.range (d - 1)).map fun j ↦ decide (q.coeff (k - d + 1 + j) = 1)
          have hrest_len : rest.length = d - 1 := by simp [rest]
          have hwk_eq : w k = decide (q.coeff (k - d) = 1) :: rest := by
            have hlen_l : (w k).length = d := hw_len k
            have hlen_r : (decide (q.coeff (k - d) = 1) :: rest).length = d := by
              simp [hrest_len]; omega
            apply List.ext_getElem (hlen_l.trans hlen_r.symm)
            intro i hi1 hi2
            rw [hlen_l] at hi1
            rw [hlen_r] at hi2
            cases i with
            | zero => simp [w]
            | succ j =>
              simp only [w, rest, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
              rw [show k - d + (j + 1) = k - d + 1 + j by omega]
          have hwk1_eq : w (k + 1) = rest ++ [dNext] := by
            have hlen_l : (w (k + 1)).length = d := hw_len (k + 1)
            have hlen_r : (rest ++ [dNext]).length = d := by simp [hrest_len]; omega
            apply List.ext_getElem (hlen_l.trans hlen_r.symm)
            intro i hi1 hi2
            rw [hlen_l] at hi1
            rw [hlen_r] at hi2
            simp only [w, List.getElem_map, List.getElem_range]
            by_cases hi_lt : i < d - 1
            · rw [List.getElem_append_left (by simp [rest, hi_lt])]
              simp only [rest, List.getElem_map, List.getElem_range]
              rw [show k + 1 - d + i = k - d + 1 + i by omega]
            · have hi_eq : i = d - 1 := by omega
              subst hi_eq
              rw [List.getElem_append_right (by simp [rest])]
              simp only [rest, List.length_map, List.length_range, Nat.sub_self,
                List.getElem_singleton, dNext]
              rw [show k + 1 - d + (d - 1) = k by omega]
          dsimp only [s]
          rw [hwk_eq, hwk1_eq]
          exact nextWindowCode_bitsCode hrest_len dNext
        rw [hw_next] at hstep
        simpa [k, Nat.add_assoc] using hstep
  have hzero_w : w (d + (q.natDegree + 1)) = List.replicate d false := by
    apply List.ext_getElem (by simp [w])
    intro j hj1 _
    simp only [w, List.length_map, List.length_range] at hj1
    simp only [w, List.getElem_map, List.getElem_range, List.getElem_replicate,
      decide_eq_false_iff_not]
    have hgt : q.natDegree < d + (q.natDegree + 1) - d + j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt]
    exact zero_ne_one
  have hzero_true := hw_inv (q.natDegree + 1)
  rw [hzero_w, bitsCode_replicate_false] at hzero_true
  rw [hzero_true] at hzero_false
  cases hzero_false

/-- Local representation witness helper: verifies indecomposability via
`Papers.arxiv_2308_07252.isIndecomposableTraceBool` and polynomial non-divisibility $q \nmid p$
via
$q(2) \nmid p(2)$. -/
theorem isLocalRep_of_validTrace_eval_two {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1)
    (tr : List (Bool × Bool)) (htrace : isIndecomposableTraceBool m tr = true)
    (hndvd : ¬ (bitsCode (tr.map Prod.snd) ∣ bitsCode (tr.map Prod.fst))) :
    IsLocalRep (m : ℤ) (bitsToPoly (tr.map Prod.fst)) (bitsToPoly (tr.map Prod.snd)) := by
  have hind := isIndecomposableRep_of_validTrace_bool hm hm3 tr htrace
  refine ⟨hind.toRep, fun hdvd ↦ hndvd ?_⟩
  have heval_dvd :
      (bitsToPoly (tr.map Prod.snd)).eval 2 ∣ (bitsToPoly (tr.map Prod.fst)).eval 2 := by
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨t.eval 2, by rw [ht, eval_mul]⟩
  rw [eval_two_bitsToPoly, eval_two_bitsToPoly] at heval_dvd
  exact Int.natCast_dvd_natCast.mp heval_dvd

/-- Batch checker for ruling out universal representations across a list of `(m, d, certs)` entries.
-/
def checkNoUniversalList (entries : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ))) : Bool :=
  entries.all fun entry ↦
    decide (1 ≤ entry.2.1 ∧ 2 * 3 ^ entry.2.1 < 3 * entry.1 ∧
      2 * entry.1 < 3 ^ (entry.2.1 + 1)) && checkNoUniversalCert entry.1 entry.2.1 entry.2.2

/-- Unfolding equation for `Papers.arxiv_2308_07252.checkNoUniversalList`. -/
theorem checkNoUniversalList_def
    (entries : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ))) :
    checkNoUniversalList entries =
      entries.all fun entry ↦
        decide (1 ≤ entry.2.1 ∧ 2 * 3 ^ entry.2.1 < 3 * entry.1 ∧
          2 * entry.1 < 3 ^ (entry.2.1 + 1)) &&
          checkNoUniversalCert entry.1 entry.2.1 entry.2.2 := rfl

/-- Batch soundness theorem: if `checkNoUniversalList entries = true`, then no entry in `entries`
admits a universal representation. -/
theorem not_hasUniversalRep_of_list_cert
    (entries : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ)))
    (hcheck : checkNoUniversalList entries = true) :
    ∀ entry ∈ entries, ¬ HasUniversalRep (entry.1 : ℤ) := by
  intro entry hentry
  rw [checkNoUniversalList_def, List.all_eq_true] at hcheck
  have hrow := hcheck entry hentry
  rw [Bool.and_eq_true, decide_eq_true_eq] at hrow
  rcases hrow with ⟨⟨hd, hlo, hhi⟩, hcert⟩
  exact not_hasUniversalRep_of_checkNoUniversalCert hd
    ((mem_feasibleInterval_nat_iff entry.1 entry.2.1).mpr ⟨hlo, hhi⟩) entry.2.2 hcert

/-- Single-entry checker verifying both no universal representation (via
`Papers.arxiv_2308_07252.checkNoUniversalCert`) and existence of an indecomposable local witness
(via
`Papers.arxiv_2308_07252.isIndecomposableTraceBool`). -/
def checkOnlyLocalEntry (m d : ℕ) (certs : List (List ℤ × List Bool × ℕ))
    (tr : List (Bool × Bool)) : Bool :=
  decide (1 ≤ d ∧ 1 ≤ m ∧ m % 3 = 1 ∧ 2 * 3 ^ d < 3 * m ∧ 2 * m < 3 ^ (d + 1)) &&
    checkNoUniversalCert m d certs &&
    isIndecomposableTraceBool m tr

/-- Unfolding equation for `Papers.arxiv_2308_07252.checkOnlyLocalEntry`. -/
theorem checkOnlyLocalEntry_def (m d : ℕ) (certs : List (List ℤ × List Bool × ℕ))
    (tr : List (Bool × Bool)) :
    checkOnlyLocalEntry m d certs tr =
      (decide (1 ≤ d ∧ 1 ≤ m ∧ m % 3 = 1 ∧ 2 * 3 ^ d < 3 * m ∧ 2 * m < 3 ^ (d + 1)) &&
        checkNoUniversalCert m d certs &&
        isIndecomposableTraceBool m tr) := rfl

/-- Soundness of `Papers.arxiv_2308_07252.checkOnlyLocalEntry`: produces
`Papers.arxiv_2308_07252.HasOnlyLocalReps`. -/
theorem hasOnlyLocalReps_of_checkOnlyLocalEntry {m d : ℕ}
    {certs : List (List ℤ × List Bool × ℕ)} {tr : List (Bool × Bool)}
    (h : checkOnlyLocalEntry m d certs tr = true) : HasOnlyLocalReps (m : ℤ) := by
  rw [checkOnlyLocalEntry_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hd, hm, hm3, hlo, hhi⟩, hcert⟩, htrace⟩
  have hnuniv := not_hasUniversalRep_of_checkNoUniversalCert hd
    ((mem_feasibleInterval_nat_iff m d).mpr ⟨hlo, hhi⟩) certs hcert
  have hrep := (isIndecomposableRep_of_validTrace_bool hm hm3 tr htrace).toRep
  exact hasOnlyLocalReps_of_rep_of_not_hasUniversalRep hrep hnuniv

/-- Batch checker verifying `Papers.arxiv_2308_07252.HasOnlyLocalReps` across a list of
`(m, d, certs, tr)` entries. -/
def checkOnlyLocalList
    (entries : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ) × List (Bool × Bool))) : Bool :=
  entries.all fun entry ↦ checkOnlyLocalEntry entry.1 entry.2.1 entry.2.2.1 entry.2.2.2

/-- Unfolding equation for `Papers.arxiv_2308_07252.checkOnlyLocalList`. -/
theorem checkOnlyLocalList_def
    (entries : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ) × List (Bool × Bool))) :
    checkOnlyLocalList entries =
      entries.all fun entry ↦ checkOnlyLocalEntry entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 :=
  rfl

/-- Batch soundness theorem for `Papers.arxiv_2308_07252.checkOnlyLocalList`: every entry in a
verified list
has only local representations. -/
theorem hasOnlyLocalReps_of_checkOnlyLocalList
    (entries : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ) × List (Bool × Bool)))
    (h : checkOnlyLocalList entries = true) :
    ∀ entry ∈ entries, HasOnlyLocalReps (entry.1 : ℤ) := by
  intro entry hentry
  rw [checkOnlyLocalList_def, List.all_eq_true] at h
  exact hasOnlyLocalReps_of_checkOnlyLocalEntry (h entry hentry)

end SlidingWindowCert

/-! ### Thirty-One Only-Local Integers -/

section OnlyLocalList

private def onlyLocalEntriesLine1120 :
    List (ℕ × ℕ × List (List ℤ × List Bool × ℕ) × List (Bool × Bool)) := [
  (34, 3,
    [([-1, 1], [true, true, false], 8),
     ([-1, 1], [true, true, true], 136)],
    [(true, true), (false, true), (false, false), (false, true), (true, false), (true, false),
     (true, false)]),
  (58, 4,
    [([1, 0, -1], [true, false, false, true], 512),
     ([1, 0, -1], [true, false, true, false], 548),
     ([1, 0, -1], [true, false, true, true], 8192)],
    [(true, true), (true, false), (true, true), (true, true), (false, true), (true, false),
     (false, false), (false, false), (true, false)]),
  (67, 4,
    [([1, 1, -1], [true, false, false, true], 512)],
    [(true, true), (true, false), (true, false), (false, true), (false, true), (false, false),
     (true, false), (false, false), (true, false)]),
  (97, 4,
    [],
    [(true, true), (false, true), (true, false), (false, true), (true, false), (false, false),
     (true, false), (true, false)]),
  (103, 4,
    [],
    [(true, true), (true, false), (false, true), (false, true), (false, true), (false, true),
     (false, false), (false, true), (true, false), (true, false), (true, false), (true, false)]),
  (106, 4,
    [([-1, 0, 1], [true, true, true, false], 128),
     ([-1, 0, 1], [true, true, true, true], 32896)],
    [(true, true), (false, true), (false, true), (false, false), (false, true), (false, true),
     (true, false), (true, false), (false, true), (true, false), (false, false), (true, false),
     (true, false)]),
  (115, 4,
    [([-1, 1, 1], [true, true, true, false], 128)],
    [(true, true), (false, true), (true, true), (true, false), (false, false), (true, true),
     (true, false), (true, false), (true, false), (true, false)]),
  (175, 5,
    [([1, 1, 0, -1], [true, false, false, false, true], 131072),
     ([1, 1, 0, -1], [true, false, false, true, false], 512),
     ([1, 1, 0, -1], [true, false, false, true, true], 33554432)],
    [(true, true), (true, false), (true, false), (true, true), (true, true), (true, true),
     (false, false), (true, false), (false, false), (false, false), (true, false)]),
  (178, 5,
    [],
    [(true, true), (false, true), (true, false), (false, true), (false, true), (true, false),
     (false, false), (false, false), (false, false), (true, false)]),
  (184, 5,
    [([1, -1, -2, 0], [true, false, true, true, false], 8192),
     ([1, -1, -2, 0], [true, false, true, true, true], 1610612736)],
    [(true, true), (true, false), (false, true), (false, true), (false, false), (true, false),
     (false, false), (false, false), (true, false)]),
  (193, 5,
    [([1, 0, 1, -1], [true, false, false, false, true], 131072),
     ([1, 0, -2, 0], [true, false, true, true, false], 138420224)],
    [(true, true), (true, false), (false, false), (true, false), (false, true), (false, true),
     (false, true), (false, false), (true, false), (true, false), (false, false), (true, false)]),
  (199, 5,
    [([0, 1, 1, -1], [true, false, false, false, true], 131348)],
    [(true, true), (true, true), (true, false), (false, true), (true, false), (true, false),
     (false, true), (false, false), (false, true), (false, true), (true, false), (false, false),
     (true, false), (false, false), (true, false)]),
  (202, 5,
    [([1, 1, 1, -1], [true, false, false, false, true], 131072)],
    [(true, true), (true, false), (true, false), (true, false), (false, true), (false, true),
     (false, false), (false, false), (true, false), (false, false), (true, false)]),
  (205, 5,
    [],
    [(true, true), (false, true), (true, false), (false, false), (true, false), (false, false),
     (true, false)]),
  (208, 5,
    [([0, -1, -1, 0], [true, false, true, true, true], 1610612736),
     ([0, -1, 2, -1], [true, true, true, false, false], 128),
     ([0, -1, 2, -1], [true, true, true, false, true], 8388608)],
    [(true, true), (true, true), (false, true), (true, false), (false, false), (false, true),
     (true, false), (false, false), (false, true), (true, true), (false, false), (true, false),
     (true, false), (false, false), (true, false)]),
  (214, 5,
    [([-1, 0, 2, -1], [true, true, true, false, false], 128)],
    [(true, true), (false, true), (false, true), (true, false), (true, false), (false, true),
     (true, true), (false, false), (false, true), (true, false), (false, false), (false, false),
     (false, false), (true, false)]),
  (229, 5,
    [([1, 1, -1, 0], [true, false, false, true, false], 512)],
    [(true, true), (true, false), (true, false), (false, true), (true, false), (false, true),
     (true, false), (true, false), (false, false), (false, false), (true, false)]),
  (232, 5,
    [([-1, 2, -1, 0], [true, true, false, false, true], 34079232)],
    [(true, true), (false, true), (true, false), (true, false), (false, true), (false, false),
     (false, false), (false, false), (false, false), (true, false)]),
  (238, 5,
    [([1, -1, 0, 0], [true, false, true, false, true], 2097152)],
    [(true, true), (true, false), (false, true), (true, false), (false, true), (false, true),
     (true, false), (false, false), (false, false), (true, false), (true, false)]),
  (259, 5,
    [],
    [(true, true), (false, true), (true, false), (false, true), (false, false), (false, false),
     (false, true), (false, false), (false, false), (true, false), (false, false),
     (true, false)]),
  (265, 5,
    [([1, -1, -2, 1], [true, false, true, true, false], 8192)],
    [(true, true), (true, false), (false, true), (false, true), (true, false), (true, false),
     (true, false), (true, false), (true, false)]),
  (277, 5,
    [],
    [(true, true), (false, true), (true, true), (true, false), (false, true), (false, true),
     (false, true), (false, false), (false, false), (false, false), (false, true),
     (true, false), (true, false), (true, false), (false, false), (true, false)]),
  (286, 5,
    [([-1, 2, -2, 1], [true, true, false, false, true], 524800)],
    [(true, true), (false, true), (true, false), (true, true), (true, false), (false, false),
     (false, false), (true, false), (true, false)]),
  (295, 5,
    [],
    [(true, true), (false, true), (false, true), (true, false), (false, true), (false, false),
     (false, true), (false, false), (true, false), (false, false), (true, false), (true, false)]),
  (298, 5,
    [([0, 0, -1, 1], [true, false, false, true, false], 262672),
     ([0, 0, -1, 1], [true, false, true, true, false], 138946632),
     ([0, 0, -1, 1], [true, true, false, true, false], 2048),
     ([0, 0, -1, 1], [true, true, false, true, true], 134217728),
     ([0, 0, -1, 1], [true, true, true, true, false], 32904),
     ([0, 0, -1, 1], [true, true, true, true, true], 2147516552)],
    [(true, true), (true, true), (false, false), (false, true), (false, false), (false, true),
     (true, false), (true, false), (false, false), (true, false), (true, false)]),
  (304, 5,
    [([-1, 1, -1, 1], [true, true, false, false, false], 8),
     ([-1, 1, -1, 1], [true, true, false, false, true], 524800),
     ([-1, 1, -1, 1], [true, true, false, true, true], 134217728),
     ([-1, 1, -1, 1], [true, true, true, true, false], 32768),
     ([-1, 1, -1, 1], [true, true, true, true, true], 2147516416)],
    [(true, true), (false, true), (true, true), (false, true), (false, false), (false, true),
     (true, false), (false, false), (true, false), (true, false), (true, false)]),
  (307, 5,
    [([0, 1, -1, 1], [true, false, false, true, false], 512),
     ([0, 1, -1, 1], [true, true, false, false, false], 8),
     ([0, 1, -1, 1], [true, true, false, false, true], 524288),
     ([0, 1, -1, 1], [true, true, false, true, false], 2048),
     ([0, 1, -1, 1], [true, true, false, true, true], 134217728)],
    [(true, true), (true, true), (true, false), (true, true), (false, false), (false, false),
     (true, false), (true, false), (true, false)]),
  (310, 5,
    [],
    [(true, true), (true, false), (true, false), (false, true), (false, true), (true, false),
     (true, false), (true, true), (false, false), (false, false), (false, false), (true, false),
     (true, false)]),
  (313, 5,
    [([-1, 2, -1, 1], [true, true, false, false, false], 8),
     ([-1, 2, -1, 1], [true, true, false, false, true], 524800)],
    [(true, true), (false, true), (true, false), (true, false), (true, true), (true, false),
     (false, false), (false, false), (true, false), (true, false)]),
  (331, 5,
    [([-1, 1, 0, 1], [true, true, false, false, false], 8),
     ([-1, 1, 0, 1], [true, true, true, true, false], 32768)],
    [(true, true), (false, true), (false, false), (true, false), (true, false), (false, true),
     (true, false), (true, false), (false, false), (true, false), (true, false)]),
  (340, 5,
    [],
    [(true, true), (false, true), (true, false), (false, true), (true, false), (true, false),
     (false, true), (true, false), (false, false), (true, false), (true, false), (true, false)])]

/-- All $31$ integers in the listed only-local family (`34` through `340`) belong to
$\mathcal{A}/\mathcal{A}$ and admit only local representations. -/
theorem onlyLocal_list_line_1120 :
    ∀ m ∈ ([34, 58, 67, 97, 103, 106, 115, 175, 178, 184, 193, 199, 202, 205, 208, 214,
      229, 232, 238, 259, 265, 277, 286, 295, 298, 304, 307, 310, 313, 331, 340] : List ℤ),
      HasOnlyLocalReps m := by
  intro m hm
  have hmap :
      ([34, 58, 67, 97, 103, 106, 115, 175, 178, 184, 193, 199, 202, 205, 208, 214,
        229, 232, 238, 259, 265, 277, 286, 295, 298, 304, 307, 310, 313, 331, 340] : List ℤ) =
        onlyLocalEntriesLine1120.map (fun e ↦ (e.1 : ℤ)) := rfl
  rw [hmap, List.mem_map] at hm
  obtain ⟨entry, hentry, rfl⟩ := hm
  exact hasOnlyLocalReps_of_checkOnlyLocalList onlyLocalEntriesLine1120 (by decide) entry hentry

end OnlyLocalList

/-! ### Case Study `m = 64`: Nontrivial Universal and Local Representations -/

section SixtyFour

/-- Nontrivial universal representation of $64$: $64 = (3^5 + 3^2 + 3 + 1)/(3 + 1) = 256 / 4$
with $X + 1 \ne 1$ and $X^5 + X^2 + X + 1 = (X^4 - X^3 + X^2 + 1)(X + 1)$. -/
theorem sixtyFour_nontrivial_universal :
    IsUniversalRep 64 (X ^ 5 + X ^ 2 + X + 1) (X + 1) ∧
      (X + 1 : ℤ[X]) ≠ 1 ∧
      (X ^ 5 + X ^ 2 + X + 1 : ℤ[X]) = (X ^ 4 - X ^ 3 + X ^ 2 + 1) * (X + 1) := by
  have hp : (X ^ 5 + X ^ 2 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {5, 2, 1, 0}) (by simp) (by simp [add_assoc])
  have hfac : (X ^ 5 + X ^ 2 + X + 1 : ℤ[X]) = (X ^ 4 - X ^ 3 + X ^ 2 + 1) * (X + 1) := by
    ring
  refine ⟨⟨⟨hp, isNewmanPoly_X_add_one, ?_⟩, ⟨X ^ 4 - X ^ 3 + X ^ 2 + 1, by
    rw [hfac, mul_comm]⟩⟩, ?_, hfac⟩
  · norm_num [eval_add, eval_pow, eval_X, eval_one]
  · intro heq
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 1) heq
    simp [coeff_X, coeff_one] at hc

private lemma sixtyFour_trap_closed_aux :
    (0 : ℕ) ∉ ({7, 2, 22} : Finset ℕ) ∧
      ∀ v ∈ ({7, 2, 22} : Finset ℕ), ∀ pb qb w, transducerStep 64 v w pb qb →
        w ∈ ({7, 2, 22} : Finset ℕ) := by
  refine ⟨by decide, fun v hv pb qb w hstep ↦ ?_⟩
  rw [transducerStep_iff_eq (by decide : 64 % 3 = 1)] at hstep
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl <;> cases pb <;> cases qb <;> simp at hstep <;> omega

private lemma sixtyFour_not_validTrace_from_trap {r : List (Bool × Bool)} {v : ℕ}
    (hv : v ∈ ({7, 2, 22} : Finset ℕ)) (hr : IsValidTransducerTrace 64 v 0 r) : False := by
  induction r generalizing v with
  | nil =>
    rw [isValidTransducerTrace_nil] at hr
    exact sixtyFour_trap_closed_aux.1 (hr ▸ hv)
  | cons step rest ih =>
    rcases step with ⟨pb, qb⟩
    obtain ⟨w, hstep, hrest⟩ := hr
    exact ih (sixtyFour_trap_closed_aux.2 v hv pb qb w hstep) hrest

private lemma sixtyFour_validTrace_prefix {tr : List (Bool × Bool)}
    (hhead : tr.head? = some (true, true)) (htrace : IsValidTransducerTrace 64 0 0 tr) :
    ∃ rest, tr = [(true, true), (true, true), (true, false)] ++ rest ∧
      IsValidTransducerTrace 64 9 0 rest ∧
      ∃ s, traceCarries 64 0 tr = 21 :: 28 :: 9 :: s := by
  cases tr with
  | nil => simp at hhead
  | cons s0 r0 =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨w0, hstep0, hr0⟩ := htrace
    rw [transducerStep_zero_left_iff] at hstep0
    rcases hstep0 with ⟨_, hf, _⟩ | ⟨rfl, _, _⟩
    · cases hf
    · cases r0 with
      | nil =>
        rw [isValidTransducerTrace_nil] at hr0
        norm_num at hr0
      | cons s1 r1 =>
        rcases s1 with ⟨pb1, qb1⟩
        obtain ⟨w1, hstep1, hr1⟩ := hr0
        rw [transducerStep_def] at hstep1
        norm_num at hstep1
        rcases hstep1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exfalso
          exact sixtyFour_not_validTrace_from_trap (by decide : 7 ∈ ({7, 2, 22} : Finset ℕ)) hr1
        · cases r1 with
          | nil =>
            rw [isValidTransducerTrace_nil] at hr1
            norm_num at hr1
          | cons s2 r2 =>
            rcases s2 with ⟨pb2, qb2⟩
            obtain ⟨w2, hstep2, hr2⟩ := hr1
            rw [transducerStep_def] at hstep2
            norm_num at hstep2
            rcases hstep2 with ⟨rfl, rfl, rfl⟩
            have hr2_ne : r2 ≠ [] := by
              intro h0
              subst h0
              rw [isValidTransducerTrace_nil] at hr2
              norm_num at hr2
            have hcar :
                traceCarries 64 0 ([(true, true), (true, true), (true, false)] ++ r2) =
                  21 :: 28 :: 9 :: traceCarries 64 9 r2 := by
              have hpre_valid :
                  IsValidTransducerTrace 64 0 9 [(true, true), (true, true), (true, false)] := by
                refine ⟨21, by decide, 28, by decide, 9, by decide, rfl⟩
              rw [traceCarries_append (by simp) hr2_ne hpre_valid]
              have hc :
                  traceCarries 64 0 [(true, true), (true, true), (true, false)] = [21, 28] := by
                decide
              rw [hc]
              simp
            exact ⟨r2, rfl, hr2, traceCarries 64 9 r2, hcar⟩

/-- In $D_{64}$, the carry set $\{7, 2, 22\}$ is forward-closed and excludes $0$. Consequently,
no representation of $64$ can step from $21$ down to $7$, so every ternary quotient representation
$(p, q)$ of $64$ satisfies $p_1 = q_1 = 1$, $p_2 = 1$, and $q_2 = 0$. -/
theorem sixtyFour_step_21_down_7_closed :
    ((0 : ℕ) ∉ ({7, 2, 22} : Finset ℕ) ∧
      ∀ v ∈ ({7, 2, 22} : Finset ℕ), ∀ pb qb w, transducerStep 64 v w pb qb →
        w ∈ ({7, 2, 22} : Finset ℕ)) ∧
    (∀ p q : ℤ[X], IsTernaryQuotientRep 64 p q →
      p.coeff 1 = 1 ∧ q.coeff 1 = 1 ∧ p.coeff 2 = 1 ∧ q.coeff 2 = 0) := by
  refine ⟨sixtyFour_trap_closed_aux, fun p q hrep ↦ ?_⟩
  obtain ⟨tr, hhead, htrace, -, rfl, rfl⟩ :=
    hrep.exists_minimal_validTrace (by decide : 1 ≤ 64) (by decide)
  obtain ⟨rest, htr_eq, -, -⟩ := sixtyFour_validTrace_prefix hhead htrace
  rw [htr_eq]
  simp [coeff_bitsToPoly]
  norm_num [coeff_one, coeff_X]

/-- Any ternary quotient representation $(p, q)$ of $64$ with $q_3 = 1$ (including both
indecomposable and decomposable representations) is local. -/
theorem sixtyFour_local_of_stepUp_at_nine {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep 64 p q) (hq3 : q.coeff 3 = 1) :
    IsLocalRep 64 p q := by
  refine ⟨hrep, fun hdvd ↦ ?_⟩
  have huniv : IsUniversalRep 64 p q := ⟨hrep, hdvd⟩
  have hfeas : ((64 : ℕ) : ℝ) ∈ feasibleInterval (4 : ℤ) :=
    (mem_feasibleInterval_nat_iff 64 4).mpr (by decide)
  obtain ⟨g, hp_eq, _, hg0, hg4, hg_hi, hg_eval⟩ :=
    exists_quotientPoly_of_isUniversalRep (d := 4) huniv hfeas
  have hg_form :
      g = X ^ 4 + (g.coeff 3 : ℤ[X]) * X ^ 3 + (g.coeff 2 : ℤ[X]) * X ^ 2 +
        (g.coeff 1 : ℤ[X]) * X + 1 := by
    have hrhs_deg :
        (X ^ 4 + (g.coeff 3 : ℤ[X]) * X ^ 3 + (g.coeff 2 : ℤ[X]) * X ^ 2 +
          (g.coeff 1 : ℤ[X]) * X + 1).natDegree ≤ 4 := by
      compute_degree!
    ext k
    rcases lt_or_ge k 5 with hk | hk
    · interval_cases k
      · simp [hg0]
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
      · simp only [hg4, coeff_add, coeff_intCast_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
    · rw [hg_hi k (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hsum_eval : 1 + 3 * g.coeff 1 + 9 * g.coeff 2 + 27 * g.coeff 3 + 81 = 64 := by
    have he := congrArg (eval 3) hg_form
    rw [hg_eval] at he
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_intCast, Int.cast_id, eval_one] at he
    linarith
  have ⟨hp1, hq1, hp2, hq2⟩ := sixtyFour_step_21_down_7_closed.2 p q hrep
  have hp1_eq : p.coeff 1 = q.coeff 1 + g.coeff 1 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 1) hp_eq
    rw [hg_form] at hc
    simp only [add_mul, mul_assoc, one_mul, coeff_add, coeff_X_pow_mul', coeff_intCast_mul,
      coeff_X_mul, hrep.2.1.coeff_zero_eq_one] at hc
    norm_num at hc
    omega
  have he1 : g.coeff 1 = 0 := by omega
  have hp2_eq : p.coeff 2 = q.coeff 2 + g.coeff 1 * q.coeff 1 + g.coeff 2 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 2) hp_eq
    rw [hg_form] at hc
    simp only [add_mul, mul_assoc, one_mul, coeff_add, coeff_X_pow_mul', coeff_intCast_mul,
      coeff_X_mul, hrep.2.1.coeff_zero_eq_one] at hc
    norm_num at hc
    omega
  rw [he1, zero_mul, add_zero] at hp2_eq
  have he2 : g.coeff 2 = 1 := by omega
  have he3 : g.coeff 3 = -1 := by omega
  have hg_exact : g = X ^ 4 - X ^ 3 + X ^ 2 + 1 := by
    rw [hg_form, he1, he2, he3]
    push_cast
    ring
  have hp_exact : p = (X ^ 4 - X ^ 3 + X ^ 2 + 1) * q := by rw [hp_eq, hg_exact]
  have hp5_eq : p.coeff 5 = q.coeff 5 + 2 := by
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 5) hp_exact
    simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_pow_mul'] at hc
    norm_num [hq1, hq2, hq3] at hc
    omega
  have hp5_01 : p.coeff 5 = 0 ∨ p.coeff 5 = 1 := hrep.1.coeff_eq_zero_or_one 5
  have hq5_01 : q.coeff 5 = 0 ∨ q.coeff 5 = 1 := hrep.2.1.coeff_eq_zero_or_one 5
  omega

/-- Trace formulation for $m = 64$: every valid closed trace at $0$ starting with `(true, true)`
starts with `[(true, true), (true, true), (true, false)]` reaching carry $9$ at step $3$ as its
first visit to $9$, and if step $3$ steps up (`(true, true)` from $9$ to $24$), then the
realized representation is local. -/
theorem sixtyFour_local_of_stepUp_at_nine_trace {tr : List (Bool × Bool)}
    (hhead : tr.head? = some (true, true)) (htrace : IsValidTransducerTrace 64 0 0 tr) :
    (∃ rest, tr = [(true, true), (true, true), (true, false)] ++ rest ∧
      IsValidTransducerTrace 64 9 0 rest ∧
      ∃ s, traceCarries 64 0 tr = 21 :: 28 :: 9 :: s) ∧
    (tr[3]? = some (true, true) →
      IsLocalRep 64 (bitsToPoly (tr.map Prod.fst)) (bitsToPoly (tr.map Prod.snd))) := by
  refine ⟨sixtyFour_validTrace_prefix hhead htrace, fun h3 ↦ ?_⟩
  have hrep : IsTernaryQuotientRep 64
      (bitsToPoly (tr.map Prod.fst)) (bitsToPoly (tr.map Prod.snd)) :=
    (isTernaryQuotientRep_iff_exists_validTrace (by decide : 1 ≤ 64) (by decide) _ _).mpr
      ⟨tr, hhead, htrace, rfl, rfl⟩
  have hq3 : (bitsToPoly (tr.map Prod.snd)).coeff 3 = 1 := by
    rw [coeff_bitsToPoly, List.getElem?_map, h3]
    simp
  exact sixtyFour_local_of_stepUp_at_nine hrep hq3

/-- Explicit local representation of $64$ stepping up at carry $9$:
$(X^9 + X^7 + X^6 + X^4 + X^3 + X^2 + X + 1) / (X^5 + X^4 + X^3 + X + 1)$ evaluates to
$22720 / 355 = 64$ and is both indecomposable and local. -/
theorem example_64_local_stepUp_nine :
    IsIndecomposableRep 64 (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
      (X ^ 5 + X ^ 4 + X ^ 3 + X + 1) ∧
    IsLocalRep 64 (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
      (X ^ 5 + X ^ 4 + X ^ 3 + X + 1) ∧
    (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).eval 3 = 22720 ∧
    (X ^ 5 + X ^ 4 + X ^ 3 + X + 1 : ℤ[X]).eval 3 = 355 := by
  let tr64 : List (Bool × Bool) :=
    [(true, true), (true, true), (true, false), (true, true), (true, true),
     (false, true), (true, false), (true, false), (false, false), (true, false)]
  have hraw := isIndecomposableRep_of_validTrace_bool (by decide : 1 ≤ 64) (by decide) tr64
    (by decide)
  have hp :
      bitsToPoly (tr64.map Prod.fst) = X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    simp [tr64, bitsToPoly_cons, bitsToPoly_nil]
    ring
  have hq : bitsToPoly (tr64.map Prod.snd) = X ^ 5 + X ^ 4 + X ^ 3 + X + 1 := by
    simp [tr64, bitsToPoly_cons, bitsToPoly_nil]
    ring
  have hind :
      IsIndecomposableRep 64 (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
        (X ^ 5 + X ^ 4 + X ^ 3 + X + 1) := by
    simpa [hp, hq] using hraw
  have hloc :
      IsLocalRep 64 (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
        (X ^ 5 + X ^ 4 + X ^ 3 + X + 1) := by
    refine sixtyFour_local_of_stepUp_at_nine hind.toRep ?_
    simp [coeff_X, coeff_one]
  refine ⟨hind, hloc, ?_, ?_⟩ <;> norm_num [eval_add, eval_pow, eval_X, eval_one]

end SixtyFour

end Papers.arxiv_2308_07252
