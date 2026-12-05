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

public import Papers.arxiv_2308_07252.Basic

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman
import PaperLib.NumberTheory.Polynomial.NewmanPolynomial.DigitUniqueness

/-!
# Exponent-Gap Tools and Infinite Universal Families

Formalization of Sections 2.1 and 2.2 of Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and
Simone Sisneros-Thiry, *Representations of integers as quotients of sums of distinct powers of
three* (`arXiv:2308.07252v1`, https://arxiv.org/abs/2308.07252v1).

Section 2.1 develops exponent-gap tools for multiplying Newman polynomials, shift-sum criteria
for universal and general ternary quotient representations, construction of infinitely many
decomposable representations of an integer $m \in \mathcal{A}/\mathcal{A}$, and generation of
representations for multiples $f(3) m$. Section 2.2 applies base-$3$ digit uniqueness to establish
four infinite families of integers having only universal representations, together with the
classification of small special-family integers and feasible-interval exclusions up to $121$.

## Main declarations

- **Exponent-gap and shift-sum tools**:
  - `Papers.arxiv_2308_07252.isNewmanPoly_mul_iff_disjoint_exponentGaps`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_mul_left_iff_disjoint_exponentGaps`:
    exponent-gap disjointness characterization for Newman products and left-multiplied
    representations.
  - `Papers.arxiv_2308_07252.isUniversalRep_sum_shift`,
    `Papers.arxiv_2308_07252.isUniversalRep_sum_shift_of_natDegree_lt`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_sum_shift`: shifted-sum criteria for universal
    and
    ternary quotient representations.
  - `Papers.arxiv_2308_07252.exists_rep_of_lt_exponentGaps`,
    `Papers.arxiv_2308_07252.isUniversalRep_mul_of_lt_exponentGaps`,
    `Papers.arxiv_2308_07252.isLocalRep_mul_of_lt_exponentGaps`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_X_pow_add_one_mul`,
    `Papers.arxiv_2308_07252.infinite_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.infinite_isUniversalRep_of_hasUniversalRep`,
    `Papers.arxiv_2308_07252.infinite_isLocalRep_of_hasLocalRep`: infinitely many representations
    of $m$
    from a given representation (preserving universality and locality).
  - `Papers.arxiv_2308_07252.isTernaryQuotientRep_mul_eval_of_disjoint_exponentGaps`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_mul_eval_of_natDegree_lt`,
    `Papers.arxiv_2308_07252.isUniversalRep_mul_eval_of_disjoint_exponentGaps`,
    `Papers.arxiv_2308_07252.isUniversalRep_mul_eval_of_natDegree_lt`: generating representations
    of
    $f(3) m$.
- **Four infinite universal families**:
  - `Papers.arxiv_2308_07252.eq_X_pow_add_one_mul_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.hasOnlyUniversalReps_three_pow_add_one`: $3^r + 1$ ($r \ge 1$).
  - `Papers.arxiv_2308_07252.X_pow_sub_one_mul_eq_of_isTernaryQuotientRep_geomSum`,
    `Papers.arxiv_2308_07252.eq_geomSum_mul_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.hasOnlyUniversalReps_geomSum`:
    $\sum_{j=0}^{r} 3^{j k}$ ($k \ge 1$).
  - `Papers.arxiv_2308_07252.X_pow_add_one_mul_eq_of_isTernaryQuotientRep_altGeomSum`,
    `Papers.arxiv_2308_07252.eq_altGeomSum_mul_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.hasOnlyUniversalReps_altGeomSum`:
    $\sum_{j=0}^{2r} (-1)^j 3^{j k}$ ($k \ge 1$).
  - `Papers.arxiv_2308_07252.eq_X_pow_sub_X_pow_add_one_mul_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.hasOnlyUniversalReps_three_pow_sub_add_one`:
    $3^r - 3^s + 1$ ($0 < s < r$ for existence/universality).
- **Small integers $m \le 121$**:
  - `Papers.arxiv_2308_07252.hasOnlyUniversalReps_specialFamilies_le_121`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_of_between_feasibleInterval`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_excluded_le_121`.

## Source correspondence

- `arXiv:2308.07252v1`:
  - Section 2.1:
    - Lemma `\label{L:51}` ↔ `Papers.arxiv_2308_07252.isNewmanPoly_mul_iff_disjoint_exponentGaps`.
    - Lemma `\label{ForTheorem2.5}` ↔ `Papers.arxiv_2308_07252.isUniversalRep_sum_shift`,
      `Papers.arxiv_2308_07252.isUniversalRep_sum_shift_of_natDegree_lt`,
      `Papers.arxiv_2308_07252.isTernaryQuotientRep_sum_shift`.
    - Decomposable infinite family construction ↔
      `Papers.arxiv_2308_07252.exists_rep_of_lt_exponentGaps`,
      `Papers.arxiv_2308_07252.isTernaryQuotientRep_X_pow_add_one_mul`,
      `Papers.arxiv_2308_07252.infinite_isTernaryQuotientRep`.
    - Multiplication by $f(3)$ construction ↔
      `Papers.arxiv_2308_07252.isTernaryQuotientRep_mul_eval_of_disjoint_exponentGaps`,
      `Papers.arxiv_2308_07252.isTernaryQuotientRep_mul_eval_of_natDegree_lt`.
  - Section 2.2:
    - Lemma `\label{L:uni1}` ↔ `Polynomial.eq_of_eval_three_eq_of_coeff_mem_consecutive` and
      `Polynomial.eq_of_eval_three_eq_of_coeff_mem_zero_one_neg_one_two` (imported).
    - Theorem `\label{T:onlyuniversal}` Part (1) ↔
      `Papers.arxiv_2308_07252.eq_X_pow_add_one_mul_of_isTernaryQuotientRep`,
      `Papers.arxiv_2308_07252.hasOnlyUniversalReps_three_pow_add_one`.
    - Theorem `\label{T:onlyuniversal}` Part (2) ↔
      `Papers.arxiv_2308_07252.X_pow_sub_one_mul_eq_of_isTernaryQuotientRep_geomSum`,
      `Papers.arxiv_2308_07252.eq_geomSum_mul_of_isTernaryQuotientRep`,
      `Papers.arxiv_2308_07252.hasOnlyUniversalReps_geomSum`.
    - Theorem `\label{T:onlyuniversal}` Part (3) ↔
      `Papers.arxiv_2308_07252.X_pow_add_one_mul_eq_of_isTernaryQuotientRep_altGeomSum`,
      `Papers.arxiv_2308_07252.eq_altGeomSum_mul_of_isTernaryQuotientRep`,
      `Papers.arxiv_2308_07252.hasOnlyUniversalReps_altGeomSum`.
    - Theorem `\label{T:onlyuniversal}` Part (4) ↔
      `Papers.arxiv_2308_07252.eq_X_pow_sub_X_pow_add_one_mul_of_isTernaryQuotientRep`,
      `Papers.arxiv_2308_07252.hasOnlyUniversalReps_three_pow_sub_add_one`.
    - Small integers $m \le 121$ ↔
      `Papers.arxiv_2308_07252.hasOnlyUniversalReps_specialFamilies_le_121`,
      `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_excluded_le_121`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Tools for Building New Representations -/

section NewReps

/-- Exponent-gap criterion for products of Newman polynomials: for $s, t \in \mathbb{Z}[X]$
satisfying `Polynomial.IsNewmanPoly`, $s t$ is a Newman polynomial if and only if
$\mathrm{exponentGaps}(s)$ and $\mathrm{exponentGaps}(t)$ are disjoint. -/
theorem isNewmanPoly_mul_iff_disjoint_exponentGaps {s t : ℤ[X]}
    (hs : s.IsNewmanPoly) (ht : t.IsNewmanPoly) :
    (s * t).IsNewmanPoly ↔ Disjoint s.exponentGaps t.exponentGaps :=
  hs.mul_isNewmanPoly_iff_disjoint_exponentGaps ht

/-- Given a ternary quotient representation $(p, q)$ of $m$ and a Newman polynomial $f$, the
scaled pair $(f p, f q)$ is a ternary quotient representation of $m$ if and only if the exponent
gaps of $f$ are disjoint from those of both $p$ and $q$. -/
theorem isTernaryQuotientRep_mul_left_iff_disjoint_exponentGaps {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hf : f.IsNewmanPoly) :
    IsTernaryQuotientRep m (f * p) (f * q) ↔
      Disjoint f.exponentGaps p.exponentGaps ∧ Disjoint f.exponentGaps q.exponentGaps := by
  rw [isTernaryQuotientRep_def,
    isNewmanPoly_mul_iff_disjoint_exponentGaps hf hrep.1,
    isNewmanPoly_mul_iff_disjoint_exponentGaps hf hrep.2.1]
  constructor
  · rintro ⟨hfp, hfq, -⟩
    exact ⟨hfp, hfq⟩
  · rintro ⟨hfp, hfq⟩
    refine ⟨hfp, hfq, ?_⟩
    rw [eval_mul, eval_mul, mul_left_comm, hrep.2.2]

/-- Shift-sum universal representation criterion: if $p_j = t \cdot q_j$ for all $j < w$, and the
shifted sums $p = \sum_{j < w} X^{n_j} p_j$ and $q = \sum_{j < w} X^{n_j} q_j$ are Newman
polynomials, then $(p, q)$ is a universal representation of $t(3)$ and $p = t \cdot q$. -/
theorem isUniversalRep_sum_shift {w : ℕ} {n : ℕ → ℕ} {p q : ℕ → ℤ[X]} {t : ℤ[X]}
    (hpq : ∀ j < w, p j = t * q j)
    (hp : (∑ j ∈ Finset.range w, X ^ n j * p j).IsNewmanPoly)
    (hq : (∑ j ∈ Finset.range w, X ^ n j * q j).IsNewmanPoly) :
    IsUniversalRep (t.eval 3)
      (∑ j ∈ Finset.range w, X ^ n j * p j)
      (∑ j ∈ Finset.range w, X ^ n j * q j) ∧
    ∑ j ∈ Finset.range w, X ^ n j * p j =
      t * ∑ j ∈ Finset.range w, X ^ n j * q j := by
  have hfac :
      ∑ j ∈ Finset.range w, X ^ n j * p j =
        t * ∑ j ∈ Finset.range w, X ^ n j * q j :=
    sum_X_pow_mul_eq_mul_of_forall_eq_mul fun j hj ↦ hpq j (Finset.mem_range.mp hj)
  refine ⟨⟨⟨hp, hq, ?_⟩, ⟨t, by rw [hfac, mul_comm]⟩⟩, hfac⟩
  rw [hfac, eval_mul, mul_comm]

/-- Degree-separated specialization of `Papers.arxiv_2308_07252.isUniversalRep_sum_shift`: if $w
\ge 1$,
$n_0 = 0$, $p_j, q_j$ are Newman polynomials satisfying $p_j = t \cdot q_j$ for all $j < w$, and
$\mathrm{natDegree}\bigl(\sum_{i < j} X^{n_i} p_i\bigr) < n_j$ for $0 < j < w$, then the shifted
sums form a universal representation of $t(3)$ with quotient $t$. -/
theorem isUniversalRep_sum_shift_of_natDegree_lt {w : ℕ} (hw : 1 ≤ w) {n : ℕ → ℕ} (hn0 : n 0 = 0)
    {p q : ℕ → ℤ[X]} {t : ℤ[X]}
    (hpj : ∀ j < w, (p j).IsNewmanPoly) (hqj : ∀ j < w, (q j).IsNewmanPoly)
    (hpq : ∀ j < w, p j = t * q j)
    (hgap : ∀ j, 0 < j → j < w → (∑ i ∈ Finset.range j, X ^ n i * p i).natDegree < n j) :
    IsUniversalRep (t.eval 3)
      (∑ j ∈ Finset.range w, X ^ n j * p j)
      (∑ j ∈ Finset.range w, X ^ n j * q j) ∧
    ∑ j ∈ Finset.range w, X ^ n j * p j =
      t * ∑ j ∈ Finset.range w, X ^ n j * q j := by
  have ht0 : t ≠ 0 := by
    intro h0
    have hp0 : p 0 = 0 := by rw [hpq 0 hw, h0, zero_mul]
    exact (hpj 0 hw).ne_zero hp0
  have hp_new : (∑ j ∈ Finset.range w, X ^ n j * p j).IsNewmanPoly :=
    IsNewmanPoly.sum_shift_of_natDegree_lt hw hn0 hpj hgap
  suffices hq_new_all :
      ∀ m, 1 ≤ m → m ≤ w → (∑ j ∈ Finset.range m, X ^ n j * q j).IsNewmanPoly by
    exact isUniversalRep_sum_shift hpq hp_new (hq_new_all w hw le_rfl)
  intro m hm hmw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simpa [hn0] using hqj 0 hmw
  | succ k ih =>
    have hSq_new : (∑ j ∈ Finset.range (k + 1), X ^ n j * q j).IsNewmanPoly :=
      ih (by omega) (by omega)
    have hfac_k :
        ∑ i ∈ Finset.range (k + 1), X ^ n i * p i =
          t * ∑ i ∈ Finset.range (k + 1), X ^ n i * q i :=
      sum_X_pow_mul_eq_mul_of_forall_eq_mul fun i hi ↦
        hpq i (lt_trans (Finset.mem_range.mp hi) hmw)
    have hdeg_le :
        (∑ i ∈ Finset.range (k + 1), X ^ n i * q i).natDegree ≤
          (∑ i ∈ Finset.range (k + 1), X ^ n i * p i).natDegree := by
      rw [hfac_k, natDegree_mul ht0 hSq_new.ne_zero]
      exact Nat.le_add_left _ _
    have hlt_q : (∑ i ∈ Finset.range (k + 1), X ^ n i * q i).natDegree < n (k + 1) :=
      lt_of_le_of_lt hdeg_le (hgap (k + 1) (by omega) hmw)
    rw [Finset.sum_range_succ]
    exact hSq_new.shift_add (hqj (k + 1) hmw) hlt_q

/-- Shift-sum ternary quotient representation criterion: if $(p_j, q_j)$ is a ternary quotient
representation of $m$ for all $j < w$, and the shifted sums $p = \sum_{j < w} X^{n_j} p_j$ and
$q = \sum_{j < w} X^{n_j} q_j$ are Newman polynomials, then $(p, q)$ is a ternary quotient
representation of $m$. -/
theorem isTernaryQuotientRep_sum_shift {m : ℤ} {w : ℕ} {n : ℕ → ℕ} {p q : ℕ → ℤ[X]}
    (hrep : ∀ j < w, IsTernaryQuotientRep m (p j) (q j))
    (hp : (∑ j ∈ Finset.range w, X ^ n j * p j).IsNewmanPoly)
    (hq : (∑ j ∈ Finset.range w, X ^ n j * q j).IsNewmanPoly) :
    IsTernaryQuotientRep m
      (∑ j ∈ Finset.range w, X ^ n j * p j)
      (∑ j ∈ Finset.range w, X ^ n j * q j) := by
  refine ⟨hp, hq, ?_⟩
  rw [eval_finsetSum, Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjw : j < w := Finset.mem_range.mp hj
  rw [eval_mul, eval_mul, mul_left_comm, (hrep j hjw).2.2]

/-- Generating new representations of the same integer $m$ via exponent-gap separation: if
$(p, q)$ is a ternary quotient representation of $m$ and $f$ is a Newman polynomial all of whose
exponent gaps strictly exceed $\max(\mathrm{natDegree}(p), \mathrm{natDegree}(q))$, then
$(f p, f q)$ is a ternary quotient representation of $m$. -/
theorem exists_rep_of_lt_exponentGaps {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hf : f.IsNewmanPoly)
    (hgap : ∀ d ∈ f.exponentGaps, max p.natDegree q.natDegree < d) :
    IsTernaryQuotientRep m (f * p) (f * q) := by
  refine ⟨hf.mul_isNewmanPoly_of_natDegree_lt hrep.1 ?_,
    hf.mul_isNewmanPoly_of_natDegree_lt hrep.2.1 ?_, ?_⟩
  · intro d hd
    exact lt_of_le_of_lt (le_max_left _ _) (hgap d hd)
  · intro d hd
    exact lt_of_le_of_lt (le_max_right _ _) (hgap d hd)
  · rw [eval_mul, eval_mul, mul_left_comm, hrep.2.2]

/-- Generating new universal representations of $m$ via exponent-gap separation. -/
theorem isUniversalRep_mul_of_lt_exponentGaps {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsUniversalRep m p q) (hf : f.IsNewmanPoly)
    (hgap : ∀ d ∈ f.exponentGaps, max p.natDegree q.natDegree < d) :
    IsUniversalRep m (f * p) (f * q) :=
  ⟨exists_rep_of_lt_exponentGaps hrep.toRep hf hgap,
    (mul_dvd_mul_iff_left hf.ne_zero).mpr hrep.dvd⟩

/-- Generating new local representations of $m$ via exponent-gap separation. -/
theorem isLocalRep_mul_of_lt_exponentGaps {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsLocalRep m p q) (hf : f.IsNewmanPoly)
    (hgap : ∀ d ∈ f.exponentGaps, max p.natDegree q.natDegree < d) :
    IsLocalRep m (f * p) (f * q) := by
  refine ⟨exists_rep_of_lt_exponentGaps hrep.toRep hf hgap, ?_⟩
  rw [mul_dvd_mul_iff_left hf.ne_zero]
  exact hrep.2

/-- Multiplying a representation $(p, q)$ of $m$ by $X^N + 1$ for any
$N > \max(\mathrm{natDegree}(p), \mathrm{natDegree}(q))$ yields a new representation of $m$. -/
theorem isTernaryQuotientRep_X_pow_add_one_mul {m : ℤ} {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) {N : ℕ}
    (hN : max p.natDegree q.natDegree < N) :
    IsTernaryQuotientRep m ((X ^ N + 1) * p) ((X ^ N + 1) * q) := by
  have hN1 : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  refine exists_rep_of_lt_exponentGaps hrep (isNewmanPoly_X_pow_add_one hN1) fun d hd ↦ ?_
  rw [exponentGaps_X_pow_add_one hN1, Finset.mem_singleton] at hd
  rwa [hd]

private lemma injective_X_pow_add_one_mul_pair {p : ℤ[X]} (hp : p ≠ 0) (q : ℤ[X]) (M : ℕ) :
    Function.Injective fun k : ℕ ↦ ((X ^ (M + 1 + k) + 1) * p, (X ^ (M + 1 + k) + 1) * q) := by
  intro a b hab
  have hfst : (X ^ (M + 1 + a) + 1) * p = (X ^ (M + 1 + b) + 1) * p := congrArg Prod.fst hab
  have hdeg := congrArg natDegree hfst
  have ha_m := (isNewmanPoly_X_pow_add_one (by omega : 1 ≤ M + 1 + a)).monic
  have hb_m := (isNewmanPoly_X_pow_add_one (by omega : 1 ≤ M + 1 + b)).monic
  rw [ha_m.natDegree_mul' hp, hb_m.natDegree_mul' hp, ← map_one (C : ℤ →+* ℤ[X]),
    natDegree_X_pow_add_C, natDegree_X_pow_add_C] at hdeg
  omega

/-- Every integer $m \in \mathcal{A}/\mathcal{A}$ admits infinitely many ternary quotient
representations. -/
theorem infinite_isTernaryQuotientRep {m : ℤ} (hm : m ∈ ternaryQuotientSet) :
    Set.Infinite {pq : ℤ[X] × ℤ[X] | IsTernaryQuotientRep m pq.1 pq.2} := by
  obtain ⟨p, q, hrep⟩ := (mem_ternaryQuotientSet_iff_exists_rep m).mp hm
  let M : ℕ := max p.natDegree q.natDegree
  exact Set.infinite_of_injective_forall_mem (injective_X_pow_add_one_mul_pair hrep.1.ne_zero q M)
    fun k ↦ isTernaryQuotientRep_X_pow_add_one_mul hrep (by dsimp [M]; omega)

/-- Every integer having a universal representation admits infinitely many universal
representations. -/
theorem infinite_isUniversalRep_of_hasUniversalRep {m : ℤ} (hm : HasUniversalRep m) :
    Set.Infinite {pq : ℤ[X] × ℤ[X] | IsUniversalRep m pq.1 pq.2} := by
  obtain ⟨p, q, hrep⟩ := (hasUniversalRep_iff m).mp hm
  let M : ℕ := max p.natDegree q.natDegree
  refine Set.infinite_of_injective_forall_mem
    (injective_X_pow_add_one_mul_pair hrep.toRep.1.ne_zero q M) fun k ↦ ?_
  have hN1 : 1 ≤ M + 1 + k := by omega
  refine isUniversalRep_mul_of_lt_exponentGaps hrep (isNewmanPoly_X_pow_add_one hN1) fun d hd ↦ ?_
  rw [exponentGaps_X_pow_add_one hN1, Finset.mem_singleton] at hd
  dsimp [M] at hd ⊢
  omega

/-- Every integer having a local representation admits infinitely many local representations. -/
theorem infinite_isLocalRep_of_hasLocalRep {m : ℤ} (hm : HasLocalRep m) :
    Set.Infinite {pq : ℤ[X] × ℤ[X] | IsLocalRep m pq.1 pq.2} := by
  obtain ⟨p, q, hrep⟩ := (hasLocalRep_iff m).mp hm
  let M : ℕ := max p.natDegree q.natDegree
  refine Set.infinite_of_injective_forall_mem
    (injective_X_pow_add_one_mul_pair hrep.toRep.1.ne_zero q M) fun k ↦ ?_
  have hN1 : 1 ≤ M + 1 + k := by omega
  refine isLocalRep_mul_of_lt_exponentGaps hrep (isNewmanPoly_X_pow_add_one hN1) fun d hd ↦ ?_
  rw [exponentGaps_X_pow_add_one hN1, Finset.mem_singleton] at hd
  dsimp [M] at hd ⊢
  omega

/-- Generating a representation of $f(3) \cdot m$ from a representation $(p, q)$ of $m$ and a
Newman polynomial $f$ whose exponent gaps are disjoint from those of $p$. -/
theorem isTernaryQuotientRep_mul_eval_of_disjoint_exponentGaps {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hf : f.IsNewmanPoly)
    (hdisj : Disjoint f.exponentGaps p.exponentGaps) :
    IsTernaryQuotientRep (f.eval 3 * m) (f * p) q := by
  refine ⟨(isNewmanPoly_mul_iff_disjoint_exponentGaps hf hrep.1).mpr hdisj, hrep.2.1, ?_⟩
  rw [mul_assoc, hrep.2.2, eval_mul]

/-- Generating a representation of $f(3) \cdot m$ when every exponent gap of $f$ strictly
exceeds $\mathrm{natDegree}(p)$. -/
theorem isTernaryQuotientRep_mul_eval_of_natDegree_lt {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hf : f.IsNewmanPoly)
    (hgap : ∀ d ∈ f.exponentGaps, p.natDegree < d) :
    IsTernaryQuotientRep (f.eval 3 * m) (f * p) q := by
  refine ⟨hf.mul_isNewmanPoly_of_natDegree_lt hrep.1 hgap, hrep.2.1, ?_⟩
  rw [mul_assoc, hrep.2.2, eval_mul]

/-- Generating a universal representation of $f(3) \cdot m$ from a universal representation
$(p, q)$ of $m$ and a Newman polynomial $f$ with $\mathrm{exponentGaps}(f)$ disjoint from
$\mathrm{exponentGaps}(p)$. -/
theorem isUniversalRep_mul_eval_of_disjoint_exponentGaps {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsUniversalRep m p q) (hf : f.IsNewmanPoly)
    (hdisj : Disjoint f.exponentGaps p.exponentGaps) :
    IsUniversalRep (f.eval 3 * m) (f * p) q :=
  ⟨isTernaryQuotientRep_mul_eval_of_disjoint_exponentGaps hrep.toRep hf hdisj,
    dvd_mul_of_dvd_right hrep.dvd f⟩

/-- Generating a universal representation of $f(3) \cdot m$ when every exponent gap of $f$
strictly exceeds $\mathrm{natDegree}(p)$. -/
theorem isUniversalRep_mul_eval_of_natDegree_lt {m : ℤ} {f p q : ℤ[X]}
    (hrep : IsUniversalRep m p q) (hf : f.IsNewmanPoly)
    (hgap : ∀ d ∈ f.exponentGaps, p.natDegree < d) :
    IsUniversalRep (f.eval 3 * m) (f * p) q :=
  ⟨isTernaryQuotientRep_mul_eval_of_natDegree_lt hrep.toRep hf hgap,
    dvd_mul_of_dvd_right hrep.dvd f⟩

end NewReps

/-! ### Special Families with Only Universal Representations -/

section SpecialFamilies

private lemma isNewmanPoly_sum_X_pow {S : Finset ℕ} (h0 : 0 ∈ S) :
    (∑ k ∈ S, (X : ℤ[X]) ^ k).IsNewmanPoly := by
  classical
  rw [isNewmanPoly_iff]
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
      have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
      rw [ite_eq_right hne]
  · rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [ite_eq_right hk0.symm]
    · intro hnot
      exact absurd h0 hnot

private lemma coeff_X_pow_mul_mem_zero_one (N : ℕ) {u : ℤ[X]} (hu : u.IsNewmanPoly) (i : ℕ) :
    (X ^ N * u).coeff i = 0 ∨ (X ^ N * u).coeff i = 1 := by
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hu.coeff_eq_zero_or_one (i - N)
  · exact Or.inl rfl

private lemma coeff_X_pow_add_one_mul_mem (N : ℕ) {u : ℤ[X]} (hu : u.IsNewmanPoly) (i : ℕ) :
    ((X ^ N + 1) * u).coeff i ∈ ({0, 1, 2} : Set ℤ) := by
  rw [add_mul, one_mul, coeff_add]
  rcases coeff_X_pow_mul_mem_zero_one N hu i with h1 | h1 <;>
    rcases hu.coeff_eq_zero_or_one i with h2 | h2 <;>
    simp [h1, h2]

private lemma coeff_X_pow_sub_one_mul_mem (N : ℕ) {u : ℤ[X]} (hu : u.IsNewmanPoly) (i : ℕ) :
    ((X ^ N - 1) * u).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [sub_mul, one_mul, coeff_sub]
  rcases coeff_X_pow_mul_mem_zero_one N hu i with h1 | h1 <;>
    rcases hu.coeff_eq_zero_or_one i with h2 | h2 <;>
    simp [h1, h2]

private lemma X_pow_sub_one_mul_geomSum (r k : ℕ) :
    (X ^ k - 1 : ℤ[X]) * ∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k) =
      X ^ ((r + 1) * k) - 1 := by
  have hsum :
      ∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k) =
        ∑ j ∈ Finset.range (r + 1), ((X : ℤ[X]) ^ k) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.mul_comm, pow_mul]
  rw [hsum, mul_geom_sum, ← pow_mul, Nat.mul_comm]

private lemma X_pow_add_one_mul_altGeomSum (r k : ℕ) :
    (X ^ k + 1 : ℤ[X]) *
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (X : ℤ[X]) ^ (j * k) =
      X ^ ((2 * r + 1) * k) + 1 := by
  have hsum :
      ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (X : ℤ[X]) ^ (j * k) =
        ∑ j ∈ Finset.range (2 * r + 1), (-(X : ℤ[X]) ^ k) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow, ← pow_mul, Nat.mul_comm k j]
    push_cast
    rfl
  have hneg : X ^ k + 1 = -(-(X : ℤ[X]) ^ k - 1) := by ring
  have hodd : (-(X : ℤ[X]) ^ k) ^ (2 * r + 1) = -X ^ ((2 * r + 1) * k) := by
    rw [neg_pow, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      ← pow_mul, Nat.mul_comm k (2 * r + 1)]
    ring
  rw [hsum, hneg, neg_mul, mul_geom_sum, hodd]
  ring

/-- **Special family 1 (uniqueness)**: every ternary quotient representation $(p, q)$ of
$3^r + 1$ ($r \in \mathbb{N}$) satisfies $p = (X^r + 1) q$. -/
theorem eq_X_pow_add_one_mul_of_isTernaryQuotientRep (r : ℕ) {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep ((3 : ℤ) ^ r + 1) p q) :
    p = (X ^ r + 1) * q := by
  refine hrep.1.eq_of_eval_three_eq_of_coeff_mem (fun i ↦ ?_) ?_
  · have hmem := coeff_X_pow_add_one_mul_mem r hrep.2.1 i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h <;> simp [h]
  · rw [eval_mul, eval_add, eval_pow, eval_X, eval_one, hrep.2.2]

/-- **Special family 1 (existence and universality)**: for every $r \ge 1$, the integer
$3^r + 1$ has only universal representations. -/
theorem hasOnlyUniversalReps_three_pow_add_one {r : ℕ} (hr : 1 ≤ r) :
    HasOnlyUniversalReps ((3 : ℤ) ^ r + 1) := by
  rw [hasOnlyUniversalReps_iff]
  refine ⟨⟨X ^ r + 1, 1, isNewmanPoly_X_pow_add_one hr, isNewmanPoly_one, by simp⟩,
    fun p q hrep ↦ ?_⟩
  exact ⟨X ^ r + 1, by rw [eq_X_pow_add_one_mul_of_isTernaryQuotientRep r hrep, mul_comm]⟩

/-- Polynomial relation for **special family 2**: every ternary quotient representation $(p, q)$
of $\sum_{j=0}^{r} 3^{j k}$ satisfies $(X^k - 1) p = (X^{(r + 1) k} - 1) q$. -/
theorem X_pow_sub_one_mul_eq_of_isTernaryQuotientRep_geomSum (r k : ℕ) {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep (∑ j ∈ Finset.range (r + 1), (3 : ℤ) ^ (j * k)) p q) :
    (X ^ k - 1) * p = (X ^ ((r + 1) * k) - 1) * q := by
  refine eq_of_eval_three_eq_of_coeff_mem_consecutive (n := -1)
    (fun i _ ↦ coeff_X_pow_sub_one_mul_mem k hrep.1 i)
    (fun i _ ↦ coeff_X_pow_sub_one_mul_mem ((r + 1) * k) hrep.2.1 i) ?_
  have heval_geom :
      ((3 : ℤ) ^ k - 1) * ∑ j ∈ Finset.range (r + 1), (3 : ℤ) ^ (j * k) =
        (3 : ℤ) ^ ((r + 1) * k) - 1 := by
    have h := congrArg (eval 3) (X_pow_sub_one_mul_geomSum r k)
    simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_finsetSum] using h
  rw [eval_mul, eval_mul, eval_sub, eval_sub, eval_pow, eval_pow, eval_X, eval_one,
    ← hrep.2.2, ← mul_assoc, heval_geom]

/-- **Special family 2 (uniqueness)**: for $r \in \mathbb{N}$ and $k \ge 1$, every ternary
quotient representation $(p, q)$ of $\sum_{j=0}^{r} 3^{j k}$ satisfies
$p = \bigl(\sum_{j=0}^{r} X^{j k}\bigr) q$. -/
theorem eq_geomSum_mul_of_isTernaryQuotientRep (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep (∑ j ∈ Finset.range (r + 1), (3 : ℤ) ^ (j * k)) p q) :
    p = (∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k)) * q := by
  have hmul := X_pow_sub_one_mul_eq_of_isTernaryQuotientRep_geomSum r k hrep
  rw [← X_pow_sub_one_mul_geomSum r k, mul_assoc] at hmul
  have hne : (X ^ k - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff k) h0
    have hk0 : k ≠ 0 := by omega
    rw [coeff_sub, coeff_X_pow_self, coeff_one, ite_eq_right hk0, coeff_zero, sub_zero] at hc
    exact one_ne_zero hc
  exact mul_left_cancel₀ hne hmul

/-- **Special family 2 (existence and universality)**: for every $r \in \mathbb{N}$ and $k \ge 1$,
the integer $\sum_{j=0}^{r} 3^{j k}$ has only universal representations. -/
theorem hasOnlyUniversalReps_geomSum (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasOnlyUniversalReps (∑ j ∈ Finset.range (r + 1), (3 : ℤ) ^ (j * k)) := by
  rw [hasOnlyUniversalReps_iff]
  refine ⟨⟨∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k), 1,
    isNewmanPoly_geomSum r hk, isNewmanPoly_one, ?_⟩, fun p q hrep ↦ ?_⟩
  · simp [eval_finsetSum]
  · exact ⟨∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k),
      by rw [eq_geomSum_mul_of_isTernaryQuotientRep r hk hrep, mul_comm]⟩

/-- Polynomial relation for **special family 3**: every ternary quotient representation $(p, q)$
of $\sum_{j=0}^{2r} (-1)^j 3^{j k}$ satisfies
$(X^k + 1) p = (X^{(2r + 1) k} + 1) q$. -/
theorem X_pow_add_one_mul_eq_of_isTernaryQuotientRep_altGeomSum (r k : ℕ) {p q : ℤ[X]}
    (hrep :
      IsTernaryQuotientRep
        (∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (3 : ℤ) ^ (j * k)) p q) :
    (X ^ k + 1) * p = (X ^ ((2 * r + 1) * k) + 1) * q := by
  refine eq_of_eval_three_eq_of_coeff_mem_consecutive (n := 0)
    (fun i _ ↦ coeff_X_pow_add_one_mul_mem k hrep.1 i)
    (fun i _ ↦ coeff_X_pow_add_one_mul_mem ((2 * r + 1) * k) hrep.2.1 i) ?_
  have heval_alt :
      ((3 : ℤ) ^ k + 1) *
          ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (3 : ℤ) ^ (j * k) =
        (3 : ℤ) ^ ((2 * r + 1) * k) + 1 := by
    have h := congrArg (eval 3) (X_pow_add_one_mul_altGeomSum r k)
    simpa [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_finsetSum] using h
  rw [eval_mul, eval_mul, eval_add, eval_add, eval_pow, eval_pow, eval_X, eval_one,
    ← hrep.2.2, ← mul_assoc, heval_alt]

/-- **Special family 3 (uniqueness)**: for $r \in \mathbb{N}$ and $k \ge 1$, every ternary
quotient representation $(p, q)$ of $\sum_{j=0}^{2r} (-1)^j 3^{j k}$ satisfies
$p = \bigl(\sum_{j=0}^{2r} (-1)^j X^{j k}\bigr) q$. -/
theorem eq_altGeomSum_mul_of_isTernaryQuotientRep (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {p q : ℤ[X]}
    (hrep :
      IsTernaryQuotientRep
        (∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (3 : ℤ) ^ (j * k)) p q) :
    p = (∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (X : ℤ[X]) ^ (j * k)) * q := by
  have hmul := X_pow_add_one_mul_eq_of_isTernaryQuotientRep_altGeomSum r k hrep
  rw [← X_pow_add_one_mul_altGeomSum r k, mul_assoc] at hmul
  exact mul_left_cancel₀ (isNewmanPoly_X_pow_add_one hk).ne_zero hmul

/-- **Special family 3 (existence and universality)**: for every $r \in \mathbb{N}$ and $k \ge 1$,
the integer $\sum_{j=0}^{2r} (-1)^j 3^{j k}$ has only universal representations, witnessed by
$p = X^{(2r + 1) k} + 1$ and $q = X^k + 1$. -/
theorem hasOnlyUniversalReps_altGeomSum (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasOnlyUniversalReps
      (∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (3 : ℤ) ^ (j * k)) := by
  rw [hasOnlyUniversalReps_iff]
  have hmul_pos : 1 ≤ (2 * r + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
  refine ⟨⟨X ^ ((2 * r + 1) * k) + 1, X ^ k + 1,
    isNewmanPoly_X_pow_add_one hmul_pos, isNewmanPoly_X_pow_add_one hk, ?_⟩,
    fun p q hrep ↦ ?_⟩
  · have h := congrArg (eval 3) (X_pow_add_one_mul_altGeomSum r k)
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_finsetSum,
      eval_intCast, Int.cast_id] at h ⊢
    rw [mul_comm, h]
  · exact ⟨∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (X : ℤ[X]) ^ (j * k),
      by rw [eq_altGeomSum_mul_of_isTernaryQuotientRep r hk hrep, mul_comm]⟩

/-- **Special family 4 (uniqueness)**: for all $r, s \in \mathbb{N}$, every ternary quotient
representation $(p, q)$ of $3^r - 3^s + 1$ satisfies $p = (X^r - X^s + 1) q$. -/
theorem eq_X_pow_sub_X_pow_add_one_mul_of_isTernaryQuotientRep (r s : ℕ) {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep ((3 : ℤ) ^ r - (3 : ℤ) ^ s + 1) p q) :
    p = (X ^ r - X ^ s + 1) * q := by
  refine hrep.1.eq_of_eval_three_eq_of_coeff_mem (fun i ↦ ?_) ?_
  · have hexp : ((X ^ r - X ^ s + 1) * q).coeff i =
        (X ^ r * q).coeff i - (X ^ s * q).coeff i + q.coeff i := by
      rw [add_mul, sub_mul, one_mul, coeff_add, coeff_sub]
    rw [hexp]
    rcases coeff_X_pow_mul_mem_zero_one r hrep.2.1 i with hr_val | hr_val <;>
      rcases coeff_X_pow_mul_mem_zero_one s hrep.2.1 i with hs_val | hs_val <;>
      rcases hrep.2.1.coeff_eq_zero_or_one i with hq_val | hq_val <;>
      simp [hr_val, hs_val, hq_val]
  · rw [eval_mul, eval_add, eval_sub, eval_pow, eval_pow, eval_X, eval_one, hrep.2.2]

/-- **Special family 4 (existence and universality)**: for every $0 < s < r$, the integer
$3^r - 3^s + 1$ has only universal representations, witnessed by
$p = \sum_{j = r + s}^{2r - 1} X^j + \sum_{j = 0}^{s - 1} X^j$ and
$q = \sum_{j = 0}^{r - 1} X^j$. -/
theorem hasOnlyUniversalReps_three_pow_sub_add_one {r s : ℕ} (hs : 0 < s) (hsr : s < r) :
    HasOnlyUniversalReps ((3 : ℤ) ^ r - (3 : ℤ) ^ s + 1) := by
  rw [hasOnlyUniversalReps_iff]
  let q : ℤ[X] := ∑ j ∈ Finset.range r, (X : ℤ[X]) ^ j
  let p : ℤ[X] :=
    (∑ j ∈ Finset.Ico (r + s) (2 * r), (X : ℤ[X]) ^ j) +
      ∑ j ∈ Finset.range s, (X : ℤ[X]) ^ j
  have hq_new : q.IsNewmanPoly :=
    isNewmanPoly_sum_X_pow (Finset.mem_range.mpr (lt_trans hs hsr))
  have hdisj : Disjoint (Finset.Ico (r + s) (2 * r)) (Finset.range s) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Ico] at hj1
    rw [Finset.mem_range] at hj2
    omega
  have hp_eq_sum :
      p = ∑ j ∈ (Finset.Ico (r + s) (2 * r) ∪ Finset.range s), (X : ℤ[X]) ^ j := by
    rw [Finset.sum_union hdisj]
  have hp_new : p.IsNewmanPoly := by
    rw [hp_eq_sum]
    exact isNewmanPoly_sum_X_pow
      (Finset.mem_union_right _ (Finset.mem_range.mpr hs))
  have hmul_Ico :
      ∀ a b : ℕ, a ≤ b →
        (X - 1 : ℤ[X]) * ∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j = X ^ b - X ^ a := by
    intro a b hab
    have hsplit :
        ∑ j ∈ Finset.range b, (X : ℤ[X]) ^ j =
          ∑ j ∈ Finset.range a, (X : ℤ[X]) ^ j + ∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j :=
      (Finset.sum_range_add_sum_Ico (fun j ↦ (X : ℤ[X]) ^ j) hab).symm
    have hmul_sub :
        (X - 1 : ℤ[X]) * ∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j =
          (X - 1 : ℤ[X]) * ∑ j ∈ Finset.range b, (X : ℤ[X]) ^ j -
            (X - 1 : ℤ[X]) * ∑ j ∈ Finset.range a, (X : ℤ[X]) ^ j := by
      rw [← mul_sub]
      congr 1
      rw [hsplit, add_sub_cancel_left]
    rw [hmul_sub, mul_geom_sum, mul_geom_sum]
    ring
  have hfac_X_sub_one : (X - 1 : ℤ[X]) * p = (X - 1 : ℤ[X]) * ((X ^ r - X ^ s + 1) * q) := by
    have h1 : (X - 1 : ℤ[X]) * q = X ^ r - 1 := mul_geom_sum X r
    have h2 :
        (X - 1 : ℤ[X]) * ∑ j ∈ Finset.Ico (r + s) (2 * r), (X : ℤ[X]) ^ j =
          X ^ (2 * r) - X ^ (r + s) :=
      hmul_Ico (r + s) (2 * r) (by omega)
    have h3 : (X - 1 : ℤ[X]) * ∑ j ∈ Finset.range s, (X : ℤ[X]) ^ j = X ^ s - 1 :=
      mul_geom_sum X s
    calc
      (X - 1 : ℤ[X]) * p
          = (X - 1 : ℤ[X]) * ∑ j ∈ Finset.Ico (r + s) (2 * r), (X : ℤ[X]) ^ j +
              (X - 1 : ℤ[X]) * ∑ j ∈ Finset.range s, (X : ℤ[X]) ^ j := by
            dsimp [p]
            rw [mul_add]
      _ = (X ^ (2 * r) - X ^ (r + s)) + (X ^ s - 1) := by rw [h2, h3]
      _ = (X ^ r - X ^ s + 1) * (X ^ r - 1) := by
            rw [two_mul, pow_add, pow_add]
            ring
      _ = (X - 1 : ℤ[X]) * ((X ^ r - X ^ s + 1) * q) := by
            rw [← h1]
            ring
  have hX1_ne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 0) h0
    simp at hc
  have hfac : p = (X ^ r - X ^ s + 1) * q := mul_left_cancel₀ hX1_ne hfac_X_sub_one
  refine ⟨⟨p, q, hp_new, hq_new, ?_⟩, fun p' q' hrep ↦ ?_⟩
  · have he := congrArg (eval 3) hfac
    simpa [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one] using he.symm
  · exact ⟨X ^ r - X ^ s + 1,
      by rw [eq_X_pow_sub_X_pow_add_one_mul_of_isTernaryQuotientRep r s hrep, mul_comm]⟩

end SpecialFamilies

/-! ### Small Integers Up to 121 -/

section SmallIntegers

/-- Every integer in $\{1, 4, 7, 10, 13, 19, 25, 28, 40, 55, 61, 73, 79, 82, 91, 121\}$ belongs to
at least one of the four special families and hence has only universal representations. -/
theorem hasOnlyUniversalReps_specialFamilies_le_121 :
    ∀ m ∈ ({1, 4, 7, 10, 13, 19, 25, 28, 40, 55, 61, 73, 79, 82, 91, 121} : Finset ℤ),
      HasOnlyUniversalReps m := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hasOnlyUniversalReps_geomSum 0 (by decide : 1 ≤ 1)
  · simpa using hasOnlyUniversalReps_three_pow_add_one (by decide : 1 ≤ 1)
  · have h := hasOnlyUniversalReps_altGeomSum 1 (by decide : 1 ≤ 1)
    norm_num [Finset.sum_range_succ] at h
    exact h
  · simpa using hasOnlyUniversalReps_three_pow_add_one (by decide : 1 ≤ 2)
  · have h := hasOnlyUniversalReps_geomSum 2 (by decide : 1 ≤ 1)
    norm_num [Finset.sum_range_succ] at h
    exact h
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (by decide : 0 < 2) (by decide : 2 < 3)
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (by decide : 0 < 1) (by decide : 1 < 3)
  · simpa using hasOnlyUniversalReps_three_pow_add_one (by decide : 1 ≤ 3)
  · have h := hasOnlyUniversalReps_geomSum 3 (by decide : 1 ≤ 1)
    norm_num [Finset.sum_range_succ] at h
    exact h
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (by decide : 0 < 3) (by decide : 3 < 4)
  · have h := hasOnlyUniversalReps_altGeomSum 2 (by decide : 1 ≤ 1)
    norm_num [Finset.sum_range_succ] at h
    exact h
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (by decide : 0 < 2) (by decide : 2 < 4)
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (by decide : 0 < 1) (by decide : 1 < 4)
  · simpa using hasOnlyUniversalReps_three_pow_add_one (by decide : 1 ≤ 4)
  · have h := hasOnlyUniversalReps_geomSum 2 (by decide : 1 ≤ 2)
    norm_num [Finset.sum_range_succ] at h
    exact h
  · have h := hasOnlyUniversalReps_geomSum 4 (by decide : 1 ≤ 1)
    norm_num [Finset.sum_range_succ] at h
    exact h

/-- Feasible-interval gap exclusion: any integer $m$ lying in the closed gap
$\bigl[\tfrac{3}{2} \cdot 3^r, \tfrac{2}{3} \cdot 3^{r+1}\bigr]$ between $\mathcal{I}_r$ and
$\mathcal{I}_{r+1}$ (equivalently $3^{r+1} \le 2 m$ and $m \le 2 \cdot 3^r$) does not belong to
$\mathcal{A}/\mathcal{A}$. -/
theorem notMem_ternaryQuotientSet_of_between_feasibleInterval (r : ℕ) {m : ℤ}
    (hlo : (3 : ℤ) ^ (r + 1) ≤ 2 * m) (hhi : m ≤ 2 * (3 : ℤ) ^ r) :
    m ∉ ternaryQuotientSet := by
  intro hm
  obtain ⟨s, hs0, hms⟩ := mem_feasibleInterval_of_mem_ternaryQuotientSet hm
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  rw [mem_feasibleInterval_iff, zpow_natCast] at hms
  rcases le_or_gt k r with hkr | hrk
  · have hpow : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ r := by exact_mod_cast Nat.pow_le_pow_right (by decide) hkr
    have hlo_r : ((3 : ℤ) ^ (r + 1) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hlo
    rw [pow_succ'] at hlo_r
    push_cast at hlo_r
    linarith [hms.2]
  · have hr1 : r + 1 ≤ k := hrk
    have hpow : (3 : ℝ) ^ (r + 1) ≤ (3 : ℝ) ^ k :=
      by exact_mod_cast Nat.pow_le_pow_right (by decide) hr1
    have hhi_r : (m : ℝ) ≤ 2 * (3 : ℝ) ^ r := by exact_mod_cast hhi
    rw [pow_succ'] at hpow
    linarith [hms.1]

/-- The integers $16, 43, 46, 49, 52$ lie outside every feasible interval and therefore do not
belong to $\mathcal{A}/\mathcal{A}$. -/
theorem notMem_ternaryQuotientSet_excluded_le_121 :
    ∀ m ∈ ({16, 43, 46, 49, 52} : Finset ℤ), m ∉ ternaryQuotientSet := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact notMem_ternaryQuotientSet_of_between_feasibleInterval 2 (by norm_num) (by norm_num)
  · exact notMem_ternaryQuotientSet_of_between_feasibleInterval 3 (by norm_num) (by norm_num)
  · exact notMem_ternaryQuotientSet_of_between_feasibleInterval 3 (by norm_num) (by norm_num)
  · exact notMem_ternaryQuotientSet_of_between_feasibleInterval 3 (by norm_num) (by norm_num)
  · exact notMem_ternaryQuotientSet_of_between_feasibleInterval 3 (by norm_num) (by norm_num)

end SmallIntegers

end Papers.arxiv_2308_07252
