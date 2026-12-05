module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2309_12769.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Papers.arxiv_2309_12769.AperiodicBound

/-!
# Correlation Measure Bounds, 2-Adic Complexity, and Legendre Sequences

This module formalizes the relation between the order-`2` correlation measure, the $N$th
maximum-order complexity, and the $N$th $2$-adic complexity of binary sequences, together with its
specialization to $p$-periodic Legendre sequences along polynomial values, from Zhiru Chen,
Zhixiong Chen, Jakob Obrovsky, and Arne Winterhof, *Maximum-Order Complexity and 2-Adic
Complexity* (`arXiv:2309.12769`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `nthCorrelationMeasure_two_le_pred` and `nthCorrelationMeasure_pos_of_two_le`: tight general
  bounds $1 \le C_2(\mathcal{S}, N) \le N - 1$ (`N ≥ 2`, and `≤ N - 1` for `N ≥ 1`).
- `le_nthCorrelationMeasure_two_add_two_pow` and
  `sub_two_pow_nthMaxOrderComplexity_le_nthCorrelationMeasure`: sharp pigeonhole lower bound
  $C_2(\mathcal{S}, N) \ge N - 2^{M(\mathcal{S}, N)}$ for all `N : ℕ`.
- `logb_sub_nthCorrelationMeasure_sub_one_le_ceil_nthTwoAdicComplexity` and
  `logb_sub_nthCorrelationMeasure_sub_two_lt_nthTwoAdicComplexity`: finite lower bounds on
  $\lceil \Phi_2(\mathcal{S}, N) \rceil$ and $\Phi_2(\mathcal{S}, N)$ in terms of
  $C_2(\mathcal{S}, N)$.
- `ceil_nthTwoAdicComplexity_ge_logb_sub_one_add_isLittleO`: asymptotic bound
  $\lceil \Phi_2(\mathcal{S}, N) \rceil \ge \log_2(N) - 1 + o(1)$ whenever
  $C_2(\mathcal{S}, N) = o(N)$.
- `impulseZeroSeq`, `impulseZeroSeq_lt_offByOne_correlationBound`, and
  `impulseZeroSeq_lt_offByOne_twoAdicBound`: explicit binary sequence demonstrating sharpness of
  the repaired finite bounds and refuting the `+1` off-by-one formulas for every `N ≥ 3`.
- `legendrePolySeq`, `legendreSeq`, `periodic_legendrePolySeq`, `minimalPeriodOf_legendreSeq`,
  and `ceil_nthTwoAdicComplexity_legendrePolySeq_ge`: $p$-periodic Legendre sequences along
  polynomial values and their finite $2$-adic complexity lower bound in terms of $\min(N, p)$.

## Source correspondence

- Order-$k$ correlation measure properties, the pigeonhole lower bound relating $C_2(\mathcal{S},
  N)$ and $M(\mathcal{S}, N)$, and Corollary 1 correspond to the second half of
  Section 2 in `arXiv:2309.12769` (`main.tex`, lines 366–386).
- Legendre sequences along polynomial values over $\mathbb{F}_p$ and the resulting $\min(N, p)$
  lower bound on $\Phi_2(\mathcal{L}, N)$ correspond to the concluding example of Section 2 in
  `arXiv:2309.12769` (`main.tex`, lines 387–413).

## Formalization notes

In Section 2 of `arXiv:2309.12769` (`main.tex`, lines 373 and 376–380), the displayed inequality
$C_2(\mathcal{S}, N) \ge N - 2^{M(\mathcal{S}, N)} + 1$ (attributed to `[CGGT2022, Theorem 5]`)
and the finite inequality $\lceil \Phi_2(\mathcal{S}, N) \rceil \ge
\log_2(N + 1 - C_2(\mathcal{S}, N)) - 1$ in Corollary 1 contain an off-by-one `+1`
term: an order-$m$ feedback register has $2^m$ state vectors in $\mathbb{F}_2^m$, so the
pigeonhole principle requires $2^m + 1$ window offsets $0 \le d_1 < d_2 \le 2^m$, yielding
correlation length $U = N - d_2 \ge N - 2^m$ rather than $N - 2^m + 1$. For `impulseZeroSeq`
($s_0 = 1$ and $s_n = 0$ for $n \ge 1$) and every $N \ge 3$, one has $M(\mathcal{S}, N) = 1$,
$C_2(\mathcal{S}, N) = N - 2$, and $\Phi_2(\mathcal{S}, N) = 0$, which violates both `+1`
formulas (`N - 2 < N - 2^1 + 1` and `0 < log_2(3) - 1`) while attaining equality in the sharp
repaired bounds $C_2(\mathcal{S}, N) \ge N - 2^{M(\mathcal{S}, N)}$ and
$\lceil \Phi_2(\mathcal{S}, N) \rceil \ge \log_2(N - C_2(\mathcal{S}, N)) - 1$. The asymptotic
statement $\lceil \Phi_2(\mathcal{S}, N) \rceil \ge \log_2(N) - 1 + o(1)$ when
$C_2(\mathcal{S}, N) = o(N)$ holds unchanged
(`ceil_nthTwoAdicComplexity_ge_logb_sub_one_add_isLittleO`).
-/

public section

namespace Papers.arxiv_2309_12769

/-! ## Basic Properties and Order-2 Bounds for the Correlation Measure -/

private lemma corrUnit_natAbs (e : ℕ) : ((-1 : ℤ) ^ e).natAbs = 1 := by
  rw [Int.natAbs_pow]; simp

private lemma corrSum_natAbs_le (s : ℕ → ZMod 2) {k : ℕ} (U : ℕ) (d : Fin k → ℕ) :
    (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val)).natAbs ≤ U := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [Finset.sum_range_succ]
    have htri := Int.natAbs_add_le
      (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s (i + d j)).val))
      ((-1 : ℤ) ^ (∑ j : Fin k, (s (U + d j)).val))
    rw [corrUnit_natAbs] at htri
    omega

private lemma strictMono_fin_ge {k : ℕ} {d : Fin k → ℕ} (hd : StrictMono d) (j : Fin k) :
    j.val ≤ d j := by
  rcases j with ⟨v, hv⟩
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    let j' : Fin k := ⟨v, by omega⟩
    have hlt : j' < ⟨v + 1, hv⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self v)
    have hd_lt : d j' < d ⟨v + 1, hv⟩ := hd hlt
    have hprev : v ≤ d j' := ih j'.isLt
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hd_lt)

private lemma strictMono_pair {d₁ d₂ : ℕ} (h : d₁ < d₂) :
    StrictMono (![d₁, d₂] : Fin 2 → ℕ) :=
  Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun hab ↦ absurd hab (lt_irrefl _), fun _ ↦ h⟩,
      Fin.forall_fin_two.mpr
        ⟨fun hab ↦ absurd hab (by decide), fun hab ↦ absurd hab (lt_irrefl _)⟩⟩

private lemma pair_shift_le {d₁ d₂ U N : ℕ} (hd : d₁ < d₂) (hd₂ : d₂ + U ≤ N) :
    ∀ j : Fin 2, (![d₁, d₂] : Fin 2 → ℕ) j + U ≤ N :=
  Fin.forall_fin_two.mpr
    ⟨by simp only [Fin.isValue, Matrix.cons_val_zero]; omega,
      by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hd₂⟩

private lemma neg_one_pow_val_add_of_eq {u v : ZMod 2} (h : u = v) :
    (-1 : ℤ) ^ (u.val + v.val) = 1 := by
  subst h; revert u; decide

private lemma le_nthCorrelationMeasure_of_pair_eq {s : ℕ → ZMod 2} {N U d₁ d₂ : ℕ}
    (hU1 : 1 ≤ U) (hd : d₁ < d₂) (hd₂ : d₂ + U ≤ N)
    (heq : ∀ i < U, s (i + d₁) = s (i + d₂)) :
    U ≤ nthCorrelationMeasure s 2 N := by
  have hw := le_nthCorrelationMeasure_of_witness (s := s) (k := 2) (N := N) (U := U)
    (d := ![d₁, d₂]) hU1 (by omega) (strictMono_pair hd) (pair_shift_le hd hd₂)
  have hsum : (∑ i ∈ Finset.range U,
      (-1 : ℤ) ^ (∑ j : Fin 2, (s (i + (![d₁, d₂] : Fin 2 → ℕ) j)).val)) = (U : ℤ) := by
    calc
      _ = ∑ _i ∈ Finset.range U, (1 : ℤ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact neg_one_pow_val_add_of_eq (heq i (Finset.mem_range.mp hi))
      _ = (U : ℤ) := by simp
  rwa [hsum, Int.natAbs_natCast] at hw

private lemma nthCorrelationMeasure_le_of_prefix_eq {s₁ s₂ : ℕ → ZMod 2} {k N : ℕ}
    (h : ∀ n < N, s₁ n = s₂ n) :
    nthCorrelationMeasure s₁ k N ≤ nthCorrelationMeasure s₂ k N :=
  nthCorrelationMeasure_le_of_forall fun U d hU1 hUN hd hdU ↦ by
    have heq : (∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s₁ (i + d j)).val)) =
        ∑ i ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (s₂ (i + d j)).val) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hiU : i < U := Finset.mem_range.mp hi
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by have := hdU j; rw [h (i + d j) (by omega)]
    rw [heq]
    exact le_nthCorrelationMeasure_of_witness hU1 hUN hd hdU

@[simp]
theorem nthCorrelationMeasure_zero_right (s : ℕ → ZMod 2) (k : ℕ) :
    nthCorrelationMeasure s k 0 = 0 :=
  Nat.eq_zero_of_le_zero (nthCorrelationMeasure_le_self s k 0)

/-- The $N$th correlation measure of order `k` depends only on the first `N` terms of `s`. -/
theorem nthCorrelationMeasure_congr {s₁ s₂ : ℕ → ZMod 2} {k N : ℕ}
    (h : ∀ n < N, s₁ n = s₂ n) :
    nthCorrelationMeasure s₁ k N = nthCorrelationMeasure s₂ k N :=
  le_antisymm (nthCorrelationMeasure_le_of_prefix_eq h)
    (nthCorrelationMeasure_le_of_prefix_eq fun n hn ↦ (h n hn).symm)

/-- The $N$th correlation measure of order `k` is monotone in the prefix length `N`. -/
theorem nthCorrelationMeasure_mono (s : ℕ → ZMod 2) (k : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    nthCorrelationMeasure s k N₁ ≤ nthCorrelationMeasure s k N₂ :=
  nthCorrelationMeasure_le_of_forall fun _ _ hU1 hUN₁ hd hdU ↦
    le_nthCorrelationMeasure_of_witness hU1 (hUN₁.trans h) hd fun j ↦ (hdU j).trans h

/-- For `1 ≤ k`, the $N$th correlation measure of order `k` never exceeds `N - (k - 1)`. -/
theorem nthCorrelationMeasure_le_sub_pred (s : ℕ → ZMod 2) {k N : ℕ} (hk : 1 ≤ k) :
    nthCorrelationMeasure s k N ≤ N - (k - 1) := by
  refine nthCorrelationMeasure_le_of_forall fun U d _ _ hd hdU ↦ ?_
  let j_last : Fin k := ⟨k - 1, by omega⟩
  have hlast_ge : k - 1 ≤ d j_last := strictMono_fin_ge hd j_last
  have hlast_le : d j_last + U ≤ N := hdU j_last
  exact (corrSum_natAbs_le s U d).trans (by omega)

/-- For `1 ≤ N`, the $N$th correlation measure of order `2` satisfies
`nthCorrelationMeasure s 2 N ≤ N - 1`. -/
theorem nthCorrelationMeasure_two_le_pred (s : ℕ → ZMod 2) {N : ℕ} (hN : 1 ≤ N) :
    nthCorrelationMeasure s 2 N ≤ N - 1 := by
  rcases eq_or_lt_of_le hN with rfl | _
  · simpa using nthCorrelationMeasure_le_sub_pred s (k := 2) (N := 1) (by omega)
  · exact nthCorrelationMeasure_le_sub_pred s (k := 2) (by omega)

@[simp]
theorem nthCorrelationMeasure_two_one (s : ℕ → ZMod 2) :
    nthCorrelationMeasure s 2 1 = 0 :=
  Nat.eq_zero_of_le_zero (nthCorrelationMeasure_two_le_pred s le_rfl)

/-- For `2 ≤ N`, the $N$th correlation measure of order `2` is at least `1`. -/
theorem nthCorrelationMeasure_pos_of_two_le (s : ℕ → ZMod 2) {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ nthCorrelationMeasure s 2 N := by
  have hw := le_nthCorrelationMeasure_of_witness (s := s) (k := 2) (N := N) (U := 1)
    (d := ![0, 1]) le_rfl (by omega) (strictMono_pair Nat.zero_lt_one)
    (pair_shift_le Nat.zero_lt_one (by omega))
  rwa [Finset.sum_range_one, corrUnit_natAbs] at hw

/-! ## Sharp Pigeonhole Lower Bound on the Order-2 Correlation Measure -/

private noncomputable def feedbackExt (s : ℕ → ZMod 2) (m : ℕ)
    (f : MvPolynomial (Fin m) (ZMod 2)) (n : ℕ) : ZMod 2 :=
  if m = 0 ∨ n < m then s n
  else MvPolynomial.eval (fun k : Fin m ↦ feedbackExt s m f (n - m + k.val)) f
termination_by n
decreasing_by
  have := k.isLt
  omega

private lemma feedbackExt_of_lt (s : ℕ → ZMod 2) {m : ℕ} (f : MvPolynomial (Fin m) (ZMod 2))
    {n : ℕ} (hn : n < m) :
    feedbackExt s m f n = s n := by
  rw [feedbackExt]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hn) h

private lemma feedbackExt_add (s : ℕ → ZMod 2) {m : ℕ} (hm : 1 ≤ m)
    (f : MvPolynomial (Fin m) (ZMod 2)) (i : ℕ) :
    feedbackExt s m f (i + m) =
      MvPolynomial.eval (fun k : Fin m ↦ feedbackExt s m f (i + k.val)) f := by
  conv_lhs => rw [feedbackExt]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hfun : (fun k : Fin m ↦ feedbackExt s m f (i + m - m + k.val)) =
      fun k : Fin m ↦ feedbackExt s m f (i + k.val) :=
    funext fun k ↦ by rw [Nat.add_sub_cancel]
  rw [hfun]

private lemma feedbackExt_eq_of_lt (s : ℕ → ZMod 2) {N m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin m) (ZMod 2)}
    (hf : ∀ i : ℕ, i + m < N → s (i + m) = MvPolynomial.eval (fun k : Fin m ↦ s (i + k)) f) :
    ∀ n < N, feedbackExt s m f n = s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hnm : n < m
    · exact feedbackExt_of_lt s f hnm
    · have hsub : (n - m) + m = n := by omega
      rw [← hsub, feedbackExt_add s hm f (n - m), hf (n - m) (by omega)]
      have hfun : (fun k : Fin m ↦ feedbackExt s m f (n - m + k.val)) =
          fun k : Fin m ↦ s (n - m + k.val) :=
        funext fun k ↦ by
          have hk : k.val < m := k.isLt
          exact ih (n - m + k.val) (by omega) (by omega)
      rw [hfun]

private lemma feedbackExt_shift_eq (s : ℕ → ZMod 2) {m : ℕ} (hm : 1 ≤ m)
    (f : MvPolynomial (Fin m) (ZMod 2)) {d₁ d₂ : ℕ}
    (hw : ∀ k < m, feedbackExt s m f (d₁ + k) = feedbackExt s m f (d₂ + k)) :
    ∀ t : ℕ, feedbackExt s m f (t + d₁) = feedbackExt s m f (t + d₂) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases htm : t < m
    · rw [Nat.add_comm t d₁, Nat.add_comm t d₂]
      exact hw t htm
    · rw [show t + d₁ = (t - m + d₁) + m by omega,
        show t + d₂ = (t - m + d₂) + m by omega,
        feedbackExt_add s hm f (t - m + d₁), feedbackExt_add s hm f (t - m + d₂)]
      have hfun : (fun k : Fin m ↦ feedbackExt s m f (t - m + d₁ + k.val)) =
          fun k : Fin m ↦ feedbackExt s m f (t - m + d₂ + k.val) :=
        funext fun k ↦ by
          have hk : k.val < m := k.isLt
          rw [show t - m + d₁ + k.val = (t - m + k.val) + d₁ by omega,
            show t - m + d₂ + k.val = (t - m + k.val) + d₂ by omega]
          exact ih (t - m + k.val) (by omega)
      rw [hfun]

private lemma exists_shift_agreement_le_two_pow (s : ℕ → ZMod 2) {m : ℕ} (hm : 1 ≤ m)
    (f : MvPolynomial (Fin m) (ZMod 2)) :
    ∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ d₂ ≤ 2 ^ m ∧
      ∀ t : ℕ, feedbackExt s m f (t + d₁) = feedbackExt s m f (t + d₂) := by
  let w : Fin (2 ^ m + 1) → (Fin m → ZMod 2) :=
    fun r k ↦ feedbackExt s m f (r.val + k.val)
  have hcard : Fintype.card (Fin m → ZMod 2) < Fintype.card (Fin (2 ^ m + 1)) := by
    simp [ZMod.card]
  obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
  have hne_val : r₁.val ≠ r₂.val := fun hv ↦ hne (Fin.ext hv)
  rcases lt_trichotomy r₁.val r₂.val with hlt | hval | hgt
  · refine ⟨r₁.val, r₂.val, hlt, Nat.le_of_lt_succ r₂.isLt,
      feedbackExt_shift_eq s hm f fun k hk ↦ ?_⟩
    exact congr_fun heq ⟨k, hk⟩
  · exact absurd hval hne_val
  · refine ⟨r₂.val, r₁.val, hgt, Nat.le_of_lt_succ r₁.isLt,
      feedbackExt_shift_eq s hm f fun k hk ↦ ?_⟩
    exact (congr_fun heq ⟨k, hk⟩).symm

/-- Sharp pigeonhole lower bound: for every binary sequence `s` and `N : ℕ`,
`N ≤ nthCorrelationMeasure s 2 N + 2 ^ nthMaxOrderComplexity s N`. -/
theorem le_nthCorrelationMeasure_two_add_two_pow (s : ℕ → ZMod 2) (N : ℕ) :
    N ≤ nthCorrelationMeasure s 2 N + 2 ^ nthMaxOrderComplexity s N := by
  set m := nthMaxOrderComplexity s N with hm_def
  by_cases hpow : N ≤ 2 ^ m
  · omega
  · push Not at hpow
    rcases eq_or_ne m 0 with hm0 | hm_ne
    · have hN2 : 2 ≤ N := by rw [hm0] at hpow; omega
      have hconst : ∀ i < N, s i = s 0 :=
        (nthMaxOrderComplexity_eq_zero_iff s N).mp (hm_def.symm.trans hm0)
      have hw : N - 1 ≤ nthCorrelationMeasure s 2 N :=
        le_nthCorrelationMeasure_of_pair_eq (d₁ := 0) (d₂ := 1) (by omega) Nat.zero_lt_one
          (by omega) fun i hi ↦ (hconst (i + 0) (by omega)).trans (hconst (i + 1) (by omega)).symm
      rw [hm0]
      omega
    · have hm_pos : 1 ≤ m := by omega
      obtain ⟨f, hf⟩ := generatesPrefix_iff.mp (generatesPrefix_nthMaxOrderComplexity s N)
      obtain ⟨d₁, d₂, hd12, hd2_le, hshift⟩ := exists_shift_agreement_le_two_pow s hm_pos f
      have hext := feedbackExt_eq_of_lt s hm_pos hf
      have hw : N - d₂ ≤ nthCorrelationMeasure s 2 N :=
        le_nthCorrelationMeasure_of_pair_eq (d₁ := d₁) (d₂ := d₂) (by omega) hd12 (by omega)
          fun i hi ↦ by
            rw [← hext (i + d₁) (by omega), ← hext (i + d₂) (by omega)]
            exact hshift i
      omega

/-- Integer-difference form of the pigeonhole lower bound: for every `N : ℕ`,
`N - 2 ^ nthMaxOrderComplexity s N ≤ nthCorrelationMeasure s 2 N`. -/
theorem sub_two_pow_nthMaxOrderComplexity_le_nthCorrelationMeasure
    (s : ℕ → ZMod 2) (N : ℕ) :
    (N : ℤ) - (2 : ℤ) ^ nthMaxOrderComplexity s N ≤ (nthCorrelationMeasure s 2 N : ℤ) := by
  have h := le_nthCorrelationMeasure_two_add_two_pow s N
  have hcast : (N : ℤ) ≤
      (nthCorrelationMeasure s 2 N : ℤ) + (2 : ℤ) ^ nthMaxOrderComplexity s N := by
    exact_mod_cast h
  linarith

/-! ## Finite and Asymptotic Lower Bounds on the $N$th $2$-Adic Complexity -/

private lemma logb_sub_nthCorrelationMeasure_le_nthMaxOrderComplexity
    (s : ℕ → ZMod 2) {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 2 ((N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ)) ≤
      (nthMaxOrderComplexity s N : ℝ) := by
  have hC_le : nthCorrelationMeasure s 2 N ≤ N - 1 := nthCorrelationMeasure_two_le_pred s hN
  have hC_real : (nthCorrelationMeasure s 2 N : ℝ) ≤ (N : ℝ) - 1 := by
    have hcast : (nthCorrelationMeasure s 2 N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hC_le
    rwa [Nat.cast_sub hN, Nat.cast_one] at hcast
  have hpos : (0 : ℝ) < (N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ) := by linarith
  have hpig : (N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ) ≤
      (2 : ℝ) ^ nthMaxOrderComplexity s N := by
    have h := le_nthCorrelationMeasure_two_add_two_pow s N
    have hcast : (N : ℝ) ≤
        (nthCorrelationMeasure s 2 N : ℝ) + (2 : ℝ) ^ nthMaxOrderComplexity s N := by
      exact_mod_cast h
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hpig
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-- For every binary sequence `s` and `1 ≤ N`, the ceiling of the $N$th $2$-adic complexity is at
least `Real.logb 2 (N - nthCorrelationMeasure s 2 N) - 1`. -/
theorem logb_sub_nthCorrelationMeasure_sub_one_le_ceil_nthTwoAdicComplexity
    (s : ℕ → ZMod 2) {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 2 ((N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ)) - 1 ≤
      (⌈nthTwoAdicComplexity s N⌉ : ℝ) := by
  have hlog := logb_sub_nthCorrelationMeasure_le_nthMaxOrderComplexity s hN
  have hmoc : (nthMaxOrderComplexity s N : ℝ) ≤ (⌈nthTwoAdicComplexity s N⌉ : ℝ) + 1 := by
    exact_mod_cast nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one s N
  linarith

/-- Unceiled lower bound: for every binary sequence `s` and `1 ≤ N`, the $N$th $2$-adic complexity
strictly exceeds `Real.logb 2 (N - nthCorrelationMeasure s 2 N) - 2`. -/
theorem logb_sub_nthCorrelationMeasure_sub_two_lt_nthTwoAdicComplexity
    (s : ℕ → ZMod 2) {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 2 ((N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ)) - 2 <
      nthTwoAdicComplexity s N := by
  have hlog := logb_sub_nthCorrelationMeasure_le_nthMaxOrderComplexity s hN
  have htwo := sub_two_lt_nthTwoAdicComplexity s N
  linarith

/-- If the order-`2` correlation measure satisfies `nthCorrelationMeasure s 2 N = o(N)` as
`N → ∞`, there exists a sequence `g : ℕ → ℝ` with `g = o(1)` such that
`Real.logb 2 N - 1 + g N ≤ ⌈nthTwoAdicComplexity s N⌉` for every `1 ≤ N`. -/
theorem ceil_nthTwoAdicComplexity_ge_logb_sub_one_add_isLittleO
    (s : ℕ → ZMod 2)
    (ho : (fun N : ℕ ↦ (nthCorrelationMeasure s 2 N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ))) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ N : ℕ, 1 ≤ N →
        Real.logb 2 (N : ℝ) - 1 + g N ≤ (⌈nthTwoAdicComplexity s N⌉ : ℝ) := by
  let g : ℕ → ℝ := fun N ↦ Real.logb 2 (1 - (nthCorrelationMeasure s 2 N : ℝ) / (N : ℝ))
  refine ⟨g, ?_, fun N hN ↦ ?_⟩
  · have hdiv : Filter.Tendsto (fun N : ℕ ↦ (nthCorrelationMeasure s 2 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) :=
      ho.tendsto_div_nhds_zero
    have hsub : Filter.Tendsto (fun N : ℕ ↦ 1 - (nthCorrelationMeasure s 2 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    have hlog : Filter.Tendsto g Filter.atTop (nhds 0) := by
      simpa [g] using hsub.logb (b := 2) one_ne_zero
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr hlog
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hC_le : (nthCorrelationMeasure s 2 N : ℝ) ≤ (N : ℝ) - 1 := by
      have hcast : (nthCorrelationMeasure s 2 N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast nthCorrelationMeasure_two_le_pred s hN
      rwa [Nat.cast_sub hN, Nat.cast_one] at hcast
    have hdiff_pos : (0 : ℝ) < (N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ) := by linarith
    have hfac : (N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ) =
        (N : ℝ) * (1 - (nthCorrelationMeasure s 2 N : ℝ) / (N : ℝ)) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hN_pos.ne']
    have hratio_ne : 1 - (nthCorrelationMeasure s 2 N : ℝ) / (N : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      linarith
    have hlog_eq : Real.logb 2 ((N : ℝ) - (nthCorrelationMeasure s 2 N : ℝ)) =
        Real.logb 2 (N : ℝ) + g N := by
      rw [hfac, Real.logb_mul hN_pos.ne' hratio_ne]
    have hfin := logb_sub_nthCorrelationMeasure_sub_one_le_ceil_nthTwoAdicComplexity s hN
    linarith

/-! ## Sharpness and Off-by-One Counterexamples via the Impulse Sequence -/

/-- The binary impulse sequence taking value `1` at `0` and `0` at every positive index. -/
def impulseZeroSeq (n : ℕ) : ZMod 2 :=
  if n = 0 then 1 else 0

theorem impulseZeroSeq_def :
    impulseZeroSeq = fun n ↦ if n = 0 then 1 else 0 :=
  Eq.refl _

@[simp]
theorem impulseZeroSeq_apply (n : ℕ) :
    impulseZeroSeq n = if n = 0 then 1 else 0 :=
  Eq.refl _

private lemma prefixDyadicSum_impulseZeroSeq {N : ℕ} (hN : 1 ≤ N) :
    prefixDyadicSum impulseZeroSeq N = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
    rw [Nat.add_zero, prefixDyadicSum_succ, prefixDyadicSum_zero, impulseZeroSeq_apply]
    rfl
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, prefixDyadicSum_succ, ih le_self_add,
      impulseZeroSeq_apply, ite_eq_right_iff.mpr (by omega)]
    simp

/-- For `2 ≤ N`, the $N$th maximum-order complexity of `impulseZeroSeq` equals `1`. -/
theorem nthMaxOrderComplexity_impulseZeroSeq {N : ℕ} (hN : 2 ≤ N) :
    nthMaxOrderComplexity impulseZeroSeq N = 1 := by
  apply le_antisymm
  · rw [nthMaxOrderComplexity_le_iff impulseZeroSeq N 1, generatesPrefix_iff]
    refine ⟨0, fun i _ ↦ ?_⟩
    rw [impulseZeroSeq_apply, ite_eq_right_iff.mpr (by omega), map_zero]
  · by_contra hlt
    have h0 : nthMaxOrderComplexity impulseZeroSeq N = 0 := by omega
    have hconst := (nthMaxOrderComplexity_eq_zero_iff impulseZeroSeq N).mp h0
    have h10 : impulseZeroSeq 1 = impulseZeroSeq 0 := hconst 1 (by omega)
    simp only [impulseZeroSeq_apply] at h10
    exact zero_ne_one h10

/-- For every `N`, `nthTwoAdicMin impulseZeroSeq N = 1`. -/
@[simp]
theorem nthTwoAdicMin_impulseZeroSeq (N : ℕ) :
    nthTwoAdicMin impulseZeroSeq N = 1 := by
  refine le_antisymm ?_ (one_le_nthTwoAdicMin impulseZeroSeq N)
  rcases eq_or_ne N 0 with rfl | hN0
  · have hw := nthTwoAdicMin_le_of_witness (s := impulseZeroSeq) (N := 0) (f := 0) (q := 1)
      odd_one (by simp [Int.ModEq])
    simpa using hw
  · have hsum : prefixDyadicSum impulseZeroSeq N = 1 :=
      prefixDyadicSum_impulseZeroSeq (Nat.pos_of_ne_zero hN0)
    have hw := nthTwoAdicMin_le_of_witness (s := impulseZeroSeq) (N := N) (f := 1) (q := 1)
      odd_one (by rw [hsum]; simp [Int.ModEq])
    simpa using hw

/-- For every `N`, the $N$th $2$-adic complexity of `impulseZeroSeq` vanishes. -/
@[simp]
theorem nthTwoAdicComplexity_impulseZeroSeq (N : ℕ) :
    nthTwoAdicComplexity impulseZeroSeq N = 0 := by
  rw [nthTwoAdicComplexity_def, nthTwoAdicMin_impulseZeroSeq]
  simp

/-- For every `3 ≤ N`, the order-`2` correlation measure of `impulseZeroSeq` equals `N - 2`. -/
theorem nthCorrelationMeasure_impulseZeroSeq {N : ℕ} (hN : 3 ≤ N) :
    nthCorrelationMeasure impulseZeroSeq 2 N = N - 2 := by
  apply le_antisymm
  · refine nthCorrelationMeasure_le_of_forall fun U d hU1 _ hd hdU ↦ ?_
    have hd01 : d 0 < d 1 := hd (show (0 : Fin 2) < 1 by decide)
    have hd1_le : d 1 + U ≤ N := hdU 1
    rcases eq_or_ne (d 0) 0 with hd0_zero | hd0_pos
    · rcases eq_or_lt_of_le hU1 with rfl | hU2
      · rw [Finset.sum_range_one, corrUnit_natAbs]
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, U = m + 1 := ⟨U - 1, by omega⟩
        have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_range_succ']
        have htail : (∑ r ∈ Finset.range m,
            (-1 : ℤ) ^ (∑ j : Fin 2, (impulseZeroSeq (r + 1 + d j)).val)) = (m : ℤ) := by
          calc
            _ = ∑ _r ∈ Finset.range m, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Fin.sum_univ_two, impulseZeroSeq_apply, impulseZeroSeq_apply,
                ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
              rfl
            _ = (m : ℤ) := by simp
        have hhead :
            (-1 : ℤ) ^ (∑ j : Fin 2, (impulseZeroSeq (0 + d j)).val) = -1 := by
          rw [Fin.sum_univ_two, Nat.zero_add, Nat.zero_add, hd0_zero, impulseZeroSeq_apply,
            impulseZeroSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (by omega)]
          rfl
        rw [htail, hhead]
        have hval : ((m : ℤ) + -1).natAbs = m - 1 := by omega
        rw [hval]
        omega
    · have hd1_ge2 : 2 ≤ d 1 := by omega
      exact (corrSum_natAbs_le impulseZeroSeq U d).trans (by omega)
  · exact le_nthCorrelationMeasure_of_pair_eq (d₁ := 1) (d₂ := 2) (by omega) (by omega) (by omega)
      fun i _ ↦ by
        rw [impulseZeroSeq_apply, impulseZeroSeq_apply, ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)]

/-- For every `3 ≤ N`, `impulseZeroSeq` achieves exact equality in the repaired pigeonhole bound
`nthCorrelationMeasure s 2 N = N - 2 ^ nthMaxOrderComplexity s N`. -/
theorem nthCorrelationMeasure_impulseZeroSeq_eq_sub_two_pow {N : ℕ} (hN : 3 ≤ N) :
    (nthCorrelationMeasure impulseZeroSeq 2 N : ℤ) =
      (N : ℤ) - (2 : ℤ) ^ nthMaxOrderComplexity impulseZeroSeq N := by
  rw [nthCorrelationMeasure_impulseZeroSeq hN, nthMaxOrderComplexity_impulseZeroSeq (by omega)]
  omega

/-- For every `3 ≤ N`, `impulseZeroSeq` achieves exact equality in the repaired finite bound
`⌈nthTwoAdicComplexity s N⌉ = Real.logb 2 (N - nthCorrelationMeasure s 2 N) - 1`. -/
theorem ceil_nthTwoAdicComplexity_impulseZeroSeq_eq_repaired_bound {N : ℕ} (hN : 3 ≤ N) :
    (⌈nthTwoAdicComplexity impulseZeroSeq N⌉ : ℝ) =
      Real.logb 2 ((N : ℝ) - (nthCorrelationMeasure impulseZeroSeq 2 N : ℝ)) - 1 := by
  rw [nthTwoAdicComplexity_impulseZeroSeq, nthCorrelationMeasure_impulseZeroSeq hN,
    Nat.cast_sub (by omega : 2 ≤ N)]
  have hsub : (N : ℝ) - ((N : ℝ) - (2 : ℕ)) = 2 := by push_cast; ring
  rw [hsub, Real.logb_self_eq_one (by norm_num)]
  simp

/-- Counterexample to the `+1` off-by-one correlation inequality: for every `3 ≤ N`,
`nthCorrelationMeasure impulseZeroSeq 2 N < N - 2 ^ nthMaxOrderComplexity impulseZeroSeq N + 1`. -/
theorem impulseZeroSeq_lt_offByOne_correlationBound {N : ℕ} (hN : 3 ≤ N) :
    (nthCorrelationMeasure impulseZeroSeq 2 N : ℤ) <
      (N : ℤ) - (2 : ℤ) ^ nthMaxOrderComplexity impulseZeroSeq N + 1 := by
  rw [nthCorrelationMeasure_impulseZeroSeq_eq_sub_two_pow hN]
  omega

/-- Counterexample to the `+1` off-by-one `2`-adic complexity bound: for every `3 ≤ N`,
`⌈nthTwoAdicComplexity impulseZeroSeq N⌉ < Real.logb 2 (N + 1 - C_2) - 1`. -/
theorem impulseZeroSeq_lt_offByOne_twoAdicBound {N : ℕ} (hN : 3 ≤ N) :
    (⌈nthTwoAdicComplexity impulseZeroSeq N⌉ : ℝ) <
      Real.logb 2 ((N : ℝ) + 1 - (nthCorrelationMeasure impulseZeroSeq 2 N : ℝ)) - 1 := by
  rw [nthTwoAdicComplexity_impulseZeroSeq, nthCorrelationMeasure_impulseZeroSeq hN,
    Nat.cast_sub (by omega : 2 ≤ N)]
  have hsub : (N : ℝ) + 1 - ((N : ℝ) - (2 : ℕ)) = 3 := by push_cast; ring
  rw [hsub]
  simp only [Int.ceil_zero, Int.cast_zero]
  have h23 : Real.logb 2 2 < Real.logb 2 3 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_self_eq_one (by norm_num)] at h23
  linarith

/-! ## $p$-Periodic Legendre Sequences Along Polynomial Values -/

/-- The `p`-periodic binary Legendre sequence along the values of a polynomial
`f : Polynomial (ZMod p)`, taking value `1` when the Legendre symbol of `f(n)` modulo `p` equals
`1` and `0` otherwise. -/
def legendrePolySeq (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) (n : ℕ) : ZMod 2 :=
  if legendreSym p ((Polynomial.eval (n : ZMod p) f).val : ℤ) = 1 then 1 else 0

theorem legendrePolySeq_def (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) :
    legendrePolySeq p f = fun n : ℕ ↦
      (if legendreSym p ((Polynomial.eval (n : ZMod p) f).val : ℤ) = 1 then 1 else 0 : ZMod 2) :=
  Eq.refl _

@[simp]
theorem legendrePolySeq_apply (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) (n : ℕ) :
    legendrePolySeq p f n =
      if legendreSym p ((Polynomial.eval (n : ZMod p) f).val : ℤ) = 1 then 1 else 0 :=
  Eq.refl _

/-- The classical `p`-periodic binary Legendre sequence corresponding to `f(X) = X`. -/
noncomputable def legendreSeq (p : ℕ) [Fact p.Prime] : ℕ → ZMod 2 :=
  legendrePolySeq p Polynomial.X

theorem legendreSeq_def (p : ℕ) [Fact p.Prime] :
    legendreSeq p = legendrePolySeq p Polynomial.X :=
  Eq.refl _

@[simp]
theorem legendreSeq_apply (p : ℕ) [Fact p.Prime] (n : ℕ) :
    legendreSeq p n = if legendreSym p (n : ℤ) = 1 then 1 else 0 := by
  rw [legendreSeq_def, legendrePolySeq_apply, Polynomial.eval_X, ZMod.val_natCast,
    Int.natCast_mod, ← legendreSym.mod p (n : ℤ)]

/-- Every polynomial Legendre sequence `legendrePolySeq p f` has period `p`. -/
theorem periodic_legendrePolySeq (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) :
    Function.Periodic (legendrePolySeq p f) p := by
  intro n
  simp only [legendrePolySeq_apply, Nat.cast_add, CharP.cast_eq_zero, add_zero]

/-- The classical Legendre sequence `legendreSeq p` has period `p`. -/
theorem periodic_legendreSeq (p : ℕ) [Fact p.Prime] :
    Function.Periodic (legendreSeq p) p :=
  periodic_legendrePolySeq p Polynomial.X

/-- For every prime `p`, the minimal positive period of `legendreSeq p` equals `p`. -/
theorem minimalPeriodOf_legendreSeq (p : ℕ) [Fact p.Prime] :
    minimalPeriodOf (legendreSeq p) = p := by
  have hp_prime : p.Prime := Fact.out
  have hdvd : minimalPeriodOf (legendreSeq p) ∣ p :=
    minimalPeriodOf_dvd (periodic_legendreSeq p)
  rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exfalso
    have hper1 : Function.Periodic (legendreSeq p) 1 := by
      rw [← h1]
      exact periodic_minimalPeriodOf hp_prime.pos (periodic_legendreSeq p)
    have h01 : legendreSeq p (0 + 1) = legendreSeq p 0 := hper1 0
    simp only [Nat.zero_add, legendreSeq_apply, Nat.cast_one, Nat.cast_zero, legendreSym.at_one,
      legendreSym.at_zero] at h01
    exact one_ne_zero h01
  · exact hp

/-- Finite lower bound on the ceiling of the $N$th $2$-adic complexity of `legendrePolySeq p f`
in terms of its order-`2` correlation measure at `min N p`. -/
theorem ceil_nthTwoAdicComplexity_legendrePolySeq_ge
    (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 2 ((min N p : ℝ) -
        (nthCorrelationMeasure (legendrePolySeq p f) 2 (min N p) : ℝ)) - 1 ≤
      (⌈nthTwoAdicComplexity (legendrePolySeq p f) N⌉ : ℝ) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hmin : 1 ≤ min N p := le_min hN hp
  have hlow := logb_sub_nthCorrelationMeasure_sub_one_le_ceil_nthTwoAdicComplexity
    (legendrePolySeq p f) hmin
  rw [Nat.cast_min] at hlow
  have hmono : nthTwoAdicComplexity (legendrePolySeq p f) (min N p) ≤
      nthTwoAdicComplexity (legendrePolySeq p f) N :=
    nthTwoAdicComplexity_mono (legendrePolySeq p f) (min_le_left N p)
  have hceil : (⌈nthTwoAdicComplexity (legendrePolySeq p f) (min N p)⌉ : ℝ) ≤
      (⌈nthTwoAdicComplexity (legendrePolySeq p f) N⌉ : ℝ) := by
    exact_mod_cast Int.ceil_mono hmono
  linarith

/-- Unceiled lower bound on the $N$th $2$-adic complexity of `legendrePolySeq p f` in terms of
its order-`2` correlation measure at `min N p`. -/
theorem nthTwoAdicComplexity_legendrePolySeq_gt
    (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 2 ((min N p : ℝ) -
        (nthCorrelationMeasure (legendrePolySeq p f) 2 (min N p) : ℝ)) - 2 <
      nthTwoAdicComplexity (legendrePolySeq p f) N := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hmin : 1 ≤ min N p := le_min hN hp
  have hlow := logb_sub_nthCorrelationMeasure_sub_two_lt_nthTwoAdicComplexity
    (legendrePolySeq p f) hmin
  rw [Nat.cast_min] at hlow
  have hmono := nthTwoAdicComplexity_mono (legendrePolySeq p f) (min_le_left N p)
  linarith

/-- Specialization of `ceil_nthTwoAdicComplexity_legendrePolySeq_ge` to `legendreSeq p`. -/
theorem ceil_nthTwoAdicComplexity_legendreSeq_ge
    (p : ℕ) [Fact p.Prime] {N : ℕ} (hN : 1 ≤ N) :
    Real.logb 2 ((min N p : ℝ) -
        (nthCorrelationMeasure (legendreSeq p) 2 (min N p) : ℝ)) - 1 ≤
      (⌈nthTwoAdicComplexity (legendreSeq p) N⌉ : ℝ) :=
  ceil_nthTwoAdicComplexity_legendrePolySeq_ge p Polynomial.X hN

end Papers.arxiv_2309_12769
