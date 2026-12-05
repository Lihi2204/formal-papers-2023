module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Heath-Brown, "Bounds for the quartic
   Weyl sum", arXiv:2312.14531, https://arxiv.org/abs/2312.14531, DOI:
   https://doi.org/10.1016/j.jnt.2024.01.015. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.NumberTheory.Analytic.WeylSum.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Interval Exponential Sums, and Algebraic Identities for the Quartic Weyl Sum

This module sets up the core objects and identities used in the formalization of
D. R. Heath-Brown, *Bounds for the Quartic Weyl Sum* (`arXiv:2312.14531`, Journal of Number
Theory, 2024), built under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_14531.cubicIntervalSum`: the cubic exponential sum
  $\Sigma(q; u, v; I) = \sum_{n \in I} e_q(u n^3 + v n)$ over the integer points of a set
  $I \subseteq \mathbb{R}$, together with finiteness, `Finset.Ioc` reduction for order-connected
  sub-intervals of $(0, N]$, and trivial norm bounds.
- `Papers.arxiv_2312_14531.maxCubicIntervalSum`: the supremum of $|\Sigma(q; u, v; I)|$ over
  order-connected sub-intervals $I \subseteq (0, N]$, together with attainment by an actual
  sub-interval.
- `Papers.arxiv_2312_14531.diff_pow_four_eq`,
  `Papers.arxiv_2312_14531.quartic_shift_diff_eq`: the exact quartic difference identity
  $(m + h q_1)^4 - (m - h q_1)^4 = 8 h q_1 (m^3 + h^2 q_1^2 m)$.
- `Papers.arxiv_2312_14531.erratum_diff_pow_four_identity_false`,
  `Papers.arxiv_2312_14531.erratum_exp_step_false`: counterexamples refuting the misprinted
  factor $4$ (in place of $8$) in Section 2 of the source paper.
- `Papers.arxiv_2312_14531.genthm_hypotheses_nonempty`: non-vacuity witness for the standing
  hypotheses of Theorem 2 (`genthm`).

## Source correspondence

- `main.tex`:
  - Section 1, `\label{genthm}` (lines 109–116): `genthm_hypotheses_nonempty`.
  - Section 2, `\Sigma(q;u,v;I)` (line 154): `cubicIntervalSum`.
  - Section 2, `\label{L1}` (lines 158–160): `maxCubicIntervalSum`.
  - Section 2, quartic difference identity (lines 185, 190): `diff_pow_four_eq`,
    `erratum_diff_pow_four_identity_false`, `erratum_exp_step_false`.

## Formalization Notes

- Section 2 (`main.tex`, lines 185 and 190) states
  $(m + h q_1)^4 - (m - h q_1)^4 = 4 h q_1 (m^3 + h^2 q_1^2 m)$ with a factor of $4$ instead of
  $8$, and propagates $4 a h$ into the exponential step `e_{q_2}(4 a h (m^3 + h^2 q_1^2 m))`.
  Both erroneous universal claims are refuted by `erratum_diff_pow_four_identity_false` and
  `erratum_exp_step_false`, and the exact factor $8$ is proved in `diff_pow_four_eq`.
-/

public section

namespace Papers.arxiv_2312_14531

/-! ### Cubic exponential sums over sub-intervals -/

/-- Cubic exponential sum $\Sigma(q; u, v; I) = \sum_{n \in I \cap \mathbb{Z}} e_q(u n^3 + v n)$
over integer points of a subset $I \subseteq \mathbb{R}$, defaulting to $0$ if $I \cap \mathbb{Z}$
is infinite. -/
noncomputable def cubicIntervalSum (q : ℕ) (u v : ℤ) (I : Set ℝ) : ℂ :=
  @dite ℂ ({n : ℤ | (n : ℝ) ∈ I}).Finite (Classical.propDecidable _)
    (fun h ↦ ∑ n ∈ h.toFinset, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q))
    (fun _ ↦ 0)

/-- Definitional equality for `cubicIntervalSum`. -/
theorem cubicIntervalSum_def (q : ℕ) (u v : ℤ) (I : Set ℝ) :
    cubicIntervalSum q u v I =
      @dite ℂ ({n : ℤ | (n : ℝ) ∈ I}).Finite (Classical.propDecidable _)
        (fun h ↦ ∑ n ∈ h.toFinset, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q))
        (fun _ ↦ 0) := by rfl

/-- On the empty set, `cubicIntervalSum` vanishes. -/
@[simp, grind =]
theorem cubicIntervalSum_empty (q : ℕ) (u v : ℤ) :
    cubicIntervalSum q u v ∅ = 0 := by
  have hfin : ({n : ℤ | (n : ℝ) ∈ (∅ : Set ℝ)}).Finite := by simp
  rw [cubicIntervalSum_def, dite_eq_left hfin]
  simp

/-- At modulus $q = 0$, every character value reduces to $e(0) = 1$, so `cubicIntervalSum 0 u v I`
equals the finite integer-point cardinality of $I$ (and $0$ if infinite). -/
@[simp, grind =]
theorem cubicIntervalSum_zero_mod (u v : ℤ) (I : Set ℝ) :
    cubicIntervalSum 0 u v I = ({n : ℤ | (n : ℝ) ∈ I}.ncard : ℂ) := by
  rw [cubicIntervalSum_def]
  by_cases hfin : ({n : ℤ | (n : ℝ) ∈ I}).Finite
  · rw [dite_eq_left hfin]
    have hsum :
        (∑ n ∈ hfin.toFinset,
          CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / (0 : ℕ))) =
          (hfin.toFinset.card : ℂ) := by
      simp
    rw [hsum, Set.ncard_eq_toFinset_card _ hfin]
  · rw [dite_eq_right hfin]
    have hinf : ({n : ℤ | (n : ℝ) ∈ I}).Infinite := hfin
    rw [hinf.ncard, Nat.cast_zero]

/-- Explicit sum representation of `cubicIntervalSum` when $I \cap \mathbb{Z}$ is finite. -/
theorem cubicIntervalSum_eq_sum_of_finite {q : ℕ} {u v : ℤ} {I : Set ℝ}
    (h : ({n : ℤ | (n : ℝ) ∈ I}).Finite) :
    cubicIntervalSum q u v I =
      ∑ n ∈ h.toFinset, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q) := by
  rw [cubicIntervalSum_def, dite_eq_left h]

/-- Vanishing of `cubicIntervalSum` when $I \cap \mathbb{Z}$ is infinite. -/
theorem cubicIntervalSum_eq_zero_of_infinite {q : ℕ} {u v : ℤ} {I : Set ℝ}
    (h : ({n : ℤ | (n : ℝ) ∈ I}).Infinite) :
    cubicIntervalSum q u v I = 0 := by
  rw [cubicIntervalSum_def, dite_eq_right h]

/-- Any subset $I \subseteq (0, N]$ contains only finitely many integer points. -/
theorem finite_int_mem_of_subset_Ioc {N : ℝ} {I : Set ℝ} (hI : I ⊆ Set.Ioc 0 N) :
    ({n : ℤ | (n : ℝ) ∈ I}).Finite := by
  refine (Finset.Ioc (0 : ℤ) ⌊N⌋₊).finite_toSet.subset ?_
  intro n hn
  obtain ⟨hn0, hnN⟩ := hI hn
  have hn_pos : 0 < n := by exact_mod_cast hn0
  have hn_toNat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
  have hle_floor : n.toNat ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hn_toNat.symm ▸ hnN)
  simp only [Finset.mem_coe, Finset.mem_Ioc]
  exact ⟨hn_pos, by omega⟩

/-- Identification of the finite integer-point set of $I \subseteq (0, N]$ with a filtered `Ioc`
finset. -/
theorem toFinset_int_mem_eq_filter_Ioc {N : ℝ} {I : Set ℝ}
    [DecidablePred fun n : ℤ ↦ (n : ℝ) ∈ I] (hI : I ⊆ Set.Ioc 0 N) :
    (finite_int_mem_of_subset_Ioc hI).toFinset =
      (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I) := by
  ext n
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · intro hn
    obtain ⟨hn0, hnN⟩ := hI hn
    have hn_pos : 0 < n := by exact_mod_cast hn0
    have hn_toNat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
    have hle_floor : n.toNat ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hn_toNat.symm ▸ hnN)
    exact ⟨⟨hn_pos, by omega⟩, hn⟩
  · exact fun ⟨_, hn⟩ ↦ hn

/-- Reduction of `cubicIntervalSum` for $I \subseteq (0, N]$ to a sum over a filtered integer
interval. -/
theorem cubicIntervalSum_eq_sum_filter_Ioc {q : ℕ} {u v : ℤ} {N : ℝ} {I : Set ℝ}
    [DecidablePred fun n : ℤ ↦ (n : ℝ) ∈ I] (hI : I ⊆ Set.Ioc 0 N) :
    cubicIntervalSum q u v I =
      ∑ n ∈ (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I),
        CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q) := by
  rw [cubicIntervalSum_eq_sum_of_finite (finite_int_mem_of_subset_Ioc hI),
    toFinset_int_mem_eq_filter_Ioc hI]

/-- Integer points in $(0, N]$ belonging to an order-connected set $I \subseteq \mathbb{R}$ form
an integer interval `(a, b]` with $0 \le a \le b \le \lfloor N \rfloor$. -/
theorem filter_Ioc_eq_Ioc_of_ordConnected {N : ℝ} {I : Set ℝ}
    [DecidablePred fun n : ℤ ↦ (n : ℝ) ∈ I] (hconn : I.OrdConnected) :
    ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ ⌊N⌋₊ ∧
      (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I) = Finset.Ioc a b := by
  set S : Finset ℤ := (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I)
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne - 1, S.max' hne, ?_, ?_, ?_, ?_⟩
    · have hmem := Finset.mem_filter.mp (Finset.min'_mem S hne)
      rw [Finset.mem_Ioc] at hmem
      omega
    · have hle := Finset.min'_le S _ (Finset.max'_mem S hne)
      omega
    · have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
      rw [Finset.mem_Ioc] at hmem
      exact hmem.1.2
    · ext n
      simp only [Finset.mem_Ioc]
      constructor
      · intro hn
        have hlo := Finset.min'_le S n hn
        have hhi := Finset.le_max' S n hn
        omega
      · rintro ⟨hlo, hhi⟩
        have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
        have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
        rw [Finset.mem_Ioc] at hmin_mem hmax_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        refine hconn.out hmin_mem.2 hmax_mem.2 ⟨?_, ?_⟩
        · exact_mod_cast (by omega : S.min' hne ≤ n)
        · exact_mod_cast hhi
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, 0, le_rfl, le_rfl, Int.natCast_nonneg _, ?_⟩
    rw [hne, Finset.Ioc_self]

/-- Characterization of `cubicIntervalSum` for an order-connected subset $I \subseteq (0, N]$ as
a sum over a contiguous integer interval `(a, b]` with $0 \le a \le b \le \lfloor N \rfloor$. -/
theorem cubicIntervalSum_eq_sum_Ioc_of_ordConnected {q : ℕ} {u v : ℤ} {N : ℝ} {I : Set ℝ}
    (hI : I ⊆ Set.Ioc 0 N) (hconn : I.OrdConnected) :
    ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ ⌊N⌋₊ ∧
      cubicIntervalSum q u v I =
        ∑ n ∈ Finset.Ioc a b, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q) := by
  classical
  obtain ⟨a, b, ha, hab, hb, hS⟩ := filter_Ioc_eq_Ioc_of_ordConnected (N := N) hconn
  refine ⟨a, b, ha, hab, hb, ?_⟩
  rw [cubicIntervalSum_eq_sum_filter_Ioc hI, hS]

/-- Trivial norm bound $|\Sigma(q; u, v; I)| \le \lfloor N \rfloor$ for $I \subseteq (0, N]$. -/
theorem norm_cubicIntervalSum_le_floor {q : ℕ} {u v : ℤ} {N : ℝ} {I : Set ℝ}
    (hI : I ⊆ Set.Ioc 0 N) :
    ‖cubicIntervalSum q u v I‖ ≤ ⌊N⌋₊ := by
  classical
  rw [cubicIntervalSum_eq_sum_filter_Ioc hI]
  calc ‖∑ n ∈ (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I),
          CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q)‖
      ≤ ∑ n ∈ (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I),
          ‖CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q)‖ := norm_sum_le _ _
    _ = (((Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I)).card : ℝ) := by
        simp
    _ ≤ ((Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = ⌊N⌋₊ := by
        rw [Int.card_Ioc, sub_zero, Int.toNat_natCast]

/-- Trivial norm bound $|\Sigma(q; u, v; I)| \le N$ for $I \subseteq (0, N]$ when $N \ge 0$. -/
theorem norm_cubicIntervalSum_le {q : ℕ} {u v : ℤ} {N : ℝ} {I : Set ℝ}
    (hN : 0 ≤ N) (hI : I ⊆ Set.Ioc 0 N) :
    ‖cubicIntervalSum q u v I‖ ≤ N :=
  (norm_cubicIntervalSum_le_floor hI).trans (Nat.floor_le hN)

/-- Negating both coefficients conjugates `cubicIntervalSum`. -/
theorem cubicIntervalSum_neg (q : ℕ) (u v : ℤ) (I : Set ℝ) :
    cubicIntervalSum q (-u) (-v) I = star (cubicIntervalSum q u v I) := by
  rw [cubicIntervalSum_def, cubicIntervalSum_def]
  by_cases hfin : ({n : ℤ | (n : ℝ) ∈ I}).Finite
  · rw [dite_eq_left hfin, dite_eq_left hfin, star_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [CircleMethod.star_stdExp]
    congr 1
    push_cast
    ring
  · rw [dite_eq_right hfin, dite_eq_right hfin, star_zero]

/-- Negating both coefficients preserves the norm of `cubicIntervalSum`. -/
@[simp, grind =]
theorem norm_cubicIntervalSum_neg (q : ℕ) (u v : ℤ) (I : Set ℝ) :
    ‖cubicIntervalSum q (-u) (-v) I‖ = ‖cubicIntervalSum q u v I‖ := by
  rw [cubicIntervalSum_neg, norm_star]

/-- Canceling a nonzero common natural divisor $d$ across modulus and coefficients of
`cubicIntervalSum`. -/
theorem cubicIntervalSum_mul_left {d : ℕ} (hd : d ≠ 0) (r : ℕ) (u v : ℤ) (I : Set ℝ) :
    cubicIntervalSum (d * r) (d * u) (d * v) I = cubicIntervalSum r u v I := by
  rw [cubicIntervalSum_def, cubicIntervalSum_def]
  by_cases hfin : ({n : ℤ | (n : ℝ) ∈ I}).Finite
  · rw [dite_eq_left hfin, dite_eq_left hfin]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    push_cast
    rw [show ((d : ℝ) * u * (n : ℝ) ^ 3 + d * v * n) / (d * r) =
        ((d : ℝ) * (u * (n : ℝ) ^ 3 + v * n)) / (d * r) by ring,
      mul_div_mul_left _ _ hd0]
  · rw [dite_eq_right hfin, dite_eq_right hfin]

/-! ### Supremum over order-connected sub-intervals -/

/-- The supremum $\max_I |\Sigma(q; u, v; I)|$ as $I$ varies over order-connected sub-intervals
of $(0, N]$. -/
noncomputable def maxCubicIntervalSum (q : ℕ) (u v : ℤ) (N : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ I : Set ℝ, I ⊆ Set.Ioc 0 N ∧ I.OrdConnected ∧ x = ‖cubicIntervalSum q u v I‖}

/-- Definitional equality for `maxCubicIntervalSum`. -/
theorem maxCubicIntervalSum_def (q : ℕ) (u v : ℤ) (N : ℝ) :
    maxCubicIntervalSum q u v N =
      sSup {x : ℝ | ∃ I : Set ℝ, I ⊆ Set.Ioc 0 N ∧ I.OrdConnected ∧
        x = ‖cubicIntervalSum q u v I‖} := by rfl

private lemma cubicIntervalSumNormSet_nonempty (q : ℕ) (u v : ℤ) (N : ℝ) :
    ({x : ℝ | ∃ I : Set ℝ, I ⊆ Set.Ioc 0 N ∧ I.OrdConnected ∧
      x = ‖cubicIntervalSum q u v I‖}).Nonempty :=
  ⟨0, ∅, Set.empty_subset _, Set.ordConnected_empty, by simp⟩

private lemma cubicIntervalSumNormSet_finite (q : ℕ) (u v : ℤ) (N : ℝ) :
    ({x : ℝ | ∃ I : Set ℝ, I ⊆ Set.Ioc 0 N ∧ I.OrdConnected ∧
      x = ‖cubicIntervalSum q u v I‖}).Finite := by
  classical
  let S_fin : Finset ℝ :=
    (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).powerset.image
      fun s ↦ ‖∑ n ∈ s, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / q)‖
  refine S_fin.finite_toSet.subset ?_
  rintro x ⟨I, hI, _, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun n : ℤ ↦ (n : ℝ) ∈ I),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  rw [cubicIntervalSum_eq_sum_filter_Ioc hI]

/-- Nonnegativity of `maxCubicIntervalSum`. -/
theorem maxCubicIntervalSum_nonneg (q : ℕ) (u v : ℤ) (N : ℝ) :
    0 ≤ maxCubicIntervalSum q u v N := by
  rw [maxCubicIntervalSum_def]
  exact le_csSup (cubicIntervalSumNormSet_finite q u v N).bddAbove
    ⟨∅, Set.empty_subset _, Set.ordConnected_empty, by simp⟩

/-- Any order-connected sub-interval $I \subseteq (0, N]$ satisfies
$|\Sigma(q; u, v; I)| \le \max_J |\Sigma(q; u, v; J)|$. -/
theorem norm_cubicIntervalSum_le_maxCubicIntervalSum {q : ℕ} {u v : ℤ} {N : ℝ} {I : Set ℝ}
    (hI : I ⊆ Set.Ioc 0 N) (hconn : I.OrdConnected) :
    ‖cubicIntervalSum q u v I‖ ≤ maxCubicIntervalSum q u v N := by
  rw [maxCubicIntervalSum_def]
  exact le_csSup (cubicIntervalSumNormSet_finite q u v N).bddAbove ⟨I, hI, hconn, rfl⟩

/-- Attainment of `maxCubicIntervalSum` by an order-connected sub-interval
$I \subseteq (0, N]$. -/
theorem exists_interval_eq_maxCubicIntervalSum (q : ℕ) (u v : ℤ) (N : ℝ) :
    ∃ I : Set ℝ, I ⊆ Set.Ioc 0 N ∧ I.OrdConnected ∧
      ‖cubicIntervalSum q u v I‖ = maxCubicIntervalSum q u v N := by
  have hmem := (cubicIntervalSumNormSet_finite q u v N).isClosed.csSup_mem
    (cubicIntervalSumNormSet_nonempty q u v N)
    (cubicIntervalSumNormSet_finite q u v N).bddAbove
  obtain ⟨I, hI, hconn, hEq⟩ := hmem
  exact ⟨I, hI, hconn, hEq.symm.trans (maxCubicIntervalSum_def q u v N).symm⟩

/-- Trivial upper bound `maxCubicIntervalSum q u v N ≤ N` for $N \ge 0$. -/
theorem maxCubicIntervalSum_le {q : ℕ} {u v : ℤ} {N : ℝ} (hN : 0 ≤ N) :
    maxCubicIntervalSum q u v N ≤ N := by
  obtain ⟨I, hI, _, hEq⟩ := exists_interval_eq_maxCubicIntervalSum q u v N
  rw [← hEq]
  exact norm_cubicIntervalSum_le hN hI

/-- Negating both coefficients preserves `maxCubicIntervalSum`. -/
@[simp, grind =]
theorem maxCubicIntervalSum_neg (q : ℕ) (u v : ℤ) (N : ℝ) :
    maxCubicIntervalSum q (-u) (-v) N = maxCubicIntervalSum q u v N := by
  simp only [maxCubicIntervalSum_def, norm_cubicIntervalSum_neg]

/-- Canceling a nonzero common natural divisor $d$ across modulus and coefficients of
`maxCubicIntervalSum`. -/
theorem maxCubicIntervalSum_mul_left {d : ℕ} (hd : d ≠ 0) (r : ℕ) (u v : ℤ) (N : ℝ) :
    maxCubicIntervalSum (d * r) (d * u) (d * v) N = maxCubicIntervalSum r u v N := by
  simp only [maxCubicIntervalSum_def, cubicIntervalSum_mul_left hd]

/-! ### Exact quartic difference identity and source erratum counterexamples -/

/-- Exact fourth-power difference identity
$(m + h q_1)^4 - (m - h q_1)^4 = 8 h q_1 (m^3 + h^2 q_1^2 m)$. -/
theorem diff_pow_four_eq (m h q₁ : ℤ) :
    (m + h * q₁) ^ 4 - (m - h * q₁) ^ 4 = 8 * h * q₁ * (m ^ 3 + h ^ 2 * q₁ ^ 2 * m) := by
  ring

/-- Shifted fourth-power difference identity in terms of $m = n + (h_1 + h_2) q_1$ and
$h = h_1 - h_2$. -/
theorem quartic_shift_diff_eq (n h₁ h₂ q₁ : ℤ) :
    (n + 2 * h₁ * q₁) ^ 4 - (n + 2 * h₂ * q₁) ^ 4 =
      8 * (h₁ - h₂) * q₁ *
        ((n + (h₁ + h₂) * q₁) ^ 3 + (h₁ - h₂) ^ 2 * q₁ ^ 2 * (n + (h₁ + h₂) * q₁)) := by
  ring

/-- Counterexample refuting the misprinted identity
$(m + h q_1)^4 - (m - h q_1)^4 = 4 h q_1 (m^3 + h^2 q_1^2 m)$. -/
theorem erratum_diff_pow_four_identity_false :
    ¬ ∀ m h q₁ : ℤ,
      (m + h * q₁) ^ 4 - (m - h * q₁) ^ 4 = 4 * h * q₁ * (m ^ 3 + h ^ 2 * q₁ ^ 2 * m) := by
  intro hall
  have h1 := hall 1 1 1
  norm_num at h1

/-- Counterexample refuting the misprinted exponential-step identity with factor $4$ instead
of $8$ in the argument modulo $q_2$. -/
theorem erratum_exp_step_false :
    ¬ ∀ (q₁ q₂ : ℕ) (a n h₁ h₂ : ℤ), 1 ≤ q₁ → 1 ≤ q₂ →
      let m := n + (h₁ + h₂) * q₁
      let h := h₁ - h₂
      CircleMethod.stdExp
        (((a * ((n + 2 * h₁ * q₁) ^ 4 - (n + 2 * h₂ * q₁) ^ 4) : ℤ) : ℝ) /
          ((q₁ * q₂ : ℕ) : ℝ)) =
        CircleMethod.stdExp
          (((4 * a * h * (m ^ 3 + h ^ 2 * q₁ ^ 2 * m) : ℤ) : ℝ) / (q₂ : ℝ)) := by
  intro hall
  have hex := hall 1 16 1 0 2 1 (by decide) (by decide)
  dsimp only at hex
  have hlhs :
      CircleMethod.stdExp
        (((1 * ((0 + 2 * 2 * (1 : ℕ)) ^ 4 - (0 + 2 * 1 * (1 : ℕ)) ^ 4) : ℤ) : ℝ) /
          (((1 : ℕ) * (16 : ℕ) : ℕ) : ℝ)) = 1 := by
    have harg :
        (((1 * ((0 + 2 * 2 * (1 : ℕ)) ^ 4 - (0 + 2 * 1 * (1 : ℕ)) ^ 4) : ℤ) : ℝ) /
          (((1 : ℕ) * (16 : ℕ) : ℕ) : ℝ)) = ((15 : ℤ) : ℝ) := by
      norm_num
    rw [harg, CircleMethod.stdExp_intCast]
  have hrhs :
      CircleMethod.stdExp
        (((4 * 1 * (2 - 1) * ((0 + (2 + 1) * (1 : ℕ)) ^ 3 +
          (2 - 1) ^ 2 * ((1 : ℕ) : ℤ) ^ 2 * (0 + (2 + 1) * (1 : ℕ))) : ℤ) : ℝ) /
          ((16 : ℕ) : ℝ)) = -1 := by
    have harg :
        (((4 * 1 * (2 - 1) * ((0 + (2 + 1) * (1 : ℕ)) ^ 3 +
          (2 - 1) ^ 2 * ((1 : ℕ) : ℤ) ^ 2 * (0 + (2 + 1) * (1 : ℕ))) : ℤ) : ℝ) /
          ((16 : ℕ) : ℝ)) = (1 / 2 : ℝ) + ((7 : ℤ) : ℝ) := by
      norm_num
    rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_def]
    have hexp : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  rw [hlhs, hrhs] at hex
  norm_num at hex

/-- Non-vacuity witness showing that the standing hypotheses of the general factored quartic Weyl
sum estimate are simultaneously inhabited. -/
theorem genthm_hypotheses_nonempty :
    ∃ (q₁ q₂ : ℕ) (a : ℤ) (N : ℝ),
      Nat.Coprime a.natAbs (q₁ * q₂) ∧ 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 2 * (q₁ : ℝ) ≤ N :=
  ⟨2, 3, 1, 4, by decide, by decide, by decide, by norm_num⟩

end Papers.arxiv_2312_14531
