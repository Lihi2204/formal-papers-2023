module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09949.Conditioning

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Conditional Arc-Length Tail Bounds, Point-Mass Lower Bound, and Event-Level Conditioning Bridges

This module formalizes the event-level conditioning bridges between the reconnected cycle model
$H_n(A)$ and the reconnected arcs model $G_L(A)$ conditioned on $\sum_{i=1}^k L_i = n$, the
point-mass lower bound $\mathbb{P}(\sum_{i=1}^k L_i = n) \ge 1 / n$ at $L = n / k$, the
Berry–Esseen lower bound $\mathbb{P}(\sum_{i=1}^k L_i \ge k L) \ge 2 / 5$ for $L \ge 2$, stochastic
monotonicity of $\mathbb{P}(\sum_{i=1}^k L_i^2 \ge K \mid \sum_{i=1}^k L_i = m)$ in the conditioned
sum $m$, and the conditional second-moment tail bound
$\mathbb{P}(\sum_{i=1}^k L_i^2 \ge 4 k (n / k)^2 \mid \sum_{i=1}^k L_i = n) \le 25 / (2 k)$ from
`arXiv:2307.09949` in Lean under standard Lean axioms.

## Main declarations

* **Event-level conditioning bridges and ratio bound**:
  `arcLengthLaw_real_sum_pos`, `cycleCutLaw_real_spectrum_pred_eq_cond_arcLengthLaw`,
  `cycleCutLaw_real_spectralGap_ge_eq_cond_arcLengthLaw`, `cond_arcLengthLaw_real_le_div`.
* **Point-mass lower bound at $L = n / k$**:
  `exists_arcLengthLaw_sum_eq_ge_inv_natCast`.
* **Exceed-average lower bound via Berry–Esseen**:
  `exists_measureReal_sum_ge_mul_ge_two_fifths`,
  `exists_measureReal_sum_ge_natCast_ge_two_fifths`.
* **Stochastic monotonicity of conditional second moment**:
  `cond_arcLengthLaw_sum_sq_ge_mono_step`, `cond_arcLengthLaw_sum_sq_ge_mono`,
  `cond_arcLengthLaw_sum_sq_gt_mono_step`, `cond_arcLengthLaw_sum_sq_gt_mono`,
  `cond_arcLengthLaw_nat_sum_sq_ge_mono_step`, `cond_arcLengthLaw_nat_sum_sq_ge_mono`.
* **Conditional second-moment upper-tail bound**:
  `exists_cond_arcLengthLaw_sum_sq_ge_le`, `exists_cond_arcLengthLaw_sum_sq_gt_le`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Lemma 16: `arcLengthLaw_real_sum_pos`,
  `cycleCutLaw_real_spectrum_pred_eq_cond_arcLengthLaw`,
  `cycleCutLaw_real_spectralGap_ge_eq_cond_arcLengthLaw`, `cond_arcLengthLaw_real_le_div`.
* Point-mass lower bound at $L = n / k$ (cited in the proof of Proposition 13 /
  `\label{prp:smallangle_main}`): `exists_arcLengthLaw_sum_eq_ge_inv_natCast`.
* Lemma 17: `exists_measureReal_sum_ge_mul_ge_two_fifths`,
  `exists_measureReal_sum_ge_natCast_ge_two_fifths`.
* Lemma 18: `cond_arcLengthLaw_sum_sq_ge_mono_step`,
  `cond_arcLengthLaw_sum_sq_ge_mono`, `cond_arcLengthLaw_sum_sq_gt_mono_step`,
  `cond_arcLengthLaw_sum_sq_gt_mono`, `cond_arcLengthLaw_nat_sum_sq_ge_mono_step`,
  `cond_arcLengthLaw_nat_sum_sq_ge_mono`.
* Equation (17): `exists_cond_arcLengthLaw_sum_sq_ge_le`,
  `exists_cond_arcLengthLaw_sum_sq_gt_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Function
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Event-Level Conditioning Bridges -/

/-- Strict positivity of the exact-sum event probability $\mathbb{P}(\sum_{i=1}^k L_i = n) > 0$
under `arcLengthLaw k L` when $1 \le k \le n$ and $1 < L$. -/
theorem arcLengthLaw_real_sum_pos {n k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (hL : 1 < L) :
    0 < (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} := by
  rw [arcLengthLaw_real_sum_eq hk hkn hL.le]
  have hch : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (0 : ℝ) < 1 / L := by positivity
  have h2 : (0 : ℝ) < 1 - 1 / L := sub_pos.mpr ((div_lt_one (by linarith)).mpr hL)
  positivity

private lemma uniformOfFinset_real_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (t : Set α) :
    (Measure.uniformOfFinset s).real t =
      (by classical exact (((s.filter (· ∈ t)).card : ℝ) / (s.card : ℝ))) := by
  classical
  rw [Measure.real, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

private lemma cycleCutLaw_real_pred_eq_cond_arcLengthLaw
    (Q : ∀ {V : Type} [Fintype V] [DecidableEq V], Matrix V V ℝ → Prop)
    (hQ : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (e : V ≃ W) (M : Matrix V V ℝ), Q (M.reindex e e) ↔ Q M)
    {n k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (hL : 1 < L) (A : Matrix (Fin k) (Fin k) ℝ) :
    (cycleCutLaw n k).real {cfg | Q (reconnectedCycleMatrix A cfg)} =
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real
        {ω | Q (reconnectedArcsMatrix A ω)} := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le hk hkn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [cycleCutLaw_def, cond_arcLengthLaw_eq_map_uniformOfFinset hk hkn hL,
    uniformOfFinset_real_apply, uniformOfFinset_real_apply]
  have hcard_cyc : ((Finset.univ : Finset (CycleCutConfig n k)).card : ℝ) =
      ((posCompFinset n k).card : ℝ) * (n : ℝ) := by
    rw [Finset.card_univ, card_posCompFinset, ← Nat.cast_mul, card_posComp_mul,
      card_cycleCutConfig]
  have hfilt_cyc :
      ((Finset.univ : Finset (CycleCutConfig n k)).filter
          fun cfg ↦ Q (reconnectedCycleMatrix A cfg)).card =
        ((posCompFinset n k).filter fun ω ↦ Q (reconnectedArcsMatrix A ω)).card * n := by
    let e := posCompRotEquivCycleCut n k
    have hbij1 :
        ((Finset.univ : Finset (PosComp n k × Fin n)).filter
            fun p ↦ Q (reconnectedCycleMatrix A (e p))).card =
          ((Finset.univ : Finset (CycleCutConfig n k)).filter
            fun cfg ↦ Q (reconnectedCycleMatrix A cfg)).card := by
      refine Finset.card_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun cfg hcfg ↦ ⟨e.symm cfg, ?_, e.apply_symm_apply cfg⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hcfg).2
    have hprod :
        ((Finset.univ : Finset (PosComp n k × Fin n)).filter
            fun p ↦ Q (reconnectedCycleMatrix A (e p))) =
          ((Finset.univ : Finset (PosComp n k)).filter
            fun ω ↦ Q (reconnectedArcsMatrix A ω.val)) ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨ω, e₁⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_product, e,
        reconnectedCycleMatrix_posCompRotEquivCycleCut, hQ]
    have hbij2 :
        ((Finset.univ : Finset (PosComp n k)).filter
            fun ω ↦ Q (reconnectedArcsMatrix A ω.val)).card =
          ((posCompFinset n k).filter fun ω ↦ Q (reconnectedArcsMatrix A ω)).card := by
      refine Finset.card_bij (fun ω _ ↦ ω.val) (fun ω hω ↦ ?_)
        (fun _ _ _ _ h ↦ PosComp.ext h) (fun ω hω ↦ ?_)
      · exact Finset.mem_filter.mpr
          ⟨mem_posCompFinset_iff.mpr ⟨ω.one_le, ω.sum_eq⟩, (Finset.mem_filter.mp hω).2⟩
      · rcases Finset.mem_filter.mp hω with ⟨hmem, hQω⟩
        have hpc := mem_posCompFinset_iff.mp hmem
        exact ⟨⟨ω, hpc.1, hpc.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQω⟩, rfl⟩
    rw [← hbij1, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hbij2]
  have hnum :
      (((Finset.univ : Finset (CycleCutConfig n k)).filter
          (· ∈ {cfg | Q (reconnectedCycleMatrix A cfg)})).card : ℝ) =
        (((posCompFinset n k).filter
            (· ∈ {ω | Q (reconnectedArcsMatrix A ω)})).card : ℝ) * (n : ℝ) := by
    exact_mod_cast hfilt_cyc
  rw [hnum, hcard_cyc, mul_div_mul_right _ _ hn_ne]

/-- Event-level conditioning equivalence for any predicate `P : Set ℂ → Prop` of the complex
spectrum: the probability under `cycleCutLaw n k` that the complex spectrum of
`reconnectedCycleMatrix A cfg` satisfies `P` equals the conditional probability under
`arcLengthLaw k L` given $\sum_{i=1}^k \omega_i = n$ that the complex spectrum of
`reconnectedArcsMatrix A ω` satisfies `P` ($1 \le k \le n$, $1 < L$). -/
theorem cycleCutLaw_real_spectrum_pred_eq_cond_arcLengthLaw {n k : ℕ} {L : ℝ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hL : 1 < L) (A : Matrix (Fin k) (Fin k) ℝ) (P : Set ℂ → Prop) :
    (cycleCutLaw n k).real
        {cfg | P (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))} =
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real
        {ω | P (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))} :=
  cycleCutLaw_real_pred_eq_cond_arcLengthLaw
    (fun M ↦ P (spectrum ℂ (M.map Complex.ofReal)))
    (fun e M ↦ by rw [spectrum_reindex_complex e M]) hk hkn hL A

/-- Event-level conditioning equivalence for spectral-gap lower-tail events: for every threshold
$g \in \mathbb{R}$, $1 \le k \le n$, and $1 < L$, the probability under `cycleCutLaw n k` that
$\lambda(H_n(A)) \ge g$ equals the conditional probability under `arcLengthLaw k L` given
$\sum_{i=1}^k \omega_i = n$ that $\lambda(G_L(A)) \ge g$. -/
theorem cycleCutLaw_real_spectralGap_ge_eq_cond_arcLengthLaw {n k : ℕ} {L : ℝ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hL : 1 < L) (A : Matrix (Fin k) (Fin k) ℝ) (g : ℝ) :
    (cycleCutLaw n k).real {cfg | g ≤ spectralGap (reconnectedCycleMatrix A cfg)} =
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real
        {ω | g ≤ spectralGap (reconnectedArcsMatrix A ω)} :=
  cycleCutLaw_real_pred_eq_cond_arcLengthLaw
    (fun M ↦ g ≤ spectralGap M)
    (fun e M ↦ by rw [spectralGap_reindex e M]) hk hkn hL A

/-- Upper bound for any conditional event probability under `arcLengthLaw k L` given
$\sum_{i=1}^k \omega_i = n$ ($1 \le k \le n$, $1 < L$):
$\mathbb{P}(E \mid \sum_{i=1}^k \omega_i = n) \le
\mathbb{P}(E) / \mathbb{P}(\sum_{i=1}^k \omega_i = n)$. -/
theorem cond_arcLengthLaw_real_le_div {n k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (hL : 1 < L)
    (E : Set (Fin k → ℕ)) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real E ≤
      (arcLengthLaw k L).real E /
        (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} := by
  set S : Set (Fin k → ℕ) := {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}
  refine (le_div_iff₀ (arcLengthLaw_real_sum_pos hk hkn hL)).mpr ?_
  have hmul : ((arcLengthLaw k L)[|S]).real E * (arcLengthLaw k L).real S =
      (arcLengthLaw k L).real (S ∩ E) := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul,
      ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete E (arcLengthLaw k L),
      ← Measure.real]
  rw [hmul]; exact measureReal_mono Set.inter_subset_right

/-! ### 2. Point-Mass Lower Bound at $L = n / k$ -/

private lemma binom_pmf_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      = ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by ring

private lemma binom_pmf_first_moment {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
        (j : ℝ) * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) = (n : ℝ) * p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm (i : ℕ) (_ : i ∈ Finset.range (m + 1)) :
      ((i + 1 : ℕ) : ℝ) * (((m + 1).choose (i + 1) : ℝ) * p ^ (i + 1) *
          (1 - p) ^ (m + 1 - (i + 1))) =
        ((m + 1 : ℕ) : ℝ) * p * ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) := by
    have hch : ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m i).symm
    rw [Nat.add_sub_add_right, pow_succ]
    calc ((i + 1 : ℕ) : ℝ) * (((m + 1).choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (m - i))
        = (((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * p *
            (p ^ i * (1 - p) ^ (m - i)) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) := by
            rw [hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_pmf_sum_eq_one m p, mul_one]

private lemma binom_pmf_factorial_second_moment {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
        (j : ℝ) * ((j : ℝ) - 1) * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one, sub_self, mul_zero]
  have hterm (i : ℕ) (_ : i ∈ Finset.range (m + 1)) :
      ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
          (((m + 2).choose (i + 1 + 1) : ℝ) * p ^ (i + 1 + 1) *
            (1 - p) ^ (m + 2 - (i + 1 + 1))) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
          ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) := by
    have hch1 := (Nat.add_one_mul_choose_eq (m + 1) (i + 1)).symm
    have hch2 := (Nat.add_one_mul_choose_eq m i).symm
    have hch_nat : (m + 2).choose (i + 2) * ((i + 2) * (i + 1)) =
        (m + 2) * (m + 1) * m.choose i := by
      calc (m + 2).choose (i + 2) * ((i + 2) * (i + 1))
          = ((m + 2).choose (i + 2) * (i + 2)) * (i + 1) := (Nat.mul_assoc _ _ _).symm
        _ = (m + 2) * ((m + 1).choose (i + 1) * (i + 1)) := by rw [hch1, Nat.mul_assoc]
        _ = (m + 2) * (m + 1) * m.choose i := by rw [hch2, Nat.mul_assoc]
    have hch : (((m + 2).choose (i + 2) : ℝ) * (((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ))) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) := by exact_mod_cast hch_nat
    have hsub : m + 2 - (i + 1 + 1) = m - i := by omega
    have hi2 : (i + 1 + 1 : ℕ) = i + 2 := rfl
    have hp2 : p ^ (i + 2) = p ^ i * p ^ 2 := by ring
    have hi_sub : ((i + 2 : ℕ) : ℝ) - 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    have hm_sub : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, hi2, hp2, hi_sub, hm_sub]
    calc ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
            (((m + 2).choose (i + 2) : ℝ) * (p ^ i * p ^ 2) * (1 - p) ^ (m - i))
        = (((m + 2).choose (i + 2) : ℝ) * (((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ))) *
            p ^ 2 * (p ^ i * (1 - p) ^ (m - i)) := by ring
      _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
            ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) := by rw [hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_pmf_sum_eq_one m p, mul_one]

private lemma binom_pmf_variance {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∑ j ∈ Finset.range (n + 1),
        ((j : ℝ) - (k : ℝ)) ^ 2 *
          ((n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j *
            (1 - (k : ℝ) / (n : ℝ)) ^ (n - j)) =
      (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
  set p : ℝ := (k : ℝ) / (n : ℝ)
  set b : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnp : (n : ℝ) * p = (k : ℝ) := by dsimp [p]; field_simp [hn0]
  have hdecomp (j : ℕ) : ((j : ℝ) - (k : ℝ)) ^ 2 * b j =
      (j : ℝ) * ((j : ℝ) - 1) * b j +
        ((1 - 2 * (k : ℝ)) * ((j : ℝ) * b j) + (k : ℝ) ^ 2 * b j) := by ring
  change ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (k : ℝ)) ^ 2 * b j = (k : ℝ) * (1 - p)
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    binom_pmf_factorial_second_moment hn2 p, binom_pmf_first_moment hn1 p,
    binom_pmf_sum_eq_one n p]
  calc (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 +
          ((1 - 2 * (k : ℝ)) * ((n : ℝ) * p) + (k : ℝ) ^ 2 * 1)
      = ((n : ℝ) * p) ^ 2 - ((n : ℝ) * p) * p +
          (1 - 2 * (k : ℝ)) * ((n : ℝ) * p) + (k : ℝ) ^ 2 := by ring
    _ = (k : ℝ) ^ 2 - (k : ℝ) * p + (1 - 2 * (k : ℝ)) * (k : ℝ) + (k : ℝ) ^ 2 := by rw [hnp]
    _ = (k : ℝ) * (1 - p) := by ring

private lemma binom_pmf_le_mode {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {j : ℕ} (hjn : j ≤ n) :
    (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j) ≤
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
  set p : ℝ := (k : ℝ) / (n : ℝ)
  set b : ℕ → ℝ := fun i ↦ (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_nonneg : 0 ≤ p := by dsimp [p]; positivity
  have h1p_pos : 0 < 1 - p :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn))
  have hb_nonneg (i : ℕ) : 0 ≤ b i := by dsimp [b]; have := h1p_pos.le; positivity
  have hstep_eq {i : ℕ} (hi : i < n) :
      b (i + 1) * (((i + 1 : ℕ) : ℝ) * (1 - p)) = b i * (((n : ℝ) - (i : ℝ)) * p) := by
    have hch : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n i
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have hcast_sub : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
    dsimp [b]
    calc (n.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - (i + 1)) *
            (((i + 1 : ℕ) : ℝ) * (1 - p))
        = ((n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * p ^ (i + 1) *
            ((1 - p) ^ (n - (i + 1)) * (1 - p)) := by ring
      _ = ((n.choose i : ℝ) * ((n - i : ℕ) : ℝ)) * (p ^ i * p) *
            (1 - p) ^ ((n - (i + 1)) + 1) := by rw [hch, pow_succ, pow_succ]
      _ = (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * (((n : ℝ) - (i : ℝ)) * p) := by
            rw [← hsub, hcast_sub]; ring
  have hinc : ∀ {i : ℕ}, i < k → b i ≤ b (i + 1) := by
    intro i hik
    have hpos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hcoef : ((i + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n : ℝ) - (i : ℝ)) * p := by
      refine le_of_mul_le_mul_right ?_ hn_pos
      have h1 : ((i + 1 : ℕ) : ℝ) * (1 - p) * (n : ℝ) =
          ((i + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) := by dsimp [p]; field_simp [hn_pos.ne']
      have h2 : ((n : ℝ) - (i : ℝ)) * p * (n : ℝ) = ((n : ℝ) - (i : ℝ)) * (k : ℝ) := by
        dsimp [p]; field_simp [hn_pos.ne']
      rw [h1, h2]
      have hik1 : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
      have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      push_cast at hik1 ⊢; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcoef (hb_nonneg i)
    rw [← hstep_eq (hik.trans hkn)] at hmul
    exact le_of_mul_le_mul_right hmul hpos
  have hdec : ∀ {i : ℕ}, k ≤ i → i < n → b (i + 1) ≤ b i := by
    intro i hki hin
    have hpos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hcoef : ((n : ℝ) - (i : ℝ)) * p ≤ ((i + 1 : ℕ) : ℝ) * (1 - p) := by
      refine le_of_mul_le_mul_right ?_ hn_pos
      have h1 : ((i + 1 : ℕ) : ℝ) * (1 - p) * (n : ℝ) =
          ((i + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) := by dsimp [p]; field_simp [hn_pos.ne']
      have h2 : ((n : ℝ) - (i : ℝ)) * p * (n : ℝ) = ((n : ℝ) - (i : ℝ)) * (k : ℝ) := by
        dsimp [p]; field_simp [hn_pos.ne']
      rw [h1, h2]
      have hki_r : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hki
      have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      push_cast; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcoef (hb_nonneg i)
    rw [← hstep_eq hin] at hmul
    exact le_of_mul_le_mul_right hmul hpos
  change b j ≤ b k
  rcases le_or_gt j k with hjk | hkj
  · have hle_step : ∀ d : ℕ, j + d ≤ k → b j ≤ b (j + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact (ih (by omega)).trans (hinc (by omega))
    simpa only [Nat.add_sub_of_le hjk] using hle_step (k - j) (by omega)
  · have hge_step : ∀ d : ℕ, k + d ≤ n → b (k + d) ≤ b k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (hdec (Nat.le_add_right k d) (by omega)).trans (ih (by omega))
    simpa only [Nat.add_sub_of_le hkj.le] using hge_step (j - k) (by omega)

/-- Point-mass lower bound at $L = n / k$: for all sufficiently large $k$ and every $n > k$,
$\mathbb{P}(\sum_{i=1}^k L_i = n) \ge 1 / n$ under `arcLengthLaw k (n / k)`. -/
theorem exists_arcLengthLaw_sum_eq_ge_inv_natCast :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃n : ℕ⦄, k < n →
      1 / (n : ℝ) ≤
        (arcLengthLaw k ((n : ℝ) / (k : ℝ))).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} := by
  refine ⟨36, fun k hk36 n hkn ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_r : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  set L : ℝ := (n : ℝ) / (k : ℝ)
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hL1 : 1 ≤ L := (one_le_div hk_pos).mpr hkn_r.le
  have hp_eq : 1 / L = p := by dsimp [L, p]; rw [one_div_div]
  set b : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  have hb_nonneg (j : ℕ) : 0 ≤ b j := by
    dsimp [b]
    have hp0 : 0 ≤ p := by dsimp [p]; positivity
    have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr ((div_le_one hn_pos).mpr hkn_r.le)
    positivity
  have hprob_eq : (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} =
      ((k : ℝ) * b k) / (n : ℝ) := by
    rw [arcLengthLaw_real_sum_eq hk1 hkn.le hL1, hp_eq]
    have hch_nat : n * (n - 1).choose (k - 1) = n.choose k * k := by
      rcases n with _ | n'; · omega
      rcases k with _ | k'; · omega
      simpa only [Nat.add_sub_cancel] using Nat.add_one_mul_choose_eq n' k'
    have hch : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * (k : ℝ) := by
      exact_mod_cast hch_nat
    dsimp [b]; apply eq_div_of_mul_eq hn_pos.ne'
    calc ((n - 1).choose (k - 1) : ℝ) * p ^ k * (1 - p) ^ (n - k) * (n : ℝ)
        = ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) * p ^ k * (1 - p) ^ (n - k) := by ring
      _ = (k : ℝ) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by rw [hch]; ring
  rw [hprob_eq]
  suffices hkb : 1 ≤ (k : ℝ) * b k by exact div_le_div_of_nonneg_right hkb hn_pos.le
  set s : ℝ := √(k : ℝ)
  have hs_ge : 6 ≤ s := Real.le_sqrt_of_sq_le (by have : (36 : ℝ) ≤ k := by exact_mod_cast hk36
                                                  linarith)
  have hs_sq : s ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  set A : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ |(j : ℝ) - (k : ℝ)| ≤ 2 * s
  set Ac : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ ¬ |(j : ℝ) - (k : ℝ)| ≤ 2 * s
  have hvar_le : ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (k : ℝ)) ^ 2 * b j ≤ (k : ℝ) := by
    rw [binom_pmf_variance hk1 hkn]; have : 0 ≤ p := by dsimp [p]; positivity
    nlinarith
  have hAc_le : ∑ j ∈ Ac, b j ≤ 1 / 4 := by
    have h4 : (4 * (k : ℝ)) * ∑ j ∈ Ac, b j ≤ (k : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Ac, 4 * (k : ℝ) * b j
          ≤ ∑ j ∈ Ac, ((j : ℝ) - (k : ℝ)) ^ 2 * b j := Finset.sum_le_sum fun j hj ↦ by
            have hgt : 2 * s < |(j : ℝ) - (k : ℝ)| := not_le.mp (Finset.mem_filter.mp hj).2
            have hsq : 4 * (k : ℝ) ≤ ((j : ℝ) - (k : ℝ)) ^ 2 := by
              calc 4 * (k : ℝ) = (2 * s) ^ 2 := by rw [mul_pow, hs_sq]; ring
                _ ≤ |(j : ℝ) - (k : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) hgt.le 2
                _ = ((j : ℝ) - (k : ℝ)) ^ 2 := sq_abs _
            exact mul_le_mul_of_nonneg_right hsq (hb_nonneg j)
        _ ≤ ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (k : ℝ)) ^ 2 * b j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ ↦ mul_nonneg (sq_nonneg _) (hb_nonneg j)
        _ ≤ (k : ℝ) := hvar_le
    nlinarith
  have hA_ge : 3 / 4 ≤ ∑ j ∈ A, b j := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun j ↦ |(j : ℝ) - (k : ℝ)| ≤ 2 * s) b
    rw [binom_pmf_sum_eq_one n p] at htot
    change ∑ j ∈ A, b j + ∑ j ∈ Ac, b j = 1 at htot; linarith
  have hA_le_card : ∑ j ∈ A, b j ≤ (A.card : ℝ) * b k := by
    calc ∑ j ∈ A, b j ≤ ∑ _j ∈ A, b k := Finset.sum_le_sum fun j hj ↦
          binom_pmf_le_mode hk1 hkn (Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp hj).1))
      _ = (A.card : ℝ) * b k := by simp
  have hcard_le : (A.card : ℝ) ≤ 4 * s + 1 := by
    set m : ℕ := ⌊2 * s⌋₊
    have hm_le : (m : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
    have hm_lt : 2 * s < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * s)
    have hsub : A ⊆ Finset.Icc (k - m) (k + m) := fun j hj ↦ by
      rcases abs_le.mp (Finset.mem_filter.mp hj).2 with ⟨hlow, hhigh⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra! hlt
        have h1r : (j : ℝ) + (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + m + 1 ≤ k)
        linarith
      · by_contra! hgt
        have h2r : (k : ℝ) + (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + m + 1 ≤ j)
        linarith
    have hcard_nat : A.card ≤ 2 * m + 1 := by
      calc A.card ≤ (Finset.Icc (k - m) (k + m)).card := Finset.card_le_card hsub
        _ = k + m + 1 - (k - m) := Nat.card_Icc (k - m) (k + m)
        _ ≤ 2 * m + 1 := by omega
    calc (A.card : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = 2 * (m : ℝ) + 1 := by push_cast; ring
      _ ≤ 4 * s + 1 := by linarith
  have hcoef_le : 4 * s + 1 ≤ (3 / 4) * (k : ℝ) := by rw [← hs_sq]; nlinarith
  have hbk_ge : 3 / 4 ≤ ((3 / 4) * (k : ℝ)) * b k := by
    calc (3 / 4 : ℝ) ≤ ∑ j ∈ A, b j := hA_ge
      _ ≤ (A.card : ℝ) * b k := hA_le_card
      _ ≤ (4 * s + 1) * b k := mul_le_mul_of_nonneg_right hcard_le (hb_nonneg k)
      _ ≤ ((3 / 4) * (k : ℝ)) * b k := mul_le_mul_of_nonneg_right hcoef_le (hb_nonneg k)
  linarith

/-! ### 3. Exceed-Average Lower Bound via Berry–Esseen -/

private lemma integrable_abs_sub_cube_shiftedGeometric {L : ℝ} (hL : 1 ≤ L) :
    Integrable (fun m : ℕ ↦ |(m : ℝ) - L| ^ 3) (shiftedGeometricMeasure L) := by
  have hi1 : Integrable (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure L) := by
    simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL 1
  have hi2 := integrable_pow_shiftedGeometricMeasure hL 2
  have hi3 := integrable_pow_shiftedGeometricMeasure hL 3
  have hmaj : Integrable (fun m : ℕ ↦
      (m : ℝ) ^ 3 + 3 * L * (m : ℝ) ^ 2 + 3 * L ^ 2 * (m : ℝ) + L ^ 3)
      (shiftedGeometricMeasure L) :=
    ((hi3.add (hi2.const_mul _)).add (hi1.const_mul _)).add (integrable_const _)
  refine hmaj.mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  have htri : |(m : ℝ) - L| ≤ (m : ℝ) + L :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (by linarith)])
  calc |(m : ℝ) - L| ^ 3 ≤ ((m : ℝ) + L) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htri 3
    _ = (m : ℝ) ^ 3 + 3 * L * (m : ℝ) ^ 2 + 3 * L ^ 2 * (m : ℝ) + L ^ 3 := by ring

private lemma rpow_neg_three_halves_eq_inv_sqrt_cube {B : ℝ} (hB : 0 < B) :
    B ^ (-(3 / 2 : ℝ)) = ((√B) ^ 3)⁻¹ := by
  rw [Real.rpow_neg hB.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hB.le, show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num]

/-- Exceed-average lower bound for independent $\mathrm{Geo}(1/L)$ arc lengths: there exists
$k_0 \in \mathbb{N}$ such that for every $k \ge k_0$ and every $L \ge 2$,
$\mathbb{P}(\sum_{i=1}^k L_i \ge k L) \ge 2 / 5$. -/
theorem exists_measureReal_sum_ge_mul_ge_two_fifths :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 2 ≤ L →
      (2 / 5 : ℝ) ≤
        (arcLengthLaw k L).real {ω : Fin k → ℕ | (k : ℝ) * L ≤ ∑ i : Fin k, (ω i : ℝ)} := by
  refine ⟨12960 ^ 2, fun k hk0 L hL2 ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hL1 : 1 ≤ L := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set P : Measure (Fin k → ℕ) := arcLengthLaw k L
  let X : ℕ → (Fin k → ℕ) → ℝ := fun j ω ↦ if hj : j < k then (ω ⟨j, hj⟩ : ℝ) - L else 0
  have hX_aem : ∀ j < k, AEMeasurable (X j) P := fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hind : iIndepFun ((Finset.range k).restrict X) P := by
    have hcomp : iIndepFun (fun (i : Fin k) (ω : Fin k → ℕ) ↦ (ω i : ℝ) - L) P :=
      (iIndepFun_coord_arcLengthLaw k L).comp
        (fun _ : Fin k ↦ fun m : ℕ ↦ (m : ℝ) - L) (fun _ ↦ Measurable.of_discrete)
    let g : Finset.range k → Fin k := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hpre := hcomp.precomp (fun a b h ↦ Subtype.ext (congrArg Fin.val h) : g.Injective)
    have heq : (fun j : Finset.range k ↦ fun ω : Fin k → ℕ ↦ (ω (g j) : ℝ) - L) =
        (Finset.range k).restrict X := by
      ext j ω; simp only [Finset.restrict, X, dite_eq_left (Finset.mem_range.mp j.2), g]
    rwa [heq] at hpre
  have hint3 : ∀ j < k, Integrable (fun ω ↦ |X j ω| ^ 3) P := by
    intro j hj
    let i : Fin k := ⟨j, hj⟩
    have hmap : P.map (fun ω : Fin k → ℕ ↦ ω i) = shiftedGeometricMeasure L :=
      (hasLaw_coord_arcLengthLaw k L i).map_eq
    have hci : Integrable ((fun m : ℕ ↦ |(m : ℝ) - L| ^ 3) ∘ fun ω : Fin k → ℕ ↦ ω i) P :=
      (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mp
        (hmap.symm ▸ integrable_abs_sub_cube_shiftedGeometric hL1)
    exact hci.congr (Filter.Eventually.of_forall fun ω ↦ by simp [X, dite_eq_left hj, i])
  have hmean : ∀ j < k, ∫ ω, X j ω ∂P = 0 := by
    intro j hj
    let i : Fin k := ⟨j, hj⟩
    have hfun : X j = (fun m : ℕ ↦ (m : ℝ) - L) ∘ (fun ω : Fin k → ℕ ↦ ω i) := by
      ext ω; simp [X, dite_eq_left hj, i]
    rw [hfun, (hasLaw_coord_arcLengthLaw k L i).integral_comp
      Measurable.of_discrete.aestronglyMeasurable]
    have hi1 : Integrable (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure L) := by
      simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL1 1
    rw [integral_sub hi1 (integrable_const L), integral_shiftedGeometricMeasure hL1,
      integral_const, probReal_univ, one_smul, sub_self]
  have hvar_j : ∀ j ∈ Finset.range k, ∫ ω, X j ω ^ 2 ∂P = L ^ 2 - L := by
    intro j hj_mem
    have hj : j < k := Finset.mem_range.mp hj_mem
    let i : Fin k := ⟨j, hj⟩
    have hfun : (fun ω ↦ X j ω ^ 2) =
        (fun m : ℕ ↦ ((m : ℝ) - L) ^ 2) ∘ (fun ω : Fin k → ℕ ↦ ω i) := by
      ext ω; simp [X, dite_eq_left hj, i]
    rw [hfun, (hasLaw_coord_arcLengthLaw k L i).integral_comp
      Measurable.of_discrete.aestronglyMeasurable]
    have hi1 : Integrable (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure L) := by
      simpa only [pow_one] using integrable_pow_shiftedGeometricMeasure hL1 1
    have hi2 := integrable_pow_shiftedGeometricMeasure hL1 2
    have hmul1 : Integrable (fun m : ℕ ↦ 2 * L * (m : ℝ)) (shiftedGeometricMeasure L) :=
      hi1.const_mul (2 * L)
    have hsub12 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2 - 2 * L * (m : ℝ))
        (shiftedGeometricMeasure L) := hi2.sub hmul1
    have hexp : (fun m : ℕ ↦ ((m : ℝ) - L) ^ 2) =
        fun m : ℕ ↦ ((m : ℝ) ^ 2 - 2 * L * (m : ℝ)) + L ^ 2 := by ext m; ring
    rw [hexp, integral_add hsub12 (integrable_const (L ^ 2)), integral_sub hi2 hmul1,
      integral_const_mul, integral_sq_shiftedGeometricMeasure hL1,
      integral_shiftedGeometricMeasure hL1, integral_const, probReal_univ, one_smul]
    ring
  have hcube_j : ∀ j ∈ Finset.range k, ∫ ω, |X j ω| ^ 3 ∂P ≤ 16 * L ^ 3 := by
    intro j hj_mem
    have hj : j < k := Finset.mem_range.mp hj_mem
    let i : Fin k := ⟨j, hj⟩
    have hfun : (fun ω ↦ |X j ω| ^ 3) =
        (fun m : ℕ ↦ |(m : ℝ) - L| ^ 3) ∘ (fun ω : Fin k → ℕ ↦ ω i) := by
      ext ω; simp [X, dite_eq_left hj, i]
    rw [hfun, (hasLaw_coord_arcLengthLaw k L i).integral_comp
      Measurable.of_discrete.aestronglyMeasurable]
    exact integral_abs_sub_cube_shiftedGeometricMeasure_le hL1
  set B : ℝ := ∑ j ∈ Finset.range k, ∫ ω, X j ω ^ 2 ∂P
  have hB_eq : B = (k : ℝ) * (L ^ 2 - L) := by
    dsimp [B]; rw [Finset.sum_congr rfl hvar_j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hB_pos : 0 < B := by rw [hB_eq]; have : 0 < L ^ 2 - L := by nlinarith
                            positivity
  have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hX_aem hind hint3 hmean hB_pos 0
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hbe
  have hcube_sum : ∑ j ∈ Finset.range k, ∫ ω, |X j ω| ^ 3 ∂P ≤ 16 * (k : ℝ) * L ^ 3 := by
    calc ∑ j ∈ Finset.range k, ∫ ω, |X j ω| ^ 3 ∂P
        ≤ ∑ _j ∈ Finset.range k, (16 * L ^ 3) := Finset.sum_le_sum hcube_j
      _ = 16 * (k : ℝ) * L ^ 3 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsqrtB_cube : L ^ 3 * ((k : ℝ) * √(k : ℝ)) ≤ 3 * (√B) ^ 3 := by
    have hle_sqrt : L * √(k : ℝ) ≤ √2 * √B := by
      rw [← Real.sqrt_mul zero_le_two]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hk_pos.le, hB_eq]; nlinarith
    have hsqrt2_le : √2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hsqrt2_cube : (√2) ^ 3 ≤ 3 := by
      calc (√2) ^ 3 = (√2) ^ 2 * √2 := by ring
        _ = 2 * √2 := by rw [Real.sq_sqrt zero_le_two]
        _ ≤ 3 := by linarith
    have hk_sqrt_cube : (√(k : ℝ)) ^ 3 = (k : ℝ) * √(k : ℝ) := by
      calc (√(k : ℝ)) ^ 3 = (√(k : ℝ)) ^ 2 * √(k : ℝ) := by ring
        _ = (k : ℝ) * √(k : ℝ) := by rw [Real.sq_sqrt hk_pos.le]
    calc L ^ 3 * ((k : ℝ) * √(k : ℝ)) = (L * √(k : ℝ)) ^ 3 := by rw [mul_pow, hk_sqrt_cube]
      _ ≤ (√2 * √B) ^ 3 := pow_le_pow_left₀ (by positivity) hle_sqrt 3
      _ = (√2) ^ 3 * (√B) ^ 3 := mul_pow _ _ _
      _ ≤ 3 * (√B) ^ 3 := mul_le_mul_of_nonneg_right hsqrt2_cube (by positivity)
  have herr_le :
      27 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range k, ∫ ω, |X j ω| ^ 3 ∂P ≤ 1 / 10 := by
    rw [rpow_neg_three_halves_eq_inv_sqrt_cube hB_pos]
    have hsqrtB_pos : 0 < (√B) ^ 3 := by positivity
    have hsqrt_k_ge : (12960 : ℝ) ≤ √(k : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hk0)
    have h1 : 27 * ((√B) ^ 3)⁻¹ * ∑ j ∈ Finset.range k, ∫ ω, |X j ω| ^ 3 ∂P ≤
        (432 * (k : ℝ) * L ^ 3) / (√B) ^ 3 := by
      rw [div_eq_mul_inv]
      calc 27 * ((√B) ^ 3)⁻¹ * ∑ j ∈ Finset.range k, ∫ ω, |X j ω| ^ 3 ∂P
          ≤ 27 * ((√B) ^ 3)⁻¹ * (16 * (k : ℝ) * L ^ 3) :=
            mul_le_mul_of_nonneg_left hcube_sum (by positivity)
        _ = 432 * (k : ℝ) * L ^ 3 * ((√B) ^ 3)⁻¹ := by ring
    refine h1.trans ((div_le_iff₀ hsqrtB_pos).mpr ?_)
    have hkL_pos : 0 < L ^ 3 * (k : ℝ) := by positivity
    calc 432 * (k : ℝ) * L ^ 3 = (L ^ 3 * (k : ℝ)) * 432 := by ring
      _ ≤ (L ^ 3 * (k : ℝ)) * ((1 / 30) * √(k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hkL_pos.le
      _ = (1 / 10) * ((1 / 3) * (L ^ 3 * ((k : ℝ) * √(k : ℝ)))) := by ring
      _ ≤ (1 / 10) * (√B) ^ 3 := by linarith
  set A₀ : Set (Fin k → ℕ) := {ω | (√B)⁻¹ * ∑ j ∈ Finset.range k, X j ω ≤ 0}
  have hA₀_le : P.real A₀ ≤ 3 / 5 := by linarith [(abs_le.mp hbe).2, herr_le]
  have hcompl_ge : (2 / 5 : ℝ) ≤ P.real A₀ᶜ := by
    have hc := measureReal_add_measureReal_compl (μ := P) (s := A₀) MeasurableSet.of_discrete
    rw [probReal_univ] at hc; linarith
  refine hcompl_ge.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A₀] at hω ⊢
  have hsqrtB_inv_pos : 0 < (√B)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hB_pos)
  have hsum_pos : 0 < ∑ j ∈ Finset.range k, X j ω := by
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hsqrtB_inv_pos.le hle]
  have hsum_eq : ∑ j ∈ Finset.range k, X j ω = (∑ i : Fin k, (ω i : ℝ)) - (k : ℝ) * L := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j ω)]
    have hterm (i : Fin k) : X i.val ω = (ω i : ℝ) - L := by simp [X, dite_eq_left i.isLt]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  linarith

/-- Exceed-average lower bound specialized to $L = n / k$: there exists $k_0 \in \mathbb{N}$ such
that for every $k \ge k_0$ and every $n \ge 2 k$,
$\mathbb{P}(\sum_{i=1}^k L_i \ge n) \ge 2 / 5$ under `arcLengthLaw k (n / k)`. -/
theorem exists_measureReal_sum_ge_natCast_ge_two_fifths :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃n : ℕ⦄, 2 * k ≤ n →
      (2 / 5 : ℝ) ≤
        (arcLengthLaw k ((n : ℝ) / (k : ℝ))).real {ω : Fin k → ℕ | n ≤ ∑ i : Fin k, ω i} := by
  obtain ⟨k₀, hk₀⟩ := exists_measureReal_sum_ge_mul_ge_two_fifths
  refine ⟨max 1 k₀, fun k hk n hnk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 k₀).trans hk
  have hk0 : k₀ ≤ k := (le_max_right 1 k₀).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hL2 : 2 ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by exact_mod_cast hnk)
  have hset : {ω : Fin k → ℕ | n ≤ ∑ i : Fin k, ω i} =
      {ω : Fin k → ℕ | (k : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ∑ i : Fin k, (ω i : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, mul_div_cancel₀ _ hk_pos.ne', ← Nat.cast_sum, Nat.cast_le]
  rw [hset]; exact hk₀ hk0 hL2

/-! ### 4. Stochastic Monotonicity of the Conditional Second Moment -/

private lemma double_count_posCompFinset {k m : ℕ} (hkm : k ≤ m)
    (g : (Fin k → ℕ) → ℝ) :
    (∑ ω ∈ posCompFinset m k, ∑ t : Fin k, (ω t : ℝ) * g (Function.update ω t (ω t + 1))) =
      ((m + 1 - k : ℕ) : ℝ) * ∑ ω' ∈ posCompFinset (m + 1) k, g ω' := by
  rw [Finset.sum_comm]
  have hrhs : ((m + 1 - k : ℕ) : ℝ) * ∑ ω' ∈ posCompFinset (m + 1) k, g ω' =
      ∑ t : Fin k, ∑ ω' ∈ posCompFinset (m + 1) k, ((ω' t - 1 : ℕ) : ℝ) * g ω' := by
    rw [Finset.mul_sum]
    have hcoef (ω' : Fin k → ℕ) (hω' : ω' ∈ posCompFinset (m + 1) k) :
        ((m + 1 - k : ℕ) : ℝ) * g ω' = ∑ t : Fin k, ((ω' t - 1 : ℕ) : ℝ) * g ω' := by
      rcases mem_posCompFinset_iff.mp hω' with ⟨hge1, hsum⟩
      rw [← Finset.sum_mul]; congr 1
      have hadd : ∑ t : Fin k, ((ω' t - 1) + 1) = ∑ t : Fin k, ω' t :=
        Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hge1 t)
      rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hadd
      have hsub1 : ∑ t : Fin k, (ω' t - 1) = m + 1 - k := by omega
      exact_mod_cast hsub1.symm
    rw [Finset.sum_congr rfl hcoef, Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfilt : ∑ ω' ∈ posCompFinset (m + 1) k, ((ω' t - 1 : ℕ) : ℝ) * g ω' =
      ∑ ω' ∈ (posCompFinset (m + 1) k).filter (fun ω' ↦ 2 ≤ ω' t),
        ((ω' t - 1 : ℕ) : ℝ) * g ω' := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω' hmem hnot ↦ ?_
    have hlt2 : ω' t < 2 := not_le.mp fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hmem, h2⟩)
    have hsub0 : ω' t - 1 = 0 := by omega
    simp [hsub0]
  rw [hfilt]
  refine Finset.sum_nbij (fun ω ↦ Function.update ω t (ω t + 1)) ?_ ?_ ?_ ?_
  · intro ω hω
    rcases mem_posCompFinset_iff.mp hω with ⟨hge1, hsum⟩
    refine Finset.mem_filter.mpr ⟨mem_posCompFinset_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · by_cases hit : i = t
      · subst hit; simp
      · simp [hit, hge1 i]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self]
      have herase :
          ∑ i ∈ (Finset.univ : Finset (Fin k)).erase t, Function.update ω t (ω t + 1) i =
            ∑ i ∈ (Finset.univ : Finset (Fin k)).erase t, ω i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [herase]
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) ω (Finset.mem_univ t)
      omega
    · have := hge1 t; simp only [Function.update_self]; omega
  · intro ω₁ _ ω₂ _ heq
    ext i
    by_cases hit : i = t
    · subst hit
      have hval := congrFun heq i
      simp only [Function.update_self] at hval; omega
    · simpa only [Function.update_of_ne hit] using congrFun heq i
  · intro ω' hω'
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hω') with ⟨hmem', h2⟩
    rcases mem_posCompFinset_iff.mp hmem' with ⟨hge1', hsum'⟩
    let ω₀ : Fin k → ℕ := Function.update ω' t (ω' t - 1)
    have hω₀_mem : ω₀ ∈ posCompFinset m k := by
      refine mem_posCompFinset_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · dsimp [ω₀]
        by_cases hit : i = t
        · subst hit; simp only [Function.update_self]; omega
        · simp [hit, hge1' i]
      · dsimp [ω₀]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self]
        have herase :
            ∑ i ∈ (Finset.univ : Finset (Fin k)).erase t, Function.update ω' t (ω' t - 1) i =
              ∑ i ∈ (Finset.univ : Finset (Fin k)).erase t, ω' i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [herase]
        have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) ω' (Finset.mem_univ t)
        omega
    refine ⟨ω₀, Finset.mem_coe.mpr hω₀_mem, ?_⟩
    dsimp [ω₀]
    rw [Function.update_self, Nat.sub_add_cancel (by omega), Function.update_idem,
      Function.update_eq_self]
  · intro ω _; simp only [Function.update_self, Nat.add_sub_cancel]

private lemma cond_arcLengthLaw_upward_mono_step {k m : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hL : 1 < L) {E : Set (Fin k → ℕ)}
    (hE : ∀ ω ∈ posCompFinset m k, ∀ t : Fin k, ω ∈ E → Function.update ω t (ω t + 1) ∈ E) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m}]).real E ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m + 1}]).real E := by
  classical
  rw [cond_arcLengthLaw_eq_map_uniformOfFinset hk hkm hL,
    cond_arcLengthLaw_eq_map_uniformOfFinset hk (by omega) hL,
    uniformOfFinset_real_apply, uniformOfFinset_real_apply]
  set Sm := posCompFinset m k
  set Sm1 := posCompFinset (m + 1) k
  let f : (Fin k → ℕ) → ℝ := fun ω ↦ if ω ∈ E then 1 else 0
  have hf_sum (s : Finset (Fin k → ℕ)) : ((s.filter (· ∈ E)).card : ℝ) = ∑ ω ∈ s, f ω := by
    simp [f, Finset.sum_boole]
  rw [hf_sum Sm, hf_sum Sm1]
  have hcard_m_pos : (0 : ℝ) < (Sm.card : ℝ) := by
    rw [(card_posCompFinset m k).trans (card_posComp hk hkm)]
    exact_mod_cast Nat.choose_pos (by omega)
  have hcard_m1_pos : (0 : ℝ) < (Sm1.card : ℝ) := by
    rw [(card_posCompFinset (m + 1) k).trans (card_posComp hk (by omega))]
    exact_mod_cast Nat.choose_pos (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_rel : (m : ℝ) * (Sm.card : ℝ) = ((m + 1 - k : ℕ) : ℝ) * (Sm1.card : ℝ) := by
    have h1 := double_count_posCompFinset hkm (fun _ ↦ (1 : ℝ))
    have hlhs : (∑ ω ∈ Sm, ∑ t : Fin k, (ω t : ℝ) * (1 : ℝ)) = (m : ℝ) * (Sm.card : ℝ) := by
      have hω_sum (ω : Fin k → ℕ) (hω : ω ∈ Sm) :
          ∑ t : Fin k, (ω t : ℝ) * (1 : ℝ) = (m : ℝ) := by
        simp only [mul_one, ← Nat.cast_sum, (mem_posCompFinset_iff.mp hω).2]
      rw [Finset.sum_congr rfl hω_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hrhs : ∑ _ω' ∈ Sm1, (1 : ℝ) = (Sm1.card : ℝ) := by simp
    change (∑ ω ∈ Sm, ∑ t : Fin k, (ω t : ℝ) * (1 : ℝ)) =
      ((m + 1 - k : ℕ) : ℝ) * ∑ _ω' ∈ Sm1, (1 : ℝ) at h1
    rwa [hlhs, hrhs] at h1
  have hmono_W : (m : ℝ) * ∑ ω ∈ Sm, f ω ≤ ((m + 1 - k : ℕ) : ℝ) * ∑ ω' ∈ Sm1, f ω' := by
    rw [← double_count_posCompFinset hkm f, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    have hsum_m : (m : ℝ) = ∑ t : Fin k, (ω t : ℝ) := by
      simp only [← Nat.cast_sum, (mem_posCompFinset_iff.mp hω).2]
    rw [hsum_m, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (ω t))
    dsimp [f]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hE ω hω t h1) h2
    · exact zero_le_one
    · exact le_rfl
  rw [div_le_div_iff₀ hcard_m_pos hcard_m1_pos]
  refine le_of_mul_le_mul_left ?_ hm_pos
  calc (m : ℝ) * ((∑ ω ∈ Sm, f ω) * (Sm1.card : ℝ))
      = ((m : ℝ) * ∑ ω ∈ Sm, f ω) * (Sm1.card : ℝ) := by ring
    _ ≤ (((m + 1 - k : ℕ) : ℝ) * ∑ ω' ∈ Sm1, f ω') * (Sm1.card : ℝ) :=
        mul_le_mul_of_nonneg_right hmono_W hcard_m1_pos.le
    _ = (∑ ω' ∈ Sm1, f ω') * (((m + 1 - k : ℕ) : ℝ) * (Sm1.card : ℝ)) := by ring
    _ = (∑ ω' ∈ Sm1, f ω') * ((m : ℝ) * (Sm.card : ℝ)) := by rw [← hcard_rel]
    _ = (m : ℝ) * ((∑ ω' ∈ Sm1, f ω') * (Sm.card : ℝ)) := by ring

private lemma sum_sq_le_sum_sq_update_succ {k : ℕ} (ω : Fin k → ℕ) (t : Fin k) :
    ∑ i : Fin k, (ω i : ℝ) ^ 2 ≤
      ∑ i : Fin k, ((Function.update ω t (ω t + 1) i : ℕ) : ℝ) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hit : i = t
  · subst hit; simp only [Function.update_self]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (ω i)) 2
  · simp [hit]

/-- One-step stochastic monotonicity of the conditional empirical second moment: for
$1 \le k \le m$, $1 < L$, and any real threshold $K$, conditioning `arcLengthLaw k L` on
$\sum_{i=1}^k \omega_i = m + 1$ dominates conditioning on $\sum_{i=1}^k \omega_i = m$ on the
upper-tail event $\{\sum_{i=1}^k \omega_i^2 \ge K\}$. -/
theorem cond_arcLengthLaw_sum_sq_ge_mono_step {k m : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hL : 1 < L) (K : ℝ) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m + 1}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} :=
  cond_arcLengthLaw_upward_mono_step hk hkm hL fun ω _ t hω ↦
    hω.trans (sum_sq_le_sum_sq_update_succ ω t)

/-- Multi-step stochastic monotonicity of the conditional empirical second moment: for
$1 \le k \le m_1 \le m_2$, $1 < L$, and any real threshold $K$,
$\mathbb{P}(\sum_{i=1}^k \omega_i^2 \ge K \mid \sum_{i=1}^k \omega_i = m_1) \le
\mathbb{P}(\sum_{i=1}^k \omega_i^2 \ge K \mid \sum_{i=1}^k \omega_i = m_2)$. -/
theorem cond_arcLengthLaw_sum_sq_ge_mono {k m₁ m₂ : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m₁)
    (hm : m₁ ≤ m₂) (hL : 1 < L) (K : ℝ) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m₁}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m₂}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (cond_arcLengthLaw_sum_sq_ge_mono_step hk (by omega) hL K)

/-- Strict-inequality one-step stochastic monotonicity of the conditional empirical second moment
on $\{\sum_{i=1}^k \omega_i^2 > K\}$. -/
theorem cond_arcLengthLaw_sum_sq_gt_mono_step {k m : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hL : 1 < L) (K : ℝ) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m}]).real
        {ω : Fin k → ℕ | K < ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m + 1}]).real
        {ω : Fin k → ℕ | K < ∑ i : Fin k, (ω i : ℝ) ^ 2} :=
  cond_arcLengthLaw_upward_mono_step hk hkm hL fun ω _ t hω ↦
    hω.trans_le (sum_sq_le_sum_sq_update_succ ω t)

/-- Strict-inequality multi-step stochastic monotonicity of the conditional empirical second
moment: for $1 \le k \le m_1 \le m_2$, $1 < L$, and any real threshold $K$,
$\mathbb{P}(\sum_{i=1}^k \omega_i^2 > K \mid \sum_{i=1}^k \omega_i = m_1) \le
\mathbb{P}(\sum_{i=1}^k \omega_i^2 > K \mid \sum_{i=1}^k \omega_i = m_2)$. -/
theorem cond_arcLengthLaw_sum_sq_gt_mono {k m₁ m₂ : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m₁)
    (hm : m₁ ≤ m₂) (hL : 1 < L) (K : ℝ) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m₁}]).real
        {ω : Fin k → ℕ | K < ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m₂}]).real
        {ω : Fin k → ℕ | K < ∑ i : Fin k, (ω i : ℝ) ^ 2} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (cond_arcLengthLaw_sum_sq_gt_mono_step hk (by omega) hL K)

/-- Natural-number specialization of one-step conditional second-moment monotonicity: for
$1 \le k \le m$, $1 < L$, and $K \in \mathbb{N}$,
$\mathbb{P}(\sum_{i=1}^k \omega_i^2 \ge K \mid \sum_{i=1}^k \omega_i = m) \le
\mathbb{P}(\sum_{i=1}^k \omega_i^2 \ge K \mid \sum_{i=1}^k \omega_i = m + 1)$. -/
theorem cond_arcLengthLaw_nat_sum_sq_ge_mono_step {k m : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hL : 1 < L) (K : ℕ) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, ω i ^ 2} ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m + 1}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, ω i ^ 2} := by
  have hset : {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, ω i ^ 2} =
      {ω : Fin k → ℕ | (K : ℝ) ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← Nat.cast_pow, ← Nat.cast_sum, Nat.cast_le]
  rw [hset]; exact cond_arcLengthLaw_sum_sq_ge_mono_step hk hkm hL (K : ℝ)

/-- Natural-number specialization of multi-step conditional second-moment monotonicity for
$1 \le k \le m_1 \le m_2$. -/
theorem cond_arcLengthLaw_nat_sum_sq_ge_mono {k m₁ m₂ : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m₁)
    (hm : m₁ ≤ m₂) (hL : 1 < L) (K : ℕ) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m₁}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, ω i ^ 2} ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = m₂}]).real
        {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, ω i ^ 2} := by
  have hset : {ω : Fin k → ℕ | K ≤ ∑ i : Fin k, ω i ^ 2} =
      {ω : Fin k → ℕ | (K : ℝ) ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← Nat.cast_pow, ← Nat.cast_sum, Nat.cast_le]
  rw [hset]; exact cond_arcLengthLaw_sum_sq_ge_mono hk hkm hm hL (K : ℝ)

/-! ### 5. Conditional Second-Moment Upper-Tail Bound -/

/-- Conditional second-moment upper-tail bound at $L = n / k$: there exists $k_0 \in \mathbb{N}$
such that for every $k \ge k_0$ and every $n \ge 2 k$,
$\mathbb{P}(\sum_{i=1}^k L_i^2 \ge 4 k (n / k)^2 \mid \sum_{i=1}^k L_i = n) \le \frac{25}{2 k}$. -/
theorem exists_cond_arcLengthLaw_sum_sq_ge_le :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃n : ℕ⦄, 2 * k ≤ n →
      ((arcLengthLaw k ((n : ℝ) / (k : ℝ)))[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real
          {ω : Fin k → ℕ | 4 * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ 2 ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤
        25 / (2 * (k : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := exists_measureReal_sum_ge_natCast_ge_two_fifths
  refine ⟨max 1 k₀, fun k hk n hnk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 k₀).trans hk
  have hk0 : k₀ ≤ k := (le_max_right 1 k₀).trans hk
  have hkn : k ≤ n := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set L : ℝ := (n : ℝ) / (k : ℝ)
  have hL2 : 2 ≤ L := (le_div_iff₀ hk_pos).mpr (by exact_mod_cast hnk)
  have hL_gt1 : 1 < L := by linarith
  set P : Measure (Fin k → ℕ) := arcLengthLaw k L
  set E : Set (Fin k → ℕ) := {ω | 4 * (k : ℝ) * L ^ 2 ≤ ∑ i : Fin k, (ω i : ℝ) ^ 2}
  let S : ℕ → Set (Fin k → ℕ) := fun m ↦ {ω | ∑ i : Fin k, ω i = m}
  have hdisj_S : Pairwise (Disjoint on fun d : ℕ ↦ S (n + d)) := fun d₁ d₂ hd ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hd (by simp only [S, Set.mem_ofPred_eq] at h1 h2; omega)
  have hdisj_SE : Pairwise (Disjoint on fun d : ℕ ↦ S (n + d) ∩ E) :=
    fun d₁ d₂ hd ↦ (hdisj_S hd).mono Set.inter_subset_left Set.inter_subset_left
  have hunion_S : (⋃ d : ℕ, S (n + d)) = {ω : Fin k → ℕ | n ≤ ∑ i : Fin k, ω i} := by
    ext ω; simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd⟩ ↦ by omega, fun h ↦ ⟨(∑ i : Fin k, ω i) - n, by omega⟩⟩
  have hstep_ennreal (d : ℕ) : P[E | S n] * P (S (n + d)) ≤ P (S (n + d) ∩ E) := by
    have hmono_real : (P[|S n]).real E ≤ (P[|S (n + d)]).real E :=
      cond_arcLengthLaw_sum_sq_ge_mono hk1 hkn (Nat.le_add_right n d) hL_gt1 (4 * (k : ℝ) * L ^ 2)
    have hmono_enn : P[E | S n] ≤ P[E | S (n + d)] :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hmono_real
    calc P[E | S n] * P (S (n + d))
        ≤ P[E | S (n + d)] * P (S (n + d)) := by gcongr
      _ = P (S (n + d) ∩ E) := ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete E P
  have hprod_enn : P[E | S n] * P {ω | n ≤ ∑ i : Fin k, ω i} ≤ P E := by
    rw [← hunion_S, measure_iUnion hdisj_S (fun _ ↦ MeasurableSet.of_discrete),
      ← ENNReal.tsum_mul_left]
    calc ∑' d : ℕ, P[E | S n] * P (S (n + d))
        ≤ ∑' d : ℕ, P (S (n + d) ∩ E) := tsum_le_tsum hstep_ennreal
      _ = P (⋃ d : ℕ, (S (n + d) ∩ E)) :=
          (measure_iUnion hdisj_SE (fun _ ↦ MeasurableSet.of_discrete)).symm
      _ ≤ P E := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
  have hprod_real : (P[|S n]).real E * P.real {ω | n ≤ ∑ i : Fin k, ω i} ≤ P.real E := by
    have h := ENNReal.toReal_mono (measure_ne_top P E) hprod_enn
    rwa [ENNReal.toReal_mul] at h
  have htail_ge : (2 / 5 : ℝ) ≤ P.real {ω | n ≤ ∑ i : Fin k, ω i} := hk₀ hk0 hnk
  have hE_le : P.real E ≤ 5 / (k : ℝ) := by
    have hset : E = {ω : Fin k → ℕ | 4 * L ^ 2 ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2} := by
      ext ω; simp only [E, Set.mem_ofPred_eq]; constructor <;> intro h
      · calc 4 * L ^ 2 = (1 / (k : ℝ)) * (4 * (k : ℝ) * L ^ 2) := by field_simp [hk_pos.ne']
          _ ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h (by positivity)
      · calc 4 * (k : ℝ) * L ^ 2 = (k : ℝ) * (4 * L ^ 2) := by ring
          _ ≤ (k : ℝ) * ((1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h hk_pos.le
          _ = ∑ i : Fin k, (ω i : ℝ) ^ 2 := by field_simp [hk_pos.ne']
    rw [hset]; exact measureReal_avg_sq_arcLength_ge_four hk1 hL_gt1.le
  have h25 : (P[|S n]).real E * (2 / 5) ≤ 5 / (k : ℝ) :=
    (mul_le_mul_of_nonneg_left htail_ge measureReal_nonneg).trans (hprod_real.trans hE_le)
  calc (P[|S n]).real E ≤ (5 / 2) * (5 / (k : ℝ)) := by linarith
    _ = 25 / (2 * (k : ℝ)) := by ring

/-- Strict conditional second-moment upper-tail bound at $L = n / k$: there exists
$k_0 \in \mathbb{N}$ such that for every $k \ge k_0$ and every $n \ge 2 k$,
$\mathbb{P}(\sum_{i=1}^k L_i^2 > 4 k (n / k)^2 \mid \sum_{i=1}^k L_i = n) \le \frac{25}{2 k}$. -/
theorem exists_cond_arcLengthLaw_sum_sq_gt_le :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃n : ℕ⦄, 2 * k ≤ n →
      ((arcLengthLaw k ((n : ℝ) / (k : ℝ)))[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real
          {ω : Fin k → ℕ | 4 * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ 2 < ∑ i : Fin k, (ω i : ℝ) ^ 2} ≤
        25 / (2 * (k : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := exists_cond_arcLengthLaw_sum_sq_ge_le
  refine ⟨k₀, fun k hk n hnk ↦ (measureReal_mono fun ω hω ↦ ?_).trans (hk₀ hk hnk)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

end Papers.arxiv_2307_09949
