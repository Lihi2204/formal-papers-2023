module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v1), https://arxiv.org/abs/2305.19777v1. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.ConcreteExamples

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Main Theorems (`Theorem 1.1`, `Theorem 1.2`, `Theorem 4.1`, and `Corollary 4.8`)

This module combines the Stage I–II construction, prime short-vector theorem, full-rank lifting,
and concrete `n = 18, 43` realizations to prove the headline results of Yael Eisenberg, Itamar Rot,
and Muli Safra, *On the Shortest Lattice Vector vs. the Shortest Basis*, `arXiv:2305.19777v1`:
- `theorem_4_1` & `theorem_4_1_dim18`: for every `1 ≤ q`, every sufficiently large dimension `n`
  admits a discrete full-rank non-standard lattice `L ≤ ℝⁿ` (`¬ IsLqStandard q L`) whose shortest
  $\ell^q$-bases all strictly exclude every shortest nonzero vector, with `n = 18` for `q = 2`
  (`Theorem 4.1`, `main.tex:478–485`);
- `corollary_4_8_fullRank`: for every `1 ≤ q` and `1 ≤ q'`, every sufficiently large dimension `n`
  admits a discrete full-rank lattice `L ≤ ℝⁿ` whose $\ell^{q'}$-minimal bases all strictly exclude
  every shortest nonzero vector (`Corollary 4.8`, `main.tex:655–668`);
- `theorem_1_1`: the `43`-dimensional Euclidean counterexample (`intro.tex:76–82`);
- `theorem_1_2_finite`, `theorem_1_2_nat`, `theorem_1_2_top`, `theorem_1_2`: full-rank lattices
  for every `1 ≤ q` and `1 ≤ p ≤ ∞` simultaneously excluding shortest nonzero vectors from every
  basis minimizing `∑ i, ‖v_i‖_q ^ p` (or `max_i ‖v_i‖_q` for `p = ∞`) (`intro.tex:91–101`).

## Main declarations

- **Section 4 headline theorems**: `theorem_4_1`, `theorem_4_1_dim18`, `corollary_4_8_fullRank`.
- **Introduction headline theorems**: `theorem_1_1`, `theorem_1_2_finite`, `theorem_1_2_nat`,
  `theorem_1_2_top`, `theorem_1_2`.

## Source correspondence

- `main.tex:478–485`:
  `theorem_4_1`, `theorem_4_1_dim18`.
- `main.tex:655–668` (`Corollary 4.8`):
  `corollary_4_8_fullRank`.
- `intro.tex:76–82`: `theorem_1_1`.
- `intro.tex:91–101`: `theorem_1_2_finite`,
  `theorem_1_2_nat`, `theorem_1_2_top`, `theorem_1_2`.
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

private lemma exists_stage_two_params {q : ℕ} (hq : 1 ≤ q) :
    ∃ (p m : ℕ) (σ : Fin (m - 1) → ℤ),
      Nat.Prime p ∧ 3 ≤ p ∧ 1 ≤ m ∧
      (∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2) ∧
      lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)) ∧
      (∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
        lqNormMod q p (fun i ↦ (σ i : ℝ)) < lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ))) ∧
      (∀ i, σ i ≠ 1 ∧ σ i ≠ -1) ∧
      ((p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq2
  · obtain ⟨P₀, hP₀⟩ := exists_short_vec_mod_prime (q := 1) le_rfl
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max P₀ 7)
    have hpP : P₀ ≤ p := (le_max_left P₀ 7).trans hp_ge
    have hp7 : 7 ≤ p := (le_max_right P₀ 7).trans hp_ge
    obtain ⟨m, σ, hm2, hσ_23, hσ_norm, hσ_min⟩ := hP₀ p hp hpP
    have hσ_box : ∀ i : Fin (m - 1), |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2 := fun i ↦ by
      have hp7R : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      rcases hσ_23 i with h | h <;> rw [h] <;> norm_num <;> linarith
    have hσ_ne_pm1 : ∀ i : Fin (m - 1), σ i ≠ 1 ∧ σ i ≠ -1 := fun i ↦ by
      rcases hσ_23 i with h | h <;> rw [h] <;> omega
    have hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1 := by
      have hp_pos : (0 : ℝ) < p := by positivity
      have hp7R : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      have hsum_eq : ∑ i : Fin (m - 1), (σ i : ℝ) = lqNormMod 1 p (fun i ↦ (σ i : ℝ)) := by
        rw [lqNormMod_eq_sum_rpow le_rfl]
        simp only [Nat.cast_one, one_div, inv_one, Real.rpow_one, pow_one]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmem : (σ i : ℝ) ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) := by
          rw [Set.mem_Icc, neg_div, ← abs_le]
          exact (hσ_box i).trans (by linarith)
        have hpos_i : (0 : ℝ) ≤ (σ i : ℝ) := by
          rcases hσ_23 i with h | h <;> rw [h] <;> norm_num
        rw [(absMod_eq_abs_iff hp_pos _).mpr hmem, abs_of_nonneg hpos_i]
      have hnorm1 : lqNormMod 1 p (fun i ↦ (σ i : ℝ)) = (p : ℝ) - 1 := by
        rw [hσ_norm]; simp
      rw [hsum_eq, hnorm1]; linarith
    exact ⟨p, m, σ, hp, by omega, by omega, hσ_box, hσ_norm, hσ_min, hσ_ne_pm1, hsum_gt_p⟩
  · have hq2' : 2 ≤ q := hq2
    obtain ⟨P₀, hP₀⟩ := exists_short_vec_mod_prime_lt_dim hq2'
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max P₀ 7)
    have hpP : P₀ ≤ p := (le_max_left P₀ 7).trans hp_ge
    have hp7 : 7 ≤ p := (le_max_right P₀ 7).trans hp_ge
    obtain ⟨m, σ, hpm, hσ_23, hσ_norm, hσ_min⟩ := hP₀ p hp hpP
    have hσ_box : ∀ i : Fin (m - 1), |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2 := fun i ↦ by
      have hp7R : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      rcases hσ_23 i with h | h <;> rw [h] <;> norm_num <;> linarith
    have hσ_ne_pm1 : ∀ i : Fin (m - 1), σ i ≠ 1 ∧ σ i ≠ -1 := fun i ↦ by
      rcases hσ_23 i with h | h <;> rw [h] <;> omega
    have hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1 := by
      have hsum_ge : 2 * ((m - 1 : ℕ) : ℝ) ≤ ∑ i : Fin (m - 1), (σ i : ℝ) := by
        calc 2 * ((m - 1 : ℕ) : ℝ) = ∑ _ : Fin (m - 1), (2 : ℝ) := by simp [mul_comm]
          _ ≤ ∑ i : Fin (m - 1), (σ i : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rcases hσ_23 i with h | h <;> rw [h] <;> norm_num
      have hpmR : (p : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hpm
      linarith
    exact ⟨p, m, σ, hp, by omega, by omega, hσ_box, hσ_norm, hσ_min, hσ_ne_pm1, hsum_gt_p⟩

private lemma exists_fullRank_no_shortest_basis_of_params {q p m : ℕ} (k : ℕ) (hq : 1 ≤ q)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {σ : Fin (m - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_min : ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
      lqNormMod q p (fun i ↦ (σ i : ℝ)) < lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) :
    ∃ (L : Submodule ℤ (Fin (m + 1 + k) → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ ¬ IsLqStandard q L ∧
      ∀ {d : ℕ} (M : Matrix (Fin (m + 1 + k)) (Fin d) ℝ),
        IsShortestBasis q M L → ∀ s : Fin d, lqSuccessiveMin q L 0 < lqNorm q (M.col s) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsum_pos : 0 < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1 := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨R, hR, hR_ball⟩ := exists_radius_amendedGridLattice hq hp hp3 hm hσ_box hσ_norm hσ_min
  let R' : ℝ := min R (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ)))
  have hR'_gt : (p : ℝ) < R' := by
    refine lt_min hR (lt_of_pow_lt_pow_left₀ q (by positivity) ?_)
    calc (p : ℝ) ^ q < (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q :=
          by linarith [pow_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2) q]
      _ = (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ))) ^ q := by
        rw [← Real.rpow_natCast (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ))) q,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hR'_le : R' ≤ R := min_le_left _ _
  have hR'_pow : R' ^ q ≤ (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q := by
    have hle := min_le_right R (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ)))
    have hpow := pow_le_pow_left₀ (hp_pos.le.trans hR'_gt.le) hle q
    rw [← Real.rpow_natCast (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ))) q,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hRp_q : 0 < R' ^ q - (p : ℝ) ^ q :=
    sub_pos.mpr (pow_lt_pow_left₀ hR'_gt hp_pos.le (by omega))
  let K : ℝ := max (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) (2 * (p : ℝ))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let B₀ : ℝ := (R' ^ q - (p : ℝ) ^ q) / (2 * (K / (p : ℝ)) ^ q)
  have hB₀_pos : 0 < B₀ := div_pos hRp_q (by positivity)
  let T₀ : ℝ := (p : ℝ) / (4 * max 2 ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)))
  have hT₀_pos : 0 < T₀ := div_pos hp_pos (by positivity)
  let ε : ℝ := min (min (min ((R' - (p : ℝ)) / 4) 1) B₀) T₀
  have hε_pos : 0 < ε :=
    lt_min (lt_min (lt_min (by linarith) zero_lt_one) hB₀_pos) hT₀_pos
  have hε_half : ε < (R' - (p : ℝ)) / 2 := by
    have : ε ≤ (R' - (p : ℝ)) / 4 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le_B₀ : ε ≤ B₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_T₀ : ε ≤ T₀ := min_le_right _ _
  have hε_bound : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R' ^ q - (p : ℝ) ^ q := by
    have h1 : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) / (p : ℝ) ≤ K / (p : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hp_pos.le
    have h2 : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q ≤ (K / (p : ℝ)) ^ q := by
      rw [← div_pow]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hnum_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1 := by
        nlinarith [show (0 : ℝ) ≤ (m - 1 : ℕ) from Nat.cast_nonneg _]
      exact pow_le_pow_left₀ (div_nonneg hnum_nn hp_pos.le) h1 q
    have h3 : ε ^ q ≤ ε := pow_le_of_le_one hε_pos.le hε_le1 (by omega)
    have h4 : (K / (p : ℝ)) ^ q * ε ≤ (R' ^ q - (p : ℝ) ^ q) / 2 := by
      have := mul_le_mul_of_nonneg_left hε_le_B₀ (by positivity : 0 ≤ (K / (p : ℝ)) ^ q)
      have hcancel : (K / (p : ℝ)) ^ q * B₀ = (R' ^ q - (p : ℝ) ^ q) / 2 := by
        dsimp [B₀]; field_simp
      linarith
    have h5 : (K / (p : ℝ)) ^ q * ε ^ q ≤ (K / (p : ℝ)) ^ q * ε :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q ≤
        (K / (p : ℝ)) ^ q * ε ^ q :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hε_pos.le q)
    linarith
  have hM_pos : 0 < max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) := by
    positivity
  have hε_tail1 : 2 * ε < (p : ℝ) / 2 := by
    have hle : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε ≤
        (p : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hε_le_T₀ hM_pos.le
      have hcancel : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * T₀ =
          (p : ℝ) / 4 := by
        dsimp [T₀]; field_simp
      linarith
    have h2m : 2 * ε ≤ max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le
    linarith
  have hε_tail2 : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε < (p : ℝ) / 2 := by
    have hle : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε ≤
        (p : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hε_le_T₀ hM_pos.le
      have hcancel : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * T₀ =
          (p : ℝ) / 4 := by
        dsimp [T₀]; field_simp
      linarith
    have h2m : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε ≤
        max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le
    linarith
  let C : ℝ := ((p : ℝ) ^ q + (2 * ε) ^ q) ^ (1 / (q : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hC_gt : lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) < C := by
    rw [lqNorm_shakenBasis_zero hq hm hε_pos.le]
    refine Real.rpow_lt_rpow (by positivity) ?_ (one_div_pos.mpr hq_pos)
    linarith [pow_lt_pow_left₀ (by linarith : ε < 2 * ε) hε_pos.le (by omega : q ≠ 0)]
  have hC_lt : C < R' := by
    let e0 : Fin 2 → ℝ := Pi.single 0 (p : ℝ)
    let e1 : Fin 2 → ℝ := Pi.single 1 (2 * ε)
    have hnorm_sum : lqNorm q (e0 + e1) = C := by
      have hpow : lqNorm q (e0 + e1) ^ q = (p : ℝ) ^ q + (2 * ε) ^ q := by
        rw [lqNorm_pow_eq_sum hq, Fin.sum_univ_two]
        simp [e0, e1, abs_of_pos hp_pos, abs_of_pos hε_pos]
      calc lqNorm q (e0 + e1)
          = (lqNorm q (e0 + e1) ^ q) ^ (1 / (q : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNorm_nonneg _ _),
              mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        _ = C := by rw [hpow]
    have htri : C ≤ (p : ℝ) + 2 * ε := by
      calc C = lqNorm q (e0 + e1) := hnorm_sum.symm
        _ ≤ lqNorm q e0 + lqNorm q e1 := lqNorm_add_le hq e0 e1
        _ = (p : ℝ) + 2 * ε := by
            rw [lqNorm_single hq, lqNorm_single hq, abs_of_pos hp_pos,
              abs_of_pos (by positivity : 0 < 2 * ε)]
    linarith
  refine ⟨fullRankShakenLattice p m k σ ε C,
    discreteTopology_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne',
    isZLattice_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne',
    not_isLqStandard_fullRankShakenLattice hq hp hp3 hm hσ_box hσ_norm hσ_ne_pm1 hR_ball hR'_gt
      hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt,
    (fullRankShakenLattice_no_shortest_basis hq hp hp3 hm hσ_box hσ_norm hσ_ne_pm1 hR_ball hR'_gt
      hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt).2⟩

/-! ## Section 4 Main Results (`Theorem 4.1` and `Corollary 4.8`) -/

/-- Theorem 4.1 (`\label{thm:Short basis vs. shortest vector}`, `main.tex:478–485`):
for every integer `1 ≤ q`, there exists `N₀ ≥ 1` such that for every dimension `n ≥ N₀`, there
exists a discrete full-rank non-standard `ℤ`-lattice `L ≤ ℝⁿ` (`IsZLattice ℝ L`,
`¬ IsLqStandard q L`) such that every shortest $\ell^q$-basis of `L` strictly excludes every
shortest nonzero vector of `L`. -/
theorem theorem_4_1 {q : ℕ} (hq : 1 ≤ q) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧ ¬ IsLqStandard q L ∧
        ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
          IsShortestBasis q M L → ∀ j : Fin k, lqSuccessiveMin q L 0 < lqNorm q (M.col j) := by
  obtain ⟨p, m, σ, hp, hp3, hm, hσ_box, hσ_norm, hσ_min, hσ_ne_pm1, hsum_gt_p⟩ :=
    exists_stage_two_params hq
  refine ⟨m + 1, by omega, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact exists_fullRank_no_shortest_basis_of_params k hq hp hp3 hm hσ_box hσ_norm hσ_min
    hσ_ne_pm1 hsum_gt_p

/-- Theorem 4.1 together with the dimension-`18` witness for `q = 2` (`main.tex:481`). -/
theorem theorem_4_1_dim18 :
    (∀ {q : ℕ}, 1 ≤ q → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧ ¬ IsLqStandard q L ∧
        ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
          IsShortestBasis q M L → ∀ j : Fin k, lqSuccessiveMin q L 0 < lqNorm q (M.col j)) ∧
      ∃ (L : Submodule ℤ (Fin 18 → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧ ¬ IsLqStandard 2 L ∧
        ∀ {k : ℕ} (M : Matrix (Fin 18) (Fin k) ℝ),
          IsShortestBasis 2 M L → ∀ j : Fin k, lqSuccessiveMin 2 L 0 < lqNorm 2 (M.col j) :=
  ⟨fun hq ↦ theorem_4_1 hq, exists_nonstandard_no_shortest_basis_dim18⟩

/-- Full-rank Corollary 4.8 (`main.tex:655–668`): for every `1 ≤ q` and `1 ≤ q'`, there exists
`N₀ ≥ 1` such that for every dimension `n ≥ N₀`, there exists a discrete full-rank `ℤ`-lattice
`L ≤ ℝⁿ` (`IsZLattice ℝ L`) whose $\ell^{q'}$-minimal bases all strictly exclude every shortest
nonzero vector of `L`. -/
theorem corollary_4_8_fullRank {q : ℕ} {q' : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧
        ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ),
          IsMinLqBasis q q' M L → ∀ j : Fin k, lqSuccessiveMin q L 0 < lqNorm q (M.col j) := by
  obtain ⟨p, m, σ, hp, hp3, hm, hσ_box, hσ_norm, hσ_min, hσ_ne_pm1, hsum_gt_p⟩ :=
    exists_stage_two_params hq
  obtain ⟨R, hR, hR_ball⟩ := exists_radius_amendedGridLattice hq hp hp3 hm hσ_box hσ_norm hσ_min
  refine ⟨m + 1, by omega, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨ε, C, -, hC_pos, hno⟩ :=
    fullRankShakenLattice_no_min_lq_basis k hq hq' hp hp3 hm hσ_box hσ_norm hσ_ne_pm1 hR hR_ball
      hsum_gt_p
  exact ⟨fullRankShakenLattice p m k σ ε C,
    discreteTopology_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne',
    isZLattice_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne',
    hno⟩

/-! ## Introduction Headline Results (`Theorem 1.1` and `Theorem 1.2`) -/

/-- Theorem 1.1 (`\label{thm:shvo}`, `intro.tex:76–82`): there exists a full-rank `ℤ`-lattice
`L ≤ ℝ^{43}` such that no basis `M` of `L` simultaneously includes a shortest nonzero lattice
vector and is a shortest $\ell^2$-basis of `L`. -/
theorem theorem_1_1 :
    ∃ (L : Submodule ℤ (Fin 43 → ℝ)) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧
      ∀ (M : Matrix (Fin 43) (Fin 43) ℝ),
        ¬ (IsShortestBasis 2 M L ∧ ∃ j : Fin 43, lqNorm 2 (M.col j) = lqSuccessiveMin 2 L 0) := by
  obtain ⟨L, hdisc, hlat, -, hno⟩ := exists_no_shortest_basis_dim43
  exact ⟨L, hdisc, hlat, fun M ⟨hM, j, hj⟩ ↦ (hno M hM j).ne hj.symm⟩

/-- Finite-exponent Theorem 1.2 (`\label{thm:main}`, `intro.tex:91–97`, for real `1 ≤ p`):
for every `1 ≤ q` and `1 ≤ p`, there exists `N₀ ≥ 1` such that for every `n ≥ N₀`, there exists a
discrete full-rank `ℤ`-lattice `L ≤ ℝⁿ` such that no basis `M` of `L` simultaneously includes a
shortest nonzero lattice vector and minimizes `∑ i, lqNorm q (M.col i) ^ p`. -/
theorem theorem_1_2_finite {q : ℕ} {p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M L →
          (∀ (M' : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M' L →
            ∑ i : Fin n, lqNorm q (M.col i) ^ p ≤ ∑ i : Fin n, lqNorm q (M'.col i) ^ p) →
          ∀ j : Fin n, lqSuccessiveMin q L 0 < lqNorm q (M.col j) := by
  obtain ⟨N₀, hN₀, hfull⟩ := corollary_4_8_fullRank hq hp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨L, hdisc, hlat, hno⟩ := hfull n hn
  refine ⟨L, hdisc, hlat, fun M hM hmin j ↦ hno M ?_ j⟩
  refine (isMinLqBasis_iff_sum_rpow_le hp_pos M L).mpr ⟨hM, fun {k'} M' hM' ↦ ?_⟩
  have hk' : k' = n :=
    hM'.card_eq_finrank.trans ((ZLattice.rank ℝ L).trans (Module.finrank_fin_fun ℝ))
  subst hk'
  exact hmin M' hM'

/-- Natural-exponent Theorem 1.2 (`\label{thm:main}`, `intro.tex:91–97`, for `1 ≤ p, q : ℕ`):
no basis `M` of `L` simultaneously includes a shortest nonzero lattice vector and minimizes
`∑ i, lqNorm q (M.col i) ^ p`. -/
theorem theorem_1_2_nat {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M L →
          (∀ (M' : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M' L →
            ∑ i : Fin n, lqNorm q (M.col i) ^ p ≤ ∑ i : Fin n, lqNorm q (M'.col i) ^ p) →
          ∀ j : Fin n, lqSuccessiveMin q L 0 < lqNorm q (M.col j) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨N₀, hN₀, hfin⟩ := theorem_1_2_finite hq hpR
  refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨L, hdisc, hlat, hno⟩ := hfin n hn
  refine ⟨L, hdisc, hlat, fun M hM hmin j ↦ hno M hM (fun M' hM' ↦ ?_) j⟩
  simpa only [Real.rpow_natCast] using hmin M' hM'

/-- `p = ∞` case of Theorem 1.2 (`\label{thm:main}`, `intro.tex:91–100`): for every `1 ≤ q`,
there exists `N₀ ≥ 1` such that for every `n ≥ N₀`, there exists a discrete full-rank `ℤ`-lattice
`L ≤ ℝⁿ` such that no basis `M` of `L` simultaneously includes a shortest nonzero vector and
minimizes `maxColLqNorm q M`. -/
theorem theorem_1_2_top {q : ℕ} (hq : 1 ≤ q) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M L →
          (∀ (M' : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M' L →
            maxColLqNorm q M ≤ maxColLqNorm q M') →
          ∀ j : Fin n, lqSuccessiveMin q L 0 < lqNorm q (M.col j) := by
  obtain ⟨N₀, hN₀, h41⟩ := theorem_4_1 hq
  refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨L, hdisc, hlat, -, hno⟩ := h41 n hn
  refine ⟨L, hdisc, hlat, fun M hM hmin j ↦ hno M ?_ j⟩
  refine (isShortestBasis_iff q M L).mpr ⟨hM, fun {k'} M' hM' ↦ ?_⟩
  have hk' : k' = n :=
    hM'.card_eq_finrank.trans ((ZLattice.rank ℝ L).trans (Module.finrank_fin_fun ℝ))
  subst hk'
  exact hmin M' hM'

/-- Unified Theorem 1.2 (`\label{thm:main}`, `intro.tex:91–101`) over `p : WithTop ℕ` (`1 ≤ p`) and
`q : ℕ` (`1 ≤ q`): for finite `p = (p₀ : ℕ)` no basis minimizes `∑ i, lqNorm q (M.col i) ^ p₀`
while containing a shortest nonzero vector, and for `p = ⊤` no basis minimizes `maxColLqNorm q M`
while containing a shortest nonzero vector. -/
theorem theorem_1_2 {q : ℕ} {p : WithTop ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M L →
          (match p with
          | (p₀ : ℕ) => ∀ (M' : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M' L →
              ∑ i : Fin n, lqNorm q (M.col i) ^ p₀ ≤ ∑ i : Fin n, lqNorm q (M'.col i) ^ p₀
          | ⊤ => ∀ (M' : Matrix (Fin n) (Fin n) ℝ), IsLatticeBasis M' L →
              maxColLqNorm q M ≤ maxColLqNorm q M') →
          ¬ (∃ j : Fin n, lqNorm q (M.col j) = lqSuccessiveMin q L 0) := by
  cases p with
  | top =>
    obtain ⟨N₀, hN₀, htop⟩ := theorem_1_2_top hq
    refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
    obtain ⟨L, hdisc, hlat, hno⟩ := htop n hn
    exact ⟨L, hdisc, hlat, fun M hM hmin ⟨j, hj⟩ ↦ (hno M hM hmin j).ne hj.symm⟩
  | coe p₀ =>
    have hp₀ : 1 ≤ p₀ := WithTop.coe_le_coe.mp hp
    obtain ⟨N₀, hN₀, hnat⟩ := theorem_1_2_nat hq hp₀
    refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
    obtain ⟨L, hdisc, hlat, hno⟩ := hnat n hn
    exact ⟨L, hdisc, hlat, fun M hM hmin ⟨j, hj⟩ ↦ (hno M hM hmin j).ne hj.symm⟩

end Papers.arxiv_2305_19777
