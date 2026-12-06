module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_05632.AdditiveEnergy
public import Papers.arxiv_2305_05632.Defs
public import Papers.arxiv_2305_05632.PowerTwoFlats
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Forcing $[k, 3 \cdot 2^{k - \ell}]$-Flats and Spectrum Density in $\mathrm{AG}(n, 2)$

This module completes Section 5 (`3power2_flats_section`) and Theorem 1.10 (`3times2power`) of
`arXiv:2305.05632v3` under standard Lean axioms, together with a concrete counterexample to the
un-asymptotic literal form of the second inequality in Theorem 1.10 (`3times2power`).

## Main declarations

* `Papers.arxiv_2305_05632.exists_subspace_parallelFlatCount_three_base`,
  `Papers.arxiv_2305_05632.exists_subspace_parallelFlatCount_three_ge`:
  pigeonhole over $2$-dimensional subspaces and iterative subspace extension preserving
  $[d, 3]$-flat counts.
* `Papers.arxiv_2305_05632.prod_three_ge_eps_mul_euler`:
  lower bound $\varepsilon_0 \phi(1/2)$ on the extension product when
  $m \le (1 - \varepsilon_0) 2^{n - \ell + 1}$.
* `Papers.arxiv_2305_05632.three_times_two_power_dyadic_interval_tendsto`,
  `Papers.arxiv_2305_05632.three_times_two_power_interval_tendsto`,
  `Papers.arxiv_2305_05632.three_times_two_power_density_liminf`,
  `Papers.arxiv_2305_05632.three_times_two_power`:
  asymptotic density $1$ of forcing sizes in $[0, 2^{n - \ell + 1}]$ for $[k, 3 \cdot 2^{k - \ell}]$
  ($2 \le \ell \le k - 1$), and the resulting asymptotic lower bound
  $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge (1 - \varepsilon) / 2^{\ell - 1}$.
* `Papers.arxiv_2305_05632.three_times_two_power_at_4_3_2`,
  `Papers.arxiv_2305_05632.three_times_two_power_counterexample`:
  explicit finite-dimension refutation showing $\rho(4; 3, 6) \le 3 / 8 < 1 / 2$ (satisfying
  $2 \le \ell \le k - 1$ and $k < n$), explaining the asymptotic `(1 - ε)` repair in
  `three_times_two_power_density_liminf`.

## Source correspondence

* Theorem 1.10 (`3times2power`, `main.tex`, lines 221–223, 643–645,
  692–720): `three_times_two_power_interval_tendsto`, `three_times_two_power_density_liminf`,
  `three_times_two_power`, `three_times_two_power_counterexample`.

## Formalization Notes

* Theorem 1.10 (`3times2power`, `main.tex`, lines 221–223, 643–645):
  the paper states without asymptotic quantifiers that
  $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge 1 / 2^{\ell - 1}$ for $2 \le \ell \le k - 1$, whereas at
  $(n, k, \ell) = (4, 3, 2)$ one has $\rho(4; 3, 6) \le 6 / 16 = 3 / 8 < 1 / 2$
  (`three_times_two_power_counterexample`). Repaired to the asymptotic bound
  $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge (1 - \varepsilon) / 2^{\ell - 1}$ for every
  $\varepsilon > 0$ and sufficiently large $n$ (`three_times_two_power_density_liminf`).
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### $2$-Subspace Pigeonhole and Iterative Subspace Extension for $t_0 = 3$ -/

private theorem qBinom_two_two_le_two_pow (n : ℕ) :
    6 * ((qBinom (2 : ℕ) n 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
  by_cases hn : 2 ≤ n
  · rw [qBinom_natCast, Nat.cast_ofNat,
      qBinom_eq_prod_div_prod (by norm_num : (1 : ℝ) < 2) hn]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.sub_zero,
      zero_add, pow_one]
    have hpow : (2 : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) = (2 : ℝ) ^ (2 * n) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc (2 : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1))
          = (2 : ℝ) ^ n * ((2 : ℝ) * (2 : ℝ) ^ (n - 1)) := by ring
        _ = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [h1]
        _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
    have hsub1 : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have hmul : ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ (n - 1) - 1) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) :=
      mul_le_mul (by linarith) (by linarith) (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        linarith) (by positivity)
    have hden : ((2 : ℝ) - 1) * ((2 : ℝ) ^ (1 + 1) - 1) = 3 := by norm_num
    rw [hden]
    linarith
  · rw [qBinom_eq_zero_of_lt _ (by omega : n < 2), Nat.cast_zero, mul_zero]
    positivity

/-- Base step for $d = 2$ ($t_0 = 3$): by averaging over all $\binom{n}{2}_2 \le 2^{2n} / 6$
subspaces of dimension $2$, some $2$-dimensional subspace $L_2 \le \mathbb{F}_2^n$ satisfies
$F_{2, 3}(S; L_2) \ge 6 F_{2, 3}(S) / 2^{2n}$. -/
theorem exists_subspace_parallelFlatCount_three_base {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ZMod 2)) :
    ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) L = 2 ∧
      6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n) ≤ (parallelFlatCount L 3 S : ℝ) := by
  classical
  let dirs := Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
    Module.finrank (ZMod 2) W = 2)
  have hdirs_card : dirs.card = qBinom (2 : ℕ) n 2 := by
    simpa [dirs, ZMod.card, Module.finrank_fin_fun] using
      (Submodule.card_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) 2)
  have hdirs_pos : 0 < dirs.card := by
    rw [hdirs_card]
    exact Nat.qBinom_pos 2 hn
  have hsum : ∑ W ∈ dirs, (parallelFlatCount W 3 S : ℝ) = (flatCount 2 3 S : ℝ) := by
    exact_mod_cast sum_parallelFlatCount_eq_flatCount 2 3 S
  have hle_avg : (dirs.card : ℝ) * (6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      (flatCount 2 3 S : ℝ) := by
    have hq : 6 * (dirs.card : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      rw [hdirs_card]
      exact qBinom_two_two_le_two_pow n
    have hfrac : 6 * (dirs.card : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n))).mpr hq
    calc (dirs.card : ℝ) * (6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n))
        = (6 * (dirs.card : ℝ) / (2 : ℝ) ^ (2 * n)) * (flatCount 2 3 S : ℝ) := by ring
      _ ≤ 1 * (flatCount 2 3 S : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
      _ = (flatCount 2 3 S : ℝ) := one_mul _
  by_contra hall
  push Not at hall
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hdirs_pos)
    (fun W hW ↦ hall W (Finset.mem_filter.mp hW).2)
  rw [Finset.sum_const, nsmul_eq_mul, hsum] at hlt
  linarith

/-- Iterative subspace extension for $t_0 = 3$: for $2 \le d \le n$ and $|S| \le 2^{n - d + 1}$,
there exists a $d$-dimensional subspace $L \le \mathbb{F}_2^n$ with
$F_{d, 3}(S; L) \ge \frac{6 F_{2, 3}(S)}{2^{2n}} \prod_{j = 0}^{d - 3}
\frac{2^{n - 2 - j} - |S|}{2^{n - 2 - j}}$. -/
theorem exists_subspace_parallelFlatCount_three_ge {n : ℕ} :
    ∀ {d : ℕ}, 2 ≤ d → d ≤ n → ∀ {S : Finset (Fin n → ZMod 2)},
      S.card ≤ 2 ^ (n - d + 1) →
      ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) L = d ∧
        (6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n)) *
          ∏ j ∈ Finset.range (d - 2),
            (((2 : ℝ) ^ (n - 2 - j) - (S.card : ℝ)) / (2 : ℝ) ^ (n - 2 - j)) ≤
          (parallelFlatCount L 3 S : ℝ)
  | 0, hd, _, _, _ => by omega
  | 1, hd, _, _, _ => by omega
  | 2, _, hdn, S, _ => by
      obtain ⟨L, hLdim, hLbound⟩ := exists_subspace_parallelFlatCount_three_base hdn S
      refine ⟨L, hLdim, ?_⟩
      simpa using hLbound
  | d + 3, _, hdn, S, hm => by
      have hm_prev : S.card ≤ 2 ^ (n - (d + 2) + 1) :=
        hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨L, hLdim, hLbound⟩ :=
        exists_subspace_parallelFlatCount_three_ge (d := d + 2) (by omega) (by omega) hm_prev
      have hm_step : S.card ≤ 2 ^ (n - (d + 2)) := by
        rwa [← show n - (d + 3) + 1 = n - (d + 2) by omega]
      obtain ⟨L', _, hL'dim, hstep⟩ :=
        exists_subspace_parallelFlatCount_step (by omega : 1 ≤ 3) (by omega : d + 2 < n)
          L hLdim S hm_step
      refine ⟨L', hL'dim, ?_⟩
      rw [show (d + 3) - 2 = (d + 2 - 2) + 1 by omega, Finset.prod_range_succ, ← mul_assoc,
        show d + 2 - 2 = d by omega, show n - 2 - d = n - (d + 2) by omega]
      have hfac_nonneg :
          0 ≤ ((2 : ℝ) ^ (n - (d + 2)) - (S.card : ℝ)) / (2 : ℝ) ^ (n - (d + 2)) := by
        have : (S.card : ℝ) ≤ (2 : ℝ) ^ (n - (d + 2)) := by exact_mod_cast hm_step
        exact div_nonneg (by linarith) (by positivity)
      calc (6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n)) *
            (∏ j ∈ Finset.range d,
              (((2 : ℝ) ^ (n - 2 - j) - (S.card : ℝ)) / (2 : ℝ) ^ (n - 2 - j))) *
            (((2 : ℝ) ^ (n - (d + 2)) - (S.card : ℝ)) / (2 : ℝ) ^ (n - (d + 2)))
          ≤ (parallelFlatCount L 3 S : ℝ) *
            (((2 : ℝ) ^ (n - (d + 2)) - (S.card : ℝ)) / (2 : ℝ) ^ (n - (d + 2))) :=
            mul_le_mul_of_nonneg_right hLbound hfac_nonneg
        _ = ((parallelFlatCount L 3 S : ℝ) * ((2 : ℝ) ^ (n - (d + 2)) - (S.card : ℝ))) /
            (2 : ℝ) ^ (n - (d + 2)) := (mul_div_assoc _ _ _).symm
        _ ≤ (parallelFlatCount L' 3 S : ℝ) := hstep

/-- Lower bound $\varepsilon_0 \phi(1/2)$ on the product
$\prod_{j = 0}^{\ell - 3} \frac{2^{n - 2 - j} - m}{2^{n - 2 - j}}$ when $2 \le \ell \le n$,
$0 < \varepsilon_0 \le 1$, and $m \le (1 - \varepsilon_0) 2^{n - \ell + 1}$. -/
theorem prod_three_ge_eps_mul_euler {n ℓ m : ℕ} {ε₀ : ℝ} (hℓ : 2 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hm : (m : ℝ) ≤ (1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) :
    ε₀ * eulerFunction (1 / 2 : ℝ) ≤
      ∏ j ∈ Finset.range (ℓ - 2),
        (((2 : ℝ) ^ (n - 2 - j) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - j)) := by
  have hphi_pos : 0 < eulerFunction (1 / 2 : ℝ) := eulerFunction_half_pos
  rcases eq_or_lt_of_le hℓ with rfl | hℓ3
  · simp only [Nat.sub_self, Finset.range_zero, Finset.prod_empty]
    have hphi_le1 : eulerFunction (1 / 2 : ℝ) ≤ 1 := by
      simpa using eulerFunction_half_le_prod 0
    calc ε₀ * eulerFunction (1 / 2 : ℝ)
        ≤ 1 * 1 := mul_le_mul hε1 hphi_le1 hphi_pos.le zero_le_one
      _ = 1 := one_mul 1
  · rw [show ℓ - 2 = (ℓ - 3) + 1 by omega, Finset.prod_range_succ]
    have hlast : ε₀ ≤
        ((2 : ℝ) ^ (n - 2 - (ℓ - 3)) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - (ℓ - 3)) := by
      rw [show n - 2 - (ℓ - 3) = n - ℓ + 1 by omega,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1))]
      linarith
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ (n - ℓ + 1) := by
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) by positivity]
    have hinit : ∏ j ∈ Finset.range (ℓ - 3), (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤
        ∏ j ∈ Finset.range (ℓ - 3),
          (((2 : ℝ) ^ (n - 2 - j) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - j)) := by
      have hrev : ∏ j ∈ Finset.range (ℓ - 3), (1 - (1 / 2 : ℝ) ^ (j + 1)) =
          ∏ j ∈ Finset.range (ℓ - 3), (1 - (1 / 2 : ℝ) ^ ((ℓ - 3) - j)) := by
        refine Finset.prod_bij (fun j _ ↦ (ℓ - 3) - 1 - j) (fun j hj ↦ ?_)
            (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_range] at hj ⊢; omega
        · rw [Finset.mem_range] at hj₁ hj₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨(ℓ - 3) - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · rw [Finset.mem_range] at hj
          rw [show (ℓ - 3) - ((ℓ - 3) - 1 - j) = j + 1 by omega]
      rw [hrev]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j hj ↦ ?_)
      · exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
      · rw [Finset.mem_range] at hj
        have hsub : ((2 : ℝ) ^ (n - 2 - j) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - j) =
            1 - (m : ℝ) / (2 : ℝ) ^ (n - 2 - j) := by
          rw [sub_div, div_self (by positivity)]
        rw [hsub]
        have hratio : (m : ℝ) / (2 : ℝ) ^ (n - 2 - j) ≤ (1 / 2 : ℝ) ^ ((ℓ - 3) - j) := by
          rw [show n - 2 - j = (n - ℓ + 1) + ((ℓ - 3) - j) by omega, pow_add, one_div, inv_pow,
            ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ((ℓ - 3) - j) by positivity]
        linarith
    have hphi_le := eulerFunction_half_le_prod (ℓ - 3)
    calc ε₀ * eulerFunction (1 / 2 : ℝ)
        ≤ ε₀ * ∏ j ∈ Finset.range (ℓ - 3), (1 - (1 / 2 : ℝ) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hphi_le hε0.le
      _ = (∏ j ∈ Finset.range (ℓ - 3), (1 - (1 / 2 : ℝ) ^ (j + 1))) * ε₀ := mul_comm _ _
      _ ≤ (∏ j ∈ Finset.range (ℓ - 3),
            (((2 : ℝ) ^ (n - 2 - j) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - j))) *
          (((2 : ℝ) ^ (n - 2 - (ℓ - 3)) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - (ℓ - 3))) :=
          mul_le_mul hinit hlast hε0.le ((hphi_pos.le.trans hphi_le).trans hinit)

/-! ### Dyadic Residue Counting and Forcing Criterion -/

private theorem card_filter_leastAbsResidue_lt_dyadic {t b r : ℕ} (hbt : b ≤ t) :
    ((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter
      (fun m : ℕ ↦ leastAbsResidue (2 ^ b) (m : ℤ) < r)).card ≤
      2 ^ (t - b) * (2 * r) := by
  let d : ℕ := 2 ^ b
  have hd_pos : 0 < d := Nat.one_le_two_pow
  let R : Finset ℕ := (Finset.range d).filter (fun v ↦ min v (d - v) < r)
  have hR_le : R.card ≤ 2 * r := by
    have hsub : R ⊆ Finset.range r ∪ Finset.Ico (d - r) d := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_range] at hv
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases min_lt_iff.mp hv.2 with h1 | h2
      · exact .inl h1
      · exact .inr ⟨by omega, hv.1⟩
    calc R.card ≤ (Finset.range r ∪ Finset.Ico (d - r) d).card := Finset.card_le_card hsub
      _ ≤ (Finset.range r).card + (Finset.Ico (d - r) d).card := Finset.card_union_le _ _
      _ = r + (d - (d - r)) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ r + r := by omega
      _ = 2 * r := by ring
  have hpow_eq : 2 ^ t = 2 ^ (t - b) * d := by
    dsimp [d]
    rw [← pow_add, Nat.sub_add_cancel hbt]
  have hsurj :
      Set.SurjOn (fun p : ℕ × ℕ ↦ 2 ^ t + (p.1 * d + p.2))
        ↑(Finset.range (2 ^ (t - b)) ×ˢ R)
        ↑((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter
          (fun m : ℕ ↦ leastAbsResidue d (m : ℤ) < r)) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm_lo, hm_hi⟩, hm_res⟩
    let k : ℕ := m - 2 ^ t
    have hk_lt : k < 2 ^ (t - b) * d := by
      rw [← hpow_eq]
      have h2t : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ']; ring
      omega
    let q : ℕ := k / d
    let v : ℕ := k % d
    have hq_lt : q < 2 ^ (t - b) := by
      dsimp [q]
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hv_lt : v < d := Nat.mod_lt k hd_pos
    have hk_eq : q * d + v = k := by
      dsimp [q, v]
      rw [mul_comm, Nat.div_add_mod]
    have hm_eq : 2 ^ t + (q * d + v) = m := by rw [hk_eq]; dsimp [k]; omega
    have hmod_eq : (m : ℤ).emod d = (v : ℤ) := by
      have hmZ : (m : ℤ) = (v : ℤ) + (d : ℤ) * ((2 ^ (t - b) + q : ℕ) : ℤ) := by
        have hmN : m = v + d * (2 ^ (t - b) + q) := by
          calc m = 2 ^ t + (q * d + v) := hm_eq.symm
            _ = 2 ^ (t - b) * d + (q * d + v) := by rw [hpow_eq]
            _ = v + d * (2 ^ (t - b) + q) := by ring
        exact_mod_cast hmN
      change (m : ℤ) % (d : ℤ) = (v : ℤ)
      rw [hmZ, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg v) (by exact_mod_cast hv_lt)
    have hres_eq : leastAbsResidue d (m : ℤ) = min v (d - v) := by
      rw [leastAbsResidue_def]
      split_ifs with hd
      · exact absurd hd hd_pos.ne'
      · rw [hmod_eq, Int.toNat_natCast]
    refine ⟨(q, v), ?_, hm_eq⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    refine ⟨hq_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, ?_⟩⟩
    rwa [← hres_eq]
  calc ((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter
          (fun m : ℕ ↦ leastAbsResidue d (m : ℤ) < r)).card
      ≤ (Finset.range (2 ^ (t - b)) ×ˢ R).card := Finset.card_le_card_of_surjOn _ hsurj
    _ = 2 ^ (t - b) * R.card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ 2 ^ (t - b) * (2 * r) := Nat.mul_le_mul_left _ hR_le

private theorem three_times_two_power_forcing_of_energy
    {n k ℓ m₀ m : ℕ} {ε₀ : ℝ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) (hkn : k ≤ n)
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hm₀ : m₀ ≤ m) (hm_lo_real : 2 ≤ m)
    (hm_hi : (m : ℝ) ≤ (1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1))
    (henergy :
      let δ : ℝ := 1 / (2 : ℝ) ^ (k - ℓ - 1)
      let α : ℝ := 1 - δ / 4
      let ε₁ : ℝ := δ / 8
      ∀ {n' k' : ℕ}, 1 ≤ k' → k' < n' →
        ∀ S : Finset (Fin n' → ZMod 2),
          m₀ ≤ S.card → 2 ^ k' ≤ S.card → S.card ≤ 2 ^ (k' + 1) →
          (2 : ℝ) ^ (α * (k' : ℝ)) ≤
            (leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (k' : ℝ))) S.card : ℝ) →
          (Finset.addEnergy S S : ℝ) ≤
            (S.card : ℝ) ^ 3 - (S.card : ℝ) ^ (2 + α - ε₁))
    (hres :
      let δ : ℝ := 1 / (2 : ℝ) ^ (k - ℓ - 1)
      let α : ℝ := 1 - δ / 4
      let ε₁ : ℝ := δ / 8
      let t : ℕ := Nat.log 2 m
      (2 : ℝ) ^ (α * (t : ℝ)) ≤
        (leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (t : ℝ))) (m : ℤ) : ℝ))
    (hm_pow :
      let δ : ℝ := 1 / (2 : ℝ) ^ (k - ℓ - 1)
      let A₀ : ℝ :=
        (5 / 2 : ℝ) * (2 : ℝ) ^ (-((ℓ : ℝ) * (1 - δ))) / (ε₀ * eulerFunction (1 / 2 : ℝ))
      A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) ≤ (m : ℝ) ^ (3 - (3 / 8 : ℝ) * δ)) :
    IsForcing (ZMod 2) n m k (3 * 2 ^ (k - ℓ)) := by
  let δ : ℝ := 1 / (2 : ℝ) ^ (k - ℓ - 1)
  let α : ℝ := 1 - δ / 4
  let ε₁ : ℝ := δ / 8
  let t : ℕ := Nat.log 2 m
  let A₀ : ℝ :=
    (5 / 2 : ℝ) * (2 : ℝ) ^ (-((ℓ : ℝ) * (1 - δ))) / (ε₀ * eulerFunction (1 / 2 : ℝ))
  have hphi_pos : 0 < eulerFunction (1 / 2 : ℝ) := eulerFunction_half_pos
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have ht_zero : t = 0 := by omega
    have hlt : m < 2 ^ (0 + 1) := ht_zero ▸ Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    omega
  have h2t_le : 2 ^ t ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt_2t1 : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
  have hm_le_2pow : m ≤ 2 ^ (n - ℓ + 1) := by
    exact_mod_cast (show (m : ℝ) ≤ (2 : ℝ) ^ (n - ℓ + 1) by
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) by positivity])
  have hm_lt_2pow : (m : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) := by positivity
    nlinarith
  have hm_lt_nat : m < 2 ^ (n - ℓ + 1) := by exact_mod_cast hm_lt_2pow
  have ht_lt_n : t < n := by
    have hpow : 2 ^ t < 2 ^ (n - ℓ + 1) := h2t_le.trans_lt hm_lt_nat
    have ht_lt : t < n - ℓ + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
    omega
  rw [isForcing_iff]
  intro S hScard
  obtain ⟨L, hLdim, hLbound⟩ :=
    exists_subspace_parallelFlatCount_three_ge (d := ℓ) hℓ (by omega : ℓ ≤ n)
      (hScard.symm ▸ hm_le_2pow)
  rw [hScard] at hLbound
  have hE_le := henergy ht_pos ht_lt_n S (hScard.symm ▸ hm₀) (hScard.symm ▸ h2t_le)
    (hScard.symm ▸ hm_lt_2t1.le) (by simpa [hScard] using hres)
  rw [hScard] at hE_le
  have hF23_eq : 6 * (flatCount 2 3 S : ℝ) + (Finset.addEnergy S S : ℝ) = (m : ℝ) ^ 3 := by
    have hnat : 6 * flatCount 2 3 S + Finset.addEnergy S S = m ^ 3 := by
      simpa [hScard] using six_mul_flatCount_two_three_add_addEnergy S
    exact_mod_cast hnat
  have hexp_eq : 2 + α - ε₁ = 3 - (3 / 8 : ℝ) * δ := by dsimp [α, ε₁]; ring
  have h6F_ge : A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) ≤ 6 * (flatCount 2 3 S : ℝ) := by
    rw [hexp_eq] at hE_le
    linarith
  have hprod_ge := prod_three_ge_eps_mul_euler hℓ (by omega : ℓ ≤ n) hε0 hε1 hm_hi
  have hpar_ge :
      (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) ≤
        (parallelFlatCount L 3 S : ℝ) := by
    have hdiv_ge :
        (A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ))) / (2 : ℝ) ^ (2 * n) ≤
          6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n) :=
      div_le_div_of_nonneg_right h6F_ge (by positivity)
    have hmul_ge :
        ((A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ))) / (2 : ℝ) ^ (2 * n)) *
            (ε₀ * eulerFunction (1 / 2 : ℝ)) ≤
          (6 * (flatCount 2 3 S : ℝ) / (2 : ℝ) ^ (2 * n)) *
            ∏ j ∈ Finset.range (ℓ - 2),
              (((2 : ℝ) ^ (n - 2 - j) - (m : ℝ)) / (2 : ℝ) ^ (n - 2 - j)) :=
      mul_le_mul hdiv_ge hprod_ge (by positivity) (by positivity)
    have hA_eq :
        ((A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ))) / (2 : ℝ) ^ (2 * n)) *
            (ε₀ * eulerFunction (1 / 2 : ℝ)) =
          (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) := by
      dsimp [A₀]
      have hpow_alg :
          (2 : ℝ) ^ (-((ℓ : ℝ) * (1 - δ))) * (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) / (2 : ℝ) ^ (2 * n) =
            (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - δ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * n), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
          ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
        congr 1
        rw [Nat.cast_sub (by omega : ℓ ≤ n), Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hcoef : ε₀ * eulerFunction (1 / 2 : ℝ) ≠ 0 :=
        mul_ne_zero hε0.ne' hphi_pos.ne'
      calc ((5 / 2 : ℝ) * (2 : ℝ) ^ (-((ℓ : ℝ) * (1 - δ))) /
              (ε₀ * eulerFunction (1 / 2 : ℝ)) *
              (2 : ℝ) ^ ((n : ℝ) * (3 - δ))) / (2 : ℝ) ^ (2 * n) *
              (ε₀ * eulerFunction (1 / 2 : ℝ))
          = (5 / 2 : ℝ) * ((2 : ℝ) ^ (-((ℓ : ℝ) * (1 - δ))) *
              (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) / (2 : ℝ) ^ (2 * n)) *
              ((ε₀ * eulerFunction (1 / 2 : ℝ)) / (ε₀ * eulerFunction (1 / 2 : ℝ))) := by ring
        _ = (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - δ)) * 1 := by
            rw [hpow_alg, div_self hcoef]
        _ = (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) := by
            rw [mul_one]
    exact hA_eq.symm.le.trans (hmul_ge.trans hLbound)
  have hforce : IsForcing (ZMod 2) (n - ℓ) (parallelFlatCount L 3 S) (k - ℓ) (2 ^ (k - ℓ)) :=
    order2 (k := k - ℓ) (n := n - ℓ) (by omega) (by omega) hpar_ge
  exact exists_kFlat_of_parallelFlatCount_forcing L hLdim (by omega) S hforce

/-! ### Asymptotic Density for $[k, 3 \cdot 2^{k - \ell}]$ (Theorem `3times2power`) -/

private theorem tendsto_two_pow_neg_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(c * (n : ℝ)))) Filter.atTop (nhds 0) := by
  have hr : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).congr fun n ↦ ?_
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  congr 1; ring

private theorem dist_div_one_eq {g b n : ℕ} (hgn : g ≤ n) (hsum : g + b = n) (hn : 0 < n) :
    dist ((g : ℝ) / (n : ℝ)) 1 = (b : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgnR : (g : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgn
  have hsumR : (g : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  rw [Real.dist_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_one hn_pos]; exact hgnR)]
  field_simp [hn_pos.ne']
  linarith

/-- Dyadic-interval form of Theorem `3times2power`: for $2 \le \ell \le k - 1$, the density of
forcing sizes $m \in [0, 2^{n - \ell + 1}]$ for $[k, 3 \cdot 2^{k - \ell}]$ tends to $1$ as
$n \to \infty$. -/
theorem three_times_two_power_dyadic_interval_tendsto {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ)) ∩
            Finset.Icc 0 (2 ^ (n - ℓ + 1))).card : ℝ) /
          ((Finset.Icc 0 (2 ^ (n - ℓ + 1))).card : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro η hη
  let η' : ℝ := min (1 / 2) η
  have hη'_pos : 0 < η' := lt_min (by norm_num) hη
  have hη'_le_half : η' ≤ 1 / 2 := min_le_left _ _
  have hη'_le : η' ≤ η := min_le_right _ _
  let δ : ℝ := 1 / (2 : ℝ) ^ (k - ℓ - 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  let α : ℝ := 1 - δ / 4
  let ε₁ : ℝ := δ / 8
  have hα1 : 1 / 2 ≤ α := by dsimp [α]; linarith
  have hα2 : α < 1 := by dsimp [α]; linarith
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hαε₁ : α + ε₁ < 1 := by dsimp [α, ε₁]; linarith
  have hαε₁_pos : 0 < α + ε₁ := by linarith
  let ε₀ : ℝ := η' / 8
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀_le : ε₀ ≤ 1 := by dsimp [ε₀]; linarith
  let A₀ : ℝ :=
    (5 / 2 : ℝ) * (2 : ℝ) ^ (-((ℓ : ℝ) * (1 - δ))) / (ε₀ * eulerFunction (1 / 2 : ℝ))
  have hphi_pos : 0 < eulerFunction (1 / 2 : ℝ) := eulerFunction_half_pos
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  let μ : ℝ := ((3 - δ) / (3 - (3 / 8 : ℝ) * δ) + 1) / 2
  have hden_pos : 0 < 3 - (3 / 8 : ℝ) * δ := by linarith
  have hnum_pos : 0 < 3 - δ := by linarith
  have hfrac_lt1 : (3 - δ) / (3 - (3 / 8 : ℝ) * δ) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  have hfrac_pos : 0 < (3 - δ) / (3 - (3 / 8 : ℝ) * δ) := div_pos hnum_pos hden_pos
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hμ_lt1 : μ < 1 := by dsimp [μ]; linarith
  have hfrac_lt_μ : (3 - δ) / (3 - (3 / 8 : ℝ) * δ) < μ := by dsimp [μ]; linarith
  let cA : ℝ := μ * (3 - (3 / 8 : ℝ) * δ) - (3 - δ)
  have hcA_pos : 0 < cA := by
    have hmul : 3 - δ < μ * (3 - (3 / 8 : ℝ) * δ) :=
      (div_lt_iff₀ hden_pos).mp hfrac_lt_μ
    dsimp [cA]; linarith
  obtain ⟨m₀, hm₀_pos, henergy⟩ := energybound hα1 hα2 hε₁ hαε₁
  have hlim_t : Filter.Tendsto
      (fun t : ℕ ↦ 2 * (2 : ℝ) ^ (-(ε₁ * (t : ℝ))) + 2 * (2 : ℝ) ^ (-((α + ε₁) * (t : ℝ))))
      Filter.atTop (nhds 0) := by
    have ht1 := (tendsto_two_pow_neg_mul hε₁).const_mul (2 : ℝ)
    have ht2 := (tendsto_two_pow_neg_mul hαε₁_pos).const_mul (2 : ℝ)
    simpa using ht1.add ht2
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_t) (η' / 8) (by positivity)
  let t_min : ℕ := max 1 T₁
  have hlim_μ : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(μ * (n : ℝ))))
      Filter.atTop (nhds 0) := tendsto_two_pow_neg_mul hμ_pos
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_μ) (1 / max (m₀ : ℝ) 2) (by positivity)
  have hlim_cA : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(cA * (n : ℝ))))
      Filter.atTop (nhds 0) := tendsto_two_pow_neg_mul hcA_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_cA) (1 / A₀) (by positivity)
  have h1m_pos : 0 < 1 - μ := by linarith
  have hlim_tail : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (-((1 - μ) * (n : ℝ))) * (2 : ℝ) ^ (ℓ - 1) +
        (2 : ℝ) ^ (-(((n - ℓ + 1 : ℕ) : ℝ))))
      Filter.atTop (nhds 0) := by
    have ha := (tendsto_two_pow_neg_mul h1m_pos).mul_const ((2 : ℝ) ^ (ℓ - 1))
    have hb0 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ)))) Filter.atTop (nhds 0) := by
      simpa using tendsto_two_pow_neg_mul (by norm_num : (0 : ℝ) < 1)
    have hb : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(((n - ℓ + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((mul_zero ((2 : ℝ) ^ (ℓ - 1))) ▸ hb0.const_mul ((2 : ℝ) ^ (ℓ - 1)))
      rw [← Real.rpow_natCast (2 : ℝ) (ℓ - 1), ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      have hle : (n : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) + ((n - ℓ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ ℓ - 1 + (n - ℓ + 1))
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hle])
    simpa using ha.add hb
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hlim_tail) (η' / 8) (by positivity)
  let N₄ : ℕ := Nat.ceil (((t_min : ℝ) + 1) / μ)
  let N : ℕ := max (max k N₁) (max (max N₂ N₃) N₄)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := ((le_max_left k N₁).trans (le_max_left _ _)).trans hn
  have hn1 : N₁ ≤ n := ((le_max_right k N₁).trans (le_max_left _ _)).trans hn
  have hn2 : N₂ ≤ n :=
    (((le_max_left N₂ N₃).trans (le_max_left _ N₄)).trans (le_max_right _ _)).trans hn
  have hn3 : N₃ ≤ n :=
    (((le_max_right N₂ N₃).trans (le_max_left _ N₄)).trans (le_max_right _ _)).trans hn
  have hn4 : N₄ ≤ n := ((le_max_right _ N₄).trans (le_max_right _ _)).trans hn
  have hm_thresh : max (m₀ : ℝ) 2 ≤ (2 : ℝ) ^ (μ * (n : ℝ)) := by
    have hdist := hN₁ n hn1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    have hle := hdist.le
    rw [Real.rpow_neg (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hle
    exact hle
  have hA₀_thresh : A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) ≤
      ((2 : ℝ) ^ (μ * (n : ℝ))) ^ (3 - (3 / 8 : ℝ) * δ) := by
    have hdist := hN₂ n hn2
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    have hle := hdist.le
    rw [Real.rpow_neg (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * (3 - δ)))
    have hpow_eq : (2 : ℝ) ^ (cA * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) =
        ((2 : ℝ) ^ (μ * (n : ℝ))) ^ (3 - (3 / 8 : ℝ) * δ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp [cA]; ring
    rwa [hpow_eq] at hmul
  have htail_bound : (2 : ℝ) ^ (μ * (n : ℝ)) + 1 ≤ (η' / 4) * (2 : ℝ) ^ (n - ℓ + 1) ∧
      (1 : ℝ) ≤ (η' / 8) * (2 : ℝ) ^ (n - ℓ + 1) := by
    have hdist := hN₃ n hn3
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    have h1 : (2 : ℝ) ^ (-((1 - μ) * (n : ℝ))) * (2 : ℝ) ^ (ℓ - 1) ≤ η' / 8 := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(((n - ℓ + 1 : ℕ) : ℝ))) := by positivity
      linarith only [hdist, hpos2]
    have h2 : (2 : ℝ) ^ (-(((n - ℓ + 1 : ℕ) : ℝ))) ≤ η' / 8 := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (-((1 - μ) * (n : ℝ))) * (2 : ℝ) ^ (ℓ - 1) := by positivity
      linarith only [hdist, hpos1]
    have hpow1 : (2 : ℝ) ^ (μ * (n : ℝ)) =
        (2 : ℝ) ^ (-((1 - μ) * (n : ℝ))) * (2 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ (n - ℓ + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (ℓ - 1), ← Real.rpow_natCast (2 : ℝ) (n - ℓ + 1),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_add, Nat.cast_sub (by omega : ℓ ≤ n),
        Nat.cast_one]
      ring
    have hpow2 : (1 : ℝ) = (2 : ℝ) ^ (-(((n - ℓ + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (n - ℓ + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - ℓ + 1), ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
        neg_add_cancel, Real.rpow_zero]
    have hpart1 : (2 : ℝ) ^ (μ * (n : ℝ)) ≤ (η' / 8) * (2 : ℝ) ^ (n - ℓ + 1) := by
      rw [hpow1]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpart2 : (1 : ℝ) ≤ (η' / 8) * (2 : ℝ) ^ (n - ℓ + 1) := by
      rw [hpow2]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact ⟨by linarith only [hpart1, hpart2], hpart2⟩
  have ht_min_bound : (t_min : ℝ) + 1 ≤ μ * (n : ℝ) := by
    have hceil : ((t_min : ℝ) + 1) / μ ≤ (N₄ : ℝ) := Nat.le_ceil _
    have hnR : (N₄ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hmul := (div_le_iff₀ hμ_pos).mp (hceil.trans hnR)
    linarith only [hmul]
  let I : Finset ℕ := Finset.Icc 0 (2 ^ (n - ℓ + 1))
  let Good : Finset ℕ := forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ)) ∩ I
  let Bad : Finset ℕ := I \ Good
  let B₁ : Finset ℕ := Finset.Icc 0 (Nat.floor ((2 : ℝ) ^ (μ * (n : ℝ))))
  let B₂ : Finset ℕ :=
    Finset.Ioc (Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1))) (2 ^ (n - ℓ + 1))
  let B₃ : Finset ℕ :=
    (Finset.Icc t_min (n - ℓ)).biUnion fun t ↦
      (Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter fun m : ℕ ↦
        leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (t : ℝ))) (m : ℤ) <
          Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ)))
  have hBad_sub : Bad ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨_, hm_hi⟩, hm_not_good⟩
    have hm_not : ¬ IsForcing (ZMod 2) n m k (3 * 2 ^ (k - ℓ)) := by
      intro hF
      have hpow_le : 2 ^ (n - ℓ + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      exact hm_not_good (Finset.mem_inter.mpr
        ⟨(mem_forcingSpectrum_iff.mpr ⟨by rw [ZMod.card]; exact hm_hi.trans hpow_le, hF⟩),
          Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm_hi⟩⟩)
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : m ≤ Nat.floor ((2 : ℝ) ^ (μ * (n : ℝ)))
    · exact .inl (.inl (Finset.mem_Icc.mpr ⟨Nat.zero_le m, h1⟩))
    · by_cases h2 : Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) < m
      · exact .inl (.inr (Finset.mem_Ioc.mpr ⟨h2, hm_hi⟩))
      · right
        push Not at h1 h2
        have hm_gt_pow : (2 : ℝ) ^ (μ * (n : ℝ)) < (m : ℝ) := Nat.lt_of_floor_lt h1
        have hm_ge_m₀ : m₀ ≤ m := by
          have : (m₀ : ℝ) < (m : ℝ) :=
            (le_max_left (m₀ : ℝ) 2).trans_lt (hm_thresh.trans_lt hm_gt_pow)
          exact_mod_cast this.le
        have hm_ge_two : 2 ≤ m := by
          have : (2 : ℝ) < (m : ℝ) :=
            (le_max_right (m₀ : ℝ) 2).trans_lt (hm_thresh.trans_lt hm_gt_pow)
          exact_mod_cast this.le
        have hm_hi_real : (m : ℝ) ≤ (1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1) := by
          have hfl : (Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) : ℝ) ≤
              (1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1) :=
            Nat.floor_le (mul_nonneg (by linarith only [hε₀_le]) (by positivity))
          exact (Nat.cast_le.mpr h2).trans hfl
        have hm_lt_pow : m < 2 ^ (n - ℓ + 1) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) := by positivity
          have hlt : (m : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) :=
            hm_hi_real.trans_lt (by nlinarith only [hε₀_pos, hpos])
          exact_mod_cast hlt
        let t : ℕ := Nat.log 2 m
        have h2t_le : 2 ^ t ≤ m := Nat.pow_log_le_self 2 (by omega)
        have hm_lt_2t1 : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
        have ht_ge : t_min ≤ t := by
          have hltR : (2 : ℝ) ^ (μ * (n : ℝ)) < (2 : ℝ) ^ (t + 1 : ℕ) := by
            have hltm : (m : ℝ) < ((2 ^ (t + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt_2t1
            push_cast at hltm
            exact hm_gt_pow.trans hltm
          rw [← Real.rpow_natCast (2 : ℝ) (t + 1)] at hltR
          have hexp := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hltR
          have hlt_nat : (t_min : ℝ) + 1 < ((t + 1 : ℕ) : ℝ) := ht_min_bound.trans_lt hexp
          have hnat : t_min + 1 < t + 1 := by exact_mod_cast hlt_nat
          omega
        have ht_le : t ≤ n - ℓ := by
          have hpow : 2 ^ t < 2 ^ (n - ℓ + 1) := h2t_le.trans_lt hm_lt_pow
          have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
          omega
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht_ge, ht_le⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2t_le, hm_lt_2t1⟩, ?_⟩
        by_contra hres_ge
        push Not at hres_ge
        have hres_real : (2 : ℝ) ^ (α * (t : ℝ)) ≤
            (leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (t : ℝ))) (m : ℤ) : ℝ) := by
          have hceil := Nat.le_ceil ((2 : ℝ) ^ (α * (t : ℝ)))
          exact hceil.trans (by exact_mod_cast hres_ge)
        have hm_pow_ge : A₀ * (2 : ℝ) ^ ((n : ℝ) * (3 - δ)) ≤ (m : ℝ) ^ (3 - (3 / 8 : ℝ) * δ) := by
          have hpow_mono : ((2 : ℝ) ^ (μ * (n : ℝ))) ^ (3 - (3 / 8 : ℝ) * δ) ≤
              (m : ℝ) ^ (3 - (3 / 8 : ℝ) * δ) :=
            Real.rpow_le_rpow (by positivity) hm_gt_pow.le (by linarith only [hden_pos])
          exact hA₀_thresh.trans hpow_mono
        exact hm_not (three_times_two_power_forcing_of_energy hℓ hℓk hkn hε₀_pos hε₀_le
          hm_ge_m₀ hm_ge_two hm_hi_real henergy hres_real hm_pow_ge)
  have hB₁_card : (B₁.card : ℝ) ≤ (η' / 4) * (2 : ℝ) ^ (n - ℓ + 1) := by
    have hcard : B₁.card = Nat.floor ((2 : ℝ) ^ (μ * (n : ℝ))) + 1 := by
      dsimp [B₁]; rw [Nat.card_Icc]; omega
    have hfl : (Nat.floor ((2 : ℝ) ^ (μ * (n : ℝ))) : ℝ) ≤ (2 : ℝ) ^ (μ * (n : ℝ)) :=
      Nat.floor_le (by positivity)
    rw [hcard, Nat.cast_add, Nat.cast_one]
    linarith only [htail_bound.1, hfl]
  have hB₂_card : (B₂.card : ℝ) ≤ (η' / 4) * (2 : ℝ) ^ (n - ℓ + 1) := by
    have hfl_le_pow : Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) ≤ 2 ^ (n - ℓ + 1) := by
      have h1m : 0 ≤ 1 - ε₀ := by linarith only [hε₀_le]
      have hle1 : 1 - ε₀ ≤ 1 := by linarith only [hε₀_pos]
      have hfl := Nat.floor_le (mul_nonneg h1m (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - ℓ + 1)))
      have hlt : (1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1) ≤ ((2 ^ (n - ℓ + 1) : ℕ) : ℝ) := by
        push_cast
        exact mul_le_of_le_one_left (by positivity) hle1
      exact_mod_cast hfl.trans hlt
    have hcard : B₂.card = 2 ^ (n - ℓ + 1) - Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) := by
      dsimp [B₂]; rw [Nat.card_Ioc]
    have hfl_gt : (1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1) - 1 <
        (Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) : ℝ) :=
      Nat.sub_one_lt_floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1))
    rw [hcard, Nat.cast_sub hfl_le_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hstep1 : (2 : ℝ) ^ (n - ℓ + 1) -
        (Nat.floor ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1)) : ℝ) ≤
        ε₀ * (2 : ℝ) ^ (n - ℓ + 1) + 1 := by
      have hring : (2 : ℝ) ^ (n - ℓ + 1) - ((1 - ε₀) * (2 : ℝ) ^ (n - ℓ + 1) - 1) =
          ε₀ * (2 : ℝ) ^ (n - ℓ + 1) + 1 := by ring
      linarith only [hfl_gt, hring]
    have hstep2 : ε₀ * (2 : ℝ) ^ (n - ℓ + 1) + 1 ≤ (η' / 4) * (2 : ℝ) ^ (n - ℓ + 1) := by
      dsimp [ε₀]; linarith only [htail_bound.2]
    exact hstep1.trans hstep2
  have hB₃_card : (B₃.card : ℝ) ≤ (η' / 8) * (2 : ℝ) ^ (n - ℓ + 1) := by
    have hnat : B₃.card ≤ ∑ t ∈ Finset.Icc t_min (n - ℓ),
        ((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter fun m : ℕ ↦
          leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (t : ℝ))) (m : ℤ) <
            Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ)))).card :=
      Finset.card_biUnion_le
    have hreal : (B₃.card : ℝ) ≤ ∑ t ∈ Finset.Icc t_min (n - ℓ),
        (η' / 8) * (2 : ℝ) ^ t := by
      refine (Nat.cast_le.mpr hnat).trans ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_ge : T₁ ≤ t := (le_max_right 1 T₁).trans (Finset.mem_Icc.mp ht).1
      have hb_le : Nat.ceil ((α + ε₁) * (t : ℝ)) ≤ t :=
        Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg t) hαε₁.le)
      have hdy := card_filter_leastAbsResidue_lt_dyadic hb_le
        (r := Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))))
      have hdyR : (((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter fun m : ℕ ↦
            leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (t : ℝ))) (m : ℤ) <
              Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ)))).card : ℝ) ≤
          (2 : ℝ) ^ (t - Nat.ceil ((α + ε₁) * (t : ℝ))) *
            (2 * (Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))) : ℝ)) := by
        exact_mod_cast hdy
      have hceil_lt : (Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))) : ℝ) <
          (2 : ℝ) ^ (α * (t : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hpow_sub : (2 : ℝ) ^ (t - Nat.ceil ((α + ε₁) * (t : ℝ))) =
          (2 : ℝ) ^ t / (2 : ℝ) ^ Nat.ceil ((α + ε₁) * (t : ℝ)) := by
        rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hb_le]
      have hden_ge : (2 : ℝ) ^ ((α + ε₁) * (t : ℝ)) ≤
          (2 : ℝ) ^ Nat.ceil ((α + ε₁) * (t : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hratio_le :
          (2 * (Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))) : ℝ)) /
              (2 : ℝ) ^ Nat.ceil ((α + ε₁) * (t : ℝ)) ≤
            2 * (2 : ℝ) ^ (-(ε₁ * (t : ℝ))) + 2 * (2 : ℝ) ^ (-((α + ε₁) * (t : ℝ))) := by
        have h1 : (2 * (Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))) : ℝ)) /
              (2 : ℝ) ^ Nat.ceil ((α + ε₁) * (t : ℝ)) ≤
            (2 * ((2 : ℝ) ^ (α * (t : ℝ)) + 1)) / (2 : ℝ) ^ ((α + ε₁) * (t : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith only [hceil_lt]) (by positivity) hden_ge
        have h2 : (2 * ((2 : ℝ) ^ (α * (t : ℝ)) + 1)) / (2 : ℝ) ^ ((α + ε₁) * (t : ℝ)) =
            2 * (2 : ℝ) ^ (-(ε₁ * (t : ℝ))) + 2 * (2 : ℝ) ^ (-((α + ε₁) * (t : ℝ))) := by
          rw [mul_add, mul_one, add_div, mul_div_assoc]
          have ha' : (2 : ℝ) ^ (α * (t : ℝ)) / (2 : ℝ) ^ ((α + ε₁) * (t : ℝ)) =
              (2 : ℝ) ^ (-(ε₁ * (t : ℝ))) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
            congr 1; ring
          have hb' : (2 : ℝ) / (2 : ℝ) ^ ((α + ε₁) * (t : ℝ)) =
              2 * (2 : ℝ) ^ (-((α + ε₁) * (t : ℝ))) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
          rw [ha', hb']
        exact h1.trans h2.le
      have hdist := hT₁ t ht_ge
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
      calc (((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter fun m : ℕ ↦
              leastAbsResidue (2 ^ Nat.ceil ((α + ε₁) * (t : ℝ))) (m : ℤ) <
                Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ)))).card : ℝ)
          ≤ ((2 : ℝ) ^ t / (2 : ℝ) ^ Nat.ceil ((α + ε₁) * (t : ℝ))) *
              (2 * (Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))) : ℝ)) := by rwa [← hpow_sub]
        _ = (2 : ℝ) ^ t * ((2 * (Nat.ceil ((2 : ℝ) ^ (α * (t : ℝ))) : ℝ)) /
              (2 : ℝ) ^ Nat.ceil ((α + ε₁) * (t : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ t * (η' / 8) :=
            mul_le_mul_of_nonneg_left (hratio_le.trans hdist.le) (by positivity)
        _ = (η' / 8) * (2 : ℝ) ^ t := by ring
    have hsum_le : ∑ t ∈ Finset.Icc t_min (n - ℓ), (η' / 8) * (2 : ℝ) ^ t ≤
        (η' / 8) * (2 : ℝ) ^ (n - ℓ + 1) := by
      have hsub_sum : Finset.Icc t_min (n - ℓ) ⊆ Finset.range (n - ℓ + 1) := by
        intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
      have hgeom : ∑ t ∈ Finset.range (n - ℓ + 1), (2 : ℝ) ^ t =
          (2 : ℝ) ^ (n - ℓ + 1) - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      calc ∑ t ∈ Finset.Icc t_min (n - ℓ), (η' / 8) * (2 : ℝ) ^ t
          ≤ ∑ t ∈ Finset.range (n - ℓ + 1), (η' / 8) * (2 : ℝ) ^ t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_sum (fun _ _ _ ↦ by positivity)
        _ = (η' / 8) * ∑ t ∈ Finset.range (n - ℓ + 1), (2 : ℝ) ^ t := (Finset.mul_sum _ _ _).symm
        _ = (η' / 8) * ((2 : ℝ) ^ (n - ℓ + 1) - 1) := by rw [hgeom]
        _ ≤ (η' / 8) * (2 : ℝ) ^ (n - ℓ + 1) := by
            nlinarith only [show (0 : ℝ) < η' / 8 by positivity]
    exact hreal.trans hsum_le
  have hBad_card : (Bad.card : ℝ) ≤ (5 / 8 : ℝ) * η' * (2 : ℝ) ^ (n - ℓ + 1) := by
    have hle_union : Bad.card ≤ B₁.card + B₂.card + B₃.card := by
      calc Bad.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card hBad_sub
        _ ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hle_real : (Bad.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) := by
      exact_mod_cast hle_union
    linarith only [hle_real, hB₁_card, hB₂_card, hB₃_card]
  have hI_card : (I.card : ℝ) = (2 : ℝ) ^ (n - ℓ + 1) + 1 := by
    dsimp [I]; rw [Nat.card_Icc]; push_cast; ring
  have hGood_le_nat : Good.card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
  have hsplit : Good.card + Bad.card = I.card := by
    dsimp [Bad]
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]
    exact Nat.add_sub_of_le hGood_le_nat
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by rw [hI_card]; positivity
  have hI_nat_pos : 0 < I.card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  have hdist_eq : dist ((Good.card : ℝ) / (I.card : ℝ)) 1 = (Bad.card : ℝ) / (I.card : ℝ) :=
    dist_div_one_eq hGood_le_nat hsplit hI_nat_pos
  rw [hdist_eq, div_lt_iff₀ hI_pos, hI_card]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) := by positivity
  calc (Bad.card : ℝ) ≤ (5 / 8 : ℝ) * η' * (2 : ℝ) ^ (n - ℓ + 1) := hBad_card
    _ < η' * ((2 : ℝ) ^ (n - ℓ + 1) + 1) := by nlinarith only [hη'_pos, hpow_pos]
    _ ≤ η * ((2 : ℝ) ^ (n - ℓ + 1) + 1) := by nlinarith only [hη'_le, hpow_pos]

/-- **Theorem `3times2power` (first assertion)**: For every pair $(k, \ell)$ with
$2 \le \ell \le k - 1$, the density of integer values $m \in [0, \frac{1}{2^{\ell - 1}} \cdot 2^n]$
satisfying $[n, m]_2 \to [k, 3 \cdot 2^{k - \ell}]$ tends to $1$ as $n \to \infty$. -/
theorem three_times_two_power_interval_tendsto {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ)) ∩
            Finset.Icc 0 (Nat.floor ((1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n))).card : ℝ) /
          ((Finset.Icc 0 (Nat.floor ((1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n))).card : ℝ))
      Filter.atTop (nhds 1) := by
  refine (three_times_two_power_dyadic_interval_tendsto hℓ hℓk).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hkn
  have hfloor : Nat.floor ((1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n) = 2 ^ (n - ℓ + 1) := by
    have heq : (1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n = ((2 ^ (n - ℓ + 1) : ℕ) : ℝ) := by
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - ℓ + 1) * (2 : ℝ) ^ (ℓ - 1) := by
        rw [← pow_add, show n - ℓ + 1 + (ℓ - 1) = n by omega]
      rw [hpow]
      push_cast
      field_simp
    rw [heq, Nat.floor_natCast]
  rw [hfloor]

/-- **Theorem `3times2power` (repaired second assertion)**: For every pair $(k, \ell)$ with
$2 \le \ell \le k - 1$ and every $\varepsilon > 0$, for all sufficiently large $n$ the forcing
spectrum density satisfies
$\rho(n; k, 3 \cdot 2^{k - \ell}) \ge \frac{1 - \varepsilon}{2^{\ell - 1}}$. -/
theorem three_times_two_power_density_liminf {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 - ε) / (2 : ℝ) ^ (ℓ - 1) ≤ spectrumDensity (ZMod 2) n k (3 * 2 ^ (k - ℓ)) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun n _ ↦ ?_⟩
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      (spectrumDensity_nonneg (ZMod 2) n k (3 * 2 ^ (k - ℓ)))
  · push Not at hε1
    have htend := Metric.tendsto_atTop.mp (three_times_two_power_dyadic_interval_tendsto hℓ hℓk)
      ε hε
    obtain ⟨N₀, hN₀⟩ := htend
    refine ⟨max k N₀, fun n hn ↦ ?_⟩
    have hkn : k ≤ n := (le_max_left k N₀).trans hn
    have hn0 : N₀ ≤ n := (le_max_right k N₀).trans hn
    have hdist := hN₀ n hn0
    let I : Finset ℕ := Finset.Icc 0 (2 ^ (n - ℓ + 1))
    let Good : Finset ℕ := forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ)) ∩ I
    have hGood_le : (Good.card : ℝ) ≤ (I.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩)
    have hratio_ge : 1 - ε ≤ (Good.card : ℝ) / (I.card : ℝ) := by
      rw [Real.dist_eq,
        abs_of_nonpos (by rw [sub_nonpos, div_le_one hI_pos]; exact hGood_le)] at hdist
      linarith
    have hcard_le : (Good.card : ℝ) ≤
        ((forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hI_ge : (2 : ℝ) ^ (n - ℓ + 1) ≤ (I.card : ℝ) := by
      dsimp [I]; rw [Nat.card_Icc]; push_cast; linarith
    have hmul : (1 - ε) * (2 : ℝ) ^ (n - ℓ + 1) ≤ (Good.card : ℝ) := by
      have h1 : (1 - ε) * (I.card : ℝ) ≤ (Good.card : ℝ) := (le_div_iff₀ hI_pos).mp hratio_ge
      exact (mul_le_mul_of_nonneg_left hI_ge (by linarith)).trans h1
    have hpow_eq : (2 : ℝ) ^ (n - ℓ + 1) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ (ℓ - 1) := by
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - ℓ + 1) * (2 : ℝ) ^ (ℓ - 1) := by
        rw [← pow_add, show n - ℓ + 1 + (ℓ - 1) = n by omega]
      rw [hpow]
      field_simp
    rw [spectrumDensity_def, ZMod.card, Nat.cast_ofNat,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    calc ((1 - ε) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n
        = (1 - ε) * (1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n := by ring
      _ = (1 - ε) * ((2 : ℝ) ^ (n - ℓ + 1) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by rw [hpow_eq]
      _ = (1 - ε) * (2 : ℝ) ^ (n - ℓ + 1) := by field_simp
      _ ≤ (Good.card : ℝ) := hmul
      _ ≤ ((forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ))).card : ℝ) := hcard_le

/-- Combined repaired statement of **Theorem `3times2power`**: for every pair $(k, \ell)$ with
$2 \le \ell \le k - 1$:
1. The density of forcing sizes $m \in [0, \frac{1}{2^{\ell - 1}} \cdot 2^n]$ for
   $[k, 3 \cdot 2^{k - \ell}]$ tends to $1$ as $n \to \infty$.
2. For every $\varepsilon > 0$ and all sufficiently large $n$,
   $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge \frac{1 - \varepsilon}{2^{\ell - 1}}$. -/
theorem three_times_two_power {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((forcingSpectrum (ZMod 2) n k (3 * 2 ^ (k - ℓ)) ∩
            Finset.Icc 0 (Nat.floor ((1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n))).card : ℝ) /
          ((Finset.Icc 0 (Nat.floor ((1 / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n))).card : ℝ))
      Filter.atTop (nhds 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 - ε) / (2 : ℝ) ^ (ℓ - 1) ≤ spectrumDensity (ZMod 2) n k (3 * 2 ^ (k - ℓ))) :=
  ⟨three_times_two_power_interval_tendsto hℓ hℓk,
   three_times_two_power_density_liminf hℓ hℓk⟩

/-! ### Counterexample to the Un-Asymptotic Literal Density Inequality in Theorem `3times2power` -/

private def coord0Lin : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_ker_coord0Lin :
    Module.finrank (ZMod 2) (LinearMap.ker coord0Lin) = 3 := by
  have hsurj : Function.Surjective coord0Lin := fun c ↦ ⟨Pi.single 0 c, by simp [coord0Lin]⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker coord0Lin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hnull
  omega

private theorem hyperplane_avoid_six_4_3_2 :
    (7 ∉ forcingSpectrum (ZMod 2) 4 3 6) ∧
    (8 ∉ forcingSpectrum (ZMod 2) 4 3 6) ∧
    (9 ∉ forcingSpectrum (ZMod 2) 4 3 6) := by
  classical
  let Vsub : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker coord0Lin
  let V : Finset (Fin 4 → ZMod 2) := flatInter Finset.univ Vsub.toAffineSubspace
  have hVsub_dim : Module.finrank (ZMod 2) Vsub = 3 := finrank_ker_coord0Lin
  have hVsub_dir : Vsub.toAffineSubspace.direction = Vsub := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v
      (Vsub.zero_mem : (0 : Fin 4 → ZMod 2) ∈ Vsub.toAffineSubspace)]
    simp
  have hV_flat : IsKFlat (ZMod 2) 3 Vsub.toAffineSubspace := by
    rw [isKFlat_iff, hVsub_dir]
    exact ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp ⟨0, Vsub.zero_mem⟩, hVsub_dim⟩
  have hV_card : V.card = 8 := by
    simpa [V, ZMod.card] using card_flatInter_univ_of_isKFlat hV_flat
  have hmem_V : ∀ x : Fin 4 → ZMod 2, x ∈ V ↔ x 0 = 0 := by
    intro x; simp [V, Vsub, coord0Lin]
  have h0_mem : (0 : Fin 4 → ZMod 2) ∈ V := (hmem_V 0).mpr rfl
  let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
  have he0_not : e0 ∉ V := by
    rw [hmem_V]
    simp [e0]
  have hinter_le_four : ∀ H : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2),
      IsKFlat (ZMod 2) 3 H → H.direction ≠ Vsub → (flatInter V H).card = 4 := by
    intro H hH hne_dir
    have hsup_top : H.direction ⊔ Vsub = ⊤ := by
      have hnotle : ¬ (H.direction ≤ Vsub) := fun hle ↦
        hne_dir (Submodule.eq_of_le_of_finrank_eq hle (by rw [hH.finrank_direction, hVsub_dim]))
      have hlt : Vsub < H.direction ⊔ Vsub := lt_of_le_of_ne le_sup_right fun heq ↦
        hnotle (le_sup_left.trans heq.symm.le)
      have hdim_gt : 3 < Module.finrank (ZMod 2) ↥(H.direction ⊔ Vsub) := by
        simpa [hVsub_dim] using Submodule.finrank_lt_finrank_of_lt hlt
      have hdim_le : Module.finrank (ZMod 2) ↥(H.direction ⊔ Vsub) ≤ 4 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (ZMod 2))
      exact Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_fin_fun]; omega)
    let K := H ⊓ Vsub.toAffineSubspace
    have hK_ne : K ≠ ⊥ := by
      obtain ⟨x, hx⟩ := hH.nonempty
      have hx_mem : -x ∈ H.direction ⊔ Vsub := hsup_top ▸ Submodule.mem_top
      obtain ⟨d, hd, v, hv, hdv⟩ := Submodule.mem_sup.mp hx_mem
      have hp_H : d +ᵥ x ∈ H := AffineSubspace.vadd_mem_of_mem_direction hd hx
      have hp_V : d +ᵥ x ∈ Vsub.toAffineSubspace := by
        change d + x ∈ Vsub
        have hsum : d + x = -v := by
          have : d + v = -x := hdv
          calc d + x = (d + v + x) - v := by abel
            _ = (-x + x) - v := by rw [this]
            _ = -v := by abel
        rw [hsum]; exact Vsub.neg_mem hv
      exact (AffineSubspace.nonempty_iff_ne_bot K).mp ⟨d +ᵥ x, ⟨hp_H, hp_V⟩⟩
    have hK_dir : K.direction = H.direction ⊓ Vsub := by
      obtain ⟨p, hp⟩ := (AffineSubspace.nonempty_iff_ne_bot K).mpr hK_ne
      ext w
      rw [Submodule.mem_inf, ← AffineSubspace.vadd_mem_iff_mem_direction w hp,
        ← AffineSubspace.vadd_mem_iff_mem_direction w hp.1]
      have hp2 : w +ᵥ p ∈ Vsub.toAffineSubspace ↔ w ∈ Vsub := by
        simpa using AffineSubspace.vadd_mem_iff_mem_direction w hp.2
      rw [← hp2]
      rfl
    have hK_dim : Module.finrank (ZMod 2) K.direction = 2 := by
      have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq H.direction Vsub
      rw [hsup_top, finrank_top, Module.finrank_fin_fun, hH.finrank_direction, hVsub_dim]
        at hsup_dim
      rw [hK_dir]; omega
    have hK_flat : IsKFlat (ZMod 2) 2 K := isKFlat_iff.mpr ⟨hK_ne, hK_dim⟩
    have hinter_eq : flatInter V H = flatInter Finset.univ K := by
      ext y
      simp [K, V, AffineSubspace.mem_inf_iff, and_comm]
    rw [hinter_eq]
    simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hK_flat
  have hcase_parallel : ∀ H : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2),
      IsKFlat (ZMod 2) 3 H → H.direction = Vsub →
      (flatInter V H = V ∧ (flatInter (V.erase 0) H).card = 7 ∧
        (flatInter (insert e0 V) H).card = 8) ∨
      (flatInter V H = ∅ ∧ flatInter (V.erase 0) H = ∅ ∧
        (flatInter (insert e0 V) H).card ≤ 1) := by
    intro H hH hdir
    obtain ⟨x, hx⟩ := hH.nonempty
    have hHx : H = cosetFlat Vsub x := by rw [← hdir, cosetFlat_direction_eq hx]
    have hmem_H : ∀ y : Fin 4 → ZMod 2, y ∈ H ↔ y 0 = x 0 := by
      intro y
      rw [hHx, mem_cosetFlat_iff]
      change (y - x) 0 = 0 ↔ y 0 = x 0
      simp [sub_eq_zero]
    by_cases hx0 : x 0 = 0
    · left
      have heqV : flatInter V H = V := by
        ext y; simp [hmem_V, hmem_H, hx0]
      have heq7 : flatInter (V.erase 0) H = V.erase 0 := by
        ext y
        simp only [mem_flatInter, Finset.mem_erase, hmem_V, hmem_H, hx0, and_iff_left_iff_imp]
        exact fun h ↦ h.2
      have heq9 : flatInter (insert e0 V) H = V := by
        ext y
        simp only [mem_flatInter, Finset.mem_insert, hmem_H, hx0, hmem_V]
        constructor
        · rintro ⟨rfl | hyV, hy0⟩
          · exact absurd hy0 (by simp [e0])
          · exact hyV
        · intro hyV; exact ⟨.inr hyV, hyV⟩
      refine ⟨heqV, ?_, ?_⟩
      · rw [heq7, Finset.card_erase_of_mem h0_mem, hV_card]
      · rw [heq9, hV_card]
    · right
      have hemptyV : flatInter V H = ∅ := by
        ext y
        simp only [mem_flatInter, hmem_V, hmem_H, Finset.notMem_empty, iff_false, not_and]
        intro hy0 heq
        exact hx0 (hy0 ▸ heq.symm)
      have hempty7 : flatInter (V.erase 0) H = ∅ := by
        ext y
        simp only [mem_flatInter, Finset.mem_erase, hmem_V, hmem_H, Finset.notMem_empty, iff_false,
          not_and]
        intro hy heq
        exact hx0 (hy.2 ▸ heq.symm)
      have hsub9 : flatInter (insert e0 V) H ⊆ {e0} := by
        intro y hy
        rw [mem_flatInter, Finset.mem_insert, hmem_H] at hy
        rw [Finset.mem_singleton]
        rcases hy.1 with rfl | hyV
        · rfl
        · exact absurd (hy.2.symm.trans ((hmem_V y).mp hyV)) hx0
      exact ⟨hemptyV, hempty7, (Finset.card_le_card hsub9).trans (Finset.card_singleton e0).le⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_forcingSpectrum_iff, not_and]
    intro _
    rw [not_isForcing_iff]
    refine ⟨V.erase 0, by rw [Finset.card_erase_of_mem h0_mem, hV_card], fun H hH hcard ↦ ?_⟩
    by_cases hdir : H.direction = Vsub
    · rcases hcase_parallel H hH hdir with ⟨_, h7, _⟩ | ⟨_, h7, _⟩
      · omega
      · rw [h7, Finset.card_empty] at hcard; omega
    · have hle := Finset.card_le_card (flatInter_mono (Finset.erase_subset 0 V) H)
      rw [hinter_le_four H hH hdir] at hle
      omega
  · rw [mem_forcingSpectrum_iff, not_and]
    intro _
    rw [not_isForcing_iff]
    refine ⟨V, hV_card, fun H hH hcard ↦ ?_⟩
    by_cases hdir : H.direction = Vsub
    · rcases hcase_parallel H hH hdir with ⟨h8, _, _⟩ | ⟨h8, _, _⟩
      · rw [h8, hV_card] at hcard; omega
      · rw [h8, Finset.card_empty] at hcard; omega
    · rw [hinter_le_four H hH hdir] at hcard; omega
  · rw [mem_forcingSpectrum_iff, not_and]
    intro _
    rw [not_isForcing_iff]
    refine ⟨insert e0 V, by rw [Finset.card_insert_of_notMem he0_not, hV_card],
      fun H hH hcard ↦ ?_⟩
    by_cases hdir : H.direction = Vsub
    · rcases hcase_parallel H hH hdir with ⟨_, _, h9⟩ | ⟨_, _, h9⟩ <;> omega
    · have hsub : flatInter (insert e0 V) H ⊆ insert e0 (flatInter V H) := by
        intro y hy
        rw [mem_flatInter, Finset.mem_insert] at hy
        rw [Finset.mem_insert, mem_flatInter]
        rcases hy.1 with rfl | hyV
        · exact .inl rfl
        · exact .inr ⟨hyV, hy.2⟩
      have hle : (flatInter (insert e0 V) H).card ≤ (flatInter V H).card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [hinter_le_four H hH hdir] at hle
      omega

private theorem notMem_forcingSpectrum_of_lt {n k t m : ℕ} (hm : m < t) :
    m ∉ forcingSpectrum (ZMod 2) n k t := by
  classical
  rw [mem_forcingSpectrum_iff, ZMod.card]
  rintro ⟨hmn, hF⟩
  have hle : m ≤ Fintype.card (Fin n → ZMod 2) := by simpa [ZMod.card] using hmn
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hle
  obtain ⟨H, _, hcard⟩ := isForcing_iff.mp hF S hScard
  have hsub : (flatInter S H).card ≤ S.card := Finset.card_le_card (flatInter_subset S H)
  omega

/-- Concrete bound at $(n, k, \ell) = (4, 3, 2)$: at most $6$ sizes lie in $\mathrm{Sp}(4; 3, 6)$,
so $\rho(4; 3, 6) \le 3 / 8 < 1 / 2$. -/
theorem three_times_two_power_at_4_3_2 :
    (forcingSpectrum (ZMod 2) 4 3 6).card ≤ 6 ∧
    spectrumDensity (ZMod 2) 4 3 6 ≤ 3 / 8 ∧
    spectrumDensity (ZMod 2) 4 3 6 < 1 / (2 : ℝ) ^ (2 - 1) := by
  have h15 : 15 ∉ forcingSpectrum (ZMod 2) 4 3 6 := by
    intro h
    have hc := (mem_forcingSpectrum_compl_iff (n := 4) (m := 15) (k := 3) (t := 6)
      (by norm_num) (by norm_num)).mp h
    exact (notMem_forcingSpectrum_of_lt (n := 4) (k := 3) (t := 2) (m := 1) (by omega)) hc
  have h16 : 16 ∉ forcingSpectrum (ZMod 2) 4 3 6 := by
    intro h
    have hc := (mem_forcingSpectrum_compl_iff (n := 4) (m := 16) (k := 3) (t := 6)
      (by norm_num) (by norm_num)).mp h
    exact (notMem_forcingSpectrum_of_lt (n := 4) (k := 3) (t := 2) (m := 0) (by omega)) hc
  have ⟨h7, h8, h9⟩ := hyperplane_avoid_six_4_3_2
  have hsub : forcingSpectrum (ZMod 2) 4 3 6 ⊆ {6, 10, 11, 12, 13, 14} := by
    intro m hm
    have hm_le : m ≤ 16 := by
      simpa [ZMod.card] using (mem_forcingSpectrum_iff.mp hm).1
    have hlt6 : ¬ m < 6 := fun hlt ↦ notMem_forcingSpectrum_of_lt hlt hm
    interval_cases m <;> simp_all
  have hcard : (forcingSpectrum (ZMod 2) 4 3 6).card ≤ 6 :=
    (Finset.card_le_card hsub).trans (by decide)
  have hdens : spectrumDensity (ZMod 2) 4 3 6 ≤ 3 / 8 := by
    calc spectrumDensity (ZMod 2) 4 3 6
        = ((forcingSpectrum (ZMod 2) 4 3 6).card : ℝ) / 16 := by
          rw [spectrumDensity_def, ZMod.card]; norm_num
      _ ≤ 6 / 16 := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ = 3 / 8 := by norm_num
  exact ⟨hcard, hdens, by linarith⟩

/-- **Counterexample to the un-asymptotic inequality in Theorem `3times2power`**: there exist
integers $n, k, \ell$ satisfying $2 \le \ell \le k - 1$ and $k < n$ (namely $n = 4$, $k = 3$,
$\ell = 2$) for which $\rho(n; k, 3 \cdot 2^{k - \ell}) < 1 / 2^{\ell - 1}$. -/
theorem three_times_two_power_counterexample :
    ∃ n k ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ k - 1 ∧ k < n ∧
      ¬ (1 / (2 : ℝ) ^ (ℓ - 1) ≤ spectrumDensity (ZMod 2) n k (3 * 2 ^ (k - ℓ))) :=
  ⟨4, 3, 2, le_rfl, le_rfl, by omega,
    not_le.mpr (by simpa using three_times_two_power_at_4_3_2.2.2)⟩

end Papers.arxiv_2305_05632
