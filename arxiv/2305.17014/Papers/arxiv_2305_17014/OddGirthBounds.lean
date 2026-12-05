module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17014.EvenGirthBounds
public import Papers.arxiv_2305_17014.OddGirthCycles

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Girth Spectral Order Lower Bounds and Petersen Graph Extremality

This module formalizes the odd-girth spectral order lower bound for edge-girth-regular graphs
$\mathrm{egr}(n, k, g, \lambda)$ obtained by combining the closed-walk spectral moments at lengths
$g - 1, g, g + 1$ with the $(g + 1)$-cycle upper bound and the Cauchy–Schwarz inequality, together
with its explicit girth-$5$ rational formula and the extremality of the Petersen graph as an
$\mathrm{egr}(10, 3, 5, 4)$ graph, under standard Lean axioms.

## Main declarations

- **Denominator positivity and odd-girth spectral lower bound**:
  `Papers.arxiv_2305_17014.oddGirth_denom_pos`,
  `Papers.arxiv_2305_17014.IsEGR.order_ge_spectral_odd`,
  `Papers.arxiv_2305_17014.IsExtremalEGR.extremalOrder_ge_spectral_odd`,
  `Papers.arxiv_2305_17014.extremalOrder_ge_spectral_odd`.
- **Explicit girth-$5$ spectral lower bound**:
  `Papers.arxiv_2305_17014.spectral_odd_five_eq`,
  `Papers.arxiv_2305_17014.IsEGR.order_ge_spectral_five`,
  `Papers.arxiv_2305_17014.IsExtremalEGR.extremalOrder_ge_spectral_five`,
  `Papers.arxiv_2305_17014.extremalOrder_ge_spectral_five`.
- **Petersen graph extremality as an $\mathrm{egr}(10, 3, 5, 4)$ graph**:
  `Papers.arxiv_2305_17014.ten_le_order_of_isEGR_three_five_four`,
  `Papers.arxiv_2305_17014.isExtremalEGR_kneser_five_two`,
  `Papers.arxiv_2305_17014.isExtremalEGR_generalizedPetersen_five_two`,
  `Papers.arxiv_2305_17014.extremalOrder_three_five_four`.

## Source correspondence

Corresponds to `main.tex` (`\label{five}`, lines 330–357):
- Proposition 4.3 (`\label{IP_odd}`, lines 330–349):
  `oddGirth_denom_pos`, `IsEGR.order_ge_spectral_odd`,
  `IsExtremalEGR.extremalOrder_ge_spectral_odd`, `extremalOrder_ge_spectral_odd`.
- Corollary 4.4 (lines 350–357):
  `spectral_odd_five_eq`, `IsEGR.order_ge_spectral_five`,
  `IsExtremalEGR.extremalOrder_ge_spectral_five`, `extremalOrder_ge_spectral_five`,
  `ten_le_order_of_isEGR_three_five_four`, `isExtremalEGR_kneser_five_two`,
  `isExtremalEGR_generalizedPetersen_five_two`, `extremalOrder_three_five_four`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Odd-Girth Spectral Order Lower Bound -/

section OddGirthSpectralBound

private lemma one_le_catalan : ∀ n : ℕ, 1 ≤ catalan n
  | 0 => by simp [catalan_zero]
  | n + 1 => by
    rw [catalan_succ]
    calc 1 = 1 * 1 := by ring
      _ ≤ catalan 0 * catalan n := Nat.mul_le_mul (one_le_catalan 0) (one_le_catalan n)
      _ ≤ ∑ i : Fin (n + 1), catalan i * catalan (n - i) :=
        Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ catalan i * catalan (n - i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))

private lemma two_le_catalan_succ {h : ℕ} (hh : 1 ≤ h) : 2 ≤ catalan (h + 1) := by
  rw [catalan_succ]
  let f : Fin (h + 1) → ℕ := fun i ↦ catalan i * catalan (h - i)
  let i₀ : Fin (h + 1) := ⟨0, by omega⟩
  let i₁ : Fin (h + 1) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  calc 2 = 1 + 1 := rfl
    _ ≤ f i₀ + f i₁ :=
        Nat.add_le_add (Nat.mul_pos (one_le_catalan _) (one_le_catalan _))
          (Nat.mul_pos (one_le_catalan _) (one_le_catalan _))
    _ = ∑ i ∈ ({i₀, i₁} : Finset (Fin (h + 1))), f i := (Finset.sum_pair hne).symm
    _ ≤ ∑ i : Fin (h + 1), f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Strict positivity of the denominator
$c(g - 1, k) \bigl(c(g + 1, k) + k (k - 1)^{(g + 1) / 2} - \lambda k\bigr) - k^2 \lambda^2$
appearing in the odd-girth spectral lower bound, for odd $g \ge 3$, $k \ge 2$, and
$\lambda \le (k - 1)^{(g - 1) / 2}$. -/
theorem oddGirth_denom_pos {k g lam : ℕ} (hk : 2 ≤ k) (hg3 : 3 ≤ g) (hodd : Odd g)
    (hlam : lam ≤ (k - 1) ^ ((g - 1) / 2)) :
    0 < (treeWalkCount (g - 1) k : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        (k : ℝ) ^ 2 * (lam : ℝ) ^ 2 := by
  obtain ⟨h, rfl⟩ := hodd
  have hh : 1 ≤ h := by omega
  have hsub1 : 2 * h + 1 - 1 = 2 * h := by omega
  have hadd1 : 2 * h + 1 + 1 = 2 * (h + 1) := by omega
  have hdiv1 : (2 * h + 1 - 1) / 2 = h := by omega
  have hdiv2 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  rw [hdiv2, hsub1, hadd1]
  rw [hdiv1] at hlam
  set r : ℝ := ((k - 1 : ℕ) : ℝ)
  have hr_eq : r = (k : ℝ) - 1 := by
    simp only [r, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hr1 : (1 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast (by omega : 1 ≤ k - 1)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hA_nat : k * (k - 1) ^ (h - 1) ≤ treeWalkCount (2 * h) k := by
    have h1 := catalan_mul_le_treeWalkCount_two_mul hh k
    have hc1 : 1 ≤ catalan h := one_le_catalan h
    calc k * (k - 1) ^ (h - 1) = 1 * k * (k - 1) ^ (h - 1) := by ring
      _ ≤ catalan h * k * (k - 1) ^ (h - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc1)
      _ ≤ treeWalkCount (2 * h) k := h1
  have hC2_nat : 2 * k * (k - 1) ^ h ≤ treeWalkCount (2 * (h + 1)) k := by
    have h1 := catalan_mul_le_treeWalkCount_two_mul (by omega : 1 ≤ h + 1) k
    have hc2 : 2 ≤ catalan (h + 1) := two_le_catalan_succ hh
    rw [show h + 1 - 1 = h by omega] at h1
    calc 2 * k * (k - 1) ^ h
        ≤ catalan (h + 1) * k * (k - 1) ^ h :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc2)
      _ ≤ treeWalkCount (2 * (h + 1)) k := h1
  have hA : (k : ℝ) * r ^ (h - 1) ≤ (treeWalkCount (2 * h) k : ℝ) := by
    dsimp only [r]; exact_mod_cast hA_nat
  have hC2 : 2 * (k : ℝ) * r ^ h ≤ (treeWalkCount (2 * (h + 1)) k : ℝ) := by
    dsimp only [r]; exact_mod_cast hC2_nat
  have hlamR : (lam : ℝ) ≤ r ^ h := by dsimp only [r]; exact_mod_cast hlam
  have hB : (k : ℝ) ^ 2 * r ^ h ≤
      (treeWalkCount (2 * (h + 1)) k : ℝ) + (k : ℝ) * r ^ (h + 1) - (lam : ℝ) * (k : ℝ) := by
    have hpow : r ^ (h + 1) = r ^ h * ((k : ℝ) - 1) := by rw [pow_succ, hr_eq]
    rw [hpow]
    nlinarith
  have hAB : (k : ℝ) ^ 3 * r ^ (2 * h - 1) ≤
      (treeWalkCount (2 * h) k : ℝ) * ((treeWalkCount (2 * (h + 1)) k : ℝ) +
        (k : ℝ) * r ^ (h + 1) - (lam : ℝ) * (k : ℝ)) := by
    have hmul := mul_le_mul hA hB (by positivity) (by positivity)
    have hpow : r ^ (h - 1) * r ^ h = r ^ (2 * h - 1) := by
      rw [← pow_add, show h - 1 + h = 2 * h - 1 by omega]
    linarith [show ((k : ℝ) * r ^ (h - 1)) * ((k : ℝ) ^ 2 * r ^ h) =
        (k : ℝ) ^ 3 * r ^ (2 * h - 1) by rw [← hpow]; ring]
  have hlam_sq : (k : ℝ) ^ 2 * (lam : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * r * r ^ (2 * h - 1) := by
    have h1 : (lam : ℝ) ^ 2 ≤ (r ^ h) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) lam]
    have hpow : (r ^ h) ^ 2 = r * r ^ (2 * h - 1) := by
      rw [← pow_mul, ← pow_succ', show 2 * h - 1 + 1 = h * 2 by omega]
    rw [hpow] at h1
    nlinarith [sq_nonneg (k : ℝ)]
  have hstrict : (k : ℝ) ^ 2 * r * r ^ (2 * h - 1) < (k : ℝ) ^ 3 * r ^ (2 * h - 1) := by
    have hpos : 0 < (k : ℝ) ^ 2 * r ^ (2 * h - 1) := by positivity
    have hlt : r < (k : ℝ) := by linarith
    nlinarith
  linarith

private lemma oddGirth_quad_div_le {n k g lam : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hg3 : 3 ≤ g)
    (hodd : Odd g) (hlam : lam ≤ (k - 1) ^ ((g - 1) / 2))
    (hcs : ((n : ℝ) * (k : ℝ) * (lam : ℝ) - (k : ℝ) ^ g) ^ 2 ≤
      ((n : ℝ) * (treeWalkCount (g - 1) k : ℝ) - (k : ℝ) ^ (g - 1)) *
        ((n : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
          (k : ℝ) ^ (g + 1))) :
    ((k : ℝ) ^ (g + 1) * (treeWalkCount (g - 1) k : ℝ) +
        (k : ℝ) ^ (g - 1) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        2 * (k : ℝ) ^ (g + 1) * (lam : ℝ)) /
      ((treeWalkCount (g - 1) k : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) ≤ (n : ℝ) := by
  have hpow1 : (k : ℝ) ^ (g - 1) * (k : ℝ) ^ (g + 1) = ((k : ℝ) ^ g) ^ 2 := by
    rw [← pow_add, ← pow_mul, show g - 1 + (g + 1) = g * 2 by omega]
  set c₁ : ℝ := (treeWalkCount (g - 1) k : ℝ)
  set c₂ : ℝ := (treeWalkCount (g + 1) k : ℝ) +
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)
  have hid :
      ((n : ℝ) * c₁ - (k : ℝ) ^ (g - 1)) * ((n : ℝ) * c₂ - (k : ℝ) ^ (g + 1)) -
          ((n : ℝ) * (k : ℝ) * (lam : ℝ) - (k : ℝ) ^ g) ^ 2 =
        (n : ℝ) * ((n : ℝ) * (c₁ * c₂ - (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) -
          ((k : ℝ) ^ (g + 1) * c₁ + (k : ℝ) ^ (g - 1) * c₂ -
            2 * (k : ℝ) ^ (g + 1) * (lam : ℝ))) := by
    have hpow2 : (k : ℝ) ^ g * (k : ℝ) = (k : ℝ) ^ (g + 1) := by rw [pow_succ]
    linear_combination hpow1 + 2 * (n : ℝ) * (lam : ℝ) * hpow2
  have hnum : 0 ≤ (n : ℝ) * ((n : ℝ) * (c₁ * c₂ - (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) -
      ((k : ℝ) ^ (g + 1) * c₁ + (k : ℝ) ^ (g - 1) * c₂ - 2 * (k : ℝ) ^ (g + 1) * (lam : ℝ))) := by
    linarith
  have hdiff := nonneg_of_mul_nonneg_right hnum (by exact_mod_cast hn : (0 : ℝ) < n)
  rw [div_le_iff₀ (oddGirth_denom_pos hk hg3 hodd hlam)]
  linarith

section GraphBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}

/-- **Odd-girth spectral order lower bound**: for any $\mathrm{egr}(n, k, g, \lambda)$ graph $G$
of odd girth $g$,
$$\frac{k^{g+1} c(g-1, k) + k^{g-1} (c(g+1, k) + k(k-1)^{(g+1)/2} - \lambda k) -
2 k^{g+1} \lambda}{c(g-1, k) (c(g+1, k) + k(k-1)^{(g+1)/2} - \lambda k) -
k^2 \lambda^2} \le n.$$ -/
theorem IsEGR.order_ge_spectral_odd (h : IsEGR G n k g lam) (hodd : Odd g) :
    ((k : ℝ) ^ (g + 1) * (treeWalkCount (g - 1) k : ℝ) +
        (k : ℝ) ^ (g - 1) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        2 * (k : ℝ) ^ (g + 1) * (lam : ℝ)) /
      ((treeWalkCount (g - 1) k : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) ≤ (n : ℝ) := by
  classical
  have hg3 := h.three_le_girth
  have hgn := h.girth_le_order
  have hk2 := h.two_le_degree
  obtain ⟨v₀⟩ := h.nonempty_vertex
  obtain ⟨hlam_le, _⟩ := h.card_interedges_distSphere_half_succ hodd v₀
  obtain ⟨r, hr⟩ := hodd
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.nonempty_vertex⟩
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ G.adjEigenvalues i ^ r)
    (fun i ↦ G.adjEigenvalues i ^ (r + 1))
  have hsum_mid :
      ∑ i ∈ S, G.adjEigenvalues i ^ r * G.adjEigenvalues i ^ (r + 1) =
        ∑ i ∈ S, G.adjEigenvalues i ^ g :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, show r + (r + 1) = g by omega]
  have hsum_lo :
      ∑ i ∈ S, (G.adjEigenvalues i ^ r) ^ 2 = ∑ i ∈ S, G.adjEigenvalues i ^ (g - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, show r * 2 = g - 1 by omega]
  have hsum_hi :
      ∑ i ∈ S, (G.adjEigenvalues i ^ (r + 1)) ^ 2 = ∑ i ∈ S, G.adjEigenvalues i ^ (g + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, show (r + 1) * 2 = g + 1 by omega]
  have hlo_nonneg : 0 ≤ ∑ i ∈ S, G.adjEigenvalues i ^ (g - 1) := by
    rw [← hsum_lo]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hsum_mid, hsum_lo, hsum_hi] at hcs
  have hev_lo :
      ∑ i ∈ S, G.adjEigenvalues i ^ (g - 1) =
        (n : ℝ) * (treeWalkCount (g - 1) k : ℝ) - (k : ℝ) ^ (g - 1) := by
    change ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ (g - 1) = _
    rw [h.sum_erase_zero_adjEigenvalues_pow (g - 1),
      h.sum_adjEigenvalues_pow_lt_girth (by omega : g - 1 < g)]
  have hev_mid :
      ∑ i ∈ S, G.adjEigenvalues i ^ g = (n : ℝ) * (k : ℝ) * (lam : ℝ) - (k : ℝ) ^ g := by
    change ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ g = _
    rw [h.sum_erase_zero_adjEigenvalues_pow g, h.sum_adjEigenvalues_pow_girth_of_odd ⟨r, hr⟩]
  have hlam_le_succ : k * lam ≤ k * (k - 1) ^ ((g + 1) / 2) :=
    Nat.mul_le_mul_left k (hlam_le.trans
      (Nat.pow_le_pow_right (by omega : 0 < k - 1) (by omega : (g - 1) / 2 ≤ (g + 1) / 2)))
  have hcyc_real :
      2 * ((g + 1 : ℕ) : ℝ) * (G.cycleCount (g + 1) : ℝ) ≤
        (n : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) := by
    have hnat := h.two_mul_succ_mul_cycleCount_succ_le_of_odd ⟨r, hr⟩
    have hcast : (2 * ((g + 1 : ℕ) : ℝ) * (G.cycleCount (g + 1) : ℝ)) ≤
        ((n * (k * (k - 1) ^ ((g + 1) / 2) - k * lam) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hlam_le_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul] at hcast
    linarith
  have hev_hi :
      ∑ i ∈ S, G.adjEigenvalues i ^ (g + 1) ≤
        (n : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
          (k : ℝ) ^ (g + 1) := by
    change ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ (g + 1) ≤ _
    rw [h.sum_erase_zero_adjEigenvalues_pow (g + 1), h.sum_adjEigenvalues_pow_girth_add_one]
    linarith
  have hcs' :
      ((n : ℝ) * (k : ℝ) * (lam : ℝ) - (k : ℝ) ^ g) ^ 2 ≤
        ((n : ℝ) * (treeWalkCount (g - 1) k : ℝ) - (k : ℝ) ^ (g - 1)) *
          ((n : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
            (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
            (k : ℝ) ^ (g + 1)) := by
    calc ((n : ℝ) * (k : ℝ) * (lam : ℝ) - (k : ℝ) ^ g) ^ 2
        = (∑ i ∈ S, G.adjEigenvalues i ^ g) ^ 2 := by rw [hev_mid]
      _ ≤ (∑ i ∈ S, G.adjEigenvalues i ^ (g - 1)) * (∑ i ∈ S, G.adjEigenvalues i ^ (g + 1)) := hcs
      _ ≤ (∑ i ∈ S, G.adjEigenvalues i ^ (g - 1)) *
            ((n : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
              (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
              (k : ℝ) ^ (g + 1)) := mul_le_mul_of_nonneg_left hev_hi hlo_nonneg
      _ = _ := by rw [hev_lo]
  exact oddGirth_quad_div_le (by omega) hk2 hg3 ⟨r, hr⟩ hlam_le hcs'

/-- Extremal-order form of `IsEGR.order_ge_spectral_odd` for an extremal
$\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g$. -/
theorem IsExtremalEGR.extremalOrder_ge_spectral_odd (h : IsExtremalEGR G n k g lam)
    (hodd : Odd g) :
    ((k : ℝ) ^ (g + 1) * (treeWalkCount (g - 1) k : ℝ) +
        (k : ℝ) ^ (g - 1) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        2 * (k : ℝ) ^ (g + 1) * (lam : ℝ)) /
      ((treeWalkCount (g - 1) k : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) ≤ (extremalOrder k g lam : ℝ) :=
  h.extremalOrder_eq ▸ h.1.order_ge_spectral_odd hodd

end GraphBounds

/-- Extremal-order form of the odd-girth spectral lower bound on $n(k, g, \lambda)$ whenever an
$\mathrm{egr}(n, k, g, \lambda)$ graph exists. -/
theorem extremalOrder_ge_spectral_odd {k g lam : ℕ} (hodd : Odd g)
    (h : ∃ n, ExistsEGR n k g lam) :
    ((k : ℝ) ^ (g + 1) * (treeWalkCount (g - 1) k : ℝ) +
        (k : ℝ) ^ (g - 1) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        2 * (k : ℝ) ^ (g + 1) * (lam : ℝ)) /
      ((treeWalkCount (g - 1) k : ℝ) * ((treeWalkCount (g + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((g + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) ≤ (extremalOrder k g lam : ℝ) :=
  let ⟨_, _, hG⟩ := existsEGR_extremalOrder h
  hG.order_ge_spectral_odd hodd

end OddGirthSpectralBound

/-! ### 2. Explicit Girth-Five Bound and Petersen Graph Extremality -/

section GirthFiveAndPetersen

/-- Explicit algebraic simplification of the odd-girth spectral lower bound at girth $g = 5$ for
every $k \ge 2$ and $\lambda \in \mathbb{N}$: substituting $c(4, k) = 2 k^2 - k$ and
$c(6, k) = 5 k^3 - 6 k^2 + 2 k$ and cancelling $k^2 \ne 0$ yields
`(3k^6 + k^5 - 3k^4 + k^3 - 2k^4λ - k^3λ) / (2k^4 + 3k^3 - 8k^2 + 5k - 1 - λ^2 - 2kλ + λ)`. -/
theorem spectral_odd_five_eq {k lam : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ (5 + 1) * (treeWalkCount (5 - 1) k : ℝ) +
        (k : ℝ) ^ (5 - 1) * ((treeWalkCount (5 + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((5 + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        2 * (k : ℝ) ^ (5 + 1) * (lam : ℝ)) /
      ((treeWalkCount (5 - 1) k : ℝ) * ((treeWalkCount (5 + 1) k : ℝ) +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ ((5 + 1) / 2) - (lam : ℝ) * (k : ℝ)) -
        (k : ℝ) ^ 2 * (lam : ℝ) ^ 2) =
      (3 * (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 3 * (k : ℝ) ^ 4 + (k : ℝ) ^ 3 -
          2 * (k : ℝ) ^ 4 * (lam : ℝ) - (k : ℝ) ^ 3 * (lam : ℝ)) /
        (2 * (k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 3 - 8 * (k : ℝ) ^ 2 + 5 * (k : ℝ) - 1 -
          (lam : ℝ) ^ 2 - 2 * (k : ℝ) * (lam : ℝ) + (lam : ℝ)) := by
  have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  norm_num only
  rw [treeWalkCount_four_real, treeWalkCount_six_real, hsub]
  have hnum :
      (k : ℝ) ^ 6 * (2 * (k : ℝ) ^ 2 - (k : ℝ)) +
          (k : ℝ) ^ 4 * ((5 * (k : ℝ) ^ 3 - 6 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) +
            (k : ℝ) * ((k : ℝ) - 1) ^ 3 - (lam : ℝ) * (k : ℝ)) -
          2 * (k : ℝ) ^ 6 * (lam : ℝ) =
        (k : ℝ) ^ 2 * (3 * (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 3 * (k : ℝ) ^ 4 + (k : ℝ) ^ 3 -
          2 * (k : ℝ) ^ 4 * (lam : ℝ) - (k : ℝ) ^ 3 * (lam : ℝ)) := by ring
  have hden :
      (2 * (k : ℝ) ^ 2 - (k : ℝ)) * ((5 * (k : ℝ) ^ 3 - 6 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) +
          (k : ℝ) * ((k : ℝ) - 1) ^ 3 - (lam : ℝ) * (k : ℝ)) -
          (k : ℝ) ^ 2 * (lam : ℝ) ^ 2 =
        (k : ℝ) ^ 2 * (2 * (k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 3 - 8 * (k : ℝ) ^ 2 + 5 * (k : ℝ) - 1 -
          (lam : ℝ) ^ 2 - 2 * (k : ℝ) * (lam : ℝ) + (lam : ℝ)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hk2_ne]

/-- **Explicit girth-$5$ spectral order lower bound**: for any $\mathrm{egr}(n, k, 5, \lambda)$
graph $G$, the simplified girth-$5$ rational spectral bound is at most $n$. -/
theorem IsEGR.order_ge_spectral_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k lam : ℕ} (h : IsEGR G n k 5 lam) :
    (3 * (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 3 * (k : ℝ) ^ 4 + (k : ℝ) ^ 3 -
        2 * (k : ℝ) ^ 4 * (lam : ℝ) - (k : ℝ) ^ 3 * (lam : ℝ)) /
      (2 * (k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 3 - 8 * (k : ℝ) ^ 2 + 5 * (k : ℝ) - 1 -
        (lam : ℝ) ^ 2 - 2 * (k : ℝ) * (lam : ℝ) + (lam : ℝ)) ≤ (n : ℝ) := by
  rw [← spectral_odd_five_eq h.two_le_degree]
  exact h.order_ge_spectral_odd ⟨2, rfl⟩

/-- Extremal-order form of `IsEGR.order_ge_spectral_five` for an extremal
$\mathrm{egr}(n, k, 5, \lambda)$ graph. -/
theorem IsExtremalEGR.extremalOrder_ge_spectral_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k lam : ℕ} (h : IsExtremalEGR G n k 5 lam) :
    (3 * (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 3 * (k : ℝ) ^ 4 + (k : ℝ) ^ 3 -
        2 * (k : ℝ) ^ 4 * (lam : ℝ) - (k : ℝ) ^ 3 * (lam : ℝ)) /
      (2 * (k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 3 - 8 * (k : ℝ) ^ 2 + 5 * (k : ℝ) - 1 -
        (lam : ℝ) ^ 2 - 2 * (k : ℝ) * (lam : ℝ) + (lam : ℝ)) ≤ (extremalOrder k 5 lam : ℝ) :=
  h.extremalOrder_eq ▸ h.1.order_ge_spectral_five

/-- Extremal-order form of the girth-$5$ spectral lower bound on $n(k, 5, \lambda)$ whenever an
$\mathrm{egr}(n, k, 5, \lambda)$ graph exists. -/
theorem extremalOrder_ge_spectral_five {k lam : ℕ} (h : ∃ n, ExistsEGR n k 5 lam) :
    (3 * (k : ℝ) ^ 6 + (k : ℝ) ^ 5 - 3 * (k : ℝ) ^ 4 + (k : ℝ) ^ 3 -
        2 * (k : ℝ) ^ 4 * (lam : ℝ) - (k : ℝ) ^ 3 * (lam : ℝ)) /
      (2 * (k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 3 - 8 * (k : ℝ) ^ 2 + 5 * (k : ℝ) - 1 -
        (lam : ℝ) ^ 2 - 2 * (k : ℝ) * (lam : ℝ) + (lam : ℝ)) ≤ (extremalOrder k 5 lam : ℝ) :=
  let ⟨_, _, hG⟩ := existsEGR_extremalOrder h
  hG.order_ge_spectral_five

/-- Every $\mathrm{egr}(n, 3, 5, 4)$ graph has order at least $10$, since the girth-$5$ spectral
lower bound yields $9 < \frac{1458}{149} \le n$. -/
theorem ten_le_order_of_isEGR_three_five_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (h : IsEGR G n 3 5 4) : 10 ≤ n := by
  have hb := h.order_ge_spectral_five
  have h1458 : (1458 : ℝ) / 149 ≤ (n : ℝ) := by
    have heq :
        (3 * (3 : ℝ) ^ 6 + (3 : ℝ) ^ 5 - 3 * (3 : ℝ) ^ 4 + (3 : ℝ) ^ 3 -
            2 * (3 : ℝ) ^ 4 * (4 : ℝ) - (3 : ℝ) ^ 3 * (4 : ℝ)) /
          (2 * (3 : ℝ) ^ 4 + 3 * (3 : ℝ) ^ 3 - 8 * (3 : ℝ) ^ 2 + 5 * (3 : ℝ) - 1 -
            (4 : ℝ) ^ 2 - 2 * (3 : ℝ) * (4 : ℝ) + (4 : ℝ)) = 1458 / 149 := by norm_num
    simpa [heq] using hb
  have hlt : (9 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num : (9 : ℝ) < 1458 / 149) h1458
  have hnat : 9 < n := by exact_mod_cast hlt
  omega

/-- The Kneser graph $K(\mathrm{Fin}\,5, 2)$ (Petersen graph) is an extremal
$\mathrm{egr}(10, 3, 5, 4)$ graph. -/
theorem isExtremalEGR_kneser_five_two :
    IsExtremalEGR (SimpleGraph.kneserGraph (Fin 5) 2) 10 3 5 4 :=
  IsExtremalEGR.of_le_of_isEGR isEGR_kneser_five_two fun _ ⟨_, _, hH⟩ ↦
    ten_le_order_of_isEGR_three_five_four hH

/-- The generalized Petersen graph $GP(5, 2)$ is an extremal $\mathrm{egr}(10, 3, 5, 4)$ graph. -/
theorem isExtremalEGR_generalizedPetersen_five_two :
    IsExtremalEGR (SimpleGraph.generalizedPetersenGraph 5 2) 10 3 5 4 :=
  IsExtremalEGR.of_le_of_isEGR isEGR_generalizedPetersen_five_two fun _ ⟨_, _, hH⟩ ↦
    ten_le_order_of_isEGR_three_five_four hH

/-- The extremal order of $\mathrm{egr}(n, 3, 5, 4)$ graphs is $n(3, 5, 4) = 10$. -/
theorem extremalOrder_three_five_four : extremalOrder 3 5 4 = 10 :=
  isExtremalEGR_kneser_five_two.extremalOrder_eq

end GirthFiveAndPetersen

end Papers.arxiv_2305_17014
