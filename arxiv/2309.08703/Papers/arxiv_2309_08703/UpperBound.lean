module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, Amir Yehudayoff, "The
   discrepancy of greater-than", arXiv:2309.08703 (v1), https://arxiv.org/abs/2309.08703.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2309_08703.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Upper Bound on the Discrepancy of the Greater-Than Matrix

This module formalizes Section 1 ("The upper bound", `greater_than_discrepancy_2.tex`,
lines 197--325) of Srinivasan and Yehudayoff. Using the $n \times n$ skew-Hilbert matrix
$H_{j,k} = (n + \frac{1}{2} - j - k)^{-1}$, we prove:

1. Entrywise sign alignment $H_{j,k} G_{j,k} \geq 0$ and $|H_{j,k}| = H_{j,k} G_{j,k}$.
2. Titchmarsh's spectral/bilinear bound $|x^{\mathsf{T}} H y| \leq \pi \|x\|_2 \|y\|_2$ for
   all $x, y \in \mathbb{C}^n$, proved via an extended integer grid $J = [-N, N] \cap \mathbb{Z}$,
   $\sum_{\ell=0}^\infty (\ell + \frac{1}{2})^{-2} = \frac{\pi^2}{2}$, and telescoping partial
   fractions as $N \to \infty$.
3. The $\ell_1$-norm lower bound $\|H\|_1 \geq 2n(\ln n - 3)$ for all $n \geq 1$, via the exact
   anti-diagonal decomposition without double-counting the main anti-diagonal $\ell = 0$,
   together with `antiDiagonal_double_count_discrepancy` documenting the indexing typo in
   `greater_than_discrepancy_2.tex` lines 301--302.
4. The upper bound $\mathrm{disc}(G_n) \leq \frac{\pi}{2(\ln n - 3)}$ for all $n \geq 21$ using
   the normalized distribution $\mu^*_{j,k} = |H_{j,k}| / \|H\|_1$.

## Main declarations

- `skewHilbertMatrix`: the $n \times n$ matrix $H_{j,k} = (n + \frac{1}{2} - j - k)^{-1}$.
- `skewHilbertMatrix_mul_greaterThanHankel_nonneg`,
  `abs_skewHilbertMatrix_eq_mul_greaterThanHankel`: sign alignment with $G_n$.
- `skewHilbertMatrix_bilinear_le_pi`: bilinear bound by $\pi \|x\|_2 \|y\|_2$.
- `skewHilbertMatrix_l1Norm_ge`: $\ell_1$-norm lower bound $2n(\ln n - 3) \leq \|H\|_1$.
- `antiDiagonal_double_count_discrepancy`: verification of the $\ell = 0$ anti-diagonal count at
  $n = 1$.
- `skewHilbertL1Norm`, `hilbertPMF`: $\ell_1$-norm $\|H\|_1$ and normalized probability
  distribution $\mu^*_{j,k} = |H_{j,k}| / \|H\|_1$.
- `matrixDiscrepancy_greaterThanHankel_le`: upper bound
  $\mathrm{disc}(G_n) \leq \pi / (2(\ln n - 3))$ for $n \geq 21$.

## Source correspondence

- `skewHilbertMatrix`: Equation `(eqn:H)` (`greater_than_discrepancy_2.tex`, lines 201--205).
- `skewHilbertMatrix_mul_greaterThanHankel_nonneg`,
  `abs_skewHilbertMatrix_eq_mul_greaterThanHankel`: First claim (lines 209--211).
- `skewHilbertMatrix_bilinear_le_pi`: Claim `clm:titch` (lines 213--217, proof lines 240--289).
- `skewHilbertMatrix_l1Norm_ge`: Claim `clm:Hlarge` (lines 220--223, proof lines 293--310).
- `hilbertPMF`, `matrixDiscrepancy_greaterThanHankel_le`: Upper bound proof (lines 225--238).

## Formalization Notes

- In `greater_than_discrepancy_2.tex` lines 301--302, the anti-diagonal sum decomposes
  $\sum_{j,k} |H_{j,k}|$ as $\sum_{\ell=0}^{n-1} |n-\ell|/|\ell - \frac{1}{2}| +
  \sum_{\ell=0}^{n-1} |n-\ell|/(\ell + \frac{1}{2})$, which counts the main anti-diagonal
  $j + k = n + 1$ ($\ell = 0$) twice and omits absolute values on $\ell - \frac{1}{2}$ at
  $\ell = 0$ on line 303. The second sum runs over $1 \leq \ell \leq n - 1$; see
  `antiDiagonal_double_count_discrepancy`.
-/

public section

namespace Papers.arxiv_2309_08703

open scoped BigOperators Matrix

/-- The $n \times n$ skew-Hilbert matrix $H_n$, indexed by `Fin n` (representing $1$-indexed
$j, k \in \{1, \dots, n\}$), with $(j, k)$-entry $(n + \frac{1}{2} - j - k)^{-1}$. -/
noncomputable def skewHilbertMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ 1 / ((n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ))

theorem skewHilbertMatrix_def (n : ℕ) :
    skewHilbertMatrix n =
      Matrix.of fun j k ↦ 1 / ((n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ)) := by
  rfl

@[simp]
theorem skewHilbertMatrix_apply (n : ℕ) (j k : Fin n) :
    skewHilbertMatrix n j k = 1 / ((n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ)) := by
  rfl

/-- Every entry of $H_n$ has the same sign as the corresponding entry of $G_n$. -/
theorem skewHilbertMatrix_mul_greaterThanHankel_nonneg (n : ℕ) (j k : Fin n) :
    0 ≤ skewHilbertMatrix n j k * greaterThanHankel n j k := by
  simp only [skewHilbertMatrix_apply, greaterThanHankel_apply]
  split_ifs with h
  · have hle : (j.1 : ℝ) + (k.1 : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h
    have hden : 0 < (n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ) := by linarith
    positivity
  · have hgt : (n : ℝ) + 1 ≤ (j.1 : ℝ) + (k.1 : ℝ) + 2 := by
      have : n + 1 ≤ j.1 + k.1 + 2 := by omega
      exact_mod_cast this
    have hden : (n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ) < 0 := by linarith
    have hdiv : 1 / ((n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ)) < 0 :=
      div_neg_of_pos_of_neg zero_lt_one hden
    linarith

/-- Because $G_{j,k} \in \{-1, 1\}$ matches the sign of $H_{j,k}$, we have
$|H_{j,k}| = H_{j,k} G_{j,k}$. -/
theorem abs_skewHilbertMatrix_eq_mul_greaterThanHankel (n : ℕ) (j k : Fin n) :
    |skewHilbertMatrix n j k| = skewHilbertMatrix n j k * greaterThanHankel n j k := by
  simp only [skewHilbertMatrix_apply, greaterThanHankel_apply]
  split_ifs with h
  · have hle : (j.1 : ℝ) + (k.1 : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h
    have hden : 0 < (n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ) := by linarith
    rw [abs_of_pos (div_pos zero_lt_one hden), mul_one]
  · have hgt : (n : ℝ) + 1 ≤ (j.1 : ℝ) + (k.1 : ℝ) + 2 := by
      have : n + 1 ≤ j.1 + k.1 + 2 := by omega
      exact_mod_cast this
    have hden : (n : ℝ) + 1 / 2 - (j.1 + 1 : ℝ) - (k.1 + 1 : ℝ) < 0 := by linarith
    rw [abs_of_neg (div_neg_of_pos_of_neg zero_lt_one hden)]
    ring

/-! ### Titchmarsh's Bilinear Bound -/

private lemma partial_sum_zeta_two_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have htend := hasSum_zeta_two.tendsto_sum_nat
  have hmono : Monotone fun m : ℕ ↦ ∑ k ∈ Finset.range m, (1 : ℝ) / (k : ℝ) ^ 2 := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ by positivity
  exact hmono.ge_of_tendsto htend N

private lemma partial_sum_even_add_odd_le (M N : ℕ) (hMN : M ≤ N) :
    (1 / 4 : ℝ) * (∑ s ∈ Finset.range N, (1 : ℝ) / (s : ℝ) ^ 2) +
      (∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have hsplit : ∀ K : ℕ,
      ∑ k ∈ Finset.range (2 * K), (1 : ℝ) / (k : ℝ) ^ 2 =
        (1 / 4 : ℝ) * (∑ s ∈ Finset.range K, (1 : ℝ) / (s : ℝ) ^ 2) +
          (∑ s ∈ Finset.range K, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have h2 : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        Finset.sum_range_succ]
      push_cast
      ring
  have hle : ∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤
      ∑ s ∈ Finset.range N, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ by positivity
  calc
    (1 / 4 : ℝ) * (∑ s ∈ Finset.range N, (1 : ℝ) / (s : ℝ) ^ 2) +
        (∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2) ≤
      (1 / 4 : ℝ) * (∑ s ∈ Finset.range N, (1 : ℝ) / (s : ℝ) ^ 2) +
        (∑ s ∈ Finset.range N, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2) := by linarith
    _ = ∑ k ∈ Finset.range (2 * N), (1 : ℝ) / (k : ℝ) ^ 2 := (hsplit N).symm
    _ ≤ Real.pi ^ 2 / 6 := partial_sum_zeta_two_le (2 * N)

private lemma sum_one_div_add_half_sq_le (S : Finset ℕ) :
    ∑ s ∈ S, 1 / ((s : ℝ) + 1 / 2) ^ 2 ≤ Real.pi ^ 2 / 2 := by
  let M : ℕ := S.sup id + 1
  have hsub : S ⊆ Finset.range M := by
    intro s hs
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)
  have hodd : ∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 8 := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ (1 / 4 : ℝ) * (∑ s ∈ Finset.range N, (1 : ℝ) / (s : ℝ) ^ 2) +
          (∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2))
        Filter.atTop
        (nhds ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6) +
          (∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2))) :=
      (hasSum_zeta_two.tendsto_sum_nat.const_mul (1 / 4 : ℝ)).add tendsto_const_nhds
    have hbound :
        (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) +
          (∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 :=
      le_of_tendsto hlim
        (Filter.eventually_atTop.mpr ⟨M, fun N hN ↦ partial_sum_even_add_odd_le M N hN⟩)
    linarith
  calc
    ∑ s ∈ S, 1 / ((s : ℝ) + 1 / 2) ^ 2 ≤
        ∑ s ∈ Finset.range M, 1 / ((s : ℝ) + 1 / 2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 4 * ∑ s ∈ Finset.range M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hne1 : (s : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hne2 : 2 * (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ 4 * (Real.pi ^ 2 / 8) := by linarith
    _ = Real.pi ^ 2 / 2 := by ring

private def foldIntNat (d : ℤ) : ℕ :=
  if 0 ≤ d then d.toNat else (-1 - d).toNat

private lemma foldIntNat_sq (d : ℤ) :
    ((foldIntNat d : ℝ) + 1 / 2) ^ 2 = ((d : ℝ) + 1 / 2) ^ 2 := by
  unfold foldIntNat
  split_ifs with h
  · have hcast : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hcast]
  · push Not at h
    have hnonneg : 0 ≤ -1 - d := by omega
    have hcast : ((-1 - d).toNat : ℝ) = -1 - (d : ℝ) := by
      have h1 : (((-1 - d).toNat : ℤ) : ℝ) = ((-1 - d : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      push_cast at h1
      exact h1
    rw [hcast]
    ring

private lemma diag_grid_sum_le (n : ℕ) (r : ℤ) (J : Finset ℤ) :
    ∑ m ∈ J, 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2 ≤ Real.pi ^ 2 := by
  let f : ℤ → ℕ := fun m ↦ foldIntNat ((n : ℤ) - m - r)
  let S : Finset ℕ := J.image f
  have hfib : ∑ m ∈ J, 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2 =
      ∑ s ∈ S, ∑ m ∈ J with f m = s, 1 / ((s : ℝ) + 1 / 2) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S)
      (fun m hm ↦ Finset.mem_image_of_mem f hm)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hfm : f m = s := (Finset.mem_filter.mp hm).2
    have hsq := foldIntNat_sq ((n : ℤ) - m - r)
    have hcast : (((n : ℤ) - m - r : ℤ) : ℝ) + 1 / 2 =
        (n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ) := by push_cast; ring
    rw [← hfm]
    dsimp [f]
    rw [hsq, hcast]
  have hcard : ∀ s : ℕ, ({m ∈ J | f m = s} : Finset ℤ).card ≤ 2 := by
    intro s
    have hsub : {m ∈ J | f m = s} ⊆
        ({(n : ℤ) - r - (s : ℤ), (n : ℤ) - r + 1 + (s : ℤ)} : Finset ℤ) := by
      intro m hm
      have hfm : foldIntNat ((n : ℤ) - m - r) = s := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      unfold foldIntNat at hfm
      split_ifs at hfm with h0
      · left
        have : (n : ℤ) - m - r = (s : ℤ) := by omega
        omega
      · right
        have : (n : ℤ) - m - r = -1 - (s : ℤ) := by omega
        omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  calc
    ∑ m ∈ J, 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2 =
        ∑ s ∈ S, ∑ _m ∈ J with f _m = s, 1 / ((s : ℝ) + 1 / 2) ^ 2 := hfib
    _ ≤ ∑ s ∈ S, 2 * (1 / ((s : ℝ) + 1 / 2) ^ 2) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard s) (by positivity)
    _ = 2 * ∑ s ∈ S, 1 / ((s : ℝ) + 1 / 2) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 2 * (Real.pi ^ 2 / 2) := by linarith [sum_one_div_add_half_sq_le S]
    _ = Real.pi ^ 2 := by ring

private lemma shift_Icc_sum (a b c : ℤ) (g : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc a b, g (m + c) = ∑ z ∈ Finset.Icc (a + c) (b + c), g z := by
  refine Finset.sum_bij (fun m _ ↦ m + c) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    refine ⟨z - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma offdiag_grid_sum_abs_le_of_lt (n : ℕ) {a b : ℤ}
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hab : a < b) {N : ℕ} (hN : n + 2 ≤ N) :
    |∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ))) *
        (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)))| ≤ 2 / ((N : ℝ) - (n : ℝ)) := by
  let g : ℤ → ℝ := fun z ↦ 1 / ((n : ℝ) + 1 / 2 - (z : ℝ))
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have hpf : ∀ m : ℤ,
      (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ))) *
        (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ))) =
      (1 / ((b : ℝ) - (a : ℝ))) * (g (m + b) - g (m + a)) := by
    intro m
    dsimp [g]
    push_cast
    have hne1 : (n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ) ≠ 0 := by
      intro h
      have : 2 * ((n : ℤ) - m - a) + 1 = 0 := by
        have h' : ((2 * ((n : ℤ) - m - a) + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast h'
      omega
    have hne2 : (n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ) ≠ 0 := by
      intro h
      have : 2 * ((n : ℤ) - m - b) + 1 = 0 := by
        have h' : ((2 * ((n : ℤ) - m - b) + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast h'
      omega
    have hne3 : (b : ℝ) - (a : ℝ) ≠ 0 := hba_pos.ne'
    have ha_eq : (n : ℝ) + 1 / 2 - ((m : ℝ) + (a : ℝ)) = (n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ) := by
      ring
    have hb_eq : (n : ℝ) + 1 / 2 - ((m : ℝ) + (b : ℝ)) = (n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ) := by
      ring
    rw [ha_eq, hb_eq]
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) ?_
    have hA : 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) *
        ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) = 1 := one_div_mul_cancel hne1
    have hB : 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) *
        ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) = 1 := one_div_mul_cancel hne2
    have hC : 1 / ((b : ℝ) - (a : ℝ)) * ((b : ℝ) - (a : ℝ)) = 1 := one_div_mul_cancel hne3
    calc
      1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) *
          (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ))) *
          (((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) *
            ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) * ((b : ℝ) - (a : ℝ))) =
        (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) *
            ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ))) *
          (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) *
            ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ))) * ((b : ℝ) - (a : ℝ)) := by ring
      _ = (b : ℝ) - (a : ℝ) := by rw [hA, hB]; ring
      _ = (1 / ((b : ℝ) - (a : ℝ)) * ((b : ℝ) - (a : ℝ))) *
            ((1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) *
              ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ))) *
              ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) -
             (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) *
              ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ))) *
              ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ))) := by rw [hA, hB, hC]; ring
      _ = 1 / ((b : ℝ) - (a : ℝ)) *
            (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) -
              1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ))) *
            (((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ)) *
              ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)) * ((b : ℝ) - (a : ℝ))) := by ring
  have hsum_eq :
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (a : ℝ))) *
          (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (b : ℝ)))) =
      (1 / ((b : ℝ) - (a : ℝ))) *
        ((∑ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), g z) -
          (∑ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), g z)) := by
    simp_rw [hpf, ← Finset.mul_sum, Finset.sum_sub_distrib, shift_Icc_sum]
    congr 1
    have h1 : Finset.Icc (-(N : ℤ) + a) ((N : ℤ) + a) =
        Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1) ∪
          Finset.Icc (-(N : ℤ) + b) ((N : ℤ) + a) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hd1 : Disjoint (Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1))
        (Finset.Icc (-(N : ℤ) + b) ((N : ℤ) + a)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_Icc] at hz1 hz2
      omega
    have h2 : Finset.Icc (-(N : ℤ) + b) ((N : ℤ) + b) =
        Finset.Icc (-(N : ℤ) + b) ((N : ℤ) + a) ∪
          Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hd2 : Disjoint (Finset.Icc (-(N : ℤ) + b) ((N : ℤ) + a))
        (Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_Icc] at hz1 hz2
      omega
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
    ring
  have hNn : (0 : ℝ) < (N : ℝ) - (n : ℝ) := by
    have : (n : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hg_left : ∀ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1),
      |g z| ≤ 1 / ((N : ℝ) - (n : ℝ)) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    have hz_le : (z : ℝ) ≤ -(N : ℝ) + (n : ℝ) := by
      have : z ≤ -(N : ℤ) + (n : ℤ) := by omega
      exact_mod_cast this
    have hden : (N : ℝ) - (n : ℝ) ≤ (n : ℝ) + 1 / 2 - (z : ℝ) := by linarith
    dsimp [g]
    rw [abs_of_pos (div_pos zero_lt_one (lt_of_lt_of_le hNn hden))]
    exact one_div_le_one_div_of_le hNn hden
  have hg_right : ∀ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b),
      |g z| ≤ 1 / ((N : ℝ) - (n : ℝ)) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    have hz_ge : (N : ℝ) + 2 ≤ (z : ℝ) := by
      have : (N : ℤ) + 2 ≤ z := by omega
      exact_mod_cast this
    have hden : (N : ℝ) - (n : ℝ) ≤ -((n : ℝ) + 1 / 2 - (z : ℝ)) := by linarith
    dsimp [g]
    rw [one_div, abs_inv, ← abs_neg,
      abs_of_pos (lt_of_lt_of_le hNn hden), ← one_div]
    exact one_div_le_one_div_of_le hNn hden
  have hcard1 : ((Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1)).card : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Int.card_Icc]
    have hdiff : 0 ≤ -(N : ℤ) + b - 1 + 1 - (-(N : ℤ) + a) := by omega
    have hcast : (((-(N : ℤ) + b - 1 + 1 - (-(N : ℤ) + a)).toNat : ℤ) : ℝ) =
        (((-(N : ℤ) + b - 1 + 1 - (-(N : ℤ) + a)) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiff
    push_cast at hcast
    linarith
  have hcard2 : ((Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b)).card : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Int.card_Icc]
    have hdiff : 0 ≤ (N : ℤ) + b + 1 - ((N : ℤ) + a + 1) := by omega
    have hcast : ((((N : ℤ) + b + 1 - ((N : ℤ) + a + 1)).toNat : ℤ) : ℝ) =
        ((((N : ℤ) + b + 1 - ((N : ℤ) + a + 1)) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiff
    push_cast at hcast
    linarith
  rw [hsum_eq, abs_mul, abs_of_pos (div_pos zero_lt_one hba_pos)]
  have htri :
      |(∑ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), g z) -
        (∑ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), g z)| ≤
      2 * ((b : ℝ) - (a : ℝ)) * (1 / ((N : ℝ) - (n : ℝ))) := by
    calc
      |(∑ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), g z) -
          (∑ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), g z)| ≤
        |∑ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), g z| +
          |∑ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), g z| := abs_sub _ _
      _ ≤ (∑ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), |g z|) +
            (∑ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), |g z|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), 1 / ((N : ℝ) - (n : ℝ))) +
            (∑ _z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), 1 / ((N : ℝ) - (n : ℝ))) :=
          add_le_add (Finset.sum_le_sum hg_right) (Finset.sum_le_sum hg_left)
      _ = ((b : ℝ) - (a : ℝ)) * (1 / ((N : ℝ) - (n : ℝ))) +
            ((b : ℝ) - (a : ℝ)) * (1 / ((N : ℝ) - (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard2, Finset.sum_const, nsmul_eq_mul, hcard1]
      _ = 2 * ((b : ℝ) - (a : ℝ)) * (1 / ((N : ℝ) - (n : ℝ))) := by ring
  calc
    1 / ((b : ℝ) - (a : ℝ)) *
        |(∑ z ∈ Finset.Icc ((N : ℤ) + a + 1) ((N : ℤ) + b), g z) -
          (∑ z ∈ Finset.Icc (-(N : ℤ) + a) (-(N : ℤ) + b - 1), g z)| ≤
      1 / ((b : ℝ) - (a : ℝ)) * (2 * ((b : ℝ) - (a : ℝ)) * (1 / ((N : ℝ) - (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 2 / ((N : ℝ) - (n : ℝ)) := by
        have hne : (b : ℝ) - (a : ℝ) ≠ 0 := hba_pos.ne'
        field_simp

private lemma offdiag_grid_sum_abs_le (n : ℕ) {r₁ r₂ : ℤ}
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ n) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ n) (hne : r₁ ≠ r₂) {N : ℕ} (hN : n + 2 ≤ N) :
    |∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₁ : ℝ))) *
        (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ)))| ≤ 2 / ((N : ℝ) - (n : ℝ)) := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact offdiag_grid_sum_abs_le_of_lt n hr₁ hr₂ hlt hN
  · exact absurd rfl hne
  · simp_rw [mul_comm (1 / ((n : ℝ) + 1 / 2 - _ - (r₁ : ℝ)))]
    exact offdiag_grid_sum_abs_le_of_lt n hr₂ hr₁ hgt hN

private lemma skewHilbertMatrix_real_l2_bound (n : ℕ) (u : Fin n → ℝ) :
    ∑ j : Fin n, (∑ k : Fin n, skewHilbertMatrix n j k * u k) ^ 2 ≤
      Real.pi ^ 2 * ∑ k : Fin n, u k ^ 2 := by
  let offMass : ℝ := ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.erase k₁, |u k₁| * |u k₂|
  have hN_bound : ∀ N : ℕ, n + 2 ≤ N →
      ∑ j : Fin n, (∑ k : Fin n, skewHilbertMatrix n j k * u k) ^ 2 ≤
        Real.pi ^ 2 * (∑ k : Fin n, u k ^ 2) + (2 / ((N : ℝ) - (n : ℝ))) * offMass := by
    intro N hN
    let J : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let ι : Fin n → ℤ := fun j ↦ (j.1 : ℤ) + 1
    have hι_mem : ∀ j : Fin n, ι j ∈ J := by
      intro j
      rw [Finset.mem_Icc]
      have hj : j.1 < n := j.2
      dsimp [ι]
      omega
    have hι_inj : Function.Injective ι := by
      intro j₁ j₂ h
      ext
      dsimp [ι] at h
      omega
    let uExt : ℤ → ℝ := fun r ↦ ∑ k : Fin n, if r = ι k then u k else 0
    have huExt_apply : ∀ k : Fin n, uExt (ι k) = u k := by
      intro k
      dsimp [uExt]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hne : ι k ≠ ι k' := fun h ↦ hk' (hι_inj h.symm)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have huExt_zero : ∀ r : ℤ, (∀ k : Fin n, r ≠ ι k) → uExt r = 0 := by
      intro r hr
      dsimp [uExt]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hr k)
    have hinner : ∀ m : ℤ,
        (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ))) * uExt r) =
          ∑ k : Fin n, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k : ℝ))) * u k := by
      intro m
      rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun k _ ↦ hι_mem k)]
      · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hι_inj h)]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [huExt_apply]
      · intro r _ hr_not
        have hnone : ∀ k : Fin n, r ≠ ι k := fun k hk ↦
          hr_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
        rw [huExt_zero r hnone, mul_zero]
    have hstep1 :
        ∑ j : Fin n, (∑ k : Fin n, skewHilbertMatrix n j k * u k) ^ 2 ≤
          ∑ m ∈ J, (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ))) * uExt r) ^ 2 := by
      calc
        ∑ j : Fin n, (∑ k : Fin n, skewHilbertMatrix n j k * u k) ^ 2 =
            ∑ j : Fin n,
              (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (ι j : ℝ) - (r : ℝ))) * uExt r) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hinner]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [skewHilbertMatrix_apply, ι]
          push_cast
          ring_nf
        _ = ∑ m ∈ Finset.univ.image ι,
              (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ))) * uExt r) ^ 2 := by
          rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hι_inj h)]
        _ ≤ ∑ m ∈ J,
              (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ))) * uExt r) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun j _ ↦ hι_mem j)
            (fun _ _ _ ↦ sq_nonneg _)
    have hexpand :
        ∑ m ∈ J, (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ))) * uExt r) ^ 2 =
          (∑ r ∈ J, uExt r ^ 2 *
            (∑ m ∈ J, 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2)) +
          (∑ r₁ ∈ J, ∑ r₂ ∈ J.erase r₁, uExt r₁ * uExt r₂ *
            (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₁ : ℝ))) *
              (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ))))) := by
      have hsq : ∀ m ∈ J,
          (∑ r ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ))) * uExt r) ^ 2 =
            (∑ r ∈ J, uExt r ^ 2 * (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2)) +
            (∑ r₁ ∈ J, ∑ r₂ ∈ J.erase r₁, uExt r₁ * uExt r₂ *
              ((1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₁ : ℝ))) *
                (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ))))) := by
        intro m _
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
        rw [← Finset.add_sum_erase J _ hr₁]
        congr 1
        · rw [one_div]
          ring_nf
          rw [inv_pow]
          ring
        · refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ ↦ by rw [← Finset.mul_sum]
    have hdiag_sum :
        (∑ r ∈ J, uExt r ^ 2 *
          (∑ m ∈ J, 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2)) ≤
        Real.pi ^ 2 * ∑ k : Fin n, u k ^ 2 := by
      calc
        ∑ r ∈ J, uExt r ^ 2 * (∑ m ∈ J, 1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r : ℝ)) ^ 2) ≤
            ∑ r ∈ J, uExt r ^ 2 * Real.pi ^ 2 :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (diag_grid_sum_le n r J) (sq_nonneg _)
        _ = Real.pi ^ 2 * ∑ r ∈ J, uExt r ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
        _ = Real.pi ^ 2 * ∑ k : Fin n, u k ^ 2 := by
          congr 1
          rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun k _ ↦ hι_mem k)]
          · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hι_inj h)]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [huExt_apply]
          · intro r _ hr_not
            have hnone : ∀ k : Fin n, r ≠ ι k := fun k hk ↦
              hr_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
            rw [huExt_zero r hnone, sq, mul_zero]
    have hoff_eq :
        (∑ r₁ ∈ J, ∑ r₂ ∈ J.erase r₁, uExt r₁ * uExt r₂ *
          (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₁ : ℝ))) *
            (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ))))) =
        ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.erase k₁, u k₁ * u k₂ *
          (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₁ : ℝ))) *
            (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₂ : ℝ)))) := by
      have houter :
          (∑ r₁ ∈ J, ∑ r₂ ∈ J.erase r₁, uExt r₁ * uExt r₂ *
            (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₁ : ℝ))) *
              (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ))))) =
          ∑ k₁ : Fin n, ∑ r₂ ∈ J.erase (ι k₁), u k₁ * uExt r₂ *
            (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₁ : ℝ))) *
              (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ)))) := by
        rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun k _ ↦ hι_mem k)]
        · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hι_inj h)]
          refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [huExt_apply]
        · intro r₁ _ hr₁_not
          have hnone : ∀ k : Fin n, r₁ ≠ ι k := fun k hk ↦
            hr₁_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
          rw [huExt_zero r₁ hnone]
          simp
      rw [houter]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hsub2 : (Finset.univ.erase k₁).image ι ⊆ J.erase (ι k₁) := by
        intro r₂ hr₂
        rcases Finset.mem_image.mp hr₂ with ⟨k₂, hk₂, rfl⟩
        rw [Finset.mem_erase] at hk₂ ⊢
        exact ⟨fun h ↦ hk₂.1 (hι_inj h), hι_mem k₂⟩
      rw [← Finset.sum_subset hsub2]
      · rw [Finset.sum_image (fun k₂ _ k₂' _ h ↦ hι_inj h)]
        refine Finset.sum_congr rfl fun k₂ _ ↦ by rw [huExt_apply]
      · intro r₂ hr₂ hr₂_not
        have hnone : ∀ k : Fin n, r₂ ≠ ι k := by
          intro k hk
          by_cases hkk₁ : k = k₁
          · rw [Finset.mem_erase] at hr₂
            exact hr₂.1 (hk.trans (congrArg ι hkk₁))
          · exact hr₂_not (Finset.mem_image.mpr
              ⟨k, Finset.mem_erase.mpr ⟨hkk₁, Finset.mem_univ k⟩, hk.symm⟩)
        rw [huExt_zero r₂ hnone]
        ring
    have hoff_sum :
        (∑ r₁ ∈ J, ∑ r₂ ∈ J.erase r₁, uExt r₁ * uExt r₂ *
          (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₁ : ℝ))) *
            (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (r₂ : ℝ))))) ≤
        (2 / ((N : ℝ) - (n : ℝ))) * offMass := by
      rw [hoff_eq]
      dsimp [offMass]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k₂ hk₂ ↦ ?_
      have hne : ι k₁ ≠ ι k₂ := fun h ↦ (Finset.mem_erase.mp hk₂).1 (hι_inj h).symm
      have hr₁ : 1 ≤ ι k₁ ∧ ι k₁ ≤ n := ⟨by dsimp [ι]; omega, by dsimp [ι]; have := k₁.2; omega⟩
      have hr₂ : 1 ≤ ι k₂ ∧ ι k₂ ≤ n := ⟨by dsimp [ι]; omega, by dsimp [ι]; have := k₂.2; omega⟩
      have habs := offdiag_grid_sum_abs_le n hr₁ hr₂ hne hN
      calc
        u k₁ * u k₂ *
            (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₁ : ℝ))) *
              (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₂ : ℝ)))) ≤
          |u k₁ * u k₂ *
            (∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₁ : ℝ))) *
              (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₂ : ℝ))))| := le_abs_self _
        _ = |u k₁| * |u k₂| *
              |∑ m ∈ J, (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₁ : ℝ))) *
                (1 / ((n : ℝ) + 1 / 2 - (m : ℝ) - (ι k₂ : ℝ)))| := by
            rw [abs_mul, abs_mul]
        _ ≤ |u k₁| * |u k₂| * (2 / ((N : ℝ) - (n : ℝ))) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = 2 / ((N : ℝ) - (n : ℝ)) * (|u k₁| * |u k₂|) := by ring
    linarith
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ Real.pi ^ 2 * (∑ k : Fin n, u k ^ 2) + (2 / ((N : ℝ) - (n : ℝ))) * offMass)
      Filter.atTop
      (nhds (Real.pi ^ 2 * (∑ k : Fin n, u k ^ 2))) := by
    have hsub : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) - (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-(n : ℝ)) tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ 2 / ((N : ℝ) - (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsub
    simpa using tendsto_const_nhds.add (hdiv.mul_const offMass)
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n + 2, fun N hN ↦ hN_bound N hN⟩)

/-- Titchmarsh's bilinear inequality for the skew-Hilbert matrix $H_n$ (`clm:titch`,
`greater_than_discrepancy_2.tex`, lines 213--217):
$|x^{\mathsf{T}} H_n y| \leq \pi \|x\|_2 \|y\|_2$ for all $x, y \in \mathbb{C}^n$. -/
theorem skewHilbertMatrix_bilinear_le_pi (n : ℕ) (x y : Fin n → ℂ) :
    ‖∑ j : Fin n, ∑ k : Fin n, (skewHilbertMatrix n j k : ℂ) * x j * y k‖ ≤
      Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) := by
  let w : Fin n → ℂ := fun j ↦ ∑ k : Fin n, (skewHilbertMatrix n j k : ℂ) * y k
  have hw_re : ∀ j : Fin n, (w j).re = ∑ k : Fin n, skewHilbertMatrix n j k * (y k).re := by
    intro j
    simp only [w, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hw_im : ∀ j : Fin n, (w j).im = ∑ k : Fin n, skewHilbertMatrix n j k * (y k).im := by
    intro j
    simp only [w, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hw_norm_sq : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ Real.pi ^ 2 * ∑ k : Fin n, ‖y k‖ ^ 2 := by
    have h1 := skewHilbertMatrix_real_l2_bound n (fun k ↦ (y k).re)
    have h2 := skewHilbertMatrix_real_l2_bound n (fun k ↦ (y k).im)
    have hsplit_w : ∀ j : Fin n, ‖w j‖ ^ 2 = (w j).re ^ 2 + (w j).im ^ 2 := by
      intro j
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsplit_y : ∀ k : Fin n, ‖y k‖ ^ 2 = (y k).re ^ 2 + (y k).im ^ 2 := by
      intro k
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsum_w :
        ∑ j : Fin n, ‖w j‖ ^ 2 =
          (∑ j : Fin n, (∑ k : Fin n, skewHilbertMatrix n j k * (y k).re) ^ 2) +
            (∑ j : Fin n, (∑ k : Fin n, skewHilbertMatrix n j k * (y k).im) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsplit_w j, hw_re j, hw_im j]
    have hsum_y :
        Real.pi ^ 2 * ∑ k : Fin n, ‖y k‖ ^ 2 =
          Real.pi ^ 2 * (∑ k : Fin n, (y k).re ^ 2) +
            Real.pi ^ 2 * (∑ k : Fin n, (y k).im ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hsplit_y k
    linarith
  have hbil_eq :
      (∑ j : Fin n, ∑ k : Fin n, (skewHilbertMatrix n j k : ℂ) * x j * y k) =
        ∑ j : Fin n, x j * w j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcs_sq :
      (∑ j : Fin n, ‖x j‖ * ‖w j‖) ^ 2 ≤
        (∑ j : Fin n, ‖x j‖ ^ 2) * (Real.pi ^ 2 * ∑ k : Fin n, ‖y k‖ ^ 2) := by
    calc
      (∑ j : Fin n, ‖x j‖ * ‖w j‖) ^ 2 ≤
          (∑ j : Fin n, ‖x j‖ ^ 2) * (∑ j : Fin n, ‖w j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖x j‖) (fun j ↦ ‖w j‖)
      _ ≤ (∑ j : Fin n, ‖x j‖ ^ 2) * (Real.pi ^ 2 * ∑ k : Fin n, ‖y k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw_norm_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs :
      ∑ j : Fin n, ‖x j‖ * ‖w j‖ ≤
        Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) := by
    calc
      ∑ j : Fin n, ‖x j‖ * ‖w j‖ = Real.sqrt ((∑ j : Fin n, ‖x j‖ * ‖w j‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
      _ ≤ Real.sqrt ((∑ j : Fin n, ‖x j‖ ^ 2) * (Real.pi ^ 2 * ∑ k : Fin n, ‖y k‖ ^ 2)) :=
        Real.sqrt_le_sqrt hcs_sq
      _ = Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
        ring
  calc
    ‖∑ j : Fin n, ∑ k : Fin n, (skewHilbertMatrix n j k : ℂ) * x j * y k‖ =
        ‖∑ j : Fin n, x j * w j‖ := by rw [hbil_eq]
    _ ≤ ∑ j : Fin n, ‖x j * w j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖x j‖ * ‖w j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) := hcs

/-! ### $\ell_1$-Norm Lower Bound via Anti-Diagonal Decomposition -/

private lemma antiDiagonal_card_lower (n s : ℕ) (hs : s < n) :
    ({p : Fin n × Fin n | p.1.1 + p.2.1 = s} : Finset (Fin n × Fin n)).card = s + 1 := by
  let ι : ℕ → Fin n × Fin n := fun i ↦
    (⟨min i (n - 1), by omega⟩, ⟨min (s - i) (n - 1), by omega⟩)
  have heq : ({p : Fin n × Fin n | p.1.1 + p.2.1 = s} : Finset (Fin n × Fin n)) =
      (Finset.range (s + 1)).image ι := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    have hp1 : p.1.1 < n := p.1.2
    have hp2 : p.2.1 < n := p.2.2
    constructor
    · intro hp
      refine ⟨p.1.1, by omega, ?_⟩
      ext <;> dsimp [ι] <;> omega
    · rintro ⟨i, hi, rfl⟩
      dsimp [ι]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
  have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) h
  dsimp [ι] at h1
  omega

private lemma antiDiagonal_card_upper (n s : ℕ) (hs1 : n ≤ s) (hs2 : s < 2 * n - 1) :
    ({p : Fin n × Fin n | p.1.1 + p.2.1 = s} : Finset (Fin n × Fin n)).card = 2 * n - 1 - s := by
  let ι : ℕ → Fin n × Fin n := fun t ↦
    (⟨min (s - (n - 1) + t) (n - 1), by omega⟩, ⟨min (n - 1 - t) (n - 1), by omega⟩)
  have heq : ({p : Fin n × Fin n | p.1.1 + p.2.1 = s} : Finset (Fin n × Fin n)) =
      (Finset.range (2 * n - 1 - s)).image ι := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    have hp1 : p.1.1 < n := p.1.2
    have hp2 : p.2.1 < n := p.2.2
    constructor
    · intro hp
      refine ⟨n - 1 - p.2.1, by omega, ?_⟩
      ext <;> dsimp [ι] <;> omega
    · rintro ⟨t, ht, rfl⟩
      dsimp [ι]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ h
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) h
  dsimp [ι] at h1
  omega

private lemma skewHilbertMatrix_l1Norm_exact (n : ℕ) (hn : 1 ≤ n) :
    (∑ j : Fin n, ∑ k : Fin n, |skewHilbertMatrix n j k|) =
      2 * (n : ℝ) +
        ∑ ℓ ∈ Finset.Icc 1 (n - 1),
          (((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) +
            ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2)) := by
  let diagIdx : Fin n × Fin n → ℕ := fun p ↦ p.1.1 + p.2.1
  have hmaps :
      ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), diagIdx p ∈ Finset.range (2 * n - 1) := by
    intro p _
    rw [Finset.mem_range]
    have h1 := p.1.2
    have h2 := p.2.2
    dsimp [diagIdx]
    omega
  have hfib :
      (∑ j : Fin n, ∑ k : Fin n, |skewHilbertMatrix n j k|) =
        ∑ s ∈ Finset.range (2 * n - 1),
          (({p : Fin n × Fin n | diagIdx p = s} : Finset (Fin n × Fin n)).card : ℝ) /
            |(n : ℝ) - 3 / 2 - (s : ℝ)| := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to (g := diagIdx) (t := Finset.range (2 * n - 1)) hmaps]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∀ p ∈ ({p : Fin n × Fin n | diagIdx p = s} : Finset (Fin n × Fin n)),
        |skewHilbertMatrix n p.1 p.2| = 1 / |(n : ℝ) - 3 / 2 - (s : ℝ)| := by
      intro p hp
      have hps : p.1.1 + p.2.1 = s := (Finset.mem_filter.mp hp).2
      have hcast : (p.1.1 : ℝ) + (p.2.1 : ℝ) = (s : ℝ) := by exact_mod_cast hps
      simp only [skewHilbertMatrix_apply, one_div, abs_inv]
      congr 2
      calc
        (n : ℝ) + 2⁻¹ - (p.1.1 + 1 : ℝ) - (p.2.1 + 1 : ℝ) =
            (n : ℝ) - 3 * 2⁻¹ - ((p.1.1 : ℝ) + (p.2.1 : ℝ)) := by ring
        _ = (n : ℝ) - 3 * 2⁻¹ - (s : ℝ) := by rw [hcast]
        _ = (n : ℝ) - 3 / 2 - (s : ℝ) := by norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsplit : Finset.range (2 * n - 1) = Finset.range n ∪ Finset.Ico n (2 * n - 1) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n (2 * n - 1)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_range] at hs1
    rw [Finset.mem_Ico] at hs2
    omega
  rw [hfib, hsplit, Finset.sum_union hdisj]
  have hlow :
      (∑ s ∈ Finset.range n,
        (({p : Fin n × Fin n | diagIdx p = s} : Finset (Fin n × Fin n)).card : ℝ) /
          |(n : ℝ) - 3 / 2 - (s : ℝ)|) =
      2 * (n : ℝ) + ∑ ℓ ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) := by
    have hbij :
        (∑ s ∈ Finset.range n,
          (({p : Fin n × Fin n | diagIdx p = s} : Finset (Fin n × Fin n)).card : ℝ) /
            |(n : ℝ) - 3 / 2 - (s : ℝ)|) =
        ∑ ℓ ∈ Finset.Icc 0 (n - 1), ((n : ℝ) - (ℓ : ℝ)) / |(ℓ : ℝ) - 1 / 2| := by
      refine Finset.sum_bij (fun s _ ↦ n - 1 - s) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mem_Icc]
        omega
      · intro s₁ hs₁ s₂ hs₂ h
        rw [Finset.mem_range] at hs₁ hs₂
        omega
      · intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        refine ⟨n - 1 - ℓ, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [antiDiagonal_card_lower n s hs]
        have hcast1 : ((s + 1 : ℕ) : ℝ) = (n : ℝ) - ((n - 1 - s : ℕ) : ℝ) := by
          have hnat : ((s + 1 + (n - 1 - s) : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast (by omega : s + 1 + (n - 1 - s) = n)
          push_cast at hnat ⊢
          linarith
        have hcast2 : (n : ℝ) - 3 / 2 - (s : ℝ) = ((n - 1 - s : ℕ) : ℝ) - 1 / 2 := by
          have hnat : ((s + (n - 1 - s) + 1 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast (by omega : s + (n - 1 - s) + 1 = n)
          push_cast at hnat
          calc
            (n : ℝ) - 3 / 2 - (s : ℝ) =
                ((s : ℝ) + ((n - 1 - s : ℕ) : ℝ) + 1) - 3 / 2 - (s : ℝ) := by rw [hnat]
            _ = ((n - 1 - s : ℕ) : ℝ) - 1 / 2 := by ring
        rw [hcast1, hcast2]
    rw [hbij]
    have h0_mem : (0 : ℕ) ∈ Finset.Icc 0 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    have herase : (Finset.Icc 0 (n - 1)).erase 0 = Finset.Icc 1 (n - 1) := by
      ext ℓ
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ h0_mem, herase]
    congr 1
    · norm_num
      ring
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
        have : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        exact_mod_cast this
      rw [abs_of_pos (by linarith)]
  have hhigh :
      (∑ s ∈ Finset.Ico n (2 * n - 1),
        (({p : Fin n × Fin n | diagIdx p = s} : Finset (Fin n × Fin n)).card : ℝ) /
          |(n : ℝ) - 3 / 2 - (s : ℝ)|) =
      ∑ ℓ ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2) := by
    refine Finset.sum_bij (fun s _ ↦ s - (n - 1)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_Icc]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      rw [Finset.mem_Ico] at hs₁ hs₂
      omega
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      refine ⟨n - 1 + ℓ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Ico] at hs
      rw [antiDiagonal_card_upper n s hs.1 hs.2]
      have hcast1 : ((2 * n - 1 - s : ℕ) : ℝ) = (n : ℝ) - ((s - (n - 1) : ℕ) : ℝ) := by
        have hnat : ((2 * n - 1 - s : ℕ) : ℝ) + ((s - (n - 1) : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : (2 * n - 1 - s) + (s - (n - 1)) = n)
        linarith
      have hcast2 : (n : ℝ) - 3 / 2 - (s : ℝ) = -(((s - (n - 1) : ℕ) : ℝ) + 1 / 2) := by
        have hnat : (s : ℝ) + 1 = (n : ℝ) + ((s - (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : s + 1 = n + (s - (n - 1)))
        calc
          (n : ℝ) - 3 / 2 - (s : ℝ) = (n : ℝ) - 1 / 2 - ((s : ℝ) + 1) := by ring
          _ = (n : ℝ) - 1 / 2 - ((n : ℝ) + ((s - (n - 1) : ℕ) : ℝ)) := by rw [hnat]
          _ = -(((s - (n - 1) : ℕ) : ℝ) + 1 / 2) := by ring
      rw [hcast1, hcast2, abs_neg, abs_of_pos (by positivity)]
  rw [hlow, hhigh, Finset.sum_add_distrib]
  ring

private lemma log_le_harmonic_sum (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (ℓ : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := hm
      have hstep : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have hpos : 0 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
        calc
          Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
          _ = (1 : ℝ) / (m : ℝ) := by
            push_cast
            have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
            field_simp
            ring
      have hicc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext ℓ
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Nat.add_sub_cancel, hicc, Finset.sum_insert hnotmem]
      linarith [ih hm1]

/-- $\ell_1$-norm lower bound for $H_n$ (`clm:Hlarge`, `greater_than_discrepancy_2.tex`,
lines 220--223): $\|H_n\|_1 \geq 2n(\ln n - 3)$ for every $n \geq 1$. -/
theorem skewHilbertMatrix_l1Norm_ge (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * (Real.log n - 3) ≤ ∑ j : Fin n, ∑ k : Fin n, |skewHilbertMatrix n j k| := by
  rw [skewHilbertMatrix_l1Norm_exact n hn]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 (n - 1),
      (n : ℝ) / (ℓ : ℝ) + (n : ℝ) / ((ℓ : ℝ) + 1) - 2 ≤
        ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) + ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2) := by
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_mem.1
    have hℓn : (ℓ : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((ℓ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ℓ + 1 ≤ n)
      push_cast at this
      linarith
    have h1 : (n : ℝ) / (ℓ : ℝ) - 1 ≤ ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) := by
      have hdiv : ((n : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ) ≤ ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have hrew : ((n : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ) = (n : ℝ) / (ℓ : ℝ) - 1 := by
        have hne : (ℓ : ℝ) ≠ 0 := by linarith
        field_simp
      linarith
    have h2 : (n : ℝ) / ((ℓ : ℝ) + 1) - 1 ≤ ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2) := by
      have hdiv :
          ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1) ≤ ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have hsub :
          (n : ℝ) / ((ℓ : ℝ) + 1) - 1 ≤ ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1) := by
        rw [div_sub_one (by linarith)]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    linarith
  have hsum_terms :
      (n : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (ℓ : ℝ)) +
        (n : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((ℓ : ℝ) + 1)) -
        2 * ((n : ℝ) - 1) ≤
      ∑ ℓ ∈ Finset.Icc 1 (n - 1),
        (((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) + ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2)) := by
    have hcard : ((Finset.Icc 1 (n - 1)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.card_Icc]
      have hsub : n - 1 + 1 - 1 = n - 1 := by omega
      rw [hsub, Nat.cast_sub hn, Nat.cast_one]
    calc
      (n : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (ℓ : ℝ)) +
          (n : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((ℓ : ℝ) + 1)) -
          2 * ((n : ℝ) - 1) =
        ∑ ℓ ∈ Finset.Icc 1 (n - 1), ((n : ℝ) / (ℓ : ℝ) + (n : ℝ) / ((ℓ : ℝ) + 1) - 2) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hcard, Finset.mul_sum, div_eq_mul_inv]
          ring
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 (n - 1),
            (((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) - 1 / 2) +
              ((n : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2)) := Finset.sum_le_sum hterm
  have hharm1 := log_le_harmonic_sum n hn
  have hharm2 : Real.log (n : ℝ) - 1 ≤
      ∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((ℓ : ℝ) + 1) := by
    have hshift :
        (1 : ℝ) + ∑ ℓ ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((ℓ : ℝ) + 1) =
          ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      rw [← Finset.add_sum_erase _ _ h1_mem]
      congr 1
      · norm_num
      · refine Finset.sum_bij (fun ℓ _ ↦ ℓ + 1) ?_ ?_ ?_ ?_
        · intro ℓ hℓ
          have hℓ' := Finset.mem_Icc.mp hℓ
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · intro _ _ _ _ h
          omega
        · intro m hm
          have hm' := Finset.mem_erase.mp hm
          have hm'' := Finset.mem_Icc.mp hm'.2
          refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro ℓ _
          push_cast
          rfl
    have hlog_n1 := log_le_harmonic_sum (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at hlog_n1
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Explicit check at $n = 1$ showing that $\sum_{j,k \in \mathrm{Fin}\,1} |H_{j,k}| = 2$,
whereas counting $\ell = 0$ in both sums of `greater_than_discrepancy_2.tex` lines 301--302
yields $4$. -/
theorem antiDiagonal_double_count_discrepancy :
    (∑ j : Fin 1, ∑ k : Fin 1, |skewHilbertMatrix 1 j k|) = 2 ∧
      (∑ ℓ ∈ Finset.Icc (0 : ℕ) 0, ((1 : ℝ) - (ℓ : ℝ)) / |(ℓ : ℝ) - 1 / 2|) +
        (∑ ℓ ∈ Finset.Icc (0 : ℕ) 0, ((1 : ℝ) - (ℓ : ℝ)) / ((ℓ : ℝ) + 1 / 2)) = 4 := by
  constructor
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      skewHilbertMatrix_apply, Fin.val_zero, CharP.cast_eq_zero]
    norm_num
  · simp only [Finset.Icc_self, Finset.sum_singleton, CharP.cast_eq_zero]
    norm_num

/-! ### The Hilbert Distribution and Upper Bound on $\mathrm{disc}(G_n)$ -/

/-- The $\ell_1$-norm $\|H_n\|_1 = \sum_{j,k} |H_{j,k}|$ of the $n \times n$ skew-Hilbert
matrix. -/
noncomputable def skewHilbertL1Norm (n : ℕ) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, |skewHilbertMatrix n j k|

theorem skewHilbertL1Norm_def (n : ℕ) :
    skewHilbertL1Norm n = ∑ j : Fin n, ∑ k : Fin n, |skewHilbertMatrix n j k| := by
  rfl

theorem skewHilbertL1Norm_pos (n : ℕ) [NeZero n] : 0 < skewHilbertL1Norm n := by
  have h0_pos : 0 < |skewHilbertMatrix n 0 0| := by
    rw [abs_pos]
    simp only [skewHilbertMatrix_apply, Fin.val_zero, CharP.cast_eq_zero, zero_add, ne_eq,
      one_div, inv_eq_zero]
    intro h
    have : (2 * (n : ℤ) - 3 : ℤ) = 0 := by
      have h' : ((2 * (n : ℤ) - 3 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast h'
    omega
  rw [skewHilbertL1Norm_def]
  calc
    0 < |skewHilbertMatrix n 0 0| := h0_pos
    _ ≤ ∑ k : Fin n, |skewHilbertMatrix n 0 k| :=
      Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun k : Fin n ↦ |skewHilbertMatrix n 0 k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (0 : Fin n))
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, |skewHilbertMatrix n j k| :=
      Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun j : Fin n ↦ ∑ k : Fin n, |skewHilbertMatrix n j k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (0 : Fin n))

/-- The normalized probability distribution $\mu^*_{j,k} = |H_{j,k}| / \|H\|_1$ on
`Fin n × Fin n` (`greater_than_discrepancy_2.tex`, line 227). -/
noncomputable def hilbertPMF (n : ℕ) [NeZero n] : PMF (Fin n × Fin n) :=
  PMF.ofFintype
    (fun p : Fin n × Fin n ↦
      ENNReal.ofReal (|skewHilbertMatrix n p.1 p.2| / skewHilbertL1Norm n))
    (by
      have hpos := skewHilbertL1Norm_pos n
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (abs_nonneg _) hpos.le)]
      have hsum :
          (∑ p : Fin n × Fin n, |skewHilbertMatrix n p.1 p.2| / skewHilbertL1Norm n) = 1 := by
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.sum_div]
        rw [← skewHilbertL1Norm_def]
        exact div_self hpos.ne'
      rw [hsum, ENNReal.ofReal_one])

@[simp]
theorem hilbertPMF_apply_toReal (n : ℕ) [NeZero n] (j k : Fin n) :
    (hilbertPMF n (j, k)).toReal = |skewHilbertMatrix n j k| / skewHilbertL1Norm n := by
  dsimp only [hilbertPMF]
  rw [PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (skewHilbertL1Norm_pos n).le)]

private lemma three_lt_log_of_twenty_one_le (n : ℕ) (hn : 21 ≤ n) : 3 < Real.log (n : ℝ) := by
  have hexp3 : Real.exp 3 < 21 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hlog21 : 3 < Real.log 21 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3
  have hle : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le hlog21 (Real.log_le_log (by norm_num) hle)

/-- Section 1 upper bound on the discrepancy of the $n \times n$ greater-than matrix
(`greater_than_discrepancy_2.tex`, lines 225--238):
$\mathrm{disc}(G_n) \leq \frac{\pi}{2(\ln n - 3)}$ for every $n \geq 21$. -/
theorem matrixDiscrepancy_greaterThanHankel_le (n : ℕ) (hn : 21 ≤ n) :
    matrixDiscrepancy (greaterThanHankel n) ≤ Real.pi / (2 * (Real.log n - 3)) := by
  have : NeZero n := ⟨by omega⟩
  have hlog : 3 < Real.log (n : ℝ) := three_lt_log_of_twenty_one_le n hn
  have hden_pos : 0 < 2 * (Real.log (n : ℝ) - 3) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  have hnorm_ge : 2 * (n : ℝ) * (Real.log n - 3) ≤ skewHilbertL1Norm n :=
    skewHilbertMatrix_l1Norm_ge n (by omega)
  have hnorm_pos : 0 < skewHilbertL1Norm n := skewHilbertL1Norm_pos n
  have hne_set :
      { r : ℝ | ∃ x y : Fin n → ℂ, IsUnitLInf x ∧ IsUnitLInf y ∧
        r = ‖bilinearForm (greaterThanHankel n) (hilbertPMF n) x y‖ }.Nonempty :=
    ⟨_, ⟨fun _ ↦ 1, fun _ ↦ 1, isUnitLInf_one n, isUnitLInf_one n, rfl⟩⟩
  have hwrt :
      matrixDiscrepancyWrt (greaterThanHankel n) (hilbertPMF n) ≤
        Real.pi * (n : ℝ) / skewHilbertL1Norm n := by
    rw [matrixDiscrepancyWrt_def]
    refine csSup_le hne_set ?_
    rintro r ⟨x, y, hx, hy, rfl⟩
    have hbil :
        bilinearForm (greaterThanHankel n) (hilbertPMF n) x y =
          (((skewHilbertL1Norm n)⁻¹ : ℝ) : ℂ) *
            ∑ j : Fin n, ∑ k : Fin n, (skewHilbertMatrix n j k : ℂ) * x j * y k := by
      simp only [bilinearForm_apply, hilbertPMF_apply_toReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hentry :
          greaterThanHankel n j k * (|skewHilbertMatrix n j k| / skewHilbertL1Norm n) =
            (skewHilbertL1Norm n)⁻¹ * skewHilbertMatrix n j k := by
        rw [abs_skewHilbertMatrix_eq_mul_greaterThanHankel]
        have hsq : greaterThanHankel n j k * greaterThanHankel n j k = 1 := by
          simp only [greaterThanHankel_apply]
          split_ifs <;> ring
        calc
          greaterThanHankel n j k *
              (skewHilbertMatrix n j k * greaterThanHankel n j k / skewHilbertL1Norm n) =
            (skewHilbertL1Norm n)⁻¹ *
              (skewHilbertMatrix n j k * (greaterThanHankel n j k * greaterThanHankel n j k)) := by
            ring
          _ = (skewHilbertL1Norm n)⁻¹ * skewHilbertMatrix n j k := by rw [hsq, mul_one]
      have hentry_c := congrArg (fun t : ℝ ↦ (t : ℂ)) hentry
      calc
        (greaterThanHankel n j k : ℂ) *
            ((|skewHilbertMatrix n j k| / skewHilbertL1Norm n : ℝ) : ℂ) * x j * y k =
          ((greaterThanHankel n j k *
            (|skewHilbertMatrix n j k| / skewHilbertL1Norm n) : ℝ) : ℂ) * x j * y k := by
            push_cast
            ring
        _ = (((skewHilbertL1Norm n)⁻¹ * skewHilbertMatrix n j k : ℝ) : ℂ) * x j * y k := by
            rw [hentry_c]
        _ = (((skewHilbertL1Norm n)⁻¹ : ℝ) : ℂ) * ((skewHilbertMatrix n j k : ℂ) * x j * y k) := by
            push_cast
            ring
    have hx_sqrt : Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hx.sum_norm_sq_le
    have hy_sqrt : Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hy.sum_norm_sq_le
    have hprod_sqrt :
        Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) ≤
          Real.pi * (n : ℝ) := by
      calc
        Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2) ≤
            Real.pi * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
          have h1 : Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) ≤ Real.pi * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hx_sqrt Real.pi_pos.le
          exact mul_le_mul h1 hy_sqrt (Real.sqrt_nonneg _)
            (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
        _ = Real.pi * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = Real.pi * (n : ℝ) := by rw [Real.mul_self_sqrt hn_nonneg]
    rw [hbil, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos)]
    calc
      (skewHilbertL1Norm n)⁻¹ *
          ‖∑ j : Fin n, ∑ k : Fin n, (skewHilbertMatrix n j k : ℂ) * x j * y k‖ ≤
        (skewHilbertL1Norm n)⁻¹ *
          (Real.pi * Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖y k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (skewHilbertMatrix_bilinear_le_pi n x y)
          (inv_nonneg.mpr hnorm_pos.le)
      _ ≤ (skewHilbertL1Norm n)⁻¹ * (Real.pi * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_sqrt (inv_nonneg.mpr hnorm_pos.le)
      _ = Real.pi * (n : ℝ) / skewHilbertL1Norm n := by ring
  calc
    matrixDiscrepancy (greaterThanHankel n) ≤
        matrixDiscrepancyWrt (greaterThanHankel n) (hilbertPMF n) :=
      matrixDiscrepancy_le_of_pmf (greaterThanHankel n) (hilbertPMF n)
    _ ≤ Real.pi * (n : ℝ) / skewHilbertL1Norm n := hwrt
    _ ≤ Real.pi * (n : ℝ) / (2 * (n : ℝ) * (Real.log n - 3)) :=
      div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le hn_nonneg)
        (mul_pos (mul_pos two_pos hn_pos) (by linarith)) hnorm_ge
    _ = Real.pi / (2 * (Real.log n - 3)) := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp

end Papers.arxiv_2309_08703
