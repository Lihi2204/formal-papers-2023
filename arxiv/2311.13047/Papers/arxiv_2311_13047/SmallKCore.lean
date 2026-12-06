module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
public import Papers.arxiv_2311_13047.LogApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2311_13047.BinetError
import Papers.arxiv_2311_13047.LLLReduction
import Papers.arxiv_2311_13047.UpperBoundN

/-!
# Reusable Small-$k$ 5D LLL Certificate Verifier and Homogeneous $k = 2$ Reduction

This module builds the reusable 5-dimensional inhomogeneous LLL certificate checker
`checkFiveDCert` for $3 \le k \le 592$ (Section 4.1 of Batte and Luca, `arXiv:2311.13047v1`)
together with the homogeneous 5-dimensional LLL reduction for $k = 2$, establishing $n \le 620$
under the Matveev bound $n < 8.5 \cdot 10^{20} k^7 (\log k)^3$ whenever $P(L_n^{(k)}) \le 7$.

## Main declarations

- `Papers.arxiv_2311_13047.mulTrunc`, `Papers.arxiv_2311_13047.powTrunc`,
  `Papers.arxiv_2311_13047.mulTruncUp`, `Papers.arxiv_2311_13047.powTruncUp`: fixed-point
  truncated and ceiling binary exponentiation with rigorous real-valued power bounds.
- `Papers.arxiv_2311_13047.dominantRoot_bounds_of_uCert`,
  `Papers.arxiv_2311_13047.dominantRoot_mem_Ioo_of_cert`: rigorous bracketing of
  $2 - \alpha(k)$ and $\alpha(k)$ from integer fixed-point checks.
- `Papers.arxiv_2311_13047.log2CertBounds`, `Papers.arxiv_2311_13047.log3CertBounds`,
  `Papers.arxiv_2311_13047.log5CertBounds`, `Papers.arxiv_2311_13047.log7CertBounds`:
  certified 800-bit fixed-point enclosures for $\log 2, \log 3, \log 5, \log 7$.
- `Papers.arxiv_2311_13047.FiveDCert`, `Papers.arxiv_2311_13047.checkFiveDCert`,
  `Papers.arxiv_2311_13047.smallK_le_620_of_fiveDCert`: computable 5D LLL certificate checker
  and soundness theorem yielding $n \le 620$ for $k \ge 3$.
- `Papers.arxiv_2311_13047.smallK_two_le_620`: homogeneous 5D LLL reduction proving $n \le 620$
  for $k = 2$.

## Source correspondence

- Section 4.1 (`k = 2` and `3 ≤ k ≤ 592` LLL reductions): `smallK_two_le_620`,
  `smallK_le_620_of_fiveDCert`.

## Formalization notes

None (uses the repaired floor threshold $T_{\mathrm{floor}} = 1 + \sum X_i$ from
`LLLReduction.lean`).
-/

public section

open Finset

namespace Papers.arxiv_2311_13047

/-! ### 1. Fixed-Point Binary Exponentiation and Dominant-Root Bracketing -/

/-- Fixed-point truncated multiplication `⌊(x * y) / 2^Q⌋`. -/
@[expose] def mulTrunc (Q x y : ℕ) : ℕ :=
  (x * y) >>> Q

/-- Structural-recursion auxiliary function for fixed-point truncated exponentiation. -/
@[expose] def powTruncAux (Q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 <<< Q
  | fuel + 1, n, x =>
    if n = 0 then 1 <<< Q
    else
      let half := powTruncAux Q fuel (n / 2) x
      let sq := mulTrunc Q half half
      if n % 2 = 0 then sq else mulTrunc Q sq x

/-- Fixed-point truncated binary exponentiation approximating `⌊2^Q * (x / 2^Q)^n⌋` from below. -/
@[expose] def powTrunc (Q n x : ℕ) : ℕ :=
  powTruncAux Q n n x

/-- Fixed-point ceiling multiplication `⌈(x * y) / 2^Q⌉`. -/
@[expose] def mulTruncUp (Q x y : ℕ) : ℕ :=
  (x * y + ((1 <<< Q) - 1)) >>> Q

/-- Structural-recursion auxiliary function for fixed-point ceiling exponentiation. -/
@[expose] def powTruncUpAux (Q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 <<< Q
  | fuel + 1, n, x =>
    if n = 0 then 1 <<< Q
    else
      let half := powTruncUpAux Q fuel (n / 2) x
      let sq := mulTruncUp Q half half
      if n % 2 = 0 then sq else mulTruncUp Q sq x

/-- Fixed-point ceiling binary exponentiation approximating `⌈2^Q * (x / 2^Q)^n⌉` from above. -/
@[expose] def powTruncUp (Q n x : ℕ) : ℕ :=
  powTruncUpAux Q n n x

private lemma one_shiftLeft_nat (k : ℕ) : (1 : ℕ) <<< k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]

private lemma mulTrunc_le {Q x y : ℕ} {r s : ℝ} (hr : 0 ≤ r)
    (hx : (x : ℝ) ≤ (2 : ℝ) ^ Q * r) (hy : (y : ℝ) ≤ (2 : ℝ) ^ Q * s) :
    (mulTrunc Q x y : ℝ) ≤ (2 : ℝ) ^ Q * (r * s) := by
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hnat : mulTrunc Q x y * 2 ^ Q ≤ x * y := by
    rw [mulTrunc, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self (x * y) (2 ^ Q)
  have hreal : (mulTrunc Q x y : ℝ) * (2 : ℝ) ^ Q ≤ (x : ℝ) * (y : ℝ) := by exact_mod_cast hnat
  have hmul : (x : ℝ) * (y : ℝ) ≤ ((2 : ℝ) ^ Q * r) * ((2 : ℝ) ^ Q * s) :=
    mul_le_mul hx hy (Nat.cast_nonneg y) (mul_nonneg h2Q_pos.le hr)
  have hprod : ((2 : ℝ) ^ Q * r) * ((2 : ℝ) ^ Q * s) = ((2 : ℝ) ^ Q * (r * s)) * (2 : ℝ) ^ Q := by
    ring
  exact le_of_mul_le_mul_right (hreal.trans (hmul.trans_eq hprod)) h2Q_pos

private lemma powTruncAux_le {Q fuel n x : ℕ} (hn : n ≤ fuel) {r : ℝ} (hr : 0 ≤ r)
    (hx : (x : ℝ) ≤ (2 : ℝ) ^ Q * r) :
    (powTruncAux Q fuel n x : ℝ) ≤ (2 : ℝ) ^ Q * r ^ n := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [powTruncAux, one_shiftLeft_nat]
  | succ f ih =>
    rw [powTruncAux]
    split_ifs with hn0 hmod
    · subst hn0; simp [one_shiftLeft_nat]
    · have hhalf := ih (n := n / 2) (by omega)
      have hsq := mulTrunc_le (pow_nonneg hr _) hhalf hhalf
      rwa [← pow_add, show n / 2 + n / 2 = n by omega] at hsq
    · have hhalf := ih (n := n / 2) (by omega)
      have hsq := mulTrunc_le (pow_nonneg hr _) hhalf hhalf
      have hmul := mulTrunc_le (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)) hsq hx
      rwa [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega] at hmul

/-- Lower-approximation soundness for `powTrunc`: if `0 ≤ r` and `x ≤ 2^Q * r`, then
`powTrunc Q n x ≤ 2^Q * r^n`. -/
theorem powTrunc_le_two_pow_mul_pow {Q n x : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hx : (x : ℝ) ≤ (2 : ℝ) ^ Q * r) : (powTrunc Q n x : ℝ) ≤ (2 : ℝ) ^ Q * r ^ n :=
  powTruncAux_le le_rfl hr hx

private lemma mulTruncUp_ge {Q x y : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : (2 : ℝ) ^ Q * r ≤ (x : ℝ)) (hy : (2 : ℝ) ^ Q * s ≤ (y : ℝ)) :
    (2 : ℝ) ^ Q * (r * s) ≤ (mulTruncUp Q x y : ℝ) := by
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hpos : 0 < 2 ^ Q := pow_pos (by decide) Q
  have hnat : x * y ≤ mulTruncUp Q x y * 2 ^ Q := by
    rw [mulTruncUp, one_shiftLeft_nat, Nat.shiftRight_eq_div_pow]
    have hlt : x * y + (2 ^ Q - 1) < (x * y + (2 ^ Q - 1)) / 2 ^ Q * 2 ^ Q + 2 ^ Q :=
      Nat.lt_div_mul_add hpos
    omega
  have hreal : (x : ℝ) * (y : ℝ) ≤ (mulTruncUp Q x y : ℝ) * (2 : ℝ) ^ Q := by exact_mod_cast hnat
  have hmul : ((2 : ℝ) ^ Q * r) * ((2 : ℝ) ^ Q * s) ≤ (x : ℝ) * (y : ℝ) :=
    mul_le_mul hx hy (mul_nonneg h2Q_pos.le hs) (le_trans (mul_nonneg h2Q_pos.le hr) hx)
  have hprod : ((2 : ℝ) ^ Q * (r * s)) * (2 : ℝ) ^ Q = ((2 : ℝ) ^ Q * r) * ((2 : ℝ) ^ Q * s) := by
    ring
  exact le_of_mul_le_mul_right ((hprod ▸ hmul).trans hreal) h2Q_pos

private lemma powTruncUpAux_ge {Q fuel n x : ℕ} (hn : n ≤ fuel) {r : ℝ} (hr : 0 ≤ r)
    (hx : (2 : ℝ) ^ Q * r ≤ (x : ℝ)) :
    (2 : ℝ) ^ Q * r ^ n ≤ (powTruncUpAux Q fuel n x : ℝ) := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [powTruncUpAux, one_shiftLeft_nat]
  | succ f ih =>
    rw [powTruncUpAux]
    split_ifs with hn0 hmod
    · subst hn0; simp [one_shiftLeft_nat]
    · have hhalf := ih (n := n / 2) (by omega)
      have hsq := mulTruncUp_ge (pow_nonneg hr _) (pow_nonneg hr _) hhalf hhalf
      rwa [← pow_add, show n / 2 + n / 2 = n by omega] at hsq
    · have hhalf := ih (n := n / 2) (by omega)
      have hsq := mulTruncUp_ge (pow_nonneg hr _) (pow_nonneg hr _) hhalf hhalf
      have hmul := mulTruncUp_ge (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _)) hr hsq hx
      rwa [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega] at hmul

/-- Upper-approximation soundness for `powTruncUp`: if `0 ≤ r` and `2^Q * r ≤ x`, then
`2^Q * r^n ≤ powTruncUp Q n x`. -/
theorem two_pow_mul_pow_le_powTruncUp {Q n x : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hx : (2 : ℝ) ^ Q * r ≤ (x : ℝ)) : (2 : ℝ) ^ Q * r ^ n ≤ (powTruncUp Q n x : ℝ) :=
  powTruncUpAux_ge le_rfl hr hx

private lemma add_one_lt_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ']; omega

private lemma phi_strictMonoOn {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (fun x : ℝ ↦ x ^ (k + 1) - 2 * x ^ k + 1)
      (Set.Icc (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2) := by
  have hk_lt : (k : ℝ) + 1 < (2 : ℝ) ^ k := by exact_mod_cast add_one_lt_two_pow hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hderiv_lb : 2 * (k : ℝ) / ((k : ℝ) + 1) < 2 * (1 - (2 : ℝ)⁻¹ ^ k) := by
    rw [inv_pow, inv_eq_one_div, div_lt_iff₀ hk1_pos]
    have hdiv : ((k : ℝ) + 1) / (2 : ℝ) ^ k < 1 := (div_lt_one h2k_pos).mpr hk_lt
    linarith [show 2 * ((1 - 1 / (2 : ℝ) ^ k) * ((k : ℝ) + 1)) - 2 * (k : ℝ) =
      2 * (1 - ((k : ℝ) + 1) / (2 : ℝ) ^ k) by ring]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_gt : 2 * (k : ℝ) / ((k : ℝ) + 1) < x := hderiv_lb.trans hx.1
  have hx_pos : 0 < x := lt_trans (by positivity) hx_gt
  have hhas : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) - 2 * t ^ k + 1)
      (((k + 1 : ℕ) : ℝ) * x ^ k - 2 * ((k : ℝ) * x ^ (k - 1))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ k) (2 * ((k : ℝ) * x ^ (k - 1))) x :=
      (hasDerivAt_pow k x).const_mul 2
    simpa using (h1.sub h2).add_const 1
  rw [hhas.deriv]
  have hpow_split : x ^ k = x ^ (k - 1) * x := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hfac : ((k + 1 : ℕ) : ℝ) * x ^ k - 2 * ((k : ℝ) * x ^ (k - 1)) =
      x ^ (k - 1) * (((k : ℝ) + 1) * x - 2 * (k : ℝ)) := by
    rw [hpow_split, Nat.cast_add, Nat.cast_one]; ring
  rw [hfac]
  exact mul_pos (pow_pos hx_pos _) (by linarith [(div_lt_iff₀' hk1_pos).mp hx_gt])

private lemma two_sub_mul_pow_scale {k Q u : ℕ} (hQ : k ≤ Q) (hu : u < 2 ^ (Q + 1)) :
    let x : ℝ := 2 - (u : ℝ) / (2 : ℝ) ^ Q
    (((1 <<< (Q + 1)) - u : ℕ) : ℝ) = (2 : ℝ) ^ (Q + 1) * (x / 2) ∧
      (2 : ℝ) ^ (2 * Q + 1 - k) * ((2 - x) * x ^ k) =
        (u : ℝ) * ((2 : ℝ) ^ (Q + 1) * (x / 2) ^ k) := by
  intro x
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
  constructor
  · rw [one_shiftLeft_nat, Nat.cast_sub hu.le, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    dsimp [x]; field_simp [h2Q_pos.ne']
  · have hpow_scale :
        (2 : ℝ) ^ (2 * Q + 1 - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ Q * (2 : ℝ) ^ (Q + 1) := by
      rw [← pow_add, show 2 * Q + 1 - k + k = Q + (Q + 1) by omega, pow_add]
    have hsub : 2 - x = (u : ℝ) / (2 : ℝ) ^ Q := by dsimp [x]; ring
    rw [hsub, div_pow]
    calc (2 : ℝ) ^ (2 * Q + 1 - k) * ((u : ℝ) / (2 : ℝ) ^ Q * x ^ k)
        = (u : ℝ) * (x ^ k / (2 : ℝ) ^ k) *
            ((2 : ℝ) ^ (2 * Q + 1 - k) * (2 : ℝ) ^ k / (2 : ℝ) ^ Q) := by
          field_simp [h2Q_pos.ne', h2k_pos.ne']
      _ = (u : ℝ) * ((2 : ℝ) ^ (Q + 1) * (x ^ k / (2 : ℝ) ^ k)) := by
          rw [hpow_scale, mul_div_cancel_left₀ _ h2Q_pos.ne']; ring

/-- Bracketing of `2 - dominantRoot k` from `powTrunc` / `powTruncUp` integer checks. -/
theorem dominantRoot_bounds_of_uCert {k Q uLo uHi : ℕ} (hk : 2 ≤ k) (hQ : k ≤ Q)
    (hlu : uLo < uHi) (hu_lt : uHi < 1 <<< (Q + 1 - k))
    (hhi : (1 <<< (2 * Q + 1 - k)) < uHi * powTrunc (Q + 1) k ((1 <<< (Q + 1)) - uHi))
    (hlo : uLo * powTruncUp (Q + 1) k ((1 <<< (Q + 1)) - uLo) < (1 <<< (2 * Q + 1 - k))) :
    (uLo : ℝ) / (2 : ℝ) ^ Q < 2 - dominantRoot k ∧
      2 - dominantRoot k < (uHi : ℝ) / (2 : ℝ) ^ Q := by
  have hu_pow : uHi < 2 ^ (Q + 1 - k) := by rwa [one_shiftLeft_nat] at hu_lt
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
  have huHi_lt : uHi < 2 ^ (Q + 1) :=
    hu_pow.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have huLo_lt : uLo < 2 ^ (Q + 1) := hlu.trans huHi_lt
  set α : ℝ := dominantRoot k
  set xHi : ℝ := 2 - (uHi : ℝ) / (2 : ℝ) ^ Q
  set xLo : ℝ := 2 - (uLo : ℝ) / (2 : ℝ) ^ Q
  have huHi_div : (uHi : ℝ) / (2 : ℝ) ^ Q < 2 * (2 : ℝ)⁻¹ ^ k := by
    have hR : (uHi : ℝ) < (2 : ℝ) ^ (Q + 1 - k) := by exact_mod_cast hu_pow
    have hsplit : (2 : ℝ) ^ (Q + 1 - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ Q * 2 := by
      rw [← pow_add, show Q + 1 - k + k = Q + 1 by omega, pow_succ]
    rw [div_lt_iff₀ h2Q_pos, inv_pow, inv_eq_one_div]
    have hR2 := mul_lt_mul_of_pos_right hR h2k_pos
    rw [hsplit] at hR2
    have hrhs_eq : (2 : ℝ) * (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ Q * (2 : ℝ) ^ k = (2 : ℝ) ^ Q * 2 := by
      field_simp [h2k_pos.ne']
    exact lt_of_mul_lt_mul_right (hrhs_eq ▸ hR2) h2k_pos.le
  have hxHi_mem : xHi ∈ Set.Icc (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2 :=
    ⟨by dsimp [xHi]; linarith,
      by dsimp [xHi]; linarith [div_nonneg (Nat.cast_nonneg uHi) h2Q_pos.le]⟩
  have hxLo_mem : xLo ∈ Set.Icc (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2 := by
    have hlt : (uLo : ℝ) / (2 : ℝ) ^ Q < (uHi : ℝ) / (2 : ℝ) ^ Q :=
      div_lt_div_of_pos_right (by exact_mod_cast hlu) h2Q_pos
    exact ⟨by dsimp [xLo]; linarith [hxHi_mem.1],
      by dsimp [xLo]; linarith [div_nonneg (Nat.cast_nonneg uLo) h2Q_pos.le]⟩
  have ha_mem : α ∈ Set.Icc (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2 :=
    Set.Ioo_subset_Icc_self (dominantRoot_mem_Ioo hk)
  have hphi_a : α ^ (k + 1) - 2 * α ^ k + 1 = 0 := by linarith [dominantRoot_pow_succ_eq hk]
  have hpow_nn : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * Q + 1 - k) := by positivity
  have hxHi_lt_a : xHi < α := by
    obtain ⟨hcast, hscale⟩ := two_sub_mul_pow_scale hQ huHi_lt
    have hxHi_nn : 0 ≤ xHi / 2 := by linarith [hxHi_mem.1, hpow_nn]
    have htrunc := powTrunc_le_two_pow_mul_pow (n := k) hxHi_nn hcast.le
    have hhiR : (2 : ℝ) ^ (2 * Q + 1 - k) <
        (uHi : ℝ) * (powTrunc (Q + 1) k ((1 <<< (Q + 1)) - uHi) : ℝ) := by
      conv_lhs at hhi => rw [one_shiftLeft_nat]
      exact_mod_cast hhi
    have hprod_gt : 1 < (2 - xHi) * xHi ^ k := by
      have h1 := hhiR.trans_le (mul_le_mul_of_nonneg_left htrunc (Nat.cast_nonneg uHi))
      rw [← hscale] at h1
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using h1) h2m_pos.le
    have hphi_lt : xHi ^ (k + 1) - 2 * xHi ^ k + 1 < α ^ (k + 1) - 2 * α ^ k + 1 := by
      rw [hphi_a]
      linarith [show xHi ^ (k + 1) - 2 * xHi ^ k + 1 = 1 - (2 - xHi) * xHi ^ k by ring]
    exact ((phi_strictMonoOn hk).lt_iff_lt hxHi_mem ha_mem).mp hphi_lt
  have ha_lt_xLo : α < xLo := by
    obtain ⟨hcast, hscale⟩ := two_sub_mul_pow_scale hQ huLo_lt
    have hxLo_nn : 0 ≤ xLo / 2 := by linarith [hxLo_mem.1, hpow_nn]
    have htrunc := two_pow_mul_pow_le_powTruncUp (n := k) hxLo_nn hcast.ge
    have hloR : (uLo : ℝ) * (powTruncUp (Q + 1) k ((1 <<< (Q + 1)) - uLo) : ℝ) <
        (2 : ℝ) ^ (2 * Q + 1 - k) := by
      conv_rhs at hlo => rw [one_shiftLeft_nat]
      exact_mod_cast hlo
    have hprod_lt : (2 - xLo) * xLo ^ k < 1 := by
      have h1 := (mul_le_mul_of_nonneg_left htrunc (Nat.cast_nonneg uLo)).trans_lt hloR
      rw [← hscale] at h1
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using h1) h2m_pos.le
    have hphi_gt : α ^ (k + 1) - 2 * α ^ k + 1 < xLo ^ (k + 1) - 2 * xLo ^ k + 1 := by
      rw [hphi_a]
      linarith [show xLo ^ (k + 1) - 2 * xLo ^ k + 1 = 1 - (2 - xLo) * xLo ^ k by ring]
    exact ((phi_strictMonoOn hk).lt_iff_lt ha_mem hxLo_mem).mp hphi_gt
  exact ⟨by dsimp [xLo] at ha_lt_xLo; linarith, by dsimp [xHi] at hxHi_lt_a; linarith⟩

/-- Interval enclosure for `dominantRoot k` deduced from `dominantRoot_bounds_of_uCert`. -/
theorem dominantRoot_mem_Ioo_of_cert {k Q uLo uHi : ℕ} (hk : 2 ≤ k) (hQ : k ≤ Q)
    (hlu : uLo < uHi) (hu_lt : uHi < 1 <<< (Q + 1 - k))
    (hhi : (1 <<< (2 * Q + 1 - k)) < uHi * powTrunc (Q + 1) k ((1 <<< (Q + 1)) - uHi))
    (hlo : uLo * powTruncUp (Q + 1) k ((1 <<< (Q + 1)) - uLo) < (1 <<< (2 * Q + 1 - k))) :
    dominantRoot k ∈ Set.Ioo (2 - (uHi : ℝ) / (2 : ℝ) ^ Q) (2 - (uLo : ℝ) / (2 : ℝ) ^ Q) := by
  obtain ⟨h1, h2⟩ := dominantRoot_bounds_of_uCert hk hQ hlu hu_lt hhi hlo
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Certified 800-Bit Fixed-Point Base Logarithms -/

/-- Radix `2^256` used to assemble 800-bit integer literals without deep shift recursion. -/
@[expose] def radix256 : ℕ :=
  0x10000000000000000000000000000000000000000000000000000000000000000

/-- Precomputed value of `machinSum 800 7 145`. -/
@[expose] def m7Val : ℕ :=
  ((0x49a58844 * radix256 +
    0xd36e49e0efadd9db02aa70a8c3d243732d50de6ad6823fccc60cbecb24d9696e) * radix256 +
    0xcf10c0e05ab8aec39259a74c7801476463c885e67f769d6112aea9e5f65cff4a) * radix256 +
    0x262100e4edb845906666fbb254ca0863a9eabf8f215dd35638718a321504ce5d

/-- Precomputed value of `machinSum 800 15 105`. -/
@[expose] def m15Val : ℕ :=
  ((0x222f1d04 * radix256 +
    0x4fc8f7bc671683f8e5bd03c776a3fb0f092de28defc1fb55300a2c497947e4fe) * radix256 +
    0xc292d6886f1c8d9c6c4dda7fef7017e8e42c2974d7f11a77e8826aa6b106a4bc) * radix256 +
    0xda14edb64ec0078d8d761b5c73c476db13e3b7684cc6e951ceeb01a7321907b2

/-- Precomputed value of `machinSum 800 17 100`. -/
@[expose] def m17Val : ℕ :=
  ((0x1e27076e * radix256 +
    0x2af2e5e9ea87ffe1fe9e155db94ebc4017f6f957dd0897c1ff917c959e05a342) * radix256 +
    0xcfca2ad7a023f5742646cc77fd2c1f6cf9a71577286a0066ec0c645951dccb81) * radix256 +
    0xd608e6fb3f5b4ef064ae411a10568afc5d60e11ce2b3fa400574e2e748c4ea45

/-- Precomputed value of `machinSum 800 31 82`. -/
@[expose] def m31Val : ℕ :=
  ((0x108598b5 * radix256 +
    0x9e3a0688a3fd9bf503372c12fc6c58ff1ba31cb965910bd7614cf7848346c071) * radix256 +
    0x5233853629b578b4c1cbc2de8e04c1a4a3415e47073e6ccc3b5776fbd16d7b02) * radix256 +
    0x62cf76ba64b138b5377add3ec4eea0ed92bec4574c25c8f45312512543d1981e

/-- Certified 800-bit fixed-point lower bound for `2^800 * log 2`. -/
@[expose] def log2Lo800 : ℕ := 2 * m7Val + m17Val - 3

/-- Certified 800-bit fixed-point upper bound for `2^800 * log 2`. -/
@[expose] def log2Hi800 : ℕ := 2 * m7Val + m17Val + 783

/-- Certified 800-bit fixed-point lower bound for `2^800 * log 3`. -/
@[expose] def log3Lo800 : ℕ := 3 * m7Val + 2 * m17Val - 5

/-- Certified 800-bit fixed-point upper bound for `2^800 * log 3`. -/
@[expose] def log3Hi800 : ℕ := 3 * m7Val + 2 * m17Val + 1275

/-- Certified 800-bit fixed-point lower bound for `2^800 * log 5`. -/
@[expose] def log5Lo800 : ℕ := 4 * log2Lo800 - log3Hi800 - (m31Val + 165)

/-- Certified 800-bit fixed-point upper bound for `2^800 * log 5`. -/
@[expose] def log5Hi800 : ℕ := 4 * log2Hi800 - log3Lo800 - (m31Val - 1)

/-- Certified 800-bit fixed-point lower bound for `2^800 * log 7`. -/
@[expose] def log7Lo800 : ℕ := 3 * log2Lo800 - (m15Val + 211)

/-- Certified 800-bit fixed-point upper bound for `2^800 * log 7`. -/
@[expose] def log7Hi800 : ℕ := 3 * log2Hi800 - (m15Val - 1)

private lemma machinSum_bounds_of_eq (m N : ℕ) {val : ℕ} {r err : ℝ} (hm : 3 ≤ m)
    (heq : machinSum 800 m N = val) (htail : (1 <<< 801) ≤ (m - 1) * m ^ (2 * N))
    (hr : ((m : ℝ) + 1) / ((m : ℝ) - 1) = r) (hN : 2 * (N : ℝ) + 1 = err) :
    (val : ℝ) - 1 ≤ (2 : ℝ) ^ 800 * Real.log r ∧
      (2 : ℝ) ^ 800 * Real.log r ≤ (val : ℝ) + err := by
  have hb := machinSum_bounds (P := 800) hm htail
  rwa [heq, hr, hN] at hb

private lemma m7_bounds :
    (m7Val : ℝ) - 1 ≤ (2 : ℝ) ^ 800 * Real.log (4 / 3) ∧
      (2 : ℝ) ^ 800 * Real.log (4 / 3) ≤ (m7Val : ℝ) + 291 :=
  machinSum_bounds_of_eq 7 145 (by decide) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

private lemma m15_bounds :
    (m15Val : ℝ) - 1 ≤ (2 : ℝ) ^ 800 * Real.log (8 / 7) ∧
      (2 : ℝ) ^ 800 * Real.log (8 / 7) ≤ (m15Val : ℝ) + 211 :=
  machinSum_bounds_of_eq 15 105 (by decide) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

private lemma m17_bounds :
    (m17Val : ℝ) - 1 ≤ (2 : ℝ) ^ 800 * Real.log (9 / 8) ∧
      (2 : ℝ) ^ 800 * Real.log (9 / 8) ≤ (m17Val : ℝ) + 201 :=
  machinSum_bounds_of_eq 17 100 (by decide) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

private lemma m31_bounds :
    (m31Val : ℝ) - 1 ≤ (2 : ℝ) ^ 800 * Real.log (16 / 15) ∧
      (2 : ℝ) ^ 800 * Real.log (16 / 15) ≤ (m31Val : ℝ) + 165 :=
  machinSum_bounds_of_eq 31 82 (by decide) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)

private lemma log_two_machin : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
  rw [show (2 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ (2 : ℕ)) by
    rw [Real.log_pow]; norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma log_three_machin :
    Real.log 3 = 3 * Real.log (4 / 3) + 2 * Real.log (9 / 8) := by
  rw [show (3 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ (3 : ℕ)) by
    rw [Real.log_pow]; norm_num,
    show (2 : ℝ) * Real.log (9 / 8) = Real.log ((9 / 8 : ℝ) ^ (2 : ℕ)) by
    rw [Real.log_pow]; norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma log_five_machin :
    Real.log 5 = 4 * Real.log 2 - Real.log 3 - Real.log (16 / 15) := by
  rw [show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by
    rw [Real.log_pow]; norm_num,
    ← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

private lemma log_seven_machin : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
  rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by
    rw [Real.log_pow]; norm_num, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

/-- Certified 800-bit fixed-point enclosure for `2^800 * log 2`. -/
theorem log2CertBounds :
    (log2Lo800 : ℝ) ≤ (2 : ℝ) ^ 800 * Real.log 2 ∧
      (2 : ℝ) ^ 800 * Real.log 2 ≤ (log2Hi800 : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2 : ℝ) ^ 800 := ⟨_, rfl⟩
  have hlo : (log2Lo800 : ℝ) + 3 = 2 * (m7Val : ℝ) + (m17Val : ℝ) := by
    exact_mod_cast (by decide +kernel : log2Lo800 + 3 = 2 * m7Val + m17Val)
  have hhi : (log2Hi800 : ℝ) = 2 * (m7Val : ℝ) + (m17Val : ℝ) + 783 := by
    exact_mod_cast (rfl : log2Hi800 = 2 * m7Val + m17Val + 783)
  have hb7 := m7_bounds; have hb17 := m17_bounds
  rw [← hS] at hb7 hb17 ⊢; rw [log_two_machin]
  constructor <;> linarith only [hlo, hhi, hb7.1, hb7.2, hb17.1, hb17.2]

/-- Certified 800-bit fixed-point enclosure for `2^800 * log 3`. -/
theorem log3CertBounds :
    (log3Lo800 : ℝ) ≤ (2 : ℝ) ^ 800 * Real.log 3 ∧
      (2 : ℝ) ^ 800 * Real.log 3 ≤ (log3Hi800 : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2 : ℝ) ^ 800 := ⟨_, rfl⟩
  have hlo : (log3Lo800 : ℝ) + 5 = 3 * (m7Val : ℝ) + 2 * (m17Val : ℝ) := by
    exact_mod_cast (by decide +kernel : log3Lo800 + 5 = 3 * m7Val + 2 * m17Val)
  have hhi : (log3Hi800 : ℝ) = 3 * (m7Val : ℝ) + 2 * (m17Val : ℝ) + 1275 := by
    exact_mod_cast (rfl : log3Hi800 = 3 * m7Val + 2 * m17Val + 1275)
  have hb7 := m7_bounds; have hb17 := m17_bounds
  rw [← hS] at hb7 hb17 ⊢; rw [log_three_machin]
  constructor <;> linarith only [hlo, hhi, hb7.1, hb7.2, hb17.1, hb17.2]

/-- Certified 800-bit fixed-point enclosure for `2^800 * log 5`. -/
theorem log5CertBounds :
    (log5Lo800 : ℝ) ≤ (2 : ℝ) ^ 800 * Real.log 5 ∧
      (2 : ℝ) ^ 800 * Real.log 5 ≤ (log5Hi800 : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2 : ℝ) ^ 800 := ⟨_, rfl⟩
  have hlo : (log5Lo800 : ℝ) + (log3Hi800 : ℝ) + (m31Val : ℝ) + 165 = 4 * (log2Lo800 : ℝ) := by
    exact_mod_cast (by decide +kernel : log5Lo800 + log3Hi800 + m31Val + 165 = 4 * log2Lo800)
  have hhi : (log5Hi800 : ℝ) + (log3Lo800 : ℝ) + (m31Val : ℝ) = 4 * (log2Hi800 : ℝ) + 1 := by
    exact_mod_cast (by decide +kernel : log5Hi800 + log3Lo800 + m31Val = 4 * log2Hi800 + 1)
  have hb2 := log2CertBounds; have hb3 := log3CertBounds; have hb31 := m31_bounds
  rw [← hS] at hb2 hb3 hb31 ⊢; rw [log_five_machin]
  constructor <;> linarith only [hlo, hhi, hb2.1, hb2.2, hb3.1, hb3.2, hb31.1, hb31.2]

/-- Certified 800-bit fixed-point enclosure for `2^800 * log 7`. -/
theorem log7CertBounds :
    (log7Lo800 : ℝ) ≤ (2 : ℝ) ^ 800 * Real.log 7 ∧
      (2 : ℝ) ^ 800 * Real.log 7 ≤ (log7Hi800 : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2 : ℝ) ^ 800 := ⟨_, rfl⟩
  have hlo : (log7Lo800 : ℝ) + (m15Val : ℝ) + 211 = 3 * (log2Lo800 : ℝ) := by
    exact_mod_cast (by decide +kernel : log7Lo800 + m15Val + 211 = 3 * log2Lo800)
  have hhi : (log7Hi800 : ℝ) + (m15Val : ℝ) = 3 * (log2Hi800 : ℝ) + 1 := by
    exact_mod_cast (by decide +kernel : log7Hi800 + m15Val = 3 * log2Hi800 + 1)
  have hb2 := log2CertBounds; have hb15 := m15_bounds
  rw [← hS] at hb2 hb15 ⊢; rw [log_seven_machin]
  constructor <;> linarith only [hlo, hhi, hb2.1, hb2.2, hb15.1, hb15.2]

private lemma shift_bounds_of_le_800 {Q : ℕ} (hQ : Q ≤ 800) {lo hi : ℕ} {x : ℝ}
    (hlo : (lo : ℝ) ≤ (2 : ℝ) ^ 800 * x) (hhi : (2 : ℝ) ^ 800 * x ≤ (hi : ℝ)) :
    (((lo >>> (800 - Q) : ℕ) : ℤ) : ℝ) ≤ (2 : ℝ) ^ Q * x ∧
      (2 : ℝ) ^ Q * x ≤ ((((hi >>> (800 - Q)) + 1 : ℕ) : ℤ) : ℝ) := by
  set sh := 800 - Q
  have hsh_pos : (0 : ℝ) < (2 : ℝ) ^ sh := pow_pos two_pos sh
  have hpow : (2 : ℝ) ^ 800 = (2 : ℝ) ^ sh * (2 : ℝ) ^ Q := by
    rw [← pow_add, show sh + Q = 800 by omega]
  rw [hpow, mul_assoc] at hlo hhi
  constructor
  · have hnat : (lo >>> sh) * 2 ^ sh ≤ lo := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self lo (2 ^ sh)
    have hreal : (((lo >>> sh : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ sh ≤ (lo : ℝ) := by exact_mod_cast hnat
    rw [mul_comm] at hreal; exact le_of_mul_le_mul_left (hreal.trans hlo) hsh_pos
  · have hnat : hi < (hi >>> sh + 1) * 2 ^ sh := by
      rw [Nat.shiftRight_eq_div_pow, add_one_mul]; exact Nat.lt_div_mul_add (pow_pos (by decide) sh)
    have hreal : (hi : ℝ) < ((((hi >>> sh + 1 : ℕ) : ℤ) : ℝ)) * (2 : ℝ) ^ sh := by
      exact_mod_cast hnat
    rw [mul_comm] at hreal; exact le_of_mul_le_mul_left (hhi.trans hreal.le) hsh_pos

/-! ### 3. Computable 5D LLL Certificate Verifier (`k ≥ 3`) -/

/-- Certificate parameters for a 5-dimensional inhomogeneous LLL elimination at parameter `k`. -/
structure FiveDCert where
  /-- Recurrence order `k ≥ 3`. -/
  k : ℕ
  /-- Fixed-point scaling exponent `b` used in `C = 2^b`. -/
  b : ℕ
  /-- Working fixed-point bit precision `Q ≥ b + 15`. -/
  Q : ℕ
  /-- Number of Taylor series terms in `negLogOneSubApprox`. -/
  N : ℕ
  /-- Lower `2^Q`-scaled integer bound for `2 - dominantRoot k`. -/
  uLo : ℕ
  /-- Upper `2^Q`-scaled integer bound for `2 - dominantRoot k`. -/
  uHi : ℕ
  /-- First multiplier coordinate of the dual vector `w`. -/
  w0 : ℤ
  /-- Second multiplier coordinate of the dual vector `w`. -/
  w1 : ℤ
  /-- Third multiplier coordinate of the dual vector `w`. -/
  w2 : ℤ
  /-- Fourth multiplier coordinate of the dual vector `w`. -/
  w3 : ℤ
  /-- Fifth multiplier coordinate of the dual vector `w`. -/
  w4 : ℤ
  /-- Nearest-integer quotient `round(w4 * y0 / a4)`. -/
  q : ℤ
  /-- Upper bound on `n` exceeding `8.5e20 * k^7 * (log k)^3`. -/
  nUb : ℤ
  deriving DecidableEq, Repr

/-- Certifies `q = ⌊x / 2^sh⌋` from integer enclosure `[lo, hi]` at scale `2^sh`. -/
@[expose] def certFloor (lo hi : ℤ) (sh : ℕ) : Option ℤ :=
  let step : ℤ := (1 : ℤ) <<< sh
  let q := Int.fdiv lo step
  if q * step ≤ lo && hi < (q + 1) * step then some q else none

/-- Newton iteration step used to compute an integer lower-square-root seed. -/
@[expose] def newtonSqrtStep (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if x = 0 then 0
    else
      let y := (x + n / x) / 2
      if x ≤ y then x else newtonSqrtStep n fuel y

/-- Fast integer square root candidate (checked post-hoc inside `checkFiveDCert`). -/
@[expose] def fastSqrt (n : ℕ) : ℕ :=
  if n = 0 then 0 else newtonSqrtStep n 12 (1 <<< (n.log2 / 2 + 1))

/-- Post-floor verification helper for `checkFiveDCert`. -/
@[expose] def checkFiveDCertTail (c : FiveDCert) (a0 a1 a2 a3 a4 y0 : ℤ) : Bool :=
  let rem : ℤ := c.w4 * y0 - c.q * a4
  let mLog : ℕ := (c.k ^ 8).log2 + 1
  let m0 := c.w0 * a4 - c.w4 * a0
  let m1 := c.w1 * a4 - c.w4 * a1
  let m2 := c.w2 * a4 - c.w4 * a2
  let m3 := c.w3 * a4 - c.w4 * a3
  let denomSq : ℤ := m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + c.w4 ^ 2
  let sBound : ℤ := 4 * c.nUb ^ 2
  let tBound : ℤ := 1 + 5 * c.nUb
  let remSq : ℤ := rem ^ 2
  let qDiv := Int.fdiv remSq denomSq
  let root : ℤ := (fastSqrt (qDiv - sBound).toNat : ℤ)
  let mLow : ℕ := (root - tBound).toNat
  let pAlpha := powTrunc (c.Q + 1) 620 ((1 <<< (c.Q + 1)) - c.uHi)
  (2 * (rem.natAbs : ℤ) ≤ (a4.natAbs : ℤ)) &&
    (c.k ^ 8 ≤ 1 <<< mLog) &&
    (85 * (10 ^ 19 : ℤ) * ((c.k : ℤ) ^ 7) * (((mLog : ℤ) * 69315) ^ 3) ≤
      c.nUb * (800000 ^ 3 : ℤ)) &&
    (0 < denomSq) &&
    (denomSq * (sBound + (tBound + (mLow : ℤ)) ^ 2) ≤ remSq) &&
    (12 * (1 <<< (c.b + c.Q + 1)) ≤ mLow * (1 <<< 620) * pAlpha)

/-- Computable verifier for a 5-dimensional inhomogeneous LLL elimination certificate. -/
@[expose] def checkFiveDCert (c : FiveDCert) : Bool :=
  let r1Lo := c.uLo / 2
  let r1Hi := (c.uHi + 1) / 2
  let r2Lo := (2 * c.uLo) / 3
  let r2Hi := (2 * c.uHi + 2) / 3
  let r3Lo := c.uLo
  let r3Hi := c.uHi
  let r4Lo := ((c.k + 1) * c.uLo) / 2
  let r4Hi := ((c.k + 1) * c.uHi + 1) / 2
  let sPow := 1 <<< c.Q
  (3 ≤ c.k) && (c.k ≤ c.Q) && (c.b + 15 ≤ c.Q) && (c.Q + 1 ≤ 800) && (0 < c.nUb) &&
    (c.uLo < c.uHi) && (c.uHi < 1 <<< (c.Q + 1 - c.k)) &&
    ((1 <<< (2 * c.Q + 1 - c.k)) <
      c.uHi * powTrunc (c.Q + 1) c.k ((1 <<< (c.Q + 1)) - c.uHi)) &&
    (c.uLo * powTruncUp (c.Q + 1) c.k ((1 <<< (c.Q + 1)) - c.uLo) <
      (1 <<< (2 * c.Q + 1 - c.k))) &&
    (r4Hi < sPow) && (r4Hi ^ (c.N + 1) * sPow ≤ (sPow - r4Hi) * (1 <<< (c.Q * c.N))) &&
    (let t1Lo : ℤ := (negLogOneSubApprox c.Q r1Lo c.N : ℤ) - 1
     let t1Hi : ℤ := (negLogOneSubApprox c.Q r1Hi c.N : ℤ) + (2 * (c.N : ℤ) + 1)
     let t2Lo : ℤ := (negLogOneSubApprox c.Q r2Lo c.N : ℤ) - 1
     let t2Hi : ℤ := (negLogOneSubApprox c.Q r2Hi c.N : ℤ) + (2 * (c.N : ℤ) + 1)
     let t3Lo : ℤ := (negLogOneSubApprox c.Q r3Lo c.N : ℤ) - 1
     let t3Hi : ℤ := (negLogOneSubApprox c.Q r3Hi c.N : ℤ) + (2 * (c.N : ℤ) + 1)
     let t4Lo : ℤ := (negLogOneSubApprox c.Q r4Lo c.N : ℤ) - 1
     let t4Hi : ℤ := (negLogOneSubApprox c.Q r4Hi c.N : ℤ) + (2 * (c.N : ℤ) + 1)
     let sh800 := 800 - c.Q
     let l2Lo : ℤ := ((log2Lo800 >>> sh800 : ℕ) : ℤ)
     let l2Hi : ℤ := (((log2Hi800 >>> sh800) + 1 : ℕ) : ℤ)
     let l3Lo : ℤ := ((log3Lo800 >>> sh800 : ℕ) : ℤ)
     let l3Hi : ℤ := (((log3Hi800 >>> sh800) + 1 : ℕ) : ℤ)
     let l5Lo : ℤ := ((log5Lo800 >>> sh800 : ℕ) : ℤ)
     let l5Hi : ℤ := (((log5Hi800 >>> sh800) + 1 : ℕ) : ℤ)
     let l7Lo : ℤ := ((log7Lo800 >>> sh800 : ℕ) : ℤ)
     let l7Hi : ℤ := (((log7Hi800 >>> sh800) + 1 : ℕ) : ℤ)
     let laLo : ℤ := l2Lo - t1Hi
     let laHi : ℤ := l2Hi - t1Lo
     let e0Lo : ℤ := l2Lo - l3Hi + t2Lo + t3Lo - t4Hi
     let e0Hi : ℤ := l2Hi - l3Lo + t2Hi + t3Hi - t4Lo
     let sh := c.Q - c.b
     match certFloor l2Lo l2Hi sh, certFloor l3Lo l3Hi sh,
           certFloor l5Lo l5Hi sh, certFloor l7Lo l7Hi sh,
           certFloor laLo laHi sh, certFloor e0Lo e0Hi sh with
     | some a0, some a1, some a2, some a3, some a4, some y0 =>
       checkFiveDCertTail c a0 a1 a2 a3 a4 y0
     | _, _, _, _, _, _ => false)

private lemma certFloor_bounds {lo hi q : ℤ} {sh : ℕ} (h : certFloor lo hi sh = some q) :
    q * ((1 : ℤ) <<< sh) ≤ lo ∧ hi < (q + 1) * ((1 : ℤ) <<< sh) := by
  dsimp [certFloor] at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  subst h
  simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond

private lemma negLog_bounds_of_le {Q N rLo rHi rMax : ℕ} {x : ℝ}
    (hr_le : rLo ≤ rHi) (hmax : rHi ≤ rMax) (hmax_lt : rMax < 1 <<< Q)
    (htail : rMax ^ (N + 1) * (1 <<< Q) ≤ ((1 <<< Q) - rMax) * (1 <<< (Q * N)))
    (hx_lo : (rLo : ℝ) ≤ (2 : ℝ) ^ Q * x) (hx_hi : (2 : ℝ) ^ Q * x ≤ (rHi : ℝ)) :
    (((negLogOneSubApprox Q rLo N : ℤ) - 1 : ℤ) : ℝ) ≤ -(2 : ℝ) ^ Q * Real.log (1 - x) ∧
      -(2 : ℝ) ^ Q * Real.log (1 - x) ≤
        (((negLogOneSubApprox Q rHi N : ℤ) + (2 * (N : ℤ) + 1) : ℤ) : ℝ) := by
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hpow_eq : (1 <<< Q) ^ N = 1 <<< (Q * N) := by
    rw [one_shiftLeft_nat, one_shiftLeft_nat, pow_mul]
  have htail_of : ∀ r ≤ rMax,
      r < 1 <<< Q ∧ r ^ (N + 1) * (1 <<< Q) ≤ ((1 <<< Q) - r) * (1 <<< Q) ^ N := by
    intro r hr
    refine ⟨lt_of_le_of_lt hr hmax_lt, ?_⟩
    rw [hpow_eq]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)).trans
      (htail.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hr _)))
  obtain ⟨hrLo_lt, htailLo⟩ := htail_of rLo (hr_le.trans hmax)
  obtain ⟨hrHi_lt, htailHi⟩ := htail_of rHi hmax
  have hbLo := negLogOneSubApprox_bounds hrLo_lt htailLo
  have hbHi := negLogOneSubApprox_bounds hrHi_lt htailHi
  have hx_lo' : (rLo : ℝ) / (2 : ℝ) ^ Q ≤ x := (div_le_iff₀' h2Q_pos).mpr hx_lo
  have hx_hi' : x ≤ (rHi : ℝ) / (2 : ℝ) ^ Q := (le_div_iff₀' h2Q_pos).mpr hx_hi
  have hrHi_ltR : (rHi : ℝ) < (2 : ℝ) ^ Q := by
    rw [one_shiftLeft_nat] at hrHi_lt; exact_mod_cast hrHi_lt
  have h1mHi_pos : 0 < 1 - (rHi : ℝ) / (2 : ℝ) ^ Q :=
    sub_pos.mpr ((div_lt_one h2Q_pos).mpr hrHi_ltR)
  have h1mx_pos : 0 < 1 - x := lt_of_lt_of_le h1mHi_pos (by linarith)
  have hlog_lo : Real.log (1 - x) ≤ Real.log (1 - (rLo : ℝ) / (2 : ℝ) ^ Q) :=
    Real.log_le_log h1mx_pos (by linarith)
  have hlog_hi : Real.log (1 - (rHi : ℝ) / (2 : ℝ) ^ Q) ≤ Real.log (1 - x) :=
    Real.log_le_log h1mHi_pos (by linarith)
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hlog_lo) h2Q_pos.le
    rw [← neg_mul_eq_mul_neg] at h1; push_cast; linarith [hbLo.1]
  · have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hlog_hi) h2Q_pos.le
    rw [← neg_mul_eq_mul_neg] at h1; push_cast; linarith [hbHi.2]

private lemma binet_abs_sub_one_lt_six_aux {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    |(genLucasNat k n : ℝ) *
      ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
        dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1| <
      6 * dominantRoot k ^ (-((n - 1 : ℕ) : ℝ)) := by
  have ha_pos := dominantRoot_pos hk
  have h2a_gt2 : 2 < 2 * dominantRoot k - 1 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
      rw [inv_pow, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
    linarith [two_mul_one_sub_lt_dominantRoot hk]
  have hf_gt : (1 : ℝ) / 2 < binetCoeff k (dominantRoot k) := (binetCoeff_bounds hk).1
  have hden_gt1 : 1 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by nlinarith
  have hden_pos : 0 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
      dominantRoot k ^ (n - 1) := by positivity
  have herr := abs_genLucas_sub_binet_lt hk (by omega : (2 : ℤ) - k ≤ (n : ℤ))
  have hcast : (genLucas k (n : ℤ) : ℝ) = (genLucasNat k n : ℝ) := by rw [genLucas_natCast]; rfl
  have hzpow : dominantRoot k ^ ((n : ℤ) - 1) = dominantRoot k ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hcast, hzpow] at herr
  have hid : (genLucasNat k n : ℝ) *
      ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
        dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1 =
      ((genLucasNat k n : ℝ) -
        binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) *
          dominantRoot k ^ (n - 1)) /
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
          dominantRoot k ^ (n - 1)) := by
    rw [zpow_neg, zpow_natCast]; field_simp [hden_pos.ne']
  rw [hid, abs_div, abs_of_pos hden_pos, Real.rpow_neg ha_pos.le, Real.rpow_natCast,
    div_lt_iff₀ hden_pos]
  have h6 : (3 / 2 : ℝ) < 6 * ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) := by
    linarith
  have h6_eq : 6 * (dominantRoot k ^ (n - 1))⁻¹ * ((2 * dominantRoot k - 1) *
      binetCoeff k (dominantRoot k) * dominantRoot k ^ (n - 1)) =
      6 * ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) := by
    field_simp [pow_ne_zero (n - 1) ha_pos.ne']
  exact herr.trans (h6.trans_eq h6_eq.symm)

private lemma abs_lt_two_mul_of_exp_sub_lt {τ δ : ℝ} (hδ_lt : δ ≤ 1 / 2)
    (h : |Real.exp τ - 1| < δ) : |τ| < 2 * δ := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    linarith [Real.add_one_le_exp τ, le_abs_self (Real.exp τ - 1)]
  · have hexp_gt : 1 / 2 < Real.exp τ := by linarith [(abs_lt.mp h).1]
    have hneg_exp_lt : Real.exp (-τ) < 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos τ) (by norm_num)]; linarith
    have hid : Real.exp (-τ) - 1 = Real.exp (-τ) * (1 - Real.exp τ) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1m_lt : 1 - Real.exp τ < δ :=
      (show 1 - Real.exp τ ≤ |Real.exp τ - 1| by rw [abs_sub_comm]; exact le_abs_self _).trans_lt h
    have h1m_pos : 0 < 1 - Real.exp τ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hτ)
    have hmul := mul_lt_mul'' hneg_exp_lt h1m_lt (Real.exp_pos _).le h1m_pos.le
    rw [abs_of_neg hτ]; linarith [Real.add_one_le_exp (-τ)]

private lemma nth_prime_four_vals :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧
      Nat.nth Nat.Prime 2 = 5 ∧ Nat.nth Nat.Prime 3 = 7 := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · have h := Nat.nth_count (by decide : Nat.Prime 3)
    rwa [show Nat.count Nat.Prime 3 = 1 by decide] at h
  · have h := Nat.nth_count (by decide : Nat.Prime 5)
    rwa [show Nat.count Nat.Prime 5 = 2 by decide] at h
  · have h := Nat.nth_count (by decide : Nat.Prime 7)
    rwa [show Nat.count Nat.Prime 7 = 3 by decide] at h

private lemma seven_smooth_exps_le {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    ∃ a b c d : ℕ, genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∧
      a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n := by
  have hne : genLucasNat k n ≠ 0 := (genLucasNat_pos (by omega) n).ne'
  rw [← nth_prime_four_vals.2.2.2] at hp
  obtain ⟨β, hprod⟩ := (prime_factorization_eq_prod_nth_prime hne (by decide : 1 ≤ 4)).mp hp
  have hfact : genLucasNat k n = 2 ^ β 0 * 3 ^ β 1 * 5 ^ β 2 * 7 ^ β 3 := by
    rw [hprod, Fin.prod_univ_four, show ((0 : Fin 4) : ℕ) = 0 from rfl,
      show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, nth_prime_four_vals.1,
      nth_prime_four_vals.2.1, nth_prime_four_vals.2.2.1, nth_prime_four_vals.2.2.2]
  refine ⟨β 0, β 1, β 2, β 3, hfact, ?_, ?_, ?_, ?_⟩
  · have h := prime_pow_exponent_lt hk hn Nat.prime_two
      (hfact ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _); omega
  · have h := prime_pow_exponent_lt hk hn Nat.prime_three
      (hfact ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _); omega
  · have h := prime_pow_exponent_lt hk hn (by decide : Nat.Prime 5)
      (hfact ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _); omega
  · have h := prime_pow_exponent_lt hk hn (by decide : Nat.Prime 7)
      (hfact ▸ dvd_mul_left _ _); omega

private lemma nat_le_floor_div_two_and_ceil {uLo uHi q : ℕ} {x : ℝ}
    (hlo : (uLo : ℝ) ≤ (2 : ℝ) ^ q * x) (hhi : (2 : ℝ) ^ q * x ≤ (uHi : ℝ)) :
    ((uLo / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q * (x / 2) ∧
      (2 : ℝ) ^ q * (x / 2) ≤ (((uHi + 1) / 2 : ℕ) : ℝ) := by
  have h1 : 2 * ((uLo / 2 : ℕ) : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast Nat.mul_div_le uLo 2
  have h2 : (uHi : ℝ) ≤ 2 * (((uHi + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : uHi ≤ 2 * ((uHi + 1) / 2))
  exact ⟨by linarith, by linarith⟩

private lemma nat_le_floor_div_three_and_ceil {uLo uHi q : ℕ} {x : ℝ}
    (hlo : (uLo : ℝ) ≤ (2 : ℝ) ^ q * x) (hhi : (2 : ℝ) ^ q * x ≤ (uHi : ℝ)) :
    (((2 * uLo) / 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q * (2 * x / 3) ∧
      (2 : ℝ) ^ q * (2 * x / 3) ≤ (((2 * uHi + 2) / 3 : ℕ) : ℝ) := by
  have h1 : 3 * (((2 * uLo) / 3 : ℕ) : ℝ) ≤ 2 * (uLo : ℝ) := by
    exact_mod_cast Nat.mul_div_le (2 * uLo) 3
  have h2 : 2 * (uHi : ℝ) ≤ 3 * (((2 * uHi + 2) / 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * uHi ≤ 3 * ((2 * uHi + 2) / 3))
  exact ⟨by linarith, by linarith⟩

private lemma six_mul_dominantRoot_inv_pow_le_half {k n : ℕ} (hk : 2 ≤ k) (hn : 620 < n) :
    6 * dominantRoot k ^ (-((n - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
  have ha_pos := dominantRoot_pos hk
  have ha15 : (3 : ℝ) / 2 < dominantRoot k := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
      rw [inv_pow, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
    linarith [two_mul_one_sub_lt_dominantRoot hk]
  have hpow : (12 : ℝ) ≤ dominantRoot k ^ (n - 1) :=
    (by norm_num : (12 : ℝ) ≤ (3 / 2 : ℝ) ^ 8).trans
      ((pow_le_pow_right₀ (by norm_num) (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) ha15.le (n - 1)))
  rw [Real.rpow_neg ha_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos ha_pos _)]
  linarith

private lemma floor_log_of_shift_bounds (Q b lo hi : ℕ) {x : ℝ} {q : ℤ}
    (hb : b ≤ Q) (hQ : Q ≤ 800) (hlo : (lo : ℝ) ≤ (2 : ℝ) ^ 800 * x)
    (hhi : (2 : ℝ) ^ 800 * x ≤ (hi : ℝ))
    (hq_lo : q * ((1 : ℤ) <<< (Q - b)) ≤ ((lo >>> (800 - Q) : ℕ) : ℤ))
    (hq_hi : (((hi >>> (800 - Q)) + 1 : ℕ) : ℤ) < (q + 1) * ((1 : ℤ) <<< (Q - b))) :
    ⌊(2 : ℝ) ^ b * x⌋ = q := by
  have hs := shift_bounds_of_le_800 hQ hlo hhi
  exact floor_two_pow_mul_eq_of_bounds hb hs.1 hs.2 hq_lo hq_hi

private lemma sum_four_sq_le {x : Fin 5 → ℤ} {B : ℤ}
    (hx : ∀ j : Fin 5, |(x j : ℝ)| ≤ (B : ℝ)) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 4 * B ^ 2 := by
  have hsq : ∀ j : Fin 5, x j ^ 2 ≤ B ^ 2 := fun j ↦ by
    have h1 := mul_self_le_mul_self (abs_nonneg (x j : ℝ)) (hx j)
    rw [← sq, ← sq, sq_abs] at h1
    exact_mod_cast h1
  linarith [hsq 0, hsq 1, hsq 2, hsq 3]

private lemma fiveD_nUb_lt {k n mLog : ℕ} {nUb : ℤ} (hk : 3 ≤ k)
    (hmLog_b : k ^ 8 ≤ 1 <<< mLog)
    (hnUb_b : 85 * (10 ^ 19 : ℤ) * ((k : ℤ) ^ 7) * (((mLog : ℤ) * 69315) ^ 3) ≤
      nUb * (800000 ^ 3 : ℤ))
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : (n : ℝ) < (nUb : ℝ) := by
  have hmLog_pos : 0 < mLog := by
    by_contra hm0; obtain rfl : mLog = 0 := by omega
    rw [Nat.shiftLeft_zero] at hmLog_b
    have : 3 ^ 8 ≤ k ^ 8 := Nat.pow_le_pow_left hk 8; omega
  have hm_cast : (k : ℝ) ^ 8 ≤ (2 : ℝ) ^ mLog := by
    rw [one_shiftLeft_nat] at hmLog_b; exact_mod_cast hmLog_b
  have hlog_pow : 8 * Real.log k ≤ (mLog : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (pow_pos (by positivity) 8) hm_cast
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h1
  have hlog2_lt : Real.log 2 < 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hlogk_lt : Real.log k < ((mLog : ℝ) * 69315) / 800000 := by
    linarith [mul_lt_mul_of_pos_left hlog2_lt (by positivity : (0 : ℝ) < mLog)]
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h1 : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * (((mLog : ℝ) * 69315) ^ 3 / 800000 ^ 3) := by
    have h2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlogk_lt hlogk_pos.le (by decide : 3 ≠ 0))
      (by positivity : (0 : ℝ) < 8.5e20 * (k : ℝ) ^ 7)
    linarith [show 8.5e20 * (k : ℝ) ^ 7 * (((mLog : ℝ) * 69315) / 800000) ^ 3 =
      8.5e20 * (k : ℝ) ^ 7 * (((mLog : ℝ) * 69315) ^ 3 / 800000 ^ 3) by ring]
  have hnUbR : 8.5e20 * (k : ℝ) ^ 7 * ((mLog : ℝ) * 69315) ^ 3 ≤ (nUb : ℝ) * 800000 ^ 3 := by
    have hR : ((85 * (10 ^ 19 : ℤ) * ((k : ℤ) ^ 7) * (((mLog : ℤ) * 69315) ^ 3) : ℤ) : ℝ) ≤
        ((nUb * (800000 ^ 3 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hnUb_b
    push_cast at hR; linarith
  exact h1.trans_le (by rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; exact hnUbR)

private lemma match_six_some {x0 x1 x2 x3 x4 x5 : Option ℤ}
    {f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (h : (match x0, x1, x2, x3, x4, x5 with
      | some a0, some a1, some a2, some a3, some a4, some y0 => f a0 a1 a2 a3 a4 y0
      | _, _, _, _, _, _ => false) = true) :
    ∃ a0 a1 a2 a3 a4 y0, x0 = some a0 ∧ x1 = some a1 ∧ x2 = some a2 ∧
      x3 = some a3 ∧ x4 = some a4 ∧ x5 = some y0 ∧ f a0 a1 a2 a3 a4 y0 = true := by
  rcases x0 with _ | a0 <;> [simp at h; rcases x1 with _ | a1 <;> [simp at h;
    rcases x2 with _ | a2 <;> [simp at h; rcases x3 with _ | a3 <;> [simp at h;
    rcases x4 with _ | a4 <;> [simp at h; rcases x5 with _ | y0 <;> [simp at h;
    exact ⟨a0, a1, a2, a3, a4, y0, rfl, rfl, rfl, rfl, rfl, rfl, h⟩]]]]]]

private lemma la_combine {S : ℝ} {l2Lo l2Hi t1Lo t1Hi : ℤ} {log2 log1m loga : ℝ}
    (hl2 : (l2Lo : ℝ) ≤ S * log2 ∧ S * log2 ≤ (l2Hi : ℝ))
    (ht1 : (t1Lo : ℝ) ≤ -S * log1m ∧ -S * log1m ≤ (t1Hi : ℝ))
    (hlog : loga = log2 - (-log1m)) :
    ((l2Lo - t1Hi : ℤ) : ℝ) ≤ S * loga ∧ S * loga ≤ ((l2Hi - t1Lo : ℤ) : ℝ) := by
  rw [Int.cast_sub, Int.cast_sub, hlog, mul_sub]; constructor <;> linarith

private lemma e0_combine {S : ℝ} {l2Lo l2Hi l3Lo l3Hi t2Lo t2Hi t3Lo t3Hi t4Lo t4Hi : ℤ}
    {log2 log3 l1m2 l1m1 l1mk eta0 : ℝ}
    (hl2 : (l2Lo : ℝ) ≤ S * log2 ∧ S * log2 ≤ (l2Hi : ℝ))
    (hl3 : (l3Lo : ℝ) ≤ S * log3 ∧ S * log3 ≤ (l3Hi : ℝ))
    (ht2 : (t2Lo : ℝ) ≤ -S * l1m2 ∧ -S * l1m2 ≤ (t2Hi : ℝ))
    (ht3 : (t3Lo : ℝ) ≤ -S * l1m1 ∧ -S * l1m1 ≤ (t3Hi : ℝ))
    (ht4 : (t4Lo : ℝ) ≤ -S * l1mk ∧ -S * l1mk ≤ (t4Hi : ℝ))
    (hη : eta0 = log2 - log3 + (-l1m2) + (-l1m1) - (-l1mk)) :
    ((l2Lo - l3Hi + t2Lo + t3Lo - t4Hi : ℤ) : ℝ) ≤ S * eta0 ∧
      S * eta0 ≤ ((l2Hi - l3Lo + t2Hi + t3Hi - t4Lo : ℤ) : ℝ) := by
  simp only [Int.cast_sub, Int.cast_add]; rw [hη, mul_sub, mul_add, mul_add, mul_sub]
  constructor <;> linarith

private lemma fiveD_tau_lt {k n pa pb pc pd : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hn_gt : 620 < n) (hfact : genLucasNat k n = 2 ^ pa * 3 ^ pb * 5 ^ pc * 7 ^ pd) :
    let α := dominantRoot k
    let η₀ := -Real.log ((2 * α - 1) * binetCoeff k α)
    |η₀ + ((pa : ℝ) * Real.log 2 + (pb : ℝ) * Real.log 3 + (pc : ℝ) * Real.log 5 +
        (pd : ℝ) * Real.log 7 + (-((n - 1 : ℕ) : ℝ)) * Real.log α)| <
      12 * α ^ (-((n - 1 : ℕ) : ℝ)) := by
  intro α η₀
  have ha_pos := dominantRoot_pos hk
  have hc_pos : 0 < (2 * α - 1) * binetCoeff k α :=
    mul_pos (by linarith [one_lt_dominantRoot hk]) (binetCoeff_pos hk)
  have hfactR : (genLucasNat k n : ℝ) = (2 : ℝ) ^ pa * 3 ^ pb * 5 ^ pc * 7 ^ pd := by
    exact_mod_cast hfact
  have hexp : Real.exp (η₀ + ((pa : ℝ) * Real.log 2 + (pb : ℝ) * Real.log 3 +
      (pc : ℝ) * Real.log 5 + (pd : ℝ) * Real.log 7 + (-((n - 1 : ℕ) : ℝ)) * Real.log α)) =
      (genLucasNat k n : ℝ) * ((2 * α - 1) * binetCoeff k α)⁻¹ * α ^ (-((n - 1 : ℕ) : ℤ)) := by
    dsimp [η₀]
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_neg, Real.exp_log hc_pos, Real.exp_nat_mul, Real.exp_log two_pos,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 7),
      neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log ha_pos]
    conv_rhs => rw [zpow_neg, zpow_natCast]
    dsimp [α]; rw [hfactR]; ring
  have h := abs_lt_two_mul_of_exp_sub_lt
    (six_mul_dominantRoot_inv_pow_le_half hk hn_gt)
    (hexp ▸ binet_abs_sub_one_lt_six_aux hk hn)
  linarith

private lemma checkFiveDCertTail_spec {c : FiveDCert} {a0 a1 a2 a3 a4 y0 : ℤ}
    (h : checkFiveDCertTail c a0 a1 a2 a3 a4 y0 = true) :
    let mLog := (c.k ^ 8).log2 + 1
    let denomSq := (c.w0 * a4 - c.w4 * a0) ^ 2 + (c.w1 * a4 - c.w4 * a1) ^ 2 +
      (c.w2 * a4 - c.w4 * a2) ^ 2 + (c.w3 * a4 - c.w4 * a3) ^ 2 + c.w4 ^ 2
    2 * |c.w4 * y0 - c.q * a4| ≤ |a4| ∧ c.k ^ 8 ≤ 1 <<< mLog ∧
      85 * (10 ^ 19 : ℤ) * ((c.k : ℤ) ^ 7) * (((mLog : ℤ) * 69315) ^ 3) ≤
        c.nUb * (800000 ^ 3 : ℤ) ∧
      0 < denomSq ∧ ∃ mLow : ℕ,
        denomSq * (4 * c.nUb ^ 2 + (1 + 5 * c.nUb + (mLow : ℤ)) ^ 2) ≤
          (c.w4 * y0 - c.q * a4) ^ 2 ∧
        12 * (1 <<< (c.b + c.Q + 1)) ≤
          mLow * (1 <<< 620) * powTrunc (c.Q + 1) 620 ((1 <<< (c.Q + 1)) - c.uHi) := by
  dsimp only [checkFiveDCertTail] at h
  obtain ⟨h1, h6⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h1, h5⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨h1, h4⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h1
  have hrem : 2 * |c.w4 * y0 - c.q * a4| ≤ |a4| := by
    have h1' := of_decide_eq_true h1
    rwa [Int.natCast_natAbs, Int.natCast_natAbs] at h1'
  exact ⟨hrem, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4,
    _, of_decide_eq_true h5, of_decide_eq_true h6⟩

private lemma fiveD_lll_contra {k b Q n mLow uHi : ℕ}
    {a0 a1 a2 a3 a4 y0 w0 w1 w2 w3 w4 q nUb : ℤ}
    (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hn_gt : 620 < n) (hnUb_pos : 0 < nUb)
    (hn_le : (n : ℤ) ≤ nUb) (hu_lt : uHi < 2 ^ (Q + 1))
    (hu_ub : 2 - dominantRoot k < (uHi : ℝ) / (2 : ℝ) ^ Q)
    (ha0 : ⌊(2 : ℝ) ^ b * Real.log 2⌋ = a0)
    (ha1 : ⌊(2 : ℝ) ^ b * Real.log 3⌋ = a1)
    (ha2 : ⌊(2 : ℝ) ^ b * Real.log 5⌋ = a2)
    (ha3 : ⌊(2 : ℝ) ^ b * Real.log 7⌋ = a3)
    (ha4 : ⌊(2 : ℝ) ^ b * Real.log (dominantRoot k)⌋ = a4)
    (hy0 : ⌊(2 : ℝ) ^ b * (-Real.log ((2 * dominantRoot k - 1) *
      binetCoeff k (dominantRoot k)))⌋ = y0)
    (hfact : ∃ pa pb pc pd : ℕ, genLucasNat k n = 2 ^ pa * 3 ^ pb * 5 ^ pc * 7 ^ pd ∧
      pa ≤ n ∧ pb ≤ n ∧ pc ≤ n ∧ pd ≤ n)
    (hrem : 2 * |w4 * y0 - q * a4| ≤ |a4|)
    (hden : 0 < (w0 * a4 - w4 * a0) ^ 2 + (w1 * a4 - w4 * a1) ^ 2 +
      (w2 * a4 - w4 * a2) ^ 2 + (w3 * a4 - w4 * a3) ^ 2 + w4 ^ 2)
    (hgap : ((w0 * a4 - w4 * a0) ^ 2 + (w1 * a4 - w4 * a1) ^ 2 +
      (w2 * a4 - w4 * a2) ^ 2 + (w3 * a4 - w4 * a3) ^ 2 + w4 ^ 2) *
      (4 * nUb ^ 2 + (1 + 5 * nUb + (mLow : ℤ)) ^ 2) ≤ (w4 * y0 - q * a4) ^ 2)
    (h620 : 12 * (1 <<< (b + Q + 1)) ≤
      mLow * (1 <<< 620) * powTrunc (Q + 1) 620 ((1 <<< (Q + 1)) - uHi)) : False := by
  obtain ⟨pa, pb, pc, pd, hfact_eq, hpa, hpb, hpc, hpd⟩ := hfact
  set α : ℝ := dominantRoot k
  set η₀ : ℝ := -Real.log ((2 * α - 1) * binetCoeff k α)
  let x : Fin 5 → ℤ := ![(pa : ℤ), (pb : ℤ), (pc : ℤ), (pd : ℤ), -((n - 1 : ℕ) : ℤ)]
  have hx_le : ∀ j : Fin 5, |(x j : ℝ)| ≤ (nUb : ℝ) := fun j ↦ by
    fin_cases j <;> dsimp [x] <;> try rw [Int.cast_neg, abs_neg]
    all_goals rw [abs_of_nonneg (by positivity)]; norm_cast; omega
  let aVec : Fin 5 → ℤ := ![a0, a1, a2, a3, a4]
  let wVec : Fin 5 → ℤ := ![w0, w1, w2, w3, w4]
  have hrow := inhomogeneous_five_row_bound aVec y0 wVec q hrem x
  simp only [aVec, wVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrow
  set sBound : ℤ := 4 * nUb ^ 2; set tBound : ℤ := 1 + 5 * nUb
  set L : ℤ := y0 + (x 0 * a0 + x 1 * a1 + x 2 * a2 + x 3 * a3 + x 4 * a4)
  have hx4_sq_le : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ sBound := sum_four_sq_le hx_le
  have hL_sq_ge : (tBound + (mLow : ℤ)) ^ 2 ≤ L ^ 2 := by
    have hmul := hgap.trans (hrow.trans
      (mul_le_mul_of_nonneg_left (add_le_add hx4_sq_le le_rfl) hden.le))
    linarith [le_of_mul_le_mul_left hmul hden]
  have htm_le_L : (tBound : ℝ) + (mLow : ℝ) ≤ |(L : ℝ)| := by
    have hnn : 0 ≤ (tBound : ℝ) + (mLow : ℝ) := by
      have : (0 : ℝ) ≤ (nUb : ℝ) := by exact_mod_cast hnUb_pos.le
      dsimp [tBound]; positivity
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq_eq_abs (L : ℝ)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hL_sq_ge)
  let η : Fin 5 → ℝ := ![Real.log 2, Real.log 3, Real.log 5, Real.log 7, Real.log α]
  set τ₁ : ℝ := η₀ + ∑ j : Fin 5, (x j : ℝ) * η j
  have hτ₁_lt : |τ₁| < 12 * α ^ (-((n - 1 : ℕ) : ℝ)) := by
    simpa [τ₁, η₀, α, Fin.sum_univ_five, x, η] using fiveD_tau_lt hk hn hn_gt hfact_eq
  set C : ℝ := (2 : ℝ) ^ b
  have hC_pos : 0 < C := pow_pos two_pos b
  have hround_le : |((y0 : ℝ) - C * η₀) +
      ∑ j : Fin 5, (x j : ℝ) * ((aVec j : ℝ) - C * η j)| ≤ (tBound : ℝ) := by
    have hfl := floor_approx_error_le (η₀ := η₀) (η := η) C hx_le
    have ha_fl : ∀ j : Fin 5, ⌊C * η j⌋ = aVec j := fun j ↦ by
      fin_cases j <;> simp [aVec, η, C, α, ha0, ha1, ha2, ha3, ha4]
    have hsum_fl : ∑ j : Fin 5, (x j : ℝ) * ((⌊C * η j⌋ : ℤ) - C * η j) =
        ∑ j : Fin 5, (x j : ℝ) * ((aVec j : ℝ) - C * η j) :=
      sum_congr rfl fun j _ ↦ by rw [ha_fl j]
    have hsum_t : (1 : ℝ) + ∑ _j : Fin 5, (nUb : ℝ) = (tBound : ℝ) := by
      dsimp [tBound]; push_cast; simp [sum_const]
    rwa [hy0, hsum_fl, hsum_t] at hfl
  have hL_decomp : (L : ℝ) = C * τ₁ +
      (((y0 : ℝ) - C * η₀) + ∑ j : Fin 5, (x j : ℝ) * ((aVec j : ℝ) - C * η j)) := by
    have hL_eq : (L : ℝ) = (y0 : ℝ) + ∑ j : Fin 5, (x j : ℝ) * (aVec j : ℝ) := by
      dsimp [L, aVec]; simp [Fin.sum_univ_five]
    have hsum_eq : ∑ j : Fin 5, (x j : ℝ) * (aVec j : ℝ) =
        ∑ j : Fin 5, (C * ((x j : ℝ) * η j) + (x j : ℝ) * ((aVec j : ℝ) - C * η j)) :=
      sum_congr rfl fun j _ ↦ by ring
    rw [hL_eq, hsum_eq, sum_add_distrib]; dsimp [τ₁]; rw [mul_add, mul_sum]; ring
  have hL_ub : |(L : ℝ)| ≤ C * |τ₁| + (tBound : ℝ) := by
    rw [hL_decomp]
    have h1 := (abs_add_le (C * τ₁) _).trans (add_le_add le_rfl hround_le)
    rwa [abs_mul, abs_of_pos hC_pos] at h1
  have hmLow_lt : (mLow : ℝ) < 12 * C * α ^ (-((n - 1 : ℕ) : ℝ)) := by
    linarith only [htm_le_L, hL_ub, mul_lt_mul_of_pos_left hτ₁_lt hC_pos]
  have hmLow_pow_lt : (mLow : ℝ) * α ^ 620 < 12 * C := by
    have ha_n_pos : 0 < α ^ (n - 1) := pow_pos (dominantRoot_pos hk) _
    have hcancel : α ^ (-((n - 1 : ℕ) : ℝ)) * α ^ (n - 1) = 1 := by
      rw [Real.rpow_neg (dominantRoot_pos hk).le, Real.rpow_natCast, inv_mul_cancel₀ ha_n_pos.ne']
    have hmul := mul_lt_mul_of_pos_right hmLow_lt ha_n_pos
    rw [mul_assoc (12 * C), hcancel, mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_lt_dominantRoot hk).le (by omega : 620 ≤ n - 1))
      (Nat.cast_nonneg mLow)).trans_lt hmul
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hsub_le_alpha : (((1 <<< (Q + 1)) - uHi : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Q + 1) * (α / 2) := by
    rw [one_shiftLeft_nat, Nat.cast_sub hu_lt.le, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have h1 : (2 : ℝ) ^ Q * (2 - (uHi : ℝ) / (2 : ℝ) ^ Q) = (2 : ℝ) ^ Q * 2 - (uHi : ℝ) := by
      field_simp [h2Q_pos.ne']
    linarith only [h1, mul_le_mul_of_nonneg_left
      (by linarith only [hu_ub] : 2 - (uHi : ℝ) / (2 : ℝ) ^ Q ≤ α) h2Q_pos.le]
  have hpAlpha_le := powTrunc_le_two_pow_mul_pow (Q := Q + 1) (n := 620)
    (x := (1 <<< (Q + 1)) - uHi) (r := α / 2)
    (div_nonneg (dominantRoot_pos hk).le zero_le_two) hsub_le_alpha
  have h620R : (12 : ℝ) * C * (2 : ℝ) ^ (Q + 1) ≤
      (mLow : ℝ) * (2 : ℝ) ^ 620 * (powTrunc (Q + 1) 620 ((1 <<< (Q + 1)) - uHi) : ℝ) := by
    have hcast : ((12 * (1 <<< (b + Q + 1)) : ℕ) : ℝ) ≤
        ((mLow * (1 <<< 620) * powTrunc (Q + 1) 620 ((1 <<< (Q + 1)) - uHi) : ℕ) : ℝ) := by
      exact_mod_cast h620
    rw [one_shiftLeft_nat, one_shiftLeft_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show b + Q + 1 = b + (Q + 1) by omega, pow_add] at hcast
    dsimp [C]; rwa [mul_assoc (12 : ℝ)]
  have hpow_div : (2 : ℝ) ^ 620 * ((2 : ℝ) ^ (Q + 1) * (α / 2) ^ 620) =
      α ^ 620 * (2 : ℝ) ^ (Q + 1) := by
    rw [div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 620 two_ne_zero), mul_comm]
  have hrhs_le : (mLow : ℝ) * (2 : ℝ) ^ 620 *
      (powTrunc (Q + 1) 620 ((1 <<< (Q + 1)) - uHi) : ℝ) ≤
      ((mLow : ℝ) * α ^ 620) * (2 : ℝ) ^ (Q + 1) :=
    (mul_le_mul_of_nonneg_left hpAlpha_le
      (mul_nonneg (Nat.cast_nonneg mLow) (pow_nonneg zero_le_two 620))).trans_eq
      (by rw [mul_assoc, hpow_div]; ring)
  exact absurd (le_of_mul_le_mul_right (h620R.trans hrhs_le) (pow_pos two_pos (Q + 1)))
    hmLow_pow_lt.not_ge

/-- Master soundness theorem for `checkFiveDCert`: if `checkFiveDCert cert = true`, `n ≥ k + 1`,
`P(L_n^{(k)}) ≤ 7`, and `n < 8.5e20 * k^7 * (log k)^3`, then `n ≤ 620`. -/
theorem smallK_le_620_of_fiveDCert (cert : FiveDCert) (hcert : checkFiveDCert cert = true)
    {n : ℕ} (hn : cert.k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat cert.k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (cert.k : ℝ) ^ 7 * Real.log cert.k ^ 3) : n ≤ 620 := by
  by_contra hn620
  have hn_gt : 620 < n := by omega
  dsimp [checkFiveDCert] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3_b, hQ_ge_b⟩, hbQ_b⟩, hQ800_b⟩, hnUb_pos_b⟩, hlu_b⟩, hu_lt_b⟩, hhi_b⟩, hlo_b⟩,
      hr4_lt_b⟩, htail_b⟩, hmatch⟩
  set k := cert.k; set b := cert.b; set Q := cert.Q; set N := cert.N
  set uLo := cert.uLo; set uHi := cert.uHi
  obtain ⟨a0, a1, a2, a3, a4, y0, ha0, ha1, ha2, ha3, ha4, hy0, htail_cert⟩ :=
    match_six_some hmatch
  clear hmatch
  obtain ⟨hrem_b, hmLog_b, hnUb_b, hden_b, mLow, hgap_b, h620_b⟩ :=
    checkFiveDCertTail_spec htail_cert
  clear htail_cert
  have hk2 : 2 ≤ k := by omega
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := pow_pos two_pos Q
  have hu_bds := dominantRoot_bounds_of_uCert hk2 hQ_ge_b hlu_b hu_lt_b hhi_b hlo_b
  set α : ℝ := dominantRoot k; set u : ℝ := 2 - α
  have huLo_le : (uLo : ℝ) ≤ (2 : ℝ) ^ Q * u := by
    rw [mul_comm]; exact ((div_lt_iff₀ h2Q_pos).mp hu_bds.1).le
  have huHi_ge : (2 : ℝ) ^ Q * u ≤ (uHi : ℝ) := by
    rw [mul_comm]; exact ((lt_div_iff₀ h2Q_pos).mp hu_bds.2).le
  have ha_gt1 : 1 < α := one_lt_dominantRoot hk2
  have h1mu2_pos : 0 < 1 - u / 2 := by dsimp [u]; linarith only [dominantRoot_pos hk2]
  have h1m2u3_pos : 0 < 1 - 2 * u / 3 := by dsimp [u]; linarith only [ha_gt1]
  have h1mu_pos : 0 < 1 - u := by dsimp [u]; linarith only [ha_gt1]
  have h1mku_pos : 0 < 1 - ((k : ℝ) + 1) * u / 2 := by
    linarith only [two_add_mul_dominantRoot_sub_two_pos hk2,
      show 2 + ((k : ℝ) + 1) * (α - 2) = 2 * (1 - ((k : ℝ) + 1) * u / 2) by dsimp [u]; ring]
  have hlog_alpha : Real.log α = Real.log 2 - (-Real.log (1 - u / 2)) := by
    conv_lhs => rw [show α = 2 * (1 - u / 2) by dsimp [u]; ring]
    rw [Real.log_mul two_ne_zero h1mu2_pos.ne']; ring
  have hcomb_eq : (2 * α - 1) * binetCoeff k α =
      (3 / 2) * (1 - 2 * u / 3) * (1 - u) / (1 - ((k : ℝ) + 1) * u / 2) := by
    rw [binetCoeff_def, show 2 * α - 1 = 3 * (1 - 2 * u / 3) by dsimp [u]; ring,
      show α - 1 = 1 - u by dsimp [u]; ring,
      show 2 + ((k : ℝ) + 1) * (α - 2) = 2 * (1 - ((k : ℝ) + 1) * u / 2) by dsimp [u]; ring]
    field_simp [h1mku_pos.ne']
  set η₀ : ℝ := -Real.log ((2 * α - 1) * binetCoeff k α)
  have hη₀_eq : η₀ = Real.log 2 - Real.log 3 +
      (-Real.log (1 - 2 * u / 3)) + (-Real.log (1 - u)) -
        (-Real.log (1 - ((k : ℝ) + 1) * u / 2)) := by
    dsimp [η₀]
    rw [hcomb_eq, Real.log_div (by positivity) h1mku_pos.ne',
      Real.log_mul (by positivity) h1mu_pos.ne',
      Real.log_mul (by norm_num) h1m2u3_pos.ne', Real.log_div (by norm_num) two_ne_zero]
    ring
  have hr1_bds := nat_le_floor_div_two_and_ceil huLo_le huHi_ge
  have hr2_bds := nat_le_floor_div_three_and_ceil huLo_le huHi_ge
  have hr4_bds := nat_le_floor_div_two_and_ceil
    (by have h1 := mul_le_mul_of_nonneg_left huLo_le (Nat.cast_nonneg (k + 1))
        push_cast at h1 ⊢; linarith only [h1] :
      (((k + 1) * uLo : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q * (((k : ℝ) + 1) * u))
    (by have h1 := mul_le_mul_of_nonneg_left huHi_ge (Nat.cast_nonneg (k + 1))
        push_cast at h1 ⊢; linarith only [h1] :
      (2 : ℝ) ^ Q * (((k : ℝ) + 1) * u) ≤ (((k + 1) * uHi : ℕ) : ℝ))
  have hr3_max : uHi ≤ ((k + 1) * uHi + 1) / 2 := by
    have : 2 * uHi ≤ (k + 1) * uHi := Nat.mul_le_mul_right uHi (by omega); omega
  have hr4_le : ((k + 1) * uLo) / 2 ≤ ((k + 1) * uHi + 1) / 2 :=
    Nat.div_le_div_right ((Nat.mul_le_mul_left (k + 1) hlu_b.le).trans (Nat.le_succ _))
  have ht1_bds := negLog_bounds_of_le (by omega : uLo / 2 ≤ (uHi + 1) / 2)
    (by omega : (uHi + 1) / 2 ≤ ((k + 1) * uHi + 1) / 2) hr4_lt_b htail_b hr1_bds.1 hr1_bds.2
  have ht2_bds := negLog_bounds_of_le (by omega : (2 * uLo) / 3 ≤ (2 * uHi + 2) / 3)
    (by omega : (2 * uHi + 2) / 3 ≤ ((k + 1) * uHi + 1) / 2) hr4_lt_b htail_b hr2_bds.1 hr2_bds.2
  have ht3_bds := negLog_bounds_of_le hlu_b.le hr3_max hr4_lt_b htail_b huLo_le huHi_ge
  have ht4_bds := negLog_bounds_of_le hr4_le le_rfl hr4_lt_b htail_b hr4_bds.1 hr4_bds.2
  have hl2_bds := shift_bounds_of_le_800 (by omega : Q ≤ 800) log2CertBounds.1 log2CertBounds.2
  have hl3_bds := shift_bounds_of_le_800 (by omega : Q ≤ 800) log3CertBounds.1 log3CertBounds.2
  have hla_bds := la_combine hl2_bds ht1_bds hlog_alpha
  have he0_bds := e0_combine hl2_bds hl3_bds ht2_bds ht3_bds ht4_bds hη₀_eq
  have ha0_eq := floor_log_of_shift_bounds Q b log2Lo800 log2Hi800 (by omega) (by omega)
    log2CertBounds.1 log2CertBounds.2 (certFloor_bounds ha0).1 (certFloor_bounds ha0).2
  have ha1_eq := floor_log_of_shift_bounds Q b log3Lo800 log3Hi800 (by omega) (by omega)
    log3CertBounds.1 log3CertBounds.2 (certFloor_bounds ha1).1 (certFloor_bounds ha1).2
  have ha2_eq := floor_log_of_shift_bounds Q b log5Lo800 log5Hi800 (by omega) (by omega)
    log5CertBounds.1 log5CertBounds.2 (certFloor_bounds ha2).1 (certFloor_bounds ha2).2
  have ha3_eq := floor_log_of_shift_bounds Q b log7Lo800 log7Hi800 (by omega) (by omega)
    log7CertBounds.1 log7CertBounds.2 (certFloor_bounds ha3).1 (certFloor_bounds ha3).2
  have ha4_eq := floor_two_pow_mul_eq_of_bounds (by omega) hla_bds.1 hla_bds.2
    (certFloor_bounds ha4).1 (certFloor_bounds ha4).2
  have hy0_eq := floor_two_pow_mul_eq_of_bounds (by omega) he0_bds.1 he0_bds.2
    (certFloor_bounds hy0).1 (certFloor_bounds hy0).2
  have hn_le_nUb : (n : ℤ) ≤ cert.nUb := Int.le_of_lt (by
    exact_mod_cast fiveD_nUb_lt hk3_b hmLog_b hnUb_b hn_ub)
  have huHi_lt_Q1 : uHi < 2 ^ (Q + 1) :=
    (by rwa [one_shiftLeft_nat] at hu_lt_b : uHi < 2 ^ (Q + 1 - k)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact fiveD_lll_contra hk2 hn hn_gt hnUb_pos_b hn_le_nUb huHi_lt_Q1 hu_bds.2
    ha0_eq ha1_eq ha2_eq ha3_eq ha4_eq hy0_eq (seven_smooth_exps_le hk2 (by omega) hp)
    hrem_b hden_b hgap_b h620_b

/-! ### 4. Homogeneous 5D LLL Reduction for $k = 2$ -/

private def k2uLo : ℕ :=
  (0x18722191a02d60fa8318cfe7e8c48df2fbdf76250317 * radix256) +
    0x636b81e4e57b8bcf9c5ab62603d3ab0b61203f2e3ee929039f603f9de43db5ed

private def k2uHi : ℕ := k2uLo + 5

private lemma k2u_bounds :
    (k2uLo : ℝ) / (2 : ℝ) ^ 430 < 2 - dominantRoot 2 ∧
      2 - dominantRoot 2 < (k2uHi : ℝ) / (2 : ℝ) ^ 430 :=
  dominantRoot_bounds_of_uCert (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma k2_log_alpha_bounds :
    ((((log2Lo800 >>> 370 : ℕ) : ℤ) -
        ((negLogOneSubApprox 430 ((k2uHi + 1) / 2) 190 : ℤ) + 381) : ℤ) : ℝ) ≤
      (2 : ℝ) ^ 430 * Real.log (dominantRoot 2) ∧
    (2 : ℝ) ^ 430 * Real.log (dominantRoot 2) ≤
      (((((log2Hi800 >>> 370) + 1 : ℕ) : ℤ) -
        ((negLogOneSubApprox 430 (k2uLo / 2) 190 : ℤ) - 1) : ℤ) : ℝ) := by
  have h2_430_pos : (0 : ℝ) < (2 : ℝ) ^ 430 := pow_pos two_pos 430
  have huLo_le : (k2uLo : ℝ) ≤ (2 : ℝ) ^ 430 * (2 - dominantRoot 2) := by
    rw [mul_comm]; exact ((div_lt_iff₀ h2_430_pos).mp k2u_bounds.1).le
  have huHi_ge : (2 : ℝ) ^ 430 * (2 - dominantRoot 2) ≤ (k2uHi : ℝ) := by
    rw [mul_comm]; exact ((lt_div_iff₀ h2_430_pos).mp k2u_bounds.2).le
  have hr1_bds := nat_le_floor_div_two_and_ceil huLo_le huHi_ge
  have ht1_bds := negLog_bounds_of_le (by decide +kernel : k2uLo / 2 ≤ (k2uHi + 1) / 2) le_rfl
    (by decide +kernel : (k2uHi + 1) / 2 < 1 <<< 430)
    (by decide +kernel : ((k2uHi + 1) / 2) ^ 191 * (1 <<< 430) ≤
      ((1 <<< 430) - (k2uHi + 1) / 2) * (1 <<< (430 * 190))) hr1_bds.1 hr1_bds.2
  rw [show (2 : ℤ) * ((190 : ℕ) : ℤ) + 1 = 381 by decide] at ht1_bds
  have hl2_bds := shift_bounds_of_le_800 (Q := 430) (by decide) log2CertBounds.1 log2CertBounds.2
  have h1m_pos : 0 < 1 - (2 - dominantRoot 2) / 2 := by
    linarith only [dominantRoot_pos (by decide : 2 ≤ 2)]
  have hlog_alpha : Real.log (dominantRoot 2) =
      Real.log 2 - (-Real.log (1 - (2 - dominantRoot 2) / 2)) := by
    conv_lhs => rw [show dominantRoot 2 = 2 * (1 - (2 - dominantRoot 2) / 2) by ring]
    rw [Real.log_mul two_ne_zero h1m_pos.ne']; ring
  exact la_combine hl2_bds ht1_bds hlog_alpha

private def k2aVec : Fin 5 → ℤ :=
  ![Int.fdiv ((log2Lo800 >>> 370 : ℕ) : ℤ) ((1 : ℤ) <<< 20),
    Int.fdiv ((log3Lo800 >>> 370 : ℕ) : ℤ) ((1 : ℤ) <<< 20),
    Int.fdiv ((log5Lo800 >>> 370 : ℕ) : ℤ) ((1 : ℤ) <<< 20),
    Int.fdiv ((log7Lo800 >>> 370 : ℕ) : ℤ) ((1 : ℤ) <<< 20),
    Int.fdiv (((log2Lo800 >>> 370 : ℕ) : ℤ) -
      ((negLogOneSubApprox 430 ((k2uHi + 1) / 2) 190 : ℤ) + 381)) ((1 : ℤ) <<< 20)]

private lemma k2aVec_eq_floor :
    k2aVec 0 = ⌊(2 : ℝ) ^ 410 * Real.log 2⌋ ∧ k2aVec 1 = ⌊(2 : ℝ) ^ 410 * Real.log 3⌋ ∧
      k2aVec 2 = ⌊(2 : ℝ) ^ 410 * Real.log 5⌋ ∧ k2aVec 3 = ⌊(2 : ℝ) ^ 410 * Real.log 7⌋ ∧
      k2aVec 4 = ⌊(2 : ℝ) ^ 410 * Real.log (dominantRoot 2)⌋ := by
  have hc0 : k2aVec 0 * ((1 : ℤ) <<< 20) ≤ ((log2Lo800 >>> 370 : ℕ) : ℤ) ∧
      (((log2Hi800 >>> 370) + 1 : ℕ) : ℤ) < (k2aVec 0 + 1) * ((1 : ℤ) <<< 20) := by decide +kernel
  have hc1 : k2aVec 1 * ((1 : ℤ) <<< 20) ≤ ((log3Lo800 >>> 370 : ℕ) : ℤ) ∧
      (((log3Hi800 >>> 370) + 1 : ℕ) : ℤ) < (k2aVec 1 + 1) * ((1 : ℤ) <<< 20) := by decide +kernel
  have hc2 : k2aVec 2 * ((1 : ℤ) <<< 20) ≤ ((log5Lo800 >>> 370 : ℕ) : ℤ) ∧
      (((log5Hi800 >>> 370) + 1 : ℕ) : ℤ) < (k2aVec 2 + 1) * ((1 : ℤ) <<< 20) := by decide +kernel
  have hc3 : k2aVec 3 * ((1 : ℤ) <<< 20) ≤ ((log7Lo800 >>> 370 : ℕ) : ℤ) ∧
      (((log7Hi800 >>> 370) + 1 : ℕ) : ℤ) < (k2aVec 3 + 1) * ((1 : ℤ) <<< 20) := by decide +kernel
  have hc4 : k2aVec 4 * ((1 : ℤ) <<< 20) ≤
      ((log2Lo800 >>> 370 : ℕ) : ℤ) - ((negLogOneSubApprox 430 ((k2uHi + 1) / 2) 190 : ℤ) + 381) ∧
      (((log2Hi800 >>> 370) + 1 : ℕ) : ℤ) - ((negLogOneSubApprox 430 (k2uLo / 2) 190 : ℤ) - 1) <
        (k2aVec 4 + 1) * ((1 : ℤ) <<< 20) := by decide +kernel
  have hla := k2_log_alpha_bounds
  exact ⟨(floor_log_of_shift_bounds 430 410 log2Lo800 log2Hi800 (by decide) (by decide)
      log2CertBounds.1 log2CertBounds.2 hc0.1 hc0.2).symm,
    (floor_log_of_shift_bounds 430 410 log3Lo800 log3Hi800 (by decide) (by decide)
      log3CertBounds.1 log3CertBounds.2 hc1.1 hc1.2).symm,
    (floor_log_of_shift_bounds 430 410 log5Lo800 log5Hi800 (by decide) (by decide)
      log5CertBounds.1 log5CertBounds.2 hc2.1 hc2.2).symm,
    (floor_log_of_shift_bounds 430 410 log7Lo800 log7Hi800 (by decide) (by decide)
      log7CertBounds.1 log7CertBounds.2 hc3.1 hc3.2).symm,
    (floor_two_pow_mul_eq_of_bounds (P := 430) (b := 410) (by decide)
      hla.1 hla.2 hc4.1 hc4.2).symm⟩

private def k2A : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    (if i.1 = 4 then k2aVec j else 0) + (if j.1 < 4 ∧ i.1 = j.1 then 1 else 0)

private def k2U : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![
    ![-0x22a94dcd0cbf8eaca0661, -0x914f5ba6cb11e22ac129, 0x3db001afd32bbf421fc5a,
      0xc8e2eee9cc5d5cfa7bfd, -0x574e62b3db217241718b],
    ![-0x1231c35e2687ef89398ea, -0x16bd30f94592f30a571e6, -0x2b6131b3a4331e9a4329,
      -0x23961eb3334eea1858b9b, -0x12f510b55fd748d742e1c],
    ![-0x153f36cc910edd57413a7, -0x1c1040d2c48a8ef0687fd, -0x12a621cf4d70130c2c63a,
      0x315a88ca979b6a361b257, 0x2d4d6d30d9d70dedfbd12],
    ![0x11683f93816ad2a8440a9, -0x2777ed4686dde163bf45, 0x118cee6e4053d06f00cd5,
      0x5268f2ebab9ae1c2f181, -0x30e8d3f7184fbf30825f4],
    ![0x5c22b3af9f21d568c5e28, 0xa8d47f64d751f86bc739d, -0x5b4397f6b7a2986206c2b,
      -0x7abc11c27033fe127c880, 0x6166e2e2d4a0109005fdb]
  ]

private def k2V : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![
    ![0x979d316e380baa19e0d5bdd4d82592bb5c1a543e8b30e35d6e93444769477e3b9b652090161bd0cfcf,
      0xf04d74a0bf7fdd46ff8c301865bc089b2409e921e40d1e3723368276e149ea45a75c830c903e3e59ab,
      0x160097188219b2d97f09d705f68e83368cc8e7a501a43fa384d9ee63d5ef1a15ed7adda362c5601c9f0,
      0x1a9a2689db6dfd65f204112d6c7bcb4ecffe9c7edf6a9ba66d3f63ba7af5ad359cb9a84c111704dfee6,
      0x6941bed563bfd9fe13abc113678fe5261b0560677279ca2420efa5727d7a7beedd61671856c73379a3],
    ![-0x7afb4f6f130639f90c22f5506915bbb2c6cee1ccd5f87ec38950454cd685e69a8079b00a6c88a06681,
      -0xc2ebddbfad688c29dd9fea2c83fd5ba473cc5023ccfb5eadeddfaa61717518af7ce98f09651e624b9a,
      -0x11d8dfb90dcd76e6d3466ce43bf5526dac9035f07e40a8f6821ffadfe1f507801589028ead0288ae722,
      -0x15940d37b6189a793dfd089372f4fe1c7eda1a38ff90761445d82c1c26997926af4da55e4dcca86f733,
      -0x55610898d7ab1ec8cf53638da93cdf2e79c49b0a6979f01bb214c99e65629ef1012393fbfb2fbae5c1],
    ![0x54fa911a06f37578fa0cef491a837e48433d4d058d7755030dfd70856dae4a55d59e6a0faea3731efe,
      0x86b02c2fb2a435afb44d158f12094755516ec6fb4540ef3dc8ea0e42491b3f1ce4440116f39b27e1ca,
      0xc5508a33ccbdbc0d909f062d0132ddebe9a93b271ebf414170607e1e8e66cc7b4d7bad71f2cdc445a9,
      0xee90ca4a1235dc9b7409460b9a432ba0c6696eb5e10637f8c07a20a186563f3deb747f33fc24540259,
      0x3afeee9d4e39f3c10c59b4b69dcc5b431c253282bdef6dc24fc2eaf616cc99d763792a6c55aeb0991c],
    ![-0x32d94da1b4cae1ddb6ffd82545f5fe415e5893cab8d639959c837ed410579b669157dcb7906552519e,
      -0x5097f000a296f08fc30a5e0cf3a063636979799acaf0b8e93c508c5b4fbc20a3f759499bfc1480e697,
      -0x76113dfc6a5c4dc1c93615df9d487c870015ce09395f867c0d21179b9fac04f718899847e2a96df60b,
      -0x8ec030ba96e7ceea953bffd746be098a69f32a9c2863ae24b8dcbce7394acffd8ce60a856a84f1f009,
      -0x234d2853142a05c71cfe5f592f01d3cedff54b886ae6af0c6008251d70873ad87c3dd121278755a214],
    ![0x554d40a8c25d06ded1875bf9ab03324617170966c503436b37dc57e73a55cff338c9fa9a57bc8ba8fd,
      0x873339f8a4bdb51ed30d42795fda0708d5c72b1eff514885c0200e427377d8fc84e593dcde31bb8cf8,
      0xc61087bfb8af2ae353e6395bbf6ed024c887e5f649a09a2251c3c316c87f5c3ef100005605b0a7d5c7,
      0xef78eb22de8db9184859b599c8ea7dc351012374de15b133e62ef1fea47707ee0a48d398525c09767e,
      0x3b38560527754c7356334c333619e586c6d44bd3e13704365572c7f49aa85f16f1cea7c970a77e2dee]
  ]

private def k2M : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![
    ![0x484c0df9a673daa7808a39930e2c40fe283ffa83cf0ea3c964f6a1910618020eb231553e6ab91e35f5,
      0x5ddb9380de7587181b9aed66e40569792a06259109f4d589fd629e6f74b5ee5f81e74b146517f1435d,
      0x217198784cdbf37618eb8bec1d1b00ee1da2e2aac42abdfd5290e312f9ec55ca1b452a24e8e87e6768,
      -0x37d5ff3ffa99e6b1ed39e573abb51243dc2e0165c427405b388f5c9b215d5c982f76afa8f723d0c7f0,
      -0x6941bed563bfd9fe13abc113678fe5261b0560677279ca2420efa5727d7a7beedd61671856c73379a3],
    ![-0x18d4ed1700adc57b1369e56f17456dfc694fc6daa6fcd8092d75148fb90c8af2b2668cc486d32176db,
      0x6a3010f92762dc7db6609e6bc6f54584612b399375e07da7802d4d2041fa32e62938b5ee74a78c4d9e,
      0x5bfca21c251c0be16c952be6e52634d57690dc028fad0b84b15ab283d46f34f50958a8ea32effab3d2,
      0x512e8d32e7f8c057414920b12f61ce02eb060da78525858c60938bb55d5c9af1b4c0340e79ecb8ff3d,
      0x55610898d7ab1ec8cf53638da93cdf2e79c49b0a6979f01bb214c99e65629ef1012393fbfb2fbae5c1],
    ![-0x5924c5673a4a269c41f470ed145d7d6d00ba3276f4c35b88c5e678b2b27837d9ff6870f035faa08c26,
      0x3aed43a317c518d31f5526f4ac0f23e696c62cfc099f8ef8e1f95b919232f42834e4aef5585e481cce,
      0x33d5fada246a8ba5e62ccb6ece5b4ad47de77959b767c76a82df18a3b6441c551a703b9747e0bc3b7b,
      0xb5f0f717af59f9aaaa6de059e32d4cd04def327e6dd37a2b747317b97ae6352d6002cf40ff520d8c3,
      -0x3afeee9d4e39f3c10c59b4b69dcc5b431c253282bdef6dc24fc2eaf616cc99d763792a6c55aeb0991c],
    ![-0xb054e7fcf664bd92084e24beaa2b250ad47ede14940f249b9948a9b2d1461766b13dce6c249f111fa,
      0x4707e11e41bd72442b803afb4a786a81b4fa6251240a4160d8116670b237e99b6705f775cc4f76054b,
      -0x58a1bf63f20c1aab9541c48780b6375e90613696a1b9a9e32d2e65bc0a5e6ea79d0d31d3d6210c01a1,
      -0x5e300bc1e0d617a4b82f0804b0c2f9e899320d6f26c6d2254dc989124c31789dc1c39d93be3eaceb83,
      0x234d2853142a05c71cfe5f592f01d3cedff54b886ae6af0c6008251d70873ad87c3dd121278755a214],
    ![-0x62a4772e2e66667ef50cda84a68aae044fba8cc50a60b9de7a68c82d0286bf8fdac9dddf96bf2f9d9,
      0x38ac9c388dc1c1c887a3d87f4e44ea82843f98c4ee5ebc0f52b3e1f0286b590d7b638d971c14574400,
      0x1087c13561794333f9599e0fb9922607bf20ddbea9a9f65521fc6cb64982ac61f9c04ffc824791a025,
      0x8364e1aa20a0afb8ed458d6daaf101a97dd9faf8c6c73c7af70f1b32798dd6f8beec1864295e9c3606,
      -0x3b38560527754c7356334c333619e586c6d44bd3e13704365572c7f49aa85f16f1cea7c970a77e2dee]
  ]

private def k2D : ℤ :=
  -(((0x1ecc2caec5160994be04204a968c7020d327ac8 * radix256 : ℕ) +
      0xccd1df277dbc02839c7537f50a1f27b1966df8ad359f0b1248da29824b26295d : ℕ) : ℤ)

private def mat5Mul (X Y : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j + X i 4 * Y 4 j

private lemma mat5Mul_eq (X Y : Matrix (Fin 5) (Fin 5) ℤ) : mat5Mul X Y = X * Y := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; rfl

private def checkMat5MulEq (X Y Z : Matrix (Fin 5) (Fin 5) ℤ) : Bool :=
  (List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦
    decide (X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j + X i 4 * Y 4 j = Z i j)

private lemma mat5Mul_eq_of_check {X Y Z : Matrix (Fin 5) (Fin 5) ℤ}
    (h : checkMat5MulEq X Y Z = true) : X * Y = Z := by
  simp only [checkMat5MulEq, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
    true_implies] at h
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; exact h i j

private def k2DMat : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j ↦ if i = j then k2D else 0

private lemma k2DMat_eq : k2DMat = k2D • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  ext i j; by_cases hij : i = j <;> simp [k2DMat, hij]

private def k2SumSqM : ℤ :=
  ((List.finRange 5).map fun i ↦ ((List.finRange 5).map fun j ↦ k2M i j ^ 2).sum).sum

private lemma k2SumSqM_eq : (∑ i : Fin 5, ∑ j : Fin 5, k2M i j ^ 2) = k2SumSqM := by
  simp only [Fin.sum_univ_five, k2SumSqM, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rfl

private def k2mLow : ℕ := 1458370927284604466316348

private lemma k2_abs_sum_err_le {x : Fin 5 → ℤ} {C : ℝ} {η : Fin 5 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ j : Fin 5, |(x j : ℝ)| ≤ B)
    (ha : ∀ j : Fin 5, |(k2aVec j : ℝ) - C * η j| ≤ 1) :
    |∑ j : Fin 5, (x j : ℝ) * ((k2aVec j : ℝ) - C * η j)| ≤ 5 * B := by
  calc |∑ j : Fin 5, (x j : ℝ) * ((k2aVec j : ℝ) - C * η j)|
      ≤ ∑ j : Fin 5, |(x j : ℝ) * ((k2aVec j : ℝ) - C * η j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 5, B := sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (hx j) (ha j) (abs_nonneg _) hB).trans_eq (mul_one B)
    _ = 5 * B := by simp [sum_const, card_univ, Fintype.card_fin]

/-- Homogeneous 5D LLL reduction for `k = 2`: if `n ≥ 3`, `P(L_n^{(2)}) ≤ 7`, and
`n < 8.5e20 * 2^7 * (log 2)^3`, then `n ≤ 620`. -/
theorem smallK_two_le_620 {n : ℕ} (hn : 3 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 2 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (2 : ℝ) ^ 7 * Real.log 2 ^ 3) : n ≤ 620 := by
  by_contra hn620
  have hn_gt : 620 < n := by omega
  have hk2 : 2 ≤ 2 := le_rfl
  set α : ℝ := dominantRoot 2
  have ha_pos : 0 < α := dominantRoot_pos hk2
  have ha_sq : α ^ 2 = α + 1 := by
    have h := dominantRoot_pow_eq_sum hk2
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one] at h; linarith
  have hcomb_eq : binetCoeff 2 α * (2 * α - 1) = α := by
    have hden_ne : (2 + ((2 : ℕ) + 1 : ℝ) * (α - 2)) ≠ 0 :=
      (two_add_mul_dominantRoot_sub_two_pos hk2).ne'
    rw [binetCoeff_def, div_mul_eq_mul_div, div_eq_iff hden_ne]; push_cast
    linear_combination -ha_sq
  have hn_lt_4e22 : (n : ℝ) < 4 * 10 ^ 22 := by
    have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hpow3 := pow_lt_pow_left₀ hlog2_lt (Real.log_nonneg (by norm_num)) (by decide : 3 ≠ 0)
    nlinarith
  set nUb : ℤ := 4 * 10 ^ 22
  have hn_le_nUb : (n : ℤ) ≤ nUb :=
    Int.le_of_lt (by exact_mod_cast hn_lt_4e22 : (n : ℤ) < 4 * 10 ^ 22)
  obtain ⟨pa, pb, pc, pd, hfact, hpa, hpb, hpc, hpd⟩ := seven_smooth_exps_le hk2 hn hp
  let x : Fin 5 → ℤ := ![(pa : ℤ), (pb : ℤ), (pc : ℤ), (pd : ℤ), -(n : ℤ)]
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h4 := congrFun h0 4; simp only [x, Matrix.cons_val, Pi.zero_apply] at h4; omega
  have hx_le : ∀ j : Fin 5, |(x j : ℝ)| ≤ (nUb : ℝ) := fun j ↦ by
    fin_cases j <;> dsimp [x] <;> try rw [Int.cast_neg, abs_neg]
    all_goals (rw [abs_of_nonneg (by positivity)]; exact Int.cast_le.mpr (by omega))
  have hUV : k2U * k2V = 1 := mat5Mul_eq_of_check (by decide +kernel)
  have hMB : k2M * (k2A * k2U) = k2D • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
    rw [← mat5Mul_eq k2A k2U, ← k2DMat_eq]; exact mat5Mul_eq_of_check (by decide +kernel)
  have hadj := homogeneous_adjugate_bound k2A k2U k2V (k2A * k2U) k2M k2D
    rfl hUV hMB (by decide +kernel) hx_ne
  set L : ℤ := ∑ j : Fin 5, x j * k2aVec j
  have hAx_sq : (∑ j : Fin 5, (k2A.mulVec x) j ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + L ^ 2 := by
    have h03 : ∀ i : Fin 5, i.1 < 4 → (k2A.mulVec x) i = x i := fun i hi ↦ by
      fin_cases i <;> first
        | (exfalso; dsimp at hi; omega) | simp [k2A, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have h4 : (k2A.mulVec x) 4 = L := by
      simp [k2A, L, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    rw [Fin.sum_univ_five, h03 0 (by decide), h03 1 (by decide),
      h03 2 (by decide), h03 3 (by decide), h4]
  rw [hAx_sq, k2SumSqM_eq] at hadj
  have hgap : k2SumSqM * (4 * nUb ^ 2 + (5 * nUb + (k2mLow : ℤ)) ^ 2) ≤ k2D ^ 2 := by
    decide +kernel
  have hsumSq_pos : 0 < k2SumSqM := by decide +kernel
  have hx4_sq_le : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 4 * nUb ^ 2 := sum_four_sq_le hx_le
  have hL_sq_ge : (5 * nUb + (k2mLow : ℤ)) ^ 2 ≤ L ^ 2 := by
    have h3 := hgap.trans (hadj.trans
      (mul_le_mul_of_nonneg_left (add_le_add hx4_sq_le le_rfl) hsumSq_pos.le))
    linarith [le_of_mul_le_mul_left h3 hsumSq_pos]
  have hm_le_L : 5 * (nUb : ℝ) + (k2mLow : ℝ) ≤ |(L : ℝ)| := by
    have hnn : 0 ≤ 5 * (nUb : ℝ) + (k2mLow : ℝ) := by dsimp [nUb]; positivity
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq_eq_abs (L : ℝ)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hL_sq_ge)
  let η : Fin 5 → ℝ := ![Real.log 2, Real.log 3, Real.log 5, Real.log 7, Real.log α]
  set τ₁ : ℝ := ∑ j : Fin 5, (x j : ℝ) * η j
  have hfactR : (genLucasNat 2 n : ℝ) = (2 : ℝ) ^ pa * 3 ^ pb * 5 ^ pc * 7 ^ pd := by
    exact_mod_cast hfact
  have hexp_τ₁ : Real.exp τ₁ = (genLucasNat 2 n : ℝ) * α ^ (-((n : ℤ))) := by
    have hτ₁_eq : τ₁ = (pa : ℝ) * Real.log 2 + (pb : ℝ) * Real.log 3 +
        (pc : ℝ) * Real.log 5 + (pd : ℝ) * Real.log 7 + (-(n : ℝ)) * Real.log α := by
      dsimp [τ₁]; rw [Fin.sum_univ_five]; dsimp [x, η]; push_cast; rfl
    rw [hτ₁_eq, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, Real.exp_log two_pos,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 7),
      neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log ha_pos]
    conv_rhs => rw [zpow_neg, zpow_natCast]
    rw [hfactR]
  have herr : |(genLucasNat 2 n : ℝ) - α ^ n| < 3 / 2 := by
    have h := abs_genLucas_sub_binet_lt hk2 (by omega : (2 : ℤ) - 2 ≤ (n : ℤ))
    have hbinet_eq : binetCoeff 2 α * (2 * α - 1) * α ^ ((n : ℤ) - 1) = α ^ n := by
      rw [hcomb_eq, ← zpow_one_add₀ ha_pos.ne', add_sub_cancel, zpow_natCast]
    rwa [show (genLucas 2 (n : ℤ) : ℝ) = (genLucasNat 2 n : ℝ) from by
      rw [genLucas_natCast]; rfl, hbinet_eq] at h
  have hexp_sub : |Real.exp τ₁ - 1| < (3 / 2) * α ^ (-((n : ℕ) : ℝ)) := by
    rw [hexp_τ₁, zpow_neg, zpow_natCast]
    have ha_n_pos : 0 < α ^ n := pow_pos ha_pos n
    have hid : (genLucasNat 2 n : ℝ) * (α ^ n)⁻¹ - 1 = ((genLucasNat 2 n : ℝ) - α ^ n) / α ^ n :=
      by field_simp [ha_n_pos.ne']
    rw [hid, abs_div, abs_of_pos ha_n_pos, Real.rpow_neg ha_pos.le, Real.rpow_natCast,
      ← div_eq_mul_inv]
    exact div_lt_div_of_pos_right herr ha_n_pos
  have ha16 : (8 : ℝ) / 5 < α := by
    have ha15 : (3 : ℝ) / 2 < α := by
      have h := two_mul_one_sub_lt_dominantRoot hk2; norm_num at h; exact h
    have ha158 : (158 / 100 : ℝ) < α := by nlinarith
    nlinarith [show (158 / 100 : ℝ) ^ 2 < α ^ 2 by nlinarith]
  have hdelta_half : (3 / 2 : ℝ) * α ^ (-((n : ℕ) : ℝ)) ≤ 1 / 2 := by
    have h1 : (3 : ℝ) ≤ α ^ n := (by norm_num : (3 : ℝ) ≤ (8 / 5 : ℝ) ^ 3).trans
      ((pow_le_pow_right₀ (by norm_num) (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) ha16.le n))
    rw [Real.rpow_neg ha_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_iff₀ (pow_pos ha_pos n)]
    linarith only [h1]
  have hτ₁_lt : |τ₁| < 3 * α ^ (-((n : ℕ) : ℝ)) := by
    linarith only [abs_lt_two_mul_of_exp_sub_lt hdelta_half hexp_sub]
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = (2 : ℝ) ^ 410 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have ha_err : ∀ j : Fin 5, |(k2aVec j : ℝ) - C * η j| ≤ 1 := fun j ↦ by
    have habs : ∀ r : ℝ, |(⌊r⌋ : ℝ) - r| ≤ 1 := fun r ↦
      abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one r], by linarith only [Int.floor_le r]⟩
    fin_cases j <;> simp [η, α, hC_eq, k2aVec_eq_floor, habs]
  have hL_decomp : (L : ℝ) = C * τ₁ + ∑ j : Fin 5, (x j : ℝ) * ((k2aVec j : ℝ) - C * η j) := by
    have h1 : (L : ℝ) = ∑ j : Fin 5, (x j : ℝ) * (k2aVec j : ℝ) := by dsimp [L]; push_cast; rfl
    rw [h1]; dsimp [τ₁]; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hL_ub : |(L : ℝ)| ≤ C * |τ₁| + 5 * (nUb : ℝ) := by
    rw [hL_decomp]
    have h1 := (abs_add_le (C * τ₁) _).trans
      (add_le_add le_rfl (k2_abs_sum_err_le (by dsimp [nUb]; positivity) hx_le ha_err))
    rwa [abs_mul, abs_of_pos hC_pos] at h1
  have hmLow_lt : (k2mLow : ℝ) < 3 * C * α ^ (-((n : ℕ) : ℝ)) := by
    linarith only [hm_le_L, hL_ub, mul_lt_mul_of_pos_left hτ₁_lt hC_pos]
  have hmLow_pow_lt : (k2mLow : ℝ) * (8 / 5 : ℝ) ^ 620 < 3 * C := by
    have ha_n_pos : 0 < α ^ n := pow_pos ha_pos n
    have hcancel : α ^ (-((n : ℕ) : ℝ)) * α ^ n = 1 := by
      rw [Real.rpow_neg ha_pos.le, Real.rpow_natCast, inv_mul_cancel₀ ha_n_pos.ne']
    have hmul := mul_lt_mul_of_pos_right hmLow_lt ha_n_pos
    rw [mul_assoc (3 * C), hcancel, mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) ha16.le 620).trans
      (pow_le_pow_right₀ (one_lt_dominantRoot hk2).le (by omega : 620 ≤ n)))
      (Nat.cast_nonneg k2mLow)).trans_lt hmul
  have hcontr : 3 * C ≤ (k2mLow : ℝ) * (8 / 5 : ℝ) ^ 620 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), hC_eq]
    exact_mod_cast (by decide +kernel : 3 * 2 ^ 410 * 5 ^ 620 ≤ k2mLow * 8 ^ 620)
  exact absurd hcontr hmLow_pow_lt.not_ge

end Papers.arxiv_2311_13047
