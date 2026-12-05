module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.Defs

import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Counterexample to Literal Line 876 of Theorem 3 for $\alpha > 1$

Formalizes the genuine-carrier counterexample (`erratum_L876_alpha_gt_one`) showing that the
literal upper-index intra-block inequality in Theorem 3 (`\label{T3}`, `main.tex` line 876) is
false for $\alpha > 1$ even when all hypotheses of Theorem 3 are satisfied.

## Main declarations

- `erratum_L876_alpha_gt_one`: constructs a compact positive diagonal (hence sectorial at
  $\theta = 0$) operator $B$ on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfying $\Theta(B) \subseteq
  \mathfrak{L}_0(0)$, $B \in \mathfrak{S}^\star_{3/2}$, and $(\ln^{1 + 2/3} x)'_{s_m(B)^{-1}} =
  o((m + 1)^{-2/3})$, for which no eigenvalue enumeration `ev`, bracket sequence `N`, and
  constant $K > 0$ can satisfy both the gap inequality (line 872) and the literal upper-index
  intra-block inequality (line 876).

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 3.5, Theorem 3 (`\label{T3}`, lines 865--879 and 1033): `erratum_L876_alpha_gt_one`.

## Formalization Notes

- At `main.tex` line 876, Theorem 3 prints $|\lambda_{N_\nu + k}|^{\alpha - 1}$ in place of
  $|\lambda_{N_\nu + k - 1}|^{\alpha - 1}$ (line 1033); `erratum_L876_alpha_gt_one` refutes the
  line-876 inequality jointly with line 872 at $\alpha = 3/2$.
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators
open Filter Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Dyadic-block sequence and divergence helper -/

section BlockSequence

private def blkBase (k : ℕ) : ℕ :=
  2 ^ k * (k + 64) * Nat.log 2 (k + 64)

private lemma six_le_natLog_add_64 (k : ℕ) : 6 ≤ Nat.log 2 (k + 64) := by
  have h1 : Nat.log 2 (2 ^ 6) ≤ Nat.log 2 (k + 64) := by
    refine Nat.log_mono_right ?_
    simp only [Nat.reducePow]; omega
  rwa [Nat.log_pow one_lt_two] at h1

private lemma blkBase_zero : blkBase 0 = 384 := by
  have h : Nat.log 2 (2 ^ 6) = 6 := Nat.log_pow one_lt_two 6
  simp only [Nat.reducePow] at h
  simp [blkBase, h]

private lemma two_mul_blkBase_le (k : ℕ) : 2 * blkBase k ≤ blkBase (k + 1) := by
  have hlog : Nat.log 2 (k + 64) ≤ Nat.log 2 (k + 1 + 64) := Nat.log_mono_right (by omega)
  calc 2 * blkBase k
      = 2 ^ (k + 1) * (k + 64) * Nat.log 2 (k + 64) := by
        dsimp only [blkBase]; rw [pow_succ]; ring
    _ ≤ 2 ^ (k + 1) * (k + 1 + 64) * Nat.log 2 (k + 1 + 64) := by gcongr; omega
    _ = blkBase (k + 1) := rfl

private lemma blkBase_ge_384_mul (k : ℕ) : 384 * 2 ^ k ≤ blkBase k := by
  have hlog := six_le_natLog_add_64 k
  calc 384 * 2 ^ k = 2 ^ k * 64 * 6 := by ring
    _ ≤ 2 ^ k * (k + 64) * Nat.log 2 (k + 64) := by gcongr; omega
    _ = blkBase k := rfl

private lemma blkBase_pos (k : ℕ) : 0 < blkBase k :=
  lt_of_lt_of_le (by have := Nat.one_le_pow k 2 zero_lt_two; omega) (blkBase_ge_384_mul k)

private lemma natLog_eq_of_le_of_lt {p k : ℕ} (hle : 2 ^ k ≤ p) (hlt : p < 2 ^ (k + 1)) :
    Nat.log 2 p = k := by
  have hp0 : p ≠ 0 := by have := Nat.one_le_pow k 2 zero_lt_two; omega
  have h1 : k ≤ Nat.log 2 p := by
    simpa [Nat.log_pow one_lt_two] using Nat.log_mono_right (b := 2) hle
  have h2 : Nat.log 2 p < k + 1 := by
    rw [← Nat.pow_lt_pow_iff_right one_lt_two]
    exact (Nat.pow_log_le_self 2 hp0).trans_lt hlt
  omega

private lemma not_summable_inv_add_64_natLog :
    ¬ Summable (fun k : ℕ ↦ ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹) := by
  intro hsum
  let g : ℝ → ℝ := fun x ↦ Real.log (Real.log (x + 64))
  have hexp2 : Real.exp 2 < 64 := by
    have he := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt g (((x + 64) * Real.log (x + 64))⁻¹) x := fun x hx ↦ by
    have hx64 : (0 : ℝ) < x + 64 := by linarith
    have hl_gt : 2 < Real.log (x + 64) := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) (by linarith)
    have h1 := ((hasDerivAt_id x).add_const (64 : ℝ)).log (by simpa using hx64.ne')
    have h2 := h1.log (by linarith : Real.log (x + 64) ≠ 0)
    refine h2.congr_deriv ?_
    simp only [id_eq, mul_inv]; ring
  have hnatlog_le (k : ℕ) : (Nat.log 2 (k + 64) : ℝ) ≤ 2 * Real.log (k + 64 : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 (k + 64) : ℕ) : ℝ) ≤ (k + 64 : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have h2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (k + 64))]
  have hstep (k : ℕ) :
      g ((k : ℝ) + 1) - g (k : ℝ) ≤
        2 * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ := by
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g _ (by linarith : (k : ℝ) < (k : ℝ) + 1)
      (fun x hx ↦ (hderiv x ((Nat.cast_nonneg k).trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ((Nat.cast_nonneg k).trans hx.1.le))
    rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hmv
    have hk64 : (0 : ℝ) < (k : ℝ) + 64 := by positivity
    have hkl : 0 < Real.log ((k : ℝ) + 64) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hkc : (k : ℝ) + 64 ≤ c + 64 := by linarith [hc.1]
    have hinv1 : ((c + 64) * Real.log (c + 64))⁻¹ ≤ ((k + 64 : ℝ) * Real.log (k + 64 : ℝ))⁻¹ :=
      inv_anti₀ (mul_pos hk64 hkl) (mul_le_mul hkc (Real.log_le_log hk64 hkc) hkl.le (by linarith))
    have hnl : 0 < (Nat.log 2 (k + 64) : ℝ) := by
      exact_mod_cast (by have := six_le_natLog_add_64 k; omega)
    have hinv2 : ((k + 64 : ℝ) * Real.log (k + 64 : ℝ))⁻¹ ≤
        2 * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ := by
      have hmul : (k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ) ≤
          2 * ((k + 64 : ℝ) * Real.log (k + 64 : ℝ)) := by
        nlinarith [hnatlog_le k]
      have h1 := inv_anti₀ (mul_pos hk64 hnl) hmul
      rw [mul_inv, show ((2 : ℝ)⁻¹ * ((k + 64 : ℝ) * Real.log (k + 64 : ℝ))⁻¹) =
        ((k + 64 : ℝ) * Real.log (k + 64 : ℝ))⁻¹ / 2 by ring] at h1
      linarith
    linarith
  have htele (N : ℕ) :
      g (N : ℝ) - g 0 ≤ 2 * ∑ k ∈ Finset.range N, ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith [hstep N]
  have htend : Tendsto (fun N : ℕ ↦ g (N : ℝ) - g 0) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).atTop_add tendsto_const_nhds
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend
    (2 * (∑' k : ℕ, ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹) + 1)).exists
  have hle := hsum.sum_le_tsum (Finset.range N) fun k _ ↦ by
    have := six_le_natLog_add_64 k; positivity
  linarith [htele N]

private noncomputable def blkState : ℕ → ℝ × ℝ × ℕ
  | 0 => (2, 3, 0)
  | 1 => ((blkBase 0 : ℝ), 3, 0)
  | p + 2 =>
    let st := blkState (p + 1)
    let M := st.1
    let z := st.2.1
    let j := st.2.2
    let k := Nat.log 2 (p + 1)
    let h := ((256 * blkBase k : ℕ) : ℝ)⁻¹
    if p + 2 = 2 ^ (k + 1) then ((blkBase (k + 1) : ℝ), z, j)
    else if z - h ≤ ((j + 2 : ℕ) : ℝ)⁻¹ then (M + (3 / 2) / z, (j + 4 : ℝ), j + 1)
    else (M + (3 / 2) / z, z - h, j)

private noncomputable def blkM (q : ℕ) : ℝ := (blkState q).1
private noncomputable def blkZ (q : ℕ) : ℝ := (blkState q).2.1
private noncomputable def blkJ (q : ℕ) : ℕ := (blkState q).2.2

private lemma blkState_succ_ge_one {p : ℕ} (hp : 1 ≤ p) :
    blkState (p + 1) =
      let st := blkState p
      let M := st.1
      let z := st.2.1
      let j := st.2.2
      let k := Nat.log 2 p
      let h := ((256 * blkBase k : ℕ) : ℝ)⁻¹
      if p + 1 = 2 ^ (k + 1) then ((blkBase (k + 1) : ℝ), z, j)
      else if z - h ≤ ((j + 2 : ℕ) : ℝ)⁻¹ then (M + (3 / 2) / z, (j + 4 : ℝ), j + 1)
      else (M + (3 / 2) / z, z - h, j) := by
  rcases p with _ | p
  · omega
  · rfl

private lemma blkState_succ_branch1 {p : ℕ} (hp : 1 ≤ p)
    (h1 : p + 1 = 2 ^ (Nat.log 2 p + 1)) :
    blkState (p + 1) = ((blkBase (Nat.log 2 p + 1) : ℝ), blkZ p, blkJ p) := by
  rw [blkState_succ_ge_one hp]; dsimp only; split_ifs; rfl

private lemma blkState_succ_branch2 {p : ℕ} (hp : 1 ≤ p)
    (h1 : p + 1 ≠ 2 ^ (Nat.log 2 p + 1))
    (h2 : blkZ p - ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ ≤ ((blkJ p + 2 : ℕ) : ℝ)⁻¹) :
    blkState (p + 1) = (blkM p + (3 / 2 : ℝ) / blkZ p, (blkJ p + 4 : ℝ), blkJ p + 1) := by
  rw [blkState_succ_ge_one hp]; dsimp only; split_ifs with h_1 h_2
  · exact absurd h_1 h1
  · rfl
  · exact absurd h2 h_2

private lemma blkState_succ_branch3 {p : ℕ} (hp : 1 ≤ p)
    (h1 : p + 1 ≠ 2 ^ (Nat.log 2 p + 1))
    (h2 : ¬ (blkZ p - ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ ≤
        ((blkJ p + 2 : ℕ) : ℝ)⁻¹)) :
    blkState (p + 1) =
      (blkM p + (3 / 2 : ℝ) / blkZ p,
        blkZ p - ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹, blkJ p) := by
  rw [blkState_succ_ge_one hp]; dsimp only; split_ifs with h_1 h_2
  · exact absurd h_1 h1
  · exact absurd h_2 h2
  · rfl

private lemma blkZ_inv (q : ℕ) :
    ((blkJ q + 2 : ℕ) : ℝ)⁻¹ < blkZ q ∧ blkZ q ≤ (blkJ q + 3 : ℝ) := by
  induction q with
  | zero => norm_num [blkZ, blkJ, blkState]
  | succ q ih =>
    rcases q with _ | q
    · norm_num [blkZ, blkJ, blkState]
    · by_cases h1 : q + 1 + 1 = 2 ^ (Nat.log 2 (q + 1) + 1)
      · rw [blkZ, blkJ, blkState_succ_branch1 (by omega) h1]; exact ih
      · by_cases h2 : blkZ (q + 1) - ((256 * blkBase (Nat.log 2 (q + 1)) : ℕ) : ℝ)⁻¹ ≤
            ((blkJ (q + 1) + 2 : ℕ) : ℝ)⁻¹
        · rw [blkZ, blkJ, blkState_succ_branch2 (by omega) h1 h2]
          constructor
          · have hpos : (1 : ℝ) < ((blkJ (q + 1) + 1 + 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 < blkJ (q + 1) + 1 + 2)
            have hgt1 : (1 : ℝ) < (blkJ (q + 1) + 4 : ℝ) := by
              exact_mod_cast (by omega : 1 < blkJ (q + 1) + 4)
            exact (inv_lt_one_of_one_lt₀ hpos).trans hgt1
          · push_cast; linarith
        · rw [blkZ, blkJ, blkState_succ_branch3 (by omega) h1 h2]
          have : 0 < blkBase (Nat.log 2 (q + 1)) := blkBase_pos _
          have hh : (0 : ℝ) < ((256 * blkBase (Nat.log 2 (q + 1)) : ℕ) : ℝ)⁻¹ := by positivity
          exact ⟨lt_of_not_ge h2, by linarith [ih.2]⟩

private noncomputable def blkV (q : ℕ) : ℝ :=
  2 * (blkJ q : ℝ) + ((blkJ q : ℝ) + 3 - blkZ q)

private lemma blkV_le {q : ℕ} (hq : 1 ≤ q) :
    blkV q ≤ (Nat.log 2 q : ℝ) / 2 +
      ((q - 2 ^ Nat.log 2 q : ℕ) : ℝ) / ((256 * 2 ^ Nat.log 2 q : ℕ) : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num [blkV, blkJ, blkZ, blkState]
  | succ q hq ih =>
    let k := Nat.log 2 q
    have ih' : blkV q ≤ (k : ℝ) / 2 +
        ((q - 2 ^ k : ℕ) : ℝ) / ((256 * 2 ^ k : ℕ) : ℝ) := ih
    have h2k_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hq_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
    have hbase_le : (2 ^ k : ℝ) ≤ (blkBase k : ℝ) := by
      exact_mod_cast (blkBase_ge_384_mul k).trans' (by omega : 2 ^ k ≤ 384 * 2 ^ k)
    have hpos_2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hh_le : ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤ ((256 * 2 ^ k : ℕ) : ℝ)⁻¹ := by
      push_cast; exact inv_anti₀ (by positivity) (by gcongr)
    by_cases h1 : q + 1 = 2 ^ (k + 1)
    · have hlog : Nat.log 2 (q + 1) = k + 1 := by
        rw [h1]; exact Nat.log_pow one_lt_two (k + 1)
      have hsub : q + 1 - 2 ^ Nat.log 2 (q + 1) = 0 := by rw [hlog, h1, Nat.sub_self]
      have hVeq : blkV (q + 1) = blkV q := by
        simp only [blkV, blkJ, blkZ, blkState_succ_branch1 hq h1]
      have hdiff_le : ((q - 2 ^ k : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by
        exact_mod_cast (show q - 2 ^ k ≤ 2 ^ k by rw [pow_succ] at hq_lt; omega)
      have hdiv_le : ((q - 2 ^ k : ℕ) : ℝ) / ((256 * 2 ^ k : ℕ) : ℝ) ≤ (1 / 256 : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((256 * 2 ^ k : ℕ) : ℝ))]
        push_cast; linarith
      have hzero : ((0 : ℕ) : ℝ) / ((256 * 2 ^ (k + 1) : ℕ) : ℝ) = 0 := by simp
      rw [hVeq, hsub, hlog, hzero]; push_cast; linarith
    · have hlt : q + 1 < 2 ^ (k + 1) := by omega
      have hlog : Nat.log 2 (q + 1) = k := natLog_eq_of_le_of_lt (by omega) hlt
      have hsub : q + 1 - 2 ^ k = (q - 2 ^ k) + 1 := by omega
      rw [hlog, hsub]
      by_cases h2 : blkZ q - ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤ ((blkJ q + 2 : ℕ) : ℝ)⁻¹
      · have hVeq : blkV (q + 1) = 2 * ((blkJ q + 1 : ℕ) : ℝ) +
            (((blkJ q + 1 : ℕ) : ℝ) + 3 - ((blkJ q : ℝ) + 4)) := by
          simp only [blkV, blkJ, blkZ, blkState_succ_branch2 hq h1 h2]
        have hz_ub : blkZ q ≤ (1 / 2 : ℝ) + ((256 * blkBase k : ℕ) : ℝ)⁻¹ := by
          have hinv_le : ((blkJ q + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast (by omega : 2 ≤ blkJ q + 2))
          linarith
        have hh_lt_half : ((256 * blkBase k : ℕ) : ℝ)⁻¹ < 1 / 2 := by
          have h384 : (384 : ℝ) ≤ (blkBase k : ℝ) := by
            have := blkBase_ge_384_mul k
            have := Nat.one_le_pow k 2 zero_lt_two
            exact_mod_cast (by omega : 384 ≤ blkBase k)
          have : (2 : ℝ) < ((256 * blkBase k : ℕ) : ℝ) := by push_cast; linarith
          rw [one_div]; exact inv_strictAnti₀ two_pos this
        have hstep_le : blkV (q + 1) ≤ blkV q := by
          rw [hVeq, blkV]; push_cast
          have : (0 : ℝ) ≤ (blkJ q : ℝ) := Nat.cast_nonneg _
          linarith
        refine hstep_le.trans (ih'.trans ?_)
        have hnn : (0 : ℝ) ≤ ((256 * 2 ^ k : ℕ) : ℝ)⁻¹ := by positivity
        rw [Nat.cast_add, Nat.cast_one, add_div, one_div]; linarith
      · have hVeq : blkV (q + 1) = blkV q + ((256 * blkBase k : ℕ) : ℝ)⁻¹ := by
          simp only [blkV, blkJ, blkZ, blkState_succ_branch3 hq h1 h2]; ring
        rw [hVeq, Nat.cast_add, Nat.cast_one, add_div, one_div]
        linarith [ih', hh_le]

private lemma blkJ_le_natLog (q : ℕ) : blkJ q ≤ Nat.log 2 q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [blkJ, blkState]
  · have hV := blkV_le hq
    have hz := (blkZ_inv q).2
    have hjV : 2 * (blkJ q : ℝ) ≤ blkV q := by
      rw [blkV]; linarith
    have hsub_lt : (q - 2 ^ Nat.log 2 q : ℕ) < 2 ^ Nat.log 2 q := by
      have h1 := Nat.pow_log_le_self 2 hq.ne'
      have h2 := Nat.lt_pow_succ_log_self one_lt_two q
      rw [pow_succ] at h2; omega
    have hfrac_lt : ((q - 2 ^ Nat.log 2 q : ℕ) : ℝ) / ((256 * 2 ^ Nat.log 2 q : ℕ) : ℝ) <
        (1 / 256 : ℝ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((256 * 2 ^ Nat.log 2 q : ℕ) : ℝ))]
      push_cast
      have : ((q - 2 ^ Nat.log 2 q : ℕ) : ℝ) + 1 ≤ (2 ^ Nat.log 2 q : ℝ) := by
        exact_mod_cast hsub_lt
      linarith
    rcases Nat.eq_zero_or_pos (Nat.log 2 q) with hk0 | hkpos
    · have hj_lt : (blkJ q : ℝ) < 1 := by
        rw [hk0] at hV hfrac_lt; norm_num at hV; linarith
      have hj0 : blkJ q = 0 := by
        by_contra h
        have h1 : (1 : ℝ) ≤ (blkJ q : ℝ) := by exact_mod_cast (by omega : 1 ≤ blkJ q)
        linarith
      rw [hj0]; exact Nat.zero_le _
    · have hk1 : (1 : ℝ) ≤ (Nat.log 2 q : ℝ) := by exact_mod_cast hkpos
      have hj_le : (blkJ q : ℝ) ≤ (Nat.log 2 q : ℝ) := by linarith
      exact_mod_cast hj_le

private lemma blkJ_monotone : Monotone blkJ :=
  monotone_nat_of_le_succ fun p ↦ by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [blkJ, blkState]
    · change blkJ p ≤ (blkState (p + 1)).2.2
      by_cases h1 : p + 1 = 2 ^ (Nat.log 2 p + 1)
      · rw [blkState_succ_branch1 hp h1]
      · by_cases h2 : blkZ p - ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ ≤
            ((blkJ p + 2 : ℕ) : ℝ)⁻¹
        · rw [blkState_succ_branch2 hp h1 h2]; exact Nat.le_succ _
        · rw [blkState_succ_branch3 hp h1 h2]

private lemma blkM_two_pow (k : ℕ) : blkM (2 ^ k) = (blkBase k : ℝ) := by
  cases k with
  | zero => simp [blkM, blkState]
  | succ k =>
    have hp : 1 ≤ 2 ^ (k + 1) - 1 := by
      have := Nat.one_le_pow k 2 zero_lt_two
      rw [pow_succ]; omega
    have hlog : Nat.log 2 (2 ^ (k + 1) - 1) = k := natLog_eq_of_le_of_lt (by
      have := Nat.one_le_pow k 2 zero_lt_two; rw [pow_succ]; omega) (by omega)
    have h1 : (2 ^ (k + 1) - 1) + 1 = 2 ^ (Nat.log 2 (2 ^ (k + 1) - 1) + 1) := by
      rw [hlog]; omega
    rw [show 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 by omega, blkM, blkState_succ_branch1 hp h1, hlog]

private lemma blkM_ub {q : ℕ} (hq : 1 ≤ q) :
    blkM q ≤ (blkBase (Nat.log 2 q) : ℝ) +
      ((q - 2 ^ Nat.log 2 q : ℕ) : ℝ) * ((3 / 2 : ℝ) * (Nat.log 2 q + 2)) ∧
    blkM q < (5 / 4 : ℝ) * (blkBase (Nat.log 2 q) : ℝ) := by
  have hstep_bd (r : ℕ) :
      (blkBase r : ℝ) + (2 ^ r : ℝ) * ((3 / 2 : ℝ) * (r + 2)) ≤ (5 / 4 : ℝ) * (blkBase r : ℝ) := by
    have hlog := six_le_natLog_add_64 r
    have hlin : (3 / 2 : ℝ) * (r + 2) ≤
        (1 / 4 : ℝ) * ((r + 64 : ℝ) * (Nat.log 2 (r + 64) : ℝ)) := by
      have hr6 : (6 : ℝ) ≤ (Nat.log 2 (r + 64) : ℝ) := by exact_mod_cast hlog
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    have h1 : (2 ^ r : ℝ) * ((3 / 2 : ℝ) * (r + 2)) ≤
        (1 / 4 : ℝ) * ((2 ^ r : ℝ) * ((r + 64 : ℝ) * (Nat.log 2 (r + 64) : ℝ))) := by
      calc (2 ^ r : ℝ) * ((3 / 2 : ℝ) * (r + 2))
          ≤ (2 ^ r : ℝ) * ((1 / 4 : ℝ) * ((r + 64 : ℝ) * (Nat.log 2 (r + 64) : ℝ))) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = (1 / 4 : ℝ) * ((2 ^ r : ℝ) * ((r + 64 : ℝ) * (Nat.log 2 (r + 64) : ℝ))) := by ring
    have hB : (blkBase r : ℝ) = (2 ^ r : ℝ) * ((r + 64 : ℝ) * (Nat.log 2 (r + 64) : ℝ)) := by
      dsimp only [blkBase]; push_cast; ring
    linarith
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [blkM, blkState, Nat.log_one_right, pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul,
      add_zero, le_refl, true_and]
    have h0 : (0 : ℝ) < (blkBase 0 : ℝ) := by rw [blkBase_zero]; norm_num
    linarith
  | succ q hq ih =>
    let k := Nat.log 2 q
    have h2k_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hq_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
    by_cases h1 : q + 1 = 2 ^ (k + 1)
    · have hlog : Nat.log 2 (q + 1) = k + 1 := by
        rw [h1]; exact Nat.log_pow one_lt_two (k + 1)
      have hM : blkM (q + 1) = (blkBase (k + 1) : ℝ) := by
        rw [h1]; exact blkM_two_pow (k + 1)
      rw [hlog, hM, h1, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      have hpos : (0 : ℝ) < (blkBase (k + 1) : ℝ) := by exact_mod_cast blkBase_pos (k + 1)
      exact ⟨le_rfl, by linarith⟩
    · have hlt : q + 1 < 2 ^ (k + 1) := by omega
      have hlog : Nat.log 2 (q + 1) = k := natLog_eq_of_le_of_lt (by omega) hlt
      have hsub : q + 1 - 2 ^ k = (q - 2 ^ k) + 1 := by omega
      have hM_eq : blkM (q + 1) = blkM q + (3 / 2 : ℝ) / blkZ q := by
        by_cases h2 : blkZ q - ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤ ((blkJ q + 2 : ℕ) : ℝ)⁻¹
        · rw [blkM, blkState_succ_branch2 hq h1 h2]
        · rw [blkM, blkState_succ_branch3 hq h1 h2]
      have hz_inv : (blkZ q)⁻¹ < (k + 2 : ℝ) := by
        have hz := (blkZ_inv q).1
        have hj : ((blkJ q + 2 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by
          have := blkJ_le_natLog q
          exact_mod_cast (by omega : blkJ q + 2 ≤ k + 2)
        have hpos_z : 0 < blkZ q := lt_trans (by positivity) hz
        exact ((inv_lt_comm₀ (by positivity) hpos_z).mp hz).trans_le hj
      have hinc : (3 / 2 : ℝ) / blkZ q ≤ (3 / 2 : ℝ) * (k + 2 : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hz_inv.le (by norm_num)
      have hub : blkM (q + 1) ≤ (blkBase k : ℝ) +
          ((q + 1 - 2 ^ k : ℕ) : ℝ) * ((3 / 2 : ℝ) * (k + 2 : ℝ)) := by
        rw [hM_eq, hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [ih.1, hinc]
      have hsub_le : ((q + 1 - 2 ^ k : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by
        exact_mod_cast (by rw [pow_succ] at hlt; omega : q + 1 - 2 ^ k ≤ 2 ^ k)
      have h54 : blkM (q + 1) < (5 / 4 : ℝ) * (blkBase k : ℝ) := by
        have hpos_step : 0 ≤ (3 / 2 : ℝ) * (k + 2 : ℝ) := by positivity
        have h1' : blkM q + (3 / 2 : ℝ) / blkZ q < blkM q + (3 / 2 : ℝ) * (k + 2 : ℝ) := by
          rw [div_eq_mul_inv]
          linarith [mul_lt_mul_of_pos_left hz_inv (by norm_num : (0 : ℝ) < 3 / 2)]
        have h2' : blkM q + (3 / 2 : ℝ) * (k + 2 : ℝ) ≤
            (blkBase k : ℝ) + ((q + 1 - 2 ^ k : ℕ) : ℝ) * ((3 / 2 : ℝ) * (k + 2 : ℝ)) := by
          rw [hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith [ih.1]
        have h3' : (blkBase k : ℝ) + ((q + 1 - 2 ^ k : ℕ) : ℝ) * ((3 / 2 : ℝ) * (k + 2 : ℝ)) ≤
            (blkBase k : ℝ) + (2 ^ k : ℝ) * ((3 / 2 : ℝ) * (k + 2 : ℝ)) := by gcongr
        linarith [hstep_bd k]
      rw [hlog]; exact ⟨hub, h54⟩

private lemma blkM_strictMono : StrictMono blkM :=
  strictMono_nat_of_lt_succ fun q ↦ by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [blkM, blkM, blkState, blkState, blkBase_zero]; norm_num
    · let k := Nat.log 2 q
      by_cases h1 : q + 1 = 2 ^ (k + 1)
      · have hM1 : blkM (q + 1) = (blkBase (k + 1) : ℝ) := by
          rw [blkM, blkState_succ_branch1 hq h1]
        have hub := (blkM_ub hq).2
        have hpos : (0 : ℝ) < (blkBase k : ℝ) := by exact_mod_cast blkBase_pos k
        have h2b : (2 : ℝ) * (blkBase k : ℝ) ≤ (blkBase (k + 1) : ℝ) := by
          exact_mod_cast two_mul_blkBase_le k
        rw [hM1]; linarith
      · have hM_eq : blkM (q + 1) = blkM q + (3 / 2 : ℝ) / blkZ q := by
          by_cases h2 : blkZ q - ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤ ((blkJ q + 2 : ℕ) : ℝ)⁻¹
          · rw [blkM, blkState_succ_branch2 hq h1 h2]
          · rw [blkM, blkState_succ_branch3 hq h1 h2]
        have hz_pos : 0 < blkZ q := lt_trans (by positivity) (blkZ_inv q).1
        rw [hM_eq]; linarith [div_pos (by norm_num : (0 : ℝ) < 3 / 2) hz_pos]

private lemma one_lt_blkM (q : ℕ) : 1 < blkM q := by
  have h0 : (1 : ℝ) < blkM 0 := by norm_num [blkM, blkState]
  exact h0.trans_le (blkM_strictMono.monotone (Nat.zero_le q))

private lemma blkM_ge_192_mul {q : ℕ} (hq : 1 ≤ q) : 192 * (q + 1 : ℝ) ≤ blkM q := by
  let k := Nat.log 2 q
  have hle : blkBase k ≤ blkM q := by
    rw [← blkM_two_pow k]
    exact blkM_strictMono.monotone (Nat.pow_log_le_self 2 (by omega))
  have hlt : (q + 1 : ℝ) ≤ 2 * (2 ^ k : ℝ) := by
    have := Nat.lt_pow_succ_log_self one_lt_two q
    rw [pow_succ'] at this
    change q < 2 * 2 ^ k at this
    exact_mod_cast (by omega : q + 1 ≤ 2 * 2 ^ k)
  have hb : (384 : ℝ) * (2 ^ k : ℝ) ≤ (blkBase k : ℝ) := by
    exact_mod_cast blkBase_ge_384_mul k
  linarith

private lemma blkJ_unbounded (R : ℕ) : ∃ q ≥ 1, R < blkJ q := by
  let blkW : ℕ → ℝ := fun q ↦
    ((blkJ q + 3 : ℝ) * (blkJ q + 2 : ℝ)) / 2 + ((blkJ q : ℝ) + 3 - blkZ q)
  have hstep : ∀ p ≥ 1, blkW p + ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ *
      (if p + 1 = 2 ^ (Nat.log 2 p + 1) then (0 : ℝ) else 1) ≤ blkW (p + 1) := fun p hp ↦ by
    let k := Nat.log 2 p
    by_cases h1 : p + 1 = 2 ^ (k + 1)
    · have hW : blkW (p + 1) = blkW p := by
        simp only [blkW, blkJ, blkZ, blkState_succ_branch1 hp h1]
      rw [hW]; simp [k, h1]
    · simp only [k, h1, ↓reduceIte, mul_one]
      have hz := (blkZ_inv p).1
      have hb_ge : ((k + 2 : ℕ) : ℝ) ≤ (blkBase k : ℝ) := by
        have := blkBase_ge_384_mul k
        have := Nat.one_le_pow k 2 zero_lt_two
        have hlt : k + 2 ≤ blkBase k := by
          have hk_lt : k < 2 ^ k := Nat.lt_pow_self one_lt_two
          omega
        exact_mod_cast hlt
      have hhz : ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤ blkZ p := by
        have hj : ((blkJ p + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (blkJ_le_natLog p) 2
        have : 0 < blkBase k := blkBase_pos k
        have h1' : ((blkJ p + 2 : ℕ) : ℝ) ≤ ((256 * blkBase k : ℕ) : ℝ) := by
          push_cast at hj hb_ge ⊢; linarith
        exact (inv_anti₀ (by positivity) h1').trans hz.le
      by_cases h2 : blkZ p - ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤ ((blkJ p + 2 : ℕ) : ℝ)⁻¹
      · have hW1 : blkW (p + 1) = (((blkJ p + 1 : ℕ) : ℝ) + 3) *
            (((blkJ p + 1 : ℕ) : ℝ) + 2) / 2 +
            (((blkJ p + 1 : ℕ) : ℝ) + 3 - ((blkJ p : ℝ) + 4)) := by
          simp only [blkW, blkJ, blkZ, blkState_succ_branch2 hp h1 h2]
        have hdiff : blkW (p + 1) - blkW p = blkZ p := by
          rw [hW1]; dsimp only [blkW]; push_cast; ring
        linarith
      · have hW1 : blkW (p + 1) = ((blkJ p : ℝ) + 3) * ((blkJ p : ℝ) + 2) / 2 +
            ((blkJ p : ℝ) + 3 - (blkZ p - ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹)) := by
          simp only [blkW, blkJ, blkZ, blkState_succ_branch3 hp h1 h2]
        have hdiff : blkW (p + 1) - blkW p = ((256 * blkBase k : ℕ) : ℝ)⁻¹ := by
          rw [hW1]; dsimp only [blkW, k]; ring
        linarith
  have hW_mono : ∀ p ≥ 1, blkW p ≤ blkW (p + 1) := fun p hp ↦ by
    have : 0 < blkBase (Nat.log 2 p) := blkBase_pos _
    have hnn : 0 ≤ ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ *
        (if p + 1 = 2 ^ (Nat.log 2 p + 1) then (0 : ℝ) else 1) := by
      split_ifs <;> positivity
    linarith [hstep p hp]
  have hblk_gain (k : ℕ) (hk : 1 ≤ k) :
      ((512 : ℝ) * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ ≤
        blkW (2 ^ (k + 1)) - blkW (2 ^ k) := by
    have hsum : ∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
        ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ *
          (if p + 1 = 2 ^ (Nat.log 2 p + 1) then (0 : ℝ) else 1) ≤
        blkW (2 ^ (k + 1) - 1) - blkW (2 ^ k) := by
      have htele := Finset.sum_Ico_sub blkW (by
        have := Nat.one_le_pow k 2 zero_lt_two; rw [pow_succ]; omega : 2 ^ k ≤ 2 ^ (k + 1) - 1)
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq htele
      have hp1 : 1 ≤ p := (Nat.one_le_pow k 2 zero_lt_two).trans (Finset.mem_Ico.mp hp).1
      linarith [hstep p hp1]
    have hlast : blkW (2 ^ (k + 1) - 1) ≤ blkW (2 ^ (k + 1)) := by
      have hp1 : 1 ≤ 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_pow k 2 zero_lt_two; rw [pow_succ]; omega
      simpa only [show (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1) by omega] using
        hW_mono (2 ^ (k + 1) - 1) hp1
    have hterm : ∀ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
        ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤
          ((256 * blkBase (Nat.log 2 p) : ℕ) : ℝ)⁻¹ *
            (if p + 1 = 2 ^ (Nat.log 2 p + 1) then (0 : ℝ) else 1) := fun p hp ↦ by
      rw [Finset.mem_Ico] at hp
      have hlog : Nat.log 2 p = k := natLog_eq_of_le_of_lt hp.1 (by omega)
      have hne : p + 1 ≠ 2 ^ (k + 1) := by omega
      rw [hlog]; simp [hne]
    have hcard : 2 ^ (k - 1) ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).card := by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases k with | zero => omega | succ m => simp [pow_succ']
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 zero_lt_two
      rw [Nat.card_Ico, pow_succ, h2k]; omega
    have hpos_inv : (0 : ℝ) < ((256 * blkBase k : ℕ) : ℝ)⁻¹ := by
      have := blkBase_pos k; positivity
    have hlow : (2 ^ (k - 1) : ℝ) * ((256 * blkBase k : ℕ) : ℝ)⁻¹ ≤
        ∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1), ((256 * blkBase k : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpos_inv.le
    have heq : (2 ^ (k - 1) : ℝ) * ((256 * blkBase k : ℕ) : ℝ)⁻¹ =
        ((512 : ℝ) * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ := by
      have h2k : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
        cases k with | zero => omega | succ m => simp [pow_succ']
      have hlog64 : (0 : ℝ) < (Nat.log 2 (k + 64) : ℝ) := by
        exact_mod_cast (by have := six_le_natLog_add_64 k; omega)
      have h2km1 : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
      simp only [blkBase]; push_cast; rw [h2k]; field_simp [h2km1]; ring
    linarith [hlow.trans (Finset.sum_le_sum hterm)]
  by_contra hbd
  push Not at hbd
  have hW_bd : ∀ q : ℕ, blkW q ≤ ((R + 3 : ℝ) * (R + 2 : ℝ)) / 2 + (R + 3 : ℝ) := fun q ↦ by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      norm_num [blkW, blkJ, blkZ, blkState]; nlinarith
    · have hj : (blkJ q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hbd q hq
      have hz_nn : 0 ≤ blkZ q := (lt_trans (by positivity) (blkZ_inv q).1).le
      have h1 : (blkJ q + 3 : ℝ) * (blkJ q + 2 : ℝ) / 2 ≤ (R + 3 : ℝ) * (R + 2 : ℝ) / 2 := by
        gcongr
      have h2 : (blkJ q : ℝ) + 3 - blkZ q ≤ (R + 3 : ℝ) := by linarith
      dsimp only [blkW]; linarith
  let C : ℝ := ((R + 3 : ℝ) * (R + 2 : ℝ)) / 2 + (R + 3 : ℝ)
  have htele_sum : ∀ N : ℕ,
      ∑ k ∈ Finset.Ico 1 (N + 1), ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ ≤
        512 * (C - blkW 2) := fun N ↦ by
    have hsum_le : ∑ k ∈ Finset.Ico 1 (N + 1),
        ((512 : ℝ) * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ ≤
        ∑ k ∈ Finset.Ico 1 (N + 1), (blkW (2 ^ (k + 1)) - blkW (2 ^ k)) :=
      Finset.sum_le_sum fun k hk ↦ hblk_gain k (Finset.mem_Ico.mp hk).1
    have htele : ∑ k ∈ Finset.Ico 1 (N + 1), (blkW (2 ^ (k + 1)) - blkW (2 ^ k)) =
        blkW (2 ^ (N + 1)) - blkW (2 ^ 1) :=
      Finset.sum_Ico_sub (fun k ↦ blkW (2 ^ k)) (Nat.le_add_left 1 N)
    have hfac : ∑ k ∈ Finset.Ico 1 (N + 1),
        ((512 : ℝ) * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ =
        512⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_inv]
    rw [htele, hfac, show (2 ^ 1 : ℕ) = 2 by norm_num] at hsum_le
    rw [← inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 512)]
    have hC : blkW (2 ^ (N + 1)) ≤ C := hW_bd (2 ^ (N + 1))
    linarith
  exact not_summable_inv_add_64_natLog <|
    (summable_nat_add_iff 1).mp <| summable_of_sum_range_le (fun k ↦ by
      have := six_le_natLog_add_64 (k + 1); positivity) fun N ↦ by
    have heq : ∑ k ∈ Finset.range N, ((↑(k + 1) + 64 : ℝ) * (Nat.log 2 ((k + 1) + 64) : ℝ))⁻¹ =
        ∑ k ∈ Finset.Ico 1 (N + 1), ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ := by
      rw [← Finset.sum_Ico_add (fun k : ℕ ↦ ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹) 0 N 1]
      simp [Nat.add_comm]
    rw [heq]; exact htele_sum N

end BlockSequence

/-! ### 2. Diagonal counterexample operator and Theorem 3 properties -/

section CounterexampleOperator

private noncomputable def l876SV (q : ℕ) : ℝ≥0 :=
  Real.toNNReal ((blkM q) ^ (-(2 / 3 : ℝ)))

private lemma coe_l876SV (q : ℕ) : (l876SV q : ℝ) = (blkM q) ^ (-(2 / 3 : ℝ)) :=
  Real.coe_toNNReal _ (Real.rpow_nonneg (zero_lt_one.trans (one_lt_blkM q)).le _)

private lemma l876SV_pos (q : ℕ) : 0 < (l876SV q : ℝ) := by
  rw [coe_l876SV]; exact Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_blkM q)) _

private lemma l876SV_strictAnti : StrictAnti (fun q ↦ (l876SV q : ℝ)) := fun _ _ hmn ↦ by
  dsimp only
  rw [coe_l876SV, coe_l876SV]
  exact Real.rpow_lt_rpow_of_neg (zero_lt_one.trans (one_lt_blkM _))
    (blkM_strictMono hmn) (by norm_num)

private lemma l876SV_antitone : Antitone l876SV :=
  fun _ _ hmn ↦ NNReal.coe_le_coe.mp (l876SV_strictAnti.antitone hmn)

private noncomputable def l876Op :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ l876SV_antitone)

private lemma l876Op_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l876Op x n = ((l876SV n : ℝ) : ℂ) * x n :=
  (lp.diagonalCLM_apply _ x n).trans (by rw [lp.ofAntitone_apply]; rfl)

private lemma l876Op_singularValue (n : ℕ) :
    (l876Op.singularValue n : ℝ) = (l876SV n : ℝ) := by
  rw [l876Op, lp.singularValue_diagonalCLM_ofAntitone l876SV_antitone n]

private lemma l876Op_isSectorialCLM : IsSectorialCLM l876Op 0 := by
  refine isSectorialCLM_iff.mpr ⟨le_rfl, Real.pi_div_two_pos, fun z hz ↦ ?_⟩
  obtain ⟨x, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  have hsum : HasSum (fun n : ℕ ↦ ((l876SV n : ℝ) * ‖x n‖ ^ 2 : ℝ)) (⟪x, l876Op x⟫_ℂ).re := by
    have hre := Complex.reCLM.hasSum (lp.hasSum_inner x (l876Op x))
    refine hre.congr_fun fun n ↦ ?_
    rw [Complex.reCLM_apply]
    change ((l876SV n : ℝ) * ‖x n‖ ^ 2 : ℝ) = (⟪x n, l876Op x n⟫_ℂ).re
    rw [l876Op_apply, RCLike.inner_apply', mul_left_comm, Complex.conj_mul',
      show ((l876SV n : ℝ) : ℂ) * ((‖x n‖ : ℝ) : ℂ) ^ 2 =
        (((l876SV n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (⟪x, l876Op x⟫_ℂ).im := by
    have him' := Complex.imCLM.hasSum (lp.hasSum_inner x (l876Op x))
    refine him'.congr_fun fun n ↦ ?_
    rw [Complex.imCLM_apply]
    change (0 : ℝ) = (⟪x n, l876Op x n⟫_ℂ).im
    rw [l876Op_apply, RCLike.inner_apply', mul_left_comm, Complex.conj_mul',
      show ((l876SV n : ℝ) : ℂ) * ((‖x n‖ : ℝ) : ℂ) ^ 2 =
        (((l876SV n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  have him0 : (⟪x, l876Op x⟫_ℂ).im = 0 := (hasSum_zero.unique him).symm
  have hre0 : 0 ≤ (⟪x, l876Op x⟫_ℂ).re :=
    hsum.nonneg fun n ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  rw [Complex.closedSector_zero_eq]
  exact ⟨hre0, him0⟩

private lemma l876Op_memSchattenStar : MemSchattenStar (3 / 2) l876Op := by
  rw [memSchattenStar_iff]
  refine ⟨by norm_num, fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
  · rw [l876Op, lp.memSchatten_diagonalCLM_ofAntitone_iff l876SV_antitone]
    refine ⟨by positivity, (summable_nat_add_iff 1).mp ?_⟩
    have hps : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ (1 + (2 / 3 : ℝ) * ε))⁻¹) := by
      rw [summable_nat_add_iff (f := fun m : ℕ ↦ ((m : ℝ) ^ (1 + (2 / 3 : ℝ) * ε))⁻¹) 2,
        Real.summable_nat_rpow_inv]; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (fun k ↦ ?_) hps
    have hM : ((k + 2 : ℕ) : ℝ) ≤ blkM (k + 1) := by
      have h1 := blkM_ge_192_mul (q := k + 1) (by omega)
      have h2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    rw [coe_l876SV, ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM _)).le,
      show (-(2 / 3 : ℝ)) * (3 / 2 + ε) = -(1 + (2 / 3 : ℝ) * ε) by ring,
      ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hM (by linarith)
  · rw [l876Op, lp.memSchatten_diagonalCLM_ofAntitone_iff l876SV_antitone] at hmem
    have hsum : Summable (fun q : ℕ ↦ (blkM q)⁻¹) := hmem.2.congr fun q ↦ by
      rw [coe_l876SV, ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM q)).le,
        show (-(2 / 3 : ℝ)) * (3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hblk_le : ∀ k : ℕ, (2 * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ ≤
        ∑ q ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (blkM q)⁻¹ := fun k ↦ by
      have hq_ub : ∀ q ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          (2 * (blkBase k : ℝ))⁻¹ ≤ (blkM q)⁻¹ := fun q hq ↦ by
        rw [Finset.mem_Ico] at hq
        have hp1 : 1 ≤ q := (Nat.one_le_pow k 2 zero_lt_two).trans hq.1
        have hlog : Nat.log 2 q = k := natLog_eq_of_le_of_lt hq.1 hq.2
        have hub : blkM q < (5 / 4 : ℝ) * (blkBase (Nat.log 2 q) : ℝ) := (blkM_ub hp1).2
        rw [hlog] at hub
        exact inv_anti₀ (zero_lt_one.trans (one_lt_blkM q)) (by linarith)
      have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Ico, pow_succ']; omega
      have hsum_bd := (Finset.sum_const (b := (2 * (blkBase k : ℝ))⁻¹)
        (s := Finset.Ico (2 ^ k) (2 ^ (k + 1)))).symm.trans_le (Finset.sum_le_sum hq_ub)
      rw [nsmul_eq_mul, hcard] at hsum_bd
      push_cast at hsum_bd
      have heq : (2 ^ k : ℝ) * (2 * (blkBase k : ℝ))⁻¹ =
          (2 * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ := by
        have hlog64 : (0 : ℝ) < (Nat.log 2 (k + 64) : ℝ) := by
          exact_mod_cast (by have := six_le_natLog_add_64 k; omega)
        have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
        simp only [blkBase]; push_cast; field_simp [h2k]
      linarith
    have hbound : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ ≤
          2 * ∑' i : ℕ, (blkM i)⁻¹ := fun N ↦ by
      have hpair : (Finset.range N : Set ℕ).PairwiseDisjoint
          (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) := fun a _ b _ hab ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro x ha hb
        rw [Finset.mem_Ico] at ha hb
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right zero_lt_two hlt; omega
        · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right zero_lt_two hlt; omega
      have hsub : (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) ⊆
          Finset.range (2 ^ N) := by
        intro q hq; rw [Finset.mem_biUnion] at hq; obtain ⟨k, hk, hqk⟩ := hq
        rw [Finset.mem_range] at hk ⊢; rw [Finset.mem_Ico] at hqk
        exact hqk.2.trans_le (Nat.pow_le_pow_right zero_lt_two hk)
      have h1 : ∑ k ∈ Finset.range N, (2 * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ ≤
          ∑ k ∈ Finset.range N, ∑ q ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (blkM q)⁻¹ :=
        Finset.sum_le_sum fun k _ ↦ hblk_le k
      rw [← Finset.sum_biUnion hpair] at h1
      have h2 := h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
        inv_nonneg.mpr (zero_lt_one.trans (one_lt_blkM q)).le)
      have h3 := h2.trans (hsum.sum_le_tsum (Finset.range (2 ^ N)) fun q _ ↦
        inv_nonneg.mpr (zero_lt_one.trans (one_lt_blkM q)).le)
      have hfac : ∑ k ∈ Finset.range N, (2 * ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ)))⁻¹ =
          2⁻¹ * ∑ k ∈ Finset.range N, ((k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_inv]
      rw [hfac] at h3; linarith
    exact not_summable_inv_add_64_natLog <|
      summable_of_sum_range_le (fun k ↦ by have := six_le_natLog_add_64 k; positivity) hbound

private lemma l876Op_logPowDeriv_isLittleO :
    (fun m : ℕ ↦ logPowDeriv (1 / (3 / 2 : ℝ)) (l876Op.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / (3 / 2 : ℝ))) := by
  rw [show (1 / (3 / 2 : ℝ)) = (2 / 3 : ℝ) by norm_num,
    show (-1 / (3 / 2 : ℝ)) = -(2 / 3 : ℝ) by norm_num]
  have hlog2_tend : Tendsto (fun m : ℕ ↦ (Nat.log 2 (Nat.log 2 m + 64) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.mpr fun B ↦ by
      refine ⟨2 ^ (2 ^ B), fun m hm ↦ ?_⟩
      have hk1 : 2 ^ B ≤ Nat.log 2 m := by
        simpa [Nat.log_pow one_lt_two] using Nat.log_mono_right (b := 2) hm
      simpa [Nat.log_pow one_lt_two] using
        Nat.log_mono_right (b := 2) (by omega : 2 ^ B ≤ Nat.log 2 m + 64)
  have hcoeff_tend : Tendsto (fun m : ℕ ↦
      (5 / 3 : ℝ) * (4 / (Nat.log 2 (Nat.log 2 m + 64) : ℝ)) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (4 : ℝ) / (Nat.log 2 (Nat.log 2 m + 64) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog2_tend
    simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0).comp
      hdiv |>.const_mul (5 / 3 : ℝ)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ), hcoeff_tend.eventually (gt_mem_nhds hε)]
    with m hm hcm
  let k := Nat.log 2 m
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hM_gt : 1 < blkM m := one_lt_blkM m
  have hsv_inv : (l876Op.singularValue m : ℝ)⁻¹ = (blkM m) ^ (2 / 3 : ℝ) := by
    rw [l876Op_singularValue, coe_l876SV, ← Real.rpow_neg (zero_lt_one.trans hM_gt).le, neg_neg]
  have hlpd_nn : 0 ≤ logPowDeriv (2 / 3 : ℝ) (l876Op.singularValue m : ℝ)⁻¹ := by
    rw [hsv_inv, logPowDeriv_def]
    have hgt1 : 1 < (blkM m) ^ (2 / 3 : ℝ) := Real.one_lt_rpow hM_gt (by norm_num)
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.log_pos hgt1).le _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hM_gt) _).le
  rw [Real.norm_of_nonneg hlpd_nn, Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _),
    hsv_inv, logPowDeriv_def, Real.log_rpow (zero_lt_one.trans hM_gt)]
  have hm_ub : (m + 1 : ℝ) ≤ 2 * (2 ^ k : ℝ) := by
    have := Nat.lt_pow_succ_log_self one_lt_two m; rw [pow_succ'] at this
    change m < 2 * 2 ^ k at this
    exact_mod_cast (by omega : m + 1 ≤ 2 * 2 ^ k)
  have hnatlog_lt : Nat.log 2 (k + 64) < k + 64 :=
    (Nat.lt_pow_self one_lt_two).trans_le (Nat.pow_log_le_self 2 (by omega))
  have hM_ub : blkM m ≤ 2 * (2 ^ k : ℝ) * (k + 64 : ℝ) ^ 2 := by
    have h1 : blkM m < (5 / 4 : ℝ) * (blkBase k : ℝ) := (blkM_ub hm).2
    have hnl : (Nat.log 2 (k + 64) : ℝ) ≤ (k + 64 : ℝ) := by exact_mod_cast hnatlog_lt.le
    have h2 : (blkBase k : ℝ) ≤ (2 ^ k : ℝ) * (k + 64 : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (2 ^ k : ℝ) * (k + 64 : ℝ) := by positivity
      calc (blkBase k : ℝ)
          = (2 ^ k : ℝ) * (k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ) := by
            simp only [blkBase]; push_cast; ring
        _ ≤ (2 ^ k : ℝ) * (k + 64 : ℝ) * (k + 64 : ℝ) := mul_le_mul_of_nonneg_left hnl hk0
        _ = (2 ^ k : ℝ) * (k + 64 : ℝ) ^ 2 := by ring
    have hb0 : 0 ≤ (blkBase k : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog_ub : Real.log (blkM m) ≤ 3 * (k + 64 : ℝ) := by
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hk64_pos : (0 : ℝ) < (k + 64 : ℝ) := by positivity
    have h1 : Real.log (blkM m) ≤ Real.log (2 * (2 ^ k : ℝ) * (k + 64 : ℝ) ^ 2) :=
      Real.log_le_log (zero_lt_one.trans hM_gt) hM_ub
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero h2k_pos.ne',
      Real.log_pow, Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hlogk : Real.log ((k : ℝ) + 64) ≤ (k : ℝ) + 64 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hklog : (k : ℝ) * Real.log 2 ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog2 hk0).trans_eq (mul_one _)
    push_cast at h1
    linarith
  have hM_lb : (blkBase k : ℝ) ≤ blkM m := by
    rw [← blkM_two_pow k]; exact blkM_strictMono.monotone (Nat.pow_log_le_self 2 (by omega))
  have hlog64_pos : (0 : ℝ) < (Nat.log 2 (k + 64) : ℝ) := by
    exact_mod_cast (by have := six_le_natLog_add_64 k; omega)
  have hM_pos : 0 < blkM m := zero_lt_one.trans hM_gt
  have hnum_le : (m + 1 : ℝ) * ((2 / 3 : ℝ) * Real.log (blkM m)) ≤
      4 * (2 ^ k : ℝ) * (k + 64 : ℝ) := by
    have h1 := mul_le_mul hm_ub (mul_le_mul_of_nonneg_left hlog_ub (by norm_num : (0 : ℝ) ≤ 2 / 3))
      (mul_nonneg (by norm_num) (Real.log_pos hM_gt).le) (by positivity)
    linarith
  have hden_eq : (blkBase k : ℝ) = (2 ^ k : ℝ) * (k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ) := by
    dsimp only [blkBase]; push_cast; ring
  have hcross : (m + 1 : ℝ) * ((2 / 3 : ℝ) * Real.log (blkM m)) * (Nat.log 2 (k + 64) : ℝ) ≤
      4 * blkM m := by
    calc (m + 1 : ℝ) * ((2 / 3 : ℝ) * Real.log (blkM m)) * (Nat.log 2 (k + 64) : ℝ)
        ≤ 4 * (2 ^ k : ℝ) * (k + 64 : ℝ) * (Nat.log 2 (k + 64) : ℝ) :=
          mul_le_mul_of_nonneg_right hnum_le hlog64_pos.le
      _ = 4 * (blkBase k : ℝ) := by rw [hden_eq]; ring
      _ ≤ 4 * blkM m := by linarith
  have hrpow_le : ((2 / 3 : ℝ) * Real.log (blkM m)) ^ (2 / 3 : ℝ) / (blkM m) ^ (2 / 3 : ℝ) ≤
      (4 / (Nat.log 2 (k + 64) : ℝ)) ^ (2 / 3 : ℝ) * (m + 1 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have hlogM_nn : 0 ≤ (2 / 3 : ℝ) * Real.log (blkM m) :=
      mul_nonneg (by norm_num) (Real.log_pos hM_gt).le
    rw [← Real.div_rpow hlogM_nn hM_pos.le, Real.rpow_neg hm_pos.le,
      ← Real.inv_rpow hm_pos.le, ← Real.mul_rpow (by positivity) (inv_nonneg.mpr hm_pos.le)]
    refine Real.rpow_le_rpow (div_nonneg hlogM_nn hM_pos.le) ?_ (by norm_num)
    rw [← div_eq_mul_inv (4 / (Nat.log 2 (k + 64) : ℝ)) (m + 1 : ℝ),
      div_le_div_iff₀ hM_pos hm_pos, div_mul_eq_mul_div 4 (Nat.log 2 (k + 64) : ℝ) (blkM m),
      le_div_iff₀ hlog64_pos, mul_comm ((2 / 3 : ℝ) * Real.log (blkM m)) (m + 1 : ℝ)]
    exact hcross
  have h1add : (1 + (2 / 3 : ℝ)) = 5 / 3 := by norm_num
  rw [h1add, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcm.le (Real.rpow_nonneg hm_pos.le _))

private lemma l876Op_spectrum_sdiff_zero :
    spectrum ℂ l876Op \ {0} = Set.range (fun q ↦ ((l876SV q : ℝ) : ℂ)) := by
  ext μ; constructor
  · rintro ⟨hspec, hne0⟩
    by_contra hnot
    rw [Set.mem_range, not_exists] at hnot
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hne0
    have hsv_tend : Tendsto (fun q : ℕ ↦ (l876SV q : ℝ)) atTop (𝓝 0) :=
      (NNReal.continuous_coe.tendsto 0).comp
        (l876Op_memSchattenStar.isCompactOperator.tendsto_singularValue.congr fun n ↦
          l876Op_singularValue n |> NNReal.coe_inj.mp)
    obtain ⟨Q, hQ⟩ := (hsv_tend.eventually (gt_mem_nhds (half_pos hμ_pos))).exists_forall_of_atTop
    obtain ⟨q₀, _, hmin⟩ :=
      Finset.exists_min_image (Finset.range (Q + 1)) (fun q ↦ ‖μ - ((l876SV q : ℝ) : ℂ)‖)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos Q)⟩
    let δ : ℝ := min (‖μ‖ / 2) ‖μ - ((l876SV q₀ : ℝ) : ℂ)‖
    have hδ_pos : 0 < δ := lt_min (half_pos hμ_pos)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hnot q₀))))
    have hδ_le : ∀ q : ℕ, δ ≤ ‖μ - ((l876SV q : ℝ) : ℂ)‖ := fun q ↦ by
      by_cases hq : q < Q + 1
      · exact (min_le_right _ _).trans (hmin q (Finset.mem_range.mpr hq))
      · refine (min_le_left _ _).trans ?_
        have hlt := hQ q (by omega)
        have h1 : ‖μ‖ - ‖((l876SV q : ℝ) : ℂ)‖ ≤ ‖μ - ((l876SV q : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
        rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)] at h1
        linarith
    let w : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨fun q ↦ (μ - ((l876SV q : ℝ) : ℂ))⁻¹,
      memℓp_infty ⟨δ⁻¹, by
        rintro _ ⟨q, rfl⟩
        dsimp only
        rw [norm_inv]
        exact inv_anti₀ hδ_pos (hδ_le q)⟩⟩
    let T := lp.diagonalCLM (p := 2) w
    let I2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1
    have hunit : IsUnit (μ • I2 - l876Op) :=
      ⟨⟨μ • I2 - l876Op, T, by
          ext x n
          change ((μ • I2 - l876Op) (T x)) n = x n
          rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l876Op_apply]
          have hT : T x n = (μ - ((l876SV n : ℝ) : ℂ))⁻¹ * x n :=
            (lp.diagonalCLM_apply w x n).trans rfl
          rw [hT, ← sub_mul, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm (hnot n))),
            one_mul],
        by
          ext x n
          change (T ((μ • I2 - l876Op) x)) n = x n
          have hT : T ((μ • I2 - l876Op) x) n =
              (μ - ((l876SV n : ℝ) : ℂ))⁻¹ * ((μ • I2 - l876Op) x) n :=
            (lp.diagonalCLM_apply w _ n).trans rfl
          rw [hT, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l876Op_apply, ← sub_mul, ← mul_assoc,
            inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (hnot n))), one_mul]⟩, rfl⟩
    exact (spectrum.mem_iff.mp hspec) (by rwa [Algebra.algebraMap_eq_smul_one])
  · rintro ⟨q, rfl⟩
    refine ⟨spectrum.mem_iff.mpr fun hunit ↦ ?_, Complex.ofReal_ne_zero.mpr (l876SV_pos q).ne'⟩
    rw [Algebra.algebraMap_eq_smul_one] at hunit
    obtain ⟨u, hu⟩ := hunit
    let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) q (1 : ℂ)
    have hzero :
        (((l876SV q : ℝ) : ℂ) •
          (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - l876Op) e = 0 := by
      ext n
      rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, l876Op_apply, lp.coeFn_zero, Pi.zero_apply]
      by_cases hqn : n = q
      · subst hqn; simp [e, lp.single_apply]
      · simp [e, lp.single_apply, Pi.single_eq_of_ne hqn]
    have h1 : e = ((↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * ↑u) e := by
      rw [Units.inv_mul]; rfl
    rw [hu] at h1
    have he0 : e = 0 := by
      rw [h1, mul_apply_eq_comp, hzero, map_zero]
    have hc := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x q) he0
    simp [e, lp.single_apply] at hc

private lemma l876Op_ev_eq {ev : ℕ → ℂ} (hEv : IsEigenvalueEnum l876Op ev) (q : ℕ) :
    ev q = ((l876SV q : ℝ) : ℂ) := by
  obtain ⟨hEv_inj, hEv_range, hEv_anti⟩ := isEigenvalueEnum_iff.mp hEv
  have hmem : ∀ n : ℕ, ∃ m : ℕ, ev n = ((l876SV m : ℝ) : ℂ) := fun n ↦ by
    have h : ev n ∈ spectrum ℂ l876Op \ {0} := hEv_range ▸ Set.mem_range_self n
    rw [l876Op_spectrum_sdiff_zero] at h; exact h.imp fun _ hm ↦ hm.symm
  classical
  let f : ℕ → ℕ := fun n ↦ (hmem n).choose
  have hf_eq (n : ℕ) : ev n = ((l876SV (f n) : ℝ) : ℂ) := (hmem n).choose_spec
  have hf_inj : Function.Injective f := fun i j hij ↦ hEv_inj (by rw [hf_eq, hf_eq, hij])
  have hf_surj : Function.Surjective f := fun m ↦ by
    have hm : ((l876SV m : ℝ) : ℂ) ∈ Set.range ev := by
      rw [hEv_range, l876Op_spectrum_sdiff_zero]; exact Set.mem_range_self m
    obtain ⟨n, hn⟩ := hm
    refine ⟨n, ?_⟩
    have hcast : ((l876SV (f n) : ℝ) : ℂ) = ((l876SV m : ℝ) : ℂ) := by rw [← hf_eq, hn]
    have hreal : (l876SV (f n) : ℝ) = (l876SV m : ℝ) := Complex.ofReal_injective hcast
    exact l876SV_strictAnti.injective hreal
  have hf_mono : StrictMono f := by
    have hm : Monotone f := fun i j hij ↦ by
      have h1 := hEv_anti hij
      dsimp only at h1
      rw [hf_eq, hf_eq, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg _),
        Real.norm_of_nonneg (NNReal.coe_nonneg _)] at h1
      by_contra hlt; push Not at hlt
      exact absurd (l876SV_strictAnti hlt) (not_lt_of_ge h1)
    exact hm.strictMono_of_injective hf_inj
  have hf_le : ∀ n : ℕ, n ≤ f n := fun n ↦ Nat.rec (Nat.zero_le _)
    (fun k ih ↦ Nat.succ_le_of_lt (ih.trans_lt (hf_mono (Nat.lt_succ_self k)))) n
  have hf_id : ∀ n : ℕ, f n = n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨m, hm⟩ := hf_surj n
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · have := ih m hmn; omega
      · exact hm
      · have := hf_le n; have := hf_mono hmn; omega
  rw [hf_eq, hf_id]

end CounterexampleOperator

/-! ### 3. Trap extraction and refutation of joint lines 872 and 876 -/

section Refutation

private lemma exists_l876_trap {K : ℝ} (hK : 0 < K) :
    ∃ q : ℕ, 1 ≤ q ∧
      blkM (q + 1) = blkM q + (3 / 2 : ℝ) / blkZ q ∧
      blkM (q + 1) < 2 * (blkBase (Nat.log 2 q) : ℝ) ∧
      ((256 * blkBase (Nat.log 2 q) : ℕ) : ℝ)⁻¹ < blkZ q ∧
      (blkZ q)⁻¹ ≤ K ∧
      K < (blkZ q - ((256 * blkBase (Nat.log 2 q) : ℕ) : ℝ)⁻¹)⁻¹ ∧
      (blkZ q)⁻¹ < (Nat.log 2 q + 2 : ℝ) := by
  classical
  let J : ℕ := Nat.ceil K + Nat.ceil K⁻¹ + 3
  have hJ3 : 3 ≤ J := by omega
  have hK_lt_J2 : K < (J + 2 : ℝ) := by
    have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    have h2 : (Nat.ceil K : ℝ) < (J + 2 : ℝ) := by exact_mod_cast (by omega : Nat.ceil K < J + 2)
    exact h1.trans_lt h2
  have hinv_lt_K : (J + 3 : ℝ)⁻¹ < K := by
    have h1 : K⁻¹ ≤ (Nat.ceil K⁻¹ : ℝ) := Nat.le_ceil K⁻¹
    have h2 : (Nat.ceil K⁻¹ : ℝ) < (J + 3 : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil K⁻¹ < J + 3)
    exact (inv_lt_comm₀ (by positivity) hK).mpr (h1.trans_lt h2)
  have hP1 : ∃ r : ℕ, 1 ≤ r ∧ J + 1 ≤ blkJ r := blkJ_unbounded J
  let r₁ := Nat.find hP1
  have hr1_spec : 1 ≤ r₁ ∧ J + 1 ≤ blkJ r₁ := Nat.find_spec hP1
  have hr1_gt1 : 1 < r₁ := by
    by_contra hle; push Not at hle
    have : r₁ = 1 := by omega
    rw [this, blkJ, blkState] at hr1_spec
    simp only at hr1_spec; omega
  let q_reset := r₁ - 1
  have hq_reset_pos : 1 ≤ q_reset := by omega
  have hr1_eq : q_reset + 1 = r₁ := by omega
  have hq_reset_lt : blkJ q_reset < J + 1 := by
    by_contra hge; push Not at hge
    exact Nat.find_min hP1 (by omega : q_reset < r₁) ⟨hq_reset_pos, hge⟩
  have hr_branch2 :
      q_reset + 1 ≠ 2 ^ (Nat.log 2 q_reset + 1) ∧
      blkZ q_reset - ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ)⁻¹ ≤
        ((blkJ q_reset + 2 : ℕ) : ℝ)⁻¹ ∧
      blkJ q_reset = J := by
    have hJ1 : J + 1 ≤ blkJ r₁ := hr1_spec.2
    rw [blkJ, ← hr1_eq] at hJ1
    by_cases h1 : q_reset + 1 = 2 ^ (Nat.log 2 q_reset + 1)
    · rw [blkState_succ_branch1 hq_reset_pos h1] at hJ1
      change J + 1 ≤ blkJ q_reset at hJ1; omega
    · by_cases h2 : blkZ q_reset - ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ)⁻¹ ≤
          ((blkJ q_reset + 2 : ℕ) : ℝ)⁻¹
      · rw [blkState_succ_branch2 hq_reset_pos h1 h2] at hJ1
        change J + 1 ≤ blkJ q_reset + 1 at hJ1
        exact ⟨h1, h2, by omega⟩
      · rw [blkState_succ_branch3 hq_reset_pos h1 h2] at hJ1
        change J + 1 ≤ blkJ q_reset at hJ1; omega
  have hP0 : ∃ r : ℕ, 1 ≤ r ∧ J ≤ blkJ r := ⟨q_reset, hq_reset_pos, hr_branch2.2.2.ge⟩
  let q_start := Nat.find hP0
  have hq_start_spec : 1 ≤ q_start ∧ J ≤ blkJ q_start := Nat.find_spec hP0
  have hq_start_gt1 : 1 < q_start := by
    by_contra hle; push Not at hle
    have : q_start = 1 := by omega
    rw [this, blkJ, blkState] at hq_start_spec
    simp only at hq_start_spec; omega
  have hq_start_le : q_start ≤ q_reset := Nat.find_min' hP0 ⟨hq_reset_pos, hr_branch2.2.2.ge⟩
  have hq_start_Z : blkZ q_start = (J + 3 : ℝ) := by
    have hp : 1 ≤ q_start - 1 := by omega
    have hlt : blkJ (q_start - 1) < J := by
      by_contra hge; push Not at hge
      exact Nat.find_min hP0 (by omega : q_start - 1 < q_start) ⟨hp, hge⟩
    have hJ0 : J ≤ blkJ q_start := hq_start_spec.2
    have hq_eq : (q_start - 1) + 1 = q_start := by omega
    rw [blkJ, ← hq_eq] at hJ0
    by_cases h1 : (q_start - 1) + 1 = 2 ^ (Nat.log 2 (q_start - 1) + 1)
    · rw [blkState_succ_branch1 hp h1] at hJ0
      change J ≤ blkJ (q_start - 1) at hJ0; omega
    · by_cases h2 : blkZ (q_start - 1) -
          ((256 * blkBase (Nat.log 2 (q_start - 1)) : ℕ) : ℝ)⁻¹ ≤
          ((blkJ (q_start - 1) + 2 : ℕ) : ℝ)⁻¹
      · rw [blkState_succ_branch2 hp h1 h2] at hJ0
        change J ≤ blkJ (q_start - 1) + 1 at hJ0
        have hj_eq : blkJ (q_start - 1) + 1 = J := by omega
        rw [blkZ, ← hq_eq, blkState_succ_branch2 hp h1 h2]
        dsimp only
        exact_mod_cast (by omega : blkJ (q_start - 1) + 4 = J + 3)
      · rw [blkState_succ_branch3 hp h1 h2] at hJ0
        change J ≤ blkJ (q_start - 1) at hJ0; omega
  have hblkJ_eq : ∀ r : ℕ, q_start ≤ r → r ≤ q_reset → blkJ r = J := fun r hr1 hr2 ↦
    le_antisymm ((blkJ_monotone hr2).trans hr_branch2.2.2.le)
      (hq_start_spec.2.trans (blkJ_monotone hr1))
  have hk_add_two_lt : ∀ k : ℕ, (k + 2 : ℝ) < (256 * blkBase k : ℝ) := fun k ↦ by
    have hk_lt : k < 2 ^ k := Nat.lt_pow_self one_lt_two
    have h1 : 384 * 2 ^ k ≤ blkBase k := blkBase_ge_384_mul k
    exact_mod_cast (by omega : k + 2 < 256 * blkBase k)
  by_cases hcase : (blkZ q_reset)⁻¹ ≤ K
  · refine ⟨q_reset, hq_reset_pos, ?_, ?_, ?_, hcase, ?_, ?_⟩
    · rw [blkM, blkState_succ_branch2 hq_reset_pos hr_branch2.1 hr_branch2.2.1]
    · have hq_lt : q_reset < 2 ^ (Nat.log 2 q_reset + 1) :=
        Nat.lt_pow_succ_log_self one_lt_two q_reset
      have hlog : Nat.log 2 (q_reset + 1) = Nat.log 2 q_reset :=
        natLog_eq_of_le_of_lt ((Nat.pow_log_le_self 2 (by omega)).trans (Nat.le_succ _))
          (by have := hr_branch2.1; omega)
      have hub : blkM (q_reset + 1) < (5 / 4 : ℝ) * (blkBase (Nat.log 2 (q_reset + 1)) : ℝ) :=
        (blkM_ub (by omega : 1 ≤ q_reset + 1)).2
      rw [hlog] at hub
      have hpos : (0 : ℝ) < (blkBase (Nat.log 2 q_reset) : ℝ) := by
        exact_mod_cast blkBase_pos (Nat.log 2 q_reset)
      linarith
    · have hz := (blkZ_inv q_reset).1
      have hj : ((blkJ q_reset + 2 : ℕ) : ℝ) ≤ (Nat.log 2 q_reset + 2 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (blkJ_le_natLog q_reset) 2
      have hlt : ((blkJ q_reset + 2 : ℕ) : ℝ) < ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ) := by
        push_cast at hj ⊢; linarith [hk_add_two_lt (Nat.log 2 q_reset)]
      exact (inv_strictAnti₀ (by positivity) hlt).trans hz
    · have hh_lt : ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ)⁻¹ < blkZ q_reset := by
        have hz := (blkZ_inv q_reset).1
        have hj : ((blkJ q_reset + 2 : ℕ) : ℝ) ≤ (Nat.log 2 q_reset + 2 : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (blkJ_le_natLog q_reset) 2
        have hlt : ((blkJ q_reset + 2 : ℕ) : ℝ) <
            ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ) := by
          push_cast at hj ⊢; linarith [hk_add_two_lt (Nat.log 2 q_reset)]
        exact (inv_strictAnti₀ (by positivity) hlt).trans hz
      have hdiff_pos : 0 < blkZ q_reset - ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ)⁻¹ :=
        sub_pos.mpr hh_lt
      have hle_J2 : (J + 2 : ℝ) ≤
          (blkZ q_reset - ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ)⁻¹)⁻¹ := by
        have hb2 : blkZ q_reset - ((256 * blkBase (Nat.log 2 q_reset) : ℕ) : ℝ)⁻¹ ≤
            (J + 2 : ℝ)⁻¹ := by
          have hb1 := hr_branch2.2.1
          rw [hr_branch2.2.2] at hb1
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hb1
        exact (le_inv_comm₀ hdiff_pos (by positivity : (0 : ℝ) < (J + 2 : ℝ))).mp hb2
      linarith
    · have hz := (blkZ_inv q_reset).1
      have hj : ((blkJ q_reset + 2 : ℕ) : ℝ) ≤ (Nat.log 2 q_reset + 2 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (blkJ_le_natLog q_reset) 2
      have hpos : 0 < blkZ q_reset := lt_trans (by positivity) hz
      exact ((inv_lt_comm₀ (by positivity) hpos).mp hz).trans_le hj
  · push Not at hcase
    have hP2 : ∃ r : ℕ, q_start ≤ r ∧ K < (blkZ r)⁻¹ := ⟨q_reset, hq_start_le, hcase⟩
    let r₂ := Nat.find hP2
    have hr2_spec : q_start ≤ r₂ ∧ K < (blkZ r₂)⁻¹ := Nat.find_spec hP2
    have hr2_gt : q_start < r₂ := by
      by_contra hle; push Not at hle
      have : r₂ = q_start := by omega
      rw [this, hq_start_Z] at hr2_spec
      linarith [hinv_lt_K]
    let q := r₂ - 1
    have hq_ge : q_start ≤ q := by omega
    have hq_pos : 1 ≤ q := hq_start_spec.1.trans hq_ge
    have hr2_le : r₂ ≤ q_reset := Nat.find_min' hP2 ⟨hq_start_le, hcase⟩
    have hq_lt_reset : q < q_reset := by omega
    have hq_inv : (blkZ q)⁻¹ ≤ K := by
      by_contra hgt; push Not at hgt
      exact Nat.find_min hP2 (by omega : q < r₂) ⟨hq_ge, hgt⟩
    have hq1_eq : q + 1 = r₂ := by omega
    have hj_q : blkJ q = J := hblkJ_eq q hq_ge hq_lt_reset.le
    have hj_q1 : blkJ (q + 1) = J := hblkJ_eq (q + 1) (by omega) (by omega)
    have hbranch3 :
        q + 1 ≠ 2 ^ (Nat.log 2 q + 1) ∧
        ¬ (blkZ q - ((256 * blkBase (Nat.log 2 q) : ℕ) : ℝ)⁻¹ ≤
            ((blkJ q + 2 : ℕ) : ℝ)⁻¹) := by
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have hZ : blkZ (q + 1) = blkZ q := by
          rw [blkZ, blkState_succ_branch1 hq_pos h1]
        rw [hq1_eq] at hZ
        have hlt : K < (blkZ q)⁻¹ := by rw [← hZ]; exact hr2_spec.2
        linarith [hq_inv]
      · by_cases h1 : q + 1 = 2 ^ (Nat.log 2 q + 1)
        · have hZ : blkZ (q + 1) = blkZ q := by
            rw [blkZ, blkState_succ_branch1 hq_pos h1]
          rw [hq1_eq] at hZ
          have hlt : K < (blkZ q)⁻¹ := by rw [← hZ]; exact hr2_spec.2
          linarith [hq_inv]
        · have hJ1 : blkJ (q + 1) = blkJ q + 1 := by
            rw [blkJ, blkState_succ_branch2 hq_pos h1 h2]
          omega
    have hZ_q1 : blkZ (q + 1) = blkZ q - ((256 * blkBase (Nat.log 2 q) : ℕ) : ℝ)⁻¹ := by
      rw [blkZ, blkState_succ_branch3 hq_pos hbranch3.1 hbranch3.2]
    have hh_lt : ((256 * blkBase (Nat.log 2 q) : ℕ) : ℝ)⁻¹ < blkZ q := by
      have hz := (blkZ_inv q).1
      have hj : ((blkJ q + 2 : ℕ) : ℝ) ≤ (Nat.log 2 q + 2 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (blkJ_le_natLog q) 2
      have hlt : ((blkJ q + 2 : ℕ) : ℝ) < ((256 * blkBase (Nat.log 2 q) : ℕ) : ℝ) := by
        push_cast at hj ⊢; linarith [hk_add_two_lt (Nat.log 2 q)]
      exact (inv_strictAnti₀ (by positivity) hlt).trans hz
    refine ⟨q, hq_pos, ?_, ?_, hh_lt, hq_inv, ?_, ?_⟩
    · rw [blkM, blkState_succ_branch3 hq_pos hbranch3.1 hbranch3.2]
    · have hq_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self one_lt_two q
      have hlog : Nat.log 2 (q + 1) = Nat.log 2 q :=
        natLog_eq_of_le_of_lt ((Nat.pow_log_le_self 2 (by omega)).trans (Nat.le_succ _))
          (by have := hbranch3.1; omega)
      have hub : blkM (q + 1) < (5 / 4 : ℝ) * (blkBase (Nat.log 2 (q + 1)) : ℝ) :=
        (blkM_ub (by omega : 1 ≤ q + 1)).2
      rw [hlog] at hub
      have hpos : (0 : ℝ) < (blkBase (Nat.log 2 q) : ℝ) := by
        exact_mod_cast blkBase_pos (Nat.log 2 q)
      linarith
    · rw [← hZ_q1, hq1_eq]; exact hr2_spec.2
    · have hz := (blkZ_inv q).1
      have hj : ((blkJ q + 2 : ℕ) : ℝ) ≤ (Nat.log 2 q + 2 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (blkJ_le_natLog q) 2
      have hpos : 0 < blkZ q := lt_trans (by positivity) hz
      exact ((inv_lt_comm₀ (by positivity) hpos).mp hz).trans_le hj

/-- Counterexample to the literal upper-index intra-block inequality at `main.tex` line 876
for $\alpha = 3/2 > 1$: there exists a compact sectorial operator $B$ on
$\ell^2(\mathbb{N}, \mathbb{C})$ ($\theta = 0$) satisfying all hypotheses of Theorem 3
(`MemSchattenStar (3 / 2) B` and `logPowDeriv (2 / 3) (s_m(B)⁻¹) = o((m + 1)^{-2/3})`), for
which no eigenvalue enumeration `ev`, bracket sequence `N`, and constant $K > 0$ can satisfy both
the inter-block gap (line 872) and the literal line-876 intra-block inequality simultaneously. -/
theorem erratum_L876_alpha_gt_one :
    ∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator B ∧ IsSectorialCLM B 0 ∧ MemSchattenStar (3 / 2) B ∧
      ((fun m : ℕ ↦ logPowDeriv (1 / (3 / 2 : ℝ)) (B.singularValue m : ℝ)⁻¹) =o[atTop]
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / (3 / 2 : ℝ)))) ∧
      ¬ ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
        IsEigenvalueEnum B ev ∧ SatisfiesS1 B 0 (3 / 2) ev N ∧
        (∀ ν : ℕ, K * ‖ev (N (ν + 1) - 1)‖ ^ ((3 / 2 : ℝ) - 1) ≤
          ‖ev (N (ν + 1))‖⁻¹ - ‖ev (N (ν + 1) - 1)‖⁻¹) ∧
        (∀ ν q : ℕ, N ν < q → q < N (ν + 1) →
          ‖ev q‖⁻¹ - ‖ev (q - 1)‖⁻¹ ≤ K * ‖ev q‖ ^ ((3 / 2 : ℝ) - 1)) := by
  refine ⟨l876Op, l876Op_memSchattenStar.isCompactOperator, l876Op_isSectorialCLM,
    l876Op_memSchattenStar, l876Op_logPowDeriv_isLittleO, ?_⟩
  rintro ⟨ev, N, K, hK, hEv, hS1, hgap, hintra⟩
  obtain ⟨hN0, hN_mono, -⟩ := satisfiesS1_iff.mp hS1
  obtain ⟨q, -, hM_step, hM_ub, hh_lt, hy_le_K, hK_lt, hy_lt_k⟩ := exists_l876_trap hK
  let k := Nat.log 2 q
  let R : ℝ := (blkBase k : ℝ)
  let h : ℝ := ((256 * blkBase k : ℕ) : ℝ)⁻¹
  let z := blkZ q
  let y := z⁻¹
  have hR_ge : (6 : ℝ) * (k + 64 : ℝ) ≤ R := by
    have hlog := six_le_natLog_add_64 k
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
    have hnat : 6 * (k + 64) ≤ blkBase k := by
      dsimp only [blkBase]
      calc 6 * (k + 64) = 1 * (k + 64) * 6 := by ring
        _ ≤ 2 ^ k * (k + 64) * Nat.log 2 (k + 64) := by gcongr
    have hreal : ((6 * (k + 64) : ℕ) : ℝ) ≤ (blkBase k : ℝ) := by exact_mod_cast hnat
    push_cast at hreal; exact hreal
  have hR_pos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh_pos : 0 < h := by
    change 0 < ((256 * blkBase k : ℕ) : ℝ)⁻¹
    have : 0 < blkBase k := blkBase_pos k
    positivity
  have hz_pos : 0 < z := hh_pos.trans hh_lt
  have hy_pos : 0 < y := inv_pos.mpr hz_pos
  have hzh_pos : 0 < z - h := sub_pos.mpr hh_lt
  have hhy_lt : h * y < 1 / 2 := by
    have hh_eq : h = (256 * R)⁻¹ := by dsimp only [h, R]; push_cast; rfl
    have hden : 2 * (k + 2 : ℝ) < 256 * R := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul : h * y < (256 * R)⁻¹ * (k + 2 : ℝ) := by
      rw [hh_eq]; exact mul_lt_mul_of_pos_left hy_lt_k (by positivity)
    have h1 : (256 * R)⁻¹ * (k + 2 : ℝ) < 1 / 2 := by
      rw [← div_eq_inv_mul, div_lt_div_iff₀ (by positivity) two_pos]; linarith
    exact hmul.trans h1
  let u : ℝ := (blkM q) ^ (1 / 3 : ℝ)
  let v : ℝ := (blkM (q + 1)) ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_blkM q)) _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_blkM (q + 1))) _
  have hu_lt_v : u < v := Real.rpow_lt_rpow (zero_lt_one.trans (one_lt_blkM q)).le
    (blkM_strictMono (Nat.lt_succ_self q)) (by norm_num)
  have hu3 : u ^ 3 = blkM q := by
    dsimp only [u]
    rw [← Real.rpow_natCast ((blkM q) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM q)).le]
    norm_num
  have hv3 : v ^ 3 = blkM (q + 1) := by
    dsimp only [v]
    rw [← Real.rpow_natCast ((blkM (q + 1)) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM (q + 1))).le]
    norm_num
  have hnorm_ev (r : ℕ) : ‖ev r‖ = (l876SV r : ℝ) := by
    rw [l876Op_ev_eq hEv r, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have hev_inv_q : ‖ev q‖⁻¹ = u ^ 2 := by
    rw [hnorm_ev q, coe_l876SV, ← Real.rpow_neg (zero_lt_one.trans (one_lt_blkM q)).le, neg_neg]
    dsimp only [u]
    rw [← Real.rpow_natCast ((blkM q) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM q)).le]
    norm_num
  have hev_inv_q1 : ‖ev (q + 1)‖⁻¹ = v ^ 2 := by
    rw [hnorm_ev (q + 1), coe_l876SV,
      ← Real.rpow_neg (zero_lt_one.trans (one_lt_blkM (q + 1))).le, neg_neg]
    dsimp only [v]
    rw [← Real.rpow_natCast ((blkM (q + 1)) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM (q + 1))).le]
    norm_num
  have hev_half_q : ‖ev q‖ ^ ((3 / 2 : ℝ) - 1) = u⁻¹ := by
    rw [hnorm_ev q, coe_l876SV, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM q)).le,
      show (-(2 / 3 : ℝ)) * (1 / 2 : ℝ) = -(1 / 3 : ℝ) by norm_num,
      Real.rpow_neg (zero_lt_one.trans (one_lt_blkM q)).le]
  have hev_half_q1 : ‖ev (q + 1)‖ ^ ((3 / 2 : ℝ) - 1) = v⁻¹ := by
    rw [hnorm_ev (q + 1), coe_l876SV, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      ← Real.rpow_mul (zero_lt_one.trans (one_lt_blkM (q + 1))).le,
      show (-(2 / 3 : ℝ)) * (1 / 2 : ℝ) = -(1 / 3 : ℝ) by norm_num,
      Real.rpow_neg (zero_lt_one.trans (one_lt_blkM (q + 1))).le]
  have hy_eq : y = (2 / 3 : ℝ) * (v ^ 3 - u ^ 3) := by
    rw [hv3, hu3, hM_step]; dsimp only [y, z]; field_simp [hz_pos.ne']; ring
  let aq : ℝ := (v ^ 2 - u ^ 2) * u
  let bq : ℝ := (v ^ 2 - u ^ 2) * v
  have haq_lt_y : aq < y := by
    have hdiff : y - aq = (1 / 3 : ℝ) * (v - u) ^ 2 * (2 * v + u) := by
      dsimp only [aq]; rw [hy_eq]; ring
    have hpos : 0 < (1 / 3 : ℝ) * (v - u) ^ 2 * (2 * v + u) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hu_lt_v))) (by linarith)
    linarith
  have hbq_sub_y : bq - y = (1 / 3 : ℝ) * (v - u) ^ 2 * (v + 2 * u) := by
    dsimp only [bq]; rw [hy_eq]; ring
  have hv_sub_u : y / (2 * v ^ 2) < v - u := by
    have hfac : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
    have hbd : v ^ 2 + u * v + u ^ 2 < 3 * v ^ 2 := by nlinarith
    have hy3 : (3 / 2 : ℝ) * y = (v - u) * (v ^ 2 + u * v + u ^ 2) := by
      rw [hy_eq, ← hfac]; ring
    have hmul : (3 / 2 : ℝ) * y < (v - u) * (3 * v ^ 2) := by
      rw [hy3]; exact mul_lt_mul_of_pos_left hbd (sub_pos.mpr hu_lt_v)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hbq_gt : y ^ 2 / (24 * R) < bq - y := by
    have hv3_lt : v ^ 3 < 2 * R := by rw [hv3]; exact hM_ub
    have hsq : (y / (2 * v ^ 2)) ^ 2 < (v - u) ^ 2 :=
      pow_lt_pow_left₀ hv_sub_u (by positivity) two_ne_zero
    have h1 : (1 / 3 : ℝ) * (y / (2 * v ^ 2)) ^ 2 * v <
        (1 / 3 : ℝ) * (v - u) ^ 2 * (v + 2 * u) := by
      have hpos1 : 0 < (1 / 3 : ℝ) * (y / (2 * v ^ 2)) ^ 2 := by positivity
      have h2 : (1 / 3 : ℝ) * (y / (2 * v ^ 2)) ^ 2 * v <
          (1 / 3 : ℝ) * (v - u) ^ 2 * v :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq (by norm_num)) hv_pos
      have h3 : (1 / 3 : ℝ) * (v - u) ^ 2 * v < (1 / 3 : ℝ) * (v - u) ^ 2 * (v + 2 * u) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      exact h2.trans h3
    have heq1 : (1 / 3 : ℝ) * (y / (2 * v ^ 2)) ^ 2 * v = y ^ 2 / (12 * v ^ 3) := by
      field_simp [hv_pos.ne']; ring
    have h2 : y ^ 2 / (24 * R) < y ^ 2 / (12 * v ^ 3) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hy_pos) (by positivity) (by linarith)
    linarith [hbq_sub_y]
  have hgap_ub : (z - h)⁻¹ - y ≤ y ^ 2 / (128 * R) := by
    have hh_eq : h = (256 * R)⁻¹ := by dsimp only [h, R]; push_cast; rfl
    have heq : (z - h)⁻¹ - y = y ^ 2 * h / (1 - h * y) := by
      dsimp only [y]; field_simp [hz_pos.ne', hzh_pos.ne']; ring
    rw [heq, hh_eq]
    have h1mh : (1 / 2 : ℝ) < 1 - (256 * R)⁻¹ * y := by rw [← hh_eq]; linarith
    have hle : y ^ 2 * (256 * R)⁻¹ / (1 - (256 * R)⁻¹ * y) ≤ y ^ 2 * (256 * R)⁻¹ / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mh.le
    refine hle.trans_eq ?_; field_simp [hR_pos.ne']; ring
  have hK_lt_bq : K < bq := by
    have h2 : y ^ 2 / (128 * R) < y ^ 2 / (24 * R) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hy_pos) (by positivity) (by linarith)
    linarith
  have haq_lt_K : aq < K := haq_lt_y.trans_le hy_le_K
  have hN_exists : ∃ ν : ℕ, q < N (ν + 1) :=
    ⟨q, (Nat.lt_succ_self q).trans_le (hN_mono.id_le (q + 1))⟩
  let ν := Nat.find hN_exists
  have hq_lt_N : q < N (ν + 1) := Nat.find_spec hN_exists
  have hN_le_q : N ν ≤ q := by
    rcases Nat.eq_zero_or_pos ν with h0 | hpos
    · rw [h0, hN0]; exact Nat.zero_le q
    · have hlt := not_lt.mp (Nat.find_min hN_exists (Nat.sub_lt hpos zero_lt_one))
      change N ν ≤ q
      rwa [← Nat.sub_add_cancel (show 1 ≤ ν from hpos)]
  by_cases htop : q + 1 = N (ν + 1)
  · have hν := hgap ν
    rw [← htop, Nat.add_sub_cancel, hev_inv_q1, hev_inv_q, hev_half_q] at hν
    have hmul := mul_le_mul_of_nonneg_right hν hu_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one] at hmul
    change K ≤ aq at hmul
    linarith
  · have hq1_lt : q + 1 < N (ν + 1) := by omega
    have hν := hintra ν (q + 1) (by omega) hq1_lt
    rw [Nat.add_sub_cancel, hev_inv_q1, hev_inv_q, hev_half_q1] at hν
    have hmul := mul_le_mul_of_nonneg_right hν hv_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one] at hmul
    change bq ≤ K at hmul
    linarith

end Refutation

end

end Papers.arxiv_2303_11627
