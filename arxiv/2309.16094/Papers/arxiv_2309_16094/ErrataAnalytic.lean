module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.ConeVPV
public import Papers.arxiv_2309_16094.AnalyticProductsPos
public import Papers.arxiv_2309_16094.AnalyticProductsRight

import PaperLib.Analysis.SpecialFunctions.MachinFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Analytic Convergence-Domain and Principal-Branch `Complex.cpow` Counterexamples

This module supplements `Errata.lean` with compiling counterexamples on genuine mathematical
carriers (proved in Lean with standard Lean axioms) for:

1. **Section 5 Corollaries `\ref{9.4a}` & `\ref{9.5a}` (`\eqref{21.16}`–`\eqref{21.16a}`)**:
   divergence (`¬ Filter.Tendsto ... Filter.cofinite (𝓝 1)` and `¬ Multipliable`) under the
   printed domains `|xyz|, |yz|, |z| < 1` and `|wxyz|, |xyz|, |yz|, |z| < 1`
   (`errata_posStrict3D_4D_printed_domain`).
2. **Section 7 Theorem `\ref{vpv-right-pyramid3D-thm}` & Corollary `\ref{vpv-right-pyramid3D-cor}`
   (`\eqref{21.10r}`–`\eqref{21.12r}`)**: divergence under the printed 5-inequality domain
   `0 < |xz|, |z/x|, |yz|, |z/y|, |z| < 1` (`errata_right3D_printed_domain`).
3. **Section 8 Corollary `\ref{vpv-right-pyramid3D-cor1}` (`\eqref{21.11r1}`–`\eqref{21.12r1}`)**:
   divergence under the printed 7-inequality domain
   `0 < |wz|, |z/w|, |xz|, |z/x|, |yz|, |z/y|, |z| < 1` (`errata_right4D_cor_printed_domain`).
4. **Sections 1 & 5 (`\eqref{21.19i}`, `\eqref{21.19}`, `\eqref{21.20}`) and Sections 6–8
   (`\eqref{21.02r}`–`\eqref{21.03r}`, `\eqref{21.11r}`–`\eqref{21.12r}`, `\eqref{21.11r1}`–
   `\eqref{21.12r1}`)**: principal-branch `Complex.cpow` wraparound witnesses inside the complex
   convergence domains showing why single-quotient principal `Complex.cpow` requires the
   argument-strip / smaller-polydisk / real-domain guard
   (`errata_posNonnegStrict4D_5D_principal_cpow`, `errata_right_principal_cpow_2D_3D_4D`).
-/

public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat Real Topology

section AnalyticDomainCounterexamples

private lemma not_tendsto_cofinite_one_of_le {ι : Type*} (f : ι → ℂ) (u : ℕ → ι)
    (hu : Function.Injective u) {c : ℝ} (hc : c < 1) (N : ℕ) (hle : ∀ k ≥ N, ‖f (u k)‖ ≤ c) :
    ¬ Filter.Tendsto f Filter.cofinite (𝓝 1) := by
  intro ht
  have h1 : Filter.Tendsto (fun k ↦ ‖f (u k)‖) Filter.atTop (𝓝 (1 : ℝ)) := by
    have h2 := (ht.comp hu.tendsto_cofinite).norm
    rwa [norm_one, Nat.cofinite_eq_atTop] at h2
  have h1_le : 1 ≤ c := le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨N, hle⟩)
  linarith

private lemma hasProd_eq_zero_of_norm_le {ι : Type*} (f : ι → ℂ) (u : ℕ → ι)
    (hu : Function.Injective u) {c : ℝ} (hc : c < 1) (N : ℕ) (hle : ∀ k ≥ N, ‖f (u k)‖ ≤ c)
    {P : ℂ} (hP : HasProd f P) : P = 0 := by
  classical
  by_contra hP0
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hc1 : max c 0 < 1 := max_lt hc zero_lt_one
  let ε := ‖P‖ * (1 - max c 0) / 3
  have hε : 0 < ε := by positivity
  obtain ⟨S, hS⟩ := Filter.mem_atTop_sets.mp (hP (Metric.ball_mem_nhds P hε))
  have hfin : (u ⁻¹' (S : Set ι)).Finite := S.finite_toSet.preimage hu.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  let k := max N (M + 1)
  have hkN : N ≤ k := le_max_left _ _
  have hkS : u k ∉ S := fun hmem ↦ by have := hM hmem; omega
  have hPS : dist (∏ i ∈ S, f i) P < ε := hS S (Subset.refl S)
  have hPSu : dist (∏ i ∈ insert (u k) S, f i) P < ε :=
    hS (insert (u k) S) (Finset.subset_insert _ _)
  rw [Finset.prod_insert hkS] at hPSu
  have hupper : ‖f (u k) * ∏ i ∈ S, f i‖ ≤ max c 0 * (‖P‖ + ε) := by
    rw [norm_mul]
    refine mul_le_mul ((hle k hkN).trans (le_max_left c 0)) ?_ (norm_nonneg _) (le_max_right c 0)
    have := norm_sub_norm_le (∏ i ∈ S, f i) P
    rw [← dist_eq_norm] at this; linarith
  have hlower : ‖P‖ - ε < ‖f (u k) * ∏ i ∈ S, f i‖ := by
    have := norm_sub_norm_le P (f (u k) * ∏ i ∈ S, f i)
    rw [← dist_eq_norm, dist_comm] at this; linarith
  have hcalc : max c 0 * (‖P‖ + ε) < ‖P‖ - ε := by
    have h1 : 0 < 1 - max c 0 := by linarith
    have h2 : 0 < 2 - max c 0 := by linarith
    have hdiff : (‖P‖ - ε) - max c 0 * (‖P‖ + ε) =
        ‖P‖ * (1 - max c 0) * (2 - max c 0) / 3 := by
      dsimp [ε]; ring
    exact sub_pos.mp (hdiff ▸ by positivity)
  linarith

private lemma inv_sub_real_cpow_norm_le {A b : ℝ} (hb : 1 < b) {m : ℕ} (hm : 0 < m)
    (hsub : b ^ m ≤ A - 1) :
    ‖((1 - (A : ℂ))⁻¹) ^ ((m : ℂ)⁻¹)‖ ≤ b⁻¹ := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hAm : (1 : ℝ) < b ^ m := one_lt_pow₀ hb hm.ne'
  have hA1 : 1 < A := by linarith
  have hne : (1 - (A : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hA1.ne').symm)
  have hnorm : ‖(1 - (A : ℂ))⁻¹‖ ≤ b⁻¹ ^ m := by
    rw [norm_inv, show (1 : ℂ) - (A : ℂ) = ((1 - A : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
    calc (A - 1)⁻¹ ≤ (b ^ m)⁻¹ := inv_anti₀ (by positivity) hsub
      _ = b⁻¹ ^ m := (inv_pow b m).symm
  have hexp : ((m : ℂ)⁻¹) = (((1 / (m : ℝ) : ℝ) : ℂ)) := by push_cast; simp [one_div]
  rw [hexp, Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]
  have hb_rpow : (b⁻¹ ^ m) ^ (1 / (m : ℝ)) = b⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hb0.le),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
  rw [← hb_rpow]
  exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)

private def posStrict3DRay (k : ℕ) :
    {p : ℕ × ℕ × ℕ //
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} :=
  ⟨(k + 1, 1, k + 2), Nat.le_add_left 1 k, le_rfl, Nat.lt_succ_self (k + 1),
    by dsimp; omega, by dsimp; rw [Nat.gcd_one_left, Nat.gcd_one_right]⟩

private lemma posStrict3DRay_inj : Function.Injective posStrict3DRay := fun a b h ↦ by
  have := congrArg (fun p ↦ p.1.1) h
  dsimp [posStrict3DRay] at this; omega

private def posStrict4DRay (k : ℕ) :
    {p : ℕ × ℕ × ℕ × ℕ //
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧
        p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1} :=
  ⟨(k + 1, 1, 1, k + 2), Nat.le_add_left 1 k, le_rfl, le_rfl, Nat.lt_succ_self (k + 1),
    by dsimp; omega, by dsimp; omega,
    by dsimp; rw [Nat.gcd_one_left, Nat.gcd_one_right]⟩

private lemma posStrict4DRay_inj : Function.Injective posStrict4DRay := fun a b h ↦ by
  have := congrArg (fun p ↦ p.1.1) h
  dsimp [posStrict4DRay] at this; omega

/-- **Counterexample to the printed 3D and 4D convergence domains in Section 5 Corollaries
`\ref{9.4a}` and `\ref{9.5a}` (`main.tex` lines 1164, 1177).**
1. At `(x, y, z) = (6, 1/12, 1/2)` with `(r, s, t) = (0, 0, 1)`, the printed inequalities
   `‖x * y * z‖ = 1/4 < 1`, `‖y * z‖ = 1/24 < 1`, `‖z‖ = 1/2 < 1` all hold, yet along
   `(k + 1, 1, k + 2)` the product factors have norm `≤ 2/3 < 1`, so the product fails `Tendsto`
   to `1` along `cofinite` and cannot converge to any nonzero value (in particular, cannot equal
   any exponential `Complex.exp _`).
2. At `(w, x, y, z) = (6, 1/12, 1/2, 1/2)` with `(r, s, t, u) = (0, 0, 0, 1)`, the printed
   inequalities `‖w * x * y * z‖ = 1/8 < 1`, `‖x * y * z‖ = 1/48 < 1`, `‖y * z‖ = 1/4 < 1`,
   `‖z‖ = 1/2 < 1` all hold, yet the 4D product fails `Tendsto` to `1` along `cofinite` and
   cannot converge to any nonzero value (hence cannot equal `Complex.exp _`). -/
theorem errata_posStrict3D_4D_printed_domain :
    let x3 : ℂ := 6; let y3 : ℂ := 1 / 12; let z3 : ℂ := 1 / 2
    let w4 : ℂ := 6; let x4 : ℂ := 1 / 12; let y4 : ℂ := 1 / 2; let z4 : ℂ := 1 / 2
    (‖x3 * y3 * z3‖ < 1 ∧ ‖y3 * z3‖ < 1 ∧ ‖z3‖ < 1 ∧
      ¬ Filter.Tendsto (fun p : {p : ℕ × ℕ × ℕ //
          1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
            Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} ↦
          ((1 - x3 ^ p.1.1 * y3 ^ p.1.2.1 * z3 ^ p.1.2.2)⁻¹) ^
            ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2.1 : ℂ) ^ (0 : ℂ) * (p.1.2.2 : ℂ) ^ (1 : ℂ))⁻¹)
        Filter.cofinite (𝓝 1) ∧
      ∀ P : ℂ, HasProd (fun p : {p : ℕ × ℕ × ℕ //
          1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
            Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} ↦
          ((1 - x3 ^ p.1.1 * y3 ^ p.1.2.1 * z3 ^ p.1.2.2)⁻¹) ^
            ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2.1 : ℂ) ^ (0 : ℂ) * (p.1.2.2 : ℂ) ^ (1 : ℂ))⁻¹) P →
        P = 0) ∧
    (‖w4 * x4 * y4 * z4‖ < 1 ∧ ‖x4 * y4 * z4‖ < 1 ∧ ‖y4 * z4‖ < 1 ∧ ‖z4‖ < 1 ∧
      ¬ Filter.Tendsto (fun p : {p : ℕ × ℕ × ℕ × ℕ //
          1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧
            p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
            Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1} ↦
          ((1 - w4 ^ p.1.1 * x4 ^ p.1.2.1 * y4 ^ p.1.2.2.1 * z4 ^ p.1.2.2.2)⁻¹) ^
            ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2.1 : ℂ) ^ (0 : ℂ) * (p.1.2.2.1 : ℂ) ^ (0 : ℂ) *
              (p.1.2.2.2 : ℂ) ^ (1 : ℂ))⁻¹)
        Filter.cofinite (𝓝 1) ∧
      ∀ P : ℂ, HasProd (fun p : {p : ℕ × ℕ × ℕ × ℕ //
          1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧
            p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
            Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1} ↦
          ((1 - w4 ^ p.1.1 * x4 ^ p.1.2.1 * y4 ^ p.1.2.2.1 * z4 ^ p.1.2.2.2)⁻¹) ^
            ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2.1 : ℂ) ^ (0 : ℂ) * (p.1.2.2.1 : ℂ) ^ (0 : ℂ) *
              (p.1.2.2.2 : ℂ) ^ (1 : ℂ))⁻¹) P →
        P = 0) := by
  intro x3 y3 z3 w4 x4 y4 z4
  have hgrowth48 : ∀ k ≥ 6, (3 / 2 : ℝ) ^ (k + 2) + 1 ≤ (1 / 48 : ℝ) * 3 ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      have h1 : (3 / 2 : ℝ) ^ (k + 1 + 2) + 1 = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k + 2) + 1 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      have h2 : (1 / 48 : ℝ) * 3 ^ (k + 1 + 1) = 3 * ((1 / 48 : ℝ) * 3 ^ (k + 1)) := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']; ring
      rw [h1, h2]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (k + 2)]
  have hle3 : ∀ k ≥ 6,
      ‖((1 - x3 ^ (posStrict3DRay k).1.1 * y3 ^ (posStrict3DRay k).1.2.1 *
          z3 ^ (posStrict3DRay k).1.2.2)⁻¹) ^
        (((posStrict3DRay k).1.1 : ℂ) ^ (0 : ℂ) * ((posStrict3DRay k).1.2.1 : ℂ) ^ (0 : ℂ) *
          ((posStrict3DRay k).1.2.2 : ℂ) ^ (1 : ℂ))⁻¹‖ ≤ (3 / 2 : ℝ)⁻¹ := by
    intro k hk
    have hmon : x3 ^ (posStrict3DRay k).1.1 * y3 ^ (posStrict3DRay k).1.2.1 *
        z3 ^ (posStrict3DRay k).1.2.2 = (((1 / 24 : ℝ) * 3 ^ (k + 1) : ℝ) : ℂ) := by
      dsimp [posStrict3DRay, x3, y3, z3]
      rw [pow_one, show k + 2 = (k + 1) + 1 by omega, pow_succ (1 / 2 : ℂ) (k + 1),
        show (6 : ℂ) ^ (k + 1) * (1 / 12 : ℂ) * ((1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ)) =
          (1 / 24 : ℂ) * ((6 : ℂ) * (1 / 2 : ℂ)) ^ (k + 1) by rw [mul_pow]; ring,
        show (6 : ℂ) * (1 / 2 : ℂ) = 3 by norm_num]
      push_cast; rfl
    have hexp : ((posStrict3DRay k).1.1 : ℂ) ^ (0 : ℂ) *
        ((posStrict3DRay k).1.2.1 : ℂ) ^ (0 : ℂ) *
        ((posStrict3DRay k).1.2.2 : ℂ) ^ (1 : ℂ) = ((k + 2 : ℕ) : ℂ) := by
      dsimp [posStrict3DRay]; simp
    rw [hmon, hexp]
    refine inv_sub_real_cpow_norm_le (m := k + 2) (by norm_num : (1 : ℝ) < 3 / 2) (by omega) ?_
    linarith [hgrowth48 k hk, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (k + 1)]
  have hle4 : ∀ k ≥ 6,
      ‖((1 - w4 ^ (posStrict4DRay k).1.1 * x4 ^ (posStrict4DRay k).1.2.1 *
          y4 ^ (posStrict4DRay k).1.2.2.1 * z4 ^ (posStrict4DRay k).1.2.2.2)⁻¹) ^
        (((posStrict4DRay k).1.1 : ℂ) ^ (0 : ℂ) * ((posStrict4DRay k).1.2.1 : ℂ) ^ (0 : ℂ) *
          ((posStrict4DRay k).1.2.2.1 : ℂ) ^ (0 : ℂ) *
          ((posStrict4DRay k).1.2.2.2 : ℂ) ^ (1 : ℂ))⁻¹‖ ≤ (3 / 2 : ℝ)⁻¹ := by
    intro k hk
    have hmon : w4 ^ (posStrict4DRay k).1.1 * x4 ^ (posStrict4DRay k).1.2.1 *
        y4 ^ (posStrict4DRay k).1.2.2.1 * z4 ^ (posStrict4DRay k).1.2.2.2 =
        (((1 / 48 : ℝ) * 3 ^ (k + 1) : ℝ) : ℂ) := by
      dsimp [posStrict4DRay, w4, x4, y4, z4]
      rw [pow_one, pow_one, show k + 2 = (k + 1) + 1 by omega, pow_succ (1 / 2 : ℂ) (k + 1),
        show (6 : ℂ) ^ (k + 1) * (1 / 12 : ℂ) * (1 / 2 : ℂ) *
            ((1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ)) =
          (1 / 48 : ℂ) * ((6 : ℂ) * (1 / 2 : ℂ)) ^ (k + 1) by rw [mul_pow]; ring,
        show (6 : ℂ) * (1 / 2 : ℂ) = 3 by norm_num]
      push_cast; rfl
    have hexp : ((posStrict4DRay k).1.1 : ℂ) ^ (0 : ℂ) *
        ((posStrict4DRay k).1.2.1 : ℂ) ^ (0 : ℂ) *
        ((posStrict4DRay k).1.2.2.1 : ℂ) ^ (0 : ℂ) *
        ((posStrict4DRay k).1.2.2.2 : ℂ) ^ (1 : ℂ) = ((k + 2 : ℕ) : ℂ) := by
      dsimp [posStrict4DRay]; simp
    rw [hmon, hexp]
    refine inv_sub_real_cpow_norm_le (m := k + 2) (by norm_num : (1 : ℝ) < 3 / 2) (by omega) ?_
    linarith [hgrowth48 k hk]
  exact ⟨⟨by dsimp [x3, y3, z3]; norm_num, by dsimp [y3, z3]; norm_num,
      by dsimp [z3]; norm_num,
      not_tendsto_cofinite_one_of_le _ posStrict3DRay posStrict3DRay_inj (by norm_num) 6 hle3,
      fun _ hP ↦ hasProd_eq_zero_of_norm_le _ posStrict3DRay posStrict3DRay_inj
        (by norm_num) 6 hle3 hP⟩,
    ⟨by dsimp [w4, x4, y4, z4]; norm_num, by dsimp [x4, y4, z4]; norm_num,
      by dsimp [y4, z4]; norm_num, by dsimp [z4]; norm_num,
      not_tendsto_cofinite_one_of_le _ posStrict4DRay posStrict4DRay_inj (by norm_num) 6 hle4,
      fun _ hP ↦ hasProd_eq_zero_of_norm_le _ posStrict4DRay posStrict4DRay_inj
        (by norm_num) 6 hle4 hP⟩⟩

private def right3DCornerRay (k : ℕ) :
    {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v} :=
  ⟨![-((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ), ((k + 2 : ℕ) : ℤ)],
    ⟨fun i ↦ by
        fin_cases i <;>
          exact ⟨by dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; omega,
            by dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; omega⟩,
      by simp; omega⟩,
    by
      rw [isVPV_def, tupleGcd_fin3]
      change Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs
        (Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs ((k + 2 : ℕ) : ℤ).natAbs) = 1
      rw [Int.natAbs_natCast, Int.natAbs_natCast,
        (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one,
        Nat.gcd_one_right]⟩

private lemma right3DCornerRay_inj : Function.Injective right3DCornerRay := fun _ _ h ↦ by
  have := congrArg (fun q : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v} ↦ q.1 2) h
  dsimp [right3DCornerRay] at this; omega

private def right3DAllCornerRay (k : ℕ) :
    {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} :=
  ⟨(right3DCornerRay k).1, rightPyramidNonzero_subset_rightPyramidAll 2 (right3DCornerRay k).2.1,
    (right3DCornerRay k).2.2⟩

private lemma right3DAllCornerRay_inj : Function.Injective right3DAllCornerRay := fun _ _ h ↦
  right3DCornerRay_inj (Subtype.ext (congrArg (fun q ↦ q.1) h))

/-- **Counterexample to the printed 3D right-pyramid domain in Section 7 (`main.tex` lines 1729,
1822, 1851: Theorem `\ref{vpv-right-pyramid3D-thm}` & Corollary `\ref{vpv-right-pyramid3D-cor}`).**
At `(x, y, z) = (1/2, 1/2, 1/3)`, all five printed inequalities
`0 < ‖x * z‖, ‖z / x‖, ‖y * z‖, ‖z / y‖, ‖z‖ < 1` hold (`1/6, 2/3, 1/3 ∈ (0, 1)`), yet the
omitted corner `‖z / (x * y)‖ = 4/3 > 1` causes both `RightPyramidNonzero 2` and
`RightPyramidAll 2` products to fail `Tendsto ... cofinite (𝓝 1)` and rules out convergence to
any nonzero limit (`∀ P, HasProd ... P → P = 0`, contradicting `Complex.exp _ ≠ 0`). -/
theorem errata_right3D_printed_domain :
    let x : ℂ := 1 / 2; let y : ℂ := 1 / 2; let z : ℂ := 1 / 3
    0 < ‖x * z‖ ∧ ‖x * z‖ < 1 ∧ 0 < ‖z / x‖ ∧ ‖z / x‖ < 1 ∧
      0 < ‖y * z‖ ∧ ‖y * z‖ < 1 ∧ 0 < ‖z / y‖ ∧ ‖z / y‖ < 1 ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 ∧
      ¬ Filter.Tendsto (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v} ↦
          (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ)))
        Filter.cofinite (𝓝 1) ∧
      (∀ P : ℂ, HasProd (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v} ↦
          (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ))) P → P = 0) ∧
      ¬ Filter.Tendsto (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} ↦
          (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ)))
        Filter.cofinite (𝓝 1) ∧
      (∀ P : ℂ, HasProd (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} ↦
          (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ))) P → P = 0) := by
  intro x y z
  have hgrowth : ∀ k ≥ 12, (6 / 5 : ℝ) ^ (k + 2) + 1 ≤ (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      have h1 : (6 / 5 : ℝ) ^ (k + 1 + 2) + 1 = (6 / 5 : ℝ) * (6 / 5 : ℝ) ^ (k + 2) + 1 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      have h2 : (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1 + 1) =
          (4 / 3 : ℝ) * ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1)) := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']; ring
      have hge1 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      rw [h1, h2]
      linarith
  have hstep : ∀ k ≥ 12,
      ‖(1 / (1 - x ^ (-((k + 1 : ℕ) : ℤ)) * y ^ (-((k + 1 : ℕ) : ℤ)) *
          z ^ ((k + 2 : ℕ) : ℤ))) ^ ((1 : ℂ) / (((k + 2 : ℕ) : ℤ) : ℂ))‖ ≤ (6 / 5 : ℝ)⁻¹ := by
    intro k hk
    have hmon : x ^ (-((k + 1 : ℕ) : ℤ)) * y ^ (-((k + 1 : ℕ) : ℤ)) * z ^ ((k + 2 : ℕ) : ℤ) =
        (((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      rw [zpow_neg, zpow_natCast, zpow_natCast]
      dsimp only [x, y, z]
      rw [show ((1 / 2 : ℂ) ^ (k + 1))⁻¹ = (2 : ℂ) ^ (k + 1) by rw [← inv_pow]; norm_num,
        show k + 2 = (k + 1) + 1 by omega, pow_succ (1 / 3 : ℂ) (k + 1),
        show (2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) * ((1 / 3 : ℂ) ^ (k + 1) * (1 / 3 : ℂ)) =
          (1 / 3 : ℂ) * ((2 : ℂ) * (2 : ℂ) * (1 / 3 : ℂ)) ^ (k + 1) by
          rw [mul_pow, mul_pow]; ring,
        show (2 : ℂ) * (2 : ℂ) * (1 / 3 : ℂ) = 4 / 3 by norm_num]
      push_cast; rfl
    rw [hmon, Int.cast_natCast, one_div (1 - _), one_div (((k + 2 : ℕ) : ℂ))]
    exact inv_sub_real_cpow_norm_le (A := (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1)) (b := 6 / 5)
      (m := k + 2) (by norm_num) (by omega) (by linarith [hgrowth k hk])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    not_tendsto_cofinite_one_of_le _ right3DCornerRay right3DCornerRay_inj (by norm_num) 12 hstep,
    fun _ hP ↦ hasProd_eq_zero_of_norm_le _ right3DCornerRay right3DCornerRay_inj
      (by norm_num) 12 hstep hP,
    not_tendsto_cofinite_one_of_le _ right3DAllCornerRay right3DAllCornerRay_inj (by norm_num) 12
      hstep,
    fun _ hP ↦ hasProd_eq_zero_of_norm_le _ right3DAllCornerRay right3DAllCornerRay_inj
      (by norm_num) 12 hstep hP⟩ <;> (dsimp [x, y, z]; norm_num)

private def right4DCornerRay (k : ℕ) :
    {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} :=
  ⟨![-((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ), ((k + 2 : ℕ) : ℤ)],
    ⟨fun i ↦ by
        fin_cases i <;>
          exact ⟨by dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; omega,
            by dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; omega⟩,
      by simp; omega⟩,
    by
      rw [isVPV_def, tupleGcd_fin4]
      change Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs (Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs
        (Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs ((k + 2 : ℕ) : ℤ).natAbs)) = 1
      rw [Int.natAbs_natCast, Int.natAbs_natCast,
        (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one,
        Nat.gcd_one_right, Nat.gcd_one_right]⟩

private lemma right4DCornerRay_inj : Function.Injective right4DCornerRay := fun _ _ h ↦ by
  have := congrArg (fun q : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦ q.1 3) h
  dsimp [right4DCornerRay] at this; omega

private def right4DAllCornerRay (k : ℕ) :
    {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} :=
  ⟨(right4DCornerRay k).1, rightPyramidNonzero_subset_rightPyramidAll 3 (right4DCornerRay k).2.1,
    (right4DCornerRay k).2.2⟩

private lemma right4DAllCornerRay_inj : Function.Injective right4DAllCornerRay := fun _ _ h ↦
  right4DCornerRay_inj (Subtype.ext (congrArg (fun q ↦ q.1) h))

/-- **Counterexample to the printed 4D right-pyramid domain in Section 8 Corollary
`\ref{vpv-right-pyramid3D-cor1}` (`main.tex` line 1919).**
At `(w, x, y, z) = (1/2, 1/2, 1/2, 1/3)`, all seven printed inequalities
`0 < ‖w * z‖, ‖z / w‖, ‖x * z‖, ‖z / x‖, ‖y * z‖, ‖z / y‖, ‖z‖ < 1` hold (`1/6, 2/3, 1/3 ∈ (0, 1)`),
yet `‖z / (w * x * y)‖ = 8/3 > 1` causes both `RightPyramidNonzero 3` and `RightPyramidAll 3`
products to fail `Tendsto ... cofinite (𝓝 1)` and rules out convergence to any nonzero limit
(`∀ P, HasProd ... P → P = 0`, contradicting `Complex.exp _ ≠ 0`). -/
theorem errata_right4D_cor_printed_domain :
    let w : ℂ := 1 / 2; let x : ℂ := 1 / 2; let y : ℂ := 1 / 2; let z : ℂ := 1 / 3
    0 < ‖w * z‖ ∧ ‖w * z‖ < 1 ∧ 0 < ‖z / w‖ ∧ ‖z / w‖ < 1 ∧
      0 < ‖x * z‖ ∧ ‖x * z‖ < 1 ∧ 0 < ‖z / x‖ ∧ ‖z / x‖ < 1 ∧
      0 < ‖y * z‖ ∧ ‖y * z‖ < 1 ∧ 0 < ‖z / y‖ ∧ ‖z / y‖ < 1 ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 ∧
      ¬ Filter.Tendsto (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦
          (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
            ((1 : ℂ) / (v.1 3 : ℂ)))
        Filter.cofinite (𝓝 1) ∧
      (∀ P : ℂ, HasProd (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦
          (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
            ((1 : ℂ) / (v.1 3 : ℂ))) P → P = 0) ∧
      ¬ Filter.Tendsto (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} ↦
          (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
            ((1 : ℂ) / (v.1 3 : ℂ)))
        Filter.cofinite (𝓝 1) ∧
      (∀ P : ℂ, HasProd (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} ↦
          (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
            ((1 : ℂ) / (v.1 3 : ℂ))) P → P = 0) := by
  intro w x y z
  have hgrowth : ∀ k ≥ 2, (3 / 2 : ℝ) ^ (k + 2) + 1 ≤ (1 / 3 : ℝ) * (8 / 3 : ℝ) ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      have h1 : (3 / 2 : ℝ) ^ (k + 1 + 2) + 1 = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k + 2) + 1 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      have h2 : (1 / 3 : ℝ) * (8 / 3 : ℝ) ^ (k + 1 + 1) =
          (8 / 3 : ℝ) * ((1 / 3 : ℝ) * (8 / 3 : ℝ) ^ (k + 1)) := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']; ring
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      rw [h1, h2]
      linarith
  have hstep : ∀ k ≥ 2,
      ‖(1 / (1 - w ^ (-((k + 1 : ℕ) : ℤ)) * x ^ (-((k + 1 : ℕ) : ℤ)) *
          y ^ (-((k + 1 : ℕ) : ℤ)) * z ^ ((k + 2 : ℕ) : ℤ))) ^
          ((1 : ℂ) / (((k + 2 : ℕ) : ℤ) : ℂ))‖ ≤ (3 / 2 : ℝ)⁻¹ := by
    intro k hk
    have hmon : w ^ (-((k + 1 : ℕ) : ℤ)) * x ^ (-((k + 1 : ℕ) : ℤ)) *
        y ^ (-((k + 1 : ℕ) : ℤ)) * z ^ ((k + 2 : ℕ) : ℤ) =
        (((1 / 3 : ℝ) * (8 / 3 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      rw [zpow_neg, zpow_natCast, zpow_natCast]
      dsimp only [w, x, y, z]
      rw [show ((1 / 2 : ℂ) ^ (k + 1))⁻¹ = (2 : ℂ) ^ (k + 1) by rw [← inv_pow]; norm_num,
        show k + 2 = (k + 1) + 1 by omega, pow_succ (1 / 3 : ℂ) (k + 1),
        show (2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) *
            ((1 / 3 : ℂ) ^ (k + 1) * (1 / 3 : ℂ)) =
          (1 / 3 : ℂ) * ((2 : ℂ) * (2 : ℂ) * (2 : ℂ) * (1 / 3 : ℂ)) ^ (k + 1) by
          rw [mul_pow, mul_pow, mul_pow]; ring,
        show (2 : ℂ) * (2 : ℂ) * (2 : ℂ) * (1 / 3 : ℂ) = 8 / 3 by norm_num]
      push_cast; rfl
    rw [hmon, Int.cast_natCast, one_div (1 - _), one_div (((k + 2 : ℕ) : ℂ))]
    exact inv_sub_real_cpow_norm_le (A := (1 / 3 : ℝ) * (8 / 3 : ℝ) ^ (k + 1)) (b := 3 / 2)
      (m := k + 2) (by norm_num) (by omega) (by linarith [hgrowth k hk])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    not_tendsto_cofinite_one_of_le _ right4DCornerRay right4DCornerRay_inj (by norm_num) 2 hstep,
    fun _ hP ↦ hasProd_eq_zero_of_norm_le _ right4DCornerRay right4DCornerRay_inj
      (by norm_num) 2 hstep hP,
    not_tendsto_cofinite_one_of_le _ right4DAllCornerRay right4DAllCornerRay_inj (by norm_num) 2
      hstep,
    fun _ hP ↦ hasProd_eq_zero_of_norm_le _ right4DAllCornerRay right4DAllCornerRay_inj
      (by norm_num) 2 hstep hP⟩ <;> (dsimp [w, x, y, z]; norm_num)

end AnalyticDomainCounterexamples

section PrincipalBranchCounterexamples

private lemma im_log_one_add_mul_I (t : ℝ) :
    (Complex.log (1 + (t : ℂ) * Complex.I)).im = Real.arctan t := by
  have hre : 0 < (1 + (t : ℂ) * Complex.I).re := by simp
  have habs : |(1 + (t : ℂ) * Complex.I).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [Complex.log_im, ← Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2, Complex.tan_arg]
  simp

private lemma im_log_one_sub_mul_I (t : ℝ) :
    (Complex.log (1 - (t : ℂ) * Complex.I)).im = -Real.arctan t := by
  rw [show (1 - (t : ℂ) * Complex.I) = 1 + ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    im_log_one_add_mul_I, Real.arctan_neg]

private lemma exp_div_ne_cpow_of_im_gt_pi {L Q : ℂ} {d : ℝ} (hQ : Complex.exp L = Q)
    (hlo : Real.pi < L.im) (hhi : L.im ≤ 3 * Real.pi) (hd0 : d ≠ 0) (hd1 : 1 < |d|) :
    Complex.exp (L / (d : ℂ)) ≠ Q ^ ((1 : ℂ) / (d : ℂ)) := by
  have hQ0 : Q ≠ 0 := hQ ▸ Complex.exp_ne_zero L
  have him_eq : (L - ((2 * Real.pi : ℝ) : ℂ) * Complex.I).im = L.im - 2 * Real.pi := by simp
  have hexp_shift : Complex.exp (L - ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Q := by
    rw [Complex.exp_sub, hQ, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
      ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hlogQ : Complex.log Q = L - ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [← hexp_shift, Complex.log_exp (by rw [him_eq]; linarith) (by rw [him_eq]; linarith)]
  rw [Complex.cpow_def_of_ne_zero hQ0, hlogQ]
  intro heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  have hdiff : L / (d : ℂ) - (L - ((2 * Real.pi : ℝ) : ℂ) * Complex.I) * ((1 : ℂ) / (d : ℂ)) =
      (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I) := by
    push_cast; field_simp [hdC]; ring
  have hsub : L / (d : ℂ) - (L - ((2 * Real.pi : ℝ) : ℂ) * Complex.I) * ((1 : ℂ) / (d : ℂ)) =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hs := sub_eq_iff_eq_add'.mpr hn
    rw [hs]; push_cast; ring
  rw [hdiff] at hsub
  have him_eq2 := congrArg Complex.im hsub
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him_eq2
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdn : (1 : ℝ) / d = (n : ℝ) :=
    mul_left_cancel₀ h2pi (by linear_combination him_eq2)
  have habs : |(n : ℝ)| < 1 := by
    rw [← hdn, abs_div, abs_one]
    exact (div_lt_one (lt_trans zero_lt_one hd1)).mpr hd1
  have habsZ : |n| < 1 := by exact_mod_cast habs
  have hn0 : n = 0 := abs_lt.mp habsZ |>.1 |> fun h1 ↦ by
    have h2 := (abs_lt.mp habsZ).2; omega
  rw [hn0, Int.cast_zero, one_div] at hdn
  exact inv_ne_zero hd0 hdn

private lemma exp_div_ne_cpow_of_im_lt_neg_pi {L Q : ℂ} {d : ℝ} (hQ : Complex.exp L = Q)
    (hlo : -3 * Real.pi < L.im) (hhi : L.im < -Real.pi) (hd0 : d ≠ 0) (hd1 : 1 < |d|) :
    Complex.exp (L / (d : ℂ)) ≠ Q ^ ((1 : ℂ) / (d : ℂ)) := by
  have hQ0 : Q ≠ 0 := hQ ▸ Complex.exp_ne_zero L
  have him_eq : (L + ((2 * Real.pi : ℝ) : ℂ) * Complex.I).im = L.im + 2 * Real.pi := by simp
  have hexp_shift : Complex.exp (L + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Q := by
    rw [Complex.exp_add, hQ, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
      ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlogQ : Complex.log Q = L + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [← hexp_shift, Complex.log_exp (by rw [him_eq]; linarith) (by rw [him_eq]; linarith)]
  rw [Complex.cpow_def_of_ne_zero hQ0, hlogQ]
  intro heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  have hdiff : L / (d : ℂ) - (L + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) * ((1 : ℂ) / (d : ℂ)) =
      (((-2 * Real.pi / d : ℝ) : ℂ) * Complex.I) := by
    push_cast; field_simp [hdC]; ring
  have hsub : L / (d : ℂ) - (L + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) * ((1 : ℂ) / (d : ℂ)) =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hs := sub_eq_iff_eq_add'.mpr hn
    rw [hs]; push_cast; ring
  rw [hdiff] at hsub
  have him_eq2 := congrArg Complex.im hsub
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him_eq2
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdn : -(1 : ℝ) / d = (n : ℝ) :=
    mul_left_cancel₀ h2pi (by linear_combination him_eq2)
  have habs : |(n : ℝ)| < 1 := by
    rw [← hdn, abs_div, abs_neg, abs_one]
    exact (div_lt_one (lt_trans zero_lt_one hd1)).mpr hd1
  have habsZ : |n| < 1 := by exact_mod_cast habs
  have hn0 : n = 0 := abs_lt.mp habsZ |>.1 |> fun h1 ↦ by
    have h2 := (abs_lt.mp habsZ).2; omega
  rw [hn0, Int.cast_zero, neg_div, one_div, neg_eq_zero] at hdn
  exact inv_ne_zero hd0 hdn

/-- **Principal-branch `Complex.cpow` wraparound counterexample in `4D` and `5D` first-hyperquadrant
square-hyperpyramid identities (`\eqref{21.19i}`, `\eqref{21.19}`, `\eqref{21.20}`).**
At `w = x = y = -4/5, z = 4I/5` (and `v = -3/5` in `5D`), all coordinates lie strictly inside the
open unit polydisk (`‖v‖ = 3/5 < 1, ‖w‖ = ‖x‖ = ‖y‖ = ‖z‖ = 4/5 < 1`), yet the printed principal
`Complex.cpow` quotient expression (`Q ^ s` in `4D`, and the two-factor product `Q₁ ^ s * Q₂ ^ s`
of `\eqref{21.20}` in `5D`) disagrees with the convergent `4D` and `5D` infinite products because
the signed principal-argument sum of the `4D` quotient (resp. of the first `5D` quotient `Q₁`,
while `Q₂` stays inside `(-π, π]`) lies in `(π, 3π)`. -/
theorem errata_posNonnegStrict4D_5D_principal_cpow :
    let w : ℂ := -4 / 5; let x : ℂ := -4 / 5; let y : ℂ := -4 / 5
    let z : ℂ := (4 / 5 : ℂ) * Complex.I; let v : ℂ := -3 / 5
    ‖v‖ < 1 ∧ ‖w‖ < 1 ∧ ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ ‖z‖ < 1 ∧
      (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
          ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
            (p.1.2.2.2 : ℂ)⁻¹) ≠
        (((1 - w * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
          ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z))) ^
            ((1 - w) * (1 - x) * (1 - y))⁻¹ ∧
      (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
          p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
            Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
          ((1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 *
            z ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) ≠
        (((1 - v * z) * (1 - w * z) * (1 - x * z) * (1 - y * z)) /
          ((1 - z) * (1 - v * w * z) * (1 - v * x * z) * (1 - v * y * z))) ^
            ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ *
        (((1 - v * w * x * z) * (1 - v * w * y * z) * (1 - v * x * y * z) *
            (1 - w * x * y * z)) /
          ((1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z) *
            (1 - v * w * x * y * z))) ^
            ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ := by
  intro w x y z v
  have hv : ‖v‖ < 1 := by dsimp [v]; norm_num
  have hw : ‖w‖ < 1 := by dsimp [w]; norm_num
  have hx : ‖x‖ < 1 := by dsimp [x]; norm_num
  have hy : ‖y‖ < 1 := by dsimp [y]; norm_num
  have hz : ‖z‖ < 1 := by dsimp [z]; rw [norm_mul, Complex.norm_I]; norm_num
  have hone_sub : ∀ {u : ℂ}, ‖u‖ < 1 → 1 - u ≠ 0 := fun {u} hu h0 ↦ by
    have h1 : (1 : ℂ) = u := sub_eq_zero.mp h0
    rw [← h1, norm_one] at hu; exact lt_irrefl 1 hu
  have hexp_quot8 : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℂ},
      1 - a₁ ≠ 0 → 1 - a₂ ≠ 0 → 1 - a₃ ≠ 0 → 1 - a₄ ≠ 0 →
      1 - b₁ ≠ 0 → 1 - b₂ ≠ 0 → 1 - b₃ ≠ 0 → 1 - b₄ ≠ 0 →
      Complex.exp (Complex.log (1 - a₁) + Complex.log (1 - a₂) + Complex.log (1 - a₃) +
          Complex.log (1 - a₄) - Complex.log (1 - b₁) - Complex.log (1 - b₂) -
          Complex.log (1 - b₃) - Complex.log (1 - b₄)) =
        ((1 - a₁) * (1 - a₂) * (1 - a₃) * (1 - a₄)) /
          ((1 - b₁) * (1 - b₂) * (1 - b₃) * (1 - b₄)) := by
    intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ h1 h2 h3 h4 h5 h6 h7 h8
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub,
      Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_log h1, Complex.exp_log h2, Complex.exp_log h3, Complex.exp_log h4,
      Complex.exp_log h5, Complex.exp_log h6, Complex.exp_log h7, Complex.exp_log h8]
    field_simp [h5, h6, h7, h8]
  have hwz : ‖w * z‖ < 1 := by dsimp [w, z]; rw [norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hwxz : ‖w * x * z‖ < 1 := by
    dsimp [w, x, z]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hwxyz : ‖w * x * y * z‖ < 1 := by
    dsimp [w, x, y, z]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hvz : ‖v * z‖ < 1 := by dsimp [v, z]; rw [norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hvwz : ‖v * w * z‖ < 1 := by
    dsimp [v, w, z]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hvwxz : ‖v * w * x * z‖ < 1 := by
    dsimp [v, w, x, z]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hvwxyz : ‖v * w * x * y * z‖ < 1 := by
    dsimp [v, w, x, y, z]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I]; norm_num
  have hc_exp : ∀ {u : ℂ} (hu : ‖u‖ < 1) (s : ℂ),
      (1 - u) ^ s = Complex.exp (Complex.log (1 - u) * s) :=
    fun hu s ↦ Complex.cpow_def_of_ne_zero (hone_sub hu) s
  let L : ℂ := Complex.log (1 - w * z) + Complex.log (1 - x * z) + Complex.log (1 - y * z) +
    Complex.log (1 - w * x * y * z) - Complex.log (1 - z) - Complex.log (1 - w * x * z) -
    Complex.log (1 - w * y * z) - Complex.log (1 - x * y * z)
  let Q : ℂ := ((1 - w * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
    ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z))
  have hexpL : Complex.exp L = Q :=
    hexp_quot8 (hone_sub hwz) (hone_sub hwz) (hone_sub hwz) (hone_sub hwxyz)
      (hone_sub hz) (hone_sub hwxz) (hone_sub hwxz) (hone_sub hwxz)
  have himL_eq : L.im = 3 * Real.arctan (16 / 25) + Real.arctan (256 / 625) +
      Real.arctan (4 / 5) + 3 * Real.arctan (64 / 125) := by
    dsimp [L, w, x, y, z]
    have h1 : (1 : ℂ) - (-4 / 5 : ℂ) * ((4 / 5 : ℂ) * Complex.I) =
        1 + ((16 / 25 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 : ℂ) - (-4 / 5 : ℂ) * (-4 / 5 : ℂ) * (-4 / 5 : ℂ) *
        ((4 / 5 : ℂ) * Complex.I) = 1 + ((256 / 625 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h3 : (1 : ℂ) - ((4 / 5 : ℂ) * Complex.I) =
        1 - ((4 / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h4 : (1 : ℂ) - (-4 / 5 : ℂ) * (-4 / 5 : ℂ) * ((4 / 5 : ℂ) * Complex.I) =
        1 - ((64 / 125 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [h1, h2, h3, h4, im_log_one_add_mul_I, im_log_one_sub_mul_I]
    ring
  have him_gt : Real.pi < L.im := by
    rw [himL_eq]
    have lb1 := Real.div_one_add_sq_lt_arctan (x := 16 / 25) (by norm_num)
    have lb2 := Real.div_one_add_sq_lt_arctan (x := 256 / 625) (by norm_num)
    have lb3 := Real.div_one_add_sq_lt_arctan (x := 4 / 5) (by norm_num)
    have lb4 := Real.div_one_add_sq_lt_arctan (x := 64 / 125) (by norm_num)
    linarith [Real.pi_lt_d2]
  have him_le : L.im ≤ 3 * Real.pi := by
    rw [himL_eq]
    have ub1 := Real.arctan_lt_self (x := 16 / 25) (by norm_num)
    have ub2 := Real.arctan_lt_self (x := 256 / 625) (by norm_num)
    have ub3 := Real.arctan_lt_self (x := 4 / 5) (by norm_num)
    have ub4 := Real.arctan_lt_self (x := 64 / 125) (by norm_num)
    linarith [Real.pi_gt_three]
  have hne_core := exp_div_ne_cpow_of_im_gt_pi (d := 729 / 125) hexpL him_gt him_le
    (by norm_num) (by norm_num)
  have hsplit4 : (∏' p : {p : ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          (p.1.2.2.2 : ℂ)⁻¹) = Complex.exp (L / ((729 / 125 : ℝ) : ℂ)) := by
    rw [tprod_posNonnegStrict4D_eq_split_cpow hw hx hy hz]
    dsimp only [L]
    have hs_eq : ((1 - w) * (1 - x) * (1 - y))⁻¹ = ((125 / 729 : ℝ) : ℂ) := by
      dsimp [w, x, y]; norm_num
    have hx_eq : x = w := rfl
    have hy_eq : y = w := rfl
    rw [hs_eq, hx_eq, hy_eq, hc_exp hwz, hc_exp hwxyz, hc_exp hz, hc_exp hwxz]
    simp only [div_eq_mul_inv, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have h4_ne : (∏' p : {p : ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          (p.1.2.2.2 : ℂ)⁻¹) ≠
      Q ^ ((1 - w) * (1 - x) * (1 - y))⁻¹ := by
    rw [hsplit4, show ((1 - w) * (1 - x) * (1 - y))⁻¹ =
      (1 : ℂ) / ((729 / 125 : ℝ) : ℂ) by dsimp [w, x, y]; norm_num]
    exact hne_core
  let L₁ : ℂ := Complex.log (1 - v * z) + Complex.log (1 - w * z) + Complex.log (1 - x * z) +
    Complex.log (1 - y * z) - Complex.log (1 - z) - Complex.log (1 - v * w * z) -
    Complex.log (1 - v * x * z) - Complex.log (1 - v * y * z)
  let L₂ : ℂ := Complex.log (1 - v * w * x * z) + Complex.log (1 - v * w * y * z) +
    Complex.log (1 - v * x * y * z) + Complex.log (1 - w * x * y * z) -
    Complex.log (1 - w * x * z) - Complex.log (1 - w * y * z) - Complex.log (1 - x * y * z) -
    Complex.log (1 - v * w * x * y * z)
  let Q₁ : ℂ := ((1 - v * z) * (1 - w * z) * (1 - x * z) * (1 - y * z)) /
    ((1 - z) * (1 - v * w * z) * (1 - v * x * z) * (1 - v * y * z))
  let Q₂ : ℂ := ((1 - v * w * x * z) * (1 - v * w * y * z) * (1 - v * x * y * z) *
      (1 - w * x * y * z)) /
    ((1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z) * (1 - v * w * x * y * z))
  have hexpL₁ : Complex.exp L₁ = Q₁ :=
    hexp_quot8 (hone_sub hvz) (hone_sub hwz) (hone_sub hwz) (hone_sub hwz)
      (hone_sub hz) (hone_sub hvwz) (hone_sub hvwz) (hone_sub hvwz)
  have hexpL₂ : Complex.exp L₂ = Q₂ :=
    hexp_quot8 (hone_sub hvwxz) (hone_sub hvwxz) (hone_sub hvwxz) (hone_sub hwxyz)
      (hone_sub hwxz) (hone_sub hwxz) (hone_sub hwxz) (hone_sub hvwxyz)
  have himL₁_eq : L₁.im = Real.arctan (12 / 25) + 3 * Real.arctan (16 / 25) +
      Real.arctan (4 / 5) + 3 * Real.arctan (48 / 125) := by
    dsimp [L₁, v, w, x, y, z]
    have h1 : (1 : ℂ) - (-3 / 5 : ℂ) * ((4 / 5 : ℂ) * Complex.I) =
        1 + ((12 / 25 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 : ℂ) - (-4 / 5 : ℂ) * ((4 / 5 : ℂ) * Complex.I) =
        1 + ((16 / 25 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h3 : (1 : ℂ) - ((4 / 5 : ℂ) * Complex.I) =
        1 - ((4 / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h4 : (1 : ℂ) - (-3 / 5 : ℂ) * (-4 / 5 : ℂ) * ((4 / 5 : ℂ) * Complex.I) =
        1 - ((48 / 125 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [h1, h2, h3, h4, im_log_one_add_mul_I, im_log_one_sub_mul_I]
    ring
  have himL₂_eq : L₂.im = 3 * Real.arctan (192 / 625) + Real.arctan (256 / 625) +
      3 * Real.arctan (64 / 125) + Real.arctan (768 / 3125) := by
    dsimp [L₂, v, w, x, y, z]
    have h1 : (1 : ℂ) - (-3 / 5 : ℂ) * (-4 / 5 : ℂ) * (-4 / 5 : ℂ) *
        ((4 / 5 : ℂ) * Complex.I) = 1 + ((192 / 625 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 : ℂ) - (-4 / 5 : ℂ) * (-4 / 5 : ℂ) * (-4 / 5 : ℂ) *
        ((4 / 5 : ℂ) * Complex.I) = 1 + ((256 / 625 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h3 : (1 : ℂ) - (-4 / 5 : ℂ) * (-4 / 5 : ℂ) * ((4 / 5 : ℂ) * Complex.I) =
        1 - ((64 / 125 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h4 : (1 : ℂ) - (-3 / 5 : ℂ) * (-4 / 5 : ℂ) * (-4 / 5 : ℂ) * (-4 / 5 : ℂ) *
        ((4 / 5 : ℂ) * Complex.I) = 1 - ((768 / 3125 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [h1, h2, h3, h4, im_log_one_add_mul_I, im_log_one_sub_mul_I]
    ring
  have himL₁_gt : Real.pi < L₁.im := by
    rw [himL₁_eq]
    have lb1 := Real.div_one_add_sq_lt_arctan (x := 12 / 25) (by norm_num)
    have lb2 := Real.div_one_add_sq_lt_arctan (x := 16 / 25) (by norm_num)
    have lb3 := Real.div_one_add_sq_lt_arctan (x := 4 / 5) (by norm_num)
    have lb4 := Real.div_one_add_sq_lt_arctan (x := 48 / 125) (by norm_num)
    linarith [Real.pi_lt_d2]
  have himL₁_le : L₁.im ≤ 3 * Real.pi := by
    rw [himL₁_eq]
    have ub1 := Real.arctan_lt_self (x := 12 / 25) (by norm_num)
    have ub2 := Real.arctan_lt_self (x := 16 / 25) (by norm_num)
    have ub3 := Real.arctan_lt_self (x := 4 / 5) (by norm_num)
    have ub4 := Real.arctan_lt_self (x := 48 / 125) (by norm_num)
    linarith [Real.pi_gt_three]
  have himL₂_gt : -Real.pi < L₂.im := by
    rw [himL₂_eq]
    have lb1 := Real.div_one_add_sq_lt_arctan (x := 192 / 625) (by norm_num)
    have lb2 := Real.div_one_add_sq_lt_arctan (x := 256 / 625) (by norm_num)
    have lb3 := Real.div_one_add_sq_lt_arctan (x := 64 / 125) (by norm_num)
    have lb4 := Real.div_one_add_sq_lt_arctan (x := 768 / 3125) (by norm_num)
    linarith [Real.pi_gt_three]
  have himL₂_le : L₂.im ≤ Real.pi := by
    rw [himL₂_eq]
    have ub1 := Real.arctan_lt_self (x := 192 / 625) (by norm_num)
    have ub2 := Real.arctan_lt_self (x := 256 / 625) (by norm_num)
    have ub3 := Real.arctan_lt_self (x := 64 / 125) (by norm_num)
    have ub4 := Real.arctan_lt_self (x := 768 / 3125) (by norm_num)
    linarith [Real.pi_gt_d2]
  have hQ₂_pow : Q₂ ^ ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ =
      Complex.exp (L₂ / ((5832 / 625 : ℝ) : ℂ)) := by
    have hQ₂0 : Q₂ ≠ 0 := hexpL₂ ▸ Complex.exp_ne_zero L₂
    have hs5_eq : ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ =
        (1 : ℂ) / ((5832 / 625 : ℝ) : ℂ) := by dsimp [v, w, x, y]; norm_num
    rw [Complex.cpow_def_of_ne_zero hQ₂0, ← hexpL₂, Complex.log_exp himL₂_gt himL₂_le, hs5_eq]
    congr 1; ring
  have hsplit5 : (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
        ((1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 *
          z ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) =
      Complex.exp (L₁ / ((5832 / 625 : ℝ) : ℂ)) * Complex.exp (L₂ / ((5832 / 625 : ℝ) : ℂ)) := by
    rw [tprod_posNonnegStrict5D_eq_split_cpow hv hw hx hy hz]
    have hx_eq : x = w := rfl
    have hy_eq : y = w := rfl
    have hs5_eq : ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ = ((625 / 5832 : ℝ) : ℂ) := by
      dsimp [v, w, x, y]; norm_num
    dsimp only [L₁, L₂]
    rw [hs5_eq, hx_eq, hy_eq, hc_exp hvz, hc_exp hwz, hc_exp hvwxz, hc_exp hwxyz,
      hc_exp hz, hc_exp hvwz, hc_exp hwxz, hc_exp hvwxyz]
    simp only [div_eq_mul_inv, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have hne_core5 := exp_div_ne_cpow_of_im_gt_pi (d := 5832 / 625) hexpL₁ himL₁_gt himL₁_le
    (by norm_num) (by norm_num)
  have h5_ne : (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
        ((1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 *
          z ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) ≠
      Q₁ ^ ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ *
        Q₂ ^ ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ := by
    rw [hsplit5, hQ₂_pow, show ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹ =
      (1 : ℂ) / ((5832 / 625 : ℝ) : ℂ) by dsimp [v, w, x, y]; norm_num]
    intro heq
    exact hne_core5 (mul_right_cancel₀ (Complex.exp_ne_zero _) heq)
  exact ⟨hv, hw, hx, hy, hz, h4_ne, h5_ne⟩

/-- **Principal-branch `Complex.cpow` wraparound counterexamples in `2D`, `3D`, and `4D`
right-hyperpyramid identities (`\eqref{21.02r}`, `\eqref{21.11r}`, `\eqref{21.11r1}`).**
1. **`2D` (`y = 10, z = I/20`)**: `y ≠ 0, 1` and `‖y * z‖ = 1/2 < 1, ‖z / y‖ = 1/200 < 1`, yet the
   unguarded principal `Complex.cpow` expression disagrees with the convergent `RightPyramidAll 1`
   product (`him` fails with imaginary part in `(-3π, -π)`).
2. **`3D` (`x = 8, y = -1, z = I/16`)**: `x, y ≠ 0, 1` and all 4 corner norms are `≤ 1/2 < 1`, yet
   the unguarded principal `Complex.cpow` expression disagrees with the convergent
   `RightPyramidAll 2` product (`him` fails with imaginary part in `(π, 3π)`).
3. **`4D` (`w = 4, x = -1, y = -1, z = I/8`)**: `w, x, y ≠ 0, 1` and all 8 corner norms are
   `≤ 1/2 < 1`, yet the unguarded principal `Complex.cpow` expression disagrees with the convergent
   `RightPyramidAll 3` product (`him` fails with imaginary part in `(-3π, -π)`). -/
theorem errata_right_principal_cpow_2D_3D_4D :
    let y2 : ℂ := 10; let z2 : ℂ := Complex.I / 20
    let x3 : ℂ := 8; let y3 : ℂ := -1; let z3 : ℂ := Complex.I / 16
    let w4 : ℂ := 4; let x4 : ℂ := -1; let y4 : ℂ := -1; let z4 : ℂ := Complex.I / 8
    (y2 ≠ 0 ∧ y2 ≠ 1 ∧ ‖y2 * z2‖ < 1 ∧ ‖z2 / y2‖ < 1 ∧
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
          (1 / (1 - y2 ^ v.1 0 * z2 ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) ≠
        ((1 - y2 * z2) ^ y2 / (1 - z2 / y2)) ^ ((1 : ℂ) / (1 - y2))) ∧
    (x3 ≠ 0 ∧ y3 ≠ 0 ∧ x3 ≠ 1 ∧ y3 ≠ 1 ∧
      ‖x3 * y3 * z3‖ < 1 ∧ ‖x3 * z3 / y3‖ < 1 ∧ ‖y3 * z3 / x3‖ < 1 ∧ ‖z3 / (x3 * y3)‖ < 1 ∧
      (∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
          (1 / (1 - x3 ^ v.1 0 * y3 ^ v.1 1 * z3 ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ))) ≠
        (((1 - x3 * z3 / y3) ^ x3 * (1 - y3 * z3 / x3) ^ y3) /
          ((1 - x3 * y3 * z3) ^ (x3 * y3) * (1 - z3 / (x3 * y3)))) ^
            ((1 : ℂ) / ((1 - x3) * (1 - y3)))) ∧
    (w4 ≠ 0 ∧ x4 ≠ 0 ∧ y4 ≠ 0 ∧ w4 ≠ 1 ∧ x4 ≠ 1 ∧ y4 ≠ 1 ∧
      ‖w4 * x4 * y4 * z4‖ < 1 ∧ ‖w4 * x4 * z4 / y4‖ < 1 ∧ ‖w4 * y4 * z4 / x4‖ < 1 ∧
      ‖w4 * z4 / (x4 * y4)‖ < 1 ∧ ‖x4 * y4 * z4 / w4‖ < 1 ∧ ‖x4 * z4 / (w4 * y4)‖ < 1 ∧
      ‖y4 * z4 / (w4 * x4)‖ < 1 ∧ ‖z4 / (w4 * x4 * y4)‖ < 1 ∧
      (∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
          (1 / (1 - w4 ^ v.1 0 * x4 ^ v.1 1 * y4 ^ v.1 2 * z4 ^ v.1 3)) ^
            ((1 : ℂ) / (v.1 3 : ℂ))) ≠
        (((1 - w4 * x4 * y4 * z4) ^ (w4 * x4 * y4) * (1 - w4 * z4 / (x4 * y4)) ^ w4 *
            (1 - x4 * z4 / (w4 * y4)) ^ x4 * (1 - y4 * z4 / (w4 * x4)) ^ y4) /
          ((1 - w4 * x4 * z4 / y4) ^ (w4 * x4) * (1 - w4 * y4 * z4 / x4) ^ (w4 * y4) *
            (1 - x4 * y4 * z4 / w4) ^ (x4 * y4) * (1 - z4 / (w4 * x4 * y4)))) ^
          ((1 : ℂ) / ((1 - w4) * (1 - x4) * (1 - y4)))) := by
  intro y2 z2 x3 y3 z3 w4 x4 y4 z4
  have hone_sub : ∀ {u : ℂ}, ‖u‖ < 1 → 1 - u ≠ 0 := fun {u} hu h0 ↦ by
    have h1 : (1 : ℂ) = u := sub_eq_zero.mp h0
    rw [← h1, norm_one] at hu; exact lt_irrefl 1 hu
  -- 1. 2D right pyramid
  have hy20 : y2 ≠ 0 := by dsimp [y2]; norm_num
  have hy21 : y2 ≠ 1 := by dsimp [y2]; norm_num
  have hyz2 : ‖y2 * z2‖ < 1 := by
    dsimp [y2, z2]; rw [mul_div_assoc', norm_div, norm_mul, Complex.norm_I]; norm_num
  have hzy2 : ‖z2 / y2‖ < 1 := by
    dsimp [y2, z2]; rw [div_div, norm_div, Complex.norm_I]; norm_num
  have h2d_ne : (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - y2 ^ v.1 0 * z2 ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) ≠
      ((1 - y2 * z2) ^ y2 / (1 - z2 / y2)) ^ ((1 : ℂ) / (1 - y2)) := by
    rw [rightPyramidAll2D_unit_tprod_eq_exp_log hy20 hy21 hyz2 hzy2]
    let L2 : ℂ := y2 * Complex.log (1 - y2 * z2) - Complex.log (1 - z2 / y2)
    have hexp2 : Complex.exp L2 = (1 - y2 * z2) ^ y2 / (1 - z2 / y2) := by
      dsimp [L2]
      rw [Complex.exp_sub, Complex.cpow_def_of_ne_zero (hone_sub hyz2),
        Complex.exp_log (hone_sub hzy2), mul_comm (Complex.log _)]
    have him2 : L2.im = -10 * Real.arctan (1 / 2) + Real.arctan (1 / 200) := by
      dsimp [L2, y2, z2]
      have ha : (1 : ℂ) - (10 : ℂ) * (Complex.I / 20) = 1 - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : (1 : ℂ) - Complex.I / 20 / 10 = 1 - ((1 / 200 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb, show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        im_log_one_sub_mul_I]
      ring
    have hlo2 : -3 * Real.pi < L2.im := by
      rw [him2]
      have ub1 := Real.arctan_lt_self (x := 1 / 2) (by norm_num)
      have lb2 : 0 < Real.arctan (1 / 200) := Real.arctan_pos.mpr (by norm_num)
      linarith [Real.pi_gt_three]
    have hhi2 : L2.im < -Real.pi := by
      rw [him2]
      have lb1 := Real.div_one_add_sq_lt_arctan (x := 1 / 2) (by norm_num)
      have ub2 := Real.arctan_lt_self (x := 1 / 200) (by norm_num)
      linarith [Real.pi_lt_d2]
    rw [show 1 - y2 = ((-9 : ℝ) : ℂ) by dsimp [y2]; norm_num]
    exact exp_div_ne_cpow_of_im_lt_neg_pi (d := -9) hexp2 hlo2 hhi2 (by norm_num) (by norm_num)
  -- 2. 3D right pyramid
  have hx30 : x3 ≠ 0 := by dsimp [x3]; norm_num
  have hy30 : y3 ≠ 0 := by dsimp [y3]; norm_num
  have hx31 : x3 ≠ 1 := by dsimp [x3]; norm_num
  have hy31 : y3 ≠ 1 := by dsimp [y3]; norm_num
  have hc3_1 : ‖x3 * y3 * z3‖ < 1 := by
    dsimp [x3, y3, z3]; rw [norm_mul, norm_mul, norm_div, Complex.norm_I]; norm_num
  have hc3_2 : ‖x3 * z3 / y3‖ < 1 := by
    dsimp [x3, y3, z3]; rw [norm_div, norm_mul, norm_div, Complex.norm_I]; norm_num
  have hc3_3 : ‖y3 * z3 / x3‖ < 1 := by
    dsimp [x3, y3, z3]; rw [norm_div, norm_mul, norm_div, Complex.norm_I]; norm_num
  have hc3_4 : ‖z3 / (x3 * y3)‖ < 1 := by
    dsimp [x3, y3, z3]; rw [norm_div, norm_div, norm_mul, Complex.norm_I]; norm_num
  have h3d_ne : (∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 / (1 - x3 ^ v.1 0 * y3 ^ v.1 1 * z3 ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ))) ≠
      (((1 - x3 * z3 / y3) ^ x3 * (1 - y3 * z3 / x3) ^ y3) /
        ((1 - x3 * y3 * z3) ^ (x3 * y3) * (1 - z3 / (x3 * y3)))) ^
          ((1 : ℂ) / ((1 - x3) * (1 - y3))) := by
    rw [rightPyramidAll3D_unit_tprod_eq_exp_log hx30 hy30 hx31 hy31 hc3_1 hc3_2 hc3_3 hc3_4]
    let L3 : ℂ := x3 * Complex.log (1 - x3 * z3 / y3) + y3 * Complex.log (1 - y3 * z3 / x3) -
      x3 * y3 * Complex.log (1 - x3 * y3 * z3) - Complex.log (1 - z3 / (x3 * y3))
    have hexp3 : Complex.exp L3 =
        ((1 - x3 * z3 / y3) ^ x3 * (1 - y3 * z3 / x3) ^ y3) /
          ((1 - x3 * y3 * z3) ^ (x3 * y3) * (1 - z3 / (x3 * y3))) := by
      dsimp [L3]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
        Complex.cpow_def_of_ne_zero (hone_sub hc3_2),
        Complex.cpow_def_of_ne_zero (hone_sub hc3_3),
        Complex.cpow_def_of_ne_zero (hone_sub hc3_1),
        Complex.exp_log (hone_sub hc3_4)]
      simp only [mul_comm (Complex.log _)]
      field_simp [Complex.exp_ne_zero _, hone_sub hc3_4]
    have him3 : L3.im =
        16 * Real.arctan (1 / 2) - 2 * Real.arctan (1 / 128) := by
      dsimp [L3, x3, y3, z3]
      have ha : (1 : ℂ) - 8 * (Complex.I / 16) / (-1) = 1 + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : (1 : ℂ) - (-1) * (Complex.I / 16) / 8 = 1 + ((1 / 128 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hc : (1 : ℂ) - 8 * (-1) * (Complex.I / 16) = 1 + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hd : (1 : ℂ) - Complex.I / 16 / (8 * (-1)) = 1 + ((1 / 128 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb, hc, hd, show (8 : ℂ) * (-1 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num,
        show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        im_log_one_add_mul_I]
      ring
    have hlo3 : Real.pi < L3.im := by
      rw [him3]
      have lb1 := Real.div_one_add_sq_lt_arctan (x := 1 / 2) (by norm_num)
      have ub2 := Real.arctan_lt_self (x := 1 / 128) (by norm_num)
      linarith [Real.pi_lt_d2]
    have hhi3 : L3.im ≤ 3 * Real.pi := by
      rw [him3]
      have ub1 := Real.arctan_lt_self (x := 1 / 2) (by norm_num)
      have lb2 : 0 < Real.arctan (1 / 128) := Real.arctan_pos.mpr (by norm_num)
      linarith [Real.pi_gt_three]
    rw [show (1 - x3) * (1 - y3) = ((-14 : ℝ) : ℂ) by dsimp [x3, y3]; norm_num]
    exact exp_div_ne_cpow_of_im_gt_pi (d := -14) hexp3 hlo3 hhi3 (by norm_num) (by norm_num)
  -- 3. 4D right pyramid
  have hw40 : w4 ≠ 0 := by dsimp [w4]; norm_num
  have hx40 : x4 ≠ 0 := by dsimp [x4]; norm_num
  have hy40 : y4 ≠ 0 := by dsimp [y4]; norm_num
  have hw41 : w4 ≠ 1 := by dsimp [w4]; norm_num
  have hx41 : x4 ≠ 1 := by dsimp [x4]; norm_num
  have hy41 : y4 ≠ 1 := by dsimp [y4]; norm_num
  have hc4_1 : ‖w4 * x4 * y4 * z4‖ < 1 := by
    dsimp [w4, x4, y4, z4]
    rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_I]; norm_num
  have hc4_2 : ‖w4 * x4 * z4 / y4‖ < 1 := by
    dsimp [w4, x4, y4, z4]
    rw [norm_div, norm_mul, norm_mul, norm_div, Complex.norm_I]; norm_num
  have hc4_3 : ‖w4 * y4 * z4 / x4‖ < 1 := hc4_2
  have hc4_4 : ‖w4 * z4 / (x4 * y4)‖ < 1 := by
    dsimp [w4, x4, y4, z4]; rw [norm_div, norm_mul, norm_div, norm_mul, Complex.norm_I]
    norm_num
  have hc4_5 : ‖x4 * y4 * z4 / w4‖ < 1 := by
    dsimp [w4, x4, y4, z4]
    rw [norm_div, norm_mul, norm_mul, norm_div, Complex.norm_I]; norm_num
  have hc4_6 : ‖x4 * z4 / (w4 * y4)‖ < 1 := by
    dsimp [w4, x4, y4, z4]; rw [norm_div, norm_mul, norm_div, norm_mul, Complex.norm_I]
    norm_num
  have hc4_7 : ‖y4 * z4 / (w4 * x4)‖ < 1 := hc4_6
  have hc4_8 : ‖z4 / (w4 * x4 * y4)‖ < 1 := by
    dsimp [w4, x4, y4, z4]; rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_I]; norm_num
  have h4d_ne : (∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 / (1 - w4 ^ v.1 0 * x4 ^ v.1 1 * y4 ^ v.1 2 * z4 ^ v.1 3)) ^
          ((1 : ℂ) / (v.1 3 : ℂ))) ≠
      (((1 - w4 * x4 * y4 * z4) ^ (w4 * x4 * y4) * (1 - w4 * z4 / (x4 * y4)) ^ w4 *
          (1 - x4 * z4 / (w4 * y4)) ^ x4 * (1 - y4 * z4 / (w4 * x4)) ^ y4) /
        ((1 - w4 * x4 * z4 / y4) ^ (w4 * x4) * (1 - w4 * y4 * z4 / x4) ^ (w4 * y4) *
          (1 - x4 * y4 * z4 / w4) ^ (x4 * y4) * (1 - z4 / (w4 * x4 * y4)))) ^
        ((1 : ℂ) / ((1 - w4) * (1 - x4) * (1 - y4))) := by
    rw [rightPyramidAll4D_unit_tprod_eq_exp_log hw40 hx40 hy40 hw41 hx41 hy41
      hc4_1 hc4_2 hc4_3 hc4_4 hc4_5 hc4_6 hc4_7 hc4_8]
    let L4 : ℂ := rightAll4DLogNumer w4 x4 y4 z4
    have hexp4 : Complex.exp L4 =
        ((1 - w4 * x4 * y4 * z4) ^ (w4 * x4 * y4) * (1 - w4 * z4 / (x4 * y4)) ^ w4 *
          (1 - x4 * z4 / (w4 * y4)) ^ x4 * (1 - y4 * z4 / (w4 * x4)) ^ y4) /
          ((1 - w4 * x4 * z4 / y4) ^ (w4 * x4) * (1 - w4 * y4 * z4 / x4) ^ (w4 * y4) *
            (1 - x4 * y4 * z4 / w4) ^ (x4 * y4) * (1 - z4 / (w4 * x4 * y4))) := by
      dsimp only [L4]
      have hgen : ∀ (w x y z : ℂ),
          1 - w * x * y * z ≠ 0 → 1 - w * z / (x * y) ≠ 0 → 1 - x * z / (w * y) ≠ 0 →
          1 - y * z / (w * x) ≠ 0 → 1 - w * x * z / y ≠ 0 → 1 - w * y * z / x ≠ 0 →
          1 - x * y * z / w ≠ 0 → 1 - z / (w * x * y) ≠ 0 →
          Complex.exp (rightAll4DLogNumer w x y z) =
            ((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
              (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
            ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
              (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y))) := by
        intro w x y z h1 h2 h3 h4 h5 h6 h7 h8
        rw [rightAll4DLogNumer_def, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub,
          Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
          Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
          Complex.cpow_def_of_ne_zero h3, Complex.cpow_def_of_ne_zero h4,
          Complex.cpow_def_of_ne_zero h5, Complex.cpow_def_of_ne_zero h6,
          Complex.cpow_def_of_ne_zero h7, Complex.exp_log h8]
        simp only [mul_comm (Complex.log _)]
        field_simp [Complex.exp_ne_zero _, h8]
      exact hgen w4 x4 y4 z4 (hone_sub hc4_1) (hone_sub hc4_4) (hone_sub hc4_6) (hone_sub hc4_7)
        (hone_sub hc4_2) (hone_sub hc4_3) (hone_sub hc4_5) (hone_sub hc4_8)
    have him4 : L4.im = -16 * Real.arctan (1 / 2) + 4 * Real.arctan (1 / 32) := by
      dsimp [L4]
      rw [rightAll4DLogNumer_def]
      dsimp [w4, x4, y4, z4]
      have ha1 : (1 : ℂ) - 4 * (-1) * (-1) * (Complex.I / 8) =
          1 - ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha2 : (1 : ℂ) - 4 * (Complex.I / 8) / ((-1) * (-1)) =
          1 - ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha3 : (1 : ℂ) - (-1) * (Complex.I / 8) / (4 * (-1)) =
          1 - ((1 / 32 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha4 : (1 : ℂ) - 4 * (-1) * (Complex.I / 8) / (-1) =
          1 - ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha5 : (1 : ℂ) - (-1) * (-1) * (Complex.I / 8) / 4 =
          1 - ((1 / 32 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha6 : (1 : ℂ) - Complex.I / 8 / (4 * (-1) * (-1)) =
          1 - ((1 / 32 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, ha6,
        show (4 : ℂ) * (-1 : ℂ) * (-1 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        show (4 : ℂ) * (-1 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num,
        show (-1 : ℂ) * (-1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        im_log_one_sub_mul_I]
      ring
    have hlo4 : -3 * Real.pi < L4.im := by
      rw [him4]
      have ub1 := Real.arctan_lt_self (x := 1 / 2) (by norm_num)
      have lb2 : 0 < Real.arctan (1 / 32) := Real.arctan_pos.mpr (by norm_num)
      linarith [Real.pi_gt_three]
    have hhi4 : L4.im < -Real.pi := by
      rw [him4]
      have lb1 := Real.div_one_add_sq_lt_arctan (x := 1 / 2) (by norm_num)
      have ub2 := Real.arctan_lt_self (x := 1 / 32) (by norm_num)
      linarith [Real.pi_lt_d2]
    rw [show (1 - w4) * (1 - x4) * (1 - y4) = ((-12 : ℝ) : ℂ) by dsimp [w4, x4, y4]; norm_num]
    exact exp_div_ne_cpow_of_im_lt_neg_pi (d := -12) hexp4 hlo4 hhi4 (by norm_num) (by norm_num)
  exact ⟨⟨hy20, hy21, hyz2, hzy2, h2d_ne⟩,
    ⟨hx30, hy30, hx31, hy31, hc3_1, hc3_2, hc3_3, hc3_4, h3d_ne⟩,
    ⟨hw40, hx40, hy40, hw41, hx41, hy41, hc4_1, hc4_2, hc4_3, hc4_4, hc4_5, hc4_6, hc4_7, hc4_8,
      h4d_ne⟩⟩

end PrincipalBranchCounterexamples

end Papers.arxiv_2309_16094
