/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.FirstOrderPerturbation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# First-Order Example, Omitted-Term Counterexamples, and Non-Vacuity Witness

Formalizes Example `\label{ex1}` (`lines 2100-2125`) of Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Section 4), together with concrete
counterexamples for Erratum 3a (`\rho = 1` omitted Riccati derivative `P_1`) and Erratum 3b
(unhatted `B_{\rho-1,1}^{(\rho-1,\rho)}` factor in `line 1951`), and a multi-block `k = 2` joint
intended-domain non-vacuity witness for `theorem_first_order_perturbation_ge_two`, all proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12219.example_1_rank_deficient_truncations`: `4 × 4` companion matrix with
  full-rank `H(t)` and rank-deficient truncations `H_0` (`rank 1`) and `H_0 + t^{1/4} H_1`
  (`rank 2`).
* `Papers.arxiv_2311_12219.erratum_3a_rho_one_omitted_riccati_counterexample`: `2 × 2` (`k = 1`,
  `\rho_{\mathrm{paper}} = 1`) counterexample disproving the unamended `\rho = 1` expansion
  without `P_1` while verifying the repaired expansion.
* `Papers.arxiv_2311_12219.erratum_3b_unhatted_B_delta11_counterexample`: `6 × 6` (`k = 3`,
  `\rho_{\mathrm{paper}} = 2`) counterexample where `B_{0,0}^{(0,1)} = 0`,
  `\wh B_{0,0}^{(0,1)} \ne 0`, and `B_{1,0}^{(1,0)} \ne 0`, disproving the unhatted `line 1951`
  `\Delta_{11}` formula while verifying the repaired formula.
* `Papers.arxiv_2311_12219.witness_intended_domain_nonvacuity`: concrete `k = 2`, `s = ![1, 1]`,
  `mc = Fin 1`, `\rho = 1` (`n` of dimension `4`) witness jointly instantiating all hypotheses of
  `theorem_first_order_perturbation_ge_two` with nontrivial `H_1`, `\Delta_{11}`, and `P_1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`, Section 4):
* `\label{ex1}` (`lines 2100-2125`): `example_1_rank_deficient_truncations`.
* `lines 2046-2082` (`\rho = 1`): `erratum_3a_rho_one_omitted_riccati_counterexample`.
* `line 1951`: `erratum_3b_unhatted_B_delta11_counterexample`.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter Topology Asymptotics
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Private real/complex fractional-power and asymptotic helpers -/

private lemma cpow_div_eq_rpow {t : ℝ} (ht : 0 ≤ t) (N d : ℕ) :
    (t : ℂ) ^ (((N : ℕ) : ℂ) / ((d : ℕ) : ℂ)) = ((t ^ ((N : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
  have hcast : (((N : ℕ) : ℂ) / ((d : ℕ) : ℂ)) = ((((N : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_cpow ht]

private lemma cpow_one_div_eq_rpow_inv {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (t : ℂ) ^ ((1 : ℂ) / (d : ℂ)) = ((t ^ ((d : ℝ)⁻¹) : ℝ) : ℂ) := by
  simpa [one_div] using cpow_div_eq_rpow ht 1 d

private lemma cpow_one_div_four_pow {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) ^ ((1 : ℂ) / 4)) ^ 4 = (t : ℂ) := by
  have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  rw [h4, cpow_one_div_eq_rpow_inv ht 4, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht]
  norm_num

private lemma cpow_one_div_two_sq {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 = (t : ℂ) := by
  have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [h2, cpow_one_div_eq_rpow_inv ht 2, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht]
  norm_num

private lemma cpow_one_div_four_ne_zero {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ ((1 : ℂ) / 4) ≠ 0 := by
  have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  rw [h4, cpow_one_div_eq_rpow_inv ht.le 4]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'

private lemma not_isBigO_rpow_lt {a b : ℝ} (hab : a < b) :
    ¬ (fun t : ℝ ↦ (t : ℂ) ^ (a : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ (b : ℂ) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  let δ : ℝ := (2 * C') ^ (-(b - a)⁻¹)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨t, ⟨ht0, htδ⟩, hbd⟩ := (hIoo.and hC).exists
  have hna : ‖(t : ℂ) ^ (a : ℂ)‖ = t ^ a := by
    rw [← Complex.ofReal_cpow ht0.le a, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le a)]
  have hnb : ‖(t : ℂ) ^ (b : ℂ)‖ = t ^ b := by
    rw [← Complex.ofReal_cpow ht0.le b, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le b)]
  rw [hna, hnb] at hbd
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
  have hle1 : t ^ a ≤ C' * t ^ b :=
    hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg ht0.le b))
  have htb : t ^ b = t ^ a * t ^ (b - a) := by
    rw [← Real.rpow_add ht0, add_sub_cancel]
  rw [htb, mul_left_comm] at hle1
  have hle2 : 1 ≤ C' * t ^ (b - a) := by
    nlinarith
  have hlt1 : t ^ (b - a) < δ ^ (b - a) :=
    Real.rpow_lt_rpow ht0.le htδ hba
  have hδp : δ ^ (b - a) = (2 * C')⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hba.ne', Real.rpow_neg_one]
  have hlt2 : C' * t ^ (b - a) < 1 / 2 := by
    calc C' * t ^ (b - a) < C' * (2 * C')⁻¹ := mul_lt_mul_of_pos_left (hδp ▸ hlt1) hC'
      _ = 1 / 2 := by field_simp [hC'.ne']
  linarith

/-! ### 2. Example 1 (`\label{ex1}`, `lines 2100-2125`) -/

/-- **Example 1** (`\label{ex1}`, `lines 2100-2125`): for the `4 × 4` Jordan companion perturbation
`A + t D` with `z(t) = t^{1/4}`, the invariant basis `H(t)` spanning three `t^{1/4}`-eigendirections
has full column rank `3` for every `t > 0`, whereas both `H_0` (`rank 1`) and `H_0 + z(t) H_1`
(`rank 2`) are rank deficient, while `H(t) - (H_0 + z(t) H_1) = O(t^{2/4})`. -/
theorem example_1_rank_deficient_truncations :
    let A : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let D : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / 4)
    let lam : Fin 3 → ℝ → ℂ := ![fun t ↦ z t, fun t ↦ Complex.I * z t, fun t ↦ -z t]
    let H : ℝ → Matrix (Fin 4) (Fin 3) ℂ := fun t ↦ Matrix.of fun i j ↦ (lam j t) ^ i.1
    let H₀ : Matrix (Fin 4) (Fin 3) ℂ := !![1, 1, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0]
    let H₁ : Matrix (Fin 4) (Fin 3) ℂ := !![0, 0, 0; 1, Complex.I, -1; 0, 0, 0; 0, 0, 0]
    (∀ t : ℝ, 0 < t →
      (A + (t : ℂ) • D) * H t = H t * Matrix.diagonal (fun j ↦ lam j t) ∧
      (H t).rank = 3 ∧
      (H₀ + z t • H₁).rank = 2 ∧
      (H₀ + z t • H₁).rank < 3) ∧
    H₀.rank = 1 ∧ H₀.rank < 3 ∧
    ((fun t : ℝ ↦ H t - (H₀ + z t • H₁)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) / 4)) := by
  intro A D z lam H H₀ H₁
  have hH0_rk : H₀.rank = 1 := by
    let C₁ : Matrix (Fin 4) (Fin 1) ℂ := !![1; 0; 0; 0]
    let R₁ : Matrix (Fin 1) (Fin 3) ℂ := !![1, 1, 1]
    have hfac : H₀ = C₁ * R₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, C₁, R₁]
    have hle : H₀.rank ≤ 1 :=
      (hfac ▸ rank_mul_le_left C₁ R₁).trans (by simpa using C₁.rank_le_card_width)
    have hge : 1 ≤ H₀.rank := by
      let L₁ : Matrix (Fin 1) (Fin 4) ℂ := !![1, 0, 0, 0]
      let E₁ : Matrix (Fin 3) (Fin 1) ℂ := !![1; 0; 0]
      have h1 : L₁ * H₀ * E₁ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp [L₁, H₀, E₁]
      calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := by simp
        _ = (L₁ * (H₀ * E₁)).rank := by rw [← Matrix.mul_assoc, h1]
        _ ≤ (H₀ * E₁).rank := rank_mul_le_right _ _
        _ ≤ H₀.rank := rank_mul_le_left _ _
    omega
  refine ⟨fun t ht ↦ ?_, hH0_rk, by omega, ?_⟩
  · have hpow4 : (z t) ^ 4 = (t : ℂ) := cpow_one_div_four_pow ht.le
    have hlam4 : ∀ j : Fin 3, (lam j t) ^ 4 = (t : ℂ) := fun j ↦ by
      fin_cases j
      · simpa [lam] using hpow4
      · calc (Complex.I * z t) ^ 4 = (Complex.I ^ 2) ^ 2 * (z t) ^ 4 := by ring
          _ = (t : ℂ) := by rw [Complex.I_sq]; norm_num; exact hpow4
      · calc (-z t) ^ 4 = (z t) ^ 4 := by ring
          _ = (t : ℂ) := hpow4
    have hinv : (A + (t : ℂ) • D) * H t = H t * Matrix.diagonal (fun j ↦ lam j t) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      fin_cases i
      · simp [A, D, H, Fin.sum_univ_four]
      · simp [A, D, H, Fin.sum_univ_four]; ring
      · simp [A, D, H, Fin.sum_univ_four]; ring
      · have hmul3 : ((A + (t : ℂ) • D) * H t) 3 j = (t : ℂ) * 1 := by
          rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [A, D, H]
        have hrhs : H t 3 j * lam j t = (t : ℂ) := by
          calc H t 3 j * lam j t = lam j t ^ 4 := by simp [H]; ring
            _ = (t : ℂ) := hlam4 j
        exact (hmul3.trans (mul_one _)).trans hrhs.symm
    have hz_ne : z t ≠ 0 := cpow_one_div_four_ne_zero ht
    have hH_rk : (H t).rank = 3 := by
      let Vinv : Matrix (Fin 3) (Fin 4) ℂ :=
        !![(1 - Complex.I) / 4, (1 / 2) * (z t)⁻¹, ((1 + Complex.I) / 4) * ((z t)⁻¹) ^ 2, 0;
           1 / 2, 0, -(1 / 2) * ((z t)⁻¹) ^ 2, 0;
           (1 + Complex.I) / 4, -(1 / 2) * (z t)⁻¹, ((1 - Complex.I) / 4) * ((z t)⁻¹) ^ 2, 0]
      have hL : Vinv * H t = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;>
          simp [Vinv, H, lam, pow_zero, show (3 : ℕ) = 2 + 1 from rfl, pow_succ] <;>
          field_simp [hz_ne] <;>
          (try rw [Complex.I_sq]) <;>
          ring
      refine le_antisymm (rank_le_card_width _) ?_
      calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℂ).rank := by simp
        _ = (Vinv * H t).rank := by rw [hL]
        _ ≤ (H t).rank := rank_mul_le_right Vinv (H t)
    have hH01_rk : (H₀ + z t • H₁).rank = 2 := by
      let C₂ : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, z t; 0, 0; 0, 0]
      let R₂ : Matrix (Fin 2) (Fin 3) ℂ := !![1, 1, 1; 1, Complex.I, -1]
      have hfac : H₀ + z t • H₁ = C₂ * R₂ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, H₁, C₂, R₂]
      have hle : (H₀ + z t • H₁).rank ≤ 2 :=
        (hfac ▸ rank_mul_le_left C₂ R₂).trans (by simpa using C₂.rank_le_card_width)
      have hge : 2 ≤ (H₀ + z t • H₁).rank := by
        let L₂ : Matrix (Fin 2) (Fin 4) ℂ := !![1, 0, 0, 0; 0, (z t)⁻¹, 0, 0]
        let E₂ : Matrix (Fin 3) (Fin 2) ℂ :=
          !![-Complex.I / (1 - Complex.I), 1 / (1 - Complex.I);
             1 / (1 - Complex.I), -1 / (1 - Complex.I);
             0, 0]
        have h1I : (1 - Complex.I : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this
        have hprod : L₂ * (H₀ + z t • H₁) * E₂ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [L₂, H₀, H₁, E₂] <;>
            field_simp [hz_ne, h1I] <;>
            ring
        calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
          _ = (L₂ * ((H₀ + z t • H₁) * E₂)).rank := by rw [← Matrix.mul_assoc, hprod]
          _ ≤ ((H₀ + z t • H₁) * E₂).rank := rank_mul_le_right _ _
          _ ≤ (H₀ + z t • H₁).rank := rank_mul_le_left _ _
      omega
    exact ⟨hinv, hH_rk, hH01_rk, by omega⟩
  · rw [Matrix.isBigO_iff_entrywise]
    intro i j
    have hdiff : ∀ t : ℝ, (H t - (H₀ + z t • H₁)) i j =
        if i.1 < 2 then 0 else (lam j t) ^ i.1 := fun t ↦ by
      fin_cases i <;> fin_cases j <;> simp [H, H₀, H₁, lam]; ring
    simp_rw [hdiff]
    fin_cases i
    · simp only [Nat.zero_lt_succ, ↓reduceIte, isBigO_zero]
    · simp only [Nat.one_lt_ofNat, ↓reduceIte, isBigO_zero]
    · have hnorm2 : ∀ t : ℝ, 0 < t →
          ‖(lam j t) ^ (2 : ℕ)‖ = ‖(t : ℂ) ^ ((2 : ℂ) / 4)‖ := fun t ht ↦ by
        have h24 : ((2 : ℂ) / 4) = ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) := by norm_num
        have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
        have heq : ‖lam j t‖ = ‖(t : ℂ) ^ ((1 : ℂ) / 4)‖ := by
          fin_cases j <;> simp [lam, z]
        rw [norm_pow, heq, h24, cpow_div_eq_rpow ht.le 2 4, h4, cpow_one_div_eq_rpow_inv ht.le 4,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
          ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        norm_num
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [hnorm2 t ht]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      filter_upwards [hlt1] with t ⟨ht0, ht1⟩
      simp only [show ¬ (3 < 2) by decide, ↓reduceIte]
      have heq : ‖lam j t‖ = ‖(t : ℂ) ^ ((1 : ℂ) / 4)‖ := by
        fin_cases j <;> simp [lam, z]
      have h24 : ((2 : ℂ) / 4) = ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) := by norm_num
      have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
      rw [norm_pow, heq, h24, cpow_div_eq_rpow ht0.le 2 4, h4, cpow_one_div_eq_rpow_inv ht0.le 4,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, one_mul]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by norm_num)

/-- Common hypothesis bundle from `theorem_first_order_perturbation_ge_two` and
`theorem_first_order_perturbation_rho_one`. -/
def FirstOrderSetupCommon {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc]
    [DecidableEq mc] {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (A₂₂ : Matrix mc mc ℂ)
    (A D : Matrix n n ℂ) (ρ : Fin k) {m : ℕ}
    (Φ₀ : Matrix (HatIdx2 s ρ) (Fin m) ℂ) (Ω : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Function.Bijective (fromCols Ξ Ξc).toLin' ∧
    A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ ∧
    (0 : ℂ) ∉ spectrum ℂ A₂₂ ∧
    IsUnit (jordanW Ξ Ξc D ρ) ∧
    IsUnit (jordanWSucc Ξ Ξc D ρ) ∧
    Φ₀.rank = Fintype.card (Fin m) ∧
    hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω ∧
    IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly)

private lemma hatV22_two_rank_one_inv_coprime {n mc : Type*} [Fintype n] [DecidableEq n]
    [Fintype mc] [DecidableEq mc] {k : ℕ} (s : Fin k → ℕ)
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (hρ : ρ.1 = 1) (hsρ : s ρ = 1)
    (hhatV22 : hatV22 Ξ Ξc D ρ =
      Matrix.of (fun (p q : HatIdx2 s ρ) ↦ if p.sub ≠ q.sub then (1 : ℂ) else 0)) :
    let Φ₀ : Matrix (HatIdx2 s ρ) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := 1
    Φ₀.rank = Fintype.card (Fin 1) ∧
      hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω ∧
      IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly) := by
  intro Φ₀ Ω
  have hΦ₀_rk : Φ₀.rank = Fintype.card (Fin 1) := by
    refine le_antisymm Φ₀.rank_le_card_width ?_
    let L₀ : Matrix (Fin 1) (HatIdx2 s ρ) ℂ :=
      Matrix.of fun _ p ↦ if p.sub.1 = 0 then 1 else 0
    have h1 : L₀ * Φ₀ = 1 := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply,
        Finset.sum_eq_single_of_mem ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ (Finset.mem_univ _)]
      · simp [L₀, Φ₀]
      · rintro ⟨lx, ux⟩ _ hx
        have hxs : lx.1 = 0 ∨ lx.1 = 1 := by have := lx.isLt; omega
        have hxr : ux = ⟨0, by omega⟩ := Fin.ext (by have := ux.isLt; omega)
        rcases hxs with h0 | h1
        · exact absurd (HatIdx2.ext (Fin.ext h0) hxr) hx
        · have hlx : lx.1 ≠ 0 := by omega
          simp only [L₀, Matrix.of_apply, hlx, ↓reduceIte, zero_mul]
    calc Fintype.card (Fin 1) = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := by simp
      _ = (L₀ * Φ₀).rank := by rw [h1]
      _ ≤ Φ₀.rank := rank_mul_le_right L₀ Φ₀
  have hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω := by
    ext p j; fin_cases j
    rw [Matrix.mul_apply, hhatV22, Matrix.mul_one]
    rcases p with ⟨lp, up⟩
    have hp01 : lp.1 = 0 ∨ lp.1 = 1 := by have := lp.isLt; omega
    let q0 : HatIdx2 s ρ := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
    let q1 : HatIdx2 s ρ := ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩
    have hq01 : q0 ≠ q1 := fun h ↦ by
      have := congrArg (fun x : HatIdx2 s ρ ↦ x.sub.1) h; simp [q0, q1] at this
    rw [Finset.sum_eq_add q0 q1 hq01]
    · rcases hp01 with h0 | h1
      · simp [Φ₀, q0, q1, Fin.ext_iff, h0]
      · simp [Φ₀, q0, q1, Fin.ext_iff, h1]
    · rintro ⟨lx, ux⟩ _ hx
      have hxs : lx.1 = 0 ∨ lx.1 = 1 := by have := lx.isLt; omega
      have hxr : ux = ⟨0, by omega⟩ := Fin.ext (by have := ux.isLt; omega)
      rcases hxs with h0 | h1
      · exact absurd (HatIdx2.ext (Fin.ext h0) hxr) hx.1
      · exact absurd (HatIdx2.ext (Fin.ext h1) hxr) hx.2
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  let e2 : HatIdx2 s ρ ≃ Fin 2 :=
    { toFun := fun p ↦ ⟨p.sub.1, by have := p.sub.isLt; omega⟩
      invFun := fun i ↦ ⟨⟨i.1, by have := i.isLt; omega⟩, ⟨0, by omega⟩⟩
      left_inv := fun p ↦ HatIdx2.ext (Fin.ext rfl)
        (Fin.ext (by have := p.rep.isLt; omega))
      right_inv := fun i ↦ Fin.ext rfl }
  have hchar2 : (hatV22 Ξ Ξc D ρ).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [← Matrix.charpoly_reindex e2]
    have hsub : Matrix.reindex e2 e2 (hatV22 Ξ Ξc D ρ) = !![0, 1; 1, 0] := by
      ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply, hhatV22]
      fin_cases i <;> fin_cases j <;> simp [e2]
    rw [hsub, Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, sub_eq_add_neg]
  have hcharΩ : Ω.charpoly = Polynomial.X - 1 := by
    rw [show Ω = (1 : Matrix (Fin 1) (Fin 1) ℂ) from rfl, Matrix.charpoly_one, Fintype.card_fin,
      pow_one]
  have hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly) := by
    rw [hchar2, hcharΩ]
    have hdiv : (Polynomial.X ^ 2 - 1 : ℂ[X]) /ₘ (Polynomial.X - 1) = Polynomial.X + 1 := by
      have hmon : (Polynomial.X - (1 : ℂ[X])).Monic := Polynomial.monic_X_sub_C 1
      have hmul : (Polynomial.X - (1 : ℂ[X])) * ((Polynomial.X ^ 2 - 1) /ₘ (Polynomial.X - 1)) =
          (Polynomial.X - 1) * (Polynomial.X + 1) := by
        have hmod :=
          Polynomial.modByMonic_add_div (Polynomial.X ^ 2 - (1 : ℂ[X])) (Polynomial.X - 1)
        have hrem : (Polynomial.X ^ 2 - (1 : ℂ[X])) %ₘ (Polynomial.X - 1) = 0 := by
          rw [show (Polynomial.X ^ 2 - (1 : ℂ[X])) = (Polynomial.X - 1) * (Polynomial.X + 1) by
            ring]
          exact Polynomial.self_mul_modByMonic hmon
        rw [hrem, zero_add] at hmod
        rw [hmod]; ring
      exact mul_left_cancel₀ hmon.ne_zero hmul
    rw [hdiv]
    refine ⟨Polynomial.C (-(1 / 2 : ℂ)), Polynomial.C (1 / 2 : ℂ), ?_⟩
    calc Polynomial.C (-(1 / 2 : ℂ)) * (Polynomial.X - 1) +
          Polynomial.C (1 / 2 : ℂ) * (Polynomial.X + 1)
        = (Polynomial.C (-(1 / 2 : ℂ)) + Polynomial.C (1 / 2 : ℂ)) * Polynomial.X +
          (Polynomial.C (1 / 2 : ℂ) - Polynomial.C (-(1 / 2 : ℂ))) := by ring
      _ = Polynomial.C (-(1 / 2 : ℂ) + 1 / 2) * Polynomial.X +
          Polynomial.C (1 / 2 - -(1 / 2 : ℂ)) := by simp only [map_add, map_sub]
      _ = 1 := by norm_num
  exact ⟨hΦ₀_rk, hΦ₀_inv, hCop⟩

private lemma mul_wtQ1_Q1_eq_half_one {kk : ℕ} {s : Fin kk → ℕ} {ρ : Fin kk} (hρ : ρ.1 = 1)
    {M : Matrix (Fin 1) (Fin 1) ℂ} {wtQ₁ : Matrix (Fin 1) (Fin (s ρ)) ℂ}
    {Q₁ : Matrix (Fin (s ρ)) (Fin 1) ℂ}
    (hΦ₀_eq : (Matrix.of (fun (_ : HatIdx2 s ρ) (_ : Fin 1) ↦ (1 : ℂ))) =
      jordanCompanionBasis s ρ Q₁ (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (hΨ₀Φ₀ : jordanCompanionDual s ρ M 1 wtQ₁ *
      (Matrix.of (fun (_ : HatIdx2 s ρ) (_ : Fin 1) ↦ (1 : ℂ))) = 1) :
    M * wtQ₁ * Q₁ = (1 / 2 : ℂ) • 1 := by
  have hsum_eq : (∑ j : Fin (ρ.1 + 1),
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ (ρ.1 - j.1) * wtQ₁ * Q₁ *
        (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ j.1) = (2 : ℂ) • (wtQ₁ * Q₁) := by
    have hterm : ∀ j : Fin (ρ.1 + 1),
        (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ (ρ.1 - j.1) * wtQ₁ * Q₁ *
          (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ j.1 = wtQ₁ * Q₁ := fun j ↦ by simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hρ]
    ext i j; simp
  have hmul_id : M * ((2 : ℂ) • (wtQ₁ * Q₁)) = 1 := by
    have hmul : jordanCompanionDual s ρ M 1 wtQ₁ *
          (Matrix.of (fun (_ : HatIdx2 s ρ) (_ : Fin 1) ↦ (1 : ℂ))) =
        M * ∑ j : Fin (ρ.1 + 1),
          (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ (ρ.1 - j.1) * wtQ₁ * Q₁ *
            (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ j.1 := by
      rw [hΦ₀_eq]; exact jordanCompanionDual_mul_companionBasis ..
    rw [hΨ₀Φ₀, hsum_eq] at hmul
    exact hmul.symm
  have h2 : (2 : ℂ) • (M * wtQ₁ * Q₁) = 1 := by
    simpa [Matrix.mul_smul, Matrix.mul_assoc] using hmul_id
  calc M * wtQ₁ * Q₁ = ((1 / 2 : ℂ) * 2) • (M * wtQ₁ * Q₁) := by norm_num
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • (M * wtQ₁ * Q₁)) := (smul_smul _ _ _).symm
    _ = (1 / 2 : ℂ) • 1 := by rw [h2]

/-! ### 3. Erratum 3a (`\rho_{\mathrm{paper}} = 1` omitted Riccati derivative `P_1`) -/

/-- **Erratum 3a counterexample** (`\rho_{\mathrm{paper}} = 1`, `k = 1, s = ![1], mc = Fin 1`,
`ρ = 0`): for `A = diag(0, 1)` and `D = [[1, 1], [1, 0]]`, all hypotheses of
`theorem_first_order_perturbation_rho_one` hold with `\Phi_0 = 1, \Omega = 1`. Omitting the `O(t)`
Riccati derivative `P_1` from the Section 4 first-order expansion yields `H_1^{\mathrm{unam}} = 0`
and `\Delta_{11}^{\mathrm{unam}} = 0`, whose residual `[0; t]` is not `O(t^2)`, whereas the
repaired theorem gives `P_1 = -1`, `H_1 = [0; -1]`, and `\Delta_{11} = -1` with `O(t^2)` residual.
-/
theorem erratum_3a_rho_one_omitted_riccati_counterexample :
    let s : Fin 1 → ℕ := ![1]
    let Ξ : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s) ℂ := fromRows 1 0
    let Ξc : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks (jordanNilp s) 0 0 A₂₂
    let D₁₂ : Matrix (JordanIdx s) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let D₂₁ : Matrix (Fin 1) (JordanIdx s) ℂ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ := fromBlocks 1 D₁₂ D₂₁ 0
    let ρ : Fin 1 := 0
    let Φ₀ : Matrix (HatIdx2 s ρ) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Q₁ : Matrix (Fin (s ρ)) (Fin 1) ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    let H₀ : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := jordanFirstOrderH0 Ξ Ξc D ρ Q₁
    let wtX'_unam : Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ :=
      deriv (fun z ↦ jordanWtX Ξ Ξc D ρ 0 0 z) 0
    let H₁_unam : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := Ξ * (wtX'_unam * Φ₀)
    let Ψ₀_unam : Matrix (Fin 1) (HatIdx2 s ρ) ℂ := Matrix.of fun _ _ ↦ 1
    let Δ₁₁_unam : Matrix (Fin 1) (Fin 1) ℂ :=
      Ψ₀_unam * (hatEV22 Ξ Ξc D 0 ρ + hatV23 Ξ Ξc D ρ * (0 : Matrix _ _ ℂ)) * Φ₀
    FirstOrderSetupCommon Ξ Ξc A₂₂ A D ρ Φ₀ Ω ∧
      H₀ = fromRows (Matrix.of fun _ _ ↦ 1) 0 ∧
      H₁_unam = 0 ∧
      Δ₁₁_unam = 0 ∧
      (∀ t : ℝ, (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_unam) -
          (H₀ + (t : ℂ) • H₁_unam) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁_unam) =
        fromRows 0 ((t : ℂ) • 1)) ∧
      (¬ ((fun t : ℝ ↦ (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_unam) -
          (H₀ + (t : ℂ) • H₁_unam) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁_unam))
        =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2)) ∧
      ∃ (P₁ : Matrix (Fin 1) (JordanIdx s) ℂ)
        (X₂' : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
        (wtX' : Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ)
        (Φc : Matrix (HatIdx2 s ρ) (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (Ωc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1)))
          (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (Ψ₀ : Matrix (Fin 1) (HatIdx2 s ρ) ℂ)
        (Ψc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) (HatIdx2 s ρ) ℂ)
        (Y : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) (Fin 1) ℂ)
        (H : ℝ → Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ)
        (C : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
        let M₁ := jordanD12 Ξ Ξc D * P₁
        let Δ₁₁ := Ψ₀ * (hatEV22 Ξ Ξc D M₁ ρ + hatV23 Ξ Ξc D ρ * X₂') * Φ₀
        let H₁ := Ξ * (wtX' * Φ₀ + jordanWtG Ξ Ξc D ρ * (Φc * Y)) +
          Ξc * P₁ * jordanWtG Ξ Ξc D ρ * Φ₀
        P₁ = (Matrix.of fun _ _ ↦ -1) ∧ (∀ c : Fin 1, H₁ (.inr 0) c = -1) ∧ Δ₁₁ = -1 ∧
        Ωc * Y - Y * Ω + Ψc * (hatEV22 Ξ Ξc D M₁ ρ + hatV23 Ξ Ξc D ρ * X₂') * Φ₀ = 0 ∧
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card (Fin 1)) ∧
        ((fun t : ℝ ↦ C t - ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁))
          =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 3) ∧
        ((fun t : ℝ ↦ H t - (H₀ + (t : ℂ) • H₁)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2) ∧
        ((fun t : ℝ ↦ (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁) -
            (H₀ + (t : ℂ) • H₁) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁))
          =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2) ∧
        (let H₁_rep : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 (-1)
        ((fun t : ℝ ↦ (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_rep) -
            (H₀ + (t : ℂ) • H₁_rep) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁))
          =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2)) := by
  intro s Ξ Ξc A₂₂ A D₁₂ D₂₁ D ρ Φ₀ Ω Q₁ H₀ wtX'_unam H₁_unam Ψ₀_unam Δ₁₁_unam
  have hS_col : fromCols Ξ Ξc = 1 := by
    ext (p | c) (q | c') <;> simp [Ξ, Ξc, Matrix.one_apply]
  have hInv : IsUnit (fromCols Ξ Ξc) := by rw [hS_col]; exact isUnit_one
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' := bijective_toLin'_iff_isUnit.mpr hInv
  have hA : A * fromCols Ξ Ξc =
      fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ := by
    rw [hS_col, Matrix.mul_one, Matrix.one_mul, zero_smul, zero_add]
  have hSpec : (0 : ℂ) ∉ spectrum ℂ A₂₂ := by
    rw [show A₂₂ = 1 from rfl, spectrum.one_eq]; simp
  have hinvS : jordanInv Ξ Ξc = 1 := by rw [jordanInv_eq_inv hInv, hS_col, inv_one]
  have hSig : jordanSigma Ξ Ξc = Ξ := by
    ext (p | c) q <;> simp [jordanSigma_apply, hinvS, Ξ, Matrix.one_apply, eq_comm]
  have hSigC : jordanSigmaC Ξ Ξc = Ξc := by
    ext (p | c) c' <;> simp [jordanSigmaC_apply, hinvS, Ξc, Matrix.one_apply, eq_comm]
  have hD11 : jordanD11 Ξ Ξc D = 1 := by
    rw [jordanD11_def, hSig]
    simp [Ξ, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hD12 : jordanD12 Ξ Ξc D = D₁₂ := by
    rw [jordanD12_def, hSig]
    simp [Ξ, Ξc, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hD21 : jordanD21 Ξ Ξc D = D₂₁ := by
    rw [jordanD21_def, hSigC]
    simp [Ξ, Ξc, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hT_uniq : ∀ p : TailTopIdx s ρ, p = ⟨⟨0, le_rfl⟩, ⟨0, by decide⟩⟩ := fun ⟨⟨j, hj⟩, u⟩ ↦ by
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have := u.isLt; simp [s] at this; omega
  have hW_eq : jordanW Ξ Ξc D ρ = 1 := by
    ext p q
    rw [hT_uniq p, hT_uniq q, jordanW_apply, jordanB_apply, hD11]
    simp [Matrix.one_apply]
  have hW : IsUnit (jordanW Ξ Ξc D ρ) := by rw [hW_eq]; exact isUnit_one
  have hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D ρ).mpr fun h ↦ absurd h (by omega)
  have hJ_uniq : ∀ p : JordanIdx s, p = ⟨0, 0, ⟨0, by decide⟩⟩ := fun ⟨j, l, u⟩ ↦ by
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    have hl : l = 0 := Fin.ext (by have := l.isLt; omega)
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s] at this; omega)
    subst hl hu; rfl
  have hH_uniq : ∀ p : HatIdx2 s ρ, p = ⟨0, ⟨0, by decide⟩⟩ := fun ⟨l, u⟩ ↦ by
    have hl : l = 0 := Fin.ext (by have := l.isLt; omega)
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s] at this; omega)
    subst hl hu; rfl
  have hΦ₀_rk : Φ₀.rank = Fintype.card (Fin 1) := by
    refine le_antisymm Φ₀.rank_le_card_width ?_
    let L₀ : Matrix (Fin 1) (HatIdx2 s ρ) ℂ := Matrix.of fun _ _ ↦ 1
    have h1 : L₀ * Φ₀ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
      · simp [L₀, Φ₀]
      · intro x _ hx; exact absurd (hH_uniq x) hx
    calc Fintype.card (Fin 1) = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := by simp
      _ = (L₀ * Φ₀).rank := by rw [h1]
      _ ≤ Φ₀.rank := rank_mul_le_right L₀ Φ₀
  have hhatV22_eq : hatV22 Ξ Ξc D ρ = 1 := by
    have hemp : IsEmpty (TailSuccTopIdx s ρ) :=
      ⟨fun x ↦ by have := x.1.1.isLt; have := x.1.2; omega⟩
    have hS0 : jordanS Ξ Ξc D ρ ρ = 1 := by
      ext u v
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
      have hG0 : jordanWTopRight Ξ Ξc D ρ * jordanG Ξ Ξc D ρ ρ = 0 := by
        ext a b; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ isEmptyElim x
      rw [hu, hv, jordanS_def, hG0, add_zero, jordanB_apply, hD11]
      simp [Matrix.one_apply, show ρ = 0 from rfl]
    ext p q; rw [hH_uniq p, hH_uniq q]
    simp [hatV22_apply, jordanTheta_apply, hS0, show ρ = 0 from rfl]
  have hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω := by
    rw [hhatV22_eq, Matrix.one_mul, show Ω = 1 from rfl, Matrix.mul_one]
  have hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly) := by
    rw [hhatV22_eq, show Ω = 1 from rfl]
    have hc1 : (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ).charpoly =
        (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly := by
      rw [Matrix.charpoly_one, Matrix.charpoly_one,
        Fintype.card_eq_one_iff.mpr ⟨⟨0, ⟨0, by decide⟩⟩, hH_uniq⟩, Fintype.card_fin]
    have hmon := Matrix.charpoly_monic (1 : Matrix (Fin 1) (Fin 1) ℂ)
    have hdiv : ((1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly /ₘ
        (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly) = 1 := by
      have hmul : (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly *
          ((1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly /ₘ
            (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly) =
          (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly * 1 := by
        have hmod := Polynomial.modByMonic_add_div
          (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly
        rw [Polynomial.modByMonic_self hmon, zero_add] at hmod
        rw [hmod, mul_one]
      exact mul_left_cancel₀ hmon.ne_zero hmul
    rw [hc1, hdiv]
    exact isCoprime_one_right
  have hQ₁_eq : Q₁ = Matrix.of fun _ _ ↦ 1 := by
    ext u c; simp [Q₁, Φ₀]
  have hH₀_eq : H₀ = fromRows (Matrix.of fun _ _ ↦ 1) 0 := by
    ext (p | c) j
    · rw [hJ_uniq p]
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      dsimp only [H₀]
      rw [jordanFirstOrderH0_def, Matrix.mul_apply,
        Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)]
      · rw [Matrix.mul_apply,
          Finset.sum_eq_single_of_mem ⟨⟨0, le_rfl⟩, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
        · simp [hQ₁_eq, Ξ, show ρ = 0 from rfl]
        · intro x _ hx; exact absurd (hT_uniq x) hx
      · intro v _ hv
        have : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
        exact absurd this hv
    · simp [H₀, jordanFirstOrderH0_def, hQ₁_eq, Matrix.mul_apply,
        jordanWtXi_apply, jordanStackIG_apply, Ξ]
  have hwtX_const : (fun z ↦ jordanWtX Ξ Ξc D ρ 0 0 z) = fun _ ↦
      jordanWtX Ξ Ξc D ρ 0 0 0 := by
    have hemp : IsEmpty (TailSuccTopIdx s ρ) :=
      ⟨fun x ↦ by have := x.1.1.isLt; have := x.1.2; omega⟩
    have hemp1 : IsEmpty (HatIdx1 s ρ) :=
      ⟨fun x ↦ by have := x.blk.2; have := x.blk.1.isLt; omega⟩
    have hhat0 : hatG Ξ Ξc D ρ = 1 := by
      ext a b
      have ha : ∃ p : HatIdx2 s ρ, a = .inr (.inl p) := by
        rcases a with a1 | ⟨a2 | ⟨a3 | a3⟩⟩
        · exact isEmptyElim a1
        · exact ⟨a2, rfl⟩
        · exact isEmptyElim a3
        · exact isEmptyElim (⟨a3.blk, a3.rep⟩ : TailSuccTopIdx s ρ)
      have hb : ∃ q : HatIdx2 s ρ, b = .inr (.inl q) := by
        rcases b with b1 | ⟨b2 | ⟨b3 | b3⟩⟩
        · exact isEmptyElim b1
        · exact ⟨b2, rfl⟩
        · exact isEmptyElim b3
        · exact isEmptyElim (⟨b3.blk, b3.rep⟩ : TailSuccTopIdx s ρ)
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      rw [hH_uniq p, hH_uniq q]
      simp [hatG_apply]
    funext z; ext p q; rw [hJ_uniq p, hH_uniq q]
    have hsymm : (hatPermR s ρ).symm ⟨0, 0, ⟨0, by decide⟩⟩ =
        .inr (.inl ⟨0, ⟨0, by decide⟩⟩) := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [jordanWtX_apply, hsymm, hhat0, expScaleR_def, show ρ = 0 from rfl]
  have hwtX'_eq : wtX'_unam = 0 := by
    dsimp [wtX'_unam]; rw [hwtX_const]; exact deriv_const _ _
  have hH₁_unam_eq : H₁_unam = 0 := by simp [H₁_unam, hwtX'_eq]
  have hΔ₁₁_unam_eq : Δ₁₁_unam = 0 := by
    ext i j
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hi hj
    have hemp : IsEmpty (TailSuccTopIdx s ρ) :=
      ⟨fun x ↦ by have := x.1.1.isLt; have := x.1.2; omega⟩
    have hE0 : hatEV22 Ξ Ξc D 0 ρ = 0 := by
      ext p q; rw [hH_uniq p, hH_uniq q]
      simp [hatEV22_apply, jordanSubHatB_apply, show ρ = 0 from rfl]
    simp [Δ₁₁_unam, hE0]
  have hres : ∀ t : ℝ, (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_unam) -
      (H₀ + (t : ℂ) • H₁_unam) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁_unam) =
      fromRows 0 ((t : ℂ) • 1) := fun t ↦ by
    rw [hH₀_eq, hH₁_unam_eq, hΔ₁₁_unam_eq, smul_zero, add_zero, zero_smul, zero_add,
      smul_zero, add_zero]
    have hN0 : jordanNilp s = 0 := by
      ext p q; rw [hJ_uniq p, hJ_uniq q]; simp [jordanNilp_apply]
    ext (p | c) j
    · rw [hJ_uniq p]
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      simp only [A, D, D₁₂, A₂₂, Ω, hN0, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, Fin.sum_univ_one]
      rw [Finset.sum_eq_single_of_mem ⟨0, 0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
      · simp
      · intro x _ hx; exact absurd (hJ_uniq x) hx
    · have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hc hj
      simp only [A, D, D₂₁, A₂₂, Ω, hN0, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, Fin.sum_univ_one]
      rw [Finset.sum_eq_single_of_mem ⟨0, 0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
      · simp
      · intro x _ hx; exact absurd (hJ_uniq x) hx
  have hnot_bigO : ¬ ((fun t : ℝ ↦ (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_unam) -
      (H₀ + (t : ℂ) • H₁_unam) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁_unam))
      =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2) := by
    intro hO
    simp_rw [hres] at hO
    have hent := (Matrix.isBigO_iff_entrywise.mp hO) (.inr 0) 0
    have h12 := not_isBigO_rpow_lt (a := 1) (b := 2) (by norm_num)
    apply h12
    refine hent.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [Complex.cpow_one]
    · filter_upwards [self_mem_nhdsWithin] with t _
      rw [show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast]
  refine ⟨⟨hBij, hA, hSpec, hW, hWSucc, hΦ₀_rk, hΦ₀_inv, hCop⟩, hH₀_eq, hH₁_unam_eq,
    hΔ₁₁_unam_eq, hres, hnot_bigO, ?_⟩
  obtain ⟨_, P₁, X₂', wtX', Φc, Ωc, Ψ₀, Ψc, Y, H, C, hP₁, _, hΨ₀Φ₀, _, hsum, hY_sylv,
    hH_inv, hC_ord, hH_ord, hRes_rep, _, _⟩ :=
    theorem_first_order_perturbation_rho_one rfl hBij hA hSpec hW hWSucc hΦ₀_rk hΦ₀_inv hCop
  have hP₁_eq : P₁ = Matrix.of fun _ _ ↦ -1 := by
    have hN0 : jordanNilp s = 0 := by
      ext p q; rw [hJ_uniq p, hJ_uniq q]; simp [jordanNilp_apply]
    rw [show A₂₂ = 1 from rfl, hN0, hD21, zero_smul, zero_add, Matrix.one_mul, Matrix.mul_zero,
      sub_zero] at hP₁
    ext c p; rw [hJ_uniq p]
    have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst hc
    have h0 := congrFun (congrFun hP₁ 0) ⟨0, 0, ⟨0, by decide⟩⟩
    simp only [Matrix.add_apply, Matrix.zero_apply, D₂₁, Matrix.of_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hemp : IsEmpty (TailSuccTopIdx s ρ) := ⟨fun x ↦ by have := x.1.1.isLt; have := x.1.2; omega⟩
  have hemp_lt : IsEmpty { i : Fin 1 // ρ < i } :=
    ⟨fun x ↦ by have := x.1.isLt; have : ρ.1 < x.1.1 := x.2; omega⟩
  have hemp_c : IsEmpty (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) := by
    rw [Fintype.card_eq_one_iff.mpr ⟨⟨0, ⟨0, by decide⟩⟩, hH_uniq⟩, Fintype.card_fin, Nat.sub_self]
    infer_instance
  have hemp3 : IsEmpty (HatIdx3 s ρ) := ⟨fun x ↦ match x with
    | .inl p => isEmptyElim p
    | .inr p => isEmptyElim (⟨p.blk, p.rep⟩ : TailSuccTopIdx s ρ)⟩
  have hwtG_eq : jordanWtG Ξ Ξc D ρ = Matrix.of fun _ _ ↦ 1 := by
    ext p q; rw [hJ_uniq p, hH_uniq q]; simp [jordanWtG_apply, show ρ = 0 from rfl]
  have hΨ₀_eq : Ψ₀ = Matrix.of fun _ _ ↦ 1 := by
    ext i q; rw [hH_uniq q]
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    have h := congrFun (congrFun hΨ₀Φ₀ 0) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)] at h
    · simpa [Φ₀] using h
    · intro x _ hx; exact absurd (hH_uniq x) hx
  have hM₁ : jordanD12 Ξ Ξc D * P₁ = -1 := by
    rw [hD12, hP₁_eq]
    ext p q; rw [hJ_uniq p, hJ_uniq q]
    simp [D₁₂, Matrix.mul_apply]
  have hΔ₁₁_rep : Ψ₀ * (hatEV22 Ξ Ξc D (jordanD12 Ξ Ξc D * P₁) ρ + hatV23 Ξ Ξc D ρ * X₂') * Φ₀ =
      -1 := by
    have hE : hatEV22 Ξ Ξc D (-1) ρ = -1 := by
      ext p q; rw [hH_uniq p, hH_uniq q]
      simp only [hatEV22_apply, jordanSubHatB_apply, show ρ = 0 from rfl, Fin.val_zero,
        ↓reduceIte, Matrix.neg_apply, Matrix.one_apply]
      rw [Finset.sum_eq_zero (fun x _ ↦ isEmptyElim x), add_zero]
      simp
    have h23 : hatV23 Ξ Ξc D ρ * X₂' = 0 := by
      ext p q; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ isEmptyElim x
    rw [hM₁, hE, h23, add_zero, hΨ₀_eq]
    ext i j
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hi hj
    have hcard : Fintype.card (HatIdx2 s ρ) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, ⟨0, by decide⟩⟩, hH_uniq⟩
    simp [Φ₀, Matrix.mul_apply, hcard]
  have hH₁_bot : ∀ c : Fin 1,
      (Ξ * (wtX' * Φ₀ + jordanWtG Ξ Ξc D ρ * (Φc * Y)) +
        Ξc * P₁ * jordanWtG Ξ Ξc D ρ * Φ₀) (.inr 0) c = -1 := fun c ↦ by
    have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst hc
    have hY0 : Φc * Y = 0 := by
      ext p j; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ isEmptyElim x
    rw [hY0, Matrix.mul_zero, add_zero, hwtG_eq, hP₁_eq]
    simp only [Ξ, Ξc, Φ₀, Matrix.add_apply, Matrix.mul_apply,
      fromRows_apply_inr, Matrix.zero_apply, Matrix.one_apply, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single_of_mem ⟨0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem (0 : Fin 1) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem ⟨0, 0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
        · simp
        · intro x _ hx; exact absurd (hJ_uniq x) hx
      · intro c _ hc; exact absurd (Fin.ext (by have := c.isLt; omega)) hc
    · intro x _ hx; exact absurd (hH_uniq x) hx
  refine ⟨P₁, X₂', wtX', Φc, Ωc, Ψ₀, Ψc, Y, H, C, hP₁_eq, hH₁_bot, hΔ₁₁_rep, hY_sylv, hH_inv,
    hC_ord, hH_ord, hRes_rep, ?_⟩
  let H₁_rep : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 (-1)
  have hres_rep_exact : ∀ t : ℝ, (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_rep) -
      (H₀ + (t : ℂ) • H₁_rep) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • (-1)) =
      ((t : ℂ) ^ 2 - (t : ℂ) ^ 3) • (fromRows 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) := fun t ↦ by
    rw [hH₀_eq]
    have hN0 : jordanNilp s = 0 := by
      ext p q; rw [hJ_uniq p, hJ_uniq q]; simp [jordanNilp_apply]
    ext (p | c) j
    · rw [hJ_uniq p]
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      simp only [H₁_rep, A, D, D₁₂, A₂₂, Ω, hN0, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
        Fin.sum_univ_one]
      rw [Finset.sum_eq_single_of_mem ⟨0, 0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
      · simp; ring
      · intro x _ hx; exact absurd (hJ_uniq x) hx
    · have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hc hj
      simp only [H₁_rep, A, D, D₂₁, A₂₂, Ω, hN0, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl, fromRows_apply_inr,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
        Fin.sum_univ_one]
      rw [Finset.sum_eq_single_of_mem ⟨0, 0, ⟨0, by decide⟩⟩ (Finset.mem_univ _)]
      · simp; ring
      · intro x _ hx; exact absurd (hJ_uniq x) hx
  dsimp only
  rw [hΔ₁₁_rep]
  have hres_rep_fn : (fun t : ℝ ↦ (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁_rep) -
      (H₀ + (t : ℂ) • H₁_rep) * ((0 : ℂ) • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • (-1))) =
      fun t : ℝ ↦ ((t : ℂ) ^ 2 - (t : ℂ) ^ 3) • (fromRows 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    funext hres_rep_exact
  rw [hres_rep_fn, Matrix.isBigO_iff_entrywise]
  intro i j
  rcases i with p | c
  · simp [Matrix.smul_apply, Asymptotics.isBigO_zero]
  · simp only [Matrix.smul_apply, fromRows_apply_inr, Matrix.one_apply, smul_eq_mul]
    have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hc hj
    simp only [↓reduceIte, mul_one]
    refine Asymptotics.IsBigO.of_bound 2 ?_
    have hIoo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    have ht_nonneg : 0 ≤ t := ht0.le
    calc ‖(t : ℂ) ^ 2 - (t : ℂ) ^ 3‖
        ≤ ‖(t : ℂ) ^ 2‖ + ‖(t : ℂ) ^ 3‖ := norm_sub_le _ _
      _ = t ^ 2 + t ^ 3 := by simp [abs_of_nonneg ht_nonneg]
      _ ≤ t ^ 2 + t ^ 2 := by
          have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
          linarith
      _ = 2 * ‖(t : ℂ) ^ 2‖ := by simp [abs_of_nonneg ht_nonneg]; ring

/-! ### 4. Erratum 3b (unhatted `B_{\rho-1,1}^{(\rho-1,\rho)}` in `line 1951`) -/

/-- **Erratum 3b counterexample** (`k = 3`, `s = ![1, 1, 1]`, `mc = Fin 0`, `ρ = 1`, i.e.,
`\rho_{\mathrm{paper}} = 2`): in this `6 × 6` Jordan-nilpotent perturbation, `B_{0,0}^{(0,1)} = 0`
while `\wh B_{0,0}^{(0,1)} = -1 \ne 0` and `B_{1,0}^{(1,0)} = 1 \ne 0`. Replacing the hatted
factor `\wh B_{\rho-1,1}^{(\rho-1,\rho)}` in `line 1951` by the printed unhatted
`B_{\rho-1,1}^{(\rho-1,\rho)}` changes `\wh B_{\rho 2}^{(\rho\rho)}` from `-1` to `0` and
shifts `\Delta_{11}` from `-1/2` to `0`, so the unhatted expansion violates the `O(t^{3/2})`
residual bound of `(\ref{ordh})`. -/
theorem erratum_3b_unhatted_B_delta11_counterexample :
    let s : Fin 3 → ℕ := ![1, 1, 1]
    let Ξ : Matrix (JordanIdx s) (JordanIdx s) ℂ := 1
    let Ξc : Matrix (JordanIdx s) (Fin 0) ℂ := 0
    let A₂₂ : Matrix (Fin 0) (Fin 0) ℂ := 0
    let A : Matrix (JordanIdx s) (JordanIdx s) ℂ := jordanNilp s
    let D : Matrix (JordanIdx s) (JordanIdx s) ℂ := Matrix.of fun p q ↦
      if (p.1 = 0 ∧ p.2.1.1 = 0 ∧ q.1 = 2 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 1 ∧ q.1 = 0 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 1 ∧ q.1 = 1 ∧ q.2.1.1 = 0) ∨
         (p.1 = 2 ∧ p.2.1.1 = 2 ∧ q.1 = 1 ∧ q.2.1.1 = 0) ∨
         (p.1 = 2 ∧ p.2.1.1 = 2 ∧ q.1 = 2 ∧ q.2.1.1 = 0) then 1 else 0
    let ρ : Fin 3 := 1
    let hρ : 0 < ρ.1 := by decide
    let Φ₀ : Matrix (HatIdx2 s ρ) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Q₁ : Matrix (Fin (s ρ)) (Fin 1) ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    let ρPrev : Fin 3 := ⟨0, by decide⟩
    let hatBRho2_unhatted : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ :=
      jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) ⟨1, Nat.succ_lt_succ hρ⟩ +
        jordanB Ξ Ξc D ρ ρPrev (Fin.last ρ.1) 0 *
          jordanB Ξ Ξc D ρPrev ρ (Fin.last ρPrev.1) 0 * (jordanS Ξ Ξc D ρ ρ)⁻¹ +
        jordanWTopRight Ξ Ξc D ρ * jordanFirstOrderC Ξ Ξc D ρ hρ +
        (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p.1.1 (Fin.last ρ.1)
          ⟨1, Nat.succ_lt_succ (lt_trans hρ p.1.2)⟩ u p.2) * jordanG Ξ Ξc D ρ ρ
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / 2)
    jordanB Ξ Ξc D ρPrev ρ (Fin.last ρPrev.1) 0 = 0 ∧
      jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ = Matrix.of (fun _ _ ↦ -1) ∧
      jordanB Ξ Ξc D ρ ρPrev (Fin.last ρ.1) 0 = Matrix.of (fun _ _ ↦ 1) ∧
      FirstOrderSetupCommon Ξ Ξc A₂₂ A D ρ Φ₀ Ω ∧
      ∃ (Q₂ : Matrix (Fin (s ρ)) (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (Ωc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1)))
          (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (wtQ₁ : Matrix (Fin 1) (Fin (s ρ)) ℂ)
        (wtQ₂ : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) (Fin (s ρ)) ℂ)
        (M : Matrix (Fin 1) (Fin 1) ℂ)
        (Mc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1)))
          (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (Y : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) (Fin 1) ℂ)
        (H : ℝ → Matrix (JordanIdx s) (Fin 1) ℂ) (C : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
        let Δ₁₁ := firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁
        let Δ₁₁_unhatted : Matrix (Fin 1) (Fin 1) ℂ := M * (Ω * wtQ₁ *
            jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ *
              Q₁ + wtQ₁ * hatBRho2_unhatted * Q₁ * Ω)
        hatBRho2_unhatted = 0 ∧ jordanHatBRho2 Ξ Ξc D ρ hρ = -1 ∧
        Δ₁₁ = (-(1 / 2 : ℂ)) • 1 ∧ Δ₁₁_unhatted = 0 ∧ Δ₁₁_unhatted ≠ Δ₁₁ ∧
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card (Fin 1)) ∧
        ((fun t ↦ C t - ((0 : ℂ) • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((3 : ℂ) / 2)) ∧
        ¬ ((fun t ↦ C t - ((0 : ℂ) • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁_unhatted)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((3 : ℂ) / 2)) ∧
        let H₁ := jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y
        ((fun t ↦ H t - (jordanFirstOrderH0 Ξ Ξc D ρ Q₁ + z t • H₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / 2)) ∧
        Ωc * Y - Y * Ω + firstOrderDelta21 Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω = 0 := by
  intro s Ξ Ξc A₂₂ A D ρ hρ Φ₀ Ω Q₁ ρPrev hatBRho2_unhatted z
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' := by
    let R : Matrix (JordanIdx s ⊕ Fin 0) (JordanIdx s) ℂ :=
      fromRows (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) 0
    have hL : fromCols Ξ Ξc * R = 1 := by
      ext p q; simp [R, fromCols_mul_fromRows, Ξ]
    have hR : R * fromCols Ξ Ξc = 1 := by
      ext (p | c) (q | c')
      · simp [R, Ξ, Matrix.mul_apply, Matrix.one_apply]
      · exact Fin.elim0 c'
      · exact Fin.elim0 c
      · exact Fin.elim0 c
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨R *ᵥ y, ?_⟩⟩
    · have h1 := congrArg (R *ᵥ ·) hxy
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hR, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  have hA : A * fromCols Ξ Ξc =
      fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ := by
    rw [zero_smul, zero_add, fromCols_mul_fromBlocks, mul_fromCols]
    simp [A, Ξ, Ξc]
  have hSpec : (0 : ℂ) ∉ spectrum ℂ A₂₂ := by simp
  have hSig_eq : jordanSigma Ξ Ξc = 1 := by
    have h1 := jordanSigma_conjTranspose_mul_xi hBij
    simp only [Ξ, Matrix.mul_one] at h1
    rw [← Matrix.conjTranspose_conjTranspose (jordanSigma Ξ Ξc), h1, Matrix.conjTranspose_one]
  have hD11 : jordanD11 Ξ Ξc D = D := by
    rw [jordanD11_def, hSig_eq]
    simp [Ξ]
  have hB01 : jordanB Ξ Ξc D ρPrev ρ (Fin.last ρPrev.1) 0 = 0 := by
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρPrev] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv
    rw [jordanB_apply, hD11]
    simp [D, ρPrev, ρ]
  have hB10 : jordanB Ξ Ξc D ρ ρPrev (Fin.last ρ.1) 0 = Matrix.of (fun _ _ ↦ 1) := by
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρPrev] at this; omega)
    subst hu hv
    rw [jordanB_apply, hD11]
    simp [D, ρPrev, ρ]
  have hT2_uniq : ∀ p : TailSuccTopIdx s ρ, p = ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩ :=
    fun ⟨⟨j, hj⟩, u⟩ ↦ by
      have hj2 : j = ⟨2, by decide⟩ := Fin.ext (by
        rcases j with ⟨jv, hjv⟩
        have hlt : (1 : ℕ) < jv := hj
        change jv = 2
        omega)
      subst hj2
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      have := u.isLt; simp [s] at this; omega
  have hWSucc_eq : jordanWSucc Ξ Ξc D ρ = 1 := by
    ext p q
    rw [hT2_uniq p, hT2_uniq q, jordanWSucc_apply, jordanB_apply, hD11]
    simp [D]
  have hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ) := by rw [hWSucc_eq]; exact isUnit_one
  have hG_ρ : jordanG Ξ Ξc D ρ ρ = Matrix.of (fun _ _ ↦ -1) := by
    rw [jordanG_def, hWSucc_eq, inv_one, Matrix.neg_mul, Matrix.one_mul]
    ext p v
    rw [hT2_uniq p]
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hv
    rw [Matrix.neg_apply, jordanZ_apply, jordanB_apply, hD11]
    simp [D, ρ]
  have hhatB01 : jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ = Matrix.of (fun _ _ ↦ -1) := by
    rw [jordanHatB_def, hB01, zero_add, hG_ρ]
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρPrev] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
      (Finset.mem_univ _)]
    · rw [Matrix.of_apply, jordanB_apply, hD11]
      simp [D, ρPrev]
    · intro x _ hx; exact absurd (hT2_uniq x) hx
  have hWT_0 : jordanWTopRight Ξ Ξc D ρ = 0 := by
    ext u p; rw [hT2_uniq p, jordanWTopRight_apply, jordanB_apply, hD11]
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    subst hu; simp [D, ρ]
  have hS_ρ : jordanS Ξ Ξc D ρ ρ = 1 := by
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv
    rw [jordanS_def, hWT_0, Matrix.zero_mul, add_zero, jordanB_apply, hD11]
    simp [D, ρ]
  have hW : IsUnit (jordanW Ξ Ξc D ρ) :=
    (isUnit_jordanS_iff_of_isUnit hWSucc).mp (by rw [hS_ρ]; exact isUnit_one)
  have hhatV22_eq : hatV22 Ξ Ξc D ρ =
      Matrix.of (fun (p q : HatIdx2 s ρ) ↦ if p.sub ≠ q.sub then (1 : ℂ) else 0) := by
    ext ⟨lp, up⟩ ⟨lq, uq⟩
    have hp : up = ⟨0, by decide⟩ := Fin.ext (by have := up.isLt; simp [s, ρ] at this; omega)
    have hq : uq = ⟨0, by decide⟩ := Fin.ext (by have := uq.isLt; simp [s, ρ] at this; omega)
    rw [hatV22_apply, jordanTheta_apply, hS_ρ, hp, hq]
    rcases lp with ⟨lp, hlp⟩; rcases lq with ⟨lq, hlq⟩
    have hp' : lp < 2 := by simpa [ρ] using hlp
    have hq' : lq < 2 := by simpa [ρ] using hlq
    interval_cases lp <;> interval_cases lq <;> simp [ρ]
  obtain ⟨hΦ₀_rk, hΦ₀_inv, hCop⟩ := hatV22_two_rank_one_inv_coprime s Ξ Ξc D ρ rfl rfl hhatV22_eq
  have hhatB10_eq : jordanHatB Ξ Ξc D ρ ρ ⟨0, by decide⟩ ρ = 0 := by
    rw [jordanHatB_def]
    have hL0 : (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦
        jordanB Ξ Ξc D ρ p.1.1 ⟨0, by decide⟩ 0 u p.2) = 0 := by
      ext u p; rw [hT2_uniq p, Matrix.of_apply, jordanB_apply, hD11]
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
      subst hu; simp [D, ρ]
    rw [hL0, Matrix.zero_mul, add_zero]
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv; rw [jordanB_apply, hD11]; simp [D, ρ]
  have hB2_0 : (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p.1.1 (Fin.last ρ.1)
      ⟨1, Nat.succ_lt_succ (lt_trans hρ p.1.2)⟩ u p.2) * jordanG Ξ Ξc D ρ ρ = 0 := by
    have hL0 : (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p.1.1 (Fin.last ρ.1)
        ⟨1, Nat.succ_lt_succ (lt_trans hρ p.1.2)⟩ u p.2) = 0 := by
      ext u p; rw [hT2_uniq p, Matrix.of_apply, jordanB_apply, hD11]
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
      subst hu; simp [D, ρ]
    rw [hL0, Matrix.zero_mul]
  have hB11_0 : jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) ⟨1, Nat.succ_lt_succ hρ⟩ = 0 := by
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv; rw [jordanB_apply, hD11]; simp [D, ρ]
  have hBRho2_un_eq : hatBRho2_unhatted = 0 := by
    dsimp only [hatBRho2_unhatted]
    rw [hB11_0, hB01, Matrix.mul_zero, Matrix.zero_mul, hWT_0, Matrix.zero_mul, hB2_0]
    simp
  have hBRho2_eq : jordanHatBRho2 Ξ Ξc D ρ hρ = -1 := by
    rw [jordanHatBRho2_def]
    dsimp only
    rw [hB11_0, hWT_0, Matrix.zero_mul, hB2_0, hS_ρ, inv_one]
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv
    simp only [Matrix.add_apply, Matrix.zero_apply, zero_add, add_zero, Matrix.mul_one,
      Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply]
    have hidx : (⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ : Fin 3) = 0 :=
      Fin.ext (by simp [ρ])
    have huniq : ∀ x : Fin (s ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩),
        x = ⟨0, by simp [s, hidx]⟩ := fun x ↦
      Fin.ext (by have := x.isLt; simp [s, hidx] at this; omega)
    rw [Finset.sum_eq_single_of_mem ⟨0, by simp [s, hidx]⟩ (Finset.mem_univ _)]
    · rw [jordanB_apply, hD11, jordanHatB_apply, jordanB_apply, hD11]
      have hT2_sum : (∑ i : { i : Fin 3 // ρ < i },
          (jordanB Ξ Ξc D ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ i.1
            (Fin.last (⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ : Fin 3).1) 0 *
            jordanGBlock Ξ Ξc D ρ i ρ) ⟨0, by simp [s, hidx]⟩ ⟨0, by decide⟩) = -1 := by
        have hi2 : ∀ i : { i : Fin 3 // ρ < i }, i = ⟨2, by decide⟩ := fun ⟨iv, hiv⟩ ↦
          Subtype.ext (Fin.ext (by
            rcases iv with ⟨n, hn⟩; change (1 : ℕ) < n at hiv; change n = 2; omega))
        rw [Finset.sum_eq_single_of_mem ⟨2, by decide⟩ (Finset.mem_univ _)]
        · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)]
          · rw [jordanB_apply, hD11, jordanGBlock_apply, hG_ρ]
            simp [D, ρ]
          · intro y _ hy
            have hy0 : y = ⟨0, by decide⟩ := Fin.ext (by have := y.isLt; simp [s] at this; omega)
            exact absurd hy0 hy
        · intro i _ hi; exact absurd (hi2 i) hi
      rw [hT2_sum]
      simp [D, ρ]
    · intro x _ hx; exact absurd (huniq x) hx
  refine ⟨hB01, hhatB01, hB10, ⟨hBij, hA, hSpec, hW, hWSucc, hΦ₀_rk, hΦ₀_inv, hCop⟩, ?_⟩
  obtain ⟨hΦ₀_eq, _, Q₂, Ωc, wtQ₁, wtQ₂, M, Mc, Y, H, C, _, _, _, _, hM_eq, _, hΨ₀Φ₀,
    _, hY_sylv, hH_inv, hC_ord, hH_ord, _, _, _, _, _⟩ :=
    theorem_first_order_perturbation_ge_two hρ hBij hA hSpec hW hWSucc hΦ₀_rk hΦ₀_inv hCop
  have hQ₁_eq : Q₁ = Matrix.of (fun _ _ ↦ 1) := by
    ext u j
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hu hj; simp [Q₁, Φ₀]
  have hMwtQQ : M * wtQ₁ * Q₁ = (1 / 2 : ℂ) • 1 :=
    mul_wtQ1_Q1_eq_half_one rfl hΦ₀_eq hΨ₀Φ₀
  have hΔ₁₁_eq : firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ = (-(1 / 2 : ℂ)) • 1 := by
    rw [show firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ =
        firstOrderDeltaBlock Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ Ω from rfl, firstOrderDeltaBlock_def]
    simp only [Ω, Matrix.one_mul, Matrix.mul_one, hBRho2_eq]
    rw [show (⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ : Fin (ρ.1 + 1)) =
      ⟨0, by decide⟩ from Fin.ext (by simp [ρ]), hhatB10_eq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc M wtQ₁ Q₁, hMwtQQ]
    ext i j; fin_cases i; fin_cases j; simp
  have hΔ₁₁_un_eq : M * (Ω * wtQ₁ *
      jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ * Q₁ +
      wtQ₁ * hatBRho2_unhatted * Q₁ * Ω) = 0 := by
    rw [show (⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ : Fin (ρ.1 + 1)) =
      ⟨0, by decide⟩ from Fin.ext (by simp [ρ]), hhatB10_eq, hBRho2_un_eq]
    simp
  have hΔ_ne : (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ (-(1 / 2 : ℂ)) • 1 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp at h0
  have h1_eq : ((1 : ℂ) / (↑↑ρ + 1)) = (1 : ℂ) / 2 := by simp [ρ]; norm_num
  have h3_eq : ((3 : ℂ) / (↑↑ρ + 1)) = (3 : ℂ) / 2 := by simp [ρ]; norm_num
  have h2_eq : ((2 : ℂ) / (↑↑ρ + 1)) = (2 : ℂ) / 2 := by simp [ρ]; norm_num
  have hC_ord1 : (fun t : ℝ ↦ C t - ((0 : ℂ) • 1 + z t • Ω +
        (z t) ^ 2 • firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) / 2) := by
    simpa only [h1_eq, h3_eq, Ω, Φ₀, Q₁] using hC_ord
  have hH_ord1 : (fun t : ℝ ↦
        H t - (jordanFirstOrderH0 Ξ Ξc D ρ Q₁ + z t • jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y))
      =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) / 2) := by
    simpa only [h1_eq, h2_eq, Ω, Φ₀, Q₁] using hH_ord
  have hnot_bigO : ¬ ((fun t : ℝ ↦ C t - ((0 : ℂ) • 1 + z t • Ω +
        (z t) ^ 2 • (0 : Matrix (Fin 1) (Fin 1) ℂ)))
      =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) / 2)) := by
    intro hO
    have hC_ord' : (fun t : ℝ ↦ C t - ((0 : ℂ) • 1 + z t • Ω +
          (z t) ^ 2 • ((-(1 / 2 : ℂ)) • 1)))
        =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) / 2) :=
      hΔ₁₁_eq ▸ hC_ord1
    have hdiff : (fun t : ℝ ↦ (z t) ^ 2 • ((-(1 / 2 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) / 2) := by
      refine (hO.sub hC_ord').congr' (Eventually.of_forall fun t ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      simp only [smul_zero, add_zero]
      abel
    have hent := (Matrix.isBigO_iff_entrywise.mp hdiff) 0 0
    have hent' : (fun t : ℝ ↦ (-(1 / 2 : ℂ)) * (t : ℂ)) =O[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) / 2) := by
      refine hent.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [z, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one]
      rw [cpow_one_div_two_sq ht.le, mul_comm]
    have h1 : (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ (t : ℂ) ^ (((3 / 2 : ℝ) : ℝ) : ℂ) := by
      refine (hent'.const_mul_left (-(2 : ℂ))).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        have h2 : (-(2 : ℂ)) * (-(1 / 2 : ℂ) * (t : ℂ)) = (t : ℂ) := by ring
        rw [h2, show ((1 : ℝ) : ℂ) = 1 from by norm_num, Complex.cpow_one]
      · filter_upwards [self_mem_nhdsWithin] with t _
        rw [show (((3 / 2 : ℝ) : ℝ) : ℂ) = (3 : ℂ) / 2 by norm_num]
    exact not_isBigO_rpow_lt (a := 1) (b := 3 / 2) (by norm_num) h1
  refine ⟨Q₂, Ωc, wtQ₁, wtQ₂, M, Mc, Y, H, C, hBRho2_un_eq, hBRho2_eq, hΔ₁₁_eq, hΔ₁₁_un_eq,
    by rw [hΔ₁₁_un_eq, hΔ₁₁_eq]; exact hΔ_ne, hH_inv, hC_ord1, ?_, hH_ord1, hY_sylv⟩
  simpa [hΔ₁₁_un_eq] using hnot_bigO

/-! ### 5. Multi-block `k = 2`, `mc = Fin 1`, `ρ = 1` joint intended-domain non-vacuity witness -/

/-- **Joint intended-domain non-vacuity witness** (`k = 2`, `s = ![1, 1]`, `mc = Fin 1`,
`ρ = 1`, i.e., `n = JordanIdx ![1, 1] ⊕ Fin 1` of dimension `4`): jointly instantiates all
hypotheses of `theorem_first_order_perturbation_ge_two` with a genuinely nonzero Jordan nilpotent
`N ≠ 0`, nonempty complementary block `A₂₂ = 1`, active cross-couplings `D₁₂ ≠ 0`, `D₂₁ ≠ 0`,
and nontrivial outputs `H₀ ≠ 0`, `H₁ ≠ 0`, `\Delta_{11} ≠ 0`, and `Q₁, \Omega` satisfying
`S_\rho Q_1 = Q_1 \Omega^{\rho+1}`. -/
theorem witness_intended_domain_nonvacuity :
    let s : Fin 2 → ℕ := ![1, 1]
    let Ξ : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s) ℂ := fromRows 1 0
    let Ξc : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks (jordanNilp s) 0 0 A₂₂
    let D₁₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ := Matrix.of fun p q ↦
      if (p.1 = 0 ∧ p.2.1.1 = 0 ∧ q.1 = 0 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 0 ∧ q.1 = 1 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 1 ∧ q.1 = 1 ∧ q.2.1.1 = 0) then 1 else 0
    let D₁₂ : Matrix (JordanIdx s) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let D₂₁ : Matrix (Fin 1) (JordanIdx s) ℂ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ := fromBlocks D₁₁ D₁₂ D₂₁ 0
    let ρ : Fin 2 := 1
    let hρ : 0 < ρ.1 := by decide
    let Φ₀ : Matrix (HatIdx2 s ρ) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Q₁ : Matrix (Fin (s ρ)) (Fin 1) ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    let H₀ : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := jordanFirstOrderH0 Ξ Ξc D ρ Q₁
    jordanNilp s ≠ 0 ∧
      jordanD12 Ξ Ξc D ≠ 0 ∧
      jordanD21 Ξ Ξc D ≠ 0 ∧
      FirstOrderSetupCommon Ξ Ξc A₂₂ A D ρ Φ₀ Ω ∧
      H₀ ≠ 0 ∧
      ∃ (Q₂ : Matrix (Fin (s ρ)) (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (Ωc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1)))
          (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (wtQ₁ : Matrix (Fin 1) (Fin (s ρ)) ℂ)
        (wtQ₂ : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) (Fin (s ρ)) ℂ)
        (M : Matrix (Fin 1) (Fin 1) ℂ)
        (Mc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1)))
          (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) ℂ)
        (Y : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card (Fin 1))) (Fin 1) ℂ)
        (H : ℝ → Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ) (C : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
        let Δ₁₁ := firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁
        let H₁ := jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y
        Δ₁₁ ≠ 0 ∧ H₁ ≠ 0 ∧
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card (Fin 1)) ∧
        ((fun t ↦ C t - ((0 : ℂ) • 1 + ((t : ℂ) ^ ((1 : ℂ) / 2)) • Ω +
            ((t : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((3 : ℂ) / 2)) ∧
        ((fun t ↦ H t - (H₀ + ((t : ℂ) ^ ((1 : ℂ) / 2)) • H₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / 2)) := by
  intro s Ξ Ξc A₂₂ A D₁₁ D₁₂ D₂₁ D ρ hρ Φ₀ Ω Q₁ H₀
  have hN0 : jordanNilp s ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h ⟨1, 0, ⟨0, by decide⟩⟩) ⟨1, 1, ⟨0, by decide⟩⟩
    simp at h01
  have hS_col : fromCols Ξ Ξc = 1 := by
    ext (p | c) (q | c') <;> simp [Ξ, Ξc, Matrix.one_apply]
  have hInv : IsUnit (fromCols Ξ Ξc) := by rw [hS_col]; exact isUnit_one
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' := bijective_toLin'_iff_isUnit.mpr hInv
  have hA : A * fromCols Ξ Ξc =
      fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ := by
    rw [hS_col, Matrix.mul_one, Matrix.one_mul, zero_smul, zero_add]
  have hSpec : (0 : ℂ) ∉ spectrum ℂ A₂₂ := by
    rw [show A₂₂ = 1 from rfl, spectrum.one_eq]; simp
  have hinvS : jordanInv Ξ Ξc = 1 := by rw [jordanInv_eq_inv hInv, hS_col, inv_one]
  have hSig : jordanSigma Ξ Ξc = Ξ := by
    ext (p | c) q <;> simp [jordanSigma_apply, hinvS, Ξ, Matrix.one_apply, eq_comm]
  have hSigC : jordanSigmaC Ξ Ξc = Ξc := by
    ext (p | c) c' <;> simp [jordanSigmaC_apply, hinvS, Ξc, Matrix.one_apply, eq_comm]
  have hD11 : jordanD11 Ξ Ξc D = D₁₁ := by
    rw [jordanD11_def, hSig]
    simp [Ξ, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hD12 : jordanD12 Ξ Ξc D = D₁₂ := by
    rw [jordanD12_def, hSig]
    simp [Ξ, Ξc, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hD21 : jordanD21 Ξ Ξc D = D₂₁ := by
    rw [jordanD21_def, hSigC]
    simp [Ξ, Ξc, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hD12_ne : jordanD12 Ξ Ξc D ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (hD12 ▸ h) ⟨0, 0, ⟨0, by decide⟩⟩) 0
    simp [D₁₂] at h0
  have hD21_ne : jordanD21 Ξ Ξc D ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (hD21 ▸ h) 0) ⟨0, 0, ⟨0, by decide⟩⟩
    simp [D₂₁] at h0
  have hT_uniq : ∀ p : TailTopIdx s ρ, p = ⟨⟨1, le_rfl⟩, ⟨0, by decide⟩⟩ :=
    fun ⟨⟨j, hj⟩, u⟩ ↦ by
      have hj1 : j = 1 := Fin.ext (by have := j.isLt; change 1 ≤ j.1 at hj; omega)
      subst hj1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      have := u.isLt; simp [s] at this; omega
  have hW_eq : jordanW Ξ Ξc D ρ = 1 := by
    ext p q
    rw [hT_uniq p, hT_uniq q, jordanW_apply, jordanB_apply, hD11]
    simp [D₁₁]
  have hW : IsUnit (jordanW Ξ Ξc D ρ) := by rw [hW_eq]; exact isUnit_one
  have hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D ρ).mpr fun h ↦ absurd h (by omega)
  have hemp : IsEmpty (TailSuccTopIdx s ρ) :=
    ⟨fun x ↦ by have := x.1.1.isLt; have := x.1.2; change 1 < x.1.1.1 at this; omega⟩
  have hG0 : jordanG Ξ Ξc D ρ ρ = 0 := by
    ext p v; exact isEmptyElim p
  have hS1 : jordanS Ξ Ξc D ρ ρ = 1 := by
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv
    rw [jordanS_def, hG0, Matrix.mul_zero, add_zero, jordanB_apply, hD11]
    simp [D₁₁, ρ]
  have hhatV22_eq : hatV22 Ξ Ξc D ρ =
      Matrix.of (fun (p q : HatIdx2 s ρ) ↦ if p.sub ≠ q.sub then (1 : ℂ) else 0) := by
    ext ⟨lp, up⟩ ⟨lq, uq⟩
    have hp : up = ⟨0, by decide⟩ := Fin.ext (by have := up.isLt; simp [s, ρ] at this; omega)
    have hq : uq = ⟨0, by decide⟩ := Fin.ext (by have := uq.isLt; simp [s, ρ] at this; omega)
    rw [hatV22_apply, jordanTheta_apply, hS1, hp, hq]
    rcases lp with ⟨lp, hlp⟩; rcases lq with ⟨lq, hlq⟩
    have hp' : lp < 2 := by simpa [ρ] using hlp
    have hq' : lq < 2 := by simpa [ρ] using hlq
    interval_cases lp <;> interval_cases lq <;> simp [ρ]
  obtain ⟨hΦ₀_rk, hΦ₀_inv, hCop⟩ := hatV22_two_rank_one_inv_coprime s Ξ Ξc D ρ rfl rfl hhatV22_eq
  have hQ₁_eq : Q₁ = Matrix.of (fun _ _ ↦ 1) := by
    ext u j
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hu hj; simp [Q₁, Φ₀]
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 (.inl ⟨1, 0, ⟨0, by decide⟩⟩)) 0
    dsimp only [H₀] at hval
    rw [jordanFirstOrderH0_def, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)] at hval
    · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨⟨1, le_rfl⟩, ⟨0, by decide⟩⟩
        (Finset.mem_univ _)] at hval
      · simp [hQ₁_eq, Ξ, ρ] at hval
      · intro x _ hx; exact absurd (hT_uniq x) hx
    · intro v _ hv
      have : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
      exact absurd this hv
  refine ⟨hN0, hD12_ne, hD21_ne, ⟨hBij, hA, hSpec, hW, hWSucc, hΦ₀_rk, hΦ₀_inv, hCop⟩,
    hH₀_ne, ?_⟩
  obtain ⟨hΦ₀_eq, _, Q₂, Ωc, wtQ₁, wtQ₂, M, Mc, Y, H, C, _, _, _, _, hM_eq, _, hΨ₀Φ₀, _, _,
    hH_inv, hC_ord, hH_ord, _, _, _, _, _⟩ :=
    theorem_first_order_perturbation_ge_two hρ hBij hA hSpec hW hWSucc hΦ₀_rk hΦ₀_inv hCop
  have hMwtQQ : M * wtQ₁ * Q₁ = (1 / 2 : ℂ) • 1 :=
    mul_wtQ1_Q1_eq_half_one rfl hΦ₀_eq hΨ₀Φ₀
  have hhatB10_eq : jordanHatB Ξ Ξc D ρ ρ ⟨0, by decide⟩ ρ = Matrix.of (fun _ _ ↦ 1) := by
    rw [jordanHatB_def, hG0, Matrix.mul_zero, add_zero]
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
    subst hu hv; rw [jordanB_apply, hD11]; simp [D₁₁, ρ]
  have hBRho2_eq : jordanHatBRho2 Ξ Ξc D ρ hρ = 0 := by
    rw [jordanHatBRho2_def]
    have h1 : jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) ⟨1, Nat.succ_lt_succ hρ⟩ = 0 := by
      ext u v
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
      subst hu hv; rw [jordanB_apply, hD11]; simp [D₁₁, ρ]
    have h2 : jordanB Ξ Ξc D ρ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
        (Fin.last ρ.1) 0 = 0 := by
      ext u v
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s, ρ] at this; omega)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
      subst hu hv; rw [jordanB_apply, hD11]; simp [D₁₁, ρ]
    have h3 : jordanWTopRight Ξ Ξc D ρ * jordanFirstOrderC Ξ Ξc D ρ hρ = 0 := by
      ext a b; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ isEmptyElim x
    have h4 : (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p.1.1 (Fin.last ρ.1)
        ⟨1, Nat.succ_lt_succ (lt_trans hρ p.1.2)⟩ u p.2) * jordanG Ξ Ξc D ρ ρ = 0 := by
      rw [hG0, Matrix.mul_zero]
    rw [h1, h3, h4]
    dsimp only
    rw [h2, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero, add_zero]
  have hΔ₁₁_ne : firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ ≠ 0 := by
    rw [show firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ =
        firstOrderDeltaBlock Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ Ω from rfl, firstOrderDeltaBlock_def]
    simp only [Ω, Matrix.one_mul, Matrix.mul_one, hBRho2_eq, Matrix.mul_zero,
      Matrix.zero_mul, add_zero]
    have h1Q : jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ *
        Q₁ = Q₁ := by
      rw [show (⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ : Fin (ρ.1 + 1)) =
        ⟨0, by decide⟩ from Fin.ext (by simp [ρ]), hhatB10_eq]
      ext u j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)]
      · simp [hQ₁_eq]
      · intro v _ hv
        have : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
        exact absurd this hv
    rw [Matrix.mul_assoc wtQ₁ _ Q₁, h1Q, ← Matrix.mul_assoc M wtQ₁ Q₁, hMwtQQ]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00
  have hH₁_ne : jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 (.inl ⟨1, 1, ⟨0, by decide⟩⟩)) 0
    rw [jordanFirstOrderH1_def, Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply] at hval
    have ht1 : (jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
        firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω)) (.inl ⟨1, 1, ⟨0, by decide⟩⟩) 0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun x _ ↦ ?_]
      · simp
      · simp only [jordanWtXi_apply, Ξ, fromRows_apply_inl, Matrix.one_apply]
        have hne : (⟨1, 1, ⟨0, by decide⟩⟩ : JordanIdx s) ≠ ⟨x.1, 0, x.2⟩ := fun h ↦ by
          have hsnd := congrArg (fun p : JordanIdx s ↦ p.2.1.1) h
          simp at hsnd
        simp [hne]
    have ht2 : (jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * (Q₂ * Y))
        (.inl ⟨1, 1, ⟨0, by decide⟩⟩) 0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun x _ ↦ ?_]
      · simp
      · simp only [jordanWtXi_apply, Ξ, fromRows_apply_inl, Matrix.one_apply]
        have hne : (⟨1, 1, ⟨0, by decide⟩⟩ : JordanIdx s) ≠ ⟨x.1, 0, x.2⟩ := fun h ↦ by
          have hsnd := congrArg (fun p : JordanIdx s ↦ p.2.1.1) h
          simp at hsnd
        simp [hne]
    have ht3 : (jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω))
        (.inl ⟨1, 1, ⟨0, by decide⟩⟩) 0 = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨⟨1, le_rfl⟩, ⟨0, by decide⟩⟩
          (Finset.mem_univ _)]
        · simp [jordanWtXiSecond_apply, jordanStackIG_apply, Ξ, hQ₁_eq, Ω, ρ]
        · intro x _ hx; exact absurd (hT_uniq x) hx
      · intro v _ hv
        have : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s, ρ] at this; omega)
        exact absurd this hv
    rw [ht1, ht2, ht3, zero_add, zero_add] at hval
    exact one_ne_zero hval
  have h1_eq : ((1 : ℂ) / (↑↑ρ + 1)) = (1 : ℂ) / 2 := by simp [ρ]; norm_num
  have h3_eq : ((3 : ℂ) / (↑↑ρ + 1)) = (3 : ℂ) / 2 := by simp [ρ]; norm_num
  have h2_eq : ((2 : ℂ) / (↑↑ρ + 1)) = (2 : ℂ) / 2 := by simp [ρ]; norm_num
  have hC_ord' : (fun t ↦ C t - ((0 : ℂ) • 1 + ((t : ℂ) ^ ((1 : ℂ) / 2)) • Ω +
        ((t : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 • firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁))
      =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ) ^ ((3 : ℂ) / 2) := by
    simpa only [h1_eq, h3_eq, Ω, Φ₀, Q₁] using hC_ord
  have hH_ord' : (fun t ↦
        H t - (H₀ + ((t : ℂ) ^ ((1 : ℂ) / 2)) • jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y))
      =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ) ^ ((2 : ℂ) / 2) := by
    simpa only [h1_eq, h2_eq, Ω, Φ₀, Q₁, H₀] using hH_ord
  exact ⟨Q₂, Ωc, wtQ₁, wtQ₂, M, Mc, Y, H, C, hΔ₁₁_ne, hH₁_ne, hH_inv, hC_ord', hH_ord'⟩

end Papers.arxiv_2311_12219
