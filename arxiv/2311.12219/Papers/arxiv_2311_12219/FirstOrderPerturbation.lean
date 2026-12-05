/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.FirstOrderSylvester

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# First Fractional-Order Invariant Subspace Perturbation and Semisimple Specialization

Formalizes Section 4 (`lines 2002-2093`, `2128-2172`) of Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`), covering closed-form `H_0`,
`H_1`, `(\ref{ordh})`, Theorem `\label{thm1st}` (`0 < ρ.1`), the repaired `\rho = 1` (`ρ.1 = 0`)
first-order theorem, and the semisimple eigenvalue specialization under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`, Section 4):
`(\ref{ordh})` (`lines 1700-1703`), `lines 2002-2093`, and `lines 2128-2172`.
Example `\label{ex1}`, Errata 3a/3b counterexamples, and non-vacuity witnesses live in
`FirstOrderExamples.lean`.

## Formalization Notes

1. **Erratum 3a (`\rho = 1` omitted Riccati derivative)**: when `\rho_{\mathrm{paper}} = 1`
   (`ρ.1 = 0`), `t = z^1 = z`, so `P(t) = z P_1 + O(z^2)` contributes at first order both in
   `V(z)` via `M'(0) = D_{12} P_1` and in `H(t) = (\Xi + \Xi_c P(t)) \wt X(t) \wh\Phi_1(t)` via
   `\Xi_c P_1 \wt G \wt\Phi_1` (`theorem_first_order_perturbation_rho_one`).
2. **Erratum 3b (subscript typo `\wh B_{\rho-1,\rho}^{(\rho-1,\rho)}` in `H_1`)**: `lines 2054,
   2058, 2063, 2162` print `\wh B_{\rho-1,\rho}^{(\rho-1,\rho)}` for
   `\wh B_{\rho-1,1}^{(\rho-1,\rho)}` (`lines 1903, 2036`), repaired in `firstOrderStackC` and
   `jordanFirstOrderPhi1`.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter Topology Asymptotics
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-! ### 1. Fractional-power, asymptotic, and matrix derivative helpers -/

private lemma cpow_nat_div_eq_rpow {t : ℝ} (ht : 0 ≤ t) (N d : ℕ) :
    (t : ℂ) ^ (((N : ℕ) : ℂ) / ((d : ℕ) : ℂ)) = ((t ^ ((N : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
  have hcast : (((N : ℕ) : ℂ) / ((d : ℕ) : ℂ)) = ((((N : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_cpow ht]

private lemma cpow_one_div_succ_eq_rpow_inv {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    (t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)) = ((t ^ ((r + 1 : ℝ)⁻¹) : ℝ) : ℂ) := by
  simpa [one_div] using cpow_nat_div_eq_rpow ht 1 (r + 1)

private lemma cpow_one_div_succ_pow_self {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ))) ^ (r + 1) = (t : ℂ) := by
  rw [cpow_one_div_succ_eq_rpow_inv ht r, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht, Nat.cast_add_one, inv_mul_cancel₀ (by positivity), Real.rpow_one]

private lemma cpow_one_div_succ_ne_zero {t : ℝ} (ht : 0 < t) (r : ℕ) :
    (t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)) ≠ 0 := by
  rw [cpow_one_div_succ_eq_rpow_inv ht.le r]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'

private lemma tendsto_cpow_one_div_succ_nhdsGT (r : ℕ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  refine (Complex.tendsto_rpow_inv_nhdsGT (r + 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simpa [Nat.cast_add_one] using (cpow_one_div_succ_eq_rpow_inv ht.le r).symm

private lemma tendsto_ofReal_nhdsGT : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
  (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma isBigO_cpow_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {N r : ℕ} (hf : f =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ N) :
    (fun t : ℝ ↦ f ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)))) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (t : ℂ) ^ (((N : ℕ) : ℂ) / (r + 1 : ℂ)) := by
  have hb := Complex.isBigO_rpow_inv_of_isBigO_pow (ρ := r + 1) hf
  have hb' : (fun t : ℝ ↦ f ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)))) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
    hb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Nat.cast_add_one, ← cpow_one_div_succ_eq_rpow_inv ht.le r])
      (Eventually.of_forall fun _ ↦ rfl)
  refine hb'.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have heq : (t : ℂ) ^ (((N : ℕ) : ℂ) / (r + 1 : ℂ)) =
      ((t ^ ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    simpa [Nat.cast_add_one] using cpow_nat_div_eq_rpow ht.le N (r + 1)
  rw [one_mul, heq, Complex.norm_real]

private lemma analyticAt_sub_linear_isBigO_pow_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    (fun z : ℂ ↦ f z - (f 0 + z • deriv f 0)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 2 := by
  obtain ⟨p, R, hp⟩ := hf
  have hp0 : p.coeff 0 = f 0 := hp.coeff_zero 1
  have hp1 : p.coeff 1 = deriv f 0 := hp.hasFPowerSeriesAt.deriv.symm
  have h2 : (fun z : ℂ ↦ f z - (f 0 + z • deriv f 0)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 2 := by
    refine (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 2).congr'
      (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_one, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_zero, one_smul, pow_one, hp0, hp1]
    simp
  exact h2.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp))

private lemma analyticAt_isBigO_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : AnalyticAt ℂ f 0) : f =O[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := by
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 one_pos
  refine Asymptotics.IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with w hw
  have hlt : ‖f w - f 0‖ < 1 := by simpa [dist_eq_norm] using hbd hw
  simpa using (show ‖f w‖ ≤ ‖f 0‖ + 1 by linarith [norm_sub_norm_le (f w) (f 0)])

private lemma isBigO_univ_sum {α ι E F : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {L : Filter α} {f : ι → α → E} {g : α → F}
    (hf : ∀ i, f i =O[L] g) : (fun x ↦ ∑ i : ι, f i x) =O[L] g :=
  (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦ hf i).congr'
    (Eventually.of_forall fun x ↦ Finset.sum_apply x Finset.univ f)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_matrix_mul {α l₁ l₂ l₃ : Type*} [Fintype l₁] [Fintype l₂] [Fintype l₃]
    {L : Filter α} {A : α → Matrix l₁ l₂ ℂ} {B : α → Matrix l₂ l₃ ℂ} {f g : α → ℂ}
    (hA : A =O[L] f) (hB : B =O[L] g) : (fun x ↦ A x * B x) =O[L] fun x ↦ f x * g x := by
  rw [Matrix.isBigO_iff_entrywise] at hA hB ⊢
  intro i j; simp only [Matrix.mul_apply]; exact isBigO_univ_sum fun u ↦ (hA i u).mul (hB u j)

private lemma hasDerivAt_entry_zero {l m : Type*} [Fintype l] [Fintype m]
    {F : ℂ → Matrix l m ℂ} (hF : AnalyticAt ℂ F 0) (i : l) (j : m) :
    HasDerivAt (fun z ↦ F z i j) (deriv F 0 i j) 0 := by
  rw [matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise fun a b ↦
    (analyticAt_iff.mp hF a b).differentiableAt.hasDerivAt)]
  exact (analyticAt_iff.mp hF i j).differentiableAt.hasDerivAt

private lemma hasDerivAt_matrix_mul_zero {l m p : Type*} [Fintype l] [Fintype m] [Fintype p]
    {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m p ℂ}
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) :
    HasDerivAt (fun z ↦ A z * B z) (deriv A 0 * B 0 + A 0 * deriv B 0) 0 := by
  refine hasDerivAt_matrix_of_entrywise fun i j ↦ ?_
  simpa [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      (hasDerivAt_entry_zero hA i r).mul (hasDerivAt_entry_zero hB r j)

private lemma hasDerivAt_const_matrix_mul_zero {l m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix l m ℂ) {B : ℂ → Matrix m p ℂ} (hB : AnalyticAt ℂ B 0) :
    HasDerivAt (fun z ↦ A * B z) (A * deriv B 0) 0 := by
  refine hasDerivAt_matrix_of_entrywise fun i j ↦ ?_
  simpa [Matrix.mul_apply] using HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
    (hasDerivAt_entry_zero hB r j).const_mul (A i r)

private lemma hasDerivAt_const_matrix_zero {l m : Type*} (A : Matrix l m ℂ) :
    HasDerivAt (fun _ : ℂ ↦ A) 0 0 :=
  hasDerivAt_matrix_of_entrywise fun i j ↦ hasDerivAt_const (0 : ℂ) (A i j)

private lemma deriv_comp_pow_succ_zero {l m : Type*} [Fintype l] [Fintype m]
    {M : ℂ → Matrix l m ℂ} (hM : AnalyticAt ℂ M 0) (r : ℕ) :
    deriv (fun z : ℂ ↦ M (z ^ (r + 1))) 0 = if r = 0 then deriv M 0 else 0 := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte]
    have hp : HasDerivAt (fun z : ℂ ↦ z ^ (r + 1)) 0 0 := by
      simpa [hr] using (hasDerivAt_id (0 : ℂ)).fun_pow (r + 1)
    have hc := hM.differentiableAt.hasDerivAt.scomp_of_eq (0 : ℂ) hp
      (zero_pow (Nat.succ_ne_zero r)).symm
    rw [zero_smul] at hc; exact matrix_deriv_of_hasDerivAt hc

private lemma hasDerivAt_pow_mul_zero {e : ℕ} {f : ℂ → ℂ} {f' : ℂ}
    (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
    HasDerivAt (fun z : ℂ ↦ z ^ e * f z) (if e = 0 then f' else 0) 0 := by
  by_cases he : e = 0
  · subst he; simpa using hf
  · simp only [he, ↓reduceIte]; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (d + 1)) (if d = 0 then 1 else 0) 0 := by
      by_cases hd : d = 0
      · subst hd; exact (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z : ℂ ↦ pow_one z)
      · simp only [hd, ↓reduceIte]; simpa [hd] using (hasDerivAt_id (0 : ℂ)).fun_pow (d + 1)
    have hmul := hpow.mul hf
    rw [hf0, mul_zero, zero_pow (Nat.succ_ne_zero d), zero_mul, add_zero] at hmul; exact hmul

private lemma mulVecLin_injective_iff_rank_eq_card {r c : Type*} [Fintype c]
    (M : Matrix r c ℂ) : Function.Injective M.mulVecLin ↔ M.rank = Fintype.card c := by
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℂ (c → ℂ) at hrk
  rw [Module.finrank_fintype_fun_eq_card] at hrk
  exact ⟨fun hinj ↦ by have := Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj); omega,
    fun hr ↦ LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))⟩

private lemma rank_xi_add_mul_full {n' mc' : Type*} {kk : ℕ} {ss : Fin kk → ℕ}
    [Finite n'] [Fintype mc'] [DecidableEq mc']
    {Ξ : Matrix n' (JordanIdx ss) ℂ} {Ξc : Matrix n' mc' ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') (P : Matrix mc' (JordanIdx ss) ℂ)
    {p m : Type*} [Fintype p] [Fintype m] {W : Matrix (JordanIdx ss) p ℂ} {Φ : Matrix p m ℂ}
    (hW : W.rank = Fintype.card p) (hΦ : Φ.rank = Fintype.card m) :
    ((Ξ + Ξc * P) * W * Φ).rank = Fintype.card m := by
  classical
  have _ : Fintype n' := Fintype.ofFinite n'
  have hWΦ : (W * Φ).rank = Fintype.card m := by
    rw [← mulVecLin_injective_iff_rank_eq_card, Matrix.mulVecLin_mul]
    exact ((mulVecLin_injective_iff_rank_eq_card W).mpr hW).comp
      ((mulVecLin_injective_iff_rank_eq_card Φ).mpr hΦ)
  refine le_antisymm (rank_le_card_width _) ?_
  have hleft : (jordanSigma Ξ Ξc)ᴴ * ((Ξ + Ξc * P) * W * Φ) = W * Φ := by
    have h1 : (jordanSigma Ξ Ξc)ᴴ * (Ξ + Ξc * P) = 1 := by
      rw [Matrix.mul_add, jordanSigma_conjTranspose_mul_xi hBij,
        ← Matrix.mul_assoc (jordanSigma Ξ Ξc)ᴴ Ξc P, jordanSigma_conjTranspose_mul_xiC hBij,
        Matrix.zero_mul, add_zero]
    rw [Matrix.mul_assoc (Ξ + Ξc * P) W Φ, ← Matrix.mul_assoc (jordanSigma Ξ Ξc)ᴴ, h1,
      Matrix.one_mul]
  rw [← hWΦ]
  conv_lhs => rw [← hleft]
  exact rank_mul_le_right (jordanSigma Ξ Ξc)ᴴ ((Ξ + Ξc * P) * W * Φ)

private lemma deriv_invariantBasis_eq_mul {p m mc' : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m] [Fintype mc']
    {Φ : ℂ → Matrix p m ℂ} {Φ₀ : Matrix p m ℂ} {Φc : Matrix p mc' ℂ}
    {Ψ₀ : Matrix m p ℂ} {Ψc : Matrix mc' p ℂ}
    (hΦ_an : AnalyticAt ℂ Φ 0) (hsum : Φ₀ * Ψ₀ + Φc * Ψc = 1)
    (hΨ₀Φ : ∀ᶠ z in 𝓝 (0 : ℂ), Ψ₀ * Φ z = 1) : deriv Φ 0 = Φc * (Ψc * deriv Φ 0) := by
  have hd_prod : deriv (fun z ↦ Ψ₀ * Φ z) 0 = Ψ₀ * deriv Φ 0 :=
    matrix_deriv_of_hasDerivAt (hasDerivAt_const_matrix_mul_zero Ψ₀ hΦ_an)
  have hd_zero : deriv (fun z ↦ Ψ₀ * Φ z) 0 = 0 := matrix_deriv_of_hasDerivAt
    ((hasDerivAt_const_matrix_zero (1 : Matrix m m ℂ)).congr_of_eventuallyEq hΨ₀Φ)
  have hΨ₀d : Ψ₀ * deriv Φ 0 = 0 := hd_prod.symm.trans hd_zero
  calc deriv Φ 0 = (1 : Matrix p p ℂ) * deriv Φ 0 := (Matrix.one_mul _).symm
    _ = (Φ₀ * Ψ₀ + Φc * Ψc) * deriv Φ 0 := by rw [hsum]
    _ = Φ₀ * (Ψ₀ * deriv Φ 0) + Φc * (Ψc * deriv Φ 0) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = Φc * (Ψc * deriv Φ 0) := by rw [hΨ₀d, Matrix.mul_zero, zero_add]

/-! ### 2. Closed-form `H₀`, `H₁`, block-group decomposition, and `wtX'(0)` (`lines 2051-2067`) -/

/-- Stacked matrix `[\wh B_{\rho-1,1}^{(\rho-1,\rho)} S_\rho^{-1}; 0; C]` multiplying
`\wt\Xi_{\rho-1}` in `H_1` (`lines 2063-2064`, repairing the subscript typo
`\wh B_{\rho-1,\rho}^{(\rho-1,\rho)}` to `\wh B_{\rho-1,1}^{(\rho-1,\rho)}`). -/
noncomputable def firstOrderStackC (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    Matrix (TailTopIdx s ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩)
      (Fin (s ρ)) ℂ :=
  Matrix.of fun p v ↦
    if p.1.1.1 + 1 = ρ.1 then
      (jordanHatB Ξ Ξc D ρ p.1.1 (Fin.last p.1.1.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) p.2 v
    else if hgt : ρ < p.1.1 then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨p.1.1, hgt⟩, p.2⟩ v
    else 0

/-- Definitional unfolding of `firstOrderStackC`. -/
theorem firstOrderStackC_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    firstOrderStackC Ξ Ξc D ρ hρ = Matrix.of fun p v ↦
      if p.1.1.1 + 1 = ρ.1 then
        (jordanHatB Ξ Ξc D ρ p.1.1 (Fin.last p.1.1.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) p.2 v
      else if hgt : ρ < p.1.1 then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨p.1.1, hgt⟩, p.2⟩ v
      else 0 := by rfl

/-- Entrywise formula for `firstOrderStackC`. -/
@[simp, grind =]
theorem firstOrderStackC_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1)
    (p : TailTopIdx s ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩)
    (v : Fin (s ρ)) :
    firstOrderStackC Ξ Ξc D ρ hρ p v =
      if p.1.1.1 + 1 = ρ.1 then
        (jordanHatB Ξ Ξc D ρ p.1.1 (Fin.last p.1.1.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) p.2 v
      else if hgt : ρ < p.1.1 then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨p.1.1, hgt⟩, p.2⟩ v
      else 0 := by rfl

/-- Leading constant invariant-subspace matrix `H_0 = \wt\Xi_\rho [I_{s_\rho}; G_\rho^{(\rho)}] Q_1`
(`line 2051`). -/
noncomputable def jordanFirstOrderH0 {m : Type*}
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (Q₁ : Matrix (Fin (s ρ)) m ℂ) : Matrix n m ℂ :=
  jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁

/-- Definitional unfolding of `jordanFirstOrderH0`. -/
theorem jordanFirstOrderH0_def {m : Type*}
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (Q₁ : Matrix (Fin (s ρ)) m ℂ) :
    jordanFirstOrderH0 Ξ Ξc D ρ Q₁ = jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ := by rfl

/-- Closed-form first-order matrix `H_1` (`lines 2063-2066`, valid for `0 < ρ.1`). -/
noncomputable def jordanFirstOrderH1 {m mc' : Type*} [Fintype m] [Fintype mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ)
    (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Y : Matrix mc' m ℂ) : Matrix n m ℂ :=
  jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
      firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω) +
    jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * (Q₂ * Y) +
    jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω)

/-- Definitional unfolding of `jordanFirstOrderH1`. -/
theorem jordanFirstOrderH1_def {m mc' : Type*} [Fintype m] [Fintype mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ)
    (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Y : Matrix mc' m ℂ) :
    jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y =
      jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
          firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω) +
        jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * (Q₂ * Y) +
        jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω) := by rfl

/-- First-order Jordan-coordinate coefficient `(R F \wh\Phi_\rho)'(0)` (`lines 2054-2057`). -/
noncomputable def jordanFirstOrderPhi1 {m mc' : Type*} [Fintype m] [Fintype mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ)
    (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Y : Matrix mc' m ℂ) : Matrix (JordanIdx s) m ℂ :=
  Matrix.of fun ⟨j, l, u⟩ c ↦
    if j.1 + 1 = ρ.1 ∧ l.1 = 0 then
      (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹ * (Q₁ * Ω)) u c
    else if hjeq : j = ρ then
      if l.1 = 0 then (Q₂ * Y) (u.cast (congrArg s hjeq)) c
      else if l.1 = 1 then (Q₁ * Ω) (u.cast (congrArg s hjeq)) c
      else 0
    else if hjgt : ρ < j then
      if l.1 = 0 then
        (∑ v : Fin (s ρ), jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ v * (Q₁ * Ω) v c) +
          (jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ * (Q₂ * Y)) u c
      else if l.1 = 1 then (jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ * (Q₁ * Ω)) u c
      else 0
    else 0

/-- Definitional unfolding of `jordanFirstOrderPhi1`. -/
theorem jordanFirstOrderPhi1_def {m mc' : Type*} [Fintype m] [Fintype mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ)
    (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Y : Matrix mc' m ℂ) :
    jordanFirstOrderPhi1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y = Matrix.of fun ⟨j, l, u⟩ c ↦
      if j.1 + 1 = ρ.1 ∧ l.1 = 0 then
        (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹ * (Q₁ * Ω)) u c
      else if hjeq : j = ρ then
        if l.1 = 0 then (Q₂ * Y) (u.cast (congrArg s hjeq)) c
        else if l.1 = 1 then (Q₁ * Ω) (u.cast (congrArg s hjeq)) c
        else 0
      else if hjgt : ρ < j then
        if l.1 = 0 then
          (∑ v : Fin (s ρ), jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ v * (Q₁ * Ω) v c) +
            (jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ * (Q₂ * Y)) u c
        else if l.1 = 1 then (jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ * (Q₁ * Ω)) u c
        else 0
      else 0 := by rfl

/-- Closed-form `z = 0` derivative `wtX'(0)` of `jordanWtX` for `0 < ρ.1` (`lines 1902-1930`). -/
noncomputable def firstOrderWtXDeriv (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun ⟨j, l, u⟩ q ↦
    if q.sub.1 = 1 then
      if j.1 + 1 = ρ.1 ∧ l.1 = 0 then
        (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) u q.rep
      else if _ : j = ρ then
        if l.1 = 1 ∧ (u : ℕ) = (q.rep : ℕ) then 1 else 0
      else if hjgt : ρ < j then
        if l.1 = 0 then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ q.rep
        else if l.1 = 1 then jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ u q.rep
        else 0
      else 0
    else 0

/-- Definitional unfolding of `firstOrderWtXDeriv`. -/
theorem firstOrderWtXDeriv_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    firstOrderWtXDeriv Ξ Ξc D ρ hρ = Matrix.of fun ⟨j, l, u⟩ q ↦
      if q.sub.1 = 1 then
        if j.1 + 1 = ρ.1 ∧ l.1 = 0 then
          (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) u q.rep
        else if _ : j = ρ then
          if l.1 = 1 ∧ (u : ℕ) = (q.rep : ℕ) then 1 else 0
        else if hjgt : ρ < j then
          if l.1 = 0 then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ q.rep
          else if l.1 = 1 then jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ u q.rep
          else 0
        else 0
      else 0 := by rfl

/-- Entrywise formula for `firstOrderWtXDeriv`. -/
@[simp, grind =]
theorem firstOrderWtXDeriv_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1)
    (j : Fin k) (l : Fin (j.1 + 1)) (u : Fin (s j)) (q : HatIdx2 s ρ) :
    firstOrderWtXDeriv Ξ Ξc D ρ hρ ⟨j, l, u⟩ q =
      if q.sub.1 = 1 then
        if j.1 + 1 = ρ.1 ∧ l.1 = 0 then
          (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) u q.rep
        else if _ : j = ρ then
          if l.1 = 1 ∧ (u : ℕ) = (q.rep : ℕ) then 1 else 0
        else if hjgt : ρ < j then
          if l.1 = 0 then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ q.rep
          else if l.1 = 1 then jordanGBlock Ξ Ξc D ρ ⟨j, hjgt⟩ ρ u q.rep
          else 0
        else 0
      else 0 := by rfl

private lemma firstOrderX2_inr_of_le_diff {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1) {i : { i : Fin k // ρ < i }} {l : Fin i.1.1}
    (hl : l.1 + 1 ≤ i.1.1 - ρ.1) (u : Fin (s i.1)) (q : HatIdx2 s ρ) :
    firstOrderX2 Ξ Ξc D ρ hρ (.inr ⟨i, l, u⟩) q =
      if l.1 = 0 ∧ q.sub.1 = 1 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0 := by
  rw [firstOrderX2_apply_inr]; have hi : ρ.1 < i.1.1 := i.2
  by_cases hi1 : i.1.1 = ρ.1 + 1
  · simp [hi1, show l.1 = 0 by omega, hρ, jordanGBlock_apply]
  · by_cases hl0 : l.1 = 0 <;> simp [hi1, hl0, show l.1 + 1 ≠ i.1.1 by omega, jordanGBlock_apply]

/-- Exact `z = 0` derivative of `z ↦ jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z` when `0 < ρ.1` and
`deriv X₁ 0 = firstOrderX1`, `deriv X₂ 0 = firstOrderX2`. -/
theorem deriv_jordanWtX_eq_firstOrderWtXDeriv {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1)
    {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    (hX₁_an : AnalyticAt ℂ X₁ 0) (hX₂_an : AnalyticAt ℂ X₂ 0)
    (hX₁0 : X₁ 0 = 0) (hX₂0 : X₂ 0 = 0)
    (hdX₁ : deriv X₁ 0 = firstOrderX1 Ξ Ξc D ρ)
    (hdX₂ : deriv X₂ 0 = firstOrderX2 Ξ Ξc D ρ hρ) :
    deriv (fun z ↦ jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z) 0 =
      firstOrderWtXDeriv Ξ Ξc D ρ hρ := by
  refine matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise fun ⟨j, l, u⟩ q ↦ ?_)
  rcases lt_trichotomy j ρ with hj | rfl | hj
  · simp_rw [jordanWtX_apply_lt Ξ Ξc D ρ _ _ _ hj]
    have hd := hasDerivAt_pow_mul_zero (e := l.1)
      (hasDerivAt_entry_zero hX₁_an ⟨⟨j, hj⟩, l, u⟩ q) (by simp [hX₁0])
    refine hd.congr_deriv ?_
    rw [hdX₁, firstOrderX1_apply, firstOrderWtXDeriv_apply]
    simp only [hj.ne, hj.not_gt, ↓reduceDIte]
    have hj_lt : j.1 < ρ.1 := hj
    by_cases h1 : j.1 + 1 = ρ.1 ∧ l.1 = 0
    · simp [h1.1, h1.2, eq_comm (a := (1 : ℕ))]
    · by_cases hlz : l.1 = 0
      · simp [hlz, show j.1 + 1 ≠ ρ.1 from fun h ↦ h1 ⟨h, hlz⟩]
      · simp [hlz]
  · simp_rw [jordanWtX_apply_eq]
    by_cases hcond : l = q.sub ∧ u = q.rep
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hd : HasDerivAt (fun z : ℂ ↦ z ^ q.sub.1) (if q.sub.1 = 1 then 1 else 0) 0 := by
        by_cases hl0 : q.sub.1 = 0
        · simpa [hl0] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
        · by_cases hl1 : q.sub.1 = 1
          · simpa [hl1] using (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
              (Eventually.of_forall fun z : ℂ ↦ pow_one z)
          · simp only [hl1, ↓reduceIte]
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hl0
            have hd0 : d ≠ 0 := fun h ↦ hl1 (by omega)
            rw [hd]
            have hp := (hasDerivAt_id (0 : ℂ)).fun_pow (d + 1)
            simpa [hd0] using hp
      refine hd.congr_deriv ?_
      simp [firstOrderWtXDeriv_apply]
    · simp only [hcond, ↓reduceIte]
      refine (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_deriv ?_
      rw [firstOrderWtXDeriv_apply]
      by_cases hq1 : q.sub.1 = 1
      · have hnot : ¬ (l.1 = 1 ∧ (u : ℕ) = (q.rep : ℕ)) := fun ⟨hl1, hu⟩ ↦
          hcond ⟨Fin.ext (hl1.trans hq1.symm), Fin.ext hu⟩
        simp [hq1, hnot]
      · simp [hq1]
  · by_cases hl0 : l.1 = 0
    · simp_rw [jordanWtX_apply_gt_zero Ξ Ξc D ρ _ _ _ hj hl0]
      let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
      have hsum_d : HasDerivAt (fun z ↦ ∑ i : { i : Fin k // i < ρ }, ∑ v : Fin (s i.1),
          jordanG Ξ Ξc D ρ i.1 ⟨⟨j, hj⟩, u⟩ v * X₁ z ⟨i, 0, v⟩ q)
          (∑ i : { i : Fin k // i < ρ }, ∑ v : Fin (s i.1),
            jordanG Ξ Ξc D ρ i.1 ⟨⟨j, hj⟩, u⟩ v * firstOrderX1 Ξ Ξc D ρ ⟨i, 0, v⟩ q) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
        have h := (hasDerivAt_entry_zero hX₁_an ⟨i, 0, v⟩ q).const_mul
          (jordanG Ξ Ξc D ρ i.1 ⟨⟨j, hj⟩, u⟩ v)
        rwa [hdX₁] at h
      have hx2_d : HasDerivAt (fun z ↦ X₂ z (.inl ⟨⟨j, hj⟩, u⟩) q)
          (firstOrderX2 Ξ Ξc D ρ hρ (.inl ⟨⟨j, hj⟩, u⟩) q) 0 := by
        have h := hasDerivAt_entry_zero hX₂_an (.inl ⟨⟨j, hj⟩, u⟩) q; rwa [hdX₂] at h
      refine ((hsum_d.add (hasDerivAt_const 0 _)).add hx2_d).congr_deriv ?_
      rw [Finset.sum_eq_single ⟨ρPrev, Nat.sub_lt hρ Nat.one_pos⟩]
      · rw [firstOrderWtXDeriv_apply, firstOrderX2_apply_inl]
        have hj_gt : ρ.1 < j.1 := hj
        simp only [show j.1 + 1 ≠ ρ.1 by omega, hl0, false_and, ↓reduceIte, hj.ne', hj,
          ↓reduceDIte, add_zero]
        by_cases hq1 : q.sub.1 = 1
        · simp only [hq1, ↓reduceIte, firstOrderX1_apply, Fin.val_zero, zero_add,
            show ρPrev.1 + 1 = ρ.1 from Nat.sub_add_cancel hρ, and_self, jordanFirstOrderC_def,
            Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply]
          exact add_comm _ _
        · simp only [hq1, ↓reduceIte, firstOrderX1_apply, Fin.val_zero, zero_add]
          rw [show (∑ v : Fin (s ρPrev), jordanG Ξ Ξc D ρ ρPrev ⟨⟨j, hj⟩, u⟩ v *
              if ρPrev.1 + 1 = ρ.1 ∧ 1 = q.sub.1 then
                (jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) v q.rep
              else 0) = 0 from Finset.sum_eq_zero fun v _ ↦ by
            simp [show (1 : ℕ) ≠ q.sub.1 from fun h ↦ hq1 h.symm], zero_add]
      · intro i _ hi; refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [firstOrderX1_apply,
          show i.1.1 + 1 ≠ ρ.1 from fun h ↦ hi (Subtype.ext (Fin.ext (by simp [ρPrev]; omega)))]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp_rw [jordanWtX_apply_gt_pos Ξ Ξc D ρ _ _ _ hj hl0]
      let mIdx : Fin j.1 :=
        ⟨l.1 - 1, by have := l.isLt; have := Nat.pos_of_ne_zero hl0; omega⟩
      have hd := hasDerivAt_pow_mul_zero (e := l.1 - (j.1 - ρ.1))
        (hasDerivAt_entry_zero hX₂_an (.inr ⟨⟨j, hj⟩, mIdx, u⟩) q) (by simp [hX₂0])
      refine hd.congr_deriv ?_
      rw [hdX₂, firstOrderWtXDeriv_apply]
      have hj_gt : ρ.1 < j.1 := hj
      simp only [show j.1 + 1 ≠ ρ.1 by omega, false_and, ↓reduceIte, hj.ne', hj, ↓reduceDIte, hl0]
      by_cases hl1 : l.1 = 1
      · have hexp0 : l.1 - (j.1 - ρ.1) = 0 := by omega
        rw [firstOrderX2_inr_of_le_diff hρ (by simp [mIdx]; omega)]
        rw [hexp0]; simp [hl1, mIdx, jordanGBlock_apply]
      · by_cases hle : l.1 ≤ j.1 - ρ.1
        · rw [firstOrderX2_inr_of_le_diff hρ (by simp [mIdx]; omega)]
          simp [hl1, show mIdx.1 ≠ 0 by simp [mIdx]; omega]
        · simp [hl1, show l.1 - (j.1 - ρ.1) ≠ 0 by omega]

private lemma xi_mul_firstOrderWtXDeriv_apply (Ξ : Matrix n (JordanIdx s) ℂ)
    (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1)
    (r : n) (q : HatIdx2 s ρ) :
    (Ξ * firstOrderWtXDeriv Ξ Ξc D ρ hρ) r q =
      if q.sub.1 = 1 then
        (jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
            firstOrderStackC Ξ Ξc D ρ hρ +
          jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ) r q.rep
      else 0 := by
  let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
  by_cases hq1 : q.sub.1 = 1
  · simp only [hq1, ↓reduceIte, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sigma,
      Fintype.sum_prod_type]
    have hL : (∑ j : Fin k, ∑ l : Fin (j.1 + 1), ∑ u : Fin (s j),
        Ξ r ⟨j, l, u⟩ * firstOrderWtXDeriv Ξ Ξc D ρ hρ ⟨j, l, u⟩ q) =
        ∑ j : Fin k, ((if ρPrev ≤ j then ∑ u : Fin (s j), Ξ r ⟨j, 0, u⟩ *
          (if j.1 + 1 = ρ.1 then
            (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) u q.rep
          else if hjgt : ρ < j then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ q.rep
          else 0) else 0) +
          (if hjge : ρ ≤ j then ∑ u : Fin (s j),
            Ξ r ⟨j, ⟨1, Nat.succ_lt_succ (lt_of_lt_of_le hρ hjge)⟩, u⟩ *
              jordanStackIG Ξ Ξc D ρ ⟨⟨j, hjge⟩, u⟩ q.rep else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy j ρ with hj | rfl | hj
      · have hj_lt : j.1 < ρ.1 := hj
        simp only [show ¬ ρ ≤ j from hj.not_ge, ↓reduceDIte, add_zero]
        by_cases hprev : j.1 + 1 = ρ.1
        · have hge : ρPrev ≤ j := by change ρ.1 - 1 ≤ j.1; omega
          simp only [hge, ↓reduceIte, hprev]
          rw [Finset.sum_eq_single (0 : Fin (j.1 + 1))]
          · exact Finset.sum_congr rfl fun u _ ↦ by
              simp [firstOrderWtXDeriv_apply, hq1, hprev]
          · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun u _ ↦ by
              simp [firstOrderWtXDeriv_apply, hq1, Fin.val_eq_zero_iff.not.mpr hl0, hj.ne,
                hj.not_gt]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        · have hnge : ¬ ρPrev ≤ j := by change ¬ (ρ.1 - 1 ≤ j.1); omega
          simp only [hnge, ↓reduceIte]
          exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun u _ ↦ by
            simp [firstOrderWtXDeriv_apply, hq1, hprev, hj.ne, hj.not_gt]
      · have hge1 : ρPrev ≤ j := by change j.1 - 1 ≤ j.1; omega
        simp only [hge1, le_rfl, ↓reduceIte, ↓reduceDIte, show j.1 + 1 ≠ j.1 by omega,
          lt_irrefl, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single (⟨1, Nat.succ_lt_succ hρ⟩ : Fin (j.1 + 1))]
        · exact Finset.sum_congr rfl fun u _ ↦ by
            simp [firstOrderWtXDeriv_apply, hq1, jordanStackIG_apply]
        · exact fun l _ hl1 ↦ Finset.sum_eq_zero fun u _ ↦ by
            simp [firstOrderWtXDeriv_apply, hq1, show l.1 ≠ 1 from fun h ↦ hl1 (Fin.ext h)]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · have hj_gt : ρ.1 < j.1 := hj
        have hge1 : ρPrev ≤ j := by change ρ.1 - 1 ≤ j.1; omega
        have hge2 : ρ ≤ j := hj.le
        let lOne : Fin (j.1 + 1) := ⟨1, Nat.succ_lt_succ (lt_trans hρ hj_gt)⟩
        have h01 : (0 : Fin (j.1 + 1)) ≠ lOne := fun h ↦ by
          have := congrArg Fin.val h; simp [lOne] at this
        simp only [hge1, hge2, ↓reduceIte, ↓reduceDIte, show j.1 + 1 ≠ ρ.1 by omega, hj]
        rw [Finset.sum_eq_add (0 : Fin (j.1 + 1)) lOne h01]
        · congr 1
          · exact Finset.sum_congr rfl fun u _ ↦ by
              simp [firstOrderWtXDeriv_apply, hq1, show j.1 + 1 ≠ ρ.1 by omega, hj.ne', hj]
          · exact Finset.sum_congr rfl fun u _ ↦ by
              simp [firstOrderWtXDeriv_apply, hq1, lOne, show j.1 + 1 ≠ ρ.1 by omega,
                hj.ne', hj, jordanStackIG_apply]
        · exact fun l _ hl ↦ Finset.sum_eq_zero fun u _ ↦ by
            simp [firstOrderWtXDeriv_apply, hq1, show j.1 + 1 ≠ ρ.1 by omega, hj.ne', hj,
              Fin.val_eq_zero_iff.not.mpr hl.1, show l.1 ≠ 1 from fun h ↦ hl.2 (Fin.ext h)]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hL, Finset.sum_add_distrib]
    congr 1
    · refine (Fintype.sum_subtype_add_sum_subtype (p := fun j : Fin k ↦ ρPrev ≤ j)
        (f := fun j ↦ if ρPrev ≤ j then ∑ u : Fin (s j), Ξ r ⟨j, 0, u⟩ *
          (if j.1 + 1 = ρ.1 then
            (jordanHatB Ξ Ξc D ρ j (Fin.last j.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) u q.rep
          else if hjgt : ρ < j then jordanFirstOrderC Ξ Ξc D ρ hρ ⟨⟨j, hjgt⟩, u⟩ q.rep
          else 0) else 0)).symm.trans ?_
      rw [add_comm, Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by simp [hj]), zero_add]
      exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj, firstOrderStackC_apply]
    · refine (Fintype.sum_subtype_add_sum_subtype (p := fun j : Fin k ↦ ρ ≤ j)
        (f := fun j ↦ if hjge : ρ ≤ j then ∑ u : Fin (s j),
          Ξ r ⟨j, ⟨1, Nat.succ_lt_succ (lt_of_lt_of_le hρ hjge)⟩, u⟩ *
            jordanStackIG Ξ Ξc D ρ ⟨⟨j, hjge⟩, u⟩ q.rep else 0)).symm.trans ?_
      rw [add_comm, Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by simp [hj]), zero_add]
      exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  · simp only [hq1, ↓reduceIte, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun ⟨j, l, u⟩ _ ↦ by simp [firstOrderWtXDeriv_apply, hq1]

private lemma firstOrderWtXDeriv_mul_companion_add_wtG_mul {m mc' : Type*}
    [Fintype m] [DecidableEq m] [Fintype mc'] [DecidableEq mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ)
    (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Ωc : Matrix mc' mc' ℂ) (Y : Matrix mc' m ℂ) :
    firstOrderWtXDeriv Ξ Ξc D ρ hρ * jordanCompanionBasis s ρ Q₁ Ω +
      jordanWtG Ξ Ξc D ρ * (jordanCompanionBasis s ρ Q₂ Ωc * Y) =
      jordanFirstOrderPhi1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y := by
  let lOne : Fin (ρ.1 + 1) := ⟨1, Nat.succ_lt_succ hρ⟩
  ext ⟨j, l, u⟩ c
  have h1 : (firstOrderWtXDeriv Ξ Ξc D ρ hρ * jordanCompanionBasis s ρ Q₁ Ω) ⟨j, l, u⟩ c =
      ∑ v : Fin (s ρ), firstOrderWtXDeriv Ξ Ξc D ρ hρ ⟨j, l, u⟩ ⟨lOne, v⟩ * (Q₁ * Ω) v c := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
      firstOrderWtXDeriv Ξ Ξc D ρ hρ ⟨j, l, u⟩ ⟨x.1, x.2⟩ *
        jordanCompanionBasis s ρ Q₁ Ω ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single lOne]
    · simp [lOne]
    · exact fun m' _ hm' ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [firstOrderWtXDeriv_apply, show m'.1 ≠ 1 from fun h ↦ hm' (Fin.ext h)]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have h2 : (jordanWtG Ξ Ξc D ρ * (jordanCompanionBasis s ρ Q₂ Ωc * Y)) ⟨j, l, u⟩ c =
      ∑ v : Fin (s ρ), jordanWtG Ξ Ξc D ρ ⟨j, l, u⟩ ⟨0, v⟩ * (Q₂ * Y) v c := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
      jordanWtG Ξ Ξc D ρ ⟨j, l, u⟩ ⟨x.1, x.2⟩ *
        (jordanCompanionBasis s ρ Q₂ Ωc * Y) ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (ρ.1 + 1))]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1; simp [Matrix.mul_apply, Matrix.one_apply]
    · exact fun m' _ hm' ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [jordanWtG_apply, Fin.val_eq_zero_iff.not.mpr hm']
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [Matrix.add_apply, h1, h2, jordanFirstOrderPhi1_def, Matrix.of_apply]
  rcases lt_trichotomy j ρ with hj | rfl | hj
  · simp only [firstOrderWtXDeriv_apply, lOne, ↓reduceIte, hj.ne, hj.not_gt, ↓reduceDIte,
      jordanWtG_apply, Fin.val_zero, and_true]
    by_cases hcond : j.1 + 1 = ρ.1 ∧ l.1 = 0 <;> simp [hcond, Matrix.mul_apply]
  · simp only [firstOrderWtXDeriv_apply, lOne, ↓reduceIte, show ¬ (j.1 + 1 = j.1 ∧ l.1 = 0) by
      omega, ↓reduceDIte, jordanWtG_apply, Fin.val_zero, and_true, Fin.cast_eq_self]
    by_cases hl0 : l.1 = 0
    · simp only [hl0, ↓reduceIte, Nat.zero_ne_one, false_and, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Fin.ext_iff.not.mp hv.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    · by_cases hl1 : l.1 = 1
      · simp only [hl1, ↓reduceIte, true_and]
        rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Fin.ext_iff.not.mp hv.symm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp
      · simp [hl0, hl1]
  · have hj_gt : ρ.1 < j.1 := hj
    simp only [firstOrderWtXDeriv_apply, lOne, ↓reduceIte, show j.1 + 1 ≠ ρ.1 by omega, false_and,
      hj.ne', hj, ↓reduceDIte, jordanWtG_apply, Fin.val_zero, and_true]
    by_cases hl0 : l.1 = 0
    · simp [hl0, Matrix.mul_apply]
    · by_cases hl1 : l.1 = 1 <;> simp [hl0, hl1, Matrix.mul_apply]

/-- Block-group sum equivalence `L2054-2057 = L2063-2066`:
`\sum_{i=1}^k \Xi_i \Phi_{1, i} = \Xi \Phi_1 = H_1`. -/
theorem jordanFirstOrderH1_eq_sum_colGroup {m mc' : Type*} [Fintype m] [Fintype mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ)
    (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Y : Matrix mc' m ℂ) :
    Ξ * jordanFirstOrderPhi1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y = jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y ∧
      jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y =
        ∑ i : Fin k, jordanColGroup Ξ i *
          jordanGroupProj s i (jordanFirstOrderPhi1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y) := by
  classical
  suffices h : Ξ * jordanFirstOrderPhi1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y =
      jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y by
    exact ⟨h, h.symm.trans (xi_mul_eq_sum_jordanColGroup Ξ _)⟩
  rw [← firstOrderWtXDeriv_mul_companion_add_wtG_mul Ξ Ξc D ρ hρ Q₁ Ω Q₂ 0 Y, Matrix.mul_add,
    ← Matrix.mul_assoc Ξ (jordanWtG Ξ Ξc D ρ), ← Matrix.mul_assoc (Ξ * jordanWtG Ξ Ξc D ρ),
    xi_mul_jordanWtG_mul_companion, Matrix.mul_assoc _ Q₂ Y, ← Matrix.mul_assoc Ξ]
  have h1 : (Ξ * firstOrderWtXDeriv Ξ Ξc D ρ hρ) * jordanCompanionBasis s ρ Q₁ Ω =
      jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
          firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω) +
        jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω) := by
    let lOne : Fin (ρ.1 + 1) := ⟨1, Nat.succ_lt_succ hρ⟩
    ext r c; rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
      (Ξ * firstOrderWtXDeriv Ξ Ξc D ρ hρ) r ⟨x.1, x.2⟩ *
        jordanCompanionBasis s ρ Q₁ Ω ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single lOne]
    · simp only [xi_mul_firstOrderWtXDeriv_apply, lOne, ↓reduceIte, jordanCompanionBasis_apply,
        pow_one, ← Matrix.add_mul]
      rw [← Matrix.mul_apply]
    · exact fun m' _ hm' ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [xi_mul_firstOrderWtXDeriv_apply, show m'.1 ≠ 1 from fun h ↦ hm' (Fin.ext h)]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [h1, jordanFirstOrderH1_def]; abel

/-- Exact `z = 0` derivative `(\Xi \wt X \wh\Phi_\rho)'(0) = H_1` for `0 < ρ.1`
(`lines 2048-2066`). -/
theorem deriv_xi_mul_jordanWtX_mul_eq_H1 {m mc' : Type*} [Fintype m] [DecidableEq m]
    [Fintype mc'] [DecidableEq mc']
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ}
    {ρ : Fin k} (hρ : 0 < ρ.1)
    {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Φhat : ℂ → Matrix (HatIdx2 s ρ) m ℂ}
    {Q₁ : Matrix (Fin (s ρ)) m ℂ} {Ω : Matrix m m ℂ}
    {Q₂ : Matrix (Fin (s ρ)) mc' ℂ} {Ωc : Matrix mc' mc' ℂ} {Y : Matrix mc' m ℂ}
    (hX₁_an : AnalyticAt ℂ X₁ 0) (hX₂_an : AnalyticAt ℂ X₂ 0) (hΦ_an : AnalyticAt ℂ Φhat 0)
    (hX₁0 : X₁ 0 = 0) (hX₂0 : X₂ 0 = 0)
    (hΦ0 : Φhat 0 = jordanCompanionBasis s ρ Q₁ Ω)
    (hdX₁ : deriv X₁ 0 = firstOrderX1 Ξ Ξc D ρ)
    (hdX₂ : deriv X₂ 0 = firstOrderX2 Ξ Ξc D ρ hρ)
    (hdΦ : deriv Φhat 0 = jordanCompanionBasis s ρ Q₂ Ωc * Y) :
    deriv (fun z ↦ Ξ * jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z * Φhat z) 0 =
      jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y := by
  let wtX := fun z ↦ jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z
  have hwtX_an : AnalyticAt ℂ wtX 0 := analyticAt_jordanWtX Ξ Ξc D ρ hX₁_an hX₂_an
  have hwtX0 : wtX 0 = jordanWtG Ξ Ξc D ρ := by simp [wtX, hX₁0, hX₂0, jordanWtX_zero]
  have hd_wtX : deriv wtX 0 = firstOrderWtXDeriv Ξ Ξc D ρ hρ :=
    deriv_jordanWtX_eq_firstOrderWtXDeriv hρ hX₁_an hX₂_an hX₁0 hX₂0 hdX₁ hdX₂
  have hd_prod : HasDerivAt (fun z ↦ wtX z * Φhat z)
      (firstOrderWtXDeriv Ξ Ξc D ρ hρ * jordanCompanionBasis s ρ Q₁ Ω +
        jordanWtG Ξ Ξc D ρ * (jordanCompanionBasis s ρ Q₂ Ωc * Y)) 0 := by
    simpa [hwtX0, hΦ0, hd_wtX, hdΦ] using hasDerivAt_matrix_mul_zero hwtX_an hΦ_an
  have hd_xi : HasDerivAt (fun z ↦ Ξ * (wtX z * Φhat z))
      (Ξ * jordanFirstOrderPhi1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y) 0 := by
    rw [← firstOrderWtXDeriv_mul_companion_add_wtG_mul Ξ Ξc D ρ hρ Q₁ Ω Q₂ Ωc Y]
    have h : HasDerivAt (fun z ↦ Ξ * (wtX z * Φhat z)) (Ξ * deriv (fun z ↦ wtX z * Φhat z) 0) 0 :=
      hasDerivAt_const_matrix_mul_zero Ξ (analyticAt_fun_mul hwtX_an hΦ_an)
    rwa [matrix_deriv_of_hasDerivAt hd_prod] at h
  simp_rw [Matrix.mul_assoc]
  exact (matrix_deriv_of_hasDerivAt hd_xi).trans
    (jordanFirstOrderH1_eq_sum_colGroup Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y).1

/-! ### 3. Eigenvector/generalized-eigenvector relations and Theorem `\label{thm1st}` (`0 < ρ.1`) -/

private lemma mul_jordanWtXi {n' mc' : Type*} {kk : ℕ} {ss : Fin kk → ℕ}
    [Fintype n'] [Fintype mc'] [DecidableEq mc']
    {A : Matrix n' n' ℂ} {Ξ : Matrix n' (JordanIdx ss) ℂ}
    {Ξc : Matrix n' mc' ℂ} {A₂₂ : Matrix mc' mc' ℂ} {lam₀ : ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp ss) 0 0 A₂₂)
    (i : Fin kk) : A * jordanWtXi Ξ i = lam₀ • jordanWtXi Ξ i := by
  classical
  have hAΞ := (jordanInv_mul_A_fromCols_eq hBij hA).2.1
  ext r p
  have hcol := congrFun (congrFun hAΞ r) ⟨p.1.1, 0, p.2⟩
  rw [Matrix.mul_apply, Matrix.mul_apply] at hcol
  rw [Matrix.mul_apply]; simp only [jordanWtXi_apply, Matrix.smul_apply, smul_eq_mul]
  refine hcol.trans ?_
  rw [Finset.sum_eq_single ⟨p.1.1, 0, p.2⟩]
  · simp [mul_comm]
  · exact fun q _ hq ↦ by simp [Matrix.one_apply_ne hq]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma mul_jordanWtXiSecond {n' mc' : Type*} {kk : ℕ} {ss : Fin kk → ℕ}
    [Fintype n'] [Fintype mc'] [DecidableEq mc']
    {A : Matrix n' n' ℂ} {Ξ : Matrix n' (JordanIdx ss) ℂ}
    {Ξc : Matrix n' mc' ℂ} {A₂₂ : Matrix mc' mc' ℂ} {lam₀ : ℂ} {ρ : Fin kk} (hρ : 0 < ρ.1)
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp ss) 0 0 A₂₂) :
    A * jordanWtXiSecond Ξ ρ hρ = lam₀ • jordanWtXiSecond Ξ ρ hρ + jordanWtXi Ξ ρ := by
  classical
  have hAΞ := (jordanInv_mul_A_fromCols_eq hBij hA).2.1
  ext r p
  let q1 : JordanIdx ss := ⟨p.1.1, ⟨1, Nat.succ_lt_succ (lt_of_lt_of_le hρ p.1.2)⟩, p.2⟩
  let q0 : JordanIdx ss := ⟨p.1.1, 0, p.2⟩
  have hne : q1 ≠ q0 := fun h ↦ by
    have := congrArg (fun x : JordanIdx ss ↦ x.2.1.1) h; simp [q1, q0] at this
  have hcol := congrFun (congrFun hAΞ r) q1
  rw [Matrix.mul_apply, Matrix.mul_apply] at hcol
  rw [Matrix.mul_apply]; simp only [jordanWtXiSecond_apply, jordanWtXi_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine hcol.trans ?_
  rw [Finset.sum_eq_add q1 q0 hne]
  · simp [q1, q0, mul_comm]
  · intro q _ hq
    have hne1 : q ≠ q1 := hq.1
    have hnot0 : ¬ (q.1 = p.1.1 ∧ q.2.1.1 + 1 = 1 ∧ (q.2.2 : ℕ) = (p.2 : ℕ)) := by
      rintro ⟨hj, hl, hu⟩
      apply hq.2; rcases q with ⟨jq, lq, uq⟩; dsimp only at hj hl hu; subst hj
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by
        have : lq.1 = 0 := by omega
        exact this)) (Fin.ext hu)))
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne1, smul_zero, zero_add,
      jordanNilp_apply]
    by_cases h1 : q.1 = p.1.1
    · simp [q1, h1, show ¬ (q.2.1 = 0 ∧ (q.2.2 : ℕ) = (p.2 : ℕ)) from fun ⟨hl, hu⟩ ↦
        hnot0 ⟨h1, by simp [hl], hu⟩]
    · simp [q1, h1]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma range_jordanWtXi_mono {n' : Type*} {kk : ℕ} {ss : Fin kk → ℕ}
    (Ξ : Matrix n' (JordanIdx ss) ℂ) {i j : Fin kk} (hij : i ≤ j) :
    LinearMap.range (jordanWtXi Ξ j).toLin' ≤ LinearMap.range (jordanWtXi Ξ i).toLin' := by
  rintro _ ⟨x, rfl⟩
  refine ⟨fun p ↦ if h : j ≤ p.1.1 then x ⟨⟨p.1.1, h⟩, p.2⟩ else 0, ?_⟩
  ext r
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, jordanWtXi_apply, Fintype.sum_sigma]
  refine (Fintype.sum_subtype_add_sum_subtype (p := fun b : { b : Fin kk // i ≤ b } ↦ j ≤ b.1)
    (f := fun b ↦ ∑ u : Fin (ss b.1), Ξ r ⟨b.1, 0, u⟩ *
      if h : j ≤ b.1 then x ⟨⟨b.1, h⟩, u⟩ else 0)).symm.trans ?_
  rw [add_comm, Finset.sum_eq_zero (fun ⟨b, hb⟩ _ ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hb]),
    zero_add]
  refine Fintype.sum_equiv
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, le_trans hij b.2⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun b ↦ Finset.sum_congr rfl fun u _ ↦ by simp [b.2]

private lemma companionBasis_top_of_hatV22 {m : Type*} [Fintype m] [DecidableEq m]
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {Φ₀ : Matrix (HatIdx2 s ρ) m ℂ} {Ω : Matrix m m ℂ}
    (h : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω) :
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    Φ₀ = jordanCompanionBasis s ρ Q₁ Ω ∧ jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1) := by
  intro Q₁
  obtain ⟨Q', hΦ, hS⟩ := (hatV22_mul_eq_iff_companionBasis Ξ Ξc D ρ Φ₀ Ω).mp h
  have hQ : Q' = Q₁ := by ext u c; simpa [Q₁] using (congrFun (congrFun hΦ ⟨0, u⟩) c).symm
  subst hQ; exact ⟨hΦ, hS⟩

private lemma isBigO_omega_shift_pow_three {m : Type*} [Fintype m]
    {Ωhat : ℂ → Matrix m m ℂ} {Ω Δ₁₁ : Matrix m m ℂ}
    (hΩ_an : AnalyticAt ℂ Ωhat 0) (hΩ0 : Ωhat 0 = Ω) (hdΩ : deriv Ωhat 0 = Δ₁₁) :
    (fun w : ℂ ↦ w • (Ωhat w - (Ω + w • Δ₁₁))) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 3 := by
  have h2 := analyticAt_sub_linear_isBigO_pow_two hΩ_an
  have h2' : (fun z : ℂ ↦ Ωhat z - (Ω + z • Δ₁₁)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 2 := by
    rw [← hΩ0, ← hdΩ]; exact h2
  rw [Matrix.isBigO_iff_entrywise] at h2' ⊢
  intro u v
  simpa [pow_succ'] using (Asymptotics.isBigO_refl (fun w : ℂ ↦ w) (𝓝 0)).mul (h2' u v)

private lemma isBigO_approx_residual {n' m : Type*} [Fintype n'] [Fintype m] [DecidableEq m]
    {A D : Matrix n' n' ℂ} {H₀ H₁ : Matrix n' m ℂ} {lam₀ : ℂ} {Ω Δ₁₁ : Matrix m m ℂ}
    {Ωhat : ℂ → Matrix m m ℂ} {H : ℝ → Matrix n' m ℂ} {z ord2 ord3 : ℝ → ℂ}
    (hΩ_an : AnalyticAt ℂ Ωhat 0) (hz_lim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hord32 : ord3 =O[𝓝[>] (0 : ℝ)] ord2)
    (hH_inv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (A + (t : ℂ) • D) * H t = H t * (lam₀ • 1 + z t • Ωhat (z t)) ∧
        (H t).rank = Fintype.card m)
    (hC_ord : (fun t : ℝ ↦ (lam₀ • 1 + z t • Ωhat (z t)) -
        (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)] ord3)
    (hH_ord : (fun t : ℝ ↦ H t - (H₀ + z t • H₁)) =O[𝓝[>] (0 : ℝ)] ord2) :
    (fun t : ℝ ↦ (A + (t : ℂ) • D) * (H₀ + z t • H₁) -
        (H₀ + z t • H₁) * (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)] ord2 := by
  let C : ℝ → Matrix m m ℂ := fun t ↦ lam₀ • 1 + z t • Ωhat (z t)
  let Ha : ℝ → Matrix n' m ℂ := fun t ↦ H₀ + z t • H₁
  let Ca : ℝ → Matrix m m ℂ := fun t ↦ lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁
  have hA_bd : (fun t : ℝ ↦ A + (t : ℂ) • D) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℂ) :=
    (analyticAt_isBigO_const (analyticAt_const.add
      (analyticAt_id.smul analyticAt_const))).comp_tendsto tendsto_ofReal_nhdsGT
  have hHa_bd : Ha =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℂ) :=
    (analyticAt_isBigO_const (analyticAt_const.add
      (analyticAt_id.smul analyticAt_const))).comp_tendsto hz_lim
  have hC_bd : C =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℂ) :=
    (analyticAt_isBigO_const (analyticAt_const.add
      (analyticAt_id.smul hΩ_an))).comp_tendsto hz_lim
  have hC_ord2 : (fun t ↦ C t - Ca t) =O[𝓝[>] (0 : ℝ)] ord2 := hC_ord.trans hord32
  have h1 : (fun t ↦ -((A + (t : ℂ) • D) * (H t - Ha t))) =O[𝓝[>] (0 : ℝ)] ord2 := by
    have h := (isBigO_matrix_mul hA_bd hH_ord).neg_left
    simpa only [one_mul] using h
  have h2 : (fun t ↦ (H t - Ha t) * C t) =O[𝓝[>] (0 : ℝ)] ord2 := by
    have h := isBigO_matrix_mul hH_ord hC_bd
    simpa only [mul_one] using h
  have h3 : (fun t ↦ Ha t * (C t - Ca t)) =O[𝓝[>] (0 : ℝ)] ord2 := by
    have h := isBigO_matrix_mul hHa_bd hC_ord2
    simpa only [one_mul] using h
  refine ((h1.add h2).add h3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hH_inv] with t ⟨hinv, _⟩
  dsimp only [Ha, Ca, C]
  have hid : -((A + (t : ℂ) • D) * (H t - (H₀ + z t • H₁))) +
      (H t - (H₀ + z t • H₁)) * (lam₀ • 1 + z t • Ωhat (z t)) +
      (H₀ + z t • H₁) * ((lam₀ • 1 + z t • Ωhat (z t)) - (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =
      -((A + (t : ℂ) • D) * H t - H t * (lam₀ • 1 + z t • Ωhat (z t))) +
      ((A + (t : ℂ) • D) * (H₀ + z t • H₁) -
        (H₀ + z t • H₁) * (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hid, sub_eq_zero.mpr hinv, neg_zero, zero_add]

private lemma invSubspace_step_of_deflating {m : Type*} [Fintype m] [DecidableEq m]
    {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {lam₀ : ℂ}
    {ρ : Fin k} {P : ℂ → Matrix mc (JordanIdx s) ℂ}
    {X₁ : ℂ → Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    {X₂ : ℂ → Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Θhat : ℂ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ}
    {Φhat : ℂ → Matrix (HatIdx2 s ρ) m ℂ} {Ωhat : ℂ → Matrix m m ℂ} {Ψ₀ : Matrix m (HatIdx2 s ρ) ℂ}
    {Φc : Matrix (HatIdx2 s ρ) (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card m)) ℂ}
    {Ψc : Matrix (Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card m)) (HatIdx2 s ρ) ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    {t : ℝ} {z : ℂ} (hz : z ≠ 0) (hpow : z ^ (ρ.1 + 1) = (t : ℂ))
    (hz_ev : hatPencilU Ξ Ξc D ρ z *
        fromRows (X₁ z) (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) (X₂ z)) * Θhat z =
      hatPencilV Ξ Ξc D ρ (fun w ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (w ^ (ρ.1 + 1))) z *
        fromRows (X₁ z) (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) (X₂ z)))
    (hφ_ev : Θhat z * Φhat z = Φhat z * Ωhat z ∧ Ψ₀ * Φhat z = 1 ∧
      Φhat z = Φhat 0 + Φc * (Ψc * Φhat z))
    (ht_ev : (A + (t : ℂ) • D) * (Ξ + Ξc * P (t : ℂ)) =
      (Ξ + Ξc * P (t : ℂ)) *
        (lam₀ • 1 + jordanNilp s + (t : ℂ) • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (t : ℂ)))) :
    let wtX := jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) z
    let H := (Ξ + Ξc * P (t : ℂ)) * wtX * Φhat z
    (A + (t : ℂ) • D) * H = H * (lam₀ • 1 + z • Ωhat z) ∧ H.rank = Fintype.card m := by
  intro wtX H
  have hwtX_eq := jordanWtX_mul_eq Ξ Ξc D hz hz_ev
  change (jordanNilp s + z ^ (ρ.1 + 1) •
    (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (z ^ (ρ.1 + 1)))) * wtX = wtX * (z • Θhat z)
    at hwtX_eq
  rw [hpow] at hwtX_eq
  have hΦ_rk : (Φhat z).rank = Fintype.card m := by
    refine le_antisymm (rank_le_card_width _) ?_
    rw [← rank_one (R := ℂ) (n := m), ← hφ_ev.2.1]; exact rank_mul_le_right _ _
  refine ⟨?_, rank_xi_add_mul_full hBij (P (t : ℂ))
    (rank_jordanWtX Ξ Ξc D ρ (X₁ z) (X₂ z) hz) hΦ_rk⟩
  have hM2 : (lam₀ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) + jordanNilp s +
      (t : ℂ) • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (t : ℂ))) * wtX =
      wtX * (lam₀ • 1 + z • Θhat z) := by
    calc (lam₀ • 1 + jordanNilp s + (t : ℂ) • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (t : ℂ))) *
          wtX
        = lam₀ • wtX + (jordanNilp s +
            (t : ℂ) • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (t : ℂ))) * wtX := by
          simp only [add_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = lam₀ • wtX + wtX * (z • Θhat z) := by rw [hwtX_eq]
      _ = wtX * (lam₀ • 1 + z • Θhat z) := by
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  have hΘΦ : (lam₀ • 1 + z • Θhat z) * Φhat z = Φhat z * (lam₀ • 1 + z • Ωhat z) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      hφ_ev.1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  calc (A + (t : ℂ) • D) * ((Ξ + Ξc * P (t : ℂ)) * wtX * Φhat z)
      = (Ξ + Ξc * P (t : ℂ)) *
          ((lam₀ • 1 + jordanNilp s + (t : ℂ) •
            (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (t : ℂ))) * wtX) * Φhat z := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ht_ev]; simp only [Matrix.mul_assoc]
    _ = (Ξ + Ξc * P (t : ℂ)) * wtX * ((lam₀ • 1 + z • Θhat z) * Φhat z) := by
        rw [hM2]; simp only [Matrix.mul_assoc]
    _ = ((Ξ + Ξc * P (t : ℂ)) * wtX * Φhat z) * (lam₀ • 1 + z • Ωhat z) := by
        rw [hΘΦ]; simp only [Matrix.mul_assoc]

private lemma isBigO_pow_three_pow_two :
    (fun w : ℂ ↦ w ^ 3) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  simpa using pow_le_pow_of_le_one (norm_nonneg w) (mem_ball_zero_iff.mp hw).le (by omega)

private lemma isBigO_cpow_three_two (r : ℕ) :
    (fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) / (r + 1 : ℂ))) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) / (r + 1 : ℂ)) := by
  have hN : ∀ N : ℕ, ∀ t : ℝ, 0 < t →
      ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ))) ^ N = (t : ℂ) ^ (((N : ℕ) : ℂ) / (r + 1 : ℂ)) :=
    fun N t ht ↦ by
      have hcast : (((N : ℕ) : ℂ) / (r + 1 : ℂ)) = (((N : ℕ) : ℂ) / ((r + 1 : ℕ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, cpow_nat_div_eq_rpow ht.le N (r + 1), cpow_one_div_succ_eq_rpow_inv ht.le r,
        ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      simp [div_eq_mul_inv, mul_comm]
  refine (isBigO_cpow_of_isBigO_pow (r := r) isBigO_pow_three_pow_two).congr'
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simpa using hN 3 t ht)
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp)

/-- **First fractional-order invariant subspace perturbation for `\rho_{\mathrm{paper}} \ge 2`**
(`0 < ρ.1`, `(\ref{ordh})` and Theorem `\label{thm1st}`, `lines 1700-1703, 2046-2093`). -/
theorem theorem_first_order_perturbation_ge_two {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ}
    {ρ : Fin k} (hρ : 0 < ρ.1) {m : Type*} [Fintype m] [DecidableEq m]
    {Φ₀ : Matrix (HatIdx2 s ρ) m ℂ} {Ω : Matrix m m ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hΦ₀_rk : Φ₀.rank = Fintype.card m)
    (hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω)
    (hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly)) :
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / (ρ.1 + 1 : ℂ))
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    let H₀ : Matrix n m ℂ := jordanFirstOrderH0 Ξ Ξc D ρ Q₁
    let mc' := Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card m)
    Φ₀ = jordanCompanionBasis s ρ Q₁ Ω ∧
      jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1) ∧
      ∃ (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (Ωc : Matrix mc' mc' ℂ)
        (wtQ₁ : Matrix m (Fin (s ρ)) ℂ) (wtQ₂ : Matrix mc' (Fin (s ρ)) ℂ)
        (M : Matrix m m ℂ) (Mc : Matrix mc' mc' ℂ) (Y : Matrix mc' m ℂ)
        (H : ℝ → Matrix n m ℂ) (C : ℝ → Matrix m m ℂ),
        let Δ₁₁ := firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁
        let Δ₂₁ := firstOrderDelta21 Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω
        let H₁ := jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y
        jordanS Ξ Ξc D ρ ρ * Q₂ = Q₂ * Ωc ^ (ρ.1 + 1) ∧
        IsCoprime Ω.charpoly Ωc.charpoly ∧
        wtQ₁ * jordanS Ξ Ξc D ρ ρ = Ω ^ (ρ.1 + 1) * wtQ₁ ∧
        wtQ₂ * jordanS Ξ Ξc D ρ ρ = Ωc ^ (ρ.1 + 1) * wtQ₂ ∧
        M = (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1)⁻¹ ∧
        Mc = (∑ j : Fin (ρ.1 + 1), Ωc ^ (ρ.1 - j.1) * wtQ₂ * Q₂ * Ωc ^ j.1)⁻¹ ∧
        jordanCompanionDual s ρ M Ω wtQ₁ * Φ₀ = 1 ∧
        jordanCompanionDual s ρ Mc Ωc wtQ₂ * jordanCompanionBasis s ρ Q₂ Ωc = 1 ∧
        Ωc * Y - Y * Ω + Δ₂₁ = 0 ∧
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m) ∧
        ((fun t ↦ C t - (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((3 : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        ((fun t ↦ H t - (H₀ + z t • H₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        ((fun t ↦ (A + (t : ℂ) • D) * (H₀ + z t • H₁) -
            (H₀ + z t • H₁) * (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        A * H₀ = lam₀ • H₀ ∧
        A * H₁ = lam₀ • H₁ + H₀ * Ω ∧
        LinearMap.range H₀.toLin' ≤ LinearMap.range (jordanWtXi Ξ ρ).toLin' ∧
        LinearMap.range H₁.toLin' ≤
          LinearMap.range
              (jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩).toLin' ⊔
            LinearMap.range (jordanWtXiSecond Ξ ρ hρ).toLin' := by
  intro z Q₁ H₀ mc'
  obtain ⟨hΦ₀_comp, hSQ₁⟩ := companionBasis_top_of_hatV22 hΦ₀_inv
  refine ⟨hΦ₀_comp, hSQ₁, ?_⟩
  obtain ⟨P, X₁, X₂, Θhat, hP_an, _, hX₁_an, hX₂_an, hΘ_an, hP0, _, hX₁0, hX₂0, hΘ0,
    hdMz, _, hP_ev, hZ_ev, hd1, hd2, hd3⟩ :=
    exists_analyticAt_jordan_threeBlock_deflating ρ hBij hA hSpec hW hWSucc
  simp only [hρ.ne', ↓reduceIte] at hdMz; rw [hdMz] at hd2 hd3
  have hdX₁ : deriv X₁ 0 = firstOrderX1 Ξ Ξc D ρ :=
    deriv_deflatingX1_eq_firstOrderX1 hW hWSucc hd1
  have hdX₂ : deriv X₂ 0 = firstOrderX2 Ξ Ξc D ρ hρ :=
    deriv_deflatingX2_eq_firstOrderX2 hρ hWSucc hd2
  have hdΘ : deriv Θhat 0 = firstOrderDelta Ξ Ξc D ρ hρ :=
    deriv_deflatingTheta_eq_firstOrderDelta hρ hW hWSucc hd1 hd2 hd3
  obtain ⟨Φc, Ωc, Ψ₀, Ψc, Φhat, Ωhat, hΨ₀Φ₀, hΨcΦc, hΨ₀Φc, hΨcΦ₀, hsum, hΘΦc, hCop_c,
    hΦ_an, hΩ_an, hΦ0, hΩ0, hΦ_ev, hdΩ, hY_sylv⟩ :=
    Matrix.exists_analyticAt_invariantBasis_of_rank_isCoprime hΘ_an Φ₀ Ω hΦ₀_rk
      (by rwa [hΘ0]) (by rwa [hΘ0])
  rw [hΘ0] at hΘΦc
  obtain ⟨Q₂, wtQ₁, wtQ₂, M, Mc, hΦc_eq, hSQ₂, hΨ₀_eq, hΨc_eq, hwtQ₁, hwtQ₂, hM_eq, hMc_eq⟩ :=
    exists_companion_dual_splitting (hΦ₀_comp ▸ hΨ₀Φ₀) hΨcΦc hΨ₀Φc (hΦ₀_comp ▸ hΨcΦ₀)
      (hΦ₀_comp ▸ hsum) (hΦ₀_comp ▸ hΦ₀_inv) hΘΦc
  let Y : Matrix mc' m ℂ := Ψc * deriv Φhat 0
  let Δ₁₁ := firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁
  let Δ₂₁ := firstOrderDelta21 Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω
  let H₁ := jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y
  have hdΩ_eq : deriv Ωhat 0 = Δ₁₁ := by
    rw [hdΩ, hΨ₀_eq, hdΘ, hΦ₀_comp]
    exact jordanCompanionDual_mul_firstOrderDelta_mul_basis Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ Ω
  have hΔ₂₁_eq : Ψc * deriv Θhat 0 * Φ₀ = Δ₂₁ := by
    rw [hΨc_eq, hdΘ, hΦ₀_comp]
    exact jordanCompanionDual_mul_firstOrderDelta_mul_basis Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω
  have hdΦ : deriv Φhat 0 = jordanCompanionBasis s ρ Q₂ Ωc * Y := by
    rw [← hΦc_eq]
    exact deriv_invariantBasis_eq_mul hΦ_an hsum (hΦ_ev.mono fun _ hz ↦ hz.2.1)
  let wtX := fun w ↦ jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w
  let Pz := fun w : ℂ ↦ P (w ^ (ρ.1 + 1))
  let Hz := fun w : ℂ ↦ (Ξ + Ξc * Pz w) * wtX w * Φhat w
  let H : ℝ → Matrix n m ℂ := fun t ↦ (Ξ + Ξc * P (t : ℂ)) * wtX (z t) * Φhat (z t)
  let C : ℝ → Matrix m m ℂ := fun t ↦ lam₀ • 1 + z t • Ωhat (z t)
  have hPz_an : AnalyticAt ℂ Pz 0 :=
    hP_an.fun_comp_of_eq (analyticAt_id.pow (ρ.1 + 1)) (zero_pow (Nat.succ_ne_zero _))
  have hwtX_an : AnalyticAt ℂ wtX 0 := analyticAt_jordanWtX Ξ Ξc D ρ hX₁_an hX₂_an
  have hlead_an : AnalyticAt ℂ (fun w : ℂ ↦ Ξ + Ξc * Pz w) 0 :=
    (analyticAt_const (v := Ξ)).add (analyticAt_fun_mul (analyticAt_const (v := Ξc)) hPz_an)
  have hHz_an : AnalyticAt ℂ Hz 0 :=
    analyticAt_fun_mul (analyticAt_fun_mul hlead_an hwtX_an) hΦ_an
  have hPz0 : Pz 0 = 0 := by simp [Pz, hP0, zero_pow (Nat.succ_ne_zero _)]
  have hdPz : deriv Pz 0 = 0 := by simpa [Pz, hρ.ne'] using deriv_comp_pow_succ_zero hP_an ρ.1
  have hwtX0 : wtX 0 = jordanWtG Ξ Ξc D ρ := by simp [wtX, hX₁0, hX₂0, jordanWtX_zero]
  have hHz0 : Hz 0 = H₀ := by
    simp only [Hz, hPz0, Matrix.mul_zero, add_zero, hwtX0, hΦ0, H₀, jordanFirstOrderH0_def]
    rw [hΦ₀_comp]; exact xi_mul_jordanWtG_mul_companion Ξ Ξc D ρ Q₁ Ω
  have hdHz : deriv Hz 0 = H₁ := by
    have hd_lead : deriv (fun w ↦ Ξ + Ξc * Pz w) 0 = 0 := by
      have h1 : HasDerivAt (fun w ↦ Ξc * Pz w) (Ξc * deriv Pz 0) 0 :=
        hasDerivAt_const_matrix_mul_zero Ξc hPz_an
      rw [hdPz, Matrix.mul_zero] at h1
      have h2 := (hasDerivAt_const_matrix_zero Ξ).add h1
      rw [zero_add] at h2; exact matrix_deriv_of_hasDerivAt h2
    have hd_all := hasDerivAt_matrix_mul_zero hlead_an (analyticAt_fun_mul hwtX_an hΦ_an)
    rw [hd_lead, Matrix.zero_mul, zero_add, hPz0, Matrix.mul_zero, add_zero] at hd_all
    have hd_xi : HasDerivAt (fun w ↦ Ξ * (wtX w * Φhat w))
        (Ξ * deriv (fun w ↦ wtX w * Φhat w) 0) 0 :=
      hasDerivAt_const_matrix_mul_zero Ξ (analyticAt_fun_mul hwtX_an hΦ_an)
    have heq1 : deriv (fun w ↦ (Ξ + Ξc * Pz w) * (wtX w * Φhat w)) 0 =
        deriv (fun w ↦ Ξ * (wtX w * Φhat w)) 0 :=
      (matrix_deriv_of_hasDerivAt hd_all).trans (matrix_deriv_of_hasDerivAt hd_xi).symm
    simp_rw [Hz, Matrix.mul_assoc]
    exact heq1.trans (by
      simp_rw [← Matrix.mul_assoc Ξ]
      exact deriv_xi_mul_jordanWtX_mul_eq_H1 hρ hX₁_an hX₂_an hΦ_an
        hX₁0 hX₂0 (hΦ0.trans hΦ₀_comp) hdX₁ hdX₂ hdΦ)
  have hH_inv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_cpow_one_div_succ_nhdsGT ρ.1).eventually hZ_ev,
      (tendsto_cpow_one_div_succ_nhdsGT ρ.1).eventually hΦ_ev,
      tendsto_ofReal_nhdsGT.eventually hP_ev] with t (ht : 0 < t) hz_ev hφ_ev ht_ev
    exact invSubspace_step_of_deflating hBij (cpow_one_div_succ_ne_zero ht ρ.1)
      (cpow_one_div_succ_pow_self ht.le ρ.1) hz_ev.2.2.2 (hΦ0 ▸ hφ_ev) ht_ev.2.1
  have hC_ord : (fun t ↦ C t - (lam₀ • 1 + z t • Ω + (z t) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
      fun t ↦ (t : ℂ) ^ ((3 : ℂ) / (ρ.1 + 1 : ℂ)) := by
    refine (isBigO_cpow_of_isBigO_pow (r := ρ.1)
        (isBigO_omega_shift_pow_three hΩ_an hΩ0 hdΩ_eq)).congr' ?_
      (Eventually.of_forall fun _ ↦ by norm_num)
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp only [C]; rw [smul_sub, smul_add, smul_smul, ← sq]; abel
  have hH_ord : (fun t ↦ H t - (H₀ + z t • H₁)) =O[𝓝[>] (0 : ℝ)]
      fun t ↦ (t : ℂ) ^ ((2 : ℂ) / (ρ.1 + 1 : ℂ)) := by
    have hw : (fun w : ℂ ↦ Hz w - (H₀ + w • H₁)) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 2 := by
      rw [← hHz0, ← hdHz]; exact analyticAt_sub_linear_isBigO_pow_two hHz_an
    refine (isBigO_cpow_of_isBigO_pow (r := ρ.1) hw).congr' ?_
      (Eventually.of_forall fun _ ↦ by norm_num)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Hz, Pz, H]; rw [cpow_one_div_succ_pow_self ht.le ρ.1]
  have hRes_ord := isBigO_approx_residual hΩ_an (tendsto_cpow_one_div_succ_nhdsGT ρ.1)
    (isBigO_cpow_three_two ρ.1) hH_inv hC_ord hH_ord
  have hAH₀ : A * H₀ = lam₀ • H₀ := by
    simp only [H₀, jordanFirstOrderH0_def, ← Matrix.mul_assoc, mul_jordanWtXi hBij hA ρ,
      Matrix.smul_mul]
  have hAH₁ : A * H₁ = lam₀ • H₁ + H₀ * Ω := by
    let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
    have hT1 : A * (jordanWtXi Ξ ρPrev * firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω)) =
        lam₀ • (jordanWtXi Ξ ρPrev * firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω)) := by
      rw [← Matrix.mul_assoc A _ (Q₁ * Ω), ← Matrix.mul_assoc A, mul_jordanWtXi hBij hA ρPrev]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have hT2 : A * (jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * (Q₂ * Y)) =
        lam₀ • (jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * (Q₂ * Y)) := by
      rw [← Matrix.mul_assoc A _ (Q₂ * Y), ← Matrix.mul_assoc A, mul_jordanWtXi hBij hA ρ]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have hT3 : A * (jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω)) =
        lam₀ • (jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω)) +
          jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ * Ω := by
      rw [← Matrix.mul_assoc A _ (Q₁ * Ω), ← Matrix.mul_assoc A, mul_jordanWtXiSecond hρ hBij hA]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    simp only [H₁, jordanFirstOrderH1_def, H₀, jordanFirstOrderH0_def, Matrix.mul_add]
    rw [hT1, hT2, hT3]; simp only [smul_add, Matrix.mul_assoc]; abel
  have hrH₀ : LinearMap.range H₀.toLin' ≤ LinearMap.range (jordanWtXi Ξ ρ).toLin' := by
    rw [show H₀ = jordanWtXi Ξ ρ * (jordanStackIG Ξ Ξc D ρ * Q₁) by
      simp [H₀, jordanFirstOrderH0_def, Matrix.mul_assoc], Matrix.toLin'_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrH₁ : LinearMap.range H₁.toLin' ≤
      LinearMap.range
          (jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩).toLin' ⊔
        LinearMap.range (jordanWtXiSecond Ξ ρ hρ).toLin' := by
    let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
    have hr1 : LinearMap.range (jordanWtXi Ξ ρPrev *
        (firstOrderStackC Ξ Ξc D ρ hρ * (Q₁ * Ω))).toLin' ≤
        LinearMap.range (jordanWtXi Ξ ρPrev).toLin' ⊔
          LinearMap.range (jordanWtXiSecond Ξ ρ hρ).toLin' := by
      rw [Matrix.toLin'_mul]; exact (LinearMap.range_comp_le_range _ _).trans le_sup_left
    have hr2 : LinearMap.range (jordanWtXi Ξ ρ *
        (jordanStackIG Ξ Ξc D ρ * (Q₂ * Y))).toLin' ≤
        LinearMap.range (jordanWtXi Ξ ρPrev).toLin' ⊔
          LinearMap.range (jordanWtXiSecond Ξ ρ hρ).toLin' := by
      rw [Matrix.toLin'_mul]
      exact ((LinearMap.range_comp_le_range _ _).trans
        (range_jordanWtXi_mono Ξ (Nat.sub_le ρ.1 1))).trans le_sup_left
    have hr3 : LinearMap.range (jordanWtXiSecond Ξ ρ hρ *
        (jordanStackIG Ξ Ξc D ρ * (Q₁ * Ω))).toLin' ≤
        LinearMap.range (jordanWtXi Ξ ρPrev).toLin' ⊔
          LinearMap.range (jordanWtXiSecond Ξ ρ hρ).toLin' := by
      rw [Matrix.toLin'_mul]; exact (LinearMap.range_comp_le_range _ _).trans le_sup_right
    rw [show H₁ = _ + _ + _ from jordanFirstOrderH1_def .., Matrix.mul_assoc (jordanWtXi Ξ ρPrev),
      Matrix.mul_assoc (jordanWtXi Ξ ρ), Matrix.mul_assoc (jordanWtXiSecond Ξ ρ hρ),
      map_add, map_add]
    exact (LinearMap.range_add_le _ _).trans
      (sup_le ((LinearMap.range_add_le _ _).trans (sup_le hr1 hr2)) hr3)
  have hY_eq' : Ωc * Y - Y * Ω + Δ₂₁ = 0 := by rwa [← hΔ₂₁_eq]
  exact ⟨Q₂, Ωc, wtQ₁, wtQ₂, M, Mc, Y, H, C, hSQ₂, hCop_c, hwtQ₁, hwtQ₂, hM_eq, hMc_eq,
    hΨ₀_eq ▸ hΨ₀Φ₀, hΨc_eq ▸ hΦc_eq ▸ hΨcΦc, hY_eq',
    hH_inv, hC_ord, hH_ord, hRes_ord, hAH₀, hAH₁, hrH₀, hrH₁⟩

/-! ### 4. Repaired `\rho_{\mathrm{paper}} = 1` (`ρ.1 = 0`) first-order perturbation theorem -/

private lemma eq_zero_of_smul_isBigO_sq {l m : Type*} [Fintype l] [Fintype m] {E : Matrix l m ℂ}
    (h : (fun t : ℝ ↦ (t : ℂ) • E) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2) : E = 0 := by
  ext i j; simp only [Matrix.zero_apply]
  obtain ⟨C, hC_ev⟩ := ((Matrix.isBigO_iff_entrywise.mp h) i j).bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
  by_contra hne
  have hpos : 0 < ‖E i j‖ := norm_pos_iff.mpr hne
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right C 1)
  let t₀ : ℝ := min (δ / 2) (‖E i j‖ / (2 * C'))
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (div_pos hpos (by positivity))
  have ht₀_lt : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hbd := hball ht₀_lt ht₀_pos
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht₀_pos.le] at hbd
  have hbd' : t₀ * ‖E i j‖ ≤ C' * t₀ ^ 2 :=
    hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg t₀))
  have hle1 : ‖E i j‖ ≤ C' * t₀ := by nlinarith
  have hlt2 : C' * t₀ ≤ ‖E i j‖ / 2 := by
    calc C' * t₀ ≤ C' * (‖E i j‖ / (2 * C')) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC'.le
      _ = ‖E i j‖ / 2 := by field_simp [hC'.ne']
  linarith

/-- **Repaired `\rho_{\mathrm{paper}} = 1` (`ρ.1 = 0`) first-order invariant subspace
perturbation**: retains the unique `O(t)` Riccati derivative `P_1` solving
`A_{22} P_1 - P_1 (\lambda_0 I + N) + D_{21} = 0` and `M_1 = D_{12} P_1` in both `H_1` and
`\Delta_{11}`. -/
theorem theorem_first_order_perturbation_rho_one {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ}
    {ρ : Fin k} (hρ0 : ρ.1 = 0) {m : Type*} [Fintype m] [DecidableEq m]
    {Φ₀ : Matrix (HatIdx2 s ρ) m ℂ} {Ω : Matrix m m ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hΦ₀_rk : Φ₀.rank = Fintype.card m)
    (hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω)
    (hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly)) :
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    let H₀ : Matrix n m ℂ := jordanFirstOrderH0 Ξ Ξc D ρ Q₁
    let mc' := Fin (Fintype.card (HatIdx2 s ρ) - Fintype.card m)
    (∃! P₁ : Matrix mc (JordanIdx s) ℂ,
      A₂₂ * P₁ - P₁ * (lam₀ • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0) ∧
    ∃ (P₁ : Matrix mc (JordanIdx s) ℂ)
      (X₂' : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
      (wtX' : Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ)
      (Φc : Matrix (HatIdx2 s ρ) mc' ℂ) (Ωc : Matrix mc' mc' ℂ)
      (Ψ₀ : Matrix m (HatIdx2 s ρ) ℂ) (Ψc : Matrix mc' (HatIdx2 s ρ) ℂ)
      (Y : Matrix mc' m ℂ)
      (H : ℝ → Matrix n m ℂ) (C : ℝ → Matrix m m ℂ),
      let M₁ := jordanD12 Ξ Ξc D * P₁
      let Δ₁₁ := Ψ₀ * (hatEV22 Ξ Ξc D M₁ ρ + hatV23 Ξ Ξc D ρ * X₂') * Φ₀
      let H₁ := Ξ * (wtX' * Φ₀ + jordanWtG Ξ Ξc D ρ * (Φc * Y)) +
        Ξc * P₁ * jordanWtG Ξ Ξc D ρ * Φ₀
      A₂₂ * P₁ - P₁ * (lam₀ • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0 ∧
      hatV33 Ξ Ξc D ρ * X₂' - hatU33 s ρ * X₂' * hatV22 Ξ Ξc D ρ +
        (hatEV32 Ξ Ξc D M₁ ρ - hatEU32 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ) = 0 ∧
      Ψ₀ * Φ₀ = 1 ∧ Ψc * Φc = 1 ∧ Φ₀ * Ψ₀ + Φc * Ψc = 1 ∧
      Ωc * Y - Y * Ω + Ψc * (hatEV22 Ξ Ξc D M₁ ρ + hatV23 Ξ Ξc D ρ * X₂') * Φ₀ = 0 ∧
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m) ∧
      ((fun t ↦ C t - (lam₀ • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
        fun t ↦ (t : ℂ) ^ 3) ∧
      ((fun t ↦ H t - (H₀ + (t : ℂ) • H₁)) =O[𝓝[>] (0 : ℝ)]
        fun t ↦ (t : ℂ) ^ 2) ∧
      ((fun t ↦ (A + (t : ℂ) • D) * (H₀ + (t : ℂ) • H₁) -
          (H₀ + (t : ℂ) • H₁) * (lam₀ • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
        fun t ↦ (t : ℂ) ^ 2) ∧
      A * H₀ = lam₀ • H₀ ∧
      A * H₁ + D * H₀ = lam₀ • H₁ + H₀ * Ω := by
  intro Q₁ H₀ mc'
  obtain ⟨hΦ₀_comp, _⟩ := companionBasis_top_of_hatV22 hΦ₀_inv
  have hP₁_uniq : ∃! P₁ : Matrix mc (JordanIdx s) ℂ,
      A₂₂ * P₁ - P₁ * (lam₀ • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0 := by
    obtain ⟨P₁, hP₁, hU⟩ := Matrix.existsUnique_sylvester_of_isCoprime_charpoly
      (A := A₂₂) (B := lam₀ • 1 + jordanNilp s)
      (isCoprime_charpoly_smul_add_jordanNilp (s := s) hSpec).symm (-jordanD21 Ξ Ξc D)
    exact ⟨P₁, eq_neg_iff_add_eq_zero.mp hP₁, fun Q hQ ↦ hU Q (eq_neg_iff_add_eq_zero.mpr hQ)⟩
  refine ⟨hP₁_uniq, ?_⟩
  obtain ⟨P, X₁, X₂, Θhat, hP_an, _, hX₁_an, hX₂_an, hΘ_an, hP0, _, hX₁0, hX₂0, hΘ0,
    hdMz, hP_deriv, hP_ev, hZ_ev, _, hd2, hd3⟩ :=
    exists_analyticAt_jordan_threeBlock_deflating ρ hBij hA hSpec hW hWSucc
  have hdMz' : deriv (fun z ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (z ^ (ρ.1 + 1))) 0 =
      jordanD12 Ξ Ξc D * deriv P 0 := by simpa [hρ0] using hdMz
  rw [hdMz'] at hd2 hd3
  have hv21_zero : hatV21 Ξ Ξc D ρ * deriv X₁ 0 = 0 := by
    ext p q; rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦
      absurd (Nat.lt_of_lt_of_eq x.blk.2 hρ0) (Nat.not_lt_zero _)
  rw [hv21_zero, add_zero] at hd3
  obtain ⟨Φc, Ωc, Ψ₀, Ψc, Φhat, Ωhat, hΨ₀Φ₀, hΨcΦc, _, _, hsum, _, _,
    hΦ_an, hΩ_an, hΦ0, hΩ0, hΦ_ev, hdΩ, hY_sylv⟩ :=
    Matrix.exists_analyticAt_invariantBasis_of_rank_isCoprime hΘ_an Φ₀ Ω hΦ₀_rk
      (by rwa [hΘ0]) (by rwa [hΘ0])
  let P₁ := deriv P 0
  let M₁ := jordanD12 Ξ Ξc D * P₁
  let X₂' := deriv X₂ 0
  let wtX := fun w ↦ jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w
  let wtX' := deriv wtX 0
  let Y := Ψc * deriv Φhat 0
  let Δ₁₁ := Ψ₀ * (hatEV22 Ξ Ξc D M₁ ρ + hatV23 Ξ Ξc D ρ * X₂') * Φ₀
  let H₁ := Ξ * (wtX' * Φ₀ + jordanWtG Ξ Ξc D ρ * (Φc * Y)) +
    Ξc * P₁ * jordanWtG Ξ Ξc D ρ * Φ₀
  let Hz := fun w : ℂ ↦ (Ξ + Ξc * P w) * wtX w * Φhat w
  let H : ℝ → Matrix n m ℂ := fun t ↦ Hz (t : ℂ)
  let C : ℝ → Matrix m m ℂ := fun t ↦ lam₀ • 1 + (t : ℂ) • Ωhat (t : ℂ)
  have hwtX_an : AnalyticAt ℂ wtX 0 := analyticAt_jordanWtX Ξ Ξc D ρ hX₁_an hX₂_an
  have hwtX0 : wtX 0 = jordanWtG Ξ Ξc D ρ := by simp [wtX, hX₁0, hX₂0, jordanWtX_zero]
  have hdΦ : deriv Φhat 0 = Φc * Y :=
    deriv_invariantBasis_eq_mul hΦ_an hsum (hΦ_ev.mono fun _ hz ↦ hz.2.1)
  have hlead_an : AnalyticAt ℂ (fun w : ℂ ↦ Ξ + Ξc * P w) 0 :=
    (analyticAt_const (v := Ξ)).add (analyticAt_fun_mul (analyticAt_const (v := Ξc)) hP_an)
  have hHz_an : AnalyticAt ℂ Hz 0 :=
    analyticAt_fun_mul (analyticAt_fun_mul hlead_an hwtX_an) hΦ_an
  have hHz0 : Hz 0 = H₀ := by
    simp only [Hz, hP0, Matrix.mul_zero, add_zero, hwtX0, hΦ0, H₀, jordanFirstOrderH0_def]
    rw [hΦ₀_comp]; exact xi_mul_jordanWtG_mul_companion Ξ Ξc D ρ Q₁ Ω
  have hdHz : deriv Hz 0 = H₁ := by
    have hd_lead : deriv (fun w ↦ Ξ + Ξc * P w) 0 = Ξc * P₁ := by
      have h1 := hasDerivAt_const_matrix_mul_zero Ξc hP_an
      have h2 := (hasDerivAt_const_matrix_zero Ξ).add h1
      rw [zero_add] at h2; exact matrix_deriv_of_hasDerivAt h2
    have hd_rhs : deriv (fun w ↦ wtX w * Φhat w) 0 =
        wtX' * Φ₀ + jordanWtG Ξ Ξc D ρ * (Φc * Y) := by
      simpa [hwtX0, hΦ0, hdΦ] using matrix_deriv_of_hasDerivAt
        (hasDerivAt_matrix_mul_zero hwtX_an hΦ_an)
    have hd_all := hasDerivAt_matrix_mul_zero hlead_an (analyticAt_fun_mul hwtX_an hΦ_an)
    rw [hd_lead, hd_rhs, hP0, Matrix.mul_zero, add_zero, hwtX0, hΦ0] at hd_all
    simp_rw [Hz, Matrix.mul_assoc]
    exact (matrix_deriv_of_hasDerivAt hd_all).trans (by simp only [H₁, Matrix.mul_assoc, add_comm])
  have hH_inv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m := by
    filter_upwards [self_mem_nhdsWithin, tendsto_ofReal_nhdsGT.eventually hZ_ev,
      tendsto_ofReal_nhdsGT.eventually hΦ_ev, tendsto_ofReal_nhdsGT.eventually hP_ev]
      with t (ht : 0 < t) hz_ev hφ_ev ht_ev
    exact invSubspace_step_of_deflating hBij (Complex.ofReal_ne_zero.mpr ht.ne')
      (by rw [hρ0, zero_add, pow_one]) hz_ev.2.2.2 (hΦ0 ▸ hφ_ev) ht_ev.2.1
  have hC_ord : (fun t ↦ C t - (lam₀ • 1 + (t : ℂ) • Ω + (t : ℂ) ^ 2 • Δ₁₁)) =O[𝓝[>] (0 : ℝ)]
      fun t ↦ (t : ℂ) ^ 3 := by
    refine ((isBigO_omega_shift_pow_three hΩ_an hΩ0 (by rw [hdΩ, hd3])).comp_tendsto
      tendsto_ofReal_nhdsGT).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [C, Function.comp_def]; rw [smul_sub, smul_add, smul_smul, ← sq]; abel
  have hH_ord : (fun t ↦ H t - (H₀ + (t : ℂ) • H₁)) =O[𝓝[>] (0 : ℝ)]
      fun t ↦ (t : ℂ) ^ 2 := by
    have hw : (fun w : ℂ ↦ Hz w - (H₀ + w • H₁)) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 2 := by
      rw [← hHz0, ← hdHz]; exact analyticAt_sub_linear_isBigO_pow_two hHz_an
    exact hw.comp_tendsto tendsto_ofReal_nhdsGT
  have hRes_ord := isBigO_approx_residual hΩ_an tendsto_ofReal_nhdsGT
    (isBigO_pow_three_pow_two.comp_tendsto tendsto_ofReal_nhdsGT) hH_inv hC_ord hH_ord
  have hAH₀ : A * H₀ = lam₀ • H₀ := by
    simp only [H₀, jordanFirstOrderH0_def, ← Matrix.mul_assoc, mul_jordanWtXi hBij hA ρ,
      Matrix.smul_mul]
  have hAH₁ : A * H₁ + D * H₀ = lam₀ • H₁ + H₀ * Ω := by
    let E := A * H₁ + D * H₀ - (lam₀ • H₁ + H₀ * Ω)
    have hlin : (fun t : ℝ ↦ (t : ℂ) • E) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2 := by
      have hq : (fun t : ℝ ↦ (t : ℂ) ^ 2 • (D * H₁ - H₀ * Δ₁₁ - H₁ * Ω) -
          (t : ℂ) ^ 3 • (H₁ * Δ₁₁)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) ^ 2 := by
        refine (show (fun w : ℂ ↦ w ^ 2 • (D * H₁ - H₀ * Δ₁₁ - H₁ * Ω) - w ^ 3 • (H₁ * Δ₁₁))
            =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 2 from by
          rw [Matrix.isBigO_iff_entrywise]; intro i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          exact (((Asymptotics.isBigO_refl (fun w : ℂ ↦ w ^ 2) (𝓝 0)).mul
              (Asymptotics.isBigO_const_const _ one_ne_zero (𝓝 (0 : ℂ)))).congr_right
              (by simp)).sub ((isBigO_pow_three_pow_two.mul
              (Asymptotics.isBigO_const_const _ one_ne_zero (𝓝 (0 : ℂ)))).congr_right
              (by simp))).comp_tendsto tendsto_ofReal_nhdsGT
      refine (hRes_ord.sub hq).congr' (Eventually.of_forall fun t ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      simp only [E, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hAH₀, smul_add, smul_sub, ← mul_smul, Matrix.mul_one]
      rw [show (t : ℂ) * (t : ℂ) = (t : ℂ) ^ 2 from (sq _).symm,
        show (t : ℂ) ^ 2 * (t : ℂ) = (t : ℂ) ^ 3 from (pow_succ _ 2).symm, mul_comm (t : ℂ) lam₀]
      abel
    exact sub_eq_zero.mp (eq_zero_of_smul_isBigO_sq hlin)
  exact ⟨P₁, X₂', wtX', Φc, Ωc, Ψ₀, Ψc, Y, H, C, hP_deriv, hd2, hΨ₀Φ₀, hΨcΦc, hsum,
    hd3 ▸ hY_sylv, hH_inv, hC_ord, hH_ord, hRes_ord, hAH₀, hAH₁⟩

/-! ### 5. Semisimple eigenvalue specialization (`lines 2128-2172`) -/

/-- **Semisimple first-order specialization** (`lines 2128-2172`): when `S_\rho` has a semisimple
eigenvalue `\gamma = \mu^{\rho.1 + 1}` (`\mu \ne 0`) with `\Omega = \mu I_r`, `S_\rho Q_1 =
\gamma Q_1`, `\wt Q_1 S_\rho = \gamma \wt Q_1`, and `\wt Q_1 Q_1 = I_r`, the companion pair
`(\wt\Phi_\rho, \wt\Psi_\rho)` is biorthogonal (`\wt\Psi_\rho \wt\Phi_\rho = I_r`) and `\Delta_{11},
\Delta_{21}, Y, H_1` simplify to the closed forms in `lines 2149-2166`. -/
theorem semisimple_first_order_perturbation {m mc' : Type*} [Fintype m] [DecidableEq m]
    [Fintype mc'] [DecidableEq mc']
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ}
    {ρ : Fin k} (hρ : 0 < ρ.1) {μ γ : ℂ} (hμ : μ ≠ 0) (hμ_pow : μ ^ (ρ.1 + 1) = γ)
    {Q₁ : Matrix (Fin (s ρ)) m ℂ} {wtQ₁ : Matrix m (Fin (s ρ)) ℂ}
    (hSQ₁ : jordanS Ξ Ξc D ρ ρ * Q₁ = γ • Q₁)
    (hwtQ₁S : wtQ₁ * jordanS Ξ Ξc D ρ ρ = γ • wtQ₁)
    (hBiorth : wtQ₁ * Q₁ = 1)
    {Mc Ωc : Matrix mc' mc' ℂ} {wtQ₂ : Matrix mc' (Fin (s ρ)) ℂ}
    {Q₂ : Matrix (Fin (s ρ)) mc' ℂ} {Y : Matrix mc' m ℂ}
    (hCop : IsCoprime (μ • (1 : Matrix m m ℂ)).charpoly Ωc.charpoly)
    (hY : Ωc * Y - Y * (μ • (1 : Matrix m m ℂ)) +
      firstOrderDelta21 Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ (μ • 1) = 0) :
    let Ω : Matrix m m ℂ := μ • 1
    let M : Matrix m m ℂ := (((ρ.1 + 1 : ℂ) * μ ^ ρ.1)⁻¹) • 1
    let Φ₀ := jordanCompanionBasis s ρ Q₁ Ω
    let Ψ₀ := jordanCompanionDual s ρ M Ω wtQ₁
    let B₁ := jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ
    let B₂ := jordanHatBRho2 Ξ Ξc D ρ hρ
    let Δ₂₁ := firstOrderDelta21 Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω
    hatV22 Ξ Ξc D ρ * Φ₀ = μ • Φ₀ ∧
      Ψ₀ * hatV22 Ξ Ξc D ρ = μ • Ψ₀ ∧
      Ψ₀ * Φ₀ = 1 ∧
      M = (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1)⁻¹ ∧
      firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ =
        (((ρ.1 + 1 : ℂ) * μ ^ (ρ.1 - 1))⁻¹) • (wtQ₁ * (B₁ + B₂) * Q₁) ∧
      Δ₂₁ = Mc * (Ωc * wtQ₂ * B₁ * Q₁ + μ • (wtQ₂ * B₂ * Q₁)) ∧
      Y = (μ • 1 - Ωc)⁻¹ * Δ₂₁ ∧
      jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y =
        μ • (jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
            firstOrderStackC Ξ Ξc D ρ hρ * Q₁) +
          jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₂ * ((μ • 1 - Ωc)⁻¹ * Δ₂₁) +
          μ • (jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * Q₁) := by
  intro Ω M Φ₀ Ψ₀ B₁ B₂ Δ₂₁
  have hΩ_pow : ∀ d : ℕ, Ω ^ d = (μ ^ d) • (1 : Matrix m m ℂ) := fun d ↦ by
    simp [Ω, smul_pow]
  have hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = μ • Φ₀ := by
    have h1 : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω :=
      (hatV22_mul_eq_iff_companionBasis Ξ Ξc D ρ Φ₀ Ω).mpr ⟨Q₁, rfl, by
        rw [hSQ₁, hΩ_pow, hμ_pow, Matrix.mul_smul, Matrix.mul_one]⟩
    simpa [Ω] using h1
  have hΨ₀_inv : Ψ₀ * hatV22 Ξ Ξc D ρ = μ • Ψ₀ := by
    have h1 : jordanCompanionDual s ρ 1 Ω wtQ₁ * hatV22 Ξ Ξc D ρ =
        Ω * jordanCompanionDual s ρ 1 Ω wtQ₁ :=
      (mul_hatV22_eq_iff_companionDual Ξ Ξc D ρ _ Ω).mpr ⟨wtQ₁, rfl, by
        rw [hwtQ₁S, hΩ_pow, hμ_pow, Matrix.smul_mul, Matrix.one_mul]⟩
    calc Ψ₀ * hatV22 Ξ Ξc D ρ
        = M * (jordanCompanionDual s ρ 1 Ω wtQ₁ * hatV22 Ξ Ξc D ρ) := by
          rw [show Ψ₀ = M * _ from jordanCompanionDual_eq_mul .., Matrix.mul_assoc]
      _ = M * (Ω * jordanCompanionDual s ρ 1 Ω wtQ₁) := by rw [h1]
      _ = μ • Ψ₀ := by
          rw [show Ψ₀ = M * _ from jordanCompanionDual_eq_mul ..]
          simp [Ω, Matrix.mul_smul, Matrix.smul_mul]
  have hsum_eq : (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1) =
      ((ρ.1 + 1 : ℂ) * μ ^ ρ.1) • (1 : Matrix m m ℂ) := by
    have hterm : ∀ j : Fin (ρ.1 + 1),
        Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1 = (μ ^ ρ.1) • (1 : Matrix m m ℂ) := fun j ↦ by
      rw [Matrix.mul_assoc (Ω ^ (ρ.1 - j.1)) wtQ₁ Q₁, hBiorth, Matrix.mul_one, hΩ_pow, hΩ_pow,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_add,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add_one, smul_smul]
  have hscalar_ne : ((ρ.1 + 1 : ℂ) * μ ^ ρ.1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero ρ.1) (pow_ne_zero _ hμ)
  have hΨ₀Φ₀ : Ψ₀ * Φ₀ = 1 := by
    rw [show Ψ₀ * Φ₀ = M * ∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1 from
      jordanCompanionDual_mul_companionBasis .., hsum_eq]
    rw [show M = (((ρ.1 + 1 : ℂ) * μ ^ ρ.1)⁻¹) • (1 : Matrix m m ℂ) from rfl,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hscalar_ne, one_smul]
  have hM_inv : M = (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1)⁻¹ :=
    (companionDual_M_eq_inv s ρ hΨ₀Φ₀).2
  have hΔ₁₁ : firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ =
      (((ρ.1 + 1 : ℂ) * μ ^ (ρ.1 - 1))⁻¹) • (wtQ₁ * (B₁ + B₂) * Q₁) := by
    rw [show firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ =
        firstOrderDeltaBlock Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ Ω from rfl, firstOrderDeltaBlock_def]
    have hpow_split : μ ^ ρ.1 = μ ^ (ρ.1 - 1) * μ := by
      conv_lhs => rw [← Nat.sub_add_cancel hρ, pow_succ]
    have hsc : ((ρ.1 + 1 : ℂ) * μ ^ ρ.1)⁻¹ * μ = ((ρ.1 + 1 : ℂ) * μ ^ (ρ.1 - 1))⁻¹ := by
      rw [hpow_split, mul_comm (μ ^ (ρ.1 - 1)) μ,
        mul_left_comm (ρ.1 + 1 : ℂ) μ (μ ^ (ρ.1 - 1)), _root_.mul_inv_rev,
        inv_mul_cancel_right₀ hμ]
    simp only [M, Ω, B₁, B₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, mul_comm μ _, hsc, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hΔ₂₁ : Δ₂₁ = Mc * (Ωc * wtQ₂ * B₁ * Q₁ + μ • (wtQ₂ * B₂ * Q₁)) := by
    rw [show Δ₂₁ = firstOrderDeltaBlock Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω from rfl,
      firstOrderDeltaBlock_def]
    simp [Ω, B₁, B₂, Matrix.mul_smul]
  have hY_eq : Y = (μ • 1 - Ωc)⁻¹ * Δ₂₁ := by
    by_cases hm : Nonempty m
    · have hcard_pos : 0 < Fintype.card m := Fintype.card_pos
      have hchar_μ : (μ • (1 : Matrix m m ℂ)).charpoly = (X - C μ) ^ Fintype.card m := by
        rw [show μ • (1 : Matrix m m ℂ) = Matrix.diagonal fun _ : m ↦ μ by
          ext i j; by_cases h : i = j <;> simp [h], Matrix.charpoly_diagonal]; simp
      rw [hchar_μ] at hCop
      obtain ⟨a0, b, hab0⟩ := hCop; obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
      have hab : (a0 * (X - C μ) ^ d) * (X - C μ) + b * Ωc.charpoly = 1 := by
        rw [hd, pow_succ'] at hab0; linear_combination hab0
      have heval : Ωc.charpoly.eval μ ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval μ) hab; simp [h0] at this
      have hdet : (μ • (1 : Matrix mc' mc' ℂ) - Ωc).det ≠ 0 := by
        rw [show (μ • (1 : Matrix mc' mc' ℂ) - Ωc) = Matrix.scalar mc' μ - Ωc by
          ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h], ← eval_charpoly]
        exact heval
      have hlin : (μ • (1 : Matrix mc' mc' ℂ) - Ωc) * Y = Δ₂₁ := by
        have h1 : (μ • (1 : Matrix mc' mc' ℂ)) * Y = Y * (μ • (1 : Matrix m m ℂ)) := by simp
        rw [Matrix.sub_mul, h1]
        exact eq_of_sub_eq_zero (by
          have hY' : Ωc * Y - Y * (μ • (1 : Matrix m m ℂ)) + Δ₂₁ = 0 := hY
          rw [← neg_eq_zero]; convert hY' using 1; abel)
      rw [← hlin, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mul]
    · have : IsEmpty m := not_nonempty_iff.mp hm; ext i j; exact IsEmpty.elim ‹_› j
  have hH₁ : jordanFirstOrderH1 Ξ Ξc D ρ hρ Q₁ Ω Q₂ Y =
      μ • (jordanWtXi Ξ ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩ *
          firstOrderStackC Ξ Ξc D ρ hρ * Q₁) +
        jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₂ * ((μ • 1 - Ωc)⁻¹ * Δ₂₁) +
        μ • (jordanWtXiSecond Ξ ρ hρ * jordanStackIG Ξ Ξc D ρ * Q₁) := by
    rw [jordanFirstOrderH1_def, hY_eq]; simp [Ω, Matrix.mul_smul, Matrix.mul_assoc]
  exact ⟨hΦ₀_inv, hΨ₀_inv, hΨ₀Φ₀, hM_inv, hΔ₁₁, hΔ₂₁, hY_eq, hH₁⟩

end Papers.arxiv_2311_12219
