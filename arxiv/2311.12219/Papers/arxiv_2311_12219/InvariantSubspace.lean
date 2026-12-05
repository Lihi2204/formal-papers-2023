/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.CompanionBasis

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Fractional-Order Full and Partial Invariant Subspace Perturbation

Formalizes the main invariant subspace perturbation theorems of Section 3 of Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`), covering the full
`t^{1/(\rho+1)}`-order invariant subspace expansion, direct-sum gluing of
invariant subspaces, companion root basis construction from `S_\rho`, and the partial invariant
subspace perturbation theorem, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12219.theorem_2_5_invariant_subspace`: full `t^{1/(\rho+1)}`-order
  invariant subspace perturbation expansion.
* `Papers.arxiv_2311_12219.invariant_subspace_fromCols_fromBlocks`: direct-sum gluing of
  invariant subspace relations (`Remark (a)`).
* `Papers.arxiv_2311_12219.companionBasis_of_single_eigenvalue`: companion invariant basis
  construction from an invariant block of `S_\rho` and a matrix root `\Omega^{\rho+1} = S_{11}`.
* `Papers.arxiv_2311_12219.companionBasis_top_of_hatV22_mul_eq`: recovery of `\Phi_0` and
  `S_\rho Q_1 = Q_1 \Omega^{\rho+1}` from the top block `Q_1` of `\Phi_0`.
* `Papers.arxiv_2311_12219.theorem_2_invariant_subspace`: partial invariant subspace perturbation
  expansion for a spectrally isolated block `\Omega` of `\Theta_\rho`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`, Section 3):
* `\label{thm2.5}` (`lines 1405-1436`): `theorem_2_5_invariant_subspace`.
* `lines 1441-1445`, `1595-1597`: `invariant_subspace_fromCols_fromBlocks`.
* `lines 1471-1486`: `companionBasis_of_single_eigenvalue`, `companionBasis_top_of_hatV22_mul_eq`.
* `\label{thm2}` (`lines 1508-1580`): `theorem_2_invariant_subspace`.

## Formalization Notes

In `\label{thm2.5}` (`line 1408`) and `\label{thm2}` (`line 1511`), the source states only that
`W_1, \dots, W_\rho` are invertible, whereas constructing `G_\rho^{(\rho)} =
-W_{\rho+1}^{-1} Z_{\rho+1,\rho}` and inverting `V_{33}` when `\rho < k` requires `W_{\rho+1}`
(`jordanWSucc Ξ Ξc D ρ`) to be invertible as well; both theorems include the sharp hypothesis
`IsUnit (jordanWSucc Ξ Ξc D ρ)` (with the counterexample formalized in
`InvariantSubspaceCorollaries`).
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter Topology Asymptotics
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Fractional-power, asymptotic, and full-column-rank helpers -/

section Helpers

private lemma cpow_nat_div_eq_rpow {t : ℝ} (ht : 0 ≤ t) (N d : ℕ) :
    (t : ℂ) ^ (((N : ℕ) : ℂ) / ((d : ℕ) : ℂ)) = ((t ^ ((N : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
  have hcast : (((N : ℕ) : ℂ) / ((d : ℕ) : ℂ)) = ((((N : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_cpow ht]

private lemma cpow_one_div_succ_eq_rpow_inv {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    (t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)) = ((t ^ ((r + 1 : ℝ)⁻¹) : ℝ) : ℂ) := by
  simpa [one_div] using cpow_nat_div_eq_rpow ht 1 (r + 1)

private lemma cpow_one_div_succ_pow {t : ℝ} (ht : 0 ≤ t) (r l : ℕ) :
    ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ))) ^ l =
      (t : ℂ) ^ (((l : ℕ) : ℂ) / (r + 1 : ℂ)) := by
  rw [cpow_one_div_succ_eq_rpow_inv ht r, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht, inv_mul_eq_div]
  simpa [Nat.cast_add_one] using (cpow_nat_div_eq_rpow ht l (r + 1)).symm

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

private lemma tendsto_ofReal_nhdsGT :
    Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
  (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma isBigO_cpow_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {N r : ℕ} (hf : f =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ N) :
    (fun t : ℝ ↦ f ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)))) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (t : ℂ) ^ (((N : ℕ) : ℂ) / (r + 1 : ℂ)) := by
  have hb := Complex.isBigO_rpow_inv_of_isBigO_pow (ρ := r + 1) hf
  have hb' : (fun t : ℝ ↦ f ((t : ℂ) ^ ((1 : ℂ) / (r + 1 : ℂ)))) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
    refine hb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Nat.cast_add_one, ← cpow_one_div_succ_eq_rpow_inv ht.le r]
  refine hb'.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have heq : (t : ℂ) ^ (((N : ℕ) : ℂ) / (r + 1 : ℂ)) =
      ((t ^ ((N : ℝ) / ((r + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    simpa [Nat.cast_add_one] using cpow_nat_div_eq_rpow ht.le N (r + 1)
  rw [one_mul, heq, Complex.norm_real]

private lemma analyticAt_sub_zero_isBigO_pow_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    (fun w : ℂ ↦ f w - f 0) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 1 := by
  obtain ⟨p, R, hp⟩ := hf
  have hp0 : p.coeff 0 = f 0 := hp.coeff_zero 1
  have h1 : (fun w : ℂ ↦ f w - f 0) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ ‖w‖ ^ 1 := by
    refine (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 1).congr'
      (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp [FormalMultilinearSeries.partialSum, hp0]
  exact h1.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp))

private lemma analyticAt_isBigO_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    f =O[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := by
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 one_pos
  refine Asymptotics.IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with w hw
  have hlt : ‖f w - f 0‖ < 1 := by simpa [dist_eq_norm] using hbd hw
  have hle : ‖f w‖ ≤ ‖f 0‖ + 1 := by linarith [norm_sub_norm_le (f w) (f 0)]
  simpa using hle

private lemma isBigO_univ_sum {α ι E F : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {L : Filter α} {f : ι → α → E} {g : α → F}
    (hf : ∀ i, f i =O[L] g) :
    (fun x ↦ ∑ i : ι, f i x) =O[L] g :=
  (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦ hf i).congr'
    (Eventually.of_forall fun x ↦ Finset.sum_apply x Finset.univ f)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_matrix_mul {α : Type*} {l₁ l₂ l₃ : Type*} [Fintype l₁] [Fintype l₂]
    [Fintype l₃] {L : Filter α} {A : α → Matrix l₁ l₂ ℂ} {B : α → Matrix l₂ l₃ ℂ}
    {f g : α → ℂ} (hA : A =O[L] f) (hB : B =O[L] g) :
    (fun x ↦ A x * B x) =O[L] fun x ↦ f x * g x := by
  rw [Matrix.isBigO_iff_entrywise] at hA hB ⊢
  intro i j
  simp only [Matrix.mul_apply]
  exact isBigO_univ_sum fun u ↦ (hA i u).mul (hB u j)

private lemma mulVecLin_injective_iff_rank_eq_card {r c : Type*} [Fintype c]
    (M : Matrix r c ℂ) :
    Function.Injective M.mulVecLin ↔ M.rank = Fintype.card c := by
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℂ (c → ℂ) at hrk
  rw [Module.finrank_fintype_fun_eq_card] at hrk
  constructor
  · intro hinj
    have hk0 : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
    omega
  · intro hr
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

private lemma rank_mul_eq_card_of_rank_eq_card {l p m : Type*} [Fintype p] [Fintype m]
    {A : Matrix l p ℂ} {B : Matrix p m ℂ}
    (hA : A.rank = Fintype.card p) (hB : B.rank = Fintype.card m) :
    (A * B).rank = Fintype.card m := by
  rw [← mulVecLin_injective_iff_rank_eq_card, Matrix.mulVecLin_mul]
  exact ((mulVecLin_injective_iff_rank_eq_card A).mpr hA).comp
    ((mulVecLin_injective_iff_rank_eq_card B).mpr hB)

private lemma rank_xi_add_mul_wtX {n mc : Type*} [Finite n] [Fintype mc]
    [DecidableEq mc] {k : ℕ} {s : Fin k → ℕ} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (P : Matrix mc (JordanIdx s) ℂ) {m : Type*} [Fintype m] {Y : Matrix (JordanIdx s) m ℂ}
    (hY : Y.rank = Fintype.card m) :
    ((Ξ + Ξc * P) * Y).rank = Fintype.card m := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  refine le_antisymm (rank_le_card_width _) ?_
  have hleft : (jordanSigma Ξ Ξc)ᴴ * ((Ξ + Ξc * P) * Y) = Y := by
    rw [← Matrix.mul_assoc, Matrix.mul_add, ← Matrix.mul_assoc,
      jordanSigma_conjTranspose_mul_xi hBij, jordanSigma_conjTranspose_mul_xiC hBij,
      Matrix.zero_mul, add_zero, Matrix.one_mul]
  rw [← hY]
  conv_lhs => rw [← hleft]
  exact rank_mul_le_right _ _

private lemma perturbed_mul_X_eq {n mc m' : Type*} [Fintype n] [Fintype mc] [Fintype m']
    [DecidableEq m'] {k : ℕ} {s : Fin k → ℕ} {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {P : Matrix mc (JordanIdx s) ℂ}
    {M : Matrix (JordanIdx s) (JordanIdx s) ℂ} {Y : Matrix (JordanIdx s) m' ℂ}
    {Θ : Matrix m' m' ℂ} {lam₀ tc zc : ℂ}
    (hRic : (A + tc • D) * (Ξ + Ξc * P) = (Ξ + Ξc * P) * (lam₀ • 1 + jordanNilp s + tc • M))
    (hY : (jordanNilp s + tc • M) * Y = Y * (zc • Θ)) :
    (A + tc • D) * ((Ξ + Ξc * P) * Y) = ((Ξ + Ξc * P) * Y) * (lam₀ • 1 + zc • Θ) := by
  have hmid : (lam₀ • 1 + jordanNilp s + tc • M) * Y = Y * (lam₀ • 1 + zc • Θ) := by
    simp only [add_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hY,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hRic, Matrix.mul_assoc, hmid, ← Matrix.mul_assoc]

end Helpers

/-! ### 2. Full fractional-order invariant subspace expansion and direct-sum gluing -/

section FullInvariantSubspace

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Full fractional-order invariant subspace expansion for `A + t D` associated with the
`(\rho.1 + 1)`-st Jordan block size under invertibility of `jordanW` and `jordanWSucc`,
decomposing `X(t)` into `\Xi \wt G + \sum_i \Xi_i \wt X_i(t) + O(t)` with exact entrywise
fractional orders along `𝓝[>] (0 : ℝ)`. -/
theorem theorem_2_5_invariant_subspace {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ}
    (ρ : Fin k) (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / (ρ.1 + 1 : ℂ))
    ∃ (X : ℝ → Matrix n (HatIdx2 s ρ) ℂ)
      (Θhat : ℝ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ)
      (wtX_blk : (i : Fin k) → ℝ → Matrix (Fin (i.1 + 1) × Fin (s i)) (HatIdx2 s ρ) ℂ)
      (R_X : ℝ → Matrix n (HatIdx2 s ρ) ℂ),
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (A + (t : ℂ) • D) * X t = X t * (lam₀ • 1 + z t • Θhat t) ∧
        (X t).rank = Fintype.card (HatIdx2 s ρ)) ∧
      ((fun t ↦ Θhat t - hatV22 Ξ Ξc D ρ) =O[𝓝[>] (0 : ℝ)]
        fun t ↦ (t : ℂ) ^ ((1 : ℂ) / (ρ.1 + 1 : ℂ))) ∧
      (∀ t > 0, X t = Ξ * jordanWtG Ξ Ξc D ρ +
        (∑ i : Fin k, jordanColGroup Ξ i * wtX_blk i t) + R_X t) ∧
      (R_X =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ)) ∧
      (∀ t > 0, ∀ l u q, wtX_blk ρ t (l, u) q =
        if 0 < l.1 ∧ l = q.sub ∧ u = q.rep then
          (t : ℂ) ^ ((l.1 : ℂ) / (ρ.1 + 1 : ℂ)) else 0) ∧
      (∀ (i : Fin k), i < ρ → ∀ l u q,
        (fun t ↦ wtX_blk i t (l, u) q) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ (((ρ.1 - i.1 + l.1 : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) ∧
      (∀ (i : Fin k), ρ < i → ∀ l u q,
        (fun t ↦ wtX_blk i t (l, u) q) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^
            (((if l.1 = 0 then 1 else min l.1 (ρ.1 + 1) : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) := by
  intro z
  obtain ⟨P, X₁, X₂, Θhat_z, hP_an, _, _, _, hΘ_an, hwtX_an, hP0, _, hΘ0, _, _,
    hZ_ev, hP_ev, hOrd_lt, hOrd_eq, hOrd_gt⟩ :=
    exists_analyticAt_jordanWtX_deflating ρ hBij hA hSpec hW hWSucc
  let wtX_z : ℂ → Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ :=
    fun w ↦ jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w
  let X : ℝ → Matrix n (HatIdx2 s ρ) ℂ := fun t ↦ (Ξ + Ξc * P (t : ℂ)) * wtX_z (z t)
  let Θhat : ℝ → Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ := fun t ↦ Θhat_z (z t)
  let wtX_blk : (i : Fin k) → ℝ → Matrix (Fin (i.1 + 1) × Fin (s i)) (HatIdx2 s ρ) ℂ :=
    fun i t ↦ jordanGroupProj s i (wtX_z (z t) - jordanWtG Ξ Ξc D ρ)
  let R_X : ℝ → Matrix n (HatIdx2 s ρ) ℂ := fun t ↦ Ξc * P (t : ℂ) * wtX_z (z t)
  refine ⟨X, Θhat, wtX_blk, R_X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_cpow_one_div_succ_nhdsGT ρ.1).eventually hZ_ev,
      tendsto_ofReal_nhdsGT.eventually hP_ev] with t (ht : 0 < t) hz_ev ht_ev
    obtain ⟨hwtX_eq, hwtX_rk⟩ := hz_ev (cpow_one_div_succ_ne_zero ht ρ.1)
    have hpow : (z t) ^ (ρ.1 + 1) = (t : ℂ) := cpow_one_div_succ_pow_self ht.le ρ.1
    change (jordanNilp s + (z t) ^ (ρ.1 + 1) •
      (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P ((z t) ^ (ρ.1 + 1)))) * wtX_z (z t) =
      wtX_z (z t) * (z t • Θhat_z (z t)) at hwtX_eq
    rw [hpow] at hwtX_eq
    exact ⟨perturbed_mul_X_eq ht_ev.1 hwtX_eq, rank_xi_add_mul_wtX hBij (P (t : ℂ)) hwtX_rk⟩
  · have hΘ_w : (fun w ↦ Θhat_z w - hatV22 Ξ Ξc D ρ) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 1 := by
      simpa [hΘ0] using analyticAt_sub_zero_isBigO_pow_one hΘ_an
    exact (isBigO_cpow_of_isBigO_pow (r := ρ.1) hΘ_w).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
  · intro t _
    dsimp only [X, wtX_blk, R_X]
    rw [← xi_mul_eq_sum_jordanColGroup, ← Matrix.mul_add,
      add_sub_cancel, Matrix.add_mul]
  · have hP_t : (fun t : ℝ ↦ P (t : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) := by
      have hPw : P =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w := by
        simpa [hP0, pow_one] using analyticAt_sub_zero_isBigO_pow_one hP_an
      exact hPw.comp_tendsto tendsto_ofReal_nhdsGT
    have hΞcP : (fun t : ℝ ↦ Ξc * P (t : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) := by
      simpa using isBigO_matrix_mul
        (Asymptotics.isBigO_const_const Ξc one_ne_zero (𝓝[>] (0 : ℝ))) hP_t
    have hwtX_bd : (fun t : ℝ ↦ wtX_z (z t)) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℂ) :=
      (analyticAt_isBigO_const hwtX_an).comp_tendsto (tendsto_cpow_one_div_succ_nhdsGT ρ.1)
    simpa [R_X] using isBigO_matrix_mul hΞcP hwtX_bd
  · intro t (ht : 0 < t) l u q
    simp only [wtX_blk, jordanGroupProj_apply, Matrix.sub_apply, wtX_z, hOrd_eq,
      add_sub_cancel_left, jordanWtXRho_apply, true_and]
    split_ifs with h1 h2 h2
    · exact cpow_one_div_succ_pow ht.le ρ.1 l.1
    · exfalso; exact h2 ⟨h1.1, Fin.ext h1.2.1, Fin.ext h1.2.2⟩
    · exfalso; exact h1 ⟨h2.1, congrArg Fin.val h2.2.1, congrArg Fin.val h2.2.2⟩
    · rfl
  · intro i hi l u q
    have h0 := hOrd_lt i hi l u q
    have hsub : (fun w ↦ (wtX_z w - jordanWtG Ξ Ξc D ρ) ⟨i, l, u⟩ q) =O[𝓝 (0 : ℂ)]
        fun w ↦ w ^ (ρ.1 - i.1 + l.1) := by
      refine h0.congr' (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp [wtX_z, jordanWtXRho_apply, hi.ne]
    exact (isBigO_cpow_of_isBigO_pow (r := ρ.1) hsub).congr'
      (Eventually.of_forall fun t ↦ by simp only [wtX_blk, jordanGroupProj_apply, z])
      (Eventually.of_forall fun _ ↦ rfl)
  · intro i hi l u q
    have h0 := hOrd_gt i hi l u q
    have hsub : (fun w ↦ (wtX_z w - jordanWtG Ξ Ξc D ρ) ⟨i, l, u⟩ q) =O[𝓝 (0 : ℂ)]
        fun w ↦ w ^ (if l.1 = 0 then 1 else min l.1 (ρ.1 + 1)) := by
      refine h0.congr' (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp [wtX_z, jordanWtXRho_apply, hi.ne']
    exact (isBigO_cpow_of_isBigO_pow (r := ρ.1) hsub).congr'
      (Eventually.of_forall fun t ↦ by simp only [wtX_blk, jordanGroupProj_apply, z])
      (Eventually.of_forall fun _ ↦ rfl)

/-- Direct-sum gluing of two invariant subspaces of `A + t D` via `fromCols` and `fromBlocks`. -/
theorem invariant_subspace_fromCols_fromBlocks {n' m₁ m₂ : Type*} [Fintype n'] [Fintype m₁]
    [Fintype m₂] {A D : Matrix n' n' ℂ} {t : ℂ} {H₁ : Matrix n' m₁ ℂ} {H₂ : Matrix n' m₂ ℂ}
    {C₁ : Matrix m₁ m₁ ℂ} {C₂ : Matrix m₂ m₂ ℂ}
    (h₁ : (A + t • D) * H₁ = H₁ * C₁) (h₂ : (A + t • D) * H₂ = H₂ * C₂) :
    (A + t • D) * fromCols H₁ H₂ = fromCols H₁ H₂ * fromBlocks C₁ 0 0 C₂ := by
  rw [fromCols_mul_fromBlocks]
  ext r (c₁ | c₂)
  · simpa [Matrix.mul_apply] using congrFun (congrFun h₁ r) c₁
  · simpa [Matrix.mul_apply] using congrFun (congrFun h₂ r) c₂

end FullInvariantSubspace

/-! ### 3. Companion basis root construction and partial invariant subspace theorem -/

section PartialInvariantSubspace

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Constructing a full-column-rank companion invariant basis of `hatV22` from a full-column-rank
invariant subspace `Q₁` of `jordanS` and a `(ρ.1 + 1)`-th root `Ω` of `S₁₁`, together with unit
inheritance `IsUnit (jordanS Ξ Ξc D ρ ρ) → IsUnit S₁₁`. -/
theorem companionBasis_of_single_eigenvalue {m : Type*} [Fintype m] [DecidableEq m]
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {Q₁ : Matrix (Fin (s ρ)) m ℂ} {S₁₁ Ω : Matrix m m ℂ}
    (hSQ : jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * S₁₁) (hQ₁ : Q₁.rank = Fintype.card m)
    (hΩ : Ω ^ (ρ.1 + 1) = S₁₁) :
    (IsUnit (jordanS Ξ Ξc D ρ ρ) → IsUnit S₁₁) ∧
      (jordanCompanionBasis s ρ Q₁ Ω).rank = Fintype.card m ∧
      hatV22 Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω =
        jordanCompanionBasis s ρ Q₁ Ω * Ω := by
  refine ⟨fun hUnitS ↦ ?_, rank_jordanCompanionBasis_of_rank_eq_card hQ₁,
    (hatV22_mul_eq_iff_companionBasis Ξ Ξc D ρ _ Ω).mpr ⟨Q₁, rfl, by rw [hΩ, hSQ]⟩⟩
  obtain ⟨⟨q, hchar⟩, _⟩ := Matrix.dvd_charpoly_of_mul_eq_mul_of_rank_eq_card hQ₁ hSQ
  have hev := congrArg (eval (0 : ℂ)) hchar
  rw [eval_mul, eval_charpoly, eval_charpoly] at hev
  simp only [map_zero, zero_sub] at hev
  have hdetS : (-jordanS Ξ Ξc D ρ ρ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hUnitS.neg)
  rw [hev] at hdetS
  have hdet11 : (-S₁₁).det ≠ 0 := left_ne_zero_of_mul hdetS
  have hdet_pos : S₁₁.det ≠ 0 := fun h0 ↦ hdet11 (by rw [Matrix.det_neg, h0, mul_zero])
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_pos)

/-- Any invariant basis `Φ₀` satisfying `hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω` is the companion basis
generated by its top block `Q₁ := fun u c ↦ Φ₀ ⟨0, u⟩ c` with `S_ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1)`. -/
theorem companionBasis_top_of_hatV22_mul_eq {m : Type*} [Fintype m] [DecidableEq m]
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {Φ₀ : Matrix (HatIdx2 s ρ) m ℂ} {Ω : Matrix m m ℂ}
    (hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω) :
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    Φ₀ = jordanCompanionBasis s ρ Q₁ Ω ∧
      jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1) := by
  intro Q₁
  obtain ⟨Q₁', hΦ₀_eq, hSQ'⟩ := (hatV22_mul_eq_iff_companionBasis Ξ Ξc D ρ Φ₀ Ω).mp hΦ₀_inv
  have hQ_eq : Q₁ = Q₁' := by
    ext u c
    simp [Q₁, hΦ₀_eq]
  rw [hQ_eq]
  exact ⟨hΦ₀_eq, hSQ'⟩

/-- Partial invariant subspace perturbation expansion for a spectrally isolated invariant block
`(Φ₀, Ω)` of `hatV22 Ξ Ξc D ρ`, producing `H(t)` and `C(t) = lam₀ • 1 + z(t) • Ω + O(t^{2/(ρ+1)})`
with exact entrywise fractional orders across all Jordan column groups. -/
theorem theorem_2_invariant_subspace {m : Type*} [Fintype m] [DecidableEq m]
    {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} (ρ : Fin k)
    (Φ₀ : Matrix (HatIdx2 s ρ) m ℂ) (Ω : Matrix m m ℂ)
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hΦ₀_rk : Φ₀.rank = Fintype.card m)
    (hΦ₀_inv : hatV22 Ξ Ξc D ρ * Φ₀ = Φ₀ * Ω)
    (hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly)) :
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / (ρ.1 + 1 : ℂ))
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    Φ₀ = jordanCompanionBasis s ρ Q₁ Ω ∧
      jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1) ∧
      ∃ (H : ℝ → Matrix n m ℂ) (C : ℝ → Matrix m m ℂ)
        (H_blk : (i : Fin k) → ℝ → Matrix (Fin (i.1 + 1) × Fin (s i)) m ℂ)
        (R_H : ℝ → Matrix n m ℂ),
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m) ∧
        ((fun t ↦ C t - (lam₀ • 1 + z t • Ω)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        (∀ t > 0, H t = jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ +
          (∑ i : Fin k, jordanColGroup Ξ i * H_blk i t) + R_H t) ∧
        (R_H =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ)) ∧
        (∀ l u c, (fun t ↦ H_blk ρ t (l, u) c -
            (if 0 < l.1 then (Q₁ * (z t • Ω) ^ l.1) u c else 0)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ (((l.1 + 1 : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        (∀ (i : Fin k), i < ρ → ∀ l u c,
          (fun t ↦ H_blk i t (l, u) c) =O[𝓝[>] (0 : ℝ)]
            fun t ↦ (t : ℂ) ^ (((ρ.1 - i.1 + l.1 : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        (∀ (i : Fin k), ρ < i → ∀ l u c,
          (fun t ↦ H_blk i t (l, u) c) =O[𝓝[>] (0 : ℝ)]
            fun t ↦ (t : ℂ) ^
              (((if l.1 = 0 then 1 else min l.1 (ρ.1 + 1) : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) := by
  intro z Q₁
  obtain ⟨hΦ₀_comp, hSQ⟩ := companionBasis_top_of_hatV22_mul_eq hΦ₀_inv
  refine ⟨hΦ₀_comp, hSQ, ?_⟩
  obtain ⟨P, X₁, X₂, Θhat_z, hP_an, _, _, _, hΘ_an, hwtX_an, hP0, _, hΘ0, _, _,
    hZ_ev, hP_ev, hOrd_lt, _, hOrd_gt⟩ :=
    exists_analyticAt_jordanWtX_deflating ρ hBij hA hSpec hW hWSucc
  obtain ⟨_, _, Ψ₀, _, Φ_z, Ω_z, _, _, _, _, _, _, _, hΦ_an, hΩ_an, hΦ0, hΩ0, hΦ_ev, _, _⟩ :=
    Matrix.exists_analyticAt_invariantBasis_of_rank_isCoprime hΘ_an Φ₀ Ω hΦ₀_rk
      (by rwa [hΘ0]) (by rwa [hΘ0])
  let wtX_z : ℂ → Matrix (JordanIdx s) (HatIdx2 s ρ) ℂ :=
    fun w ↦ jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w
  let X : ℝ → Matrix n (HatIdx2 s ρ) ℂ := fun t ↦ (Ξ + Ξc * P (t : ℂ)) * wtX_z (z t)
  let H : ℝ → Matrix n m ℂ := fun t ↦ X t * Φ_z (z t)
  let C : ℝ → Matrix m m ℂ := fun t ↦ lam₀ • 1 + z t • Ω_z (z t)
  let H_blk : (i : Fin k) → ℝ → Matrix (Fin (i.1 + 1) × Fin (s i)) m ℂ :=
    fun i t ↦ jordanGroupProj s i (wtX_z (z t) * Φ_z (z t) - jordanWtG Ξ Ξc D ρ * Φ₀)
  let R_H : ℝ → Matrix n m ℂ := fun t ↦ Ξc * P (t : ℂ) * wtX_z (z t) * Φ_z (z t)
  have hΔΦ : (fun w ↦ Φ_z w - Φ₀) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 1 := by
    simpa [hΦ0] using analyticAt_sub_zero_isBigO_pow_one hΦ_an
  have hΦ_bd : Φ_z =O[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := analyticAt_isBigO_const hΦ_an
  refine ⟨H, C, H_blk, R_H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_cpow_one_div_succ_nhdsGT ρ.1).eventually hZ_ev,
      (tendsto_cpow_one_div_succ_nhdsGT ρ.1).eventually hΦ_ev,
      tendsto_ofReal_nhdsGT.eventually hP_ev] with t (ht : 0 < t) hz_ev hφ_ev ht_ev
    obtain ⟨hwtX_eq, hwtX_rk⟩ := hz_ev (cpow_one_div_succ_ne_zero ht ρ.1)
    have hpow : (z t) ^ (ρ.1 + 1) = (t : ℂ) := cpow_one_div_succ_pow_self ht.le ρ.1
    change (jordanNilp s + (z t) ^ (ρ.1 + 1) •
      (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P ((z t) ^ (ρ.1 + 1)))) * wtX_z (z t) =
      wtX_z (z t) * (z t • Θhat_z (z t)) at hwtX_eq
    rw [hpow] at hwtX_eq
    have hX_inv : (A + (t : ℂ) • D) * X t = X t * (lam₀ • 1 + z t • Θhat_z (z t)) :=
      perturbed_mul_X_eq ht_ev.1 hwtX_eq
    have hX_rk : (X t).rank = Fintype.card (HatIdx2 s ρ) :=
      rank_xi_add_mul_wtX hBij (P (t : ℂ)) hwtX_rk
    have hΦ_rk : (Φ_z (z t)).rank = Fintype.card m := by
      refine le_antisymm (rank_le_card_width _) ?_
      rw [← rank_one (R := ℂ) (n := m), ← hφ_ev.2.1]
      exact rank_mul_le_right Ψ₀ (Φ_z (z t))
    refine ⟨?_, rank_mul_eq_card_of_rank_eq_card hX_rk hΦ_rk⟩
    have hΘΦ : Θhat_z (z t) * Φ_z (z t) = Φ_z (z t) * Ω_z (z t) := hφ_ev.1
    have hmidΦ : (lam₀ • 1 + z t • Θhat_z (z t)) * Φ_z (z t) =
        Φ_z (z t) * (lam₀ • 1 + z t • Ω_z (z t)) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hΘΦ,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    dsimp only [H, C]
    rw [← Matrix.mul_assoc, hX_inv, Matrix.mul_assoc, hmidΦ, ← Matrix.mul_assoc]
  · have hC_w : (fun w : ℂ ↦ w • (Ω_z w - Ω)) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 2 := by
      rw [Matrix.isBigO_iff_entrywise]
      intro u v
      have hΩ_uv : (fun w : ℂ ↦ Ω_z w u v - Ω u v) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 1 := by
        have hm := Matrix.isBigO_iff_entrywise.mp (analyticAt_sub_zero_isBigO_pow_one hΩ_an) u v
        simpa [hΩ0] using hm
      have hmul := (Asymptotics.isBigO_refl (fun w : ℂ ↦ w) (𝓝 0)).mul hΩ_uv
      simpa [sq] using hmul
    have hC_t := isBigO_cpow_of_isBigO_pow (r := ρ.1) hC_w
    refine hC_t.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ by norm_num)
    dsimp only [C]
    rw [add_sub_add_left_eq_sub, ← smul_sub]
  · intro t _
    dsimp only [H, X, H_blk, R_H]
    have hlead : Ξ * (jordanWtG Ξ Ξc D ρ * Φ₀) =
        jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ := by
      rw [← Matrix.mul_assoc, hΦ₀_comp, xi_mul_jordanWtG_mul_companion]
    rw [Matrix.add_mul, Matrix.add_mul, ← xi_mul_eq_sum_jordanColGroup,
      ← hlead, Matrix.mul_sub, Matrix.mul_assoc Ξ, add_sub_cancel]
  · have hP_t : (fun t : ℝ ↦ P (t : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) := by
      have hPw : P =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w := by
        simpa [hP0, pow_one] using analyticAt_sub_zero_isBigO_pow_one hP_an
      exact hPw.comp_tendsto tendsto_ofReal_nhdsGT
    have hΞcP : (fun t : ℝ ↦ Ξc * P (t : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ (t : ℂ) := by
      simpa using isBigO_matrix_mul
        (Asymptotics.isBigO_const_const Ξc one_ne_zero (𝓝[>] (0 : ℝ))) hP_t
    have hwtXΦ : (fun t : ℝ ↦ wtX_z (z t) * Φ_z (z t)) =O[𝓝[>] (0 : ℝ)]
        fun _ : ℝ ↦ (1 : ℂ) := by
      have hw : (fun w ↦ wtX_z w * Φ_z w) =O[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := by
        simpa using isBigO_matrix_mul (analyticAt_isBigO_const hwtX_an) hΦ_bd
      exact hw.comp_tendsto (tendsto_cpow_one_div_succ_nhdsGT ρ.1)
    simpa [R_H, Matrix.mul_assoc] using isBigO_matrix_mul hΞcP hwtXΦ
  · intro l u c
    by_cases hl0 : 0 < l.1
    · have hl_ne : l.1 ≠ 0 := hl0.ne'
      have hw_rho : (fun w : ℂ ↦ (wtX_z w * Φ_z w - jordanWtG Ξ Ξc D ρ * Φ₀) ⟨ρ, l, u⟩ c -
          (Q₁ * (w • Ω) ^ l.1) u c) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ (l.1 + 1) := by
        have hΔ_entry := Matrix.isBigO_iff_entrywise.mp hΔΦ ⟨l, u⟩ c
        have hprod := (Asymptotics.isBigO_refl (fun w : ℂ ↦ w ^ l.1) (𝓝 0)).mul hΔ_entry
        refine hprod.congr' (Eventually.of_forall fun w ↦ ?_)
          (Eventually.of_forall fun w ↦ by dsimp only; rw [pow_add])
        dsimp only [wtX_z]
        have hG0 : (jordanWtG Ξ Ξc D ρ * Φ₀) ⟨ρ, l, u⟩ c = 0 := by
          simp [Matrix.mul_apply, jordanWtG_apply, hl_ne]
        have hX0 : (jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w * Φ_z w) ⟨ρ, l, u⟩ c =
            w ^ l.1 * Φ_z w ⟨l, u⟩ c := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨l, u⟩]
          · rw [jordanWtX_apply_eq]; simp
          · intro q _ hq
            rw [jordanWtX_apply_eq]
            have hne : ¬ (l = q.sub ∧ u = q.rep) := fun ⟨h1, h2⟩ ↦
              hq (HatIdx2.ext h1.symm h2.symm)
            simp [hne]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        have hQpow : (Q₁ * (w • Ω) ^ l.1) u c = w ^ l.1 * Φ₀ ⟨l, u⟩ c := by
          rw [smul_pow, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hΦ₀_comp,
            jordanCompanionBasis_apply]
        rw [Matrix.sub_apply, Matrix.sub_apply, hG0, sub_zero, hX0, hQpow, mul_sub]
      have ht := isBigO_cpow_of_isBigO_pow (r := ρ.1) hw_rho
      exact ht.congr' (Eventually.of_forall fun t ↦ by
        simp only [H_blk, jordanGroupProj_apply, hl0, ↓reduceIte, z])
        (Eventually.of_forall fun _ ↦ rfl)
    · have hl_eq0 : l.1 = 0 := Nat.eq_zero_of_not_pos hl0
      have hw_rho0 : (fun w : ℂ ↦ (wtX_z w * Φ_z w - jordanWtG Ξ Ξc D ρ * Φ₀) ⟨ρ, l, u⟩ c)
          =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ 1 := by
        have hΔ_entry := Matrix.isBigO_iff_entrywise.mp hΔΦ ⟨0, u⟩ c
        refine hΔ_entry.congr' (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        have hl_fin : l = 0 := Fin.ext hl_eq0
        subst hl_fin
        have hX0 : (jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w * Φ_z w) ⟨ρ, 0, u⟩ c =
            Φ_z w ⟨0, u⟩ c := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, u⟩]
          · rw [jordanWtX_apply_eq]; simp
          · intro q _ hq
            rw [jordanWtX_apply_eq]
            have hne : ¬ ((0 : Fin (ρ.1 + 1)) = q.sub ∧ u = q.rep) := fun ⟨h1, h2⟩ ↦
              hq (HatIdx2.ext h1.symm h2.symm)
            simp [hne]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        have hG0 : (jordanWtG Ξ Ξc D ρ * Φ₀) ⟨ρ, 0, u⟩ c = Φ₀ ⟨0, u⟩ c := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, u⟩]
          · simp [jordanWtG_apply]
          · intro q _ hq
            by_cases hq0 : q.sub.1 = 0
            · have hqu : (u : ℕ) ≠ (q.rep : ℕ) := fun he ↦
                hq (HatIdx2.ext (Fin.ext hq0.symm) (Fin.ext he)).symm
              simp [jordanWtG_apply, hq0, hqu]
            · simp [jordanWtG_apply, hq0]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        change (Φ_z w - Φ₀) ⟨0, u⟩ c =
          (jordanWtX Ξ Ξc D ρ (X₁ w) (X₂ w) w * Φ_z w - jordanWtG Ξ Ξc D ρ * Φ₀) ⟨ρ, 0, u⟩ c
        rw [Matrix.sub_apply, Matrix.sub_apply, hX0, hG0]
      have ht := isBigO_cpow_of_isBigO_pow (r := ρ.1) hw_rho0
      exact ht.congr' (Eventually.of_forall fun t ↦ by
        simp only [H_blk, jordanGroupProj_apply, hl0, ↓reduceIte, sub_zero, z])
        (Eventually.of_forall fun _ ↦ by simp only [hl_eq0, zero_add])
  · intro i hi l u c
    have hw_lt : (fun w : ℂ ↦ (wtX_z w * Φ_z w - jordanWtG Ξ Ξc D ρ * Φ₀) ⟨i, l, u⟩ c)
        =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ (ρ.1 - i.1 + l.1) := by
      have hsum : (fun w : ℂ ↦ ∑ q : HatIdx2 s ρ,
          (wtX_z w - jordanWtG Ξ Ξc D ρ) ⟨i, l, u⟩ q * Φ_z w q c)
          =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ (ρ.1 - i.1 + l.1) := by
        refine isBigO_univ_sum fun q ↦ ?_
        have h1 : (fun w ↦ (wtX_z w - jordanWtG Ξ Ξc D ρ) ⟨i, l, u⟩ q) =O[𝓝 (0 : ℂ)]
            fun w ↦ w ^ (ρ.1 - i.1 + l.1) := by
          refine (hOrd_lt i hi l u q).congr' (Eventually.of_forall fun w ↦ ?_)
            (Eventually.of_forall fun _ ↦ rfl)
          simp [wtX_z, jordanWtXRho_apply, hi.ne]
        simpa using h1.mul (Matrix.isBigO_iff_entrywise.mp hΦ_bd q c)
      refine hsum.congr' (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp [Matrix.sub_apply, Matrix.mul_apply, jordanWtG_apply, hi.ne, hi.not_gt]
    exact (isBigO_cpow_of_isBigO_pow (r := ρ.1) hw_lt).congr'
      (Eventually.of_forall fun t ↦ by simp only [H_blk, jordanGroupProj_apply, z])
      (Eventually.of_forall fun _ ↦ rfl)
  · intro i hi l u c
    let N_ord : ℕ := if l.1 = 0 then 1 else min l.1 (ρ.1 + 1)
    have hw_gt : (fun w : ℂ ↦ (wtX_z w * Φ_z w - jordanWtG Ξ Ξc D ρ * Φ₀) ⟨i, l, u⟩ c)
        =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ N_ord := by
      have hterm1 : (fun w : ℂ ↦ ∑ q : HatIdx2 s ρ,
          jordanWtG Ξ Ξc D ρ ⟨i, l, u⟩ q * (Φ_z w - Φ₀) q c)
          =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ N_ord := by
        by_cases hl0 : l.1 = 0
        · simp only [N_ord, hl0, ↓reduceIte]
          exact isBigO_univ_sum fun q ↦
            (Matrix.isBigO_iff_entrywise.mp hΔΦ q c).const_mul_left _
        · refine (Asymptotics.isBigO_zero (fun w : ℂ ↦ w ^ N_ord) (𝓝 0)).congr'
            (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
          symm
          exact Finset.sum_eq_zero fun q _ ↦ by simp [jordanWtG_apply, hl0]
      have hterm2 : (fun w : ℂ ↦ ∑ q : HatIdx2 s ρ,
          (wtX_z w - jordanWtG Ξ Ξc D ρ) ⟨i, l, u⟩ q * Φ_z w q c)
          =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ w ^ N_ord := by
        refine isBigO_univ_sum fun q ↦ ?_
        have h1 : (fun w ↦ (wtX_z w - jordanWtG Ξ Ξc D ρ) ⟨i, l, u⟩ q) =O[𝓝 (0 : ℂ)]
            fun w ↦ w ^ N_ord := by
          refine (hOrd_gt i hi l u q).congr' (Eventually.of_forall fun w ↦ ?_)
            (Eventually.of_forall fun _ ↦ rfl)
          simp [wtX_z, jordanWtXRho_apply, hi.ne']
        simpa using h1.mul (Matrix.isBigO_iff_entrywise.mp hΦ_bd q c)
      refine (hterm1.add hterm2).congr' (Eventually.of_forall fun w ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    exact (isBigO_cpow_of_isBigO_pow (r := ρ.1) hw_gt).congr'
      (Eventually.of_forall fun t ↦ by simp only [H_blk, jordanGroupProj_apply, z])
      (Eventually.of_forall fun _ ↦ rfl)

end PartialInvariantSubspace

end Papers.arxiv_2311_12219
