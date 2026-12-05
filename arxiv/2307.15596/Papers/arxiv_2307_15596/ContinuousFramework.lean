module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import Papers.arxiv_2307_15596.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 3.1 Continuous Zero-Finding Framework and Inexact Reduced Gradient Convergence

Formalization of Section 3.1 (`A General Framework for Finding Zeros of Continuous Mappings`) of
`arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh,
Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), together with the discrete tail
power-law rate lemma used in Kurdyka–Łojasiewicz rate analysis.

## Main declarations

- Null-iteration invariants: `InexactZeroScheme.eps_pos_all`, `InexactZeroScheme.r_pos_all`,
  `InexactZeroScheme.eps_antitone`, `InexactZeroScheme.r_antitone`,
  `InexactZeroScheme.eps_le_r_all`, `InexactZeroScheme.nullIter_mem_iff_tfae`,
  `InexactZeroScheme.tendsto_eps_zero_iff_tendsto_r_zero`,
  `InexactZeroScheme.tendsto_eps_zero_iff_infinite_nullIter`,
  `InexactZeroScheme.tendsto_r_zero_iff_infinite_nullIter`,
  `InexactZeroScheme.norm_d_eq_of_notMem_nullIter`,
  `InexactZeroScheme.r_lt_norm_d_of_notMem_nullIter`,
  `InexactZeroScheme.eps_le_norm_d_of_notMem_nullIter`,
  `InexactZeroScheme.norm_G_le_three_mul_norm_d`,
  `InexactZeroScheme.bounds_of_finite_nullIter`.
- Subsequential vanishing of `g`, `d`, `ε`, and `G(x)`:
  `InexactZeroScheme.tendsto_eps_zero_iff_exists_infinite_g_tendsto`,
  `InexactZeroScheme.tendsto_g_iff_tendsto_d_along_infinite`,
  `InexactZeroScheme.tendsto_G_of_tendsto_g_or_d_along_infinite`.
- Ostrowski cluster-point geometry and general convergence:
  `ostrowski_clusterSet_compact_connected`, `tendsto_of_isolated_clusterSet_of_ostrowski`,
  `convergence_zero_scheme`.
- Non-null subsequence extraction:
  `nonNullIndex_strictMono`, `nonNullIndex_notMem_nullIter`, `nonNullSeq_succ_eq`,
  `nonNullSeq_ne_succ`, `exists_tendsto_atTop_eq_nonNullSeq`, `clusterSet_nonNullSeq_eq`,
  `tendsto_iff_tendsto_nonNullSeq`.
- Discrete tail rate and gradient descent estimates:
  `rpow_tail_le_of_rpow_succ_le_sub`, `InexactZeroScheme.inner_grad_d_le_neg_norm_d_sq`,
  `InexactZeroScheme.descent_step`.
- Gradient-flow / KL convergence for `G = ∇f`:
  `convergence_irg_constant`, `convergence_irg_kl`, `convergence_irg_kl_rates`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.15596v1`):

- Remark `null remark 2` (`main.tex:490-512`): basic null-iteration properties.
- Proposition `goes to 0` (`main.tex:516-525`): `tendsto_eps_zero_iff_exists_infinite_g_tendsto`,
  `tendsto_g_iff_tendsto_d_along_infinite`, `tendsto_G_of_tendsto_g_or_d_along_infinite`.
- Lemma `lemma: ostrowski` (`main.tex:529-539`): `ostrowski_clusterSet_compact_connected`,
  `tendsto_of_isolated_clusterSet_of_ostrowski`.
- Theorem `corollary 2.6` (`main.tex:544-561`): `convergence_zero_scheme`.
- Proposition `0 prop non null sequence` (`main.tex:566-573`): non-null subsequence lemmas.
- Proposition `convergence IRG constant` (`main.tex:577-591`): `convergence_irg_constant`.
- Proposition `convergence IRG KL` (`main.tex:593-602`): `convergence_irg_kl`,
  `convergence_irg_kl_rates`.
- Lemma `lemma KL fran` (`main.tex:1089-1127`): `rpow_tail_le_of_rpow_succ_le_sub`.

## Formalization notes

1. In Proposition `convergence IRG constant` (`main.tex:578-582`), `τ₂ < 2L` is corrected to
   `τ₂ < 2 / L`, and `either inf f(x^k) > -∞, or (i)-(iv)` is formalized as the implication
   `BddBelow (Set.range (f ∘ S.x)) → ...`.
2. In Proposition `convergence IRG KL` (`main.tex:593-602`), `τ₂ < 2 / L` and `θ ≤ μ` are explicitly
   assumed so that `‖∇f(x_k)‖ ≤ (1 + 2 * max 1 (ε₀ / r₀)) * ‖d_k‖` holds at non-null steps.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

/-! ### Null Iteration Invariants -/

section NullIterInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : H → H}
  (S : InexactZeroScheme G)

/-- Every tolerance radius `S.eps k` in an `InexactZeroScheme` is strictly positive. -/
theorem InexactZeroScheme.eps_pos_all (k : ℕ) : 0 < S.eps k := by
  induction k with
  | zero => exact S.eps_pos
  | succ k ih => rw [S.eps_succ k]; split_ifs <;> [exact mul_pos S.theta_mem.1 ih; exact ih]

/-- Every null-step threshold radius `S.r k` in an `InexactZeroScheme` is strictly positive. -/
theorem InexactZeroScheme.r_pos_all (k : ℕ) : 0 < S.r k := by
  induction k with
  | zero => exact S.r_pos
  | succ k ih => rw [S.r_succ k]; split_ifs <;> [exact mul_pos S.mu_mem.1 ih; exact ih]

/-- The tolerance sequence `S.eps` is nonincreasing. -/
theorem InexactZeroScheme.eps_antitone : Antitone S.eps :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [S.eps_succ k]; split_ifs
    · exact mul_le_of_le_one_left (S.eps_pos_all k).le S.theta_mem.2.le
    · exact le_rfl

/-- The threshold sequence `S.r` is nonincreasing. -/
theorem InexactZeroScheme.r_antitone : Antitone S.r :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [S.r_succ k]; split_ifs
    · exact mul_le_of_le_one_left (S.r_pos_all k).le S.mu_mem.2.le
    · exact le_rfl

/-- If `S.eps 0 ≤ S.r 0` and `S.theta ≤ S.mu`, then `S.eps k ≤ S.r k` for every `k`. -/
theorem InexactZeroScheme.eps_le_r_all (heps : S.eps 0 ≤ S.r 0) (htm : S.theta ≤ S.mu) :
    ∀ k : ℕ, S.eps k ≤ S.r k := by
  intro k
  induction k with
  | zero => exact heps
  | succ k ih =>
    rw [S.eps_succ k, S.r_succ k]; split_ifs
    · exact mul_le_mul htm ih (S.eps_pos_all k).le S.mu_mem.1.le
    · exact ih

private lemma norm_d_eq_of_gt {k : ℕ} (hk : S.r k + S.eps k < ‖S.g k‖) :
    ‖S.d k‖ = ‖S.g k‖ - S.eps k := by
  have hg_pos : 0 < ‖S.g k‖ := lt_trans (add_pos (S.r_pos_all k) (S.eps_pos_all k)) hk
  have hdiff_pos : 0 < ‖S.g k‖ - S.eps k := by linarith [S.r_pos_all k]
  rw [S.d_eq k, ite_eq_right (not_le_of_gt hk), norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (div_pos hdiff_pos hg_pos), div_mul_cancel₀ _ hg_pos.ne']

/-- Five equivalent characterizations of `k` being a null iteration of `S`. -/
theorem InexactZeroScheme.nullIter_mem_iff_tfae (k : ℕ) :
    List.TFAE
      [k ∈ nullIterSet S.x,
       S.d k = 0,
       S.r (k + 1) = S.mu * S.r k,
       S.eps (k + 1) = S.theta * S.eps k,
       ‖S.g k‖ ≤ S.r k + S.eps k] := by
  have h15 : k ∈ nullIterSet S.x ↔ ‖S.g k‖ ≤ S.r k + S.eps k := by
    rw [mem_nullIterSet_iff, S.x_succ k, add_eq_left, smul_eq_zero,
      or_iff_right (S.t_pos k).ne']
    refine ⟨fun hd ↦ by_contra fun hlt ↦ ?_, fun hle ↦ by rw [S.d_eq k, ite_eq_left hle]⟩
    push Not at hlt
    have hnorm := norm_d_eq_of_gt S hlt
    rw [hd, norm_zero] at hnorm
    linarith [S.r_pos_all k]
  have h25 : S.d k = 0 ↔ ‖S.g k‖ ≤ S.r k + S.eps k :=
    ⟨fun hd ↦ h15.1 (mem_nullIterSet_iff.2 (by rw [S.x_succ k, hd, smul_zero, add_zero])),
     fun hle ↦ by rw [S.d_eq k, ite_eq_left hle]⟩
  have h35 : S.r (k + 1) = S.mu * S.r k ↔ ‖S.g k‖ ≤ S.r k + S.eps k := by
    rw [S.r_succ k]
    refine ⟨fun hr ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ite_eq_left hle⟩
    push Not at hlt
    rw [ite_eq_right (not_le_of_gt hlt)] at hr
    nlinarith [S.r_pos_all k, S.mu_mem.2]
  have h45 : S.eps (k + 1) = S.theta * S.eps k ↔ ‖S.g k‖ ≤ S.r k + S.eps k := by
    rw [S.eps_succ k]
    refine ⟨fun heps ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ite_eq_left hle⟩
    push Not at hlt
    rw [ite_eq_right (not_le_of_gt hlt)] at heps
    nlinarith [S.eps_pos_all k, S.theta_mem.2]
  tfae_have 1 ↔ 5 := h15
  tfae_have 2 ↔ 5 := h25
  tfae_have 3 ↔ 5 := h35
  tfae_have 4 ↔ 5 := h45
  tfae_finish

private lemma norm_g_le_of_mem_null {k : ℕ} (hk : k ∈ nullIterSet S.x) :
    ‖S.g k‖ ≤ S.r k + S.eps k :=
  ((S.nullIter_mem_iff_tfae k).out 1 5).1 hk

private lemma gt_of_notMem_null {k : ℕ} (hk : k ∉ nullIterSet S.x) :
    S.r k + S.eps k < ‖S.g k‖ := by
  by_contra hle; push Not at hle
  exact hk (((S.nullIter_mem_iff_tfae k).out 1 5).2 hle)

private lemma seq_eq_pow_card_of_branch {a : ℕ → ℝ} {c : ℝ} {A : Set ℕ}
    [DecidablePred (· ∈ A)]
    (hmem : ∀ k ∈ A, a (k + 1) = c * a k) (hnot : ∀ k ∉ A, a (k + 1) = a k) (k : ℕ) :
    a k = c ^ ((Finset.range k).filter (· ∈ A)).card * a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k ∈ A
    · have hcard : ((Finset.range (k + 1)).filter (· ∈ A)).card =
          ((Finset.range k).filter (· ∈ A)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hk,
          Finset.card_insert_of_notMem (by simp)]
      rw [hmem k hk, ih, hcard, pow_succ', mul_assoc]
    · have hcard : ((Finset.range (k + 1)).filter (· ∈ A)).card =
          ((Finset.range k).filter (· ∈ A)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hk]
      rw [hnot k hk, ih, hcard]

private lemma tendsto_card_filter_atTop_of_infinite {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hA : A.Infinite) :
    Tendsto (fun k : ℕ ↦ ((Finset.range k).filter (· ∈ A)).card) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  induction M with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨m, hmA, hm_gt⟩ := hA.exists_gt K
    refine ⟨m + 1, fun k hk ↦ ?_⟩
    have hm_range : m ∈ (Finset.range k).filter (· ∈ A) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hmA⟩
    have hsub : (Finset.range K).filter (· ∈ A) ⊆
        ((Finset.range k).filter (· ∈ A)).erase m := fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_filter, Finset.mem_range] at hx
      exact ⟨by omega, by omega, hx.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hm_range
    have h3 := hK K le_rfl
    omega

private lemma tail_const_of_step {a : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k ≥ N, a (k + 1) = a k) {k : ℕ} (hk : N ≤ k) : a k = a N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, hstep (N + m) (Nat.le_add_right N m), ih]

private lemma const_tail_of_finite_nullIter (hfin : (nullIterSet S.x).Finite) :
    ∃ N : ℕ, ∀ k ≥ N,
      k ∉ nullIterSet S.x ∧ S.r k = S.r N ∧ S.eps k = S.eps N := by
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hnot : ∀ j ≥ M + 1, j ∉ nullIterSet S.x := fun j hj hmem ↦ by
    have := hM hmem; omega
  refine ⟨M + 1, fun k hk ↦ ⟨hnot k hk, ?_, ?_⟩⟩
  · exact tail_const_of_step (fun j hj ↦ by
      rw [S.r_succ j, ite_eq_right (not_le_of_gt (gt_of_notMem_null S (hnot j hj)))]) hk
  · exact tail_const_of_step (fun j hj ↦ by
      rw [S.eps_succ j, ite_eq_right (not_le_of_gt (gt_of_notMem_null S (hnot j hj)))]) hk

/-- `S.eps k → 0` if and only if the null-iteration set `nullIterSet S.x` is infinite. -/
theorem InexactZeroScheme.tendsto_eps_zero_iff_infinite_nullIter :
    Tendsto S.eps atTop (𝓝 0) ↔ (nullIterSet S.x).Infinite := by
  classical
  constructor
  · intro hlim
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ := const_tail_of_finite_nullIter S hfin
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim (Iio_mem_nhds (S.eps_pos_all N)))
    have hlt := hK (max K N) (le_max_left K N)
    rw [(hN (max K N) (le_max_right K N)).2.2] at hlt
    exact lt_irrefl _ hlt
  · intro hinf
    have heq := seq_eq_pow_card_of_branch (a := S.eps) (c := S.theta)
      (fun k hk ↦ by rw [S.eps_succ k, ite_eq_left (norm_g_le_of_mem_null S hk)])
      (fun k hk ↦ by rw [S.eps_succ k, ite_eq_right (not_le_of_gt (gt_of_notMem_null S hk))])
    have hpow : Tendsto (fun k : ℕ ↦
        S.theta ^ ((Finset.range k).filter (· ∈ nullIterSet S.x)).card * S.eps 0)
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one S.theta_mem.1.le S.theta_mem.2).comp
        (tendsto_card_filter_atTop_of_infinite hinf)).mul_const (S.eps 0)
    exact hpow.congr fun k ↦ (heq k).symm

/-- `S.r k → 0` if and only if the null-iteration set `nullIterSet S.x` is infinite. -/
theorem InexactZeroScheme.tendsto_r_zero_iff_infinite_nullIter :
    Tendsto S.r atTop (𝓝 0) ↔ (nullIterSet S.x).Infinite := by
  classical
  constructor
  · intro hlim
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ := const_tail_of_finite_nullIter S hfin
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim (Iio_mem_nhds (S.r_pos_all N)))
    have hlt := hK (max K N) (le_max_left K N)
    rw [(hN (max K N) (le_max_right K N)).2.1] at hlt
    exact lt_irrefl _ hlt
  · intro hinf
    have heq := seq_eq_pow_card_of_branch (a := S.r) (c := S.mu)
      (fun k hk ↦ by rw [S.r_succ k, ite_eq_left (norm_g_le_of_mem_null S hk)])
      (fun k hk ↦ by rw [S.r_succ k, ite_eq_right (not_le_of_gt (gt_of_notMem_null S hk))])
    have hpow : Tendsto (fun k : ℕ ↦
        S.mu ^ ((Finset.range k).filter (· ∈ nullIterSet S.x)).card * S.r 0)
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one S.mu_mem.1.le S.mu_mem.2).comp
        (tendsto_card_filter_atTop_of_infinite hinf)).mul_const (S.r 0)
    exact hpow.congr fun k ↦ (heq k).symm

/-- `S.eps k → 0` if and only if `S.r k → 0`. -/
theorem InexactZeroScheme.tendsto_eps_zero_iff_tendsto_r_zero :
    Tendsto S.eps atTop (𝓝 0) ↔ Tendsto S.r atTop (𝓝 0) :=
  S.tendsto_eps_zero_iff_infinite_nullIter.trans S.tendsto_r_zero_iff_infinite_nullIter.symm

/-- At a non-null iteration `k`, `‖S.d k‖ = ‖S.g k‖ - S.eps k`. -/
theorem InexactZeroScheme.norm_d_eq_of_notMem_nullIter {k : ℕ} (hk : k ∉ nullIterSet S.x) :
    ‖S.d k‖ = ‖S.g k‖ - S.eps k :=
  norm_d_eq_of_gt S (gt_of_notMem_null S hk)

/-- At a non-null iteration `k`, `S.r k < ‖S.d k‖`. -/
theorem InexactZeroScheme.r_lt_norm_d_of_notMem_nullIter {k : ℕ} (hk : k ∉ nullIterSet S.x) :
    S.r k < ‖S.d k‖ := by
  rw [S.norm_d_eq_of_notMem_nullIter hk]
  linarith [gt_of_notMem_null S hk]

/-- At a non-null iteration `k` with `S.eps k ≤ S.r k`, we have `S.eps k ≤ ‖S.d k‖`. -/
theorem InexactZeroScheme.eps_le_norm_d_of_notMem_nullIter {k : ℕ}
    (hk : k ∉ nullIterSet S.x) (hle : S.eps k ≤ S.r k) : S.eps k ≤ ‖S.d k‖ :=
  (hle.trans_lt (S.r_lt_norm_d_of_notMem_nullIter hk)).le

/-- At a non-null iteration `k` with `S.eps k ≤ S.r k`, `‖G (S.x k)‖ ≤ 3 * ‖S.d k‖`. -/
theorem InexactZeroScheme.norm_G_le_three_mul_norm_d {k : ℕ}
    (hk : k ∉ nullIterSet S.x) (hle : S.eps k ≤ S.r k) : ‖G (S.x k)‖ ≤ 3 * ‖S.d k‖ := by
  have htri : ‖G (S.x k)‖ ≤ ‖S.g k‖ + S.eps k := by
    calc ‖G (S.x k)‖ = ‖(G (S.x k) - S.g k) + S.g k‖ := by simp
      _ ≤ ‖G (S.x k) - S.g k‖ + ‖S.g k‖ := norm_add_le _ _
      _ = ‖S.g k - G (S.x k)‖ + ‖S.g k‖ := by rw [norm_sub_rev]
      _ ≤ S.eps k + ‖S.g k‖ := by linarith [S.g_spec k]
      _ = ‖S.g k‖ + S.eps k := add_comm _ _
  linarith [S.norm_d_eq_of_notMem_nullIter hk, S.eps_le_norm_d_of_notMem_nullIter hk hle]

/-- If `nullIterSet S.x` is finite, then beyond some index `N` all iterations are non-null,
`S.r` and `S.eps` remain constant, and `‖S.g k‖` and `‖S.d k‖` are bounded away from `0`. -/
theorem InexactZeroScheme.bounds_of_finite_nullIter (hfin : (nullIterSet S.x).Finite) :
    ∃ N : ℕ, ∀ k ≥ N,
      k ∉ nullIterSet S.x ∧ S.r k = S.r N ∧ S.eps k = S.eps N ∧
        S.r N + S.eps N < ‖S.g k‖ ∧ S.r N < ‖S.d k‖ := by
  obtain ⟨N, hN⟩ := const_tail_of_finite_nullIter S hfin
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk_not, hr_eq, heps_eq⟩ := hN k hk
  exact ⟨hk_not, hr_eq, heps_eq,
    by rw [← hr_eq, ← heps_eq]; exact gt_of_notMem_null S hk_not,
    by rw [← hr_eq]; exact S.r_lt_norm_d_of_notMem_nullIter hk_not⟩

end NullIterInvariants

/-! ### Subsequential Convergence to Zeros -/

section SubsequentialZeros

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : H → H}
  (S : InexactZeroScheme G)

private lemma inf_principal_neBot_of_infinite {I : Set ℕ} (hI : I.Infinite) :
    (atTop ⊓ Filter.principal I).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨M, hM⟩ := eventually_atTop.1 hU
  obtain ⟨k, hkI, hkM⟩ := hI.exists_gt M
  exact ⟨k, hM k hkM.le, hkI⟩

/-- `S.eps k → 0` if and only if there is an infinite set `I ⊆ ℕ` along which `S.g k → 0`. -/
theorem InexactZeroScheme.tendsto_eps_zero_iff_exists_infinite_g_tendsto :
    Tendsto S.eps atTop (𝓝 0) ↔
      ∃ I : Set ℕ, I.Infinite ∧ Tendsto S.g (atTop ⊓ Filter.principal I) (𝓝 0) := by
  constructor
  · intro heps
    have hinf := S.tendsto_eps_zero_iff_infinite_nullIter.1 heps
    have hr := S.tendsto_eps_zero_iff_tendsto_r_zero.1 heps
    refine ⟨nullIterSet S.x, hinf, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
    have hsum : Tendsto (fun k ↦ S.r k + S.eps k)
        (atTop ⊓ Filter.principal (nullIterSet S.x)) (𝓝 0) := by
      simpa using (hr.add heps).mono_left inf_le_left
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_ hsum
    exact Filter.mem_inf_of_right (fun _ hk ↦ norm_g_le_of_mem_null S hk)
  · rintro ⟨I, hI, hg⟩
    by_contra hnot
    have hfin : (nullIterSet S.x).Finite := by
      by_contra hinf
      exact hnot (S.tendsto_eps_zero_iff_infinite_nullIter.2 hinf)
    obtain ⟨N, hN⟩ := S.bounds_of_finite_nullIter hfin
    have hne := inf_principal_neBot_of_infinite hI
    have hev : ∀ᶠ k in atTop ⊓ Filter.principal I, k ≥ N ∧ ‖S.g k‖ < S.r N :=
      Filter.inter_mem (Filter.mem_inf_of_left (eventually_ge_atTop N))
        ((tendsto_zero_iff_norm_tendsto_zero.1 hg).eventually (Iio_mem_nhds (S.r_pos_all N)))
    obtain ⟨k, hkN, hlt⟩ := hev.exists
    linarith [(hN k hkN).2.2.2.1, S.eps_pos_all N]

/-- Along any infinite set `I ⊆ ℕ`, `S.g k → 0` if and only if `S.d k → 0`. -/
theorem InexactZeroScheme.tendsto_g_iff_tendsto_d_along_infinite
    {I : Set ℕ} (hI : I.Infinite) :
    Tendsto S.g (atTop ⊓ Filter.principal I) (𝓝 0) ↔
      Tendsto S.d (atTop ⊓ Filter.principal I) (𝓝 0) := by
  constructor
  · intro hg
    rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hg
    by_cases hk : k ∈ nullIterSet S.x
    · have hd0 : S.d k = 0 := ((S.nullIter_mem_iff_tfae k).out 1 2).1 hk
      rw [hd0, norm_zero]
      exact norm_nonneg _
    · rw [S.norm_d_eq_of_notMem_nullIter hk]
      linarith [S.eps_pos_all k]
  · intro hd
    have hinf_null : (nullIterSet S.x).Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      obtain ⟨N, hN⟩ := S.bounds_of_finite_nullIter hfin
      have hne := inf_principal_neBot_of_infinite hI
      have hev : ∀ᶠ k in atTop ⊓ Filter.principal I, k ≥ N ∧ ‖S.d k‖ < S.r N :=
        Filter.inter_mem (Filter.mem_inf_of_left (eventually_ge_atTop N))
          ((tendsto_zero_iff_norm_tendsto_zero.1 hd).eventually (Iio_mem_nhds (S.r_pos_all N)))
      obtain ⟨k, hkN, hlt⟩ := hev.exists
      linarith [(hN k hkN).2.2.2.2]
    have heps := S.tendsto_eps_zero_iff_infinite_nullIter.2 hinf_null
    have hr := S.tendsto_r_zero_iff_infinite_nullIter.2 hinf_null
    rw [tendsto_zero_iff_norm_tendsto_zero] at hd ⊢
    have hsum : Tendsto (fun k ↦ ‖S.d k‖ + (S.r k + S.eps k))
        (atTop ⊓ Filter.principal I) (𝓝 0) := by
      simpa using hd.add ((hr.add heps).mono_left inf_le_left)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
    by_cases hk : k ∈ nullIterSet S.x
    · linarith [norm_g_le_of_mem_null S hk, norm_nonneg (S.d k)]
    · rw [S.norm_d_eq_of_notMem_nullIter hk]
      linarith [S.r_pos_all k]

/-- If along an infinite index set `I` either `S.g` or `S.d` tends to `0`, then `G (S.x k) → 0`
along `I` (without requiring continuity of `G`). -/
theorem InexactZeroScheme.tendsto_G_of_tendsto_g_or_d_along_infinite
    {I : Set ℕ} (hI : I.Infinite)
    (hlim : Tendsto S.g (atTop ⊓ Filter.principal I) (𝓝 0) ∨
      Tendsto S.d (atTop ⊓ Filter.principal I) (𝓝 0)) :
    Tendsto (fun k ↦ G (S.x k)) (atTop ⊓ Filter.principal I) (𝓝 0) := by
  have hg : Tendsto S.g (atTop ⊓ Filter.principal I) (𝓝 0) :=
    hlim.elim id (S.tendsto_g_iff_tendsto_d_along_infinite hI).2
  have heps : Tendsto S.eps atTop (𝓝 0) :=
    S.tendsto_eps_zero_iff_exists_infinite_g_tendsto.2 ⟨I, hI, hg⟩
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  have hsum : Tendsto (fun k ↦ ‖S.g k‖ + S.eps k) (atTop ⊓ Filter.principal I) (𝓝 0) := by
    simpa using hg.add (heps.mono_left inf_le_left)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  calc ‖G (S.x k)‖ = ‖(G (S.x k) - S.g k) + S.g k‖ := by simp
    _ ≤ ‖G (S.x k) - S.g k‖ + ‖S.g k‖ := norm_add_le _ _
    _ = ‖S.g k - G (S.x k)‖ + ‖S.g k‖ := by rw [norm_sub_rev]
    _ ≤ ‖S.g k‖ + S.eps k := by linarith [S.g_spec k]

end SubsequentialZeros

/-! ### Ostrowski's Lemma and General Convergence -/

section OstrowskiAndConvergence

/-- In a proper normed space, a bounded sequence with vanishing step differences
`‖x (k + 1) - x k‖ → 0` has a nonempty, compact, and connected cluster-point set. -/
theorem ostrowski_clusterSet_compact_connected {H : Type*} [NormedAddCommGroup H]
    [ProperSpace H] {x : ℕ → H}
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hbdd : Bornology.IsBounded (Set.range x)) :
    (Optimization.clusterSet x).Nonempty ∧ IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) :=
  ⟨Optimization.clusterSet_nonempty_of_isBounded_properSpace hbdd,
    Optimization.isCompact_clusterSet_of_isBounded_properSpace hbdd,
    Optimization.isConnected_clusterSet_of_isBounded_normed_properSpace hbdd hstep⟩

/-- In a proper normed space, if `‖x (k + 1) - x k‖ → 0` and `xBar` is an isolated cluster point
of `x`, then `x` converges to `xBar` (without assuming boundedness of `x`). -/
theorem tendsto_of_isolated_clusterSet_of_ostrowski {H : Type*} [NormedAddCommGroup H]
    [ProperSpace H] {x : ℕ → H} {xBar : H}
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hxBar : xBar ∈ Optimization.clusterSet x)
    (hisol : ∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet x = {xBar}) :
    Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨U, hU, hU_eq⟩ := hisol
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine Optimization.tendsto_of_isolated_mapClusterPt_normed_properSpace (half_pos hδ_pos)
    (Optimization.mem_clusterSet_iff.1 hxBar) hstep fun y hy hy_cl ↦ ?_
  have hy_mem : y ∈ U ∩ Optimization.clusterSet x :=
    ⟨hball (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hy),
      Optimization.mem_clusterSet_iff.2 hy_cl⟩
  rwa [hU_eq, Set.mem_singleton_iff] at hy_mem

/-- General convergence of an `InexactZeroScheme` for a continuous mapping `G` under bounded
stepsizes and square-summable search directions. -/
theorem convergence_zero_scheme {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [ProperSpace H] {G : H → H} (S : InexactZeroScheme G)
    (hG : Continuous G) (ht : ∃ M : ℝ, ∀ k : ℕ, S.t k ≤ M)
    (hd : Summable (fun k : ℕ ↦ ‖S.d k‖ ^ 2)) :
    (Tendsto S.eps atTop (𝓝 0) ∧ Tendsto S.r atTop (𝓝 0)) ∧
    (∀ xBar ∈ Optimization.clusterSet S.x, G xBar = 0) ∧
    Summable (fun k : ℕ ↦ ‖S.x (k + 1) - S.x k‖ ^ 2) ∧
    (Bornology.IsBounded (Set.range S.x) →
      (Optimization.clusterSet S.x).Nonempty ∧
      IsCompact (Optimization.clusterSet S.x) ∧
      IsConnected (Optimization.clusterSet S.x)) ∧
    (∀ xBar ∈ Optimization.clusterSet S.x,
      (∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet S.x = {xBar}) →
      Tendsto S.x atTop (𝓝 xBar)) := by
  have hd_norm_lim : Tendsto (fun k : ℕ ↦ ‖S.d k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ √(‖S.d k‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hd.tendsto_atTop_zero
    exact h1.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hd_lim : Tendsto S.d (atTop ⊓ Filter.principal Set.univ) (𝓝 0) := by
    rw [Filter.principal_univ, inf_top_eq]
    exact tendsto_zero_iff_norm_tendsto_zero.2 hd_norm_lim
  have hg_lim := (S.tendsto_g_iff_tendsto_d_along_infinite Set.infinite_univ).2 hd_lim
  have heps_lim := S.tendsto_eps_zero_iff_exists_infinite_g_tendsto.2
    ⟨Set.univ, Set.infinite_univ, hg_lim⟩
  have hr_lim := S.tendsto_eps_zero_iff_tendsto_r_zero.1 heps_lim
  have hG_lim : Tendsto (fun k ↦ G (S.x k)) atTop (𝓝 0) := by
    simpa using S.tendsto_G_of_tendsto_g_or_d_along_infinite Set.infinite_univ (Or.inr hd_lim)
  have hzero : ∀ xBar ∈ Optimization.clusterSet S.x, G xBar = 0 := fun xBar hxBar ↦ by
    have hcl_G : G xBar ∈ Optimization.clusterSet (fun k ↦ G (S.x k)) :=
      (Optimization.mem_clusterSet_iff.1 hxBar).clusterPt.map hG.continuousAt tendsto_map
    have heq := Optimization.clusterSet_eq_singleton_of_tendsto hG_lim
    rwa [heq, Set.mem_singleton_iff] at hcl_G
  obtain ⟨M, hM⟩ := ht
  have hsum_step : Summable (fun k : ℕ ↦ ‖S.x (k + 1) - S.x k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hd.mul_left ((max M 0) ^ 2))
    rw [S.x_succ k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (S.t_pos k).le, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (S.t_pos k).le ((hM k).trans (le_max_left M 0)) 2) (sq_nonneg _)
  have hstep_lim : Tendsto (fun k : ℕ ↦ ‖S.x (k + 1) - S.x k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ √(‖S.x (k + 1) - S.x k‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsum_step.tendsto_atTop_zero
    exact h1.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨⟨heps_lim, hr_lim⟩, hzero, hsum_step,
    ostrowski_clusterSet_compact_connected hstep_lim,
    fun _ hxBar hisol ↦ tendsto_of_isolated_clusterSet_of_ostrowski hstep_lim hxBar hisol⟩

end OstrowskiAndConvergence

/-! ### Non-Null Subsequence Properties -/

section NonNullSubsequence

/-- When `(nullIterSet x)ᶜ` is infinite, `nonNullIndex x` is strictly increasing. -/
theorem nonNullIndex_strictMono {H : Type*} {x : ℕ → H} (hinf : (nullIterSet x)ᶜ.Infinite) :
    StrictMono (nonNullIndex x) := fun _ _ hab ↦ by
  rw [nonNullIndex_def, nonNullIndex_def]
  exact Nat.nth_strictMono hinf hab

/-- Every index `nonNullIndex x k` is a non-null iteration when `(nullIterSet x)ᶜ` is infinite. -/
theorem nonNullIndex_notMem_nullIter {H : Type*} {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) (k : ℕ) : nonNullIndex x k ∉ nullIterSet x := by
  rw [nonNullIndex_def]
  exact Nat.nth_mem_of_infinite hinf k

private lemma mem_nullIter_of_lt_nonNullIndex_zero {H : Type*} {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) {m : ℕ} (hm : m < nonNullIndex x 0) :
    m ∈ nullIterSet x := by
  classical
  by_contra hnot
  have heq : Nat.nth (fun n ↦ n ∉ nullIterSet x)
      (Nat.count (fun n ↦ n ∉ nullIterSet x) m) = m := Nat.nth_count hnot
  have hle : nonNullIndex x 0 ≤ m := by
    rw [nonNullIndex_def, ← heq]
    exact Nat.nth_monotone hinf (Nat.zero_le _)
  omega

private lemma mem_nullIter_of_between_nonNullIndex {H : Type*} {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) {k m : ℕ}
    (hlo : nonNullIndex x k < m) (hhi : m < nonNullIndex x (k + 1)) :
    m ∈ nullIterSet x := by
  classical
  by_contra hnot
  set c := Nat.count (fun n ↦ n ∉ nullIterSet x) m
  have heq : nonNullIndex x c = m := by
    rw [nonNullIndex_def]
    exact Nat.nth_count hnot
  have h1 : k < c := by
    by_contra hle
    push Not at hle
    have hmono : nonNullIndex x c ≤ nonNullIndex x k := by
      rw [nonNullIndex_def, nonNullIndex_def]
      exact Nat.nth_monotone hinf hle
    omega
  have h2 : c < k + 1 := by
    by_contra hle
    push Not at hle
    have hmono : nonNullIndex x (k + 1) ≤ nonNullIndex x c := by
      rw [nonNullIndex_def, nonNullIndex_def]
      exact Nat.nth_monotone hinf hle
    omega
  omega

private lemma eq_of_forall_mem_nullIter {H : Type*} {x : ℕ → H} {a b : ℕ}
    (hab : a ≤ b) (hnull : ∀ m, a ≤ m → m < b → m ∈ nullIterSet x) : x b = x a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : x (a + d + 1) = x (a + d) :=
      mem_nullIterSet_iff.1 (hnull (a + d) (Nat.le_add_right a d) (by omega))
    rw [← Nat.add_assoc, hstep]
    exact ih fun m hm1 hm2 ↦ hnull m hm1 (hm2.trans (Nat.lt_succ_self _))

/-- Successive iterates of `nonNullSeq x` satisfy `nonNullSeq x (k + 1) = x (nonNullIndex x k + 1)`.
-/
theorem nonNullSeq_succ_eq {H : Type*} {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) (k : ℕ) :
    nonNullSeq x (k + 1) = x (nonNullIndex x k + 1) := by
  rw [nonNullSeq_apply]
  exact eq_of_forall_mem_nullIter (nonNullIndex_strictMono hinf (Nat.lt_succ_self k))
    fun m hm1 hm2 ↦ mem_nullIter_of_between_nonNullIndex hinf hm1 hm2

/-- Consecutive iterates of `nonNullSeq x` are distinct: `nonNullSeq x k ≠ nonNullSeq x (k + 1)`.
-/
theorem nonNullSeq_ne_succ {H : Type*} {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) (k : ℕ) :
    nonNullSeq x k ≠ nonNullSeq x (k + 1) := by
  rw [nonNullSeq_apply, nonNullSeq_succ_eq hinf k]
  have hnot := mem_nullIterSet_iff.not.1 (nonNullIndex_notMem_nullIter hinf k)
  exact fun h ↦ hnot h.symm

/-- Every term `x n` belongs to `nonNullSeq x` via a map `φ : ℕ → ℕ` with `φ n → ∞`. -/
theorem exists_tendsto_atTop_eq_nonNullSeq {H : Type*} {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n : ℕ, x n = nonNullSeq x (φ n) := by
  let φ : ℕ → ℕ := fun n ↦ sInf {k : ℕ | n ≤ nonNullIndex x k}
  have hmono := nonNullIndex_strictMono hinf
  have hne : ∀ n : ℕ, ({k : ℕ | n ≤ nonNullIndex x k}).Nonempty := fun n ↦ ⟨n, hmono.id_le n⟩
  refine ⟨φ, tendsto_atTop_atTop.2 fun K ↦ ⟨nonNullIndex x K + 1, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · have hlt : nonNullIndex x K < nonNullIndex x (φ n) :=
      lt_of_lt_of_le (by omega) (Nat.sInf_mem (hne n))
    exact (hmono.lt_iff_lt.1 hlt).le
  · have hle : n ≤ nonNullIndex x (φ n) := Nat.sInf_mem (hne n)
    rw [nonNullSeq_apply]
    cases hφ : φ n with
    | zero =>
      rw [hφ] at hle
      exact (eq_of_forall_mem_nullIter hle fun m _ hm2 ↦
        mem_nullIter_of_lt_nonNullIndex_zero hinf hm2).symm
    | succ k =>
      have hk_not : k ∉ {j : ℕ | n ≤ nonNullIndex x j} :=
        Nat.notMem_of_lt_sInf (lt_of_lt_of_eq (Nat.lt_succ_self k) hφ.symm)
      have hgt : nonNullIndex x k < n := Nat.lt_of_not_ge hk_not
      rw [hφ] at hle
      exact (eq_of_forall_mem_nullIter hle fun m hm1 hm2 ↦
        mem_nullIter_of_between_nonNullIndex hinf (lt_of_lt_of_le hgt hm1) hm2).symm

/-- The cluster-point set of `nonNullSeq x` agrees with that of `x` when `(nullIterSet x)ᶜ` is
infinite. -/
theorem clusterSet_nonNullSeq_eq {H : Type*} [TopologicalSpace H] {x : ℕ → H}
    (hinf : (nullIterSet x)ᶜ.Infinite) :
    Optimization.clusterSet (nonNullSeq x) = Optimization.clusterSet x := by
  obtain ⟨φ, hφ_top, hφ_eq⟩ := exists_tendsto_atTop_eq_nonNullSeq hinf
  have hidx_top := (nonNullIndex_strictMono hinf).tendsto_atTop
  have heq1 : nonNullSeq x = x ∘ nonNullIndex x := funext (nonNullSeq_apply x)
  have heq2 : x = nonNullSeq x ∘ φ := funext hφ_eq
  ext y
  simp only [Optimization.mem_clusterSet_iff]
  exact ⟨fun hy ↦ (heq1 ▸ hy).of_comp hidx_top, fun hy ↦ (heq2 ▸ hy).of_comp hφ_top⟩

/-- When `(nullIterSet x)ᶜ` is infinite, `x` converges to `xBar` iff `nonNullSeq x` converges to
`xBar`. -/
theorem tendsto_iff_tendsto_nonNullSeq {H : Type*} [TopologicalSpace H] {x : ℕ → H} {xBar : H}
    (hinf : (nullIterSet x)ᶜ.Infinite) :
    Tendsto x atTop (𝓝 xBar) ↔ Tendsto (nonNullSeq x) atTop (𝓝 xBar) := by
  obtain ⟨φ, hφ_top, hφ_eq⟩ := exists_tendsto_atTop_eq_nonNullSeq hinf
  have hidx_top := (nonNullIndex_strictMono hinf).tendsto_atTop
  have heq1 : nonNullSeq x = x ∘ nonNullIndex x := funext (nonNullSeq_apply x)
  have heq2 : x = nonNullSeq x ∘ φ := funext hφ_eq
  exact ⟨fun hx ↦ heq1 ▸ hx.comp hidx_top, fun hz ↦ heq2 ▸ hz.comp hφ_top⟩

end NonNullSubsequence

/-! ### Discrete Power-Law Tail Rate and Gradient Descent Estimate -/

section RateAndDescent

private lemma antitone_on_ge_of_succ_le {s : ℕ → ℝ} {N : ℕ}
    (hs_anti : ∀ k ≥ N, s (k + 1) ≤ s k) {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b) :
    s b ≤ s a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    calc s (a + (d + 1)) = s (a + d + 1) := by rw [Nat.add_assoc]
      _ ≤ s (a + d) := hs_anti (a + d) (ha.trans (Nat.le_add_right a d))
      _ ≤ s a := ih

private lemma sum_Ico_sub_succ_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]; ring

/-- Discrete tail power-law convergence rate for sequences satisfying
`s (k + 1) ^ α ≤ β * (s k - s (k + 1))` with `α > 1` and `β > 0`. -/
theorem rpow_tail_le_of_rpow_succ_le_sub {s : ℕ → ℝ} {α β : ℝ} {N : ℕ}
    (hs_pos : ∀ k ≥ N, 0 < s k) (hs_anti : ∀ k ≥ N, s (k + 1) ≤ s k)
    (hα : 1 < α) (hβ : 0 < β)
    (hstep : ∀ k ≥ N, s (k + 1) ^ α ≤ β * (s k - s (k + 1))) :
    ∃ γ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, s k ≤ γ * (k : ℝ) ^ (-(1 / (α - 1))) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hexp_pos : 0 < (α - 1) / α := div_pos hα1_pos hα_pos
  have hpow2_gt : 1 < (2 : ℝ) ^ ((α - 1) / α) := Real.one_lt_rpow one_lt_two hexp_pos
  let μbar : ℝ := min ((α - 1) / (2 * β)) ((2 ^ ((α - 1) / α) - 1) * s N ^ (1 - α))
  have hμbar_pos : 0 < μbar :=
    lt_min (div_pos hα1_pos (mul_pos two_pos hβ))
      (mul_pos (sub_pos.2 hpow2_gt) (Real.rpow_pos_of_pos (hs_pos N le_rfl) _))
  have hgap : ∀ k ≥ N, μbar ≤ s (k + 1) ^ (1 - α) - s k ^ (1 - α) := by
    intro k hk
    have hk_pos := hs_pos k hk
    have hk1_pos := hs_pos (k + 1) (hk.trans (Nat.le_succ k))
    by_cases hcase : 2 * s k ^ (-α) < s (k + 1) ^ (-α)
    · have hrpow := Real.rpow_lt_rpow (by positivity) hcase hexp_pos
      have hlhs : (2 * s k ^ (-α)) ^ ((α - 1) / α) =
          (2 : ℝ) ^ ((α - 1) / α) * s k ^ (1 - α) := by
        rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le]
        congr 2; field_simp [hα_pos.ne']; ring
      have hrhs : (s (k + 1) ^ (-α)) ^ ((α - 1) / α) = s (k + 1) ^ (1 - α) := by
        rw [← Real.rpow_mul hk1_pos.le]; congr 1; field_simp [hα_pos.ne']; ring
      rw [hlhs, hrhs] at hrpow
      have hpow_ge : s N ^ (1 - α) ≤ s k ^ (1 - α) := by
        rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg (hs_pos N le_rfl).le,
          Real.rpow_neg hk_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) (Real.rpow_le_rpow hk_pos.le
          (antitone_on_ge_of_succ_le hs_anti le_rfl hk) hα1_pos.le)
      have hmin := min_le_right ((α - 1) / (2 * β)) ((2 ^ ((α - 1) / α) - 1) * s N ^ (1 - α))
      calc μbar ≤ (2 ^ ((α - 1) / α) - 1) * s N ^ (1 - α) := hmin
        _ ≤ (2 ^ ((α - 1) / α) - 1) * s k ^ (1 - α) :=
            mul_le_mul_of_nonneg_left hpow_ge (sub_nonneg.2 hpow2_gt.le)
        _ ≤ s (k + 1) ^ (1 - α) - s k ^ (1 - α) := by linarith
    · push Not at hcase
      have hstep_k := hstep k hk
      have hlt : s (k + 1) < s k := by
        rcases eq_or_lt_of_le (hs_anti k hk) with heq | hlt
        · exfalso; have hp : 0 < s (k + 1) ^ α := Real.rpow_pos_of_pos hk1_pos α
          rw [heq] at hstep_k hp; rw [sub_self, mul_zero] at hstep_k; linarith
        · exact hlt
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc (s (k + 1)) (s k)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (1 - α)
          (Or.inl (hk1_pos.trans_le ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (s (k + 1)) (s k),
          HasDerivAt (fun u : ℝ ↦ u ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
        simpa [show (1 - α) - 1 = -α by ring] using
          Real.hasDerivAt_rpow_const (x := t) (p := 1 - α) (Or.inl (hk1_pos.trans ht.1).ne')
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
        (fun t ↦ (1 - α) * t ^ (-α)) hlt hcont hderiv
      have hc_pos := hk1_pos.trans hc_mem.1
      have hmvt : s (k + 1) ^ (1 - α) - s k ^ (1 - α) =
          (α - 1) * c ^ (-α) * (s k - s (k + 1)) := by
        rw [eq_div_iff (sub_pos.2 hlt).ne'] at hc_eq; linarith
      have hc_pow : s k ^ (-α) ≤ c ^ (-α) := by
        rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α)
          (Real.rpow_le_rpow hc_pos.le hc_mem.2.le hα_pos.le)
      have hhalf_pow : (1 / 2 : ℝ) * s (k + 1) ^ (-α) ≤ c ^ (-α) := le_trans (by linarith) hc_pow
      have hdiv_step : 1 / β ≤ s (k + 1) ^ (-α) * (s k - s (k + 1)) := by
        rw [Real.rpow_neg hk1_pos.le, inv_mul_eq_div,
          div_le_div_iff₀ hβ (Real.rpow_pos_of_pos hk1_pos α), one_mul]
        simpa [mul_comm] using hstep_k
      have hmin := min_le_left ((α - 1) / (2 * β)) ((2 ^ ((α - 1) / α) - 1) * s N ^ (1 - α))
      calc μbar ≤ (α - 1) / (2 * β) := hmin
        _ = (α - 1) * (1 / 2) * (1 / β) := by ring
        _ ≤ (α - 1) * (1 / 2) * (s (k + 1) ^ (-α) * (s k - s (k + 1))) :=
            mul_le_mul_of_nonneg_left hdiv_step (by positivity)
        _ = (α - 1) * ((1 / 2) * s (k + 1) ^ (-α)) * (s k - s (k + 1)) := by ring
        _ ≤ (α - 1) * c ^ (-α) * (s k - s (k + 1)) := by gcongr
        _ = s (k + 1) ^ (1 - α) - s k ^ (1 - α) := hmvt.symm
  let c₀ : ℝ := μbar / 2
  have hc₀_pos := half_pos hμbar_pos
  refine ⟨c₀ ^ (-(1 / (α - 1))), Real.rpow_pos_of_pos hc₀_pos _, max (2 * N) 1, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hsum : ((k - N : ℕ) : ℝ) * μbar ≤ s k ^ (1 - α) - s N ^ (1 - α) := by
    have h1 := Finset.sum_le_sum (s := Finset.Ico N k) fun j hj ↦
      hgap j (Finset.mem_Ico.1 hj).1
    rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      sum_Ico_sub_succ_real (fun j ↦ s j ^ (1 - α)) hkN] at h1
  have hkN_half : (k : ℝ) / 2 ≤ ((k - N : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkN]
    have h2N : 2 * (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left (2 * N) 1).trans hk
    linarith
  have hsN_pos : 0 < s N ^ (1 - α) := Real.rpow_pos_of_pos (hs_pos N le_rfl) _
  have hlower : c₀ * (k : ℝ) ≤ s k ^ (1 - α) := by
    calc c₀ * (k : ℝ) = ((k : ℝ) / 2) * μbar := by dsimp [c₀]; ring
      _ ≤ ((k - N : ℕ) : ℝ) * μbar := mul_le_mul_of_nonneg_right hkN_half hμbar_pos.le
      _ ≤ s k ^ (1 - α) - s N ^ (1 - α) := hsum
      _ ≤ s k ^ (1 - α) := by linarith
  have hsk_pos := hs_pos k hkN
  have hinv_le : s k ^ (α - 1) ≤ (c₀ * (k : ℝ))⁻¹ := by
    rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hsk_pos.le] at hlower
    exact (le_inv_comm₀ (Real.rpow_pos_of_pos hsk_pos (α - 1)) (mul_pos hc₀_pos hk_pos)).2 hlower
  have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hsk_pos (α - 1)).le hinv_le
    (one_div_pos.2 hα1_pos).le
  have hlhs : (s k ^ (α - 1)) ^ (1 / (α - 1)) = s k := by
    rw [← Real.rpow_mul hsk_pos.le, mul_one_div_cancel hα1_pos.ne', Real.rpow_one]
  have hrhs : ((c₀ * (k : ℝ))⁻¹) ^ (1 / (α - 1)) =
      c₀ ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1))) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (mul_pos hc₀_pos hk_pos).le, neg_one_mul,
      Real.mul_rpow hc₀_pos.le hk_pos.le]
  rwa [hlhs, hrhs] at hrpow

/-- The search direction `S.d k` satisfies the inner-product descent bound
`⟪G (S.x k), S.d k⟫_ℝ ≤ -‖S.d k‖ ^ 2`. -/
theorem InexactZeroScheme.inner_grad_d_le_neg_norm_d_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → H} (S : InexactZeroScheme G) (k : ℕ) :
    ⟪G (S.x k), S.d k⟫_ℝ ≤ -‖S.d k‖ ^ 2 := by
  by_cases hk : k ∈ nullIterSet S.x
  · have hd0 : S.d k = 0 := ((S.nullIter_mem_iff_tfae k).out 1 2).1 hk
    rw [hd0, inner_zero_right, norm_zero, sq, mul_zero, neg_zero]
  · have hgt := gt_of_notMem_null S hk
    have hg_ne : ‖S.g k‖ ≠ 0 :=
      (lt_trans (add_pos (S.r_pos_all k) (S.eps_pos_all k)) hgt).ne'
    have hsplit : G (S.x k) = S.g k + (G (S.x k) - S.g k) := by abel
    have h1 : ⟪S.g k, S.d k⟫_ℝ = -‖S.d k‖ ^ 2 - S.eps k * ‖S.d k‖ := by
      rw [S.norm_d_eq_of_notMem_nullIter hk, S.d_eq k, ite_eq_right (not_le_of_gt hgt),
        inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_ne]; ring
    have h2 : ⟪G (S.x k) - S.g k, S.d k⟫_ℝ ≤ S.eps k * ‖S.d k‖ := by
      have hcs := real_inner_le_norm (G (S.x k) - S.g k) (S.d k)
      rw [norm_sub_rev] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (S.g_spec k) (norm_nonneg _))
    rw [hsplit, inner_add_left]
    linarith

/-- One-step function-value decrease for `S : InexactZeroScheme (gradient f)` under the descent
condition with stepsize `S.t k ∈ Set.Icc tau₁ tau₂` and `tau₂ < 2 / L`. -/
theorem InexactZeroScheme.descent_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {L : ℝ}
    (S : InexactZeroScheme (gradient f)) (hf : SatisfiesDescent f L)
    {tau₁ tau₂ : ℝ} (htau₂ : tau₂ < 2 / L) {k : ℕ} (htk : S.t k ∈ Set.Icc tau₁ tau₂) :
    tau₁ * (1 - (L / 2) * tau₂) * ‖S.d k‖ ^ 2 ≤ f (S.x k) - f (S.x (k + 1)) := by
  obtain ⟨hL, _, hdesc⟩ := satisfiesDescent_iff.1 hf
  have hstep := hdesc (S.x (k + 1)) (S.x k)
  rw [S.x_succ k, add_sub_cancel_left, inner_smul_right, norm_smul,
    Real.norm_of_nonneg (S.t_pos k).le, mul_pow, ← S.x_succ k] at hstep
  have hinner := S.inner_grad_d_le_neg_norm_d_sq k
  have hinner_mul : S.t k * ⟪gradient f (S.x k), S.d k⟫_ℝ ≤ -(S.t k * ‖S.d k‖ ^ 2) := by
    nlinarith [S.t_pos k]
  have hpos_coef : 0 ≤ 1 - (L / 2) * tau₂ := by
    have : L * tau₂ < 2 := (lt_div_iff₀' hL).1 htau₂
    linarith
  have hcoef : tau₁ * (1 - (L / 2) * tau₂) ≤ S.t k * (1 - (L / 2) * S.t k) := by
    have h1 := mul_le_mul_of_nonneg_right htk.1 hpos_coef
    have h2 : 1 - (L / 2) * tau₂ ≤ 1 - (L / 2) * S.t k := by nlinarith [htk.2]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (S.t_pos k).le)
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖S.d k‖)
  linarith

end RateAndDescent

/-! ### Gradient Convergence Under Descent and the KL Property -/

section IRGConvergence

private lemma sum_range_sub_succ_real (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a k - a (k + 1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Convergence of the inexact zero-finding scheme for `G = gradient f` under `SatisfiesDescent`,
stepsize bounds `0 < tau₁`, `tau₂ < 2 / L`, and lower boundedness of `f ∘ S.x`. -/
theorem convergence_irg_constant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [ProperSpace H] {f : H → ℝ} {L : ℝ} (hf : SatisfiesDescent f L)
    (S : InexactZeroScheme (gradient f)) {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁)
    (htau₂ : tau₂ < 2 / L) (ht : ∀ k : ℕ, S.t k ∈ Set.Icc tau₁ tau₂)
    (hbdd : BddBelow (Set.range (f ∘ S.x))) :
    (Tendsto S.eps atTop (𝓝 0) ∧ Tendsto S.r atTop (𝓝 0)) ∧
    (∀ xBar ∈ Optimization.clusterSet S.x, gradient f xBar = 0) ∧
    (Bornology.IsBounded (Set.range S.x) →
      (Optimization.clusterSet S.x).Nonempty ∧
      IsCompact (Optimization.clusterSet S.x) ∧
      IsConnected (Optimization.clusterSet S.x)) ∧
    (∀ xBar ∈ Optimization.clusterSet S.x,
      (∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet S.x = {xBar}) →
      Tendsto S.x atTop (𝓝 xBar)) := by
  obtain ⟨hL, hcd, _⟩ := satisfiesDescent_iff.1 hf
  have hc_pos : 0 < tau₁ * (1 - (L / 2) * tau₂) := by
    have : L * tau₂ < 2 := (lt_div_iff₀' hL).1 htau₂
    exact mul_pos htau₁ (by linarith)
  obtain ⟨m, hm⟩ := hbdd
  have hsum_d : Summable (fun k : ℕ ↦ ‖S.d k‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := (f (S.x 0) - m) / (tau₁ * (1 - (L / 2) * tau₂))) fun n ↦ ?_
    have hstep_sum : ∑ k ∈ Finset.range n, (tau₁ * (1 - (L / 2) * tau₂)) * ‖S.d k‖ ^ 2 ≤
        f (S.x 0) - f (S.x n) :=
      (Finset.sum_le_sum fun k _ ↦ S.descent_step hf htau₂ (ht k)).trans_eq
        (sum_range_sub_succ_real (f ∘ S.x) n)
    rw [← Finset.mul_sum] at hstep_sum
    have hmn : m ≤ f (S.x n) := hm ⟨n, rfl⟩
    exact (le_div_iff₀' hc_pos).2 (by linarith)
  obtain ⟨h1, h2, _, h4, h5⟩ := convergence_zero_scheme S (hcd.continuous_gradient one_ne_zero)
    ⟨tau₂, fun k ↦ (ht k).2⟩ hsum_d
  exact ⟨h1, h2, h4, h5⟩

private lemma isDesingularizingOn_of_isKLDesingularizer {η : ℝ≥0∞} {ψ : ℝ → ℝ}
    (h : IsKLDesingularizer η ψ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ENNReal.ofReal η₀ < η ∧ TauCeti.IsDesingularizingOn η₀ ψ := by
  have hKL := isKLDesingularizer_iff.1 h
  obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ENNReal.ofReal η₀ < η := by
    rcases eq_or_lt_of_le (le_top : η ≤ ⊤) with rfl | hlt
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hpos := ENNReal.toReal_pos hKL.1.ne' hlt.ne
      refine ⟨η.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (η.toReal / 2)
          < ENNReal.ofReal η.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
        _ = η := ENNReal.ofReal_toReal hlt.ne
  have hsub1 : Set.Ico 0 η₀ ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hη₀_lt⟩
  have hsub2 : Set.Ioo 0 η₀ ⊆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hη₀_lt⟩
  refine ⟨η₀, hη₀_pos, hη₀_lt, hη₀_pos, hKL.2.1, hKL.2.2.2.1.mono hsub1,
    hKL.2.2.2.2.1.subset hsub1 (convex_Ico 0 η₀), fun t ht ↦ ?_⟩
  exact ⟨((hKL.2.2.2.2.2.1.mono hsub2).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
    one_ne_zero, hKL.2.2.2.2.2.2 t ht.1 (hsub2 ht).2⟩

private lemma eps_le_max_mul_r {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : H → H} (S : InexactZeroScheme G) (htm : S.theta ≤ S.mu) (k : ℕ) :
    S.eps k ≤ max 1 (S.eps 0 / S.r 0) * S.r k := by
  induction k with
  | zero =>
    calc S.eps 0 = (S.eps 0 / S.r 0) * S.r 0 := (div_mul_cancel₀ (S.eps 0) S.r_pos.ne').symm
      _ ≤ max 1 (S.eps 0 / S.r 0) * S.r 0 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) S.r_pos.le
  | succ k ih =>
    rw [S.eps_succ k, S.r_succ k]
    split_ifs
    · calc S.theta * S.eps k
          ≤ S.mu * (max 1 (S.eps 0 / S.r 0) * S.r k) :=
            mul_le_mul htm ih (S.eps_pos_all k).le S.mu_mem.1.le
        _ = max 1 (S.eps 0 / S.r 0) * (S.mu * S.r k) := by ring
    · exact ih

private lemma norm_G_le_of_theta_le_mu {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → H} (S : InexactZeroScheme G) (htm : S.theta ≤ S.mu)
    {k : ℕ} (hk : k ∉ nullIterSet S.x) :
    ‖G (S.x k)‖ ≤ (1 + 2 * max 1 (S.eps 0 / S.r 0)) * ‖S.d k‖ := by
  have htri : ‖G (S.x k)‖ ≤ ‖S.g k‖ + S.eps k := by
    calc ‖G (S.x k)‖ = ‖(G (S.x k) - S.g k) + S.g k‖ := by simp
      _ ≤ ‖G (S.x k) - S.g k‖ + ‖S.g k‖ := norm_add_le _ _
      _ = ‖S.g k - G (S.x k)‖ + ‖S.g k‖ := by rw [norm_sub_rev]
      _ ≤ S.eps k + ‖S.g k‖ := by linarith [S.g_spec k]
      _ = ‖S.g k‖ + S.eps k := add_comm _ _
  have hc_nn : 0 ≤ max 1 (S.eps 0 / S.r 0) := zero_le_one.trans (le_max_left _ _)
  have heps_le : S.eps k ≤ max 1 (S.eps 0 / S.r 0) * ‖S.d k‖ :=
    (eps_le_max_mul_r S htm k).trans
      (mul_le_mul_of_nonneg_left (S.r_lt_norm_d_of_notMem_nullIter hk).le hc_nn)
  calc ‖G (S.x k)‖ ≤ ‖S.d k‖ + 2 * S.eps k := by linarith [S.norm_d_eq_of_notMem_nullIter hk]
    _ ≤ ‖S.d k‖ + 2 * (max 1 (S.eps 0 / S.r 0) * ‖S.d k‖) := by linarith
    _ = (1 + 2 * max 1 (S.eps 0 / S.r 0)) * ‖S.d k‖ := by ring

private lemma nonNullSeq_kl_setup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {L : ℝ} (hf : SatisfiesDescent f L)
    (S : InexactZeroScheme (gradient f)) {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁)
    (htau₂ : tau₂ < 2 / L) (ht : ∀ k : ℕ, S.t k ∈ Set.Icc tau₁ tau₂)
    (htheta_le : S.theta ≤ S.mu)
    {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet S.x)
    (hinf : (nullIterSet S.x)ᶜ.Infinite) :
    let z := nonNullSeq S.x
    let a := tau₁ * (1 - (L / 2) * tau₂) / tau₂ ^ 2
    let b := (1 + 2 * max 1 (S.eps 0 / S.r 0)) / tau₁
    0 < a ∧ 0 < b ∧
    xBar ∈ Optimization.clusterSet z ∧
    (∀ k : ℕ, f xBar < f (z k)) ∧
    (∀ k : ℕ, a * ‖z (k + 1) - z k‖ ^ 2 ≤ f (z k) - f (z (k + 1))) ∧
    (∀ k : ℕ, f (z (k + 1)) < f (z k)) ∧
    Tendsto (fun k : ℕ ↦ f (z k)) atTop (𝓝 (f xBar)) ∧
    (∀ k : ℕ, ‖gradient f (z k)‖ ≤ b * ‖z (k + 1) - z k‖) := by
  obtain ⟨hL, hcd, _⟩ := satisfiesDescent_iff.1 hf
  let z := nonNullSeq S.x
  let j := nonNullIndex S.x
  have htau₂_pos : 0 < tau₂ := htau₁.trans_le ((ht 0).1.trans (ht 0).2)
  have hc_pos : 0 < tau₁ * (1 - (L / 2) * tau₂) := by
    have : L * tau₂ < 2 := (lt_div_iff₀' hL).1 htau₂
    exact mul_pos htau₁ (by linarith)
  let a := tau₁ * (1 - (L / 2) * tau₂) / tau₂ ^ 2
  let b := (1 + 2 * max 1 (S.eps 0 / S.r 0)) / tau₁
  have ha_pos : 0 < a := div_pos hc_pos (sq_pos_of_pos htau₂_pos)
  have hc_pos' : 0 < 1 + 2 * max 1 (S.eps 0 / S.r 0) := by
    linarith [le_max_left (1 : ℝ) (S.eps 0 / S.r 0)]
  have hb_pos : 0 < b := div_pos hc_pos' htau₁
  have hz_cl : xBar ∈ Optimization.clusterSet z := by rwa [clusterSet_nonNullSeq_eq hinf]
  have hstep_eq : ∀ k : ℕ, z (k + 1) - z k = S.t (j k) • S.d (j k) := fun k ↦ by
    dsimp [z, j]
    rw [nonNullSeq_succ_eq hinf k, nonNullSeq_apply, S.x_succ (j k), add_sub_cancel_left]
  have hdesc_z : ∀ k : ℕ, a * ‖z (k + 1) - z k‖ ^ 2 ≤ f (z k) - f (z (k + 1)) := fun k ↦ by
    have hd := S.descent_step hf htau₂ (ht (j k))
    rw [← nonNullSeq_apply S.x k, ← nonNullSeq_succ_eq hinf k] at hd
    have hnorm : ‖z (k + 1) - z k‖ ≤ tau₂ * ‖S.d (j k)‖ := by
      rw [hstep_eq k, norm_smul, Real.norm_of_nonneg (S.t_pos (j k)).le]
      exact mul_le_mul_of_nonneg_right (ht (j k)).2 (norm_nonneg _)
    have hsq : ‖z (k + 1) - z k‖ ^ 2 / tau₂ ^ 2 ≤ ‖S.d (j k)‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos htau₂_pos)]
      calc ‖z (k + 1) - z k‖ ^ 2 ≤ (tau₂ * ‖S.d (j k)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ‖S.d (j k)‖ ^ 2 * tau₂ ^ 2 := by ring
    calc a * ‖z (k + 1) - z k‖ ^ 2
        = (tau₁ * (1 - (L / 2) * tau₂)) * (‖z (k + 1) - z k‖ ^ 2 / tau₂ ^ 2) := by
            dsimp [a]; ring
      _ ≤ (tau₁ * (1 - (L / 2) * tau₂)) * ‖S.d (j k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hc_pos.le
      _ ≤ f (z k) - f (z (k + 1)) := hd
  have hstrict : ∀ k : ℕ, f (z (k + 1)) < f (z k) := fun k ↦ by
    have hne : z (k + 1) - z k ≠ 0 := sub_ne_zero.2 (nonNullSeq_ne_succ hinf k).symm
    linarith [hdesc_z k, mul_pos ha_pos (sq_pos_of_pos (norm_pos_iff.2 hne))]
  have hanti : Antitone (fun k : ℕ ↦ f (z k)) := antitone_nat_of_succ_le fun k ↦ (hstrict k).le
  have hf_cl : f xBar ∈ Optimization.clusterSet (fun k ↦ f (z k)) :=
    (Optimization.mem_clusterSet_iff.1 hz_cl).clusterPt.map hcd.continuous.continuousAt tendsto_map
  have hf_gt : ∀ k : ℕ, f xBar < f (z k) := fun k ↦
    lt_of_le_of_lt (Optimization.clusterSet_subset_of_eventually_mem isClosed_Iic
      ((eventually_ge_atTop (k + 1)).mono fun _ hm ↦ hanti hm) hf_cl) (hstrict k)
  have hf_lim : Tendsto (fun k : ℕ ↦ f (z k)) atTop (𝓝 (f xBar)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, _, hN⟩ := Filter.frequently_atTop.1
      ((Optimization.mem_clusterSet_iff.1 hf_cl).frequently (Metric.ball_mem_nhds (f xBar) hε)) 0
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hf_gt k))]
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hf_gt N))] at hN
    linarith [hanti hk]
  have hgrad : ∀ k : ℕ, ‖gradient f (z k)‖ ≤ b * ‖z (k + 1) - z k‖ := fun k ↦ by
    have hG := norm_G_le_of_theta_le_mu S htheta_le (nonNullIndex_notMem_nullIter hinf k)
    rw [← nonNullSeq_apply S.x k] at hG
    have hnorm : tau₁ * ‖S.d (j k)‖ ≤ ‖z (k + 1) - z k‖ := by
      rw [hstep_eq k, norm_smul, Real.norm_of_nonneg (S.t_pos (j k)).le]
      exact mul_le_mul_of_nonneg_right (ht (j k)).1 (norm_nonneg _)
    have hd_le := (le_div_iff₀' htau₁).2 hnorm
    calc ‖gradient f (z k)‖ ≤ (1 + 2 * max 1 (S.eps 0 / S.r 0)) * ‖S.d (j k)‖ := hG
      _ ≤ (1 + 2 * max 1 (S.eps 0 / S.r 0)) * (‖z (k + 1) - z k‖ / tau₁) :=
          mul_le_mul_of_nonneg_left hd_le hc_pos'.le
      _ = b * ‖z (k + 1) - z k‖ := by dsimp [b]; ring
  exact ⟨ha_pos, hb_pos, hz_cl, hf_gt, hdesc_z, hstrict, hf_lim, hgrad⟩

private lemma nonNullSeq_tendsto_of_kl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {L : ℝ} (hf : SatisfiesDescent f L)
    (S : InexactZeroScheme (gradient f)) {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁)
    (htau₂ : tau₂ < 2 / L) (ht : ∀ k : ℕ, S.t k ∈ Set.Icc tau₁ tau₂)
    (htheta_le : S.theta ≤ S.mu)
    {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet S.x)
    (hinf : (nullIterSet S.x)ᶜ.Infinite)
    (hkl : HasKLPropertyAt (fun x ↦ (f x : EReal)) xBar) :
    Tendsto (nonNullSeq S.x) atTop (𝓝 xBar) ∧ gradient f xBar = 0 := by
  obtain ⟨_, hcd, _⟩ := satisfiesDescent_iff.1 hf
  obtain ⟨ha_pos, hb_pos, hz_cl, hf_gt, hdesc_z, hstrict, hf_lim, hgrad⟩ :=
    nonNullSeq_kl_setup hf S htau₁ htau₂ ht htheta_le hxBar hinf
  let z := nonNullSeq S.x
  let a := tau₁ * (1 - (L / 2) * tau₂) / tau₂ ^ 2
  let b := (1 + 2 * max 1 (S.eps 0 / S.r 0)) / tau₁
  obtain ⟨ψ, hdesig⟩ := hasKLPropertyAt_iff.1 hkl
  obtain ⟨_, η, U, hU, hKL, hineq⟩ := hasDesingularizedKLAt_iff.1 hdesig
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hdes⟩ := isDesingularizingOn_of_isKLDesingularizer hKL
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 hU
  let E : ℕ → ℝ := fun k ↦ f (z k) - f xBar
  have hE_pos : ∀ k : ℕ, 0 < E k := fun k ↦ sub_pos.2 (hf_gt k)
  have hE_anti : ∀ k : ℕ, E (k + 1) ≤ E k := fun k ↦ by dsimp [E]; linarith [hstrict k]
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa only [sub_self] using hf_lim.sub_const (f xBar)
  have hψ_lim : Tendsto (fun k : ℕ ↦ ψ (E k)) atTop (𝓝 0) := by
    have hev : ∀ᶠ k in atTop, E k ∈ Set.Ico 0 η₀ :=
      (hE_lim.eventually (Iio_mem_nhds hη₀_pos)).mono fun k hk ↦ ⟨(hE_pos k).le, hk⟩
    have hcomp : Tendsto (ψ ∘ E) atTop (𝓝 0) := by
      simpa [hdes.map_zero] using (hdes.continuousOn 0 ⟨le_rfl, hη₀_pos⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hE_lim hev)
    exact hcomp.congr fun _ ↦ rfl
  have hba_lim : Tendsto (fun k : ℕ ↦ (b / a) * ψ (E k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hψ_lim.const_mul (b / a)
  have hev_small : ∀ᶠ k in atTop, E k < η₀ ∧ (b / a) * ψ (E k) < δ / 2 :=
    (hE_lim.eventually (Iio_mem_nhds hη₀_pos)).and
      (hba_lim.eventually (Iio_mem_nhds (half_pos hδ_pos)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev_small
  obtain ⟨N, hN_ge, hN_ball⟩ := Filter.frequently_atTop.1
    ((Optimization.mem_clusterSet_iff.1 hz_cl).frequently
      (Metric.ball_mem_nhds xBar (half_pos hδ_pos))) N₁
  have hstep_bound : ∀ k ≥ N, z k ∈ Metric.ball xBar δ →
      ‖z (k + 1) - z k‖ ≤ (b / a) * (ψ (E k) - ψ (E (k + 1))) := by
    intro k hk hzk_ball
    have hEk_lt : E k < η₀ := (hN₁ k (hN_ge.trans hk)).1
    have hconc := hdes.mul_sub_le_sub (hE_pos (k + 1)).le (hE_anti k) hEk_lt (hE_pos k)
    have hξ_mem : fderiv ℝ f (z k) ∈
        VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) (z k) := by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd.contDiffAt,
        Set.mem_singleton_iff]
    have hkl_k := hineq (z k) (hball hzk_ball) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (by rw [EReal.toReal_coe, EReal.toReal_coe]; exact hf_gt k)
      (by simpa [E] using (ENNReal.ofReal_le_ofReal hEk_lt.le).trans_lt hη₀_lt)
      (fderiv ℝ f (z k)) hξ_mem
    rw [EReal.toReal_coe, ← TauCeti.norm_gradient_eq_norm_fderiv] at hkl_k
    have h1 := hkl_k.trans (mul_le_mul_of_nonneg_left (hgrad k)
      (hdes.deriv_pos ⟨hE_pos k, hEk_lt⟩).le)
    have hdiff_k : a * ‖z (k + 1) - z k‖ ^ 2 ≤ E k - E (k + 1) := by
      have := hdesc_z k; dsimp [E]; linarith
    have h2 : a * ‖z (k + 1) - z k‖ ^ 2 ≤
        b * ‖z (k + 1) - z k‖ * (ψ (E k) - ψ (E (k + 1))) := by
      calc a * ‖z (k + 1) - z k‖ ^ 2
          ≤ deriv ψ (E k) * (b * ‖z (k + 1) - z k‖) * (E k - E (k + 1)) :=
              hdiff_k.trans (le_mul_of_one_le_left (sub_nonneg.2 (hE_anti k)) h1)
        _ = b * ‖z (k + 1) - z k‖ * (deriv ψ (E k) * (E k - E (k + 1))) := by ring
        _ ≤ b * ‖z (k + 1) - z k‖ * (ψ (E k) - ψ (E (k + 1))) :=
            mul_le_mul_of_nonneg_left hconc (mul_nonneg hb_pos.le (norm_nonneg _))
    have hnorm_pos := norm_pos_iff.2 (sub_ne_zero.2 (nonNullSeq_ne_succ hinf k).symm)
    have h3 := le_of_mul_le_mul_left (show ‖z (k + 1) - z k‖ * (a * ‖z (k + 1) - z k‖) ≤
      ‖z (k + 1) - z k‖ * (b * (ψ (E k) - ψ (E (k + 1)))) by linarith) hnorm_pos
    rwa [div_mul_eq_mul_div, le_div_iff₀ ha_pos, mul_comm _ a]
  have hind : ∀ m : ℕ,
      z (N + m) ∈ Metric.ball xBar δ ∧
        ∑ j ∈ Finset.range m, ‖z (N + j + 1) - z (N + j)‖ ≤
          (b / a) * (ψ (E N) - ψ (E (N + m))) := by
    intro m
    induction m with
    | zero => exact ⟨Metric.ball_subset_ball (half_lt_self hδ_pos).le hN_ball, by simp⟩
    | succ m ih =>
      have hstep_m := hstep_bound (N + m) (Nat.le_add_right N m) ih.1
      have hsum_m : ∑ j ∈ Finset.range (m + 1), ‖z (N + j + 1) - z (N + j)‖ ≤
          (b / a) * (ψ (E N) - ψ (E (N + (m + 1)))) := by
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        calc ∑ j ∈ Finset.range m, ‖z (N + j + 1) - z (N + j)‖ + ‖z (N + m + 1) - z (N + m)‖
            ≤ (b / a) * (ψ (E N) - ψ (E (N + m))) +
                (b / a) * (ψ (E (N + m)) - ψ (E (N + m + 1))) := add_le_add ih.2 hstep_m
          _ = (b / a) * (ψ (E N) - ψ (E (N + (m + 1)))) := by rw [Nat.add_assoc]; ring
      have hdist_tri : dist (z (N + (m + 1))) (z N) ≤
          ∑ j ∈ Finset.range (m + 1), ‖z (N + j + 1) - z (N + j)‖ := by
        clear ih hstep_m hsum_m
        induction (m + 1) with
        | zero => simp
        | succ p ihp =>
          rw [Finset.sum_range_succ, ← Nat.add_assoc]
          have htri := dist_triangle (z (N + (p + 1))) (z (N + p)) (z N)
          rw [dist_eq_norm (z (N + (p + 1))) (z (N + p)), ← Nat.add_assoc] at htri
          linarith
      have hEN1_lt : E (N + (m + 1)) < η₀ :=
        (antitone_on_ge_of_succ_le (fun k _ ↦ hE_anti k) le_rfl
          (Nat.le_add_right N (m + 1))).trans_lt (hN₁ N hN_ge).1
      have hψ_nn := hdes.nonneg ⟨(hE_pos _).le, hEN1_lt⟩
      have hsum_le : ∑ j ∈ Finset.range (m + 1), ‖z (N + j + 1) - z (N + j)‖ ≤
          (b / a) * ψ (E N) :=
        hsum_m.trans (mul_le_mul_of_nonneg_left (by linarith) (div_pos hb_pos ha_pos).le)
      have hball_succ : z (N + (m + 1)) ∈ Metric.ball xBar δ := by
        have hN_dist : dist (z N) xBar < δ / 2 := hN_ball
        rw [Metric.mem_ball]
        calc dist (z (N + (m + 1))) xBar
            ≤ dist (z (N + (m + 1))) (z N) + dist (z N) xBar := dist_triangle _ _ _
          _ ≤ (b / a) * ψ (E N) + dist (z N) xBar := add_le_add_left (hdist_tri.trans hsum_le) _
          _ < δ / 2 + δ / 2 := add_lt_add (hN₁ N hN_ge).2 hN_dist
          _ = δ := add_halves δ
      exact ⟨hball_succ, hsum_m⟩
  have hsum_shift : Summable (fun j : ℕ ↦ ‖z (N + j + 1) - z (N + j)‖) := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := (b / a) * ψ (E N)) fun m ↦ ?_
    have hENm_lt : E (N + m) < η₀ :=
      (antitone_on_ge_of_succ_le (fun k _ ↦ hE_anti k) le_rfl (Nat.le_add_right N m)).trans_lt
        (hN₁ N hN_ge).1
    have hψ_nn := hdes.nonneg ⟨(hE_pos _).le, hENm_lt⟩
    exact (hind m).2.trans (mul_le_mul_of_nonneg_left (by linarith) (div_pos hb_pos ha_pos).le)
  have hsum_z : Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) := by
    rw [← summable_nat_add_iff N]
    exact hsum_shift.congr fun j ↦ by rw [Nat.add_comm j N, Nat.add_assoc N j 1]
  have hsum_dist : Summable (fun k : ℕ ↦ dist (z k) (z (k + 1))) :=
    hsum_z.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hx_eq : xBar = xStar := by
    have heq := Optimization.clusterSet_eq_singleton_of_tendsto hxStar
    rwa [heq, Set.mem_singleton_iff] at hz_cl
  subst hx_eq
  have hb_lim : Tendsto (fun k : ℕ ↦ b * ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    simpa using hsum_z.tendsto_atTop_zero.const_mul b
  have hgrad_lim : Tendsto (fun k : ℕ ↦ gradient f (z k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hgrad hb_lim)
  have hgrad_lim' : Tendsto (fun k : ℕ ↦ gradient f (z k)) atTop (𝓝 (gradient f xBar)) :=
    (hcd.continuous_gradient one_ne_zero).continuousAt.tendsto.comp hxStar
  exact ⟨hxStar, tendsto_nhds_unique hgrad_lim' hgrad_lim⟩

/-- Global convergence of `InexactZeroScheme (gradient f)` to a stationary cluster point under
descent, stepsize bounds `0 < tau₁`, `tau₂ < 2 / L`, `S.theta ≤ S.mu`, and the KL property at
`xBar`. -/
theorem convergence_irg_kl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {L : ℝ} (hf : SatisfiesDescent f L)
    (S : InexactZeroScheme (gradient f)) {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁)
    (htau₂ : tau₂ < 2 / L) (ht : ∀ k : ℕ, S.t k ∈ Set.Icc tau₁ tau₂)
    (htheta_le : S.theta ≤ S.mu) {xBar : H}
    (hxBar : xBar ∈ Optimization.clusterSet S.x)
    (hkl : HasKLPropertyAt (fun x ↦ (f x : EReal)) xBar) :
    Tendsto S.x atTop (𝓝 xBar) ∧ gradient f xBar = 0 := by
  by_cases hinf : (nullIterSet S.x)ᶜ.Infinite
  · obtain ⟨hz, hgrad⟩ := nonNullSeq_tendsto_of_kl hf S htau₁ htau₂ ht htheta_le
      hxBar hinf hkl
    exact ⟨(tendsto_iff_tendsto_nonNullSeq hinf).2 hz, hgrad⟩
  · rw [Set.not_infinite] at hinf
    obtain ⟨M, hM⟩ := hinf.bddAbove
    let N := M + 1
    have hnull : ∀ k ≥ N, k ∈ nullIterSet S.x := fun k hk ↦
      by_contra fun hnot ↦ by have := hM hnot; omega
    have hconst : ∀ k ≥ N, S.x k = S.x N := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, mem_nullIterSet_iff.1 (hnull (N + d) (Nat.le_add_right N d)), ih]
    have hx_lim : Tendsto S.x atTop (𝓝 (S.x N)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk ↦ (hconst k hk).symm)
    have hxBar_eq : xBar = S.x N := by
      have heq := Optimization.clusterSet_eq_singleton_of_tendsto hx_lim
      rwa [heq, Set.mem_singleton_iff] at hxBar
    subst hxBar_eq
    have hinf_null : (nullIterSet S.x).Infinite :=
      Set.infinite_of_forall_exists_gt fun m ↦ ⟨max (m + 1) N, hnull _ (le_max_right _ N), by omega⟩
    have hbound : ∀ k ≥ N, ‖gradient f (S.x N)‖ ≤ S.r k + 2 * S.eps k := fun k hk ↦ by
      calc ‖gradient f (S.x N)‖ = ‖gradient f (S.x k)‖ := by rw [hconst k hk]
        _ = ‖(gradient f (S.x k) - S.g k) + S.g k‖ := by simp
        _ ≤ ‖S.g k - gradient f (S.x k)‖ + ‖S.g k‖ := by
            rw [norm_sub_rev]; exact norm_add_le _ _
        _ ≤ S.r k + 2 * S.eps k := by
            linarith [S.g_spec k, norm_g_le_of_mem_null S (hnull k hk)]
    have hsum_lim : Tendsto (fun k : ℕ ↦ S.r k + 2 * S.eps k) atTop (𝓝 0) := by
      simpa using (S.tendsto_r_zero_iff_infinite_nullIter.2 hinf_null).add
        ((S.tendsto_eps_zero_iff_infinite_nullIter.2 hinf_null).const_mul 2)
    have hnorm_zero : ‖gradient f (S.x N)‖ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hsum_lim
        ((eventually_ge_atTop N).mono hbound)) (norm_nonneg _)
    exact ⟨hx_lim, norm_eq_zero.1 hnorm_zero⟩

/-- R-linear (`q ≤ 1 / 2`) and polynomial (`1 / 2 < q`) convergence rates for the non-null
subsequence `nonNullSeq S.x` under a power-law KL property with `klPowerFun M q`. -/
theorem convergence_irg_kl_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {L : ℝ} (hf : SatisfiesDescent f L)
    (S : InexactZeroScheme (gradient f)) {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁)
    (htau₂ : tau₂ < 2 / L) (ht : ∀ k : ℕ, S.t k ∈ Set.Icc tau₁ tau₂)
    (htheta_le : S.theta ≤ S.mu) {xBar : H}
    (hxBar : xBar ∈ Optimization.clusterSet S.x)
    (hinf : (nullIterSet S.x)ᶜ.Infinite)
    {M q : ℝ} (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hkl : HasDesingularizedKLAt (fun x ↦ (f x : EReal)) xBar (klPowerFun M q)) :
    (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (nonNullSeq S.x) xBar) ∧
    (1 / 2 < q →
      ∃ γ > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N,
        ‖nonNullSeq S.x k - xBar‖ ≤ γ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  obtain ⟨_, hcd, _⟩ := satisfiesDescent_iff.1 hf
  obtain ⟨ha_pos, hb_pos, _, hf_ge, hdesc_z, _, hf_lim, hgrad⟩ :=
    nonNullSeq_kl_setup hf S htau₁ htau₂ ht htheta_le hxBar hinf
  have hkl_prop : HasKLPropertyAt (fun x ↦ (f x : EReal)) xBar :=
    hasKLPropertyAt_iff.2 ⟨klPowerFun M q, hkl⟩
  obtain ⟨hz_lim, _⟩ :=
    nonNullSeq_tendsto_of_kl hf S htau₁ htau₂ ht htheta_le hxBar hinf hkl_prop
  obtain ⟨_, η, U, hU, hKL, hineq⟩ := hasDesingularizedKLAt_iff.1 hkl
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hdes⟩ := isDesingularizingOn_of_isKLDesingularizer hKL
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz_lim hU)
  have hsubdiff_kl : VariationalAnalysis.SatisfiesSubdiffKLOn
      (fun x ↦ (f x : EReal)) U (f xBar) η₀ (fun t ↦ M * t ^ (1 - q)) := by
    have hdes' : TauCeti.IsDesingularizingOn η₀ (fun t ↦ M * t ^ (1 - q)) := by
      simpa only [← klPowerFun_def M q] using hdes
    refine ⟨hdes', fun x hx _ _ hx_mem ξ hξ ↦ ?_⟩
    simp only [EReal.toReal_coe, Set.mem_Ioo] at hx_mem
    have h1 := hineq x hx (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by simpa using hx_mem.1)
      (by simpa using (ENNReal.ofReal_le_ofReal (by linarith [hx_mem.2])).trans_lt hη₀_lt) ξ hξ
    simpa [klPowerFun_def] using h1
  have htri := Optimization.subdiffKL_lojasiewicz_rate_trichotomy (N := N) hM ⟨hq.1.le, hq.2⟩
    ha_pos hb_pos hsubdiff_kl hz_lim (by simpa using hf_lim) hN
    (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)
    (fun k _ ↦ by simpa using (hf_ge k).le)
    (fun k _ ↦ by simpa using hdesc_z k)
    (fun k _ ↦ by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd.contDiffAt,
        Set.mem_singleton_iff])
    (fun k _ ↦ by simpa [TauCeti.norm_gradient_eq_norm_fderiv] using hgrad k)
  exact ⟨fun hq_le ↦ htri.2.1 ⟨hq.1, hq_le⟩, fun hq_gt ↦ htri.2.2 ⟨hq_gt, hq.2⟩⟩

end IRGConvergence

end Papers.arxiv_2307_15596
