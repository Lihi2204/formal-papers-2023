module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03906.CorrelationDecay

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2312_03906.SharpGradBounds

/-!
# Boundary Gradient Bound and Uniform Contraction for All $N \ge 2$

Establishes the sharp finite-$N$ bound on `gradL1Norm` in the boundary regime
$2 \lfloor (1 - \alpha) N \rfloor = N + 1$ and combines all three regimes from
`SharpGradBounds` to derive a uniform contraction constant $c \in [0, 1)$ valid for every
$N \ge 2$ whenever $\alpha \in (\alpha_\Delta, 1/2]$, eliminating any threshold $N_0$
for non-integer $\alpha N$.

## Main declarations

- `gradL1Norm_le_of_two_mul_eq_add_one`: sharp `< 1` gradient bound in the boundary case
  `2 * ⌊(1 - α) N⌋ = N + 1`.
- `exists_uniform_gradL1Norm_lt`: for any `Δ` and `α ∈ (alphaThreshold Δ, 1/2]`, there exists
  `c ∈ [0, 1)` bounding `gradL1Norm` uniformly for all `N ≥ 2` and `vs.length ≤ Δ`.
-/

public section

namespace Papers.arxiv_2312_03906

section SharpBoundaryBound

/-- Sharp finite-$N$ gradient bound in the boundary regime `2 * ⌊(1 - α) N⌋ = N + 1`
(with `2 ≤ N`). -/
theorem gradL1Norm_le_of_two_mul_eq_add_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hN : 2 ≤ N) (hb : b ≤ allowedUpper α N) (h2M : 2 * allowedUpper α N = N + 1)
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (_hy_inv : IsPrefixAlphaInvariant α N y)
    {n : ℕ} (hn : n ≤ min (allowedUpper α N) (N - b)) :
    let A := alphaFloor α N
    let M := allowedUpper α N
    let d := vs.length
    gradL1Norm M N b d y n ≤
      if b = M then 0
      else if n < M then (d : ℝ) * ((M : ℝ) + 1) / (M : ℝ) ^ 2
      else
        ((A : ℝ) + 1) * (d : ℝ) ^ 2 / ((M : ℝ) * ((M : ℝ) + 1)) +
        (d : ℝ) / (M : ℝ) +
        (d : ℝ) * ((d : ℝ) - 1) / 2 / ((M : ℝ) + 1) +
        ((M : ℝ) - A) * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) / 2) / ((M : ℝ) * ((M : ℝ) + 1)) := by
  intro A M d
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hy0 := feasibleMarginalDist_nonneg hy
  have hAM_sum : A + M ≤ N := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  have hAM_lt : A < M := by omega
  have hAM : A ≤ M := hAM_lt.le
  have hrange_lt : ∀ m < M, allowedRange M N m = Finset.Icc 0 M := fun m hm ↦ by
    ext k; simp only [mem_allowedRange_iff, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  have hrange_M : allowedRange M N M = Finset.Icc 0 (M - 1) := by
    ext k; simp only [mem_allowedRange_iff, Finset.mem_Icc, Nat.zero_le, true_and]
    omega
  have hU_lt_one : ∀ m < M, recursionNum M N d y m = 1 := fun m hm ↦ by
    rw [recursionNum_def, hrange_lt m hm]
    exact feasibleMarginalDist_prod_sum_eq_one_prefix hβ hy d le_rfl
  by_cases hbM : b = M
  · simp only [hbM, ↓reduceIte]
    have hmin : min M (N - b) = M - 1 := by omega
    have hL_eq : recursionDenom M N b d y = (M : ℝ) := by
      rw [recursionDenom_def, hmin]
      have hsum : ∑ m ∈ Finset.Icc 0 (M - 1), recursionNum M N d y m =
          ∑ _m ∈ Finset.Icc 0 (M - 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ hU_lt_one m (by
          have := (Finset.mem_Icc.mp hm).2; omega)
      rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one,
        Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have hdL_eq : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
        partialDerivL M N b d y j tup = (M : ℝ) * partialDerivU M N d y 0 j tup := by
      intro j tup
      rw [partialDerivL_def, hmin]
      have hsum : ∑ m ∈ Finset.Icc 0 (M - 1), partialDerivU M N d y m j tup =
          ∑ _m ∈ Finset.Icc 0 (M - 1), partialDerivU M N d y 0 j tup :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hmM : m < M := by have := (Finset.mem_Icc.mp hm).2; omega
          simp only [partialDerivU_def, hrange_lt m hmM, hrange_lt 0 (by omega), suffixSumA_def]
      rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
        Nat.sub_add_cancel (by omega : 1 ≤ M)]
    rw [gradL1Norm_def]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro tup _
    have hn_lt : n < M := by omega
    rw [partialDerivF_def, show recursionDenom M N M d y = (M : ℝ) from hbM ▸ hL_eq,
      hU_lt_one n hn_lt,
      show partialDerivL M N M d y j tup = (M : ℝ) * partialDerivU M N d y 0 j tup from
        hbM ▸ hdL_eq j tup,
      show partialDerivU M N d y n j tup = partialDerivU M N d y 0 j tup by
        simp only [partialDerivU_def, hrange_lt n hn_lt, hrange_lt 0 (by omega), suffixSumA_def],
      one_mul, sub_self, zero_div, abs_zero]
  · simp only [hbM, ↓reduceIte]
    have hmin : min M (N - b) = M := min_eq_left (by omega)
    have hL_ge : (M : ℝ) ≤ recursionDenom M N b d y := by
      rw [recursionDenom_def, hmin]
      have hsub : Finset.Icc 0 (M - 1) ⊆ Finset.Icc 0 M :=
        Finset.Icc_subset_Icc_right (Nat.sub_le M 1)
      have h1 : (M : ℝ) = ∑ m ∈ Finset.Icc 0 (M - 1), recursionNum M N d y m := by
        have hsum : ∑ m ∈ Finset.Icc 0 (M - 1), recursionNum M N d y m =
            ∑ _m ∈ Finset.Icc 0 (M - 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun m hm ↦ hU_lt_one m (by
            have := (Finset.mem_Icc.mp hm).2; omega)
        rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one,
          Nat.sub_add_cancel (by omega : 1 ≤ M)]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ recursionNum_nonneg hy0 m
    have hL_pos : 0 < recursionDenom M N b d y := lt_of_lt_of_le hMpos hL_ge
    have hL2 : (M : ℝ) ^ 2 ≤ (recursionDenom M N b d y) ^ 2 :=
      pow_le_pow_left₀ hMpos.le hL_ge 2
    by_cases hn_lt : n < M
    · simp only [hn_lt, ↓reduceIte]
      have hpt : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
          |partialDerivF M N b d y n j tup| ≤
            prefixProdB d y j (Fin.init tup) / (M : ℝ) ^ 2 := by
        intro j tup
        have hdiff_eq :
            recursionDenom M N b d y * partialDerivU M N d y n j tup -
              recursionNum M N d y n * partialDerivL M N b d y j tup =
            recursionNum M N d y M * partialDerivU M N d y n j tup -
              recursionNum M N d y n * partialDerivU M N d y M j tup := by
          have hIcc_split : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hM_notin : M ∉ Finset.Icc 0 (M - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [recursionDenom_def, partialDerivL_def, hmin, hIcc_split,
            Finset.sum_insert hM_notin, Finset.sum_insert hM_notin]
          have hrest :
              (∑ m ∈ Finset.Icc 0 (M - 1), recursionNum M N d y m) *
                  partialDerivU M N d y n j tup -
                recursionNum M N d y n *
                  ∑ m ∈ Finset.Icc 0 (M - 1), partialDerivU M N d y m j tup = 0 := by
            have h1 : ∑ m ∈ Finset.Icc 0 (M - 1), recursionNum M N d y m = (M : ℝ) := by
              have hsum : ∑ m ∈ Finset.Icc 0 (M - 1), recursionNum M N d y m =
                  ∑ _m ∈ Finset.Icc 0 (M - 1), (1 : ℝ) :=
                Finset.sum_congr rfl fun m hm ↦ hU_lt_one m (by
                  have := (Finset.mem_Icc.mp hm).2; omega)
              rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one,
                Nat.sub_add_cancel (by omega : 1 ≤ M)]
            have h2 : ∑ m ∈ Finset.Icc 0 (M - 1), partialDerivU M N d y m j tup =
                (M : ℝ) * partialDerivU M N d y n j tup := by
              have hsum : ∑ m ∈ Finset.Icc 0 (M - 1), partialDerivU M N d y m j tup =
                  ∑ _m ∈ Finset.Icc 0 (M - 1), partialDerivU M N d y n j tup :=
                Finset.sum_congr rfl fun m hm ↦ by
                  have hmM : m < M := by have := (Finset.mem_Icc.mp hm).2; omega
                  simp only [partialDerivU_def, hrange_lt m hmM, hrange_lt n hn_lt, suffixSumA_def]
              rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
                Nat.sub_add_cancel (by omega : 1 ≤ M)]
            rw [h1, h2, hU_lt_one n hn_lt, one_mul, sub_self]
          linarith
        have hUM_le : recursionNum M N d y M ≤ 1 := recursionNum_le_one hnd hvsβ hy M
        have hUn_le : recursionNum M N d y n ≤ 1 := recursionNum_le_one hnd hvsβ hy n
        have hdU_le : ∀ m, partialDerivU M N d y m j tup ≤ prefixProdB d y j (Fin.init tup) :=
          fun m ↦ by
            rw [partialDerivU_def]
            split_ifs
            · exact mul_le_of_le_one_right (prefixProdB_nonneg hy0 j _)
                (suffixSumA_le_one hnd hvsβ hy m j tup)
            · exact prefixProdB_nonneg hy0 j _
        have hdU_nn : ∀ m, 0 ≤ partialDerivU M N d y m j tup := fun m ↦ by
          rw [partialDerivU_def]
          split_ifs
          · exact mul_nonneg (prefixProdB_nonneg hy0 j _) (suffixSumA_nonneg hy0 m j tup)
          · exact le_rfl
        have hdiff_abs :
            |recursionDenom M N b d y * partialDerivU M N d y n j tup -
                recursionNum M N d y n * partialDerivL M N b d y j tup| ≤
              prefixProdB d y j (Fin.init tup) := by
          rw [hdiff_eq, abs_le]
          have h1 : recursionNum M N d y M * partialDerivU M N d y n j tup ≤
              prefixProdB d y j (Fin.init tup) := by
            calc
              recursionNum M N d y M * partialDerivU M N d y n j tup
                  ≤ 1 * partialDerivU M N d y n j tup :=
                    mul_le_mul_of_nonneg_right hUM_le (hdU_nn n)
              _ = partialDerivU M N d y n j tup := one_mul _
              _ ≤ prefixProdB d y j (Fin.init tup) := hdU_le n
          have h2 : recursionNum M N d y n * partialDerivU M N d y M j tup ≤
              prefixProdB d y j (Fin.init tup) := by
            calc
              recursionNum M N d y n * partialDerivU M N d y M j tup
                  ≤ 1 * partialDerivU M N d y M j tup :=
                    mul_le_mul_of_nonneg_right hUn_le (hdU_nn M)
              _ = partialDerivU M N d y M j tup := one_mul _
              _ ≤ prefixProdB d y j (Fin.init tup) := hdU_le M
          have hn1 : 0 ≤ recursionNum M N d y M * partialDerivU M N d y n j tup :=
            mul_nonneg (recursionNum_nonneg hy0 M) (hdU_nn n)
          have hn2 : 0 ≤ recursionNum M N d y n * partialDerivU M N d y M j tup :=
            mul_nonneg (recursionNum_nonneg hy0 n) (hdU_nn M)
          constructor <;> linarith
        rw [partialDerivF_def, abs_div, abs_of_pos (pow_pos hL_pos 2)]
        refine le_trans (div_le_div_of_nonneg_right hdiff_abs (pow_nonneg hL_pos.le 2)) ?_
        exact div_le_div_of_nonneg_left (prefixProdB_nonneg hy0 j _) (pow_pos hMpos 2) hL2
      rw [gradL1Norm_def]
      have hj_sum : ∀ j : Fin d,
          ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
            |partialDerivF M N b d y n j tup| ≤ ((M : ℝ) + 1) / (M : ℝ) ^ 2 := by
        intro j
        refine le_trans (Finset.sum_le_sum fun tup _ ↦ hpt j tup) ?_
        rw [← Finset.sum_div, piFinset_snoc_sum j.1 (Finset.Icc 0 M)]
        have hinit : ∀ p : Fin j.1 → ℕ,
            ∑ x ∈ Finset.Icc 0 M,
              prefixProdB d y j (Fin.init (Fin.snoc p x : Fin (j.1 + 1) → ℕ)) =
                ((M : ℝ) + 1) * prefixProdB d y j p := by
          intro p
          have heq : ∀ x ∈ Finset.Icc 0 M,
              prefixProdB d y j (Fin.init (Fin.snoc p x : Fin (j.1 + 1) → ℕ)) =
                prefixProdB d y j p := fun x _ ↦ by
            congr 1; funext i; simp only [Fin.init, Fin.snoc_castSucc]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
          push_cast; ring
        rw [Finset.sum_congr rfl (fun p _ ↦ hinit p), ← Finset.mul_sum,
          sum_prefixProdB_eq_one hβ hy j, mul_one]
      refine le_trans (Finset.sum_le_sum fun j _ ↦ hj_sum j) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq; ring
    · simp only [hn_lt, ↓reduceIte]
      have hn_eq : n = M := le_antisymm (hn.trans (min_le_left _ _)) (Nat.le_of_not_lt hn_lt)
      subst hn_eq
      have hUM_ge : 1 - (d : ℝ) / ((M : ℝ) + 1) ≤ recursionNum M N d y M := by
        rw [recursionNum_def, hrange_M]
        exact prod_sum_Icc_pred_ge hβ hy (by omega) d le_rfl
      have hUM_le : recursionNum M N d y M ≤ 1 := recursionNum_le_one hnd hvsβ hy M
      have hdiff_M : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
          |partialDerivF M N b d y M j tup| ≤
            (1 / (M : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 0 (M - 1),
              |recursionNum M N d y m * partialDerivU M N d y M j tup -
                recursionNum M N d y M * partialDerivU M N d y m j tup| := by
        intro j tup
        have hIcc_split : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hM_notin : M ∉ Finset.Icc 0 (M - 1) := by
          simp only [Finset.mem_Icc]; omega
        have hnum_eq :
            recursionDenom M N b d y * partialDerivU M N d y M j tup -
              recursionNum M N d y M * partialDerivL M N b d y j tup =
            ∑ m ∈ Finset.Icc 0 (M - 1),
              (recursionNum M N d y m * partialDerivU M N d y M j tup -
                recursionNum M N d y M * partialDerivU M N d y m j tup) := by
          rw [recursionDenom_def, partialDerivL_def, hmin, hIcc_split,
            Finset.sum_insert hM_notin, Finset.sum_insert hM_notin,
            add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
          rw [show ∀ a b c : ℝ, a + b - (a + c) = b - c from fun _ _ _ ↦ by ring,
            ← Finset.sum_sub_distrib]
        rw [partialDerivF_def, abs_div, abs_of_pos (pow_pos hL_pos 2), hnum_eq]
        refine le_trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (pow_nonneg hL_pos.le 2)) ?_
        refine le_trans (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (pow_pos hMpos 2) hL2) ?_
        apply le_of_eq; ring
      have hAm_one : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) (m : ℕ), m < M →
          IsFeasibleAssign G U M N (takePrefixAssign β vs (j.1 + 1) tup) →
          suffixSumA M N d y m j tup = 1 := by
        intro j tup m hm htup_feas
        rw [← sufProd_succ_eq_suffixSumA, hrange_lt m hm]
        exact sufProd_Icc_eq_one hnd hvsβ hy (d - (j.1 + 1)) (j.1 + 1) tup rfl htup_feas
      have hAM_ge : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
          IsFeasibleAssign G U M N (takePrefixAssign β vs (j.1 + 1) tup) →
          1 - (d : ℝ) / ((M : ℝ) + 1) ≤ suffixSumA M N d y M j tup := by
        intro j tup htup_feas
        rw [← sufProd_succ_eq_suffixSumA, hrange_M]
        have h1 := sufProd_Icc_pred_ge hy (by omega) (d - (j.1 + 1)) (j.1 + 1) tup rfl htup_feas
        change 1 - ((d - (j.1 + 1) : ℕ) : ℝ) / ((M : ℝ) + 1) ≤
          sufProd d y (j.1 + 1) (Finset.Icc 0 (M - 1)) tup at h1
        have hle : ((d - (j.1 + 1) : ℕ) : ℝ) / ((M : ℝ) + 1) ≤ (d : ℝ) / ((M : ℝ) + 1) := by
          gcongr
          exact_mod_cast Nat.sub_le d (j.1 + 1)
        linarith
      have hdiff_in_SM : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) (m : ℕ), m < M →
          (∀ i, tup i ≤ M - 1) →
          |recursionNum M N d y m * partialDerivU M N d y M j tup -
              recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
            prefixProdB d y j (Fin.init tup) * ((d : ℝ) / ((M : ℝ) + 1)) := by
        intro j tup m hm htup_lt
        have htup_in_M : ∀ i, tup i ∈ allowedRange M N M := fun i ↦ by
          rw [hrange_M, Finset.mem_Icc]; exact ⟨Nat.zero_le _, htup_lt i⟩
        have htup_in_m : ∀ i, tup i ∈ allowedRange M N m := fun i ↦ by
          rw [hrange_lt m hm, Finset.mem_Icc]
          exact ⟨Nat.zero_le _, (htup_lt i).trans (Nat.sub_le M 1)⟩
        rw [hU_lt_one m hm, one_mul, partialDerivU_def, ite_eq_left htup_in_M,
          partialDerivU_def, ite_eq_left htup_in_m]
        rw [show prefixProdB d y j (Fin.init tup) * suffixSumA M N d y M j tup -
              recursionNum M N d y M *
                (prefixProdB d y j (Fin.init tup) * suffixSumA M N d y m j tup) =
            prefixProdB d y j (Fin.init tup) *
              (suffixSumA M N d y M j tup -
                recursionNum M N d y M * suffixSumA M N d y m j tup) by ring,
          abs_mul, abs_of_nonneg (prefixProdB_nonneg hy0 j _)]
        refine mul_le_mul_of_nonneg_left ?_ (prefixProdB_nonneg hy0 j _)
        by_cases hfeas : IsFeasibleAssign G U M N (takePrefixAssign β vs (j.1 + 1) tup)
        · rw [hAm_one j tup m hm hfeas, mul_one]
          have hA_le := suffixSumA_le_one hnd hvsβ hy M j tup
          have hA_ge := hAM_ge j tup hfeas
          rw [abs_le]
          constructor <;> linarith
        · by_cases hlast : j.1 + 1 = d
          · have hA1 : suffixSumA M N d y M j tup = 1 := by
              rw [← sufProd_succ_eq_suffixSumA]
              exact sufProd_eq_one_of_ge y (by omega) _ tup
            have hA2 : suffixSumA M N d y m j tup = 1 := by
              rw [← sufProd_succ_eq_suffixSumA]
              exact sufProd_eq_one_of_ge y (by omega) _ tup
            rw [hA1, hA2, mul_one, abs_le]
            constructor <;> linarith
          · have hlt_d : j.1 + 1 < d := lt_of_le_of_ne j.2 hlast
            have hA1 : suffixSumA M N d y M j tup = 0 := by
              rw [← sufProd_succ_eq_suffixSumA]
              exact sufProd_eq_zero_of_not_feasible hnd hvsβ hy hlt_d _ hfeas
            have hA2 : suffixSumA M N d y m j tup = 0 := by
              rw [← sufProd_succ_eq_suffixSumA]
              exact sufProd_eq_zero_of_not_feasible hnd hvsβ hy hlt_d _ hfeas
            rw [hA1, hA2, mul_zero, sub_zero, abs_zero]
            positivity
      have hj_sum : ∀ j : Fin d,
          ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
            |partialDerivF M N b d y M j tup| ≤
          ((A : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) +
            1 / (M : ℝ) + (j.1 : ℝ) / ((M : ℝ) + 1) +
            ((M : ℝ) - A) * ((j.1 : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
        intro j
        let S_M := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)
        let S_A := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
        have hSA_sub : S_A ⊆ S_M := fun tup htup ↦ by
          rw [Fintype.mem_piFinset] at htup ⊢
          exact fun i ↦ Finset.Icc_subset_Icc_right hAM (htup i)
        rw [← Finset.sum_sdiff hSA_sub]
        have htight_part : ∑ tup ∈ S_A, |partialDerivF M N b d y M j tup| ≤
            ((A : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
          have hpt : ∀ tup ∈ S_A, |partialDerivF M N b d y M j tup| ≤
              (1 / ((A : ℝ) + 1) ^ j.1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
            intro tup htup
            have htup_le : ∀ i, tup i ≤ A := fun i ↦
              (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp htup i)).2
            have htup_pred : ∀ i, tup i ≤ M - 1 := fun i ↦ by have := htup_le i; omega
            refine le_trans (hdiff_M j tup) ?_
            have hsum_m :
                ∑ m ∈ Finset.Icc 0 (M - 1),
                  |recursionNum M N d y m * partialDerivU M N d y M j tup -
                    recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                  (M : ℝ) * ((1 / ((A : ℝ) + 1) ^ j.1) * ((d : ℝ) / ((M : ℝ) + 1))) := by
              have hterm : ∀ m ∈ Finset.Icc 0 (M - 1),
                  |recursionNum M N d y m * partialDerivU M N d y M j tup -
                    recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                  (1 / ((A : ℝ) + 1) ^ j.1) * ((d : ℝ) / ((M : ℝ) + 1)) := by
                intro m hm
                have hmM : m < M := by have := (Finset.mem_Icc.mp hm).2; omega
                refine le_trans (hdiff_in_SM j tup m hmM htup_pred) ?_
                exact mul_le_mul_of_nonneg_right
                  (prefixProdB_le hα1 hnd hvsβ hy j _) (by positivity)
              refine le_trans (Finset.sum_le_sum hterm) ?_
              rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
                Nat.sub_add_cancel (by omega : 1 ≤ M)]
            refine le_trans (mul_le_mul_of_nonneg_left hsum_m (by positivity)) (le_of_eq ?_)
            field_simp [hMpos.ne', hM1pos.ne']
          refine le_trans (Finset.sum_le_sum hpt) ?_
          have hcard_SA : (S_A.card : ℝ) = ((A : ℝ) + 1) ^ (j.1 + 1) := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Nat.card_Icc, Nat.sub_zero]; push_cast; rfl
          rw [Finset.sum_const, nsmul_eq_mul, hcard_SA]
          apply le_of_eq
          have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
          rw [pow_succ']
          field_simp [hApos.ne', hMpos.ne', hM1pos.ne']
        have hloose_part : ∑ tup ∈ S_M \ S_A, |partialDerivF M N b d y M j tup| ≤
            1 / (M : ℝ) + (j.1 : ℝ) / ((M : ℝ) + 1) +
            ((M : ℝ) - A) * ((j.1 : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
          let B_last : (Fin (j.1 + 1) → ℕ) → ℝ := fun tup ↦
            if tup (Fin.last j.1) = M then prefixProdB d y j (Fin.init tup) / (M : ℝ) else 0
          let B_early : (Fin (j.1 + 1) → ℕ) → ℝ := fun tup ↦
            if tup (Fin.last j.1) < M ∧ ∃ r : Fin j.1, Fin.init tup r = M
            then prefixProdB d y j (Fin.init tup) / (M : ℝ) else 0
          let B_inner : (Fin (j.1 + 1) → ℕ) → ℝ := fun tup ↦
            if ∀ i, tup i ≤ M - 1
            then prefixProdB d y j (Fin.init tup) * ((d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1))) else 0
          have hpt_loose : ∀ tup ∈ S_M \ S_A,
              |partialDerivF M N b d y M j tup| ≤ B_last tup + B_early tup + B_inner tup := by
            intro tup htup
            have htup_M : ∀ i, tup i ≤ M := fun i ↦
              (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp htup).1 i)).2
            have h0_Bl : 0 ≤ B_last tup := by
              dsimp only [B_last]
              split_ifs
              · exact div_nonneg (prefixProdB_nonneg hy0 j _) hMpos.le
              · exact le_rfl
            have h0_Be : 0 ≤ B_early tup := by
              dsimp only [B_early]
              split_ifs
              · exact div_nonneg (prefixProdB_nonneg hy0 j _) hMpos.le
              · exact le_rfl
            have h0_Bi : 0 ≤ B_inner tup := by
              dsimp only [B_inner]
              split_ifs
              · exact mul_nonneg (prefixProdB_nonneg hy0 j _) (by positivity)
              · exact le_rfl
            by_cases hlast : tup (Fin.last j.1) = M
            · have hBl_eq : B_last tup = prefixProdB d y j (Fin.init tup) / (M : ℝ) := by
                simp [B_last, hlast]
              have hle_Bl : |partialDerivF M N b d y M j tup| ≤ B_last tup := by
                rw [hBl_eq]
                refine le_trans (hdiff_M j tup) ?_
                have hsum_m :
                    ∑ m ∈ Finset.Icc 0 (M - 1),
                      |recursionNum M N d y m * partialDerivU M N d y M j tup -
                        recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                      (M : ℝ) * prefixProdB d y j (Fin.init tup) := by
                  have hterm : ∀ m ∈ Finset.Icc 0 (M - 1),
                      |recursionNum M N d y m * partialDerivU M N d y M j tup -
                        recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                      prefixProdB d y j (Fin.init tup) := by
                    intro m hm
                    have hmM : m < M := by have := (Finset.mem_Icc.mp hm).2; omega
                    have hdUM0 : partialDerivU M N d y M j tup = 0 := by
                      rw [partialDerivU_def]
                      split_ifs with hmem
                      · exfalso
                        have := hmem (Fin.last j.1)
                        rw [hrange_M, Finset.mem_Icc] at this
                        omega
                      · rfl
                    rw [hdUM0, mul_zero, zero_sub, abs_neg, abs_mul,
                      abs_of_nonneg (recursionNum_nonneg hy0 M)]
                    have hdUm_le : |partialDerivU M N d y m j tup| ≤
                        prefixProdB d y j (Fin.init tup) := by
                      rw [partialDerivU_def]
                      split_ifs
                      · rw [abs_of_nonneg (mul_nonneg (prefixProdB_nonneg hy0 j _)
                          (suffixSumA_nonneg hy0 m j tup))]
                        exact mul_le_of_le_one_right (prefixProdB_nonneg hy0 j _)
                          (suffixSumA_le_one hnd hvsβ hy m j tup)
                      · rw [abs_zero]; exact prefixProdB_nonneg hy0 j _
                    exact le_trans (mul_le_mul hUM_le hdUm_le (abs_nonneg _) zero_le_one)
                      (by rw [one_mul])
                  refine le_trans (Finset.sum_le_sum hterm) ?_
                  rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
                    Nat.sub_add_cancel (by omega : 1 ≤ M)]
                refine le_trans (mul_le_mul_of_nonneg_left hsum_m (by positivity)) (le_of_eq ?_)
                field_simp [hMpos.ne']
              linarith
            · have hlast_lt : tup (Fin.last j.1) < M := lt_of_le_of_ne (htup_M _) hlast
              by_cases hearly : ∃ r : Fin j.1, Fin.init tup r = M
              · have hBe_eq : B_early tup = prefixProdB d y j (Fin.init tup) / (M : ℝ) := by
                  simp [B_early, hlast_lt, hearly]
                have hle_Be : |partialDerivF M N b d y M j tup| ≤ B_early tup := by
                  rw [hBe_eq]
                  refine le_trans (hdiff_M j tup) ?_
                  have hsum_m :
                      ∑ m ∈ Finset.Icc 0 (M - 1),
                        |recursionNum M N d y m * partialDerivU M N d y M j tup -
                          recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                        (M : ℝ) * prefixProdB d y j (Fin.init tup) := by
                    have hterm : ∀ m ∈ Finset.Icc 0 (M - 1),
                        |recursionNum M N d y m * partialDerivU M N d y M j tup -
                          recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                        prefixProdB d y j (Fin.init tup) := by
                      intro m _
                      obtain ⟨r, hr⟩ := hearly
                      have hdUM0 : partialDerivU M N d y M j tup = 0 := by
                        rw [partialDerivU_def]
                        split_ifs with hmem
                        · exfalso
                          have hlt := (Finset.mem_Icc.mp (hrange_M ▸ hmem r.castSucc)).2
                          change tup r.castSucc = M at hr
                          omega
                        · rfl
                      rw [hdUM0, mul_zero, zero_sub, abs_neg, abs_mul,
                        abs_of_nonneg (recursionNum_nonneg hy0 M)]
                      have hdUm_le : |partialDerivU M N d y m j tup| ≤
                          prefixProdB d y j (Fin.init tup) := by
                        rw [partialDerivU_def]
                        split_ifs
                        · rw [abs_of_nonneg (mul_nonneg (prefixProdB_nonneg hy0 j _)
                            (suffixSumA_nonneg hy0 m j tup))]
                          exact mul_le_of_le_one_right (prefixProdB_nonneg hy0 j _)
                            (suffixSumA_le_one hnd hvsβ hy m j tup)
                        · rw [abs_zero]; exact prefixProdB_nonneg hy0 j _
                      exact le_trans (mul_le_mul hUM_le hdUm_le (abs_nonneg _) zero_le_one)
                        (by rw [one_mul])
                    refine le_trans (Finset.sum_le_sum hterm) ?_
                    rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
                      Nat.sub_add_cancel (by omega : 1 ≤ M)]
                  refine le_trans (mul_le_mul_of_nonneg_left hsum_m (by positivity)) (le_of_eq ?_)
                  field_simp [hMpos.ne']
                linarith
              · push Not at hearly
                have hall_pred : ∀ i, tup i ≤ M - 1 := fun i ↦ by
                  refine Fin.lastCases ?_ (fun r ↦ ?_) i
                  · omega
                  · have hle := htup_M r.castSucc
                    have hne := hearly r
                    change tup r.castSucc ≠ M at hne
                    omega
                have hBi_eq : B_inner tup =
                    prefixProdB d y j (Fin.init tup) * ((d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1))) := by
                  simp [B_inner, hall_pred]
                have hle_Bi : |partialDerivF M N b d y M j tup| ≤ B_inner tup := by
                  rw [hBi_eq]
                  refine le_trans (hdiff_M j tup) ?_
                  have hsum_m :
                      ∑ m ∈ Finset.Icc 0 (M - 1),
                        |recursionNum M N d y m * partialDerivU M N d y M j tup -
                          recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                        (M : ℝ) *
                          (prefixProdB d y j (Fin.init tup) * ((d : ℝ) / ((M : ℝ) + 1))) := by
                    have hterm : ∀ m ∈ Finset.Icc 0 (M - 1),
                        |recursionNum M N d y m * partialDerivU M N d y M j tup -
                          recursionNum M N d y M * partialDerivU M N d y m j tup| ≤
                        prefixProdB d y j (Fin.init tup) * ((d : ℝ) / ((M : ℝ) + 1)) := by
                      intro m hm
                      have hmM : m < M := by have := (Finset.mem_Icc.mp hm).2; omega
                      exact hdiff_in_SM j tup m hmM hall_pred
                    refine le_trans (Finset.sum_le_sum hterm) ?_
                    rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
                      Nat.sub_add_cancel (by omega : 1 ≤ M)]
                  refine le_trans (mul_le_mul_of_nonneg_left hsum_m (by positivity)) (le_of_eq ?_)
                  field_simp [hMpos.ne', hM1pos.ne']
                linarith
          have hsum_le := Finset.sum_le_sum hpt_loose
          simp_rw [Finset.sum_add_distrib] at hsum_le
          have hBl_sum : ∑ tup ∈ S_M \ S_A, B_last tup ≤ 1 / (M : ℝ) := by
            have hsub_SM : ∑ tup ∈ S_M \ S_A, B_last tup ≤ ∑ tup ∈ S_M, B_last tup :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun tup _ _ ↦ by
                dsimp only [B_last]
                split_ifs
                · exact div_nonneg (prefixProdB_nonneg hy0 j _) hMpos.le
                · exact le_rfl
            refine le_trans hsub_SM ?_
            rw [piFinset_snoc_sum j.1 (Finset.Icc 0 M)]
            have hinner : ∀ p ∈ Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 M),
                ∑ x ∈ Finset.Icc 0 M, B_last (Fin.snoc p x) =
                  prefixProdB d y j p / (M : ℝ) := by
              intro p _
              have hIcc_split : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hM_notin : M ∉ Finset.Icc 0 (M - 1) := by
                simp only [Finset.mem_Icc]; omega
              rw [hIcc_split, Finset.sum_insert hM_notin]
              have hM_val : B_last (Fin.snoc p M) = prefixProdB d y j p / (M : ℝ) := by
                have hinit : Fin.init (Fin.snoc p M : Fin (j.1 + 1) → ℕ) = p := by
                  funext i; simp only [Fin.init, Fin.snoc_castSucc]
                simp [B_last, Fin.snoc_last, hinit]
              have hrest_zero : ∑ x ∈ Finset.Icc 0 (M - 1), B_last (Fin.snoc p x) = 0 := by
                refine Finset.sum_eq_zero fun x hx ↦ ?_
                have hxM : x ≠ M := by have := (Finset.mem_Icc.mp hx).2; omega
                simp [B_last, Fin.snoc_last, hxM]
              rw [hM_val, hrest_zero, add_zero]
            rw [Finset.sum_congr rfl (fun p hp ↦ hinner p hp), ← Finset.sum_div,
              sum_prefixProdB_eq_one hβ hy j]
          have hBe_sum : ∑ tup ∈ S_M \ S_A, B_early tup ≤ (j.1 : ℝ) / ((M : ℝ) + 1) := by
            have hsub_SM : ∑ tup ∈ S_M \ S_A, B_early tup ≤ ∑ tup ∈ S_M, B_early tup :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun tup _ _ ↦ by
                dsimp only [B_early]
                split_ifs
                · exact div_nonneg (prefixProdB_nonneg hy0 j _) hMpos.le
                · exact le_rfl
            refine le_trans hsub_SM ?_
            rw [piFinset_snoc_sum j.1 (Finset.Icc 0 M)]
            let P_M := Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 M)
            let P_pred := Fintype.piFinset (fun _ : Fin j.1 ↦ Finset.Icc 0 (M - 1))
            have hinner : ∀ p ∈ P_M,
                ∑ x ∈ Finset.Icc 0 M, B_early (Fin.snoc p x) =
                  if p ∈ P_M \ P_pred then prefixProdB d y j p else 0 := by
              intro p hp
              have hinit : ∀ x, Fin.init (Fin.snoc p x : Fin (j.1 + 1) → ℕ) = p := fun x ↦ by
                funext i; simp only [Fin.init, Fin.snoc_castSucc]
              have hex_iff : (∃ r : Fin j.1, p r = M) ↔ p ∈ P_M \ P_pred := by
                rw [Finset.mem_sdiff, and_iff_right hp, Fintype.mem_piFinset]
                push Not
                constructor
                · rintro ⟨r, hr⟩
                  exact ⟨r, fun hmem ↦ by have := (Finset.mem_Icc.mp hmem).2; omega⟩
                · rintro ⟨r, hr⟩
                  have hle := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp r)).2
                  rw [Finset.mem_Icc] at hr
                  exact ⟨r, by omega⟩
              by_cases hp_diff : p ∈ P_M \ P_pred
              · simp only [hp_diff, ↓reduceIte]
                have hex := hex_iff.mpr hp_diff
                have hIcc_split : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hM_notin : M ∉ Finset.Icc 0 (M - 1) := by
                  simp only [Finset.mem_Icc]; omega
                rw [hIcc_split, Finset.sum_insert hM_notin]
                have hM0 : B_early (Fin.snoc p M) = 0 := by
                  simp [B_early, Fin.snoc_last]
                have hrest : ∑ x ∈ Finset.Icc 0 (M - 1), B_early (Fin.snoc p x) =
                    prefixProdB d y j p := by
                  have hterm : ∀ x ∈ Finset.Icc 0 (M - 1),
                      B_early (Fin.snoc p x) = prefixProdB d y j p / (M : ℝ) := fun x hx ↦ by
                    have hxlt : x < M := by have := (Finset.mem_Icc.mp hx).2; omega
                    simp [B_early, Fin.snoc_last, hinit x, hxlt, hex]
                  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.sub_zero,
                    nsmul_eq_mul, Nat.sub_add_cancel (by omega : 1 ≤ M)]
                  field_simp [hMpos.ne']
                rw [hM0, zero_add, hrest]
              · simp only [hp_diff, ↓reduceIte]
                have hnex : ¬ ∃ r : Fin j.1, p r = M := fun hc ↦ hp_diff (hex_iff.mp hc)
                refine Finset.sum_eq_zero fun x _ ↦ ?_
                simp [B_early, hinit x, hnex]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
            have hfilt : P_M.filter (fun p ↦ p ∈ P_M \ P_pred) = P_M \ P_pred := by
              ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
            rw [hfilt]
            exact sum_prefixProdB_Icc_sdiff_pred_le hβ hy (by omega) j
          have hBi_sum : ∑ tup ∈ S_M \ S_A, B_inner tup ≤
              ((M : ℝ) - A) * ((j.1 : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
            have hle : ∑ tup ∈ S_M \ S_A, B_inner tup ≤
                ∑ tup ∈ S_M \ S_A,
                  prefixProdB d y j (Fin.init tup) * ((d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun tup _ ↦ ?_
              dsimp only [B_inner]
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (prefixProdB_nonneg hy0 j _) (by positivity)
            refine le_trans hle ?_
            rw [← Finset.sum_mul]
            have houter := sum_prefixProdB_outer_sdiff_le hα0 hα1 hβ hy j
            have hmul := mul_le_mul_of_nonneg_right houter
              (by positivity : 0 ≤ (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)))
            refine le_trans hmul (le_of_eq ?_)
            ring
          linarith
        linarith
      rw [gradL1Norm_def]
      refine le_trans (Finset.sum_le_sum fun j _ ↦ hj_sum j) ?_
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ j : Fin d, ((A : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) =
          ((A : ℝ) + 1) * (d : ℝ) ^ 2 / ((M : ℝ) * ((M : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have h2 : ∑ _j : Fin d, 1 / (M : ℝ) = (d : ℝ) / (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have h3 : ∑ j : Fin d, (j.1 : ℝ) / ((M : ℝ) + 1) =
          (d : ℝ) * ((d : ℝ) - 1) / 2 / ((M : ℝ) + 1) := by
        rw [← Finset.sum_div, sum_fin_cast d]
      have h4 : ∑ j : Fin d,
            ((M : ℝ) - A) * ((j.1 : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) =
          ((M : ℝ) - A) * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) / 2) /
            ((M : ℝ) * ((M : ℝ) + 1)) := by
        have hrew : ∀ j : Fin d,
            ((M : ℝ) - A) * ((j.1 : ℝ) + 1) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) =
              ((M : ℝ) - A) * (d : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) * ((j.1 : ℝ) + 1) := fun j ↦ by
          ring
        rw [Finset.sum_congr rfl (fun j _ ↦ hrew j), ← Finset.mul_sum, sum_fin_succ_cast d]
        ring
      rw [h1, h2, h3, h4]

end SharpBoundaryBound

/-! ### 3. Uniform Contraction Constant `< 1` for All `N ≥ 2` -/

section UniformContraction

private lemma two_fifths_lt_alphaThreshold {Δ : ℕ} (hΔ : 0 < Δ) :
    (2 / 5 : ℝ) < alphaThreshold Δ := by
  have hT := alphaThreshold_mem_Ioo hΔ
  have h1 : (1 : ℝ) < corrDecayFactor 1 (2 / 5 : ℝ) := by
    rw [corrDecayFactor_def]; norm_num
  have hmono := corrDecayFactor_mono_degree (Nat.succ_le_of_lt hΔ)
    (show (0 : ℝ) < 2 / 5 by norm_num) (show (2 / 5 : ℝ) ≤ 1 / 2 by norm_num)
  have hgt : 1 < corrDecayFactor Δ (2 / 5 : ℝ) := lt_of_lt_of_le h1 hmono
  have hanti := strictAntiOn_corrDecayFactor hΔ
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := corrDecayFactor_alphaThreshold hΔ
    linarith [heq ▸ this]
  · have h25Ioc : (2 / 5 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hTIoc : alphaThreshold Δ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hT.1], hT.2.le⟩
    have hlt_val := hanti hTIoc h25Ioc hlt
    rw [corrDecayFactor_alphaThreshold hΔ] at hlt_val
    linarith

private lemma two_mul_sq_mul_lt_one_of_gt {Δ : ℕ} (hΔ : 0 < Δ) {α : ℝ}
    (hα : alphaThreshold Δ < α) (hα1 : α ≤ 1 / 2) :
    2 * (Δ : ℝ) ^ 2 * (1 - α) * (1 - 2 * α) / α ^ 2 < 1 := by
  have hα0 : 0 < α := lt_trans (alphaThreshold_pos hΔ) hα
  have hcf := corrDecayFactor_lt_one_of_gt hα hα1
  have hr : (1 - α) / α = 1 + (1 - 2 * α) / α := by field_simp [hα0.ne']; ring
  have hδ0 : 0 ≤ (1 - 2 * α) / α := div_nonneg (by linarith) hα0.le
  have hbern : (Δ : ℝ) * ((1 - 2 * α) / α) ≤ ((1 - α) / α) ^ Δ - 1 := by
    rw [hr]
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (1 - 2 * α) / α) Δ
    linarith
  have hcf_ge : 2 * (Δ : ℝ) ^ 2 * (1 - α) * (1 - 2 * α) / α ^ 2 ≤ corrDecayFactor Δ α := by
    rw [corrDecayFactor_def]
    have hα_sub : 0 ≤ 1 - α := by linarith
    have hfac0 : 0 ≤ 2 * (Δ : ℝ) * (1 - α) / α := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbern hfac0
    refine le_trans (le_of_eq ?_) hmul
    ring
  exact lt_of_le_of_lt hcf_ge hcf

private lemma poly_bound_c2_lt_one {Δ : ℕ} (hΔ : 0 < Δ) {α : ℝ}
    (hα : alphaThreshold Δ < α) (hα1 : α ≤ 1 / 2) :
    3 * (3 - 2 * α) * (1 - 2 * α) * ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) < 1 := by
  by_cases hα_eq : α = 1 / 2
  · subst hα_eq; norm_num
  have hα_lt : α < 1 / 2 := lt_of_le_of_ne hα1 hα_eq
  have hα0 : 0 < α := lt_trans (alphaThreshold_pos hΔ) hα
  have hcf := corrDecayFactor_lt_one_of_gt hα hα1
  rcases Nat.lt_trichotomy Δ 2 with hD1 | rfl | hD3
  · have hD : Δ = 1 := by omega
    subst hD
    rw [corrDecayFactor_def] at hcf
    have hcf' : 2 * (1 - α) * (1 - 2 * α) < α ^ 2 := by
      have heq : 2 * ((1 : ℕ) : ℝ) * (1 - α) / α * (((1 - α) / α) ^ 1 - 1) =
          2 * (1 - α) * (1 - 2 * α) / α ^ 2 := by
        field_simp [hα0.ne']; ring
      rw [heq, div_lt_one (pow_pos hα0 2)] at hcf
      exact hcf
    nlinarith
  · rw [corrDecayFactor_def] at hcf
    let x : ℝ := 1 - 2 * α
    have hx0 : 0 < x := by dsimp only [x]; linarith
    have hx1 : x < 1 := by dsimp only [x]; linarith
    have hx_sub : 0 < 1 - x := by linarith
    have hcf' : 16 * x * (1 + x) < (1 - x) ^ 3 := by
      have hα_eq' : α = (1 - x) / 2 := by dsimp only [x]; ring
      have heq : 2 * ((2 : ℕ) : ℝ) * (1 - α) / α * (((1 - α) / α) ^ 2 - 1) =
          16 * x * (1 + x) / (1 - x) ^ 3 := by
        rw [hα_eq']; field_simp [hx_sub.ne']; ring
      rw [heq, div_lt_one (pow_pos hx_sub 3)] at hcf
      exact hcf
    have hpoly : 3 * (3 - 2 * α) * (1 - 2 * α) *
        (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) / 2) = 18 * x + 9 * x ^ 2 := by
      dsimp only [x]; norm_num; ring
    rw [hpoly]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
    nlinarith
  · have h2d := two_mul_sq_mul_lt_one_of_gt hΔ hα hα1
    have hα_sub : 0 < 1 - α := by linarith
    have h12_lt : 1 - 2 * α < α ^ 2 / (2 * (Δ : ℝ) ^ 2 * (1 - α)) := by
      rw [lt_div_iff₀ (by positivity)]
      have heq : (1 - 2 * α) * (2 * (Δ : ℝ) ^ 2 * (1 - α)) / α ^ 2 =
          2 * (Δ : ℝ) ^ 2 * (1 - α) * (1 - 2 * α) / α ^ 2 := by ring
      rw [← div_lt_one (pow_pos hα0 2), heq]
      exact h2d
    have h32_pos : 0 < 3 * (3 - 2 * α) * ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) := by
      have : (0 : ℝ) < 3 - 2 * α := by linarith
      positivity
    have hstep1 : 3 * (3 - 2 * α) * (1 - 2 * α) * ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) <
        3 * (3 - 2 * α) * (α ^ 2 / (2 * (Δ : ℝ) ^ 2 * (1 - α))) *
          ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) := by
      have := mul_lt_mul_of_pos_left h12_lt h32_pos
      linarith
    have hfactor : 3 * (3 - 2 * α) * (α ^ 2 / (2 * (Δ : ℝ) ^ 2 * (1 - α))) *
          ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) =
        (3 / 4 * (((Δ : ℝ) + 1) / Δ)) * ((3 - 2 * α) * α ^ 2 / (1 - α)) := by
      have hΔne : (Δ : ℝ) ≠ 0 := by positivity
      field_simp [hΔne, hα_sub.ne']
      ring
    have hΔ_part : 3 / 4 * (((Δ : ℝ) + 1) / Δ) ≤ 1 := by
      have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hD3
      rw [mul_div_assoc', div_le_one (by positivity)]
      linarith
    have hα_part : (3 - 2 * α) * α ^ 2 / (1 - α) ≤ 1 := by
      rw [div_le_one hα_sub]
      have hquad : 0 ≤ 1 + α - α ^ 2 := by nlinarith
      have hprod : 0 ≤ (1 - 2 * α) * (1 + α - α ^ 2) :=
        mul_nonneg (by linarith) hquad
      linarith
    have hα_part_nn : 0 ≤ (3 - 2 * α) * α ^ 2 / (1 - α) := by
      have : (0 : ℝ) ≤ 3 - 2 * α := by linarith
      positivity
    exact lt_of_lt_of_le (hfactor ▸ hstep1)
      (le_trans (mul_le_mul_of_nonneg_right hΔ_part hα_part_nn) (by linarith))

private lemma one_le_three_sq_mul_sub {α : ℝ} (h25 : (2 / 5 : ℝ) ≤ α) (hα1 : α ≤ 1 / 2) :
    1 ≤ 3 * α ^ 2 * (3 - 2 * α) := by
  nlinarith [sq_nonneg (α - 2 / 5)]

private lemma ratio_factor_nonincreasing_aux {α : ℝ} (h25 : (2 / 5 : ℝ) ≤ α) (hα1 : α ≤ 1 / 2)
    {N : ℕ} (hN2 : 2 / (1 - 2 * α) ≤ (N : ℝ)) (hα_lt : α < 1 / 2) :
    ((N : ℝ) + 1) / (α * (N : ℝ) + 1) * (((1 - 2 * α) * (N : ℝ) + 1) / (α * (N : ℝ) + 1)) ≤
      3 * (3 - 2 * α) * (1 - 2 * α) := by
  have h12_pos : 0 < 1 - 2 * α := by linarith
  have hdenom_pos : 0 < α * (N : ℝ) + 1 := by
    have hα0 : 0 ≤ α := by linarith
    positivity
  rw [div_mul_div_comm, ← sq, div_le_iff₀ (pow_pos hdenom_pos 2)]
  have ht_nn : 0 ≤ (1 - 2 * α) * (N : ℝ) - 2 := by
    have h2le : 2 ≤ (1 - 2 * α) * (N : ℝ) :=
      mul_comm (N : ℝ) (1 - 2 * α) ▸ (div_le_iff₀ h12_pos).mp hN2
    linarith
  have hA_nn : 0 ≤ 3 * α ^ 2 * (3 - 2 * α) - 1 := sub_nonneg.mpr (one_le_three_sq_mul_sub h25 hα1)
  have hB_eq : -6 * α ^ 2 + 10 * α - 3 =
      6 * ((α - 2 / 5) * (1 / 2 - α)) + (23 / 5 * α - 9 / 5) := by ring
  have hB_nn : 0 ≤ -6 * α ^ 2 + 10 * α - 3 := by
    have hprod : 0 ≤ (α - 2 / 5) * (1 / 2 - α) := mul_nonneg (by linarith) (by linarith)
    linarith only [hB_eq, hprod, h25]
  have hrhs_nn : 0 ≤ (3 * α ^ 2 * (3 - 2 * α) - 1) * ((1 - 2 * α) * (N : ℝ) - 2) ^ 2 +
      2 * (-6 * α ^ 2 + 10 * α - 3) * ((1 - 2 * α) * (N : ℝ) - 2) :=
    add_nonneg (mul_nonneg hA_nn (sq_nonneg _)) (mul_nonneg (by linarith) ht_nn)
  have hid : (1 - 2 * α) * (3 * (3 - 2 * α) * (1 - 2 * α) * (α * (N : ℝ) + 1) ^ 2 -
      ((N : ℝ) + 1) * ((1 - 2 * α) * (N : ℝ) + 1)) =
      (3 * α ^ 2 * (3 - 2 * α) - 1) * ((1 - 2 * α) * (N : ℝ) - 2) ^ 2 +
      2 * (-6 * α ^ 2 + 10 * α - 3) * ((1 - 2 * α) * (N : ℝ) - 2) := by
    ring
  rw [← hid] at hrhs_nn
  have hdiff_nn := nonneg_of_mul_nonneg_right hrhs_nn h12_pos
  linarith only [hdiff_nn]

/-- For any `Δ : ℕ` and `α ∈ (alphaThreshold Δ, 1 / 2]`, there exists a uniform constant
`c ∈ [0, 1)` bounding `gradL1Norm (allowedUpper α N) N b vs.length y n` for **every** `N ≥ 2`
and every vertex with `vs.length ≤ Δ`. -/
theorem exists_uniform_gradL1Norm_lt (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α)
    (hα1 : α ≤ 1 / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
        {N b : ℕ}, 2 ≤ N → b ≤ allowedUpper α N → {β : V → Option ℕ} →
        IsFeasibleAssign G U (allowedUpper α N) N β →
        ∀ {vs : List V}, vs.Nodup → (∀ u ∈ vs, β u = none) → vs.length ≤ Δ →
        ∀ {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ},
          IsFeasibleMarginalDist G U α N β vs y → IsPrefixAlphaInvariant α N y →
          ∀ {n : ℕ}, n ≤ min (allowedUpper α N) (N - b) →
            gradL1Norm (allowedUpper α N) N b vs.length y n ≤ c := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro V _ G U N b hN hb β hβ vs hnd hvsβ hvs_len y hy hy_inv n hn
    have h0 : vs.length = 0 := Nat.eq_zero_of_le_zero hvs_len
    rw [gradL1Norm_def]
    exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega))
  have hΔpos : 0 < Δ := Nat.pos_of_ne_zero hΔ
  have h25 : (2 / 5 : ℝ) < α := lt_trans (two_fifths_lt_alphaThreshold hΔpos) hα
  have hα0 : 0 ≤ α := by linarith
  have h1α : 0 < 1 - α := by linarith
  let c₂ : ℝ := 3 * (3 - 2 * α) * (1 - 2 * α) * ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2)
  have hc₂_nn : 0 ≤ c₂ := by
    have : 0 ≤ 3 - 2 * α := by linarith
    have : 0 ≤ 1 - 2 * α := by linarith
    positivity
  have hc₂_lt : c₂ < 1 := poly_bound_c2_lt_one hΔpos hα hα1
  let c : ℝ := max (31 / 32 : ℝ) c₂
  refine ⟨c, le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) hc₂_lt, ?_⟩
  intro V _ G U N b hN hb β hβ vs hnd hvsβ hvs_len y hy hy_inv n hn
  let M := allowedUpper α N
  let A := alphaFloor α N
  let d := vs.length
  rcases lt_trichotomy (2 * M) N with hlt | heq | hgt
  · rw [gradL1Norm_eq_zero_of_two_mul_le hb hlt.le y (hn.trans (min_le_left _ _))]
    exact le_trans (by norm_num) (le_max_left _ _)
  · rw [gradL1Norm_eq_zero_of_two_mul_le hb heq.le y (hn.trans (min_le_left _ _))]
    exact le_trans (by norm_num) (le_max_left _ _)
  · rcases eq_or_lt_of_le (show N + 1 ≤ 2 * M from hgt) with h2M1 | h2M2
    · have h2M_eq : 2 * M = N + 1 := h2M1.symm
      have h12_pos : 0 < 1 - 2 * α := by
        have hMle : (M : ℝ) ≤ (1 - α) * (N : ℝ) := by
          dsimp [M]; rw [allowedUpper_def]
          exact Nat.floor_le (mul_nonneg h1α.le (Nat.cast_nonneg N))
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hlt : (N : ℝ) < 2 * (1 - α) * (N : ℝ) := by
          have : (N : ℝ) + 1 = 2 * (M : ℝ) := by exact_mod_cast h2M_eq.symm
          linarith
        nlinarith only [hlt, hNpos]
      have hα_lt : α < 1 / 2 := by linarith
      have hM_lower_real : (1 - α) / (1 - 2 * α) ≤ (M : ℝ) := by
        have hMle : (M : ℝ) ≤ (1 - α) * (N : ℝ) := by
          dsimp [M]; rw [allowedUpper_def]
          exact Nat.floor_le (mul_nonneg h1α.le (Nat.cast_nonneg N))
        have hN_ge : 1 / (1 - 2 * α) ≤ (N : ℝ) := by
          rw [div_le_iff₀ h12_pos]
          have : (N : ℝ) + 1 = 2 * (M : ℝ) := by exact_mod_cast h2M_eq.symm
          linarith
        have hMeq : (M : ℝ) = ((N : ℝ) + 1) / 2 := by
          have : (N : ℝ) + 1 = 2 * (M : ℝ) := by exact_mod_cast h2M_eq.symm
          linarith
        rw [hMeq, div_le_div_iff₀ h12_pos zero_lt_two]
        rw [div_le_iff₀ h12_pos] at hN_ge
        linarith
      have hM_gt_2D2 : 2 * (Δ : ℝ) ^ 2 < (M : ℝ) := by
        have h2d := two_mul_sq_mul_lt_one_of_gt hΔpos hα hα1
        have h1 : 2 * (Δ : ℝ) ^ 2 < α ^ 2 / ((1 - α) * (1 - 2 * α)) := by
          rw [lt_div_iff₀ (mul_pos h1α h12_pos)]
          have heq : 2 * (Δ : ℝ) ^ 2 * ((1 - α) * (1 - 2 * α)) / α ^ 2 =
              2 * (Δ : ℝ) ^ 2 * (1 - α) * (1 - 2 * α) / α ^ 2 := by ring
          rw [← div_lt_one (pow_pos (by linarith : 0 < α) 2), heq]
          exact h2d
        have h2 : α ^ 2 / ((1 - α) * (1 - 2 * α)) ≤ (1 - α) / (1 - 2 * α) := by
          rw [div_le_div_iff₀ (mul_pos h1α h12_pos) h12_pos]
          have hα_sq : α ^ 2 ≤ (1 - α) ^ 2 := by nlinarith only [hα0, hα_lt]
          nlinarith only [hα_sq, h12_pos, h1α]
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hM_lower_real
      have hM_ge_nat : 2 * Δ ^ 2 + 1 ≤ M := by
        have : 2 * Δ ^ 2 < M := by exact_mod_cast hM_gt_2D2
        omega
      have hAR_le : (A : ℝ) ≤ α * (N : ℝ) := by
        dsimp [A]; rw [alphaFloor_def]
        exact Nat.floor_le (mul_nonneg hα0 (Nat.cast_nonneg N))
      have hMA_le2 : M - A ≤ 2 := by
        have h1 : N - 1 ≤ A + M := by
          by_cases hint : α * (N : ℝ) = (A : ℝ)
          · have hMeq : M = N - A := by
              rw [show M = allowedUpper α N from rfl, allowedUpper_def]
              have hAN : A ≤ N := by
                have : (A : ℝ) ≤ (N : ℝ) := by
                  nlinarith only [hAR_le, Nat.cast_nonneg (α := ℝ) N, hα1]
                exact_mod_cast this
              apply (Nat.floor_eq_iff (by
                have hANR : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAN
                linarith)).mpr
              rw [Nat.cast_sub hAN]
              constructor <;> linarith
            omega
          · have h := allowedUpper_add_alphaFloor_of_ne hα0 hα1 hint
            change A + M = N - 1 at h
            omega
        omega
      have hAM_le : A ≤ M := alphaFloor_le_allowedUpper hα1 N
      have hbound := gradL1Norm_le_of_two_mul_eq_add_one hα0 hα1 hN hb h2M_eq hβ hnd hvsβ
        hy hy_inv hn
      refine le_trans hbound (le_trans ?_ (le_max_left (31 / 32 : ℝ) c₂))
      split_ifs with hbM hnM
      · norm_num
      · have h3D_le_M : 3 * Δ ≤ M := by
          have h1 : (3 : ℝ) * Δ ≤ 2 * (Δ : ℝ) ^ 2 + 1 := by
            nlinarith only [show (1 : ℝ) ≤ Δ from by exact_mod_cast hΔpos]
          have : 3 * Δ ≤ 2 * Δ ^ 2 + 1 := by exact_mod_cast h1
          omega
        have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
        have hd_le : (d : ℝ) ≤ (M : ℝ) / 3 := by
          have : (d : ℝ) ≤ Δ := by exact_mod_cast hvs_len
          have : (3 * Δ : ℝ) ≤ M := by exact_mod_cast h3D_le_M
          linarith
        have hMpos : (0 : ℝ) < M := by linarith
        calc
          (d : ℝ) * ((M : ℝ) + 1) / (M : ℝ) ^ 2
              ≤ ((M : ℝ) / 3) * ((M : ℝ) + 1) / (M : ℝ) ^ 2 := by gcongr
          _ = ((M : ℝ) + 1) / (3 * (M : ℝ)) := by field_simp [hMpos.ne']
          _ ≤ 31 / 32 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
      · by_cases hd0 : d = 0
        · have hd0' : vs.length = 0 := hd0
          rw [hd0']; norm_num
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hA1_le_M : (A : ℝ) + 1 ≤ M := by
          have hA_lt_M : A < M := by
            have hNposR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
            have h2A : (2 * A : ℝ) < (N : ℝ) := by nlinarith only [hAR_le, hα_lt, hNposR]
            have h2AN : 2 * A < N := by exact_mod_cast h2A
            omega
          exact_mod_cast hA_lt_M
        have hMA_real : (M : ℝ) - A ≤ 2 := by
          have : ((M - A : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hMA_le2
          rwa [Nat.cast_sub hAM_le] at this
        have hd_real : (d : ℝ) ≤ Δ := by exact_mod_cast hvs_len
        have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          linarith
        have hΔ1_nn : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by linarith
        have ht1 : ((A : ℝ) + 1) * (d : ℝ) ^ 2 / ((M : ℝ) * ((M : ℝ) + 1)) ≤
            (Δ : ℝ) ^ 2 / ((M : ℝ) + 1) := by
          calc
            ((A : ℝ) + 1) * (d : ℝ) ^ 2 / ((M : ℝ) * ((M : ℝ) + 1))
                ≤ (M : ℝ) * (Δ : ℝ) ^ 2 / ((M : ℝ) * ((M : ℝ) + 1)) := by gcongr
            _ = (Δ : ℝ) ^ 2 / ((M : ℝ) + 1) := by field_simp [hMpos.ne', hM1pos.ne']
        have ht2 : (d : ℝ) / (M : ℝ) ≤ (Δ : ℝ) / (M : ℝ) := by gcongr
        have ht3 : (d : ℝ) * ((d : ℝ) - 1) / 2 / ((M : ℝ) + 1) ≤
            (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 / ((M : ℝ) + 1) := by gcongr
        have ht4 :
            ((M : ℝ) - A) * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) / 2) /
                ((M : ℝ) * ((M : ℝ) + 1)) ≤
              (Δ : ℝ) ^ 2 * ((Δ : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) := by
          have hMA_nn : 0 ≤ (M : ℝ) - A := by
            have : (A : ℝ) ≤ M := by exact_mod_cast hAM_le
            linarith
          calc
            ((M : ℝ) - A) * (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) / 2) /
                  ((M : ℝ) * ((M : ℝ) + 1))
                ≤ 2 * (Δ : ℝ) * ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) /
                    ((M : ℝ) * ((M : ℝ) + 1)) := by gcongr
            _ = (Δ : ℝ) ^ 2 * ((Δ : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) := by ring
        have hsum_Δ :
            (Δ : ℝ) ^ 2 / ((M : ℝ) + 1) + (Δ : ℝ) / (M : ℝ) +
              (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 / ((M : ℝ) + 1) +
              (Δ : ℝ) ^ 2 * ((Δ : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) ≤ 31 / 32 := by
          rcases Nat.lt_trichotomy Δ 2 with hD1 | rfl | hD3
          · have hD : Δ = 1 := by omega
            subst hD
            have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM_ge_nat
            have hsimp :
                ((1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) + 1) + ((1 : ℕ) : ℝ) / (M : ℝ) +
                  ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2 / ((M : ℝ) + 1) +
                  ((1 : ℕ) : ℝ) ^ 2 * (((1 : ℕ) : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) =
                (2 * (M : ℝ) + 3) / ((M : ℝ) * ((M : ℝ) + 1)) := by
              field_simp [hMpos.ne', hM1pos.ne']; norm_num; ring
            rw [hsimp, div_le_iff₀ (by positivity)]
            nlinarith only [hM3]
          · have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast hM_ge_nat
            have hsimp :
                ((2 : ℕ) : ℝ) ^ 2 / ((M : ℝ) + 1) + ((2 : ℕ) : ℝ) / (M : ℝ) +
                  ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 / ((M : ℝ) + 1) +
                  ((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) =
                (7 * (M : ℝ) + 14) / ((M : ℝ) * ((M : ℝ) + 1)) := by
              field_simp [hMpos.ne', hM1pos.ne']; norm_num; ring
            rw [hsimp, div_le_iff₀ (by positivity)]
            nlinarith only [hM9]
          · by_cases hD3_eq : Δ = 3
            · subst hD3_eq
              have hM19 : (19 : ℝ) ≤ M := by exact_mod_cast hM_ge_nat
              have hsimp :
                  ((3 : ℕ) : ℝ) ^ 2 / ((M : ℝ) + 1) + ((3 : ℕ) : ℝ) / (M : ℝ) +
                    ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / 2 / ((M : ℝ) + 1) +
                    ((3 : ℕ) : ℝ) ^ 2 * (((3 : ℕ) : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) =
                  (15 * (M : ℝ) + 39) / ((M : ℝ) * ((M : ℝ) + 1)) := by
                field_simp [hMpos.ne', hM1pos.ne']; norm_num; ring
              rw [hsimp, div_le_iff₀ (by positivity)]
              nlinarith only [hM19]
            · have hD4 : (4 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 4 ≤ Δ)
              have hM_ge_R : 2 * (Δ : ℝ) ^ 2 + 1 ≤ M := by exact_mod_cast hM_ge_nat
              have hp13 :
                  (Δ : ℝ) ^ 2 / ((M : ℝ) + 1) +
                    (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 / ((M : ℝ) + 1) ≤ 3 / 4 := by
                have hcomb :
                    (Δ : ℝ) ^ 2 / ((M : ℝ) + 1) +
                      (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 / ((M : ℝ) + 1) =
                    (3 * (Δ : ℝ) ^ 2 - Δ) / (2 * ((M : ℝ) + 1)) := by
                  field_simp [hM1pos.ne']; ring
                rw [hcomb, div_le_iff₀ (by positivity)]
                nlinarith only [hD4, hM_ge_R]
              have hp2 : (Δ : ℝ) / (M : ℝ) ≤ 1 / 8 := by
                rw [div_le_iff₀ hMpos]
                nlinarith only [hD4, hM_ge_R]
              have hp4 : (Δ : ℝ) ^ 2 * ((Δ : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1)) ≤ 5 / 64 := by
                rw [div_le_iff₀ (by positivity)]
                have hM_mul : (2 * (Δ : ℝ) ^ 2 + 1) * (2 * (Δ : ℝ) ^ 2 + 2) ≤
                    (M : ℝ) * ((M : ℝ) + 1) := by
                  have h0 : 0 ≤ 2 * (Δ : ℝ) ^ 2 + 1 := by positivity
                  nlinarith only [hM_ge_R, h0]
                have hpoly : 64 * (Δ : ℝ) ^ 2 * ((Δ : ℝ) + 1) ≤
                    5 * ((2 * (Δ : ℝ) ^ 2 + 1) * (2 * (Δ : ℝ) ^ 2 + 2)) := by
                  have h1 : 0 ≤ (Δ : ℝ) ^ 2 * (10 * (Δ : ℝ) ^ 2 - 32 * Δ - 17) := by
                    apply mul_nonneg (sq_nonneg _)
                    nlinarith only [hD4]
                  nlinarith only [h1]
                nlinarith only [hM_mul, hpoly]
              linarith
        linarith
    · refine le_trans
        (gradL1Norm_le_of_add_two_le_two_mul hα0 hα1 hb h2M2 hβ hnd hvsβ hy hy_inv
          (hn.trans (min_le_left _ _)))
        (le_trans ?_ (le_max_right (31 / 32 : ℝ) c₂))
      have h12_pos : 0 < 1 - 2 * α := by
        have hMle : (M : ℝ) ≤ (1 - α) * (N : ℝ) := by
          dsimp [M]; rw [allowedUpper_def]
          exact Nat.floor_le (mul_nonneg h1α.le (Nat.cast_nonneg N))
        have h2M2R : (N : ℝ) + 2 ≤ 2 * (M : ℝ) := by exact_mod_cast h2M2
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        nlinarith only [hMle, h2M2R, hNpos]
      have hα_lt : α < 1 / 2 := by linarith
      have h32_pos : 0 < 3 - 2 * α := by linarith
      have hN_ge : 2 / (1 - 2 * α) ≤ (N : ℝ) := by
        rw [div_le_iff₀ h12_pos]
        have hMle : (M : ℝ) ≤ (1 - α) * (N : ℝ) := by
          dsimp [M]; rw [allowedUpper_def]
          exact Nat.floor_le (mul_nonneg h1α.le (Nat.cast_nonneg N))
        have h2M2R : (N : ℝ) + 2 ≤ 2 * (M : ℝ) := by exact_mod_cast h2M2
        linarith
      have hAM_le : A ≤ M := alphaFloor_le_allowedUpper hα1 N
      have hMA_nn : (0 : ℝ) ≤ (M : ℝ) - A := by
        have : (A : ℝ) ≤ M := by exact_mod_cast hAM_le
        linarith
      have hratio_le :
          ((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - A) /
              ((if α * (N : ℝ) = (A : ℝ) then A + 1 else A + 2 : ℕ) : ℝ) ^ 2 ≤
            3 * (3 - 2 * α) * (1 - 2 * α) := by
        by_cases hint : α * (N : ℝ) = (A : ℝ)
        · simp only [hint, ↓reduceIte]
          have hAM_sum : A + M ≤ N := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
          have hsum_le : (A : ℝ) + (M : ℝ) + 2 ≤ (N : ℝ) + 2 := by
            have : (A : ℝ) + M ≤ N := by exact_mod_cast hAM_sum
            linarith
          have hMle : (M : ℝ) ≤ (1 - α) * (N : ℝ) := by
            dsimp [M]; rw [allowedUpper_def]
            exact Nat.floor_le (mul_nonneg h1α.le (Nat.cast_nonneg N))
          have hdiff_le : (M : ℝ) - A ≤ (1 - 2 * α) * (N : ℝ) := by linarith
          have hden_eq : ((A + 1 : ℕ) : ℝ) = α * (N : ℝ) + 1 := by push_cast; linarith
          rw [hden_eq]
          have hden_pos : 0 < α * (N : ℝ) + 1 := by positivity
          have h1 :
              ((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - A) / (α * (N : ℝ) + 1) ^ 2 ≤
                ((N : ℝ) + 2) * ((1 - 2 * α) * (N : ℝ)) / (α * (N : ℝ) + 1) ^ 2 := by
            gcongr
          have h2 :
              ((N : ℝ) + 2) * ((1 - 2 * α) * (N : ℝ)) / (α * (N : ℝ) + 1) ^ 2 ≤
                (1 - 2 * α) / α ^ 2 := by
            rw [div_le_div_iff₀ (pow_pos hden_pos 2) (pow_pos (by linarith : 0 < α) 2)]
            have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
            have hα_sub : 0 ≤ α * (1 - α) := mul_nonneg hα0 h1α.le
            have hpos : 0 ≤ (1 - 2 * α) * (2 * (α * (1 - α)) * (N : ℝ) + 1) :=
              mul_nonneg h12_pos.le (by nlinarith only [hα_sub, hN_nn])
            have hdiff : (1 - 2 * α) * (α * (N : ℝ) + 1) ^ 2 -
                ((N : ℝ) + 2) * ((1 - 2 * α) * (N : ℝ)) * α ^ 2 =
                (1 - 2 * α) * (2 * (α * (1 - α)) * (N : ℝ) + 1) := by ring
            linarith only [hdiff, hpos]
          have h3 : (1 - 2 * α) / α ^ 2 ≤ 3 * (3 - 2 * α) * (1 - 2 * α) := by
            rw [div_le_iff₀ (pow_pos (by linarith : 0 < α) 2)]
            have h13 := one_le_three_sq_mul_sub h25.le hα1
            nlinarith only [h13, h12_pos]
          exact le_trans h1 (le_trans h2 h3)
        · simp only [hint, ↓reduceIte]
          have hAM_eq := allowedUpper_add_alphaFloor_of_ne hα0 hα1 hint
          change A + M = N - 1 at hAM_eq
          have hN1 : 1 ≤ N := by omega
          have hsum_eq : (A : ℝ) + (M : ℝ) + 2 = (N : ℝ) + 1 := by
            have : (A : ℝ) + M = (N : ℝ) - 1 := by
              have : ((A + M : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hAM_eq
              rwa [Nat.cast_add, Nat.cast_sub hN1, Nat.cast_one] at this
            linarith
          have hMle : (M : ℝ) ≤ (1 - α) * (N : ℝ) := by
            dsimp [M]; rw [allowedUpper_def]
            exact Nat.floor_le (mul_nonneg h1α.le (Nat.cast_nonneg N))
          have hAlt : α * (N : ℝ) < (A : ℝ) + 1 := lt_alphaFloor_add_one α N
          have hdiff_le : (M : ℝ) - A ≤ (1 - 2 * α) * (N : ℝ) + 1 := by linarith
          have hden_ge : α * (N : ℝ) + 1 ≤ ((A + 2 : ℕ) : ℝ) := by push_cast; linarith
          have hden_pos : 0 < α * (N : ℝ) + 1 := by positivity
          have hnum1_nn : 0 ≤ (A : ℝ) + (M : ℝ) + 2 := by positivity
          have h1 :
              ((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - A) / ((A + 2 : ℕ) : ℝ) ^ 2 ≤
                ((N : ℝ) + 1) * ((1 - 2 * α) * (N : ℝ) + 1) / (α * (N : ℝ) + 1) ^ 2 := by
            rw [hsum_eq]
            gcongr
          have h2 :
              ((N : ℝ) + 1) * ((1 - 2 * α) * (N : ℝ) + 1) / (α * (N : ℝ) + 1) ^ 2 =
                ((N : ℝ) + 1) / (α * (N : ℝ) + 1) *
                  (((1 - 2 * α) * (N : ℝ) + 1) / (α * (N : ℝ) + 1)) := by
            rw [div_mul_div_comm, sq]
          have h3 := ratio_factor_nonincreasing_aux (by linarith) hα1 hN_ge hα_lt
          linarith
      have hd_le : (d : ℝ) ≤ Δ := by exact_mod_cast hvs_len
      have hd_poly : (d : ℝ) * ((d : ℝ) + 1) / 2 ≤ (Δ : ℝ) * ((Δ : ℝ) + 1) / 2 := by gcongr
      have hfac_nn :
          0 ≤ ((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - A) /
            ((if α * (N : ℝ) = (A : ℝ) then A + 1 else A + 2 : ℕ) : ℝ) ^ 2 := by
        positivity
      calc
        (((A : ℝ) + (M : ℝ) + 2) * ((M : ℝ) - A) /
            ((if α * (N : ℝ) = (A : ℝ) then A + 1 else A + 2 : ℕ) : ℝ) ^ 2) *
              ((d : ℝ) * ((d : ℝ) + 1) / 2)
            ≤ (3 * (3 - 2 * α) * (1 - 2 * α)) * ((Δ : ℝ) * ((Δ : ℝ) + 1) / 2) :=
              mul_le_mul hratio_le hd_poly (by positivity)
                (mul_nonneg (by positivity) h12_pos.le)
        _ = c₂ := by dsimp only [c₂]

end UniformContraction

end Papers.arxiv_2312_03906
