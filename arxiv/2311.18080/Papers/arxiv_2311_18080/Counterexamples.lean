module

/-
Source paper attribution (CC BY 4.0):
  Title: Variations on Keeler's Theorem
  Authors: Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Copyright (c) 2023 Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Source: https://arxiv.org/abs/2311.18080
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
    provided without warranties.
  Modifications: Adapted and formalized in Lean 4 for Formal Papers;
    no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2311_18080.ThreeMachineOptimality
public import Papers.arxiv_2311_18080.InfiniteMachine

/-!
# Source Discrepancy Counterexamples

This module collects concrete, shared-carrier counterexamples documenting every genuine typo or
omitted hypothesis in *Variations on Keeler's Theorem* (`arXiv:2311.18080`), paired with the
repaired theorems proved in `Basic.lean`, `ThreeMachineOptimality.lean`, and
`InfiniteMachine.lean`:

* `counterexample_no_other_normals`: Lemma 1.9 (`\label{no-other-normals}`, `keeler.tex` lines
  527–529) omits properness $H \neq S_n$ (`H ≠ ⊤`), witnessed by $H = S_5$ on `Fin 5` (repaired in
  `normal_subgroup_eq_alternating_or_top` and `normal_subgroup_eq_alternating`).
* `counterexample_optimal_odd_perm`: Theorem 1.3 (`\label{optimal}`, `keeler.tex` lines 471–475)
  writes $\sigma \in S_n$ instead of $\sigma \in A_n$, witnessed by $(0\; 1) \in S_2$ having no
  3-cycle factorization in $S_3$ (repaired in `optimal_three_machine` / `three_machine_optimal`).
* `counterexample_optimal_without_outsider`: Theorem 1.3 / Theorem 4.4 (`\label{3_machine_optimal}`)
  requires the rule that every 3-cycle step uses the outsider $x \in S_{n+1} \setminus S_n$,
  witnessed by $(0\; 1\; 2) \in A_3$ ($n = 3, r = 1$) being inverted in $1 < (3 + 1)/2 = 2$ step
  without the outsider.
* `counterexample_sumSn_disjoint_vs_factors`: Definition 4 (`\label{sumSn_def}`, `keeler.tex` lines
  994–1006) defines $C(\alpha)$ via the disjoint cycle decomposition of a single permutation
  (`permPhiCount`), whereas Lemma 4.2 (`\label{3_machine_count}`) and Lemma 4.5
  (`\label{3_C_count}`) count $\phi$-appearances across the 3-cycle factorization list
  (`factorPhiCount`).
* `counterexample_lemma_5_6_proof_sink`: in the proof display of Lemma 5.10 (`keeler.tex` line
  1303), writing terminal sink $a_n$ instead of $a_1$ violates both `ValidRetentiveAt` and the
  cycle equation $(a_1\; \dots\; a_n) = f_2 \circ f_1$ (repaired in
  `cycle_eq_retentive_comp_forgetful`).
* `counterexample_finitary_two_step_one`: in Theorem 1.4, Theorem 5.3, and Theorem 5.13
  (`keeler.tex` lines 478, 1195, 1409), the identity $\sigma = 1 \in S_{\mathrm{fin}}(X)$ cannot be
  written as $f_2 \circ f_1$ with $f_1$ forgetful, $f_2$ sink-valid retentive, and
  $\mathrm{dom}(f_1) \neq \mathrm{dom}(f_2)$ (repaired for $\sigma \neq 1$ in
  `finitary_inv_two_step`).
* `counterexample_eq_6_1_literal`: in Equation (6.1) (`keeler.tex` line 1425), the literal product
  $(3\; 1\; x_1)(2\; 3\; x_1)(1\; 2\; x_1)$ equals the identity $1$ rather than $(1\; 2\; 3)$
  (repaired in `example_eq_6_1_triangle_three_cycles`).
-/

public section

namespace Papers.arxiv_2311_18080

/-- Counterexample to the literal statement of Lemma 1.9 (`\label{no-other-normals}`, `keeler.tex`
lines 527–529): without assuming $H \neq S_n$ (`H ≠ ⊤`), the improper subgroup $H = \top = S_5$ is
normal and nontrivial in $S_5$ yet not equal to $A_5$. -/
theorem counterexample_no_other_normals :
    ¬ ∀ (H : Subgroup (Equiv.Perm (Fin 5))),
      H.Normal → Nontrivial H → H = alternatingGroup (Fin 5) := by
  intro hall
  obtain ⟨hN, hnt, hne⟩ := no_other_normals_counterexample
  exact hne (hall ⊤ hN hnt)

/-- Counterexample to the literal statement of Theorem 1.3 (`\label{optimal}`, `keeler.tex` lines
471–475) with $\sigma \in S_n$ instead of $\sigma \in A_n$: the odd permutation
$\sigma = (0\; 1) \in S_2$ has no factorization of $\sigma^{-1}$ into 3-cycles in $S_3$. -/
theorem counterexample_optimal_odd_perm :
    ¬ ∃ L : List (Equiv.Perm (Fin 3)),
      L.prod = embedPerm 2 1 (Equiv.swap (0 : Fin 2) 1)⁻¹ ∧
        ∀ μ ∈ L, μ.IsThreeCycle := by
  rintro ⟨L, hprod, hL⟩
  have hsign_one : L.prod.sign = 1 := by
    clear hprod
    induction L with
    | nil => simp
    | cons μ Ls ih =>
      have hμA : μ ∈ alternatingGroup (Fin 3) :=
        Equiv.Perm.isThreeCycle_subset_alternatingGroup (hL μ (List.mem_cons_self ..))
      have hμ_sign : μ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hμA
      rw [List.prod_cons, map_mul, hμ_sign, one_mul]
      exact ih fun ν hν => hL ν (List.mem_cons_of_mem _ hν)
  rw [hprod, Equiv.swap_inv, embedPerm_swap] at hsign_one
  revert hsign_one
  decide

/-- Counterexample showing the necessity of the outsider-per-step rule (`μ ∉ (embedPerm n 1).range`)
in Theorem 1.3 (`\label{optimal}`) and Theorem 4.4 (`\label{3_machine_optimal}`): on `Fin 3`
($n = 3, r = 1$), $\sigma = (0\; 1\; 2) \in A_3$ is inverted in $1 < (3 + 1) / 2 = 2$ step if
3-cycles without the outsider $x$ are permitted. -/
theorem counterexample_optimal_without_outsider :
    ¬ ∀ (σ : Equiv.Perm (Fin 3)) (p : List (List (Fin 3))) (L : List (Equiv.Perm (Fin 4))),
      σ ∈ alternatingGroup (Fin 3) →
      σ.IsCycleNotation p →
      (p.map List.length).sum = 3 →
      L.prod = embedPerm 3 1 σ⁻¹ →
      (∀ μ ∈ L, μ.IsThreeCycle) →
      (3 + p.length) / 2 ≤ L.length := by
  intro hall
  let p : List (List (Fin 3)) := [[0, 1, 2]]
  let σ : Equiv.Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
  let L : List (Equiv.Perm (Fin 4)) := [([0, 2, 1] : List (Fin 4)).formPerm]
  have hσ : σ ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hp : σ.IsCycleNotation p :=
    { two_le_length := by decide
      nodup_flatten := by decide
      prod_map_formPerm := by decide }
  have hsum : (p.map List.length).sum = 3 := rfl
  have hprod : L.prod = embedPerm 3 1 σ⁻¹ := by
    have hrev : σ⁻¹ = ([2, 1, 0] : List (Fin 3)).formPerm := by
      rw [← formPerm_reverse_eq_inv]
      rfl
    rw [hrev, embedPerm_formPerm]
    decide
  have hL : ∀ μ ∈ L, μ.IsThreeCycle := by
    intro μ hμ
    rw [List.mem_singleton] at hμ
    subst hμ
    simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
      Equiv.swap_comm (0 : Fin 4) 2]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hle := hall σ p L hσ hp hsum hprod hL
  simp [p, L] at hle

/-- Counterexample showing the discrepancy between Definition 4 (`\label{sumSn_def}`, single
permutation `permPhiCount`) and Lemma 4.2 (`\label{3_machine_count}`, factor-list `factorPhiCount`):
in $S_4 \setminus S_3$, $L = [(0\; 1\; 3), (1\; 2\; 3), (2\; 0\; 3)]$ consists of three outsider
3-cycles whose product $(0\; 2)(1\; 3) \in S_4 \setminus S_3$ satisfies
`permPhiCount 3 1 L.prod = 3 ≠ 2 * L.length = 6`. -/
theorem counterexample_sumSn_disjoint_vs_factors :
    ¬ ∀ (L : List (Equiv.Perm (Fin 4))),
      L.prod ∉ (embedPerm 3 1).range →
      (∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm 3 1).range) →
      permPhiCount 3 1 L.prod = 2 * L.length := by
  intro hall
  let L : List (Equiv.Perm (Fin 4)) :=
    [ ([0, 1, 3] : List (Fin 4)).formPerm,
      ([1, 2, 3] : List (Fin 4)).formPerm,
      ([2, 0, 3] : List (Fin 4)).formPerm ]
  have hout_prod : L.prod ∉ (embedPerm 3 1).range := by
    rw [notMem_range_embedPerm_iff]
    refine ⟨0, ?_⟩
    decide
  have hL : ∀ μ ∈ L, μ.IsThreeCycle ∧ μ ∉ (embedPerm 3 1).range := by
    intro μ hμ
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
          Equiv.swap_comm (0 : Fin 4) 1]
        exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
      · rw [notMem_range_embedPerm_iff]
        exact ⟨0, by decide⟩
    · refine ⟨?_, ?_⟩
      · simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
          Equiv.swap_comm (1 : Fin 4) 2]
        exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
      · rw [notMem_range_embedPerm_iff]
        exact ⟨0, by decide⟩
    · refine ⟨?_, ?_⟩
      · simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one,
          Equiv.swap_comm (2 : Fin 4) 0]
        exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
      · rw [notMem_range_embedPerm_iff]
        exact ⟨0, by decide⟩
  have heq := hall L hout_prod hL
  have hval : permPhiCount 3 1 L.prod = 3 := by decide
  have hlen : 2 * L.length = 6 := rfl
  omega

/-- Counterexample to the literal proof display of Lemma 5.10 (`keeler.tex` line 1303,
$(\cdots\; a_{n+2}\; a_{n+1}\; a_n)(a_1\; a_2\; \cdots\; a_n\; a_{n+1}\; \cdots)$ with terminal
sink $a_n$ instead of $a_1$): for $n = 2$ ($a_1 = 0, a_2 = 1$ on `ℕ`), the retentive sink $1$ is
occupied after `forgetfulSwap id` (`¬ ValidRetentiveAt`) and the composition fails to equal
$(0\; 1)$. -/
theorem counterexample_lemma_5_6_proof_sink :
    let s₁ : ℕ ↪ ℕ := Function.Embedding.refl ℕ
    let s₂ : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.add_right_cancel h⟩
    ¬ ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
      retentiveSwap s₂ ∘ forgetfulSwap s₁ ≠ ⇑([0, 1] : List ℕ).formPerm := by
  dsimp only
  let s₁ : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  let s₂ : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.add_right_cancel h⟩
  refine ⟨?_, ?_⟩
  · rw [validRetentiveAt_iff, not_not]
    exact ⟨0, forgetfulSwap_seats s₁ 0⟩
  · intro heq
    have h1 := congrFun heq 1
    have hlhs : (retentiveSwap s₂ ∘ forgetfulSwap s₁) 1 = 1 := by
      have hf : forgetfulSwap s₁ 1 = 2 := forgetfulSwap_seats s₁ 1
      have hr : retentiveSwap s₂ 2 = 1 := retentiveSwap_seats_succ s₂ 0
      rw [Function.comp_apply, hf, hr]
    have hrhs : ([0, 1] : List ℕ).formPerm 1 = 0 := by decide
    rw [hlhs, hrhs] at h1
    omega

/-- Counterexample showing that for $\sigma = 1$ in Theorem 1.4, Theorem 5.3, and Theorem 5.13
(`keeler.tex` lines 478, 1195, 1409), no forgetful swap `s₁` and sink-valid retentive swap `s₂` on
any universe `U` with distinct domains can compose to `id`. -/
theorem counterexample_finitary_two_step_one {U : Type*} :
    ¬ ∃ s₁ s₂ : ℕ ↪ U,
      Set.range s₁ ≠ Set.range s₂ ∧
        ValidRetentiveAt s₂ (Set.range (forgetfulSwap s₁)) ∧
        retentiveSwap s₂ ∘ forgetfulSwap s₁ = id := by
  rintro ⟨s₁, s₂, hdom_ne, hvalid, hcomp⟩
  have hs₀ : s₂ 0 = s₁ 0 := by
    rw [validRetentiveAt_iff, range_forgetfulSwap_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff, not_not] at hvalid
    exact hvalid
  have hall_eq : ∀ k : ℕ, s₂ k = s₁ k := by
    intro k
    induction k with
    | zero => exact hs₀
    | succ k ih =>
      have hstep := congrFun hcomp (s₁ k)
      simp only [Function.comp_apply, forgetfulSwap_seats, id_eq] at hstep
      by_cases hmem : s₁ (k + 1) ∈ Set.range s₂
      · obtain ⟨m, hm⟩ := hmem
        rcases m with _ | m
        · rw [← hm, hs₀] at hstep
          have hk : k + 1 = 0 := s₁.injective (hm.symm.trans hs₀)
          omega
        · rw [← hm, retentiveSwap_seats_succ, ← ih] at hstep
          have hm_eq : m = k := s₂.injective hstep
          rw [← hm, hm_eq]
      · rw [retentiveSwap_of_notMem s₂ hmem] at hstep
        have hk : k + 1 = k := s₁.injective hstep
        omega
  have hs_eq : s₁ = s₂ := by
    ext k
    exact (hall_eq k).symm
  exact hdom_ne (hs_eq ▸ rfl)

/-- Counterexample to the literal factor orientation in Equation (6.1) (`keeler.tex` line 1425):
on `Fin 4`, $(2\; 0\; 3)(1\; 2\; 3)(0\; 1\; 3) = 1 \neq (0\; 1\; 2)$ (repaired in
`example_eq_6_1_triangle_three_cycles`). -/
theorem counterexample_eq_6_1_literal :
    ([0, 1, 2] : List (Fin 4)).formPerm ≠
      ([2, 0, 3] : List (Fin 4)).formPerm *
        ([1, 2, 3] : List (Fin 4)).formPerm *
        ([0, 1, 3] : List (Fin 4)).formPerm := by
  decide

end Papers.arxiv_2311_18080

end
