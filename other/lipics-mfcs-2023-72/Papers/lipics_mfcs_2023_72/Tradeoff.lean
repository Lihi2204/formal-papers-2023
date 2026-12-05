module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Ovcharov, "OBDD(Join) Proofs Cannot Be
   Balanced", lipics-mfcs-2023-72, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2023.72. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_72.HardConfigurations
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Depth–Size Trade-Off and Non-Balanceability of OBDD(Join) Proofs (Theorem 12, Corollary 15)

This module proves the quantitative depth–size trade-off for `OBDD(∧, reordering)` refutations of
`Peb(Grid_n)` (Theorem 12), deduces that dag-like and tree-like `OBDD(∧)` and `OBDD(∧, reordering)`
proofs cannot be balanced (Corollary 15), and provides concrete non-vacuity witnesses.

## Main definitions

* `Papers.«lipics-mfcs-2023-72».IsBalancedBy`: polynomial-size, logarithmic-depth balancing
  condition `R'.size ≤ p.eval R.size` and `R'.depth ≤ c * (log R.size + 1)`.
* `Papers.«lipics-mfcs-2023-72».CanBeBalancedOBDDJoin`,
  `Papers.«lipics-mfcs-2023-72».CanBeBalancedTreeOBDDJoin`,
  `Papers.«lipics-mfcs-2023-72».CanBeBalancedOBDDJoinReordering`,
  `Papers.«lipics-mfcs-2023-72».CanBeBalancedTreeOBDDJoinReordering`: balanceability predicates for
  the four proof systems in Corollary 15.

## Main results

* `Papers.«lipics-mfcs-2023-72».obddRefutation_depth_or_size_grid_nat`: explicit non-asymptotic
  trade-off `⌊(n - 2) / (k + 1)⌋ ≤ R.depth ∨ 2 ^ ⌈k / 18928⌉ ≤ R.size`.
* `Papers.«lipics-mfcs-2023-72».theorem_12_proof_form` and
  `Papers.«lipics-mfcs-2023-72».theorem_12`:
  Theorem 12 (in both the proof's `(1 - α, α)` exponent convention and the theorem statement's
  `(α, 1 - α)` convention).
* `Papers.«lipics-mfcs-2023-72».corollary_15`: non-balanceability for all four systems.
-/

public section

namespace Papers.lipics_mfcs_2023_72

open Cslib.Logic.PL

/-! ### Non-Asymptotic Depth–Size Trade-Off for `Peb(Grid_n)` -/

section NatTradeoff

/-- Inductive step invariant for Theorem 12: if node `i` contains all first-type clauses of the
`m × m` top-left subgrid `[0, m - 1] × [0, m - 1]`, where `t * (k + 1) + 1 ≤ m ≤ n - 1` and
`2 ≤ k`, then either `t ≤ R.nodeDepth i` or `2 ^ ((k + 18927) / 18928) ≤ R.size`. -/
private theorem obddRefutation_nodeDepth_or_size_aux {n k : ℕ} (hk : 2 ≤ k)
    (R : OBDDRefutation (Fin n × Fin n) (pebblingCNF (gridDigraph n))) :
    ∀ (t m : ℕ), m ≤ n - 1 → t * (k + 1) + 1 ≤ m → ∀ (i : Fin R.len),
      (∀ v : Fin n × Fin n, v.1.val < m → v.2.val < m →
        firstTypeClause (gridDigraph n) v ∈ R.nodeClauses i) →
      t ≤ R.nodeDepth i ∨ 2 ^ ((k + 18927) / 18928) ≤ R.size := by
  intro t
  induction t with
  | zero =>
    intro _ _ _ _ _
    exact Or.inl (Nat.zero_le _)
  | succ t ih =>
    intro m hm_ub ht_lb i hi_sub
    have hn : 1 ≤ n := by omega
    have hk1_le : k + 1 ≤ (t + 1) * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (Nat.succ_pos t)
    have hkm : k ≤ m := by omega
    obtain ⟨i', hcl_eq, hdep_le, hnr⟩ := R.exists_non_reorder_descendant i
    have hi'_sub : ∀ v : Fin n × Fin n, v.1.val < m → v.2.val < m →
        firstTypeClause (gridDigraph n) v ∈ R.nodeClauses i' := by
      intro v hv1 hv2
      rw [hcl_eq]
      exact hi_sub v hv1 hv2
    cases hstep : R.step i' with
    | reorder _ =>
      rw [hstep] at hnr
      exact False.elim hnr
    | clause c hc =>
      exfalso
      let v₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let v₁ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hv₀ : firstTypeClause (gridDigraph n) v₀ ∈ R.nodeClauses i' :=
        hi'_sub v₀ (by dsimp [v₀]; omega) (by dsimp [v₀]; omega)
      have hv₁ : firstTypeClause (gridDigraph n) v₁ ∈ R.nodeClauses i' :=
        hi'_sub v₁ (by dsimp [v₁]; omega) (by dsimp [v₁]; omega)
      rw [R.nodeClauses_clause hstep, Finset.mem_singleton] at hv₀ hv₁
      have heq := firstTypeClause_injective (hv₀.trans hv₁.symm)
      have h01 : (0 : ℕ) = 1 := congrArg (fun p : Fin n × Fin n => p.2.val) heq
      omega
    | join j₁ j₂ =>
      let u₁ : Fin R.len := ⟨j₁.val, Nat.lt_trans j₁.isLt i'.isLt⟩
      let u₂ : Fin R.len := ⟨j₂.val, Nat.lt_trans j₂.isLt i'.isLt⟩
      obtain ⟨hord1, hord2⟩ := validStep_join_order (hstep ▸ R.valid i')
      let π : LinearOrder (Fin n × Fin n) := (R.obdd i').order
      have hord_u1 : (R.obdd u₁).order = π := hord1.symm
      have hord_u2 : (R.obdd u₂).order = π := hord2.symm
      obtain ⟨D⟩ := exists_specialSetData hk hkm hm_ub π
      let W₁ := D.special.filter fun w => firstTypeClause (gridDigraph n) w ∈ R.nodeClauses u₁
      let W₂ := D.special.filter fun w => firstTypeClause (gridDigraph n) w ∈ R.nodeClauses u₂
      have hcover : D.special ⊆ W₁ ∪ W₂ := by
        intro w hw
        have hwb := D.mem_subgrid w hw
        have hw_in : firstTypeClause (gridDigraph n) w ∈ R.nodeClauses i' :=
          hi'_sub w hwb.2.1 hwb.2.2.2
        rw [R.nodeClauses_join hstep, Finset.mem_union] at hw_in
        rw [Finset.mem_union]
        rcases hw_in with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hw, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hw, h2⟩)
      have hsum_card : D.special.card ≤ W₁.card + W₂.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le W₁ W₂)
      have hchoice :
          ∃ u : Fin R.len, ∃ W' : Finset (Fin n × Fin n),
            (R.obdd u).order = π ∧
            R.nodeDepth u + 1 ≤ R.nodeDepth i' ∧
            W' ⊆ D.special ∧
            (∀ w ∈ W', firstTypeClause (gridDigraph n) w ∈ R.nodeClauses u) ∧
            D.special.card ≤ 2 * W'.card := by
        have hdep_i' := R.nodeDepth_join hstep
        by_cases hle : W₂.card ≤ W₁.card
        · refine ⟨u₁, W₁, hord_u1, ?_, Finset.filter_subset _ _, fun w hw =>
            (Finset.mem_filter.mp hw).2, by omega⟩
          rw [hdep_i']
          exact Nat.succ_le_succ (le_max_left _ _)
        · refine ⟨u₂, W₂, hord_u2, ?_, Finset.filter_subset _ _, fun w hw =>
            (Finset.mem_filter.mp hw).2, by omega⟩
          rw [hdep_i']
          exact Nat.succ_le_succ (le_max_right _ _)
      obtain ⟨u, W', hord_u, hdep_u, hW'sub, hW'in, hW'card⟩ := hchoice
      have hW'_lb : (k + 18927) / 18928 ≤ W'.card := by
        have hk_le := D.card_lower
        omega
      let m' : ℕ := m - (k + 1)
      by_cases hsub_m' : ∀ z : Fin n × Fin n, z.1.val < m' → z.2.val < m' →
          firstTypeClause (gridDigraph n) z ∈ R.nodeClauses u
      · have ht_lb' : t * (k + 1) + 1 ≤ m' := by
          have : (t + 1) * (k + 1) = t * (k + 1) + (k + 1) := Nat.succ_mul t (k + 1)
          dsimp [m']
          omega
        rcases ih m' (by dsimp [m']; omega) ht_lb' u hsub_m' with hleft | hright
        · left
          exact le_trans (Nat.succ_le_succ hleft) (le_trans hdep_u hdep_le)
        · exact Or.inr hright
      · push Not at hsub_m'
        obtain ⟨z, hz1, hz2, hz_miss⟩ := hsub_m'
        have hz1' : z.1.val + k + 1 < m := by dsimp [m'] at hz1; omega
        have hz2' : z.2.val + k + 1 < m := by dsimp [m'] at hz2; omega
        have hpow_le : 2 ^ W'.card ≤ (R.obdd u).size :=
          obdd_size_ge_two_pow_of_hard_config hm_ub D
            (fun c hc => R.mem_of_mem_nodeClauses u c hc)
            hz1' hz2' hz_miss hW'sub hW'in (R.obdd u) hord_u
            (R.eval_iff_forall_nodeClauses u)
        have hpow_mono : 2 ^ ((k + 18927) / 18928) ≤ 2 ^ W'.card :=
          Nat.pow_le_pow_right (by omega) hW'_lb
        have hobdd_le_size : (R.obdd u).size ≤ R.size := R.obdd_size_le_size u
        exact Or.inr (le_trans hpow_mono (le_trans hpow_le hobdd_le_size))

/-- Explicit non-asymptotic depth–size trade-off for every `OBDD(∧, reordering)` refutation `R` of
`Peb(Grid_n)`: for every integer `k ≥ 2`, either `R.depth ≥ ⌊(n - 2) / (k + 1)⌋` or
`R.size ≥ 2 ^ ⌈k / 18928⌉`. -/
theorem obddRefutation_depth_or_size_grid_nat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (R : OBDDRefutation (Fin n × Fin n) (pebblingCNF (gridDigraph n))) :
    (n - 2) / (k + 1) ≤ R.depth ∨ 2 ^ ((k + 18927) / 18928) ≤ R.size := by
  by_cases hn1 : n = 1
  · subst hn1
    left
    simp
  have hn2 : 2 ≤ n := by omega
  let t : ℕ := (n - 2) / (k + 1)
  have hmul : t * (k + 1) ≤ n - 2 := Nat.div_mul_le_self (n - 2) (k + 1)
  have ht_lb : t * (k + 1) + 1 ≤ n - 1 := by omega
  have hroot := nodeClauses_root_eq_pebblingCNF (gridDigraph n) (gridDigraph_wellFounded n)
    (gridDigraph_sink_iff hn) R
  have hsub : ∀ v : Fin n × Fin n, v.1.val < n - 1 → v.2.val < n - 1 →
      firstTypeClause (gridDigraph n) v ∈ R.nodeClauses R.root := by
    intro v _ _
    rw [hroot, List.mem_toFinset]
    exact firstTypeClause_mem_pebblingCNF v
  exact obddRefutation_nodeDepth_or_size_aux hk R t (n - 1) le_rfl ht_lb R.root hsub

end NatTradeoff

/-! ### Theorem 12: Asymptotic Trade-Off for `OBDD(∧, reordering)` Refutations of `Peb(Grid_n)` -/

section Theorem12

open Filter

/-- **Theorem 12 (proof exponent convention)**: for every constant `0 < α < 1`, for all
sufficiently large `n`, every `OBDD(∧, reordering)` refutation of `Peb(Grid_n)` has either
depth at least `n^(1 - α) / 2` or size at least `2^(n^α / 18928)`. -/
theorem theorem_12_proof_form {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ R : OBDDRefutation (Fin n × Fin n) (pebblingCNF (gridDigraph n)),
        (n : ℝ) ^ (1 - α) / 2 ≤ (R.depth : ℝ) ∨
          (2 : ℝ) ^ ((n : ℝ) ^ α / 18928) ≤ (R.size : ℝ) := by
  have h_inv_neg_α : Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
  have h_inv_sub : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop (nhds 0) := by
    have hpos : 0 < 1 - α := sub_pos.mpr hα1
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - α))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub] using hlim
  have h_inv_n : Tendsto (fun n : ℕ => 4 / (n : ℝ)) atTop (nhds 0) := by
    simpa [zero_div] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_sum_lim :
      Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (-α) + (n : ℝ) ^ (α - 1) + 4 / (n : ℝ)) atTop (nhds 0) := by
    simpa using (h_inv_neg_α.add h_inv_sub).add h_inv_n
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-α) + (n : ℝ) ^ (α - 1) + 4 / (n : ℝ) < 1 / 2 :=
    h_sum_lim.eventually (gt_mem_nhds (by norm_num))
  have hev_k : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ α :=
    ((_root_.tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hev_n : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_small.and (hev_k.and hev_n))
  refine ⟨N₀, fun n hn R => ?_⟩
  obtain ⟨hsmall, hk_real, hn4⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := by omega
  let k : ℕ := Nat.ceil ((n : ℝ) ^ α)
  have hk_ceil : (n : ℝ) ^ α ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (n : ℝ) ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk2 : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ (k : ℝ) := le_trans hk_real hk_ceil
    exact_mod_cast h1
  rcases obddRefutation_depth_or_size_grid_nat hn1 hk2 R with hdep | hsize
  · left
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul_id : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      simp
    have hk_le_real : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ α + 2 := by
      push_cast
      linarith
    have hmain : ((n : ℝ) ^ (1 - α) / 2 + 1) * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 2 := by
      have hnonneg1 : 0 ≤ (n : ℝ) ^ (1 - α) / 2 + 1 := by positivity
      calc ((n : ℝ) ^ (1 - α) / 2 + 1) * ((k + 1 : ℕ) : ℝ)
          ≤ ((n : ℝ) ^ (1 - α) / 2 + 1) * ((n : ℝ) ^ α + 2) :=
            mul_le_mul_of_nonneg_left hk_le_real hnonneg1
        _ = (n : ℝ) / 2 + (n : ℝ) ^ (1 - α) + (n : ℝ) ^ α + 2 := by
            nlinarith [hmul_id]
        _ = (n : ℝ) * (1 / 2 + (n : ℝ) ^ (-α) + (n : ℝ) ^ (α - 1) + 4 / (n : ℝ)) - 2 := by
            have h1 : (n : ℝ) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (1 - α) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
            have h2 : (n : ℝ) * (n : ℝ) ^ (α - 1) = (n : ℝ) ^ α := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]
              ring_nf
            have hdiv : (n : ℝ) * (4 / (n : ℝ)) = 4 := mul_div_cancel₀ 4 hn_pos.ne'
            linarith [h1, h2, hdiv]
        _ ≤ (n : ℝ) * 1 - 2 := by
            refine sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le) 2
        _ = (n : ℝ) - 2 := by rw [mul_one]
    have hdiv_real : (n : ℝ) ^ (1 - α) / 2 ≤ ((n - 2) / (k + 1) : ℕ) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiv_nat : (n - 2 : ℝ) < (((n - 2) / (k + 1) : ℕ) + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have hlt_nat : n - 2 < ((n - 2) / (k + 1) + 1) * (k + 1) := by
          have := Nat.lt_mul_div_succ (n - 2) (by omega : 0 < k + 1)
          nlinarith [Nat.div_mul_le_self (n - 2) (k + 1)]
        have hcast : ((n - 2 : ℕ) : ℝ) < (((n - 2) / (k + 1) + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]
          norm_num
        push_cast at hcast ⊢
        linarith
      nlinarith
    have hdep_real : (((n - 2) / (k + 1) : ℕ) : ℝ) ≤ (R.depth : ℝ) := by exact_mod_cast hdep
    exact le_trans hdiv_real hdep_real
  · right
    have hq_nat : k ≤ 18928 * ((k + 18927) / 18928) := by omega
    have hq_real : (n : ℝ) ^ α / 18928 ≤ (((k + 18927) / 18928 : ℕ) : ℝ) := by
      have hq' : (k : ℝ) ≤ 18928 * (((k + 18927) / 18928 : ℕ) : ℝ) := by exact_mod_cast hq_nat
      linarith
    have hpow_r : (2 : ℝ) ^ ((n : ℝ) ^ α / 18928) ≤
        (2 : ℝ) ^ (((k + 18927) / 18928 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_real
    have hpow_nat : ((2 ^ ((k + 18927) / 18928) : ℕ) : ℝ) =
        (2 : ℝ) ^ (((k + 18927) / 18928 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    have hsize_r : ((2 ^ ((k + 18927) / 18928) : ℕ) : ℝ) ≤ (R.size : ℝ) := by
      exact_mod_cast hsize
    linarith

/-- **Theorem 12**: For every constant `0 < α < 1`, for all sufficiently large `n`, any
`OBDD(∧, reordering)` refutation of `Peb(Grid_n)` either has depth at least `n^α / 2` or size at
least `2^(n^(1 - α) / 18928)`. -/
theorem theorem_12 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ R : OBDDRefutation (Fin n × Fin n) (pebblingCNF (gridDigraph n)),
        (n : ℝ) ^ α / 2 ≤ (R.depth : ℝ) ∨
          (2 : ℝ) ^ ((n : ℝ) ^ (1 - α) / 18928) ≤ (R.size : ℝ) := by
  simpa [sub_sub_cancel] using theorem_12_proof_form (sub_pos.mpr hα1) (sub_lt_self 1 hα0)

end Theorem12

/-! ### Corollary 15: `OBDD(∧)` and `OBDD(∧, reordering)` Proofs Cannot Be Balanced -/

section Corollary15

open Filter

/-- A refutation `R'` balances `R` with respect to polynomial `p` and constant `c` when
`R'.size ≤ p.eval R.size` and `R'.depth ≤ c * (log R.size + 1)`. -/
@[expose] def IsBalancedBy {V : Type*} {φ : CNF V} (p : Polynomial ℕ) (c : ℝ)
    (R R' : OBDDRefutation V φ) : Prop :=
  R'.size ≤ p.eval R.size ∧ (R'.depth : ℝ) ≤ c * (Real.log (R.size : ℝ) + 1)

/-- Balanceability predicate for dag-like `OBDD(∧)` over `CNF ℕ`. -/
@[expose] def CanBeBalancedOBDDJoin : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℝ),
    ∀ (φ : CNF ℕ), ¬ φ.Satisfiable →
      ∀ R : OBDDRefutation ℕ φ, R.IsOBDDJoin →
        ∃ R' : OBDDRefutation ℕ φ, R'.IsOBDDJoin ∧ IsBalancedBy p c R R'

/-- Balanceability predicate for tree-like `OBDD(∧)` over `CNF ℕ`. -/
@[expose] def CanBeBalancedTreeOBDDJoin : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℝ),
    ∀ (φ : CNF ℕ), ¬ φ.Satisfiable →
      ∀ R : OBDDRefutation ℕ φ, R.IsTreeLike → R.IsOBDDJoin →
        ∃ R' : OBDDRefutation ℕ φ, R'.IsTreeLike ∧ R'.IsOBDDJoin ∧ IsBalancedBy p c R R'

/-- Balanceability predicate for dag-like `OBDD(∧, reordering)` over `CNF ℕ`. -/
@[expose] def CanBeBalancedOBDDJoinReordering : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℝ),
    ∀ (φ : CNF ℕ), ¬ φ.Satisfiable →
      ∀ _R : OBDDRefutation ℕ φ, ∃ R' : OBDDRefutation ℕ φ, IsBalancedBy p c _R R'

/-- Balanceability predicate for tree-like `OBDD(∧, reordering)` over `CNF ℕ`. -/
@[expose] def CanBeBalancedTreeOBDDJoinReordering : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℝ),
    ∀ (φ : CNF ℕ), ¬ φ.Satisfiable →
      ∀ R : OBDDRefutation ℕ φ, R.IsTreeLike →
        ∃ R' : OBDDRefutation ℕ φ, R'.IsTreeLike ∧ IsBalancedBy p c R R'

/-- Canonical injective encoding of `Fin n × Fin n` into `ℕ`. -/
def gridVarEncode (n : ℕ) : Fin n × Fin n ↪ ℕ where
  toFun p := p.1.val * n + p.2.val
  inj' p q h := by
    dsimp at h
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have h1 : p.1.val = q.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : p.1.val * n + p.2.val < q.1.val * n + q.2.val := by nlinarith
        omega
      · have : q.1.val * n + q.2.val < p.1.val * n + p.2.val := by nlinarith
        omega
    have h2 : p.2.val = q.2.val := by nlinarith
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Polynomial bound for natural-number polynomial evaluation: `p.eval x ≤ C * x ^ d`. -/
private theorem nat_polynomial_eval_bound (p : Polynomial ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x → ((p.eval x : ℕ) : ℝ) ≤ C * (x : ℝ) ^ p.natDegree := by
  let C : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i + 1
  refine ⟨(C : ℝ), by positivity, fun x hx => ?_⟩
  have hle : p.eval x ≤ C * x ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))
      _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * x ^ p.natDegree :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C * x ^ p.natDegree := by
          exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact_mod_cast hle

/-- Strongest non-balanceability theorem: no polynomial `p` and constant `c` can balance every
tree-like `OBDD(∧)` refutation into even an unrestricted `OBDD(∧, reordering)` refutation. -/
theorem no_balancing_treeOBDDJoin_to_reordering :
    ¬ ∃ (p : Polynomial ℕ) (c : ℝ),
      ∀ (φ : CNF ℕ), ¬ φ.Satisfiable →
        ∀ R : OBDDRefutation ℕ φ, R.IsTreeLike → R.IsOBDDJoin →
          ∃ R' : OBDDRefutation ℕ φ, IsBalancedBy p c R R' := by
  rintro ⟨p, c, hbal⟩
  obtain ⟨N₀, hN₀⟩ := theorem_12_proof_form (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨C, hC_pos, hC_bound⟩ := nat_polynomial_eval_bound p
  -- Depth side: `|c| * (log (7 * n^4) + 1) < n^(1/2) / 2` eventually
  have hlog_littleO :
      (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hlog_bound_ev : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 8 : ℝ)‖ :=
    hlog_littleO.bound (by norm_num)
  have hev_depth_real : ∀ᶠ n : ℕ in atTop,
      (|c| + 1) * (Real.log (7 * (n : ℝ) ^ 4) + 1) < (n : ℝ) ^ (1 / 2 : ℝ) / 2 := by
    have hlog_littleO :
        (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ (1 / 16 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hlog_bound_ev : ∀ᶠ x : ℝ in atTop,
        ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 16 : ℝ)‖ :=
      hlog_littleO.bound (by norm_num)
    have h7n4 : Tendsto (fun n : ℕ => 7 * (n : ℝ) ^ 4) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hlog_le : ∀ᶠ n : ℕ in atTop,
        Real.log (7 * (n : ℝ) ^ 4) ≤ (7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      filter_upwards [h7n4.eventually (hlog_bound_ev.and (eventually_ge_atTop 1)),
        eventually_ge_atTop 1] with n ⟨hb, hge⟩ hn1
      rw [Real.norm_of_nonneg (Real.log_nonneg hge),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hb
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hpow_split : (7 * (n : ℝ) ^ 4) ^ (1 / 16 : ℝ) =
          (7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        have hnat : ((n : ℝ) ^ (4 : ℕ)) = (n : ℝ) ^ (4 : ℝ) := by norm_cast
        rw [hnat, ← Real.rpow_mul hn_nonneg]
        norm_num
      linarith
    have hlim_neg14 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have hlim_neg12 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hlim_prod : Tendsto (fun n : ℕ =>
        (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
          (n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul hlim_neg14).add hlim_neg12)
    have hsmall : ∀ᶠ n : ℕ in atTop,
        (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
          (n : ℝ) ^ (-(1 / 2 : ℝ))) < 1 / 2 :=
      hlim_prod.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlog_le, hsmall, eventually_ge_atTop 1] with n hlog hsm hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsqrt_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hlog_step : (|c| + 1) * (Real.log (7 * (n : ℝ) ^ 4) + 1) ≤
        (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + 1) := by
      gcongr
    have hmul_eq : (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + 1) =
        (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
          (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      calc (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + 1)
          = (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) *
              ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) +
              (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by rw [h1, h2]
        _ = _ := by ring
    have hlt_rhs : (|c| + 1) * ((7 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
        (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) <
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hsm hsqrt_pos
    linarith
  have hev_size_real : ∀ᶠ n : ℕ in atTop,
      C * ((7 * n ^ 4 : ℕ) : ℝ) ^ p.natDegree < (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := by
    let b : ℝ := Real.log 2 / 18928
    have hb : 0 < b := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have hpow_exp :
        (fun x : ℝ => x ^ (8 * p.natDegree)) =o[atTop] fun x : ℝ => Real.exp (b * x) :=
      isLittleO_pow_exp_pos_mul_atTop (8 * p.natDegree) hb
    let eps : ℝ := 1 / (2 * C * (7 : ℝ) ^ p.natDegree + 1)
    have heps : 0 < eps := by positivity
    have hsqrt_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [hsqrt_atTop.eventually (hpow_exp.bound heps), eventually_ge_atTop 1] with
        n hbd hn1
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsqrt_pow : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (8 * p.natDegree) =
        ((n : ℝ) ^ 4) ^ p.natDegree := by
      have hr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (8 * p.natDegree) =
          ((n : ℝ) ^ (1 / 2 : ℝ)) ^ ((8 * p.natDegree : ℕ) : ℝ) := by norm_cast
      rw [hr, ← Real.rpow_mul hn_nonneg]
      have hcast : ((8 * p.natDegree : ℕ) : ℝ) = 8 * (p.natDegree : ℝ) := by norm_cast
      rw [hcast]
      have h4 : ((n : ℝ) ^ (4 : ℕ)) ^ p.natDegree =
          ((n : ℝ) ^ (4 * p.natDegree : ℕ)) := by rw [← pow_mul]
      have h4' : (n : ℝ) ^ (4 * p.natDegree : ℕ) = (n : ℝ) ^ ((4 * p.natDegree : ℕ) : ℝ) := by
        norm_cast
      rw [h4, h4']
      congr 1
      push_cast
      ring
    have hexp_eq : Real.exp (b * (n : ℝ) ^ (1 / 2 : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [b]
      ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      hsqrt_pow, hexp_eq] at hbd
    have h7pow : ((7 * n ^ 4 : ℕ) : ℝ) ^ p.natDegree =
        (7 : ℝ) ^ p.natDegree * ((n : ℝ) ^ 4) ^ p.natDegree := by
      push_cast
      rw [mul_pow]
    rw [h7pow]
    have hmul_pos : 0 < C * (7 : ℝ) ^ p.natDegree := by positivity
    have hbd2 : C * (7 : ℝ) ^ p.natDegree * ((n : ℝ) ^ 4) ^ p.natDegree ≤
        (C * (7 : ℝ) ^ p.natDegree * eps) * (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := by
      calc C * (7 : ℝ) ^ p.natDegree * ((n : ℝ) ^ 4) ^ p.natDegree
          ≤ C * (7 : ℝ) ^ p.natDegree *
              (eps * (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928)) :=
            mul_le_mul_of_nonneg_left hbd hmul_pos.le
        _ = _ := by ring
    have heps_lt : C * (7 : ℝ) ^ p.natDegree * eps < 1 := by
      dsimp [eps]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := by positivity
    calc C * ((7 : ℝ) ^ p.natDegree * ((n : ℝ) ^ 4) ^ p.natDegree)
        = C * (7 : ℝ) ^ p.natDegree * ((n : ℝ) ^ 4) ^ p.natDegree := by ring
      _ ≤ (C * (7 : ℝ) ^ p.natDegree * eps) * (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := hbd2
      _ < 1 * (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) :=
          mul_lt_mul_of_pos_right heps_lt htwo_pos
      _ = (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := one_mul _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_depth_real.and hev_size_real)
  let n : ℕ := max N₀ (max N₁ 2)
  have hn_N₀ : N₀ ≤ n := le_max_left _ _
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hdep_lt, hsize_lt⟩ := hN₁ n hn_N₁
  let e : Fin n × Fin n ↪ ℕ := gridVarEncode n
  let πW : LinearOrder ℕ := inferInstance
  let πV : LinearOrder (Fin n × Fin n) := LinearOrder.lift' e e.injective
  obtain ⟨R₀, hR₀_tree, hR₀_pi, _, hR₀_size⟩ :=
    exists_treeLike_obddJoin_refutation_grid hn1 πV
  let R : OBDDRefutation ℕ ((pebblingCNF (gridDigraph n)).relabel e) :=
    R₀.renamePi e πW hR₀_pi
  have hR_tree : R.IsTreeLike := R₀.isTreeLike_renamePi e πW hR₀_pi hR₀_tree
  have hR_obdd : R.IsOBDDJoin := ⟨πW, R₀.isPiOBDDJoin_renamePi e πW hR₀_pi⟩
  have hR_size : R.size ≤ 7 * n ^ 4 := by
    rw [R₀.size_renamePi e πW hR₀_pi]
    exact hR₀_size
  have hunsat : ¬ ((pebblingCNF (gridDigraph n)).relabel e).Satisfiable := R.not_satisfiable
  obtain ⟨R', hR'_size, hR'_dep⟩ := hbal _ hunsat R hR_tree hR_obdd
  let R'' : OBDDRefutation (Fin n × Fin n) (pebblingCNF (gridDigraph n)) := R'.pullback e
  have hR''_size : (R''.size : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) / 18928) := by
    have hp_mono : p.eval R.size ≤ p.eval (7 * n ^ 4) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_size i)
    have hsz1 : (R''.size : ℝ) ≤ ((p.eval (7 * n ^ 4) : ℕ) : ℝ) := by
      rw [R'.size_pullback e]
      exact_mod_cast le_trans hR'_size hp_mono
    have hn4_ge1_nat : 1 ≤ 7 * n ^ 4 := by
      have := Nat.one_le_pow 4 n hn1
      omega
    have hsz2 : ((p.eval (7 * n ^ 4) : ℕ) : ℝ) ≤ C * ((7 * n ^ 4 : ℕ) : ℝ) ^ p.natDegree :=
      hC_bound (7 * n ^ 4) hn4_ge1_nat
    exact lt_of_le_of_lt (le_trans hsz1 hsz2) hsize_lt
  have hR''_dep : (R''.depth : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) / 2 := by
    rw [R'.depth_pullback e]
    have h7n4_ge1 : (1 : ℝ) ≤ 7 * (n : ℝ) ^ 4 := by
      have : 1 ≤ 7 * n ^ 4 := by
        have := Nat.one_le_pow 4 n hn1
        omega
      exact_mod_cast this
    have hlog_le : Real.log (R.size : ℝ) + 1 ≤ Real.log (7 * (n : ℝ) ^ 4) + 1 := by
      by_cases hR0 : R.size = 0
      · rw [hR0]
        simp only [Nat.cast_zero, Real.log_zero]
        linarith [Real.log_nonneg h7n4_ge1]
      · have hR_pos : (0 : ℝ) < (R.size : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hR0
        have hR_le : (R.size : ℝ) ≤ 7 * (n : ℝ) ^ 4 := by exact_mod_cast hR_size
        linarith [Real.log_le_log hR_pos hR_le]
    have hstep1 : c * (Real.log (R.size : ℝ) + 1) ≤
        (|c| + 1) * (Real.log (7 * (n : ℝ) ^ 4) + 1) := by
      have h1 : c ≤ |c| + 1 := le_trans (le_abs_self c) (by linarith)
      by_cases hpos : 0 ≤ Real.log (R.size : ℝ) + 1
      · calc c * (Real.log (R.size : ℝ) + 1)
            ≤ (|c| + 1) * (Real.log (R.size : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right h1 hpos
          _ ≤ (|c| + 1) * (Real.log (7 * (n : ℝ) ^ 4) + 1) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
      · have hR0 : R.size = 0 := by
          by_contra hne
          have h1' : (1 : ℝ) ≤ (R.size : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          linarith [Real.log_nonneg h1']
        rw [hR0] at hpos
        simp at hpos
    exact lt_of_le_of_lt (le_trans hR'_dep hstep1) hdep_lt
  rcases hN₀ n hn_N₀ R'' with hdep | hsize
  · linarith
  · linarith

/-- **Corollary 15(a)**: Dag-like `OBDD(∧)` proofs cannot be balanced. -/
theorem cannot_balance_obddJoin_dagLike : ¬ CanBeBalancedOBDDJoin := by
  rintro ⟨p, c, h⟩
  refine no_balancing_treeOBDDJoin_to_reordering ⟨p, c, fun φ hφ R _ hR => ?_⟩
  obtain ⟨R', _, hbal⟩ := h φ hφ R hR
  exact ⟨R', hbal⟩

/-- **Corollary 15(b)**: Tree-like `OBDD(∧)` proofs cannot be balanced. -/
theorem cannot_balance_obddJoin_treeLike : ¬ CanBeBalancedTreeOBDDJoin := by
  rintro ⟨p, c, h⟩
  refine no_balancing_treeOBDDJoin_to_reordering ⟨p, c, fun φ hφ R htree hR => ?_⟩
  obtain ⟨R', _, _, hbal⟩ := h φ hφ R htree hR
  exact ⟨R', hbal⟩

/-- **Corollary 15(c)**: Dag-like `OBDD(∧, reordering)` proofs cannot be balanced. -/
theorem cannot_balance_obddJoinReordering_dagLike : ¬ CanBeBalancedOBDDJoinReordering := by
  rintro ⟨p, c, h⟩
  refine no_balancing_treeOBDDJoin_to_reordering ⟨p, c, fun φ hφ R _ _ => h φ hφ R⟩

/-- **Corollary 15(d)**: Tree-like `OBDD(∧, reordering)` proofs cannot be balanced. -/
theorem cannot_balance_obddJoinReordering_treeLike : ¬ CanBeBalancedTreeOBDDJoinReordering := by
  rintro ⟨p, c, h⟩
  refine no_balancing_treeOBDDJoin_to_reordering ⟨p, c, fun φ hφ R htree _ => ?_⟩
  obtain ⟨R', _, hbal⟩ := h φ hφ R htree
  exact ⟨R', hbal⟩

/-- **Corollary 15**: Neither dag-like nor tree-like `OBDD(∧)` and `OBDD(∧, reordering)` proof
systems can be balanced. -/
theorem corollary_15 :
    ¬ CanBeBalancedOBDDJoin ∧
    ¬ CanBeBalancedTreeOBDDJoin ∧
    ¬ CanBeBalancedOBDDJoinReordering ∧
    ¬ CanBeBalancedTreeOBDDJoinReordering :=
  ⟨cannot_balance_obddJoin_dagLike, cannot_balance_obddJoin_treeLike,
    cannot_balance_obddJoinReordering_dagLike, cannot_balance_obddJoinReordering_treeLike⟩

end Corollary15

/-! ### Non-Vacuity Witnesses on Concrete Instances -/

section Witnesses

/-- Non-vacuity witness: `Peb(Grid_2)` is unsatisfiable and admits an explicit tree-like
`π-OBDD(∧)` refutation of depth `4` and size at most `112`. -/
theorem witness_grid2_pebbling_refutation (π : LinearOrder (Fin 2 × Fin 2)) :
    ¬ (pebblingCNF (gridDigraph 2)).Satisfiable ∧
    ∃ R : OBDDRefutation (Fin 2 × Fin 2) (pebblingCNF (gridDigraph 2)),
      R.IsTreeLike ∧ R.IsPiOBDDJoin π ∧ R.depth = 4 ∧ R.size ≤ 112 := by
  have : Nonempty (Fin 2 × Fin 2) := ⟨(0, 0)⟩
  refine ⟨pebblingCNF_unsat (gridDigraph 2) (gridDigraph_wellFounded 2), ?_⟩
  obtain ⟨R, ht, hpi, hdep, hsz⟩ := exists_treeLike_obddJoin_refutation_grid (by omega : 1 ≤ 2) π
  exact ⟨R, ht, hpi, by simpa using hdep, by simpa using hsz⟩

/-- Non-vacuity witness: `Grid_4` satisfies `e(Grid_4) ≥ 1` (exact integer bound `4 ≤ 4 * |E|`) and
instantiates `SpecialSetData` on `(n = 4, m = 3, k = 2)`. -/
theorem witness_grid4_expansion_and_specialSet (π : LinearOrder (Fin 4 × Fin 4)) :
    (∀ U : Finset (Fin 4 × Fin 4),
      16 ≤ 3 * U.card → 3 * U.card ≤ 32 → 1 ≤ (cutEdges (gridDigraph 4) U Uᶜ).card) ∧
    Nonempty (SpecialSetData 4 3 2 π) := by
  refine ⟨fun U hlo hhi => ?_, exists_specialSetData (by omega) (by omega) (by omega) π⟩
  have h := gridDigraph_cutEdges_lower_bound U (by simpa using hlo) (by simpa using hhi)
  omega

end Witnesses

end Papers.lipics_mfcs_2023_72

