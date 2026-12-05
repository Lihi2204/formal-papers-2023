module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqi Wang, Gregory Gutin, Yaping Mao,
   Donglei Du, Xiaoyan Zhang, "Streaming Algorithms for the $k$-Submodular Cover Problem",
   arXiv:2312.03593, https://arxiv.org/abs/2312.03593. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03593.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries: Lemma 1 and the Crawford Reduction

This module formalizes the two results in Section 2 (Preliminaries) of `arXiv:2312.03593`
(`main.tex`, lines 325–357):

1. **Lemma 1** (`lem1`, citing Tang et al. 2021): for any $k$-submodular function `g` and
   `s ≤ t`, `g t ≤ g s + ∑_{x ∈ E(t) \ E(s)} Δ_{x, t(x)} g(s)`, together with its singleton-sum
   and density corollaries.
2. **Crawford's Reduction** (`main.tex`, lines 333–336, citing Crawford 2023): converting any
   $(\alpha, \beta)$-bicriteria algorithm for $k$-SC into a $\beta / (1 + \epsilon)$-approximation
   (hence $(\beta - \epsilon)$-approximation for $\beta \le 1$) for unconstrained $k$-submodular
   maximization (U$k$-SM) using at most $\lfloor \log_{1+\epsilon} n \rfloor + 1$ threshold calls,
   paired with a counterexample (`crawford_exact_beta_counterexample`) showing why an exact
   $\beta$-approximation (as misprinted at `main.tex:335`) cannot be guaranteed by any finite
   multiplicative threshold grid.

## Main results

* `Papers.arxiv_2312_03593.lemma1_ksubmodular_upper`: Lemma 1 (`lem1`).
* `Papers.arxiv_2312_03593.ksubmodular_le_sum_singletons`: singleton-sum upper bound.
* `Papers.arxiv_2312_03593.ksubmodular_le_kappa_mul_weight`: utility upper bound via maximum
  density `κ`.
* `Papers.arxiv_2312_03593.crawford_reduction`,
  `Papers.arxiv_2312_03593.crawford_reduction_sub_eps`: Crawford's reduction with call bound.
* `Papers.arxiv_2312_03593.crawford_exact_beta_counterexample`: impossibility of exact
  `β`-approximation from a finite threshold-multiplier grid.
-/

public section

namespace Papers.arxiv_2312_03593

universe u

section Lemma1

variable {α : Type u} {k : ℕ}

/-- Restrict `t` onto `D` while keeping `s` outside `D`. -/
private def restrictOn [DecidableEq α] (s t : KSet α k) (D : Finset α) : KSet α k :=
  ⟨fun x ↦ if x ∈ D then t x else s x⟩

private theorem le_restrictOn [DecidableEq α] {s t : KSet α k} (hst : s ≤ t) (D : Finset α) :
    s ≤ restrictOn s t D := by
  intro x i hx
  change (if x ∈ D then t x else s x) = some i
  by_cases hD : x ∈ D
  · simp only [hD, ite_true]
    exact hst x i hx
  · simp only [hD, ite_false, hx]

private theorem lemma1_aux [Fintype α] [DecidableEq α] {g : KSet α k → ℝ} (hg : IsKSubmodular g)
    {s t : KSet α k} (hst : s ≤ t) (D : Finset α) (hD : D ⊆ t.support \ s.support) :
    g (restrictOn s t D) ≤
      g s + ∑ x ∈ D, (t x).elim 0 (fun i ↦ marginalGain g s x i) := by
  induction D using Finset.induction_on with
  | empty =>
    have heq : restrictOn s t ∅ = s := by
      apply KSet.ext
      intro x
      change (if x ∈ (∅ : Finset α) then t x else s x) = s x
      simp only [Finset.notMem_empty, ite_false]
    rw [heq, Finset.sum_empty, add_zero]
  | @insert a D' ha ih =>
    have hD' : D' ⊆ t.support \ s.support :=
      (Finset.subset_insert a D').trans hD
    have ha_mem : a ∈ t.support \ s.support := hD (Finset.mem_insert_self a D')
    rw [Finset.mem_sdiff, KSet.mem_support, KSet.not_mem_support_iff,
      Option.isSome_iff_exists] at ha_mem
    obtain ⟨⟨i, hti⟩, hsa⟩ := ha_mem
    have hprev_none : restrictOn s t D' a = none := by
      change (if a ∈ D' then t a else s a) = none
      simp only [ha, ite_false, hsa]
    have hins : restrictOn s t (Insert.insert a D') = (restrictOn s t D').insert a i := by
      apply KSet.ext
      intro x
      rw [KSet.insert_apply_of_none hprev_none]
      change (if x ∈ Insert.insert a D' then t x else s x) =
        if x = a then some i else if x ∈ D' then t x else s x
      by_cases hxa : x = a
      · subst hxa
        simp only [Finset.mem_insert_self, ite_true, hti]
      · simp only [Finset.mem_insert, hxa, false_or, ite_false]
    have horth : marginalGain g (restrictOn s t D') a i ≤ marginalGain g s a i :=
      hg.orthant_submodular (le_restrictOn hst D') hprev_none i
    have hih := ih hD'
    have hadd := add_marginalGain g (restrictOn s t D') a i
    rw [hins, Finset.sum_insert ha, hti]
    simp only [Option.elim_some]
    linarith

/-- **Lemma 1** (`lem1` in `main.tex`, lines 325–331; Tang et al. 2021): for any $k$-submodular
function `g` and `s ≤ t`, `g t ≤ g s + ∑_{x ∈ E(t) \ E(s)} Δ_{x, t(x)} g(s)`. -/
theorem lemma1_ksubmodular_upper [Fintype α] [DecidableEq α] {g : KSet α k → ℝ}
    (hg : IsKSubmodular g) {s t : KSet α k} (hst : s ≤ t) :
    g t ≤ g s + ∑ x ∈ t.support \ s.support, (t x).elim 0 (fun i ↦ marginalGain g s x i) := by
  have hfull : restrictOn s t (t.support \ s.support) = t := by
    apply KSet.ext
    intro x
    change (if x ∈ t.support \ s.support then t x else s x) = t x
    by_cases hx : x ∈ t.support \ s.support
    · simp only [hx, ite_true]
    · simp only [hx, ite_false]
      rw [Finset.mem_sdiff, KSet.mem_support, KSet.mem_support, not_and_or, not_not] at hx
      cases hsx : s x with
      | some i => exact (hst x i hsx).symm
      | none =>
        rcases hx with htn | hsn
        · exact (Option.not_isSome_iff_eq_none.mp htn).symm
        · simp only [hsx, Option.isSome_none, Bool.false_eq_true] at hsn
  simpa only [hfull] using lemma1_aux hg hst (t.support \ s.support) Finset.Subset.rfl

/-- Singleton-sum upper bound: for any normalized $k$-submodular `g`,
`g t ≤ ∑_{x ∈ E(t)} g((x, t(x)))`. -/
theorem ksubmodular_le_sum_singletons [Fintype α] [DecidableEq α] {g : KSet α k → ℝ}
    (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (t : KSet α k) :
    g t ≤ ∑ x ∈ t.support, (t x).elim 0 (fun i ↦ g (KSet.single x i)) := by
  have h := lemma1_ksubmodular_upper hg (bot_le (a := t))
  rw [hg0, zero_add, KSet.support_bot, Finset.sdiff_empty] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
  cases htx : t x with
  | none => rfl
  | some i => simp only [Option.elim_some, marginalGain_bot hg0]

/-- If every singleton `(x, i)` has value at most `M` (with `0 ≤ M`), then every $k$-set has value
at most `|α| * M` (`main.tex`, line 341). -/
theorem ksubmodular_le_card_mul_max_singleton [Fintype α] [DecidableEq α] {g : KSet α k → ℝ}
    (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : α, ∀ i : Fin k, g (KSet.single x i) ≤ M) (t : KSet α k) :
    g t ≤ (Fintype.card α : ℝ) * M := by
  calc g t
      ≤ ∑ x ∈ t.support, (t x).elim 0 (fun i ↦ g (KSet.single x i)) :=
        ksubmodular_le_sum_singletons hg hg0 t
    _ ≤ ∑ _x ∈ t.support, M := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        cases htx : t x with
        | none => exact hM0
        | some i => exact hM x i
    _ = (t.support.card : ℝ) * M := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card α : ℝ) * M := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.card_support_le) hM0

/-- Density upper bound: if `g((x, i)) ≤ κ * w(x)` for all `(x, i)` and `w ≥ 0`, then
`g t ≤ κ * w(t)`. -/
theorem ksubmodular_le_kappa_mul_weight [Fintype α] [DecidableEq α] {g : KSet α k → ℝ}
    {w : α → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hw : ∀ x, 0 ≤ w x) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : α, ∀ i : Fin k, g (KSet.single x i) ≤ κ * w x) (t : KSet α k) :
    g t ≤ κ * t.weight w := by
  calc g t
      ≤ ∑ x ∈ t.support, (t x).elim 0 (fun i ↦ g (KSet.single x i)) :=
        ksubmodular_le_sum_singletons hg hg0 t
    _ ≤ ∑ x ∈ t.support, κ * w x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        cases htx : t x with
        | none => exact mul_nonneg hκ0 (hw x)
        | some i => exact hκ x i
    _ = κ * ∑ x ∈ t.support, w x := by rw [← Finset.mul_sum]
    _ = κ * t.weight w := by rw [KSet.weight_eq_sum_support]

end Lemma1

/-! ## Crawford's Reduction (`main.tex`, lines 333–355) -/

section Crawford

variable {α : Type u} {k : ℕ}

private theorem univ_prod_fin_nonempty [Fintype α] [Nonempty α] (hk : 0 < k) :
    (Finset.univ : Finset (α × Fin k)).Nonempty :=
  ⟨(Nonempty.some ‹Nonempty α›, ⟨0, hk⟩), Finset.mem_univ _⟩

/-- Maximum singleton value `M = max_{x ∈ α, i ∈ Fin k} g((x, i))`. -/
noncomputable def maxSingletonVal [Fintype α] [Nonempty α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) : ℝ :=
  Finset.univ.sup' (univ_prod_fin_nonempty hk)
    (fun p : α × Fin k ↦ g (KSet.single p.1 p.2))

/-- Every singleton value is at most `maxSingletonVal`. -/
theorem le_maxSingletonVal [Fintype α] [Nonempty α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (x : α) (i : Fin k) :
    g (KSet.single x i) ≤ maxSingletonVal hk g :=
  Finset.le_sup' (fun p : α × Fin k ↦ g (KSet.single p.1 p.2)) (Finset.mem_univ (x, i))

/-- Some singleton attains `maxSingletonVal`. -/
theorem exists_eq_maxSingletonVal [Fintype α] [Nonempty α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) :
    ∃ x : α, ∃ i : Fin k, g (KSet.single x i) = maxSingletonVal hk g := by
  obtain ⟨⟨x, i⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' (univ_prod_fin_nonempty hk)
    (fun p : α × Fin k ↦ g (KSet.single p.1 p.2))
  exact ⟨x, i, hmax.symm⟩

/-- Number of threshold guesses `⌊log_{1+ε} n⌋ + 1` used by Crawford's reduction. -/
noncomputable def crawfordNumThresholds (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / Real.log (1 + ε)) + 1

/-- Threshold grid `τ_j = (1 + ε)^j * M` for `j = 0, ..., ⌊log_{1+ε} n⌋`. -/
noncomputable def crawfordThresholds (M ε : ℝ) (n : ℕ) : List ℝ :=
  (List.range (crawfordNumThresholds n ε)).map (fun j ↦ (1 + ε) ^ j * M)

/-- Helper selecting a list element maximizing `g`. -/
private noncomputable def argmaxList (g : KSet α k → ℝ) : List (KSet α k) → KSet α k → KSet α k
  | [], best => best
  | s :: rest, best => by
    classical
    exact argmaxList g rest (if g best < g s then s else best)

private theorem le_argmaxList (g : KSet α k → ℝ) (l : List (KSet α k)) (best : KSet α k) :
    g best ≤ g (argmaxList g l best) ∧ ∀ s ∈ l, g s ≤ g (argmaxList g l best) := by
  induction l generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | cons a rest ih =>
    classical
    simp only [argmaxList]
    set next := if g best < g a then a else best
    have hbest : g best ≤ g next := by
      dsimp only [next]
      split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have ha : g a ≤ g next := by
      dsimp only [next]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    obtain ⟨h1, h2⟩ := ih next
    refine ⟨hbest.trans h1, fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ha.trans h1
    · exact h2 s hs'

/-- Crawford's reduction converting a $k$-SC threshold oracle `alg : ℝ → KSet α k` into a U$k$-SM
algorithm by running `alg` on `τ_j = (1 + ε)^j * M` and returning the best $k$-set. -/
noncomputable def crawfordReduction [Fintype α] [Nonempty α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (alg : ℝ → KSet α k) (ε : ℝ) : KSet α k :=
  let M := maxSingletonVal hk g
  argmaxList g ((crawfordThresholds M ε (Fintype.card α)).map alg) ⊥

/-- Crawford's reduction invokes `alg` exactly `⌊log_{1+ε} |α|⌋ + 1` times. -/
theorem crawford_reduction_calls_eq (M ε : ℝ) (n : ℕ) :
    (crawfordThresholds M ε n).length =
      Nat.floor (Real.log (n : ℝ) / Real.log (1 + ε)) + 1 := by
  simp only [crawfordThresholds, crawfordNumThresholds, List.length_map, List.length_range]

/-- **Crawford's Reduction** (Section 2, `main.tex`, lines 333–336; Crawford 2023): given any
algorithm `alg` achieving utility `≥ β * τ` on every feasible threshold `τ ≥ 0` and any `ε > 0`,
`crawfordReduction` returns a $k$-set with value at least `(β / (1 + ε)) * g sOpt` using
`⌊log_{1+ε} n⌋ + 1` calls to `alg`. -/
theorem crawford_reduction [Fintype α] [Nonempty α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hg_nonneg : ∀ s, 0 ≤ g s)
    {alg : ℝ → KSet α k} {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (halg : ∀ τ : ℝ, 0 ≤ τ → (∃ s : KSet α k, IsFeasible g τ s) → β * τ ≤ g (alg τ))
    (sOpt : KSet α k) (hsOpt : ∀ s : KSet α k, g s ≤ g sOpt) :
    β / (1 + ε) * g sOpt ≤ g (crawfordReduction hk g alg ε) := by
  set M := maxSingletonVal hk g
  set n := Fintype.card α
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x, i, hxi⟩ := exists_eq_maxSingletonVal hk g
    dsimp only [M]
    rw [← hxi]
    exact hg_nonneg _
  have hM_le_opt : M ≤ g sOpt := by
    obtain ⟨x, i, hxi⟩ := exists_eq_maxSingletonVal hk g
    dsimp only [M]
    rw [← hxi]
    exact hsOpt _
  have hopt_le_nM : g sOpt ≤ (n : ℝ) * M :=
    ksubmodular_le_card_mul_max_singleton hg hg0 hM_nonneg (le_maxSingletonVal hk g) sOpt
  by_cases hM0 : M = 0
  · have hopt0 : g sOpt = 0 :=
      le_antisymm (by simpa only [hM0, mul_zero] using hopt_le_nM) (hg_nonneg sOpt)
    rw [hopt0, mul_zero]
    have hbot := (le_argmaxList g ((crawfordThresholds M ε n).map alg) ⊥).1
    rwa [hg0] at hbot
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    have hopt_pos : 0 < g sOpt := lt_of_lt_of_le hM_pos hM_le_opt
    have h1ε_gt : 1 < 1 + ε := by linarith
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hlog1ε_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hratio_ge : 1 ≤ g sOpt / M := (one_le_div hM_pos).mpr hM_le_opt
    have hratio_le : g sOpt / M ≤ (n : ℝ) := (div_le_iff₀ hM_pos).mpr hopt_le_nM
    have hlog_nonneg : 0 ≤ Real.log (g sOpt / M) / Real.log (1 + ε) :=
      div_nonneg (Real.log_nonneg hratio_ge) (le_of_lt hlog1ε_pos)
    set j : ℕ := Nat.floor (Real.log (g sOpt / M) / Real.log (1 + ε))
    have hj_le_log : (j : ℝ) ≤ Real.log (g sOpt / M) / Real.log (1 + ε) :=
      Nat.floor_le hlog_nonneg
    have hlog_lt_succ : Real.log (g sOpt / M) / Real.log (1 + ε) < (j : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj_le_num : j < crawfordNumThresholds n ε := by
      have hlog_mono : Real.log (g sOpt / M) / Real.log (1 + ε) ≤
          Real.log (n : ℝ) / Real.log (1 + ε) :=
        div_le_div_of_nonneg_right (Real.log_le_log (div_pos hopt_pos hM_pos) hratio_le)
          (le_of_lt hlog1ε_pos)
      have hfl : j ≤ Nat.floor (Real.log (n : ℝ) / Real.log (1 + ε)) :=
        Nat.floor_mono hlog_mono
      dsimp only [crawfordNumThresholds]
      omega
    set τj : ℝ := (1 + ε) ^ j * M
    have hτj_mem : τj ∈ crawfordThresholds M ε n := by
      simp only [crawfordThresholds, List.mem_map, List.mem_range]
      exact ⟨j, hj_le_num, rfl⟩
    have hτj_nonneg : 0 ≤ τj := mul_nonneg (pow_nonneg (le_of_lt h1ε_pos) j) hM_nonneg
    have hτj_le_opt : τj ≤ g sOpt := by
      have h1 : Real.log (1 + ε) * (j : ℝ) ≤ Real.log (g sOpt / M) := by
        rw [mul_comm]
        exact (le_div_iff₀ hlog1ε_pos).mp hj_le_log
      have h2 : Real.exp (Real.log (1 + ε) * (j : ℝ)) ≤ Real.exp (Real.log (g sOpt / M)) :=
        Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hopt_pos hM_pos), ← Real.rpow_def_of_pos h1ε_pos,
        Real.rpow_natCast] at h2
      exact (le_div_iff₀ hM_pos).mp h2
    have hopt_lt_next : g sOpt < (1 + ε) * τj := by
      have h1 : Real.log (g sOpt / M) < Real.log (1 + ε) * ((j : ℝ) + 1) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hlog1ε_pos).mp hlog_lt_succ
      have h2 : Real.exp (Real.log (g sOpt / M)) < Real.exp (Real.log (1 + ε) * ((j : ℝ) + 1)) :=
        Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (div_pos hopt_pos hM_pos), ← Real.rpow_def_of_pos h1ε_pos,
        show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_succ'] at h2
      have h3 := (div_lt_iff₀ hM_pos).mp h2
      simpa only [τj, mul_assoc] using h3
    have halg_j : β * τj ≤ g (alg τj) := halg τj hτj_nonneg ⟨sOpt, hτj_le_opt⟩
    have hmem_alg : alg τj ∈ (crawfordThresholds M ε n).map alg :=
      List.mem_map_of_mem hτj_mem
    have hbest : g (alg τj) ≤ g (crawfordReduction hk g alg ε) :=
      (le_argmaxList g ((crawfordThresholds M ε n).map alg) ⊥).2 (alg τj) hmem_alg
    have hdiv_le : g sOpt / (1 + ε) ≤ τj :=
      (div_le_iff₀ h1ε_pos).mpr (by linarith)
    calc β / (1 + ε) * g sOpt
        = β * (g sOpt / (1 + ε)) := by ring
      _ ≤ β * τj := mul_le_mul_of_nonneg_left hdiv_le hβ
      _ ≤ g (alg τj) := halg_j
      _ ≤ g (crawfordReduction hk g alg ε) := hbest

/-- Corollary matching `main.tex` line 333: for `0 ≤ β ≤ 1` and `ε > 0`, Crawford's reduction
gives a `(β - ε)`-approximation for U$k$-SM. -/
theorem crawford_reduction_sub_eps [Fintype α] [Nonempty α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hg_nonneg : ∀ s, 0 ≤ g s)
    {alg : ℝ → KSet α k} {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    (halg : ∀ τ : ℝ, 0 ≤ τ → (∃ s : KSet α k, IsFeasible g τ s) → β * τ ≤ g (alg τ))
    (sOpt : KSet α k) (hsOpt : ∀ s : KSet α k, g s ≤ g sOpt) :
    (β - ε) * g sOpt ≤ g (crawfordReduction hk g alg ε) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hcoef : β - ε ≤ β / (1 + ε) := by
    rw [le_div_iff₀ h1ε]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoef (hg_nonneg sOpt)).trans
    (crawford_reduction hg hg0 hg_nonneg hβ0 hε halg sOpt hsOpt)

/-- Capped modular function `s ↦ min (∑_{x ∈ E(s)} u x) C` is monotone $k$-submodular
for `u ≥ 0`. -/
private theorem isKSubmodular_min_weight [Fintype α] {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) (C : ℝ) :
    IsKSubmodular (fun s : KSet α k ↦ min (s.weight u) C) := by
  intro s t
  dsimp only
  have hsum : (s ⊓ t).weight u + (s.kJoin t).weight u ≤ s.weight u + t.weight u := by
    simp only [KSet.weight_eq_sum_ite]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hx := hu x
    have hinf : (s ⊓ t) x = if s x = t x then s x else none := KSet.inf_apply s t x
    have hjoin : (s.kJoin t) x = match s x, t x with
      | none, b => b
      | a, none => a
      | some i, some j => if i = j then some i else none := KSet.kJoin_apply s t x
    rcases hs : s x with _ | i <;> rcases ht : t x with _ | j
    · simp only [hinf, hjoin, hs, ht, ite_true, Option.isSome_none, Bool.false_eq_true, ite_false,
        add_zero, le_refl]
    · simp only [hinf, hjoin, hs, ht, reduceCtorEq, ite_false, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ite_true, zero_add, le_refl]
    · simp only [hinf, hjoin, hs, ht, reduceCtorEq, ite_false, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ite_true, zero_add, add_zero, le_refl]
    · by_cases hij : i = j
      · subst hij
        simp only [hinf, hjoin, hs, ht, ite_true, Option.isSome_some, le_refl]
      · simp only [hinf, hjoin, hs, ht, Option.some.injEq, hij, ite_false, Option.isSome_none,
          Option.isSome_some, Bool.false_eq_true, ite_true, add_zero]
        linarith
  have hinf_le_s : (s ⊓ t).weight u ≤ s.weight u := KSet.weight_mono hu inf_le_left
  have hinf_le_t : (s ⊓ t).weight u ≤ t.weight u := KSet.weight_mono hu inf_le_right
  have hmin1 : min ((s ⊓ t).weight u) C ≤ min (s.weight u) C := min_le_min_right C hinf_le_s
  have hmin2 : min ((s ⊓ t).weight u) C ≤ min (t.weight u) C := min_le_min_right C hinf_le_t
  rcases le_total (s.weight u) C with hsC | hCs <;>
    rcases le_total (t.weight u) C with htC | hCt
  · rw [min_eq_left hsC, min_eq_left htC]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hsum
  · rw [min_eq_left hsC, min_eq_right hCt]
    exact add_le_add (by rwa [min_eq_left hsC] at hmin1) (min_le_right _ _)
  · rw [min_eq_right hCs, min_eq_left htC, add_comm C]
    exact add_le_add (by rwa [min_eq_left htC] at hmin2) (min_le_right _ _)
  · rw [min_eq_right hCs, min_eq_right hCt]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)

/-- Counterexample showing why the literal wording at `main.tex:335` (exact `β`-approximation
instead of `(β - ε)`-approximation from `main.tex:333`) cannot hold for any finite
threshold-multiplier grid `R : Finset ℝ`: for any `β ∈ (0, 1)` and any finite `R`, there is a
normalized, non-negative, monotone $2$-submodular function `g` on `Fin 3` with `maxSingletonVal = 1`
and `OPT > 0`, together with a valid `(1, β)`-bicriteria algorithm `alg` for uniform cost `w = 1`,
such that `g (alg (r * M)) < β * OPT` for every `r ∈ R`. -/
theorem crawford_exact_beta_counterexample {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (R : Finset ℝ) :
    ∃ (g : KSet (Fin 3) 2 → ℝ) (alg : ℝ → KSet (Fin 3) 2) (sOpt : KSet (Fin 3) 2),
      IsKSubmodular g ∧ g ⊥ = 0 ∧ (∀ s, 0 ≤ g s) ∧ Monotone g ∧
      (∀ s, g s ≤ g sOpt) ∧ 0 < g sOpt ∧
      (∀ τ : ℝ, 0 ≤ τ → (∃ s, IsFeasible g τ s) →
        IsBicriteriaApprox g (fun _ ↦ (1 : ℝ)) τ 1 β (alg τ)) ∧
      ∀ r ∈ R, g (alg (r * maxSingletonVal (by decide : 0 < 2) g)) < β * g sOpt := by
  classical
  have hinv_gt : 1 < min (2 : ℝ) (1 / β) := lt_min (by norm_num) ((one_lt_div hβ0).mpr hβ1)
  have hinf' : (Set.Ioo (1 : ℝ) (min 2 (1 / β))).Infinite := Set.Ioo_infinite hinv_gt
  obtain ⟨c, hc_mem, hc_not⟩ := hinf'.exists_notMem_finset R
  have hc1 : 1 < c := hc_mem.1
  have hc2 : c < 2 := lt_of_lt_of_le hc_mem.2 (min_le_left _ _)
  have hβc_lt1 : β * c < 1 := by
    have hc_inv : c < 1 / β := lt_of_lt_of_le hc_mem.2 (min_le_right _ _)
    exact (lt_div_iff₀' hβ0).mp hc_inv
  let Rlt' : Finset ℝ := R.filter (fun r ↦ r < c)
  let rM : ℝ := if h : Rlt'.Nonempty then max 1 (Rlt'.max' h) else 1
  have hrM_ge1 : 1 ≤ rM := by
    dsimp only [rM]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hrM_lt : rM < c := by
    dsimp only [rM]
    split_ifs with h
    · exact max_lt hc1 (Finset.mem_filter.mp (Rlt'.max'_mem h)).2
    · exact hc1
  have hle_rM : ∀ r ∈ R, r < c → r ≤ rM := by
    intro r hr hlt
    have hr' : r ∈ Rlt' := Finset.mem_filter.mpr ⟨hr, hlt⟩
    dsimp only [rM]
    rw [dite_eq_left ⟨r, hr'⟩]
    exact (Finset.le_max' Rlt' r hr').trans (le_max_right _ _)
  let δ : ℝ := (β * rM + β * c) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < β * rM := mul_pos hβ0 (by linarith)
    have : 0 < β * c := mul_pos hβ0 (by linarith)
    dsimp only [δ]
    linarith
  have hβrM_lt_δ : β * rM < δ := by
    have : β * rM < β * c := mul_lt_mul_of_pos_left hrM_lt hβ0
    dsimp only [δ]
    linarith
  have hδ_lt_βc : δ < β * c := by
    have : β * rM < β * c := mul_lt_mul_of_pos_left hrM_lt hβ0
    dsimp only [δ]
    linarith
  have hδ_lt_1 : δ < 1 := hδ_lt_βc.trans hβc_lt1
  let u : Fin 3 → ℝ
    | 0 => 1
    | 1 => c - 1
    | 2 => δ
  have hu : ∀ x : Fin 3, 0 ≤ u x := by
    intro x
    fin_cases x <;> dsimp only [u] <;> linarith
  let g : KSet (Fin 3) 2 → ℝ := fun s ↦ min (s.weight u) c
  let sOpt : KSet (Fin 3) 2 := (KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 0
  let sSmall : KSet (Fin 3) 2 := KSet.single (2 : Fin 3) (0 : Fin 2)
  have hg_bot : g ⊥ = 0 := by
    dsimp only [g]
    rw [KSet.weight_bot, min_eq_left (by linarith)]
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ le_min (KSet.weight_nonneg hu s) (by linarith)
  have hg_mono : Monotone g := fun s₁ s₂ h ↦ min_le_min_right c (KSet.weight_mono hu h)
  have hg_sOpt : g sOpt = c := by
    dsimp only [g, sOpt]
    have hnone : KSet.single (0 : Fin 3) (0 : Fin 2) (1 : Fin 3) = none := by decide
    rw [KSet.weight_insert_of_none u hnone, KSet.weight_single]
    dsimp only [u]
    rw [show (1 : ℝ) + (c - 1) = c by ring, min_self]
  have hg_sSmall : g sSmall = δ := by
    dsimp only [g, sSmall]
    rw [KSet.weight_single]
    dsimp only [u]
    exact min_eq_left (le_of_lt (hδ_lt_1.trans hc1))
  have hg_le_opt : ∀ s, g s ≤ g sOpt := fun s ↦ by rw [hg_sOpt]; exact min_le_right _ _
  have hM_eq : maxSingletonVal (by decide : 0 < 2) g = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      dsimp only [g]
      rw [KSet.weight_single]
      refine (min_le_left _ _).trans ?_
      rcases p with ⟨x, i⟩
      fin_cases x <;> dsimp only [u] <;> linarith
    · have h0 := le_maxSingletonVal (by decide : 0 < 2) g 0 0
      dsimp only [g] at h0
      rw [KSet.weight_single] at h0
      dsimp only [u] at h0
      rwa [min_eq_left (le_of_lt hc1)] at h0
  -- Define the adversarial `(1, β)`-bicriteria algorithm `alg`.
  let alg : ℝ → KSet (Fin 3) 2 := fun τ ↦
    if τ ≤ 0 then ⊥
    else if β * τ ≤ δ then sSmall
    else if τ ≤ c then sOpt
    else ⊥
  refine ⟨g, alg, sOpt, isKSubmodular_min_weight hu c, hg_bot, hg_nonneg, hg_mono,
    hg_le_opt, by rw [hg_sOpt]; linarith, ?_, ?_⟩
  · intro τ hτ0 hfeas
    have hτc : τ ≤ c := by
      obtain ⟨s, hs⟩ := hfeas
      exact hs.trans ((hg_le_opt s).trans (le_of_eq hg_sOpt))
    dsimp only [alg]
    split_ifs with h1 h2
    · have hτeq : τ = 0 := le_antisymm h1 hτ0
      refine IsBicriteriaApprox.mk (fun v _ ↦ ?_) (by rw [hτeq, mul_zero, hg_bot])
      rw [KSet.weight_bot, one_mul]
      exact KSet.weight_nonneg (fun _ ↦ by norm_num) v
    · refine IsBicriteriaApprox.mk (fun v hv ↦ ?_) (by rw [hg_sSmall]; exact h2)
      have hv_ne : v ≠ ⊥ := hv.1.ne_bot_of_pos hg_bot (lt_of_not_ge h1)
      have hsupp : v.support.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hv_ne
        apply KSet.ext
        intro x
        rw [KSet.bot_apply, ← KSet.not_mem_support_iff, hemp]
        exact Finset.notMem_empty x
      obtain ⟨x, hx⟩ := hsupp
      rw [one_mul]
      have hsSmall_w : sSmall.weight (fun _ ↦ (1 : ℝ)) = 1 := by
        dsimp only [sSmall]
        rw [KSet.weight_single]
      rw [hsSmall_w]
      exact KSet.le_weight_of_mem_support (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num) hx
    · refine ⟨fun v hv ↦ ?_, ?_⟩
      · have h2le : (2 : ℝ) ≤ v.weight (fun _ ↦ (1 : ℝ)) := by
          by_contra hlt
          push Not at hlt
          have hcard : v.support.card < 2 := by
            rw [KSet.weight_eq_sum_support, Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
            exact_mod_cast hlt
          have hgv_le1 : g v ≤ 1 := by
            have hle1 : v.support.card ≤ 1 := by omega
            dsimp only [g]
            refine (min_le_left _ _).trans ?_
            rw [KSet.weight_eq_sum_support]
            calc ∑ x ∈ v.support, u x
                ≤ ∑ _x ∈ v.support, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  fin_cases x <;> dsimp only [u] <;> linarith
              _ = (v.support.card : ℝ) := by simp
              _ ≤ 1 := by exact_mod_cast hle1
          have hτ_le1 : τ ≤ 1 := hv.1.trans hgv_le1
          have hβτ : β * τ ≤ δ := by
            have h1' : β * τ ≤ β * 1 := mul_le_mul_of_nonneg_left hτ_le1 (le_of_lt hβ0)
            have h2' : β * 1 ≤ β * rM := mul_le_mul_of_nonneg_left hrM_ge1 (le_of_lt hβ0)
            linarith
          exact h2 hβτ
        rw [one_mul]
        have hsOpt_w : sOpt.weight (fun _ ↦ (1 : ℝ)) = 2 := by
          dsimp only [sOpt]
          have hnone : KSet.single (0 : Fin 3) (0 : Fin 2) (1 : Fin 3) = none := by decide
          rw [KSet.weight_insert_of_none _ hnone, KSet.weight_single]
          norm_num
        rw [hsOpt_w]
        exact h2le
      · rw [hg_sOpt]
        nlinarith
  · intro r hr
    rw [hM_eq, mul_one, hg_sOpt]
    dsimp only [alg]
    split_ifs with h1 h2 h3
    · rw [hg_bot]
      exact mul_pos hβ0 (by linarith)
    · rw [hg_sSmall]
      exact hδ_lt_βc
    · exfalso
      have hrc : r < c := lt_of_le_of_ne h3 fun heq ↦ hc_not (heq ▸ hr)
      have hle := hle_rM r hr hrc
      have : β * r ≤ δ := (mul_le_mul_of_nonneg_left hle (le_of_lt hβ0)).trans (le_of_lt hβrM_lt_δ)
      exact h2 this
    · rw [hg_bot]
      exact mul_pos hβ0 (by linarith)

end Crawford

end Papers.arxiv_2312_03593
