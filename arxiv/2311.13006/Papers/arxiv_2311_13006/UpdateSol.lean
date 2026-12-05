module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Agarwal, Eric Balkanski,
   "Learning-Augmented Dynamic Submodular Maximization", arXiv:2311.13006,
   https://arxiv.org/abs/2311.13006. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2311_13006.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix B: Dynamic Threshold Solution Invariants and Threshold Completion

Formalizes the compiled proof from Appendix B (`main.tex`,
lines 635–676) of Arpit Agarwal and Eric Balkanski, *Learning-Augmented Dynamic Submodular
Maximization* (`arXiv:2311.13006`), together with the threshold-greedy completion subroutine
used by `UpdateSol`:

* `sequential_threshold_lower_bound` and `dynamic_sol_value_ge_card_mul_threshold`
  (`\dynamicthres*` Part 1, `main.tex:641-645`): if each element added to a solution had marginal
  gain at least `τ` (in particular `γ / (2k)`), then after any subsequent deletions the surviving
  solution `SOL_t` satisfies `f(SOL_t) ≥ τ · |SOL_t|`.
* `dynamic_threshold_marginal_upper_bound` (`\dynamicthres*` Part 2, `main.tex:648-676`): under
  the Lattanzi et al. (2020) Theorem 5.1 snapshot invariants, if `|SOL_t| < (1 - ε)k`, then for
  every `S ⊆ V`, `f_{SOL_t}(S) ≤ |S| · (γ / (2k)) + ε · ((1 + ε)/(1 - ε)) · γ`.
* `counterexample_dynamic_threshold_slack`: formalization-note counterexample comparing the
  `ε · γ` slack stated at `main.tex:649` with the `ε · ((1 + ε)/(1 - ε)) · γ` bound proved at
  `main.tex:672`.
* `thresholdComplete`: threshold-greedy completion from an initial set `init` over a candidate
  list `cand`, with cardinality, value-gain, and residual-marginal guarantees.
* `updatesol_nonvacuity_witness`: concrete intended-domain witness inhabiting all Appendix B
  hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_2311_13006

open Cslib.Algorithms.Lean.Submodular

/-! ## Dynamic threshold solution invariants (`\dynamicthres*`, `main.tex:638-676`) -/

section DynamicThreshold

variable {α : Type*} [DecidableEq α]

/-- **Sequential Threshold Lower Bound under Deletions** (`\dynamicthres*` Part 1,
`main.tex:641-645`; also used in Appendix C, `main.tex:831-836`):
if elements were added sequentially along a duplicate-free list `L` so that each element `L.get i`
had marginal gain at least `τ` relative to a partial solution `P i` containing all earlier
retained elements `(L.take i).toFinset ∩ sol`, then submodularity ensures
`f(sol) ≥ |sol| · τ`. -/
theorem sequential_threshold_lower_bound {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (L : List α) (hnd : L.Nodup) (P : Fin L.length → Finset α)
    (sol : Finset α) (hsol_sub : sol ⊆ L.toFinset)
    (hdel : ∀ i : Fin L.length, L.get i ∈ sol → (L.take i.1).toFinset ∩ sol ⊆ P i)
    (τ : ℝ) (hgain : ∀ i : Fin L.length, L.get i ∈ sol → τ ≤ marginalGain f (P i) (L.get i)) :
    (sol.card : ℝ) * τ ≤ f sol := by
  let D : Finset α := L.toFinset \ sol
  have hEq : L.toFinset \ D = sol := by
    ext x
    simp only [D, Finset.mem_sdiff]
    exact ⟨fun ⟨hxL, hnot⟩ ↦ by_contra fun hxS ↦ hnot ⟨hxL, hxS⟩,
      fun hxS ↦ ⟨hsol_sub hxS, fun h ↦ h.2 hxS⟩⟩
  have htele := telescoping_sdiff_eq_sum f D L hnd
  rw [hEq] at htele
  have hterm :
      ∀ i : Fin L.length,
        (if L.get i ∈ sol then τ else 0) ≤
          if L.get i ∉ D then marginalGain f ((L.take i.1).toFinset \ D) (L.get i) else 0 := by
    intro i
    have hmemL : L.get i ∈ L.toFinset := List.mem_toFinset.mpr (List.get_mem L i)
    have hiff : L.get i ∉ D ↔ L.get i ∈ sol := by
      simp [D]
    by_cases hmem : L.get i ∈ sol
    · have hnotD : L.get i ∉ D := hiff.mpr hmem
      simp only [hmem, hnotD, ↓reduceIte]
      have hprefixEq : (L.take i.1).toFinset \ D = (L.take i.1).toFinset ∩ sol := by
        ext x
        simp only [D, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨hxT, hnot⟩
          have hxL : x ∈ L.toFinset :=
            List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hxT))
          exact ⟨hxT, by_contra fun hxS ↦ hnot ⟨hxL, hxS⟩⟩
        · rintro ⟨hxT, hxS⟩
          exact ⟨hxT, fun h ↦ h.2 hxS⟩
      rw [hprefixEq]
      exact (hgain i hmem).trans (hf.marginalGain_le_of_monotone hmono (L.get i) (hdel i hmem))
    · have hD : L.get i ∈ D := not_not.mp (mt hiff.mp hmem)
      simp only [hmem, hD, not_true_eq_false, ↓reduceIte, le_rfl]
  have hsum :
      (∑ i : Fin L.length, if L.get i ∈ sol then τ else 0) ≤ f sol - f ∅ := by
    rw [htele]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hcount :
      (Finset.univ.filter fun i : Fin L.length ↦ L.get i ∈ sol).card = sol.card := by
    refine Finset.card_bij (fun i _ ↦ L.get i) ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact (List.nodup_iff_injective_get.mp hnd) hij
    · intro x hx
      have hxL : x ∈ L := List.mem_toFinset.mp (hsol_sub hx)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hxL
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩
  have hsum_eq :
      (∑ i : Fin L.length, if L.get i ∈ sol then τ else 0) = (sol.card : ℝ) * τ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount]
  linarith

/-- Specialization of `sequential_threshold_lower_bound` to threshold `τ = γ / (2k)`
(`\dynamicthres*` Part 1, `main.tex:641-645`). -/
theorem dynamic_sol_value_ge_card_mul_threshold {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (L : List α) (hnd : L.Nodup) (P : Fin L.length → Finset α)
    (sol : Finset α) (hsol_sub : sol ⊆ L.toFinset)
    (hdel : ∀ i : Fin L.length, L.get i ∈ sol → (L.take i.1).toFinset ∩ sol ⊆ P i)
    (γ : ℝ) (k : ℕ)
    (hgain : ∀ i : Fin L.length, L.get i ∈ sol →
      γ / (2 * (k : ℝ)) ≤ marginalGain f (P i) (L.get i)) :
    (γ / (2 * (k : ℝ))) * (sol.card : ℝ) ≤ f sol := by
  have h := sequential_threshold_lower_bound hf hmono hf0 L hnd P sol hsol_sub hdel
    (γ / (2 * (k : ℝ))) hgain
  linarith

/-- **Dynamic Threshold Marginal Upper Bound** (`\dynamicthres*` Part 2, `main.tex:648-676`):
given the Lattanzi et al. (2020) Theorem 5.1 snapshot `X ⊇ sol` satisfying
`|sol| ≥ (1 - ε)|X|`, `f(sol) ≥ (1 - ε) f(X)`, `f(sol) ≤ (1 + ε) γ`, and the Case-2 marginal
bound `|X| < k → ∀ e ∈ V \ sol, f_X(e) ≤ γ / (2k)`, whenever `|sol| < (1 - ε)k` we have
`f_{sol}(S) ≤ |S| · (γ / (2k)) + ε · ((1 + ε)/(1 - ε)) · γ` for every `S ⊆ V`. -/
theorem dynamic_threshold_marginal_upper_bound {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f)
    {V sol X : Finset α} (hsolX : sol ⊆ X)
    {k : ℕ} (hk : 0 < k) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcardX : (1 - ε) * (X.card : ℝ) ≤ (sol.card : ℝ))
    (hfX : (1 - ε) * f X ≤ f sol)
    (hfsol : f sol ≤ (1 + ε) * γ)
    (hcase2 : X.card < k → ∀ e ∈ V \ sol, marginalGain f X e ≤ γ / (2 * (k : ℝ)))
    (hsmall : (sol.card : ℝ) < (1 - ε) * (k : ℝ)) :
    ∀ S ⊆ V,
      setMarginalGain f sol S ≤
        (S.card : ℝ) * (γ / (2 * (k : ℝ))) + ε * ((1 + ε) / (1 - ε)) * γ := by
  intro S hSV
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hXlt_real : (X.card : ℝ) < (k : ℝ) := by
    have hmul : (1 - ε) * (X.card : ℝ) < (1 - ε) * (k : ℝ) := lt_of_le_of_lt hcardX hsmall
    exact (mul_lt_mul_iff_right₀ h1mε).mp hmul
  have hXlt : X.card < k := by exact_mod_cast hXlt_real
  have hfX_le : f X ≤ ((1 + ε) / (1 - ε)) * γ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mε]
    linarith
  have hstep1 : f (sol ∪ S) - f sol ≤ f (X ∪ S) - f sol :=
    sub_le_sub_right (hmono (Finset.union_subset_union_left hsolX)) (f sol)
  have hstep2 : f (X ∪ S) - f X ≤ ∑ e ∈ S, marginalGain f X e := by
    rw [← setMarginalGain_eq]
    exact setMarginalGain_le_sum_marginalGain hf hmono X S
  have hsum_le : ∑ e ∈ S, marginalGain f X e ≤ (S.card : ℝ) * (γ / (2 * (k : ℝ))) := by
    have hτ_nonneg : 0 ≤ γ / (2 * (k : ℝ)) := by positivity
    calc
      ∑ e ∈ S, marginalGain f X e ≤ ∑ _e ∈ S, (γ / (2 * (k : ℝ))) := by
        refine Finset.sum_le_sum fun e heS ↦ ?_
        by_cases heSol : e ∈ sol
        · rw [marginalGain_of_mem (hsolX heSol)]
          exact hτ_nonneg
        · exact hcase2 hXlt e (Finset.mem_sdiff.mpr ⟨hSV heS, heSol⟩)
      _ = (S.card : ℝ) * (γ / (2 * (k : ℝ))) := by simp
  have hdiff_le : f X - f sol ≤ ε * ((1 + ε) / (1 - ε)) * γ := by
    have h1 : f X - f sol ≤ ε * f X := by linarith
    have h2 : ε * f X ≤ ε * (((1 + ε) / (1 - ε)) * γ) :=
      mul_le_mul_of_nonneg_left hfX_le hε0
    linarith
  rw [setMarginalGain_eq]
  linarith

/-- Formalization note counterexample (`main.tex:649` vs `main.tex:672`):
under the exact snapshot hypotheses used in the proof of `\dynamicthres*` (`main.tex:660-675`),
the slack `ε · ((1 + ε)/(1 - ε)) · γ` proved at `main.tex:672` cannot in general be sharpened to
the `ε · γ` stated at `main.tex:649` without rescaling `ε`. -/
theorem counterexample_dynamic_threshold_slack :
    ∃ (f : Finset (Fin 3) → ℝ) (V sol X S : Finset (Fin 3)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧
        sol ⊆ X ∧ S ⊆ V ∧
        (1 - (1 / 2 : ℝ)) * (X.card : ℝ) ≤ (sol.card : ℝ) ∧
        (1 - (1 / 2 : ℝ)) * f X ≤ f sol ∧
        f sol ≤ (1 + (1 / 2 : ℝ)) * (2 : ℝ) ∧
        (X.card < 3 → ∀ e ∈ V \ sol, marginalGain f X e ≤ (2 : ℝ) / (2 * (3 : ℝ))) ∧
        (sol.card : ℝ) < (1 - (1 / 2 : ℝ)) * (3 : ℝ) ∧
        (S.card : ℝ) * ((2 : ℝ) / (2 * (3 : ℝ))) + (1 / 2 : ℝ) * (2 : ℝ) <
          setMarginalGain f sol S := by
  let w : Fin 3 → ℝ := ![3, 3, 0]
  let f : Finset (Fin 3) → ℝ := modularSum w
  have hw : ∀ x : Fin 3, 0 ≤ w x := by intro x; fin_cases x <;> norm_num [w]
  refine ⟨f, Finset.univ, {0}, {0, 1}, {1},
    isSubmodular_modularSum w, monotone_modularSum hw, by simp [f],
    by intro x hx; simp_all, Finset.subset_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ({0} : Finset (Fin 3)).card = 1 := by decide
    have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [h1, h2]
    norm_num
  · have hf0 : f {0} = 3 := by simp [f, modularSum, w]
    have hf01 : f {0, 1} = 6 := by
      have hne : (0 : Fin 3) ≠ 1 := by decide
      simp [f, modularSum, Finset.sum_pair hne, w]
      norm_num
    rw [hf0, hf01]
    norm_num
  · have hf0 : f {0} = 3 := by simp [f, modularSum, w]
    rw [hf0]
    norm_num
  · intro _ e he
    have he' : e = 1 ∨ e = 2 := by
      fin_cases e <;> simp_all
    rcases he' with rfl | rfl
    · have hmem : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
      rw [marginalGain_of_mem hmem]
      norm_num
    · have hins : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = Finset.univ := by decide
      have hval : f Finset.univ = 6 := by
        simp [f, modularSum, Fin.sum_univ_three, w]
        norm_num
      have hf01 : f {0, 1} = 6 := by
        have hne : (0 : Fin 3) ≠ 1 := by decide
        simp [f, modularSum, Finset.sum_pair hne, w]
        norm_num
      simp only [marginalGain, hins, hval, hf01]
      norm_num
  · have h1 : ({0} : Finset (Fin 3)).card = 1 := by decide
    rw [h1]
    norm_num
  · have hcard : ({1} : Finset (Fin 3)).card = 1 := by decide
    have hf0 : f {0} = 3 := by simp [f, modularSum, w]
    have hf01 : f ({0} ∪ {1}) = 6 := by
      have hu : ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} := by decide
      have hne : (0 : Fin 3) ≠ 1 := by decide
      rw [hu]
      simp [f, modularSum, Finset.sum_pair hne, w]
      norm_num
    rw [hcard, setMarginalGain_eq, hf01, hf0]
    norm_num

end DynamicThreshold

/-! ## Threshold-greedy completion subroutine (`UpdateSol` building block) -/

section ThresholdComplete

variable {α : Type*} [DecidableEq α]

/-- Single threshold-greedy step: insert `e` into `S` iff `|S| < k`, `e ∉ S`, and
`marginalGain f S e ≥ τ`. -/
noncomputable def thresholdStep (f : Finset α → ℝ) (τ : ℝ) (k : ℕ)
    (S : Finset α) (e : α) : Finset α := by
  classical
  exact if S.card < k ∧ e ∉ S ∧ τ ≤ marginalGain f S e then insert e S else S

/-- Threshold-greedy completion starting from `init` and scanning candidate list `cand`, adding
each element whose marginal gain is at least `τ` until cardinality `k` is reached. -/
noncomputable def thresholdComplete (f : Finset α → ℝ) (cand : List α) (τ : ℝ) (k : ℕ)
    (init : Finset α) : Finset α :=
  cand.foldl (thresholdStep f τ k) init

/-- `S` is always a subset of `thresholdStep f τ k S e`. -/
theorem subset_thresholdStep (f : Finset α → ℝ) (τ : ℝ) (k : ℕ) (S : Finset α) (e : α) :
    S ⊆ thresholdStep f τ k S e := by
  classical
  simp only [thresholdStep]
  split_ifs
  · exact Finset.subset_insert e S
  · exact Finset.Subset.rfl

/-- `thresholdStep` only adds `e`. -/
theorem thresholdStep_subset_insert (f : Finset α → ℝ) (τ : ℝ) (k : ℕ) (S : Finset α) (e : α) :
    thresholdStep f τ k S e ⊆ insert e S := by
  classical
  simp only [thresholdStep]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert e S

/-- `thresholdStep` preserves `|S| ≤ k`. -/
theorem card_thresholdStep_le (f : Finset α → ℝ) (τ : ℝ) {k : ℕ} {S : Finset α} (hS : S.card ≤ k)
    (e : α) :
    (thresholdStep f τ k S e).card ≤ k := by
  classical
  simp only [thresholdStep]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem h.2.1]
    exact Nat.succ_le_of_lt h.1
  · exact hS

/-- Value gain of a single `thresholdStep` is at least `τ` times the cardinality increase. -/
theorem thresholdStep_value_ge (f : Finset α → ℝ) (τ : ℝ) (k : ℕ) (S : Finset α) (e : α) :
    f S + (((thresholdStep f τ k S e).card - S.card : ℕ) : ℝ) * τ ≤
      f (thresholdStep f τ k S e) := by
  classical
  simp only [thresholdStep]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem h.2.1]
    have hsub : S.card + 1 - S.card = 1 := by omega
    rw [hsub]
    have hg := h.2.2
    simp only [marginalGain] at hg
    push_cast
    linarith
  · simp

/-- `init ⊆ thresholdComplete f cand τ k init`. -/
theorem init_subset_thresholdComplete (f : Finset α → ℝ) (cand : List α) (τ : ℝ) (k : ℕ)
    (init : Finset α) :
    init ⊆ thresholdComplete f cand τ k init := by
  induction cand generalizing init with
  | nil => exact Finset.Subset.rfl
  | cons e es ih =>
    exact (subset_thresholdStep f τ k init e).trans (ih (thresholdStep f τ k init e))

/-- Every element in `thresholdComplete f cand τ k init` comes from `init` or `cand`. -/
theorem thresholdComplete_subset_union (f : Finset α → ℝ) (cand : List α) (τ : ℝ) (k : ℕ)
    (init : Finset α) :
    thresholdComplete f cand τ k init ⊆ init ∪ cand.toFinset := by
  induction cand generalizing init with
  | nil => simp [thresholdComplete]
  | cons e es ih =>
    calc
      thresholdComplete f (e :: es) τ k init
          = thresholdComplete f es τ k (thresholdStep f τ k init e) := rfl
      _ ⊆ thresholdStep f τ k init e ∪ es.toFinset := ih _
      _ ⊆ insert e init ∪ es.toFinset :=
        Finset.union_subset_union_left (thresholdStep_subset_insert f τ k init e)
      _ = init ∪ (e :: es).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto

/-- `thresholdComplete` preserves the cardinality constraint `|S| ≤ k`. -/
theorem card_thresholdComplete_le (f : Finset α → ℝ) (cand : List α) (τ : ℝ) {k : ℕ}
    {init : Finset α} (hinit : init.card ≤ k) :
    (thresholdComplete f cand τ k init).card ≤ k := by
  induction cand generalizing init with
  | nil => exact hinit
  | cons e es ih =>
    exact ih (card_thresholdStep_le f τ hinit e)

/-- Total value gained during `thresholdComplete` is at least `τ` per added element. -/
theorem thresholdComplete_value_ge (f : Finset α → ℝ) (cand : List α) (τ : ℝ) (k : ℕ)
    (init : Finset α) :
    f init + (((thresholdComplete f cand τ k init).card - init.card : ℕ) : ℝ) * τ ≤
      f (thresholdComplete f cand τ k init) := by
  induction cand generalizing init with
  | nil => simp [thresholdComplete]
  | cons e es ih =>
    let S₁ := thresholdStep f τ k init e
    have hstep := thresholdStep_value_ge f τ k init e
    have hrec := ih S₁
    have hc1 : init.card ≤ S₁.card := Finset.card_le_card (subset_thresholdStep f τ k init e)
    have hc2 : S₁.card ≤ (thresholdComplete f es τ k S₁).card :=
      Finset.card_le_card (init_subset_thresholdComplete f es τ k S₁)
    have hdiff :
        (((thresholdComplete f es τ k S₁).card - init.card : ℕ) : ℝ) =
          (((S₁.card - init.card : ℕ) : ℝ)) +
            (((thresholdComplete f es τ k S₁).card - S₁.card : ℕ) : ℝ) := by
      have hnat :
          (thresholdComplete f es τ k S₁).card - init.card =
            (S₁.card - init.card) + ((thresholdComplete f es τ k S₁).card - S₁.card) := by
        omega
      rw [hnat]
      push_cast
      rfl
    change f init + (((thresholdComplete f es τ k S₁).card - init.card : ℕ) : ℝ) * τ ≤
      f (thresholdComplete f es τ k S₁)
    rw [hdiff]
    linarith

/-- If `thresholdComplete` terminates with strictly fewer than `k` elements, then every candidate
`e ∈ cand` has residual marginal gain at most `τ` (assuming `0 ≤ τ` and monotone submodular `f`). -/
theorem thresholdComplete_marginal_le {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f)
    (cand : List α) {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) (init : Finset α)
    (hsmall : (thresholdComplete f cand τ k init).card < k) :
    ∀ e ∈ cand, marginalGain f (thresholdComplete f cand τ k init) e ≤ τ := by
  induction cand generalizing init with
  | nil =>
    intro _ he
    simp at he
  | cons a es ih =>
    intro e he
    let S₁ := thresholdStep f τ k init a
    let Sfinal := thresholdComplete f es τ k S₁
    have hsmall' : Sfinal.card < k := hsmall
    rcases List.mem_cons.mp he with rfl | hes
    · change marginalGain f Sfinal e ≤ τ
      by_cases heFin : e ∈ Sfinal
      · rw [marginalGain_of_mem heFin]
        exact hτ
      · have hsub1 : init ⊆ S₁ := subset_thresholdStep f τ k init e
        have hsub2 : S₁ ⊆ Sfinal := init_subset_thresholdComplete f es τ k S₁
        have hsub : init ⊆ Sfinal := hsub1.trans hsub2
        have hcard : init.card < k := (Finset.card_le_card hsub).trans_lt hsmall'
        have hnotInit : e ∉ init := fun h ↦ heFin (hsub h)
        have hnotGain : ¬(τ ≤ marginalGain f init e) := by
          intro hge
          have hins : S₁ = insert e init := by
            classical
            simp [S₁, thresholdStep, hcard, hnotInit, hge]
          have heS₁ : e ∈ S₁ := by
            rw [hins]
            exact Finset.mem_insert_self e init
          exact heFin (hsub2 heS₁)
        have hlt : marginalGain f init e < τ := lt_of_not_ge hnotGain
        exact (hf.marginalGain_le_of_monotone hmono e hsub).trans hlt.le
    · exact ih S₁ hsmall' e hes

end ThresholdComplete

/-! ## Non-vacuity witness for Appendix B -/

/-- Joint non-vacuity witness for Appendix B: a concrete weighted-coverage monotone submodular
function on `Fin 4` inhabiting `sequential_threshold_lower_bound`,
`dynamic_threshold_marginal_upper_bound`, and `thresholdComplete` simultaneously. -/
theorem updatesol_nonvacuity_witness :
    ∃ (f : Finset (Fin 4) → ℝ) (V sol X : Finset (Fin 4)) (L : List (Fin 4))
      (P : Fin L.length → Finset (Fin 4)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧
        L.Nodup ∧ sol ⊆ L.toFinset ∧ sol ⊆ X ∧
        (∀ i : Fin L.length, L.get i ∈ sol → (L.take i.1).toFinset ∩ sol ⊆ P i) ∧
        (∀ i : Fin L.length, L.get i ∈ sol →
          (4 : ℝ) / (2 * (3 : ℝ)) ≤ marginalGain f (P i) (L.get i)) ∧
        (1 - (1 / 4 : ℝ)) * (X.card : ℝ) ≤ (sol.card : ℝ) ∧
        (1 - (1 / 4 : ℝ)) * f X ≤ f sol ∧
        f sol ≤ (1 + (1 / 4 : ℝ)) * (4 : ℝ) ∧
        (X.card < 3 → ∀ e ∈ V \ sol, marginalGain f X e ≤ (4 : ℝ) / (2 * (3 : ℝ))) ∧
        (sol.card : ℝ) < (1 - (1 / 4 : ℝ)) * (3 : ℝ) := by
  let cover : Fin 4 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2}, {0}]
  let wts : Fin 3 → ℝ := ![2, 2, 1]
  let f : Finset (Fin 4) → ℝ := weightedCoverage cover wts
  have hw : ∀ u : Fin 3, 0 ≤ wts u := by intro u; fin_cases u <;> norm_num [wts]
  let L : List (Fin 4) := [0, 1]
  let P : Fin L.length → Finset (Fin 4) := fun i ↦ if i.1 = 0 then ∅ else {0}
  refine ⟨f, Finset.univ, {0, 1}, {0, 1}, L, P,
    isSubmodular_weightedCoverage cover hw, monotone_weightedCoverage cover hw, by simp [f],
    by decide, by intro x hx; fin_cases x <;> simp_all [L], Finset.Subset.rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i _
    fin_cases i
    · intro x hx; simp [L] at hx
    · intro x hx
      have hx' : x = 0 := by simpa [L] using hx
      simp [P, hx']
  · intro i _
    fin_cases i
    · have hf0 : f {0} = 4 := by
        simp [f, weightedCoverage, cover, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), wts]
        norm_num
      simp [P, L, marginalGain, hf0, f]
      norm_num
    · have hf0 : f {0} = 4 := by
        simp [f, weightedCoverage, cover, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), wts]
        norm_num
      have hf01 : f {1, 0} = 5 := by
        have hbi : ({1, 0} : Finset (Fin 4)).biUnion cover = Finset.univ := by decide
        simp [f, weightedCoverage, hbi, Fin.sum_univ_three, wts]
        norm_num
      change (4 : ℝ) / (2 * (3 : ℝ)) ≤ f (insert 1 {0}) - f {0}
      have hins : insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {1, 0} := rfl
      rw [hins, hf01, hf0]
      norm_num
  · have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc]
    norm_num
  · have hnonneg : 0 ≤ f {0, 1} :=
      nonneg_of_empty_nonneg_of_monotone (by simp) (monotone_weightedCoverage cover hw) _
    linarith
  · have hf01 : f {0, 1} = 5 := by
      have hbi : ({0, 1} : Finset (Fin 4)).biUnion cover = Finset.univ := by decide
      simp [f, weightedCoverage, hbi, Fin.sum_univ_three, wts]
      norm_num
    rw [hf01]
    norm_num
  · intro _ e he
    have hbi01 : ({0, 1} : Finset (Fin 4)).biUnion cover = Finset.univ := by decide
    have hbiIns : (insert e ({0, 1} : Finset (Fin 4))).biUnion cover = Finset.univ := by
      fin_cases e <;> decide
    have hmg : marginalGain f {0, 1} e = 0 := by
      simp [marginalGain, f, weightedCoverage, hbi01, hbiIns]
    rw [hmg]
    norm_num
  · have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc]
    norm_num

end Papers.arxiv_2311_13006
