module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Skean, Richard Ehrenborg, Jerzy W.
   Jaromczyk, "Optimization Perspectives on Shellsort", arXiv:2301.00316,
   https://arxiv.org/abs/2301.00316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.FrobeniusNumber
public import Papers.arxiv_2301_00316.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2301_00316.FrobeniusPratt
import Papers.arxiv_2301_00316.Shellsort

/-!
# Template Functions, Baseline Sequences, Grid Spaces, and Table Verification

This module formalizes the parameterized gap-sequence templates, baseline sequences, grid-search
space analysis, and exact table verifications from Sections 2–4 of Oscar Skean, Richard
Ehrenborg, and Jerzy W. Jaromczyk, *"Optimization Perspectives on Shellsort"*
(`arXiv:2301.00316`, `main.tex:111-190`):

* `Ours-A` (`eq:formatA`, `main.tex:166`) parameter-swap symmetry (`templateA_swap`,
  `evalGridA_swapGridA`, `main.tex:188`), monotonicity (`templateA_monotone`), and initial values.
* `Ours-B` (`eq:formatB`, `main.tex:168`) monotonicity (`templateB_monotone`), plateau invariance
  (`templateB_eq_of_floor_eq`), and unbounded growth (`templateB_unbounded`).
* Grid-search space cardinalities (`card_gridASpace`, `card_gridBSpace`, `main.tex:177`),
  exact `(a, b) ↔ (c, d)` symmetry-reduced search count (`card_gridASymmCanon`, `main.tex:188`),
  and exponential direct gap-sequence search space `2 ^ (N - 2)` (`card_validGapSubsets`,
  `main.tex:175`).
* Baseline sequence properties: Tokuda initial terms and strict monotonicity
  (`tokuda_initial_terms`, `tokuda_strictMono`, `main.tex:122`), Ciura validity and `2.25`
  geometric extension (`extendGeometric225_valid`, `main.tex:118-120, 181`).
* Verified compiled-table discrepancy witnesses (`fifteen_not_mem_pratt25Set`,
  `twentyFour_not_mem_pratt34Set`, `oursB10000Comp_ne_ten`, `card_gridBSpace_lt_1500000`) and
  unconditional non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2301_00316

/-! ## Parameterized template functions `Ours-A` and `Ours-B` (`main.tex:165-170, 188`) -/

/-- Parameter-swap symmetry of `Ours-A` (`eq:formatA`, `main.tex:188`): swapping `(a, b)` with
`(c, d)` leaves `templateA` pointwise identical. -/
theorem templateA_swap (a b c d e f : ℝ) (i : ℕ) :
    templateA a b c d e f i = templateA c d a b e f i := by
  simp only [templateA_eq_floor, mul_comm]

/-- Swapping `(a, b)` and `(c, d)` in `GridASpace` preserves the generated `Ours-A` sequence
pointwise (`main.tex:188`). -/
theorem evalGridA_swapGridA (g : GridASpace) (i : ℕ) :
    evalGridA (swapGridA g) i = evalGridA g i :=
  templateA_swap _ _ _ _ _ _ i

/-- Value of `Ours-A` at index `0`. -/
@[simp] theorem templateA_zero (a b c d e f : ℝ) :
    templateA a b c d e f 0 = ⌊1 + e⌋ := by
  rw [templateA_eq_floor]
  simp

/-- Monotonicity of `Ours-A` (`eq:formatA`, `main.tex:166`) for growth parameters
`1 ≤ a, c`, `0 < b, d`, and `0 ≤ f`. -/
theorem templateA_monotone {a b c d e f : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 1 ≤ c) (hd : 0 < d) (hf : 0 ≤ f) :
    Monotone (templateA a b c d e f) := by
  intro i j hij
  rw [templateA_eq_floor, templateA_eq_floor]
  apply Int.floor_mono
  have ha0 : 0 ≤ a := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hfl₁ : ⌊(i : ℝ) / b⌋ ≤ ⌊(j : ℝ) / b⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hb.le)
  have hfl₂ : ⌊(i : ℝ) / d⌋ ≤ ⌊(j : ℝ) / d⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hd.le)
  have hp₁ : a ^ ⌊(i : ℝ) / b⌋ ≤ a ^ ⌊(j : ℝ) / b⌋ := zpow_le_zpow_right₀ ha hfl₁
  have hp₂ : c ^ ⌊(i : ℝ) / d⌋ ≤ c ^ ⌊(j : ℝ) / d⌋ := zpow_le_zpow_right₀ hc hfl₂
  have hprodNonneg : 0 ≤ a ^ ⌊(i : ℝ) / b⌋ * c ^ ⌊(i : ℝ) / d⌋ :=
    mul_nonneg (zpow_nonneg ha0 _) (zpow_nonneg hc0 _)
  have hprodLe :
      a ^ ⌊(i : ℝ) / b⌋ * c ^ ⌊(i : ℝ) / d⌋ ≤ a ^ ⌊(j : ℝ) / b⌋ * c ^ ⌊(j : ℝ) / d⌋ :=
    mul_le_mul hp₁ hp₂ (zpow_nonneg hc0 _) (zpow_nonneg ha0 _)
  have hrpow := Real.rpow_le_rpow hprodNonneg hprodLe hf
  linarith

/-- Value of `Ours-B` at index `0`. -/
@[simp] theorem templateB_zero (a b c d : ℝ) :
    templateB a b c d 0 = ⌊a + d⌋ := by
  rw [templateB_eq_floor]
  simp

/-- Monotonicity of `Ours-B` (`eq:formatB`, `main.tex:168`) for `0 ≤ a`, `1 ≤ b`, and `0 < c`. -/
theorem templateB_monotone {a b c d : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) :
    Monotone (templateB a b c d) := by
  intro i j hij
  rw [templateB_eq_floor, templateB_eq_floor]
  apply Int.floor_mono
  have hfl : ⌊(i : ℝ) / c⌋ ≤ ⌊(j : ℝ) / c⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hc.le)
  have hmul := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hb hfl) ha
  linarith

/-- Plateau invariance of `Ours-B`: indices sharing the same floor `⌊i / c⌋` produce identical
values (`eq:formatB`, `main.tex:168`). -/
theorem templateB_eq_of_floor_eq {a b c d : ℝ} {i j : ℕ}
    (h : ⌊(i : ℝ) / c⌋ = ⌊(j : ℝ) / c⌋) :
    templateB a b c d i = templateB a b c d j := by
  rw [templateB_eq_floor, templateB_eq_floor, h]

/-- Unbounded growth of `Ours-B` when `0 < a`, `1 < b`, and `0 < c`. -/
theorem templateB_unbounded {a b c d : ℝ} (ha : 0 < a) (hb : 1 < b) (hc : 0 < c) (M : ℤ) :
    ∃ i : ℕ, M ≤ templateB a b c d i := by
  have hbSub : 0 < b - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (((M : ℝ) - d) / a / (b - 1))
  obtain ⟨i, hi⟩ := exists_nat_gt ((k : ℝ) * c)
  refine ⟨i, ?_⟩
  rw [templateB_eq_floor, Int.le_floor]
  have hdiv : (k : ℝ) ≤ (i : ℝ) / c := (le_div_iff₀ hc).mpr hi.le
  have hkFloor : (k : ℤ) ≤ ⌊(i : ℝ) / c⌋ := Int.le_floor.mpr (by simpa using hdiv)
  have hpowGe : b ^ (k : ℤ) ≤ b ^ ⌊(i : ℝ) / c⌋ := zpow_le_zpow_right₀ hb.le hkFloor
  have hbern : 1 + (k : ℝ) * (b - 1) ≤ b ^ k := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) k
    simpa [add_sub_cancel] using h
  have htarget : (M : ℝ) - d ≤ a * (1 + (k : ℝ) * (b - 1)) := by
    have h1 : ((M : ℝ) - d) / a < (k : ℝ) * (b - 1) := (div_lt_iff₀ hbSub).mp hk
    have h2 : (M : ℝ) - d < (k : ℝ) * (b - 1) * a := (div_lt_iff₀ ha).mp h1
    nlinarith
  have hpowEq : b ^ (k : ℤ) = b ^ k := zpow_natCast b k
  nlinarith

/-! ## Grid-search spaces and symmetry reduction (`main.tex:175-188`) -/

/-- Exact cardinality of the `Ours-A` parameter grid: `20^5 · 11 = 35,200,000`
(`main.tex:177`). -/
theorem card_gridASpace : Fintype.card GridASpace = 35200000 := by
  change Fintype.card ((Fin 20 × Fin 20) × (Fin 20 × Fin 20) × Fin 11 × Fin 20) = 35200000
  simp

/-- Exact cardinality of the `Ours-B` parameter grid: `50^3 · 11 = 1,375,000`
(`main.tex:177`). -/
theorem card_gridBSpace : Fintype.card GridBSpace = 1375000 := by
  change Fintype.card (Fin 50 × Fin 50 × Fin 50 × Fin 11) = 1375000
  simp

/-- Formalization note for `main.tex:188`: the `Ours-B` parameter grid from `main.tex:177`
(`50^3 · 11`) has `1,375,000 < 1,500,000` parameter sets. -/
theorem card_gridBSpace_lt_1500000 : Fintype.card GridBSpace < 1500000 := by
  rw [card_gridBSpace]
  decide

/-- Canonical `(a, b) ≤ (c, d)` representative predicate on `GridASpace` under the swap symmetry
(`main.tex:188`). -/
@[expose] def IsGridACanon (g : GridASpace) : Prop :=
  g.1.1.val * 20 + g.1.2.val ≤ g.2.1.1.val * 20 + g.2.1.2.val

/-- Decidability of `IsGridACanon`. -/
instance instDecidablePredIsGridACanon : DecidablePred IsGridACanon :=
  fun g ↦ Nat.decLe (g.1.1.val * 20 + g.1.2.val) (g.2.1.1.val * 20 + g.2.1.2.val)

/-- Every point of `GridASpace` has a canonical representative satisfying `IsGridACanon` that
generates the exact same sequence (`main.tex:188`). -/
theorem exists_isGridACanon_evalGridA_eq (g : GridASpace) :
    ∃ g' : GridASpace, IsGridACanon g' ∧ ∀ i : ℕ, evalGridA g' i = evalGridA g i := by
  by_cases h : IsGridACanon g
  · exact ⟨g, h, fun _ ↦ rfl⟩
  · refine ⟨swapGridA g, ?_, evalGridA_swapGridA g⟩
    unfold IsGridACanon at h ⊢
    simp only [swapGridA_fst, swapGridA_snd_fst]
    omega

/-- Exact cardinality of the `(a, b) ↔ (c, d)` symmetry-reduced `Ours-A` grid:
`((400 · 401) / 2) · 11 · 20 = 17,644,000` (`main.tex:188`). -/
theorem card_gridASymmCanon :
    Fintype.card { g : GridASpace // IsGridACanon g } = 17644000 := by
  let pairIdx : Fin 20 × Fin 20 ≃ Fin 400 :=
    { toFun := fun p ↦ ⟨p.1.val * 20 + p.2.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 20, by omega⟩, ⟨k.val % 20, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        apply Prod.ext
        · exact Fin.ext (by
            dsimp
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
              Nat.div_eq_of_lt b.isLt, Nat.zero_add])
        · exact Fin.ext (by
            dsimp
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt])
      right_inv := fun k ↦ Fin.ext (by
        dsimp
        have hdm := Nat.div_add_mod k.val 20
        omega) }
  let canonEquiv : { g : GridASpace // IsGridACanon g } ≃
      ((j : Fin 400) × Fin (j.val + 1)) × (Fin 11 × Fin 20) :=
    { toFun := fun ⟨g, hg⟩ ↦
        (⟨pairIdx g.2.1, ⟨(pairIdx g.1).val, Nat.lt_succ_of_le hg⟩⟩, g.2.2)
      invFun := fun ⟨⟨j, i⟩, rest⟩ ↦
        ⟨(pairIdx.symm ⟨i.val, by omega⟩, pairIdx.symm j, rest), by
          have hi : (pairIdx (pairIdx.symm ⟨i.val, by omega⟩)).val = i.val :=
            congrArg Fin.val (pairIdx.apply_symm_apply ⟨i.val, by omega⟩)
          have hj : (pairIdx (pairIdx.symm j)).val = j.val :=
            congrArg Fin.val (pairIdx.apply_symm_apply j)
          change (pairIdx (pairIdx.symm ⟨i.val, by omega⟩)).val ≤
            (pairIdx (pairIdx.symm j)).val
          rw [hi, hj]
          exact Nat.le_of_lt_succ i.isLt⟩
      left_inv := fun ⟨⟨p1, p2, rest⟩, _⟩ ↦ by
        apply Subtype.ext
        apply Prod.ext
        · dsimp
          exact pairIdx.symm_apply_apply p1
        · apply Prod.ext
          · exact pairIdx.symm_apply_apply p2
          · rfl
      right_inv := fun ⟨⟨j, i⟩, rest⟩ ↦ by
        apply Prod.ext
        · refine Sigma.ext (pairIdx.apply_symm_apply j) ?_
          have hval : (pairIdx (pairIdx.symm ⟨i.val, by omega⟩)).val = i.val :=
            congrArg Fin.val (pairIdx.apply_symm_apply ⟨i.val, by omega⟩)
          exact (Fin.heq_ext_iff (by dsimp; rw [pairIdx.apply_symm_apply])).mpr hval
        · rfl }
  rw [Fintype.card_congr canonEquiv, Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.card_prod]
  have hsum : ∑ j : Fin 400, (j.val + 1) = 80200 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) 400]
    have harith : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        ring
    have h400 := harith 400
    omega
  rw [hsum]

/-- Finite family of subsets `S ⊆ {1, ..., N - 1}` containing `1`, corresponding 1-to-1 with
valid Shellsort gap sequences for array size `N` (`main.tex:84, 175`). -/
def validGapSubsets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 1 N).powerset.filter fun S ↦ 1 ∈ S

/-- Every member of `validGapSubsets N` sorts to a valid Shellsort gap sequence. -/
theorem isValidGapSequence_sort_of_mem_validGapSubsets {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ validGapSubsets N) :
    IsValidGapSequence N (S.sort (· ≤ ·)) := by
  have hsub : S ⊆ Finset.Ico 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have h1 : 1 ∈ S := (Finset.mem_filter.mp hS).2
  have hpair : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have h1sort : 1 ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr h1
  have hhead : (S.sort (· ≤ ·)).head? = some 1 := by
    rcases hlist : S.sort (· ≤ ·) with _ | ⟨g, gs⟩
    · rw [hlist] at h1sort
      simp at h1sort
    · simp only [List.head?_cons, Option.some.injEq]
      have hgMem : g ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hlist ▸ List.mem_cons_self)
      have hg1 : 1 ≤ g := (Finset.mem_Ico.mp (hsub hgMem)).1
      rw [hlist] at hpair h1sort
      rcases List.mem_cons.mp h1sort with h | h
      · exact h.symm
      · have hlt := (List.pairwise_cons.mp hpair).1 1 h
        omega
  refine ⟨hhead, hpair, ?_⟩
  intro k hk
  exact (Finset.mem_Ico.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hk))).2

/-- Direct gap-sequence search space cardinality is `2 ^ (N - 2)` for `N ≥ 2` (`main.tex:175`). -/
theorem card_validGapSubsets {N : ℕ} (hN : 2 ≤ N) :
    (validGapSubsets N).card = 2 ^ (N - 2) := by
  have hbij : (validGapSubsets N).card = (Finset.Ico 2 N).powerset.card := by
    refine Finset.card_bij (fun S _ ↦ S.erase 1) ?_ ?_ ?_
    · intro S hS
      have hsub : S ⊆ Finset.Ico 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      refine Finset.mem_powerset.mpr ?_
      intro k hk
      have hne : k ≠ 1 := (Finset.mem_erase.mp hk).1
      have hmem : k ∈ Finset.Ico 1 N := hsub (Finset.mem_erase.mp hk).2
      rw [Finset.mem_Ico] at hmem ⊢
      omega
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : 1 ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : 1 ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro T hT
      have hsub : T ⊆ Finset.Ico 2 N := Finset.mem_powerset.mp hT
      have h1not : 1 ∉ T := by
        intro h1
        have := (Finset.mem_Ico.mp (hsub h1)).1
        omega
      refine ⟨insert 1 T, ?_, Finset.erase_insert h1not⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self 1 T⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkT
      · exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      · have hk2 := Finset.mem_Ico.mp (hsub hkT)
        exact Finset.mem_Ico.mpr ⟨by omega, hk2.2⟩
  rw [hbij, Finset.card_powerset, Nat.card_Ico]

/-- Once `N ≥ 28`, the fixed `Ours-A` grid search space is strictly smaller than the direct
gap-sequence search space `2 ^ (N - 2)` (`main.tex:175`). -/
theorem card_gridASpace_lt_validGapSubsets {N : ℕ} (hN : 28 ≤ N) :
    Fintype.card GridASpace < (validGapSubsets N).card := by
  rw [card_gridASpace, card_validGapSubsets (by omega)]
  have hpow : 2 ^ 26 ≤ 2 ^ (N - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Once `N ≥ 23`, the fixed `Ours-B` grid search space is strictly smaller than the direct
gap-sequence search space `2 ^ (N - 2)` (`main.tex:175`). -/
theorem card_gridBSpace_lt_validGapSubsets {N : ℕ} (hN : 23 ≤ N) :
    Fintype.card GridBSpace < (validGapSubsets N).card := by
  rw [card_gridBSpace, card_validGapSubsets (by omega)]
  have hpow : 2 ^ 21 ≤ 2 ^ (N - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ## Baseline sequences: Tokuda and Ciura (`main.tex:118-122, 181`) -/

/-- Exact initial terms of the Tokuda sequence for `k = 1, ..., 8` match Table 1
(`table:masterlist`, `main.tex:122`). -/
theorem tokuda_initial_terms :
    [tokuda 1, tokuda 2, tokuda 3, tokuda 4, tokuda 5, tokuda 6, tokuda 7, tokuda 8] =
      [1, 4, 9, 20, 46, 103, 233, 525] := by
  have h : ∀ (k n : ℕ), n ≠ 0 →
      ((n - 1 : ℕ) : ℚ) < (((9 : ℚ) / 4) ^ k - 1) / ((9 : ℚ) / 4 - 1) →
      (((9 : ℚ) / 4) ^ k - 1) / ((9 : ℚ) / 4 - 1) ≤ (n : ℚ) → tokuda k = n := by
    intro k n hn hlo hhi
    rw [tokuda_eq_ceil, Nat.ceil_eq_iff hn]
    exact ⟨hlo, hhi⟩
  have t1 : tokuda 1 = 1 := h 1 1 (by decide) (by norm_num) (by norm_num)
  have t2 : tokuda 2 = 4 := h 2 4 (by decide) (by norm_num) (by norm_num)
  have t3 : tokuda 3 = 9 := h 3 9 (by decide) (by norm_num) (by norm_num)
  have t4 : tokuda 4 = 20 := h 4 20 (by decide) (by norm_num) (by norm_num)
  have t5 : tokuda 5 = 46 := h 5 46 (by decide) (by norm_num) (by norm_num)
  have t6 : tokuda 6 = 103 := h 6 103 (by decide) (by norm_num) (by norm_num)
  have t7 : tokuda 7 = 233 := h 7 233 (by decide) (by norm_num) (by norm_num)
  have t8 : tokuda 8 = 525 := h 8 525 (by decide) (by norm_num) (by norm_num)
  simp [t1, t2, t3, t4, t5, t6, t7, t8]

/-- The Tokuda sequence `k ↦ tokuda (k + 1)` is strictly increasing (`table:masterlist`,
`main.tex:122`). -/
theorem tokuda_strictMono : StrictMono (fun k : ℕ ↦ tokuda (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  let x : ℚ := (((9 : ℚ) / 4) ^ (k + 1) - 1) / ((9 : ℚ) / 4 - 1)
  let y : ℚ := (((9 : ℚ) / 4) ^ (k + 2) - 1) / ((9 : ℚ) / 4 - 1)
  have hpowGe : (1 : ℚ) ≤ ((9 : ℚ) / 4) ^ (k + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 9 / 4)
  have hxNonneg : 0 ≤ x := by
    have hnum : (0 : ℚ) ≤ ((9 : ℚ) / 4) ^ (k + 1) - 1 := by linarith
    exact div_nonneg hnum (by norm_num)
  have hdiff : y - x = ((9 : ℚ) / 4) ^ (k + 1) := by
    dsimp only [x, y]
    rw [pow_succ]
    ring
  have hlt : (⌈x⌉₊ : ℚ) < (⌈y⌉₊ : ℚ) := by
    have h1 : (⌈x⌉₊ : ℚ) < x + 1 := Nat.ceil_lt_add_one hxNonneg
    have h2 : x + 1 ≤ y := by linarith
    have h3 : y ≤ (⌈y⌉₊ : ℚ) := Nat.le_ceil y
    linarith
  exact Nat.cast_lt.mp hlt

/-- Validity of Ciura's `N = 128` gap sequence (`table:masterlist`, `main.tex:118`). -/
theorem ciura128_valid : IsValidGapSequence 128 ciura128 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- Validity of Ciura's `N = 1000` gap sequence (`table:masterlist`, `main.tex:119`). -/
theorem ciura1000_valid : IsValidGapSequence 1000 ciura1000 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- Validity of Ciura's large gap sequence for `N = 1751` (`table:masterlist`,
`main.tex:120`). -/
theorem ciuraLarge_valid : IsValidGapSequence 1751 ciuraLarge := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

private theorem geomStep225_props (fuel last N : ℕ) :
    (geomStep225 fuel last N).Pairwise (· < ·) ∧
    (∀ k ∈ geomStep225 fuel last N, last < k ∧ k < N) := by
  induction fuel generalizing last with
  | zero => simp
  | succ fuel ih =>
    rw [geomStep225_succ]
    split_ifs with h
    · obtain ⟨hpw, hmem⟩ := ih ((9 * last) / 4)
      constructor
      · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
        intro k hk
        exact (hmem k hk).1
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact ⟨h.2, h.1⟩
        · obtain ⟨hgt, hlt⟩ := hmem k hk'
          exact ⟨lt_trans h.2 hgt, hlt⟩
    · simp

/-- Extending a valid prefix gap sequence geometrically by ratio `2.25` yields a valid gap
sequence for every `N ≥ 2` (`main.tex:181`). -/
theorem extendGeometric225_valid {M N : ℕ} {pref : List ℕ}
    (hpref : IsValidGapSequence M pref) (hN : 2 ≤ N) :
    IsValidGapSequence N (extendGeometric225 pref N) := by
  rw [extendGeometric225_eq_match]
  set base := pref.filter (· < N)
  have h1base : 1 ∈ base := List.mem_filter.mpr ⟨hpref.one_mem, by simp; omega⟩
  have hbasePair : base.Pairwise (· < ·) := hpref.2.1.filter _
  have hbaseHead : base.head? = some 1 := by
    rcases hbl : base with _ | ⟨g, gs⟩
    · rw [hbl] at h1base
      simp at h1base
    · simp only [List.head?_cons, Option.some.injEq]
      have hgMem : g ∈ pref := (List.mem_filter.mp (hbl ▸ List.mem_cons_self)).1
      have hgPos : 0 < g := hpref.pos_of_mem hgMem
      rw [hbl] at hbasePair h1base
      rcases List.mem_cons.mp h1base with h | h
      · exact h.symm
      · have hlt := (List.pairwise_cons.mp hbasePair).1 1 h
        omega
  have hbaseNe : base ≠ [] := by
    intro hnil
    rw [hnil] at h1base
    simp at h1base
  rcases hlast : base.getLast? with _ | last
  · exfalso
    exact hbaseNe (List.getLast?_eq_none_iff.mp hlast)
  · obtain ⟨hstepPw, hstepMem⟩ := geomStep225_props N last N
    have hbaseLt : ∀ x ∈ base, x < N := fun x hx ↦ by
      simpa using (List.mem_filter.mp hx).2
    have hbaseLeLast : ∀ x ∈ base, x ≤ last := by
      have hlastEq : base.getLast hbaseNe = last := by
        rw [List.getLast?_eq_some_getLast hbaseNe] at hlast
        exact Option.some.inj hlast
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
      have hlastIdx : base.length - 1 < base.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil hbaseNe) Nat.zero_lt_one
      have hgetLast : base[base.length - 1]'hlastIdx = last := by
        rw [← List.getLast_eq_getElem hbaseNe, hlastEq]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt | heq
      · exact le_of_lt (hgetLast ▸ (List.pairwise_iff_getElem.mp hbasePair) idx (base.length - 1)
          hidx hlastIdx hlt)
      · rw [← hgetLast]
        subst heq
        exact le_rfl
    refine ⟨?_, ?_, ?_⟩
    · rcases hbl : base with _ | ⟨g, gs⟩
      · exact absurd hbl hbaseNe
      · rw [hbl] at hbaseHead
        simpa using hbaseHead
    · rw [List.pairwise_append]
      refine ⟨hbasePair, hstepPw, ?_⟩
      intro x hx y hy
      exact lt_of_le_of_lt (hbaseLeLast x hx) (hstepMem y hy).1
    · intro k hk
      rcases List.mem_append.mp hk with hk₁ | hk₂
      · exact hbaseLt k hk₁
      · exact (hstepMem k hk₂).2

/-! ## Table 1 & Table 2 evaluations and formalization-note witnesses (`main.tex:124-151`) -/

/-- Value of `Ours-A128-Comp` at index `0` (`table:params`, `main.tex:148`). -/
theorem oursA128Comp_zero : oursA128Comp 0 = 4 := by
  rw [oursA128Comp_eq_templateA, templateA_zero]
  norm_num

/-- Value of `Ours-A1000-Comp` at index `0` (`table:params`, `main.tex:149`). -/
theorem oursA1000Comp_zero : oursA1000Comp 0 = 4 := by
  rw [oursA1000Comp_eq_templateA, templateA_zero]
  norm_num

/-- Value of `Ours-A1000-Time` at index `0` (`table:params`, `main.tex:150`). -/
theorem oursA1000Time_zero : oursA1000Time 0 = 3 := by
  rw [oursA1000Time_eq_templateA, templateA_zero]
  norm_num

/-- Initial values of `Ours-B10000-Comp` under `eq:formatB` with Table 2 parameters
(`table:params`, `main.tex:151`): `[4, 4, 4, 34, 34, 299, 299]`. -/
theorem oursB10000Comp_initial_values :
    [oursB10000Comp 0, oursB10000Comp 1, oursB10000Comp 2, oursB10000Comp 3,
      oursB10000Comp 4, oursB10000Comp 5, oursB10000Comp 6] = [4, 4, 4, 34, 34, 299, 299] := by
  have hfl : ∀ (i : ℕ) (k : ℤ), (k : ℝ) ≤ (i : ℝ) / (22449 / 10000) →
      (i : ℝ) / (22449 / 10000) < (k : ℝ) + 1 → ⌊(i : ℝ) / (22449 / 10000)⌋ = k := by
    intro i k h1 h2
    exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
  have hval : ∀ (i : ℕ) (k m : ℤ),
      ⌊(i : ℝ) / (22449 / 10000)⌋ = k →
      (m : ℝ) ≤ (40816 / 10000 : ℝ) * (85714 / 10000 : ℝ) ^ k + 0 →
      (40816 / 10000 : ℝ) * (85714 / 10000 : ℝ) ^ k + 0 < (m : ℝ) + 1 →
      oursB10000Comp i = m := by
    intro i k m hk h1 h2
    rw [oursB10000Comp_eq_templateB, templateB_eq_floor, hk]
    exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
  have v0 : oursB10000Comp 0 = 4 :=
    hval 0 0 4 (hfl 0 0 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have v1 : oursB10000Comp 1 = 4 :=
    hval 1 0 4 (hfl 1 0 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have v2 : oursB10000Comp 2 = 4 :=
    hval 2 0 4 (hfl 2 0 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have v3 : oursB10000Comp 3 = 34 :=
    hval 3 1 34 (hfl 3 1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have v4 : oursB10000Comp 4 = 34 :=
    hval 4 1 34 (hfl 4 1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have v5 : oursB10000Comp 5 = 299 :=
    hval 5 2 299 (hfl 5 2 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have v6 : oursB10000Comp 6 = 299 :=
    hval 6 2 299 (hfl 6 2 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  simp [v0, v1, v2, v3, v4, v5, v6]

/-- Formalization-note witness for `table:masterlist` (`main.tex:128`) vs. `table:params`
(`main.tex:151`): evaluating `eq:formatB` at the printed `Ours-B10000-Comp` parameters
never produces the term `10`. -/
theorem oursB10000Comp_ne_ten (i : ℕ) : oursB10000Comp i ≠ 10 := by
  have hmono : Monotone oursB10000Comp :=
    templateB_monotone (by norm_num) (by norm_num) (by norm_num)
  have hinit := oursB10000Comp_initial_values
  simp only [List.cons.injEq, and_true] at hinit
  rcases hinit with ⟨v0, v1, v2, v3, _, _, _⟩
  by_cases hi : i < 3
  · interval_cases i <;> omega
  · have hge : oursB10000Comp 3 ≤ oursB10000Comp i := hmono (by omega)
    omega

/-- Formalization-note witness for `table:masterlist` (`main.tex:132`): `15` is not of the form
`2 ^ p * 5 ^ q` (disproving the `15` entry in the printed `Pratt-25` initial terms). -/
theorem fifteen_not_mem_pratt25Set : 15 ∉ pratt25Set := by
  rintro ⟨p, q, h⟩
  have h3dvd : 3 ∣ 2 ^ p * 5 ^ q := by
    rw [← h]
    decide
  rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3dvd with h2 | h5
  · have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
    exact absurd h32 (by decide)
  · have h35 : 3 ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5
    exact absurd h35 (by decide)

/-- Formalization-note witness for `table:masterlist` (`main.tex:134`): `24` is not of the form
`3 ^ p * 4 ^ q` (disproving the `24` entry in the printed `Pratt-34` initial terms). -/
theorem twentyFour_not_mem_pratt34Set : 24 ∉ pratt34Set := by
  rintro ⟨p, q, h⟩
  have hp : p ≤ 2 := by
    by_contra hgt
    have h27 : 27 ≤ 3 ^ p :=
      calc (27 : ℕ) = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have hq1 : 1 ≤ 4 ^ q := Nat.one_le_pow q 4 (by decide)
    nlinarith
  have hq : q ≤ 2 := by
    by_contra hgt
    have h64 : 64 ≤ 4 ^ q :=
      calc (64 : ℕ) = 4 ^ 3 := by norm_num
        _ ≤ 4 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 1 ≤ 3 ^ p := Nat.one_le_pow p 3 (by decide)
    nlinarith
  interval_cases p <;> interval_cases q <;> omega

/-! ## Unconditional non-degenerate joint witnesses -/

/-- Unconditional non-degenerate witness for Shellsort correctness and Pratt-23 bounds on an
unsorted `8`-element array `![7, 2, 5, 1, 8, 3, 6, 4]`. -/
theorem shellsort_pratt23_joint_witness :
    let A : Fin 8 → ℕ := ![7, 2, 5, 1, 8, 3, 6, 4]
    IsValidGapSequence 8 (pratt23Gaps 8) ∧
      ¬ Monotone A ∧
      Monotone (shellsort (pratt23Gaps 8) A) ∧
      (List.ofFn (shellsort (pratt23Gaps 8) A)).Perm (List.ofFn A) ∧
      shellsortExchanges (pratt23Gaps 8) A ≤
        (8 / 2) * ((Nat.log 2 8 + 1) * (Nat.log 3 8 + 1)) := by
  intro A
  refine ⟨pratt23Gaps_valid (by decide), ?_, shellsort_monotone (pratt23Gaps_valid (by decide)) A,
    shellsort_perm (pratt23Gaps 8) A, pratt23_exchanges_le A⟩
  intro hmono
  have hle : A 0 ≤ A 1 := hmono (by decide)
  simp [A] at hle

/-- Unconditional non-degenerate witness for the Frobenius inversion-span bound and sharpness
with coins `{3, 5}` (`FrobeniusNumber 7 {3, 5}`) on arrays of length `10`. -/
theorem frobenius_three_five_joint_witness :
    FrobeniusNumber 7 ({3, 5} : Set ℕ) ∧
      ∃ (A : Fin 10 → ℕ) (i j : Fin 10),
        (∀ u ∈ ({3, 5} : Set ℕ), IsKSorted u A) ∧ i < j ∧ A j < A i ∧ j.val - i.val = 7 := by
  have h7 : FrobeniusNumber 7 ({3, 5} : Set ℕ) := by
    simpa using frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by omega) (by omega)
  exact ⟨h7, exists_inversion_span_eq_frobeniusNumber h7 (by decide)⟩

end Papers.arxiv_2301_00316
