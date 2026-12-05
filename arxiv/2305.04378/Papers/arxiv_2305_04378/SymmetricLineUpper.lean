module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics
public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.GrowthProperties
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.ZeroSets

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2305_04378.ProbBounds
import Papers.arxiv_2305_04378.SetBernoulliTools
import Papers.arxiv_2305_04378.SymmetricLineUpperCore
import Papers.arxiv_2305_04378.SymmetricLineUpperExplore

/-!
# Symmetric Line Growth: General Upper Bound

This module formalizes the general upper bound for symmetric line growth $\mathcal{Z} = [0, r -
1]^2$
(`lineGrowthZeroSet r r`) with $r \ge 2$ and range $\rho \ge r$ under standard Lean axioms:

1. **Two-layer sprinkling and bottom-row filling (`prob_compl_bottomRowFilledAt_le`)**: coupling
   two independent $\mathrm{scaleUnit}(1/2, p)$ configurations so the basic layer builds $\ge m / 5$
   marked lots via `exploreTree` (`SymmetricLineUpperExplore`, giving $\ge m / 10$ distinct trigger
   sites) and the sprinkled layer triggers an ancestor chain filling the bottom row of
   $B_{m(r - 1)}$ within $(G + 1) m (r - 1)$ steps.
2. **Main upper bounds**:
   - hitting-time stochastic bound $T \lesssim p^{-(r - 1)} \log(1 / p)$
     (`stochLe_crossOriginHitTime_lineGrowthZeroSet_symm`,
     `withHighProb_crossOriginHitTime_lineGrowthZeroSet_symm`, `lemma_line_sym_upper_hitTime`),
   - upper power $\gamma_u = r - 1$ (`isUpperPower_lineGrowthZeroSet_symm`),
   - high-probability box spanning above $p^{-(r - 1)}$ via Harris–FKG over $r$ vertical
     translates (`lemma_line_sym_upper_isBoxSpanned`) and critical-length bound
     $L_c \lesssim p^{-(r - 1)}$ (`stochLe_criticalLength_lineGrowthZeroSet_symm`).

## Main declarations

- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_lineGrowthZeroSet_symm`,
- `Papers.arxiv_2305_04378.withHighProb_crossOriginHitTime_lineGrowthZeroSet_symm`,
- `Papers.arxiv_2305_04378.lemma_line_sym_upper_hitTime`,
- `Papers.arxiv_2305_04378.isUpperPower_lineGrowthZeroSet_symm`,
- `Papers.arxiv_2305_04378.eventually_prob_isBoxSpanned_lineGrowthZeroSet_symm`,
- `Papers.arxiv_2305_04378.lemma_line_sym_upper_isBoxSpanned`,
- `Papers.arxiv_2305_04378.stochLe_criticalLength_lineGrowthZeroSet_symm`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-line-sym-upper}`, and `\label{fig-line-supercr}`
  (lines 1411–1582).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Trigger counting, two-layer sprinkling, and bottom-row filling -/

section SprinklingAndBottomRow

private def lotTriggerSet (r : ℕ) (L : List MarkedLot) : Finset (ℤ × ℤ) :=
  L.toFinset.image fun v ↦ lotTrigger r v.col v.row v.isRow

private lemma card_lotTriggerSet_ge {r m : ℕ} (hr : 2 ≤ r) {L : List MarkedLot}
    (hlen : m / 5 ≤ L.length) (hnodup : (L.map fun v ↦ (v.col, v.row)).Nodup) :
    m / 10 ≤ #(lotTriggerSet r L) := by
  classical
  let L_row := L.filter fun v ↦ v.isRow
  let L_col := L.filter fun v ↦ !v.isRow
  have hsum : L_row.length + L_col.length = L.length :=
    (List.length_eq_length_filter_add (l := L) (fun v : MarkedLot ↦ v.isRow)).symm
  have hr1 : 1 ≤ r - 1 := by omega
  rcases (by omega : m / 10 ≤ L_row.length ∨ m / 10 ≤ L_col.length) with hrow | hcol
  · let P_row := L_row.map fun v ↦ (v.col, v.row)
    have hnodup_row : P_row.Nodup :=
      hnodup.sublist (List.Sublist.map _ (List.filter_sublist))
    let g_row : ℕ × ℕ → ℤ × ℤ := fun u ↦ lotTrigger r u.1 u.2 true
    have hinj : Function.Injective g_row := by
      intro ⟨c₁, l₁⟩ ⟨c₂, l₂⟩ heq
      simp only [g_row, lotTrigger_true, Prod.mk.injEq, Nat.cast_inj] at heq
      have hc : c₁ + 1 = c₂ + 1 := Nat.eq_of_mul_eq_mul_right hr1 heq.1
      have hl : l₁ = l₂ := Nat.eq_of_mul_eq_mul_right hr1 heq.2
      exact Prod.ext (by omega) hl
    have hsub : P_row.toFinset.image g_row ⊆ lotTriggerSet r L := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      rw [List.mem_toFinset, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      obtain ⟨hvL, hvis⟩ := List.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hvL, by simp [g_row, hvis]⟩
    calc
      m / 10 ≤ L_row.length := hrow
      _ = P_row.length := (List.length_map _).symm
      _ = #P_row.toFinset := (List.toFinset_card_of_nodup hnodup_row).symm
      _ = #(P_row.toFinset.image g_row) := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ #(lotTriggerSet r L) := Finset.card_le_card hsub
  · let P_col := L_col.map fun v ↦ (v.col, v.row)
    have hnodup_col : P_col.Nodup :=
      hnodup.sublist (List.Sublist.map _ (List.filter_sublist))
    let g_col : ℕ × ℕ → ℤ × ℤ := fun u ↦ lotTrigger r u.1 u.2 false
    have hinj : Function.Injective g_col := by
      intro ⟨c₁, l₁⟩ ⟨c₂, l₂⟩ heq
      simp only [g_col, lotTrigger_false, Prod.mk.injEq, Nat.cast_inj] at heq
      have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right hr1 heq.1
      have hl : l₁ + 1 = l₂ + 1 := Nat.eq_of_mul_eq_mul_right hr1 heq.2
      exact Prod.ext hc (by omega)
    have hsub : P_col.toFinset.image g_col ⊆ lotTriggerSet r L := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      rw [List.mem_toFinset, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      obtain ⟨hvL, hvis⟩ := List.mem_filter.mp hv
      have hv_false : v.isRow = false := by simpa using hvis
      exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hvL, by simp [g_col, hv_false]⟩
    calc
      m / 10 ≤ L_col.length := hcol
      _ = P_col.length := (List.length_map _).symm
      _ = #P_col.toFinset := (List.toFinset_card_of_nodup hnodup_col).symm
      _ = #(P_col.toFinset.image g_col) := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ #(lotTriggerSet r L) := Finset.card_le_card hsub

private lemma prod_setBernoulli_option_tree_le {α : Type*} (r : ℕ) (p₁ p₂ : unitInterval)
    (t : StateTree (Option α)) (fail₂ : α → Set (Set (ℤ × ℤ)))
    (hm₂ : ∀ a, MeasurableSet (fail₂ a)) {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hbound₂ : ∀ a, (setBer((Set.univ : Set (ℤ × ℤ)), p₂)).real (fail₂ a) ≤ δ₂) :
    let pairFail : Option α → Set (Set (ℤ × ℤ)) := fun opt ↦
      match opt with
      | none => Set.univ
      | some a => fail₂ a
    MeasurableSet {z : Set (ℤ × ℤ) × Set (ℤ × ℤ) | z.2 ∈ pairFail (t.eval r z.1)} ∧
      ((setBer((Set.univ : Set (ℤ × ℤ)), p₁)).prod
          (setBer((Set.univ : Set (ℤ × ℤ)), p₂))).real
          {z | z.2 ∈ pairFail (t.eval r z.1)} ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p₁)).real {S₁ | t.eval r S₁ = none} + δ₂ := by
  classical
  intro pairFail
  let μ₁ := setBer((Set.univ : Set (ℤ × ℤ)), p₁)
  let μ₂ := setBer((Set.univ : Set (ℤ × ℤ)), p₂)
  suffices ∀ (tr : StateTree (Option α)) (E₁ : Set (Set (ℤ × ℤ))), MeasurableSet E₁ →
      MeasurableSet {z : Set (ℤ × ℤ) × Set (ℤ × ℤ) | z.1 ∈ E₁ ∧ z.2 ∈ pairFail (tr.eval r z.1)} ∧
        (μ₁.prod μ₂).real {z | z.1 ∈ E₁ ∧ z.2 ∈ pairFail (tr.eval r z.1)} ≤
          μ₁.real (E₁ ∩ {S₁ | tr.eval r S₁ = none}) + μ₁.real E₁ * δ₂ by
    obtain ⟨hm, hle⟩ := this t Set.univ MeasurableSet.univ
    refine ⟨?_, ?_⟩
    · simpa using hm
    · simpa [probReal_univ] using hle
  intro tr
  induction tr with
  | leaf opt =>
    intro E₁ hmE₁
    cases opt with
    | none =>
      have heq : {z : Set (ℤ × ℤ) × Set (ℤ × ℤ) |
          z.1 ∈ E₁ ∧ z.2 ∈ pairFail ((StateTree.leaf none).eval r z.1)} = E₁ ×ˢ Set.univ := by
        ext ⟨S₁, S₂⟩; simp [pairFail]
      rw [heq]
      refine ⟨hmE₁.prod MeasurableSet.univ, ?_⟩
      have hprod : (μ₁.prod μ₂).real (E₁ ×ˢ Set.univ) = μ₁.real E₁ := by
        simp [measureReal_def, Measure.prod_prod]
      have hnone : E₁ ∩ {S₁ | (StateTree.leaf (none : Option α)).eval r S₁ = none} = E₁ := by
        ext S₁; simp
      rw [hprod, hnone]
      linarith [mul_nonneg (measureReal_nonneg (μ := μ₁) (s := E₁)) hδ₂]
    | some a =>
      have heq : {z : Set (ℤ × ℤ) × Set (ℤ × ℤ) |
          z.1 ∈ E₁ ∧ z.2 ∈ pairFail ((StateTree.leaf (some a)).eval r z.1)} =
          E₁ ×ˢ fail₂ a := by
        ext ⟨S₁, S₂⟩; simp [pairFail]
      rw [heq]
      refine ⟨hmE₁.prod (hm₂ a), ?_⟩
      have hprod : (μ₁.prod μ₂).real (E₁ ×ˢ fail₂ a) = μ₁.real E₁ * μ₂.real (fail₂ a) := by
        simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
      have hnone : E₁ ∩ {S₁ | (StateTree.leaf (some a)).eval r S₁ = none} = ∅ := by
        ext S₁; simp
      rw [hprod, hnone, measureReal_empty, zero_add]
      exact mul_le_mul_of_nonneg_left (hbound₂ a) measureReal_nonneg
  | branch c l isRow L R ihL ihR =>
    intro E₁ hmE₁
    let A : Set (Set (ℤ × ℤ)) := {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}
    have hmA : MeasurableSet A := measurableSet_subset_finset (lotSeg r c l isRow)
    obtain ⟨hmL, hleL⟩ := ihL (E₁ ∩ A) (hmE₁.inter hmA)
    obtain ⟨hmR, hleR⟩ := ihR (E₁ ∩ Aᶜ) (hmE₁.inter hmA.compl)
    have hsplit : {z : Set (ℤ × ℤ) × Set (ℤ × ℤ) |
        z.1 ∈ E₁ ∧ z.2 ∈ pairFail ((StateTree.branch c l isRow L R).eval r z.1)} =
        {z | z.1 ∈ E₁ ∩ A ∧ z.2 ∈ pairFail (L.eval r z.1)} ∪
          {z | z.1 ∈ E₁ ∩ Aᶜ ∧ z.2 ∈ pairFail (R.eval r z.1)} := by
      ext ⟨S₁, S₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        StateTree.eval_branch, A]
      by_cases hSA : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ <;> simp [hSA]
    have hdisj : Disjoint {z : Set (ℤ × ℤ) × Set (ℤ × ℤ) |
          z.1 ∈ E₁ ∩ A ∧ z.2 ∈ pairFail (L.eval r z.1)}
        {z | z.1 ∈ E₁ ∩ Aᶜ ∧ z.2 ∈ pairFail (R.eval r z.1)} := by
      rw [Set.disjoint_left]
      intro z h1 h2
      exact h2.1.2 h1.1.2
    rw [hsplit]
    refine ⟨hmL.union hmR, ?_⟩
    rw [measureReal_union hdisj hmR (measure_ne_top _ _) (measure_ne_top _ _)]
    have hnone_split : E₁ ∩ {S₁ | (StateTree.branch c l isRow L R).eval r S₁ = none} =
        ((E₁ ∩ A) ∩ {S₁ | L.eval r S₁ = none}) ∪
          ((E₁ ∩ Aᶜ) ∩ {S₁ | R.eval r S₁ = none}) := by
      ext S₁
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
        StateTree.eval_branch, A]
      by_cases hSA : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ <;> simp [hSA]
    have hdisj1 : Disjoint ((E₁ ∩ A) ∩ {S₁ | L.eval r S₁ = none})
        ((E₁ ∩ Aᶜ) ∩ {S₁ | R.eval r S₁ = none}) := by
      rw [Set.disjoint_left]
      intro S₁ h1 h2
      exact h2.1.2 h1.1.2
    have hnone_add : μ₁.real (E₁ ∩ {S₁ | (StateTree.branch c l isRow L R).eval r S₁ = none}) =
        μ₁.real ((E₁ ∩ A) ∩ {S₁ | L.eval r S₁ = none}) +
          μ₁.real ((E₁ ∩ Aᶜ) ∩ {S₁ | R.eval r S₁ = none}) := by
      rw [hnone_split, measureReal_union hdisj1
        ((hmE₁.inter hmA.compl).inter (measurableSet_stateTree_eval_none r R))
        (measure_ne_top _ _) (measure_ne_top _ _)]
    have hdisjEA : Disjoint (E₁ ∩ A) (E₁ ∩ Aᶜ) :=
      Disjoint.mono_left Set.inter_subset_right
        (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
    have hEA_add : μ₁.real (E₁ ∩ A) + μ₁.real (E₁ ∩ Aᶜ) = μ₁.real E₁ := by
      rw [← measureReal_union hdisjEA (hmE₁.inter hmA.compl)
        (measure_ne_top _ _) (measure_ne_top _ _), Set.inter_union_compl]
    calc
      (μ₁.prod μ₂).real {z | z.1 ∈ E₁ ∩ A ∧ z.2 ∈ pairFail (L.eval r z.1)} +
          (μ₁.prod μ₂).real {z | z.1 ∈ E₁ ∩ Aᶜ ∧ z.2 ∈ pairFail (R.eval r z.1)}
        ≤ (μ₁.real ((E₁ ∩ A) ∩ {S₁ | L.eval r S₁ = none}) + μ₁.real (E₁ ∩ A) * δ₂) +
            (μ₁.real ((E₁ ∩ Aᶜ) ∩ {S₁ | R.eval r S₁ = none}) + μ₁.real (E₁ ∩ Aᶜ) * δ₂) :=
          add_le_add hleL hleR
      _ = (μ₁.real ((E₁ ∩ A) ∩ {S₁ | L.eval r S₁ = none}) +
            μ₁.real ((E₁ ∩ Aᶜ) ∩ {S₁ | R.eval r S₁ = none})) +
            (μ₁.real (E₁ ∩ A) + μ₁.real (E₁ ∩ Aᶜ)) * δ₂ := by ring
      _ = μ₁.real (E₁ ∩ {S₁ | (StateTree.branch c l isRow L R).eval r S₁ = none}) +
            μ₁.real E₁ * δ₂ := by rw [← hnone_add, hEA_add]

private lemma sum_pow_succ_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (G : ℕ) :
    (∑ k ∈ Finset.range G, x ^ (k + 1)) ≤ 2 * x := by
  have htelesc : ∀ n : ℕ, (∑ k ∈ Finset.range n, x ^ (k + 1)) + 2 * x ^ (n + 1) ≤ 2 * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hpow_nn : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 _
      have hpow2 : x ^ (n + 2) = x * x ^ (n + 1) := pow_succ' x (n + 1)
      have hstep : x ^ (n + 1) + 2 * x ^ (n + 2) ≤ 2 * x ^ (n + 1) := by
        rw [hpow2]
        nlinarith
      linarith
  have hnn : 0 ≤ 2 * x ^ (G + 1) := by positivity
  linarith [htelesc G]

private lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; omega

private def bottomRowFilledAt (r ρ N T : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ : Set (ℤ × ℤ) | ∀ x ∈ Finset.range N,
    ((x : ℤ), (0 : ℤ)) ∈
      crossGrowthOn (lineGrowthZeroSet r r) ρ (latticeBox2D N : Set (ℤ × ℤ)) ξ₀ T}

private lemma measurableSet_bottomRowFilledAt (r ρ N T : ℕ) :
    MeasurableSet (bottomRowFilledAt r ρ N T) := by
  have heq : bottomRowFilledAt r ρ N T = ⋂ x ∈ Finset.range N,
      {ξ₀ | ((x : ℤ), (0 : ℤ)) ∈
        crossGrowthOn (lineGrowthZeroSet r r) ρ (latticeBox2D N : Set (ℤ × ℤ)) ξ₀ T} := by
    ext ξ₀; simp [bottomRowFilledAt]
  rw [heq]
  exact (Finset.range N).measurableSet_biInter fun x _ ↦
    (measurableSet_mem _).preimage (measurable_crossGrowthOn _ _ _ _)

private lemma isUpperSet_bottomRowFilledAt (r ρ N T : ℕ) :
    IsUpperSet (bottomRowFilledAt r ρ N T) :=
  fun _ _ h hmem x hx ↦ crossGrowthOn_mono (isLowerSet_lineGrowthZeroSet r r) ρ _ h T (hmem x hx)

private lemma prob_compl_bottomRowFilledAt_le {r ρ m : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    (hm : 30 ≤ m) (p : unitInterval) {A : ℝ} (hA : 60 ≤ A)
    (hmA : A ≤ (m : ℝ) * (scaleUnit (1 / 2) p : ℝ) ^ (r - 1)) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (bottomRowFilledAt r ρ (m * (r - 1)) ((Nat.log 2 m + 2) * (m * (r - 1))))ᶜ ≤
      3 * Real.exp (-A / 28) := by
  classical
  let p₁ : unitInterval := scaleUnit (1 / 2) p
  let G : ℕ := Nat.log 2 m + 1
  let N : ℕ := m * (r - 1)
  let T_steps : ℕ := (G + 1) * N
  let tr := exploreTree m (m / 5) G (.cont initExploreState)
  have hm3_ge : (m : ℝ) / 4 ≤ ((m / 3 : ℕ) : ℝ) := by
    have hnat : m ≤ 4 * (m / 3) := by omega
    have hcast : (m : ℝ) ≤ 4 * ((m / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm3_prod : A / 4 ≤ ((m / 3 : ℕ) : ℝ) * (p₁ : ℝ) ^ (r - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hm3_ge (pow_nonneg (unitInterval.nonneg p₁) (r - 1))
    linarith
  have h4 : 4 ≤ ((m / 3 : ℕ) : ℝ) * (p₁ : ℝ) ^ (r - 1) := by linarith
  let c₀ : ℝ := ((m / 3 : ℕ) : ℝ) * (p₁ : ℝ) ^ (r - 1) / 7
  have hc₀_ge : A / 28 ≤ c₀ := by dsimp only [c₀]; linarith
  have hc₀_one : 1 ≤ c₀ := by linarith
  have hnone_prob :
      (setBer((Set.univ : Set (ℤ × ℤ)), p₁)).real {S₁ | tr.eval r S₁ = none} ≤
        2 * Real.exp (-A / 28) := by
    have hraw := prob_exploreTree_eval_none_le (r := r) (by omega : 10 ≤ m) p₁ h4 G
      (stateInv_init (by omega)) (by simp [G]) (by simp)
      MeasurableSet.univ (dependsOnBoxes_empty r)
    rw [Set.univ_inter, probReal_univ, one_mul] at hraw
    have hsum_le : (∑ k ∈ Finset.range G,
        Real.exp (-((2 ^ (initExploreState.gen + k) : ℕ) : ℝ) * c₀)) ≤
        ∑ k ∈ Finset.range G, (Real.exp (-c₀)) ^ (k + 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hk : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast nat_succ_le_two_pow k
      simp only [initExploreState_gen, Nat.zero_add]
      nlinarith
    have hexp_half : Real.exp (-c₀) ≤ 1 / 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        Real.exp (-c₀) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by
            rw [one_div]
            exact inv_anti₀ zero_lt_two he1
    have hgeom := sum_pow_succ_le_two_mul (Real.exp_pos (-c₀)).le hexp_half G
    have hexp_A : Real.exp (-c₀) ≤ Real.exp (-A / 28) := Real.exp_le_exp.mpr (by linarith)
    linarith
  let fail₂ : List MarkedLot → Set (Set (ℤ × ℤ)) := fun L ↦
    if m / 10 ≤ #(lotTriggerSet r L) then
      {S₂ | Disjoint (lotTriggerSet r L : Set (ℤ × ℤ)) S₂}
    else ∅
  have hm₂ : ∀ L, MeasurableSet (fail₂ L) := by
    intro L; dsimp only [fail₂]
    split_ifs
    · exact measurableSet_disjoint_finset (lotTriggerSet r L)
    · exact MeasurableSet.empty
  let δ₂ : ℝ := (1 - (p₁ : ℝ)) ^ (m / 10)
  have hδ₂_nn : 0 ≤ δ₂ := pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p₁)) _
  have hbound₂ : ∀ L, (setBer((Set.univ : Set (ℤ × ℤ)), p₁)).real (fail₂ L) ≤ δ₂ := by
    intro L; dsimp only [fail₂]
    split_ifs with hcard
    · rw [setBernoulli_real_disjoint_finset p₁ (Set.subset_univ _)]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr (unitInterval.le_one p₁))
        (sub_le_self 1 (unitInterval.nonneg p₁)) hcard
    · rw [measureReal_empty]; exact hδ₂_nn
  obtain ⟨hmB, hprodB⟩ := prod_setBernoulli_option_tree_le r p₁ p₁ tr fail₂ hm₂ hδ₂_nn hbound₂
  have hq : (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₁ : ℝ) ≤ (p : ℝ) := by
    have hp₁_le : (p₁ : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) :=
      coe_scaleUnit_le_of_nonneg (by positivity) p
    have h1p₁ : 1 - (p₁ : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p₁)
    have hmul : (1 - (p₁ : ℝ)) * (p₁ : ℝ) ≤ 1 * (p₁ : ℝ) :=
      mul_le_mul_of_nonneg_right h1p₁ (unitInterval.nonneg p₁)
    linarith
  have hunion_le := setBernoulli_real_union_two_le_of_isUpperSet hq
    (isUpperSet_bottomRowFilledAt r ρ N T_steps)
    (measurableSet_bottomRowFilledAt r ρ N T_steps) hmB ?_
  · have hδ₂_exp : δ₂ ≤ Real.exp (-A / 28) := by
      have hm10_ge : (m : ℝ) / 20 ≤ ((m / 10 : ℕ) : ℝ) := by
        have hnat : m ≤ 20 * (m / 10) := by omega
        have hcast : (m : ℝ) ≤ 20 * ((m / 10 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hp_pow : (p₁ : ℝ) ^ (r - 1) ≤ (p₁ : ℝ) := by
        simpa using pow_le_pow_of_le_one (unitInterval.nonneg p₁) (unitInterval.le_one p₁)
          (by omega : 1 ≤ r - 1)
      have hmp₁ : A / 20 ≤ ((m / 10 : ℕ) : ℝ) * (p₁ : ℝ) := by
        have h1 : A / 20 ≤ (m : ℝ) / 20 * (p₁ : ℝ) ^ (r - 1) := by linarith
        have h2 : (m : ℝ) / 20 * (p₁ : ℝ) ^ (r - 1) ≤ ((m / 10 : ℕ) : ℝ) * (p₁ : ℝ) :=
          mul_le_mul hm10_ge hp_pow (pow_nonneg (unitInterval.nonneg p₁) _) (Nat.cast_nonneg _)
        linarith
      calc
        δ₂ ≤ (Real.exp (-(p₁ : ℝ))) ^ (m / 10) :=
          pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one p₁))
            (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-(((m / 10 : ℕ) : ℝ) * (p₁ : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-A / 28) := Real.exp_le_exp.mpr (by linarith)
    have h1 := hunion_le.trans hprodB
    have hgoal : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (bottomRowFilledAt r ρ (m * (r - 1)) ((Nat.log 2 m + 2) * (m * (r - 1))))ᶜ =
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (bottomRowFilledAt r ρ N T_steps)ᶜ := by
      rfl
    rw [hgoal]
    linarith
  · intro S₁ S₂ hnotA
    dsimp only [Set.mem_ofPred_eq]
    rcases hev : tr.eval r S₁ with _ | L
    · simp
    · have hL_init : LotsValid r m initExploreState.marked S₁ := by simp [lotsValid_def]
      obtain ⟨hL_val, hL_len, hL_nodup, hL_gen⟩ :=
        eval_exploreTree_lotsValid G (stateInv_init (by omega))
          (by simp [G]) (by simp) hL_init hev
      have hcard := card_lotTriggerSet_ge hr hL_len hL_nodup
      simp only [fail₂, hcard, ↓reduceIte, Set.mem_ofPred_eq]
      by_contra hnot_disj
      rw [Set.not_disjoint_iff] at hnot_disj
      obtain ⟨z, hzL, hzS₂⟩ := hnot_disj
      rw [Finset.mem_coe, lotTriggerSet, Finset.mem_image] at hzL
      obtain ⟨v, hv_mem, rfl⟩ := hzL
      rw [List.mem_toFinset] at hv_mem
      apply hnotA
      intro x hx
      rw [Finset.mem_range] at hx
      exact ancestor_chain_fill_bottom_row hr hρ (hL_val.mono_set Set.subset_union_left)
        hv_mem (Or.inr hzS₂) (hL_gen v hv_mem) (x : ℤ) (Int.natCast_nonneg x)
        (Nat.cast_lt.mpr hx)

end SprinklingAndBottomRow

/-! ### 2. Main symmetric line growth upper bounds -/

section MainUpperBounds

/-- **Hitting-time stochastic upper bound** for symmetric line
growth $\mathcal{Z} = [0, r - 1]^2$ with $r \ge 2$ and $\rho \ge r$:
$T \lesssim p^{-(r - 1)} \log(1 / p)$. -/
theorem stochLe_crossOriginHitTime_lineGrowthZeroSet_symm {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1)) * Real.log (1 / (p : ℝ))) := by
  let μ := fun p : unitInterval ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)
  let a : unitInterval → ℝ := fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1)) * Real.log (1 / (p : ℝ))
  rw [stochLe_def, Metric.tendsto_nhds]
  intro ε hε
  let A : ℝ := max 60 (28 * Real.log (6 / ε))
  have hA60 : 60 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hexp_eps : 3 * Real.exp (-A / 28) ≤ ε / 2 := by
    have hlog_le : 28 * Real.log (6 / ε) ≤ A := le_max_right _ _
    have hneg : -A / 28 ≤ -Real.log (6 / ε) := by linarith
    have hexp1 : Real.exp (-A / 28) ≤ Real.exp (-Real.log (6 / ε)) := Real.exp_le_exp.mpr hneg
    have hexp2 : Real.exp (-Real.log (6 / ε)) = ε / 6 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  let K₁ : ℝ := 2 * A * (2 : ℝ) ^ (r - 1)
  have hK₁_pos : 0 < K₁ := by positivity
  let C_A : ℝ := ((r : ℝ) / Real.log 2 + 2) * (K₁ * ((r - 1 : ℕ) : ℝ))
  have hC_pos : 0 < C_A := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  filter_upwards [Filter.eventually_gt_atTop C_A] with c hc
  rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)]
  have hev_prob : ∀ᶠ p in smallProbFilter,
      (μ p).real {ξ₀ | ennrealGeReal
        (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞) (c * a p)} ≤ ε / 2 := by
    have hthresh : 0 < min (1 / Real.exp 1) (1 / K₁) := lt_min (by positivity) (by positivity)
    filter_upwards [eventually_pos_smallProbFilter,
      eventually_coe_scaleUnit_eq (by positivity : (0 : ℝ) < 1 / 2),
      eventually_lt_smallProbFilter hthresh] with p hp0 hscale hp_lt
    let p₁ : unitInterval := scaleUnit (1 / 2) p
    have hp₁_eq : (p₁ : ℝ) = (1 / 2 : ℝ) * (p : ℝ) := hscale
    have hp₁_pos : 0 < (p₁ : ℝ) := by rw [hp₁_eq]; positivity
    have hp₁_pow_pos : 0 < (p₁ : ℝ) ^ (r - 1) := pow_pos hp₁_pos _
    have hp₁_pow_le1 : (p₁ : ℝ) ^ (r - 1) ≤ 1 :=
      pow_le_one₀ hp₁_pos.le (unitInterval.le_one p₁)
    let m : ℕ := ⌈A / (p₁ : ℝ) ^ (r - 1)⌉₊
    have hm_ge_div : A / (p₁ : ℝ) ^ (r - 1) ≤ (m : ℝ) := Nat.le_ceil _
    have hmA : A ≤ (m : ℝ) * (p₁ : ℝ) ^ (r - 1) := (div_le_iff₀ hp₁_pow_pos).mp hm_ge_div
    have hdiv_ge_A : A ≤ A / (p₁ : ℝ) ^ (r - 1) :=
      le_div_self hA_pos.le hp₁_pow_pos hp₁_pow_le1
    have hm30 : 30 ≤ m := by
      have : (60 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast (by linarith : (30 : ℝ) ≤ (m : ℝ))
    have hm_le_K₁ : (m : ℝ) ≤ K₁ * (p : ℝ) ^ (-((r : ℝ) - 1)) := by
      have hceil : (m : ℝ) ≤ A / (p₁ : ℝ) ^ (r - 1) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2A : A / (p₁ : ℝ) ^ (r - 1) + 1 ≤ 2 * A / (p₁ : ℝ) ^ (r - 1) := by
        rw [mul_div_assoc]
        linarith
      have hr_sub : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hrpow : (p : ℝ) ^ (-((r : ℝ) - 1)) = ((p : ℝ) ^ (r - 1))⁻¹ := by
        rw [hr_sub, Real.rpow_neg hp0.le, Real.rpow_natCast]
      have hdiv_eq : 2 * A / (p₁ : ℝ) ^ (r - 1) = K₁ * ((p : ℝ) ^ (r - 1))⁻¹ := by
        rw [hp₁_eq]
        dsimp only [K₁]
        have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
        field_simp
        rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
      rw [hrpow]
      linarith
    have hp_exp : (p : ℝ) < 1 / Real.exp 1 := lt_of_lt_of_le hp_lt (min_le_left _ _)
    have hp_K₁ : (p : ℝ) < 1 / K₁ := lt_of_lt_of_le hp_lt (min_le_right _ _)
    have hlog_ge1 : 1 < Real.log (1 / (p : ℝ)) := by
      have hexp_lt : Real.exp 1 < 1 / (p : ℝ) := (lt_div_iff₀ hp0).mpr (by
        have := (lt_div_iff₀ (Real.exp_pos 1)).mp hp_exp; linarith)
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have ha_pos : 0 < a p := mul_pos (Real.rpow_pos_of_pos hp0 _) (by linarith)
    have hm_le_inv_r : (m : ℝ) ≤ (1 / (p : ℝ)) ^ r := by
      have hK₁_lt : K₁ ≤ 1 / (p : ℝ) := ((lt_div_iff₀ hK₁_pos).mp hp_K₁).le |> fun h ↦
        (le_div_iff₀ hp0).mpr (by linarith)
      have hr_sub : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hrpow : (p : ℝ) ^ (-((r : ℝ) - 1)) = (1 / (p : ℝ)) ^ (r - 1) := by
        rw [hr_sub, Real.rpow_neg hp0.le, Real.rpow_natCast, one_div, inv_pow]
      have hpow_r : (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (r - 1) = (1 / (p : ℝ)) ^ r := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      calc
        (m : ℝ) ≤ K₁ * (1 / (p : ℝ)) ^ (r - 1) := by rwa [← hrpow]
        _ ≤ (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (r - 1) :=
            mul_le_mul_of_nonneg_right hK₁_lt (by positivity)
        _ = (1 / (p : ℝ)) ^ r := hpow_r
    have hlog_m_le : ((Nat.log 2 m + 2 : ℕ) : ℝ) ≤
        ((r : ℝ) / Real.log 2 + 2) * Real.log (1 / (p : ℝ)) := by
      have hpow2 : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      have hlog_2m : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log ((1 / (p : ℝ)) ^ r) :=
        Real.log_le_log (by positivity) (hpow2.trans hm_le_inv_r)
      rw [Real.log_pow, Real.log_pow] at hlog_2m
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : (Nat.log 2 m : ℝ) ≤ (r : ℝ) / Real.log 2 * Real.log (1 / (p : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        linarith
      push_cast
      linarith
    let T_steps : ℕ := (Nat.log 2 m + 2) * (m * (r - 1))
    have hT_le_CA : (T_steps : ℝ) ≤ C_A * a p := by
      have hN_le : ((m * (r - 1) : ℕ) : ℝ) ≤
          K₁ * ((r - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-((r : ℝ) - 1)) := by
        push_cast
        have := mul_le_mul_of_nonneg_right hm_le_K₁ (Nat.cast_nonneg (r - 1))
        linarith
      have hprod := mul_le_mul hlog_m_le hN_le (Nat.cast_nonneg _) (by positivity)
      have hT_cast : (T_steps : ℝ) = ((Nat.log 2 m + 2 : ℕ) : ℝ) * ((m * (r - 1) : ℕ) : ℝ) :=
        Nat.cast_mul _ _
      rw [hT_cast]
      dsimp only [C_A, a]
      linarith [show (((r : ℝ) / Real.log 2 + 2) * Real.log (1 / (p : ℝ))) *
          (K₁ * ((r - 1 : ℕ) : ℝ) * (p : ℝ) ^ (-((r : ℝ) - 1))) =
          (((r : ℝ) / Real.log 2 + 2) * (K₁ * ((r - 1 : ℕ) : ℝ))) *
            ((p : ℝ) ^ (-((r : ℝ) - 1)) * Real.log (1 / (p : ℝ))) by ring]
    have hT_lt_ca : (T_steps : ℝ) < c * a p :=
      hT_le_CA.trans_lt (mul_lt_mul_of_pos_right hc ha_pos)
    have hsub : {ξ₀ | ennrealGeReal
        (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞) (c * a p)} ⊆
        (bottomRowFilledAt r ρ (m * (r - 1)) T_steps)ᶜ := by
      intro ξ₀ hge hbot
      have hN_pos : 0 < m * (r - 1) := Nat.mul_pos (by omega) (by omega)
      have h0_mem := hbot 0 (Finset.mem_range.mpr hN_pos)
      have hhit_le := crossOriginHitTime_le_of_mem_crossGrowthOn
        (isLowerSet_lineGrowthZeroSet r r) h0_mem
      have hhit_real : ennrealLeReal
          (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞) (T_steps : ℝ) := by
        rw [ennrealLeReal_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ← ENat.toENNReal_coe]
        exact ENat.toENNReal_mono hhit_le
      exact not_ennrealLeReal_of_ennrealGeReal_of_lt hT_lt_ca hge hhit_real
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      ((prob_compl_bottomRowFilledAt_le hr hρ hm30 p hA60 hmA).trans hexp_eps)
  exact (Filter.limsup_le_of_le (isCoboundedUnder_le_measureReal_smallProbFilter μ _)
    hev_prob).trans_lt (half_lt_self hε)

private lemma eventually_pos_symm_hit_scale (r : ℕ) :
    ∀ᶠ p : unitInterval in smallProbFilter,
      0 < (p : ℝ) ^ (-((r : ℝ) - 1)) * Real.log (1 / (p : ℝ)) := by
  filter_upwards [eventually_pos_smallProbFilter, eventually_lt_one_smallProbFilter] with p hp0 hp1
  have h1 : 1 < 1 / (p : ℝ) := one_lt_one_div hp0 hp1
  exact mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.log_pos h1)

/-- High-probability hitting-time bound for symmetric line growth: if
$p^{-(r - 1)} \log(1 / p) = o(t(p))$ and $t(p) > 0$ eventually, then $T \le t(p)$ with high
probability. -/
theorem withHighProb_crossOriginHitTime_lineGrowthZeroSet_symm {r ρ : ℕ} (hr : 2 ≤ r)
    (hρ : r ≤ ρ) {t : unitInterval → ℝ} (ht_pos : ∀ᶠ p in smallProbFilter, 0 < t p)
    (ht : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 1)) * Real.log (1 / (p : ℝ)))
      =o[smallProbFilter] t) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealLeReal
        (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞) (t p)}) := by
  have hmX : ∀ p : unitInterval, Measurable fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  exact (stochLe_iff_withHighProb_le hmX (eventually_pos_symm_hit_scale r)).mp
    (stochLe_crossOriginHitTime_lineGrowthZeroSet_symm hr hρ) t ht_pos ht

/-- **`\label{lemma-line-sym-upper}` (hitting-time part)**: if $r \ge 2$, $\rho \ge r$, and
$t(p) \gg p^{-(r - 1)} \log(1 / p)$, then $T \lesssim t(p)$. -/
theorem lemma_line_sym_upper_hitTime {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    {t : unitInterval → ℝ} (ht_pos : ∀ᶠ p in smallProbFilter, 0 < t p)
    (ht : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 1)) * Real.log (1 / (p : ℝ)))
      =o[smallProbFilter] t) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞)) t := by
  have hmX : ∀ p : unitInterval, Measurable fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime (lineGrowthZeroSet r r) ρ ξ₀ : ℝ≥0∞) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  have hwhp := withHighProb_crossOriginHitTime_lineGrowthZeroSet_symm hr hρ ht_pos ht
  refine stochLe_of_withHighProb_le (C := 1) ht_pos
    (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal (hmX p) (1 * t p)) ?_
  simpa [one_mul] using hwhp

/-- Symmetric line growth $\mathcal{Z} = [0, r - 1]^2$ with $r \ge 2$ and $\rho \ge r$ has upper
power $\gamma_u = r - 1$. -/
theorem isUpperPower_lineGrowthZeroSet_symm {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    IsUpperPower (lineGrowthZeroSet r r) ρ ((r : ℝ) - 1) := by
  rw [isUpperPower_def]
  have hr_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  refine ⟨hr_pos, fun ε hε ↦ ?_⟩
  refine lemma_line_sym_upper_hitTime hr hρ
    (eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _) ?_
  have htend_inv : Tendsto (fun p : unitInterval ↦ 1 / (p : ℝ)) smallProbFilter atTop := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_nhdsGT_zero.comp tendsto_coe_smallProbFilter
  have hlog_o : (fun p : unitInterval ↦ Real.log (1 / (p : ℝ))) =o[smallProbFilter]
      (fun p : unitInterval ↦ (1 / (p : ℝ)) ^ ε) :=
    (isLittleO_log_rpow_atTop hε).comp_tendsto htend_inv
  have hmul_o := (Asymptotics.isBigO_refl
    (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 1))) smallProbFilter).mul_isLittleO hlog_o
  refine hmul_o.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  rw [one_div, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
  congr 1
  ring

private lemma one_sub_pow_ge_one_sub_mul {δ : ℝ} (hδ1 : δ ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.cast_add, Nat.cast_one]
    have hmul : (1 - δ) * (1 - (k : ℝ) * δ) ≤ (1 - δ) * (1 - δ) ^ k :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- Quantitative box-spanning threshold for symmetric line growth: for every $\eta > 0$, there
exists $B > 0$ such that eventually along `smallProbFilter`, every box size
$n \ge B \, p^{-(r - 1)}$ satisfies $\mathbb{P}_p(B_n \text{ is spanned}) \ge 1 - \eta$. -/
theorem eventually_prob_isBoxSpanned_lineGrowthZeroSet_symm {r ρ : ℕ} (hr : 2 ≤ r)
    (hρ : r ≤ ρ) {η : ℝ} (hη : 0 < η) :
    ∃ B > 0, ∀ᶠ p : unitInterval in smallProbFilter, ∀ n : ℕ,
      B * (p : ℝ) ^ (-((r : ℝ) - 1)) ≤ (n : ℝ) →
      1 - η ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpanned (lineGrowthZeroSet r r) ρ n ξ₀} := by
  let δ : ℝ := min (1 / 2) (η / (2 * (r : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let A : ℝ := max 60 (28 * Real.log (3 / δ))
  have hA60 : 60 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hexp_δ : 3 * Real.exp (-A / 28) ≤ δ := by
    have hlog_le : 28 * Real.log (3 / δ) ≤ A := le_max_right _ _
    have hexp1 : Real.exp (-A / 28) ≤ Real.exp (-Real.log (3 / δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-Real.log (3 / δ)) = δ / 3 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  let B : ℝ := 2 * (r : ℝ) * A * (2 : ℝ) ^ (r - 1) + 40 * (r : ℝ)
  refine ⟨B, by positivity, ?_⟩
  filter_upwards [eventually_pos_smallProbFilter, eventually_lt_one_smallProbFilter,
    eventually_coe_scaleUnit_eq (by positivity : (0 : ℝ) < 1 / 2)] with p hp0 hp1 hscale n hnB
  have hrpow_ge1 : 1 ≤ (p : ℝ) ^ (-((r : ℝ) - 1)) := by
    have hr_nn : 0 ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr; linarith
    calc
      (1 : ℝ) = (p : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (p : ℝ) ^ (-((r : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
  have hn_ge_40r : 40 * r ≤ n := by
    have h1 : 40 * (r : ℝ) ≤ B * (p : ℝ) ^ (-((r : ℝ) - 1)) := by
      have hB40 : 40 * (r : ℝ) ≤ B := by
        dsimp only [B]
        linarith [show (0 : ℝ) ≤ 2 * (r : ℝ) * A * (2 : ℝ) ^ (r - 1) by positivity]
      nlinarith
    exact_mod_cast h1.trans hnB
  let m : ℕ := (n - r) / (r - 1)
  have hm30 : 30 ≤ m := by
    dsimp only [m]
    have hmul : 30 * (r - 1) + r ≤ n := by omega
    have : 30 * (r - 1) ≤ n - r := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr this
  have hN_add_r : m * (r - 1) + r ≤ n := by
    have hle : m * (r - 1) ≤ n - r := Nat.div_mul_le_self (n - r) (r - 1)
    omega
  have hr_le_N : r ≤ m * (r - 1) := by
    calc
      r ≤ 2 * (r - 1) := by omega
      _ ≤ m * (r - 1) := Nat.mul_le_mul_right _ (by omega)
  let p₁ : unitInterval := scaleUnit (1 / 2) p
  have hmA : A ≤ (m : ℝ) * (p₁ : ℝ) ^ (r - 1) := by
    have hm_mul_ge : (n : ℝ) - 2 * (r : ℝ) ≤ (m : ℝ) * ((r - 1 : ℕ) : ℝ) := by
      have hdiv_mod : (r - 1) * m + (n - r) % (r - 1) = n - r := Nat.div_add_mod (n - r) (r - 1)
      rw [mul_comm] at hdiv_mod
      have hmod_lt : (n - r) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
      have hnat : n ≤ m * (r - 1) + 2 * r := by omega
      have hcast : (n : ℝ) ≤ (m : ℝ) * ((r - 1 : ℕ) : ℝ) + 2 * (r : ℝ) := by exact_mod_cast hnat
      linarith
    have hn_sub_ge : 2 * (r : ℝ) * A * (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) ≤
        (n : ℝ) - 2 * (r : ℝ) := by
      have h2r : 2 * (r : ℝ) ≤ 40 * (r : ℝ) * (p : ℝ) ^ (-((r : ℝ) - 1)) := by
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      have hB_exp : B * (p : ℝ) ^ (-((r : ℝ) - 1)) =
          2 * (r : ℝ) * A * (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) +
            40 * (r : ℝ) * (p : ℝ) ^ (-((r : ℝ) - 1)) := by dsimp only [B]; ring
      linarith
    have hr1_le_2r : ((r - 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have : (r - 1 : ℕ) ≤ 2 * r := by omega
      exact_mod_cast this
    have hm_ge : A * (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) ≤ (m : ℝ) := by
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      have h1 : A * (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) * ((r - 1 : ℕ) : ℝ) ≤
          (m : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        have hpos_fac : 0 ≤ A * (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) :=
          mul_nonneg (by positivity) (Real.rpow_pos_of_pos hp0 _).le
        have hmul_le := mul_le_mul_of_nonneg_left hr1_le_2r hpos_fac
        linarith
      exact le_of_mul_le_mul_right h1 hr1_pos
    have hr_sub : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hprod_one : (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) * (p₁ : ℝ) ^ (r - 1) = 1 := by
      rw [hr_sub, Real.rpow_neg hp0.le, Real.rpow_natCast, hscale]
      have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
      field_simp
      rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero]
    have hmul_p₁ := mul_le_mul_of_nonneg_right hm_ge (pow_nonneg (unitInterval.nonneg p₁) (r - 1))
    have heq : A * (2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) * (p₁ : ℝ) ^ (r - 1) =
        A * ((2 : ℝ) ^ (r - 1) * (p : ℝ) ^ (-((r : ℝ) - 1)) * (p₁ : ℝ) ^ (r - 1)) := by ring
    rw [heq, hprod_one, mul_one] at hmul_p₁
    exact hmul_p₁
  let N : ℕ := m * (r - 1)
  let T_steps : ℕ := (Nat.log 2 m + 2) * N
  have hbot_prob : 1 - δ ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      (bottomRowFilledAt r ρ N T_steps) := by
    have hm_bot := measurableSet_bottomRowFilledAt r ρ N T_steps
    have hcompl := prob_compl_bottomRowFilledAt_le hr hρ hm30 p hA60 hmA
    rw [probReal_compl_eq_one_sub hm_bot] at hcompl
    linarith
  let rowEvent : ℕ → Set (Set (ℤ × ℤ)) := fun j ↦
    {ξ₀ | ∀ x ∈ Finset.range n,
      ((x : ℤ), (j : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
        (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (n ^ 2)}
  have hm_row : ∀ j ∈ Finset.range r, MeasurableSet (rowEvent j) := fun j _ ↦ by
    have heq : rowEvent j = ⋂ x ∈ Finset.range n,
        {ξ₀ | ((x : ℤ), (j : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
          (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (n ^ 2)} := by ext ξ₀; simp [rowEvent]
    rw [heq]
    exact (Finset.range n).measurableSet_biInter fun x _ ↦
      (measurableSet_mem _).preimage (measurable_crossGrowthOn _ _ _ _)
  have hup_row : ∀ j ∈ Finset.range r, IsUpperSet (rowEvent j) :=
    fun j _ _ _ h hmem x hx ↦
      crossGrowthOn_mono (isLowerSet_lineGrowthZeroSet r r) ρ _ h (n ^ 2) (hmem x hx)
  have hprob_row : ∀ j ∈ Finset.range r,
      1 - δ ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (rowEvent j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    let v : ℤ × ℤ := (0, (j : ℤ))
    have hbij : Function.Bijective (· + v : ℤ × ℤ → ℤ × ℤ) := (Equiv.addRight v).bijective
    have hmeas_img : Measurable (Set.image (· + v : ℤ × ℤ → ℤ × ℤ)) :=
      measurable_image_set_of_injective hbij.injective
    have hmap := map_image_setBernoulli_univ_of_bijective hbij p
    have hpre_sub : bottomRowFilledAt r ρ N T_steps ⊆
        Set.image (· + v) ⁻¹' (rowEvent j) := by
      intro ξ₀ hbot x hx
      rw [Finset.mem_range] at hx
      have hdom : (· + v) '' (latticeBox2D N : Set (ℤ × ℤ)) ⊆
          (latticeBox2D n : Set (ℤ × ℤ)) := by
        rintro _ ⟨⟨x', y'⟩, hxy', rfl⟩
        rw [Finset.mem_coe, mem_latticeBox2D] at hxy' ⊢
        simp only [v, Prod.fst_add, Prod.snd_add, add_zero]
        omega
      have hr_init : ∀ x' : ℤ, 0 ≤ x' → x' < 0 + (r : ℤ) →
          (x', (j : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
            (latticeBox2D n : Set (ℤ × ℤ)) ((· + v) '' ξ₀) T_steps := by
        intro x' hx'0 hx'r
        have hx'N : x'.toNat ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have h0 := hbot x'.toNat hx'N
        have himg : ((x'.toNat : ℤ), (0 : ℤ)) + v ∈
            (· + v) '' crossGrowthOn (lineGrowthZeroSet r r) ρ
              (latticeBox2D N : Set (ℤ × ℤ)) ξ₀ T_steps := ⟨_, h0, rfl⟩
        rw [← crossGrowthOn_add_image] at himg
        have hdom_mem := crossGrowthOn_mono_domain (isLowerSet_lineGrowthZeroSet r r) ρ hdom
          ((· + v) '' ξ₀) T_steps himg
        simpa [v, Int.toNat_of_nonneg hx'0] using hdom_mem
      have hfill := crossGrowthOn_latticeBox2D_row_fill (by omega : 1 ≤ r) hρ
        (N := n) (y := (j : ℤ)) (i := 0)
        (Int.natCast_nonneg j) (by exact_mod_cast (by omega : j < n))
        le_rfl (by simpa using (by exact_mod_cast (by omega : r ≤ n) : (r : ℤ) ≤ (n : ℤ)))
        hr_init (x : ℤ) (Int.natCast_nonneg x) (Nat.cast_lt.mpr hx)
      rw [crossGrowthOn_add] at hfill
      have hmem_inf : ((x : ℤ), (j : ℤ)) ∈ crossGrowthOnInf (lineGrowthZeroSet r r) ρ
          (latticeBox2D n : Set (ℤ × ℤ)) ((· + v) '' ξ₀) :=
        mem_crossGrowthOnInf.mpr ⟨T_steps + n, hfill⟩
      rwa [crossGrowthOnInf_latticeBox2D_eq] at hmem_inf
    have hprob_eq : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (rowEvent j) =
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (Set.image (· + v) ⁻¹' (rowEvent j)) := by
      conv_lhs => rw [← hmap]
      exact map_measureReal_apply hmeas_img (hm_row j (Finset.mem_range.mpr hj))
    rw [hprob_eq]
    exact hbot_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpre_sub))
  have hfkg := setBernoulli_real_biInter_ge_prod_of_isUpperSet
    (Set.univ : Set (ℤ × ℤ)) p (Finset.range r) hup_row hm_row
  have hprod_ge : (1 - δ) ^ r ≤
      ∏ j ∈ Finset.range r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (rowEvent j) := by
    calc
      (1 - δ) ^ r = ∏ _ ∈ Finset.range r, (1 - δ) := by simp
      _ ≤ ∏ j ∈ Finset.range r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (rowEvent j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) hprob_row
  have hinter_sub : (⋂ j ∈ Finset.range r, rowEvent j) ⊆
      {ξ₀ | IsBoxSpanned (lineGrowthZeroSet r r) ρ n ξ₀} := by
    intro ξ₀ hmem
    refine isBoxSpanned_of_bottom_rows (by omega) hρ (by omega) fun j hj x hx0 hxn ↦ ?_
    have hj_mem : ξ₀ ∈ rowEvent j := Set.mem_iInter₂.mp hmem j (Finset.mem_range.mpr hj)
    have hx_nat : x.toNat ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsq := hj_mem x.toNat hx_nat
    rw [Int.toNat_of_nonneg hx0] at hsq
    exact mem_crossGrowthOnInf.mpr ⟨n ^ 2, hsq⟩
  have h1_sub_eta : 1 - η ≤ (1 - δ) ^ r := by
    have hbern := one_sub_pow_ge_one_sub_mul hδ_le1 r
    have hrδ : (r : ℝ) * δ ≤ η / 2 := by
      have hd : δ ≤ η / (2 * (r : ℝ)) := min_le_right _ _
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have := mul_le_mul_of_nonneg_left hd hr_pos.le
      have hcancel : (r : ℝ) * (η / (2 * (r : ℝ))) = η / 2 := by field_simp
      linarith
    linarith
  exact h1_sub_eta.trans (hprod_ge.trans (hfkg.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hinter_sub))))

/-- **`\label{lemma-line-sym-upper}` (box-spanning part)**: for $r \ge 2$, $\rho \ge r$, and any
box-size sequence $n(p)$ with $p^{-(r - 1)} = o(n(p))$, $B_{n(p)}$ is spanned with high
probability. -/
theorem lemma_line_sym_upper_isBoxSpanned {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 1))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpanned (lineGrowthZeroSet r r) ρ (n p) ξ₀}) := by
  rw [withHighProb_def, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B, hB_pos, hevB⟩ := eventually_prob_isBoxSpanned_lineGrowthZeroSet_symm hr hρ
    (half_pos hε)
  filter_upwards [eventually_pos_smallProbFilter, hn.bound (inv_pos.mpr hB_pos), hevB] with
    p hp0 hbound hp_span
  have hrpow_pos : 0 < (p : ℝ) ^ (-((r : ℝ) - 1)) := Real.rpow_pos_of_pos hp0 _
  rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hBn : B * (p : ℝ) ^ (-((r : ℝ) - 1)) ≤ (n p : ℝ) := (le_inv_mul_iff₀ hB_pos).mp hbound
  have hprob_ge := hp_span (n p) hBn
  have hprob_le : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | IsBoxSpanned (lineGrowthZeroSet r r) ρ (n p) ξ₀} ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Critical-length stochastic upper bound** for symmetric line growth $\mathcal{Z} =
[0, r - 1]^2$ with $r \ge 2$ and $\rho \ge r$: $L_c \lesssim p^{-(r - 1)}$. -/
theorem stochLe_criticalLength_lineGrowthZeroSet_symm {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p _ ↦ (criticalLength (lineGrowthZeroSet r r) ρ p : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1))) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-((r : ℝ) - 1)) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochLe_iff_withHighProb_le (fun _ ↦ measurable_const) ha_pos]
  intro t ht_pos ht
  let n : unitInterval → ℕ := fun p ↦ max 1 ⌊t p⌋₊
  have hr_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr; linarith
  have htend_atTop : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 1)))
      smallProbFilter atTop := tendsto_rpow_neg_atTop_smallProbFilter hr_pos
  have ht_ge2 : ∀ᶠ p in smallProbFilter, 2 ≤ t p := by
    filter_upwards [ha_pos, ht_pos, ht.bound zero_lt_one,
      htend_atTop.eventually (Filter.eventually_ge_atTop 2)] with p hpa hpt hb hp2
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le, one_mul] at hb
    linarith
  have hn_o : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 1))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [ha_pos, ht_ge2, ht.bound (half_pos hc)] with p hpa hpt2 hb
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg (by linarith)] at hb
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hfloor_ge1 : 1 ≤ ⌊t p⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t p))
    have hn_eq : n p = ⌊t p⌋₊ := max_eq_right hfloor_ge1
    have ht_half : t p / 2 ≤ (n p : ℝ) := by
      rw [hn_eq]
      have hlt := Nat.lt_floor_add_one (t p)
      linarith
    calc
      (p : ℝ) ^ (-((r : ℝ) - 1)) ≤ (c / 2) * t p := hb
      _ = c * (t p / 2) := by ring
      _ ≤ c * (n p : ℝ) := mul_le_mul_of_nonneg_left ht_half hc.le
  have hwhp := lemma_line_sym_upper_isBoxSpanned hr hρ hn_o
  have hev_half : ∀ᶠ p in smallProbFilter, (1 / 2 : ℝ) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpanned (lineGrowthZeroSet r r) ρ (n p) ξ₀} := by
    have h1 := ((withHighProb_def _ _).mp hwhp).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    exact h1.mono fun _ h ↦ h.le
  rw [withHighProb_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht_ge2, hev_half] with p hpt2 hhalf
  have hfloor_ge1 : 1 ≤ ⌊t p⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t p))
  have hn_eq : n p = ⌊t p⌋₊ := max_eq_right hfloor_ge1
  have hcrit_le : criticalLength (lineGrowthZeroSet r r) ρ p ≤ (n p : ℕ∞) :=
    criticalLength_le_of_half_le_prob (le_max_left 1 _) hhalf
  have hn_le_t : (n p : ℝ) ≤ t p := by
    rw [hn_eq]
    exact Nat.floor_le (by linarith)
  have huniv : {ξ₀ : Set (ℤ × ℤ) | ennrealLeReal
      (criticalLength (lineGrowthZeroSet r r) ρ p : ℝ≥0∞) (t p)} = Set.univ := by
    ext _
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [ennrealLeReal_of_nonneg (by linarith)]
    calc
      (criticalLength (lineGrowthZeroSet r r) ρ p : ℝ≥0∞)
        ≤ ((n p : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcrit_le
      _ = (n p : ℝ≥0∞) := ENat.toENNReal_coe (n p)
      _ = ENNReal.ofReal (n p : ℝ) := (ENNReal.ofReal_natCast (n p)).symm
      _ ≤ ENNReal.ofReal (t p) := ENNReal.ofReal_le_ofReal hn_le_t
  rw [huniv, probReal_univ]

end MainUpperBounds

end Papers.arxiv_2305_04378
