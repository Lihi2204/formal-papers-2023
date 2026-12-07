module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700v1, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy
public import Mathlib.Combinatorics.Matroid.Basic
public import Papers.arxiv_2304_04700.ContinuousGreedyPipage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.Linarith

/-!
# Fast Greedy Algorithm, Matroid Relaxation P.3, and Lemma 3 (`arXiv:2304.04700v1`)

This module formalizes Section 3.3 ("A Fast Greedy Algorithm", `main.tex:285-343`):
- **Lemma 3** (`main.tex:305-309`): the optimal solution `A^{P2}` of **P.2**
  satisfies `f(A^{P2}) ≥ (1 - 1/e)^2 OPT`.
- **Matroid structure of P.3** (`main.tex:317-331`): under a partition `V = \bigsqcup_t V_t`
  and `\sum_t ⌊α_t⌋ ≤ b`, the constraint system **P.3** defines a `Matroid V`.
- **Fast Greedy Algorithm** (`main.tex:331-342`): instantiated directly via
  `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy` and proved to return a
  **P.2**-feasible set `A^g` achieving `f(A^g) ≥ (1 - 1/e)^2 / 2 * OPT` using
  `Cslib.Algorithms.Lean.Submodular.half_le_submodularMatroidGreedy_of_matroid`.

## Main definitions

- `p3Matroid`: the Mathlib `Matroid V` formed by the **P.3** independence constraints.
- `p3IndepBool`: Boolean independence test for **P.3**.
- `fastGreedy`: the Fisher–Nemhauser–Wolsey greedy algorithm on `p3Matroid` via
  `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy`.

## Main results

- `lemma_2`: `(1 - 1/e)^2 OPT ≤ f(A^{P2})` (**Lemma 3**, `main.tex:305-309`).
- `isFeasibleP3_of_isFeasibleP2`: every **P.2**-feasible set is **P.3**-feasible.
- `fastGreedy_isFeasibleP2`: the output `A^g` of `fastGreedy` is **P.2**-feasible (`main.tex:337`).
- `theorem_fastGreedy`: `f(A^g) ≥ (1 - 1/e)^2 / 2 * OPT` and `A^g` is **P.2**-feasible
  (**Theorem 2**, `main.tex:339-342`).
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

section FastGreedySection

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- **Lemma 3 (`main.tex:305-309`)**: for non-overlapping groups partitioning `V`,
the optimal solution `A^{P2}` of **P.2** satisfies `f(A^{P2}) ≥ (1 - 1/e)^2 OPT`. -/
theorem lemma_2 {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {xStar : Finset V → ℝ} {A_P2 : Finset V}
    (hx : IsOptimalP0 f groups α β b xStar) (hA : IsOptimalP2 f groups α β b A_P2) :
    (1 - Real.exp (-1)) ^ 2 * p0Objective f b xStar ≤ f A_P2 := by
  obtain ⟨y', _, _, _, _, hval, hfeas⟩ := theorem_1 hf hmono hf0 hdisj hcover hx
  exact hval.trans (hA.ge_of_feasible _ hfeas)

/-- Whenever **P.0** is feasible under a partition of `V`, **P.2** is feasible and admits an
optimal solution `A^{P2}`. -/
theorem exists_optimal_p2 {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} (hfeas : ∃ x, IsFeasibleP0 groups α β b x) :
    ∃ A_P2, IsOptimalP2 f groups α β b A_P2 := by
  classical
  obtain ⟨xStar, hxStar⟩ := exists_optimal_p0 f groups α β b hfeas
  obtain ⟨y', _, _, _, _, _, hA0⟩ := theorem_1 hf hmono hf0 hdisj hcover hxStar
  let S2 : Finset (Finset V) := Finset.univ.filter fun S ↦ IsFeasibleP2 groups α β b S
  have hne : S2.Nonempty :=
    ⟨pipageRound f groups y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S2 f hne
  exact ⟨A, (Finset.mem_filter.mp hA).2,
    fun T hT ↦ hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩

/-- Partition cardinality decomposition: `|S| = \sum_t |S \cap V_t|` when `V = \bigsqcup_t V_t`. -/
theorem card_eq_sum_inter_groups
    {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ) (S : Finset V) :
    S.card = ∑ t : ι, (S ∩ groups t).card := by
  have hS : S = Finset.univ.biUnion fun t ↦ S ∩ groups t := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hv
      have hmem : v ∈ Finset.univ.biUnion groups := hcover ▸ Finset.mem_univ v
      obtain ⟨t, _, hvt⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨t, hv, hvt⟩
    · rintro ⟨_, hv, _⟩
      exact hv
  conv_lhs => rw [hS]
  rw [Finset.card_biUnion]
  intro t₁ _ t₂ _ hne
  exact (hdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Every **P.2**-feasible set is feasible for **P.3** (`main.tex:331`). -/
theorem isFeasibleP3_of_isFeasibleP2
    {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {S : Finset V} (hS : IsFeasibleP2 groups α β b S) :
    IsFeasibleP3 groups α β b S := by
  refine ⟨hS.group_upper, ?_⟩
  have hsum : ∑ t : ι, max ⌊α t⌋₊ (S ∩ groups t).card = ∑ t : ι, (S ∩ groups t).card :=
    Finset.sum_congr rfl fun t _ ↦ max_eq_right (hS.group_lower t)
  rw [hsum, ← card_eq_sum_inter_groups hdisj hcover S]
  exact hS.card_le

/-- Feasibility of **P.0** under pairwise disjoint groups implies the three discrete quota
consistency inequalities: `⌊α_t⌋ ≤ |V_t|`, `⌊α_t⌋ ≤ ⌈β_t⌉`, and `\sum_t ⌊α_t⌋ ≤ b`. -/
theorem p0_feasible_quota_bounds
    {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    {α β : ι → ℝ} {b : ℕ} {x : Finset V → ℝ} (hx : IsFeasibleP0 groups α β b x) :
    (∀ t, ⌊α t⌋₊ ≤ (groups t).card) ∧
      (∀ t, (⌊α t⌋₊ : ℤ) ≤ ⌈β t⌉) ∧
      ∑ t : ι, ⌊α t⌋₊ ≤ b := by
  have hyB := mem_polytopeB_iff.mp (marginalVec_mem_polytopeB hdisj hx)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have hle : α t ≤ ((groups t).card : ℝ) := by
      calc α t ≤ ∑ i ∈ groups t, marginalVec b x i := (hyB.2.1 t).1
        _ ≤ ∑ _i ∈ groups t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hyB.1 i).2
        _ = ((groups t).card : ℝ) := by simp
    exact Nat.floor_le_of_le hle
  · have hle : α t ≤ β t := (hyB.2.1 t).1.trans (hyB.2.1 t).2
    have h1 : ((⌊α t⌋₊ : ℤ) : ℝ) ≤ (⌈β t⌉ : ℝ) := by
      by_cases hα : 0 ≤ α t
      · exact (Nat.floor_le hα).trans (hle.trans (Int.le_ceil (β t)))
      · have hβ0 : 0 ≤ β t := (Finset.sum_nonneg fun i _ ↦ (hyB.1 i).1).trans (hyB.2.1 t).2
        simpa [Nat.floor_of_nonpos (le_of_not_ge hα)] using hβ0.trans (Int.le_ceil (β t))
    exact_mod_cast h1
  · have hsum_real : ((∑ t : ι, ⌊α t⌋₊ : ℕ) : ℝ) ≤ (b : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ t : ι, (⌊α t⌋₊ : ℝ)
          ≤ ∑ t : ι, ∑ i ∈ groups t, marginalVec b x i := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hsum_nonneg : 0 ≤ ∑ i ∈ groups t, marginalVec b x i :=
              Finset.sum_nonneg fun i _ ↦ (hyB.1 i).1
            by_cases hα : 0 ≤ α t
            · exact (Nat.floor_le hα).trans (hyB.2.1 t).1
            · rw [Nat.floor_of_nonpos (le_of_not_ge hα), Nat.cast_zero]
              exact hsum_nonneg
        _ ≤ (b : ℝ) := hyB.2.2
    exact_mod_cast hsum_real

omit [Fintype V] in
private theorem isFeasibleP3_empty {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    (hβ : ∀ t, (0 : ℤ) ≤ ⌈β t⌉) (hsum_lo : ∑ t : ι, ⌊α t⌋₊ ≤ b) :
    IsFeasibleP3 groups α β b ∅ := by
  refine ⟨fun t ↦ by simpa using hβ t, ?_⟩
  simpa using hsum_lo

omit [Fintype V] in
private theorem isFeasibleP3_subset {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    {A B : Finset V} (hB : IsFeasibleP3 groups α β b B) (hAB : A ⊆ B) :
    IsFeasibleP3 groups α β b A := by
  refine ⟨fun t ↦ (Int.ofNat_le.mpr
      (Finset.card_le_card (Finset.inter_subset_inter_right hAB))).trans (hB.group_upper t), ?_⟩
  refine (Finset.sum_le_sum fun t _ ↦ ?_).trans hB.sum_max_le
  exact max_le_max_left _ (Finset.card_le_card (Finset.inter_subset_inter_right hAB))

private theorem isFeasibleP3_augment {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {I J : Finset V}
    (hI : IsFeasibleP3 groups α β b I) (hJ : IsFeasibleP3 groups α β b J)
    (hcard : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ IsFeasibleP3 groups α β b (insert e I) := by
  classical
  have hcard_insert_eq : ∀ (e : V) (t₀ : ι), e ∈ groups t₀ → e ∉ I → ∀ t : ι,
      ((insert e I) ∩ groups t).card =
        if t = t₀ then (I ∩ groups t).card + 1 else (I ∩ groups t).card := by
    intro e t₀ het₀ heI t
    by_cases ht : t = t₀
    · subst ht
      have hset : (insert e I) ∩ groups t = insert e (I ∩ groups t) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hvI, hvt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hvI, hvt⟩
        · rintro (rfl | ⟨hvI, hvt⟩)
          · exact ⟨Or.inl rfl, het₀⟩
          · exact ⟨Or.inr hvI, hvt⟩
      simp only [↓reduceIte, hset,
        Finset.card_insert_of_notMem (fun h ↦ heI (Finset.mem_inter.mp h).1)]
    · have henot : e ∉ groups t := Finset.disjoint_right.mp (hdisj ht) het₀
      have hset : (insert e I) ∩ groups t = I ∩ groups t := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hvI, hvt⟩
          · exact absurd hvt henot
          · exact ⟨hvI, hvt⟩
        · rintro ⟨hvI, hvt⟩
          exact ⟨Or.inr hvI, hvt⟩
      simp only [ht, ↓reduceIte, hset]
  by_cases hcase1 : ∃ t : ι,
      (I ∩ groups t).card < ⌊α t⌋₊ ∧ (I ∩ groups t).card < (J ∩ groups t).card
  · obtain ⟨t₀, hlt_lo, hlt_J⟩ := hcase1
    obtain ⟨e, heJ, heI'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_J
    have heJ_mem : e ∈ J := (Finset.mem_inter.mp heJ).1
    have het₀ : e ∈ groups t₀ := (Finset.mem_inter.mp heJ).2
    have heI : e ∉ I := fun h ↦ heI' (Finset.mem_inter.mpr ⟨h, het₀⟩)
    refine ⟨e, heJ_mem, heI, fun t ↦ ?_, ?_⟩
    · rw [hcard_insert_eq e t₀ het₀ heI t]
      split_ifs with ht
      · subst ht; have := hJ.group_upper t; omega
      · exact hI.group_upper t
    · have hsum_eq : ∑ t : ι, max ⌊α t⌋₊ ((insert e I) ∩ groups t).card =
          ∑ t : ι, max ⌊α t⌋₊ (I ∩ groups t).card := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hcard_insert_eq e t₀ het₀ heI t]
        split_ifs with ht
        · subst ht; omega
        · rfl
      rw [hsum_eq]
      exact hI.sum_max_le
  · push Not at hcase1
    -- For each `t`, `max ⌊α t⌋₊ |I ∩ V_t| + |J ∩ V_t| ≤ max ⌊α t⌋₊ |J ∩ V_t| + |I ∩ V_t|`.
    have hpt : ∀ t : ι,
        max ⌊α t⌋₊ (I ∩ groups t).card + (J ∩ groups t).card ≤
          max ⌊α t⌋₊ (J ∩ groups t).card + (I ∩ groups t).card := by
      intro t
      by_cases hlt : (I ∩ groups t).card < ⌊α t⌋₊
      · have hJI := hcase1 t hlt
        omega
      · omega
    have hsum_ineq := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpt t
    simp only [Finset.sum_add_distrib] at hsum_ineq
    rw [← card_eq_sum_inter_groups hdisj hcover J,
      ← card_eq_sum_inter_groups hdisj hcover I] at hsum_ineq
    have hsum_strict : ∑ t : ι, max ⌊α t⌋₊ (I ∩ groups t).card < b := by
      have := hJ.sum_max_le
      omega
    have hsum_lt : ∑ t : ι, (I ∩ groups t).card < ∑ t : ι, (J ∩ groups t).card := by
      rwa [← card_eq_sum_inter_groups hdisj hcover I, ← card_eq_sum_inter_groups hdisj hcover J]
    obtain ⟨t₀, _, hlt_J⟩ := Finset.exists_lt_of_sum_lt hsum_lt
    obtain ⟨e, heJ, heI'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_J
    have heJ_mem : e ∈ J := (Finset.mem_inter.mp heJ).1
    have het₀ : e ∈ groups t₀ := (Finset.mem_inter.mp heJ).2
    have heI : e ∉ I := fun h ↦ heI' (Finset.mem_inter.mpr ⟨h, het₀⟩)
    refine ⟨e, heJ_mem, heI, fun t ↦ ?_, ?_⟩
    · rw [hcard_insert_eq e t₀ het₀ heI t]
      split_ifs with ht
      · subst ht; have := hJ.group_upper t; omega
      · exact hI.group_upper t
    · have hsum_le : ∑ t : ι, max ⌊α t⌋₊ ((insert e I) ∩ groups t).card ≤
          (∑ t : ι, max ⌊α t⌋₊ (I ∩ groups t).card) + 1 := by
        have hstep : ∀ t : ι, max ⌊α t⌋₊ ((insert e I) ∩ groups t).card ≤
            max ⌊α t⌋₊ (I ∩ groups t).card + (if t = t₀ then 1 else 0) := by
          intro t
          rw [hcard_insert_eq e t₀ het₀ heI t]
          split_ifs with ht <;> omega
        calc ∑ t : ι, max ⌊α t⌋₊ ((insert e I) ∩ groups t).card
            ≤ ∑ t : ι, (max ⌊α t⌋₊ (I ∩ groups t).card + if t = t₀ then 1 else 0) :=
              Finset.sum_le_sum fun t _ ↦ hstep t
          _ = (∑ t : ι, max ⌊α t⌋₊ (I ∩ groups t).card) + 1 := by
              rw [Finset.sum_add_distrib]
              simp
      omega

/-- **The P.3 Matroid (`main.tex:331`)**: under a partition `V = \bigsqcup_t V_t` with
`0 ≤ β_t` and `\sum_t ⌊α_t⌋ ≤ b`, the **P.3** feasibility predicate forms a Mathlib
`Matroid V`. -/
noncomputable def p3Matroid (groups : ι → Finset V)
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    (α β : ι → ℝ) (b : ℕ) (hβ : ∀ t, 0 ≤ β t) (hsum_lo : ∑ t : ι, ⌊α t⌋₊ ≤ b) :
    Matroid V :=
  (IndepMatroid.ofFinset Set.univ (IsFeasibleP3 groups α β b)
    (isFeasibleP3_empty (fun t ↦ Int.ceil_nonneg (hβ t)) hsum_lo)
    (fun _ _ hB hAB ↦ isFeasibleP3_subset hB hAB)
    (fun _ _ hI hJ hcard ↦ isFeasibleP3_augment hdisj hcover hI hJ hcard)
    (fun _ _ ↦ Set.subset_univ _)).matroid

theorem p3Matroid_indep_iff (groups : ι → Finset V)
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    (α β : ι → ℝ) (b : ℕ) (hβ : ∀ t, 0 ≤ β t)
    (hsum_lo : ∑ t : ι, ⌊α t⌋₊ ≤ b) (S : Finset V) :
    (p3Matroid groups hdisj hcover α β b hβ hsum_lo).Indep (S : Set V) ↔
      IsFeasibleP3 groups α β b S := by
  simp [p3Matroid]

/-- Boolean independence oracle for the **P.3** matroid. -/
noncomputable def p3IndepBool (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (S : Finset V) : Bool :=
  by classical exact decide (IsFeasibleP3 groups α β b S)

omit [Fintype V] in
theorem p3IndepBool_eq_true_iff (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ) (S : Finset V) :
    p3IndepBool groups α β b S = true ↔ IsFeasibleP3 groups α β b S := by
  classical
  simp [p3IndepBool]

/-- **Fast Greedy Algorithm (Section 3.3, `main.tex:331`)**: runs the Fisher–Nemhauser–Wolsey
matroid greedy algorithm `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy` over the
**P.3** matroid on the ground list `xs`. -/
noncomputable def fastGreedy (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    (b : ℕ) (xs : List V) : Finset V :=
  submodularMatroidGreedy f (p3IndepBool groups α β b) xs

/-- The output `A^g` of `fastGreedy` is always a feasible solution of **P.2** (`main.tex:337`). -/
theorem fastGreedy_isFeasibleP2 (f : Finset V → ℝ) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {xs : List V} (hxs : ∀ v : V, v ∈ xs)
    (hcap : ∀ t, ⌊α t⌋₊ ≤ (groups t).card)
    (hlohi : ∀ t, (⌊α t⌋₊ : ℤ) ≤ ⌈β t⌉)
    (hsum_lo : ∑ t : ι, ⌊α t⌋₊ ≤ b) :
    IsFeasibleP2 groups α β b (fastGreedy f groups α β b xs) := by
  classical
  set Ag := fastGreedy f groups α β b xs
  have hβ_ceil : ∀ t, (0 : ℤ) ≤ ⌈β t⌉ := fun t ↦ by have := hlohi t; omega
  have hP3 : IsFeasibleP3 groups α β b Ag :=
    (p3IndepBool_eq_true_iff groups α β b Ag).mp
      (indep_submodularMatroidGreedy (f := f)
        ((p3IndepBool_eq_true_iff groups α β b ∅).mpr (isFeasibleP3_empty hβ_ceil hsum_lo)) xs)
  have hcard : Ag.card ≤ b := by
    rw [card_eq_sum_inter_groups hdisj hcover Ag]
    exact (Finset.sum_le_sum fun t _ ↦ le_max_right ⌊α t⌋₊ (Ag ∩ groups t).card).trans
      hP3.sum_max_le
  refine ⟨hcard, fun t ↦ ?_, hP3.group_upper⟩
  by_contra hlt
  push Not at hlt
  have hlt_grp : (Ag ∩ groups t).card < (groups t).card := hlt.trans_le (hcap t)
  obtain ⟨e, he_grp, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_grp
  have heAg : e ∉ Ag := fun h ↦ he_not (Finset.mem_inter.mpr ⟨h, he_grp⟩)
  have hnot_ins : p3IndepBool groups α β b (insert e Ag) = false :=
    not_indep_insert_submodularMatroidGreedy f (p3IndepBool groups α β b) (hxs e) heAg
  have hins_P3 : IsFeasibleP3 groups α β b (insert e Ag) := by
    have hcard_ins : ∀ s : ι, ((insert e Ag) ∩ groups s).card =
        if s = t then (Ag ∩ groups s).card + 1 else (Ag ∩ groups s).card := by
      intro s
      by_cases hst : s = t
      · subst hst
        have hset : (insert e Ag) ∩ groups s = insert e (Ag ∩ groups s) := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hv, hvs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hv, hvs⟩
          · rintro (rfl | ⟨hv, hvs⟩)
            · exact ⟨Or.inl rfl, he_grp⟩
            · exact ⟨Or.inr hv, hvs⟩
        simp only [↓reduceIte, hset, Finset.card_insert_of_notMem he_not]
      · have henot : e ∉ groups s := Finset.disjoint_right.mp (hdisj hst) he_grp
        have hset : (insert e Ag) ∩ groups s = Ag ∩ groups s := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hv, hvs⟩
            · exact absurd hvs henot
            · exact ⟨hv, hvs⟩
          · rintro ⟨hv, hvs⟩
            exact ⟨Or.inr hv, hvs⟩
        simp only [hst, ↓reduceIte, hset]
    refine ⟨fun s ↦ ?_, ?_⟩
    · rw [hcard_ins s]
      split_ifs with hst
      · subst hst; have := hlohi s; omega
      · exact hP3.group_upper s
    · have hsum_eq : ∑ s : ι, max ⌊α s⌋₊ ((insert e Ag) ∩ groups s).card =
          ∑ s : ι, max ⌊α s⌋₊ (Ag ∩ groups s).card := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hcard_ins s]
        split_ifs with hst
        · subst hst; omega
        · rfl
      rw [hsum_eq]
      exact hP3.sum_max_le
  have htrue : p3IndepBool groups α β b (insert e Ag) = true :=
    (p3IndepBool_eq_true_iff groups α β b (insert e Ag)).mpr hins_P3
  exact Bool.false_ne_true (hnot_ins.symm.trans htrue)

/-- **Section 3.3 Theorem (`main.tex:339-342`)**: the fast greedy algorithm `A^g` satisfies
`f(A^g) ≥ (1 - 1/e)^2 / 2 * OPT`, `|A^g| ≤ b`, and `⌊α_t⌋ ≤ |A^g ∩ V_t| ≤ ⌈β_t⌉` for all `t`. -/
theorem theorem_fastGreedy {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    (hcover : Finset.univ.biUnion groups = Finset.univ)
    {α β : ι → ℝ} {b : ℕ} {xStar : Finset V → ℝ}
    (hx : IsOptimalP0 f groups α β b xStar)
    {xs : List V} (hxs : ∀ v : V, v ∈ xs) :
    let Ag := fastGreedy f groups α β b xs
    (1 - Real.exp (-1)) ^ 2 / 2 * p0Objective f b xStar ≤ f Ag ∧
      IsFeasibleP2 groups α β b Ag := by
  intro Ag
  obtain ⟨hcap, hlohi, hsum_lo⟩ := p0_feasible_quota_bounds hdisj hx.feasible
  have hAg_P2 : IsFeasibleP2 groups α β b Ag :=
    fastGreedy_isFeasibleP2 f hdisj hcover hxs hcap hlohi hsum_lo
  obtain ⟨A_P2, hA_P2⟩ := exists_optimal_p2 hf hmono hf0 hdisj hcover ⟨xStar, hx.feasible⟩
  have hlem2 := lemma_2 hf hmono hf0 hdisj hcover hx hA_P2
  have hβ : ∀ t, 0 ≤ β t := fun t ↦ by
    have h0 : 0 ≤ expectedGroupCount (groups t) b xStar := by
      rw [expectedGroupCount_eq_sum]
      exact Finset.sum_nonneg fun S hS ↦
        mul_nonneg (hx.feasible.nonneg S hS) (Nat.cast_nonneg _)
    exact h0.trans (hx.feasible.group_upper t)
  let M := p3Matroid groups hdisj hcover α β b hβ hsum_lo
  have hM : ∀ S : Finset V, p3IndepBool groups α β b S = true ↔ M.Indep (S : Set V) := fun S ↦ by
    rw [p3IndepBool_eq_true_iff, p3Matroid_indep_iff]
  have hA_P2_indep : M.Indep (A_P2 : Set V) :=
    (p3Matroid_indep_iff groups hdisj hcover α β b hβ hsum_lo A_P2).mpr
      (isFeasibleP3_of_isFeasibleP2 hdisj hcover hA_P2.feasible)
  have hsub : A_P2 ⊆ xs.toFinset := fun v _ ↦ List.mem_toFinset.mpr (hxs v)
  have hhalf : f A_P2 / 2 ≤ f Ag :=
    half_le_submodularMatroidGreedy_of_matroid hf hmono hf0 hM hA_P2_indep hsub
  refine ⟨?_, hAg_P2⟩
  linarith

end FastGreedySection

end Papers.arxiv_2304_04700
