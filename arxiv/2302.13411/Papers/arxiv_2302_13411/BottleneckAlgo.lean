module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena,
   and Kitti Varga, "Newton-type algorithms for inverse optimization I: weighted bottleneck Hamming
   distance and $\ell_\infty$-norm objectives", arXiv:2302.13411 (v2),
   https://arxiv.org/abs/2302.13411v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13411.Bottleneck
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton-Type Algorithm and Integrality for Weighted Bottleneck Hamming Distance

Formalization of Sections 2.3–2.4 and the Section 4 integrality remark of Bérczi,
Mendoza-Cadena, and Varga (`arXiv:2302.13411v2`), together with concrete `Fin 2` counterexamples
backing the two Section 2 statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2302_13411.bottleneckInitDelta`,
  `Papers.arxiv_2302_13411.bottleneckAlgo_correct_and_complexity`: Algorithm 1
  (`algo:inv_min_cost_bottleneck`) and Theorem 4
  (`thm:inv_min_cost_bottleneck_correctness_of_algo`), establishing exact optimality/infeasibility
  and at most `|S| + 1` oracle calls.
- `Papers.arxiv_2302_13411.multiBottleneckBoundM`,
  `Papers.arxiv_2302_13411.multiBottleneckAlgo`,
  `Papers.arxiv_2302_13411.multiBottleneckAlgo_correct_and_complexity`: Corollary 5
  (Section 2.4) solving the multiple-cost problem in at most `k · (|S| + 1)` oracle calls for
  all `k : ℕ`.
- `Papers.arxiv_2302_13411.bottleneckDev_integrality`,
  `Papers.arxiv_2302_13411.bottleneck_fractional_eq_integral_optimal`: Section 4 integrality
  remark for integer `c, ℓ, u` (fractional and integral optima coincide).
- `Papers.arxiv_2302_13411.bottleneck_lemma1_box_counterexample`,
  `Papers.arxiv_2302_13411.bottleneck_lemma2_i_counterexample`: concrete compiling `Fin 2`
  counterexamples backing the two Section 2 statement discrepancies in
  `README.md#formalization-notes`.

## Source correspondence

- `main_part_1.tex` Sections 2.3–2.4 (`\label{sec:alg_ham}`, lines 318–373) and Section 4
  integrality remark (line 715).

## Formalization Notes

See `README.md#formalization-notes` (Items 1–2).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2302_13411

section BottleneckAlgorithm

variable {S : Type*} [Fintype S]

/-- Initial threshold `δ₀ = max ({0} ∪ {w(s) | ℓ(s) > 0} ∪ {w(s) | u(s) < 0})` for the
Newton-type weighted bottleneck Hamming distance algorithm. -/
noncomputable def bottleneckInitDelta (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : ℝ := by
  classical
  let s1 := (Finset.univ.filter fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s).image w
  let s2 := (Finset.univ.filter fun s ↦ u s < ((0 : ℝ) : WithTop ℝ)).image w
  exact (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `bottleneckInitDelta`. -/
theorem bottleneckInitDelta_def (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    bottleneckInitDelta w ℓ u =
      by
        classical
        let s1 := (Finset.univ.filter fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s).image w
        let s2 := (Finset.univ.filter fun s ↦ u s < ((0 : ℝ) : WithTop ℝ)).image w
        exact (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id := rfl

/-- `0 ≤ bottleneckInitDelta w ℓ u`. -/
theorem bottleneckInitDelta_nonneg (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    0 ≤ bottleneckInitDelta w ℓ u := by
  classical
  rw [bottleneckInitDelta_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- For any `s` with `δ₀ < w s`, `0` lies inside `[ℓ s, u s]`. -/
theorem zero_within_bounds_of_bottleneckInitDelta_lt {w : S → ℝ} {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} {s : S} (hs : bottleneckInitDelta w ℓ u < w s) :
    ℓ s ≤ ((0 : ℝ) : WithBot ℝ) ∧ ((0 : ℝ) : WithTop ℝ) ≤ u s := by
  classical
  let s1 := (Finset.univ.filter fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s).image w
  let s2 := (Finset.univ.filter fun s ↦ u s < ((0 : ℝ) : WithTop ℝ)).image w
  have hdef : bottleneckInitDelta w ℓ u =
      (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id := bottleneckInitDelta_def ..
  rw [hdef] at hs
  constructor
  · by_contra hlt
    push Not at hlt
    have hmem : w s ∈ s1 :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩, rfl⟩
    have hle : w s ≤ (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id :=
      Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_left s2 hmem))
    exact hs.not_ge hle
  · by_contra hlt
    push Not at hlt
    have hmem : w s ∈ s2 :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩, rfl⟩
    have hle : w s ≤ (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id :=
      Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_right s1 hmem))
    exact hs.not_ge hle

/-- Every box-feasible deviation vector `p` has `bottleneckInitDelta w ℓ u ≤ bottleneckHamming w p`.
-/
theorem bottleneckInitDelta_le_bottleneckHamming {w : S → ℝ} {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} {p : S → ℝ} (hp : IsWithinBounds ℓ u p) :
    bottleneckInitDelta w ℓ u ≤ bottleneckHamming w p := by
  classical
  rw [bottleneckInitDelta_def, Finset.sup'_le_iff]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, id_eq] at hx ⊢
  rcases hx with rfl | ⟨s, hℓ, rfl⟩ | ⟨s, hu, rfl⟩
  · exact bottleneckHamming_nonneg w p
  · have hpne : p s ≠ 0 := by
      intro h0
      have h1 := (hp s).1
      rw [h0] at h1
      exact hℓ.not_ge h1
    exact le_bottleneckHamming_of_ne_zero hpne
  · have hpne : p s ≠ 0 := by
      intro h0
      have h1 := (hp s).2
      rw [h0] at h1
      exact hu.not_ge h1
    exact le_bottleneckHamming_of_ne_zero hpne

/-- Set of elements strictly heavier than threshold `δ`: `S(δ) = {s ∈ S | w(s) > δ}`. -/
noncomputable def heavierSet (w : S → ℝ) (δ : ℝ) : Finset S := by
  classical
  exact Finset.univ.filter fun s ↦ δ < w s

/-- Definitional formula for `heavierSet`. -/
theorem heavierSet_def (w : S → ℝ) (δ : ℝ) :
    heavierSet w δ = by classical exact Finset.univ.filter fun s ↦ δ < w s := rfl

@[simp] theorem mem_heavierSet_iff {w : S → ℝ} {δ : ℝ} {s : S} :
    s ∈ heavierSet w δ ↔ δ < w s := by
  classical
  simp [heavierSet_def]

/-- Recursive step loop for the Newton-type bottleneck Hamming distance algorithm, terminating by
strict decrease of `(heavierSet w δ).card`. At entry, `F_cur = 𝒪 (c - p_δ)` has already been
computed using `calls` oracle calls. -/
noncomputable def bottleneckLoop (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (𝒪 : (S → ℝ) → Finset S)
    (δ : ℝ) (F_cur : Finset S) (calls : ℕ) : AlgoRun S := by
  classical
  let p_δ := bottleneckDev ℱ F_star c w ℓ u δ
  let c_δ := c - p_δ
  exact if setCost c_δ F_star > setCost c_δ F_cur then
    let Si := heavierSet w δ
    if hSi : Si.Nonempty then
      let δ_next := (Si.image w).min' (hSi.image w)
      let p_next := bottleneckDev ℱ F_star c w ℓ u δ_next
      let F_next := 𝒪 (c - p_next)
      have hcard : (heavierSet w δ_next).card < (heavierSet w δ).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        have hmin_mem : δ_next ∈ Si.image w := Finset.min'_mem _ _
        obtain ⟨s₀, hs₀Si, hs₀w⟩ := Finset.mem_image.mp hmin_mem
        have hδlt : δ < δ_next := by
          rw [← hs₀w]
          exact mem_heavierSet_iff.mp hs₀Si
        refine ⟨fun s hs ↦ mem_heavierSet_iff.mpr (hδlt.trans (mem_heavierSet_iff.mp hs)), ?_⟩
        intro heq
        have h2 : δ_next < w s₀ := mem_heavierSet_iff.mp (by rw [heq]; exact hs₀Si)
        rw [hs₀w] at h2
        exact lt_irrefl _ h2
      bottleneckLoop ℱ F_star c w ℓ u 𝒪 δ_next F_next (calls + 1)
    else
      ⟨none, calls⟩
  else
    ⟨some (δ, p_δ), calls⟩
termination_by (heavierSet w δ).card

/-- Newton-type oracle algorithm for the constrained minimum-cost inverse optimization problem under
the weighted bottleneck Hamming distance objective. -/
noncomputable def bottleneckAlgo (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (𝒪 : (S → ℝ) → Finset S) : AlgoRun S :=
  let δ₀ := bottleneckInitDelta w ℓ u
  let p₀ := bottleneckDev ℱ F_star c w ℓ u δ₀
  let F₀ := 𝒪 (c - p₀)
  bottleneckLoop ℱ F_star c w ℓ u 𝒪 δ₀ F₀ 1

/-- Definitional formula for `bottleneckAlgo`. -/
theorem bottleneckAlgo_def (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (𝒪 : (S → ℝ) → Finset S) :
    bottleneckAlgo ℱ F_star c w ℓ u 𝒪 =
      bottleneckLoop ℱ F_star c w ℓ u 𝒪 (bottleneckInitDelta w ℓ u)
        (𝒪 (c - bottleneckDev ℱ F_star c w ℓ u (bottleneckInitDelta w ℓ u))) 1 := rfl

/-- Loop invariant for `bottleneckLoop`: correctness and oracle-call bound. -/
private theorem bottleneckLoop_spec (ℱ : Finset (Finset S)) (F_star : Finset S)
    (hF_star : F_star ∈ ℱ) (c w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (hord : BoundsOrdered ℓ u)
    (𝒪 : (S → ℝ) → Finset S) (h𝒪 : IsMinCostOracle ℱ 𝒪)
    (δ : ℝ) (hδ0 : bottleneckInitDelta w ℓ u ≤ δ)
    (F_cur : Finset S) (hF_cur : F_cur = 𝒪 (c - bottleneckDev ℱ F_star c w ℓ u δ))
    (hlower : ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → δ ≤ bottleneckHamming w q)
    (calls : ℕ) :
    let run := bottleneckLoop ℱ F_star c w ℓ u 𝒪 δ F_cur calls
    run.oracleCalls ≤ calls + (heavierSet w δ).card ∧
      match run.result with
      | none => ∀ q, ¬ IsFeasibleDeviation ℱ F_star c ℓ u q
      | some (δ_out, p_out) =>
        0 ≤ δ_out ∧
          p_out = bottleneckDev ℱ F_star c w ℓ u δ_out ∧
          IsBottleneckOptimal ℱ F_star c w ℓ u p_out ∧
          ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → δ_out ≤ bottleneckHamming w q := by
  classical
  unfold bottleneckLoop
  dsimp only
  split_ifs with hgt hSi
  · set Si := heavierSet w δ
    set δ_next := (Si.image w).min' (hSi.image w)
    have hmin_mem : δ_next ∈ Si.image w := Finset.min'_mem _ _
    obtain ⟨s₀, hs₀Si, hs₀w⟩ := Finset.mem_image.mp hmin_mem
    have hδlt : δ < δ_next := by
      rw [← hs₀w]
      exact mem_heavierSet_iff.mp hs₀Si
    have hcard : (heavierSet w δ_next).card < (heavierSet w δ).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun s hs ↦ mem_heavierSet_iff.mpr (hδlt.trans (mem_heavierSet_iff.mp hs)), ?_⟩
      intro heq
      have h2 : δ_next < w s₀ := mem_heavierSet_iff.mp (by rw [heq]; exact hs₀Si)
      rw [hs₀w] at h2
      exact lt_irrefl _ h2
    have hlower_next : ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q →
        δ_next ≤ bottleneckHamming w q := by
      intro q hq
      have hq_ge_δ : δ ≤ bottleneckHamming w q := hlower q hq
      have hq_ne_δ : bottleneckHamming w q ≠ δ := by
        intro heq
        have hmin_dev : IsMinCostSolution ℱ F_star (c - bottleneckDev ℱ F_star c w ℓ u δ) :=
          bottleneckDevOf_isMinCostSolution hq heq.le (bottleneckBoundM_le_extended _ _ _ _ _)
        have hle := (isMinCostSolution_iff_le_oracle hF_star h𝒪 _).mp hmin_dev
        rw [← hF_cur] at hle
        exact hgt.not_ge hle
      have hδ_lt_hq : δ < bottleneckHamming w q := lt_of_le_of_ne hq_ge_δ hq_ne_δ.symm
      have hq_pos : 0 < bottleneckHamming w q :=
        lt_of_le_of_lt ((bottleneckInitDelta_nonneg w ℓ u).trans hδ0) hδ_lt_hq
      have hsup : ∃ s, q s ≠ 0 ∧ w s = bottleneckHamming w q := by
        have hne_filter : (Finset.univ.filter fun s ↦ q s ≠ 0).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h0 : bottleneckHamming w q = 0 := by
            rw [bottleneckHamming_def, hempty, Finset.image_empty]
            simp
          linarith
        obtain ⟨s₁, hs₁, hs₁max⟩ := Finset.exists_max_image _ w hne_filter
        have hle1 : w s₁ ≤ bottleneckHamming w q :=
          le_bottleneckHamming_of_ne_zero (Finset.mem_filter.mp hs₁).2
        have hle2 : bottleneckHamming w q ≤ w s₁ := by
          rw [bottleneckHamming_le_iff]
          refine ⟨?_, fun s hs ↦
            hs₁max s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)⟩
          by_contra hneg
          push Not at hneg
          have h0 : bottleneckHamming w q ≤ 0 := by
            rw [bottleneckHamming_le_iff]
            exact ⟨le_rfl, fun s hs ↦
              (hs₁max s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)).trans hneg.le⟩
          linarith
        exact ⟨s₁, (Finset.mem_filter.mp hs₁).2, le_antisymm hle1 hle2⟩
      obtain ⟨s₁, _, hs₁w⟩ := hsup
      have hs₁Si : s₁ ∈ Si := mem_heavierSet_iff.mpr (hs₁w.symm ▸ hδ_lt_hq)
      rw [← hs₁w]
      exact Finset.min'_le _ (w s₁) (Finset.mem_image_of_mem w hs₁Si)
    have ih := bottleneckLoop_spec ℱ F_star hF_star c w ℓ u hord 𝒪 h𝒪
      δ_next (hδ0.trans hδlt.le) (𝒪 (c - bottleneckDev ℱ F_star c w ℓ u δ_next)) rfl
      hlower_next (calls + 1)
    refine ⟨?_, ih.2⟩
    omega
  · refine ⟨Nat.le_add_right _ _, fun q hq ↦ ?_⟩
    have hmax_le : maxWeight w ≤ δ := by
      rw [maxWeight_def, Finset.sup'_le_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at hx ⊢
      rcases hx with rfl | ⟨s, rfl⟩
      · exact (bottleneckInitDelta_nonneg w ℓ u).trans hδ0
      · by_contra hlt
        push Not at hlt
        exact hSi ⟨s, mem_heavierSet_iff.mpr hlt⟩
    have hδ_ge_hq : bottleneckHamming w q ≤ δ :=
      (bottleneckHamming_le_maxWeight w q).trans hmax_le
    have hmin_dev : IsMinCostSolution ℱ F_star (c - bottleneckDev ℱ F_star c w ℓ u δ) :=
      bottleneckDevOf_isMinCostSolution hq hδ_ge_hq (bottleneckBoundM_le_extended _ _ _ _ _)
    have hle := (isMinCostSolution_iff_le_oracle hF_star h𝒪 _).mp hmin_dev
    rw [← hF_cur] at hle
    exact hgt.not_ge hle
  · have hδ_nonneg : 0 ≤ δ := (bottleneckInitDelta_nonneg w ℓ u).trans hδ0
    refine ⟨Nat.le_add_right _ _, hδ_nonneg, rfl, ?_, hlower⟩
    have hmin : IsMinCostSolution ℱ F_star (c - bottleneckDev ℱ F_star c w ℓ u δ) := by
      rw [isMinCostSolution_iff_le_oracle hF_star h𝒪, ← hF_cur]
      exact not_lt.mp hgt
    have hbox : IsWithinBounds ℓ u (bottleneckDev ℱ F_star c w ℓ u δ) := by
      refine bottleneckDevOf_isWithinBounds hord
        (fun s hs ↦ zero_within_bounds_of_bottleneckInitDelta_lt (lt_of_le_of_lt hδ0 hs))
        (fun _ hs _ hu ↦ le_bottleneckBoundMExtended_of_top _ _ _ _ _ hs hu)
        (fun _ hs _ hℓ ↦ neg_bottleneckBoundMExtended_le_of_bot _ _ _ _ _ hs hℓ)
    refine ⟨⟨hmin, hbox⟩, fun q hq ↦ ?_⟩
    exact (bottleneckHamming_bottleneckDev_le ℱ F_star c w ℓ u hδ_nonneg).trans (hlower q hq)
termination_by (heavierSet w δ).card

/-- Correctness and oracle-call complexity of `bottleneckAlgo`: when `F* ∈ ℱ`, `BoundsOrdered ℓ u`,
and `𝒪` is a minimum-cost oracle on `ℱ`, the algorithm makes at most `|S| + 1` oracle calls,
returns `none` iff no feasible deviation vector exists, and otherwise returns a nonnegative
threshold `δ_out` and optimal special-form deviation vector
`p_out = bottleneckDev ℱ F_star c w ℓ u δ_out`. -/
theorem bottleneckAlgo_correct_and_complexity {ℱ : Finset (Finset S)} {F_star : Finset S}
    (hF_star : F_star ∈ ℱ) {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hord : BoundsOrdered ℓ u) {𝒪 : (S → ℝ) → Finset S} (h𝒪 : IsMinCostOracle ℱ 𝒪) :
    let run := bottleneckAlgo ℱ F_star c w ℓ u 𝒪
    run.oracleCalls ≤ Fintype.card S + 1 ∧
      match run.result with
      | none => ∀ q, ¬ IsFeasibleDeviation ℱ F_star c ℓ u q
      | some (δ_out, p_out) =>
        0 ≤ δ_out ∧
          p_out = bottleneckDev ℱ F_star c w ℓ u δ_out ∧
          IsBottleneckOptimal ℱ F_star c w ℓ u p_out ∧
          ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → δ_out ≤ bottleneckHamming w q := by
  have hspec := bottleneckLoop_spec ℱ F_star hF_star c w ℓ u hord 𝒪 h𝒪
    (bottleneckInitDelta w ℓ u) le_rfl
    (𝒪 (c - bottleneckDev ℱ F_star c w ℓ u (bottleneckInitDelta w ℓ u))) rfl
    (fun q hq ↦ bottleneckInitDelta_le_bottleneckHamming hq.2) 1
  rw [bottleneckAlgo_def]
  refine ⟨?_, hspec.2⟩
  have hcard : (heavierSet w (bottleneckInitDelta w ℓ u)).card ≤ Fintype.card S :=
    Finset.card_le_univ _
  omega

end BottleneckAlgorithm

section MultiBottleneck

variable {S : Type*} [Fintype S]

/-- Common box-safe constant `m` across a finite family of cost functions `{cs j}_{j ∈ ι}`:
the maximum of `0`, all `bottleneckBoundMExtended ℱ F_star (cs j) ℓ u`, all finite `ℓ(s)` on
`s ∈ F*` with `u(s) = ⊤`, and all `-u(s)` on `s ∉ F*` with `ℓ(s) = ⊥`. -/
noncomputable def multiBottleneckBoundM {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : ℝ := by
  classical
  exact (insert (0 : ℝ)
    ((Finset.univ.image fun j ↦ bottleneckBoundMExtended ℱ F_star (cs j) ℓ u) ∪
      ((F_star.filter fun s ↦ u s = ⊤).image fun s ↦ withBotVal (ℓ s)) ∪
      (((Finset.univ \ F_star).filter fun s ↦ ℓ s = ⊥).image
        fun s ↦ -withTopVal (u s)))).sup'
    (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `multiBottleneckBoundM`. -/
theorem multiBottleneckBoundM_def {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    multiBottleneckBoundM ℱ F_star cs ℓ u =
      by
        classical
        exact (insert (0 : ℝ)
          ((Finset.univ.image fun j ↦ bottleneckBoundMExtended ℱ F_star (cs j) ℓ u) ∪
            ((F_star.filter fun s ↦ u s = ⊤).image fun s ↦ withBotVal (ℓ s)) ∪
            (((Finset.univ \ F_star).filter fun s ↦ ℓ s = ⊥).image
              fun s ↦ -withTopVal (u s)))).sup'
          (Finset.insert_nonempty 0 _) id := rfl

/-- `0 ≤ multiBottleneckBoundM`. -/
theorem multiBottleneckBoundM_nonneg {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    0 ≤ multiBottleneckBoundM ℱ F_star cs ℓ u := by
  classical
  rw [multiBottleneckBoundM_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- `bottleneckBoundMExtended` for each `j` is at most `multiBottleneckBoundM`. -/
theorem bottleneckBoundMExtended_le_multi {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (j : ι) :
    bottleneckBoundMExtended ℱ F_star (cs j) ℓ u ≤ multiBottleneckBoundM ℱ F_star cs ℓ u := by
  classical
  rw [multiBottleneckBoundM_def]
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem
      (Finset.mem_union_left _
        (Finset.mem_union_left _
          (Finset.mem_image_of_mem (fun j ↦ bottleneckBoundMExtended ℱ F_star (cs j) ℓ u)
            (Finset.mem_univ j)))))

/-- For `s ∈ F*` with `u s = ⊤`, `ℓ s ≤ multiBottleneckBoundM`. -/
theorem le_multiBottleneckBoundM_of_top {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    {s : S} (hs : s ∈ F_star) (hu : u s = ⊤) :
    ℓ s ≤ (multiBottleneckBoundM ℱ F_star cs ℓ u : WithBot ℝ) := by
  classical
  cases hℓ : ℓ s with
  | bot => exact bot_le
  | coe a =>
    rw [WithBot.coe_le_coe, multiBottleneckBoundM_def]
    have hmem : a ∈ (F_star.filter fun s ↦ u s = ⊤).image fun s ↦ withBotVal (ℓ s) := by
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hu⟩, ?_⟩
      simp [hℓ]
    exact Finset.le_sup' (f := id)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))

/-- For `s ∉ F*` with `ℓ s = ⊥`, `-multiBottleneckBoundM ≤ u s`. -/
theorem neg_multiBottleneckBoundM_le_of_bot {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    {s : S} (hs : s ∉ F_star) (hℓ : ℓ s = ⊥) :
    ((-multiBottleneckBoundM ℱ F_star cs ℓ u : ℝ) : WithTop ℝ) ≤ u s := by
  classical
  cases hu : u s with
  | top => exact le_top
  | coe b =>
    rw [WithTop.coe_le_coe, neg_le, multiBottleneckBoundM_def]
    have hmem : -b ∈ ((Finset.univ \ F_star).filter fun s ↦ ℓ s = ⊥).image
        fun s ↦ -withTopVal (u s) := by
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩, hℓ⟩, ?_⟩
      simp [hu]
    exact Finset.le_sup' (f := id)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))

/-- Multiple-cost Newton-type algorithm for the weighted bottleneck Hamming distance objective:
runs `bottleneckAlgo` independently on each cost function `cs j` (`j : Fin k`), returning `none`
if any single-cost subproblem is infeasible, and otherwise returning
`bottleneckDevOf F_star w ℓ u (multiBottleneckBoundM ℱ F_star cs ℓ u) δ` at
`δ = max {δ₀, δʲ | j : Fin k}`. -/
noncomputable def multiBottleneckAlgo {k : ℕ} (ℱ : Finset (Finset S)) (F_star : Finset S)
    (cs : Fin k → S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (𝒪 : (S → ℝ) → Finset S) : AlgoRun S := by
  classical
  let runs := fun j : Fin k ↦ bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪
  let totalCalls := ∑ j : Fin k, (runs j).oracleCalls
  exact if hfeas : ∀ j : Fin k, ((runs j).result).isSome then
    let δs : Fin k → ℝ := fun j ↦ ((runs j).result.get (hfeas j)).1
    let δ := (insert (bottleneckInitDelta w ℓ u) (Finset.univ.image δs)).sup'
      (Finset.insert_nonempty _ _) id
    let m := multiBottleneckBoundM ℱ F_star cs ℓ u
    ⟨some (δ, bottleneckDevOf F_star w ℓ u m δ), totalCalls⟩
  else
    ⟨none, totalCalls⟩

/-- Correctness and oracle-call complexity of `multiBottleneckAlgo`: for any `k : ℕ`, when
`F* ∈ ℱ`, `BoundsOrdered ℓ u`, and `𝒪` is a minimum-cost oracle on `ℱ`, the algorithm makes at
most `k · (|S| + 1)` oracle calls and returns `none` iff the multiple-cost problem is infeasible,
or else an optimal deviation vector for `{cs j}_{j : Fin k}`. -/
theorem multiBottleneckAlgo_correct_and_complexity {k : ℕ}
    {ℱ : Finset (Finset S)} {F_star : Finset S} (hF_star : F_star ∈ ℱ)
    {cs : Fin k → S → ℝ} {w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hord : BoundsOrdered ℓ u) {𝒪 : (S → ℝ) → Finset S} (h𝒪 : IsMinCostOracle ℱ 𝒪) :
    let run := multiBottleneckAlgo ℱ F_star cs w ℓ u 𝒪
    run.oracleCalls ≤ k * (Fintype.card S + 1) ∧
      match run.result with
      | none => ∀ q, ¬ IsMultiFeasibleDeviation ℱ F_star cs ℓ u q
      | some (_, p_out) => IsMultiBottleneckOptimal ℱ F_star cs w ℓ u p_out := by
  classical
  unfold multiBottleneckAlgo
  dsimp only
  have hcalls : ∑ j : Fin k, (bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪).oracleCalls ≤
      k * (Fintype.card S + 1) := by
    calc ∑ j : Fin k, (bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪).oracleCalls
        ≤ ∑ _j : Fin k, (Fintype.card S + 1) :=
          Finset.sum_le_sum fun j _ ↦
            (bottleneckAlgo_correct_and_complexity (w := w) hF_star hord h𝒪).1
      _ = k * (Fintype.card S + 1) := by simp
  split_ifs with hfeas
  · refine ⟨hcalls, ?_⟩
    set δs : Fin k → ℝ := fun j ↦
      ((bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪).result.get (hfeas j)).1
    set δ := (insert (bottleneckInitDelta w ℓ u) (Finset.univ.image δs)).sup'
      (Finset.insert_nonempty _ _) id
    set m := multiBottleneckBoundM ℱ F_star cs ℓ u
    have hδ_init : bottleneckInitDelta w ℓ u ≤ δ :=
      Finset.le_sup' (f := id) (Finset.mem_insert_self _ _)
    have hδ0 : 0 ≤ δ := (bottleneckInitDelta_nonneg w ℓ u).trans hδ_init
    have hδj_le : ∀ j : Fin k, δs j ≤ δ := fun j ↦
      Finset.le_sup' (f := id)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δs (Finset.mem_univ j)))
    have hsub : ∀ j : Fin k,
        0 ≤ δs j ∧
        IsBottleneckOptimal ℱ F_star (cs j) w ℓ u
          (bottleneckDev ℱ F_star (cs j) w ℓ u (δs j)) ∧
        ∀ q, IsFeasibleDeviation ℱ F_star (cs j) ℓ u q → δs j ≤ bottleneckHamming w q := by
      intro j
      have hsp := (bottleneckAlgo_correct_and_complexity (c := cs j) (w := w) hF_star hord h𝒪).2
      have hres : (bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪).result =
          some ((bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪).result.get (hfeas j)) :=
        (Option.some_get (hfeas j)).symm
      rw [hres] at hsp
      obtain ⟨hnonneg, hp_eq, hopt, hlow⟩ := hsp
      rw [hp_eq] at hopt
      exact ⟨hnonneg, hopt, hlow⟩
    have hbox : IsWithinBounds ℓ u (bottleneckDevOf F_star w ℓ u m δ) :=
      bottleneckDevOf_isWithinBounds hord
        (fun s hs ↦ zero_within_bounds_of_bottleneckInitDelta_lt (lt_of_le_of_lt hδ_init hs))
        (fun _ hs _ hu ↦ le_multiBottleneckBoundM_of_top ℱ F_star cs ℓ u hs hu)
        (fun _ hs _ hℓ ↦ neg_multiBottleneckBoundM_le_of_bot ℱ F_star cs ℓ u hs hℓ)
    have hmin_all : ∀ j : Fin k,
        IsMinCostSolution ℱ F_star (cs j - bottleneckDevOf F_star w ℓ u m δ) := by
      intro j
      obtain ⟨_, hoptj, _⟩ := hsub j
      have hδj_nonneg : 0 ≤ δs j := (hsub j).1
      have hham_le : bottleneckHamming w (bottleneckDev ℱ F_star (cs j) w ℓ u (δs j)) ≤ δ :=
        (bottleneckHamming_bottleneckDev_le ℱ F_star (cs j) w ℓ u hδj_nonneg).trans (hδj_le j)
      exact bottleneckDevOf_isMinCostSolution hoptj.1 hham_le
        ((bottleneckBoundM_le_extended _ _ _ _ _).trans
          (bottleneckBoundMExtended_le_multi ℱ F_star cs ℓ u j))
    refine ⟨⟨hmin_all, hbox⟩, fun q hq ↦ ?_⟩
    have hδ_le_q : δ ≤ bottleneckHamming w q := by
      rw [Finset.sup'_le_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at hx ⊢
      rcases hx with rfl | ⟨j, rfl⟩
      · exact bottleneckInitDelta_le_bottleneckHamming hq.2
      · exact (hsub j).2.2 q ⟨hq.1 j, hq.2⟩
    exact (bottleneckHamming_bottleneckDevOf_le F_star w ℓ u m hδ0).trans hδ_le_q
  · refine ⟨hcalls, fun q hq ↦ ?_⟩
    push Not at hfeas
    obtain ⟨j, hj⟩ := hfeas
    have hnone : (bottleneckAlgo ℱ F_star (cs j) w ℓ u 𝒪).result = none :=
      Option.not_isSome_iff_eq_none.mp hj
    have hsp := (bottleneckAlgo_correct_and_complexity (c := cs j) (w := w) hF_star hord h𝒪).2
    rw [hnone] at hsp
    exact hsp q ⟨hq.1 j, hq.2⟩

end MultiBottleneck

section IntegralityAndErrata

variable {S : Type*} [Fintype S]

/-- If `c`, all finite values of `ℓ`, and all finite values of `u` are integers, then every
coordinate of `bottleneckDev ℱ F_star c w ℓ u δ` is an integer, independently of `δ`. -/
theorem bottleneckDev_integrality {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hc : ∀ s, ∃ z : ℤ, c s = z)
    (hℓ : ∀ s, ∀ a : ℝ, ℓ s = (a : WithBot ℝ) → ∃ z : ℤ, a = z)
    (hu : ∀ s, ∀ b : ℝ, u s = (b : WithTop ℝ) → ∃ z : ℤ, b = z)
    (δ : ℝ) (s : S) :
    ∃ z : ℤ, bottleneckDev ℱ F_star c w ℓ u δ s = z := by
  classical
  have hsum_int : ∀ (A : Finset S) (f : S → ℝ), (∀ x ∈ A, ∃ z : ℤ, f x = z) →
      ∃ z : ℤ, ∑ x ∈ A, f x = z := by
    intro A f hf
    induction A using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a A ha ih =>
      obtain ⟨z₁, hz₁⟩ := hf a (Finset.mem_insert_self a A)
      obtain ⟨z₂, hz₂⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      refine ⟨z₁ + z₂, ?_⟩
      rw [Finset.sum_insert ha, hz₁, hz₂, Int.cast_add]
  have hsup'_int : ∀ (A : Finset ℝ) (hA : A.Nonempty), (∀ x ∈ A, ∃ z : ℤ, x = z) →
      ∃ z : ℤ, A.sup' hA id = z := by
    intro A hA hmem
    obtain ⟨x, hxA, hxmax⟩ := Finset.exists_max_image A id hA
    have heq : A.sup' hA id = x := le_antisymm
      (Finset.sup'_le hA id fun y hy ↦ hxmax y hy)
      (Finset.le_sup' (f := id) hxA)
    rw [heq]
    exact hmem x hxA
  have hwithTop : ∀ x : S, ∃ z : ℤ, withTopVal (u x) = z := fun x ↦ by
    cases h : u x with
    | top => exact ⟨0, by simp⟩
    | coe b =>
      obtain ⟨z, hz⟩ := hu x b h
      exact ⟨z, by simp [hz]⟩
  have hwithBot : ∀ x : S, ∃ z : ℤ, withBotVal (ℓ x) = z := fun x ↦ by
    cases h : ℓ x with
    | bot => exact ⟨0, by simp⟩
    | coe a =>
      obtain ⟨z, hz⟩ := hℓ x a h
      exact ⟨z, by simp [hz]⟩
  have hgap_int : ∀ F : Finset S, ∃ z : ℤ, bottleneckGapTerm F_star c ℓ u F = z := fun F ↦ by
    rw [bottleneckGapTerm_def, setCost_def, setCost_def]
    obtain ⟨z₁, hz₁⟩ := hsum_int F_star c (fun x _ ↦ hc x)
    obtain ⟨z₂, hz₂⟩ := hsum_int F c (fun x _ ↦ hc x)
    obtain ⟨z₃, hz₃⟩ := hsum_int _ (fun x ↦ withTopVal (u x)) (fun x _ ↦ hwithTop x)
    obtain ⟨z₄, hz₄⟩ := hsum_int _ (fun x ↦ withBotVal (ℓ x)) (fun x _ ↦ hwithBot x)
    refine ⟨z₁ - z₂ - z₃ + z₄, ?_⟩
    rw [hz₁, hz₂, hz₃, hz₄]
    push_cast
    ring
  have hm_int : ∃ z : ℤ, bottleneckBoundM ℱ F_star c ℓ u = z := by
    rw [bottleneckBoundM_def]
    refine hsup'_int _ _ fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨F, _, rfl⟩
    · exact ⟨0, by simp⟩
    · exact hgap_int F
  have hmExt_int : ∃ z : ℤ, bottleneckBoundMExtended ℱ F_star c ℓ u = z := by
    rw [bottleneckBoundMExtended_def]
    refine hsup'_int _ _ fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨x', _, rfl⟩ | ⟨x', _, rfl⟩
    · exact hm_int
    · exact hwithBot x'
    · obtain ⟨z, hz⟩ := hwithTop x'
      exact ⟨-z, by rw [hz]; push_cast; ring⟩
  rw [bottleneckDev_def, bottleneckDevOf_def]
  split_ifs with hw hs
  · cases h : u s with
    | top => exact hmExt_int
    | coe b => exact hu s b h
  · cases h : ℓ s with
    | bot =>
      obtain ⟨z, hz⟩ := hmExt_int
      exact ⟨-z, by rw [hz]; push_cast; ring⟩
    | coe a => exact hℓ s a h
  · exact ⟨0, by simp⟩

/-- If `c`, all finite values of `ℓ`, and all finite values of `u` are integers, then any optimal
deviation vector `p` yields an optimal special-form deviation vector
`p_int = bottleneckDev ℱ F_star c w ℓ u (bottleneckHamming w p)` whose coordinates are all
integers. -/
theorem bottleneck_fractional_eq_integral_optimal {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hc : ∀ s, ∃ z : ℤ, c s = z)
    (hℓ : ∀ s, ∀ a : ℝ, ℓ s = (a : WithBot ℝ) → ∃ z : ℤ, a = z)
    (hu : ∀ s, ∀ b : ℝ, u s = (b : WithTop ℝ) → ∃ z : ℤ, b = z)
    {p : S → ℝ} (hp : IsBottleneckOptimal ℱ F_star c w ℓ u p) :
    let p_int := bottleneckDev ℱ F_star c w ℓ u (bottleneckHamming w p)
    IsBottleneckOptimal ℱ F_star c w ℓ u p_int ∧ ∀ s, ∃ z : ℤ, p_int s = z :=
  ⟨bottleneckDev_isBottleneckOptimal hp,
    fun s ↦ bottleneckDev_integrality hc hℓ hu (bottleneckHamming w p) s⟩

/-- Counterexample showing that replacing infinite bounds only by the unextended cost-gap constant
`bottleneckBoundM` can violate box feasibility even under positive unit-reciprocal weights and
ordered bounds: on `Fin 2` with `ℱ = {{0}, {1}}`, `F* = {0}`, `c ≡ 0`, `w ≡ 1`, `ℓ = (2, 0)`, and
`u = (⊤, 0)`, the deviation `p = (2, 0)` is optimal, yet `bottleneckBoundM ℱ F* c ℓ u = 0 < 2`,
so `bottleneckDevRaw` at `bottleneckHamming w p` is infeasible. -/
theorem bottleneck_lemma1_box_counterexample :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    let F_star : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := fun _ ↦ 0
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let ℓ : Fin 2 → WithBot ℝ := fun i ↦ if i = 0 then (2 : ℝ) else (0 : ℝ)
    let u : Fin 2 → WithTop ℝ := fun i ↦ if i = 0 then ⊤ else (0 : ℝ)
    let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    (∀ s, 0 < w s) ∧
      (∀ s, (w s)⁻¹ = ((1 : ℕ) : ℝ)) ∧
      BoundsOrdered ℓ u ∧
      IsBottleneckOptimal ℱ F_star c w ℓ u p ∧
      bottleneckBoundM ℱ F_star c ℓ u = 0 ∧
      ¬ IsFeasibleDeviation ℱ F_star c ℓ u
        (bottleneckDevRaw ℱ F_star c w ℓ u (bottleneckHamming w p)) := by
  classical
  dsimp only
  have hord : BoundsOrdered (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else (0 : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then ⊤ else (0 : ℝ)) := by
    intro s a ha
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · simp
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte] at ha ⊢
      have ha' : (0 : ℝ) = a := WithBot.coe_injective ha
      rw [← ha']
  have hm0 : bottleneckBoundM ({{0}, {1}} : Finset (Finset (Fin 2))) {0} (fun _ ↦ 0)
      (fun i ↦ if i = 0 then (2 : ℝ) else (0 : ℝ))
      (fun i ↦ if i = 0 then ⊤ else (0 : ℝ)) = 0 := by
    apply le_antisymm
    · rw [bottleneckBoundM_def, Finset.sup'_le_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton, id_eq] at hx ⊢
      rcases hx with rfl | ⟨F, rfl | rfl, rfl⟩
      · exact le_rfl
      · simp [bottleneckGapTerm_def, setCost_def, Finset.sdiff_self]
      · rw [bottleneckGapTerm_def]
        simp only [setCost_def, Finset.sum_const, smul_zero, sub_zero, zero_sub]
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · norm_num
        · intro s hs
          exfalso
          have hmem := Finset.mem_filter.mp hs
          have h1 := hmem.1
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at h1
          simp [h1.2] at hmem
        · intro s hs
          exfalso
          have hlt := (Finset.mem_filter.mp hs).2
          have h2 : s = 0 ∨ s = 1 := by omega
          rcases h2 with rfl | rfl <;> simp at hlt
    · exact bottleneckBoundM_nonneg _ _ _ _ _
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, hord, ?_, hm0, ?_⟩
  · refine ⟨⟨⟨by simp, fun F hF ↦ ?_⟩, fun s ↦ ?_⟩, fun q hq ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact le_rfl
      · simp [setCost_def]
    · have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl <;> simp
    · have hqne : q 0 ≠ 0 := by
        intro h0
        have h2 : ((2 : ℝ) : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ) := by
          simpa [h0] using (hq.2 0).1
        have h2' : (2 : ℝ) ≤ 0 := WithBot.coe_le_coe.mp h2
        linarith
      have h1 : (1 : ℝ) ≤ bottleneckHamming (fun _ : Fin 2 ↦ (1 : ℝ)) q :=
        le_bottleneckHamming_of_ne_zero (w := fun _ : Fin 2 ↦ (1 : ℝ)) hqne
      have h2 : bottleneckHamming (fun _ : Fin 2 ↦ (1 : ℝ))
          (fun i ↦ if i = 0 then 2 else 0) ≤ 1 := by
        rw [bottleneckHamming_le_iff]
        exact ⟨zero_le_one, fun _ _ ↦ le_rfl⟩
      exact h2.trans h1
  · intro hfeas
    have hδ : (1 : ℝ) ≤ bottleneckHamming (fun _ : Fin 2 ↦ (1 : ℝ))
        (fun i ↦ if i = 0 then 2 else 0) :=
      le_bottleneckHamming_of_ne_zero (w := fun _ : Fin 2 ↦ (1 : ℝ))
        (p := fun i : Fin 2 ↦ if i = 0 then 2 else 0) (s := 0) (by norm_num)
    have hval : bottleneckDevRaw ({{0}, {1}} : Finset (Finset (Fin 2))) {0} (fun _ ↦ 0)
        (fun _ ↦ 1) (fun i ↦ if i = 0 then (2 : ℝ) else (0 : ℝ))
        (fun i ↦ if i = 0 then ⊤ else (0 : ℝ))
        (bottleneckHamming (fun _ : Fin 2 ↦ (1 : ℝ)) (fun i ↦ if i = 0 then 2 else 0)) 0 = 0 := by
      rw [bottleneckDevRaw_def, bottleneckDevOf_def, hm0]
      simp [hδ]
    have hlb := (hfeas.2 0).1
    rw [hval] at hlb
    have hlb' : ((2 : ℝ) : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ) := by simpa using hlb
    have hle : (2 : ℝ) ≤ 0 := WithBot.coe_le_coe.mp hlb'
    linarith

/-- Boundary counterexample for positive weights at threshold `δ = 0`: on `Fin 2` with
`ℱ = {{0}, {1}}`, `F* = {0}`, `c = (0, 1)`, `w ≡ 1`, `ℓ ≡ ⊥`, and `u ≡ ⊤`, the problem is
feasible and `bottleneckDev ℱ F* c w ℓ u 0` is already feasible, yet no coordinate `s : Fin 2`
satisfies `w s ≤ 0`. -/
theorem bottleneck_lemma2_i_counterexample :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    let F_star : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let ℓ : Fin 2 → WithBot ℝ := fun _ ↦ ⊥
    let u : Fin 2 → WithTop ℝ := fun _ ↦ ⊤
    (∀ s, 0 < w s) ∧
      (∀ s, (w s)⁻¹ = ((1 : ℕ) : ℝ)) ∧
      BoundsOrdered ℓ u ∧
      (∃ p, IsFeasibleDeviation ℱ F_star c ℓ u p) ∧
      IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u 0) ∧
      ¬ ∃ s : Fin 2, w s ≤ 0 := by
  classical
  dsimp only
  have hfeas0 : IsFeasibleDeviation ({{0}, {1}} : Finset (Finset (Fin 2))) {0}
      (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ ⊥) (fun _ ↦ ⊤)
      (bottleneckDev ({{0}, {1}} : Finset (Finset (Fin 2))) {0}
        (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ 1) (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0) := by
    have hdev0 : bottleneckDev ({{0}, {1}} : Finset (Finset (Fin 2))) {0}
        (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ 1) (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0 = 0 := by
      funext s
      rw [bottleneckDev_def, bottleneckDevOf_def]
      simp
    rw [hdev0]
    refine ⟨⟨by simp, fun F hF ↦ ?_⟩, isWithinBounds_bot_top _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact le_rfl
    · simp [setCost_def]
  exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, boundsOrdered_bot_top, ⟨_, hfeas0⟩, hfeas0,
    fun ⟨_, h⟩ ↦ by linarith⟩

end IntegralityAndErrata

end Papers.arxiv_2302_13411
