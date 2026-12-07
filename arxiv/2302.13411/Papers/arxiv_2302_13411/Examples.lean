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

public import Papers.arxiv_2302_13411.BottleneckAlgo
public import Papers.arxiv_2302_13411.LInfAlgo
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Joint Intended-Domain Sanity Checks

Concrete `Fin 2` counterexamples backing the Algorithm 2 and Lemma 11 discrepancies documented in
`README.md#formalization-notes`, together with joint non-degenerate `Fin 3` sanity witnesses
simultaneously instantiating all standing hypotheses of `bottleneckAlgo_correct_and_complexity`,
`multiBottleneckAlgo_correct_and_complexity`, `lInfAlgo_correct_and_complexity`,
`multiLInfAlgo_correct_and_complexity`, and `lInf_minmax_theorem`.

## Main declarations

- `Papers.arxiv_2302_13411.lInf_algo2_active_set_sign_counterexample`: `Fin 2` witness with
  `1/w ≡ 1 ∈ ℕ` showing why `-d > w(s) · ℓ(s)` is required on `S \ F*`.
- `Papers.arxiv_2302_13411.lInf_algo2_active_set_sign_reached_at_step1`: companion witness on the
  same `Fin 2` instance showing that `d = 1` is reached at iteration 1 from `d₀ = lInfInitD w ℓ u`.
- `Papers.arxiv_2302_13411.lInf_lemma11_termination_counterexample`: `Fin 2` witness with
  `1/w ≡ 1 ∈ ℕ` showing that strict potential decrease requires `F*` not to already become
  minimum-cost at `d_{i+1}`.
- `Papers.arxiv_2302_13411.lInf_algo2_step_scaling_counterexample`: `Fin 2` witness showing
  failure for unscaled weights `w > 1` when the weight factor `w(s)` is omitted from the step size.
- `Papers.arxiv_2302_13411.inverseOpt_concrete_fin3_sanity`: joint non-degenerate `Fin 3` sanity
  witness for single-cost algorithms and multi-cost min-max theorem.
- `Papers.arxiv_2302_13411.inverseOpt_concrete_fin3_multi_sanity`: joint non-degenerate `Fin 3`
  sanity witness for `multiBottleneckAlgo` and `multiLInfAlgo`.

## Source correspondence

- `main_part_1.tex`, Section 3.3 (`\label{sec:alg_infty}`,
  lines 535–597) and main theorems across Sections 2–3.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13411

open scoped symmDiff

section Algorithm2Errata

/-- Counterexample on `Fin 2` for the unsigned active-set condition `d > w(s) · ℓ(s)` on
`S \ F*`: with `ℱ = {{0}, {1}}`, `F* = {0}`, `c = (0, -2)`, `w ≡ 1`, `ℓ = (⊥, -1)`, `u = (0, ⊤)`,
and `d = 1`, all standing assumptions hold (`1/w ≡ 1 ∈ ℕ`), the problem is infeasible, and at
`d = 1` the saturated coordinate `1 ∉ F*` satisfies `c₁(F*) > c₁({1})` and `1 > 1 · (-1)`, yet
`1 ∉ lInfActiveSet F* w ℓ u 1` under the signed condition `-d > w(s) · ℓ(s)`. -/
theorem lInf_algo2_active_set_sign_counterexample :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    let F_star : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let ℓ : Fin 2 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else (-1 : ℝ)
    let u : Fin 2 → WithTop ℝ := fun i ↦ if i = 0 then (0 : ℝ) else ⊤
    let d : ℝ := 1
    F_star ∈ ℱ ∧
      (∀ s, 0 < w s) ∧
      (∀ s, (w s)⁻¹ = ((1 : ℕ) : ℝ)) ∧
      BoundsOrdered ℓ u ∧
      (∀ q, ¬ IsFeasibleDeviation ℱ F_star c ℓ u q) ∧
      setCost (c - lInfDev F_star w ℓ u d) F_star > setCost (c - lInfDev F_star w ℓ u d) {1} ∧
      (d > w 1 * (-1 : ℝ)) ∧
      (1 : Fin 2) ∉ lInfActiveSet F_star w ℓ u d ∧
      ((F_star ∆ {1}) ∩ lInfActiveSet F_star w ℓ u d) = ∅ := by
  classical
  dsimp only
  have hord : BoundsOrdered (fun i : Fin 2 ↦ if i = 0 then (⊥ : WithBot ℝ) else (-1 : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then (0 : WithTop ℝ) else ⊤) := by
    intro s a ha
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · simp at ha
    · simp
  have hdev0 : lInfDev ({0} : Finset (Fin 2)) (fun _ ↦ 1)
      (fun i ↦ if i = 0 then (⊥ : WithBot ℝ) else (-1 : ℝ))
      (fun i ↦ if i = 0 then (0 : WithTop ℝ) else ⊤) 1 0 = 0 := by
    simp [lInfDev_def, lInfClamp_def]
  have hdev1 : lInfDev ({0} : Finset (Fin 2)) (fun _ ↦ 1)
      (fun i ↦ if i = 0 then (⊥ : WithBot ℝ) else (-1 : ℝ))
      (fun i ↦ if i = 0 then (0 : WithTop ℝ) else ⊤) 1 1 = -1 := by
    simp [lInfDev_def, lInfClamp_def]
  have hnot0 : (0 : Fin 2) ∉ lInfActiveSet ({0} : Finset (Fin 2)) (fun _ ↦ 1)
      (fun i ↦ if i = 0 then (⊥ : WithBot ℝ) else (-1 : ℝ))
      (fun i ↦ if i = 0 then (0 : WithTop ℝ) else ⊤) 1 := by
    rw [mem_lInfActiveSet_iff]
    simp
  have hnot1 : (1 : Fin 2) ∉ lInfActiveSet ({0} : Finset (Fin 2)) (fun _ ↦ 1)
      (fun i ↦ if i = 0 then (⊥ : WithBot ℝ) else (-1 : ℝ))
      (fun i ↦ if i = 0 then (0 : WithTop ℝ) else ⊤) 1 := by
    rw [mem_lInfActiveSet_iff]
    simp
  refine ⟨by simp, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, hord, ?_, ?_, by norm_num,
    hnot1, ?_⟩
  · intro q hq
    have hle := hq.1.2 {1} (by simp)
    have hq0 : q 0 ≤ 0 := WithTop.coe_le_coe.mp (by simpa using (hq.2 0).2)
    have hq1 : (-1 : ℝ) ≤ q 1 := WithBot.coe_le_coe.mp (by simpa using (hq.2 1).1)
    simp only [setCost_def, Finset.sum_singleton, Pi.sub_apply, ↓reduceIte,
      Fin.isValue] at hle
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte] at hle
    linarith
  · simp [setCost_def, hdev0, hdev1]
  · ext s
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.notMem_empty, iff_false]
    rintro ⟨_, hs⟩
    have h01 : s = 0 ∨ s = 1 := by omega
    rcases h01 with rfl | rfl
    · exact hnot0 hs
    · exact hnot1 hs

/-- Companion witness on the exact `Fin 2` instance of
`lInf_algo2_active_set_sign_counterexample` (`F* = {0}`, `c = (0, -2)`, `w ≡ 1`, `ℓ = (⊥, -1)`,
`u = (0, ⊤)`), showing that `d = 1` is literally reached at iteration 1 of Algorithm 2 from
`d₀ = lInfInitD w ℓ u`. -/
theorem lInf_algo2_active_set_sign_reached_at_step1 :
    let F_star : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let ℓ : Fin 2 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else (-1 : ℝ)
    let u : Fin 2 → WithTop ℝ := fun i ↦ if i = 0 then (0 : ℝ) else ⊤
    lInfInitD w ℓ u = 0 ∧
      lInfInitD w ℓ u + lInfStepDelta F_star c w ℓ u (lInfInitD w ℓ u) {1} = 1 := by
  classical
  dsimp only
  let F_star : Finset (Fin 2) := {0}
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let ℓ : Fin 2 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else (-1 : ℝ)
  let u : Fin 2 → WithTop ℝ := fun i ↦ if i = 0 then (0 : ℝ) else ⊤
  have hd₀ : lInfInitD w ℓ u = 0 := by
    apply le_antisymm
    · rw [lInfInitD_def, Finset.sup'_le_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact le_rfl
      · have h01 : s = 0 ∨ s = 1 := by omega
        rcases h01 with rfl | rfl
        · simp [ℓ] at hs
        · simp only [ℓ, Fin.isValue] at hs
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte] at hs
          have hs' : (0 : ℝ) < -1 := WithBot.coe_lt_coe.mp hs
          linarith
      · have h01 : s = 0 ∨ s = 1 := by omega
        rcases h01 with rfl | rfl
        · simp [u] at hs
        · simp [u] at hs
    · exact lInfInitD_nonneg _ _ _
  have hS0 : lInfActiveSet F_star w ℓ u 0 = {1} := by
    ext s
    rw [mem_lInfActiveSet_iff]
    have h01 : s = 0 ∨ s = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [F_star, w, ℓ, u]
  have hdev0 : lInfDev F_star w ℓ u 0 = 0 := by
    funext s
    have h01 : s = 0 ∨ s = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [lInfDev_def, lInfClamp_def, F_star, w, ℓ, u]
  have hδ : lInfStepDelta F_star c w ℓ u 0 {1} = 1 := by
    rw [lInfStepDelta_def]
    simp only [hdev0, hS0, sub_zero, F_star, w, ℓ, u]
    apply le_antisymm
    · refine Finset.inf'_le (fun x ↦ x) ?_
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, ?_, ?_⟩))
      · simp
      · simp
    · rw [Finset.le_inf'_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton] at hx
      rcases hx with rfl | ⟨s, ⟨⟨rfl, hs1⟩, _⟩, _⟩ | ⟨s, ⟨⟨rfl, _⟩, _⟩, rfl⟩
      · have hinv1 : invWeightSum (fun _ : Fin 2 ↦ (1 : ℝ))
            ((({0} : Finset (Fin 2)) ∆ {1}) ∩ {1}) = 1 := by
          rw [invWeightSum_def, Finset.sum_eq_single 1]
          · norm_num
          · intro b hb hb1
            simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton] at hb
            exact (hb1 hb.2).elim
          · simp
        have hval : (setCost c {0} - setCost c {1}) /
            invWeightSum (fun _ : Fin 2 ↦ (1 : ℝ))
              ((({0} : Finset (Fin 2)) ∆ {1}) ∩ {1}) = 2 := by
          rw [hinv1]
          simp [setCost_def, c]
        dsimp only [id_eq]
        refine (by norm_num : (1 : ℝ) ≤ 2).trans_eq ?_
        rw [← hval]
        congr 1
        congr 1
        ext y
        simp only [Finset.mem_inter, Finset.mem_symmDiff]
      · exact absurd hs1 (by decide)
      · simp
  refine ⟨hd₀, ?_⟩
  rw [hd₀, zero_add, hδ]

/-- Counterexample on `Fin 2` showing that strict potential decrease requires `F*` not to already
become minimum-cost at `d_{i+1}`: with `ℱ = {{0}, {1}}`, `F* = {0}`, `c = (2, 0)`, `w ≡ 1`,
`ℓ ≡ ⊥`, `u ≡ ⊤`, and a valid minimum-cost oracle `𝒪` returning `{1}` whenever `c'({1}) ≤ c'({0})`,
at `d₀ = 0` we have `F₀ = {1}` beating `F*`, `(F* ∆ F₀) ∩ S₀` is nonempty, `d₁ = 1`,
`S₁ = S₀ = univ`, and `F₁ = {1}` (`c₁({1}) = 1 = c₁({0})`), so `lInfPotential F* w S₁ F₁ = 1`
equals `lInfPotential F* w S₀ F₀ = 1` rather than strictly decreasing. -/
theorem lInf_lemma11_termination_counterexample :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    let F_star : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let ℓ : Fin 2 → WithBot ℝ := fun _ ↦ ⊥
    let u : Fin 2 → WithTop ℝ := fun _ ↦ ⊤
    let 𝒪 : (Fin 2 → ℝ) → Finset (Fin 2) := fun c' ↦
      if setCost c' {1} ≤ setCost c' {0} then {1} else {0}
    let d₀ : ℝ := lInfInitD w ℓ u
    let c₀ := c - lInfDev F_star w ℓ u d₀
    let F₀ := 𝒪 c₀
    let d₁ := d₀ + lInfStepDelta F_star c w ℓ u d₀ F₀
    let S₀ := lInfActiveSet F_star w ℓ u d₀
    let S₁ := lInfActiveSet F_star w ℓ u d₁
    let F₁ := 𝒪 (c - lInfDev F_star w ℓ u d₁)
    F_star ∈ ℱ ∧
      (∀ s, 0 < w s) ∧
      (∀ s, (w s)⁻¹ = ((1 : ℕ) : ℝ)) ∧
      BoundsOrdered ℓ u ∧
      IsMinCostOracle ℱ 𝒪 ∧
      setCost c₀ F₀ < setCost c₀ F_star ∧
      ((F_star ∆ F₀) ∩ S₀).Nonempty ∧
      S₁ = S₀ ∧
      ¬ (lInfPotential F_star w S₁ F₁ < lInfPotential F_star w S₀ F₀) := by
  classical
  dsimp only
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let ℓ : Fin 2 → WithBot ℝ := fun _ ↦ ⊥
  let u : Fin 2 → WithTop ℝ := fun _ ↦ ⊤
  let 𝒪 : (Fin 2 → ℝ) → Finset (Fin 2) := fun c' ↦
    if setCost c' {1} ≤ setCost c' {0} then {1} else {0}
  have h𝒪 : IsMinCostOracle ({{0}, {1}} : Finset (Finset (Fin 2))) 𝒪 := by
    intro c'
    dsimp only [𝒪]
    split_ifs with hle
    · refine ⟨by simp, fun F hF ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact hle
      · exact le_rfl
    · refine ⟨by simp, fun F hF ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact le_rfl
      · exact (not_le.mp hle).le
  have hd₀ : lInfInitD w ℓ u = 0 := by
    apply le_antisymm
    · rw [lInfInitD_def, Finset.sup'_le_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · exact le_rfl
      · exact (not_lt_of_ge bot_le h).elim
      · exact (not_lt_of_ge le_top h).elim
    · exact lInfInitD_nonneg _ _ _
  have hS0 : lInfActiveSet ({0} : Finset (Fin 2)) w ℓ u 0 = Finset.univ := by
    ext s
    rw [mem_lInfActiveSet_iff]
    simp only [Finset.mem_univ, iff_true]
    by_cases hs : s = 0
    · left; simp [hs, u]
    · right; simp [hs, ℓ]
  have hdev0 : lInfDev ({0} : Finset (Fin 2)) w ℓ u 0 = 0 := by
    funext s
    rw [lInfDev_bot_top]
    simp [w]
  have hF0 : 𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u)) = {1} := by
    dsimp only [𝒪]
    rw [hd₀, hdev0]
    simp [setCost_def, c]
  have hδ : lInfStepDelta ({0} : Finset (Fin 2)) c w ℓ u 0 {1} = 1 := by
    rw [lInfStepDelta_def]
    simp only [hdev0, hS0, Finset.inter_univ, ne_eq, not_true_eq_false,
      Finset.filter_false, Finset.image_empty, Finset.union_empty, ℓ, u]
    have hinv2 : invWeightSum w ({0} ∆ ({1} : Finset (Fin 2))) = 2 := by
      rw [invWeightSum_def]
      have hsd : ({0} : Finset (Fin 2)) ∆ {1} = {0, 1} := by decide
      rw [hsd, Finset.sum_pair (by decide)]
      norm_num [w]
    have hinv2' : invWeightSum w ({0} ∆ ({1} : Finset (Fin 2))) = 2 := by
      convert hinv2 using 2
    have hval : (setCost (c - 0) {0} - setCost (c - 0) {1}) /
        invWeightSum w ({0} ∆ ({1} : Finset (Fin 2))) = 1 := by
      rw [hinv2']
      simp only [setCost_def, Finset.sum_singleton, sub_zero, ↓reduceIte, c]
      norm_num
    apply le_antisymm
    · refine (Finset.inf'_le (fun x ↦ x) (Finset.mem_insert_self _ _)).trans_eq ?_
      convert hval using 3
      ext; simp only [Finset.mem_symmDiff]
    · rw [Finset.le_inf'_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rw [hx]
      dsimp only [id_eq]
      convert hval.ge using 3
      ext; simp only [Finset.mem_symmDiff]
  have hS1 : lInfActiveSet ({0} : Finset (Fin 2)) w ℓ u 1 = Finset.univ := by
    ext s
    rw [mem_lInfActiveSet_iff]
    simp only [Finset.mem_univ, iff_true]
    by_cases hs : s = 0
    · left; simp [hs, u]
    · right; simp [hs, ℓ]
  have hdev1 : lInfDev ({0} : Finset (Fin 2)) w ℓ u 1 = fun i ↦ if i = 0 then 1 else -1 := by
    funext s
    rw [lInfDev_bot_top]
    simp [w]
  have hF1 : 𝒪 (c - lInfDev {0} w ℓ u 1) = {1} := by
    dsimp only [𝒪]
    rw [hdev1]
    simp [setCost_def, c]
    norm_num
  refine ⟨by simp, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, boundsOrdered_bot_top, h𝒪,
    ?_, ?_, ?_, ?_⟩
  · change setCost (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u))
        (𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u))) <
      setCost (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u)) {0}
    rw [hF0, hd₀, hdev0]
    simp [setCost_def, c]
  · change (({0} ∆ 𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u))) ∩
        lInfActiveSet {0} w ℓ u (lInfInitD w ℓ u)).Nonempty
    rw [hF0, hd₀, hS0, Finset.inter_univ]
    exact ⟨0, by decide⟩
  · change lInfActiveSet {0} w ℓ u
        (lInfInitD w ℓ u + lInfStepDelta {0} c w ℓ u (lInfInitD w ℓ u)
          (𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u)))) =
      lInfActiveSet {0} w ℓ u (lInfInitD w ℓ u)
    rw [hF0, hd₀, hδ, zero_add, hS0, hS1]
  · change ¬ (lInfPotential {0} w
        (lInfActiveSet {0} w ℓ u
          (lInfInitD w ℓ u + lInfStepDelta {0} c w ℓ u (lInfInitD w ℓ u)
            (𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u)))))
        (𝒪 (c - lInfDev {0} w ℓ u
          (lInfInitD w ℓ u + lInfStepDelta {0} c w ℓ u (lInfInitD w ℓ u)
            (𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u)))))) <
      lInfPotential {0} w (lInfActiveSet {0} w ℓ u (lInfInitD w ℓ u))
        (𝒪 (c - lInfDev {0} w ℓ u (lInfInitD w ℓ u))))
    rw [hF0, hd₀, hδ, zero_add, hF1, hS0, hS1]
    exact lt_irrefl _

/-- Counterexample on `Fin 2` for unscaled weights `w > 1` (`w ≡ 2`): using the unscaled literal
branch `u(s) - d₀ / w(s)` instead of `w(s) · u(s) - d₀` with `ℱ = {{0}, {1}}`, `F* = {0}`,
`c = (10, 0)`, `ℓ = (⊥, 0)`, `u = (1, 0)`, and `d₀ = 0` yields `δ_lit = 1`, which preserves
`S(d₀ + δ_lit) = S(d₀)` while leaving `c₁(F*) = 9.5 ≠ 0 = c₁({1})`. -/
theorem lInf_algo2_step_scaling_counterexample :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    let F_star : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 0
    let w : Fin 2 → ℝ := fun _ ↦ 2
    let ℓ : Fin 2 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else (0 : ℝ)
    let u : Fin 2 → WithTop ℝ := fun i ↦ if i = 0 then (1 : ℝ) else (0 : ℝ)
    let d₀ : ℝ := 0
    let δ_lit : ℝ := min ((setCost (c - lInfDev F_star w ℓ u d₀) F_star -
        setCost (c - lInfDev F_star w ℓ u d₀) {1}) / invWeightSum w {0})
      ((1 : ℝ) - d₀ / w 0)
    F_star ∈ ℱ ∧
      (∀ s, 0 < w s) ∧
      BoundsOrdered ℓ u ∧
      δ_lit = 1 ∧
      lInfActiveSet F_star w ℓ u (d₀ + δ_lit) = lInfActiveSet F_star w ℓ u d₀ ∧
      setCost (c - lInfDev F_star w ℓ u (d₀ + δ_lit)) F_star ≠
        setCost (c - lInfDev F_star w ℓ u (d₀ + δ_lit)) {1} := by
  classical
  dsimp only
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 0
  let w : Fin 2 → ℝ := fun _ ↦ 2
  let ℓ : Fin 2 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else (0 : ℝ)
  let u : Fin 2 → WithTop ℝ := fun i ↦ if i = 0 then (1 : ℝ) else (0 : ℝ)
  let δ_lit : ℝ := min ((setCost (c - lInfDev {0} w ℓ u 0) {0} -
      setCost (c - lInfDev {0} w ℓ u 0) {1}) / invWeightSum w {0})
    ((1 : ℝ) - 0 / w 0)
  have hord : BoundsOrdered ℓ u := by
    intro s a ha
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · simp [ℓ] at ha
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ℓ, h10, ↓reduceIte] at ha
      have ha' : (0 : ℝ) = a := WithBot.coe_injective ha
      rw [← ha']
      simp [u, h10]
  have hdev0 : lInfDev ({0} : Finset (Fin 2)) w ℓ u 0 = 0 := by
    funext s
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl <;> simp [lInfDev_def, lInfClamp_def, ℓ, u]
  have hδ : δ_lit = 1 := by
    dsimp only [δ_lit]
    simp only [setCost_def, invWeightSum_def, Finset.sum_singleton, Pi.sub_apply, hdev0]
    norm_num [c, w]
  refine ⟨by simp, fun _ ↦ by norm_num, hord, hδ, ?_, ?_⟩
  · change lInfActiveSet {0} w ℓ u (0 + δ_lit) = lInfActiveSet {0} w ℓ u 0
    rw [hδ]
    ext s
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · simp [mem_lInfActiveSet_iff, w, u]
      norm_num
    · simp [mem_lInfActiveSet_iff, w, ℓ]
  · change setCost (c - lInfDev {0} w ℓ u (0 + δ_lit)) {0} ≠
        setCost (c - lInfDev {0} w ℓ u (0 + δ_lit)) {1}
    rw [hδ]
    have hdev1_0 : lInfDev ({0} : Finset (Fin 2)) w ℓ u (0 + 1) 0 = 1 / 2 := by
      simp only [lInfDev_def, Finset.mem_singleton, ↓reduceIte, lInfClamp_def, ℓ, u, w]
      norm_num
    have hdev1_1 : lInfDev ({0} : Finset (Fin 2)) w ℓ u (0 + 1) 1 = 0 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [lInfDev_def, h10, lInfClamp_def, ℓ, u, w]
    simp only [setCost_def, Finset.sum_singleton, Pi.sub_apply, hdev1_0, hdev1_1]
    norm_num [c]

end Algorithm2Errata

section SanityCheck

/-- Joint non-degenerate intended-domain sanity witness on `Fin 3` (`ℱ = {{0, 1}, {1, 2}, {0, 2}}`,
`F* = {0, 1}`, non-unit integer-reciprocal weights `w = (1/2, 1/3, 1)` with `invW = (2, 3, 1)`,
mixed finite/infinite box bounds `ℓ = (⊥, 1, -2)`, `u = (3, ⊤, 1)`): simultaneously satisfies all
hypotheses of `bottleneckAlgo_correct_and_complexity`, `lInfAlgo_correct_and_complexity`, and
`lInf_minmax_theorem`, produces feasible optimal deviations for both algorithms, and has strictly
positive unconstrained multi-cost min-max value. -/
theorem inverseOpt_concrete_fin3_sanity :
    let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    let F_star : Finset (Fin 3) := {0, 1}
    let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 4 else if i = 1 then 1 else 0
    let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 3 else 1
    let invW : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 1
    let ℓ : Fin 3 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else if i = 1 then (1 : ℝ) else (-2 : ℝ)
    let u : Fin 3 → WithTop ℝ := fun i ↦ if i = 0 then (3 : ℝ) else if i = 1 then ⊤ else (1 : ℝ)
    let cs : Fin 2 → Fin 3 → ℝ := fun j i ↦
      if j = 0 then c i else if i = 0 then 0 else if i = 1 then 3 else 1
    ∃ 𝒪 : (Fin 3 → ℝ) → Finset (Fin 3),
      F_star ∈ ℱ ∧
      (∀ s, 0 < w s) ∧
      (∀ s, (w s)⁻¹ = (invW s : ℝ)) ∧
      BoundsOrdered ℓ u ∧
      IsMinCostOracle ℱ 𝒪 ∧
      (bottleneckAlgo ℱ F_star c w ℓ u 𝒪).oracleCalls ≤ 4 ∧
      (∃ δ_b p_b, (bottleneckAlgo ℱ F_star c w ℓ u 𝒪).result = some (δ_b, p_b) ∧
        IsBottleneckOptimal ℱ F_star c w ℓ u p_b) ∧
      (lInfAlgo invW ℱ F_star c w ℓ u 𝒪).oracleCalls ≤ 53 ∧
      (∃ d_l p_l, (lInfAlgo invW ℱ F_star c w ℓ u 𝒪).result = some (d_l, p_l) ∧
        IsLInfOptimal ℱ F_star c w ℓ u p_l) ∧
      0 < lInfMinMaxValue ℱ F_star cs w := by
  classical
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  let F_star : Finset (Fin 3) := {0, 1}
  let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 4 else if i = 1 then 1 else 0
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 3 else 1
  let invW : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 1
  let ℓ : Fin 3 → WithBot ℝ := fun i ↦ if i = 0 then ⊥ else if i = 1 then (1 : ℝ) else (-2 : ℝ)
  let u : Fin 3 → WithTop ℝ := fun i ↦ if i = 0 then (3 : ℝ) else if i = 1 then ⊤ else (1 : ℝ)
  let cs : Fin 2 → Fin 3 → ℝ := fun j i ↦
    if j = 0 then c i else if i = 0 then 0 else if i = 1 then 3 else 1
  have hF_star : F_star ∈ ℱ := by simp [ℱ, F_star]
  have hw : ∀ s : Fin 3, 0 < w s := fun s ↦ by
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl <;> norm_num [w]
  have hinv : ∀ s : Fin 3, (w s)⁻¹ = (invW s : ℝ) := fun s ↦ by
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl <;> norm_num [w, invW]
  have hord : BoundsOrdered ℓ u := fun s a ha ↦ by
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl
    · simp [ℓ] at ha
    · simp [u]
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [ℓ, h20, h21, ↓reduceIte] at ha
      have ha' : (-2 : ℝ) = a := WithBot.coe_injective ha
      rw [← ha']
      simp only [u, h20, h21, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (by norm_num)
  obtain ⟨𝒪, h𝒪⟩ := exists_isMinCostOracle ⟨F_star, hF_star⟩
  let p_feas : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 1 else -2
  have hp_feas : IsFeasibleDeviation ℱ F_star c ℓ u p_feas := by
    refine ⟨⟨hF_star, fun F hF ↦ ?_⟩, fun s ↦ ?_⟩
    · simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      · exact le_rfl
      · simp only [F_star, setCost_def, Pi.sub_apply, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        norm_num [c, p_feas]
      · simp only [F_star, setCost_def, Pi.sub_apply, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        norm_num [c, p_feas]
    · have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs with rfl | rfl | rfl
      · simp [ℓ, u, p_feas]
      · simp [ℓ, u, p_feas]
      · have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [ℓ, u, p_feas, h20, h21, ↓reduceIte]
        exact ⟨le_rfl, WithTop.coe_le_coe.mpr (by norm_num)⟩
  have hbot := bottleneckAlgo_correct_and_complexity (c := c) (w := w) hF_star hord h𝒪
  have hlinf := lInfAlgo_correct_and_complexity (c := c) hF_star hw hinv hord h𝒪
  have hbot_res : ∃ δ_b p_b, (bottleneckAlgo ℱ F_star c w ℓ u 𝒪).result = some (δ_b, p_b) ∧
      IsBottleneckOptimal ℱ F_star c w ℓ u p_b := by
    cases hres : (bottleneckAlgo ℱ F_star c w ℓ u 𝒪).result with
    | none =>
      have hnone := hbot.2
      rw [hres] at hnone
      exact (hnone _ hp_feas).elim
    | some pair =>
      have hsome := hbot.2
      rw [hres] at hsome
      exact ⟨pair.1, pair.2, rfl, hsome.2.2.1⟩
  have hlinf_res : ∃ d_l p_l, (lInfAlgo invW ℱ F_star c w ℓ u 𝒪).result = some (d_l, p_l) ∧
      IsLInfOptimal ℱ F_star c w ℓ u p_l := by
    cases hres : (lInfAlgo invW ℱ F_star c w ℓ u 𝒪).result with
    | none =>
      have hnone := hlinf.2
      rw [hres] at hnone
      exact (hnone _ hp_feas).elim
    | some pair =>
      have hsome := hlinf.2
      rw [hres] at hsome
      exact ⟨pair.1, pair.2, rfl, hsome.2.2.1⟩
  have hM : ∑ s : Fin 3, invW s = 6 := by decide
  have hcalls_bot : (bottleneckAlgo ℱ F_star c w ℓ u 𝒪).oracleCalls ≤ 4 := by
    simpa using hbot.1
  have hcalls_linf : (lInfAlgo invW ℱ F_star c w ℓ u 𝒪).oracleCalls ≤ 53 := by
    have h1 := hlinf.1
    rw [hM, Fintype.card_fin] at h1
    omega
  have hmm_pos : 0 < lInfMinMaxValue ℱ F_star cs w := by
    have hratio := ratio_le_lInfMinMaxValue (ℱ := ℱ) (F_star := F_star) (cs := cs) (w := w)
      (0 : Fin 2) (F := ({1, 2} : Finset (Fin 3))) (by simp [ℱ]) (by decide)
    have hpos_num : 0 < setCost (cs 0) F_star - setCost (cs 0) {1, 2} := by
      simp [cs, c, F_star, setCost_def]
    have hsym_ne : (F_star ∆ ({1, 2} : Finset (Fin 3))).Nonempty := ⟨0, by decide⟩
    have hpos_den : 0 < invWeightSum w (F_star ∆ {1, 2}) := invWeightSum_pos hw hsym_ne
    exact (div_pos hpos_num hpos_den).trans_le hratio
  exact ⟨𝒪, hF_star, hw, hinv, hord, h𝒪, hcalls_bot, hbot_res, hcalls_linf, hlinf_res, hmm_pos⟩

/-- Joint non-degenerate intended-domain sanity witness on `Fin 3` for the multiple-cost
algorithms `multiBottleneckAlgo` and `multiLInfAlgo` (`ℱ = {{0, 1}, {1, 2}, {0, 2}}`,
`F* = {0, 1}`, `w = (1/2, 1/3, 1)`, `invW = (2, 3, 1)`, `ℓ = (⊥, 1, -2)`, `u = (3, ⊤, 1)`, and
`cs : Fin 2 → Fin 3 → ℝ` with `cs 0 = (4, 1, 0)` and `cs 1 = (0, 3, 1)`): simultaneously
satisfies all standing hypotheses of `multiBottleneckAlgo_correct_and_complexity` and
`multiLInfAlgo_correct_and_complexity` and produces feasible multi-cost optimal deviations for both
algorithms. -/
theorem inverseOpt_concrete_fin3_multi_sanity :
    let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    let F_star : Finset (Fin 3) := {0, 1}
    let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 3 else 1
    let invW : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 1
    let ℓ : Fin 3 → WithBot ℝ := fun i ↦
      if i = 0 then ⊥ else if i = 1 then (1 : ℝ) else (-2 : ℝ)
    let u : Fin 3 → WithTop ℝ := fun i ↦
      if i = 0 then (3 : ℝ) else if i = 1 then ⊤ else (1 : ℝ)
    let cs : Fin 2 → Fin 3 → ℝ := fun j i ↦
      if j = 0 then (if i = 0 then 4 else if i = 1 then 1 else 0)
      else if i = 0 then 0 else if i = 1 then 3 else 1
    ∃ 𝒪 : (Fin 3 → ℝ) → Finset (Fin 3),
      F_star ∈ ℱ ∧
      (∀ s, 0 < w s) ∧
      (∀ s, (w s)⁻¹ = (invW s : ℝ)) ∧
      BoundsOrdered ℓ u ∧
      IsMinCostOracle ℱ 𝒪 ∧
      (multiBottleneckAlgo ℱ F_star cs w ℓ u 𝒪).oracleCalls ≤ 8 ∧
      (∃ δ_b p_b, (multiBottleneckAlgo ℱ F_star cs w ℓ u 𝒪).result = some (δ_b, p_b) ∧
        IsMultiBottleneckOptimal ℱ F_star cs w ℓ u p_b) ∧
      (multiLInfAlgo invW ℱ F_star cs w ℓ u 𝒪).oracleCalls ≤ 106 ∧
      (∃ d_l p_l, (multiLInfAlgo invW ℱ F_star cs w ℓ u 𝒪).result = some (d_l, p_l) ∧
        IsMultiLInfOptimal ℱ F_star cs w ℓ u p_l) := by
  classical
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  let F_star : Finset (Fin 3) := {0, 1}
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 3 else 1
  let invW : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 1
  let ℓ : Fin 3 → WithBot ℝ := fun i ↦
    if i = 0 then ⊥ else if i = 1 then (1 : ℝ) else (-2 : ℝ)
  let u : Fin 3 → WithTop ℝ := fun i ↦
    if i = 0 then (3 : ℝ) else if i = 1 then ⊤ else (1 : ℝ)
  let cs : Fin 2 → Fin 3 → ℝ := fun j i ↦
    if j = 0 then (if i = 0 then 4 else if i = 1 then 1 else 0)
    else if i = 0 then 0 else if i = 1 then 3 else 1
  have hF_star : F_star ∈ ℱ := by simp [ℱ, F_star]
  have hw : ∀ s : Fin 3, 0 < w s := fun s ↦ by
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl <;> norm_num [w]
  have hinv : ∀ s : Fin 3, (w s)⁻¹ = (invW s : ℝ) := fun s ↦ by
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl <;> norm_num [w, invW]
  have hord : BoundsOrdered ℓ u := fun s a ha ↦ by
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl
    · simp [ℓ] at ha
    · simp [u]
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [ℓ, h20, h21, ↓reduceIte] at ha
      have ha' : (-2 : ℝ) = a := WithBot.coe_injective ha
      rw [← ha']
      simp only [u, h20, h21, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (by norm_num)
  obtain ⟨𝒪, h𝒪⟩ := exists_isMinCostOracle ⟨F_star, hF_star⟩
  let p_feas : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 1 else -2
  have hp_multi_feas : IsMultiFeasibleDeviation ℱ F_star cs ℓ u p_feas := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    refine ⟨fun j ↦ ⟨hF_star, fun F hF ↦ ?_⟩, fun s ↦ ?_⟩
    · simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl <;> rcases hF with rfl | rfl | rfl
      · exact le_rfl
      · simp only [F_star, setCost_def, Pi.sub_apply, Finset.sum_pair h01, Finset.sum_pair h12]
        norm_num [cs, p_feas]
      · simp only [F_star, setCost_def, Pi.sub_apply, Finset.sum_pair h01, Finset.sum_pair h02]
        norm_num [cs, p_feas]
      · exact le_rfl
      · simp only [F_star, setCost_def, Pi.sub_apply, Finset.sum_pair h01, Finset.sum_pair h12]
        norm_num [cs, p_feas]
      · simp only [F_star, setCost_def, Pi.sub_apply, Finset.sum_pair h01, Finset.sum_pair h02]
        norm_num [cs, p_feas]
    · have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs with rfl | rfl | rfl
      · simp [ℓ, u, p_feas]
      · simp [ℓ, u, p_feas]
      · have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [ℓ, u, p_feas, h20, h21, ↓reduceIte]
        exact ⟨le_rfl, WithTop.coe_le_coe.mpr (by norm_num)⟩
  have hmbot := multiBottleneckAlgo_correct_and_complexity (cs := cs) (w := w) hF_star hord h𝒪
  have hmlinf := multiLInfAlgo_correct_and_complexity (cs := cs) hF_star hw hinv hord h𝒪
  have hmbot_res : ∃ δ_b p_b, (multiBottleneckAlgo ℱ F_star cs w ℓ u 𝒪).result = some (δ_b, p_b) ∧
      IsMultiBottleneckOptimal ℱ F_star cs w ℓ u p_b := by
    cases hres : (multiBottleneckAlgo ℱ F_star cs w ℓ u 𝒪).result with
    | none =>
      have hnone := hmbot.2
      rw [hres] at hnone
      exact (hnone _ hp_multi_feas).elim
    | some pair =>
      have hsome := hmbot.2
      rw [hres] at hsome
      exact ⟨pair.1, pair.2, rfl, hsome⟩
  have hmlinf_res : ∃ d_l p_l, (multiLInfAlgo invW ℱ F_star cs w ℓ u 𝒪).result = some (d_l, p_l) ∧
      IsMultiLInfOptimal ℱ F_star cs w ℓ u p_l := by
    cases hres : (multiLInfAlgo invW ℱ F_star cs w ℓ u 𝒪).result with
    | none =>
      have hnone := hmlinf.2
      rw [hres] at hnone
      exact (hnone _ hp_multi_feas).elim
    | some pair =>
      have hsome := hmlinf.2
      rw [hres] at hsome
      exact ⟨pair.1, pair.2, rfl, hsome⟩
  have hM : ∑ s : Fin 3, invW s = 6 := by decide
  have hcalls_mbot : (multiBottleneckAlgo ℱ F_star cs w ℓ u 𝒪).oracleCalls ≤ 8 := by
    simpa using hmbot.1
  have hcalls_mlinf : (multiLInfAlgo invW ℱ F_star cs w ℓ u 𝒪).oracleCalls ≤ 106 := by
    have h1 := hmlinf.1
    rw [hM, Fintype.card_fin] at h1
    omega
  exact ⟨𝒪, hF_star, hw, hinv, hord, h𝒪, hcalls_mbot, hmbot_res, hcalls_mlinf, hmlinf_res⟩

end SanityCheck

end Papers.arxiv_2302_13411
