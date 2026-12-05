module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Optimal Deviation Vectors (Section 2)

Structural existence of canonical two-parameter optimal deviation vectors
$p_{[\delta,\Delta \mid \ell, u \mid w]}$ and attainment of the minimum weighted span (Section 2)
from Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for
inverse optimization II: weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.isMultiFeasibleDeviation_canonDev_of_feasible`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_deltas_multi`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_deltas`: canonical two-parameter reduction
  for any feasible/optimal deviation vector.
- `Papers.arxiv_2302_13414.exists_isMultiOptimalDeviation_of_feasible`,
  `Papers.arxiv_2302_13414.exists_isOptimalDeviation_of_feasible`: attainment of the minimum
  weighted span whenever the problem is feasible.
- `Papers.arxiv_2302_13414.cor_inv_min_cost_span_opt_dev_vector_multi`,
  `Papers.arxiv_2302_13414.cor_inv_min_cost_span_opt_dev_vector`: optimal parameters
  $(\delta, \Delta)$ achieving the exact extrema $\Delta$ and $\delta + \Delta$ and satisfying the
  global bound constraints $\Delta \le \min w u$ and $\delta + \Delta \ge \max w \ell$.

## Source correspondence

- `main_part_2.tex`, Section 2 (`sec:specdev`):
   (`lem_inv_min_cost_span_deltas`),
   (`cor_inv_min_cost_span_opt_dev_vector`).

## Formalization Notes

None in Section 2; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Section 2: Optimal deviation vectors of canonical form -/

section CanonicalVectors

variable {S J : Type*} [Fintype S] [Nonempty S]

/-- Given any feasible deviation vector `p` with extremal weighted coordinates `Δ` and `δ + Δ`,
`canonDev FStar w ℓ u δ Δ` is also feasible and has weighted span at most `δ = weightedSpan w p`. -/
theorem isMultiFeasibleDeviation_canonDev_of_feasible [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ}
    (hw : ∀ s, 0 < w s) (hp : IsMultiFeasibleDeviation ℱ FStar c ℓ u p) :
    let Δ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s)
    let δ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) - Δ
    IsMultiFeasibleDeviation ℱ FStar c ℓ u (canonDev FStar w ℓ u δ Δ) ∧
      (∀ s, Δ ≤ w s * canonDev FStar w ℓ u δ Δ s ∧ w s * canonDev FStar w ℓ u δ Δ s ≤ δ + Δ) ∧
      weightedSpan w (canonDev FStar w ℓ u δ Δ) ≤ weightedSpan w p := by
  intro Δ δ
  have hlu : ∀ s, botLeTop (ℓ s) (u s) := fun s ↦ botLeTop_of_inBound (hp.2 s)
  have hlo : ∀ s, Δ / w s ≤ p s := fun s ↦ by
    rw [div_le_iff₀ (hw s)]
    simpa [mul_comm] using Finset.inf'_le (fun x ↦ w x * p x) (Finset.mem_univ s)
  have hhi : ∀ s, p s ≤ (δ + Δ) / w s := fun s ↦ by
    rw [le_div_iff₀ (hw s)]
    have hsup : w s * p s ≤ δ + Δ := by
      have hsub : δ + Δ = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ w x * p x) := by
        dsimp [δ]; ring
      rw [hsub]
      exact Finset.le_sup' (fun x ↦ w x * p x) (Finset.mem_univ s)
    simpa [mul_comm] using hsup
  have h_in_le : ∀ s ∈ FStar, p s ≤ canonDev FStar w ℓ u δ Δ s := fun s hs ↦ by
    rw [canonDev_of_mem w ℓ u δ Δ hs]
    exact le_clampBound_of_inBound_of_le (hp.2 s) (hhi s)
  have h_in_ub : ∀ s ∈ FStar, canonDev FStar w ℓ u δ Δ s ≤ (δ + Δ) / w s := fun s hs ↦ by
    rw [canonDev_of_mem w ℓ u δ Δ hs]
    exact clampBound_le_of_botLe ((hp.2 s).1.trans_le (hhi s))
  have h_out_le : ∀ s ∉ FStar, Δ / w s ≤ canonDev FStar w ℓ u δ Δ s := fun s hs ↦ by
    rw [canonDev_of_notMem w ℓ u δ Δ hs]
    exact le_clampBound_of_leTop ((hp.2 s).2.le_trans (hlo s))
  have h_out_ub : ∀ s ∉ FStar, canonDev FStar w ℓ u δ Δ s ≤ p s := fun s hs ↦ by
    rw [canonDev_of_notMem w ℓ u δ Δ hs]
    exact clampBound_le_of_inBound_of_le (hp.2 s) (hlo s)
  have hbounds : ∀ s, Δ ≤ w s * canonDev FStar w ℓ u δ Δ s ∧
      w s * canonDev FStar w ℓ u δ Δ s ≤ δ + Δ := fun s ↦ by
    by_cases hs : s ∈ FStar
    · have h1 : Δ / w s ≤ canonDev FStar w ℓ u δ Δ s := (hlo s).trans (h_in_le s hs)
      have h2 : canonDev FStar w ℓ u δ Δ s ≤ (δ + Δ) / w s := h_in_ub s hs
      rw [div_le_iff₀ (hw s), mul_comm] at h1
      rw [le_div_iff₀ (hw s), mul_comm] at h2
      exact ⟨h1, h2⟩
    · have h1 : Δ / w s ≤ canonDev FStar w ℓ u δ Δ s := h_out_le s hs
      have h2 : canonDev FStar w ℓ u δ Δ s ≤ (δ + Δ) / w s := (h_out_ub s hs).trans (hhi s)
      rw [div_le_iff₀ (hw s), mul_comm] at h1
      rw [le_div_iff₀ (hw s), mul_comm] at h2
      exact ⟨h1, h2⟩
  have hfeas : IsMultiFeasibleDeviation ℱ FStar c ℓ u (canonDev FStar w ℓ u δ Δ) := by
    refine ⟨fun j ↦ ⟨(hp.1 j).1, fun F hF ↦ ?_⟩, fun s ↦ inBound_canonDev FStar w hlu δ Δ s⟩
    have hpj := (hp.1 j).2 F hF
    rw [← sub_nonpos] at hpj ⊢
    calc
      setCost (fun s ↦ c j s - canonDev FStar w ℓ u δ Δ s) FStar -
          setCost (fun s ↦ c j s - canonDev FStar w ℓ u δ Δ s) F
        = setCost (c j) FStar - setCost (c j) F -
            (setCost (canonDev FStar w ℓ u δ Δ) FStar - setCost (canonDev FStar w ℓ u δ Δ) F) := by
          simp only [setCost_sub]; ring
      _ = setCost (c j) FStar - setCost (c j) F -
            setCost (canonDev FStar w ℓ u δ Δ) (FStar \ F) +
            setCost (canonDev FStar w ℓ u δ Δ) (F \ FStar) := by
          rw [setCost_sub_setCost (canonDev FStar w ℓ u δ Δ) FStar F]; ring
      _ ≤ setCost (c j) FStar - setCost (c j) F -
            setCost p (FStar \ F) + setCost p (F \ FStar) := by
          have hs1 : setCost p (FStar \ F) ≤ setCost (canonDev FStar w ℓ u δ Δ) (FStar \ F) :=
            Finset.sum_le_sum fun s hs ↦ h_in_le s (Finset.mem_sdiff.mp hs).1
          have hs2 : setCost (canonDev FStar w ℓ u δ Δ) (F \ FStar) ≤ setCost p (F \ FStar) :=
            Finset.sum_le_sum fun s hs ↦ h_out_ub s (Finset.mem_sdiff.mp hs).2
          linarith
      _ = setCost (c j) FStar - setCost (c j) F -
            (setCost p (FStar \ F) - setCost p (F \ FStar)) := by ring
      _ = setCost (c j) FStar - setCost (c j) F - (setCost p FStar - setCost p F) := by
          rw [← setCost_sub_setCost p FStar F]
      _ = setCost (fun s ↦ c j s - p s) FStar - setCost (fun s ↦ c j s - p s) F := by
          simp only [setCost_sub]; ring
      _ ≤ 0 := hpj
  have hspan : weightedSpan w (canonDev FStar w ℓ u δ Δ) ≤ weightedSpan w p := by
    have h1 := weightedSpan_le_of_bounds (fun s ↦ (hbounds s).1) (fun s ↦ (hbounds s).2)
    have hδ : (δ + Δ) - Δ = weightedSpan w p := by
      rw [weightedSpan_def]; dsimp [δ, Δ]; ring
    linarith
  exact ⟨hfeas, hbounds, hspan⟩

/-- If `p` is an optimal multi-cost deviation vector, then `canonDev FStar w ℓ u δ Δ` is also
optimal, where `Δ = min_s w(s)p(s)` and `δ = max_s w(s)p(s) - Δ`. -/
theorem lem_inv_min_cost_span_deltas_multi [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ}
    (hw : ∀ s, 0 < w s) (hp : IsMultiOptimalDeviation ℱ FStar c w ℓ u p) :
    let Δ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s)
    let δ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) - Δ
    IsMultiOptimalDeviation ℱ FStar c w ℓ u (canonDev FStar w ℓ u δ Δ) := by
  intro Δ δ
  obtain ⟨hfeas, _, hspan⟩ := isMultiFeasibleDeviation_canonDev_of_feasible hw hp.1
  exact ⟨hfeas, fun q hq ↦ hspan.trans (hp.2 q hq)⟩

/-- If `p` is an optimal single-cost deviation vector, then `canonDev FStar w ℓ u δ Δ` is also
optimal, where `Δ = min_s w(s)p(s)` and `δ = max_s w(s)p(s) - Δ`. -/
theorem lem_inv_min_cost_span_deltas [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ}
    (hw : ∀ s, 0 < w s) (hp : IsOptimalDeviation ℱ FStar c w ℓ u p) :
    let Δ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s)
    let δ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) - Δ
    IsOptimalDeviation ℱ FStar c w ℓ u (canonDev FStar w ℓ u δ Δ) := by
  rw [isOptimalDeviation_iff_isMultiOptimalDeviation] at hp ⊢
  exact lem_inv_min_cost_span_deltas_multi hw hp

/-! ### Elementary 2D linear-program attainment for existence of an optimal deviation vector -/

private lemma exists_min_halfline_system (M : List (ℝ × ℝ))
    (hne : ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ M, p.2 ≤ p.1 * t) :
    ∃ t₀ : ℝ, (0 ≤ t₀ ∧ ∀ p ∈ M, p.2 ≤ p.1 * t₀) ∧
      ∀ t : ℝ, (0 ≤ t ∧ ∀ p ∈ M, p.2 ≤ p.1 * t) → t₀ ≤ t := by
  let lows : List ℝ := 0 :: (M.filter (fun p ↦ decide (0 < p.1))).map (fun p ↦ p.2 / p.1)
  let t₀ : ℝ := lows.foldl max 0
  have hfold_le : ∀ (L : List ℝ) (init : ℝ) (x : ℝ), init ≤ x → (∀ y ∈ L, y ≤ x) →
      L.foldl max init ≤ x := by
    intro L
    induction L with
    | nil => intro init x hi _; exact hi
    | cons a as ih =>
      intro init x hi ha
      exact ih (max init a) x (max_le hi (ha a (by simp))) (fun y hy ↦ ha y (by simp [hy]))
  have hmem_le_fold : ∀ (L : List ℝ) (init : ℝ) (y : ℝ), y ∈ L → y ≤ L.foldl max init := by
    intro L
    induction L with
    | nil => intro _ _ hy; simp at hy
    | cons a as ih =>
      intro init y hy
      have hinit_le : ∀ (L' : List ℝ) (z : ℝ), z ≤ L'.foldl max z := by
        intro L'
        induction L' with
        | nil => intro z; exact le_rfl
        | cons b bs ihb =>
          intro z
          exact (le_max_left z b).trans (ihb (max z b))
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact (le_max_right init y).trans (hinit_le as (max init y))
      · exact ih (max init a) y hy
  have hinit_le : 0 ≤ t₀ := by
    refine hmem_le_fold lows 0 0 (by simp [lows])
  have ht₀_le : ∀ t : ℝ, (0 ≤ t ∧ ∀ p ∈ M, p.2 ≤ p.1 * t) → t₀ ≤ t := by
    intro t ⟨ht0, htM⟩
    refine hfold_le lows 0 t ht0 fun y hy ↦ ?_
    simp only [lows, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
    rcases hy with rfl | ⟨p, ⟨hpM, hp1⟩, rfl⟩
    · exact ht0
    · exact (div_le_iff₀ hp1).mpr (by simpa [mul_comm] using htM p hpM)
  obtain ⟨t₁, ht₁0, ht₁M⟩ := hne
  have ht₀_le_t₁ : t₀ ≤ t₁ := ht₀_le t₁ ⟨ht₁0, ht₁M⟩
  refine ⟨t₀, ⟨hinit_le, fun p hpM ↦ ?_⟩, ht₀_le⟩
  rcases lt_trichotomy p.1 0 with hp_neg | hp_zero | hp_pos
  · have h1 : p.2 ≤ p.1 * t₁ := ht₁M p hpM
    have h2 : p.1 * t₁ ≤ p.1 * t₀ := mul_le_mul_of_nonpos_left ht₀_le_t₁ hp_neg.le
    exact h1.trans h2
  · have h1 := ht₁M p hpM
    simpa [hp_zero] using h1
  · have hmem : p.2 / p.1 ∈ lows := by
      simp only [lows, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact Or.inr ⟨p, ⟨hpM, hp_pos⟩, rfl⟩
    have hle : p.2 / p.1 ≤ t₀ := hmem_le_fold lows 0 (p.2 / p.1) hmem
    exact (div_le_iff₀ hp_pos).mp hle |>.trans_eq (mul_comm t₀ p.1)

private lemma exists_min_sub_of_linear_system (L : List (ℝ × ℝ × ℝ))
    (hne : ∃ x y : ℝ, y ≤ x ∧ ∀ l ∈ L, l.2.2 ≤ l.1 * x + l.2.1 * y) :
    ∃ x₀ y₀ : ℝ, (y₀ ≤ x₀ ∧ ∀ l ∈ L, l.2.2 ≤ l.1 * x₀ + l.2.1 * y₀) ∧
      ∀ x y : ℝ, (y ≤ x ∧ ∀ l ∈ L, l.2.2 ≤ l.1 * x + l.2.1 * y) → x₀ - y₀ ≤ x - y := by
  let zeros := L.filter (fun l ↦ decide (l.1 + l.2.1 = 0))
  let posL := L.filter (fun l ↦ decide (0 < l.1 + l.2.1))
  let negL := L.filter (fun l ↦ decide (l.1 + l.2.1 < 0))
  let M₁ : List (ℝ × ℝ) := zeros.map (fun l ↦ (l.1, l.2.2))
  let M₂ : List (ℝ × ℝ) :=
    posL.flatMap fun l₁ ↦ negL.map fun l₂ ↦
      (l₂.1 * (l₁.1 + l₁.2.1) - l₁.1 * (l₂.1 + l₂.2.1),
       l₂.2.2 * (l₁.1 + l₁.2.1) - l₁.2.2 * (l₂.1 + l₂.2.1))
  let M := M₁ ++ M₂
  have ht_equiv : ∀ t : ℝ, (0 ≤ t ∧ ∀ p ∈ M, p.2 ≤ p.1 * t) ↔
      (0 ≤ t ∧ ∃ y : ℝ, ∀ l ∈ L, l.2.2 ≤ l.1 * (t + y) + l.2.1 * y) := by
    intro t
    constructor
    · intro ⟨ht0, hM⟩
      refine ⟨ht0, ?_⟩
      have h_pair : ∀ l₁ ∈ L, 0 < l₁.1 + l₁.2.1 → ∀ l₂ ∈ L, l₂.1 + l₂.2.1 < 0 →
          (l₁.2.2 - l₁.1 * t) / (l₁.1 + l₁.2.1) ≤ (l₂.2.2 - l₂.1 * t) / (l₂.1 + l₂.2.1) := by
        intro l₁ hl₁ hp₁ l₂ hl₂ hp₂
        have hmem : (l₂.1 * (l₁.1 + l₁.2.1) - l₁.1 * (l₂.1 + l₂.2.1),
            l₂.2.2 * (l₁.1 + l₁.2.1) - l₁.2.2 * (l₂.1 + l₂.2.1)) ∈ M := by
          simp only [M, List.mem_append, M₂, List.mem_flatMap, List.mem_map, List.mem_filter,
            decide_eq_true_eq, posL, negL]
          exact Or.inr ⟨l₁, ⟨hl₁, hp₁⟩, l₂, ⟨hl₂, hp₂⟩, rfl⟩
        have hineq := hM _ hmem
        have hneg2 : 0 < -(l₂.1 + l₂.2.1) := neg_pos.mpr hp₂
        have hdiv : l₁.2.2 - l₁.1 * t ≤
            (-(l₂.2.2 - l₂.1 * t) * (l₁.1 + l₁.2.1)) / (-(l₂.1 + l₂.2.1)) := by
          rw [le_div_iff₀ hneg2]
          dsimp only at hineq
          linarith
        rw [div_le_iff₀ hp₁]
        refine hdiv.trans_eq ?_
        have hnz : l₂.1 + l₂.2.1 ≠ 0 := hp₂.ne
        field_simp
      have h_foldl_max : ∀ (xs : List ℝ) (init : ℝ),
          (∀ z, (z = init ∨ z ∈ xs) → z ≤ xs.foldl max init) ∧
            (xs.foldl max init = init ∨ xs.foldl max init ∈ xs) := by
        intro xs
        induction xs with
        | nil => intro init; exact ⟨fun z hz ↦ by rcases hz with rfl | h <;> simp_all, Or.inl rfl⟩
        | cons a as ih =>
          intro init
          obtain ⟨h1, h2⟩ := ih (max init a)
          refine ⟨fun z hz ↦ ?_, ?_⟩
          · rcases hz with hz | hz
            · rw [hz]; exact (le_max_left init a).trans (h1 (max init a) (Or.inl rfl))
            · simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact (le_max_right init z).trans (h1 (max init z) (Or.inl rfl))
              · exact h1 z (Or.inr hz)
          · rcases h2 with h2 | h2
            · rcases max_choice init a with hm | hm
              · exact Or.inl (h2.trans hm)
              · exact Or.inr (by simp [h2.trans hm])
            · exact Or.inr (by simp [h2])
      have h_foldl_min : ∀ (xs : List ℝ) (init : ℝ),
          (∀ z, (z = init ∨ z ∈ xs) → xs.foldl min init ≤ z) ∧
            (xs.foldl min init = init ∨ xs.foldl min init ∈ xs) := by
        intro xs
        induction xs with
        | nil => intro init; exact ⟨fun z hz ↦ by rcases hz with rfl | h <;> simp_all, Or.inl rfl⟩
        | cons a as ih =>
          intro init
          obtain ⟨h1, h2⟩ := ih (min init a)
          refine ⟨fun z hz ↦ ?_, ?_⟩
          · rcases hz with hz | hz
            · rw [hz]; exact (h1 (min init a) (Or.inl rfl)).trans (min_le_left init a)
            · simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact (h1 (min init z) (Or.inl rfl)).trans (min_le_right init z)
              · exact h1 z (Or.inr hz)
          · rcases h2 with h2 | h2
            · rcases min_choice init a with hm | hm
              · exact Or.inl (h2.trans hm)
              · exact Or.inr (by simp [h2.trans hm])
            · exact Or.inr (by simp [h2])
      cases hpos : posL with
      | nil =>
        cases hneg : negL with
        | nil =>
          refine ⟨0, fun l hl ↦ ?_⟩
          have hzero : l.1 + l.2.1 = 0 := by
            rcases lt_trichotomy (l.1 + l.2.1) 0 with hn | hz | hp
            · have : l ∈ negL := by simp [negL, hl, hn]
              rw [hneg] at this; simp at this
            · exact hz
            · have : l ∈ posL := by simp [posL, hl, hp]
              rw [hpos] at this; simp at this
          have hmem : (l.1, l.2.2) ∈ M := by
            simp only [M, List.mem_append, M₁, List.mem_map, List.mem_filter, decide_eq_true_eq,
              zeros]
            exact Or.inl ⟨l, ⟨hl, hzero⟩, rfl⟩
          have hineq := hM _ hmem
          have hxy : l.1 * (t + 0) + l.2.1 * 0 = l.1 * t := by ring
          linarith
        | cons ln lns =>
          let y := (lns.map (fun l ↦ (l.2.2 - l.1 * t) / (l.1 + l.2.1))).foldl min
            ((ln.2.2 - ln.1 * t) / (ln.1 + ln.2.1))
          have hmin := h_foldl_min (lns.map (fun l ↦ (l.2.2 - l.1 * t) / (l.1 + l.2.1)))
            ((ln.2.2 - ln.1 * t) / (ln.1 + ln.2.1))
          refine ⟨y, fun l hl ↦ ?_⟩
          rcases lt_trichotomy (l.1 + l.2.1) 0 with hn | hz | hp
          · have hln : l ∈ ln :: lns := by
              have : l ∈ negL := by simp [negL, hl, hn]
              rwa [hneg] at this
            have hle : y ≤ (l.2.2 - l.1 * t) / (l.1 + l.2.1) := by
              simp only [List.mem_cons] at hln
              rcases hln with rfl | hln
              · exact hmin.1 _ (Or.inl rfl)
              · exact hmin.1 _ (Or.inr (List.mem_map.mpr ⟨l, hln, rfl⟩))
            have hmul : (l.2.2 - l.1 * t) / (l.1 + l.2.1) * (l.1 + l.2.1) ≤ y * (l.1 + l.2.1) :=
              mul_le_mul_of_nonpos_right hle hn.le
            rw [div_mul_cancel₀ _ (ne_of_lt hn)] at hmul
            linarith
          · have hmem : (l.1, l.2.2) ∈ M := by
              simp only [M, List.mem_append, M₁, List.mem_map, List.mem_filter, decide_eq_true_eq,
                zeros]
              exact Or.inl ⟨l, ⟨hl, hz⟩, rfl⟩
            have hineq := hM _ hmem
            have hxy : l.1 * (t + y) + l.2.1 * y = l.1 * t + (l.1 + l.2.1) * y := by ring
            rw [hxy, hz, zero_mul, add_zero]
            exact hineq
          · have : l ∈ posL := by simp [posL, hl, hp]
            rw [hpos] at this; simp at this
      | cons lp lps =>
        let y := (lps.map (fun l ↦ (l.2.2 - l.1 * t) / (l.1 + l.2.1))).foldl max
          ((lp.2.2 - lp.1 * t) / (lp.1 + lp.2.1))
        have hmax := h_foldl_max (lps.map (fun l ↦ (l.2.2 - l.1 * t) / (l.1 + l.2.1)))
          ((lp.2.2 - lp.1 * t) / (lp.1 + lp.2.1))
        refine ⟨y, fun l hl ↦ ?_⟩
        rcases lt_trichotomy (l.1 + l.2.1) 0 with hn | hz | hp
        · have hy_mem : ∃ lp' ∈ lp :: lps, y = (lp'.2.2 - lp'.1 * t) / (lp'.1 + lp'.2.1) := by
            rcases hmax.2 with h2 | h2
            · exact ⟨lp, List.mem_cons_self, h2⟩
            · obtain ⟨lp', hlp', hpeq⟩ := List.mem_map.mp h2
              exact ⟨lp', List.mem_cons_of_mem _ hlp', hpeq.symm⟩
          obtain ⟨lp', hlp', hy_eq⟩ := hy_mem
          have hlp'_pos : lp' ∈ L ∧ 0 < lp'.1 + lp'.2.1 := by
            have : lp' ∈ posL := by rwa [hpos]
            simpa [posL] using this
          have hle : y ≤ (l.2.2 - l.1 * t) / (l.1 + l.2.1) := by
            rw [hy_eq]; exact h_pair lp' hlp'_pos.1 hlp'_pos.2 l hl hn
          have hmul : (l.2.2 - l.1 * t) / (l.1 + l.2.1) * (l.1 + l.2.1) ≤ y * (l.1 + l.2.1) :=
            mul_le_mul_of_nonpos_right hle hn.le
          rw [div_mul_cancel₀ _ (ne_of_lt hn)] at hmul
          linarith
        · have hmem : (l.1, l.2.2) ∈ M := by
            simp only [M, List.mem_append, M₁, List.mem_map, List.mem_filter, decide_eq_true_eq,
              zeros]
            exact Or.inl ⟨l, ⟨hl, hz⟩, rfl⟩
          have hineq := hM _ hmem
          have hxy : l.1 * (t + y) + l.2.1 * y = l.1 * t + (l.1 + l.2.1) * y := by ring
          rw [hxy, hz, zero_mul, add_zero]
          exact hineq
        · have hlp : l ∈ lp :: lps := by
            have : l ∈ posL := by simp [posL, hl, hp]
            rwa [hpos] at this
          have hle : (l.2.2 - l.1 * t) / (l.1 + l.2.1) ≤ y := by
            simp only [List.mem_cons] at hlp
            rcases hlp with rfl | hlp
            · exact hmax.1 _ (Or.inl rfl)
            · exact hmax.1 _ (Or.inr (List.mem_map.mpr ⟨l, hlp, rfl⟩))
          have hmul : ((l.2.2 - l.1 * t) / (l.1 + l.2.1)) * (l.1 + l.2.1) ≤ y * (l.1 + l.2.1) :=
            mul_le_mul_of_nonneg_right hle hp.le
          rw [div_mul_cancel₀ _ (ne_of_gt hp)] at hmul
          linarith
    · intro ⟨ht0, y, hy⟩
      refine ⟨ht0, fun p hp ↦ ?_⟩
      simp only [M, List.mem_append, M₁, M₂, List.mem_map, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq, zeros, posL, negL] at hp
      rcases hp with ⟨l, ⟨hl, hz⟩, rfl⟩ | ⟨l₁, ⟨hl₁, hp₁⟩, l₂, ⟨hl₂, hp₂⟩, rfl⟩
      · have h := hy l hl
        have hxy : l.1 * (t + y) + l.2.1 * y = l.1 * t + (l.1 + l.2.1) * y := by ring
        rw [hxy, hz, zero_mul, add_zero] at h
        exact h
      · have h1 := hy l₁ hl₁
        have h2 := hy l₂ hl₂
        nlinarith
  obtain ⟨x₁, y₁, hy₁x₁, hL₁⟩ := hne
  have ht₁ : 0 ≤ x₁ - y₁ ∧ ∀ p ∈ M, p.2 ≤ p.1 * (x₁ - y₁) :=
    (ht_equiv (x₁ - y₁)).mpr ⟨sub_nonneg.mpr hy₁x₁, y₁, fun l hl ↦ by
      simpa [sub_add_cancel] using hL₁ l hl⟩
  obtain ⟨t₀, ht₀, ht₀_min⟩ := exists_min_halfline_system M ⟨x₁ - y₁, ht₁⟩
  obtain ⟨ht₀0, y₀, hy₀⟩ := (ht_equiv t₀).mp ht₀
  refine ⟨t₀ + y₀, y₀, ⟨by linarith, hy₀⟩, fun x y ⟨hyx, hL⟩ ↦ ?_⟩
  have ht : 0 ≤ x - y ∧ ∀ p ∈ M, p.2 ≤ p.1 * (x - y) :=
    (ht_equiv (x - y)).mpr ⟨sub_nonneg.mpr hyx, y, fun l hl ↦ by
      simpa [sub_add_cancel] using hL l hl⟩
  have hle := ht₀_min (x - y) ht
  linarith

omit [Fintype S] [Nonempty S] in
/-- Linear-regime specification for `clampBound (ℓ s) (u s)` in `(x, y)` coordinates. -/
private def inRegime [DecidableEq S] (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (s : S) (r : Fin 3) (x y : ℝ) : Prop :=
  let z := if s ∈ FStar then x else y
  match r with
  | 0 => ∃ a : ℝ, ℓ s = (a : WithBot ℝ) ∧ z ≤ w s * a
  | 1 => botLe (scaleBot (w s) (ℓ s)) z ∧ leTop z (scaleTop (w s) (u s))
  | 2 => ∃ b : ℝ, u s = (b : WithTop ℝ) ∧ w s * b ≤ z

omit [Fintype S] [Nonempty S] in
private noncomputable def regimeCoeff [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (s : S) (r : Fin 3) : ℝ × ℝ × ℝ :=
  match r with
  | 0 => (0, 0, match ℓ s with | ⊥ => 0 | (a : ℝ) => a)
  | 1 => if s ∈ FStar then ((w s)⁻¹, 0, 0) else (0, (w s)⁻¹, 0)
  | 2 => (0, 0, match u s with | ⊤ => 0 | (b : ℝ) => b)

omit [Fintype S] [Nonempty S] in
private lemma clampBound_eq_regimeCoeff [DecidableEq S] {FStar : Finset S} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hw : ∀ s, 0 < w s)
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) {s : S} {r : Fin 3} {x y : ℝ}
    (hr : inRegime FStar w ℓ u s r x y) :
    let c := regimeCoeff FStar w ℓ u s r
    canonDev FStar w ℓ u (x - y) y s = c.1 * x + c.2.1 * y + c.2.2 := by
  have hsub : (x - y) + y = x := by ring
  fin_cases r
  · obtain ⟨a, ha, hza⟩ := hr
    have hle : (if s ∈ FStar then x else y) / w s ≤ a := (div_le_iff₀ (hw s)).mpr
      (by simpa [mul_comm] using hza)
    have hcanon : canonDev FStar w ℓ u (x - y) y s = a := by
      rw [canonDev_def, hsub]
      split_ifs with hs
      · simp only [hs, ↓reduceIte] at hle
        exact le_antisymm
          (clampBound_le_of_inBound_of_le (⟨by simp [ha], by
            have := hlu s; rw [ha] at this
            cases hu : u s with
            | top => simp
            | coe b => rw [hu] at this; simpa using this⟩) hle)
          (by rw [ha]; cases u s <;> simp)
      · simp only [hs, ↓reduceIte] at hle
        exact le_antisymm
          (clampBound_le_of_inBound_of_le (⟨by simp [ha], by
            have := hlu s; rw [ha] at this
            cases hu : u s with
            | top => simp
            | coe b => rw [hu] at this; simpa using this⟩) hle)
          (by rw [ha]; cases u s <;> simp)
    rw [hcanon]
    simp [regimeCoeff, ha]
  · obtain ⟨hl, hu⟩ := hr
    have hl' : botLe (ℓ s) ((if s ∈ FStar then x else y) / w s) :=
      (botLe_scaleBot_iff (hw s)).mp hl
    have hu' : leTop ((if s ∈ FStar then x else y) / w s) (u s) :=
      (leTop_scaleTop_iff (hw s)).mp hu
    have hcanon : canonDev FStar w ℓ u (x - y) y s = (if s ∈ FStar then x else y) / w s := by
      rw [canonDev_def, hsub]
      by_cases hs : s ∈ FStar <;>
        simp only [hs, ↓reduceIte] at hl' hu' ⊢ <;>
        exact clampBound_eq_self_of_inBound ⟨hl', hu'⟩
    rw [hcanon]
    by_cases hs : s ∈ FStar <;> simp [regimeCoeff, hs, div_eq_mul_inv, mul_comm]
  · obtain ⟨b, hb, hzb⟩ := hr
    have hle : b ≤ (if s ∈ FStar then x else y) / w s := (le_div_iff₀ (hw s)).mpr
      (by simpa [mul_comm] using hzb)
    have hcanon : canonDev FStar w ℓ u (x - y) y s = b := by
      rw [canonDev_def, hsub]
      have hin : inBound (ℓ s) (u s) b := by
        refine ⟨?_, by simp [hb]⟩
        have := hlu s; rw [hb] at this
        cases hl : ℓ s with
        | bot => simp
        | coe a => rw [hl] at this; simpa using this
      exact le_antisymm
        (by rw [hb]; cases hl : ℓ s with
          | bot => simp
          | coe a =>
            have := hlu s; rw [hb, hl] at this
            exact max_le (by simpa using this) (min_le_right _ _))
        (le_clampBound_of_inBound_of_le hin (by split_ifs <;> simp_all))
    rw [hcanon]
    simp [regimeCoeff, hb]

omit [Fintype S] [Nonempty S] in
private lemma exists_regime_of_coords [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (x y : ℝ) :
    ∃ σ : S → Fin 3, ∀ s, inRegime FStar w ℓ u s (σ s) x y := by
  have h1 : ∀ s : S, ∃ r : Fin 3, inRegime FStar w ℓ u s r x y := by
    intro s
    let z := if s ∈ FStar then x else y
    by_cases hl : botLe (scaleBot (w s) (ℓ s)) z
    · by_cases hu : leTop z (scaleTop (w s) (u s))
      · exact ⟨1, hl, hu⟩
      · cases hu_eq : u s with
        | top => simp [hu_eq] at hu
        | coe b =>
          simp only [hu_eq, scaleTop_coe, leTop_coe, not_le] at hu
          exact ⟨2, b, hu_eq, hu.le⟩
    · cases hl_eq : ℓ s with
      | bot => simp [hl_eq] at hl
      | coe a =>
        simp only [hl_eq, scaleBot_coe, botLe_coe, not_le] at hl
        exact ⟨0, a, hl_eq, hl.le⟩
  exact ⟨fun s ↦ Classical.choose (h1 s), fun s ↦ Classical.choose_spec (h1 s)⟩

omit [Fintype S] [Nonempty S] in
private lemma setCost_sub_canonDev_of_regime [DecidableEq S] {FStar : Finset S} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hw : ∀ s, 0 < w s)
    (hlu : ∀ s, botLeTop (ℓ s) (u s)) {σ : S → Fin 3} {x y : ℝ}
    (hreg : ∀ s, inRegime FStar w ℓ u s (σ s) x y) (F : Finset S) :
    setCost (canonDev FStar w ℓ u (x - y) y) FStar -
        setCost (canonDev FStar w ℓ u (x - y) y) F =
      (((FStar \ F).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).1) -
        ((F \ FStar).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).1)) * x +
      (((FStar \ F).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.1) -
        ((F \ FStar).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.1)) * y +
      (((FStar \ F).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.2) -
        ((F \ FStar).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.2)) := by
  rw [setCost_sub_setCost (canonDev FStar w ℓ u (x - y) y) FStar F]
  have hsum : ∀ X : Finset S,
      setCost (canonDev FStar w ℓ u (x - y) y) X =
        (X.sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).1) * x +
        (X.sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.1) * y +
        (X.sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.2) := by
    intro X
    simp only [setCost_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact clampBound_eq_regimeCoeff hw hlu (hreg s)
  rw [hsum (FStar \ F), hsum (F \ FStar)]
  ring

/-- Whenever a finite inverse optimization problem is feasible, there exists an optimal
deviation vector of the canonical form `canonDev`. -/
theorem exists_isMultiOptimalDeviation_of_feasible
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hw : ∀ s, 0 < w s) (hfeas : IsMultiFeasibleProblem ℱ FStar c ℓ u) :
    ∃ p, IsMultiOptimalDeviation ℱ FStar c w ℓ u p := by
  classical
  obtain ⟨p₀, hp₀⟩ := hfeas
  have hlu : ∀ s, botLeTop (ℓ s) (u s) := fun s ↦ botLeTop_of_inBound (hp₀.2 s)
  let rhs (F : Finset S) : ℝ :=
    sSup { r : ℝ | ∃ j : J, r = setCost (c j) FStar - setCost (c j) F }
  have hrhs_bdd : ∀ F ∈ ℱ,
      BddAbove { r : ℝ | ∃ j : J, r = setCost (c j) FStar - setCost (c j) F } := by
    intro F hF
    refine ⟨setCost p₀ FStar - setCost p₀ F, ?_⟩
    rintro r ⟨j, rfl⟩
    have hj := (hp₀.1 j).2 F hF
    simp only [setCost_sub] at hj
    linarith
  have hrhs_iff : ∀ (q : S → ℝ),
      ((∀ j : J, IsOptimalMember ℱ FStar (fun s ↦ c j s - q s)) ↔
        (IsEmpty J ∨ (FStar ∈ ℱ ∧ ∀ F ∈ ℱ, rhs F ≤ setCost q FStar - setCost q F))) := by
    intro q
    by_cases hJ : Nonempty J
    · obtain ⟨j₀⟩ := hJ
      constructor
      · intro hq
        refine Or.inr ⟨(hq j₀).1, fun F hF ↦ ?_⟩
        refine csSup_le ⟨_, j₀, rfl⟩ ?_
        rintro r ⟨j, rfl⟩
        have hj := (hq j).2 F hF
        simp only [setCost_sub] at hj
        linarith
      · rintro (hE | ⟨hFs, hq⟩)
        · exact (hE.false j₀).elim
        · intro j
          refine ⟨hFs, fun F hF ↦ ?_⟩
          have h1 : setCost (c j) FStar - setCost (c j) F ≤ rhs F :=
            le_csSup (hrhs_bdd F hF) ⟨j, rfl⟩
          have h2 := hq F hF
          simp only [setCost_sub]
          linarith
    · rw [not_nonempty_iff] at hJ
      simp [hJ]
  let elemBounds (σ : S → Fin 3) (s : S) : List (ℝ × ℝ × ℝ) :=
    let za : ℝ := if s ∈ FStar then 1 else 0
    let zb : ℝ := if s ∈ FStar then 0 else 1
    let gBounds : List (ℝ × ℝ × ℝ) :=
      (match ℓ s with | ⊥ => [] | (a : ℝ) => [((1 : ℝ), (0 : ℝ), w s * a)]) ++
      (match u s with | ⊤ => [] | (b : ℝ) => [((0 : ℝ), (-1 : ℝ), -(w s * b))])
    let rBounds : List (ℝ × ℝ × ℝ) :=
      match σ s with
      | 0 => match ℓ s with | ⊥ => [(0, 0, 1)] | (a : ℝ) => [(-za, -zb, -(w s * a))]
      | 1 => (match ℓ s with | ⊥ => [] | (a : ℝ) => [(za, zb, w s * a)]) ++
          (match u s with | ⊤ => [] | (b : ℝ) => [(-za, -zb, -(w s * b))])
      | 2 => match u s with | ⊤ => [(0, 0, 1)] | (b : ℝ) => [(za, zb, w s * b)]
    gBounds ++ rBounds
  let regList (σ : S → Fin 3) : List (ℝ × ℝ × ℝ) :=
    Finset.univ.toList.flatMap (elemBounds σ) ++
    (if Nonempty J then
      (Finset.univ.filter (fun F : Finset S ↦ F ∈ ℱ)).toList.map fun F ↦
        let cA := (FStar \ F).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).1
        let cB := (FStar \ F).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.1
        let cC := (FStar \ F).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.2
        let dA := (F \ FStar).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).1
        let dB := (F \ FStar).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.1
        let dC := (F \ FStar).sum fun s ↦ (regimeCoeff FStar w ℓ u s (σ s)).2.2
        (cA - dA, cB - dB, rhs F - (cC - dC))
    else [])
  have hreg_iff : ∀ (σ : S → Fin 3) (x y : ℝ),
      (y ≤ x ∧ ∀ l ∈ regList σ, l.2.2 ≤ l.1 * x + l.2.1 * y) ↔
        (y ≤ x ∧
          (∀ s, botLe (scaleBot (w s) (ℓ s)) x ∧ leTop y (scaleTop (w s) (u s))) ∧
          (∀ s, inRegime FStar w ℓ u s (σ s) x y) ∧
          (IsEmpty J ∨ ∀ F ∈ ℱ, rhs F ≤
            setCost (canonDev FStar w ℓ u (x - y) y) FStar -
            setCost (canonDev FStar w ℓ u (x - y) y) F)) := by
    intro σ x y
    have h1 : (∀ l ∈ Finset.univ.toList.flatMap (elemBounds σ),
        l.2.2 ≤ l.1 * x + l.2.1 * y) ↔
          ((∀ s, botLe (scaleBot (w s) (ℓ s)) x ∧ leTop y (scaleTop (w s) (u s))) ∧
           ∀ s, inRegime FStar w ℓ u s (σ s) x y) := by
      simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        forall_exists_index]
      constructor
      · intro H
        refine ⟨fun s ↦ ⟨?_, ?_⟩, fun s ↦ ?_⟩
        · cases hl : ℓ s with
          | bot => simp
          | coe a =>
            have hmem : ((1 : ℝ), (0 : ℝ), w s * a) ∈ elemBounds σ s := by
              simp [elemBounds, hl]
            have := H _ s hmem
            simp; linarith
        · cases hu : u s with
          | top => simp
          | coe b =>
            have hmem : ((0 : ℝ), (-1 : ℝ), -(w s * b)) ∈ elemBounds σ s := by
              simp [elemBounds, hu]
            have := H _ s hmem
            simp; linarith
        · have Hs : ∀ l ∈ elemBounds σ s, l.2.2 ≤ l.1 * x + l.2.1 * y := fun l hl ↦ H l s hl
          let za : ℝ := if s ∈ FStar then 1 else 0
          let zb : ℝ := if s ∈ FStar then 0 else 1
          obtain ⟨r, hσ⟩ : ∃ r, σ s = r := ⟨σ s, rfl⟩
          fin_cases r <;> simp only [inRegime, hσ]
          · cases hl : ℓ s with
            | bot =>
              exfalso
              have := Hs (0, 0, 1) (by simp [elemBounds, hσ, hl])
              linarith
            | coe a =>
              refine ⟨a, rfl, ?_⟩
              have := Hs (-za, -zb, -(w s * a)) (by simp [elemBounds, hσ, hl, za, zb])
              by_cases hs : s ∈ FStar <;> simp [hs, za, zb] at this ⊢ <;> linarith
          · refine ⟨?_, ?_⟩
            · cases hl : ℓ s with
              | bot => simp
              | coe a =>
                have := Hs (za, zb, w s * a) (by simp [elemBounds, hσ, hl, za, zb])
                by_cases hs : s ∈ FStar <;> simp [hs, za, zb] at this ⊢ <;> linarith
            · cases hu : u s with
              | top => simp
              | coe b =>
                have := Hs (-za, -zb, -(w s * b)) (by simp [elemBounds, hσ, hu, za, zb])
                by_cases hs : s ∈ FStar <;> simp [hs, za, zb] at this ⊢ <;> linarith
          · cases hu : u s with
            | top =>
              exfalso
              have := Hs (0, 0, 1) (by simp [elemBounds, hσ, hu])
              linarith
            | coe b =>
              refine ⟨b, rfl, ?_⟩
              have := Hs (za, zb, w s * b) (by simp [elemBounds, hσ, hu, za, zb])
              by_cases hs : s ∈ FStar <;> simp [hs, za, zb] at this ⊢ <;> linarith
      · intro ⟨Hg, Hr⟩ l s hl
        simp only [elemBounds, List.mem_append] at hl
        rcases hl with (hl | hl) | hl
        · cases hla : ℓ s with
          | bot => simp [hla] at hl
          | coe a =>
            simp only [hla, List.mem_singleton] at hl; rcases hl with rfl
            have hga := (Hg s).1; rw [hla] at hga; simp at hga; linarith
        · cases hua : u s with
          | top => simp [hua] at hl
          | coe b =>
            simp only [hua, List.mem_singleton] at hl; rcases hl with rfl
            have hgb := (Hg s).2; rw [hua] at hgb; simp at hgb; linarith
        · have Hs := Hr s
          obtain ⟨r, hσ⟩ : ∃ r, σ s = r := ⟨σ s, rfl⟩
          fin_cases r <;> simp only [hσ] at Hs hl
          · obtain ⟨a, ha, hza⟩ := Hs
            simp only [ha, List.mem_singleton] at hl; rcases hl with rfl
            by_cases hs : s ∈ FStar <;> simp [hs] at hza ⊢ <;> linarith
          · obtain ⟨hlb, hub⟩ := Hs
            simp only [List.mem_append] at hl
            rcases hl with hl | hl
            · cases hla : ℓ s with
              | bot => simp [hla] at hl
              | coe a =>
                simp only [hla, List.mem_singleton] at hl; rcases hl with rfl
                rw [hla] at hlb
                by_cases hs : s ∈ FStar <;> simp [hs] at hlb ⊢ <;> linarith
            · cases hua : u s with
              | top => simp [hua] at hl
              | coe b =>
                simp only [hua, List.mem_singleton] at hl; rcases hl with rfl
                rw [hua] at hub
                by_cases hs : s ∈ FStar <;> simp [hs] at hub ⊢ <;> linarith
          · obtain ⟨b, hb, hzb⟩ := Hs
            simp only [hb, List.mem_singleton] at hl; rcases hl with rfl
            by_cases hs : s ∈ FStar <;> simp [hs] at hzb ⊢ <;> linarith
    constructor
    · intro ⟨hyx, H⟩
      simp only [regList, List.mem_append] at H
      obtain ⟨hgb, hreg⟩ := h1.mp fun l hl ↦ H l (Or.inl hl)
      refine ⟨hyx, hgb, hreg, ?_⟩
      by_cases hJ : Nonempty J
      · right
        intro F hF
        have hmem : F ∈ (Finset.univ.filter (fun F : Finset S ↦ F ∈ ℱ)).toList := by simp [hF]
        have hL := H _ (Or.inr (by simp only [hJ, ↓reduceIte, List.mem_map]; exact ⟨F, hmem, rfl⟩))
        dsimp only at hL
        rw [setCost_sub_canonDev_of_regime hw hlu hreg F]
        linarith
      · exact Or.inl (not_nonempty_iff.mp hJ)
    · intro ⟨hyx, hgb, hreg, hrhs⟩
      refine ⟨hyx, fun l hl ↦ ?_⟩
      simp only [regList, List.mem_append] at hl
      rcases hl with hl | hl
      · exact h1.mpr ⟨hgb, hreg⟩ l hl
      · by_cases hJ : Nonempty J
        · simp only [hJ, ↓reduceIte, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and] at hl
          obtain ⟨F, hF, rfl⟩ := hl
          rcases hrhs with hE | hR
          · obtain ⟨j₀⟩ := hJ; exact (hE.false j₀).elim
          · have hRF := hR F hF
            rw [setCost_sub_canonDev_of_regime hw hlu hreg F] at hRF
            dsimp only
            linarith
        · simp [hJ] at hl
  have h_feasible_of_reg : ∀ (σ : S → Fin 3) (x y : ℝ),
      (y ≤ x ∧ ∀ l ∈ regList σ, l.2.2 ≤ l.1 * x + l.2.1 * y) →
        IsMultiFeasibleDeviation ℱ FStar c ℓ u (canonDev FStar w ℓ u (x - y) y) := by
    intro σ x y H
    obtain ⟨_, _, _, hrhs⟩ := (hreg_iff σ x y).mp H
    refine ⟨(hrhs_iff _).mpr ?_, fun s ↦ inBound_canonDev FStar w hlu (x - y) y s⟩
    rcases hrhs with hE | hR
    · exact Or.inl hE
    · by_cases hJ : Nonempty J
      · obtain ⟨j₀⟩ := hJ
        exact Or.inr ⟨(hp₀.1 j₀).1, hR⟩
      · exact Or.inl (not_nonempty_iff.mp hJ)
  have h_global_of_feasible : ∀ q : S → ℝ, IsMultiFeasibleDeviation ℱ FStar c ℓ u q →
      let yq := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * q s)
      let xq := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * q s)
      ∀ s, botLe (scaleBot (w s) (ℓ s)) xq ∧ leTop yq (scaleTop (w s) (u s)) := by
    intro q hq yq xq s
    have hb := hq.2 s
    have hinf : yq ≤ w s * q s := Finset.inf'_le (fun z ↦ w z * q z) (Finset.mem_univ s)
    have hsup : w s * q s ≤ xq := Finset.le_sup' (fun z ↦ w z * q z) (Finset.mem_univ s)
    refine ⟨?_, ?_⟩
    · rw [botLe_scaleBot_iff (hw s)]
      exact hb.1.trans_le ((le_div_iff₀ (hw s)).mpr (by simpa [mul_comm] using hsup))
    · rw [leTop_scaleTop_iff (hw s)]
      exact hb.2.le_trans ((div_le_iff₀ (hw s)).mpr (by simpa [mul_comm] using hinf))
  let nonemptyRegs : Finset (S → Fin 3) :=
    Finset.univ.filter fun σ ↦ ∃ x y : ℝ, y ≤ x ∧ ∀ l ∈ regList σ, l.2.2 ≤ l.1 * x + l.2.1 * y
  have hne_regs : nonemptyRegs.Nonempty := by
    let y₀ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p₀ s)
    let x₀ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p₀ s)
    have hyx₀ : y₀ ≤ x₀ := by
      obtain ⟨s, hs⟩ := Finset.univ_nonempty (α := S)
      exact (Finset.inf'_le (fun z ↦ w z * p₀ z) hs).trans (Finset.le_sup' (fun z ↦ w z * p₀ z) hs)
    have hcanon0 := isMultiFeasibleDeviation_canonDev_of_feasible hw hp₀
    have hfeas0 : IsMultiFeasibleDeviation ℱ FStar c ℓ u
        (canonDev FStar w ℓ u (x₀ - y₀) y₀) := hcanon0.1
    obtain ⟨σ₀, hσ₀⟩ := exists_regime_of_coords FStar w ℓ u x₀ y₀
    have hreg0 : y₀ ≤ x₀ ∧ ∀ l ∈ regList σ₀, l.2.2 ≤ l.1 * x₀ + l.2.1 * y₀ := by
      refine (hreg_iff σ₀ x₀ y₀).mpr ⟨hyx₀, h_global_of_feasible p₀ hp₀, hσ₀, ?_⟩
      rcases (hrhs_iff (canonDev FStar w ℓ u (x₀ - y₀) y₀)).mp hfeas0.1 with hE | ⟨_, hR⟩
      · exact Or.inl hE
      · exact Or.inr hR
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, y₀, hreg0⟩⟩
  let minPair (σ : S → Fin 3) : ℝ × ℝ :=
    if h : ∃ x y : ℝ, y ≤ x ∧ ∀ l ∈ regList σ, l.2.2 ≤ l.1 * x + l.2.1 * y then
      let hEx := exists_min_sub_of_linear_system (regList σ) h
      (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx))
    else (0, 0)
  have hminPair_spec : ∀ σ ∈ nonemptyRegs,
      (minPair σ).2 ≤ (minPair σ).1 ∧
        (∀ l ∈ regList σ, l.2.2 ≤ l.1 * (minPair σ).1 + l.2.1 * (minPair σ).2) ∧
        ∀ x y : ℝ, (y ≤ x ∧ ∀ l ∈ regList σ, l.2.2 ≤ l.1 * x + l.2.1 * y) →
          (minPair σ).1 - (minPair σ).2 ≤ x - y := by
    intro σ hσ
    have h : ∃ x y : ℝ, y ≤ x ∧ ∀ l ∈ regList σ, l.2.2 ≤ l.1 * x + l.2.1 * y :=
      (Finset.mem_filter.mp hσ).2
    have h12 := Classical.choose_spec
      (Classical.choose_spec (exists_min_sub_of_linear_system (regList σ) h))
    simp only [minPair, h, ↓reduceDIte]
    exact ⟨h12.1.1, h12.1.2, h12.2⟩
  obtain ⟨σStar, hσStar, hσStar_min⟩ := Finset.exists_min_image nonemptyRegs
    (fun σ ↦ (minPair σ).1 - (minPair σ).2) hne_regs
  let xStar := (minPair σStar).1
  let yStar := (minPair σStar).2
  have hStarSpec := hminPair_spec σStar hσStar
  let pStar := canonDev FStar w ℓ u (xStar - yStar) yStar
  refine ⟨pStar, h_feasible_of_reg σStar xStar yStar ⟨hStarSpec.1, hStarSpec.2.1⟩, fun q hq ↦ ?_⟩
  let yq := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * q s)
  let xq := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * q s)
  have hyxq : yq ≤ xq := by
    obtain ⟨s, hs⟩ := Finset.univ_nonempty (α := S)
    exact (Finset.inf'_le (fun z ↦ w z * q z) hs).trans (Finset.le_sup' (fun z ↦ w z * q z) hs)
  have hcq := isMultiFeasibleDeviation_canonDev_of_feasible hw hq
  obtain ⟨σq, hσq⟩ := exists_regime_of_coords FStar w ℓ u xq yq
  have hregq : yq ≤ xq ∧ ∀ l ∈ regList σq, l.2.2 ≤ l.1 * xq + l.2.1 * yq := by
    refine (hreg_iff σq xq yq).mpr ⟨hyxq, h_global_of_feasible q hq, hσq, ?_⟩
    rcases (hrhs_iff (canonDev FStar w ℓ u (xq - yq) yq)).mp hcq.1.1 with hE | ⟨_, hR⟩
    · exact Or.inl hE
    · exact Or.inr hR
  have hσq_mem : σq ∈ nonemptyRegs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, xq, yq, hregq⟩
  obtain ⟨hyxStar, hgbStar, _, _⟩ := (hreg_iff σStar xStar yStar).mp ⟨hStarSpec.1, hStarSpec.2.1⟩
  have h1 : weightedSpan w pStar ≤ xStar - yStar := by
    refine weightedSpan_le_of_bounds (fun s ↦ ?_) (fun s ↦ ?_)
    · rw [← div_le_iff₀' (hw s)]
      have hsub : (xStar - yStar) + yStar = xStar := by ring
      have h_le : yStar / w s ≤
          if s ∈ FStar then (xStar - yStar + yStar) / w s else yStar / w s := by
        split_ifs
        · rw [hsub]; exact div_le_div_of_nonneg_right hyxStar (hw s).le
        · exact le_rfl
      have h_le_top : leTop (yStar / w s) (u s) := (leTop_scaleTop_iff (hw s)).mp (hgbStar s).2
      refine (le_clampBound_of_leTop (l := ℓ s) h_le_top).trans ?_
      dsimp only [pStar]
      rw [canonDev_def]
      exact clampBound_mono (ℓ s) (u s) h_le
    · rw [← le_div_iff₀' (hw s)]
      have hsub : (xStar - yStar) + yStar = xStar := by ring
      have h_le :
          (if s ∈ FStar then (xStar - yStar + yStar) / w s else yStar / w s) ≤ xStar / w s := by
        split_ifs
        · rw [hsub]
        · exact div_le_div_of_nonneg_right hyxStar (hw s).le
      have h_bot_le : botLe (ℓ s) (xStar / w s) := (botLe_scaleBot_iff (hw s)).mp (hgbStar s).1
      refine le_trans ?_ (clampBound_le_of_botLe (u := u s) h_bot_le)
      dsimp only [pStar]
      rw [canonDev_def]
      exact clampBound_mono (ℓ s) (u s) h_le
  have h2 : xStar - yStar ≤ (minPair σq).1 - (minPair σq).2 := hσStar_min σq hσq_mem
  have h3 : (minPair σq).1 - (minPair σq).2 ≤ xq - yq :=
    (hminPair_spec σq hσq_mem).2.2 xq yq hregq
  have h4 : xq - yq = weightedSpan w q := by rw [weightedSpan_def]
  linarith

/-- Whenever a finite single-cost inverse optimization problem is feasible, there exists an
optimal deviation vector. -/
theorem exists_isOptimalDeviation_of_feasible
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hw : ∀ s, 0 < w s) (hfeas : IsFeasibleProblem ℱ FStar c ℓ u) :
    ∃ p, IsOptimalDeviation ℱ FStar c w ℓ u p := by
  classical
  have hmulti : IsMultiFeasibleProblem ℱ FStar (fun (_ : Unit) ↦ c) ℓ u := by
    obtain ⟨p, hp⟩ := hfeas
    exact ⟨p, isFeasibleDeviation_iff_isMultiFeasibleDeviation.mp hp⟩
  obtain ⟨p, hp⟩ := exists_isMultiOptimalDeviation_of_feasible hw hmulti
  exact ⟨p, isOptimalDeviation_iff_isMultiOptimalDeviation.mpr hp⟩

/-- For any feasible multi-cost inverse optimization problem with positive weights, there exist
`δ, Δ : ℝ` such that `canonDev FStar w ℓ u δ Δ` is multi-cost optimal, attains minimum `Δ` and
maximum `δ + Δ` weighted coordinates, and satisfies `Δ ≤ min_s w(s) u(s)` and
`max_s w(s) ℓ(s) ≤ δ + Δ`. -/
theorem cor_inv_min_cost_span_opt_dev_vector_multi [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hw : ∀ s, 0 < w s) (hfeas : IsMultiFeasibleProblem ℱ FStar c ℓ u) :
    ∃ δ Δ : ℝ,
      IsMultiOptimalDeviation ℱ FStar c w ℓ u (canonDev FStar w ℓ u δ Δ) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) = Δ ∧
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) = δ + Δ ∧
      (Δ : WithTop ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty (fun s ↦ scaleTop (w s) (u s)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ scaleBot (w s) (ℓ s)) ≤
        ((δ + Δ : ℝ) : WithBot ℝ) := by
  obtain ⟨p, hp⟩ := exists_isMultiOptimalDeviation_of_feasible hw hfeas
  let Δ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s)
  let δ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) - Δ
  obtain ⟨hcanon_feas, hbounds, _⟩ := isMultiFeasibleDeviation_canonDev_of_feasible hw hp.1
  have hopt : IsMultiOptimalDeviation ℱ FStar c w ℓ u (canonDev FStar w ℓ u δ Δ) :=
    lem_inv_min_cost_span_deltas_multi hw hp
  have hspan_eq : weightedSpan w (canonDev FStar w ℓ u δ Δ) = δ :=
    le_antisymm (weightedSpan_le_of_bounds (fun s ↦ (hbounds s).1) (fun s ↦ (hbounds s).2) |>.trans
      (by ring_nf; exact le_rfl)) (by
      have hle := hp.2 (canonDev FStar w ℓ u δ Δ) hcanon_feas
      rw [weightedSpan_def] at hle
      dsimp [δ, Δ]
      linarith)
  have h_inf : Finset.univ.inf' Finset.univ_nonempty
      (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) = Δ := by
    have hge : Δ ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) :=
      Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ (hbounds s).1
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) ≤ δ + Δ :=
      Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ (hbounds s).2
    rw [weightedSpan_def] at hspan_eq
    linarith
  have h_sup : Finset.univ.sup' Finset.univ_nonempty
      (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) = δ + Δ := by
    rw [weightedSpan_def, h_inf] at hspan_eq
    linarith
  have h_top : (Δ : WithTop ℝ) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ scaleTop (w s) (u s)) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
    have h1 : Δ ≤ w s * canonDev FStar w ℓ u δ Δ s := (hbounds s).1
    have h2 : leTop (canonDev FStar w ℓ u δ Δ s) (u s) := (hcanon_feas.2 s).2
    have h3 : leTop (Δ / w s) (u s) := h2.le_trans ((div_le_iff₀ (hw s)).mpr
      (by simpa [mul_comm] using h1))
    exact (leTop_scaleTop_iff (hw s)).mpr h3
  have h_bot : Finset.univ.sup' Finset.univ_nonempty (fun s ↦ scaleBot (w s) (ℓ s)) ≤
      ((δ + Δ : ℝ) : WithBot ℝ) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    have h1 : w s * canonDev FStar w ℓ u δ Δ s ≤ δ + Δ := (hbounds s).2
    have h2 : botLe (ℓ s) (canonDev FStar w ℓ u δ Δ s) := (hcanon_feas.2 s).1
    have h3 : botLe (ℓ s) ((δ + Δ) / w s) := h2.trans_le ((le_div_iff₀ (hw s)).mpr
      (by simpa [mul_comm] using h1))
    exact (botLe_scaleBot_iff (hw s)).mpr h3
  exact ⟨δ, Δ, hopt, h_inf, h_sup, h_top, h_bot⟩

/-- For any feasible single-cost inverse optimization problem with positive weights, there exist
`δ, Δ : ℝ` such that `canonDev FStar w ℓ u δ Δ` is optimal, attains minimum `Δ` and maximum
`δ + Δ` weighted coordinates, and satisfies `Δ ≤ min_s w(s) u(s)` and `max_s w(s) ℓ(s) ≤ δ + Δ`. -/
theorem cor_inv_min_cost_span_opt_dev_vector [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hw : ∀ s, 0 < w s) (hfeas : IsFeasibleProblem ℱ FStar c ℓ u) :
    ∃ δ Δ : ℝ,
      IsOptimalDeviation ℱ FStar c w ℓ u (canonDev FStar w ℓ u δ Δ) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) = Δ ∧
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * canonDev FStar w ℓ u δ Δ s) = δ + Δ ∧
      (Δ : WithTop ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty (fun s ↦ scaleTop (w s) (u s)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ scaleBot (w s) (ℓ s)) ≤
        ((δ + Δ : ℝ) : WithBot ℝ) := by
  have hmulti : IsMultiFeasibleProblem ℱ FStar (fun (_ : Unit) ↦ c) ℓ u := by
    obtain ⟨p, hp⟩ := hfeas
    exact ⟨p, isFeasibleDeviation_iff_isMultiFeasibleDeviation.mp hp⟩
  obtain ⟨δ, Δ, hopt, h1, h2, h3, h4⟩ :=
    cor_inv_min_cost_span_opt_dev_vector_multi hw hmulti
  exact ⟨δ, Δ, isOptimalDeviation_iff_isMultiOptimalDeviation.mpr hopt, h1, h2, h3, h4⟩

end CanonicalVectors

end Papers.arxiv_2302_13414
