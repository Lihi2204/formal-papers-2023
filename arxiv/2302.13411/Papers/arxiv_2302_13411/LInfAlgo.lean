module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena,
   and Kitti Varga, "Newton-type algorithms for inverse optimization I: weighted bottleneck Hamming
   distance and $\ell_\infty$-norm objectives", arXiv:2302.13411 (v1),
   https://arxiv.org/abs/2302.13411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13411.LInf
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted $\ell_\infty$-Norm Objective: Newton-Type Algorithm and Multiple Costs

Complete formalization of Sections 3.3 and 3.4 of Bérczi, Mendoza-Cadena, and Varga
(`arXiv:2302.13411`), covering Algorithm 2 (`algo:inv_min_cost_infinity`), its step invariants
(Lemmas 9, 10, 11), its exact correctness and `O(n · ‖w‖₋₁)` pseudo-polynomial oracle-call
complexity bound (Theorem 12), the strongly polynomial unit-weight specialization (`w ≡ 1`), and
the multiple-cost extension with `O(k · n · ‖w‖₋₁)` oracle calls (Corollary 13).

In Algorithm 2, the paper's line 535 writes `d_i > w(s) · ℓ(s)` where the intended condition is
`-d_i > w(s) · ℓ(s)` (i.e., `d_i < -w(s) · ℓ(s)`), and line 537 writes `u(s) - d_i/w(s)` and
`d_i/w(s) - ℓ(s)` without the scaling factor `w(s)` (so the intended step size uses
`w(s) u(s) - d_i` and `-w(s) ℓ(s) - d_i`). Concrete `Fin 2` counterexamples and a joint `Fin 3`
sanity witness are recorded in `Papers.arxiv_2302_13411.Examples` alongside
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2302_13411.lInfInitD`: initial threshold
  `d₀ = max {0, max_{ℓ(s) > 0} w(s) ℓ(s), max_{u(s) < 0} w(s) |u(s)|}`.
- `Papers.arxiv_2302_13411.lInfActiveSet`: active coordinate set
  `S(d) = {s ∈ F* | d < w(s) u(s)} ∪ {s ∉ F* | -d > w(s) ℓ(s)}`.
- `Papers.arxiv_2302_13411.lInfStepDelta`: scaled step size `δ_{i+1}` ensuring `0 < δ_{i+1}`
  and monotone shrinking of `S(d)` with exact cost equality when `S(d_{i+1}) = S(d_i)`.
- `Papers.arxiv_2302_13411.lInfStepDeltaLiteral`,
  `Papers.arxiv_2302_13411.lInfStepDelta_le_literal_of_inv_eq_nat`,
  `Papers.arxiv_2302_13411.lInfStepDeltaLiteral_le_ratio`: literal bound-tightening step
  expression, proof that `lInfStepDelta ≤ lInfStepDeltaLiteral` under `1 / w(s) ∈ ℕ`, and ratio
  upper bound on `lInfStepDeltaLiteral`.
- `Papers.arxiv_2302_13411.lInfStepDelta_pos_and_subset`: Lemma 9
  (`lemma:inv_min_cost_infinity_nonneg_of_delta`).
- `Papers.arxiv_2302_13411.lInfStep_cost_eq_or_ssubset`: Lemma 10
  (`lemma:inv_min_cost_infinity_correction`).
- `Papers.arxiv_2302_13411.lInfStep_potential_strict_decrease`: Lemma 11
  (`lemma:inv_min_cost_infinity_for_poly_time`).
- `Papers.arxiv_2302_13411.lInfAlgo`, `Papers.arxiv_2302_13411.lInfAlgo_correct_and_complexity`:
  Algorithm 2 (`algo:inv_min_cost_infinity`) and Theorem 12
  (`thm:inv_min_cost_infinity_correctness_of_algo`), proving exact correctness and oracle-call
  bound `≤ (|S| + 1) · (2 · M + 1) + 1` where `1 / w(s) = m(s) : ℕ` and `M = ∑ s, m(s) = ‖w‖₋₁`.
- `Papers.arxiv_2302_13411.lInfAlgo_unitWeight_complexity`: strongly polynomial `O(n²)`
  specialization for `w ≡ 1`.
- `Papers.arxiv_2302_13411.multiLInfAlgo`,
  `Papers.arxiv_2302_13411.multiLInfAlgo_correct_and_complexity`: Corollary 13 (Section 3.4)
  solving the multiple-cost problem in `O(k · n · ‖w‖₋₁)` oracle calls.

## Source correspondence

- `main_part_1.tex` Sections 3.3–3.4 (`\label{sec:alg_infty}`, lines 513–654):
  - Algorithm 2: `lInfInitD`, `lInfActiveSet`,
    `lInfStepDelta`, `lInfLoop`, `lInfAlgo`.
  - Lemma 9:
    `lInfStepDelta_pos_and_subset`.
  - Lemma 10: `lInfStep_cost_eq_or_ssubset`.
  - Lemma 11:
    `lInfStep_potential_strict_decrease`.
  - Theorem 12:
    `lInfAlgo_correct_and_complexity`, `lInfAlgo_unitWeight_complexity`.
  - Corollary 13 (Section 3.4, lines 649–653): `multiLInfAlgo`,
    `multiLInfAlgo_correct_and_complexity`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2302_13411/Examples.lean` for:
1. The sign omission in the definition of `S_i` on line 535 (`d_i > w(s) ℓ(s)` vs
   `-d_i > w(s) ℓ(s)`), witnessed by `lInf_algo2_active_set_sign_counterexample`.
2. The missing non-termination condition `c_{i+1}(F*) > c_{i+1}(F_{i+1})` in Lemma 11
   (lines 574–597), witnessed by `lInf_lemma11_termination_counterexample` and made explicit as
   `hgt_next` in `lInfStep_potential_strict_decrease`.
3. The missing weight factor `w(s)` and sign in line 537 (`u(s) - d_i/w(s)` and
   `d_i/w(s) - ℓ(s)` vs `w(s) u(s) - d_i` and `-w(s) ℓ(s) - d_i`): benign under `1/w(s) ∈ ℕ`
   (`lInfStepDelta_le_literal_of_inv_eq_nat`), while failing Lemma 10 for unscaled `w > 1`
   (`lInf_algo2_step_scaling_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2302_13411

open scoped BigOperators symmDiff

section LInfPotentialBasic

variable {S : Type*}

/-- Potential `(1/w)((F \ F*) ∩ Si) - (1/w)((F ∩ F*) ∩ Si)` tracking progress across iterations
with constant active set `Si`. -/
noncomputable def lInfPotential (F_star : Finset S) (w : S → ℝ) (Si F : Finset S) : ℝ := by
  classical
  exact invWeightSum w ((F \ F_star) ∩ Si) - invWeightSum w ((F ∩ F_star) ∩ Si)

/-- Definitional formula for `lInfPotential`. -/
theorem lInfPotential_def (F_star : Finset S) (w : S → ℝ) (Si F : Finset S) :
    lInfPotential F_star w Si F =
      by
        classical
        exact invWeightSum w ((F \ F_star) ∩ Si) - invWeightSum w ((F ∩ F_star) ∩ Si) := rfl

end LInfPotentialBasic

section LInfAlgorithmDefs

variable {S : Type*} [Fintype S]

/-- Initial threshold
`d₀ = max {0, max {w(s) · ℓ(s) | ℓ(s) > 0}, max {w(s) · |u(s)| | u(s) < 0}}`. -/
noncomputable def lInfInitD (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : ℝ := by
  classical
  let s1 := (Finset.univ.filter fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s).image fun s ↦
    w s * withBotVal (ℓ s)
  let s2 := (Finset.univ.filter fun s ↦ u s < ((0 : ℝ) : WithTop ℝ)).image fun s ↦
    w s * |withTopVal (u s)|
  exact (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `lInfInitD`. -/
theorem lInfInitD_def (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    lInfInitD w ℓ u =
      by
        classical
        let s1 := (Finset.univ.filter fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s).image fun s ↦
          w s * withBotVal (ℓ s)
        let s2 := (Finset.univ.filter fun s ↦ u s < ((0 : ℝ) : WithTop ℝ)).image fun s ↦
          w s * |withTopVal (u s)|
        exact (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id := rfl

/-- `0 ≤ lInfInitD w ℓ u`. -/
theorem lInfInitD_nonneg (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    0 ≤ lInfInitD w ℓ u := by
  classical
  rw [lInfInitD_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- For any `d ≥ lInfInitD w ℓ u` and positive weights `w`, we have `ℓ(s) ≤ d / w(s)` and
`-d / w(s) ≤ u(s)` for every `s : S`. -/
theorem bounds_of_lInfInitD_le {w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} {d : ℝ} (hd : lInfInitD w ℓ u ≤ d) (s : S) :
    ℓ s ≤ ((d / w s : ℝ) : WithBot ℝ) ∧ ((-(d / w s) : ℝ) : WithTop ℝ) ≤ u s := by
  classical
  have hd0 : 0 ≤ d := (lInfInitD_nonneg w ℓ u).trans hd
  let s1 := (Finset.univ.filter fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s).image fun s ↦
    w s * withBotVal (ℓ s)
  let s2 := (Finset.univ.filter fun s ↦ u s < ((0 : ℝ) : WithTop ℝ)).image fun s ↦
    w s * |withTopVal (u s)|
  have hdef : lInfInitD w ℓ u =
      (insert (0 : ℝ) (s1 ∪ s2)).sup' (Finset.insert_nonempty 0 _) id := lInfInitD_def ..
  constructor
  · cases hℓ : ℓ s with
    | bot => exact bot_le
    | coe a =>
      rw [WithBot.coe_le_coe, le_div_iff₀ (hw s), mul_comm]
      by_cases ha : 0 < a
      · have hmem : w s * a ∈ s1 := by
          refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩, ?_⟩
          · rw [hℓ]; exact WithBot.coe_lt_coe.mpr ha
          · simp [hℓ]
        have hle : w s * a ≤ lInfInitD w ℓ u := by
          rw [hdef]
          exact Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_left s2 hmem))
        exact hle.trans hd
      · push Not at ha
        exact (mul_nonpos_of_nonneg_of_nonpos (hw s).le ha).trans hd0
  · cases hu : u s with
    | top => exact le_top
    | coe b =>
      rw [WithTop.coe_le_coe, neg_le, le_div_iff₀ (hw s), mul_comm]
      by_cases hb : b < 0
      · have hmem : w s * |b| ∈ s2 := by
          refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩, ?_⟩
          · rw [hu]; exact WithTop.coe_lt_coe.mpr hb
          · simp [hu]
        have hle : w s * |b| ≤ lInfInitD w ℓ u := by
          rw [hdef]
          exact Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_right s1 hmem))
        rw [abs_of_neg hb] at hle
        have hmul : w s * (-b) = -(w s * b) := by ring
        linarith
      · push Not at hb
        have h1 : w s * (-b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw s).le (by linarith)
        exact h1.trans hd0

/-- Every box-feasible deviation vector `p` has `lInfInitD w ℓ u ≤ ‖p‖_{∞, w}` (for `w > 0`). -/
theorem lInfInitD_le_weightedLInfNorm {w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} {p : S → ℝ} (hp : IsWithinBounds ℓ u p) :
    lInfInitD w ℓ u ≤ weightedLInfNorm w p := by
  classical
  rw [lInfInitD_def, Finset.sup'_le_iff]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, id_eq] at hx ⊢
  rcases hx with rfl | ⟨s, hℓ, rfl⟩ | ⟨s, hu, rfl⟩
  · exact weightedLInfNorm_nonneg w p
  · cases h1 : ℓ s with
    | bot => rw [h1] at hℓ; exact (not_lt_of_ge bot_le hℓ).elim
    | coe a =>
      have hap : a ≤ p s := WithBot.coe_le_coe.mp (h1 ▸ (hp s).1)
      have ha0 : 0 < a := WithBot.coe_lt_coe.mp (h1 ▸ hℓ)
      have habs : a ≤ |p s| := hap.trans (le_abs_self (p s))
      simpa [h1] using (mul_le_mul_of_nonneg_left habs (hw s).le).trans
        (mul_abs_le_weightedLInfNorm w p s)
  · cases h2 : u s with
    | top => rw [h2] at hu; exact (not_lt_of_ge le_top hu).elim
    | coe b =>
      have hpb : p s ≤ b := WithTop.coe_le_coe.mp (h2 ▸ (hp s).2)
      have hb0 : b < 0 := WithTop.coe_lt_coe.mp (h2 ▸ hu)
      have habs : |b| ≤ |p s| := by
        rw [abs_of_neg hb0, abs_of_neg (lt_of_le_of_lt hpb hb0)]
        linarith
      simpa [h2] using (mul_le_mul_of_nonneg_left habs (hw s).le).trans
        (mul_abs_le_weightedLInfNorm w p s)

/-- Active coordinate set `S(d)` with exact sign on `S \ F*`:
`s ∈ F*` is active iff `(d / w s : WithTop ℝ) < u s` (i.e., `d < w(s) u(s)`), and
`s ∉ F*` is active iff `ℓ s < (-(d / w s) : WithBot ℝ)` (i.e., `-d > w(s) ℓ(s)`). -/
noncomputable def lInfActiveSet (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) : Finset S := by
  classical
  exact Finset.univ.filter fun s ↦
    if s ∈ F_star then ((d / w s : ℝ) : WithTop ℝ) < u s
    else ℓ s < ((-(d / w s) : ℝ) : WithBot ℝ)

/-- Definitional formula for `lInfActiveSet`. -/
theorem lInfActiveSet_def (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) :
    lInfActiveSet F_star w ℓ u d =
      by
        classical
        exact Finset.univ.filter fun s ↦
          if s ∈ F_star then ((d / w s : ℝ) : WithTop ℝ) < u s
          else ℓ s < ((-(d / w s) : ℝ) : WithBot ℝ) := rfl

@[simp] theorem mem_lInfActiveSet_iff {F_star : Finset S} {w : S → ℝ} {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} {d : ℝ} {s : S} :
    s ∈ lInfActiveSet F_star w ℓ u d ↔
      (s ∈ F_star ∧ ((d / w s : ℝ) : WithTop ℝ) < u s) ∨
        (s ∉ F_star ∧ ℓ s < ((-(d / w s) : ℝ) : WithBot ℝ)) := by
  classical
  simp only [lInfActiveSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> tauto

/-- `lInfActiveSet` is antitone in `d`: if `d ≤ d'` (and `w > 0`), then `S(d') ⊆ S(d)`. -/
theorem lInfActiveSet_anti {F_star : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {d d' : ℝ} (h : d ≤ d') :
    lInfActiveSet F_star w ℓ u d' ⊆ lInfActiveSet F_star w ℓ u d := by
  intro s hs
  rw [mem_lInfActiveSet_iff] at hs ⊢
  have hdiv : d / w s ≤ d' / w s := div_le_div_of_nonneg_right h (hw s).le
  rcases hs with ⟨hF, hlt⟩ | ⟨hF, hlt⟩
  · exact Or.inl ⟨hF, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hdiv) hlt⟩
  · exact Or.inr ⟨hF, lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (neg_le_neg hdiv))⟩

/-- At any `d ≥ lInfInitD w ℓ u` with `w > 0`, active coordinates satisfy `p_d(s) = d / w(s)`
when `s ∈ F*` and `p_d(s) = -d / w(s)` when `s ∉ F*`. -/
theorem lInfDev_eq_of_mem_active {F_star : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {d : ℝ} (hd : lInfInitD w ℓ u ≤ d) {s : S}
    (hs : s ∈ lInfActiveSet F_star w ℓ u d) :
    (s ∈ F_star → lInfDev F_star w ℓ u d s = d / w s) ∧
      (s ∉ F_star → lInfDev F_star w ℓ u d s = -(d / w s)) := by
  have ⟨hlo, hhi⟩ := bounds_of_lInfInitD_le hw hd s
  rw [mem_lInfActiveSet_iff] at hs
  constructor
  · intro hF
    have hlt : ((d / w s : ℝ) : WithTop ℝ) < u s := by
      rcases hs with ⟨_, h⟩ | ⟨hnot, _⟩
      · exact h
      · exact (hnot hF).elim
    classical
    simp only [lInfDev_def, hF, ↓reduceIte]
    exact lInfClamp_eq_self hlo hlt.le
  · intro hF
    have hlt : ℓ s < ((-(d / w s) : ℝ) : WithBot ℝ) := by
      rcases hs with ⟨hmem, _⟩ | ⟨_, h⟩
      · exact (hF hmem).elim
      · exact h
    classical
    simp only [lInfDev_def, hF, ↓reduceIte]
    exact lInfClamp_eq_self hlt.le hhi

/-- On inactive coordinates (`s ∉ S(d)`), `lInfDev` is already saturated at `u(s)` (for `s ∈ F*`)
or `ℓ(s)` (for `s ∉ F*`), so increasing `d` to any `d' ≥ d` leaves `lInfDev` unchanged at `s`. -/
theorem lInfDev_eq_of_notMem_active {F_star : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {d d' : ℝ} (hdd' : d ≤ d') {s : S} (hs : s ∉ lInfActiveSet F_star w ℓ u d) :
    lInfDev F_star w ℓ u d' s = lInfDev F_star w ℓ u d s := by
  classical
  rw [mem_lInfActiveSet_iff] at hs
  have hdiv : d / w s ≤ d' / w s := div_le_div_of_nonneg_right hdd' (hw s).le
  rw [lInfDev_def, lInfDev_def]
  split_ifs with hF
  · have hge : u s ≤ ((d / w s : ℝ) : WithTop ℝ) := by
      by_contra hlt
      push Not at hlt
      exact hs (Or.inl ⟨hF, hlt⟩)
    cases hu : u s with
    | top =>
      rw [hu] at hge
      exact ((WithTop.coe_lt_top (d / w s)).not_ge hge).elim
    | coe b =>
      rw [hu, WithTop.coe_le_coe] at hge
      have hord_b : ∀ a : ℝ, ℓ s = (a : WithBot ℝ) → a ≤ b := fun a ha ↦ by
        have h1 := hord s a ha
        rw [hu] at h1
        exact WithTop.coe_le_coe.mp h1
      rw [lInfClamp_eq_hi hord_b (hge.trans hdiv), lInfClamp_eq_hi hord_b hge]
  · have hle : ((-(d / w s) : ℝ) : WithBot ℝ) ≤ ℓ s := by
      by_contra hlt
      push Not at hlt
      exact hs (Or.inr ⟨hF, hlt⟩)
    cases hℓ : ℓ s with
    | bot =>
      rw [hℓ] at hle
      exact ((WithBot.bot_lt_coe (-(d / w s))).not_ge hle).elim
    | coe a =>
      rw [hℓ, WithBot.coe_le_coe] at hle
      have hord_a : (a : WithTop ℝ) ≤ u s := hord s a hℓ
      rw [lInfClamp_eq_lo hord_a ((neg_le_neg hdiv).trans hle), lInfClamp_eq_lo hord_a hle]

/-- Scaled step size `δ_{i+1}` for updating `d`: minimum of
`(c_d(F*) - c_d(F)) / (1/w)((F* ∆ F) ∩ S(d))` together with all finite
`w(s) · u(s) - d` for `s ∈ F* ∩ S(d)` and `-w(s) · ℓ(s) - d` for `s ∈ S(d) \ F*`. -/
noncomputable def lInfStepDelta (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) : ℝ := by
  classical
  let Si := lInfActiveSet F_star w ℓ u d
  let c_d := c - lInfDev F_star w ℓ u d
  let ratio := (setCost c_d F_star - setCost c_d F) / invWeightSum w ((F_star ∆ F) ∩ Si)
  let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * withTopVal (u s) - d
  let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦ -(w s * withBotVal (ℓ s)) - d
  exact (insert ratio (b1 ∪ b2)).inf' (Finset.insert_nonempty ratio _) id

/-- Definitional formula for `lInfStepDelta`. -/
theorem lInfStepDelta_def (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) :
    lInfStepDelta F_star c w ℓ u d F =
      by
        classical
        let Si := lInfActiveSet F_star w ℓ u d
        let c_d := c - lInfDev F_star w ℓ u d
        let ratio := (setCost c_d F_star - setCost c_d F) / invWeightSum w ((F_star ∆ F) ∩ Si)
        let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * withTopVal (u s) - d
        let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦
          -(w s * withBotVal (ℓ s)) - d
        exact (insert ratio (b1 ∪ b2)).inf' (Finset.insert_nonempty ratio _) id := rfl

/-- Unscaled bound-tightening step expression using `u(s) - d / w(s)` and `d / w(s) - ℓ(s)`
without the `w(s)` multiplier. -/
noncomputable def lInfStepDeltaLiteral (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) : ℝ := by
  classical
  let Si := lInfActiveSet F_star w ℓ u d
  let c_d := c - lInfDev F_star w ℓ u d
  let ratio := (setCost c_d F_star - setCost c_d F) / invWeightSum w ((F_star ∆ F) ∩ Si)
  let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ withTopVal (u s) - d / w s
  let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦ d / w s - withBotVal (ℓ s)
  exact (insert ratio (b1 ∪ b2)).inf' (Finset.insert_nonempty ratio _) id

/-- Definitional formula for `lInfStepDeltaLiteral`. -/
theorem lInfStepDeltaLiteral_def (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) :
    lInfStepDeltaLiteral F_star c w ℓ u d F =
      by
        classical
        let Si := lInfActiveSet F_star w ℓ u d
        let c_d := c - lInfDev F_star w ℓ u d
        let ratio := (setCost c_d F_star - setCost c_d F) / invWeightSum w ((F_star ∆ F) ∩ Si)
        let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ withTopVal (u s) - d / w s
        let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦ d / w s - withBotVal (ℓ s)
        exact (insert ratio (b1 ∪ b2)).inf' (Finset.insert_nonempty ratio _) id := rfl

/-- When `1 / w(s)` is a positive integer for every `s` (hence `w(s) ≤ 1` by
`le_one_of_inv_eq_nat`) and `0 ≤ d`, the scaled step size `lInfStepDelta` never exceeds the
unscaled literal step expression `lInfStepDeltaLiteral`. -/
theorem lInfStepDelta_le_literal_of_inv_eq_nat {invW : S → ℕ} {F_star : Finset S}
    {c w : S → ℝ} (hw : ∀ s, 0 < w s) (hinv : ∀ s, (w s)⁻¹ = (invW s : ℝ))
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {d : ℝ} (hd : 0 ≤ d) (F : Finset S) :
    lInfStepDelta F_star c w ℓ u d F ≤ lInfStepDeltaLiteral F_star c w ℓ u d F := by
  classical
  rw [lInfStepDeltaLiteral_def, Finset.le_inf'_iff]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_inter, Finset.mem_sdiff, id_eq] at hx ⊢
  rcases hx with rfl | ⟨s, ⟨⟨hsF, hsS⟩, hu_ne⟩, rfl⟩ | ⟨s, ⟨⟨hsS, hsF⟩, hℓ_ne⟩, rfl⟩
  · rw [lInfStepDelta_def]
    exact Finset.inf'_le (f := id) (Finset.mem_insert_self _ _)
  · rw [mem_lInfActiveSet_iff] at hsS
    have hlt : ((d / w s : ℝ) : WithTop ℝ) < u s := by
      rcases hsS with ⟨_, h⟩ | ⟨hnot, _⟩
      · exact h
      · exact (hnot hsF).elim
    cases hu : u s with
    | top => exact (hu_ne hu).elim
    | coe b =>
      rw [hu, WithTop.coe_lt_coe, div_lt_iff₀ (hw s)] at hlt
      have hw1 : w s ≤ 1 := le_one_of_inv_eq_nat (hw s) (hinv s)
      have hpos : 0 < b - d / w s := by
        have h1 : d / w s < b := (div_lt_iff₀ (hw s)).mpr hlt
        linarith
      have hmul : w s * (b - d / w s) ≤ 1 * (b - d / w s) :=
        mul_le_mul_of_nonneg_right hw1 hpos.le
      have hmul_eq : w s * (b - d / w s) = w s * b - d := by
        rw [mul_sub, mul_div_cancel₀ _ (hw s).ne']
      have hmem : w s * withTopVal (u s) - d ∈
          ((F_star ∩ lInfActiveSet F_star w ℓ u d).filter fun s ↦ u s ≠ ⊤).image
            fun s ↦ w s * withTopVal (u s) - d :=
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hsF, mem_lInfActiveSet_iff.mpr
            (Or.inl ⟨hsF, by rw [hu, WithTop.coe_lt_coe, div_lt_iff₀ (hw s)]; exact hlt⟩)⟩,
            hu_ne⟩, rfl⟩
      have hinf : lInfStepDelta F_star c w ℓ u d F ≤ w s * withTopVal (u s) - d := by
        rw [lInfStepDelta_def]
        exact Finset.inf'_le (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
      simp only [hu, withTopVal_coe] at hinf ⊢
      linarith
  · rw [mem_lInfActiveSet_iff] at hsS
    have hlt : ℓ s < ((-(d / w s) : ℝ) : WithBot ℝ) := by
      rcases hsS with ⟨hmem, _⟩ | ⟨_, h⟩
      · exact (hsF hmem).elim
      · exact h
    cases hℓ : ℓ s with
    | bot => exact (hℓ_ne hℓ).elim
    | coe a =>
      rw [hℓ, WithBot.coe_lt_coe, lt_neg, div_lt_iff₀ (hw s)] at hlt
      have hw1 : w s ≤ 1 := le_one_of_inv_eq_nat (hw s) (hinv s)
      have hpos : 0 < -a - d / w s := by
        have h1 : d / w s < -a := (div_lt_iff₀ (hw s)).mpr hlt
        linarith
      have hmul : w s * (-a - d / w s) ≤ 1 * (-a - d / w s) :=
        mul_le_mul_of_nonneg_right hw1 hpos.le
      have hmul_eq : w s * (-a - d / w s) = -(w s * a) - d := by
        rw [mul_sub, mul_div_cancel₀ _ (hw s).ne']
        ring
      have hd_div : 0 ≤ d / w s := div_nonneg hd (hw s).le
      have hmem : -(w s * withBotVal (ℓ s)) - d ∈
          ((lInfActiveSet F_star w ℓ u d \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image
            fun s ↦ -(w s * withBotVal (ℓ s)) - d :=
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨mem_lInfActiveSet_iff.mpr
            (Or.inr ⟨hsF, by rw [hℓ, WithBot.coe_lt_coe, lt_neg, div_lt_iff₀ (hw s)]; exact hlt⟩),
            hsF⟩, hℓ_ne⟩, rfl⟩
      have hinf : lInfStepDelta F_star c w ℓ u d F ≤ -(w s * withBotVal (ℓ s)) - d := by
        rw [lInfStepDelta_def]
        exact Finset.inf'_le (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))
      simp only [hℓ, withBotVal_coe] at hinf ⊢
      linarith

private noncomputable def activeSymmDiff (F_star F Si : Finset S) : Finset S := by
  classical
  exact (F_star ∆ F) ∩ Si

omit [Fintype S] in
private lemma activeSymmDiff_eq [DecidableEq S] (F_star F Si : Finset S) :
    activeSymmDiff F_star F Si = (F_star ∆ F) ∩ Si := by
  classical
  ext s
  simp only [activeSymmDiff, Finset.mem_inter, Finset.mem_symmDiff]

/-- `lInfStepDelta` is at most the cost-equalizing ratio. -/
theorem lInfStepDelta_le_ratio [DecidableEq S] (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) :
    lInfStepDelta F_star c w ℓ u d F ≤
      (setCost (c - lInfDev F_star w ℓ u d) F_star - setCost (c - lInfDev F_star w ℓ u d) F) /
        invWeightSum w ((F_star ∆ F) ∩ lInfActiveSet F_star w ℓ u d) := by
  rw [← activeSymmDiff_eq]
  classical
  rw [lInfStepDelta_def]
  exact Finset.inf'_le id (Finset.mem_insert_self _ _)

/-- `lInfStepDeltaLiteral` is also at most the cost-equalizing ratio. -/
theorem lInfStepDeltaLiteral_le_ratio [DecidableEq S] (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) :
    lInfStepDeltaLiteral F_star c w ℓ u d F ≤
      (setCost (c - lInfDev F_star w ℓ u d) F_star - setCost (c - lInfDev F_star w ℓ u d) F) /
        invWeightSum w ((F_star ∆ F) ∩ lInfActiveSet F_star w ℓ u d) := by
  rw [← activeSymmDiff_eq]
  classical
  rw [lInfStepDeltaLiteral_def]
  exact Finset.inf'_le id (Finset.mem_insert_self _ _)

/-- For `s ∈ F* ∩ S(d)` with finite `u(s) = b`, `d + lInfStepDelta ≤ w(s) * b`. -/
theorem add_lInfStepDelta_le_mul_u (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) {s : S}
    (hsF : s ∈ F_star) (hsS : s ∈ lInfActiveSet F_star w ℓ u d) {b : ℝ}
    (hu : u s = (b : WithTop ℝ)) :
    d + lInfStepDelta F_star c w ℓ u d F ≤ w s * b := by
  classical
  let Si := lInfActiveSet F_star w ℓ u d
  let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * withTopVal (u s) - d
  let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦ -(w s * withBotVal (ℓ s)) - d
  have hmem : w s * b - d ∈ b1 := by
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨hsF, hsS⟩, by rw [hu]; exact WithTop.coe_ne_top⟩, ?_⟩
    simp [hu]
  have hle : lInfStepDelta F_star c w ℓ u d F ≤ w s * b - d := by
    rw [lInfStepDelta_def]
    exact Finset.inf'_le (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_left b2 hmem))
  linarith

/-- For `s ∈ S(d) \ F*` with finite `ℓ(s) = a`, `d + lInfStepDelta ≤ -(w(s) * a)`. -/
theorem add_lInfStepDelta_le_neg_mul_l (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) {s : S}
    (hsF : s ∉ F_star) (hsS : s ∈ lInfActiveSet F_star w ℓ u d) {a : ℝ}
    (hℓ : ℓ s = (a : WithBot ℝ)) :
    d + lInfStepDelta F_star c w ℓ u d F ≤ -(w s * a) := by
  classical
  let Si := lInfActiveSet F_star w ℓ u d
  let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * withTopVal (u s) - d
  let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦ -(w s * withBotVal (ℓ s)) - d
  have hmem : -(w s * a) - d ∈ b2 := by
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hsS, hsF⟩, by rw [hℓ]; exact WithBot.coe_ne_bot⟩, ?_⟩
    simp [hℓ]
  have hle : lInfStepDelta F_star c w ℓ u d F ≤ -(w s * a) - d := by
    rw [lInfStepDelta_def]
    exact Finset.inf'_le (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_right b1 hmem))
  linarith

/-- If `c_d(F*) > c_d(F)` and `(F* ∆ F) ∩ S(d)` is nonempty under positive weights `w`, then
`lInfStepDelta > 0` and `S(d + lInfStepDelta) ⊆ S(d)`. -/
theorem lInfStepDelta_pos_and_subset [DecidableEq S] {F_star : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {d : ℝ} {F : Finset S}
    (hgt : setCost (c - lInfDev F_star w ℓ u d) F < setCost (c - lInfDev F_star w ℓ u d) F_star)
    (hne : ((F_star ∆ F) ∩ lInfActiveSet F_star w ℓ u d).Nonempty) :
    0 < lInfStepDelta F_star c w ℓ u d F ∧
      lInfActiveSet F_star w ℓ u (d + lInfStepDelta F_star c w ℓ u d F) ⊆
        lInfActiveSet F_star w ℓ u d := by
  have hpos : 0 < lInfStepDelta F_star c w ℓ u d F := by
    have hne_cl : (activeSymmDiff F_star F (lInfActiveSet F_star w ℓ u d)).Nonempty := by
      rwa [activeSymmDiff_eq]
    classical
    rw [lInfStepDelta_def, Finset.lt_inf'_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff, id_eq] at hx ⊢
    rcases hx with rfl | ⟨s, ⟨⟨hsF, hsS⟩, hu_ne⟩, rfl⟩ | ⟨s, ⟨⟨hsS, hsF⟩, hℓ_ne⟩, rfl⟩
    · exact div_pos (sub_pos.mpr hgt) (invWeightSum_pos hw hne_cl)
    · rw [mem_lInfActiveSet_iff] at hsS
      have hlt : ((d / w s : ℝ) : WithTop ℝ) < u s := by
        rcases hsS with ⟨_, h⟩ | ⟨hnot, _⟩
        · exact h
        · exact (hnot hsF).elim
      cases hu : u s with
      | top => exact (hu_ne hu).elim
      | coe b =>
        rw [hu, WithTop.coe_lt_coe, div_lt_iff₀ (hw s)] at hlt
        simp only [withTopVal_coe]
        linarith
    · rw [mem_lInfActiveSet_iff] at hsS
      have hlt : ℓ s < ((-(d / w s) : ℝ) : WithBot ℝ) := by
        rcases hsS with ⟨hmem, _⟩ | ⟨_, h⟩
        · exact (hsF hmem).elim
        · exact h
      cases hℓ : ℓ s with
      | bot => exact (hℓ_ne hℓ).elim
      | coe a =>
        rw [hℓ, WithBot.coe_lt_coe, lt_neg, div_lt_iff₀ (hw s)] at hlt
        simp only [withBotVal_coe]
        linarith
  exact ⟨hpos, lInfActiveSet_anti hw (by linarith)⟩

/-- Key exact incremental cost formula for a step `d → d' = d + δ` with `0 ≤ δ ≤ lInfStepDelta`:
every active coordinate `s ∈ S(d)` stays in `[ℓ s, u s]` at `d'` and moves by exactly `±δ / w(s)`,
while every inactive coordinate `s ∉ S(d)` does not move at all. -/
theorem lInfDev_step_increment {F_star : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {d δ : ℝ} (hd : lInfInitD w ℓ u ≤ d) (hδ0 : 0 ≤ δ) {F : Finset S}
    (hδ_le : δ ≤ lInfStepDelta F_star c w ℓ u d F) (s : S) :
    lInfDev F_star w ℓ u (d + δ) s - lInfDev F_star w ℓ u d s =
      by
        classical
        exact if s ∈ lInfActiveSet F_star w ℓ u d then
          if s ∈ F_star then δ / w s else -(δ / w s)
        else 0 := by
  classical
  by_cases hs : s ∈ lInfActiveSet F_star w ℓ u d
  · simp only [hs, ↓reduceIte]
    have hcur := lInfDev_eq_of_mem_active hw hd hs
    have hd' : lInfInitD w ℓ u ≤ d + δ := hd.trans (by linarith)
    have ⟨hlo', hhi'⟩ := bounds_of_lInfInitD_le hw hd' s
    rw [lInfDev_def]
    split_ifs with hF
    · rw [hcur.1 hF]
      have hu_ge : (((d + δ) / w s : ℝ) : WithTop ℝ) ≤ u s := by
        cases hu : u s with
        | top => exact le_top
        | coe b =>
          rw [WithTop.coe_le_coe, div_le_iff₀ (hw s), mul_comm]
          have h1 := add_lInfStepDelta_le_mul_u F_star c w ℓ u d F hF hs hu
          linarith
      rw [lInfClamp_eq_self hlo' hu_ge]
      ring
    · rw [hcur.2 hF]
      have hℓ_le : ℓ s ≤ ((-((d + δ) / w s) : ℝ) : WithBot ℝ) := by
        cases hℓ : ℓ s with
        | bot => exact bot_le
        | coe a =>
          rw [WithBot.coe_le_coe, le_neg, div_le_iff₀ (hw s), mul_comm]
          have h1 := add_lInfStepDelta_le_neg_mul_l F_star c w ℓ u d F hF hs hℓ
          linarith
      rw [lInfClamp_eq_self hℓ_le hhi']
      ring
  · simp only [hs, ↓reduceIte]
    rw [lInfDev_eq_of_notMem_active hw hord (by linarith) hs, sub_self]

/-- Exact change in `(c - p_d)(X)` across a step `d → d + δ` (with `0 ≤ δ ≤ lInfStepDelta`):
`c_{d+δ}(X) = c_d(X) - δ · (1/w)((X ∩ F*) ∩ S(d)) + δ · (1/w)((X \ F*) ∩ S(d))`. -/
theorem setCost_lInfDev_step [DecidableEq S] {F_star : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {d δ : ℝ} (hd : lInfInitD w ℓ u ≤ d) (hδ0 : 0 ≤ δ) {F : Finset S}
    (hδ_le : δ ≤ lInfStepDelta F_star c w ℓ u d F) (X : Finset S) :
    setCost (c - lInfDev F_star w ℓ u (d + δ)) X =
      setCost (c - lInfDev F_star w ℓ u d) X
        - δ * invWeightSum w ((X ∩ F_star) ∩ lInfActiveSet F_star w ℓ u d)
        + δ * invWeightSum w ((X \ F_star) ∩ lInfActiveSet F_star w ℓ u d) := by
  let Si := lInfActiveSet F_star w ℓ u d
  have hdiff : setCost (c - lInfDev F_star w ℓ u (d + δ)) X -
      setCost (c - lInfDev F_star w ℓ u d) X =
      - ∑ s ∈ X, (lInfDev F_star w ℓ u (d + δ) s - lInfDev F_star w ℓ u d s) := by
    simp only [setCost_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hsum : ∑ s ∈ X, (lInfDev F_star w ℓ u (d + δ) s - lInfDev F_star w ℓ u d s) =
      δ * invWeightSum w ((X ∩ F_star) ∩ Si) - δ * invWeightSum w ((X \ F_star) ∩ Si) := by
    have h1 : ∑ s ∈ X, (lInfDev F_star w ℓ u (d + δ) s - lInfDev F_star w ℓ u d s) =
        ∑ s ∈ X ∩ Si, (if s ∈ F_star then δ / w s else -(δ / w s)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not X (fun s ↦ s ∈ Si)
        (fun s ↦ lInfDev F_star w ℓ u (d + δ) s - lInfDev F_star w ℓ u d s)).symm
      have hfilt : X.filter (fun s ↦ s ∈ Si) = X ∩ Si := by
        ext s; simp
      have hzero : ∑ s ∈ X.filter (fun s ↦ s ∉ Si),
          (lInfDev F_star w ℓ u (d + δ) s - lInfDev F_star w ℓ u d s) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hnot : s ∉ Si := (Finset.mem_filter.mp hs).2
        rw [lInfDev_step_increment hw hord hd hδ0 hδ_le s]
        classical
        simp [Si, hnot]
      rw [hpart, hzero, add_zero, hfilt]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hmem : s ∈ Si := (Finset.mem_inter.mp hs).2
      rw [lInfDev_step_increment hw hord hd hδ0 hδ_le s]
      classical
      simp [Si, hmem]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (X ∩ Si) (fun s ↦ s ∈ F_star)]
    have hA : (X ∩ Si).filter (fun s ↦ s ∈ F_star) = (X ∩ F_star) ∩ Si := by
      ext s; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    have hB : (X ∩ Si).filter (fun s ↦ s ∉ F_star) = (X \ F_star) ∩ Si := by
      ext s; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hA, hB]
    have hsumA : ∑ s ∈ (X ∩ F_star) ∩ Si, (if s ∈ F_star then δ / w s else -(δ / w s)) =
        δ * invWeightSum w ((X ∩ F_star) ∩ Si) := by
      rw [invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hF : s ∈ F_star := (Finset.mem_inter.mp (Finset.mem_inter.mp hs).1).2
      simp [hF, div_eq_mul_inv]
    have hsumB : ∑ s ∈ (X \ F_star) ∩ Si, (if s ∈ F_star then δ / w s else -(δ / w s)) =
        -(δ * invWeightSum w ((X \ F_star) ∩ Si)) := by
      rw [invWeightSum_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hF : s ∉ F_star := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).1).2
      simp [hF, div_eq_mul_inv]
    rw [hsumA, hsumB]
    ring
  linarith

/-- Exact cost-gap change `(c_{d+δ})(F*) - (c_{d+δ})(F)` across a step `d → d + δ`:
equals `(c_d(F*) - c_d(F)) - δ · (1/w)((F* ∆ F) ∩ S(d))`. -/
theorem setCost_lInfDev_step_gap [DecidableEq S] {F_star : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {d δ : ℝ} (hd : lInfInitD w ℓ u ≤ d) (hδ0 : 0 ≤ δ) {F : Finset S}
    (hδ_le : δ ≤ lInfStepDelta F_star c w ℓ u d F) :
    setCost (c - lInfDev F_star w ℓ u (d + δ)) F_star -
      setCost (c - lInfDev F_star w ℓ u (d + δ)) F =
      (setCost (c - lInfDev F_star w ℓ u d) F_star - setCost (c - lInfDev F_star w ℓ u d) F) -
        δ * invWeightSum w ((F_star ∆ F) ∩ lInfActiveSet F_star w ℓ u d) := by
  set Si := lInfActiveSet F_star w ℓ u d
  have h1 := setCost_lInfDev_step hw hord hd hδ0 hδ_le F_star
  have h2 := setCost_lInfDev_step hw hord hd hδ0 hδ_le F
  rw [Finset.inter_self, Finset.sdiff_self, Finset.empty_inter, invWeightSum_empty, mul_zero,
    add_zero] at h1
  have hdisj1 : Disjoint ((F_star \ F) ∩ Si) ((F ∩ F_star) ∩ Si) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs1).1).2
      (Finset.mem_inter.mp (Finset.mem_inter.mp hs2).1).1
  have hunion1 : ((F_star \ F) ∩ Si) ∪ ((F ∩ F_star) ∩ Si) = F_star ∩ Si := by
    ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsum1 : invWeightSum w (F_star ∩ Si) =
      invWeightSum w ((F_star \ F) ∩ Si) + invWeightSum w ((F ∩ F_star) ∩ Si) := by
    rw [← hunion1]
    exact invWeightSum_union_of_disjoint w hdisj1
  have hdisj2 : Disjoint ((F_star \ F) ∩ Si) ((F \ F_star) ∩ Si) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs1).1).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs2).1).1
  have hunion2 : ((F_star \ F) ∩ Si) ∪ ((F \ F_star) ∩ Si) = (F_star ∆ F) ∩ Si := by
    ext s
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]
    tauto
  have hsum2 : invWeightSum w ((F_star ∆ F) ∩ Si) =
      invWeightSum w ((F_star \ F) ∩ Si) + invWeightSum w ((F \ F_star) ∩ Si) := by
    rw [← hunion2]
    exact invWeightSum_union_of_disjoint w hdisj2
  simp only [Si] at hsum1 hsum2
  rw [h1, h2, hsum1, hsum2]
  ring

/-- At a non-infeasible step `d → d_next` (`d_next = d + lInfStepDelta`), either `S(d_next) ⊂ S(d)`
strictly, or `c_{d_next}(F*) = c_{d_next}(F)`. Moreover, `0 ≤ c_{d_next}(F*) - c_{d_next}(F)`. -/
theorem lInfStep_cost_eq_or_ssubset [DecidableEq S] {F_star : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {d : ℝ} (hd : lInfInitD w ℓ u ≤ d) {F : Finset S}
    (hgt : setCost (c - lInfDev F_star w ℓ u d) F < setCost (c - lInfDev F_star w ℓ u d) F_star)
    (hne : ((F_star ∆ F) ∩ lInfActiveSet F_star w ℓ u d).Nonempty) :
    let δ := lInfStepDelta F_star c w ℓ u d F
    let d_next := d + δ
    0 ≤ setCost (c - lInfDev F_star w ℓ u d_next) F_star -
        setCost (c - lInfDev F_star w ℓ u d_next) F ∧
      (lInfActiveSet F_star w ℓ u d_next ⊂ lInfActiveSet F_star w ℓ u d ∨
        setCost (c - lInfDev F_star w ℓ u d_next) F_star =
          setCost (c - lInfDev F_star w ℓ u d_next) F) := by
  set Si := lInfActiveSet F_star w ℓ u d
  set δ := lInfStepDelta F_star c w ℓ u d F
  set d_next := d + δ
  have ⟨hδpos, hsub⟩ := lInfStepDelta_pos_and_subset hw hgt hne
  have hgap := setCost_lInfDev_step_gap hw hord hd hδpos.le le_rfl (F := F)
  have hinv_pos : 0 < invWeightSum w ((F_star ∆ F) ∩ Si) := invWeightSum_pos hw hne
  have hδ_le_ratio : δ ≤ (setCost (c - lInfDev F_star w ℓ u d) F_star -
      setCost (c - lInfDev F_star w ℓ u d) F) / invWeightSum w ((F_star ∆ F) ∩ Si) :=
    lInfStepDelta_le_ratio F_star c w ℓ u d F
  have hnonneg : 0 ≤ setCost (c - lInfDev F_star w ℓ u d_next) F_star -
      setCost (c - lInfDev F_star w ℓ u d_next) F := by
    have hmul := (le_div_iff₀ hinv_pos).mp hδ_le_ratio
    simp only [d_next, δ, Si] at hmul ⊢
    linarith
  refine ⟨hnonneg, ?_⟩
  by_cases hss : lInfActiveSet F_star w ℓ u d_next ⊂ Si
  · exact Or.inl hss
  · right
    have heqS : lInfActiveSet F_star w ℓ u d_next = Si :=
      Finset.ssubset_iff_subset_ne.not.mp hss |> fun h ↦ by
        push Not at h
        exact h hsub
    have hδ_eq : δ = (setCost (c - lInfDev F_star w ℓ u d) F_star -
        setCost (c - lInfDev F_star w ℓ u d) F) / invWeightSum w ((F_star ∆ F) ∩ Si) := by
      classical
      let ratio := (setCost (c - lInfDev F_star w ℓ u d) F_star -
        setCost (c - lInfDev F_star w ℓ u d) F) / invWeightSum w ((F_star ∆ F) ∩ Si)
      let b1 := ((F_star ∩ Si).filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * withTopVal (u s) - d
      let b2 := ((Si \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦ -(w s * withBotVal (ℓ s)) - d
      have hmem : δ ∈ insert ratio (b1 ∪ b2) := by
        have hdef : δ = (insert ratio (b1 ∪ b2)).inf' (Finset.insert_nonempty ratio _) id := by
          rw [show δ = lInfStepDelta F_star c w ℓ u d F from rfl, lInfStepDelta_def]
          simp only [Si, ratio, b1, b2]
          congr 1
          ext x
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_inter, Finset.mem_sdiff]
          convert Iff.rfl
        rw [hdef]
        exact Finset.inf'_mem (↑(insert ratio (b1 ∪ b2)) : Set ℝ)
          (fun x hx y hy ↦ by
            change min x y ∈ insert ratio (b1 ∪ b2)
            rcases le_total x y with hxy | hyx
            · rwa [min_eq_left hxy]
            · rwa [min_eq_right hyx])
          (insert ratio (b1 ∪ b2)) (Finset.insert_nonempty ratio _) id (fun x hx ↦ hx)
      simp only [Finset.mem_insert, Finset.mem_union, b1, b2, Finset.mem_image,
        Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at hmem
      rcases hmem with h | ⟨s, ⟨⟨hsF, hsS⟩, hu_ne⟩, hs_eq⟩ | ⟨s, ⟨⟨hsS, hsF⟩, hℓ_ne⟩, hs_eq⟩
      · exact h
      · exfalso
        have hs_next : s ∈ lInfActiveSet F_star w ℓ u d_next := heqS.symm ▸ hsS
        rw [mem_lInfActiveSet_iff] at hs_next
        have hlt : ((d_next / w s : ℝ) : WithTop ℝ) < u s := by
          rcases hs_next with ⟨_, h⟩ | ⟨hnot, _⟩
          · exact h
          · exact (hnot hsF).elim
        cases hu : u s with
        | top => exact (hu_ne hu).elim
        | coe b =>
          rw [hu, WithTop.coe_lt_coe, div_lt_iff₀ (hw s)] at hlt
          rw [hu, withTopVal_coe] at hs_eq
          have : w s * b = b * w s := mul_comm (w s) b
          dsimp only [d_next] at hlt
          linarith
      · exfalso
        have hs_next : s ∈ lInfActiveSet F_star w ℓ u d_next := heqS.symm ▸ hsS
        rw [mem_lInfActiveSet_iff] at hs_next
        have hlt : ℓ s < ((-(d_next / w s) : ℝ) : WithBot ℝ) := by
          rcases hs_next with ⟨hmem, _⟩ | ⟨_, h⟩
          · exact (hsF hmem).elim
          · exact h
        cases hℓ : ℓ s with
        | bot => exact (hℓ_ne hℓ).elim
        | coe a =>
          rw [hℓ, WithBot.coe_lt_coe, lt_neg, div_lt_iff₀ (hw s)] at hlt
          rw [hℓ, withBotVal_coe] at hs_eq
          have : w s * a = a * w s := mul_comm (w s) a
          dsimp only [d_next] at hlt
          linarith
    have hmul : δ * invWeightSum w ((F_star ∆ F) ∩ Si) =
        setCost (c - lInfDev F_star w ℓ u d) F_star - setCost (c - lInfDev F_star w ℓ u d) F := by
      rw [hδ_eq, div_mul_cancel₀ _ hinv_pos.ne']
    simp only [δ, Si] at hmul ⊢
    linarith

/-- Bounds `-‖w‖₋₁ ≤ lInfPotential F_star w Si F ≤ ‖w‖₋₁` for positive weights `w`. -/
theorem lInfPotential_bounds {F_star : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (Si F : Finset S) :
    -invWeightNorm w ≤ lInfPotential F_star w Si F ∧
      lInfPotential F_star w Si F ≤ invWeightNorm w := by
  classical
  rw [lInfPotential_def]
  have h1 := invWeightSum_nonneg hw ((F \ F_star) ∩ Si)
  have h2 := invWeightSum_le_invWeightNorm hw ((F \ F_star) ∩ Si)
  have h3 := invWeightSum_nonneg hw ((F ∩ F_star) ∩ Si)
  have h4 := invWeightSum_le_invWeightNorm hw ((F ∩ F_star) ∩ Si)
  constructor <;> linarith

/-- Potential decrease invariant: if `F_cur` is optimal for `c_d`, `c_d(F*) > c_d(F_cur)`,
`(F* ∆ F_cur) ∩ S(d) ≠ ∅`, `S(d_next) = S(d)`, and `F_next ∈ ℱ` still beats `F*` under
`c_{d_next}`, then `lInfPotential F* w S(d_next) F_next < lInfPotential F* w S(d) F_cur`. -/
theorem lInfStep_potential_strict_decrease [DecidableEq S] {ℱ : Finset (Finset S)}
    {F_star : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u) {d : ℝ} (hd : lInfInitD w ℓ u ≤ d)
    {F_cur F_next : Finset S}
    (hF_cur_opt : IsMinCostSolution ℱ F_cur (c - lInfDev F_star w ℓ u d))
    (hF_next_mem : F_next ∈ ℱ)
    (hgt_cur : setCost (c - lInfDev F_star w ℓ u d) F_cur <
      setCost (c - lInfDev F_star w ℓ u d) F_star)
    (hne : ((F_star ∆ F_cur) ∩ lInfActiveSet F_star w ℓ u d).Nonempty)
    (hgt_next :
      setCost (c - lInfDev F_star w ℓ u (d + lInfStepDelta F_star c w ℓ u d F_cur)) F_next <
        setCost (c - lInfDev F_star w ℓ u (d + lInfStepDelta F_star c w ℓ u d F_cur)) F_star) :
    let d_next := d + lInfStepDelta F_star c w ℓ u d F_cur
    lInfActiveSet F_star w ℓ u d_next ⊂ lInfActiveSet F_star w ℓ u d ∨
      lInfPotential F_star w (lInfActiveSet F_star w ℓ u d_next) F_next <
        lInfPotential F_star w (lInfActiveSet F_star w ℓ u d) F_cur := by
  set δ := lInfStepDelta F_star c w ℓ u d F_cur
  set d_next := d + δ
  set Si := lInfActiveSet F_star w ℓ u d
  set Snext := lInfActiveSet F_star w ℓ u d_next
  have ⟨hδpos, hsub⟩ := lInfStepDelta_pos_and_subset hw hgt_cur hne
  have ⟨_, hcase⟩ := lInfStep_cost_eq_or_ssubset hw hord hd hgt_cur hne
  rcases hcase with hss | heq_cost
  · exact Or.inl hss
  · by_cases hss : Snext ⊂ Si
    · exact Or.inl hss
    · right
      have heqS : Snext = Si :=
        Finset.ssubset_iff_subset_ne.not.mp hss |> fun h ↦ by
          push Not at h
          exact h hsub
      have h1 := setCost_lInfDev_step hw hord hd hδpos.le le_rfl (F := F_cur) F_cur
      have h2 := setCost_lInfDev_step hw hord hd hδpos.le le_rfl (F := F_cur) F_next
      have hopt : setCost (c - lInfDev F_star w ℓ u d) F_cur ≤
          setCost (c - lInfDev F_star w ℓ u d) F_next := hF_cur_opt.2 F_next hF_next_mem
      have hdiff_pos : 0 < setCost (c - lInfDev F_star w ℓ u d_next) F_cur -
          setCost (c - lInfDev F_star w ℓ u d_next) F_next := by
        simp only [d_next, δ] at heq_cost hgt_next ⊢
        linarith
      have hmul_pos : 0 < δ * (lInfPotential F_star w Si F_cur -
          lInfPotential F_star w Snext F_next) := by
        have hrel :
            δ * (lInfPotential F_star w Si F_cur - lInfPotential F_star w Snext F_next) =
              (setCost (c - lInfDev F_star w ℓ u d_next) F_cur -
                setCost (c - lInfDev F_star w ℓ u d_next) F_next) -
                (setCost (c - lInfDev F_star w ℓ u d) F_cur -
                  setCost (c - lInfDev F_star w ℓ u d) F_next) := by
          have h1' : setCost (c - lInfDev F_star w ℓ u d_next) F_cur =
              setCost (c - lInfDev F_star w ℓ u d) F_cur
                - δ * invWeightSum w ((F_cur ∩ F_star) ∩ Si)
                + δ * invWeightSum w ((F_cur \ F_star) ∩ Si) := by
            simpa [Si, d_next, δ] using h1
          have h2' : setCost (c - lInfDev F_star w ℓ u d_next) F_next =
              setCost (c - lInfDev F_star w ℓ u d) F_next
                - δ * invWeightSum w ((F_next ∩ F_star) ∩ Si)
                + δ * invWeightSum w ((F_next \ F_star) ∩ Si) := by
            simpa [Si, d_next, δ] using h2
          have hl1 : lInfPotential F_star w Si F_cur =
              invWeightSum w (Finset.filter (fun s ↦ s ∈ F_cur ∧ s ∉ F_star) Si) -
                invWeightSum w (Finset.filter (fun s ↦ s ∈ F_cur ∧ s ∈ F_star) Si) := by
            rw [lInfPotential_def]
            congr 1 <;>
              (congr 1; ext s
               simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]; tauto)
          have hl2 : lInfPotential F_star w Si F_next =
              invWeightSum w (Finset.filter (fun s ↦ s ∈ F_next ∧ s ∉ F_star) Si) -
                invWeightSum w (Finset.filter (fun s ↦ s ∈ F_next ∧ s ∈ F_star) Si) := by
            rw [lInfPotential_def]
            congr 1 <;>
              (congr 1; ext s
               simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]; tauto)
          have he1 : (F_cur \ F_star) ∩ Si =
              Finset.filter (fun s ↦ s ∈ F_cur ∧ s ∉ F_star) Si := by
            ext s; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]; tauto
          have he2 : (F_cur ∩ F_star) ∩ Si =
              Finset.filter (fun s ↦ s ∈ F_cur ∧ s ∈ F_star) Si := by
            ext s; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
          have he3 : (F_next \ F_star) ∩ Si =
              Finset.filter (fun s ↦ s ∈ F_next ∧ s ∉ F_star) Si := by
            ext s; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]; tauto
          have he4 : (F_next ∩ F_star) ∩ Si =
              Finset.filter (fun s ↦ s ∈ F_next ∧ s ∈ F_star) Si := by
            ext s; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
          rw [heqS, hl1, hl2, h1', h2']
          simp only [he1, he2, he3, he4]
          ring
        linarith
      have hpot_pos : 0 < lInfPotential F_star w Si F_cur -
          lInfPotential F_star w Snext F_next := by
        nlinarith
      linarith

end LInfAlgorithmDefs

section LInfAlgorithmExecution

variable {S : Type*} [Fintype S]

/-- Integer potential rank `∑ s, m(s) + ∑ s ∈ (F \ F*) ∩ Si, m(s) - ∑ s ∈ (F ∩ F*) ∩ Si, m(s)`
as a natural number when `1 / w(s) = m(s) : ℕ`. -/
noncomputable def lInfNatPotential (invW : S → ℕ) (F_star : Finset S) (Si F : Finset S) : ℕ := by
  classical
  exact (∑ s ∈ Finset.univ, invW s) +
    (∑ s ∈ (F \ F_star) ∩ Si, invW s) -
    (∑ s ∈ (F ∩ F_star) ∩ Si, invW s)

/-- Definitional formula for `lInfNatPotential`. -/
theorem lInfNatPotential_def (invW : S → ℕ) (F_star : Finset S) (Si F : Finset S) :
    lInfNatPotential invW F_star Si F =
      by
        classical
        exact (∑ s ∈ Finset.univ, invW s) +
          (∑ s ∈ (F \ F_star) ∩ Si, invW s) -
          (∑ s ∈ (F ∩ F_star) ∩ Si, invW s) := rfl

/-- `lInfNatPotential` is at most `2 * ∑ s, invW s`. -/
theorem lInfNatPotential_le (invW : S → ℕ) (F_star Si F : Finset S) :
    lInfNatPotential invW F_star Si F ≤ 2 * ∑ s : S, invW s := by
  classical
  rw [lInfNatPotential_def]
  have h1 : ∑ s ∈ (F \ F_star) ∩ Si, invW s ≤ ∑ s : S, invW s :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega

/-- Cast identity linking `lInfNatPotential` to `lInfPotential` when `(w s)⁻¹ = (invW s : ℝ)`. -/
theorem cast_lInfNatPotential {invW : S → ℕ} {w : S → ℝ} (hinv : ∀ s, (w s)⁻¹ = (invW s : ℝ))
    (F_star Si F : Finset S) :
    (lInfNatPotential invW F_star Si F : ℝ) =
      invWeightNorm w + lInfPotential F_star w Si F := by
  classical
  have hsum_le : ∑ s ∈ (F ∩ F_star) ∩ Si, invW s ≤
      (∑ s : S, invW s) + ∑ s ∈ (F \ F_star) ∩ Si, invW s := by
    have h1 : ∑ s ∈ (F ∩ F_star) ∩ Si, invW s ≤ ∑ s : S, invW s :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  rw [lInfNatPotential_def, Nat.cast_sub hsum_le, Nat.cast_add, Nat.cast_sum, Nat.cast_sum,
    Nat.cast_sum, invWeightNorm_def, lInfPotential_def, invWeightSum_def, invWeightSum_def,
    invWeightSum_def]
  simp only [← hinv]
  ring

/-- Lexicographic natural-number measure
`Si.card * (2 * M + 1) + lInfNatPotential invW F* Si F`, where `M = ∑ s, invW s`. -/
noncomputable def lInfMeasure (invW : S → ℕ) (F_star : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) : ℕ :=
  let M := ∑ s : S, invW s
  let Si := lInfActiveSet F_star w ℓ u d
  Si.card * (2 * M + 1) + lInfNatPotential invW F_star Si F

/-- Definitional formula for `lInfMeasure`. -/
theorem lInfMeasure_def (invW : S → ℕ) (F_star : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (d : ℝ) (F : Finset S) :
    lInfMeasure invW F_star w ℓ u d F =
      (lInfActiveSet F_star w ℓ u d).card * (2 * ∑ s : S, invW s + 1) +
        lInfNatPotential invW F_star (lInfActiveSet F_star w ℓ u d) F := rfl

/-- Strict decrease of `lInfMeasure` whenever either `S(d_next) ⊂ S(d)` or `S(d_next) ⊆ S(d)` and
`lInfPotential` strictly decreases. -/
private lemma lInfMeasure_lt_of_step {invW : S → ℕ} {F_star : Finset S} {w : S → ℝ}
    (hinv : ∀ s, (w s)⁻¹ = (invW s : ℝ)) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {d d_next : ℝ} {F_cur F_next : Finset S}
    (hsub : lInfActiveSet F_star w ℓ u d_next ⊆ lInfActiveSet F_star w ℓ u d)
    (hdec : lInfActiveSet F_star w ℓ u d_next ⊂ lInfActiveSet F_star w ℓ u d ∨
      lInfPotential F_star w (lInfActiveSet F_star w ℓ u d_next) F_next <
        lInfPotential F_star w (lInfActiveSet F_star w ℓ u d) F_cur) :
    lInfMeasure invW F_star w ℓ u d_next F_next <
      lInfMeasure invW F_star w ℓ u d F_cur := by
  classical
  set M := ∑ s : S, invW s
  set Si := lInfActiveSet F_star w ℓ u d
  set Snext := lInfActiveSet F_star w ℓ u d_next
  rw [lInfMeasure_def, lInfMeasure_def]
  change Snext.card * (2 * M + 1) + lInfNatPotential invW F_star Snext F_next <
    Si.card * (2 * M + 1) + lInfNatPotential invW F_star Si F_cur
  rcases hdec with hss | hpot
  · have hcard : Snext.card + 1 ≤ Si.card := Finset.card_lt_card hss
    have hpot_le : lInfNatPotential invW F_star Snext F_next ≤ 2 * M :=
      lInfNatPotential_le invW F_star Snext F_next
    have hmul : (Snext.card + 1) * (2 * M + 1) ≤ Si.card * (2 * M + 1) :=
      Nat.mul_le_mul_right _ hcard
    rw [Nat.add_mul, one_mul] at hmul
    omega
  · have hcard_le : Snext.card ≤ Si.card := Finset.card_le_card hsub
    have hmul : Snext.card * (2 * M + 1) ≤ Si.card * (2 * M + 1) :=
      Nat.mul_le_mul_right _ hcard_le
    have hnat_lt : lInfNatPotential invW F_star Snext F_next <
        lInfNatPotential invW F_star Si F_cur := by
      have h1 := cast_lInfNatPotential hinv F_star Snext F_next
      have h2 := cast_lInfNatPotential hinv F_star Si F_cur
      have hcast : (lInfNatPotential invW F_star Snext F_next : ℝ) <
          (lInfNatPotential invW F_star Si F_cur : ℝ) := by linarith
      exact_mod_cast hcast
    omega

/-- Fuel-bounded Newton-type loop for the weighted `ℓ_∞`-norm objective. Running with fuel
`lInfMeasure invW F* w ℓ u d₀ F₀ + 1` never exhausts fuel when `hinv`, `hw`, `hord`, `h𝒪` hold,
matching the while-loop without embedding proof terms inside the algorithm definition. -/
noncomputable def lInfLoop (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (𝒪 : (S → ℝ) → Finset S)
    (fuel : ℕ) (d : ℝ) (F_cur : Finset S) (calls : ℕ) : AlgoRun S := by
  classical
  let p_d := lInfDev F_star w ℓ u d
  let c_d := c - p_d
  exact if setCost c_d F_star > setCost c_d F_cur then
    let Si := lInfActiveSet F_star w ℓ u d
    if ((F_star ∆ F_cur) ∩ Si).Nonempty then
      match fuel with
      | 0 => ⟨none, calls⟩
      | fuel' + 1 =>
        let δ_next := lInfStepDelta F_star c w ℓ u d F_cur
        let d_next := d + δ_next
        let F_next := 𝒪 (c - lInfDev F_star w ℓ u d_next)
        lInfLoop ℱ F_star c w ℓ u 𝒪 fuel' d_next F_next (calls + 1)
    else
      ⟨none, calls⟩
  else
    ⟨some (d, p_d), calls⟩

/-- Newton-type oracle algorithm for the constrained minimum-cost inverse optimization problem under
the weighted `ℓ_∞`-norm objective, parameterized by integer reciprocal weights `invW : S → ℕ`
(with `(w s)⁻¹ = invW s` and `‖w‖₋₁ = ∑ s, invW s`). -/
noncomputable def lInfAlgo (invW : S → ℕ) (ℱ : Finset (Finset S)) (F_star : Finset S)
    (c w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (𝒪 : (S → ℝ) → Finset S) :
    AlgoRun S :=
  let d₀ := lInfInitD w ℓ u
  let F₀ := 𝒪 (c - lInfDev F_star w ℓ u d₀)
  let fuel := lInfMeasure invW F_star w ℓ u d₀ F₀ + 1
  lInfLoop ℱ F_star c w ℓ u 𝒪 fuel d₀ F₀ 1

/-- Definitional formula for `lInfAlgo`. -/
theorem lInfAlgo_def (invW : S → ℕ) (ℱ : Finset (Finset S)) (F_star : Finset S)
    (c w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (𝒪 : (S → ℝ) → Finset S) :
    lInfAlgo invW ℱ F_star c w ℓ u 𝒪 =
      let d₀ := lInfInitD w ℓ u
      let F₀ := 𝒪 (c - lInfDev F_star w ℓ u d₀)
      lInfLoop ℱ F_star c w ℓ u 𝒪 (lInfMeasure invW F_star w ℓ u d₀ F₀ + 1) d₀ F₀ 1 := rfl

/-- Core optimality lower-bound lemma: if `c_d(F*) > c_d(F_cur)` and `(F* ∆ F_cur) ∩ S(d)` is
nonempty, then `d + lInfStepDelta ≤ ‖q‖_{∞, w}` for every feasible deviation vector `q` with
`d ≤ ‖q‖_{∞, w}`. -/
private lemma add_lInfStepDelta_le_norm_of_feasible [DecidableEq S] {ℱ : Finset (Finset S)}
    {F_star : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u) {d : ℝ} (hd : lInfInitD w ℓ u ≤ d)
    {F_cur : Finset S} (hF_cur : F_cur ∈ ℱ)
    (hgt : setCost (c - lInfDev F_star w ℓ u d) F_cur <
      setCost (c - lInfDev F_star w ℓ u d) F_star)
    (hne : ((F_star ∆ F_cur) ∩ lInfActiveSet F_star w ℓ u d).Nonempty)
    {q : S → ℝ} (hq : IsFeasibleDeviation ℱ F_star c ℓ u q)
    (hlower : d ≤ weightedLInfNorm w q) :
    d + lInfStepDelta F_star c w ℓ u d F_cur ≤ weightedLInfNorm w q := by
  by_contra hlt
  push Not at hlt
  set δ := lInfStepDelta F_star c w ℓ u d F_cur
  set normq := weightedLInfNorm w q
  have hδpos : 0 < δ := (lInfStepDelta_pos_and_subset hw hgt hne).1
  set γ := normq - d
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr hlower
  have hγ_lt_δ : γ < δ := by linarith
  have hgap_γ := setCost_lInfDev_step_gap hw hord hd hγ0 hγ_lt_δ.le (F := F_cur)
  have hgap_δ := setCost_lInfDev_step_gap hw hord hd hδpos.le le_rfl (F := F_cur)
  have hnonneg_δ := (lInfStep_cost_eq_or_ssubset hw hord hd hgt hne).1
  have hinv_pos : 0 < invWeightSum w ((F_star ∆ F_cur) ∩ lInfActiveSet F_star w ℓ u d) :=
    invWeightSum_pos hw hne
  have hdγ_eq : d + γ = normq := by ring
  rw [hdγ_eq] at hgap_γ
  have hfeas_normq : IsFeasibleDeviation ℱ F_star c ℓ u (lInfDev F_star w ℓ u normq) :=
    lInfDev_isFeasibleDeviation_of_le hw hq le_rfl
  have hle0 : setCost (c - lInfDev F_star w ℓ u normq) F_star -
      setCost (c - lInfDev F_star w ℓ u normq) F_cur ≤ 0 :=
    sub_nonpos.mpr (hfeas_normq.1.2 F_cur hF_cur)
  have hstrict : γ * invWeightSum w ((F_star ∆ F_cur) ∩ lInfActiveSet F_star w ℓ u d) <
      δ * invWeightSum w ((F_star ∆ F_cur) ∩ lInfActiveSet F_star w ℓ u d) :=
    mul_lt_mul_of_pos_right hγ_lt_δ hinv_pos
  linarith

/-- Loop invariant for `lInfLoop`: when `fuel ≥ lInfMeasure + 1`, the loop terminates without
running out of fuel, makes at most `calls + lInfMeasure + 1` oracle calls, and returns an exact
optimal deviation vector (or `none` iff infeasible). -/
private theorem lInfLoop_spec (invW : S → ℕ) (ℱ : Finset (Finset S)) (F_star : Finset S)
    (hF_star : F_star ∈ ℱ) (c w : S → ℝ) (hw : ∀ s, 0 < w s)
    (hinv : ∀ s, (w s)⁻¹ = (invW s : ℝ)) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (hord : BoundsOrdered ℓ u) (𝒪 : (S → ℝ) → Finset S) (h𝒪 : IsMinCostOracle ℱ 𝒪)
    (fuel : ℕ) :
    ∀ (d : ℝ) (_hd : lInfInitD w ℓ u ≤ d) (F_cur : Finset S)
      (_hF_cur : F_cur = 𝒪 (c - lInfDev F_star w ℓ u d))
      (_hlower : ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → d ≤ weightedLInfNorm w q)
      (calls : ℕ) (_hfuel : lInfMeasure invW F_star w ℓ u d F_cur + 1 ≤ fuel),
      let run := lInfLoop ℱ F_star c w ℓ u 𝒪 fuel d F_cur calls
      run.oracleCalls ≤ calls + lInfMeasure invW F_star w ℓ u d F_cur + 1 ∧
        match run.result with
        | none => ∀ q, ¬ IsFeasibleDeviation ℱ F_star c ℓ u q
        | some (d_out, p_out) =>
          lInfInitD w ℓ u ≤ d_out ∧
            p_out = lInfDev F_star w ℓ u d_out ∧
            IsLInfOptimal ℱ F_star c w ℓ u p_out ∧
            ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → d_out ≤ weightedLInfNorm w q := by
  induction fuel with
  | zero =>
    intro d _ F_cur _ _ calls hfuel
    omega
  | succ fuel' ih =>
    intro d hd F_cur hF_cur hlower calls hfuel
    classical
    unfold lInfLoop
    dsimp only
    split_ifs with hgt hne
    · set δ_next := lInfStepDelta F_star c w ℓ u d F_cur
      set d_next := d + δ_next
      set F_next := 𝒪 (c - lInfDev F_star w ℓ u d_next)
      have ⟨hδpos, hsub⟩ := lInfStepDelta_pos_and_subset hw hgt hne
      have hd_next : lInfInitD w ℓ u ≤ d_next := hd.trans (by linarith)
      have hF_cur_opt : IsMinCostSolution ℱ F_cur (c - lInfDev F_star w ℓ u d) := by
        rw [hF_cur]; exact h𝒪 _
      have hlower_next : ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q →
          d_next ≤ weightedLInfNorm w q := fun q hq ↦
        add_lInfStepDelta_le_norm_of_feasible hw hord hd hF_cur_opt.1 hgt hne hq (hlower q hq)
      by_cases hgt_next : setCost (c - lInfDev F_star w ℓ u d_next) F_star >
          setCost (c - lInfDev F_star w ℓ u d_next) F_next
      · have hdec := lInfStep_potential_strict_decrease hw hord hd hF_cur_opt (h𝒪 _).1 hgt hne
          hgt_next
        have hmeas_lt : lInfMeasure invW F_star w ℓ u d_next F_next <
            lInfMeasure invW F_star w ℓ u d F_cur :=
          lInfMeasure_lt_of_step hinv hsub hdec
        have hres := ih d_next hd_next F_next rfl hlower_next (calls + 1) (by omega)
        refine ⟨?_, hres.2⟩
        have hcalls := hres.1
        omega
      · unfold lInfLoop
        dsimp only
        split_ifs
        refine ⟨by dsimp only; omega, hd_next, rfl, ?_, hlower_next⟩
        have hmin : IsMinCostSolution ℱ F_star (c - lInfDev F_star w ℓ u d_next) := by
          rw [isMinCostSolution_iff_le_oracle hF_star h𝒪]
          exact not_lt.mp hgt_next
        have hbox : IsWithinBounds ℓ u (lInfDev F_star w ℓ u d_next) :=
          lInfDev_isWithinBounds hord d_next
        have hnorm_le : weightedLInfNorm w (lInfDev F_star w ℓ u d_next) ≤ d_next :=
          weightedLInfNorm_lInfDev_le hw ((lInfInitD_nonneg w ℓ u).trans hd_next)
            (fun s ↦ (bounds_of_lInfInitD_le hw hd_next s).1)
            (fun s ↦ (bounds_of_lInfInitD_le hw hd_next s).2)
        refine ⟨⟨hmin, hbox⟩, fun q hq ↦ hnorm_le.trans (hlower_next q hq)⟩
    · refine ⟨by dsimp only; omega, fun q hq ↦ ?_⟩
      have hF_cur_mem : F_cur ∈ ℱ := by rw [hF_cur]; exact (h𝒪 _).1
      have hfeas_normq : IsFeasibleDeviation ℱ F_star c ℓ u
          (lInfDev F_star w ℓ u (weightedLInfNorm w q)) :=
        lInfDev_isFeasibleDeviation_of_le hw hq le_rfl
      have hle_d : d ≤ weightedLInfNorm w q := hlower q hq
      have hnot_active : ∀ s ∈ F_star ∆ F_cur, s ∉ lInfActiveSet F_star w ℓ u d := fun s hs hS ↦
        hne ⟨s, Finset.mem_inter.mpr ⟨hs, hS⟩⟩
      have heq_u : setCost (lInfDev F_star w ℓ u (weightedLInfNorm w q)) (F_star \ F_cur) =
          setCost (lInfDev F_star w ℓ u d) (F_star \ F_cur) := by
        rw [setCost_def, setCost_def]
        refine Finset.sum_congr rfl fun s hs ↦
          lInfDev_eq_of_notMem_active hw hord hle_d
            (hnot_active s (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hs))))
      have heq_l : setCost (lInfDev F_star w ℓ u (weightedLInfNorm w q)) (F_cur \ F_star) =
          setCost (lInfDev F_star w ℓ u d) (F_cur \ F_star) := by
        rw [setCost_def, setCost_def]
        refine Finset.sum_congr rfl fun s hs ↦
          lInfDev_eq_of_notMem_active hw hord hle_d
            (hnot_active s (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hs))))
      have hq_gap : setCost (c - lInfDev F_star w ℓ u (weightedLInfNorm w q)) F_star -
          setCost (c - lInfDev F_star w ℓ u (weightedLInfNorm w q)) F_cur ≤ 0 :=
        sub_nonpos.mpr (hfeas_normq.1.2 F_cur hF_cur_mem)
      rw [setCost_sub_diff, heq_u, heq_l] at hq_gap
      have hd_gap : 0 < setCost (c - lInfDev F_star w ℓ u d) F_star -
          setCost (c - lInfDev F_star w ℓ u d) F_cur := sub_pos.mpr hgt
      rw [setCost_sub_diff] at hd_gap
      linarith
    · refine ⟨by dsimp only; omega, hd, rfl, ?_, hlower⟩
      have hmin : IsMinCostSolution ℱ F_star (c - lInfDev F_star w ℓ u d) := by
        rw [isMinCostSolution_iff_le_oracle hF_star h𝒪, ← hF_cur]
        exact not_lt.mp hgt
      have hbox : IsWithinBounds ℓ u (lInfDev F_star w ℓ u d) :=
        lInfDev_isWithinBounds hord d
      have hnorm_le : weightedLInfNorm w (lInfDev F_star w ℓ u d) ≤ d :=
        weightedLInfNorm_lInfDev_le hw ((lInfInitD_nonneg w ℓ u).trans hd)
          (fun s ↦ (bounds_of_lInfInitD_le hw hd s).1)
          (fun s ↦ (bounds_of_lInfInitD_le hw hd s).2)
      refine ⟨⟨hmin, hbox⟩, fun q hq ↦ hnorm_le.trans (hlower q hq)⟩

/-- Correctness and pseudo-polynomial oracle-call complexity of `lInfAlgo`: returns an optimal
deviation vector if feasible, `none` if infeasible, and makes at most
`(|S| + 1) · (2 · M + 1) + 1` calls to the optimization oracle `𝒪`, where `(w s)⁻¹ = invW s` and
`M = ∑ s, invW s = ‖w‖₋₁`. -/
theorem lInfAlgo_correct_and_complexity {invW : S → ℕ} {ℱ : Finset (Finset S)}
    {F_star : Finset S} (hF_star : F_star ∈ ℱ) {c w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hinv : ∀ s, (w s)⁻¹ = (invW s : ℝ)) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hord : BoundsOrdered ℓ u) {𝒪 : (S → ℝ) → Finset S} (h𝒪 : IsMinCostOracle ℱ 𝒪) :
    let run := lInfAlgo invW ℱ F_star c w ℓ u 𝒪
    let M := ∑ s : S, invW s
    run.oracleCalls ≤ (Fintype.card S + 1) * (2 * M + 1) + 1 ∧
      match run.result with
      | none => ∀ q, ¬ IsFeasibleDeviation ℱ F_star c ℓ u q
      | some (d_out, p_out) =>
        lInfInitD w ℓ u ≤ d_out ∧
          p_out = lInfDev F_star w ℓ u d_out ∧
          IsLInfOptimal ℱ F_star c w ℓ u p_out ∧
          ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → d_out ≤ weightedLInfNorm w q := by
  classical
  set d₀ := lInfInitD w ℓ u
  set F₀ := 𝒪 (c - lInfDev F_star w ℓ u d₀)
  have hspec := lInfLoop_spec invW ℱ F_star hF_star c w hw hinv ℓ u hord 𝒪 h𝒪
    (lInfMeasure invW F_star w ℓ u d₀ F₀ + 1) d₀ le_rfl F₀ rfl
    (fun q hq ↦ lInfInitD_le_weightedLInfNorm hw hq.2) 1 le_rfl
  set M := ∑ s : S, invW s
  have hmeas_le : lInfMeasure invW F_star w ℓ u d₀ F₀ ≤
      Fintype.card S * (2 * M + 1) + 2 * M := by
    rw [lInfMeasure_def]
    have hcard : (lInfActiveSet F_star w ℓ u d₀).card ≤ Fintype.card S := Finset.card_le_univ _
    have hpot := lInfNatPotential_le invW F_star (lInfActiveSet F_star w ℓ u d₀) F₀
    have hmul : (lInfActiveSet F_star w ℓ u d₀).card * (2 * M + 1) ≤
        Fintype.card S * (2 * M + 1) := Nat.mul_le_mul_right _ hcard
    change (lInfActiveSet F_star w ℓ u d₀).card * (2 * M + 1) +
        lInfNatPotential invW F_star (lInfActiveSet F_star w ℓ u d₀) F₀ ≤
      Fintype.card S * (2 * M + 1) + 2 * M
    omega
  rw [lInfAlgo_def]
  dsimp only
  simp only [d₀, F₀] at hspec hmeas_le
  refine ⟨?_, hspec.2⟩
  have hcalls := hspec.1
  have hrhs : 1 + (Fintype.card S * (2 * M + 1) + 2 * M) + 1 =
      (Fintype.card S + 1) * (2 * M + 1) + 1 := by ring
  omega

/-- Strongly polynomial unit-weight specialization for `w ≡ 1` (`invW ≡ 1`, `‖w‖₋₁ = |S|`),
making at most `(|S| + 1) · (2 · |S| + 1) + 1` oracle calls. -/
theorem lInfAlgo_unitWeight_complexity {ℱ : Finset (Finset S)} {F_star : Finset S}
    (hF_star : F_star ∈ ℱ) {c : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hord : BoundsOrdered ℓ u) {𝒪 : (S → ℝ) → Finset S} (h𝒪 : IsMinCostOracle ℱ 𝒪) :
    let run := lInfAlgo (fun _ ↦ 1) ℱ F_star c (fun _ ↦ 1) ℓ u 𝒪
    run.oracleCalls ≤ (Fintype.card S + 1) * (2 * Fintype.card S + 1) + 1 ∧
      match run.result with
      | none => ∀ q, ¬ IsFeasibleDeviation ℱ F_star c ℓ u q
      | some (_, p_out) => IsLInfOptimal ℱ F_star c (fun _ ↦ 1) ℓ u p_out := by
  have h := lInfAlgo_correct_and_complexity (invW := fun _ : S ↦ 1) hF_star (c := c)
    (w := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hord h𝒪
  have hM : ∑ _s : S, (1 : ℕ) = Fintype.card S := by simp
  refine ⟨by simpa [hM] using h.1, ?_⟩
  cases hres : (lInfAlgo (fun _ ↦ 1) ℱ F_star c (fun _ ↦ 1) ℓ u 𝒪).result with
  | none =>
    have h2 := h.2
    rw [hres] at h2
    exact h2
  | some pair =>
    have h2 := h.2
    rw [hres] at h2
    exact h2.2.2.1

end LInfAlgorithmExecution

section MultiLInf

variable {S : Type*} [Fintype S]

/-- Multiple-cost Newton-type algorithm for the weighted `ℓ_∞`-norm objective: runs `lInfAlgo`
independently on each cost function `cs j` (`j : Fin k`), returning `none` if any subproblem is
infeasible, and otherwise returning `lInfDev F_star w ℓ u d` at `d = max {d₀, dʲ | j : Fin k}`.
-/
noncomputable def multiLInfAlgo {k : ℕ} (invW : S → ℕ) (ℱ : Finset (Finset S)) (F_star : Finset S)
    (cs : Fin k → S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (𝒪 : (S → ℝ) → Finset S) : AlgoRun S := by
  classical
  let runs := fun j : Fin k ↦ lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪
  let totalCalls := ∑ j : Fin k, (runs j).oracleCalls
  exact if hfeas : ∀ j : Fin k, ((runs j).result).isSome then
    let ds : Fin k → ℝ := fun j ↦ ((runs j).result.get (hfeas j)).1
    let d := (insert (lInfInitD w ℓ u) (Finset.univ.image ds)).sup'
      (Finset.insert_nonempty _ _) id
    ⟨some (d, lInfDev F_star w ℓ u d), totalCalls⟩
  else
    ⟨none, totalCalls⟩

/-- Correctness and oracle-call complexity of `multiLInfAlgo`: for any `k : ℕ`, the constrained
multiple-cost inverse optimization problem with `k` cost functions under the weighted `ℓ_∞`-norm
objective is solved using at most `k · ((|S| + 1) · (2 · M + 1) + 1)` calls to `𝒪`. -/
theorem multiLInfAlgo_correct_and_complexity {k : ℕ} {invW : S → ℕ}
    {ℱ : Finset (Finset S)} {F_star : Finset S} (hF_star : F_star ∈ ℱ)
    {cs : Fin k → S → ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hinv : ∀ s, (w s)⁻¹ = (invW s : ℝ)) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hord : BoundsOrdered ℓ u) {𝒪 : (S → ℝ) → Finset S} (h𝒪 : IsMinCostOracle ℱ 𝒪) :
    let run := multiLInfAlgo invW ℱ F_star cs w ℓ u 𝒪
    let M := ∑ s : S, invW s
    run.oracleCalls ≤ k * ((Fintype.card S + 1) * (2 * M + 1) + 1) ∧
      match run.result with
      | none => ∀ q, ¬ IsMultiFeasibleDeviation ℱ F_star cs ℓ u q
      | some (_, p_out) => IsMultiLInfOptimal ℱ F_star cs w ℓ u p_out := by
  classical
  unfold multiLInfAlgo
  dsimp only
  set M := ∑ s : S, invW s
  have hcalls : ∑ j : Fin k, (lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪).oracleCalls ≤
      k * ((Fintype.card S + 1) * (2 * M + 1) + 1) := by
    calc ∑ j : Fin k, (lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪).oracleCalls
        ≤ ∑ _j : Fin k, ((Fintype.card S + 1) * (2 * M + 1) + 1) :=
          Finset.sum_le_sum fun j _ ↦
            (lInfAlgo_correct_and_complexity hF_star hw hinv hord h𝒪).1
      _ = k * ((Fintype.card S + 1) * (2 * M + 1) + 1) := by simp
  split_ifs with hfeas
  · refine ⟨hcalls, ?_⟩
    set ds : Fin k → ℝ := fun j ↦
      ((lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪).result.get (hfeas j)).1
    set d := (insert (lInfInitD w ℓ u) (Finset.univ.image ds)).sup'
      (Finset.insert_nonempty _ _) id
    have hd_init : lInfInitD w ℓ u ≤ d :=
      Finset.le_sup' (f := id) (Finset.mem_insert_self _ _)
    have hdj_le : ∀ j : Fin k, ds j ≤ d := fun j ↦
      Finset.le_sup' (f := id)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ds (Finset.mem_univ j)))
    have hsub : ∀ j : Fin k,
        IsLInfOptimal ℱ F_star (cs j) w ℓ u (lInfDev F_star w ℓ u (ds j)) ∧
        ∀ q, IsFeasibleDeviation ℱ F_star (cs j) ℓ u q → ds j ≤ weightedLInfNorm w q := by
      intro j
      have hsp := (lInfAlgo_correct_and_complexity (c := cs j) hF_star hw hinv hord h𝒪).2
      have hres : (lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪).result =
          some ((lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪).result.get (hfeas j)) :=
        (Option.some_get (hfeas j)).symm
      rw [hres] at hsp
      obtain ⟨_, hp_eq, hopt, hlow⟩ := hsp
      rw [hp_eq] at hopt
      exact ⟨hopt, hlow⟩
    have hmin_all : ∀ j : Fin k, IsMinCostSolution ℱ F_star (cs j - lInfDev F_star w ℓ u d) :=
      fun j ↦ (lInfDev_feasible_of_le hw (hsub j).1.1 (hdj_le j)).1
    have hbox : IsWithinBounds ℓ u (lInfDev F_star w ℓ u d) := lInfDev_isWithinBounds hord d
    have hnorm_le : weightedLInfNorm w (lInfDev F_star w ℓ u d) ≤ d :=
      weightedLInfNorm_lInfDev_le hw ((lInfInitD_nonneg w ℓ u).trans hd_init)
        (fun s ↦ (bounds_of_lInfInitD_le hw hd_init s).1)
        (fun s ↦ (bounds_of_lInfInitD_le hw hd_init s).2)
    refine ⟨⟨hmin_all, hbox⟩, fun q hq ↦ ?_⟩
    have hd_le_q : d ≤ weightedLInfNorm w q := by
      rw [Finset.sup'_le_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at hx ⊢
      rcases hx with rfl | ⟨j, rfl⟩
      · exact lInfInitD_le_weightedLInfNorm hw hq.2
      · exact (hsub j).2 q ⟨hq.1 j, hq.2⟩
    exact hnorm_le.trans hd_le_q
  · refine ⟨hcalls, fun q hq ↦ ?_⟩
    push Not at hfeas
    obtain ⟨j, hj⟩ := hfeas
    have hnone : (lInfAlgo invW ℱ F_star (cs j) w ℓ u 𝒪).result = none :=
      Option.not_isSome_iff_eq_none.mp hj
    have hsp := (lInfAlgo_correct_and_complexity (c := cs j) hF_star hw hinv hord h𝒪).2
    rw [hnone] at hsp
    exact hsp q ⟨hq.1 j, hq.2⟩

end MultiLInf

end Papers.arxiv_2302_13411
