module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Pham Tien Son, Nguyen Minh
   Tung, Nguyen Van Tuyen, "Coderivatives at infinity of set-valued mappings", arXiv:2311.18370,
   https://arxiv.org/abs/2311.18370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18370.Defs
public import Papers.arxiv_2311_18370.FiniteDimNormalAndSec2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2311_18370.FermatRuleAtInf

/-!
# Example 5.4(i) and Repaired Unconstrained Fermat Rule Verification

Formalization of Example 5.4(i) (`main.tex:1338–1356`) from Kim, Pham, Tung, and Tuyen
(`arXiv:2311.18370`), together with the non-closed-graph observation at `(0, 0)` and the
closed-graph repair `ex54iRepairedMap`, verified under standard Lean axioms:

- **Example 5.4(i)** (`ex54iMap`): `0 ∈ cl F(ℝ) \ F(ℝ)` is a weak efficient value for
  `K = ℝ₊`, `N_{gph F}(∞, 0) = {0} × (-∞, 0]`, `D*F(∞, 0)(v) = {0}` for `v ≥ 0` and `∅` for
  `v < 0`, and `c* = 1 ∈ K⁺ \ {0}` satisfies `0 ∈ D*F(∞, 0)(1)`.
- **Closed-graph discrepancy & repair** (`not_isClosed_graph_ex54iMap`,
  `isLocallyClosedAtInf_graph_ex54iMap_zero`, `ex54iRepairedMap`,
  `isClosed_graph_ex54iRepairedMap`, `fermat_rule_atInf_ex54iRepairedMap`): `ex54iMap` jumps at
  `x = 0` (`1/(k+1) ↦ 1/(k+1)² → (0, 0) ∉ gph ex54iMap`) so `graph ex54iMap` is only locally
  closed at `(∞, 0)` rather than globally closed; shifting the positive branch to `x² + 1`
  (`ex54iRepairedMap`) yields a globally closed graph and invokes `fermat_rule_atInf_univ`.

## Main declarations

- `Papers.arxiv_2311_18370.ex54iMap`,
  `Papers.arxiv_2311_18370.isWeakEfficientValue_ex54iMap_zero`,
  `Papers.arxiv_2311_18370.normalConeAtInf_graph_ex54iMap_zero`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_ex54iMap_zero`,
  `Papers.arxiv_2311_18370.one_mem_posPolarCone_Ici_zero`,
  `Papers.arxiv_2311_18370.zero_mem_coderivativeAtInf_ex54iMap_zero_one`,
  `Papers.arxiv_2311_18370.not_isClosed_graph_ex54iMap`,
  `Papers.arxiv_2311_18370.isLocallyClosedAtInf_graph_ex54iMap_zero`,
  `Papers.arxiv_2311_18370.ex54iRepairedMap`,
  `Papers.arxiv_2311_18370.isClosed_graph_ex54iRepairedMap`,
  `Papers.arxiv_2311_18370.fermat_rule_atInf_ex54iRepairedMap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 5, Example 5.4(i) (`lines 1338–1356`).

## Formalization Notes

See `README.md#formalization-notes` Item 8 (`main.tex:1340–1346`): `ex54iMap` fails global
closedness of its graph at `(0, 0)`, though it remains locally closed at `(∞, 0)`; replacing
`{x²}` with `{x² + 1}` for `x > 0` (`ex54iRepairedMap`) restores global closedness.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Local Helpers -/

section Helpers

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma mem_prodFrechetNormalCone_iff_exists_pos
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} {x u : H₁} {y v : H₂} :
    (u, v) ∈ prodFrechetNormalCone Ω (x, y) ↔
      (x, y) ∈ Ω ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x' y', (x', y') ∈ Ω → ‖x' - x‖ < δ → ‖y' - y‖ < δ →
          ⟪u, x' - x⟫_ℝ + ⟪v, y' - y⟫_ℝ ≤ ε * max ‖x' - x‖ ‖y' - y‖ := by
  rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  change ({p : H₁ × H₂ | prodInnerCLM u v (p - (x, y)) ≤ ε * ‖p - (x, y)‖} ∈ 𝓝[Ω] (x, y)) ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x' y' hmem hx' hy' ↦ ?_⟩
    have hball : (x', y') ∈ Metric.ball (x, y) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hx' hy'
    have hp := h ⟨hball, hmem⟩
    simpa [Prod.norm_def, prodInnerCLM_apply] using hp
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun ⟨x', y'⟩ ⟨hball, hmem⟩ ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hball
    have hp := h x' y' hmem hball.1 hball.2
    simpa [Prod.norm_def, prodInnerCLM_apply] using hp

private lemma mem_prodFrechetNormalCone_real_iff {Ω : Set (ℝ × ℝ)} {x u y v : ℝ} :
    (u, v) ∈ prodFrechetNormalCone Ω (x, y) ↔
      (x, y) ∈ Ω ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x' y', (x', y') ∈ Ω → |x' - x| < δ → |y' - y| < δ →
          u * (x' - x) + v * (y' - y) ≤ ε * max |x' - x| |y' - y| := by
  rw [mem_prodFrechetNormalCone_iff_exists_pos]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₃_congr fun x' y' _ ↦ ?_
  simp only [Real.norm_eq_abs, RCLike.inner_apply', RCLike.conj_to_real]

private lemma mem_prodFrechetNormalCone_real_of_nonpos
    {Ω : Set (ℝ × ℝ)} {x u y v : ℝ} (hxy : (x, y) ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ x' y', (x', y') ∈ Ω → |x' - x| < δ → |y' - y| < δ →
      u * (x' - x) + v * (y' - y) ≤ 0) :
    (u, v) ∈ prodFrechetNormalCone Ω (x, y) :=
  mem_prodFrechetNormalCone_real_iff.2 ⟨hxy, fun _ hε ↦ ⟨δ, hδ, fun x' y' h1 h2 h3 ↦
    (hle x' y' h1 h2 h3).trans (mul_nonneg hε.le (le_max_of_le_left (abs_nonneg _)))⟩⟩

private lemma fst_eq_zero_of_prodFrechetNormalCone_horiz
    {Ω : Set (ℝ × ℝ)} {x u y v : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hhoriz : ∀ x', |x' - x| < δ → (x', y) ∈ Ω)
    (hmem : (u, v) ∈ prodFrechetNormalCone Ω (x, y)) : u = 0 := by
  rw [mem_prodFrechetNormalCone_real_iff] at hmem
  have hle : ∀ ε > (0 : ℝ), |u| ≤ ε := fun ε hε ↦ by
    obtain ⟨δ', hδ', hineq⟩ := hmem.2 ε hε
    let s : ℝ := min (δ / 2) (δ' / 2)
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hsδ' : s < δ' := (min_le_right _ _).trans_lt (half_lt_self hδ')
    have hpos := hineq (x + s) y (hhoriz (x + s) (by simpa [abs_of_pos hs] using hsδ))
      (by simpa [abs_of_pos hs] using hsδ') (by simpa using hδ')
    have hneg := hineq (x - s) y (hhoriz (x - s) (by simpa [abs_of_pos hs] using hsδ))
      (by simpa [abs_of_pos hs] using hsδ') (by simpa using hδ')
    simp only [add_sub_cancel_left, sub_sub_cancel_left, sub_self, abs_zero, abs_neg,
      (abs_of_pos hs), mul_zero, add_zero, max_eq_left hs.le] at hpos hneg
    have h1 : u ≤ ε := le_of_mul_le_mul_right hpos hs
    have h2 : -u ≤ ε := le_of_mul_le_mul_right (by linarith : (-u) * s ≤ ε * s) hs
    exact abs_le.2 ⟨by linarith, h1⟩
  by_contra hu
  have hlt := hle (|u| / 2) (half_pos (abs_pos.2 hu))
  linarith [abs_pos.2 hu]

private lemma snd_eq_zero_of_prodFrechetNormalCone_vert
    {Ω : Set (ℝ × ℝ)} {x u y v : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hvert : ∀ y', |y' - y| < δ → (x, y') ∈ Ω)
    (hmem : (u, v) ∈ prodFrechetNormalCone Ω (x, y)) : v = 0 := by
  rw [mem_prodFrechetNormalCone_real_iff] at hmem
  have hle : ∀ ε > (0 : ℝ), |v| ≤ ε := fun ε hε ↦ by
    obtain ⟨δ', hδ', hineq⟩ := hmem.2 ε hε
    let s : ℝ := min (δ / 2) (δ' / 2)
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hsδ' : s < δ' := (min_le_right _ _).trans_lt (half_lt_self hδ')
    have hpos := hineq x (y + s) (hvert (y + s) (by simpa [abs_of_pos hs] using hsδ))
      (by simpa using hδ') (by simpa [abs_of_pos hs] using hsδ')
    have hneg := hineq x (y - s) (hvert (y - s) (by simpa [abs_of_pos hs] using hsδ))
      (by simpa using hδ') (by simpa [abs_of_pos hs] using hsδ')
    simp only [sub_self, mul_zero, add_sub_cancel_left, sub_sub_cancel_left, zero_add,
      abs_zero, abs_neg, (abs_of_pos hs), max_eq_right hs.le] at hpos hneg
    have h1 : v ≤ ε := le_of_mul_le_mul_right hpos hs
    have h2 : -v ≤ ε := le_of_mul_le_mul_right (by linarith : (-v) * s ≤ ε * s) hs
    exact abs_le.2 ⟨by linarith, h1⟩
  by_contra hv
  have hlt := hle (|v| / 2) (half_pos (abs_pos.2 hv))
  linarith [abs_pos.2 hv]

private lemma eq_zero_of_prodFrechetNormalCone_nhds
    {Ω : Set (ℝ × ℝ)} {x u y v : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ x' y', |x' - x| < δ → |y' - y| < δ → (x', y') ∈ Ω)
    (hmem : (u, v) ∈ prodFrechetNormalCone Ω (x, y)) : u = 0 ∧ v = 0 :=
  ⟨fst_eq_zero_of_prodFrechetNormalCone_horiz hδ (fun x' hx' ↦ hball x' y hx' (by simpa)) hmem,
   snd_eq_zero_of_prodFrechetNormalCone_vert hδ (fun y' hy' ↦ hball x y' (by simpa) hy') hmem⟩

end Helpers

/-! ### Example 5.4(i) (`main.tex:1339–1356`) -/

section Example54i

/-- Set-valued mapping `F(x) = [eˣ, +∞)` for `x ≤ 0`, `{x²}` otherwise (Example 5.4(i)). -/
noncomputable def ex54iMap : ℝ → Set ℝ := fun x ↦ if x ≤ 0 then Set.Ici (Real.exp x) else {x ^ 2}

theorem ex54iMap_def :
    ex54iMap = fun x ↦ if x ≤ 0 then Set.Ici (Real.exp x) else {x ^ 2} := by rfl

@[simp]
theorem ex54iMap_apply (x : ℝ) :
    ex54iMap x = if x ≤ 0 then Set.Ici (Real.exp x) else {x ^ 2} := by rfl

theorem mem_ex54iMap_iff {x y : ℝ} :
    y ∈ ex54iMap x ↔ (x ≤ 0 ∧ Real.exp x ≤ y) ∨ (0 < x ∧ y = x ^ 2) := by
  by_cases h : x ≤ 0
  · simp [ex54iMap, h, not_lt_of_ge h]
  · simp [ex54iMap, h, lt_of_not_ge h]

/-- `0 ∉ F(ℝ)` for `F = ex54iMap`. -/
theorem zero_notMem_image_ex54iMap : (0 : ℝ) ∉ SetValuedMap.image ex54iMap Set.univ := by
  intro h
  obtain ⟨x, _, hxmem⟩ := SetValuedMap.mem_image_iff.1 h
  rcases mem_ex54iMap_iff.1 hxmem with ⟨_, hexp⟩ | ⟨hxpos, hsq⟩
  · linarith [Real.exp_pos x]
  · have : 0 < x ^ 2 := sq_pos_of_pos hxpos; linarith

/-- `0` is a weak efficient value for `F = ex54iMap`, `Ω = ℝ`, `K = [0, ∞)`. -/
theorem isWeakEfficientValue_ex54iMap_zero :
    IsWeakEfficientValue ex54iMap Set.univ (Set.Ici (0 : ℝ)) 0 := by
  rw [isWeakEfficientValue_iff]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.2 tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨Real.exp (-(N : ℝ)), SetValuedMap.mem_image_iff.2 ⟨-(N : ℝ), mem_univ _, ?_⟩, ?_⟩
    · exact mem_ex54iMap_iff.2 (Or.inl ⟨by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)], le_rfl⟩)
    · simpa [dist_comm] using Metric.mem_ball.1 (hN N le_rfl)
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨w, hw, rfl⟩ hy
    rw [interior_Ici, mem_Ioi] at hw
    obtain ⟨x, _, hxy⟩ := SetValuedMap.mem_image_iff.1 hy
    rcases mem_ex54iMap_iff.1 hxy with ⟨_, hexp⟩ | ⟨hxpos, hsq⟩
    · linarith [Real.exp_pos x]
    · nlinarith

private lemma exp_prodFrechetNormalCone_rel {x u v : ℝ} (hx : x < -1)
    (hmem : (u, v) ∈ prodFrechetNormalCone (SetValuedMap.graph ex54iMap) (x, Real.exp x)) :
    v ≤ 0 ∧ u = -v * Real.exp x := by
  have hv_le : v ≤ 0 := by
    by_contra hv_gt
    push Not at hv_gt
    obtain ⟨δ, hδ, hineq⟩ := (mem_prodFrechetNormalCone_real_iff.1 hmem).2 (v / 2) (half_pos hv_gt)
    let s : ℝ := min (δ / 2) 1
    have hs : 0 < s := lt_min (half_pos hδ) one_pos
    have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hmem_s : (x, Real.exp x + s) ∈ SetValuedMap.graph ex54iMap :=
      mem_ex54iMap_iff.2 (Or.inl ⟨by linarith, by linarith⟩)
    have hp := hineq x (Real.exp x + s) hmem_s (by simpa using hδ)
      (by simpa [add_sub_cancel_left, (abs_of_pos hs)] using hsδ)
    simp only [sub_self, mul_zero, add_sub_cancel_left, zero_add, abs_zero, (abs_of_pos hs),
      max_eq_right hs.le] at hp
    have : v ≤ v / 2 := le_of_mul_le_mul_right hp hs
    linarith
  refine ⟨hv_le, ?_⟩
  have hzero : ∀ ε > (0 : ℝ), |u + v * Real.exp x| ≤ ε := fun ε hε ↦ by
    let C : ℝ := Real.exp x + 2
    have hC : 0 < C := by positivity
    let ε' : ℝ := ε / (2 * C)
    let η : ℝ := min (ε / (2 * (|v| + 1))) 1
    have hη_pos : 0 < η := lt_min (by positivity) one_pos
    obtain ⟨δ, hδ, hineq⟩ := (mem_prodFrechetNormalCone_real_iff.1 hmem).2 ε' (by positivity)
    have hderiv := Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto.1 (Real.hasDerivAt_exp x)) η hη_pos
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 hderiv
    let s : ℝ := min (min (δ / 2) (δ₁ / 2)) (min (1 / 2) (δ / (2 * C)))
    have hs : 0 < s :=
      lt_min (lt_min (half_pos hδ) (half_pos hδ₁)) (lt_min (by norm_num) (by positivity))
    have hsδ : s < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    have hsδ₁ : s < δ₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)
    have hs_half : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hs_C : C * s < δ := by
      have : s ≤ δ / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
      calc C * s ≤ C * (δ / (2 * C)) := mul_le_mul_of_nonneg_left this hC.le
        _ = δ / 2 := by field_simp [hC.ne']
        _ < δ := half_lt_self hδ
    have happrox : ∀ y : ℝ, |y - x| = s →
        |Real.exp y - Real.exp x - (y - x) * Real.exp x| ≤ η * s ∧
          |Real.exp y - Real.exp x| ≤ C * s := fun y hy ↦ by
      have hy₁ : y ∈ Metric.ball x δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, hy]; exact hsδ₁
      have hbd : dist (‖y - x‖⁻¹ * ‖Real.exp y - Real.exp x - (y - x) • Real.exp x‖) 0 < η :=
        hball₁ hy₁
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbd
      have hmul_inv : s⁻¹ * |Real.exp y - Real.exp x - (y - x) * Real.exp x| < η := by
        simpa [Real.norm_eq_abs, hy, smul_eq_mul] using hbd
      have hle1 : |Real.exp y - Real.exp x - (y - x) * Real.exp x| ≤ η * s := by
        calc |Real.exp y - Real.exp x - (y - x) * Real.exp x|
            = s * (s⁻¹ * |Real.exp y - Real.exp x - (y - x) * Real.exp x|) := by
              field_simp [hs.ne']
          _ ≤ s * η := mul_le_mul_of_nonneg_left hmul_inv.le hs.le
          _ = η * s := mul_comm s η
      have htri : |Real.exp y - Real.exp x| ≤
          |Real.exp y - Real.exp x - (y - x) * Real.exp x| + |(y - x) * Real.exp x| := by
        have := abs_add_le (Real.exp y - Real.exp x - (y - x) * Real.exp x) ((y - x) * Real.exp x)
        simpa [sub_add_cancel] using this
      have hη1 : η ≤ 1 := min_le_right _ _
      have hC_eq : C = Real.exp x + 2 := rfl
      have hbd2 : |(y - x) * Real.exp x| = s * Real.exp x := by
        rw [abs_mul, hy, abs_of_pos (Real.exp_pos x)]
      refine ⟨hle1, ?_⟩
      nlinarith [Real.exp_pos x]
    obtain ⟨hap_pos, hdiff_pos⟩ := happrox (x + s) (by rw [add_sub_cancel_left, abs_of_pos hs])
    obtain ⟨hap_neg, hdiff_neg⟩ :=
      happrox (x - s) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs])
    have hp_pos := hineq (x + s) (Real.exp (x + s))
      (mem_ex54iMap_iff.2 (Or.inl ⟨by linarith, le_rfl⟩))
      (by simpa [abs_of_pos hs] using hsδ) (hdiff_pos.trans_lt hs_C)
    have hp_neg := hineq (x - s) (Real.exp (x - s))
      (mem_ex54iMap_iff.2 (Or.inl ⟨by linarith, le_rfl⟩))
      (by simpa [abs_neg, (abs_of_pos hs)] using hsδ) (hdiff_neg.trans_lt hs_C)
    have hrhs_pos : ε' * max |(x + s) - x| |Real.exp (x + s) - Real.exp x| ≤ (ε / 2) * s := by
      have hmax : max |(x + s) - x| |Real.exp (x + s) - Real.exp x| ≤ C * s := by
        rw [add_sub_cancel_left, abs_of_pos hs]
        exact max_le (by have : C = Real.exp x + 2 := rfl; nlinarith [Real.exp_pos x]) hdiff_pos
      calc ε' * max |(x + s) - x| |Real.exp (x + s) - Real.exp x| ≤ ε' * (C * s) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = (ε / 2) * s := by dsimp [ε']; field_simp [hC.ne']
    have hrhs_neg : ε' * max |(x - s) - x| |Real.exp (x - s) - Real.exp x| ≤ (ε / 2) * s := by
      have hmax : max |(x - s) - x| |Real.exp (x - s) - Real.exp x| ≤ C * s := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs]
        exact max_le (by have : C = Real.exp x + 2 := rfl; nlinarith [Real.exp_pos x]) hdiff_neg
      calc ε' * max |(x - s) - x| |Real.exp (x - s) - Real.exp x| ≤ ε' * (C * s) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = (ε / 2) * s := by dsimp [ε']; field_simp [hC.ne']
    have hvη : |v| * η ≤ ε / 2 := by
      have hη_le : η ≤ ε / (2 * (|v| + 1)) := min_le_left _ _
      have hpos_v : 0 < 2 * (|v| + 1) := by positivity
      calc |v| * η ≤ |v| * (ε / (2 * (|v| + 1))) := mul_le_mul_of_nonneg_left hη_le (abs_nonneg v)
        _ ≤ (|v| + 1) * (ε / (2 * (|v| + 1))) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = ε / 2 := by field_simp [hpos_v.ne']
    have hv_pos_bd : -v * (Real.exp (x + s) - Real.exp x - s * Real.exp x) ≤ (ε / 2) * s := by
      have h1 : -v * (Real.exp (x + s) - Real.exp x - s * Real.exp x) ≤
          |v| * |Real.exp (x + s) - Real.exp x - s * Real.exp x| := by
        rw [← abs_neg v]; exact le_trans (le_abs_self _) (by rw [abs_mul])
      have h2 : |Real.exp (x + s) - Real.exp x - s * Real.exp x| ≤ η * s := by
        simpa [add_sub_cancel_left] using hap_pos
      calc -v * (Real.exp (x + s) - Real.exp x - s * Real.exp x)
          ≤ |v| * (η * s) := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg v))
        _ = (|v| * η) * s := by ring
        _ ≤ (ε / 2) * s := mul_le_mul_of_nonneg_right hvη hs.le
    have hv_neg_bd : -v * (Real.exp (x - s) - Real.exp x - (-s) * Real.exp x) ≤ (ε / 2) * s := by
      have h1 : -v * (Real.exp (x - s) - Real.exp x - (-s) * Real.exp x) ≤
          |v| * |Real.exp (x - s) - Real.exp x - (-s) * Real.exp x| := by
        rw [← abs_neg v]; exact le_trans (le_abs_self _) (by rw [abs_mul])
      have h2 : |Real.exp (x - s) - Real.exp x - (-s) * Real.exp x| ≤ η * s := by
        simpa [sub_sub_cancel_left] using hap_neg
      calc -v * (Real.exp (x - s) - Real.exp x - (-s) * Real.exp x)
          ≤ |v| * (η * s) := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg v))
        _ = (|v| * η) * s := by ring
        _ ≤ (ε / 2) * s := mul_le_mul_of_nonneg_right hvη hs.le
    have hu_up : u + v * Real.exp x ≤ ε := by
      have hp1 : u * s + v * (Real.exp (x + s) - Real.exp x) ≤ (ε / 2) * s := by
        rw [add_sub_cancel_left] at hp_pos hrhs_pos; exact hp_pos.trans hrhs_pos
      have hid : (u + v * Real.exp x) * s =
          (u * s + v * (Real.exp (x + s) - Real.exp x)) +
            (-v * (Real.exp (x + s) - Real.exp x - s * Real.exp x)) := by ring
      exact le_of_mul_le_mul_right (by linarith) hs
    have hu_dn : -(u + v * Real.exp x) ≤ ε := by
      have hp2 : u * (-s) + v * (Real.exp (x - s) - Real.exp x) ≤ (ε / 2) * s := by
        rw [sub_sub_cancel_left] at hp_neg hrhs_neg; exact hp_neg.trans hrhs_neg
      have hid : -(u + v * Real.exp x) * s =
          (u * (-s) + v * (Real.exp (x - s) - Real.exp x)) +
            (-v * (Real.exp (x - s) - Real.exp x - (-s) * Real.exp x)) := by ring
      exact le_of_mul_le_mul_right (by linarith) hs
    exact abs_le.2 ⟨by linarith, hu_up⟩
  by_contra hne
  have hne' : u + v * Real.exp x ≠ 0 :=
    fun h0 ↦ hne (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h0)
  have hlt := hzero (|u + v * Real.exp x| / 2) (half_pos (abs_pos.2 hne'))
  linarith [abs_pos.2 hne']

/-- Normal cone at `(∞, 0)` to `graph ex54iMap` equals `{0} × (-∞, 0]`. -/
theorem normalConeAtInf_graph_ex54iMap_zero :
    normalConeAtInf (SetValuedMap.graph ex54iMap) 0 = {(0 : ℝ)} ×ˢ Set.Iic (0 : ℝ) := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff, mem_Iic]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (1 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds 0 one_pos))
    have hev_neg : ∀ᶠ k in atTop, xk k < -1 ∧ vk k ≤ 0 ∧
        (yk k = Real.exp (xk k) → uk k = -vk k * Real.exp (xk k)) ∧
        (Real.exp (xk k) < yk k → uk k = 0 ∧ vk k = 0) :=
      eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ by
        have hx1 : 1 < |xk k| := by
          simpa [Real.norm_eq_abs] using hN₁ k ((le_max_left N₁ N₂).trans hk)
        have hy1 : |yk k| < 1 := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
            hN₂ k ((le_max_right N₁ N₂).trans hk)
        have hgk : (xk k, yk k) ∈ SetValuedMap.graph ex54iMap :=
          (mem_prodFrechetNormalCone_real_iff.1 (hmem k)).1
        change yk k ∈ ex54iMap (xk k) at hgk
        rcases mem_ex54iMap_iff.1 hgk with ⟨hxle, hexp⟩ | ⟨hxpos, hyeq⟩
        · have hxk_lt : xk k < -1 := by
            have hxneg : xk k < 0 := lt_of_le_of_ne hxle fun h0 ↦ by
              rw [h0, abs_zero] at hx1; linarith
            linarith [abs_of_neg hxneg]
          rcases eq_or_lt_of_le hexp with heq | hlt
          · have hmk := hmem k
            rw [← heq] at hmk
            have hrel := exp_prodFrechetNormalCone_rel hxk_lt hmk
            exact ⟨hxk_lt, hrel.1, fun _ ↦ hrel.2, fun hgt ↦ absurd heq hgt.ne⟩
          · have hball : ∃ δ > 0, ∀ x' y', |x' - xk k| < δ → |y' - yk k| < δ →
                (x', y') ∈ SetValuedMap.graph ex54iMap := by
              obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousAt_iff.1
                Real.continuous_exp.continuousAt ((yk k - Real.exp (xk k)) / 3) (by linarith)
              refine ⟨min (min δ₁ ((yk k - Real.exp (xk k)) / 3)) ((-1 - xk k) / 2),
                lt_min (lt_min hδ₁ (by linarith)) (by linarith), fun x' y' hx' hy' ↦ ?_⟩
              have hx'_neg : x' ≤ 0 := by
                linarith [abs_lt.1 hx', min_le_right (min δ₁ ((yk k - Real.exp (xk k)) / 3))
                  ((-1 - xk k) / 2)]
              have hexp_x' : Real.exp x' - Real.exp (xk k) < (yk k - Real.exp (xk k)) / 3 := by
                have hd : dist x' (xk k) < δ₁ := by
                  rw [dist_eq_norm, Real.norm_eq_abs]
                  exact hx'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
                have hde := hδ₁_le hd
                rw [Real.dist_eq] at hde
                exact (abs_lt.1 hde).2
              have hy'_gt : yk k - (yk k - Real.exp (xk k)) / 3 < y' := by
                have := (abs_lt.1 hy').1
                have := min_le_left (min δ₁ ((yk k - Real.exp (xk k)) / 3)) ((-1 - xk k) / 2)
                have := min_le_right δ₁ ((yk k - Real.exp (xk k)) / 3)
                linarith
              exact mem_ex54iMap_iff.2 (Or.inl ⟨hx'_neg, by linarith⟩)
            obtain ⟨δ, hδ, hball_mem⟩ := hball
            have hz := eq_zero_of_prodFrechetNormalCone_nhds hδ hball_mem (hmem k)
            exact ⟨hxk_lt, hz.2.le, fun heq ↦ absurd heq hlt.ne', fun _ ↦ hz⟩
        · exfalso
          rw [abs_of_pos hxpos] at hx1
          have hsq : 1 < (xk k) ^ 2 := by nlinarith
          linarith [abs_lt.1 hy1]⟩
    have hv_le : v ≤ 0 := le_of_tendsto hv (hev_neg.mono fun _ h ↦ h.2.1)
    have hxk_atBot : Tendsto xk atTop atBot := by
      rw [tendsto_atBot]
      intro b
      rw [eventually_atTop]
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (max (-b) 1)))
      obtain ⟨K, hK⟩ := eventually_atTop.1 hev_neg
      refine ⟨max M K, fun k hk ↦ ?_⟩
      have hxb : max (-b) 1 < |xk k| := by
        simpa [Real.norm_eq_abs] using hM k ((le_max_left M K).trans hk)
      have hxneg : xk k < 0 := by linarith [(hK k ((le_max_right M K).trans hk)).1]
      rw [abs_of_neg hxneg] at hxb
      linarith [le_max_left (-b) 1]
    have hexp_lim : Tendsto (fun k ↦ Real.exp (xk k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hxk_atBot
    have huk_bound : ∀ᶠ k in atTop, |uk k| ≤ |vk k| * Real.exp (xk k) :=
      hev_neg.mono fun k h ↦ by
        rcases eq_or_lt_of_le (show Real.exp (xk k) ≤ yk k from by
          have hgk : (xk k, yk k) ∈ SetValuedMap.graph ex54iMap :=
            (mem_prodFrechetNormalCone_real_iff.1 (hmem k)).1
          rcases mem_ex54iMap_iff.1 hgk with ⟨_, hexp⟩ | ⟨hxpos, _⟩
          · exact hexp
          · linarith [h.1]) with heq | hlt
        · rw [h.2.2.1 heq.symm, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        · rw [(h.2.2.2 hlt).1, abs_zero]
          exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hzero_lim : Tendsto (fun k ↦ |vk k| * Real.exp (xk k)) atTop (𝓝 0) := by
      simpa [mul_zero] using hv.abs.mul hexp_lim
    have hu_abs : Tendsto (fun k ↦ |uk k|) atTop (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) huk_bound hzero_lim
    exact ⟨abs_eq_zero.1 (tendsto_nhds_unique hu.abs hu_abs), hv_le⟩
  · rintro ⟨rfl, hv⟩
    have hneg : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 2)) atTop atBot :=
      tendsto_neg_atBot_iff.2 (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ⟨fun k : ℕ ↦ -((k : ℝ) + 2), fun k : ℕ ↦ Real.exp (-((k : ℝ) + 2)),
      fun k : ℕ ↦ -v * Real.exp (-((k : ℝ) + 2)), fun _ ↦ v, fun k ↦ ?_, ?_,
      Real.tendsto_exp_atBot.comp hneg,
      by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-v),
      tendsto_const_nhds⟩
    · refine mem_prodFrechetNormalCone_real_of_nonpos
        (mem_ex54iMap_iff.2 (Or.inl ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], le_rfl⟩))
        one_pos fun x' y' hmem hx' _ ↦ ?_
      change y' ∈ ex54iMap x' at hmem
      have hx'_le : x' ≤ 0 := by linarith [abs_lt.1 hx', (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hy'_ge : Real.exp x' ≤ y' := by
        rcases mem_ex54iMap_iff.1 hmem with ⟨_, hexp⟩ | ⟨hx'pos, _⟩
        · exact hexp
        · linarith
      let xk : ℝ := -((k : ℝ) + 2)
      have hconv : Real.exp xk + Real.exp xk * (x' - xk) ≤ y' := by
        have hexp_add : Real.exp x' = Real.exp xk * Real.exp (x' - xk) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : 1 + (x' - xk) ≤ Real.exp (x' - xk) := by linarith [Real.add_one_le_exp (x' - xk)]
        have h2 : Real.exp xk * (1 + (x' - xk)) ≤ Real.exp x' := by
          rw [hexp_add]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        linarith
      have hmul : v * (y' - Real.exp xk) ≤ v * (Real.exp xk * (x' - xk)) :=
        mul_le_mul_of_nonpos_left (by linarith) hv
      change (-v * Real.exp xk) * (x' - xk) + v * (y' - Real.exp xk) ≤ 0
      linarith
    · have hnorm : ∀ k : ℕ, ‖-((k : ℝ) + 2)‖ = (k : ℝ) + 2 := fun k ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Exact coderivative of `ex54iMap` at `(∞, 0)`: `{0}` for `0 ≤ v` and `∅` for `v < 0`. -/
theorem coderivativeAtInf_ex54iMap_zero :
    ∀ v : ℝ, coderivativeAtInf ex54iMap 0 v = if 0 ≤ v then {0} else ∅ := by
  intro v
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_ex54iMap_zero,
    mem_prod, mem_singleton_iff, mem_Iic]
  split_ifs with hv
  · simp [hv]
  · simp [hv]

/-- Multiplier `1` lies in `K⁺ \ {0}` for `K = [0, ∞)`. -/
theorem one_mem_posPolarCone_Ici_zero :
    (1 : ℝ) ∈ posPolarCone (Set.Ici (0 : ℝ)) \ {0} := by
  refine ⟨mem_posPolarCone_iff.2 fun y hy ↦ ?_, one_ne_zero⟩
  rw [RCLike.inner_apply', RCLike.conj_to_real, one_mul]
  exact hy

/-- `0 ∈ D*F(∞, 0)(1)` for `F = ex54iMap`. -/
theorem zero_mem_coderivativeAtInf_ex54iMap_zero_one :
    (0 : ℝ) ∈ coderivativeAtInf ex54iMap 0 1 := by
  rw [coderivativeAtInf_ex54iMap_zero 1, ite_eq_left_iff.mpr (fun h ↦ absurd zero_le_one h)]
  rfl

/-- `graph ex54iMap` is not globally closed (`(1/(k+1), 1/(k+1)²) → (0, 0) ∉ graph ex54iMap`). -/
theorem not_isClosed_graph_ex54iMap : ¬ IsClosed (SetValuedMap.graph ex54iMap) := by
  intro hc
  have hlim : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹, (((k : ℝ) + 1)⁻¹) ^ 2))
      atTop (𝓝 (0, 0)) :=
    tendsto_inv_nat_add_one.prodMk_nhds
      (by simpa only [zero_pow two_ne_zero] using tendsto_inv_nat_add_one.pow 2)
  have hmem : (0, 0) ∈ SetValuedMap.graph ex54iMap := hc.mem_of_tendsto hlim <| .of_forall fun k ↦
    mem_ex54iMap_iff.2 (Or.inr ⟨by positivity, rfl⟩)
  rcases mem_ex54iMap_iff.1 hmem with ⟨_, h⟩ | ⟨h, _⟩
  · linarith [Real.exp_pos 0]
  · exact lt_irrefl 0 h

/-- `graph ex54iMap` is locally closed at `(∞, 0)`. -/
theorem isLocallyClosedAtInf_graph_ex54iMap_zero :
    IsLocallyClosedAtInf (SetValuedMap.graph ex54iMap) 0 := by
  refine isLocallyClosedAtInf_iff.2 ⟨1, Metric.closedBall 0 (1 / 2), one_pos,
    Metric.closedBall_mem_nhds 0 (by positivity), ?_⟩
  have heq : SetValuedMap.graph ex54iMap ∩
      ({x : ℝ | 1 ≤ ‖x‖} ×ˢ Metric.closedBall (0 : ℝ) (1 / 2)) =
      {p : ℝ × ℝ | p.1 ≤ -1 ∧ Real.exp p.1 ≤ p.2 ∧ |p.2| ≤ 1 / 2} := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_ex54iMap_iff, mem_prod, mem_ofPred_eq,
      Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    constructor
    · rintro ⟨⟨hxle, hexp⟩ | ⟨hxpos, rfl⟩, hx1, hy⟩
      · have hxneg : x < 0 := lt_of_le_of_ne hxle fun h ↦ by rw [h, abs_zero] at hx1; linarith
        rw [abs_of_neg hxneg] at hx1
        exact ⟨by linarith, hexp, hy⟩
      · rw [abs_of_pos hxpos] at hx1
        have hsq : 1 ≤ x ^ 2 := by nlinarith
        rw [abs_of_nonneg (sq_nonneg x)] at hy
        linarith
    · rintro ⟨hx1, hexp, hy⟩
      exact ⟨Or.inl ⟨by linarith, hexp⟩, by rw [abs_of_neg (by linarith)]; linarith, hy⟩
  rw [heq]
  exact (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le (Real.continuous_exp.comp continuous_fst) continuous_snd).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))

/-- Closed-graph repair for Example 5.4(i): `x² + 1` on `x > 0` matches `exp 0 = 1` at `x = 0`. -/
noncomputable def ex54iRepairedMap : ℝ → Set ℝ :=
  fun x ↦ if x ≤ 0 then Set.Ici (Real.exp x) else {x ^ 2 + 1}

theorem ex54iRepairedMap_def :
    ex54iRepairedMap = fun x ↦ if x ≤ 0 then Set.Ici (Real.exp x) else {x ^ 2 + 1} := by rfl

@[simp]
theorem ex54iRepairedMap_apply (x : ℝ) :
    ex54iRepairedMap x = if x ≤ 0 then Set.Ici (Real.exp x) else {x ^ 2 + 1} := by rfl

theorem mem_ex54iRepairedMap_iff {x y : ℝ} :
    y ∈ ex54iRepairedMap x ↔ (x ≤ 0 ∧ Real.exp x ≤ y) ∨ (0 < x ∧ y = x ^ 2 + 1) := by
  by_cases h : x ≤ 0
  · simp [ex54iRepairedMap, h, not_lt_of_ge h]
  · simp [ex54iRepairedMap, h, lt_of_not_ge h]

/-- `graph ex54iRepairedMap` is globally closed in `ℝ × ℝ`. -/
theorem isClosed_graph_ex54iRepairedMap : IsClosed (SetValuedMap.graph ex54iRepairedMap) := by
  have heq : SetValuedMap.graph ex54iRepairedMap =
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ Real.exp p.1 ≤ p.2} ∪
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = p.1 ^ 2 + 1} := by
    ext ⟨x, y⟩
    simp only [SetValuedMap.mem_graph_iff, mem_ex54iRepairedMap_iff, mem_union, mem_ofPred_eq]
    by_cases hx : x ≤ 0
    · simp only [hx, true_and, not_lt_of_ge hx, false_and, or_false, iff_self_or]
      rintro ⟨hx0, rfl⟩
      have hx_eq : x = 0 := le_antisymm hx hx0
      simp [hx_eq]
    · have hxpos : 0 < x := not_le.1 hx
      simp [hx, hxpos, hxpos.le]
  rw [heq]
  exact ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le (Real.continuous_exp.comp continuous_fst) continuous_snd)).union
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd ((continuous_fst.pow 2).add continuous_const)))

/-- Normal cone at `(∞, 0)` to `graph ex54iRepairedMap` agrees with `ex54iMap`. -/
theorem normalConeAtInf_graph_ex54iRepairedMap_zero :
    normalConeAtInf (SetValuedMap.graph ex54iRepairedMap) 0 = {(0 : ℝ)} ×ˢ Set.Iic (0 : ℝ) := by
  have hfre : ∀ {x y u v : ℝ}, 1 < |x| → |y| < 1 / 2 →
      ((u, v) ∈ prodFrechetNormalCone (SetValuedMap.graph ex54iRepairedMap) (x, y) ↔
        (u, v) ∈ prodFrechetNormalCone (SetValuedMap.graph ex54iMap) (x, y)) := by
    intro x y u v hx hy
    have hloc : ∀ F₁ F₂ : ℝ → Set ℝ,
        (∀ x' y', 1 < |x'| → |y'| < 1 / 2 →
          ((x', y') ∈ SetValuedMap.graph F₁ ↔ (x', y') ∈ SetValuedMap.graph F₂)) →
        (u, v) ∈ prodFrechetNormalCone (SetValuedMap.graph F₁) (x, y) →
        (u, v) ∈ prodFrechetNormalCone (SetValuedMap.graph F₂) (x, y) := by
      intro F₁ F₂ hiff hm
      rw [mem_prodFrechetNormalCone_real_iff] at hm ⊢
      refine ⟨(hiff x y hx hy).1 hm.1, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hi⟩ := hm.2 ε hε
      refine ⟨min δ (min (|x| - 1) (1 / 2 - |y|)),
        lt_min hδ (lt_min (by linarith) (by linarith)), fun x' y' hm2 hx' hy' ↦ ?_⟩
      have hx'lt : 1 < |x'| := by
        have := abs_sub_abs_le_abs_sub x x'
        rw [abs_sub_comm] at this
        have h1 : |x' - x| < |x| - 1 :=
          hx'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hy'lt : |y'| < 1 / 2 := by
        have := abs_sub_abs_le_abs_sub y' y
        have h1 : |y' - y| < 1 / 2 - |y| :=
          hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      exact hi x' y' ((hiff x' y' hx'lt hy'lt).2 hm2) (hx'.trans_le (min_le_left _ _))
        (hy'.trans_le (min_le_left _ _))
    have hiff : ∀ x' y', 1 < |x'| → |y'| < 1 / 2 →
        ((x', y') ∈ SetValuedMap.graph ex54iRepairedMap ↔
          (x', y') ∈ SetValuedMap.graph ex54iMap) := fun x' y' hx' hy' ↦ by
      simp only [SetValuedMap.mem_graph_iff, mem_ex54iRepairedMap_iff, mem_ex54iMap_iff]
      constructor
      · rintro (h | ⟨hx'pos, rfl⟩)
        · exact Or.inl h
        · rw [abs_of_pos hx'pos] at hx'
          exfalso; linarith [(abs_lt.1 hy').2, sq_nonneg x']
      · rintro (h | ⟨hx'pos, rfl⟩)
        · exact Or.inl h
        · rw [abs_of_pos hx'pos] at hx'
          have : 1 < x' ^ 2 := by nlinarith
          exfalso; linarith [(abs_lt.1 hy').2]
    exact ⟨hloc _ _ hiff, hloc _ _ fun x' y' hx' hy' ↦ (hiff x' y' hx' hy').symm⟩
  rw [← normalConeAtInf_graph_ex54iMap_zero]
  ext ⟨u, v⟩
  simp only [mem_normalConeAtInf_iff]
  constructor <;> rintro ⟨xk, yk, uk, vk, hm, hx, hy, hu, hv⟩
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (1 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hy.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
    let N := max N₁ N₂
    refine ⟨fun k ↦ xk (k + N), fun k ↦ yk (k + N), fun k ↦ uk (k + N), fun k ↦ vk (k + N),
      fun k ↦ (hfre (by simpa [Real.norm_eq_abs] using hN₁ (k + N) ((le_max_left _ _).trans
          (Nat.le_add_left N k)))
        (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
          hN₂ (k + N) ((le_max_right _ _).trans (Nat.le_add_left N k)))).1 (hm (k + N)),
      hx.comp (tendsto_add_atTop_nat N), hy.comp (tendsto_add_atTop_nat N),
      hu.comp (tendsto_add_atTop_nat N), hv.comp (tendsto_add_atTop_nat N)⟩
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (1 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hy.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
    let N := max N₁ N₂
    refine ⟨fun k ↦ xk (k + N), fun k ↦ yk (k + N), fun k ↦ uk (k + N), fun k ↦ vk (k + N),
      fun k ↦ (hfre (by simpa [Real.norm_eq_abs] using hN₁ (k + N) ((le_max_left _ _).trans
          (Nat.le_add_left N k)))
        (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
          hN₂ (k + N) ((le_max_right _ _).trans (Nat.le_add_left N k)))).2 (hm (k + N)),
      hx.comp (tendsto_add_atTop_nat N), hy.comp (tendsto_add_atTop_nat N),
      hu.comp (tendsto_add_atTop_nat N), hv.comp (tendsto_add_atTop_nat N)⟩

/-- Exact coderivative of `ex54iRepairedMap` at `(∞, 0)`: `{0}` for `0 ≤ v` and `∅` for
`v < 0`. -/
theorem coderivativeAtInf_ex54iRepairedMap_zero :
    ∀ v : ℝ, coderivativeAtInf ex54iRepairedMap 0 v = if 0 ≤ v then {0} else ∅ := by
  intro v
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_ex54iRepairedMap_zero,
    mem_prod, mem_singleton_iff, mem_Iic]
  split_ifs with hv <;> simp [hv]

/-- `fermat_rule_atInf_univ` applies directly to `ex54iRepairedMap` at `yBar = 0`. -/
theorem fermat_rule_atInf_ex54iRepairedMap :
    ∃ cStar ∈ posPolarCone (Set.Ici (0 : ℝ)) \ {0},
      (0 : ℝ) ∈ coderivativeAtInf ex54iRepairedMap 0 cStar := by
  have hK : IsPointedClosedConvexCone (Set.Ici (0 : ℝ)) := by
    refine isPointedClosedConvexCone_iff.2 ⟨fun h ↦ ?_, isClosed_Ici, convex_Ici 0,
      ⟨1, by rw [interior_Ici, mem_Ioi]; exact one_pos⟩,
      fun y hy t ht ↦ mul_nonneg ht hy, fun y hy hneg ↦ le_antisymm (neg_nonneg.1 hneg) hy⟩
    have : (-1 : ℝ) ∈ Set.Ici (0 : ℝ) := by rw [h]; trivial
    norm_num at this
  have hnot : (0 : ℝ) ∉ SetValuedMap.image ex54iRepairedMap Set.univ := by
    intro h
    obtain ⟨x, _, hmem⟩ := SetValuedMap.mem_image_iff.1 h
    rcases mem_ex54iRepairedMap_iff.1 hmem with ⟨_, hexp⟩ | ⟨_, hsq⟩
    · linarith [Real.exp_pos x]
    · nlinarith
  have hweak : IsWeakEfficientValue ex54iRepairedMap Set.univ (Set.Ici (0 : ℝ)) 0 := by
    rw [isWeakEfficientValue_iff]
    constructor
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hexp := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atBot_iff.2 tendsto_natCast_atTop_atTop)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hexp.eventually (Metric.ball_mem_nhds 0 hε))
      refine ⟨Real.exp (-(N : ℝ)), SetValuedMap.mem_image_iff.2 ⟨-(N : ℝ), mem_univ _, ?_⟩, ?_⟩
      · exact mem_ex54iRepairedMap_iff.2
          (Or.inl ⟨by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)], le_rfl⟩)
      · simpa [dist_comm] using Metric.mem_ball.1 (hN N le_rfl)
    · refine Set.disjoint_left.2 ?_
      rintro y ⟨w, hw, rfl⟩ hy
      rw [interior_Ici, mem_Ioi] at hw
      obtain ⟨x, _, hxy⟩ := SetValuedMap.mem_image_iff.1 hy
      rcases mem_ex54iRepairedMap_iff.1 hxy with ⟨_, hexp⟩ | ⟨_, hsq⟩
      · linarith [Real.exp_pos x]
      · nlinarith
  exact fermat_rule_atInf_univ isClosed_graph_ex54iRepairedMap hK hweak hnot

end Example54i

end Papers.arxiv_2311_18370
