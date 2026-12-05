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

/-!
# Section 3 Examples: Normal Cones, Jelonek Sets, and Coderivatives at Infinity

Formalization of the Section 3 examples from Kim, Pham, Tung, and Tuyen (`arXiv:2311.18370`):
- **Example 3.2(i)**: Half-space `Ω = {(x, y) ∈ ℝ × ℝ | y ≤ x}`: exact Fréchet, limiting, and
  at-infinity normal cones (with the sign repair `{(-t, t) | 0 ≤ t}` along `x = y` and a
  compiling counterexample against the source text's `{(t, -t) | 0 ≤ t}`).
- **Example 3.2(ii)**: Exponential epigraph `Ω = {(x, y) ∈ ℝ × ℝ | exp x ≤ y}`: exact Fréchet,
  limiting, and at-infinity normal cones for `yBar < 0`, `yBar = 0`, and `0 < yBar`.
- **Example 3.6(i)–(iii)**: Jelonek sets, normal cones at infinity, and coderivatives at infinity
  for the sign-like multifunction, the mixed interval/quadratic multifunction, and the coordinate
  projection `Eucl 2 → Set ℝ`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18370.ex32iSet`, `Papers.arxiv_2311_18370.normalConeAtInf_ex32iSet_eq`,
  `Papers.arxiv_2311_18370.ex32iSet_normalCone_erratum_counterexample`.
- `Papers.arxiv_2311_18370.ex32iiSet`,
  `Papers.arxiv_2311_18370.normalConeAtInf_ex32iiSet_of_neg`,
  `Papers.arxiv_2311_18370.normalConeAtInf_ex32iiSet_zero`,
  `Papers.arxiv_2311_18370.normalConeAtInf_ex32iiSet_of_pos`.
- `Papers.arxiv_2311_18370.ex36iMap`, `Papers.arxiv_2311_18370.jelonekSet_ex36iMap_eq`,
  `Papers.arxiv_2311_18370.normalConeAtInf_graph_ex36iMap_eq`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_ex36iMap_eq`.
- `Papers.arxiv_2311_18370.ex36iiMap`, `Papers.arxiv_2311_18370.jelonekSet_ex36iiMap_eq`,
  `Papers.arxiv_2311_18370.normalConeAtInf_graph_ex36iiMap_zero`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_ex36iiMap_zero`,
  `Papers.arxiv_2311_18370.normalConeAtInf_graph_ex36iiMap_of_pos`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_ex36iiMap_of_pos`.
- `Papers.arxiv_2311_18370.ex36iiiMap`, `Papers.arxiv_2311_18370.jelonekSet_ex36iiiMap_eq`,
  `Papers.arxiv_2311_18370.normalConeAtInf_graph_ex36iiiMap_eq`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_ex36iiiMap_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Example 3.2(i) (lines 336–347) and Example 3.2(ii) (lines 349–365).
- Example 3.6(i) (lines 439–452), Example 3.6(ii) (lines 454–485), and Example 3.6(iii)
  (lines 487–492).

## Formalization Notes

- `README.md#formalization-notes` Item 2 (`main.tex:341`, Example 3.2(i)): for
  `Ω = {(x, y) ∈ ℝ² | x ≥ y}` and `x = y`,
  the outward Fréchet/limiting normal cone is stated as `{(t, -t) | t ≥ 0}`. Since `(1, 0) ∈ Ω` and
  `⟪(1, -1), (1, 0)⟫ = 1 > 0`, the true normal cone along `x = y` is `{(-t, t) | t ≥ 0}`
  (`ex32iSet_normalCone_erratum_counterexample`). The resulting formula `N_Ω(∞, yBar) = {(0, 0)}`
  (`main.tex` line 346) remains unaffected.
- At `main.tex` line 467 (Example 3.6(ii)), `\{0, 0\}` is a brace typo for `\{(0, 0)\}`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Common Product Normal Cone Helpers -/

section Helpers

private lemma prodInnerCLM_eq_zero_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {u : H₁} {v : H₂} :
    prodInnerCLM u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu : ⟪u, u⟫_ℝ = 0 := by
      have h1 := DFunLike.congr_fun h (u, (0 : H₂))
      simpa [prodInnerCLM_apply] using h1
    have hv : ⟪v, v⟫_ℝ = 0 := by
      have h2 := DFunLike.congr_fun h ((0 : H₁), v)
      simpa [prodInnerCLM_apply] using h2
    exact ⟨inner_self_eq_zero.1 hu, inner_self_eq_zero.1 hv⟩
  · rintro ⟨rfl, rfl⟩
    exact ContinuousLinearMap.ext fun p ↦ by simp [prodInnerCLM_apply]

private lemma prodFrechetNormalCone_eq_singleton_zero_of_mem_nhds {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} {p : H₁ × H₂} (hΩ : Ω ∈ 𝓝 p) :
    prodFrechetNormalCone Ω p = {(0, 0)} := by
  ext ⟨u, v⟩
  rw [mem_prodFrechetNormalCone_iff,
    VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds hΩ,
    mem_singleton_iff, mem_singleton_iff, Prod.mk.injEq]
  exact prodInnerCLM_eq_zero_iff

private lemma prodFrechetNormalCone_of_notMem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} {p : H₁ × H₂} (hp : p ∉ Ω) :
    prodFrechetNormalCone Ω p = ∅ := by
  ext ⟨u, v⟩
  simp [mem_prodFrechetNormalCone_iff, VariationalAnalysis.frechetNormalCone_of_notMem hp]

private lemma prodLimitingNormalCone_of_isClosed_of_notMem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} (hΩ : IsClosed Ω) {p : H₁ × H₂} (hp : p ∉ Ω) :
    prodLimitingNormalCone Ω p = ∅ := by
  ext ⟨u, v⟩
  simp only [mem_prodLimitingNormalCone_iff, mem_empty_iff_false, iff_false]
  intro h
  exact hp (VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hΩ ⟨_, h⟩)

private lemma prodLimitingNormalCone_eq_prodFrechetNormalCone_of_convex {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} (hΩ : Convex ℝ Ω) {p : H₁ × H₂} (hp : p ∈ Ω) :
    prodLimitingNormalCone Ω p = prodFrechetNormalCone Ω p := by
  ext ⟨u, v⟩
  rw [mem_prodLimitingNormalCone_iff, mem_prodFrechetNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hΩ hp]

private lemma prodFrechetNormalCone_congr_nhds {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω₁ Ω₂ W : Set (H₁ × H₂)} {p : H₁ × H₂}
    (hW : W ∈ 𝓝 p) (hEq : Ω₁ ∩ W = Ω₂ ∩ W) :
    prodFrechetNormalCone Ω₁ p = prodFrechetNormalCone Ω₂ p := by
  have hp_iff : p ∈ Ω₁ ↔ p ∈ Ω₂ := by
    simpa [mem_inter_iff, mem_of_mem_nhds hW] using congrArg (p ∈ ·) hEq
  have hnhds : 𝓝[Ω₁] p = 𝓝[Ω₂] p := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hW), hEq,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hW)]
  ext ⟨u, v⟩
  simp only [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff,
    hp_iff, hnhds]

private lemma prodFrechetNormalCone_prod {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : Set H₁) (B : Set H₂) (x : H₁) (y : H₂) :
    prodFrechetNormalCone (A ×ˢ B) (x, y) =
      VariationalAnalysis.innerFrechetNormalCone A x ×ˢ
        VariationalAnalysis.innerFrechetNormalCone B y := by
  ext ⟨u, v⟩
  have h1 : (prodInnerCLM u v).comp (.inl ℝ H₁ H₂) = innerSL ℝ u :=
    ContinuousLinearMap.ext fun a ↦ by simp [prodInnerCLM_apply]
  have h2 : (prodInnerCLM u v).comp (.inr ℝ H₁ H₂) = innerSL ℝ v :=
    ContinuousLinearMap.ext fun b ↦ by simp [prodInnerCLM_apply]
  rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_prod_iff,
    h1, h2, mem_prod, VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff]

private lemma tendsto_neg_nat_add_one :
    Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)) atTop atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private lemma tendsto_norm_neg_nat_add_one :
    Tendsto (fun k : ℕ ↦ ‖-((k : ℝ) + 1)‖) atTop atTop := by
  refine (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]

private lemma tendsto_norm_nat_add_one :
    Tendsto (fun k : ℕ ↦ ‖((k : ℝ) + 1)‖) atTop atTop := by
  refine (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]

end Helpers

/-! ### Example 3.2(i) -/

section Example32i

/-- Half-space `Ω = {(x, y) ∈ ℝ × ℝ | y ≤ x}` from Example 3.2(i) (`main.tex` line 336). -/
def ex32iSet : Set (ℝ × ℝ) :=
  {p | p.2 ≤ p.1}

theorem ex32iSet_def : ex32iSet = {p : ℝ × ℝ | p.2 ≤ p.1} := by rfl

@[simp]
theorem mem_ex32iSet_iff {p : ℝ × ℝ} : p ∈ ex32iSet ↔ p.2 ≤ p.1 := Iff.rfl

private lemma isClosed_ex32iSet : IsClosed ex32iSet := by
  rw [ex32iSet_def]
  exact isClosed_le continuous_snd continuous_fst

private lemma convex_ex32iSet : Convex ℝ ex32iSet := by
  intro p hp q hq a b ha hb _
  rw [mem_ex32iSet_iff] at hp hq ⊢
  change a * p.2 + b * q.2 ≤ a * p.1 + b * q.1
  nlinarith

/-- Fréchet normal cone to `ex32iSet` at an interior point `y < x` (`main.tex` line 340). -/
theorem prodFrechetNormalCone_ex32iSet_of_lt {x y : ℝ} (h : y < x) :
    prodFrechetNormalCone ex32iSet (x, y) = {(0, 0)} := by
  refine prodFrechetNormalCone_eq_singleton_zero_of_mem_nhds ?_
  have hopen : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  exact Filter.mem_of_superset (hopen.mem_nhds h) fun _ hp ↦ mem_ex32iSet_iff.2 (le_of_lt hp)

/-- Fréchet normal cone to `ex32iSet` along the boundary `x = y` (repaired sign from `main.tex`
line 341). -/
theorem prodFrechetNormalCone_ex32iSet_of_eq {x y : ℝ} (h : x = y) :
    prodFrechetNormalCone ex32iSet (x, y) = {q | ∃ t : ℝ, 0 ≤ t ∧ q = (-t, t)} := by
  subst h
  ext ⟨u, v⟩
  rw [mem_prodFrechetNormalCone_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex convex_ex32iSet
      (mem_ex32iSet_iff.2 le_rfl)]
  simp only [mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · intro hle
    have h1 : u ≤ 0 := by
      have h := hle (x + 1, x) (mem_ex32iSet_iff.2 (by linarith))
      simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left,
        sub_self, Real.inner_apply, mul_one, mul_zero, add_zero] at h
      exact h
    have h2 : u + v ≤ 0 := by
      have h := hle (x + 1, x + 1) (mem_ex32iSet_iff.2 le_rfl)
      simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left,
        Real.inner_apply, mul_one] at h
      exact h
    have h3 : -(u + v) ≤ 0 := by
      have h := hle (x - 1, x - 1) (mem_ex32iSet_iff.2 le_rfl)
      simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel_left,
        Real.inner_apply, mul_neg, mul_one] at h
      linarith
    refine ⟨-u, by linarith, by ring, by linarith⟩
  · rintro ⟨t, ht, rfl, rfl⟩ ⟨a, b⟩ hab
    rw [mem_ex32iSet_iff] at hab
    simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, Real.inner_apply]
    nlinarith

/-- Fréchet normal cone to `ex32iSet` outside the set (`x < y`). -/
theorem prodFrechetNormalCone_ex32iSet_of_gt {x y : ℝ} (h : x < y) :
    prodFrechetNormalCone ex32iSet (x, y) = ∅ :=
  prodFrechetNormalCone_of_notMem (by rw [mem_ex32iSet_iff]; linarith)

/-- Limiting normal cone to `ex32iSet` coincides with its Fréchet normal cone everywhere. -/
theorem prodLimitingNormalCone_ex32iSet_eq_prodFrechetNormalCone (p : ℝ × ℝ) :
    prodLimitingNormalCone ex32iSet p = prodFrechetNormalCone ex32iSet p := by
  by_cases hp : p ∈ ex32iSet
  · exact prodLimitingNormalCone_eq_prodFrechetNormalCone_of_convex convex_ex32iSet hp
  · rw [prodLimitingNormalCone_of_isClosed_of_notMem isClosed_ex32iSet hp,
      prodFrechetNormalCone_of_notMem hp]

/-- Limiting normal cone to `ex32iSet` at an interior point `y < x`. -/
theorem prodLimitingNormalCone_ex32iSet_of_lt {x y : ℝ} (h : y < x) :
    prodLimitingNormalCone ex32iSet (x, y) = {(0, 0)} := by
  rw [prodLimitingNormalCone_ex32iSet_eq_prodFrechetNormalCone]
  exact prodFrechetNormalCone_ex32iSet_of_lt h

/-- Limiting normal cone to `ex32iSet` along the boundary `x = y`. -/
theorem prodLimitingNormalCone_ex32iSet_of_eq {x y : ℝ} (h : x = y) :
    prodLimitingNormalCone ex32iSet (x, y) = {q | ∃ t : ℝ, 0 ≤ t ∧ q = (-t, t)} := by
  rw [prodLimitingNormalCone_ex32iSet_eq_prodFrechetNormalCone]
  exact prodFrechetNormalCone_ex32iSet_of_eq h

/-- Limiting normal cone to `ex32iSet` outside the set (`x < y`). -/
theorem prodLimitingNormalCone_ex32iSet_of_gt {x y : ℝ} (h : x < y) :
    prodLimitingNormalCone ex32iSet (x, y) = ∅ := by
  rw [prodLimitingNormalCone_ex32iSet_eq_prodFrechetNormalCone]
  exact prodFrechetNormalCone_ex32iSet_of_gt h

/-- Counterexample demonstrating the sign erratum in `main.tex` line 341: `(1, -1)` is not a
Fréchet normal to `ex32iSet` at `(0, 0)`, whereas `(-1, 1)` is. -/
theorem ex32iSet_normalCone_erratum_counterexample :
    (1, -1) ∉ prodFrechetNormalCone ex32iSet (0, 0) ∧
      (-1, 1) ∈ prodFrechetNormalCone ex32iSet (0, 0) ∧
      prodFrechetNormalCone ex32iSet (0, 0) ≠ {q | ∃ t : ℝ, 0 ≤ t ∧ q = (t, -t)} := by
  rw [prodFrechetNormalCone_ex32iSet_of_eq rfl]
  refine ⟨?_, ⟨1, zero_le_one, rfl⟩, ?_⟩
  · rintro ⟨t, ht, h⟩
    have h1 := Prod.mk.inj h
    linarith
  · intro heq
    have hmem : (-1, 1) ∈ {q : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ q = (t, -t)} := by
      rw [← heq]
      exact ⟨1, zero_le_one, rfl⟩
    rcases hmem with ⟨t, ht, h⟩
    have h1 := Prod.mk.inj h
    linarith

/-- **Example 3.2(i)** (`main.tex` line 346): `normalConeAtInf ex32iSet yBar = {(0, 0)}` for
every `yBar : ℝ`. -/
theorem normalConeAtInf_ex32iSet_eq (yBar : ℝ) :
    normalConeAtInf ex32iSet yBar = {(0, 0)} := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
    have hgt : ∀ᶠ k in atTop, yk k < xk k := by
      have hy_bd : ∀ᶠ k in atTop, |yk k| < |yBar| + 1 := by
        filter_upwards [hy.eventually (Metric.ball_mem_nhds yBar zero_lt_one)] with k hk
        rw [Real.dist_eq] at hk
        have := abs_sub_abs_le_abs_sub (yk k) yBar
        linarith
      have hx_big : ∀ᶠ k in atTop, |yBar| + 1 < ‖xk k‖ :=
        hx.eventually (eventually_gt_atTop (|yBar| + 1))
      filter_upwards [hy_bd, hx_big] with k hyk hxk
      have hmem_k : (xk k, yk k) ∈ ex32iSet := by
        have hk := hmem k
        rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
        exact hk.1
      rw [mem_ex32iSet_iff] at hmem_k
      rw [Real.norm_eq_abs] at hxk
      rcases le_or_gt 0 (xk k) with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hxk
        linarith [le_abs_self (yk k)]
      · rw [abs_of_neg hx0] at hxk
        have hlt : xk k < -(|yBar| + 1) := by linarith
        have hylt : -(|yBar| + 1) < yk k := by linarith [neg_abs_le (yk k)]
        linarith
    have huv0 : ∀ᶠ k in atTop, (uk k, vk k) = ((0 : ℝ), (0 : ℝ)) := by
      filter_upwards [hgt] with k hlt
      have hk := hmem k
      rw [prodFrechetNormalCone_ex32iSet_of_lt hlt, mem_singleton_iff] at hk
      exact hk
    have hu0 : ∀ᶠ k in atTop, uk k = 0 := huv0.mono fun k hk ↦ congrArg Prod.fst hk
    have hv0 : ∀ᶠ k in atTop, vk k = 0 := huv0.mono fun k hk ↦ congrArg Prod.snd hk
    exact ⟨tendsto_nhds_unique hu (tendsto_const_nhds.congr' (hu0.mono fun _ h ↦ h.symm)),
      tendsto_nhds_unique hv (tendsto_const_nhds.congr' (hv0.mono fun _ h ↦ h.symm))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun k : ℕ ↦ max (yBar + 1) ((k : ℝ) + 1), fun _ ↦ yBar, fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ ?_, ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    · rw [prodFrechetNormalCone_ex32iSet_of_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))]
      rfl
    · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_norm_nat_add_one
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
        (le_trans (by positivity) (le_max_right (yBar + 1) ((k : ℝ) + 1)))]
      exact le_max_right _ _

end Example32i

/-! ### Example 3.2(ii) -/

section Example32ii

/-- Exponential epigraph `Ω = {(x, y) ∈ ℝ × ℝ | exp x ≤ y}` from Example 3.2(ii)
(`main.tex` line 349). -/
def ex32iiSet : Set (ℝ × ℝ) :=
  {p | Real.exp p.1 ≤ p.2}

theorem ex32iiSet_def : ex32iiSet = {p : ℝ × ℝ | Real.exp p.1 ≤ p.2} := by rfl

@[simp]
theorem mem_ex32iiSet_iff {p : ℝ × ℝ} : p ∈ ex32iiSet ↔ Real.exp p.1 ≤ p.2 := Iff.rfl

private lemma isClosed_ex32iiSet : IsClosed ex32iiSet := by
  rw [ex32iiSet_def]
  exact isClosed_le (Real.continuous_exp.comp continuous_fst) continuous_snd

private lemma convex_ex32iiSet : Convex ℝ ex32iiSet := by
  intro p hp q hq a b ha hb hab
  rw [mem_ex32iiSet_iff] at hp hq ⊢
  have hexp := convexOn_exp.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  change Real.exp (a * p.1 + b * q.1) ≤ a * p.2 + b * q.2
  calc Real.exp (a * p.1 + b * q.1)
      ≤ a * Real.exp p.1 + b * Real.exp q.1 := by simpa [smul_eq_mul] using hexp
    _ ≤ a * p.2 + b * q.2 := by gcongr

/-- Fréchet normal cone to `ex32iiSet` at an interior point `exp x < y` (`main.tex` line 353). -/
theorem prodFrechetNormalCone_ex32iiSet_of_lt {x y : ℝ} (h : Real.exp x < y) :
    prodFrechetNormalCone ex32iiSet (x, y) = {(0, 0)} := by
  refine prodFrechetNormalCone_eq_singleton_zero_of_mem_nhds ?_
  have hopen : IsOpen {p : ℝ × ℝ | Real.exp p.1 < p.2} :=
    isOpen_lt (Real.continuous_exp.comp continuous_fst) continuous_snd
  exact Filter.mem_of_superset (hopen.mem_nhds h) fun _ hp ↦ mem_ex32iiSet_iff.2 (le_of_lt hp)

/-- Fréchet normal cone to `ex32iiSet` along the boundary `y = exp x` (`main.tex` line 354). -/
theorem prodFrechetNormalCone_ex32iiSet_of_eq {x y : ℝ} (h : y = Real.exp x) :
    prodFrechetNormalCone ex32iiSet (x, y) =
      {q | ∃ t : ℝ, 0 ≤ t ∧ q = (t * Real.exp x, -t)} := by
  subst h
  ext ⟨u, v⟩
  rw [mem_prodFrechetNormalCone_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex convex_ex32iiSet
      (mem_ex32iiSet_iff.2 le_rfl)]
  simp only [mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · intro hle
    have hv : v ≤ 0 := by
      have := hle (x, Real.exp x + 1) (mem_ex32iiSet_iff.2 (by linarith))
      simpa [prodInnerCLM_apply] using this
    have hslope := (Real.hasDerivAt_exp x).tendsto_slope_zero
    have hfun : Tendsto (fun s : ℝ ↦ u + v * (s⁻¹ * (Real.exp (x + s) - Real.exp x)))
        (𝓝[≠] 0) (𝓝 (u + v * Real.exp x)) := by
      simpa [smul_eq_mul] using tendsto_const_nhds.add (tendsto_const_nhds.mul hslope)
    have hpos : u + v * Real.exp x ≤ 0 := by
      refine le_of_tendsto (hfun.mono_left (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi 0) ↦ ne_of_gt hs))
        (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
      have hineq := hle (x + s, Real.exp (x + s)) (mem_ex32iiSet_iff.2 le_rfl)
      simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left,
        Real.inner_apply] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (inv_pos.2 hs).le
      calc u + v * (s⁻¹ * (Real.exp (x + s) - Real.exp x))
          = s⁻¹ * (u * s + v * (Real.exp (x + s) - Real.exp x)) := by
            field_simp [hs.ne']
        _ ≤ s⁻¹ * 0 := hmul
        _ = 0 := mul_zero _
    have hneg : 0 ≤ u + v * Real.exp x := by
      refine ge_of_tendsto (hfun.mono_left (nhdsWithin_mono 0 fun s (hs : s ∈ Iio 0) ↦ ne_of_lt hs))
        (eventually_nhdsWithin_of_forall fun s (hs : s < 0) ↦ ?_)
      have hineq := hle (x + s, Real.exp (x + s)) (mem_ex32iiSet_iff.2 le_rfl)
      simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left,
        Real.inner_apply] at hineq
      have hmul := mul_le_mul_of_nonpos_left hineq (inv_neg''.2 hs).le
      calc (0 : ℝ) = s⁻¹ * 0 := (mul_zero _).symm
        _ ≤ s⁻¹ * (u * s + v * (Real.exp (x + s) - Real.exp x)) := hmul
        _ = u + v * (s⁻¹ * (Real.exp (x + s) - Real.exp x)) := by
            field_simp [hs.ne]
    refine ⟨-v, by linarith, by linarith, by ring⟩
  · rintro ⟨t, ht, rfl, rfl⟩ ⟨a, b⟩ hab
    rw [mem_ex32iiSet_iff] at hab
    have hlin : Real.exp x * (a - x) + Real.exp x ≤ Real.exp a := by
      have h1 := Real.add_one_le_exp (a - x)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rw [← Real.exp_add, add_sub_cancel] at h2
      linarith
    simp only [prodInnerCLM_apply, Prod.fst_sub, Prod.snd_sub, Real.inner_apply]
    nlinarith

/-- Fréchet normal cone to `ex32iiSet` outside the set (`y < exp x`). -/
theorem prodFrechetNormalCone_ex32iiSet_of_gt {x y : ℝ} (h : y < Real.exp x) :
    prodFrechetNormalCone ex32iiSet (x, y) = ∅ :=
  prodFrechetNormalCone_of_notMem (by rw [mem_ex32iiSet_iff]; linarith)

/-- Limiting normal cone to `ex32iiSet` coincides with its Fréchet normal cone everywhere. -/
theorem prodLimitingNormalCone_ex32iiSet_eq_prodFrechetNormalCone (p : ℝ × ℝ) :
    prodLimitingNormalCone ex32iiSet p = prodFrechetNormalCone ex32iiSet p := by
  by_cases hp : p ∈ ex32iiSet
  · exact prodLimitingNormalCone_eq_prodFrechetNormalCone_of_convex convex_ex32iiSet hp
  · rw [prodLimitingNormalCone_of_isClosed_of_notMem isClosed_ex32iiSet hp,
      prodFrechetNormalCone_of_notMem hp]

/-- Limiting normal cone to `ex32iiSet` at an interior point `exp x < y`. -/
theorem prodLimitingNormalCone_ex32iiSet_of_lt {x y : ℝ} (h : Real.exp x < y) :
    prodLimitingNormalCone ex32iiSet (x, y) = {(0, 0)} := by
  rw [prodLimitingNormalCone_ex32iiSet_eq_prodFrechetNormalCone]
  exact prodFrechetNormalCone_ex32iiSet_of_lt h

/-- Limiting normal cone to `ex32iiSet` along the boundary `y = exp x`. -/
theorem prodLimitingNormalCone_ex32iiSet_of_eq {x y : ℝ} (h : y = Real.exp x) :
    prodLimitingNormalCone ex32iiSet (x, y) =
      {q | ∃ t : ℝ, 0 ≤ t ∧ q = (t * Real.exp x, -t)} := by
  rw [prodLimitingNormalCone_ex32iiSet_eq_prodFrechetNormalCone]
  exact prodFrechetNormalCone_ex32iiSet_of_eq h

/-- Limiting normal cone to `ex32iiSet` outside the set (`y < exp x`). -/
theorem prodLimitingNormalCone_ex32iiSet_of_gt {x y : ℝ} (h : y < Real.exp x) :
    prodLimitingNormalCone ex32iiSet (x, y) = ∅ := by
  rw [prodLimitingNormalCone_ex32iiSet_eq_prodFrechetNormalCone]
  exact prodFrechetNormalCone_ex32iiSet_of_gt h

/-- **Example 3.2(ii)** (`main.tex` line 361): `normalConeAtInf ex32iiSet yBar = ∅` when
`yBar < 0`. -/
theorem normalConeAtInf_ex32iiSet_of_neg {yBar : ℝ} (hy : yBar < 0) :
    normalConeAtInf ex32iiSet yBar = ∅ := by
  ext ⟨u, v⟩
  simp only [mem_normalConeAtInf_iff, mem_empty_iff_false, iff_false]
  rintro ⟨xk, yk, uk, vk, hmem, _, hyk, _, _⟩
  have hy_nonneg : ∀ k, (0 : ℝ) ≤ yk k := fun k ↦ by
    have hk := hmem k
    rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
    exact le_trans (Real.exp_pos (xk k)).le hk.1
  have hlim : 0 ≤ yBar := ge_of_tendsto hyk (.of_forall hy_nonneg)
  linarith

/-- **Example 3.2(ii)** (`main.tex` line 362):
`normalConeAtInf ex32iiSet 0 = {0} ×ˢ Set.Iic 0`. -/
theorem normalConeAtInf_ex32iiSet_zero :
    normalConeAtInf ex32iiSet 0 = {(0 : ℝ)} ×ˢ Set.Iic (0 : ℝ) := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff, mem_Iic]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, _, hy, hu, hv⟩
    have hmem_ex : ∀ k, Real.exp (xk k) ≤ yk k := fun k ↦ by
      have hk := hmem k
      rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
      exact hk.1
    have hrel : ∀ k, vk k ≤ 0 ∧ uk k = -(vk k) * Real.exp (xk k) := fun k ↦ by
      rcases lt_or_eq_of_le (hmem_ex k) with hlt | heq
      · have hk := hmem k
        rw [prodFrechetNormalCone_ex32iiSet_of_lt hlt, mem_singleton_iff, Prod.mk.injEq] at hk
        simp [hk.1, hk.2]
      · have hk := hmem k
        rw [prodFrechetNormalCone_ex32iiSet_of_eq heq.symm, mem_ofPred_eq] at hk
        rcases hk with ⟨t, ht, hq⟩
        have hp := Prod.mk.inj hq
        rw [hp.1, hp.2]
        exact ⟨by linarith, by ring⟩
    have hv_le : v ≤ 0 := le_of_tendsto hv (.of_forall fun k ↦ (hrel k).1)
    have hexp_lim : Tendsto (fun k ↦ Real.exp (xk k)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (Real.exp_pos (xk k)).le) hmem_ex hy
    have hu_lim : Tendsto uk atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦ -(vk k) * Real.exp (xk k)) atTop (𝓝 (-v * 0)) :=
        hv.neg.mul hexp_lim
      rw [mul_zero] at hmul
      exact hmul.congr fun k ↦ (hrel k).2.symm
    exact ⟨tendsto_nhds_unique hu hu_lim, hv_le⟩
  · rintro ⟨rfl, hv⟩
    let t : ℝ := -v
    have ht : 0 ≤ t := by linarith
    refine ⟨fun k : ℕ ↦ -((k : ℝ) + 1), fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1)),
      fun k : ℕ ↦ t * Real.exp (-((k : ℝ) + 1)), fun _ ↦ v, fun k ↦ ?_,
      tendsto_norm_neg_nat_add_one, Real.tendsto_exp_atBot.comp tendsto_neg_nat_add_one,
      ?_, tendsto_const_nhds⟩
    · rw [prodFrechetNormalCone_ex32iiSet_of_eq rfl]
      exact ⟨t, ht, Prod.ext rfl (by simp [t])⟩
    · have hlim := (tendsto_const_nhds (x := t)).mul
        (Real.tendsto_exp_atBot.comp tendsto_neg_nat_add_one)
      simpa [mul_zero] using hlim

/-- **Example 3.2(ii)** (`main.tex` line 363): `normalConeAtInf ex32iiSet yBar = {(0, 0)}` when
`0 < yBar`. -/
theorem normalConeAtInf_ex32iiSet_of_pos {yBar : ℝ} (hy : 0 < yBar) :
    normalConeAtInf ex32iiSet yBar = {(0, 0)} := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hyk, hu, hv⟩
    have hx_bot : Tendsto xk atTop atBot := by
      rw [tendsto_atBot]
      intro M
      let R : ℝ := max (-M) (yBar + 1)
      have hy_lt : ∀ᶠ k in atTop, yk k < yBar + 1 :=
        hyk.eventually (Iio_mem_nhds (by linarith))
      have hx_big : ∀ᶠ k in atTop, R < ‖xk k‖ := hx.eventually (eventually_gt_atTop R)
      filter_upwards [hy_lt, hx_big] with k hy_k hx_k
      have hmem_k : Real.exp (xk k) ≤ yk k := by
        have hk := hmem k
        rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
        exact hk.1
      have hx_lt_R : xk k < R := by
        by_contra hge
        rw [not_lt] at hge
        have h1 : yBar + 2 ≤ Real.exp R := by
          have hadd := Real.add_one_le_exp R
          have hR2 : yBar + 1 ≤ R := le_max_right _ _
          linarith
        have h2 : Real.exp R ≤ Real.exp (xk k) := Real.exp_le_exp.mpr hge
        linarith
      rw [Real.norm_eq_abs] at hx_k
      rcases le_or_gt 0 (xk k) with h0 | h0
      · rw [abs_of_nonneg h0] at hx_k; linarith
      · rw [abs_of_neg h0] at hx_k
        have : -M ≤ R := le_max_left _ _
        linarith
    have hexp_lim : Tendsto (fun k ↦ Real.exp (xk k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hx_bot
    have hlt : ∀ᶠ k in atTop, Real.exp (xk k) < yk k := by
      filter_upwards [hexp_lim.eventually (Iio_mem_nhds (half_pos hy)),
        hyk.eventually (Ioi_mem_nhds (half_lt_self hy))] with k h1 h2
      linarith
    have huv0 : ∀ᶠ k in atTop, (uk k, vk k) = ((0 : ℝ), (0 : ℝ)) := by
      filter_upwards [hlt] with k hk_lt
      have hk := hmem k
      rw [prodFrechetNormalCone_ex32iiSet_of_lt hk_lt, mem_singleton_iff] at hk
      exact hk
    exact ⟨tendsto_nhds_unique hu
        (tendsto_const_nhds.congr' (huv0.mono fun _ h ↦ (congrArg Prod.fst h).symm)),
      tendsto_nhds_unique hv
        (tendsto_const_nhds.congr' (huv0.mono fun _ h ↦ (congrArg Prod.snd h).symm))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun k : ℕ ↦ -((k : ℝ) + 1), fun k : ℕ ↦ yBar + Real.exp (-((k : ℝ) + 1)),
      fun _ ↦ 0, fun _ ↦ 0, fun k ↦ ?_, tendsto_norm_neg_nat_add_one, ?_,
      tendsto_const_nhds, tendsto_const_nhds⟩
    · rw [prodFrechetNormalCone_ex32iiSet_of_lt (by linarith)]
      rfl
    · simpa [add_zero] using tendsto_const_nhds.add
        (Real.tendsto_exp_atBot.comp tendsto_neg_nat_add_one)

end Example32ii

/-! ### Example 3.6(i) -/

section Example36i

/-- Sign-like set-valued mapping from Example 3.6(i) (`main.tex` line 441). -/
noncomputable def ex36iMap : ℝ → Set ℝ :=
  fun x ↦ if 0 < x then {1} else if x = 0 then Set.Icc (-1) 1 else {-1}

theorem ex36iMap_def :
    ex36iMap = fun x ↦ if 0 < x then {1} else if x = 0 then Set.Icc (-1) 1 else {-1} := by rfl

@[simp]
theorem ex36iMap_apply (x : ℝ) :
    ex36iMap x = if 0 < x then {1} else if x = 0 then Set.Icc (-1) 1 else {-1} := by rfl

private lemma ex36iMap_of_pos {x : ℝ} (hx : 0 < x) : ex36iMap x = {1} := by
  rw [ex36iMap_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma ex36iMap_of_neg {x : ℝ} (hx : x < 0) : ex36iMap x = {-1} := by
  rw [ex36iMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne]

private lemma prodFrechetNormalCone_graph_ex36iMap_of_pos {x : ℝ} (hx : 0 < x) :
    prodFrechetNormalCone (SetValuedMap.graph ex36iMap) (x, 1) = {(0 : ℝ)} ×ˢ Set.univ := by
  let W : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hW : W ∈ 𝓝 (x, (1 : ℝ)) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩
  have hEq : SetValuedMap.graph ex36iMap ∩ W = (Set.univ ×ˢ ({1} : Set ℝ)) ∩ W := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_Ioi, mem_univ,
      and_true, true_and, mem_singleton_iff, W]
    constructor
    · rintro ⟨hb, ha⟩
      rw [ex36iMap_of_pos ha, mem_singleton_iff] at hb
      exact ⟨hb, ha⟩
    · rintro ⟨rfl, ha⟩
      rw [ex36iMap_of_pos ha, mem_singleton_iff]
      exact ⟨rfl, ha⟩
  rw [prodFrechetNormalCone_congr_nhds hW hEq, prodFrechetNormalCone_prod,
    VariationalAnalysis.innerFrechetNormalCone_univ,
    VariationalAnalysis.innerFrechetNormalCone_singleton_self]

private lemma prodFrechetNormalCone_graph_ex36iMap_of_neg {x : ℝ} (hx : x < 0) :
    prodFrechetNormalCone (SetValuedMap.graph ex36iMap) (x, -1) = {(0 : ℝ)} ×ˢ Set.univ := by
  let W : Set (ℝ × ℝ) := Set.Iio (0 : ℝ) ×ˢ Set.univ
  have hW : W ∈ 𝓝 (x, (-1 : ℝ)) :=
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩
  have hEq : SetValuedMap.graph ex36iMap ∩ W = (Set.univ ×ˢ ({-1} : Set ℝ)) ∩ W := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_Iio, mem_univ,
      and_true, true_and, mem_singleton_iff, W]
    constructor
    · rintro ⟨hb, ha⟩
      rw [ex36iMap_of_neg ha, mem_singleton_iff] at hb
      exact ⟨hb, ha⟩
    · rintro ⟨rfl, ha⟩
      rw [ex36iMap_of_neg ha, mem_singleton_iff]
      exact ⟨rfl, ha⟩
  rw [prodFrechetNormalCone_congr_nhds hW hEq, prodFrechetNormalCone_prod,
    VariationalAnalysis.innerFrechetNormalCone_univ,
    VariationalAnalysis.innerFrechetNormalCone_singleton_self]

/-- **Example 3.6(i)** (`main.tex` line 448): `jelonekSet ex36iMap = {-1, 1}`. -/
theorem jelonekSet_ex36iMap_eq : jelonekSet ex36iMap = {-1, 1} := by
  ext y
  rw [mem_jelonekSet_iff]
  constructor
  · rintro ⟨xk, yk, hmem, hx, hy⟩
    have hev : ∀ᶠ k in atTop, yk k ∈ ({-1, 1} : Set ℝ) := by
      filter_upwards [hx.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
      have hne : xk k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hk; linarith
      have hyk := hmem k
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [ex36iMap_of_neg hneg, mem_singleton_iff] at hyk
        simp [hyk]
      · rw [ex36iMap_of_pos hpos, mem_singleton_iff] at hyk
        simp [hyk]
    have hcl : IsClosed ({-1, 1} : Set ℝ) :=
      isClosed_singleton.union isClosed_singleton
    exact hcl.mem_of_tendsto hy hev
  · intro hy
    rcases hy with rfl | rfl
    · refine ⟨fun k : ℕ ↦ -((k : ℝ) + 1), fun _ ↦ -1, fun k ↦ ?_,
        tendsto_norm_neg_nat_add_one, tendsto_const_nhds⟩
      rw [ex36iMap_of_neg (by dsimp; linarith)]
      exact mem_singleton _
    · refine ⟨fun k : ℕ ↦ (k : ℝ) + 1, fun _ ↦ 1, fun k ↦ ?_,
        tendsto_norm_nat_add_one, tendsto_const_nhds⟩
      rw [ex36iMap_of_pos (by positivity)]
      exact mem_singleton _

/-- **Example 3.6(i)** (`main.tex` line 450):
`normalConeAtInf (SetValuedMap.graph ex36iMap) yBar = {0} ×ˢ Set.univ` for `yBar ∈ {-1, 1}`. -/
theorem normalConeAtInf_graph_ex36iMap_eq {yBar : ℝ} (hy : yBar ∈ ({-1, 1} : Set ℝ)) :
    normalConeAtInf (SetValuedMap.graph ex36iMap) yBar = {(0 : ℝ)} ×ˢ Set.univ := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff]
  simp only [mem_univ, and_true]
  rcases hy with rfl | rfl
  · constructor
    · rintro ⟨xk, yk, uk, vk, hmem, hx, hyk, hu, _⟩
      have hev : ∀ᶠ k in atTop, xk k < 0 ∧ yk k = -1 := by
        filter_upwards [hx.eventually (eventually_ge_atTop (1 : ℝ)),
          hyk.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with k hxk hy_neg
        have hne : xk k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxk; linarith
        have hgr : (xk k, yk k) ∈ SetValuedMap.graph ex36iMap := by
          have hk := hmem k
          rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
          exact hk.1
        rw [SetValuedMap.mem_graph_iff] at hgr
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [ex36iMap_of_neg hneg, mem_singleton_iff] at hgr
          exact ⟨hneg, hgr⟩
        · rw [ex36iMap_of_pos hpos, mem_singleton_iff] at hgr
          linarith
      have hu0 : ∀ᶠ k in atTop, uk k = 0 := by
        filter_upwards [hev] with k ⟨hneg, hy1⟩
        have hk := hmem k
        rw [hy1, prodFrechetNormalCone_graph_ex36iMap_of_neg hneg, mem_prod,
          mem_singleton_iff] at hk
        exact hk.1
      exact tendsto_nhds_unique hu (tendsto_const_nhds.congr' (hu0.mono fun _ h ↦ h.symm))
    · rintro rfl
      refine ⟨fun k : ℕ ↦ -((k : ℝ) + 1), fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ v, fun k ↦ ?_,
        tendsto_norm_neg_nat_add_one, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
      rw [prodFrechetNormalCone_graph_ex36iMap_of_neg (by dsimp; linarith)]
      exact ⟨rfl, trivial⟩
  · constructor
    · rintro ⟨xk, yk, uk, vk, hmem, hx, hyk, hu, _⟩
      have hev : ∀ᶠ k in atTop, 0 < xk k ∧ yk k = 1 := by
        filter_upwards [hx.eventually (eventually_ge_atTop (1 : ℝ)),
          hyk.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hxk hy_pos
        have hne : xk k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxk; linarith
        have hgr : (xk k, yk k) ∈ SetValuedMap.graph ex36iMap := by
          have hk := hmem k
          rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
          exact hk.1
        rw [SetValuedMap.mem_graph_iff] at hgr
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [ex36iMap_of_neg hneg, mem_singleton_iff] at hgr
          linarith
        · rw [ex36iMap_of_pos hpos, mem_singleton_iff] at hgr
          exact ⟨hpos, hgr⟩
      have hu0 : ∀ᶠ k in atTop, uk k = 0 := by
        filter_upwards [hev] with k ⟨hpos, hy1⟩
        have hk := hmem k
        rw [hy1, prodFrechetNormalCone_graph_ex36iMap_of_pos hpos, mem_prod,
          mem_singleton_iff] at hk
        exact hk.1
      exact tendsto_nhds_unique hu (tendsto_const_nhds.congr' (hu0.mono fun _ h ↦ h.symm))
    · rintro rfl
      refine ⟨fun k : ℕ ↦ (k : ℝ) + 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ v, fun k ↦ ?_,
        tendsto_norm_nat_add_one, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
      rw [prodFrechetNormalCone_graph_ex36iMap_of_pos (by positivity)]
      exact ⟨rfl, trivial⟩

/-- **Example 3.6(i)** (`main.tex` line 452): `coderivativeAtInf ex36iMap yBar v = {0}` for
`yBar ∈ {-1, 1}` and all `v : ℝ`. -/
theorem coderivativeAtInf_ex36iMap_eq {yBar : ℝ} (hy : yBar ∈ ({-1, 1} : Set ℝ)) (v : ℝ) :
    coderivativeAtInf ex36iMap yBar v = {0} := by
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_ex36iMap_eq hy, mem_prod,
    mem_singleton_iff]
  simp only [mem_univ, and_true]

end Example36i

/-! ### Example 3.6(ii) -/

section Example36ii

/-- Mixed interval/quadratic set-valued mapping from Example 3.6(ii) (`main.tex` line 456). -/
noncomputable def ex36iiMap : ℝ → Set ℝ :=
  fun x ↦ if 0 ≤ x then Set.Icc 0 x else {x ^ 2}

theorem ex36iiMap_def :
    ex36iiMap = fun x ↦ if 0 ≤ x then Set.Icc 0 x else {x ^ 2} := by rfl

@[simp]
theorem ex36iiMap_apply (x : ℝ) :
    ex36iiMap x = if 0 ≤ x then Set.Icc 0 x else {x ^ 2} := by rfl

private lemma ex36iiMap_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ex36iiMap x = Set.Icc 0 x := by
  rw [ex36iiMap_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma ex36iiMap_of_neg {x : ℝ} (hx : x < 0) : ex36iiMap x = {x ^ 2} := by
  rw [ex36iiMap_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

private lemma prodFrechetNormalCone_graph_ex36iiMap_of_pos_lt {x y : ℝ}
    (hy0 : 0 < y) (hyx : y < x) :
    prodFrechetNormalCone (SetValuedMap.graph ex36iiMap) (x, y) = {(0, 0)} := by
  refine prodFrechetNormalCone_eq_singleton_zero_of_mem_nhds ?_
  let W : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  refine Filter.mem_of_superset (hW_open.mem_nhds ⟨hy0, hyx⟩) fun ⟨a, b⟩ ⟨hb0, hba⟩ ↦ ?_
  rw [SetValuedMap.mem_graph_iff, ex36iiMap_of_nonneg (by linarith)]
  exact ⟨hb0.le, hba.le⟩

private lemma prodFrechetNormalCone_graph_ex36iiMap_zero_of_pos {x : ℝ} (hx : 0 < x) :
    prodFrechetNormalCone (SetValuedMap.graph ex36iiMap) (x, 0) =
      {(0 : ℝ)} ×ˢ Set.Iic (0 : ℝ) := by
  let W : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 < p.1}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_fst)
  have hW : W ∈ 𝓝 (x, (0 : ℝ)) := hW_open.mem_nhds ⟨hx, hx⟩
  have hEq : SetValuedMap.graph ex36iiMap ∩ W = (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∩ W := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_univ, true_and, mem_Ici,
      mem_ofPred_eq, W]
    constructor
    · rintro ⟨hb, ha, hba⟩
      rw [ex36iiMap_of_nonneg ha.le, mem_Icc] at hb
      exact ⟨hb.1, ha, hba⟩
    · rintro ⟨hb0, ha, hba⟩
      rw [ex36iiMap_of_nonneg ha.le, mem_Icc]
      exact ⟨⟨hb0, hba.le⟩, ha, hba⟩
  rw [prodFrechetNormalCone_congr_nhds hW hEq, prodFrechetNormalCone_prod,
    VariationalAnalysis.innerFrechetNormalCone_univ]
  congr 1
  ext v
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_Ici 0) (mem_Ici.2 le_rfl),
    mem_Iic]
  constructor
  · intro h
    have h1 := h 1 (mem_Ici.2 zero_le_one)
    simpa using h1
  · intro hv b hb
    rw [mem_Ici] at hb
    simp only [innerSL_apply_apply, sub_zero, Real.inner_apply]
    exact mul_nonpos_of_nonpos_of_nonneg hv hb

/-- **Example 3.6(ii)** (`main.tex` line 462): `jelonekSet ex36iiMap = Set.Ici 0`. -/
theorem jelonekSet_ex36iiMap_eq : jelonekSet ex36iiMap = Set.Ici (0 : ℝ) := by
  ext y
  rw [mem_jelonekSet_iff, mem_Ici]
  constructor
  · rintro ⟨xk, yk, hmem, _, hy⟩
    have hy_nonneg : ∀ k, (0 : ℝ) ≤ yk k := fun k ↦ by
      have hk := hmem k
      rw [ex36iiMap_apply] at hk
      split_ifs at hk with hx
      · exact hk.1
      · rw [mem_singleton_iff] at hk; rw [hk]; positivity
    exact ge_of_tendsto hy (.of_forall hy_nonneg)
  · intro hy
    refine ⟨fun k : ℕ ↦ max y ((k : ℝ) + 1), fun _ ↦ y, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
    · have h0 : 0 ≤ max y ((k : ℝ) + 1) := le_trans hy (le_max_left _ _)
      rw [ex36iiMap_of_nonneg h0, mem_Icc]
      exact ⟨hy, le_max_left _ _⟩
    · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_norm_nat_add_one
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
        (le_trans (by positivity) (le_max_right y ((k : ℝ) + 1)))]
      exact le_max_right _ _

private lemma eventually_pos_and_lt_of_tendsto_graph_ex36ii {xk yk : ℕ → ℝ} {yBar : ℝ}
    (hgr : ∀ k, (xk k, yk k) ∈ SetValuedMap.graph ex36iiMap)
    (hx : Tendsto (fun k ↦ ‖xk k‖) atTop atTop)
    (hy : Tendsto yk atTop (𝓝 yBar)) :
    ∀ᶠ k in atTop, 0 < xk k ∧ 0 ≤ yk k ∧ yk k < xk k := by
  have hy_bd : ∀ᶠ k in atTop, yk k < |yBar| + 1 := by
    filter_upwards [hy.eventually (Metric.ball_mem_nhds yBar zero_lt_one)] with k hk
    rw [Real.dist_eq] at hk
    linarith [le_abs_self (yk k), abs_sub_abs_le_abs_sub (yk k) yBar]
  have hx_big : ∀ᶠ k in atTop, |yBar| + 2 < ‖xk k‖ :=
    hx.eventually (eventually_gt_atTop (|yBar| + 2))
  filter_upwards [hy_bd, hx_big] with k hyk hxk
  have hmem := hgr k
  rw [SetValuedMap.mem_graph_iff] at hmem
  rw [Real.norm_eq_abs] at hxk
  rcases le_or_gt 0 (xk k) with h0 | h0
  · rw [ex36iiMap_of_nonneg h0, mem_Icc] at hmem
    rw [abs_of_nonneg h0] at hxk
    exact ⟨by linarith [abs_nonneg yBar], hmem.1, by linarith⟩
  · rw [ex36iiMap_of_neg h0, mem_singleton_iff] at hmem
    rw [abs_of_neg h0] at hxk
    have hsq : (|yBar| + 2) ^ 2 < (xk k) ^ 2 := by nlinarith [abs_nonneg yBar]
    have hlin : |yBar| + 1 < (|yBar| + 2) ^ 2 := by nlinarith [abs_nonneg yBar]
    linarith

/-- **Example 3.6(ii)** (`main.tex` line 466):
`normalConeAtInf (SetValuedMap.graph ex36iiMap) 0 = {0} ×ˢ Set.Iic 0`. -/
theorem normalConeAtInf_graph_ex36iiMap_zero :
    normalConeAtInf (SetValuedMap.graph ex36iiMap) 0 = {(0 : ℝ)} ×ˢ Set.Iic (0 : ℝ) := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff, mem_Iic]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
    have hgr : ∀ k, (xk k, yk k) ∈ SetValuedMap.graph ex36iiMap := fun k ↦ by
      have hk := hmem k
      rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
      exact hk.1
    have hev := eventually_pos_and_lt_of_tendsto_graph_ex36ii hgr hx hy
    have huv_rel : ∀ᶠ k in atTop, uk k = 0 ∧ vk k ≤ 0 := by
      filter_upwards [hev] with k ⟨hxpos, hy0, hyx⟩
      rcases lt_or_eq_of_le hy0 with hypos | hyzero
      · have hk := hmem k
        rw [prodFrechetNormalCone_graph_ex36iiMap_of_pos_lt hypos hyx, mem_singleton_iff,
          Prod.mk.injEq] at hk
        exact ⟨hk.1, hk.2.le⟩
      · have hk := hmem k
        rw [← hyzero, prodFrechetNormalCone_graph_ex36iiMap_zero_of_pos hxpos, mem_prod,
          mem_singleton_iff, mem_Iic] at hk
        exact hk
    exact ⟨tendsto_nhds_unique hu
        (tendsto_const_nhds.congr' (huv_rel.mono fun _ h ↦ h.1.symm)),
      le_of_tendsto hv (huv_rel.mono fun _ h ↦ h.2)⟩
  · rintro ⟨rfl, hv⟩
    refine ⟨fun k : ℕ ↦ (k : ℝ) + 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ v, fun k ↦ ?_,
      tendsto_norm_nat_add_one, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    rw [prodFrechetNormalCone_graph_ex36iiMap_zero_of_pos (by positivity)]
    exact ⟨rfl, hv⟩

/-- **Example 3.6(ii)** (`main.tex` lines 472–476):
`coderivativeAtInf ex36iiMap 0 v = if 0 ≤ v then {0} else ∅`. -/
theorem coderivativeAtInf_ex36iiMap_zero (v : ℝ) :
    coderivativeAtInf ex36iiMap 0 v = if 0 ≤ v then {0} else ∅ := by
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_ex36iiMap_zero, mem_prod,
    mem_singleton_iff, mem_Iic]
  split_ifs with hv
  · simp only [mem_singleton_iff, and_iff_left_iff_imp]
    intro _; linarith
  · simp only [mem_empty_iff_false, iff_false, not_and]
    intro _; linarith

/-- **Example 3.6(ii)** (`main.tex` line 467):
`normalConeAtInf (SetValuedMap.graph ex36iiMap) yBar = {(0, 0)}` when `0 < yBar`. -/
theorem normalConeAtInf_graph_ex36iiMap_of_pos {yBar : ℝ} (hy : 0 < yBar) :
    normalConeAtInf (SetValuedMap.graph ex36iiMap) yBar = {(0, 0)} := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hyk, hu, hv⟩
    have hgr : ∀ k, (xk k, yk k) ∈ SetValuedMap.graph ex36iiMap := fun k ↦ by
      have hk := hmem k
      rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
      exact hk.1
    have hev := eventually_pos_and_lt_of_tendsto_graph_ex36ii hgr hx hyk
    have huv0 : ∀ᶠ k in atTop, (uk k, vk k) = ((0 : ℝ), (0 : ℝ)) := by
      filter_upwards [hev, hyk.eventually (Ioi_mem_nhds hy)] with k ⟨_, _, hyx⟩ hypos
      have hk := hmem k
      rw [prodFrechetNormalCone_graph_ex36iiMap_of_pos_lt hypos hyx, mem_singleton_iff] at hk
      exact hk
    exact ⟨tendsto_nhds_unique hu
        (tendsto_const_nhds.congr' (huv0.mono fun _ h ↦ (congrArg Prod.fst h).symm)),
      tendsto_nhds_unique hv
        (tendsto_const_nhds.congr' (huv0.mono fun _ h ↦ (congrArg Prod.snd h).symm))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun k : ℕ ↦ max (yBar + 1) ((k : ℝ) + 1), fun _ ↦ yBar, fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ ?_, ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    · rw [prodFrechetNormalCone_graph_ex36iiMap_of_pos_lt hy
        (lt_of_lt_of_le (by linarith) (le_max_left _ _))]
      rfl
    · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_norm_nat_add_one
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
        (le_trans (by positivity) (le_max_right (yBar + 1) ((k : ℝ) + 1)))]
      exact le_max_right _ _

/-- **Example 3.6(ii)** (`main.tex` lines 480–484):
`coderivativeAtInf ex36iiMap yBar v = if v = 0 then {0} else ∅` when `0 < yBar`. -/
theorem coderivativeAtInf_ex36iiMap_of_pos {yBar : ℝ} (hy : 0 < yBar) (v : ℝ) :
    coderivativeAtInf ex36iiMap yBar v = if v = 0 then {0} else ∅ := by
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_ex36iiMap_of_pos hy, mem_singleton_iff,
    Prod.mk.injEq]
  split_ifs with hv
  · simp [hv]
  · simp [hv]

end Example36ii

/-! ### Example 3.6(iii) -/

section Example36iii

/-- First-coordinate singleton mapping `F(x₁, x₂) = {x₁}` from Example 3.6(iii)
(`main.tex` line 488). -/
def ex36iiiMap : Eucl 2 → Set ℝ :=
  fun x ↦ {x 0}

theorem ex36iiiMap_def : ex36iiiMap = fun x : Eucl 2 ↦ {x 0} := by rfl

@[simp]
theorem ex36iiiMap_apply (x : Eucl 2) : ex36iiiMap x = {x 0} := by rfl

private def ex36iiiGraphSubmodule : Submodule ℝ (Eucl 2 × ℝ) where
  carrier := SetValuedMap.graph ex36iiiMap
  add_mem' {a b} ha hb := by
    rw [SetValuedMap.mem_graph_iff, ex36iiiMap_apply, mem_singleton_iff] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by
    rw [SetValuedMap.mem_graph_iff, ex36iiiMap_apply, mem_singleton_iff]
    simp
  smul_mem' c {a} ha := by
    rw [SetValuedMap.mem_graph_iff, ex36iiiMap_apply, mem_singleton_iff] at ha ⊢
    simp [ha]

private lemma prodFrechetNormalCone_graph_ex36iiiMap {x : Eucl 2} {y : ℝ} :
    prodFrechetNormalCone (SetValuedMap.graph ex36iiiMap) (x, y) =
      {q | y = x 0 ∧ ∃ v : ℝ, q = (!₂[v, 0], -v)} := by
  ext ⟨u, w⟩
  rw [mem_prodFrechetNormalCone_iff]
  change prodInnerCLM u w ∈
      VariationalAnalysis.frechetNormalCone (ex36iiiGraphSubmodule : Set (Eucl 2 × ℝ)) (x, y) ↔
    y = x 0 ∧ ∃ v : ℝ, (u, w) = (!₂[v, 0], -v)
  rw [VariationalAnalysis.mem_frechetNormalCone_submodule_iff]
  change ((x, y) ∈ SetValuedMap.graph ex36iiiMap ∧
      ∀ p ∈ SetValuedMap.graph ex36iiiMap, prodInnerCLM u w p = 0) ↔
    y = x 0 ∧ ∃ v : ℝ, (u, w) = (!₂[v, 0], -v)
  simp only [SetValuedMap.mem_graph_iff, ex36iiiMap_apply, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hzero⟩
    refine ⟨hy, -w, ?_, by ring⟩
    have h0 : prodInnerCLM u w (!₂[(1 : ℝ), 0], 1) = 0 := hzero _ rfl
    have h1 : prodInnerCLM u w (!₂[(0 : ℝ), 1], 0) = 0 := hzero _ rfl
    simp only [prodInnerCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
      Fin.isValue, star_trivial, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.inner_apply] at h0 h1
    ext i
    fin_cases i
    · change u 0 = -w; linarith
    · change u 1 = 0; linarith
  · rintro ⟨hy, v, rfl, rfl⟩
    refine ⟨hy, fun ⟨a, b⟩ hab ↦ ?_⟩
    rw [show b = a 0 from hab]
    simp only [prodInnerCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
      Fin.isValue, star_trivial, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.inner_apply]
    ring

/-- **Example 3.6(iii)** (`main.tex` line 488): `jelonekSet ex36iiiMap = Set.univ`. -/
theorem jelonekSet_ex36iiiMap_eq : jelonekSet ex36iiiMap = Set.univ := by
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  rw [mem_jelonekSet_iff]
  refine ⟨fun k : ℕ ↦ !₂[y, (k : ℝ)], fun _ ↦ y, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
  · simp [ex36iiiMap_apply]
  · refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have h := PiLp.norm_apply_le (!₂[y, (k : ℝ)] : Eucl 2) 1
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg k)] using h

/-- **Example 3.6(iii)** (`main.tex` line 490):
`normalConeAtInf (SetValuedMap.graph ex36iiiMap) yBar = {q | ∃ v : ℝ, q = (!₂[v, 0], -v)}`
for every `yBar : ℝ`. -/
theorem normalConeAtInf_graph_ex36iiiMap_eq (yBar : ℝ) :
    normalConeAtInf (SetValuedMap.graph ex36iiiMap) yBar =
      {q | ∃ v : ℝ, q = (!₂[v, 0], -v)} := by
  ext ⟨u, w⟩
  rw [mem_normalConeAtInf_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨xk, yk, uk, wk, hmem, _, _, hu, hw⟩
    have hseq : ∀ k, ∃ v : ℝ, uk k = !₂[v, 0] ∧ wk k = -v := fun k ↦ by
      have hk := hmem k
      rw [prodFrechetNormalCone_graph_ex36iiiMap] at hk
      rcases hk.2 with ⟨v, hv⟩
      have hp := Prod.mk.inj hv
      exact ⟨v, hp.1, hp.2⟩
    have hu0 : Tendsto (fun k ↦ uk k 0) atTop (𝓝 (u 0)) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto u |>.comp hu
    have hu1 : Tendsto (fun k ↦ uk k 1) atTop (𝓝 (u 1)) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto u |>.comp hu
    have h0eq : (fun k ↦ uk k 0) = fun k ↦ -(wk k) := funext fun k ↦ by
      rcases hseq k with ⟨v, huk, hwk⟩
      rw [huk, hwk]; simp
    have h1eq : (fun k ↦ uk k 1) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rcases hseq k with ⟨v, huk, _⟩
      rw [huk]; simp
    rw [h0eq] at hu0
    rw [h1eq] at hu1
    have hu0_val : u 0 = -w := tendsto_nhds_unique hu0 hw.neg
    have hu1_val : u 1 = 0 := tendsto_nhds_unique hu1 tendsto_const_nhds
    refine ⟨-w, Prod.ext ?_ (by ring)⟩
    ext i
    fin_cases i
    · simpa using hu0_val
    · simpa using hu1_val
  · rintro ⟨v, hq⟩
    have hp := Prod.mk.inj hq
    rw [hp.1, hp.2]
    refine ⟨fun k : ℕ ↦ !₂[yBar, (k : ℝ)], fun _ ↦ yBar, fun _ ↦ !₂[v, 0], fun _ ↦ -v,
      fun k ↦ ?_, ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    · rw [prodFrechetNormalCone_graph_ex36iiiMap]
      exact ⟨rfl, v, rfl⟩
    · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      have h := PiLp.norm_apply_le (!₂[yBar, (k : ℝ)] : Eucl 2) 1
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg k)] using h

/-- **Example 3.6(iii)** (`main.tex` line 492):
`coderivativeAtInf ex36iiiMap yBar v = {!₂[v, 0]}` for all `yBar v : ℝ`. -/
theorem coderivativeAtInf_ex36iiiMap_eq (yBar v : ℝ) :
    coderivativeAtInf ex36iiiMap yBar v = {!₂[v, 0]} := by
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_ex36iiiMap_eq yBar, mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · rintro ⟨v', h⟩
    have hp := Prod.mk.inj h
    have hv : v' = v := by linarith
    rw [hp.1, hv]
  · intro hu
    exact ⟨v, Prod.ext hu rfl⟩

end Example36iii

end Papers.arxiv_2311_18370
