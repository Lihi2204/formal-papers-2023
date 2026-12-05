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
public import Papers.arxiv_2311_18370.MordukhovichCriterionAtInf

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Illustrative Examples from Section 4

Formalization of the concrete examples illustrating well-posedness and Mordukhovich's criterion
at infinity in Section 4 of Kim, Pham, Tung, and Tuyen (`arXiv:2311.18370`), verified under
standard Lean axioms:
- **Example 4.2** (`ex42Map`, plus counterexample to `J(F) = {0}` and sharp repair
  `ex42RepairedMap`): `N_{gph F}(∞, 0) = {0} × ℝ`, `ker D*F(∞, 0) = ℝ`, and failure of linear
  openness, metric regularity, and inverse Lipschitz-likeness at `(∞, 0)`.
- **Example 4.4(i)** (`ex44iMap`): `J(F) = {0}`, `N_{gph F}(∞, 0) = ℝ × ℝ`,
  `D*F(∞, 0)(0) = ℝ`, Lipschitz-likeness at `(∞, 0)` with modulus `1`, and non-openness of
  `F⁻¹(V) \ B_R` and `F⁻¹(V)` for open neighborhoods `V` of `0`.
- **Example 4.4(ii)** (`ex44iiMap`): `0 ∈ J(F)`, `D*F(∞, 0)(0) = {0} × ℝ`, failure of
  Lipschitz-likeness at `(∞, 0)`, and openness of `F⁻¹(V)` for all open `V`.
- **Example 4.6** (`ex46Map`): `J(F) = (-∞, 0]`, closed graph, `N_{gph F}(∞, 0) = {0} × [0, ∞)`,
  `D*F(∞, 0)(0) = {0}`, and conditions `(ii)–(iv)` of Theorem 4.5.

## Main declarations

- `Papers.arxiv_2311_18370.ex42Map`, `Papers.arxiv_2311_18370.ex42RepairedMap`.
- `Papers.arxiv_2311_18370.ex44iMap`, `Papers.arxiv_2311_18370.ex44iiMap`.
- `Papers.arxiv_2311_18370.ex46Map`,
  `Papers.arxiv_2311_18370.isClosed_graph_ex46Map`,
  `Papers.arxiv_2311_18370.ex46Map_satisfies_mordukhovich_conditions`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 4, Example 4.2 (`lines 907–912`).
- Section 4, Example 4.4 (`\label{VD44}`, `lines 985–998`).
- Section 4, Example 4.6 (`lines 1134–1144`).

## Formalization Notes

- Example 4.2 (`README.md#formalization-notes` Item 5, `main.tex:909–910`): `J(F) = {0}` is false
  for `ex42Map`
  (`J(F) = ℝ`); `ex42RepairedMap` restores `J(F) = {0}`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Local Helpers -/

section Helpers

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

private lemma tendsto_norm_natCast : Tendsto (fun k : ℕ ↦ ‖(k : ℝ)‖) atTop atTop := by
  have h : ∀ k : ℕ, ‖(k : ℝ)‖ = (k : ℝ) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  simpa only [h] using tendsto_natCast_atTop_atTop

private lemma tendsto_norm_neg_natCast : Tendsto (fun k : ℕ ↦ ‖-(k : ℝ)‖) atTop atTop := by
  have h : ∀ k : ℕ, ‖-(k : ℝ)‖ = (k : ℝ) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
  simpa only [h] using tendsto_natCast_atTop_atTop

private lemma not_isLinearlyOpenAtInf_of_tail
    {F : ℝ → Set ℝ} (h0 : ∀ x : ℝ, (0 : ℝ) ∈ F x)
    (hlb : ∀ x y : ℝ, 1 < x → y ∈ F x → y = 0 ∨ x ≤ y) :
    ¬ IsLinearlyOpenAtInf F 0 := by
  rw [isLinearlyOpenAtInf_iff]
  rintro ⟨R, μ, ε, V, _, hμ, hε, hV, hopen⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  let r : ℝ := min (ε / 2) (min (δ / (2 * μ)) (1 / (2 * μ)))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr_lt : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hμr_lt : μ * r < δ := by
    have h1 : r ≤ δ / (2 * μ) := (min_le_right _ _).trans (min_le_left _ _)
    calc μ * r ≤ μ * (δ / (2 * μ)) := mul_le_mul_of_nonneg_left h1 hμ.le
      _ = δ / 2 := by field_simp [hμ.ne']
      _ < δ := half_lt_self hδ
  have hμr_le : μ * r ≤ 1 / 2 := by
    have h1 : r ≤ 1 / (2 * μ) := (min_le_right _ _).trans (min_le_right _ _)
    calc μ * r ≤ μ * (1 / (2 * μ)) := mul_le_mul_of_nonneg_left h1 hμ.le
      _ = 1 / 2 := by field_simp [hμ.ne']
  let x : ℝ := max R 1 + r + 1
  have hx_norm : R < ‖x‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith [le_max_left R 1]
  have hmem_lhs : μ * r ∈ (F x + closedBall (0 : ℝ) (μ * r)) ∩ V := by
    refine ⟨⟨0, h0 x, μ * r, ?_, zero_add _⟩, hball ?_⟩
    · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos hμ hr_pos)]
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos hμ hr_pos)]
      exact hμr_lt
  obtain ⟨x', hx'_ball, hx'_mem⟩ :=
    SetValuedMap.mem_image_iff.1 (hopen x hx_norm r ⟨hr_pos, hr_lt⟩ hmem_lhs)
  rw [mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at hx'_ball
  have hx'_gt : 1 < x' := by linarith [abs_le.1 hx'_ball, le_max_right R 1]
  rcases hlb x' (μ * r) hx'_gt hx'_mem with heq | hle
  · exact (mul_pos hμ hr_pos).ne' heq
  · linarith

private lemma norm_toLp_fin2_eq (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eucl2_eq (u v : Eucl 2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply', RCLike.conj_to_real]

end Helpers

/-! ### 1. Example 4.2 (`main.tex:907–912`) -/

section Example42

/-- Set-valued mapping `F(x) = {0} ∪ [x, +∞)` from Example 4.2. -/
def ex42Map : ℝ → Set ℝ := fun x ↦ insert 0 (Set.Ici x)

theorem ex42Map_def : ex42Map = fun x ↦ insert 0 (Set.Ici x) := by rfl

@[simp]
theorem ex42Map_apply (x : ℝ) : ex42Map x = insert 0 (Set.Ici x) := by rfl

theorem mem_ex42Map_iff {x y : ℝ} : y ∈ ex42Map x ↔ y = 0 ∨ x ≤ y := Iff.rfl

/-- `0` belongs to the Jelonek set of `ex42Map`. -/
theorem zero_mem_jelonekSet_ex42Map : (0 : ℝ) ∈ jelonekSet ex42Map :=
  mem_jelonekSet_iff.2 ⟨fun k : ℕ ↦ (k : ℝ), fun _ ↦ 0,
    fun _ ↦ mem_ex42Map_iff.2 (Or.inl rfl), tendsto_norm_natCast, tendsto_const_nhds⟩

/-- Erratum witness for `main.tex:910`: since `‖x_k‖ → ∞` allows `x_k → -∞`, every real number
lies in `jelonekSet ex42Map` (`J(F) = ℝ`). -/
theorem jelonekSet_ex42Map_eq_univ : jelonekSet ex42Map = Set.univ := by
  refine eq_univ_iff_forall.2 fun y ↦ mem_jelonekSet_iff.2 ?_
  refine ⟨fun k : ℕ ↦ -(k : ℝ) - |y|, fun _ ↦ y, fun k ↦ mem_ex42Map_iff.2 (Or.inr ?_),
    ?_, tendsto_const_nhds⟩
  · linarith [neg_abs_le y, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hnorm : ∀ k : ℕ, ‖-(k : ℝ) - |y|‖ = (k : ℝ) + |y| := fun k ↦ by
      rw [Real.norm_eq_abs, show -(k : ℝ) - |y| = -((k : ℝ) + |y|) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Explicit counterexample to `J(F) = {0}` in `main.tex:910`: `(1 : ℝ) ∈ jelonekSet ex42Map`. -/
theorem jelonekSet_ex42Map_ne_singleton : jelonekSet ex42Map ≠ {(0 : ℝ)} := by
  intro h
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := by rw [← h, jelonekSet_ex42Map_eq_univ]; trivial
  exact one_ne_zero (mem_singleton_iff.1 h1)

/-- Normal cone at `(∞, 0)` to `graph ex42Map` equals `{0} × ℝ`. -/
theorem normalConeAtInf_graph_ex42Map_zero :
    normalConeAtInf (SetValuedMap.graph ex42Map) 0 = {(0 : ℝ)} ×ˢ Set.univ := by
  ext ⟨u, v⟩
  simp only [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff, mem_univ, and_true]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, _⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (2 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds 0 one_pos))
    have hev : ∀ᶠ k in atTop, uk k = 0 := eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ by
      have hx2 : 2 < |xk k| := by
        simpa [Real.norm_eq_abs] using hN₁ k ((le_max_left N₁ N₂).trans hk)
      have hy1 : |yk k| < 1 := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
          hN₂ k ((le_max_right N₁ N₂).trans hk)
      have hgk : (xk k, yk k) ∈ SetValuedMap.graph ex42Map :=
        (mem_prodFrechetNormalCone_real_iff.1 (hmem k)).1
      change yk k ∈ ex42Map (xk k) at hgk
      rw [mem_ex42Map_iff] at hgk
      rcases lt_or_gt_of_ne (show xk k ≠ 0 by intro h0; rw [h0, abs_zero] at hx2; linarith) with
        hxneg | hxpos
      · have hxk_lt : xk k < -2 := by linarith [abs_of_neg hxneg]
        refine (eq_zero_of_prodFrechetNormalCone_nhds (δ := 1 / 2) (by norm_num) ?_ (hmem k)).1
        intro x' y' hx' hy'
        exact mem_ex42Map_iff.2 (Or.inr (by linarith [abs_lt.1 hx', abs_lt.1 hy', abs_lt.1 hy1]))
      · have hxk_gt : 2 < xk k := by linarith [abs_of_pos hxpos]
        have hy0 : yk k = 0 := hgk.resolve_right (by linarith [abs_lt.1 hy1])
        have hmem' := hmem k
        rw [hy0] at hmem'
        exact fst_eq_zero_of_prodFrechetNormalCone_horiz one_pos
          (fun x' _ ↦ mem_ex42Map_iff.2 (Or.inl rfl)) hmem'⟩
    exact tendsto_nhds_unique (hu.congr' hev) tendsto_const_nhds
  · rintro rfl
    refine ⟨fun k : ℕ ↦ (k : ℝ) + 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ v, fun k ↦ ?_,
      ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    · refine mem_prodFrechetNormalCone_real_of_nonpos
        (mem_ex42Map_iff.2 (Or.inl rfl)) one_pos fun x' y' hmem hx' hy' ↦ ?_
      change y' ∈ ex42Map x' at hmem
      have hx'_gt : (1 : ℝ) < x' := by linarith [abs_lt.1 hx', (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hy'_eq : y' = 0 := (mem_ex42Map_iff.1 hmem).resolve_right (by linarith [abs_lt.1 hy'])
      simp [hy'_eq]
    · have hnorm : ∀ k : ℕ, ‖(k : ℝ) + 2‖ = (k : ℝ) + 2 := fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Kernel of the coderivative at `(∞, 0)` of `ex42Map` is all of `ℝ`. -/
theorem kerCoderivativeAtInf_ex42Map_zero : kerCoderivativeAtInf ex42Map 0 = Set.univ := by
  ext v
  rw [mem_kerCoderivativeAtInf_iff, mem_coderivativeAtInf_iff,
    normalConeAtInf_graph_ex42Map_zero]
  simp

theorem kerCoderivativeAtInf_ex42Map_zero_ne_zero :
    kerCoderivativeAtInf ex42Map 0 ≠ {(0 : ℝ)} := by
  rw [kerCoderivativeAtInf_ex42Map_zero]
  intro h
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := by rw [← h]; trivial
  exact one_ne_zero (mem_singleton_iff.1 h1)

/-- `ex42Map` fails linear openness, metric regularity, and inverse Lipschitz-likeness at
`(∞, 0)`. -/
theorem not_wellPosed_atInf_ex42Map_zero :
    ¬ IsLinearlyOpenAtInf ex42Map 0 ∧
    ¬ IsMetricallyRegularAtInf ex42Map 0 ∧
    ¬ IsInverseLipschitzLikeAtInf ex42Map 0 := by
  refine ⟨not_isLinearlyOpenAtInf_of_tail (fun _ ↦ Or.inl rfl) (fun _ _ _ h ↦ h), ?_, ?_⟩
  · rw [isMetricallyRegularAtInf_iff]
    rintro ⟨R, ℓ, γ, V, hR, hℓ, hγ, hV, hreg⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    let y : ℝ := -min (δ / 2) (γ / 2)
    have hy_neg : y < 0 := by dsimp [y]; linarith [lt_min (half_pos hδ) (half_pos hγ)]
    have hy_V : y ∈ V := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hy_neg]
      dsimp [y]; linarith [min_le_left (δ / 2) (γ / 2)])
    let x : ℝ := max R (ℓ * (-y) + 1) + 1
    have hx_norm : R < ‖x‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hR, le_max_left R (ℓ * (-y) + 1)])]
      linarith [le_max_left R (ℓ * (-y) + 1)]
    have hdist_le : Metric.infDist y (ex42Map x) ≤ -y := by
      have h0 := Metric.infDist_le_dist_of_mem (x := y)
        (mem_ex42Map_iff.2 (Or.inl rfl) : (0 : ℝ) ∈ ex42Map x)
      simpa [dist_zero_right, Real.norm_eq_abs, (abs_of_neg hy_neg)] using h0
    have hdist_lt : Metric.infDist y (ex42Map x) < γ := by
      have : -y ≤ γ / 2 := by dsimp [y]; linarith [min_le_right (δ / 2) (γ / 2)]
      linarith
    obtain ⟨hne, hle⟩ := hreg x hx_norm y hy_V ⟨0, Or.inl rfl⟩ hdist_lt
    have hdist_ge : x ≤ Metric.infDist x (SetValuedMap.inv ex42Map y) := by
      refine (Metric.le_infDist hne).2 fun x' hx' ↦ ?_
      rw [SetValuedMap.mem_inv_iff, mem_ex42Map_iff] at hx'
      have hx'_le : x' ≤ y := hx'.resolve_left hy_neg.ne
      rw [dist_eq_norm, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [le_max_left R (ℓ * (-y) + 1)])]
      linarith
    have hx_gt : ℓ * (-y) < x := by linarith [le_max_right R (ℓ * (-y) + 1)]
    linarith [mul_le_mul_of_nonneg_left hdist_le hℓ.le]
  · rw [isInverseLipschitzLikeAtInf_iff]
    rintro ⟨R, ℓ, V, hR, hℓ, hV, hlip⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    have hy0_V : (0 : ℝ) ∈ V := hball (Metric.mem_ball_self hδ)
    let y : ℝ := -min (δ / 2) (1 / (2 * ℓ))
    have hy_neg : y < 0 := by
      dsimp [y]; linarith [lt_min (half_pos hδ) (by positivity : (0 : ℝ) < 1 / (2 * ℓ))]
    have hy_V : y ∈ V := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hy_neg]
      dsimp [y]; linarith [min_le_left (δ / 2) (1 / (2 * ℓ))])
    let x : ℝ := R + 1
    have hx_mem : x ∈ SetValuedMap.inv ex42Map 0 ∩ {z : ℝ | R < ‖z‖} := by
      refine ⟨Or.inl rfl, ?_⟩
      change R < ‖x‖
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    obtain ⟨x', hx', c, hc, hsum⟩ := hlip 0 hy0_V y hy_V hx_mem
    rw [SetValuedMap.mem_inv_iff, mem_ex42Map_iff] at hx'
    have hx'_le : x' ≤ y := hx'.resolve_left hy_neg.ne
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hc
    have hdiff : |x - x'| ≤ ℓ * (-y) := by
      have heq : x - x' = c := by linarith
      rw [heq]
      simpa [Real.norm_eq_abs, (abs_of_neg hy_neg)] using hc
    have hbound : ℓ * (-y) ≤ 1 / 2 := by
      have : -y ≤ 1 / (2 * ℓ) := by dsimp [y]; linarith [min_le_right (δ / 2) (1 / (2 * ℓ))]
      calc ℓ * (-y) ≤ ℓ * (1 / (2 * ℓ)) := mul_le_mul_of_nonneg_left this hℓ.le
        _ = 1 / 2 := by field_simp [hℓ.ne']
    have hge : R + 1 ≤ |x - x'| := by rw [abs_of_nonneg (by linarith)]; linarith
    linarith

/-- Sharp repair for Example 4.2 (`main.tex:909–910`): `F(x) = {0} ∪ [|x|, +∞)` has `J(F) = {0}`
while preserving `N_{gph F}(∞, 0) = {0} × ℝ`, `ker D*F(∞, 0) = ℝ`, and failure of (ii)–(iv). -/
def ex42RepairedMap : ℝ → Set ℝ := fun x ↦ insert 0 (Set.Ici |x|)

theorem ex42RepairedMap_def : ex42RepairedMap = fun x ↦ insert 0 (Set.Ici |x|) := by rfl

@[simp]
theorem ex42RepairedMap_apply (x : ℝ) : ex42RepairedMap x = insert 0 (Set.Ici |x|) := by rfl

theorem mem_ex42RepairedMap_iff {x y : ℝ} : y ∈ ex42RepairedMap x ↔ y = 0 ∨ |x| ≤ y := Iff.rfl

/-- The Jelonek set of `ex42RepairedMap` is `{0}`. -/
theorem jelonekSet_ex42RepairedMap_eq_singleton : jelonekSet ex42RepairedMap = {(0 : ℝ)} := by
  ext y
  rw [mem_jelonekSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨xk, yk, hmem, hx, hy⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds y one_pos))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (|y| + 1)))
    have hev : ∀ᶠ k in atTop, yk k = 0 := eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ by
      have hyb : |yk k - y| < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using
          hN₁ k ((le_max_left N₁ N₂).trans hk)
      have hxb : |y| + 1 < |xk k| := by
        simpa [Real.norm_eq_abs] using hN₂ k ((le_max_right N₁ N₂).trans hk)
      have hy_lt : yk k < |y| + 1 := by linarith [abs_lt.1 hyb, le_abs_self y]
      exact (mem_ex42RepairedMap_iff.1 (hmem k)).resolve_right (by linarith)⟩
    exact tendsto_nhds_unique (hy.congr' hev) tendsto_const_nhds
  · rintro rfl
    exact ⟨fun k : ℕ ↦ (k : ℝ), fun _ ↦ 0,
      fun _ ↦ mem_ex42RepairedMap_iff.2 (Or.inl rfl), tendsto_norm_natCast, tendsto_const_nhds⟩

/-- Normal cone at `(∞, 0)` to `graph ex42RepairedMap` equals `{0} × ℝ`. -/
theorem normalConeAtInf_graph_ex42RepairedMap_zero :
    normalConeAtInf (SetValuedMap.graph ex42RepairedMap) 0 = {(0 : ℝ)} ×ˢ Set.univ := by
  ext ⟨u, v⟩
  simp only [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff, mem_univ, and_true]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, _⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (2 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds 0 one_pos))
    have hev : ∀ᶠ k in atTop, uk k = 0 := eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ by
      have hx2 : 2 < |xk k| := by
        simpa [Real.norm_eq_abs] using hN₁ k ((le_max_left N₁ N₂).trans hk)
      have hy1 : |yk k| < 1 := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
          hN₂ k ((le_max_right N₁ N₂).trans hk)
      have hgk : (xk k, yk k) ∈ SetValuedMap.graph ex42RepairedMap :=
        (mem_prodFrechetNormalCone_real_iff.1 (hmem k)).1
      change yk k ∈ ex42RepairedMap (xk k) at hgk
      have hy0 : yk k = 0 :=
        (mem_ex42RepairedMap_iff.1 hgk).resolve_right (by linarith [abs_lt.1 hy1])
      have hmem' := hmem k
      rw [hy0] at hmem'
      exact fst_eq_zero_of_prodFrechetNormalCone_horiz one_pos
        (fun x' _ ↦ mem_ex42RepairedMap_iff.2 (Or.inl rfl)) hmem'⟩
    exact tendsto_nhds_unique (hu.congr' hev) tendsto_const_nhds
  · rintro rfl
    refine ⟨fun k : ℕ ↦ (k : ℝ) + 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ v, fun k ↦ ?_,
      ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    · refine mem_prodFrechetNormalCone_real_of_nonpos
        (mem_ex42RepairedMap_iff.2 (Or.inl rfl)) one_pos fun x' y' hmem hx' hy' ↦ ?_
      change y' ∈ ex42RepairedMap x' at hmem
      have hx'_gt : (1 : ℝ) < |x'| := by
        have hx'_pos : 1 < x' := by linarith [abs_lt.1 hx', (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        linarith [le_abs_self x']
      have hy'_eq : y' = 0 :=
        (mem_ex42RepairedMap_iff.1 hmem).resolve_right (by linarith [abs_lt.1 hy'])
      simp [hy'_eq]
    · have hnorm : ∀ k : ℕ, ‖(k : ℝ) + 2‖ = (k : ℝ) + 2 := fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem kerCoderivativeAtInf_ex42RepairedMap_zero :
    kerCoderivativeAtInf ex42RepairedMap 0 = Set.univ := by
  ext v
  rw [mem_kerCoderivativeAtInf_iff, mem_coderivativeAtInf_iff,
    normalConeAtInf_graph_ex42RepairedMap_zero]
  simp

theorem not_wellPosed_atInf_ex42RepairedMap_zero :
    ¬ IsLinearlyOpenAtInf ex42RepairedMap 0 ∧
    ¬ IsMetricallyRegularAtInf ex42RepairedMap 0 ∧
    ¬ IsInverseLipschitzLikeAtInf ex42RepairedMap 0 := by
  refine ⟨not_isLinearlyOpenAtInf_of_tail (fun _ ↦ Or.inl rfl) (fun x y hx h ↦ ?_), ?_, ?_⟩
  · rcases h with rfl | hle
    · exact Or.inl rfl
    · exact Or.inr (hle.trans' (le_abs_self x))
  · rw [isMetricallyRegularAtInf_iff]
    rintro ⟨R, ℓ, γ, V, hR, hℓ, hγ, hV, hreg⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    let y : ℝ := -min (δ / 2) (γ / 2)
    have hy_neg : y < 0 := by dsimp [y]; linarith [lt_min (half_pos hδ) (half_pos hγ)]
    have hy_V : y ∈ V := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hy_neg]
      dsimp [y]; linarith [min_le_left (δ / 2) (γ / 2)])
    let x : ℝ := R + 1
    have hx_norm : R < ‖x‖ := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    have hdist_lt : Metric.infDist y (ex42RepairedMap x) < γ := by
      have hle : Metric.infDist y (ex42RepairedMap x) ≤ -y := by
        have h0 := Metric.infDist_le_dist_of_mem (x := y)
          (mem_ex42RepairedMap_iff.2 (Or.inl rfl) : (0 : ℝ) ∈ ex42RepairedMap x)
        simpa [dist_zero_right, Real.norm_eq_abs, (abs_of_neg hy_neg)] using h0
      have : -y ≤ γ / 2 := by dsimp [y]; linarith [min_le_right (δ / 2) (γ / 2)]
      linarith
    obtain ⟨⟨x', hx'⟩, _⟩ := hreg x hx_norm y hy_V ⟨0, Or.inl rfl⟩ hdist_lt
    rw [SetValuedMap.mem_inv_iff, mem_ex42RepairedMap_iff] at hx'
    rcases hx' with heq | hle
    · exact hy_neg.ne heq
    · linarith [abs_nonneg x']
  · rw [isInverseLipschitzLikeAtInf_iff]
    rintro ⟨R, ℓ, V, hR, hℓ, hV, hlip⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    have hy0_V : (0 : ℝ) ∈ V := hball (Metric.mem_ball_self hδ)
    let y : ℝ := -(δ / 2)
    have hy_neg : y < 0 := by dsimp [y]; linarith
    have hy_V : y ∈ V := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hy_neg]
      dsimp [y]; linarith)
    let x : ℝ := R + 1
    have hx_mem : x ∈ SetValuedMap.inv ex42RepairedMap 0 ∩ {z : ℝ | R < ‖z‖} := by
      refine ⟨Or.inl rfl, ?_⟩
      change R < ‖x‖
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    obtain ⟨x', hx', _⟩ := hlip 0 hy0_V y hy_V hx_mem
    rw [SetValuedMap.mem_inv_iff, mem_ex42RepairedMap_iff] at hx'
    rcases hx' with heq | hle
    · exact hy_neg.ne heq
    · linarith [abs_nonneg x']

end Example42

/-! ### 2. Example 4.4(i) (`main.tex:986–995`) -/

section Example44i

/-- Set-valued mapping `F(x) = {1 / (x + 1)}` for `x ∈ ℕ`, `∅` otherwise (Example 4.4(i)). -/
noncomputable def ex44iMap : ℝ → Set ℝ := fun x ↦ by
  classical exact if ∃ n : ℕ, x = (n : ℝ) then {1 / (x + 1)} else ∅

theorem ex44iMap_def :
    ex44iMap = fun x ↦ by
      classical exact if ∃ n : ℕ, x = (n : ℝ) then {1 / (x + 1)} else ∅ := by rfl

@[simp]
theorem ex44iMap_nat (n : ℕ) : ex44iMap (n : ℝ) = {((n : ℝ) + 1)⁻¹} := by
  classical
  have h : ∃ m : ℕ, (n : ℝ) = (m : ℝ) := ⟨n, rfl⟩
  simp [ex44iMap]

@[simp]
theorem mem_ex44iMap_iff {x y : ℝ} :
    y ∈ ex44iMap x ↔ ∃ n : ℕ, x = (n : ℝ) ∧ y = ((n : ℝ) + 1)⁻¹ := by
  classical
  by_cases h : ∃ n : ℕ, x = (n : ℝ)
  · rcases h with ⟨n, rfl⟩
    simp only [ex44iMap_nat, mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨n, rfl, hy⟩, fun ⟨m, hm, hy⟩ ↦ by
      have heq : n = m := Nat.cast_injective hm
      subst heq; exact hy⟩
  · rw [ex44iMap, ite_eq_right_iff.mpr (fun hm ↦ absurd hm h)]
    simp only [mem_empty_iff_false, false_iff, not_exists, not_and]
    rintro m rfl _
    exact h ⟨m, rfl⟩

/-- The Jelonek set of `ex44iMap` is `{0}`. -/
theorem jelonekSet_ex44iMap_eq_singleton : jelonekSet ex44iMap = {(0 : ℝ)} := by
  ext y
  rw [mem_jelonekSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨xk, yk, hmem, hx, hy⟩
    choose nk hxk hyk using fun k ↦ mem_ex44iMap_iff.1 (hmem k)
    have hnorm : ∀ k, ‖xk k‖ = (nk k : ℝ) := fun k ↦ by
      rw [hxk k, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hlim_nat : Tendsto (fun k ↦ (nk k : ℝ) + 1) atTop atTop :=
      (hx.congr fun k ↦ hnorm k).atTop_add tendsto_const_nhds
    have hy0 : Tendsto yk atTop (𝓝 0) := by
      have hinv : Tendsto (fun k ↦ ((nk k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlim_nat
      exact hinv.congr fun k ↦ (hyk k).symm
    exact tendsto_nhds_unique hy hy0
  · rintro rfl
    refine ⟨fun k : ℕ ↦ (k : ℝ), fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹,
      fun k ↦ mem_ex44iMap_iff.2 ⟨k, rfl, rfl⟩, tendsto_norm_natCast, ?_⟩
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))

/-- Every point on `graph ex44iMap` is isolated, so `N_{gph F}(∞, 0) = ℝ × ℝ`. -/
theorem normalConeAtInf_graph_ex44iMap_zero :
    normalConeAtInf (SetValuedMap.graph ex44iMap) 0 = Set.univ := by
  refine eq_univ_iff_forall.2 fun ⟨u, v⟩ ↦ mem_normalConeAtInf_iff.2 ?_
  refine ⟨fun k : ℕ ↦ (k : ℝ), fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ u, fun _ ↦ v,
    fun k ↦ ?_, tendsto_norm_natCast, ?_, tendsto_const_nhds, tendsto_const_nhds⟩
  · refine mem_prodFrechetNormalCone_real_of_nonpos
      (mem_ex44iMap_iff.2 ⟨k, rfl, rfl⟩) (by norm_num : (0 : ℝ) < 1 / 2)
      fun x' y' hmem hx' _ ↦ ?_
    obtain ⟨m, rfl, rfl⟩ := mem_ex44iMap_iff.1 hmem
    have hmn : m = k := by
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · exfalso; have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [abs_lt.1 hx']
      · rfl
      · exfalso; have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [abs_lt.1 hx']
    subst hmn
    simp
  · simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))

/-- Coderivative of `ex44iMap` at `(∞, 0)` evaluated at `0` equals `ℝ`. -/
theorem coderivativeAtInf_ex44iMap_zero_zero : coderivativeAtInf ex44iMap 0 0 = Set.univ := by
  ext u
  rw [mem_coderivativeAtInf_iff, neg_zero, normalConeAtInf_graph_ex44iMap_zero]
  simp

/-- `ex44iMap` is Lipschitz-like around `(∞, 0)` with modulus `1`. -/
theorem isLipschitzLikeAtInfWith_ex44iMap_zero : IsLipschitzLikeAtInfWith ex44iMap 0 1 := by
  rw [isLipschitzLikeAtInfWith_iff]
  refine ⟨1, Set.univ, one_pos, one_pos, univ_mem, fun x hx x' hx' y hy ↦ ?_⟩
  obtain ⟨y₀, _, hy₀⟩ := SetValuedMap.mem_image_iff.1 hx.1
  obtain ⟨y₁, _, hy₁⟩ := SetValuedMap.mem_image_iff.1 hx'.1
  rw [SetValuedMap.mem_inv_iff, mem_ex44iMap_iff] at hy₀ hy₁
  rcases hy₀ with ⟨n, rfl, _⟩
  rcases hy₁ with ⟨m, rfl, _⟩
  obtain ⟨w, hw, rfl⟩ := mem_ex44iMap_iff.1 hy.1
  have hnw : n = w := Nat.cast_injective hw
  subst hnw
  refine ⟨((m : ℝ) + 1)⁻¹, mem_ex44iMap_iff.2 ⟨m, rfl, rfl⟩,
    ((n : ℝ) + 1)⁻¹ - ((m : ℝ) + 1)⁻¹, ?_, by ring⟩
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, one_mul, Real.norm_eq_abs]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hprod : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have heq : ((n : ℝ) + 1)⁻¹ - ((m : ℝ) + 1)⁻¹ =
      ((m : ℝ) - (n : ℝ)) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
    field_simp [h1.ne', h2.ne']; ring
  rw [heq, abs_div, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
  exact div_le_self (abs_nonneg _) hprod

private lemma not_isOpen_inv_image_ex44iMap_aux {V S : Set ℝ} (h0V : (0 : ℝ) ∈ V) (hV : IsOpen V)
    (R : ℝ) (hsub : SetValuedMap.image (SetValuedMap.inv ex44iMap) V ∩ {x : ℝ | R < ‖x‖} ⊆ S)
    (hS : S ⊆ SetValuedMap.image (SetValuedMap.inv ex44iMap) V) : ¬ IsOpen S := by
  intro hopen
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
  obtain ⟨n, hn⟩ := exists_nat_gt (max R (δ⁻¹))
  have hnR : R < (n : ℝ) := (le_max_left R (δ⁻¹)).trans_lt hn
  have hnδ : δ⁻¹ < (n : ℝ) := (le_max_right R (δ⁻¹)).trans_lt hn
  have hinv_mem : ((n : ℝ) + 1)⁻¹ ∈ V := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_lt_of_inv_lt₀ hδ (by linarith)
  have hmem : (n : ℝ) ∈ S := hsub ⟨SetValuedMap.mem_image_iff.2
    ⟨((n : ℝ) + 1)⁻¹, hinv_mem, mem_ex44iMap_iff.2 ⟨n, rfl, rfl⟩⟩, by
    change R < ‖(n : ℝ)‖; rwa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]⟩
  obtain ⟨ε, hε, hball_x⟩ := Metric.isOpen_iff.1 hopen (n : ℝ) hmem
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_lt_ε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hpert := hS (hball_x (by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos ht_pos]
    exact ht_lt_ε))
  obtain ⟨y, _, hy⟩ := SetValuedMap.mem_image_iff.1 hpert
  rw [SetValuedMap.mem_inv_iff, mem_ex44iMap_iff] at hy
  obtain ⟨m, hm, _⟩ := hy
  have hlt1 : (n : ℝ) < (m : ℝ) := by linarith
  have hlt2 : (m : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : n < m := Nat.cast_lt.1 hlt1
  have h2 : m < n + 1 := by exact_mod_cast hlt2
  omega

/-- For every `R > 0` and open neighborhood `V` of `0`, `F⁻¹(V) \ B_R` is not open for
`F = ex44iMap`. -/
theorem not_isOpen_inv_image_inter_ex44iMap :
    ∀ (R : ℝ) (V : Set ℝ), 0 < R → IsOpen V → (0 : ℝ) ∈ V →
      ¬ IsOpen (SetValuedMap.image (SetValuedMap.inv ex44iMap) V ∩ {x : ℝ | R < ‖x‖}) :=
  fun R _ _ hV h0V ↦ not_isOpen_inv_image_ex44iMap_aux h0V hV R Subset.rfl inter_subset_left

/-- For every open neighborhood `V` of `0`, `F⁻¹(V)` is not open for `F = ex44iMap`. -/
theorem not_isOpen_inv_image_ex44iMap :
    ∀ V : Set ℝ, IsOpen V → (0 : ℝ) ∈ V →
      ¬ IsOpen (SetValuedMap.image (SetValuedMap.inv ex44iMap) V) :=
  fun _ hV h0V ↦ not_isOpen_inv_image_ex44iMap_aux h0V hV 0 inter_subset_left Subset.rfl

end Example44i

/-! ### 3. Example 4.4(ii) (`main.tex:996–998`) -/

section Example44ii

/-- Set-valued mapping `F(x₁, x₂) = {x₁ - x₂²}` from Example 4.4(ii). -/
def ex44iiMap : Eucl 2 → Set ℝ := fun x ↦ {x 0 - (x 1) ^ 2}

theorem ex44iiMap_def : ex44iiMap = fun x ↦ {x 0 - (x 1) ^ 2} := by rfl

@[simp]
theorem ex44iiMap_apply (x : Eucl 2) : ex44iiMap x = {x 0 - (x 1) ^ 2} := by rfl

theorem mem_ex44iiMap_iff {x : Eucl 2} {y : ℝ} : y ∈ ex44iiMap x ↔ y = x 0 - (x 1) ^ 2 :=
  Iff.rfl

/-- `0` belongs to the Jelonek set of `ex44iiMap`. -/
theorem zero_mem_jelonekSet_ex44iiMap : (0 : ℝ) ∈ jelonekSet ex44iiMap := by
  rw [mem_jelonekSet_iff]
  refine ⟨fun k : ℕ ↦ WithLp.toLp 2 ![(k : ℝ) ^ 2, (k : ℝ)], fun _ ↦ 0,
    fun _ ↦ by simp, ?_, tendsto_const_nhds⟩
  refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  have hle := PiLp.norm_apply_le (WithLp.toLp 2 ![(k : ℝ) ^ 2, (k : ℝ)]) 1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simpa [Real.norm_eq_abs, (abs_of_nonneg hk0)] using hle

private lemma fst_zero_eq_neg_snd_of_prodFrechetNormalCone_ex44iiMap
    {x u : Eucl 2} {y w : ℝ}
    (hmem : (u, w) ∈ prodFrechetNormalCone (SetValuedMap.graph ex44iiMap) (x, y)) :
    u 0 = -w := by
  rw [mem_prodFrechetNormalCone_iff_exists_pos] at hmem
  have hy : y = x 0 - (x 1) ^ 2 := hmem.1
  have hle : ∀ ε > (0 : ℝ), |u 0 + w| ≤ ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, hineq⟩ := hmem.2 ε hε
    let s : ℝ := min (δ / 2) 1
    have hs : 0 < s := lt_min (half_pos hδ) one_pos
    have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    let hvec : Eucl 2 := WithLp.toLp 2 ![s, 0]
    have hh_norm : ‖hvec‖ = s := by
      rw [norm_toLp_fin2_eq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hs.le]
    have hmem_pos : (x + hvec, y + s) ∈ SetValuedMap.graph ex44iiMap := by
      change y + s ∈ ex44iiMap (x + hvec)
      rw [mem_ex44iiMap_iff, hy]; simp [hvec]; ring
    have hmem_neg : (x - hvec, y - s) ∈ SetValuedMap.graph ex44iiMap := by
      change y - s ∈ ex44iiMap (x - hvec)
      rw [mem_ex44iiMap_iff, hy]; simp [hvec]; ring
    have hpos := hineq (x + hvec) (y + s) hmem_pos
      (by simpa [hh_norm] using hsδ) (by simpa [Real.norm_eq_abs, (abs_of_pos hs)] using hsδ)
    have hneg := hineq (x - hvec) (y - s) hmem_neg
      (by simpa [norm_neg, hh_norm] using hsδ)
      (by simpa [Real.norm_eq_abs, abs_neg, (abs_of_pos hs)] using hsδ)
    rw [add_sub_cancel_left, add_sub_cancel_left, inner_eucl2_eq, RCLike.inner_apply',
      RCLike.conj_to_real, hh_norm, Real.norm_eq_abs, abs_of_pos hs, max_self] at hpos
    rw [sub_sub_cancel_left, sub_sub_cancel_left, inner_neg_right, inner_eucl2_eq,
      RCLike.inner_apply', RCLike.conj_to_real, norm_neg, hh_norm, Real.norm_eq_abs, abs_neg,
      abs_of_pos hs, max_self] at hneg
    have hvec0 : hvec 0 = s := rfl
    have hvec1 : hvec 1 = 0 := rfl
    rw [hvec0, hvec1, mul_zero, add_zero] at hpos hneg
    have h1 : u 0 + w ≤ ε := le_of_mul_le_mul_right (by linarith) hs
    have h2 : -(u 0 + w) ≤ ε := le_of_mul_le_mul_right (by linarith) hs
    exact abs_le.2 ⟨by linarith, h1⟩
  by_contra hne
  have hne' : u 0 + w ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
  have hlt := hle (|u 0 + w| / 2) (half_pos (abs_pos.2 hne'))
  linarith [abs_pos.2 hne']

private lemma mem_prodFrechetNormalCone_ex44iiMap (x : Eucl 2) (w : ℝ) :
    (WithLp.toLp 2 ![-w, 2 * x 1 * w], w) ∈
      prodFrechetNormalCone (SetValuedMap.graph ex44iiMap) (x, x 0 - (x 1) ^ 2) := by
  rw [mem_prodFrechetNormalCone_iff_exists_pos]
  refine ⟨rfl, fun ε hε ↦ ⟨min 1 (ε / (|w| + 1)), lt_min one_pos (by positivity), ?_⟩⟩
  intro x' y' hmem hx' _
  change y' = x' 0 - (x' 1) ^ 2 at hmem
  rw [hmem, inner_eucl2_eq, RCLike.inner_apply', RCLike.conj_to_real]
  have hu0 : (WithLp.toLp 2 ![-w, 2 * x 1 * w] : Eucl 2) 0 = -w := rfl
  have hu1 : (WithLp.toLp 2 ![-w, 2 * x 1 * w] : Eucl 2) 1 = 2 * x 1 * w := rfl
  rw [hu0, hu1]
  have hcomb : -w * (x' - x) 0 + 2 * x 1 * w * (x' - x) 1 +
      w * ((x' 0 - (x' 1) ^ 2) - (x 0 - (x 1) ^ 2)) = -w * ((x' - x) 1) ^ 2 := by
    have h0 : (x' - x) 0 = x' 0 - x 0 := rfl
    have h1 : (x' - x) 1 = x' 1 - x 1 := rfl
    rw [h0, h1]; ring
  rw [hcomb]
  have hnorm1 : |(x' - x) 1| ≤ ‖x' - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x) 1
  have hlt_w : |w| * ‖x' - x‖ ≤ ε := by
    have hx'_lt : ‖x' - x‖ ≤ ε / (|w| + 1) := hx'.le.trans (min_le_right _ _)
    calc |w| * ‖x' - x‖ ≤ |w| * (ε / (|w| + 1)) := mul_le_mul_of_nonneg_left hx'_lt (abs_nonneg w)
      _ ≤ (|w| + 1) * (ε / (|w| + 1)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε := by field_simp [(by positivity : (0 : ℝ) < |w| + 1).ne']
  calc -w * ((x' - x) 1) ^ 2 ≤ |w| * |(x' - x) 1| ^ 2 := by
        rw [← sq_abs ((x' - x) 1)]; exact mul_le_mul_of_nonneg_right (neg_le_abs w) (sq_nonneg _)
    _ ≤ |w| * ‖x' - x‖ ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq.2 (by
        rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hnorm1))
        (abs_nonneg w)
    _ = (|w| * ‖x' - x‖) * ‖x' - x‖ := by ring
    _ ≤ ε * ‖x' - x‖ := mul_le_mul_of_nonneg_right hlt_w (norm_nonneg _)
    _ ≤ ε * max ‖x' - x‖ ‖(x' 0 - (x' 1) ^ 2) - (x 0 - (x 1) ^ 2)‖ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le

/-- `D*F(∞, 0)(0) = {0} × ℝ` for `F = ex44iiMap`. -/
theorem coderivativeAtInf_ex44iiMap_zero_zero :
    coderivativeAtInf ex44iiMap 0 0 = {u : Eucl 2 | u 0 = 0} := by
  ext u
  rw [mem_coderivativeAtInf_iff, neg_zero, mem_normalConeAtInf_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨xk, yk, uk, wk, hmem, _, _, hu, hw⟩
    have heq : ∀ k, uk k 0 = -wk k := fun k ↦
      fst_zero_eq_neg_snd_of_prodFrechetNormalCone_ex44iiMap (hmem k)
    have hcoord0 : Tendsto (fun k ↦ uk k 0) atTop (𝓝 (u 0)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto u).comp hu
    have hneg : Tendsto (fun k ↦ -wk k) atTop (𝓝 0) := by simpa using hw.neg
    exact tendsto_nhds_unique (hcoord0.congr heq) hneg
  · intro hu0
    let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![((k : ℝ) + 1) ^ 2, (k : ℝ) + 1]
    let wk : ℕ → ℝ := fun k ↦ u 1 / (2 * ((k : ℝ) + 1))
    let uk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![-wk k, 2 * (xk k) 1 * wk k]
    have hwk_lim : Tendsto wk atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
      simpa [wk, mul_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hinv.const_mul (u 1 / 2)
    refine ⟨xk, fun _ ↦ 0, uk, wk, fun k ↦ ?_, ?_, tendsto_const_nhds, ?_, hwk_lim⟩
    · have hyk : (xk k) 0 - ((xk k) 1) ^ 2 = 0 := by
        change ((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) ^ 2 = 0; ring
      simpa only [hyk] using mem_prodFrechetNormalCone_ex44iiMap (xk k) (wk k)
    · refine tendsto_atTop_mono (fun k : ℕ ↦ ?_)
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
      have hle := PiLp.norm_apply_le (xk k) 1
      have hxk1 : (xk k) 1 = (k : ℝ) + 1 := rfl
      simpa [hxk1, Real.norm_eq_abs, (abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))]
        using hle
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub : ∀ k, ‖uk k - u‖ ≤ |wk k| := fun k ↦ by
        have h0 : (uk k - u) 0 = -wk k := by change -wk k - u 0 = -wk k; rw [hu0, sub_zero]
        have h1 : (uk k - u) 1 = 0 := by
          change 2 * ((k : ℝ) + 1) * (u 1 / (2 * ((k : ℝ) + 1))) - u 1 = 0
          have hne : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]; ring
        have hvec : uk k - u = WithLp.toLp 2 ![-wk k, 0] := by
          ext i; fin_cases i; exacts [h0, h1]
        rw [hvec, norm_toLp_fin2_eq, zero_pow two_ne_zero, add_zero, ← sq_abs (-wk k),
          abs_neg, Real.sqrt_sq (abs_nonneg _)]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hsub (by simpa using hwk_lim.abs)

/-- `ex44iiMap` is not Lipschitz-like around `(∞, 0)`. -/
theorem not_isLipschitzLikeAtInf_ex44iiMap_zero : ¬ IsLipschitzLikeAtInf ex44iiMap 0 := by
  rw [isLipschitzLikeAtInf_iff]
  rintro ⟨ℓ, hlip⟩
  rw [isLipschitzLikeAtInfWith_iff] at hlip
  obtain ⟨R, V, hR, hℓ, hV, hlip⟩ := hlip
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ one_pos
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  let t : ℝ := max R (max ℓ 1) + 1
  have ht_gt_R : R < t := by linarith [le_max_left R (max ℓ 1)]
  have ht_gt_ℓ : ℓ < t := by linarith [le_max_right R (max ℓ 1), le_max_left ℓ 1]
  have ht_gt_one : 1 < t := by linarith [le_max_right R (max ℓ 1), le_max_right ℓ 1]
  let s : ℝ := δ₀ / (4 * t)
  have hs_pos : 0 < s := by positivity
  let x : Eucl 2 := WithLp.toLp 2 ![t ^ 2, t]
  let x' : Eucl 2 := WithLp.toLp 2 ![t ^ 2, t + s]
  have h0V : (0 : ℝ) ∈ V := hball (Metric.mem_ball_self hδ)
  have hx_mem :
      x ∈ SetValuedMap.image (SetValuedMap.inv ex44iiMap) V ∩ {z : Eucl 2 | R < ‖z‖} := by
    refine ⟨SetValuedMap.mem_image_iff.2 ⟨0, h0V, ?_⟩, ?_⟩
    · simp [ex44iiMap, x]
    · have hle := PiLp.norm_apply_le x 1
      have hx1 : x 1 = t := rfl
      rw [hx1, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)] at hle
      exact ht_gt_R.trans_le hle
  let y' : ℝ := -(2 * t * s + s ^ 2)
  have hy'_eq : x' 0 - (x' 1) ^ 2 = y' := by change t ^ 2 - (t + s) ^ 2 = y'; dsimp [y']; ring
  have hy'_lt : |y'| < δ := by
    rw [abs_of_neg (neg_lt_zero.2 (by positivity))]
    have hts : 2 * t * s = δ₀ / 2 := by
      dsimp [s]; field_simp [(by positivity : (0 : ℝ) < t).ne']; ring
    have hs2 : s ^ 2 < δ₀ / 4 := by
      have hs_lt : s < 1 / 4 := by
        dsimp [s]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * t)]; nlinarith
      have hs_lt_d : s < δ₀ / 4 := by
        dsimp [s]; exact div_lt_div_of_pos_left hδ₀_pos (by positivity) (by linarith)
      nlinarith
    linarith
  have hy'_V : y' ∈ V := hball (by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy'_lt)
  have hx'_mem :
      x' ∈ SetValuedMap.image (SetValuedMap.inv ex44iiMap) V ∩ {z : Eucl 2 | R < ‖z‖} := by
    refine ⟨SetValuedMap.mem_image_iff.2 ⟨y', hy'_V, ?_⟩, ?_⟩
    · rw [SetValuedMap.mem_inv_iff, mem_ex44iiMap_iff]; exact hy'_eq.symm
    · have hle := PiLp.norm_apply_le x' 1
      have hx'1 : x' 1 = t + s := rfl
      rw [hx'1, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t + s)] at hle
      change R < ‖x'‖
      linarith
  have h0_sub : (0 : ℝ) ∈ ex44iiMap x ∩ V := ⟨by simp [ex44iiMap, x], h0V⟩
  obtain ⟨z, hz, c, hc, hsum⟩ := hlip x hx_mem x' hx'_mem h0_sub
  rw [mem_ex44iiMap_iff, hy'_eq] at hz
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hc
  have hdiff_norm : ‖x - x'‖ = s := by
    have hvec : x - x' = WithLp.toLp 2 ![0, -s] := by
      ext i; fin_cases i
      · change t ^ 2 - t ^ 2 = 0; ring
      · change t - (t + s) = -s; ring
    rw [hvec, norm_toLp_fin2_eq, zero_pow two_ne_zero, zero_add, neg_sq, Real.sqrt_sq hs_pos.le]
  rw [hdiff_norm] at hc
  have hbound : 2 * t * s + s ^ 2 ≤ ℓ * s := by
    have hc_eq : c = -y' := by linarith
    rw [hc_eq, abs_of_pos (by dsimp [y']; rw [neg_neg]; positivity)] at hc
    dsimp [y'] at hc; linarith
  nlinarith

/-- For every open set `V ⊆ ℝ`, `F⁻¹(V)` is open for `F = ex44iiMap`. -/
theorem isOpen_inv_image_ex44iiMap :
    ∀ V : Set ℝ, IsOpen V → IsOpen (SetValuedMap.image (SetValuedMap.inv ex44iiMap) V) := by
  intro V hV
  have heq : SetValuedMap.image (SetValuedMap.inv ex44iiMap) V =
      (fun x : Eucl 2 ↦ x 0 - (x 1) ^ 2) ⁻¹' V := by
    ext x
    simp [SetValuedMap.mem_image_iff, SetValuedMap.mem_inv_iff]
  rw [heq]
  exact hV.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))

end Example44ii

/-! ### 4. Example 4.6 (`main.tex:1134–1144`) -/

section Example46

/-- Set-valued mapping `F(x) = (-∞, 0]` for `x ≤ 0`, `{x²}` otherwise (Example 4.6). -/
noncomputable def ex46Map : ℝ → Set ℝ := fun x ↦ if x ≤ 0 then Set.Iic 0 else {x ^ 2}

theorem ex46Map_def : ex46Map = fun x ↦ if x ≤ 0 then Set.Iic 0 else {x ^ 2} := by rfl

@[simp]
theorem ex46Map_apply (x : ℝ) : ex46Map x = if x ≤ 0 then Set.Iic 0 else {x ^ 2} := by rfl

theorem mem_ex46Map_iff {x y : ℝ} :
    y ∈ ex46Map x ↔ (x ≤ 0 ∧ y ≤ 0) ∨ (0 < x ∧ y = x ^ 2) := by
  by_cases h : x ≤ 0
  · simp [ex46Map, h, not_lt_of_ge h]
  · simp [ex46Map, h, lt_of_not_ge h]

/-- The Jelonek set of `ex46Map` is `(-∞, 0]`. -/
theorem jelonekSet_ex46Map_eq_Iic : jelonekSet ex46Map = Set.Iic (0 : ℝ) := by
  ext y
  rw [mem_jelonekSet_iff, mem_Iic]
  constructor
  · rintro ⟨xk, yk, hmem, hx, hy⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds y one_pos))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hx.eventually (eventually_gt_atTop (Real.sqrt (|y| + 1) + 1)))
    have hev : ∀ᶠ k in atTop, yk k ≤ 0 := eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ by
      have hyb : |yk k - y| < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using
          hN₁ k ((le_max_left N₁ N₂).trans hk)
      have hxb : Real.sqrt (|y| + 1) + 1 < |xk k| := by
        simpa [Real.norm_eq_abs] using hN₂ k ((le_max_right N₁ N₂).trans hk)
      have hy_lt : yk k < |y| + 1 := by linarith [abs_lt.1 hyb, le_abs_self y]
      rcases mem_ex46Map_iff.1 (hmem k) with ⟨_, hyk⟩ | ⟨hxpos, hyk⟩
      · exact hyk
      · exfalso
        rw [abs_of_pos hxpos] at hxb
        have hsq : |y| + 1 < (xk k) ^ 2 := by
          have h1 : Real.sqrt (|y| + 1) < xk k := by linarith
          calc |y| + 1 = (Real.sqrt (|y| + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ < (xk k) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (|y| + 1)]) h1
        linarith⟩
    exact le_of_tendsto hy hev
  · intro hy
    exact ⟨fun k : ℕ ↦ -(k : ℝ), fun _ ↦ y,
      fun k ↦ mem_ex46Map_iff.2 (Or.inl ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hy⟩),
      tendsto_norm_neg_natCast, tendsto_const_nhds⟩

/-- Normal cone at `(∞, 0)` to `graph ex46Map` equals `{0} × [0, ∞)`. -/
theorem normalConeAtInf_graph_ex46Map_zero :
    normalConeAtInf (SetValuedMap.graph ex46Map) 0 = {(0 : ℝ)} ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨u, v⟩
  rw [mem_normalConeAtInf_iff, mem_prod, mem_singleton_iff, mem_Ici]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop (1 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds 0 one_pos))
    have hev_prop : ∀ᶠ k in atTop, uk k = 0 ∧ 0 ≤ vk k :=
      eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ by
        have hx1 : 1 < |xk k| := by
          simpa [Real.norm_eq_abs] using hN₁ k ((le_max_left N₁ N₂).trans hk)
        have hy1 : |yk k| < 1 := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
            hN₂ k ((le_max_right N₁ N₂).trans hk)
        have hgk : (xk k, yk k) ∈ SetValuedMap.graph ex46Map :=
          (mem_prodFrechetNormalCone_real_iff.1 (hmem k)).1
        change yk k ∈ ex46Map (xk k) at hgk
        rcases mem_ex46Map_iff.1 hgk with ⟨hxle, hyle⟩ | ⟨hxpos, hyeq⟩
        · have hxk_lt : xk k < -1 := by
            have hxneg : xk k < 0 := lt_of_le_of_ne hxle fun h0 ↦ by
              rw [h0, abs_zero] at hx1; linarith
            linarith [abs_of_neg hxneg]
          have hu0 : uk k = 0 :=
            fst_eq_zero_of_prodFrechetNormalCone_horiz (δ := 1 / 2) (by norm_num)
              (fun x' hx' ↦ mem_ex46Map_iff.2 (Or.inl ⟨by linarith [abs_lt.1 hx'], hyle⟩))
              (hmem k)
          refine ⟨hu0, ?_⟩
          rcases lt_or_eq_of_le hyle with hylt | hy0
          · have hv0 : vk k = 0 :=
              snd_eq_zero_of_prodFrechetNormalCone_vert (δ := min (1 / 2) (-yk k))
                (lt_min (by norm_num) (by linarith))
                (fun y' hy' ↦ mem_ex46Map_iff.2 (Or.inl ⟨hxle, by
                  have := (abs_lt.1 hy').2; linarith [min_le_right (1 / 2) (-yk k)]⟩))
                (hmem k)
            linarith
          · have hm := mem_prodFrechetNormalCone_real_iff.1 (hmem k)
            rw [hy0] at hm
            have hv_ge : ∀ ε > (0 : ℝ), -vk k ≤ ε := fun ε hε ↦ by
              obtain ⟨δ, hδ, hineq⟩ := hm.2 ε hε
              let s : ℝ := min (δ / 2) (1 / 2)
              have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
              have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
              have hmem_s : (xk k, -s) ∈ SetValuedMap.graph ex46Map :=
                mem_ex46Map_iff.2 (Or.inl ⟨hxle, by linarith⟩)
              have hineq_s := hineq (xk k) (-s) hmem_s (by simpa using hδ)
                (by simpa [sub_zero, abs_neg, (abs_of_pos hs)] using hsδ)
              simp only [sub_self, mul_zero, sub_zero, zero_add, abs_zero, abs_neg,
                (abs_of_pos hs), max_eq_right hs.le] at hineq_s
              exact le_of_mul_le_mul_right (by linarith) hs
            by_contra hv_lt
            push Not at hv_lt
            have hcontra := hv_ge ((-vk k) / 2) (half_pos (by linarith))
            linarith
        · exfalso
          rw [abs_of_pos hxpos] at hx1
          have hsq : 1 < (xk k) ^ 2 := by nlinarith
          linarith [abs_lt.1 hy1]⟩
    have hu_eq : u = 0 :=
      tendsto_nhds_unique (hu.congr' (hev_prop.mono fun _ h ↦ h.1)) tendsto_const_nhds
    exact ⟨hu_eq, ge_of_tendsto hv (hev_prop.mono fun _ h ↦ h.2)⟩
  · rintro ⟨rfl, hv⟩
    refine ⟨fun k : ℕ ↦ -((k : ℝ) + 1), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ v, fun k ↦ ?_,
      ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    · refine mem_prodFrechetNormalCone_real_of_nonpos
        (mem_ex46Map_iff.2 (Or.inl ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], le_rfl⟩))
        (by norm_num : (0 : ℝ) < 1 / 2) fun x' y' hmem hx' _ ↦ ?_
      change y' ∈ ex46Map x' at hmem
      have hx'_lt : x' ≤ 0 := by linarith [abs_lt.1 hx', (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hy'_le : y' ≤ 0 := by
        rcases mem_ex46Map_iff.1 hmem with ⟨_, hy'⟩ | ⟨hx'pos, _⟩
        · exact hy'
        · linarith
      simpa using mul_nonpos_of_nonneg_of_nonpos hv hy'_le
    · have hnorm : ∀ k : ℕ, ‖-((k : ℝ) + 1)‖ = (k : ℝ) + 1 := fun k ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- `D*F(∞, 0)(0) = {0}` for `F = ex46Map`. -/
theorem coderivativeAtInf_ex46Map_zero_zero : coderivativeAtInf ex46Map 0 0 = {(0 : ℝ)} := by
  ext u
  rw [mem_coderivativeAtInf_iff, neg_zero, normalConeAtInf_graph_ex46Map_zero,
    mem_prod, mem_singleton_iff, mem_Ici]
  simp

/-- The graph of `ex46Map` is closed in `ℝ × ℝ`. -/
theorem isClosed_graph_ex46Map : IsClosed (SetValuedMap.graph ex46Map) := by
  have heq : SetValuedMap.graph ex46Map =
      (Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ)) ∪ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = p.1 ^ 2} := by
    ext ⟨x, y⟩
    simp only [SetValuedMap.mem_graph_iff, mem_ex46Map_iff, mem_union, mem_prod, mem_Iic,
      mem_ofPred_eq]
    constructor
    · rintro (h | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx.le, hy⟩
    · rintro (h | ⟨hx, hy⟩)
      · exact Or.inl h
      · rcases eq_or_lt_of_le hx with rfl | hxpos
        · exact Or.inl ⟨le_rfl, by simpa using hy.le⟩
        · exact Or.inr ⟨hxpos, hy⟩
  rw [heq]
  exact (isClosed_Iic.prod isClosed_Iic).union
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd (continuous_fst.pow 2)))

/-- **Example 4.6 (`main.tex:1143–1144`)**: Applying `mordukhovich_criterion_atInf` to
`ex46Map` at `0` yields conditions `(ii)`, `(iii)`, and `(iv)` of Theorem 4.5. -/
theorem ex46Map_satisfies_mordukhovich_conditions :
    (∃ (R ℓ : ℝ) (V : Set ℝ), 0 < R ∧ 0 < ℓ ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      IsOpen (SetValuedMap.image (SetValuedMap.inv ex46Map) V ∩ {x | R < ‖x‖}) ∧
      ∀ x ∈ SetValuedMap.image (SetValuedMap.inv ex46Map) V ∩ {x | R < ‖x‖},
      ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv ex46Map) V ∩ {x | R < ‖x‖},
        (ex46Map x ∩ V) ⊆ ex46Map x' + closedBall 0 (ℓ * ‖x - x'‖)) ∧
    (∃ (R ℓ : ℝ) (V : Set ℝ), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 (0 : ℝ) ∧
      ∀ a b : ℝ, (a, b) ∈ SetValuedMap.graph ex46Map → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (ex46Map x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal ℓ)
              (fun p : WithLp 2 (ℝ × ℝ) ↦ setDistFun ex46Map (WithLp.ofLp p)) W) ∧
    distHorizonSubdiffLim ex46Map 0 = {0} := by
  have htfae := (mordukhovich_criterion_atInf isClosed_graph_ex46Map
    (by rw [jelonekSet_ex46Map_eq_Iic]; exact le_rfl)).1
  exact ⟨(htfae.out 1 2).mp coderivativeAtInf_ex46Map_zero_zero,
    (htfae.out 1 3).mp coderivativeAtInf_ex46Map_zero_zero,
    (htfae.out 1 4).mp coderivativeAtInf_ex46Map_zero_zero⟩

end Example46

end Papers.arxiv_2311_18370
