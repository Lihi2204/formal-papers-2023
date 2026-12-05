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
public import Papers.arxiv_2311_18370.FermatRuleAtInf

import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Example 5.4(ii) and Repaired Fermat Rule Verification

Formalization of Example 5.4(ii) (`main.tex:1357–1377`) from Kim, Pham, Tung, and Tuyen
(`arXiv:2311.18370`), together with compiling counterexamples for its closed-graph, normal
cone, coderivative, and constraint-qualification discrepancies and the repaired mapping
`ex54iiRepairedMap`, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18370.ex54iiMap`, `Papers.arxiv_2311_18370.ex54iiOmega`,
  `Papers.arxiv_2311_18370.ex54iiCone`,
  `Papers.arxiv_2311_18370.isWeakEfficientValue_ex54iiMap_zero`,
  `Papers.arxiv_2311_18370.normalConeSetAtInf_ex54iiOmega`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_ex54iiMap_zero`,
  `Papers.arxiv_2311_18370.not_isClosed_graph_ex54iiMap`,
  `Papers.arxiv_2311_18370.cq_fails_ex54iiMap`,
  `Papers.arxiv_2311_18370.ex54iiRepairedMap`,
  `Papers.arxiv_2311_18370.cq_holds_ex54iiRepairedMap`,
  `Papers.arxiv_2311_18370.fermat_rule_atInf_ex54iiRepairedMap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 5, Example 5.4(ii) (`lines 1357–1377`).

## Formalization Notes

See `README.md#formalization-notes` Item 8 (`main.tex:1357–1377`): for `ex54iiMap`,
`graph ex54iiMap` is not closed (`not_isClosed_graph_ex54iiMap`), `D*F(∞, 0)(0) = (-∞, 0] × {0}`
violates the constraint qualification (`cq_fails_ex54iiMap`), and `D*F(∞, 0)(1, 0) ≠ {(1, 0)}`
(`coderivativeAtInf_ex54iiMap_zero_e0_ne`). Removing the `0 ≤ x₁` branch cutoff yields
`ex54iiRepairedMap`, which satisfies all hypotheses of `fermat_rule_atInf`.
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
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x' y' hm hx' hy' ↦ by
      simpa [Prod.norm_def, prodInnerCLM_apply] using h ⟨by
        rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hx' hy', hm⟩⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun ⟨x', y'⟩ ⟨hb, hm⟩ ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hb
      simpa [Prod.norm_def, prodInnerCLM_apply] using h x' y' hm hb.1 hb.2⟩⟩

private lemma inner_add_inner_nonpos_of_mem_prodFrechetNormalCone
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} {x u : H₁} {y w : H₂}
    (hmem : (u, w) ∈ prodFrechetNormalCone Ω (x, y))
    (d₁ : H₁) (d₂ : H₂) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpos : ∀ t : ℝ, 0 < t → t < δ₀ → (x + t • d₁, y + t • d₂) ∈ Ω) :
    ⟪u, d₁⟫_ℝ + ⟪w, d₂⟫_ℝ ≤ 0 := by
  by_cases hd : d₁ = 0 ∧ d₂ = 0
  · rcases hd with ⟨rfl, rfl⟩; simp
  · let C : ℝ := max ‖d₁‖ ‖d₂‖
    have hC : 0 < C := (not_and_or.1 hd).elim (fun h ↦ lt_max_of_lt_left (norm_pos_iff.2 h))
      fun h ↦ lt_max_of_lt_right (norm_pos_iff.2 h)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hineq⟩ :=
      (mem_prodFrechetNormalCone_iff_exists_pos.1 hmem).2 (ε / C) (div_pos hε hC)
    let t : ℝ := min (δ₀ / 2) (δ / (2 * C))
    have ht : 0 < t := lt_min (half_pos hδ₀) (div_pos hδ (by positivity))
    have hbd1 : t * ‖d₁‖ < δ := (mul_le_mul (min_le_right _ _) (le_max_left _ _)
      (norm_nonneg _) (by positivity)).trans_lt (by
        rw [show (δ / (2 * C)) * C = δ / 2 by field_simp [hC.ne']]; exact half_lt_self hδ)
    have hbd2 : t * ‖d₂‖ < δ := (mul_le_mul (min_le_right _ _) (le_max_right _ _)
      (norm_nonneg _) (by positivity)).trans_lt (by
        rw [show (δ / (2 * C)) * C = δ / 2 by field_simp [hC.ne']]; exact half_lt_self hδ)
    have hp := hineq (x + t • d₁) (y + t • d₂)
      (hpos t ht ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))
      (by rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le])
      (by rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le])
    rw [add_sub_cancel_left, add_sub_cancel_left, inner_smul_right, inner_smul_right,
      norm_smul, norm_smul, Real.norm_of_nonneg ht.le] at hp
    have hmax : max (t * ‖d₁‖) (t * ‖d₂‖) ≤ t * C :=
      max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le)
    have hle : t * (⟪u, d₁⟫_ℝ + ⟪w, d₂⟫_ℝ) ≤ t * ε := by
      have h1 : t * (⟪u, d₁⟫_ℝ + ⟪w, d₂⟫_ℝ) ≤ (ε / C) * (t * C) := by nlinarith [div_pos hε hC]
      rwa [show (ε / C) * (t * C) = t * ε by field_simp [hC.ne']] at h1
    exact (le_of_mul_le_mul_left hle ht).trans (by linarith)

private lemma inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} {x u : H₁} {y w : H₂}
    (hmem : (u, w) ∈ prodFrechetNormalCone Ω (x, y))
    (d₁ : H₁) (d₂ : H₂) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpm : ∀ t : ℝ, 0 < t → t < δ₀ →
      (x + t • d₁, y + t • d₂) ∈ Ω ∧ (x - t • d₁, y - t • d₂) ∈ Ω) :
    ⟪u, d₁⟫_ℝ + ⟪w, d₂⟫_ℝ = 0 := by
  have h1 := inner_add_inner_nonpos_of_mem_prodFrechetNormalCone hmem d₁ d₂ hδ₀
    fun t ht ht0 ↦ (hpm t ht ht0).1
  have h2 := inner_add_inner_nonpos_of_mem_prodFrechetNormalCone hmem (-d₁) (-d₂) hδ₀
    fun t ht ht0 ↦ by simpa [smul_neg, ← sub_eq_add_neg] using (hpm t ht ht0).2
  rw [inner_neg_right, inner_neg_right] at h2; linarith

private lemma mem_prodFrechetNormalCone_real_of_nonpos
    {Ω : Set (ℝ × ℝ)} {x u y v : ℝ} (hxy : (x, y) ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ x' y', (x', y') ∈ Ω → |x' - x| < δ → |y' - y| < δ →
      u * (x' - x) + v * (y' - y) ≤ 0) :
    (u, v) ∈ prodFrechetNormalCone Ω (x, y) := by
  refine mem_prodFrechetNormalCone_iff_exists_pos.2
    ⟨hxy, fun ε hε ↦ ⟨δ, hδ, fun x' y' h1 h2 h3 ↦ ?_⟩⟩
  rw [Real.norm_eq_abs] at h2 h3
  simp only [RCLike.inner_apply', RCLike.conj_to_real, Real.norm_eq_abs]
  exact (hle x' y' h1 h2 h3).trans (mul_nonneg hε.le (le_max_of_le_left (abs_nonneg _)))

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))

private lemma tendsto_inv_nat_add_one_pow {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ m)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [inv_pow, zero_pow hm] using tendsto_inv_nat_add_one.pow m

private lemma norm_toLp_fin2_eq (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_eucl2_le_abs_add_abs (x : Eucl 2) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
  have hle : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [hsq, ← sq_abs (x 0), ← sq_abs (x 1)]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]

private lemma norm_toLp2_ge_abs0 (a b : ℝ) : |a| ≤ ‖WithLp.toLp 2 ![a, b]‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ![a, b]) 0

private lemma norm_toLp2_ge_abs1 (a b : ℝ) : |b| ≤ ‖WithLp.toLp 2 ![a, b]‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ![a, b]) 1

private lemma inner_eucl2_eq (u v : Eucl 2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply', RCLike.conj_to_real]

private lemma inner_eucl2_e0 (u : Eucl 2) : ⟪u, WithLp.toLp 2 ![(1 : ℝ), 0]⟫_ℝ = u 0 := by
  rw [inner_eucl2_eq]; change u 0 * 1 + u 1 * 0 = u 0; ring

private lemma inner_eucl2_e1 (u : Eucl 2) : ⟪u, WithLp.toLp 2 ![(0 : ℝ), 1]⟫_ℝ = u 1 := by
  rw [inner_eucl2_eq]; change u 0 * 0 + u 1 * 1 = u 1; ring

private lemma inner_toLp2_zero_left (a : ℝ) (z : Eucl 2) :
    ⟪WithLp.toLp 2 ![a, 0], z⟫_ℝ = a * z 0 := by
  rw [inner_eucl2_eq]; change a * z 0 + 0 * z 1 = a * z 0; ring

private lemma inner_toLp2_zero_right (w : Eucl 2) (a : ℝ) :
    ⟪w, WithLp.toLp 2 ![a, 0]⟫_ℝ = w 0 * a := by
  rw [inner_eucl2_eq]; change w 0 * a + w 1 * 0 = w 0 * a; ring

private lemma eucl2_coord_tendsto {uk : ℕ → Eucl 2} {u : Eucl 2}
    (hu : Tendsto uk atTop (𝓝 u)) (i : Fin 2) :
    Tendsto (fun k ↦ uk k i) atTop (𝓝 (u i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).tendsto u).comp hu

private lemma tendsto_norm_e1_nat :
    Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 ![(0 : ℝ), (k : ℝ) + 1]‖) atTop atTop :=
  tendsto_atTop_mono (fun k : ℕ ↦ by
    simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] using
      norm_toLp2_ge_abs1 0 ((k : ℝ) + 1))
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private lemma tendsto_toLp2 {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun k ↦ WithLp.toLp 2 ![a k, b k]) atTop (𝓝 (WithLp.toLp 2 ![a₀, b₀])) := by
  let f : ℝ × ℝ → Eucl 2 := fun p ↦ p.1 • WithLp.toLp 2 ![1, 0] + p.2 • WithLp.toLp 2 ![0, 1]
  have hf : Continuous f :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have heq : ∀ p : ℝ × ℝ, f p = WithLp.toLp 2 ![p.1, p.2] :=
    fun p ↦ by ext i; fin_cases i <;> simp [f]
  have hlim := ((hf.tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb)).congr fun k ↦ heq (a k, b k)
  rwa [heq (a₀, b₀)] at hlim

private lemma eucl2_coord0_eq :
    (fun z : Eucl 2 ↦ z 0) = innerSL ℝ (WithLp.toLp 2 ![1, 0]) := funext fun z ↦ by
  rw [innerSL_apply_apply, inner_eucl2_eq]; change z 0 = 1 * z 0 + 0 * z 1; ring

private lemma adjoint_innerSL_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) (d : ℝ) : ContinuousLinearMap.adjoint (innerSL ℝ g) d = d • g :=
  ext_inner_right ℝ fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, innerSL_apply_apply, RCLike.inner_apply',
      RCLike.conj_to_real, inner_smul_left, RCLike.conj_to_real]

end Helpers

/-! ### Example 5.4(ii) (`main.tex:1357–1377`) & Repaired Variant -/

section Example54ii

/-- Set-valued mapping `F` from Example 5.4(ii) (`main.tex:1359–1363`). -/
noncomputable def ex54iiMap : Eucl 2 → Set (Eucl 2) :=
  fun x ↦ if 0 ≤ x 0 then {WithLp.toLp 2 ![x 0, 0]} else {y : Eucl 2 | 1 ≤ y 0 ∧ 1 ≤ y 1}

theorem ex54iiMap_def :
    ex54iiMap = fun x ↦ if 0 ≤ x 0 then {WithLp.toLp 2 ![x 0, 0]}
      else {y : Eucl 2 | 1 ≤ y 0 ∧ 1 ≤ y 1} := by rfl

@[simp]
theorem ex54iiMap_apply (x : Eucl 2) :
    ex54iiMap x = if 0 ≤ x 0 then {WithLp.toLp 2 ![x 0, 0]}
      else {y : Eucl 2 | 1 ≤ y 0 ∧ 1 ≤ y 1} := by rfl

theorem mem_ex54iiMap_iff {x y : Eucl 2} :
    y ∈ ex54iiMap x ↔
      (0 ≤ x 0 ∧ y = WithLp.toLp 2 ![x 0, 0]) ∨ (x 0 < 0 ∧ 1 ≤ y 0 ∧ 1 ≤ y 1) := by
  rw [ex54iiMap_apply]; by_cases h : 0 ≤ x 0 <;> simp [h, not_lt_of_ge, lt_of_not_ge]

/-- Constraint set `Ω = {(x₁, x₂) ∈ ℝ² | x₁² x₂ ≥ 1}` from Example 5.4(ii). -/
def ex54iiOmega : Set (Eucl 2) := {x : Eucl 2 | 1 ≤ (x 0) ^ 2 * x 1}

theorem ex54iiOmega_def : ex54iiOmega = {x : Eucl 2 | 1 ≤ (x 0) ^ 2 * x 1} := by rfl

@[simp]
theorem mem_ex54iiOmega_iff {x : Eucl 2} : x ∈ ex54iiOmega ↔ 1 ≤ (x 0) ^ 2 * x 1 := Iff.rfl

/-- Ordering cone `K = ℝ²_+` from Example 5.4(ii). -/
def ex54iiCone : Set (Eucl 2) := {y : Eucl 2 | 0 ≤ y 0 ∧ 0 ≤ y 1}

theorem ex54iiCone_def : ex54iiCone = {y : Eucl 2 | 0 ≤ y 0 ∧ 0 ≤ y 1} := by rfl

@[simp]
theorem mem_ex54iiCone_iff {y : Eucl 2} : y ∈ ex54iiCone ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 := Iff.rfl

/-- Erratum 8 graph counterexample: `graph ex54iiMap` is NOT closed because of the jump at
`x₁ = 0` (`((-1/(k+1), 0), (1, 1)) → ((0, 0), (1, 1)) ∉ gph F`). -/
theorem not_isClosed_graph_ex54iiMap : ¬ IsClosed (SetValuedMap.graph ex54iiMap) := by
  intro hcl
  let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![-((k : ℝ) + 1)⁻¹, 0]
  have hmem : ∀ k : ℕ, (xk k, WithLp.toLp 2 ![(1 : ℝ), 1]) ∈ SetValuedMap.graph ex54iiMap :=
    fun k ↦ SetValuedMap.mem_graph_iff.2 (mem_ex54iiMap_iff.2 (Or.inr
      ⟨neg_lt_zero.2 (by change 0 < ((k : ℝ) + 1)⁻¹; positivity), le_rfl, le_rfl⟩))
  have hx_lim : Tendsto xk atTop (𝓝 (0 : Eucl 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ k : ℕ, ‖xk k - 0‖ = ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      rw [sub_zero, norm_toLp_fin2_eq, zero_pow two_ne_zero, add_zero, neg_sq,
        Real.sqrt_sq (by positivity)]
    simpa only [hnorm] using tendsto_inv_nat_add_one
  have h0_mem := hcl.mem_of_tendsto (hx_lim.prodMk_nhds tendsto_const_nhds) (.of_forall hmem)
  rw [SetValuedMap.mem_graph_iff, mem_ex54iiMap_iff] at h0_mem
  rcases h0_mem with ⟨_, heq⟩ | ⟨hlt, _⟩
  · have h1 := congrArg (fun z : Eucl 2 ↦ z 1) heq; change (1 : ℝ) = 0 at h1; norm_num at h1
  · change (0 : ℝ) < 0 at hlt; exact lt_irrefl 0 hlt

/-- `SetValuedMap.graph ex54iiMap` is nonetheless locally closed at `(∞, 0)`. -/
theorem isLocallyClosedAtInf_graph_ex54iiMap_zero :
    IsLocallyClosedAtInf (SetValuedMap.graph ex54iiMap) 0 := by
  rw [isLocallyClosedAtInf_iff]
  refine ⟨1, Metric.closedBall (0 : Eucl 2) (1 / 2), one_pos,
    Metric.closedBall_mem_nhds 0 (by norm_num), isSeqClosed_iff_isClosed.1 ?_⟩
  intro pn p hpn hp_lim
  have hp_box := ((isClosed_le continuous_const continuous_norm).prod
    Metric.isClosed_closedBall).mem_of_tendsto hp_lim (.of_forall fun k ↦ (hpn k).2)
  have hpn_eq : ∀ k : ℕ, 0 ≤ (pn k).1 0 ∧ (pn k).2 = WithLp.toLp 2 ![(pn k).1 0, 0] :=
    fun k ↦ by
      rcases mem_ex54iiMap_iff.1 (SetValuedMap.mem_graph_iff.1 (hpn k).1) with h1 | ⟨_, hy0, _⟩
      · exact h1
      · exfalso
        have hbd : ‖(pn k).2‖ ≤ 1 / 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hpn k).2.2
        have hle := (PiLp.norm_apply_le (pn k).2 0).trans hbd
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hle; linarith
  have hp1_lim := (continuous_fst.tendsto p).comp hp_lim
  have hp1_0 : 0 ≤ p.1 0 :=
    ge_of_tendsto (eucl2_coord_tendsto hp1_lim 0) (.of_forall fun k ↦ (hpn_eq k).1)
  have hp2_lim' : Tendsto (fun k ↦ (pn k).2) atTop (𝓝 (WithLp.toLp 2 ![p.1 0, 0])) :=
    (tendsto_toLp2 (eucl2_coord_tendsto hp1_lim 0) tendsto_const_nhds).congr
      fun k ↦ (hpn_eq k).2.symm
  exact ⟨SetValuedMap.mem_graph_iff.2 (mem_ex54iiMap_iff.2 (Or.inl ⟨hp1_0, tendsto_nhds_unique
    ((continuous_snd.tendsto p).comp hp_lim) hp2_lim'⟩)), hp_box⟩

/-- `ex54iiOmega` is closed in `Eucl 2`. -/
theorem isClosed_ex54iiOmega : IsClosed ex54iiOmega :=
  isClosed_le continuous_const (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).mul
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma interior_ex54iiCone_eq :
    interior ex54iiCone = {y : Eucl 2 | 0 < y 0 ∧ 0 < y 1} := by
  have hc0 : Continuous (fun y : Eucl 2 ↦ y 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun y : Eucl 2 ↦ y 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine subset_antisymm (fun y hy ↦ ?_) (interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    ((isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const hc1)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have hpos : ∀ d : Eucl 2, ‖d‖ = δ / 2 → (y - d) ∈ ex54iiCone := fun d hd ↦
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hd]; exact half_lt_self hδ))
  have h0 : 0 ≤ (y - WithLp.toLp 2 ![δ / 2, 0]) 0 := (hpos _ (by
    rw [norm_toLp_fin2_eq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hδ).le])).1
  have h1 : 0 ≤ (y - WithLp.toLp 2 ![0, δ / 2]) 1 := (hpos _ (by
    rw [norm_toLp_fin2_eq, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (half_pos hδ).le])).2
  change 0 ≤ y 0 - δ / 2 at h0; change 0 ≤ y 1 - δ / 2 at h1
  exact ⟨by linarith, by linarith⟩

/-- `ex54iiCone = ℝ²_+` is a proper pointed closed convex cone with nonempty interior. -/
theorem isPointedClosedConvexCone_ex54iiCone : IsPointedClosedConvexCone ex54iiCone := by
  rw [isPointedClosedConvexCone_iff]
  have hc0 : Continuous (fun y : Eucl 2 ↦ y 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun y : Eucl 2 ↦ y 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine ⟨?_, ?_, ?_, ⟨WithLp.toLp 2 ![(1 : ℝ), 1], by rw [interior_ex54iiCone_eq]; norm_num⟩,
    fun y hy t ht ↦ ⟨mul_nonneg ht hy.1, mul_nonneg ht hy.2⟩, fun y hy hneg ↦ ?_⟩
  · intro h; have hmem : WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ ex54iiCone := by rw [h]; trivial
    have h0 : (0 : ℝ) ≤ -1 := hmem.1; norm_num at h0
  · rw [show ex54iiCone = {y : Eucl 2 | 0 ≤ y 0} ∩ {y : Eucl 2 | 0 ≤ y 1} from rfl]
    exact (isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)
  · intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  · have hneg0 : -y 0 ≥ 0 := hneg.1; have hneg1 : -y 1 ≥ 0 := hneg.2
    ext i; fin_cases i <;> [change y 0 = 0; change y 1 = 0] <;> linarith [hy.1, hy.2]

private lemma ex54ii_closure_zero_of_branch {F : Eucl 2 → Set (Eucl 2)}
    (hbr : ∀ x : Eucl 2, 0 < x 0 → WithLp.toLp 2 ![x 0, 0] ∈ F x) :
    (0 : Eucl 2) ∈ closure (SetValuedMap.image F ex54iiOmega) := by
  rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
  let x : Eucl 2 := WithLp.toLp 2 ![((N : ℝ) + 1)⁻¹, ((N : ℝ) + 1) ^ 2]
  have hxΩ : x ∈ ex54iiOmega := by
    rw [mem_ex54iiOmega_iff]; change 1 ≤ (((N : ℝ) + 1)⁻¹) ^ 2 * ((N : ℝ) + 1) ^ 2
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp [hpos.ne']; exact le_rfl
  refine ⟨WithLp.toLp 2 ![((N : ℝ) + 1)⁻¹, 0], SetValuedMap.mem_image_iff.2
    ⟨x, hxΩ, hbr x (by change 0 < ((N : ℝ) + 1)⁻¹; positivity)⟩, ?_⟩
  rw [dist_zero_left, norm_toLp_fin2_eq, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq (by positivity)]
  exact inv_lt_of_inv_lt₀ hε (by linarith)

private lemma ex54ii_disjoint_cone {F : Eucl 2 → Set (Eucl 2)}
    (hcond : ∀ x y, y ∈ F x → y 1 = 0 ∨ 1 ≤ y 0) :
    Disjoint ((fun y ↦ (0 : Eucl 2) - y) '' interior ex54iiCone)
      (SetValuedMap.image F ex54iiOmega) := by
  refine Set.disjoint_left.2 ?_; rintro y ⟨w, hw, rfl⟩ hy
  rw [interior_ex54iiCone_eq] at hw
  obtain ⟨x, _, hxy⟩ := SetValuedMap.mem_image_iff.1 hy
  rcases hcond x (0 - w) hxy with h1 | h0
  · change 0 - w 1 = 0 at h1; linarith [hw.2]
  · change 1 ≤ 0 - w 0 at h0; linarith [hw.1]

/-- `(0, 0) ∉ ex54iiMap(ex54iiOmega)`. -/
theorem zero_notMem_image_ex54iiMap :
    (0 : Eucl 2) ∉ SetValuedMap.image ex54iiMap ex54iiOmega := by
  intro h; obtain ⟨x, hxΩ, hy⟩ := SetValuedMap.mem_image_iff.1 h
  rw [mem_ex54iiOmega_iff] at hxΩ
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_mul] at hxΩ; norm_num at hxΩ
  rcases mem_ex54iiMap_iff.1 hy with ⟨_, heq⟩ | ⟨_, hy0, _⟩
  · have h0 := congrArg (fun z : Eucl 2 ↦ z 0) heq; change (0 : ℝ) = x 0 at h0; exact hx0_ne h0.symm
  · change (1 : ℝ) ≤ (0 : ℝ) at hy0; norm_num at hy0

/-- `(0, 0)` is a weak efficient value for `ex54iiMap` on `ex54iiOmega` with cone `ex54iiCone`. -/
theorem isWeakEfficientValue_ex54iiMap_zero :
    IsWeakEfficientValue ex54iiMap ex54iiOmega ex54iiCone 0 :=
  isWeakEfficientValue_iff.2 ⟨ex54ii_closure_zero_of_branch fun x hx ↦
    mem_ex54iiMap_iff.2 (Or.inl ⟨hx.le, rfl⟩), ex54ii_disjoint_cone fun x y hy ↦ by
    rcases mem_ex54iiMap_iff.1 hy with ⟨_, rfl⟩ | ⟨_, h0, _⟩
    exacts [Or.inl rfl, Or.inr h0]⟩

private lemma hasFDerivAt_ex54iiPhi (x : Eucl 2) :
    HasFDerivAt (fun z : Eucl 2 ↦ -((z 0) ^ 2 * z 1))
      (innerSL ℝ (WithLp.toLp 2 ![-(2 * x 0 * x 1), -(x 0) ^ 2])) x := by
  have hc0 : HasFDerivAt (fun z : Eucl 2 ↦ z 0) (innerSL ℝ (WithLp.toLp 2 ![1, 0])) x := by
    rw [eucl2_coord0_eq]; exact (innerSL ℝ (WithLp.toLp 2 ![1, 0])).hasFDerivAt
  have hsq : HasFDerivAt (fun z : Eucl 2 ↦ (z 0) ^ 2)
      ((x 0) • innerSL ℝ (WithLp.toLp 2 ![1, 0]) +
        (x 0) • innerSL ℝ (WithLp.toLp 2 ![1, 0])) x := by
    rw [show (fun z : Eucl 2 ↦ (z 0) ^ 2) = fun z : Eucl 2 ↦ z 0 * z 0 from
      funext fun z ↦ sq (z 0)]; exact hc0.mul hc0
  have hc1 : HasFDerivAt (fun z : Eucl 2 ↦ z 1) (innerSL ℝ (WithLp.toLp 2 ![0, 1])) x := by
    rw [show (fun z : Eucl 2 ↦ z 1) = innerSL ℝ (WithLp.toLp 2 ![0, 1]) from funext fun z ↦ by
      rw [innerSL_apply_apply, inner_eucl2_eq]; change z 1 = 0 * z 0 + 1 * z 1; ring]
    exact (innerSL ℝ (WithLp.toLp 2 ![0, 1])).hasFDerivAt
  refine ((hsq.mul hc1).neg).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [neg_apply, add_apply, smul_apply, innerSL_apply_apply, inner_eucl2_eq, smul_eq_mul]
  change -(x 0 ^ 2 * (0 * y 0 + 1 * y 1) +
    x 1 * (x 0 * (1 * y 0 + 0 * y 1) + x 0 * (1 * y 0 + 0 * y 1))) =
    -(2 * x 0 * x 1) * y 0 + -(x 0 ^ 2) * y 1; ring

private lemma ex54iiOmega_eq_preimage :
    ex54iiOmega = (fun z : Eucl 2 ↦ -((z 0) ^ 2 * z 1)) ⁻¹' Set.Iic (-1 : ℝ) := by
  ext z; simp [mem_ex54iiOmega_iff, neg_le_neg_iff]

private lemma normalCone_ex54iiOmega_at {x u : Eucl 2}
    (hu : u ∈ VariationalAnalysis.innerFrechetNormalCone ex54iiOmega x) :
    ∃ t : ℝ, 0 ≤ t ∧ (1 < (x 0) ^ 2 * x 1 → t = 0) ∧
      u = t • WithLp.toLp 2 ![-(2 * x 0 * x 1), -(x 0) ^ 2] := by
  have hxΩ : x ∈ ex54iiOmega :=
    (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hu).1
  rw [mem_ex54iiOmega_iff] at hxΩ
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_mul] at hxΩ; norm_num at hxΩ
  have hcc0 : ContDiff ℝ 1 (fun z : Eucl 2 ↦ z 0) := by
    rw [eucl2_coord0_eq]; exact (innerSL ℝ (WithLp.toLp 2 ![1, 0])).contDiff
  have hcc1 : ContDiff ℝ 1 (fun z : Eucl 2 ↦ z 1) := by
    rw [show (fun z : Eucl 2 ↦ z 1) = innerSL ℝ (WithLp.toLp 2 ![0, 1]) from funext fun z ↦ by
      rw [innerSL_apply_apply, inner_eucl2_eq]; change z 1 = 0 * z 0 + 1 * z 1; ring]
    exact (innerSL ℝ (WithLp.toLp 2 ![0, 1])).contDiff
  have hcd : ContDiffAt ℝ 1 (fun z : Eucl 2 ↦ -((z 0) ^ 2 * z 1)) x :=
    ((hcc0.pow 2).mul hcc1).neg.contDiffAt
  have hfd := hasFDerivAt_ex54iiPhi x
  have hsurj : Function.Surjective (fderiv ℝ (fun z : Eucl 2 ↦ -((z 0) ^ 2 * z 1)) x) :=
    fun r ↦ by
      rw [hfd.fderiv]; refine ⟨WithLp.toLp 2 ![0, r / (-(x 0) ^ 2)], ?_⟩
      rw [innerSL_apply_apply, inner_eucl2_eq]
      have hx2_ne : -(x 0) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hx0_ne)
      change -(2 * x 0 * x 1) * 0 + (-(x 0) ^ 2) * (r / (-(x 0) ^ 2)) = r
      field_simp [hx2_ne]; ring
  rw [ex54iiOmega_eq_preimage,
    VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective hcd hsurj] at hu
  rcases hu with ⟨t, ht, rfl⟩
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_Iic_iff] at ht
  exact ⟨t, ht.2.1, fun hlt ↦ ht.2.2 (by dsimp; linarith), by rw [hfd.fderiv, adjoint_innerSL_real]⟩

private lemma mem_normalCone_ex54iiOmega_of_eq {x : Eucl 2} (hx : (x 0) ^ 2 * x 1 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    t • WithLp.toLp 2 ![-(2 * x 0 * x 1), -(x 0) ^ 2] ∈
      VariationalAnalysis.innerFrechetNormalCone ex54iiOmega x := by
  rw [ex54iiOmega_eq_preimage,
    ← adjoint_innerSL_real (WithLp.toLp 2 ![-(2 * x 0 * x 1), -(x 0) ^ 2]) t]
  refine VariationalAnalysis.adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt
    (hasFDerivAt_ex54iiPhi x) ?_
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_Iic_iff]
  exact ⟨by dsimp; linarith, ht, fun hlt ↦ by exfalso; dsimp at hlt; linarith⟩

/-- Normal cone at infinity to `Ω = {(x₁, x₂) | x₁² x₂ ≥ 1}`:
`N_Ω(∞) = ({0} × (-∞, 0]) ∪ (ℝ × {0})` (`main.tex:1371`). -/
theorem normalConeSetAtInf_ex54iiOmega :
    normalConeSetAtInf ex54iiOmega =
      {u : Eucl 2 | (u 0 = 0 ∧ u 1 ≤ 0) ∨ u 1 = 0} := by
  ext u; rw [mem_normalConeSetAtInf_iff, mem_ofPred_eq]; constructor
  · rintro ⟨xk, uk, hmem, hx_inf, hu_lim⟩
    choose tk htk_nn htk_lt huk_eq using fun k ↦ normalCone_ex54iiOmega_at (hmem k)
    have hu1_lim := eucl2_coord_tendsto hu_lim 1
    have hu0_lim := eucl2_coord_tendsto hu_lim 0
    have hu1_le : u 1 ≤ 0 := le_of_tendsto hu1_lim (.of_forall fun k ↦ by
      rw [huk_eq k]; change tk k * -(xk k 0) ^ 2 ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (htk_nn k) (neg_nonpos.2 (sq_nonneg _)))
    rcases eq_or_lt_of_le hu1_le with hu1_eq | hu1_neg
    · exact Or.inr hu1_eq
    · refine Or.inl ⟨?_, hu1_le⟩
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (hu1_lim.eventually (Iio_mem_nhds (by linarith : u 1 < u 1 / 2)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (hu0_lim.eventually (Metric.ball_mem_nhds (u 0) one_pos))
      let M : ℝ := |u 0| + 1; let c : ℝ := (-u 1) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hev_eq : ∀ k ≥ max N₁ N₂, (xk k 0) ^ 2 * xk k 1 = 1 ∧ c ≤ |uk k 1| ∧ |uk k 0| ≤ M ∧
          uk k 0 = 2 * uk k 1 / (xk k 0) ^ 3 := fun k hk ↦ by
        have hk1 : uk k 1 < u 1 / 2 := hN₁ k ((le_max_left N₁ N₂).trans hk)
        have hk2 : dist (uk k 0) (u 0) < 1 := hN₂ k ((le_max_right N₁ N₂).trans hk)
        have htk_ne : tk k ≠ 0 := fun h0 ↦ by
          have : uk k 1 = 0 := by rw [huk_eq k]; simp [h0]
          linarith
        have hxk_eq : (xk k 0) ^ 2 * xk k 1 = 1 := le_antisymm
          (by by_contra hgt; exact htk_ne (htk_lt k (not_le.1 hgt)))
          (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 (hmem k)).1
        have hxk0_ne : xk k 0 ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow two_ne_zero, zero_mul] at hxk_eq; norm_num at hxk_eq
        have huk1_eq : uk k 1 = -tk k * (xk k 0) ^ 2 := by
          rw [huk_eq k]; change tk k * -(xk k 0) ^ 2 = -tk k * (xk k 0) ^ 2; ring
        have huk0_eq : uk k 0 = -2 * tk k * xk k 0 * xk k 1 := by
          rw [huk_eq k]; change tk k * -(2 * xk k 0 * xk k 1) = -2 * tk k * xk k 0 * xk k 1; ring
        have hxk1 : xk k 1 = ((xk k 0) ^ 2)⁻¹ :=
          eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hxk_eq)
        rw [Real.dist_eq] at hk2
        have htri := abs_add_le (uk k 0 - u 0) (u 0); rw [sub_add_cancel] at htri
        refine ⟨hxk_eq, ?_, by dsimp [M]; linarith,
          by rw [huk0_eq, huk1_eq, hxk1]; field_simp [hxk0_ne]⟩
        rw [abs_of_neg (by linarith)]; dsimp [c]; linarith
      let δ₀ : ℝ := min 1 (2 * c / M)
      have hδ₀ : 0 < δ₀ := lt_min one_pos (by dsimp [M]; positivity)
      have hxk0_delta : ∀ k ≥ max N₁ N₂, δ₀ ≤ |xk k 0| := fun k hk ↦ by
        obtain ⟨hxk_eq, _, _, hratio⟩ := hev_eq k hk
        have hxk0_ne : xk k 0 ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow two_ne_zero, zero_mul] at hxk_eq; norm_num at hxk_eq
        have hpos3 : 0 < |xk k 0| ^ 3 := pow_pos (abs_pos.2 hxk0_ne) 3
        have hbd : 2 * c / |xk k 0| ^ 3 ≤ M := by
          have h1 := div_le_div_of_nonneg_right (by linarith : 2 * c ≤ 2 * |uk k 1|) hpos3.le
          have h2 : |uk k 0| = 2 * |uk k 1| / |xk k 0| ^ 3 := by
            rw [hratio, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          linarith
        have hlb : 2 * c / M ≤ |xk k 0| ^ 3 := by
          rw [div_le_iff₀ (by dsimp [M]; positivity)]; rw [div_le_iff₀ hpos3] at hbd; linarith
        rcases le_or_gt 1 |xk k 0| with h1 | h1
        · exact (min_le_left _ _).trans h1
        · have hsq : |xk k 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (xk k 0)]
          have hcube : |xk k 0| ^ 3 ≤ |xk k 0| := by nlinarith [abs_nonneg (xk k 0)]
          exact (min_le_right _ _).trans (hlb.trans hcube)
      have hxk0_inf : Tendsto (fun k ↦ |xk k 0|) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          (hx_inf.atTop_add (tendsto_const_nhds (x := -(δ₀ ^ 2)⁻¹)))
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
        have hδk := hxk0_delta k hk
        have hxk1_eq : xk k 1 = (|xk k 0| ^ 2)⁻¹ := by
          rw [sq_abs]; exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using (hev_eq k hk).1)
        have hxk1_le : |xk k 1| ≤ (δ₀ ^ 2)⁻¹ := by
          rw [hxk1_eq, abs_of_pos (inv_pos.2 (sq_pos_of_pos (hδ₀.trans_le hδk)))]
          exact inv_anti₀ (sq_pos_of_pos hδ₀)
            (sq_le_sq.2 (by rw [abs_of_nonneg hδ₀.le, abs_of_nonneg (abs_nonneg _)]; exact hδk))
        linarith [norm_eucl2_le_abs_add_abs (xk k)]
      have hu0_zero : Tendsto (fun k ↦ uk k 0) atTop (𝓝 0) := by
        have hev_norm : ∀ᶠ k in atTop, ‖uk k 0‖ = 2 * |uk k 1| * (|xk k 0| ^ 3)⁻¹ := by
          filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
          rw [Real.norm_eq_abs, (hev_eq k hk).2.2.2, div_eq_mul_inv, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_inv, abs_pow]
        have hinv3 : Tendsto (fun k ↦ (|xk k 0| ^ 3)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hxk0_inf)
        have hlim0 : Tendsto (fun k ↦ 2 * |uk k 1| * (|xk k 0| ^ 3)⁻¹) atTop (𝓝 0) := by
          simpa only [mul_zero] using (hu1_lim.abs.const_mul 2).mul hinv3
        exact tendsto_zero_iff_norm_tendsto_zero.2 (hlim0.congr' (hev_norm.mono fun _ ↦ Eq.symm))
      exact tendsto_nhds_unique hu0_lim hu0_zero
  · rintro (⟨hu0, hu1⟩ | hu1)
    · let s : ℝ := -u 1; have hs : 0 ≤ s := neg_nonneg.2 hu1
      let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![(k : ℝ) + 1, (((k : ℝ) + 1) ^ 2)⁻¹]
      let tk : ℕ → ℝ := fun k ↦ s / ((k : ℝ) + 1) ^ 2
      let uk : ℕ → Eucl 2 := fun k ↦ tk k • WithLp.toLp 2 ![-(2 * xk k 0 * xk k 1), -(xk k 0) ^ 2]
      refine ⟨xk, uk, fun k ↦ mem_normalCone_ex54iiOmega_of_eq (by
        change ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ = 1; exact mul_inv_cancel₀ (by positivity))
        (by positivity), tendsto_atTop_mono (fun k : ℕ ↦ by
          simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] using
            norm_toLp2_ge_abs0 ((k : ℝ) + 1) ((((k : ℝ) + 1) ^ 2)⁻¹))
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), ?_⟩
      have huk0 : Tendsto (fun k ↦ uk k 0) atTop (𝓝 0) := by
        have h : ∀ k : ℕ, uk k 0 = -(2 * s) * (((k : ℝ) + 1) ^ 3)⁻¹ := fun k ↦ by
          change tk k * -(2 * ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2)⁻¹) = _
          have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp [tk]; field_simp [hk_ne]
        simpa only [h, mul_zero] using
          (tendsto_inv_nat_add_one_pow (by norm_num : 3 ≠ 0)).const_mul (-(2 * s))
      have huk1 : Tendsto (fun k ↦ uk k 1) atTop (𝓝 (u 1)) := by
        have h : ∀ k : ℕ, uk k 1 = u 1 := fun k ↦ by
          change tk k * -((k : ℝ) + 1) ^ 2 = u 1
          have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          dsimp [tk, s]; field_simp [hk_ne]
        simpa only [h] using tendsto_const_nhds
      rw [show u = WithLp.toLp 2 ![0, u 1] from by ext i; fin_cases i; exacts [hu0, rfl]]
      exact (tendsto_toLp2 huk0 huk1).congr fun k ↦ by ext i; fin_cases i <;> rfl
    · let a : ℝ := u 0; let sg : ℝ := if 0 ≤ a then -1 else 1
      let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![sg * ((k : ℝ) + 1)⁻¹, ((k : ℝ) + 1) ^ 2]
      let tk : ℕ → ℝ := fun k ↦ |a| / (2 * ((k : ℝ) + 1))
      let uk : ℕ → Eucl 2 := fun k ↦ tk k • WithLp.toLp 2 ![-(2 * xk k 0 * xk k 1), -(xk k 0) ^ 2]
      have hsg : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
      refine ⟨xk, uk, fun k ↦ mem_normalCone_ex54iiOmega_of_eq (by
        change (sg * ((k : ℝ) + 1)⁻¹) ^ 2 * ((k : ℝ) + 1) ^ 2 = 1
        have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [mul_pow, hsg, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hk_ne)])
        (by positivity), tendsto_atTop_mono (fun k : ℕ ↦ by
          have hle := norm_toLp2_ge_abs1 (sg * ((k : ℝ) + 1)⁻¹) (((k : ℝ) + 1) ^ 2)
          have hk1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          rw [abs_of_nonneg (by positivity)] at hle; exact hk1.trans hle)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), ?_⟩
      have huk0 : Tendsto (fun k ↦ uk k 0) atTop (𝓝 (u 0)) := by
        have h : ∀ k : ℕ, uk k 0 = u 0 := fun k ↦ by
          change tk k * -(2 * (sg * ((k : ℝ) + 1)⁻¹) * ((k : ℝ) + 1) ^ 2) = a
          have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp [tk, sg]; split_ifs with ha
          · rw [abs_of_nonneg ha]; field_simp [hk_ne]
          · rw [abs_of_neg (not_le.1 ha)]; field_simp [hk_ne]
        simpa only [h] using tendsto_const_nhds
      have huk1 : Tendsto (fun k ↦ uk k 1) atTop (𝓝 0) := by
        have h : ∀ k : ℕ, uk k 1 = -(|a| / 2) * (((k : ℝ) + 1) ^ 3)⁻¹ := fun k ↦ by
          change tk k * -(sg * ((k : ℝ) + 1)⁻¹) ^ 2 = _
          have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp [tk]; rw [mul_pow, hsg, one_mul, inv_pow]; field_simp [hk_ne]
        simpa only [h, mul_zero] using
          (tendsto_inv_nat_add_one_pow (by norm_num : 3 ≠ 0)).const_mul (-(|a| / 2))
      rw [show u = WithLp.toLp 2 ![u 0, 0] from by ext i; fin_cases i; exacts [rfl, hu1]]
      exact (tendsto_toLp2 huk0 huk1).congr fun k ↦ by ext i; fin_cases i <;> rfl

/-- Exact coderivative of `ex54iiMap` at `(∞, 0)`:
`D*(ex54iiMap)(∞, 0)(v) = (-∞, v₁] × {0}` (Erratum 8). -/
theorem coderivativeAtInf_ex54iiMap_zero (v : Eucl 2) :
    coderivativeAtInf ex54iiMap 0 v = {u : Eucl 2 | u 0 ≤ v 0 ∧ u 1 = 0} := by
  ext u; rw [mem_coderivativeAtInf_iff, mem_ofPred_eq]; constructor
  · intro hu
    rcases mem_normalConeAtInf_iff.1 hu with ⟨xk, yk, uk, wk, hmem, _, hy_lim, hu_lim, hw_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hy_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
    have hev : ∀ k ≥ N, uk k 0 + wk k 0 ≤ 0 ∧ uk k 1 = 0 := fun k hk ↦ by
      have hy_bd : ‖yk k‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hN k hk
      have hgraph : 0 ≤ (xk k) 0 ∧ yk k = WithLp.toLp 2 ![(xk k) 0, 0] := by
        have hm := (mem_prodFrechetNormalCone_iff_exists_pos.1 (hmem k)).1
        rcases mem_ex54iiMap_iff.1 (SetValuedMap.mem_graph_iff.1 hm) with h1 | ⟨_, hy0, _⟩
        · exact h1
        · exfalso; have hle := (PiLp.norm_apply_le (yk k) 0).trans hy_bd.le
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hle; linarith
      have hu1_eq : uk k 1 = 0 := by
        have h0 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone (hmem k)
          (WithLp.toLp 2 ![0, 1]) 0 one_pos fun t _ _ ↦ by
            rw [smul_zero, add_zero, sub_zero]
            refine ⟨SetValuedMap.mem_graph_iff.2 (mem_ex54iiMap_iff.2 (Or.inl ⟨?_, ?_⟩)),
              SetValuedMap.mem_graph_iff.2 (mem_ex54iiMap_iff.2 (Or.inl ⟨?_, ?_⟩))⟩
            · change 0 ≤ xk k 0 + t * 0; linarith [hgraph.1]
            · rw [hgraph.2]; ext i; fin_cases i <;> simp
            · change 0 ≤ xk k 0 - t * 0; linarith [hgraph.1]
            · rw [hgraph.2]; ext i; fin_cases i <;> simp
        rwa [inner_eucl2_e1, inner_zero_right, add_zero] at h0
      have huw_le : uk k 0 + wk k 0 ≤ 0 := by
        have h0 := inner_add_inner_nonpos_of_mem_prodFrechetNormalCone (hmem k)
          (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) one_pos fun t ht _ ↦ by
            rw [SetValuedMap.mem_graph_iff, mem_ex54iiMap_iff]
            refine Or.inl ⟨by change 0 ≤ xk k 0 + t * 1; linarith [hgraph.1], ?_⟩
            rw [hgraph.2]; ext i; fin_cases i <;> simp
        rwa [inner_eucl2_e0, inner_eucl2_e0] at h0
      exact ⟨huw_le, hu1_eq⟩
    have hsum_le :=
      le_of_tendsto ((eucl2_coord_tendsto hu_lim 0).add (eucl2_coord_tendsto hw_lim 0))
        (eventually_atTop.2 ⟨N, fun k hk ↦ (hev k hk).1⟩)
    have hu1_eq : u 1 = 0 := tendsto_nhds_unique ((eucl2_coord_tendsto hu_lim 1).congr'
      (eventually_atTop.2 ⟨N, fun k hk ↦ (hev k hk).2⟩)) tendsto_const_nhds
    have hv0 : (-v) 0 = -v 0 := rfl; exact ⟨by linarith, hu1_eq⟩
  · rintro ⟨hu0, hu1⟩
    let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![0, (k : ℝ) + 1]
    refine mem_normalConeAtInf_iff.2 ⟨xk, fun _ ↦ 0, fun _ ↦ u, fun _ ↦ -v, fun k ↦ ?_,
      tendsto_norm_e1_nat, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    rw [mem_prodFrechetNormalCone_iff_exists_pos]
    refine ⟨SetValuedMap.mem_graph_iff.2
      (mem_ex54iiMap_iff.2 (Or.inl ⟨le_rfl, by ext i; fin_cases i <;> rfl⟩)),
      fun ε hε ↦ ⟨1 / 2, by norm_num, fun x' y' hmem _ hy' ↦ ?_⟩⟩
    rcases mem_ex54iiMap_iff.1 (SetValuedMap.mem_graph_iff.1 hmem) with
      ⟨hx'0, hy'_eq⟩ | ⟨_, hy'0, _⟩
    · dsimp only at hx'0 hy'_eq; rw [hy'_eq, sub_zero, inner_eucl2_eq, hu1, inner_toLp2_zero_right]
      have hx0' : (x' - xk k) 0 = x' 0 := by change x' 0 - 0 = x' 0; ring
      have hv0 : (-v) 0 = -v 0 := rfl
      rw [hx0', zero_mul, add_zero, hv0,
        show u 0 * x' 0 + -v 0 * x' 0 = (u 0 - v 0) * x' 0 by ring]
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu0) hx'0).trans
        (mul_nonneg hε.le (le_max_of_le_left (norm_nonneg _)))
    · exfalso; rw [sub_zero] at hy'
      have hle := (PiLp.norm_apply_le y' 0).trans hy'.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hle; linarith

/-- Erratum 8 witness: `(-1, 0) ∈ D*(ex54iiMap)(∞, 0)(0)`. -/
theorem neg_e0_mem_coderivativeAtInf_ex54iiMap_zero :
    WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ coderivativeAtInf ex54iiMap 0 0 := by
  rw [coderivativeAtInf_ex54iiMap_zero 0, mem_ofPred_eq]
  exact ⟨by change (-1 : ℝ) ≤ (0 : Eucl 2) 0; norm_num, rfl⟩

/-- `(-1, 0) ∈ -N_{ex54iiOmega}(∞)`. -/
theorem neg_e0_mem_neg_normalConeSetAtInf_ex54iiOmega :
    WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ -normalConeSetAtInf ex54iiOmega := by
  rw [Set.mem_neg, normalConeSetAtInf_ex54iiOmega, mem_ofPred_eq]; exact Or.inr (by simp)

/-- Erratum 8 counterexample: the constraint qualification fails for `ex54iiMap` (`≠ {0}`). -/
theorem cq_fails_ex54iiMap :
    coderivativeAtInf ex54iiMap 0 0 ∩ (-normalConeSetAtInf ex54iiOmega) ≠ {0} := by
  intro h
  have hmem : WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ ({(0 : Eucl 2)} : Set (Eucl 2)) := by
    rw [← h]; exact ⟨neg_e0_mem_coderivativeAtInf_ex54iiMap_zero,
      neg_e0_mem_neg_normalConeSetAtInf_ex54iiOmega⟩
  rw [mem_singleton_iff] at hmem
  have h0 := congrArg (fun z : Eucl 2 ↦ z 0) hmem; change (-1 : ℝ) = (0 : Eucl 2) 0 at h0
  norm_num at h0

/-- Erratum 8 counterexample: `D*(ex54iiMap)(∞, 0)(0) ≠ {0}`. -/
theorem coderivativeAtInf_ex54iiMap_zero_zero_ne :
    coderivativeAtInf ex54iiMap 0 0 ≠ {0} := by
  intro h; have hmem := neg_e0_mem_coderivativeAtInf_ex54iiMap_zero
  rw [h, mem_singleton_iff] at hmem
  have h0 := congrArg (fun z : Eucl 2 ↦ z 0) hmem; change (-1 : ℝ) = (0 : Eucl 2) 0 at h0
  norm_num at h0

/-- Erratum 8 counterexample: `D*(ex54iiMap)(∞, 0)(1, 0) ≠ {(1, 0)}`. -/
theorem coderivativeAtInf_ex54iiMap_zero_e0_ne :
    coderivativeAtInf ex54iiMap 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) ≠
      {WithLp.toLp 2 ![(1 : ℝ), 0]} := by
  intro h
  have h0 : (0 : Eucl 2) ∈ coderivativeAtInf ex54iiMap 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
    rw [coderivativeAtInf_ex54iiMap_zero, mem_ofPred_eq]
    exact ⟨by change (0 : Eucl 2) 0 ≤ 1; norm_num, rfl⟩
  rw [h, mem_singleton_iff] at h0
  have heq := congrArg (fun z : Eucl 2 ↦ z 0) h0; change (0 : Eucl 2) 0 = (1 : ℝ) at heq
  norm_num at heq

/-- Multiplier `(1, 0) ∈ K⁺ \ {0}` for `K = ex54iiCone`. -/
theorem e0_mem_posPolarCone_ex54iiCone :
    WithLp.toLp 2 ![(1 : ℝ), 0] ∈ posPolarCone ex54iiCone \ {0} := by
  refine ⟨mem_posPolarCone_iff.2 fun y hy ↦ ?_, fun h0 ↦ ?_⟩
  · rw [inner_toLp2_zero_left]; exact mul_nonneg zero_le_one hy.1
  · have heq := congrArg (fun z : Eucl 2 ↦ z 0) h0; change (1 : ℝ) = (0 : Eucl 2) 0 at heq
    norm_num at heq

/-- For `ex54iiMap`, the Fermat conclusion `0 ∈ D*F(∞, 0)(1, 0) + N_Ω(∞)` still happens to
hold despite the CQ failure. -/
theorem zero_mem_coderivativeAtInf_add_normalCone_ex54iiMap :
    (0 : Eucl 2) ∈ coderivativeAtInf ex54iiMap 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) +
      normalConeSetAtInf ex54iiOmega := by
  refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ?_, WithLp.toLp 2 ![(-1 : ℝ), 0], ?_,
    by ext i; fin_cases i <;> norm_num⟩
  · rw [coderivativeAtInf_ex54iiMap_zero, mem_ofPred_eq]; exact ⟨le_rfl, rfl⟩
  · rw [normalConeSetAtInf_ex54iiOmega, mem_ofPred_eq]; exact Or.inr rfl

/-- Repaired mapping for Example 5.4(ii) removing the `0 ≤ x₁` cutoff:
`F_rep(x₁, x₂) = {(x₁, 0)}`. -/
def ex54iiRepairedMap : Eucl 2 → Set (Eucl 2) :=
  fun x ↦ {WithLp.toLp 2 ![x 0, 0]}

theorem ex54iiRepairedMap_def :
    ex54iiRepairedMap = fun x ↦ {WithLp.toLp 2 ![x 0, 0]} := by rfl

@[simp]
theorem ex54iiRepairedMap_apply (x : Eucl 2) :
    ex54iiRepairedMap x = {WithLp.toLp 2 ![x 0, 0]} := by rfl

theorem mem_ex54iiRepairedMap_iff {x y : Eucl 2} :
    y ∈ ex54iiRepairedMap x ↔ y = WithLp.toLp 2 ![x 0, 0] := Iff.rfl

/-- `graph ex54iiRepairedMap` is closed in `Eucl 2 × Eucl 2`. -/
theorem isClosed_graph_ex54iiRepairedMap : IsClosed (SetValuedMap.graph ex54iiRepairedMap) := by
  have hmap : Continuous (fun x : Eucl 2 ↦ x 0 • WithLp.toLp 2 ![(1 : ℝ), 0]) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).smul continuous_const
  have hsmul : ∀ x : Eucl 2, x 0 • WithLp.toLp 2 ![(1 : ℝ), 0] = WithLp.toLp 2 ![x 0, 0] :=
    fun x ↦ by ext i; fin_cases i <;> simp
  have heq : SetValuedMap.graph ex54iiRepairedMap =
      {p : Eucl 2 × Eucl 2 | p.2 = p.1 0 • WithLp.toLp 2 ![(1 : ℝ), 0]} := by
    ext p; simp [SetValuedMap.mem_graph_iff, hsmul]
  rw [heq]; exact isClosed_eq continuous_snd (hmap.comp continuous_fst)

/-- `(0, 0) ∉ ex54iiRepairedMap(ex54iiOmega)`. -/
theorem zero_notMem_image_ex54iiRepairedMap :
    (0 : Eucl 2) ∉ SetValuedMap.image ex54iiRepairedMap ex54iiOmega := by
  intro h; obtain ⟨x, hxΩ, hy⟩ := SetValuedMap.mem_image_iff.1 h
  rw [mem_ex54iiOmega_iff] at hxΩ; rw [mem_ex54iiRepairedMap_iff] at hy
  have h0 := congrArg (fun z : Eucl 2 ↦ z 0) hy; change (0 : ℝ) = x 0 at h0
  rw [← h0, zero_pow two_ne_zero, zero_mul] at hxΩ; norm_num at hxΩ

/-- `(0, 0)` is a weak efficient value for `ex54iiRepairedMap` on `ex54iiOmega` with cone
`ex54iiCone`. -/
theorem isWeakEfficientValue_ex54iiRepairedMap_zero :
    IsWeakEfficientValue ex54iiRepairedMap ex54iiOmega ex54iiCone 0 :=
  isWeakEfficientValue_iff.2 ⟨ex54ii_closure_zero_of_branch fun _ _ ↦
    mem_ex54iiRepairedMap_iff.2 rfl, ex54ii_disjoint_cone fun x y hy ↦ by
    rw [mem_ex54iiRepairedMap_iff] at hy; rw [hy]; exact Or.inl rfl⟩

/-- Exact coderivative of `ex54iiRepairedMap` at `(∞, 0)`:
`D*(ex54iiRepairedMap)(∞, 0)(v) = {(v₁, 0)}`. -/
theorem coderivativeAtInf_ex54iiRepairedMap_zero (v : Eucl 2) :
    coderivativeAtInf ex54iiRepairedMap 0 v = {WithLp.toLp 2 ![v 0, 0]} := by
  ext u; rw [mem_coderivativeAtInf_iff, mem_singleton_iff]; constructor
  · intro hu
    rcases mem_normalConeAtInf_iff.1 hu with ⟨xk, yk, uk, wk, hmem, _, _, hu_lim, hw_lim⟩
    have hrel : ∀ k : ℕ, uk k 0 + wk k 0 = 0 ∧ uk k 1 = 0 := fun k ↦ by
      have hyk : yk k = WithLp.toLp 2 ![(xk k) 0, 0] :=
        mem_ex54iiRepairedMap_iff.1 (SetValuedMap.mem_graph_iff.1
          (mem_prodFrechetNormalCone_iff_exists_pos.1 (hmem k)).1)
      have h1 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone (hmem k)
        (WithLp.toLp 2 ![0, 1]) 0 one_pos fun t _ _ ↦ by
          rw [smul_zero, add_zero, sub_zero, SetValuedMap.mem_graph_iff,
            SetValuedMap.mem_graph_iff, mem_ex54iiRepairedMap_iff, mem_ex54iiRepairedMap_iff, hyk]
          exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩
      have h0 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone (hmem k)
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) one_pos fun t _ _ ↦ by
          rw [SetValuedMap.mem_graph_iff, SetValuedMap.mem_graph_iff,
            mem_ex54iiRepairedMap_iff, mem_ex54iiRepairedMap_iff, hyk]
          exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩
      rw [inner_eucl2_e1, inner_zero_right, add_zero] at h1
      rw [inner_eucl2_e0, inner_eucl2_e0] at h0; exact ⟨h0, h1⟩
    have hsum_eq := tendsto_nhds_unique
      (((eucl2_coord_tendsto hu_lim 0).add (eucl2_coord_tendsto hw_lim 0)).congr
        fun k ↦ (hrel k).1) tendsto_const_nhds
    have hu1_eq : u 1 = 0 := tendsto_nhds_unique
      ((eucl2_coord_tendsto hu_lim 1).congr fun k ↦ (hrel k).2) tendsto_const_nhds
    have hv0 : (-v) 0 = -v 0 := rfl
    ext i; fin_cases i
    · change u 0 = v 0; linarith
    · exact hu1_eq
  · rintro rfl
    let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![0, (k : ℝ) + 1]
    refine mem_normalConeAtInf_iff.2 ⟨xk, fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 ![v 0, 0],
      fun _ ↦ -v, fun k ↦ ?_, tendsto_norm_e1_nat,
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    rw [mem_prodFrechetNormalCone_iff_exists_pos]
    refine ⟨SetValuedMap.mem_graph_iff.2 (mem_ex54iiRepairedMap_iff.2
      (by ext i; fin_cases i <;> rfl)), fun ε hε ↦ ⟨1, one_pos, fun x' y' hmem _ _ ↦ ?_⟩⟩
    have hy' : y' = WithLp.toLp 2 ![x' 0, 0] :=
      mem_ex54iiRepairedMap_iff.1 (SetValuedMap.mem_graph_iff.1 hmem)
    rw [hy', sub_zero, inner_toLp2_zero_left, inner_toLp2_zero_right]
    have hx0' : (x' - xk k) 0 = x' 0 := by change x' 0 - 0 = x' 0; ring
    have hv0 : (-v) 0 = -v 0 := rfl
    rw [hx0', hv0, show v 0 * x' 0 + -v 0 * x' 0 = 0 by ring]
    exact mul_nonneg hε.le (le_max_of_le_left (norm_nonneg _))

theorem coderivativeAtInf_ex54iiRepairedMap_zero_zero :
    coderivativeAtInf ex54iiRepairedMap 0 0 = {(0 : Eucl 2)} := by
  rw [coderivativeAtInf_ex54iiRepairedMap_zero, show WithLp.toLp 2 ![(0 : Eucl 2) 0, 0] =
    (0 : Eucl 2) by ext i; fin_cases i <;> rfl]

theorem coderivativeAtInf_ex54iiRepairedMap_zero_e0 :
    coderivativeAtInf ex54iiRepairedMap 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) =
      {WithLp.toLp 2 ![(1 : ℝ), 0]} := by
  rw [coderivativeAtInf_ex54iiRepairedMap_zero]; rfl

/-- The constraint qualification at infinity holds for `ex54iiRepairedMap`. -/
theorem cq_holds_ex54iiRepairedMap :
    coderivativeAtInf ex54iiRepairedMap 0 0 ∩ (-normalConeSetAtInf ex54iiOmega) =
      {(0 : Eucl 2)} := by
  rw [coderivativeAtInf_ex54iiRepairedMap_zero_zero, normalConeSetAtInf_ex54iiOmega]
  ext u; simp only [mem_inter_iff, mem_singleton_iff, Set.mem_neg, mem_ofPred_eq]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Or.inr (by subst h; simp)⟩⟩

/-- `fermat_rule_atInf` applies cleanly to `ex54iiRepairedMap` on `ex54iiOmega`. -/
theorem fermat_rule_atInf_ex54iiRepairedMap :
    ∃ cStar ∈ posPolarCone ex54iiCone \ {0},
      (0 : Eucl 2) ∈ coderivativeAtInf ex54iiRepairedMap 0 cStar +
        normalConeSetAtInf ex54iiOmega :=
  fermat_rule_atInf isClosed_graph_ex54iiRepairedMap isClosed_ex54iiOmega
    isPointedClosedConvexCone_ex54iiCone isWeakEfficientValue_ex54iiRepairedMap_zero
    zero_notMem_image_ex54iiRepairedMap cq_holds_ex54iiRepairedMap

end Example54ii

end Papers.arxiv_2311_18370
