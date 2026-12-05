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
public import Papers.arxiv_2311_18370.SubdifferentialsAtInf

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Subdifferential Examples, Remark 3.15, and Source Discrepancy Witnesses

Formalization of the Section 3.3 subdifferential examples and compiling counterexamples for
Items 1, 3, 4, 6, and 7 in `README.md#formalization-notes` from Kim, Pham, Tung, and Tuyen
(`arXiv:2311.18370`),
verified under standard Lean axioms:

- **Example 3.13 (`main.tex:736–740`)**: `ex313iFun` (`sin`) and `ex313iiFun` (`exp`),
  computing `funJelonekSet`, `limitingSubdiffAtInf`, and `singularSubdiffAtInf` at `0`
  (including the witness `1 ∉ ∂^∞(exp)(∞, 0)` showing `∂^∞(exp)(∞, 0) = {0}`, Erratum 4).
- **Remark 3.15 (`main.tex:771–782`)**: `rmk315Fun`, showing `funJelonekSet = (-∞, 0]`,
  `singularSubdiffAtInf ... 0 = (-∞, 0] × {0}`, and `coderivativeAtInf ... 0 0 = ℝ × {0}`.
- **Erratum 1 (`main.tex:319–321`)**: `erratumLocalClosedSet` refuting the literal omission of
  `Ω ∩` in the local-closedness-at-infinity definition.
- **Erratum 3 (`main.tex:699–704, 728–729, 757`)**: `erratum1Fun` refuting Propositions
  3.11, 3.12(ii), and 3.14(ii) unconditionally.
- **Erratum 6 (`main.tex:921–963, 1002–1028, 1117–1119, 1131`)**: `constZeroMap` and `sinMap`
  refuting shared-modulus `(i) ⇒ (ii)` in Proposition 4.3 and `(ii) ⇒ (iii)` / `‖u‖ ≤ ℓ` in
  Theorem 4.5 across both `ℓ < 1` and `ℓ ≥ 1`.
- **Erratum 7 (`main.tex:1204, 1207–1216`)**: `phiBall` refuting well-definedness,
  Lipschitz continuity, and the subdifferential formula in Lemma 5.3.

## Main declarations

- `Papers.arxiv_2311_18370.ex313iFun`, `Papers.arxiv_2311_18370.ex313iiFun`,
  `Papers.arxiv_2311_18370.rmk315Fun`, `Papers.arxiv_2311_18370.erratum1Fun`,
  `Papers.arxiv_2311_18370.phiBall`, `Papers.arxiv_2311_18370.erratumLocalClosedSet`,
  `Papers.arxiv_2311_18370.constZeroMap`, `Papers.arxiv_2311_18370.sinMap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 3.1 (`lines 318–322`): local closedness at `(∞, yBar)`.
- Section 3.3, Example 3.13 (`lines 736–740`), Remark 3.15 (`lines 771–782`),
  Propositions 3.11, 3.12(ii), and 3.14(ii) (`lines 699–704, 724–731, 753–759`).
- Section 4, Proposition 4.3 (`\label{Prop43}`, `lines 921–976`) and Theorem 4.5 (`\label{Thm45}`,
  `lines 1002–1132`).
- Section 5, Lemma 5.3 (`\label{Tammerbook}`, `lines 1202–1216`).

## Formalization Notes

See `README.md#formalization-notes` Items 1, 3, 4, 6, and 7.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Local Helpers -/

section Helpers

private lemma innerLimitingSubdiff_coe_eq_singleton
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} {x g' : H} (hg : ContDiffAt ℝ 1 g x) (hd : HasFDerivAt g (innerSL ℝ g') x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (g y : EReal)) x = {g'} := by
  ext u
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hg,
    hd.fderiv, mem_singleton_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ext_inner_right ℝ fun y ↦ by
    simpa only [innerSL_apply_apply] using DFunLike.congr_fun h y, fun h ↦ h ▸ rfl⟩

private lemma innerLimitingSubdiff_coe_real_eq_singleton
    {g : ℝ → ℝ} {x c : ℝ} (hg : ContDiffAt ℝ 1 g x) (hd : HasDerivAt g c x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (g y : EReal)) x = {c} :=
  innerLimitingSubdiff_coe_eq_singleton hg <| by
    rw [show innerSL ℝ c = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c from
      ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]]
    exact hd.hasFDerivAt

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

private lemma tendsto_norm_neg_natCast : Tendsto (fun k : ℕ ↦ ‖-(k : ℝ)‖) atTop atTop :=
  tendsto_natCast_atTop_atTop.congr fun k ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))

private lemma tendsto_inv_nat_add_one_pow {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ m)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [inv_pow, zero_pow hm] using tendsto_inv_nat_add_one.pow m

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

private lemma eucl2_coord_tendsto {uk : ℕ → Eucl 2} {u : Eucl 2}
    (hu : Tendsto uk atTop (𝓝 u)) (i : Fin 2) :
    Tendsto (fun k ↦ uk k i) atTop (𝓝 (u i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).tendsto u).comp hu

private lemma eucl2_coord0_eq :
    (fun z : Eucl 2 ↦ z 0) = innerSL ℝ (WithLp.toLp 2 ![1, 0]) := funext fun z ↦ by
  rw [innerSL_apply_apply, inner_eucl2_eq]; change z 0 = 1 * z 0 + 0 * z 1; ring

private lemma adjoint_innerSL_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) (d : ℝ) : ContinuousLinearMap.adjoint (innerSL ℝ g) d = d • g :=
  ext_inner_right ℝ fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, innerSL_apply_apply, RCLike.inner_apply',
      RCLike.conj_to_real, inner_smul_left, RCLike.conj_to_real]

end Helpers

/-! ### 1. Example 3.13 (`main.tex:736–740`) -/

section Example313

/-- Smooth sine function `f(x) = sin x` from Example 3.13(i). -/
noncomputable def ex313iFun : ℝ → ℝ := Real.sin

theorem ex313iFun_def : ex313iFun = Real.sin := by rfl

@[simp]
theorem ex313iFun_apply (x : ℝ) : ex313iFun x = Real.sin x := by rfl

/-- Exact limiting subdifferential `∂(ex313iFun)(x) = {cos x}` for all `x : ℝ`. -/
theorem innerLimitingSubdiff_ex313iFun (x : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (ex313iFun z : EReal)) x =
      {Real.cos x} :=
  innerLimitingSubdiff_coe_real_eq_singleton Real.contDiff_sin.contDiffAt (Real.hasDerivAt_sin x)

private lemma ex313i_norm_tendsto (a : ℝ) :
    Tendsto (fun k : ℕ ↦ ‖a + (k : ℝ) * (2 * Real.pi)‖) atTop atTop :=
  tendsto_norm_atTop_atTop.comp (tendsto_const_nhds.add_atTop
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < 2 * Real.pi)))

/-- Jelonek set `J(sin) = [-1, 1]` (Example 3.13(i)). -/
theorem funJelonekSet_ex313iFun :
    funJelonekSet (fun x ↦ (ex313iFun x : EReal)) = Set.Icc (-1 : ℝ) 1 := by
  ext y; rw [mem_funJelonekSet_iff, mem_Icc]; constructor
  · rintro ⟨xk, _, _, hlim⟩
    have hlim' : Tendsto (fun k ↦ Real.sin (xk k)) atTop (𝓝 y) := by
      simpa only [ex313iFun_apply, EReal.toReal_coe] using hlim
    exact ⟨ge_of_tendsto hlim' (.of_forall fun k ↦ Real.neg_one_le_sin (xk k)),
      le_of_tendsto hlim' (.of_forall fun k ↦ Real.sin_le_one (xk k))⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨fun k : ℕ ↦ Real.arcsin y + (k : ℝ) * (2 * Real.pi),
      fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ex313i_norm_tendsto (Real.arcsin y), ?_⟩
    have h : ∀ k : ℕ, (ex313iFun (Real.arcsin y + k * (2 * Real.pi)) : EReal).toReal = y :=
      fun k ↦ by
        rw [ex313iFun_apply, EReal.toReal_coe, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy1 hy2]
    simpa only [h] using tendsto_const_nhds

/-- Limiting subdifferential at infinity `∂(sin)(∞, 0) = {-1, 1}` (Example 3.13(i)). -/
theorem limitingSubdiffAtInf_ex313iFun_zero :
    limitingSubdiffAtInf (fun x ↦ (ex313iFun x : EReal)) 0 = {(-1 : ℝ), 1} := by
  ext u; rw [mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨xk, uk, huk, _, hf_lim, hu_lim⟩
    have huk_eq : ∀ k, uk k = Real.cos (xk k) := fun k ↦ by
      have hk := huk k; rwa [innerLimitingSubdiff_ex313iFun, mem_singleton_iff] at hk
    have hsq := ((by simpa only [ex313iFun_apply, EReal.toReal_coe] using hf_lim :
      Tendsto (fun k ↦ Real.sin (xk k)) atTop (𝓝 0)).pow 2).add ((hu_lim.congr huk_eq).pow 2)
    rw [show (fun k ↦ (Real.sin (xk k)) ^ 2 + (Real.cos (xk k)) ^ 2) = fun _ ↦ (1 : ℝ) from
      funext fun k ↦ Real.sin_sq_add_cos_sq (xk k)] at hsq
    have heq : (1 : ℝ) = (0 : ℝ) ^ 2 + u ^ 2 := tendsto_nhds_unique tendsto_const_nhds hsq
    exact (sq_eq_one_iff.1 (by linarith)).symm
  · rintro (rfl | rfl)
    · refine ⟨fun k : ℕ ↦ Real.pi + (k : ℝ) * (2 * Real.pi), fun _ ↦ -1, fun k ↦ by
        rw [innerLimitingSubdiff_ex313iFun, mem_singleton_iff,
          Real.cos_add_nat_mul_two_pi, Real.cos_pi], ex313i_norm_tendsto Real.pi, ?_,
        tendsto_const_nhds⟩
      have h : ∀ k : ℕ, (ex313iFun (Real.pi + k * (2 * Real.pi)) : EReal).toReal = 0 :=
        fun k ↦ by rw [ex313iFun_apply, EReal.toReal_coe, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
      simpa only [h] using tendsto_const_nhds
    · refine ⟨fun k : ℕ ↦ 0 + (k : ℝ) * (2 * Real.pi), fun _ ↦ 1, fun k ↦ by
        rw [innerLimitingSubdiff_ex313iFun, mem_singleton_iff]; simp, ex313i_norm_tendsto 0, ?_,
        tendsto_const_nhds⟩
      have h : ∀ k : ℕ, (ex313iFun (0 + k * (2 * Real.pi)) : EReal).toReal = 0 := fun k ↦ by
        rw [ex313iFun_apply, EReal.toReal_coe, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
      simpa only [h] using tendsto_const_nhds

/-- Singular subdifferential at infinity `∂^∞(sin)(∞, 0) = {0}` (Example 3.13(i)). -/
theorem singularSubdiffAtInf_ex313iFun_zero :
    singularSubdiffAtInf (fun x ↦ (ex313iFun x : EReal)) 0 = {(0 : ℝ)} := by
  have h0_jel : (0 : ℝ) ∈ funJelonekSet (fun x ↦ (ex313iFun x : EReal)) := by
    rw [funJelonekSet_ex313iFun, mem_Icc]; norm_num
  have hcont : Continuous ex313iFun := by rw [ex313iFun_def]; exact Real.continuous_sin
  ext u; rw [mem_singularSubdiffAtInf_iff_exists_smul_limitingSubdiff_of_continuous hcont h0_jel,
    mem_singleton_iff]; constructor
  · rintro ⟨xk, uk, tk, htk_pos, htk_lim, huk, _, _, htu_lim⟩
    have huk_eq : ∀ k, uk k = Real.cos (xk k) := fun k ↦ by
      have hk := huk k; rwa [innerLimitingSubdiff_ex313iFun, mem_singleton_iff] at hk
    refine tendsto_nhds_unique htu_lim (tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htk_lim))
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (htk_pos k), huk_eq k]
    exact mul_le_of_le_one_right (htk_pos k).le (Real.abs_cos_le_one (xk k))
  · rintro rfl
    refine ⟨fun k : ℕ ↦ 0 + (k : ℝ) * (2 * Real.pi), fun _ ↦ 1,
      fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ by positivity, tendsto_inv_nat_add_one,
      fun k ↦ by rw [innerLimitingSubdiff_ex313iFun, mem_singleton_iff]; simp,
      ex313i_norm_tendsto 0, ?_,
      by simpa only [smul_eq_mul, mul_one] using tendsto_inv_nat_add_one⟩
    have h : ∀ k : ℕ, ex313iFun (0 + k * (2 * Real.pi)) = 0 := fun k ↦ by
      rw [ex313iFun_apply, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    simpa only [h] using tendsto_const_nhds

/-- Smooth exponential function `f(x) = exp x` from Example 3.13(ii). -/
noncomputable def ex313iiFun : ℝ → ℝ := Real.exp

theorem ex313iiFun_def : ex313iiFun = Real.exp := by rfl

@[simp]
theorem ex313iiFun_apply (x : ℝ) : ex313iiFun x = Real.exp x := by rfl

/-- Exact limiting subdifferential `∂(ex313iiFun)(x) = {exp x}` for all `x : ℝ`. -/
theorem innerLimitingSubdiff_ex313iiFun (x : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (ex313iiFun z : EReal)) x =
      {Real.exp x} :=
  innerLimitingSubdiff_coe_real_eq_singleton Real.contDiff_exp.contDiffAt (Real.hasDerivAt_exp x)

private lemma ex313ii_tendsto_exp_neg :
    Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 (0 : ℝ)) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.2 tendsto_natCast_atTop_atTop)

/-- Jelonek set `J(exp) = {0}` (Example 3.13(ii)). -/
theorem funJelonekSet_ex313iiFun :
    funJelonekSet (fun x ↦ (ex313iiFun x : EReal)) = {(0 : ℝ)} := by
  ext y; rw [mem_funJelonekSet_iff, mem_singleton_iff]; constructor
  · rintro ⟨xk, _, hx, hlim⟩
    have hlim' : Tendsto (fun k ↦ Real.exp (xk k)) atTop (𝓝 y) := by
      simpa only [ex313iiFun_apply, EReal.toReal_coe] using hlim
    refine tendsto_nhds_unique hlim' (Real.tendsto_exp_atBot.comp (tendsto_atBot.2 fun b ↦ ?_))
    filter_upwards [(hlim'.eventually (Metric.ball_mem_nhds y one_pos)).and
      ((hx.eventually (eventually_gt_atTop (|y| + 1))).and
        (hx.eventually (eventually_gt_atTop (-b))))] with k ⟨hk1, hk2, hk3⟩
    rw [Real.dist_eq] at hk1; rw [Real.norm_eq_abs] at hk2 hk3
    have hneg : xk k < 0 := by
      by_contra hge
      rw [abs_of_nonneg (not_lt.1 hge)] at hk2
      linarith [(abs_lt.1 hk1).2, le_abs_self y, Real.add_one_le_exp (xk k)]
    rw [abs_of_neg hneg] at hk3; linarith
  · rintro rfl
    exact ⟨fun k : ℕ ↦ -(k : ℝ), fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      tendsto_norm_neg_natCast,
      ex313ii_tendsto_exp_neg.congr fun k ↦ by rw [ex313iiFun_apply, EReal.toReal_coe]⟩

/-- Limiting subdifferential at infinity `∂(exp)(∞, 0) = {0}` (Example 3.13(ii)). -/
theorem limitingSubdiffAtInf_ex313iiFun_zero :
    limitingSubdiffAtInf (fun x ↦ (ex313iiFun x : EReal)) 0 = {(0 : ℝ)} := by
  ext u; rw [mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff, mem_singleton_iff]; constructor
  · rintro ⟨xk, uk, huk, _, hf_lim, hu_lim⟩
    have huk_eq : ∀ k, uk k = Real.exp (xk k) := fun k ↦ by
      have hk := huk k; rwa [innerLimitingSubdiff_ex313iiFun, mem_singleton_iff] at hk
    exact tendsto_nhds_unique (hu_lim.congr huk_eq)
      (by simpa only [ex313iiFun_apply, EReal.toReal_coe] using hf_lim)
  · rintro rfl
    exact ⟨fun k : ℕ ↦ -(k : ℝ), fun k : ℕ ↦ Real.exp (-(k : ℝ)),
      fun k ↦ by rw [innerLimitingSubdiff_ex313iiFun, mem_singleton_iff],
      tendsto_norm_neg_natCast,
      ex313ii_tendsto_exp_neg.congr fun k ↦ by rw [ex313iiFun_apply, EReal.toReal_coe],
      ex313ii_tendsto_exp_neg⟩

/-- True singular subdifferential at infinity `∂^∞(exp)(∞, 0) = {0}` (sharp correction to
`main.tex:739`). -/
theorem singularSubdiffAtInf_ex313iiFun_zero :
    singularSubdiffAtInf (fun x ↦ (ex313iiFun x : EReal)) 0 = {(0 : ℝ)} := by
  have h0_jel : (0 : ℝ) ∈ funJelonekSet (fun x ↦ (ex313iiFun x : EReal)) := by
    rw [funJelonekSet_ex313iiFun, mem_singleton_iff]
  have hcont : Continuous ex313iiFun := by rw [ex313iiFun_def]; exact Real.continuous_exp
  ext u; rw [mem_singularSubdiffAtInf_iff_exists_smul_limitingSubdiff_of_continuous hcont h0_jel,
    mem_singleton_iff]; constructor
  · rintro ⟨xk, uk, tk, _, htk_lim, huk, _, hf_lim, htu_lim⟩
    have huk_eq : ∀ k, uk k = Real.exp (xk k) := fun k ↦ by
      have hk := huk k; rwa [innerLimitingSubdiff_ex313iiFun, mem_singleton_iff] at hk
    have h0 := htk_lim.mul (by simpa only [ex313iiFun_apply] using hf_lim)
    exact tendsto_nhds_unique htu_lim (by simpa only [smul_eq_mul, mul_zero, huk_eq] using h0)
  · rintro rfl
    exact ⟨fun k : ℕ ↦ -(k : ℝ), fun k : ℕ ↦ Real.exp (-(k : ℝ)),
      fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ by positivity, tendsto_inv_nat_add_one,
      fun k ↦ by rw [innerLimitingSubdiff_ex313iiFun, mem_singleton_iff],
      tendsto_norm_neg_natCast, ex313ii_tendsto_exp_neg.congr fun k ↦ by rw [ex313iiFun_apply],
      by simpa only [smul_eq_mul, mul_zero] using
        tendsto_inv_nat_add_one.mul ex313ii_tendsto_exp_neg⟩

/-- Counterexample witnessing that `main.tex:739`'s claim `∂^∞(exp)(∞, 0) = [0, +∞)` is false:
`1 ∉ ∂^∞(exp)(∞, 0)`. -/
theorem one_notMem_singularSubdiffAtInf_ex313iiFun_zero :
    (1 : ℝ) ∉ singularSubdiffAtInf (fun x ↦ (ex313iiFun x : EReal)) 0 := by
  rw [singularSubdiffAtInf_ex313iiFun_zero, mem_singleton_iff]; norm_num

/-- `∂^∞(exp)(∞, 0) ≠ [0, +∞)`, refuting the stated interval in `main.tex:739`. -/
theorem singularSubdiffAtInf_ex313iiFun_zero_ne_Ici :
    singularSubdiffAtInf (fun x ↦ (ex313iiFun x : EReal)) 0 ≠ Set.Ici (0 : ℝ) := by
  intro h; have h1 : (1 : ℝ) ∈ singularSubdiffAtInf (fun x ↦ (ex313iiFun x : EReal)) 0 := by
    rw [h, mem_Ici]; norm_num
  exact one_notMem_singularSubdiffAtInf_ex313iiFun_zero h1

end Example313

/-! ### 2. Remark 3.15 (`main.tex:771–782`) -/

section Remark315

/-- Function `f(x₁, x₂) = 0` for `x₁ < 0` and `-x₁^(1/3)` for `x₁ ≥ 0` from Remark 3.15. -/
noncomputable def rmk315Fun : Eucl 2 → ℝ :=
  fun x ↦ if x 0 < 0 then 0 else -((x 0) ^ (1 / 3 : ℝ))

theorem rmk315Fun_def :
    rmk315Fun = fun x ↦ if x 0 < 0 then 0 else -((x 0) ^ (1 / 3 : ℝ)) := by rfl

@[simp]
theorem rmk315Fun_apply (x : Eucl 2) :
    rmk315Fun x = if x 0 < 0 then 0 else -((x 0) ^ (1 / 3 : ℝ)) := by rfl

/-- `rmk315Fun` is continuous on `Eucl 2`. -/
theorem continuous_rmk315Fun : Continuous rmk315Fun := by
  have heq : rmk315Fun = fun x ↦ if x 0 ≤ 0 then 0 else -((x 0) ^ (1 / 3 : ℝ)) :=
    funext fun x ↦ by
      rw [rmk315Fun_apply]; by_cases ht : x 0 < 0
      · simp [ht, ht.le]
      · rcases eq_or_lt_of_le (not_lt.1 ht) with h0 | hp
        · simp [← h0]
        · simp [not_lt.2 hp.le, not_le.2 hp]
  rw [heq]
  have hx0 : Continuous (fun x : Eucl 2 ↦ x 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  exact continuous_if_le hx0 continuous_const continuousOn_const
    ((hx0.rpow_const fun _ ↦ Or.inr (by norm_num)).neg).continuousOn fun x hx ↦ by simp [hx]

private lemma rmk315Fun_antitone_coord0 {x x' : Eucl 2} (hle : x 0 ≤ x' 0) :
    rmk315Fun x' ≤ rmk315Fun x := by
  simp only [rmk315Fun_apply]; by_cases hx : x 0 < 0
  · by_cases hx' : x' 0 < 0
    · simp [hx, hx']
    · simp only [hx, ↓reduceIte, hx', neg_nonpos]; exact Real.rpow_nonneg (not_lt.1 hx') _
  · have hx0 : 0 ≤ x 0 := not_lt.1 hx
    simp only [hx, ↓reduceIte, not_lt.2 (hx0.trans hle), neg_le_neg_iff]
    exact Real.rpow_le_rpow hx0 hle (by norm_num)

/-- Jelonek set `J(rmk315Fun) = (-∞, 0]` (Remark 3.15). -/
theorem funJelonekSet_rmk315Fun :
    funJelonekSet (fun x ↦ (rmk315Fun x : EReal)) = Set.Iic (0 : ℝ) := by
  ext y; rw [mem_funJelonekSet_iff, mem_Iic]; constructor
  · rintro ⟨xk, _, _, hf_lim⟩
    refine le_of_tendsto hf_lim (.of_forall fun k ↦ ?_)
    rw [EReal.toReal_coe, rmk315Fun_apply]; split_ifs with hx
    exacts [le_rfl, neg_nonpos.2 (Real.rpow_nonneg (not_lt.1 hx) _)]
  · intro hy
    let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![(-y) ^ 3, (k : ℝ)]
    have hy_nn : 0 ≤ -y := neg_nonneg.2 hy
    refine ⟨xk, fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      tendsto_atTop_mono (fun k : ℕ ↦ by
        simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
          norm_toLp2_ge_abs1 ((-y) ^ 3) (k : ℝ)) tendsto_natCast_atTop_atTop, ?_⟩
    have hval : ∀ k : ℕ, (rmk315Fun (xk k) : EReal).toReal = y := fun k ↦ by
      rw [EReal.toReal_coe, rmk315Fun_apply]
      have hx0 : (xk k) 0 = (-y) ^ 3 := rfl
      rw [hx0, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 (pow_nonneg hy_nn 3))),
        show ((-y) ^ 3) ^ (1 / 3 : ℝ) = -y by
          rw [← Real.rpow_natCast (-y) 3, ← Real.rpow_mul hy_nn]; norm_num, neg_neg]
    simpa only [hval] using tendsto_const_nhds

private lemma prodFrechetNormalCone_epigraph_rmk315_le {x u : Eucl 2} {r s : ℝ}
    (hmem : (u, s) ∈ prodFrechetNormalCone
      (VariationalAnalysis.epigraph (fun z ↦ (rmk315Fun z : EReal))) (x, r)) :
    u 0 ≤ 0 ∧ u 1 = 0 := by
  have hfr : rmk315Fun x ≤ r := by
    have := VariationalAnalysis.mem_epigraph_iff.1
      (mem_prodFrechetNormalCone_iff_exists_pos.1 hmem).1
    rwa [EReal.coe_le_coe_iff] at this
  have h0 := inner_add_inner_nonpos_of_mem_prodFrechetNormalCone hmem (WithLp.toLp 2 ![1, 0]) 0
    one_pos fun t ht _ ↦ by
      rw [VariationalAnalysis.mem_epigraph_iff, EReal.coe_le_coe_iff, smul_zero, add_zero]
      exact (rmk315Fun_antitone_coord0 (by change x 0 ≤ x 0 + t * 1; linarith)).trans hfr
  have h1 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone hmem (WithLp.toLp 2 ![0, 1]) 0
    one_pos fun _ _ _ ↦ by
      simp only [smul_zero, add_zero, sub_zero, VariationalAnalysis.mem_epigraph_iff,
        EReal.coe_le_coe_iff]
      exact ⟨(rmk315Fun_antitone_coord0 (by change x 0 ≤ x 0 + _ * 0; linarith)).trans hfr,
        (rmk315Fun_antitone_coord0 (by change x 0 ≤ x 0 - _ * 0; linarith)).trans hfr⟩
  rw [inner_eucl2_e0, inner_zero_right, add_zero] at h0
  rw [inner_eucl2_e1, inner_zero_right, add_zero] at h1; exact ⟨h0, h1⟩

private lemma rmk315Fun_eventuallyEq_of_pos {x : Eucl 2} (hx : 0 < x 0) :
    (fun z : Eucl 2 ↦ -((z 0) ^ (1 / 3 : ℝ))) =ᶠ[𝓝 x] rmk315Fun := by
  filter_upwards [(isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mem_nhds hx] with z hz
  simp [rmk315Fun_apply, not_lt.2 (le_of_lt hz)]

private lemma rmk315Fun_contDiffAt_of_pos {x : Eucl 2} (hx : 0 < x 0) :
    ContDiffAt ℝ 1 rmk315Fun x := by
  have hcc : ContDiff ℝ 1 (fun z : Eucl 2 ↦ z 0) := by
    rw [eucl2_coord0_eq]; exact (innerSL ℝ (WithLp.toLp 2 ![1, 0])).contDiff
  exact ((Real.contDiffAt_rpow_const_of_ne (p := (1 / 3 : ℝ)) hx.ne').comp
    (g := fun t : ℝ ↦ t ^ (1 / 3 : ℝ)) x hcc.contDiffAt).neg.congr_of_eventuallyEq
    (rmk315Fun_eventuallyEq_of_pos hx).symm

private lemma rmk315Fun_hasFDerivAt_of_pos {x : Eucl 2} (hx : 0 < x 0) :
    HasFDerivAt rmk315Fun
      (innerSL ℝ (WithLp.toLp 2 ![-(1 / 3 * (x 0) ^ (1 / 3 - 1 : ℝ)), 0])) x := by
  have hfd0 : HasFDerivAt (fun z : Eucl 2 ↦ z 0) (innerSL ℝ (WithLp.toLp 2 ![1, 0])) x := by
    rw [eucl2_coord0_eq]; exact (innerSL ℝ (WithLp.toLp 2 ![1, 0])).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ (1 / 3 : ℝ)))
      (-(1 / 3 * (x 0) ^ (1 / 3 - 1 : ℝ))) (x 0) :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).neg
  have hcomp : HasFDerivAt (fun z : Eucl 2 ↦ -((z 0) ^ (1 / 3 : ℝ)))
      (innerSL ℝ (WithLp.toLp 2 ![-(1 / 3 * (x 0) ^ (1 / 3 - 1 : ℝ)), 0])) x := by
    refine (hd.comp_hasFDerivAt x hfd0).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    rw [smul_apply, innerSL_apply_apply, innerSL_apply_apply, inner_eucl2_eq, inner_eucl2_eq,
      smul_eq_mul]
    change -(1 / 3 * x 0 ^ (1 / 3 - 1 : ℝ)) * (1 * y 0 + 0 * y 1) =
      -(1 / 3 * x 0 ^ (1 / 3 - 1 : ℝ)) * y 0 + 0 * y 1; ring
  exact hcomp.congr_of_eventuallyEq (rmk315Fun_eventuallyEq_of_pos hx).symm

private lemma rmk315Fun_innerLimitingSubdiff_of_neg {x : Eucl 2} (hx : x 0 < 0) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (rmk315Fun z : EReal)) x = {0} := by
  have heq : (fun _ : Eucl 2 ↦ (0 : ℝ)) =ᶠ[𝓝 x] rmk315Fun := by
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      continuous_const).mem_nhds hx] with z hz; simp [rmk315Fun_apply, hz]
  have h0 : HasFDerivAt (fun _ : Eucl 2 ↦ (0 : ℝ)) (innerSL ℝ (0 : Eucl 2)) x := by
    simpa using hasFDerivAt_const (0 : ℝ) x
  exact innerLimitingSubdiff_coe_eq_singleton
    (contDiff_const.contDiffAt.congr_of_eventuallyEq heq.symm) (h0.congr_of_eventuallyEq heq.symm)

private lemma rmk315_witness_props (k : ℕ) :
    let xk : Eucl 2 := WithLp.toLp 2 ![(((k : ℝ) + 1) ^ 3)⁻¹, (k : ℝ)]
    0 < xk 0 ∧ (xk 0) ^ (1 / 3 - 1 : ℝ) = ((k : ℝ) + 1) ^ 2 ∧
      rmk315Fun xk = -((k : ℝ) + 1)⁻¹ := by
  intro xk
  have hpos : 0 < xk 0 := by change 0 < (((k : ℝ) + 1) ^ 3)⁻¹; positivity
  refine ⟨hpos, ?_, ?_⟩
  · change ((((k : ℝ) + 1) ^ 3)⁻¹) ^ (1 / 3 - 1 : ℝ) = ((k : ℝ) + 1) ^ 2
    rw [← Real.rpow_natCast ((k : ℝ) + 1) 3, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity)]; norm_num
  · rw [rmk315Fun_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hpos.le))]
    have hrpow : (xk 0) ^ (1 / 3 : ℝ) = ((k : ℝ) + 1)⁻¹ := by
      change ((((k : ℝ) + 1) ^ 3)⁻¹) ^ (1 / 3 : ℝ) = ((k : ℝ) + 1)⁻¹
      rw [← Real.rpow_natCast ((k : ℝ) + 1) 3, ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul (by positivity)]
      norm_num; rw [Real.rpow_neg (by positivity), Real.rpow_one]
    rw [hrpow]

private lemma rmk315_witness_norm :
    Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 ![(((k : ℝ) + 1) ^ 3)⁻¹, (k : ℝ)]‖) atTop atTop :=
  tendsto_atTop_mono (fun k : ℕ ↦ by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
      norm_toLp2_ge_abs1 ((((k : ℝ) + 1) ^ 3)⁻¹) (k : ℝ)) tendsto_natCast_atTop_atTop

/-- Singular subdifferential at infinity `∂^∞(rmk315Fun)(∞, 0) = (-∞, 0] × {0}` (Remark 3.15). -/
theorem singularSubdiffAtInf_rmk315Fun_zero :
    singularSubdiffAtInf (fun x ↦ (rmk315Fun x : EReal)) 0 =
      {u : Eucl 2 | u 0 ≤ 0 ∧ u 1 = 0} := by
  ext u; constructor
  · intro hu; rw [mem_singularSubdiffAtInf_iff] at hu
    rcases mem_normalConeAtInf_iff.1 hu with ⟨xk, rk, uk, sk, hmem, _, _, hu_lim, _⟩
    exact ⟨le_of_tendsto (eucl2_coord_tendsto hu_lim 0) (.of_forall fun k ↦
        (prodFrechetNormalCone_epigraph_rmk315_le (hmem k)).1),
      tendsto_nhds_unique ((eucl2_coord_tendsto hu_lim 1).congr fun k ↦
        (prodFrechetNormalCone_epigraph_rmk315_le (hmem k)).2) tendsto_const_nhds⟩
  · rintro ⟨hu0, hu1⟩; by_cases hu_zero : u 0 = 0
    · rw [show u = 0 by ext i; fin_cases i; exacts [hu_zero, hu1]]
      refine mem_singularSubdiffAtInf_of_exists_smul_limitingSubdiff
        ⟨fun k : ℕ ↦ WithLp.toLp 2 ![-((k : ℝ) + 1), 0], fun _ ↦ 0,
          fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ by positivity, tendsto_inv_nat_add_one,
          fun k ↦ by
            rw [rmk315Fun_innerLimitingSubdiff_of_neg (by change -((k : ℝ) + 1) < 0; linarith),
              mem_singleton_iff],
          tendsto_atTop_mono (fun k : ℕ ↦ by
            have h := norm_toLp2_ge_abs0 (-((k : ℝ) + 1)) 0
            rwa [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at h)
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
          ?_, by simp⟩
      have hval : ∀ k : ℕ,
          (rmk315Fun (WithLp.toLp 2 ![-((k : ℝ) + 1), 0]) : EReal).toReal = 0 := fun k ↦ by
        rw [EReal.toReal_coe, rmk315Fun_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by change -((k : ℝ) + 1) < 0; linarith) h)]
      simpa only [hval] using tendsto_const_nhds
    · let a : ℝ := -u 0; have ha : 0 < a := neg_pos.2 (lt_of_le_of_ne hu0 hu_zero)
      let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![(((k : ℝ) + 1) ^ 3)⁻¹, (k : ℝ)]
      let tk : ℕ → ℝ := fun k ↦ 3 * a / ((k : ℝ) + 1) ^ 2
      let uk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![-(1 / 3 * ((k : ℝ) + 1) ^ 2), 0]
      refine mem_singularSubdiffAtInf_of_exists_smul_limitingSubdiff
        ⟨xk, uk, tk, fun _ ↦ by positivity,
          by simpa only [tk, div_eq_mul_inv, mul_zero] using
            (tendsto_inv_nat_add_one_pow two_ne_zero).const_mul (3 * a),
          fun k ↦ ?_, rmk315_witness_norm, ?_, ?_⟩
      · obtain ⟨hpos, hrpow, _⟩ := rmk315_witness_props k
        rw [innerLimitingSubdiff_coe_eq_singleton (rmk315Fun_contDiffAt_of_pos hpos)
          (rmk315Fun_hasFDerivAt_of_pos hpos), mem_singleton_iff, hrpow]
      · have hval : ∀ k : ℕ, (rmk315Fun (xk k) : EReal).toReal = -((k : ℝ) + 1)⁻¹ :=
          fun k ↦ by rw [EReal.toReal_coe, (rmk315_witness_props k).2.2]
        simpa only [hval, neg_zero] using tendsto_inv_nat_add_one.neg
      · have hprod : ∀ k : ℕ, tk k • uk k = u := fun k ↦ by
          ext i; fin_cases i
          · change tk k * (-(1 / 3 * ((k : ℝ) + 1) ^ 2)) = u 0
            have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            dsimp [tk, a]; field_simp [hk_ne]
          · change tk k * 0 = u 1; rw [mul_zero, hu1]
        simpa only [hprod] using tendsto_const_nhds

/-- Graph coderivative at `(∞, 0)` evaluated at `0`: `D*(rmk315Fun)(∞, 0)(0) = ℝ × {0}`
(Remark 3.15). -/
theorem coderivativeAtInf_rmk315Fun_zero_zero :
    coderivativeAtInf (fun x ↦ {rmk315Fun x}) 0 0 = {u : Eucl 2 | u 1 = 0} := by
  ext u; constructor
  · intro hu; rw [mem_coderivativeAtInf_iff, neg_zero] at hu
    rcases mem_normalConeAtInf_iff.1 hu with ⟨xk, yk, uk, vk, hmem, _, _, hu_lim, _⟩
    have hu1 : ∀ k : ℕ, uk k 1 = 0 := fun k ↦ by
      have hyk : yk k = rmk315Fun (xk k) := (mem_prodFrechetNormalCone_iff_exists_pos.1 (hmem k)).1
      let e1 : Eucl 2 := WithLp.toLp 2 ![0, 1]
      have h0 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone (hmem k) e1 0 one_pos
        fun t _ _ ↦ by
          have hx_pos : (xk k + t • e1) 0 = (xk k) 0 := by change (xk k) 0 + t * 0 = (xk k) 0; ring
          have hx_neg : (xk k - t • e1) 0 = (xk k) 0 := by change (xk k) 0 - t * 0 = (xk k) 0; ring
          rw [smul_zero, add_zero, sub_zero, SetValuedMap.mem_graph_iff,
            SetValuedMap.mem_graph_iff, mem_singleton_iff, mem_singleton_iff, rmk315Fun_apply,
            rmk315Fun_apply, hx_pos, hx_neg, ← rmk315Fun_apply, hyk]
          exact ⟨rfl, rfl⟩
      rwa [inner_eucl2_e1, inner_zero_right, add_zero] at h0
    exact tendsto_nhds_unique ((eucl2_coord_tendsto hu_lim 1).congr hu1) tendsto_const_nhds
  · intro hu1; change u 1 = 0 at hu1; rw [mem_coderivativeAtInf_iff_exists_limiting]
    let xk : ℕ → Eucl 2 := fun k ↦ WithLp.toLp 2 ![(((k : ℝ) + 1) ^ 3)⁻¹, (k : ℝ)]
    let vk : ℕ → ℝ := fun k ↦ -(3 * u 0 / ((k : ℝ) + 1) ^ 2)
    refine ⟨xk, fun _ ↦ u, fun k ↦ rmk315Fun (xk k), vk, fun k ↦ ?_, rmk315_witness_norm, ?_,
      by simpa only [vk, div_eq_mul_inv, mul_zero, neg_zero] using
        ((tendsto_inv_nat_add_one_pow two_ne_zero).const_mul (3 * u 0)).neg,
      tendsto_const_nhds⟩
    · obtain ⟨hpos, hrpow, _⟩ := rmk315_witness_props k
      have hstrict := (rmk315Fun_contDiffAt_of_pos hpos).hasStrictFDerivAt
        (rmk315Fun_hasFDerivAt_of_pos hpos) one_ne_zero
      have hcod := by
        open VariationalAnalysis in
        exact innerLimitingCoderivative_singleton_eq_singleton_adjoint_of_hasStrictFDerivAt
          hstrict (vk k)
      rw [hcod, mem_singleton_iff, adjoint_innerSL_real, hrpow]
      ext i; fin_cases i
      · change u 0 = vk k * (-(1 / 3 * ((k : ℝ) + 1) ^ 2))
        have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        dsimp [vk]; field_simp [hk_ne]
      · change u 1 = vk k * 0; rw [mul_zero, hu1]
    · have hval : ∀ k : ℕ, rmk315Fun (xk k) = -((k : ℝ) + 1)⁻¹ :=
        fun k ↦ (rmk315_witness_props k).2.2
      simpa only [hval, neg_zero] using tendsto_inv_nat_add_one.neg

/-- Explicit separation witness: `(1, 0) ∈ D*(rmk315Fun)(∞, 0)(0) \ ∂^∞(rmk315Fun)(∞, 0)`
(Remark 3.15). -/
theorem witness_mem_coderivativeAtInf_notMem_singularSubdiffAtInf_rmk315Fun :
    WithLp.toLp 2 ![(1 : ℝ), 0] ∈ coderivativeAtInf (fun x ↦ {rmk315Fun x}) 0 0 ∧
      WithLp.toLp 2 ![(1 : ℝ), 0] ∉ singularSubdiffAtInf (fun x ↦ (rmk315Fun x : EReal)) 0 := by
  rw [coderivativeAtInf_rmk315Fun_zero_zero, singularSubdiffAtInf_rmk315Fun_zero,
    mem_ofPred_eq, mem_ofPred_eq]
  refine ⟨rfl, fun h ↦ ?_⟩; have h1 : (1 : ℝ) ≤ 0 := h.1; norm_num at h1

/-- Strict inclusion `∂^∞(rmk315Fun)(∞, 0) ⊂ D*(rmk315Fun)(∞, 0)(0)` (Remark 3.15). -/
theorem singularSubdiffAtInf_ssubset_coderivativeAtInf_rmk315Fun :
    singularSubdiffAtInf (fun x ↦ (rmk315Fun x : EReal)) 0 ⊂
      coderivativeAtInf (fun x ↦ {rmk315Fun x}) 0 0 := by
  rw [ssubset_iff_of_subset (by
    rw [singularSubdiffAtInf_rmk315Fun_zero, coderivativeAtInf_rmk315Fun_zero_zero]
    exact fun _ h ↦ h.2)]
  exact ⟨WithLp.toLp 2 ![(1 : ℝ), 0],
    witness_mem_coderivativeAtInf_notMem_singularSubdiffAtInf_rmk315Fun.1,
    witness_mem_coderivativeAtInf_notMem_singularSubdiffAtInf_rmk315Fun.2⟩

end Remark315

/-! ### 3. Erratum 3 & Erratum 7 Counterexamples (`README.md#formalization-notes` Items 3 and 7) -/

section Errata37

/-- Erratum 3 counterexample (`main.tex:699–704, 728–729, 757`):
`f(x) = 0` for `x ≤ 0`, `f(k) = -1` for positive integers `k`, and `⊤` otherwise. -/
noncomputable def erratum1Fun : ℝ → EReal := by
  classical
  exact fun x ↦ if x ≤ 0 then 0 else if ∃ k : ℕ, 0 < k ∧ x = (k : ℝ) then ((-1 : ℝ) : EReal)
    else ⊤

theorem erratum1Fun_def :
    erratum1Fun = by
      classical
      exact fun x ↦ if x ≤ 0 then 0 else if ∃ k : ℕ, 0 < k ∧ x = (k : ℝ) then ((-1 : ℝ) : EReal)
        else ⊤ := by rfl

theorem erratum1Fun_apply_of_nonpos {x : ℝ} (hx : x ≤ 0) : erratum1Fun x = 0 := by
  classical
  simp [erratum1Fun, hx]

theorem erratum1Fun_apply_nat {k : ℕ} (hk : 0 < k) :
    erratum1Fun (k : ℝ) = ((-1 : ℝ) : EReal) := by
  classical
  rw [erratum1Fun_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 (Nat.cast_pos.2 hk))),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, hk, rfl⟩ h)]

theorem erratum1Fun_apply_of_pos_not_nat {x : ℝ} (hx : 0 < x) (hnat : ¬ ∃ k : ℕ, x = (k : ℝ)) :
    erratum1Fun x = ⊤ := by
  classical
  have h2 : ¬ ∃ k : ℕ, 0 < k ∧ x = (k : ℝ) := fun ⟨k, _, h⟩ ↦ hnat ⟨k, h⟩
  simp [erratum1Fun, not_le.2 hx, h2]

/-- `erratum1Fun` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_erratum1Fun : LowerSemicontinuous erratum1Fun := by
  intro x a ha
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have ha0 : a < 0 := by rwa [erratum1Fun_apply_of_nonpos hx_neg.le] at ha
    filter_upwards [Iio_mem_nhds hx_neg] with y hy; rwa [erratum1Fun_apply_of_nonpos hy.le]
  · have ha0 : a < 0 := by rwa [erratum1Fun_apply_of_nonpos le_rfl] at ha
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
    rw [mem_Iio] at hy; by_cases hy0 : y ≤ 0
    · rwa [erratum1Fun_apply_of_nonpos hy0]
    · have hy_pos : 0 < y := not_le.1 hy0
      have hnot : ¬ ∃ k : ℕ, y = (k : ℝ) := fun ⟨k, hk⟩ ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.cast_pos.1 (hk ▸ hy_pos)
        linarith
      rw [erratum1Fun_apply_of_pos_not_nat hy_pos hnot]; exact lt_trans ha0 (EReal.coe_lt_top 0)
  · by_cases hex : ∃ k : ℕ, x = (k : ℝ)
    · rcases hex with ⟨k, rfl⟩; have hk : 0 < k := Nat.cast_pos.1 hx_pos
      have ha1 : a < ((-1 : ℝ) : EReal) := by rwa [erratum1Fun_apply_nat hk] at ha
      filter_upwards [Metric.ball_mem_nhds (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy; by_cases hyk : y = (k : ℝ)
      · rwa [hyk, erratum1Fun_apply_nat hk]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hy_pos : 0 < y := by linarith [(abs_lt.1 hy).1]
        have hnot : ¬ ∃ m : ℕ, y = (m : ℝ) := fun ⟨m, hm⟩ ↦ by
          rcases lt_or_gt_of_ne (hm ▸ hyk) with hlt | hgt
          · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.1 hlt)
            linarith [(abs_lt.1 hy).1, hm]
          · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.1 hgt)
            linarith [(abs_lt.1 hy).2, hm]
        rw [erratum1Fun_apply_of_pos_not_nat hy_pos hnot]; exact lt_trans ha1 (EReal.coe_lt_top _)
    · rw [erratum1Fun_apply_of_pos_not_nat hx_pos hex] at ha
      let n : ℕ := Nat.floor x
      have hn_lt : (n : ℝ) < x :=
        lt_of_le_of_ne (Nat.floor_le hx_pos.le) (fun h ↦ hex ⟨n, h.symm⟩)
      filter_upwards [Ioo_mem_nhds hn_lt (Nat.lt_floor_add_one x)] with y hy
      have hy_pos : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg n) hy.1
      have hnot : ¬ ∃ m : ℕ, y = (m : ℝ) := fun ⟨m, hm⟩ ↦ by
        have hnm : n < m := Nat.cast_lt.1 (hm ▸ hy.1)
        have hm_lt : m < n + 1 := by exact_mod_cast (hm ▸ hy.2)
        omega
      rw [erratum1Fun_apply_of_pos_not_nat hy_pos hnot]; exact ha

/-- `0 ∈ funJelonekSet erratum1Fun`. -/
theorem zero_mem_funJelonekSet_erratum1Fun : (0 : ℝ) ∈ funJelonekSet erratum1Fun := by
  rw [mem_funJelonekSet_iff]
  refine ⟨fun k : ℕ ↦ -(k : ℝ), fun k ↦ ?_, tendsto_norm_neg_natCast, ?_⟩
  · rw [erratum1Fun_apply_of_nonpos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · have hval : ∀ k : ℕ, (erratum1Fun (-(k : ℝ))).toReal = 0 := fun k ↦ by
      rw [erratum1Fun_apply_of_nonpos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]; rfl
    simpa only [hval] using tendsto_const_nhds

/-- `(1 : ℝ) ∈ singularSubdiffAtInf erratum1Fun 0` (witnessed by `x_k = k + 1`,
`r_k = -1 / (k + 2)`). -/
theorem one_mem_singularSubdiffAtInf_erratum1Fun_zero :
    (1 : ℝ) ∈ singularSubdiffAtInf erratum1Fun 0 := by
  rw [mem_singularSubdiffAtInf_iff, mem_normalConeAtInf_iff]
  let xk : ℕ → ℝ := fun k ↦ (k : ℝ) + 1; let rk : ℕ → ℝ := fun k ↦ -(((k : ℝ) + 2)⁻¹)
  refine ⟨xk, rk, fun _ ↦ 1, fun _ ↦ 0, fun k ↦ ?_, ?_, ?_,
    tendsto_const_nhds, tendsto_const_nhds⟩
  · refine mem_prodFrechetNormalCone_real_of_nonpos ?_ (by norm_num : (0 : ℝ) < 1 / 2)
      fun x' r' hmem hx' _ ↦ ?_
    · rw [VariationalAnalysis.mem_epigraph_iff]
      have hx_eq : xk k = ((k + 1 : ℕ) : ℝ) := by dsimp [xk]; push_cast; ring
      rw [hx_eq, erratum1Fun_apply_nat (Nat.succ_pos k), EReal.coe_le_coe_iff]
      have hge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      dsimp [rk]; linarith [inv_le_one_of_one_le₀ hge]
    · rw [VariationalAnalysis.mem_epigraph_iff] at hmem
      have hk1 : (1 : ℝ) ≤ xk k := by dsimp [xk]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hx'_pos : 0 < x' := by linarith [(abs_lt.1 hx').1]
      have hx'_nat : ∃ m : ℕ, x' = (m : ℝ) := by
        by_contra hnot; rw [erratum1Fun_apply_of_pos_not_nat hx'_pos hnot] at hmem
        exact (not_le_of_gt (EReal.coe_lt_top r')) hmem
      rcases hx'_nat with ⟨m, rfl⟩
      have hm_eq : m = k + 1 := by
        have hlt1 : (k : ℝ) < (m : ℝ) := by dsimp [xk] at hx'; linarith [(abs_lt.1 hx').1]
        have hlt2 : (m : ℝ) < ((k + 2 : ℕ) : ℝ) := by
          dsimp [xk] at hx'; push_cast; linarith [(abs_lt.1 hx').2]
        have hm1 : k < m := Nat.cast_lt.1 hlt1
        have hm2 : m < k + 2 := Nat.cast_lt.1 hlt2
        omega
      have hx'_eq : (m : ℝ) = xk k := by dsimp [xk]; push_cast [hm_eq]; ring
      rw [hx'_eq, sub_self, mul_zero, zero_mul, add_zero]
  · have hnorm : ∀ k : ℕ, ‖xk k‖ = (k : ℝ) + 1 := fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [xk]; positivity)]
    simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · have heq : (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℝ) + 1)⁻¹) = rk := funext fun k ↦ by
      dsimp [rk]; push_cast; ring_nf
    simpa only [neg_zero] using ((tendsto_inv_nat_add_one.comp (tendsto_add_atTop_nat 1)).neg).congr
      fun k ↦ by change -(((k + 1 : ℕ) : ℝ) + 1)⁻¹ = rk k; exact congrFun heq k

private lemma erratum1Fun_eventually_lt_neg_one {xk : ℕ → ℝ}
    (hx_inf : Tendsto (fun k ↦ ‖xk k‖) atTop atTop)
    (hf_lim : Tendsto (fun k ↦ (erratum1Fun (xk k)).toReal) atTop (𝓝 0))
    (htop : ∀ k, erratum1Fun (xk k) ≠ ⊤) :
    ∀ᶠ k in atTop, xk k < -1 ∧ erratum1Fun (xk k) = 0 := by
  filter_upwards [hx_inf.eventually (eventually_gt_atTop (1 : ℝ)),
    hf_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with k hx_gt hf_lt
  rw [Real.norm_eq_abs] at hx_gt; rw [Real.dist_eq, sub_zero] at hf_lt
  have hx_le : xk k ≤ 0 := by
    by_contra hnot; have hx_pos : 0 < xk k := not_le.1 hnot
    by_cases hnat : ∃ m : ℕ, xk k = (m : ℝ)
    · rcases hnat with ⟨m, hm⟩
      rw [hm, erratum1Fun_apply_nat (Nat.cast_pos.1 (hm ▸ hx_pos)), EReal.toReal_coe] at hf_lt
      norm_num at hf_lt
    · exact htop k (erratum1Fun_apply_of_pos_not_nat hx_pos hnat)
  have hx0 : xk k < 0 := lt_of_le_of_ne hx_le fun h0 ↦ by rw [h0, abs_zero] at hx_gt; linarith
  exact ⟨by linarith [abs_of_neg hx0], erratum1Fun_apply_of_nonpos hx_le⟩

/-- **Erratum 3 (refutation of Proposition 3.11)**: `(1, 0)` is NOT a limit of Fréchet normals
to `epigraph erratum1Fun` along points `(x_k, (erratum1Fun x_k).toReal)` with `‖x_k‖ → ∞` and
`(erratum1Fun x_k).toReal → 0`. -/
theorem not_exists_epigraph_graphLimit_erratum1Fun :
    ¬ ∃ (xk uk sk : ℕ → ℝ),
      (∀ k, (uk k, sk k) ∈ prodFrechetNormalCone (VariationalAnalysis.epigraph erratum1Fun)
        (xk k, (erratum1Fun (xk k)).toReal)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto (fun k ↦ (erratum1Fun (xk k)).toReal) atTop (𝓝 0) ∧
      Tendsto uk atTop (𝓝 1) ∧ Tendsto sk atTop (𝓝 0) := by
  rintro ⟨xk, uk, sk, hmem, hx_inf, hf_lim, hu_lim, _⟩
  have hne_top : ∀ k, erratum1Fun (xk k) ≠ ⊤ := fun k htop ↦ by
    have hepi := VariationalAnalysis.mem_epigraph_iff.1
      (mem_prodFrechetNormalCone_iff_exists_pos.1 (hmem k)).1
    rw [htop] at hepi; exact (not_le_of_gt (EReal.coe_lt_top _)) hepi
  have hev : ∀ᶠ k in atTop, uk k = 0 := by
    filter_upwards [erratum1Fun_eventually_lt_neg_one hx_inf hf_lim hne_top] with k ⟨hx_neg, hfx0⟩
    have h0 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone (hmem k)
      (1 : ℝ) (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2) fun t _ ht0 ↦ by
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero,
          VariationalAnalysis.mem_epigraph_iff, hfx0, EReal.toReal_zero, EReal.coe_zero]
        exact ⟨by rw [erratum1Fun_apply_of_nonpos (by linarith)],
          by rw [erratum1Fun_apply_of_nonpos (by linarith)]⟩
    simpa [RCLike.inner_apply', RCLike.conj_to_real] using h0
  exact one_ne_zero (tendsto_nhds_unique hu_lim
    (tendsto_const_nhds.congr' (hev.mono fun _ ↦ Eq.symm)))

/-- **Erratum 3 (refutation of Proposition 3.12(ii))**: `1` is NOT a limit of `r_k ∂f(x_k)`
along `‖x_k‖ → ∞`, `f(x_k) → 0`, `r_k ↘ 0` for `f = erratum1Fun`. -/
theorem not_exists_smul_limitingSubdiff_erratum1Fun :
    ¬ ∃ (xk uk rk : ℕ → ℝ),
      (∀ k, 0 < rk k) ∧ Tendsto rk atTop (𝓝 0) ∧
      (∀ k, uk k ∈ VariationalAnalysis.innerLimitingSubdiff erratum1Fun (xk k)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto (fun k ↦ (erratum1Fun (xk k)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ rk k • uk k) atTop (𝓝 1) := by
  rintro ⟨xk, uk, rk, _, _, huk, hx_inf, hf_lim, hru_lim⟩
  have hev : ∀ᶠ k in atTop, rk k • uk k = 0 := by
    filter_upwards [erratum1Fun_eventually_lt_neg_one hx_inf hf_lim
      fun k ↦ VariationalAnalysis.ne_top_of_mem_limitingSubdiff (huk k)] with k ⟨hx_neg, _⟩
    have heq : erratum1Fun =ᶠ[𝓝 (xk k)] fun _ : ℝ ↦ ((0 : ℝ) : EReal) := by
      filter_upwards [Iio_mem_nhds (by linarith : xk k < 0)] with z hz
      exact erratum1Fun_apply_of_nonpos hz.le
    have hsub : VariationalAnalysis.innerLimitingSubdiff erratum1Fun (xk k) = {(0 : ℝ)} := by
      rw [VariationalAnalysis.innerLimitingSubdiff_congr_nhds heq]
      exact innerLimitingSubdiff_coe_real_eq_singleton
        contDiff_const.contDiffAt (hasDerivAt_const (xk k) (0 : ℝ))
    have huk0 : uk k = 0 := by have h := huk k; rwa [hsub, mem_singleton_iff] at h
    simp [huk0]
  exact one_ne_zero (tendsto_nhds_unique hru_lim
    (tendsto_const_nhds.congr' (hev.mono fun _ ↦ Eq.symm)))

/-- **Erratum 3 (refutation of Proposition 3.14(ii))**: `1 ∉ D*(funGraphMap erratum1Fun)(∞, 0)(0)`
despite `1 ∈ ∂^∞ erratum1Fun(∞, 0)`. -/
theorem one_notMem_coderivativeAtInf_funGraphMap_erratum1Fun :
    (1 : ℝ) ∉ coderivativeAtInf (funGraphMap erratum1Fun) 0 0 := by
  rw [mem_coderivativeAtInf_iff, neg_zero, mem_normalConeAtInf_iff]
  rintro ⟨xk, yk, uk, _, hmem, hx_inf, hy_lim, hu_lim, _⟩
  have hfx : ∀ k, erratum1Fun (xk k) = (yk k : EReal) := fun k ↦
    mem_funGraphMap_iff.1 (SetValuedMap.mem_graph_iff.1
      (mem_prodFrechetNormalCone_iff_exists_pos.1 (hmem k)).1)
  have hf_lim : Tendsto (fun k ↦ (erratum1Fun (xk k)).toReal) atTop (𝓝 0) :=
    hy_lim.congr fun k ↦ by rw [hfx k, EReal.toReal_coe]
  have hev : ∀ᶠ k in atTop, uk k = 0 := by
    filter_upwards [erratum1Fun_eventually_lt_neg_one hx_inf hf_lim
      fun k ↦ hfx k ▸ EReal.coe_ne_top _] with k ⟨hx_neg, hfx0⟩
    have hy0 : yk k = 0 := by
      have hk := hfx k; rw [hfx0] at hk; exact EReal.coe_eq_zero.1 hk.symm
    have h0 := inner_add_inner_eq_zero_of_mem_prodFrechetNormalCone (hmem k)
      (1 : ℝ) (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2) fun t _ ht0 ↦ by
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero,
          SetValuedMap.mem_graph_iff, mem_funGraphMap_iff, hy0, EReal.coe_zero]
        exact ⟨erratum1Fun_apply_of_nonpos (by linarith),
          erratum1Fun_apply_of_nonpos (by linarith)⟩
    simpa [RCLike.inner_apply', RCLike.conj_to_real] using h0
  exact one_ne_zero (tendsto_nhds_unique hu_lim
    (tendsto_const_nhds.congr' (hev.mono fun _ ↦ Eq.symm)))

/-- Ball-restricted Gerstewitz functional from `main.tex:1204` (`Erratum 7`). -/
noncomputable def phiBall (K : Set ℝ) (e y : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Metric.closedBall (0 : ℝ) 1 ∧ t • e - y ∈ K}

theorem phiBall_def (K : Set ℝ) (e y : ℝ) :
    phiBall K e y = sInf {t : ℝ | t ∈ Metric.closedBall (0 : ℝ) 1 ∧ t • e - y ∈ K} := by rfl

@[simp]
theorem phiBall_apply (K : Set ℝ) (e y : ℝ) :
    phiBall K e y = sInf {t : ℝ | t ∈ Metric.closedBall (0 : ℝ) 1 ∧ t • e - y ∈ K} := by rfl

/-- The ordering cone `[0, +∞) ⊆ ℝ` satisfies `IsPointedClosedConvexCone` and `1 ∈ interior`. -/
theorem isPointedClosedConvexCone_Ici_zero :
    IsPointedClosedConvexCone (Set.Ici (0 : ℝ)) ∧ (1 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by
  refine ⟨isPointedClosedConvexCone_iff.2 ⟨?_, isClosed_Ici, convex_Ici 0,
    ⟨1, by rw [interior_Ici, mem_Ioi]; exact one_pos⟩,
    fun y hy t ht ↦ mul_nonneg ht hy, fun y hy hneg ↦ le_antisymm (neg_nonneg.1 hneg) hy⟩,
    by rw [interior_Ici, mem_Ioi]; exact one_pos⟩
  intro h; have : (-1 : ℝ) ∈ Set.Ici (0 : ℝ) := by rw [h]; trivial
  norm_num at this

/-- **Erratum 7 (`main.tex:1204`)**: For `K = [0, +∞)` and `e = 1`, the feasible set at `y > 1`
(in particular `y = 2`) is empty. -/
theorem phiBall_Ici_zero_one_empty_of_one_lt {y : ℝ} (hy : 1 < y) :
    {t : ℝ | t ∈ Metric.closedBall (0 : ℝ) 1 ∧ t • (1 : ℝ) - y ∈ Set.Ici (0 : ℝ)} = ∅ := by
  ext t
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, smul_eq_mul,
    mul_one, mem_Ici, sub_nonneg, mem_empty_iff_false, iff_false, not_and, not_le]
  intro ht; linarith [(abs_le.1 ht).2]

theorem phiBall_Ici_zero_one_two : phiBall (Set.Ici (0 : ℝ)) 1 2 = 0 := by
  rw [phiBall_apply, phiBall_Ici_zero_one_empty_of_one_lt one_lt_two, Real.sInf_empty]

theorem phiBall_Ici_zero_one_one : phiBall (Set.Ici (0 : ℝ)) 1 1 = 1 := by
  have hset : {t : ℝ | t ∈ Metric.closedBall (0 : ℝ) 1 ∧ t • (1 : ℝ) - 1 ∈ Set.Ici (0 : ℝ)} =
      {(1 : ℝ)} := by
    ext t
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, smul_eq_mul,
      mul_one, mem_Ici, sub_nonneg, mem_singleton_iff]
    exact ⟨fun ⟨ht, h1⟩ ↦ le_antisymm (abs_le.1 ht).2 h1,
      fun h ↦ by subst h; exact ⟨by norm_num, le_rfl⟩⟩
  rw [phiBall_apply, hset, csInf_singleton]

theorem phiBall_Ici_zero_one_eq_neg_one_of_le {y : ℝ} (hy : y ≤ -1) :
    phiBall (Set.Ici (0 : ℝ)) 1 y = -1 := by
  have hset : {t : ℝ | t ∈ Metric.closedBall (0 : ℝ) 1 ∧ t • (1 : ℝ) - y ∈ Set.Ici (0 : ℝ)} =
      Set.Icc (-1 : ℝ) 1 := by
    ext t
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, smul_eq_mul,
      mul_one, mem_Ici, sub_nonneg, mem_Icc, abs_le]
    exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ht ↦ ⟨ht, by linarith [ht.1]⟩⟩
  rw [phiBall_apply, hset, csInf_Icc (by norm_num)]

theorem phiBall_Ici_zero_one_neg_two : phiBall (Set.Ici (0 : ℝ)) 1 (-2) = -1 :=
  phiBall_Ici_zero_one_eq_neg_one_of_le (by norm_num)

/-- **Erratum 7**: `phiBall (Set.Ici 0) 1` is discontinuous at `y = 1` and hence not Lipschitz. -/
theorem not_lipschitz_phiBall_Ici_zero_one :
    ¬ ∃ L : NNReal, LipschitzWith L (phiBall (Set.Ici (0 : ℝ)) 1) := by
  rintro ⟨L, hLip⟩
  have hlim : Tendsto (fun k : ℕ ↦ phiBall (Set.Ici (0 : ℝ)) 1 (1 + ((k : ℝ) + 1)⁻¹))
      atTop (𝓝 (phiBall (Set.Ici (0 : ℝ)) 1 1)) :=
    (hLip.continuous.tendsto 1).comp
      (by simpa only [add_zero] using tendsto_const_nhds.add tendsto_inv_nat_add_one)
  have hconst : ∀ k : ℕ, phiBall (Set.Ici (0 : ℝ)) 1 (1 + ((k : ℝ) + 1)⁻¹) = 0 := fun k ↦ by
    rw [phiBall_apply, phiBall_Ici_zero_one_empty_of_one_lt (lt_add_of_pos_right 1 (by positivity)),
      Real.sInf_empty]
  have h01 : (0 : ℝ) = 1 := by
    rw [← phiBall_Ici_zero_one_one]
    exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)
  norm_num at h01

/-- **Erratum 7**: Near `y = -2`, `phiBall (Set.Ici 0) 1` is constantly `-1`, so
`∂φ(-2) = {0}`. -/
theorem innerLimitingSubdiff_phiBall_Ici_zero_one_neg_two :
    VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (phiBall (Set.Ici (0 : ℝ)) 1 z : EReal)) (-2) = {(0 : ℝ)} := by
  have heq : (fun _ : ℝ ↦ (-1 : ℝ)) =ᶠ[𝓝 (-2 : ℝ)] phiBall (Set.Ici (0 : ℝ)) 1 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-2 : ℝ) < -1)] with y hy
    exact (phiBall_Ici_zero_one_eq_neg_one_of_le hy.le).symm
  exact innerLimitingSubdiff_coe_real_eq_singleton
    (contDiff_const.contDiffAt.congr_of_eventuallyEq heq.symm)
    ((hasDerivAt_const (-2 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq heq.symm)

/-- **Erratum 7**: Lemma 5.3(ii) fails for `phiBall` at `y = -2`: `0 ∈ ∂φ(-2)` yet `⟪0, 1⟫ ≠ 1`
and `⟪0, -2⟫ ≠ φ(-2)`. -/
theorem phiBall_subdiff_formula_fails_at_neg_two :
    VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ (phiBall (Set.Ici (0 : ℝ)) 1 z : EReal)) (-2) ≠
      {cStar ∈ posPolarCone (Set.Ici (0 : ℝ)) |
        ⟪cStar, (1 : ℝ)⟫_ℝ = 1 ∧ ⟪cStar, (-2 : ℝ)⟫_ℝ = phiBall (Set.Ici (0 : ℝ)) 1 (-2)} := by
  intro h
  have h0 : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (phiBall (Set.Ici (0 : ℝ)) 1 z : EReal)) (-2) := by
    rw [innerLimitingSubdiff_phiBall_Ici_zero_one_neg_two, mem_singleton_iff]
  rw [h, mem_ofPred_eq] at h0
  have he1 : ⟪(0 : ℝ), (1 : ℝ)⟫_ℝ = 1 := h0.2.1
  rw [inner_zero_left] at he1; norm_num at he1

end Errata37

/-! ### 4. Erratum 1 & Erratum 6 Counterexamples (`README.md#formalization-notes` Items 1 and 6) -/

section ErrataLocalClosedAndModulus

/-- **Erratum 1 (`main.tex:319–321`)**: The open set `ℝ × (0, +∞)`, which is NOT locally
closed at `(∞, 0)` even though the literal `main.tex:320` set `{ (x, y) | R ≤ ‖x‖ ∧ y ∈ V }`
omitting `Ω ∩` is closed for closed `V`. -/
def erratumLocalClosedSet : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)

theorem erratumLocalClosedSet_def :
    erratumLocalClosedSet = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by rfl

@[simp]
theorem mem_erratumLocalClosedSet_iff {p : ℝ × ℝ} :
    p ∈ erratumLocalClosedSet ↔ 0 < p.2 := by
  simp [erratumLocalClosedSet]

/-- Literal `main.tex:320` condition without `Ω ∩` holds trivially for closed neighborhoods. -/
theorem erratumLocalClosed_literal_closed :
    IsClosed {p : ℝ × ℝ | (1 : ℝ) ≤ ‖p.1‖ ∧ p.2 ∈ Metric.closedBall (0 : ℝ) 1} :=
  (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
    (Metric.isClosed_closedBall.preimage continuous_snd)

/-- `erratumLocalClosedSet` fails the intended `Ω ∩`-local-closedness definition at `(∞, 0)`. -/
theorem not_isLocallyClosedAtInf_erratumLocalClosedSet :
    ¬ IsLocallyClosedAtInf erratumLocalClosedSet (0 : ℝ) := by
  rw [isLocallyClosedAtInf_iff]
  rintro ⟨R, V, hR, hV, hcl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  let N : ℕ := Nat.floor (δ⁻¹)
  let pk : ℕ → ℝ × ℝ := fun k ↦ (R + 1, (((k + N : ℕ) : ℝ) + 1)⁻¹)
  have hpk_mem : ∀ k : ℕ,
      pk k ∈ erratumLocalClosedSet ∩ ({x : ℝ | R ≤ ‖x‖} ×ˢ V) := fun k ↦ by
    have hpos : (0 : ℝ) < (((k + N : ℕ) : ℝ) + 1)⁻¹ := by positivity
    have hlt : (((k + N : ℕ) : ℝ) + 1)⁻¹ < δ := by
      have hN : δ⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one (δ⁻¹)
      have hle : (N : ℝ) + 1 ≤ ((k + N : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.le_add_left N k)
      exact inv_lt_of_inv_lt₀ hδ (hN.trans_le hle)
    refine ⟨⟨mem_univ _, hpos⟩, ?_, ?_⟩
    · rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R + 1)]
      linarith
    · refine hball ?_
      dsimp only [pk]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
      exact hlt
  have hlim : Tendsto pk atTop (𝓝 (R + 1, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_inv_nat_add_one.comp (tendsto_add_atTop_nat N))
  have hmem0 := (hcl.mem_of_tendsto hlim (.of_forall hpk_mem)).1
  rw [mem_erratumLocalClosedSet_iff] at hmem0
  exact lt_irrefl (0 : ℝ) hmem0

/-- **Erratum 6 (`main.tex:938–963, 1008–1021, 1117–1119`)**: Constant zero multifunction
`F(x) = {0}` on `ℝ`, refuting shared-modulus `(i) ⇒ (ii)` in Proposition 4.3 and `‖u‖ ≤ ℓ` /
`(ii) ⇒ (iii)` in Theorem 4.5 when `ℓ = 1 / 2 < 1`. -/
def constZeroMap : ℝ → Set ℝ := fun _ ↦ {0}

theorem constZeroMap_def : constZeroMap = fun _ ↦ {0} := by rfl

@[simp]
theorem constZeroMap_apply (x : ℝ) : constZeroMap x = {0} := by rfl

/-- `graph constZeroMap` is closed in `ℝ × ℝ`. -/
theorem isClosed_graph_constZeroMap : IsClosed (SetValuedMap.graph constZeroMap) := by
  have heq : SetValuedMap.graph constZeroMap = {p : ℝ × ℝ | p.2 = 0} := by
    ext ⟨x, y⟩; simp [SetValuedMap.mem_graph_iff]
  rw [heq]; exact isClosed_eq continuous_snd continuous_const

/-- `0 ∈ jelonekSet constZeroMap`. -/
theorem zero_mem_jelonekSet_constZeroMap : (0 : ℝ) ∈ jelonekSet constZeroMap :=
  mem_jelonekSet_iff.2 ⟨fun k : ℕ ↦ (k : ℝ), fun _ ↦ 0, fun _ ↦ rfl,
    tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop, tendsto_const_nhds⟩

/-- `constZeroMap` satisfies Proposition 4.3`(i)` and Theorem 4.5`(ii)` with `R = 1`, `ℓ = 1 / 2`,
and `V = Set.univ`. -/
theorem constZeroMap_satisfies_thm45_ii_with_half :
    ∃ (R : ℝ) (V : Set ℝ), 0 < R ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      IsOpen (SetValuedMap.image (SetValuedMap.inv constZeroMap) V ∩ {x | R < ‖x‖}) ∧
      ∀ x ∈ SetValuedMap.image (SetValuedMap.inv constZeroMap) V ∩ {x | R < ‖x‖},
      ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv constZeroMap) V ∩ {x | R < ‖x‖},
        (constZeroMap x ∩ V) ⊆ constZeroMap x' + closedBall 0 ((1 / 2 : ℝ) * ‖x - x'‖) := by
  refine ⟨1, Set.univ, one_pos, isOpen_univ, mem_univ 0, ?_, ?_⟩
  · have heq : SetValuedMap.image (SetValuedMap.inv constZeroMap) Set.univ ∩ {x : ℝ | 1 < ‖x‖} =
        {x : ℝ | 1 < ‖x‖} := by
      ext x
      simp [SetValuedMap.mem_image_iff, SetValuedMap.mem_inv_iff]
    rw [heq]; exact isOpen_lt continuous_const continuous_norm
  · intro x _ x' _ y ⟨hy, _⟩
    rw [constZeroMap_apply, mem_singleton_iff] at hy
    subst hy
    refine Set.mem_add.2 ⟨0, rfl, 0, Metric.mem_closedBall.2 ?_, by ring⟩
    rw [dist_zero_right, norm_zero]
    positivity

/-- **Erratum 6 (`main.tex:938–963`)**: `constZeroMap` fails Proposition 4.3`(ii)` with modulus
`ℓ = 1 / 2` despite satisfying Proposition 4.3`(i)` with `ℓ = 1 / 2`. -/
theorem not_prop43_ii_constZeroMap_with_half :
    ¬ ∃ (R : ℝ) (V : Set ℝ), 0 < R ∧ V ∈ 𝓝 (0 : ℝ) ∧
      ∀ x ∈ SetValuedMap.image (SetValuedMap.inv constZeroMap) V ∩ {x | R < ‖x‖},
      ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv constZeroMap) V ∩ {x | R < ‖x‖},
      ∀ y ∈ V, ∀ y' ∈ V,
        |setDistFun constZeroMap (x, y) - setDistFun constZeroMap (x', y')| ≤
          (1 / 2 : ℝ) * (‖x - x'‖ + ‖y - y'‖) := by
  rintro ⟨R, V, hR, hV, hLip⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hx_mem : R + 1 ∈ SetValuedMap.image (SetValuedMap.inv constZeroMap) V ∩ {x | R < ‖x‖} := by
    refine ⟨SetValuedMap.mem_image_iff.2 ⟨0, mem_of_mem_nhds hV, rfl⟩, ?_⟩
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R + 1)]
    linarith
  have hy_mem : δ / 2 ∈ V := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have h1 := hLip (R + 1) hx_mem (R + 1) hx_mem (δ / 2) hy_mem 0 (mem_of_mem_nhds hV)
  simp only [setDistFun_apply, constZeroMap_apply, Metric.infDist_singleton, dist_zero_right,
    norm_zero, Real.norm_eq_abs, sub_self, sub_zero, zero_add] at h1
  rw [abs_of_pos (half_pos hδ), abs_of_pos (half_pos hδ)] at h1
  linarith

private lemma withLp2_norm_fst_le_self (q : WithLp 2 (ℝ × ℝ)) : |q.fst| ≤ ‖q‖ := by
  have hsq : ‖q‖ ^ 2 = |q.fst| ^ 2 + |q.snd| ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg |q.snd|, abs_nonneg q.fst, norm_nonneg q]

/-- **Erratum 6 (`main.tex:1018–1021`)**: `(0, 1) ∈ distSubdiffLim constZeroMap 0` has norm `1`,
refuting `‖u‖ ≤ ℓ` with Theorem 4.5`(ii)`'s modulus `ℓ = 1 / 2`. -/
theorem e1_mem_distSubdiffLim_constZeroMap :
    WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) ∈ distSubdiffLim constZeroMap 0 := by
  refine mem_distSubdiffLim_iff.2
    ⟨fun k : ℕ ↦ (k : ℝ) + 1, fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)),
      fun _ ↦ rfl, fun k ↦ VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
        (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.2 ?_), ?_,
      tendsto_const_nhds, tendsto_const_nhds⟩
  · refine ⟨setDistEReal_ne_bot _ _, ?_, fun ε hε ↦ ⟨1, one_pos, fun q hq ↦ ?_⟩⟩
    · rw [setDistEReal_eq_zero_of_mem (rfl : (0 : ℝ) ∈ constZeroMap _)]
      exact EReal.zero_ne_top
    · dsimp only
      rw [setDistEReal_eq_zero_of_mem (rfl : (0 : ℝ) ∈ constZeroMap _), EReal.toReal_zero,
        zero_add, setDistEReal_of_nonempty ⟨0, rfl⟩, setDistFun_apply, constZeroMap_apply,
        Metric.infDist_singleton, Real.dist_eq, sub_zero, EReal.coe_le_coe_iff]
      have hinner : ⟪WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)), q - WithLp.toLp 2 ((k : ℝ) + 1, 0)⟫_ℝ =
          q.snd := by
        simp only [WithLp.prod_inner_apply, RCLike.inner_apply', RCLike.conj_to_real]
        change (0 : ℝ) * (q.fst - ((k : ℝ) + 1)) + 1 * (q.snd - 0) = q.snd
        ring
      rw [hinner]
      have hge : q.snd ≤ |q.1.2| := le_abs_self q.1.2
      linarith [mul_nonneg hε.le (norm_nonneg (q - WithLp.toLp 2 ((k : ℝ) + 1, 0)))]
  · have hnorm : ∀ k : ℕ, ‖(k : ℝ) + 1‖ = (k : ℝ) + 1 := fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem norm_e1_gt_half : (1 / 2 : ℝ) < ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ := by
  have hsq : ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))]

/-- **Erratum 6 (`main.tex:1008–1021, 1117–1119, 1131`)**: `F(x) = {sin x}` on `ℝ`, refuting
`(ii) ⇒ (iii)` and `‖u‖ ≤ ℓ` with the same modulus `ℓ = 1 ≥ 1`. -/
noncomputable def sinMap : ℝ → Set ℝ := fun x ↦ {Real.sin x}

theorem sinMap_def : sinMap = fun x ↦ {Real.sin x} := by rfl

@[simp]
theorem sinMap_apply (x : ℝ) : sinMap x = {Real.sin x} := by rfl

/-- `graph sinMap` is closed in `ℝ × ℝ`. -/
theorem isClosed_graph_sinMap : IsClosed (SetValuedMap.graph sinMap) := by
  have heq : SetValuedMap.graph sinMap = {p : ℝ × ℝ | p.2 = Real.sin p.1} := by
    ext ⟨x, y⟩; simp [SetValuedMap.mem_graph_iff]
  rw [heq]; exact isClosed_eq continuous_snd (Real.continuous_sin.comp continuous_fst)

/-- `0 ∈ jelonekSet sinMap` (via `x_k = 2πk`). -/
theorem zero_mem_jelonekSet_sinMap : (0 : ℝ) ∈ jelonekSet sinMap := by
  refine mem_jelonekSet_iff.2 ⟨fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi), fun _ ↦ 0, fun k ↦ ?_,
    tendsto_norm_atTop_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < 2 * Real.pi)),
    tendsto_const_nhds⟩
  dsimp only
  rw [sinMap_apply, mem_singleton_iff,
    show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_zero]

/-- `sinMap` satisfies Proposition 4.3`(i)`, Proposition 4.3`(ii)`, and Theorem 4.5`(ii)` with
`R = 1`, `ℓ = 1`, and `V = Set.univ`. -/
theorem sinMap_satisfies_prop43_and_thm45_ii_with_one :
    (∀ x x' : ℝ, (sinMap x ∩ Set.univ) ⊆ sinMap x' + closedBall 0 (1 * ‖x - x'‖)) ∧
    (IsOpen (SetValuedMap.image (SetValuedMap.inv sinMap) Set.univ ∩ {x : ℝ | 1 < ‖x‖})) ∧
    (∀ x x' y y' : ℝ,
      |setDistFun sinMap (x, y) - setDistFun sinMap (x', y')| ≤ 1 * (‖x - x'‖ + ‖y - y'‖)) := by
  refine ⟨fun x x' y ⟨hy, _⟩ ↦ ?_, ?_, fun x x' y y' ↦ ?_⟩
  · rw [sinMap_apply, mem_singleton_iff] at hy
    subst hy
    refine Set.mem_add.2 ⟨Real.sin x', rfl, Real.sin x - Real.sin x', Metric.mem_closedBall.2 ?_,
      by ring⟩
    rw [dist_zero_right, Real.norm_eq_abs, one_mul, Real.norm_eq_abs]
    exact Real.abs_sin_sub_sin_le x x'
  · have heq : SetValuedMap.image (SetValuedMap.inv sinMap) Set.univ ∩ {x : ℝ | 1 < ‖x‖} =
        {x : ℝ | 1 < ‖x‖} := by
      ext x
      simp [SetValuedMap.mem_image_iff, SetValuedMap.mem_inv_iff]
    rw [heq]; exact isOpen_lt continuous_const continuous_norm
  · simp only [setDistFun_apply, sinMap_apply, Metric.infDist_singleton, Real.dist_eq, one_mul,
      Real.norm_eq_abs]
    have htri1 := abs_sub_abs_le_abs_sub (y - Real.sin x) (y' - Real.sin x')
    have htri2 := abs_sub_abs_le_abs_sub (y' - Real.sin x') (y - Real.sin x)
    have hsin : |(y - Real.sin x) - (y' - Real.sin x')| ≤ |x - x'| + |y - y'| := by
      rw [show (y - Real.sin x) - (y' - Real.sin x') = (y - y') - (Real.sin x - Real.sin x') by
        ring]
      exact (abs_sub _ _).trans (by linarith [Real.abs_sin_sub_sin_le x x'])
    rw [abs_sub_comm (y' - Real.sin x') (y - Real.sin x)] at htri2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- `(-1, 1) ∈ distSubdiffLim sinMap 0`. -/
theorem neg_one_one_mem_distSubdiffLim_sinMap :
    WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)) ∈ distSubdiffLim sinMap 0 := by
  let xk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * (2 * Real.pi)
  refine mem_distSubdiffLim_iff.2 ⟨xk, fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)),
    fun k ↦ ?_, fun k ↦ VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.2 ?_), ?_,
    tendsto_const_nhds, tendsto_const_nhds⟩
  · change 0 ∈ sinMap (xk k)
    rw [sinMap_apply, mem_singleton_iff, show xk k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      dsimp [xk]; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · have hmemk : (0 : ℝ) ∈ sinMap (xk k) := by
      rw [sinMap_apply, mem_singleton_iff, show xk k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        dsimp [xk]; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    refine ⟨setDistEReal_ne_bot _ _, by
      rw [setDistEReal_eq_zero_of_mem hmemk]; exact EReal.zero_ne_top, fun ε hε ↦ ?_⟩
    have hder := Metric.tendsto_nhds.1
      (hasDerivAt_iff_tendsto.1 (Real.hasDerivAt_sin (xk k))) ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hder
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    dsimp only at hq ⊢
    rw [setDistEReal_eq_zero_of_mem hmemk, EReal.toReal_zero, zero_add,
      setDistEReal_of_nonempty ⟨Real.sin q.fst, rfl⟩, setDistFun_apply, sinMap_apply,
      Metric.infDist_singleton, Real.dist_eq, EReal.coe_le_coe_iff]
    have hx_lt : |q.fst - xk k| < δ := by
      have h1 := withLp2_norm_fst_le_self (q - WithLp.toLp 2 (xk k, 0))
      change |q.fst - xk k| ≤ ‖q - WithLp.toLp 2 (xk k, 0)‖ at h1
      exact h1.trans_lt hq
    have hsin_k : Real.sin (xk k) = 0 := by
      rw [show xk k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [xk]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hcos_k : Real.cos (xk k) = 1 := by
      rw [show xk k = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [xk]; push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    have hbd : |Real.sin q.fst - (q.fst - xk k)| ≤ ε * ‖q - WithLp.toLp 2 (xk k, 0)‖ := by
      have hqx : dist q.fst (xk k) < δ := by rwa [Real.dist_eq]
      have hd : dist (‖q.fst - xk k‖⁻¹ *
          ‖Real.sin q.fst - Real.sin (xk k) - (q.fst - xk k) • Real.cos (xk k)‖) 0 < ε :=
        hball hqx
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity), hsin_k, hcos_k,
        sub_zero, smul_eq_mul, mul_one] at hd
      by_cases h0 : q.fst - xk k = 0
      · have heq : q.fst = xk k := sub_eq_zero.1 h0
        rw [h0, sub_zero, heq, hsin_k, abs_zero]
        exact mul_nonneg hε.le (norm_nonneg _)
      · have hpos : 0 < |q.fst - xk k| := abs_pos.2 h0
        have hlt' : |q.fst - xk k|⁻¹ * |Real.sin q.fst - (q.fst - xk k)| < ε := by
          simpa [Real.norm_eq_abs] using hd
        have hmul : |Real.sin q.fst - (q.fst - xk k)| ≤ ε * |q.fst - xk k| := by
          calc |Real.sin q.fst - (q.fst - xk k)|
              = |q.fst - xk k| * (|q.fst - xk k|⁻¹ * |Real.sin q.fst - (q.fst - xk k)|) := by
                field_simp [hpos.ne']
            _ ≤ |q.fst - xk k| * ε := mul_le_mul_of_nonneg_left hlt'.le hpos.le
            _ = ε * |q.fst - xk k| := mul_comm _ _
        exact hmul.trans (mul_le_mul_of_nonneg_left
          (withLp2_norm_fst_le_self (q - WithLp.toLp 2 (xk k, 0))) hε.le)
    have hinner : ⟪WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)), q - WithLp.toLp 2 (xk k, 0)⟫_ℝ =
        -(q.fst - xk k) + q.snd := by
      simp only [WithLp.prod_inner_apply, RCLike.inner_apply', RCLike.conj_to_real]
      change (-1 : ℝ) * (q.fst - xk k) + 1 * (q.snd - 0) = -(q.fst - xk k) + q.snd
      ring
    rw [hinner]
    change -(q.fst - xk k) + q.snd - ε * ‖q - WithLp.toLp 2 (xk k, 0)‖ ≤
      |q.snd - Real.sin q.fst|
    linarith [le_abs_self (q.snd - Real.sin q.fst), le_abs_self (Real.sin q.fst - (q.fst - xk k))]
  · exact tendsto_norm_atTop_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
        (by positivity : (0 : ℝ) < 2 * Real.pi))

/-- `‖(-1, 1)‖ = √2 > 1` in `WithLp 2 (ℝ × ℝ)`. -/
theorem norm_neg_one_one_gt_one : (1 : ℝ) < ‖WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ))‖ := by
  have hsq : ‖WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ))‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)))]

/-- **Erratum 6 (`main.tex:1117–1119`)**: `sinMap` does NOT satisfy Theorem 4.5`(iii)` with
modulus `ℓ = 1` despite satisfying Proposition 4.3`(i)–(ii)` and Theorem 4.5`(ii)` with `ℓ = 1`. -/
theorem sinMap_not_thm45_iii_with_one :
    ¬ ∃ (R : ℝ) (V : Set ℝ), 0 < R ∧ V ∈ 𝓝 (0 : ℝ) ∧
      ∀ a b : ℝ, (a, b) ∈ SetValuedMap.graph sinMap → R < ‖a‖ → b ∈ V →
        (∀ᶠ x in 𝓝 a, (sinMap x).Nonempty) ∧
          ∃ W ∈ 𝓝 (WithLp.toLp 2 (a, b)),
            LipschitzOnWith (Real.toNNReal 1)
              (fun p : WithLp 2 (ℝ × ℝ) ↦ setDistFun sinMap (WithLp.ofLp p)) W := by
  rintro ⟨R, V, _, hV, hcond⟩
  have hle := norm_le_of_mem_distSubdiffLim zero_le_one hV hcond
    (WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ))) neg_one_one_mem_distSubdiffLim_sinMap
  linarith [norm_neg_one_one_gt_one]

end ErrataLocalClosedAndModulus

end Papers.arxiv_2311_18370
