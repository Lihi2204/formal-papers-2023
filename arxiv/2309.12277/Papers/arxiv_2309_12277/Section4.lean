module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some generalizations of
   Hadamard's inversion theorem beyond differentiability", arXiv:2309.12277v1,
   https://arxiv.org/abs/2309.12277v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Papers.arxiv_2309_12277.Defs

import Papers.arxiv_2309_12277.CoderivativeRegularity
import Papers.arxiv_2309_12277.Section2A
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Global Invertibility via Regular Coderivatives (Section 4)

Formalization of Section 4 (`Pall2.tex:1522-1661`) of Amos Uderzo, *"On some generalizations of
Hadamard's inversion theorem beyond differentiability"* (`arXiv:2309.12277`, `Pall2.tex`):

1. **Coderivative and normal cone bridges (`Pall2.tex:1535-1567`)**: single-valued differentiable
   regular coderivative formula (`[Mord06, Thm. 1.38]`) and locally Lipschitz scalarized
   representation (`[Mord18, Ex. 1.70(ii)]`).
2. **Local hypomonotonicity (`def:lochypmonot`, `Pall2.tex:1573-1590`)**: structural implications
   from global hypomonotonicity, local monotonicity, and local Lipschitz continuity to
   `isLocallySquaredHypomonotoneAt`, comparison with literal `isLocallyLinearHypomonotoneAt`,
   single-valued separation via $x \mapsto -\mathrm{sgn}(x)\sqrt{|x|}$, and a closed-graph
   set-valued counterexample refuting `[Mord18, Cor. 5.15]` under literal linear local
   hypomonotonicity.
3. **Regular-coderivative global inversion (`in:Rcoderposcon`, `Pall2.tex:1597-1639`)**: literal
   disproof of the inverse Lipschitz constant $\widehat{\alpha}$ in `(tt)` via $x \mapsto x / 2$,
   and a direct proof under standard Lean axioms of strong regularity (`[Mord18, Cor. 5.15]`) and
   global invertibility with sharp inverse Lipschitz constant $\widehat{\alpha}^{-1}$.
4. **Point-based basic-subdifferential criterion (`Pall2.tex:1641-1661`)**: literal disproof of
   the unscaled inequality $\langle w, v \rangle \ge \alpha_x$ via $\mathrm{id}$, the exact
   quadratic scaling equivalence, and global invertibility via limiting subdifferentials.

## Main declarations

- `Papers.«arxiv-2309.12277».innerRegularCoderivative_singleton_eq_adjoint_of_hasFDerivAt`
- `innerRegularCoderivative_singleton_eq_innerFrechetSubdiff_of_locallyLipschitz`
- `Papers.«arxiv-2309.12277».isLocallySquaredHypomonotoneAt_of_isSetHypomonotone`
- `Papers.«arxiv-2309.12277».isLocallyLinearHypomonotoneAt_of_isSetHypomonotone`
- `Papers.«arxiv-2309.12277».isLocallySquaredHypomonotoneAt_of_isSetMonotone_add_smul`
- `Papers.«arxiv-2309.12277».isLocallySquaredHypomonotoneAt_of_locallyMonotone`
- `Papers.«arxiv-2309.12277».isLocallySquaredHypomonotoneAt_of_locallyLipschitz`
- `Papers.«arxiv-2309.12277».isLocallyLinearHypomonotoneAt_of_isLocallySquaredHypomonotoneAt`
- `Papers.«arxiv-2309.12277».locallyLinearHypomonotone_not_squared_witness`
- `Papers.«arxiv-2309.12277».setValued_linearHypomonotone_not_stronglyRegular_counterexample`
- `Papers.«arxiv-2309.12277».rcoder_inversion_literal_counterexample`
- `Papers.«arxiv-2309.12277».isStronglyRegularAround_of_regularCoderivative_pos`
- `Papers.«arxiv-2309.12277».globallyInvertible_of_regularCoderivative_pos`
- `Papers.«arxiv-2309.12277».remark_basicSubdiff_literal_counterexample`
- `Papers.«arxiv-2309.12277».forall_mem_sphere_innerLimitingSubdiff_iff`
- `Papers.«arxiv-2309.12277».globallyInvertible_of_limitingSubdiff_pos`
- `Papers.«arxiv-2309.12277».nonSmooth_limitingSubdiff_globalInversion_witness`

## Source correspondence

Corresponds to Section `\ref{Sect:4}` (`Pall2.tex:1522-1661`), Definition `\ref{def:lochypmonot}`,
Theorem (`\label{in:Rcoderposcon}`), and the concluding remark (`Pall2.tex:1641-1661`) of
`Pall2.tex` (`arXiv:2309.12277`). See `README.md ## Formalization Notes` for notes on
`def:lochypmonot`, `in:Rcoderposcon` `(tt)`, and the basic-subdifferential remark.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2309_12277

/-! ### 1. Coderivative and Normal Cone Bridges (`Pall2.tex:1535-1567`) -/

section CoderivativeBridges

/-- Whenever `f : E → F` is Fréchet differentiable at `x` with derivative `L`, its regular
coderivative collapses to `{L† v}` (`[Mord06, Thm. 1.38]`, `Pall2.tex:1549-1551`). -/
theorem innerRegularCoderivative_singleton_eq_adjoint_of_hasFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f L x) (v : F) :
    VariationalAnalysis.innerRegularCoderivative (fun z ↦ {f z}) x (f x) v =
      {ContinuousLinearMap.adjoint L v} :=
  VariationalAnalysis.innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt hf v

/-- Scalarized representation of the regular coderivative (`[Mord18, Ex. 1.70(ii)]`,
`Pall2.tex:1553-1558`): when `f : E → F` is locally Lipschitz at `x`,
`innerRegularCoderivative (fun z ↦ {f z}) x (f x) w` equals
`innerFrechetSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x` for every `w : F`. -/
theorem innerRegularCoderivative_singleton_eq_innerFrechetSubdiff_of_locallyLipschitz
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : VariationalAnalysis.LocallyLipschitzAt f x) (w : F) :
    VariationalAnalysis.innerRegularCoderivative (fun z ↦ {f z}) x (f x) w =
      VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x := by
  ext u
  exact mem_innerRegularCoderivative_iff_mem_innerFrechetSubdiff_inner hf w

end CoderivativeBridges

/-! ### 2. Local Hypomonotonicity (`def:lochypmonot`, `Pall2.tex:1573-1590`) -/

section LocalHypomonotonicity

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared local hypomonotonicity implies literal linear-norm local hypomonotonicity
(`Pall2.tex:1579`). -/
theorem isLocallyLinearHypomonotoneAt_of_isLocallySquaredHypomonotoneAt
    {F : E → Set E} {p : E × E} (h : isLocallySquaredHypomonotoneAt F p) :
    isLocallyLinearHypomonotoneAt F p := by
  rw [isLocallySquaredHypomonotoneAt_iff] at h
  obtain ⟨hp, U, hU, V, hV, γ, hγ, hineq⟩ := h
  rw [isLocallyLinearHypomonotoneAt_iff]
  refine ⟨hp, U ∩ Metric.ball p.1 (1 / 2), Filter.inter_mem hU
    (Metric.ball_mem_nhds p.1 (by norm_num)), V, hV, γ, hγ,
    fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  have hdist : ‖x₁ - x₂‖ ≤ 1 := by
    have h1 : dist x₁ p.1 < 1 / 2 := Metric.mem_ball.mp hx₁.2
    have h2 : dist x₂ p.1 < 1 / 2 := Metric.mem_ball.mp hx₂.2
    rw [← dist_eq_norm]
    linarith [dist_triangle x₁ p.1 x₂, dist_comm x₂ p.1]
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ := by
    nlinarith [norm_nonneg (x₁ - x₂)]
  have hmul : -(γ * ‖x₁ - x₂‖) ≤ -(γ * ‖x₁ - x₂‖ ^ 2) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hsq hγ.le)
  exact hmul.trans (hineq x₁ hx₁.1 y₁ hy₁ x₂ hx₂.1 y₂ hy₂)

/-- Every globally hypomonotone set-valued operator (`MonotoneOperator.IsSetHypomonotone μ F`)
is locally squared hypomonotone around every point of its graph (`Pall2.tex:1584-1588`). -/
theorem isLocallySquaredHypomonotoneAt_of_isSetHypomonotone
    {μ : ℝ} {F : E → Set E} (hF : MonotoneOperator.IsSetHypomonotone μ F)
    {p : E × E} (hp : p ∈ SetValuedMap.graph F) :
    isLocallySquaredHypomonotoneAt F p := by
  rw [isLocallySquaredHypomonotoneAt_iff]
  refine ⟨hp, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem,
    max μ 1, lt_of_lt_of_le zero_lt_one (le_max_right μ 1),
    fun x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ ↦ ?_⟩
  have hmem := (MonotoneOperator.isSetHypomonotone_iff.mp hF) hy₁.1 hy₂.1
  rw [real_inner_comm] at hmem
  have hle : -(max μ 1 * ‖x₁ - x₂‖ ^ 2) ≤ -μ * ‖x₁ - x₂‖ ^ 2 := by
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left μ 1) (sq_nonneg _))
  exact hle.trans hmem

/-- Every globally hypomonotone set-valued operator is also locally linear-norm hypomonotone. -/
theorem isLocallyLinearHypomonotoneAt_of_isSetHypomonotone
    {μ : ℝ} {F : E → Set E} (hF : MonotoneOperator.IsSetHypomonotone μ F)
    {p : E × E} (hp : p ∈ SetValuedMap.graph F) :
    isLocallyLinearHypomonotoneAt F p :=
  isLocallyLinearHypomonotoneAt_of_isLocallySquaredHypomonotoneAt
    (isLocallySquaredHypomonotoneAt_of_isSetHypomonotone hF hp)

/-- If `F + r • id` is monotone (`Pall2.tex:1585-1588`), then `F` is locally squared
hypomonotone at every point of its graph. -/
theorem isLocallySquaredHypomonotoneAt_of_isSetMonotone_add_smul
    {r : ℝ} {F : E → Set E}
    (hF : MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd F (MonotoneOperator.ofFun (fun z : E ↦ r • z))))
    {p : E × E} (hp : p ∈ SetValuedMap.graph F) :
    isLocallySquaredHypomonotoneAt F p := by
  refine isLocallySquaredHypomonotoneAt_of_isSetHypomonotone (μ := r) ?_ hp
  rw [MonotoneOperator.isSetHypomonotone_iff]
  intro x y u v hu hv
  have hu' : u + r • x ∈ MonotoneOperator.opAdd F (MonotoneOperator.ofFun (fun z ↦ r • z)) x :=
    ⟨u, hu, r • x, rfl, rfl⟩
  have hv' : v + r • y ∈ MonotoneOperator.opAdd F (MonotoneOperator.ofFun (fun z ↦ r • z)) y :=
    ⟨v, hv, r • y, rfl, rfl⟩
  have hm := (MonotoneOperator.isSetMonotone_iff.mp hF) hu' hv'
  have heq : (u + r • x) - (v + r • y) = (u - v) + r • (x - y) := by
    rw [smul_sub]; abel
  rw [heq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hm
  linarith

/-- Every locally monotone set-valued map is locally squared hypomonotone (`Pall2.tex:1588-1590`).
-/
theorem isLocallySquaredHypomonotoneAt_of_locallyMonotone
    {F : E → Set E} {p : E × E} (hp : p ∈ SetValuedMap.graph F)
    (hmono : ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2,
      ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
        0 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ) :
    isLocallySquaredHypomonotoneAt F p := by
  obtain ⟨U, hU, V, hV, hm⟩ := hmono
  rw [isLocallySquaredHypomonotoneAt_iff]
  refine ⟨hp, U, hU, V, hV, 1, zero_lt_one, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  exact (neg_nonpos.mpr (by positivity)).trans (hm x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂)

/-- Every locally Lipschitz single-valued map `f : E → E` is locally squared hypomonotone around
`(x, f x)` (`Pall2.tex:1589-1590`). -/
theorem isLocallySquaredHypomonotoneAt_of_locallyLipschitz
    {f : E → E} {x : E} (hf : VariationalAnalysis.LocallyLipschitzAt f x) :
    isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (x, f x) := by
  obtain ⟨K, U, hU, hLip⟩ := VariationalAnalysis.locallyLipschitzAt_iff.mp hf
  rw [isLocallySquaredHypomonotoneAt_iff]
  refine ⟨rfl, U, hU, Set.univ, Filter.univ_mem, (K : ℝ) + 1, by positivity,
    fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy₁.1, Set.mem_singleton_iff.mp hy₂.1]
  have hdist : ‖f x₁ - f x₂‖ ≤ (K : ℝ) * ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul x₁ hx₁ x₂ hx₂
  have hcs : -⟪f x₁ - f x₂, x₁ - x₂⟫_ℝ ≤ ‖f x₁ - f x₂‖ * ‖x₁ - x₂‖ := by
    rw [← inner_neg_left]
    exact (real_inner_le_norm (-(f x₁ - f x₂)) (x₁ - x₂)).trans_eq (by rw [norm_neg])
  have hmul : ‖f x₁ - f x₂‖ * ‖x₁ - x₂‖ ≤ ((K : ℝ) + 1) * ‖x₁ - x₂‖ ^ 2 := by
    calc ‖f x₁ - f x₂‖ * ‖x₁ - x₂‖
        ≤ ((K : ℝ) * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      _ = (K : ℝ) * ‖x₁ - x₂‖ ^ 2 := by ring
      _ ≤ ((K : ℝ) + 1) * ‖x₁ - x₂‖ ^ 2 := by nlinarith [sq_nonneg ‖x₁ - x₂‖]
  linarith

end GeneralSpace

section HypomonotoneCounterexamples

/-- Single-valued continuous example separating literal linear local hypomonotonicity from
squared local hypomonotonicity (`Pall2.tex:1579`): `f x := -sgn(x) √|x|` (written piecewise as
`if x < 0 then √(-x) else -√x`) is continuous, satisfies
`isLocallyLinearHypomonotoneAt (fun t ↦ {f t}) (0, 0)`, yet fails
`isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (0, 0)`. -/
theorem locallyLinearHypomonotone_not_squared_witness :
    let f : ℝ → ℝ := fun x ↦ if x < 0 then Real.sqrt (-x) else -Real.sqrt x
    Continuous f ∧ isLocallyLinearHypomonotoneAt (fun t ↦ {f t}) (0, 0) ∧
      ¬ isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (0, 0) := by
  intro f
  have hf0 : f 0 = 0 := by simp [f]
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : f =ᶠ[𝓝 x] fun t : ℝ ↦ Real.sqrt (-t) := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        have hlt : t < 0 := ht
        simp [f, hlt]
      exact (continuous_id.neg.sqrt.continuousAt).congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      rw [Real.dist_eq, hf0, sub_zero]
      have hle : |f y| ≤ Real.sqrt |y| := by
        dsimp [f]
        split_ifs with hy'
        · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg hy']
        · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (le_abs_self y)
      calc |f y| ≤ Real.sqrt |y| := hle
        _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hy
        _ = ε := Real.sqrt_sq hε.le
    · have hev : f =ᶠ[𝓝 x] fun t : ℝ ↦ -Real.sqrt t := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        have hgt : 0 < t := ht
        simp [f, hgt.not_gt]
      exact (continuous_id.sqrt.neg.continuousAt).congr hev.symm
  have hlin : isLocallyLinearHypomonotoneAt (fun t ↦ {f t}) (0, 0) := by
    rw [isLocallyLinearHypomonotoneAt_iff]
    refine ⟨by simp [hf0], Set.univ, Filter.univ_mem, Metric.ball (0 : ℝ) 1,
      Metric.ball_mem_nhds 0 one_pos, 2, zero_lt_two, fun x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ ↦ ?_⟩
    have hy1_abs : |y₁| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy₁.2
    have hy2_abs : |y₂| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy₂.2
    have hdiff : |y₁ - y₂| ≤ 2 := (abs_sub y₁ y₂).trans (by linarith)
    have hcs : -(2 * |x₁ - x₂|) ≤ (x₁ - x₂) * (y₁ - y₂) := by
      have h1 : -(2 * |x₁ - x₂|) ≤ -(|y₁ - y₂| * |x₁ - x₂|) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
      have h2 : -(|y₁ - y₂| * |x₁ - x₂|) ≤ (x₁ - x₂) * (y₁ - y₂) := by
        rw [mul_comm (x₁ - x₂), ← abs_mul]
        exact neg_abs_le ((y₁ - y₂) * (x₁ - x₂))
      exact h1.trans h2
    simpa [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial] using hcs
  have hnsq : ¬ isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (0, 0) := by
    rw [isLocallySquaredHypomonotoneAt_iff]
    rintro ⟨_, U, hU, V, hV, γ, hγ, hineq⟩
    obtain ⟨δ₁, hδ₁, hUball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ₂, hδ₂, hVball⟩ := Metric.mem_nhds_iff.mp hV
    let t : ℝ := min (δ₁ / 2) (min ((δ₂ / 2) ^ 2) (1 / (4 * (γ + 1) ^ 2)))
    have ht_pos : 0 < t := lt_min (half_pos hδ₁) (lt_min (sq_pos_of_pos (half_pos hδ₂))
      (div_pos one_pos (by positivity)))
    have ht_U : t ∈ U := hUball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have h0_U : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
    have hft_eq : f t = -Real.sqrt t := by simp [f, ht_pos.not_gt]
    have hft_V : f t ∈ V := hVball <| Metric.mem_ball.mpr <| by
      change dist (f t) 0 < δ₂
      rw [Real.dist_eq, sub_zero, hft_eq, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle : t ≤ (δ₂ / 2) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      calc Real.sqrt t ≤ Real.sqrt ((δ₂ / 2) ^ 2) := Real.sqrt_le_sqrt hle
        _ = δ₂ / 2 := Real.sqrt_sq (half_pos hδ₂).le
        _ < δ₂ := half_lt_self hδ₂
    have hf0_V : f 0 ∈ V := by rw [hf0]; exact mem_of_mem_nhds hV
    have hbad := hineq t ht_U (f t) ⟨rfl, hft_V⟩ 0 h0_U (f 0) ⟨rfl, hf0_V⟩
    simp only [sub_zero, hf0, hft_eq, Real.norm_eq_abs, abs_of_pos ht_pos,
      RCLike.inner_apply, conj_trivial] at hbad
    have hsq_t : Real.sqrt t ≤ 1 / (2 * (γ + 1)) := by
      have hle : t ≤ 1 / (4 * (γ + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      calc Real.sqrt t ≤ Real.sqrt (1 / (4 * (γ + 1) ^ 2)) := Real.sqrt_le_sqrt hle
        _ = 1 / (2 * (γ + 1)) := by
            rw [show (1 / (4 * (γ + 1) ^ 2) : ℝ) = (1 / (2 * (γ + 1))) ^ 2 by field_simp; ring,
              Real.sqrt_sq (by positivity)]
    have hmul : Real.sqrt t * (2 * (γ + 1)) ≤ 1 := by
      calc Real.sqrt t * (2 * (γ + 1)) ≤ (1 / (2 * (γ + 1))) * (2 * (γ + 1)) :=
            mul_le_mul_of_nonneg_right hsq_t (by positivity)
        _ = 1 := by field_simp
    have h2 : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
    have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hle_t : Real.sqrt t * t ≤ (γ * t) * t := by nlinarith
    have hle_rt : Real.sqrt t ≤ γ * t := (mul_le_mul_iff_left₀ ht_pos).mp hle_t
    have hcancel : 1 ≤ γ * Real.sqrt t := (mul_le_mul_iff_left₀ hrt).mp (by
      calc 1 * Real.sqrt t = Real.sqrt t := one_mul _
        _ ≤ γ * t := hle_rt
        _ = (γ * Real.sqrt t) * Real.sqrt t := by nth_rw 1 [h2]; ring)
    nlinarith
  exact ⟨hcont, hlin, hnsq⟩

/-- Set-valued closed-graph counterexample (`Pall2.tex:1579`, refuting `[Mord18, Cor. 5.15]`
under literal linear local hypomonotonicity):
`F x := {x} ∪ {y | ∃ k : ℕ, y = x + (1 / 2 : ℝ) ^ k}` has closed graph, satisfies literal
`isLocallyLinearHypomonotoneAt F (0, 0)`, fails `isLocallySquaredHypomonotoneAt F (0, 0)`,
satisfies the exact regular coderivative lower bound `‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ` everywhere, yet is not
strongly regular around `(0, 0)`. -/
theorem setValued_linearHypomonotone_not_stronglyRegular_counterexample :
    let F : ℝ → Set ℝ := fun x ↦ {x} ∪ {y : ℝ | ∃ k : ℕ, y = x + (1 / 2 : ℝ) ^ k}
    IsClosed (SetValuedMap.graph F) ∧
      isLocallyLinearHypomonotoneAt F (0, 0) ∧
      ¬ isLocallySquaredHypomonotoneAt F (0, 0) ∧
      (∀ x y v u : ℝ,
        u ∈ VariationalAnalysis.innerRegularCoderivative F x y v → ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ) ∧
      ¬ VariationalAnalysis.IsStronglyMetricallyRegularAround F 0 0 ∧
      ¬ ∃ U ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 (0 : ℝ), ∀ y ∈ V, ∃! x ∈ U, y ∈ F x := by
  intro F
  have hS_closed : IsClosed ({(0 : ℝ)} ∪ Set.range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · refine Filter.mem_of_superset (Iio_mem_nhds hz_neg) fun w hw hmem ↦ ?_
      rcases hmem with rfl | ⟨k, hwk⟩
      · exact lt_irrefl 0 hw
      · exact absurd hwk (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity,
          show w < 0 from hw])
    · exact (hz (Or.inl rfl)).elim
    · have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (half_pos hz_pos)))
      let T : Set ℝ := {0} ∪ ↑((Finset.range N).image (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k))
      have hT_closed : IsClosed T :=
        (isClosed_singleton).union (Finset.finite_toSet _).isClosed
      have hz_nT : z ∉ T := fun h ↦ by
        rcases h with rfl | hmem
        · exact lt_irrefl 0 hz_pos
        · rw [Finset.mem_coe, Finset.mem_image] at hmem
          obtain ⟨k, _, hkz⟩ := hmem
          exact hz (Or.inr ⟨k, hkz⟩)
      refine Filter.mem_of_superset
        (Filter.inter_mem (Ioi_mem_nhds (half_lt_self hz_pos))
          (hT_closed.isOpen_compl.mem_nhds hz_nT))
        fun w hw hmem ↦ ?_
      rcases hmem with rfl | ⟨k, rfl⟩
      · exact hw.2 (Or.inl rfl)
      · by_cases hk : k < N
        · exact hw.2 (Or.inr
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)))
        · exact absurd (hN k (le_of_not_gt hk)) (not_lt.mpr hw.1.le)
  have hgraph_eq : SetValuedMap.graph F =
      (fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹'
        ({(0 : ℝ)} ∪ Set.range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)) := by
    ext ⟨x, y⟩
    simp only [SetValuedMap.mem_graph_iff, Set.mem_preimage, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_range, F]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · left; ring
      · right; exact ⟨k, by ring⟩
    · rintro (h0 | ⟨k, hk⟩)
      · left; linarith
      · right; exact ⟨k, by linarith⟩
  have hclosed : IsClosed (SetValuedMap.graph F) :=
    hgraph_eq ▸ hS_closed.preimage (continuous_snd.sub continuous_fst)
  have hlin : isLocallyLinearHypomonotoneAt F (0, 0) := by
    rw [isLocallyLinearHypomonotoneAt_iff]
    refine ⟨Or.inl rfl, Set.univ, Filter.univ_mem, Metric.ball (0 : ℝ) 1,
      Metric.ball_mem_nhds 0 one_pos, 2, zero_lt_two, fun x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ ↦ ?_⟩
    have hy1_abs : |y₁| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy₁.2
    have hy2_abs : |y₂| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy₂.2
    have hdiff : |y₁ - y₂| ≤ 2 := (abs_sub y₁ y₂).trans (by linarith)
    have hcs : -(2 * |x₁ - x₂|) ≤ (x₁ - x₂) * (y₁ - y₂) := by
      have h1 : -(2 * |x₁ - x₂|) ≤ -(|y₁ - y₂| * |x₁ - x₂|) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
      have h2 : -(|y₁ - y₂| * |x₁ - x₂|) ≤ (x₁ - x₂) * (y₁ - y₂) := by
        rw [mul_comm (x₁ - x₂), ← abs_mul]; exact neg_abs_le _
      exact h1.trans h2
    simpa [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial] using hcs
  have hnsq : ¬ isLocallySquaredHypomonotoneAt F (0, 0) := by
    rw [isLocallySquaredHypomonotoneAt_iff]
    rintro ⟨_, U, hU, V, hV, γ, hγ, hineq⟩
    obtain ⟨δ₁, hδ₁, hUball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ₂, hδ₂, hVball⟩ := Metric.mem_nhds_iff.mp hV
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hδ₁))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hδ₂))
    obtain ⟨K₃, hK₃⟩ := exists_nat_gt (2 * γ)
    let k : ℕ := max (max K₁ K₂) (max K₃ 1)
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hk₂ : K₂ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hk₃ : K₃ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hk_pos : 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    let y₁ : ℝ := (1 / 2 : ℝ) ^ k
    let x₂ : ℝ := (1 / 2 : ℝ) ^ (2 * k)
    have hy₁_pos : 0 < y₁ := by positivity
    have hx₂_pos : 0 < x₂ := by positivity
    have hy₁_V : y₁ ∈ V := hVball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy₁_pos]; exact hK₂ k hk₂
    have hx₂_U : x₂ ∈ U := hUball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₂_pos]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt (hK₁ k hk₁)
    have hx₂_V : x₂ ∈ V := hVball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₂_pos]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt (hK₂ k hk₂)
    have hy₁_F0 : y₁ ∈ F 0 := Or.inr ⟨k, by simp [y₁]⟩
    have hx₂_Fx₂ : x₂ ∈ F x₂ := Or.inl rfl
    have hbad := hineq 0 (mem_of_mem_nhds hU) y₁ ⟨hy₁_F0, hy₁_V⟩ x₂ hx₂_U x₂ ⟨hx₂_Fx₂, hx₂_V⟩
    simp only [zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hx₂_pos,
      RCLike.inner_apply, conj_trivial] at hbad
    have hx₂_half : x₂ ≤ y₁ / 2 := by
      dsimp [x₂, y₁]
      rw [show 2 * k = (k + 1) + (k - 1) by omega, pow_add, pow_succ]
      have hle1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k * (1 / 2))]
    have hprod_le : -x₂ * (y₁ - x₂) ≤ -(y₁ / 2) * x₂ := by nlinarith
    have hbound : y₁ / 2 ≤ γ * x₂ := (mul_le_mul_iff_right₀ hx₂_pos).mp (by nlinarith)
    have hpow2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hpow22 : (2 : ℝ) ^ (2 * k) * x₂ = 1 := by dsimp [x₂]; rw [← mul_pow]; norm_num
    have h2k_le : (2 : ℝ) ^ k ≤ 2 * γ := by
      have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (2 : ℝ) ^ (2 * k))
      have hleft : (2 : ℝ) ^ (2 * k) * (y₁ / 2) = (2 : ℝ) ^ k / 2 := by
        calc (2 : ℝ) ^ (2 * k) * (y₁ / 2)
            = ((2 : ℝ) ^ k * ((2 : ℝ) ^ k * y₁)) / 2 := by rw [two_mul, pow_add]; ring
          _ = (2 : ℝ) ^ k / 2 := by dsimp [y₁]; rw [hpow2, mul_one]
      have hright : (2 : ℝ) ^ (2 * k) * (γ * x₂) = γ := by
        calc (2 : ℝ) ^ (2 * k) * (γ * x₂) = γ * ((2 : ℝ) ^ (2 * k) * x₂) := by ring
          _ = γ := by rw [hpow22, mul_one]
      linarith
    have hlt_k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hk_gt : 2 * γ < (k : ℝ) := hK₃.trans_le (Nat.cast_le.mpr hk₃)
    linarith
  have hcoder : ∀ x y v u : ℝ,
      u ∈ VariationalAnalysis.innerRegularCoderivative F x y v → ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    intro x y v u hu
    rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
      VariationalAnalysis.mem_regularCoderivative_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hu
    obtain ⟨hyFx, hreg⟩ := hu
    change y ∈ F x at hyFx
    have hshift : ∀ h : ℝ, y + h ∈ F (x + h) := fun h ↦ by
      rcases hyFx with hxy | ⟨k, hxy⟩
      · change y = x at hxy; rw [hxy]; exact Or.inl rfl
      · change y = x + (1 / 2 : ℝ) ^ k at hxy; exact Or.inr ⟨k, by linarith⟩
    have huv_eq : u = v := by
      rw [← sub_eq_zero, ← abs_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      obtain ⟨δ, hδ, hball⟩ := hreg ε hε
      let h : ℝ := δ / 2
      have hh_pos : 0 < h := half_pos hδ
      have hn1 : ‖(x + h, y + h) - (x, y)‖ = h := by
        rw [Prod.norm_def, show (x + h, y + h) - (x, y) = (h, h) by ext <;> simp]
        rw [max_self, Real.norm_eq_abs, abs_of_pos hh_pos]
      have hn2 : ‖(x - h, y - h) - (x, y)‖ = h := by
        rw [Prod.norm_def,
          show (x - h, y - h) - (x, y) = (-h, -h) by ext <;> simp [sub_eq_add_neg]]
        rw [max_self, norm_neg, Real.norm_eq_abs, abs_of_pos hh_pos]
      have hp1 : ‖(x + h, y + h) - (x, y)‖ < δ := by rw [hn1]; exact half_lt_self hδ
      have hp2 : ‖(x - h, y - h) - (x, y)‖ < δ := by rw [hn2]; exact half_lt_self hδ
      have h1 := hball (x + h, y + h) (hshift h) hp1
      have h2 := hball (x - h, y - h) (by simpa [sub_eq_add_neg] using hshift (-h)) hp2
      change ⟪u, (x + h) - x⟫_ℝ - ⟪v, (y + h) - y⟫_ℝ ≤
        ε * ‖(x + h, y + h) - (x, y)‖ at h1
      change ⟪u, (x - h) - x⟫_ℝ - ⟪v, (y - h) - y⟫_ℝ ≤
        ε * ‖(x - h, y - h) - (x, y)‖ at h2
      simp only [add_sub_cancel_left, sub_sub_cancel_left, RCLike.inner_apply, conj_trivial]
        at h1 h2
      rw [hn1] at h1
      rw [hn2] at h2
      have hu1 : (u - v) * h ≤ ε * h := by linarith
      have hu2 : -(u - v) * h ≤ ε * h := by linarith
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    subst huv_eq
    simp
  have hnonuniq : ¬ ∃ U ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 (0 : ℝ), ∀ y ∈ V, ∃! x ∈ U, y ∈ F x := by
    rintro ⟨U, hU, V, hV, huniq⟩
    obtain ⟨δ₁, hδ₁, hUball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ₂, hδ₂, hVball⟩ := Metric.mem_nhds_iff.mp hV
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (lt_min hδ₁ hδ₂)))
    let y : ℝ := (1 / 2 : ℝ) ^ k
    have hy_pos : 0 < y := by positivity
    have hy_U : y ∈ U := hUball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (hk k le_rfl).trans_le (min_le_left _ _)
    have hy_V : y ∈ V := hVball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (hk k le_rfl).trans_le (min_le_right _ _)
    obtain ⟨x₀, _, hx₀_uniq⟩ := huniq y hy_V
    have h0_eq : 0 = x₀ := hx₀_uniq 0 ⟨mem_of_mem_nhds hU, Or.inr ⟨k, by simp [y]⟩⟩
    have hy_eq : y = x₀ := hx₀_uniq y ⟨hy_U, Or.inl rfl⟩
    linarith
  have hnot_sreg : ¬ VariationalAnalysis.IsStronglyMetricallyRegularAround F 0 0 := by
    rw [VariationalAnalysis.isStronglyMetricallyRegularAround_iff]
    rintro ⟨_, r, hr, r', hr', h, _, _, _, hspec, huniq⟩
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (lt_min hr hr')))
    let y : ℝ := (1 / 2 : ℝ) ^ k
    have hy_pos : 0 < y := by positivity
    have hy_r : y ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (hk k le_rfl).trans_le (min_le_left _ _)
    have hy_r' : y ∈ Metric.ball (0 : ℝ) r' := Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (hk k le_rfl).trans_le (min_le_right _ _)
    have h0_eq : 0 = h y := huniq 0 (Metric.mem_ball_self hr) y hy_r' (Or.inr ⟨k, by simp [y]⟩)
    have hy_eq : y = h y := huniq y hy_r y hy_r' (Or.inl rfl)
    linarith
  exact ⟨hclosed, hlin, hnsq, hcoder, hnot_sreg, hnonuniq⟩

end HypomonotoneCounterexamples

end LocalHypomonotonicity

/-! ### 3. Regular-Coderivative Global Inversion (`in:Rcoderposcon`, `Pall2.tex:1597-1639`) -/

section RegularCoderivativeGlobalInversion

/-- Literal counterexample to `in:Rcoderposcon` `(tt)` (`Pall2.tex:1620-1621`):
`f x := (1 / 2) * x` is continuous, locally squared (and linear) hypomonotone everywhere,
satisfies the regular coderivative positivity bound with constant `α̂ = 1 / 2 > 0`, yet no
global inverse of `f` is `(1 / 2)`-Lipschitz (its inverse `y ↦ 2 * y` has Lipschitz constant
`2 = (1 / 2)⁻¹`). -/
theorem rcoder_inversion_literal_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    Continuous f ∧
      (∀ x : ℝ, isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (x, f x)) ∧
      (∀ x : ℝ, isLocallyLinearHypomonotoneAt (fun t ↦ {f t}) (x, f x)) ∧
      (∀ z v u : ℝ,
        u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) v →
          (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ) ∧
      ¬ ∃ finv : ℝ → ℝ, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal (1 / 2 : ℝ)) finv := by
  intro f
  have hcont : Continuous f := continuous_const.mul continuous_id
  have hLip : LipschitzWith (Real.toNNReal (1 / 2 : ℝ)) f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (by norm_num), Real.dist_eq, Real.dist_eq]
      dsimp [f]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsq : ∀ x : ℝ, isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (x, f x) := fun x ↦
    isLocallySquaredHypomonotoneAt_of_locallyLipschitz (hLip.locallyLipschitzAt x)
  have hlin : ∀ x : ℝ, isLocallyLinearHypomonotoneAt (fun t ↦ {f t}) (x, f x) := fun x ↦
    isLocallyLinearHypomonotoneAt_of_isLocallySquaredHypomonotoneAt (hsq x)
  have hcoder : ∀ z v u : ℝ,
      u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) v →
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    intro z v u hu
    let L : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hf : HasFDerivAt f L z := by
      simpa [f, L] using (hasFDerivAt_id z).const_mul (1 / 2 : ℝ)
    rw [innerRegularCoderivative_singleton_eq_adjoint_of_hasFDerivAt hf v,
      Set.mem_singleton_iff] at hu
    have hadj : ContinuousLinearMap.adjoint L v = (1 / 2 : ℝ) * v := by
      have h := ContinuousLinearMap.adjoint_inner_left L (1 : ℝ) v
      simpa [L, RCLike.inner_apply, conj_trivial] using h
    rw [hu, hadj]
    simp [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial]
    nlinarith
  refine ⟨hcont, hsq, hlin, hcoder, ?_⟩
  rintro ⟨finv, hleft, _, hfinv_lip⟩
  have h2 : finv 1 = 2 := by simpa [f] using hleft 2
  have h0 : finv 0 = 0 := by simpa [f] using hleft 0
  have hd := hfinv_lip.dist_le_mul 1 0
  rw [h2, h0, Real.coe_toNNReal _ (by norm_num)] at hd
  norm_num [Real.dist_eq] at hd

private lemma isLocallyInjective_of_isStronglyRegularAround {E : Type*}
    [NormedAddCommGroup E] {f : E → E}
    (hf : Continuous f) (hsr : ∀ x : E, isStronglyRegularAround f x) :
    isLocallyInjective f := by
  rw [isLocallyInjective_iff]
  intro x
  obtain ⟨_, U, hU, V, hV, huniq⟩ := isStronglyRegularAround_iff.mp (hsr x)
  refine ⟨U ∩ f ⁻¹' V, Filter.inter_mem hU (hf.continuousAt.preimage_mem_nhds hV), ?_⟩
  intro z₁ hz₁ z₂ hz₂ hfeq
  obtain ⟨w, _, hw_uniq⟩ := huniq (f z₁) hz₁.2
  exact (hw_uniq z₁ ⟨hz₁.1, rfl⟩).trans (hw_uniq z₂ ⟨hz₂.1, hfeq.symm⟩).symm

private lemma lipschitzWith_inv_of_forall_lt {E : Type*} [NormedAddCommGroup E]
    {f finv : E → E} {αHat : ℝ} (hinf : 0 < αHat)
    (hleft : Function.LeftInverse finv f)
    (hinv_lt : ∀ α : ℝ, 0 < α → α < αHat →
      ∃ finv' : E → E, Function.LeftInverse finv' f ∧ Function.RightInverse finv' f ∧
        LipschitzWith (Real.toNNReal α⁻¹) finv') :
    LipschitzWith (Real.toNNReal αHat⁻¹) finv := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal αHat⁻¹ (inv_nonneg.mpr hinf.le)]
  have hmul : αHat * dist (finv y₁) (finv y₂) ≤ dist y₁ y₂ := by
    by_contra! hlt
    have hd_pos : 0 < dist (finv y₁) (finv y₂) := by
      by_contra! hle
      have h0 : dist (finv y₁) (finv y₂) = 0 := le_antisymm hle dist_nonneg
      rw [h0, mul_zero] at hlt
      exact hlt.not_ge dist_nonneg
    let α : ℝ := (dist y₁ y₂ / dist (finv y₁) (finv y₂) + αHat) / 2
    have hα_pos : 0 < α := by
      have : 0 ≤ dist y₁ y₂ / dist (finv y₁) (finv y₂) := div_nonneg dist_nonneg hd_pos.le
      dsimp [α]; linarith
    have hdiv : dist y₁ y₂ / dist (finv y₁) (finv y₂) < αHat :=
      (div_lt_iff₀ hd_pos).mpr (by linarith)
    have hα_lt : α < αHat := by dsimp [α]; linarith
    obtain ⟨finv', _, hright', hlip'⟩ := hinv_lt α hα_pos hα_lt
    have heq : ∀ y : E, finv' y = finv y := fun y ↦ by
      calc finv' y = finv (f (finv' y)) := (hleft _).symm
        _ = finv y := by rw [hright' y]
    have hdist' := hlip'.dist_le_mul y₁ y₂
    rw [heq y₁, heq y₂, Real.coe_toNNReal α⁻¹ (inv_nonneg.mpr hα_pos.le)] at hdist'
    have hmul' : α * dist (finv y₁) (finv y₂) ≤ dist y₁ y₂ := by
      calc α * dist (finv y₁) (finv y₂) ≤ α * (α⁻¹ * dist y₁ y₂) :=
            mul_le_mul_of_nonneg_left hdist' hα_pos.le
        _ = dist y₁ y₂ := by field_simp [hα_pos.ne']
    have hdiv2 : dist y₁ y₂ / dist (finv y₁) (finv y₂) < α := by dsimp [α]; linarith
    linarith [(div_lt_iff₀ hd_pos).mp hdiv2]
  calc dist (finv y₁) (finv y₂) = αHat⁻¹ * (αHat * dist (finv y₁) (finv y₂)) :=
        (inv_mul_cancel_left₀ hinf.ne' _).symm
    _ ≤ αHat⁻¹ * dist y₁ y₂ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hinf.le)

/-- Local strong regularity and sharp openness/injectivity bounds from local squared
hypomonotonicity and uniform regular-coderivative positivity (`[Mord18, Cor. 5.15]`,
`Pall2.tex:1627-1638`), proved under standard Lean axioms. -/
theorem isStronglyRegularAround_of_regularCoderivative_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} (hcont : ∃ U ∈ 𝓝 x₀, ContinuousOn f U)
    (hhyp : isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (x₀, f x₀))
    {α₀ : ℝ} (hα₀ : 0 < α₀) {V : Set E} (hV : V ∈ 𝓝 x₀)
    (hcoder : ∀ z ∈ V, ∀ v : E,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) v,
        α₀ * ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ) :
    isStronglyRegularAround f x₀ ∧ isMetricallyInjectiveWithAround α₀ f x₀ ∧
      ENNReal.ofReal α₀ ≤ lopBound f x₀ ∧ ENNReal.ofReal α₀ ≤ injBound f x₀ := by
  obtain ⟨U₀, hU₀, hf_cont⟩ := hcont
  obtain ⟨_, U₁, hU₁, V₁, hV₁, γ, hγ, hineq⟩ := isLocallySquaredHypomonotoneAt_iff.mp hhyp
  have hpre : f ⁻¹' V₁ ∈ 𝓝 x₀ := (hf_cont.continuousAt hU₀).preimage_mem_nhds hV₁
  have hW : U₀ ∩ U₁ ∩ (f ⁻¹' V₁) ∩ V ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU₀ hU₁) hpre) hV
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.mem_nhds_iff.mp hW
  let δ : ℝ := R₀ / 2
  have hδ : 0 < δ := half_pos hR₀
  have hδ_sub : Metric.closedBall x₀ δ ⊆ U₀ ∩ U₁ ∩ (f ⁻¹' V₁) ∩ V :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
  let c : ℝ := γ + 1
  have hc : 0 < c := by positivity
  let G : E → E := fun z ↦ f z + c • z
  have hG_cont : ContinuousOn G (Metric.closedBall x₀ δ) :=
    (hf_cont.mono (fun z hz ↦ (hδ_sub hz).1.1.1)).add
      (continuous_const.smul continuous_id).continuousOn
  have hG_mono : ∀ z₁ ∈ Metric.closedBall x₀ δ, ∀ z₂ ∈ Metric.closedBall x₀ δ,
      ‖z₁ - z₂‖ ≤ ‖G z₁ - G z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hhyp_z := hineq z₁ (hδ_sub hz₁).1.1.2 (f z₁) ⟨rfl, (hδ_sub hz₁).1.2⟩
      z₂ (hδ_sub hz₂).1.1.2 (f z₂) ⟨rfl, (hδ_sub hz₂).1.2⟩
    have hdiff : G z₁ - G z₂ = (f z₁ - f z₂) + c • (z₁ - z₂) := by
      dsimp [G]; rw [smul_sub]; abel
    have hinner : ‖z₁ - z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ := by
      rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp [c]
      linarith
    have hcs : ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ ≤ ‖G z₁ - G z₂‖ * ‖z₁ - z₂‖ :=
      real_inner_le_norm (G z₁ - G z₂) (z₁ - z₂)
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · simp
    · have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (mul_le_mul_iff_left₀ hpos).mp (by nlinarith)
  have hG_inj : Set.InjOn G (Metric.closedBall x₀ δ) := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hle := hG_mono z₁ hz₁ z₂ hz₂
    rw [hEq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hG_open : IsOpen (G '' Metric.ball x₀ δ) :=
    Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E)
      (hG_cont.mono Metric.ball_subset_closedBall)
      (hG_inj.mono Metric.ball_subset_closedBall) rfl
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hG_open (G x₀)
    ⟨x₀, Metric.mem_ball_self hδ, rfl⟩
  let H : E → E := Function.invFunOn G (Metric.ball x₀ δ)
  have hH_lip1 : LipschitzOnWith 1 H (Metric.ball (G x₀) R) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
      have h1 := hG_mono
        (H y₁) (Metric.ball_subset_closedBall (Function.invFunOn_mem (hR_sub hy₁)))
        (H y₂) (Metric.ball_subset_closedBall (Function.invFunOn_mem (hR_sub hy₂)))
      rw [Function.invFunOn_eq (hR_sub hy₁), Function.invFunOn_eq (hR_sub hy₂)] at h1
      simpa [dist_eq_norm] using h1
  have hH_locLip : LocallyLipschitzOn (Metric.ball (G x₀) R) H := fun y hy ↦
    ⟨1, Metric.ball (G x₀) R, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hy), hH_lip1⟩
  have hH_coder : ∀ y ∈ Metric.ball (G x₀) R, ∀ w ∈ Metric.sphere (0 : E) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {H t}) y (H y) w,
        ‖u‖ ≤ (c + α₀)⁻¹ := by
    intro y hy w hw u hu
    let z : E := H y
    have hz_ball : z ∈ Metric.ball x₀ δ := Function.invFunOn_mem (hR_sub hy)
    have hGz : G z = y := Function.invFunOn_eq (hR_sub hy)
    have hz_V : z ∈ V := (hδ_sub (Metric.ball_subset_closedBall hz_ball)).2
    have hmem_f : c • u - w ∈
        VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) (-u) := by
      rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
        VariationalAnalysis.mem_regularCoderivative_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hu ⊢
      refine ⟨rfl, fun ε hε ↦ ?_⟩
      let ε' : ℝ := ε / (1 + c)
      have hε' : 0 < ε' := div_pos hε (by positivity)
      obtain ⟨ρ₀, hρ₀, hball⟩ := hu.2 ε' hε'
      let ρ₁ : ℝ := δ - dist z x₀
      have hρ₁ : 0 < ρ₁ := sub_pos.mpr (Metric.mem_ball.mp hz_ball)
      refine ⟨min ρ₁ (ρ₀ / (1 + c)), lt_min hρ₁ (div_pos hρ₀ (by positivity)),
        fun ⟨z', y_f⟩ hy_f hnorm ↦ ?_⟩
      change y_f = f z' at hy_f
      subst hy_f
      have hfz_le : ‖f z' - f z‖ ≤ ‖(z', f z') - (z, f z)‖ := by
        rw [Prod.norm_def]; exact le_max_right _ _
      have hz_le : ‖z' - z‖ ≤ ‖(z', f z') - (z, f z)‖ := by
        rw [Prod.norm_def]; exact le_max_left _ _
      have hz'_ball : z' ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball]
        have hzz' : dist z' z < ρ₁ := (dist_eq_norm z' z ▸ hz_le).trans_lt
          (hnorm.trans_le (min_le_left _ _))
        linarith [dist_triangle z' z x₀]
      let y' : E := G z'
      have hy'_img : y' ∈ G '' Metric.ball x₀ δ := ⟨z', hz'_ball, rfl⟩
      have hHy' : H y' = z' := (hG_inj.mono Metric.ball_subset_closedBall)
        (Function.invFunOn_mem hy'_img) hz'_ball (Function.invFunOn_eq hy'_img)
      have hy'_diff : y' - y = (f z' - f z) + c • (z' - z) := by
        dsimp [y']; rw [← hGz]; dsimp [G]; rw [smul_sub]; abel
      have hy'_norm : ‖y' - y‖ ≤ (1 + c) * ‖(z', f z') - (z, f z)‖ := by
        calc ‖y' - y‖ = ‖(f z' - f z) + c • (z' - z)‖ := by rw [hy'_diff]
          _ ≤ ‖f z' - f z‖ + ‖c • (z' - z)‖ := norm_add_le _ _
          _ = ‖f z' - f z‖ + c * ‖z' - z‖ := by
              rw [norm_smul, Real.norm_of_nonneg hc.le]
          _ ≤ (1 + c) * ‖(z', f z') - (z, f z)‖ := by nlinarith
      have hprod_le : ‖(y', z') - (y, z)‖ ≤ (1 + c) * ‖(z', f z') - (z, f z)‖ := by
        rw [Prod.norm_def]
        refine max_le hy'_norm (hz_le.trans ?_)
        change ‖(z', f z') - (z, f z)‖ ≤ (1 + c) * ‖(z', f z') - (z, f z)‖
        nlinarith [norm_nonneg ((z', f z') - (z, f z))]
      have hprod_lt : ‖(y', z') - (y, z)‖ < ρ₀ := by
        have h1 : (1 + c) * ‖(z', f z') - (z, f z)‖ < (1 + c) * (ρ₀ / (1 + c)) :=
          mul_lt_mul_of_pos_left (hnorm.trans_le (min_le_right _ _)) (by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h1
        exact hprod_le.trans_lt h1
      have hstep := hball (y', z') (by simp [SetValuedMap.mem_graph_iff, hHy']) hprod_lt
      change ⟪u, y' - y⟫_ℝ - ⟪w, z' - z⟫_ℝ ≤ ε' * ‖(y', z') - (y, z)‖ at hstep
      change ⟪c • u - w, z' - z⟫_ℝ - ⟪-u, f z' - f z⟫_ℝ ≤ ε * ‖(z', f z') - (z, f z)‖
      have hlhs : ⟪c • u - w, z' - z⟫_ℝ - ⟪-u, f z' - f z⟫_ℝ =
          ⟪u, y' - y⟫_ℝ - ⟪w, z' - z⟫_ℝ := by
        rw [hy'_diff, inner_add_right, real_inner_smul_right, inner_sub_left,
          real_inner_smul_left, inner_neg_left]
        ring
      have hrhs : ε' * ‖(y', z') - (y, z)‖ ≤ ε * ‖(z', f z') - (z, f z)‖ := by
        calc ε' * ‖(y', z') - (y, z)‖
            ≤ ε' * ((1 + c) * ‖(z', f z') - (z, f z)‖) :=
              mul_le_mul_of_nonneg_left hprod_le hε'.le
          _ = ε * ‖(z', f z') - (z, f z)‖ := by
              dsimp [ε']; rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      linarith
    have hbd_f := hcoder z hz_V (-u) (c • u - w) hmem_f
    rw [norm_neg] at hbd_f
    have hinner_eq : ⟪c • u - w, -u⟫_ℝ = -(c * ‖u‖ ^ 2) + ⟪w, u⟫_ℝ := by
      rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hwu : ⟪w, u⟫_ℝ ≤ ‖u‖ := by
      simpa [hw_norm] using real_inner_le_norm w u
    have hsq_le : (c + α₀) * ‖u‖ ^ 2 ≤ ‖u‖ := by linarith
    rcases eq_or_ne u 0 with rfl | hu0
    · simpa using (inv_nonneg.mpr (add_pos hc hα₀).le)
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h1 : (c + α₀) * ‖u‖ ≤ 1 := (mul_le_mul_iff_left₀ hun).mp (by nlinarith)
      calc ‖u‖ = (c + α₀)⁻¹ * ((c + α₀) * ‖u‖) := by
            field_simp [(add_pos hc hα₀).ne']
        _ ≤ (c + α₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (add_pos hc hα₀).le)
        _ = (c + α₀)⁻¹ := mul_one _
  have hH_lip := lipschitzOnWith_ball_of_innerRegularCoderivative_bound
    hH_locLip (inv_nonneg.mpr (add_pos hc hα₀).le) hH_coder
  have hG_pre : G ⁻¹' Metric.ball (G x₀) R ∈ 𝓝 x₀ :=
    (hG_cont.continuousAt (Metric.closedBall_mem_nhds x₀ hδ)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.ball_mem_nhds x₀ hδ) hG_pre)
  let δ' : ℝ := r₁ / 2
  have hδ' : 0 < δ' := half_pos hr₁
  have hδ'_sub : Metric.closedBall x₀ δ' ⊆ Metric.ball x₀ δ ∩ G ⁻¹' Metric.ball (G x₀) R :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  have hinj_cb : ∀ z₁ ∈ Metric.closedBall x₀ δ', ∀ z₂ ∈ Metric.closedBall x₀ δ',
      α₀ * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hz₁_ball : z₁ ∈ Metric.ball x₀ δ := (hδ'_sub hz₁).1
    have hz₂_ball : z₂ ∈ Metric.ball x₀ δ := (hδ'_sub hz₂).1
    have hGz₁ : G z₁ ∈ Metric.ball (G x₀) R := (hδ'_sub hz₁).2
    have hGz₂ : G z₂ ∈ Metric.ball (G x₀) R := (hδ'_sub hz₂).2
    have hHG1 : H (G z₁) = z₁ := (hG_inj.mono Metric.ball_subset_closedBall)
      (Function.invFunOn_mem ⟨z₁, hz₁_ball, rfl⟩) hz₁_ball
      (Function.invFunOn_eq ⟨z₁, hz₁_ball, rfl⟩)
    have hHG2 : H (G z₂) = z₂ := (hG_inj.mono Metric.ball_subset_closedBall)
      (Function.invFunOn_mem ⟨z₂, hz₂_ball, rfl⟩) hz₂_ball
      (Function.invFunOn_eq ⟨z₂, hz₂_ball, rfl⟩)
    have hdist := hH_lip.dist_le_mul (G z₁) hGz₁ (G z₂) hGz₂
    rw [hHG1, hHG2, dist_eq_norm, dist_eq_norm] at hdist
    have hG_lb : (c + α₀) * ‖z₁ - z₂‖ ≤ ‖G z₁ - G z₂‖ := by
      calc (c + α₀) * ‖z₁ - z₂‖ ≤ (c + α₀) * ((c + α₀)⁻¹ * ‖G z₁ - G z₂‖) :=
            mul_le_mul_of_nonneg_left hdist (add_pos hc hα₀).le
        _ = ‖G z₁ - G z₂‖ := by field_simp [(add_pos hc hα₀).ne']
    have hG_ub : ‖G z₁ - G z₂‖ ≤ ‖f z₁ - f z₂‖ + c * ‖z₁ - z₂‖ := by
      have hdiff : G z₁ - G z₂ = (f z₁ - f z₂) + c • (z₁ - z₂) := by
        dsimp [G]; rw [smul_sub]; abel
      rw [hdiff]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hc.le])
    linarith
  have hminj : isMetricallyInjectiveWithAround α₀ f x₀ :=
    isMetricallyInjectiveWithAround_iff.mpr ⟨hα₀, δ', hδ', hinj_cb⟩
  have hcoder_sph : ∀ z ∈ Metric.ball x₀ δ', ∀ w ∈ Metric.sphere (0 : E) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) w,
        α₀ ≤ ‖u‖ := by
    intro z hz w hw u hu
    have hzV : z ∈ V :=
      (hδ_sub (Metric.ball_subset_closedBall (hδ'_sub (Metric.ball_subset_closedBall hz)).1)).2
    have hbd := hcoder z hzV w u hu
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have huw : ⟪u, w⟫_ℝ ≤ ‖u‖ := by simpa [hw_norm] using real_inner_le_norm u w
    rw [hw_norm, one_pow, mul_one] at hbd
    exact hbd.trans huw
  have hf_cont_ball : ContinuousOn f (Metric.ball x₀ δ') := hf_cont.mono fun z hz ↦
    (hδ_sub (Metric.ball_subset_closedBall (hδ'_sub (Metric.ball_subset_closedBall hz)).1)).1.1.1
  have hlop : ENNReal.ofReal α₀ ≤ lopBound f x₀ :=
    ofReal_le_lopBound_of_innerRegularCoderivative_bound
      (Metric.ball_mem_nhds x₀ hδ') hf_cont_ball hα₀ hcoder_sph
  have hmreg : isMetricallyRegularAround f x₀ :=
    (isLinearlyOpenAround_iff_isMetricallyRegularAround f x₀).mp
      ((lopBound_pos_iff f x₀).mp ((ENNReal.ofReal_pos.mpr hα₀).trans_le hlop))
  have hf_inj_ball : Set.InjOn f (Metric.ball x₀ δ') := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hle := hinj_cb z₁ (Metric.ball_subset_closedBall hz₁)
      z₂ (Metric.ball_subset_closedBall hz₂)
    rw [hEq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα₀)
      (norm_nonneg _)))
  have hf_open : IsOpen (f '' Metric.ball x₀ δ') :=
    Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E)
      hf_cont_ball hf_inj_ball rfl
  have hsreg : isStronglyRegularAround f x₀ := by
    rw [isStronglyRegularAround_iff]
    refine ⟨hmreg, Metric.ball x₀ δ', Metric.ball_mem_nhds x₀ hδ',
      f '' Metric.ball x₀ δ', hf_open.mem_nhds ⟨x₀, Metric.mem_ball_self hδ', rfl⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, rfl⟩, fun x' ⟨hx', hx'eq⟩ ↦ hf_inj_ball hx' hx hx'eq⟩
  exact ⟨hsreg, hminj, hlop, ofReal_le_injBound hminj⟩

/-- **Theorem (`\label{in:Rcoderposcon}`, `Pall2.tex:1597-1639`, repaired constant)**:
if `f : E → E` on a finite-dimensional real inner product space is continuous, locally squared
hypomonotone everywhere, and satisfies `αx x * ‖v‖^2 ≤ ⟪u, v⟫_ℝ` for all
`u ∈ innerRegularCoderivative (fun t ↦ {f t}) z (f z) v` (`z ∈ closedBall x (ηx x)`) with
`αHat := ⨅ x, αx x > 0`, then `f` is strongly regular at every point with
`ENNReal.ofReal αHat ≤ lopBound f x` and `ENNReal.ofReal αHat ≤ injBound f x`, and `f` admits a
global inverse `finv : E → E` that is `αHat⁻¹`-Lipschitz. -/
theorem globallyInvertible_of_regularCoderivative_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hcont : Continuous f)
    (hhyp : ∀ x : E, isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (x, f x))
    {αx ηx : E → ℝ} (hαx : ∀ x : E, 0 < αx x) (hηx : ∀ x : E, 0 < ηx x)
    (hcoder : ∀ x : E, ∀ z ∈ Metric.closedBall x (ηx x), ∀ v : E,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) v,
        αx x * ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ)
    (hinf : 0 < ⨅ x : E, αx x) :
    let αHat : ℝ := ⨅ x : E, αx x
    (∀ x : E, isStronglyRegularAround f x ∧ ENNReal.ofReal αHat ≤ lopBound f x ∧
        ENNReal.ofReal αHat ≤ injBound f x) ∧
      ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal αHat⁻¹) finv := by
  intro αHat
  have hbdd : BddBelow (Set.range αx) := ⟨0, Set.forall_mem_range.mpr fun x ↦ (hαx x).le⟩
  have hpt : ∀ x : E, isStronglyRegularAround f x ∧ ENNReal.ofReal αHat ≤ lopBound f x ∧
      ENNReal.ofReal αHat ≤ injBound f x := fun x ↦ by
    have hα_le : αHat ≤ αx x := ciInf_le hbdd x
    have hsr := isStronglyRegularAround_of_regularCoderivative_pos
      ⟨Set.univ, Filter.univ_mem, hcont.continuousOn⟩ (hhyp x) hinf
      (Metric.closedBall_mem_nhds x (hηx x))
      (fun z hz v u hu ↦ (mul_le_mul_of_nonneg_right hα_le (sq_nonneg _)).trans
        (hcoder x z hz v u hu))
    exact ⟨hsr.1, hsr.2.2.1, hsr.2.2.2⟩
  have hinj : isLocallyInjective f :=
    isLocallyInjective_of_isStronglyRegularAround hcont fun x ↦ (hpt x).1
  have hinv_lt : ∀ α : ℝ, 0 < α → α < αHat →
      ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal α⁻¹) finv := fun α hα hlt ↦ by
    refine globallyInvertible_of_continuous_locallyInjective_coveringAt hcont hinj fun x ↦ ?_
    exact coveringAt_of_lt_lopBound hα
      ((ENNReal.ofReal_lt_ofReal_iff hinf).mpr hlt |>.trans_le (hpt x).2.1)
  obtain ⟨finv, hleft, hright, _⟩ := hinv_lt (αHat / 2) (half_pos hinf) (half_lt_self hinf)
  exact ⟨hpt, finv, hleft, hright, lipschitzWith_inv_of_forall_lt hinf hleft hinv_lt⟩

end RegularCoderivativeGlobalInversion

/-! ### 4. Point-Based Basic-Subdifferential Criterion (`Pall2.tex:1641-1661`) -/

section LimitingSubdiffCriterion

/-- Literal counterexample to the unscaled remark inequality (`Pall2.tex:1648-1652`):
on `id : ℝ → ℝ`, for every `α > 0`, taking `w = √(α / 2) ≠ 0` gives
`w ∈ innerLimitingSubdiff (fun z ↦ (⟪w, id z⟫_ℝ : EReal)) 0` with `⟪w, w⟫_ℝ = α / 2 < α`. -/
theorem remark_basicSubdiff_literal_counterexample :
    (∀ x : ℝ, VariationalAnalysis.LocallyLipschitzAt (id : ℝ → ℝ) x) ∧
      (∀ x : ℝ, isLocallySquaredHypomonotoneAt (fun t ↦ {id t}) (x, id x)) ∧
      (∀ α > (0 : ℝ), ∃ w ≠ (0 : ℝ),
        ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun z : ℝ ↦ (⟪w, id z⟫_ℝ : EReal)) 0, ⟪w, v⟫_ℝ < α) := by
  have hllip : ∀ x : ℝ, VariationalAnalysis.LocallyLipschitzAt (id : ℝ → ℝ) x := fun x ↦
    LipschitzWith.id.locallyLipschitzAt x
  have hhyp : ∀ x : ℝ, isLocallySquaredHypomonotoneAt (fun t ↦ {id t}) (x, id x) := fun x ↦
    isLocallySquaredHypomonotoneAt_of_locallyLipschitz (hllip x)
  refine ⟨hllip, hhyp, fun α hα ↦ ?_⟩
  let w : ℝ := Real.sqrt (α / 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (half_pos hα)
  have hw_mem : w ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : ℝ ↦ (⟪w, id z⟫_ℝ : EReal)) 0 := by
    apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    simp only [id_eq, sub_zero, inner_zero_right, zero_add]
    linarith [mul_nonneg hε.le (norm_nonneg y)]
  refine ⟨w, hw_pos.ne', w, hw_mem, ?_⟩
  rw [RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt (half_pos hα).le]
  linarith

private lemma smul_mem_innerFrechetSubdiff_inner_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x v : E} {w : F} {c : ℝ} (hc : 0 < c) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (⟪c • w, f z⟫_ℝ : EReal)) x ↔
      c⁻¹ • v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    EReal.coe_le_coe_iff, true_and, real_inner_smul_left]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h (c * ε) (mul_pos hc hε)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have h1 := hball y hy
    have hmul : c * (⟪w, f x⟫_ℝ + c⁻¹ * ⟪v, y - x⟫_ℝ - ε * ‖y - x‖) ≤ c * ⟪w, f y⟫_ℝ := by
      calc c * (⟪w, f x⟫_ℝ + c⁻¹ * ⟪v, y - x⟫_ℝ - ε * ‖y - x‖)
          = c * ⟪w, f x⟫_ℝ + (c * c⁻¹) * ⟪v, y - x⟫_ℝ - (c * ε) * ‖y - x‖ := by ring
        _ = c * ⟪w, f x⟫_ℝ + ⟪v, y - x⟫_ℝ - (c * ε) * ‖y - x‖ := by
            rw [mul_inv_cancel₀ hc.ne', one_mul]
        _ ≤ c * ⟪w, f y⟫_ℝ := h1
    exact (mul_le_mul_iff_right₀ hc).mp hmul
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h (ε / c) (div_pos hε hc)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have h1 := hball y hy
    have hmul := mul_le_mul_of_nonneg_left h1 hc.le
    calc c * ⟪w, f x⟫_ℝ + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖
        = c * (⟪w, f x⟫_ℝ + c⁻¹ * ⟪v, y - x⟫_ℝ - (ε / c) * ‖y - x‖) := by
          field_simp [hc.ne']
      _ ≤ c * ⟪w, f y⟫_ℝ := hmul

private lemma smul_mem_innerLimitingSubdiff_inner_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x v : E} {w : F} {c : ℝ} (hc : 0 < c) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪c • w, f z⟫_ℝ : EReal)) x ↔
      c⁻¹ • v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    true_and]
  constructor
  · rintro ⟨u, d, hmem, hu, hval, hd⟩
    refine ⟨u, fun n ↦ c⁻¹ • d n,
      fun n ↦ (smul_mem_innerFrechetSubdiff_inner_iff hc).mp (hmem n), hu, ?_, ?_⟩
    · simpa [Function.comp_def, real_inner_smul_left, hc.ne'] using hval.const_mul c⁻¹
    · exact hd.const_smul c⁻¹
  · rintro ⟨u, d, hmem, hu, hval, hd⟩
    refine ⟨u, fun n ↦ c • d n, fun n ↦ (smul_mem_innerFrechetSubdiff_inner_iff hc).mpr ?_,
      hu, ?_, ?_⟩
    · simpa [hc.ne'] using hmem n
    · simpa [Function.comp_def, real_inner_smul_left] using hval.const_mul c
    · simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using hd.const_smul c

/-- Quadratic scaling equivalence for the point-based limiting subdifferential criterion
(`Pall2.tex:1648-1652`, repairing the omitted factor `‖w‖ ^ 2`). -/
theorem forall_mem_sphere_innerLimitingSubdiff_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → E} {x : E} {αx : ℝ} :
    (∀ w ∈ Metric.sphere (0 : E) 1,
      ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x,
        αx ≤ ⟪w, v⟫_ℝ) ↔
      (∀ w : E,
        ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x,
          αx * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ) := by
  constructor
  · intro h w v hv
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · let c : ℝ := ‖w‖
      have hc : 0 < c := norm_pos_iff.mpr hw0
      let w₀ : E := c⁻¹ • w
      have hw₀_sph : w₀ ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        exact inv_mul_cancel₀ hc.ne'
      have hw_eq : c • w₀ = w := by dsimp [w₀]; rw [smul_inv_smul₀ hc.ne']
      have hv₀ : c⁻¹ • v ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w₀, f z⟫_ℝ : EReal)) x := by
        refine (smul_mem_innerLimitingSubdiff_inner_iff hc).mp ?_
        rwa [hw_eq]
      have hsph := h w₀ hw₀_sph (c⁻¹ • v) hv₀
      have hmul := mul_le_mul_of_nonneg_right hsph (sq_nonneg c)
      have hinner : ⟪w₀, c⁻¹ • v⟫_ℝ * c ^ 2 = ⟪w, v⟫_ℝ := by
        rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
        dsimp [c]
        field_simp [hc.ne']
      simpa [c, hinner] using hmul
  · intro h w hw v hv
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    simpa [hw_norm] using h w v hv

private lemma exists_closedBall_coderivative_bound_of_limitingSubdiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hllip : ∀ x : E, VariationalAnalysis.LocallyLipschitzAt f x)
    {αx : E → ℝ}
    (hsub : ∀ x : E, ∀ w : E,
      ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x,
        αx x * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ)
    {α₀ : ℝ} (hα₀_lt : ∀ x : E, α₀ < αx x) (x : E) :
    ∃ η > (0 : ℝ), ∀ z ∈ Metric.closedBall x η, ∀ v : E,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) v,
        α₀ * ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
  by_cases hsub_E : Subsingleton E
  · refine ⟨1, zero_lt_one, fun z _ v u _ ↦ ?_⟩
    rw [Subsingleton.elim v 0]
    simp
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub_E
    have hsph : ∃ η > (0 : ℝ), ∀ z ∈ Metric.closedBall x η,
        ∀ w ∈ Metric.sphere (0 : E) 1,
        ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) w,
          α₀ ≤ ⟪u, w⟫_ℝ := by
      by_contra hno
      push Not at hno
      choose z hz w hw u hu hlt using
        fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨K, r, hr, hLip⟩ := (hllip x).exists_ball_lipschitzOnWith
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      have hu_bd : ∀ k : ℕ, (w (k + N), u (k + N)) ∈
          Metric.sphere (0 : E) 1 ×ˢ Metric.closedBall (0 : E) (K : ℝ) := fun k ↦ by
        refine ⟨hw (k + N), Metric.mem_closedBall.mpr ?_⟩
        rw [dist_zero_right]
        have hk_lt : (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) < r := by
          have h1 : (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            gcongr; exact Nat.le_add_left N k
          exact h1.trans_lt hN
        have hz_ball : z (k + N) ∈ Metric.ball x r :=
          Metric.closedBall_subset_ball hk_lt (hz (k + N))
        have hu_lim : u (k + N) ∈ VariationalAnalysis.innerLimitingCoderivative
            (fun t ↦ {f t}) (z (k + N)) (f (z (k + N))) (w (k + N)) :=
          VariationalAnalysis.innerRegularCoderivative_subset_innerLimitingCoderivative
            _ _ _ _ (hu (k + N))
        have hbd := VariationalAnalysis.norm_le_of_mem_innerLimitingCoderivative
          (Metric.isOpen_ball.mem_nhds hz_ball) hLip hu_lim
        have hw_norm : ‖w (k + N)‖ = 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hw (k + N)
        simpa [hw_norm] using hbd
      have hcomp : IsCompact (Metric.sphere (0 : E) 1 ×ˢ Metric.closedBall (0 : E) (K : ℝ)) :=
        (isCompact_sphere (0 : E) 1).prod (isCompact_closedBall (0 : E) (K : ℝ))
      obtain ⟨⟨w₀, u₀⟩, ⟨hw₀_sph, _⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hu_bd
      have hw_lim : Tendsto (fun k ↦ w (φ k + N)) atTop (𝓝 w₀) :=
        (continuous_fst.tendsto (w₀, u₀)).comp hlim
      have hu_lim : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 u₀) :=
        (continuous_snd.tendsto (w₀, u₀)).comp hlim
      have hz_lim : Tendsto (fun k ↦ z (φ k + N)) atTop (𝓝 x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : dist (z (φ k + N)) x ≤ 1 / (((φ k + N : ℕ) : ℝ) + 1) :=
          Metric.mem_closedBall.mp (hz (φ k + N))
        have h2 : (1 : ℝ) / (((φ k + N : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr
          have := hφ.id_le k
          exact_mod_cast Nat.le_trans this (Nat.le_add_right _ N)
        exact h1.trans h2
      have hfz_lim : Tendsto (fun k ↦ f (z (φ k + N))) atTop (𝓝 (f x)) :=
        (hllip x).continuousAt.tendsto.comp hz_lim
      have hu₀_coder : u₀ ∈ VariationalAnalysis.innerLimitingCoderivative
          (fun t ↦ {f t}) x (f x) w₀ :=
        VariationalAnalysis.mem_innerLimitingCoderivative_of_tendsto
          (fun k ↦ VariationalAnalysis.innerRegularCoderivative_subset_innerLimitingCoderivative
            _ _ _ _ (hu (φ k + N)))
          hz_lim hfz_lim hw_lim hu_lim
      rw [VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner
        (hllip x) w₀] at hu₀_coder
      have hsub_x := hsub x w₀ u₀ hu₀_coder
      have hw₀_norm : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀_sph
      rw [hw₀_norm, one_pow, mul_one, real_inner_comm] at hsub_x
      have hlim_in : Tendsto (fun k ↦ ⟪u (φ k + N), w (φ k + N)⟫_ℝ) atTop (𝓝 ⟪u₀, w₀⟫_ℝ) :=
        hu_lim.inner hw_lim
      have hle_α₀ : ⟪u₀, w₀⟫_ℝ ≤ α₀ :=
        le_of_tendsto hlim_in (Eventually.of_forall fun k ↦ (hlt (φ k + N)).le)
      linarith [hα₀_lt x]
    obtain ⟨η, hη, hbd⟩ := hsph
    refine ⟨η, hη, fun z hz v u hu ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let c : ℝ := ‖v‖⁻¹
      have hc : 0 < c := inv_pos.mpr hv_pos
      have hv_sph : c • v ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
        exact inv_mul_cancel₀ hv_pos.ne'
      have hu_sc : c • u ∈
          VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) (c • v) :=
        VariationalAnalysis.smul_mem_innerRegularCoderivative hc.le hu
      have h1 := hbd z hz (c • v) hv_sph (c • u) hu_sc
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
      have hinner : ⟪c • u, c • v⟫_ℝ * ‖v‖ ^ 2 = ⟪u, v⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        dsimp [c]
        field_simp [hv_pos.ne']
      rwa [hinner] at hmul

/-- **Point-based basic-subdifferential global inversion criterion (`Pall2.tex:1641-1661`,
`[Mord18, Thm. 5.16]`, repaired with `‖w‖ ^ 2`)**: if `f : E → E` is locally Lipschitz
everywhere on a finite-dimensional real inner product space `E` and satisfies
`αx x * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ` for all `v ∈ innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x`
with `αHat := ⨅ x, αx x > 0`, then `f` is strongly regular everywhere with
`ENNReal.ofReal αHat ≤ lopBound f x` and `ENNReal.ofReal αHat ≤ injBound f x`, and admits a
global `αHat⁻¹`-Lipschitz inverse. -/
theorem globallyInvertible_of_limitingSubdiff_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hllip : ∀ x : E, VariationalAnalysis.LocallyLipschitzAt f x)
    {αx : E → ℝ} (hαx : ∀ x : E, 0 < αx x)
    (hsub : ∀ x : E, ∀ w : E,
      ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x,
        αx x * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ)
    (hinf : 0 < ⨅ x : E, αx x) :
    let αHat : ℝ := ⨅ x : E, αx x
    (∀ x : E, isStronglyRegularAround f x ∧ ENNReal.ofReal αHat ≤ lopBound f x ∧
        ENNReal.ofReal αHat ≤ injBound f x) ∧
      ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal αHat⁻¹) finv := by
  intro αHat
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hllip x).continuousAt
  have hhyp : ∀ x : E, isLocallySquaredHypomonotoneAt (fun t ↦ {f t}) (x, f x) := fun x ↦
    isLocallySquaredHypomonotoneAt_of_locallyLipschitz (hllip x)
  have hbdd : BddBelow (Set.range αx) := ⟨0, Set.forall_mem_range.mpr fun x ↦ (hαx x).le⟩
  have hres_lt : ∀ α₀ : ℝ, 0 < α₀ → α₀ < αHat →
      (∀ x : E, isStronglyRegularAround f x ∧ ENNReal.ofReal α₀ ≤ lopBound f x ∧
          ENNReal.ofReal α₀ ≤ injBound f x) ∧
        ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
          LipschitzWith (Real.toNNReal α₀⁻¹) finv := by
    intro α₀ hα₀ hlt
    have hex := exists_closedBall_coderivative_bound_of_limitingSubdiff hllip hsub
      (fun x ↦ hlt.trans_le (ciInf_le hbdd x))
    choose ηx hηx hcoder using hex
    have hres := globallyInvertible_of_regularCoderivative_pos hcont hhyp (fun _ ↦ hα₀) hηx
      hcoder (by simpa using hα₀)
    simpa [ciInf_const] using hres
  obtain ⟨hpt_half, finv, hleft, hright, _⟩ :=
    hres_lt (αHat / 2) (half_pos hinf) (half_lt_self hinf)
  have hsup : ∀ (x : E) (q : ℝ≥0∞), q < ENNReal.ofReal αHat →
      q ≤ lopBound f x ∧ q ≤ injBound f x := fun x q hq ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨zero_le, zero_le⟩
    · have hq_top : q ≠ ⊤ := (hq.trans_le le_top).ne
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      have hq_lt : q.toReal < αHat :=
        (ENNReal.ofReal_lt_ofReal_iff hinf).mp (by rwa [ENNReal.ofReal_toReal hq_top])
      rw [← ENNReal.ofReal_toReal hq_top]
      exact (hres_lt q.toReal hq_pos hq_lt).1 x |>.2
  have hpt : ∀ x : E, isStronglyRegularAround f x ∧ ENNReal.ofReal αHat ≤ lopBound f x ∧
      ENNReal.ofReal αHat ≤ injBound f x := fun x ↦
    ⟨(hpt_half x).1,
      le_of_forall_lt_imp_le_of_dense fun q hq ↦ (hsup x q hq).1,
      le_of_forall_lt_imp_le_of_dense fun q hq ↦ (hsup x q hq).2⟩
  exact ⟨hpt, finv, hleft, hright,
    lipschitzWith_inv_of_forall_lt hinf hleft fun α hα hlt ↦ (hres_lt α hα hlt).2⟩

/-- Non-smooth joint non-vacuity witness for `globallyInvertible_of_limitingSubdiff_pos` and
`globallyInvertible_of_regularCoderivative_pos`: `f x := x + |x| / 2` is not differentiable at
`0`, is locally Lipschitz everywhere, satisfies `(1 / 2) * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ` for all
`v ∈ innerLimitingSubdiff`, and admits a global `2`-Lipschitz inverse. -/
theorem nonSmooth_limitingSubdiff_globalInversion_witness :
    let f : ℝ → ℝ := fun x ↦ x + |x| / 2
    ¬ DifferentiableAt ℝ f 0 ∧
      (∀ x : ℝ, VariationalAnalysis.LocallyLipschitzAt f x) ∧
      (∀ x w : ℝ,
        ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x,
          (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ) ∧
      ((∀ x : ℝ, isStronglyRegularAround f x ∧ ENNReal.ofReal (1 / 2 : ℝ) ≤ lopBound f x ∧
          ENNReal.ofReal (1 / 2 : ℝ) ≤ injBound f x) ∧
        ∃ finv : ℝ → ℝ, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
          LipschitzWith (Real.toNNReal (1 / 2 : ℝ)⁻¹) finv) := by
  intro f
  have hndiff : ¬ DifferentiableAt ℝ f 0 := by
    intro hdiff
    have hd := hdiff.hasDerivAt
    have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 (3 / 2 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htp : 0 < t := ht
      dsimp [f]
      rw [zero_add, abs_zero, zero_div, add_zero, sub_zero, abs_of_pos htp]
      field_simp [htp.ne']
      ring
    have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 (1 / 2 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htn : t < 0 := ht
      dsimp [f]
      rw [zero_add, abs_zero, zero_div, add_zero, sub_zero, abs_of_neg htn]
      field_simp [htn.ne]
      ring
    have h1 := tendsto_nhds_unique hd.tendsto_slope_zero_right hr
    have h2 := tendsto_nhds_unique hd.tendsto_slope_zero_left hl
    linarith
  have hstep : ∀ s t : ℝ, s ≤ t →
      (1 / 2 : ℝ) * (t - s) ≤ f t - f s ∧ f t - f s ≤ (3 / 2 : ℝ) * (t - s) := by
    intro s t hst
    dsimp [f]
    rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg hs, abs_of_nonneg ht]; constructor <;> linarith
    · linarith
    · rw [abs_of_neg hs, abs_of_nonneg ht]; constructor <;> linarith
    · rw [abs_of_neg hs, abs_of_neg ht]; constructor <;> linarith
  have hLip : LipschitzWith (Real.toNNReal (3 / 2 : ℝ)) f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (by norm_num), Real.dist_eq, Real.dist_eq]
      rcases le_total x y with hxy | hyx
      · have h := hstep x y hxy
        rw [abs_sub_comm x y, abs_sub_comm (f x) (f y),
          abs_of_nonneg (sub_nonneg.mpr hxy),
          abs_of_nonneg (by linarith [h.1])]
        exact h.2
      · have h := hstep y x hyx
        rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (by linarith [h.1])]
        exact h.2
  have hllip : ∀ x : ℝ, VariationalAnalysis.LocallyLipschitzAt f x := fun x ↦
    hLip.locallyLipschitzAt x
  have hfrechet : ∀ z w v : ℝ,
      v ∈ VariationalAnalysis.innerFrechetSubdiff (fun t ↦ (⟪w, f t⟫_ℝ : EReal)) z →
        (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ := by
    intro z w v hv
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
    obtain ⟨_, _, hsub_ep⟩ := hv
    have hle_pos : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ, dist t z < δ →
        v * (t - z) ≤ w * (f t - f z) + ε * |t - z| := fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := hsub_ep ε hε
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have h1 := hball t ht
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at h1
      linarith
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    rcases le_or_gt 0 w with hw | hw
    · have hvw : (1 / 2 : ℝ) * w ≤ v := le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨δ, hδ, hball⟩ := hle_pos ε hε
        let h : ℝ := δ / 2
        have hh : 0 < h := half_pos hδ
        have hdist : dist (z - h) z < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
          exact half_lt_self hδ
        have h1 := hball (z - h) hdist
        rw [show z - h - z = -h by ring, abs_neg, abs_of_pos hh] at h1
        have h2 := (hstep (z - h) z (by linarith)).1
        have h3 := mul_le_mul_of_nonneg_left h2 hw
        have h4 : (1 / 2 : ℝ) * w * h ≤ (v + ε) * h := by linarith
        exact (mul_le_mul_iff_left₀ hh).mp h4
      nlinarith
    · have hvw : v ≤ (1 / 2 : ℝ) * w := le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨δ, hδ, hball⟩ := hle_pos ε hε
        let h : ℝ := δ / 2
        have hh : 0 < h := half_pos hδ
        have hdist : dist (z + h) z < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
          exact half_lt_self hδ
        have h1 := hball (z + h) hdist
        rw [add_sub_cancel_left, abs_of_pos hh] at h1
        have h2 := (hstep z (z + h) (by linarith)).1
        have h3 := mul_le_mul_of_nonpos_left h2 hw.le
        have h4 : v * h ≤ ((1 / 2 : ℝ) * w + ε) * h := by linarith
        exact (mul_le_mul_iff_left₀ hh).mp h4
      nlinarith
  have hlim : ∀ x w : ℝ,
      ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (⟪w, f z⟫_ℝ : EReal)) x,
        (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ := by
    intro x w v hv
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hv
    obtain ⟨_, _, u, d, hmem, _, _, hd⟩ := hv
    exact ge_of_tendsto (tendsto_const_nhds.inner hd)
      (Eventually.of_forall fun n ↦ hfrechet (u n) w (d n) (hmem n))
  have hres := globallyInvertible_of_limitingSubdiff_pos hllip
    (fun _ ↦ by norm_num : ∀ x : ℝ, (0 : ℝ) < 1 / 2) hlim (by simp [ciInf_const])
  exact ⟨hndiff, hllip, hlim, by simpa [ciInf_const] using hres⟩

end LimitingSubdiffCriterion

end Papers.arxiv_2309_12277
