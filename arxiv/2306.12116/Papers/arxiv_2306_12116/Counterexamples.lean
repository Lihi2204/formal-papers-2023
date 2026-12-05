module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/

public import Papers.arxiv_2306_12116.Defs

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

/-!
# Counterexamples for Omitted Hypotheses (`arXiv:2306.12116v1`)

Concrete counterexamples on canonical Euclidean and Wiener spaces demonstrating the necessity of
the conditions isolated in the formalization of Guangqiang Lan and Qi Liu, *"Mean square exponential
stability of numerical methods for stochastic differential delay equations"* (`arXiv:2306.12116v1`):

1. `lemma2_requires_eval_zero` (`main.tex:455-466`, Lemma 4.2):
   `Assumption21` alone does not yield linear growth of `modifiedTruncatedFun hΔ f` without
   `(f 0 0, g 0 0) = (0, 0)`.
2. `theorem2_requires_conditionChangshu` (`main.tex:475-477`, Theorem 4.4):
   `Assumption21` and `Assumption22` together with a valid `IsMTEMTruncationRate` do not imply
   `IsDiscreteMSES` of `mtemScheme` without `ConditionChangshu`.
3. `mtem_diag_pos_large_delta_false` (`main.tex:535`): the positivity inequality
   `1 - exp (-α * Δ) + (a_ii + 2 * L_h ^ 2 * Δ) * Δ > 0` fails for large `Δ > 0` with
   `L_h > 0` when `a_ii < 0`.
4. `assumptionDanbian_insufficient_without_diagonal` (`main.tex:135, 213-218`, Assumption 2.2):
   `AssumptionDanbian` with `L * θ * Δ < 1` does not guarantee bijectivity of
   the diagonal implicit step map `x ↦ x - (θ * Δ) • f x x` when `τ((k + 1)Δ) < Δ`.
5. `examples_delay_not_strictlyPos` (`main.tex:593, 685`): the delay functions in Examples 1 and 2
   vanish at `t = π / 2` and `t = 0` respectively, so neither satisfies `StrictlyPosBoundedDelay`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116

private lemma norm_toLp_fin1_one : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hnn : 0 ≤ ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ := norm_nonneg _
  nlinarith

/-! ### 1. Necessity of Vanishing at the Origin in Lemma 4.2 -/

section Lemma2Counterexample

/-- Constant unit drift on `EuclideanSpace ℝ (Fin 1)` violating `f 0 0 = 0`. -/
def f_ce1 (_ _ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional unfolding of `f_ce1`. -/
theorem f_ce1_def :
    f_ce1 = fun _ _ ↦ (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Pointwise evaluation of `f_ce1`. -/
@[simp]
theorem f_ce1_apply (x y : EuclideanSpace ℝ (Fin 1)) : f_ce1 x y = WithLp.toLp 2 ![1] := by rfl

/-- Zero diffusion on `EuclideanSpace ℝ (Fin 1)` paired with `f_ce1`. -/
def g_ce1 (_ _ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : EuclideanSpace ℝ (Fin 1) := 0

/-- Definitional unfolding of `g_ce1`. -/
theorem g_ce1_def :
    g_ce1 = fun (_ _ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
  rfl

/-- Pointwise evaluation of `g_ce1`. -/
@[simp]
theorem g_ce1_apply (x y : EuclideanSpace ℝ (Fin 1)) (l : Fin 1) : g_ce1 x y l = 0 := by rfl

/-- Counterexample for Lemma 4.2 (`main.tex:455-466`): `(f_ce1, g_ce1)` satisfies
`Assumption21`, yet for `hΔ = 1` no `L : ℝ` satisfies `‖modifiedTruncatedFun 1 f_ce1 x y‖ ≤
L * (‖x‖ + ‖y‖)` for all `x, y`. -/
theorem lemma2_requires_eval_zero :
    Assumption21 f_ce1 g_ce1 ∧
      ∀ L : ℝ, ¬ ∀ x y, ‖modifiedTruncatedFun (1 : ℝ) f_ce1 x y‖ ≤ L * (‖x‖ + ‖y‖) := by
  refine ⟨assumption21_iff.mpr fun R _ ↦ ⟨1, zero_lt_one, fun x y x' y' _ _ _ _ ↦ ?_⟩, ?_⟩
  · have hxy : 0 ≤ ‖x - x'‖ + ‖y - y'‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    simp only [f_ce1_apply, sub_self, norm_zero, one_mul, g_ce1_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact ⟨hxy, sq_nonneg _⟩
  · intro L hbd
    have h0 := hbd 0 0
    have hle : max ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ≤ (1 : ℝ) := by
      simp
    rw [modifiedTruncatedFun_of_le hle, f_ce1_apply, norm_toLp_fin1_one] at h0
    simp at h0
    linarith

end Lemma2Counterexample

/-! ### 2. Necessity of `ConditionChangshu` in Theorem 4.4 -/

section Theorem2Counterexample

/-- Linear drift `f_ce2 x y = x` on `EuclideanSpace ℝ (Fin 1)` violating `ConditionChangshu`. -/
def f_ce2 (x _ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x

/-- Definitional unfolding of `f_ce2`. -/
theorem f_ce2_def : f_ce2 = fun (x _ : EuclideanSpace ℝ (Fin 1)) ↦ x := by rfl

/-- Pointwise evaluation of `f_ce2`. -/
@[simp]
theorem f_ce2_apply (x y : EuclideanSpace ℝ (Fin 1)) : f_ce2 x y = x := by rfl

/-- Zero diffusion on `EuclideanSpace ℝ (Fin 1)` paired with `f_ce2`. -/
def g_ce2 (_ _ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : EuclideanSpace ℝ (Fin 1) := 0

/-- Definitional unfolding of `g_ce2`. -/
theorem g_ce2_def :
    g_ce2 = fun (_ _ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
  rfl

/-- Pointwise evaluation of `g_ce2`. -/
@[simp]
theorem g_ce2_apply (x y : EuclideanSpace ℝ (Fin 1)) (l : Fin 1) : g_ce2 x y l = 0 := by rfl

private lemma modifiedTruncatedFun_f_ce2 {hΔ : ℝ} (hhΔ : 0 < hΔ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    modifiedTruncatedFun hΔ f_ce2 x y = x := by
  by_cases hle : max ‖x‖ ‖y‖ ≤ hΔ
  · rw [modifiedTruncatedFun_of_le hle, f_ce2_apply]
  · have hgt : hΔ < max ‖x‖ ‖y‖ := lt_of_not_ge hle
    have hM_ne : max ‖x‖ ‖y‖ ≠ 0 := (hhΔ.trans hgt).ne'
    rw [modifiedTruncatedFun_of_gt hgt, f_ce2_apply, smul_smul]
    have hmul : (max ‖x‖ ‖y‖ / hΔ) * (hΔ / max ‖x‖ ‖y‖) = 1 := by
      field_simp [hhΔ.ne', hM_ne]
    rw [hmul, one_smul]

private lemma modifiedTruncatedFun_g_ce2 (hΔ : ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) (l : Fin 1) :
    modifiedTruncatedFun hΔ (fun u v ↦ g_ce2 u v l) x y = 0 := by
  by_cases hle : max ‖x‖ ‖y‖ ≤ hΔ
  · rw [modifiedTruncatedFun_of_le hle, g_ce2_apply]
  · rw [modifiedTruncatedFun_of_gt (lt_of_not_ge hle), g_ce2_apply, smul_zero]

private lemma mtem_f_ce2_not_isDiscreteMSES {Δ : ℝ} (hΔ_pos : 0 < Δ) :
    ¬ ∃ β > 0, IsDiscreteMSES (multiWienerMeasure (Fin 1)) Δ β
      (mtemScheme (fun k : Fin 1 ↦ multiWienerCoord k) 1 (fun _ ↦ 1)
        (fun _ ↦ ContinuousMap.const _ (WithLp.toLp 2 ![1])) f_ce2 g_ce2 (1 / Δ) Δ) := by
  intro ⟨β, hβ, hmses⟩
  obtain ⟨_, _, C, hC_pos, hC_bd⟩ := isDiscreteMSES_iff.mp hmses
  have hhΔ_pos : 0 < 1 / Δ := one_div_pos.mpr hΔ_pos
  let ξ : MultiWienerSpace (Fin 1) →
      C(Set.Icc (-((1 : ℝ≥0) : ℝ)) 0, EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ ContinuousMap.const _ (WithLp.toLp 2 ![1])
  let X := mtemScheme (fun k : Fin 1 ↦ multiWienerCoord k) 1 (fun _ ↦ 1) ξ f_ce2 g_ce2 (1 / Δ) Δ
  have hX_eq : ∀ k : ℕ, ∀ ω,
      X (k : ℤ) ω = ((1 + Δ) ^ k) • (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) := by
    intro k ω
    induction k with
    | zero =>
      dsimp only [X]
      rw [Nat.cast_zero, mtemScheme_nonpos le_rfl]
      dsimp only [ξ]
      rw [ContinuousMap.const_apply, pow_zero, one_smul]
    | succ k ih =>
      dsimp only [X] at ih ⊢
      rw [Nat.cast_succ, mtemScheme_succ (fun _ ↦ zero_le_one) hΔ_pos]
      rw [modifiedTruncatedFun_f_ce2 hhΔ_pos, ih]
      simp_rw [modifiedTruncatedFun_g_ce2, smul_zero, Finset.sum_const_zero, add_zero]
      rw [pow_succ', mul_smul, add_smul, one_smul]
  have hnorm_ge : ∀ k : ℕ, 1 ≤ ∫ ω, ‖X (k : ℤ) ω‖ ^ 2 ∂multiWienerMeasure (Fin 1) := by
    intro k
    have hpt : ∀ ω, ‖X (k : ℤ) ω‖ ^ 2 = (1 + Δ) ^ (2 * k) := fun ω ↦ by
      rw [hX_eq k ω, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) k),
        norm_toLp_fin1_one, mul_one, ← pow_mul, mul_comm k 2]
    simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact one_le_pow₀ (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log C / (β * Δ))
  have hβΔ_pos : 0 < β * Δ := mul_pos hβ hΔ_pos
  have hlog_lt : Real.log C < β * (k : ℝ) * Δ := by
    have := (div_lt_iff₀ hβΔ_pos).mp hk
    linarith
  have hC_lt : C < Real.exp (β * (k : ℝ) * Δ) := by
    rw [← Real.exp_log hC_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hexp_lt : C * Real.exp (-β * (k : ℝ) * Δ) < 1 := by
    calc C * Real.exp (-β * (k : ℝ) * Δ)
        < Real.exp (β * (k : ℝ) * Δ) * Real.exp (-β * (k : ℝ) * Δ) :=
          mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, show β * (k : ℝ) * Δ + -β * (k : ℝ) * Δ = 0 by ring,
          Real.exp_zero]
  have hge := hnorm_ge k
  dsimp only [X, ξ] at hge
  linarith [hge, hC_bd k]

/-- Counterexample for Theorem 4.4 (`main.tex:475-477`): `(f_ce2, g_ce2)` satisfies
`Assumption21`, `Assumption22` (with `a = ![![2]]`, `b = ![![0]]`), and has a monotone Lipschitz
bound `L_loc = 1` and truncation rate `h Δ = 1 / Δ` on `(0, 1]`, yet for every `Δ ∈ (0, 1]` the
MTEM scheme on `MultiWienerSpace (Fin 1)` is not mean-square exponentially stable. -/
theorem theorem2_requires_conditionChangshu :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 1 → ℝ≥0 → Ω → ℝ),
      let τ : ℝ≥0 := 1
      let τf : ℝ≥0 → ℝ := fun _ ↦ 1
      let ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin 1)) :=
        fun _ ↦ ContinuousMap.const _ (WithLp.toLp 2 ![1])
      let L_loc : ℝ → ℝ := fun _ ↦ 1
      let h : ℝ → ℝ := fun Δ ↦ 1 / Δ
      IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedDelay τ τf ∧
      BoundedInitialHistory ℱ τ ξ ∧
      Assumption21 f_ce2 g_ce2 ∧
      Assumption22 f_ce2 g_ce2 ∧
      MonotoneOn L_loc (Set.Ioi 0) ∧
      (∀ R : ℝ, 0 < R → 0 < L_loc R ∧
        ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
          ‖f_ce2 x y - f_ce2 x' y'‖ ≤ L_loc R * (‖x - x'‖ + ‖y - y'‖) ∧
            ∑ l : Fin 1, ‖g_ce2 x y l - g_ce2 x' y' l‖ ^ 2 ≤
              (L_loc R * (‖x - x'‖ + ‖y - y'‖)) ^ 2) ∧
      IsMTEMTruncationRate 1 L_loc h ∧
      (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, ¬ ∃ β > 0,
        IsDiscreteMSES P Δ β (mtemScheme B τ τf ξ f_ce2 g_ce2 (h Δ) Δ)) ∧
      ¬ ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (τ : ℝ) = (mBar : ℝ) * Δ →
          IsDiscreteMSES P Δ β (mtemScheme B τ τf ξ f_ce2 g_ce2 (h Δ) Δ) := by
  refine ⟨MultiWienerSpace (Fin 1), inferInstance, multiWienerMeasure (Fin 1),
    multiWienerFiltration (Fin 1), fun k ↦ multiWienerCoord k, ?_⟩
  dsimp only
  refine ⟨isFilteredIndepPreBrownian_multiWiener (Fin 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact boundedDelay_iff.mpr ⟨measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · refine boundedInitialHistory_iff.mpr ⟨stronglyMeasurable_const, 1, fun _ ↦ ?_⟩
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ norm_toLp_fin1_one.le
  · refine assumption21_iff.mpr fun R _ ↦ ⟨1, zero_lt_one, fun x y x' y' _ _ _ _ ↦ ?_⟩
    have hnorm : ‖x - x'‖ ≤ 1 * (‖x - x'‖ + ‖y - y'‖) := by
      linarith [norm_nonneg (y - y')]
    simp only [f_ce2_apply, g_ce2_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact ⟨hnorm, sq_nonneg _⟩
  · refine assumption22_iff.mpr ⟨![![2]], ![![0]], componentwiseKhasminskiiMatrix_iff.mpr
      ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun i j ↦ by
        fin_cases i; fin_cases j; norm_num,
      fun x y i ↦ ?_⟩⟩
    fin_cases i
    simp [f_ce2_apply, g_ce2_apply]
    linarith
  · intro _ _ _ _ _; exact le_rfl
  · intro R _
    refine ⟨zero_lt_one, fun x y x' y' _ _ _ _ ↦ ?_⟩
    have hnorm : ‖x - x'‖ ≤ 1 * (‖x - x'‖ + ‖y - y'‖) := by
      linarith [norm_nonneg (y - y')]
    simp only [f_ce2_apply, g_ce2_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact ⟨hnorm, sq_nonneg _⟩
  · refine isMTEMTruncationRate_iff.mpr ⟨zero_lt_one, fun Δ hΔ ↦ one_div_pos.mpr hΔ.1,
      fun Δ₁ hΔ₁ Δ₂ hΔ₂ hlt ↦ one_div_lt_one_div_of_lt hΔ₁.1 hlt, ?_, ?_⟩
    · simp_rw [one_div]; exact tendsto_inv_nhdsGT_zero
    · simp only [one_pow, one_mul]
      exact (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  · intro Δ hΔ
    exact mtem_f_ce2_not_isDiscreteMSES hΔ.1
  · intro ⟨β, hβ, Δ₀, hΔ₀, hfor⟩
    let mBar : ℕ := Nat.ceil (1 / Δ₀) + 1
    have hm_pos : (0 : ℝ) < mBar := by positivity
    let Δ : ℝ := 1 / (mBar : ℝ)
    have hΔ_pos : 0 < Δ := one_div_pos.mpr hm_pos
    have hm_cast : (mBar : ℝ) = (Nat.ceil (1 / Δ₀) : ℝ) + 1 := by simp [mBar]
    have h1_lt : 1 / Δ₀ < (mBar : ℝ) := by
      rw [hm_cast]
      linarith [Nat.le_ceil (1 / Δ₀)]
    have hΔ_le_Δ₀ : Δ ≤ Δ₀ := by
      rw [show Δ = 1 / (mBar : ℝ) from rfl, one_div_le hm_pos hΔ₀.1]
      exact h1_lt.le
    have hm_eq : ((1 : ℝ≥0) : ℝ) = (mBar : ℝ) * Δ := by
      simp only [NNReal.coe_one, Δ]; field_simp [hm_pos.ne']
    exact mtem_f_ce2_not_isDiscreteMSES hΔ_pos ⟨β, hβ, hfor Δ ⟨hΔ_pos, hΔ_le_Δ₀⟩ mBar hm_eq⟩

end Theorem2Counterexample

/-! ### 3. Failure of Diagonal Positivity for Large Stepsizes in Theorem 4.4 -/

section LargeDeltaCounterexample

/-- Counterexample for `main.tex:535`: when `a_ii = -1`, `β = 1`, `α = 2 > max |a_ii| β`,
`L_h = 1 / 10 > 0`, and `Δ = 2`, the positivity claim
`1 - exp (-α * Δ) + (a_ii + 2 * L_h ^ 2 * Δ) * Δ > 0` fails (`1 - exp (-4) - 1.92 < 0`). -/
theorem mtem_diag_pos_large_delta_false :
    let a_ii : ℝ := -1
    let α : ℝ := 2
    let β : ℝ := 1
    let L_h : ℝ := 1 / 10
    let Δ : ℝ := 2
    0 < β ∧ max |a_ii| β < α ∧ 0 < L_h ∧ 0 < Δ ∧
      ¬ (0 < 1 - Real.exp (-α * Δ) + (a_ii + 2 * L_h ^ 2 * Δ) * Δ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  norm_num at h
  linarith [Real.exp_pos (-4 : ℝ)]

end LargeDeltaCounterexample

/-! ### 4. Insufficiency of `AssumptionDanbian` Without Diagonal Condition -/

section DanbianCounterexample

/-- Drift `f_ce4 x y = -x + 3 • y` satisfying `AssumptionDanbian` with `L = 1`, whose diagonal
implicit step map `x ↦ x - (1 / 2) • f_ce4 x x` collapses to `0`. -/
def f_ce4 (x y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  -x + (3 : ℝ) • y

/-- Definitional unfolding of `f_ce4`. -/
theorem f_ce4_def :
    f_ce4 = fun (x y : EuclideanSpace ℝ (Fin 1)) ↦ -x + (3 : ℝ) • y := by rfl

/-- Pointwise evaluation of `f_ce4`. -/
@[simp]
theorem f_ce4_apply (x y : EuclideanSpace ℝ (Fin 1)) : f_ce4 x y = -x + (3 : ℝ) • y := by rfl

/-- Counterexample for `main.tex:135, 213-218`: `f_ce4` satisfies `AssumptionDanbian` with `L = 1`,
and for `θ = 1`, `Δ = 1 / 2` we have `L * θ * Δ = 1 / 2 < 1`, yet `x ↦ x - (θ * Δ) • f_ce4 x x`
is identically zero and therefore not injective or bijective. -/
theorem assumptionDanbian_insufficient_without_diagonal :
    let L : ℝ := 1
    let θ : ℝ := 1
    let Δ : ℝ := 1 / 2
    AssumptionDanbian f_ce4 ∧
      (0 < L ∧ ∀ x y x', ⟪x - x', f_ce4 x y - f_ce4 x' y⟫_ℝ ≤ L * ‖x - x'‖ ^ 2) ∧
      0 < θ ∧ 0 < Δ ∧ L * θ * Δ < 1 ∧
      ¬ Function.Injective (fun x ↦ x - (θ * Δ) • f_ce4 x x) ∧
      ¬ Function.Bijective (fun x ↦ x - (θ * Δ) • f_ce4 x x) := by
  have hdb : ∀ x y x', ⟪x - x', f_ce4 x y - f_ce4 x' y⟫_ℝ ≤ (1 : ℝ) * ‖x - x'‖ ^ 2 := by
    intro x y x'
    have hdiff : f_ce4 x y - f_ce4 x' y = -(x - x') := by
      simp only [f_ce4_apply]; abel
    rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, one_mul]
    linarith [sq_nonneg ‖x - x'‖]
  have hzero : ∀ x : EuclideanSpace ℝ (Fin 1), x - ((1 : ℝ) * (1 / 2)) • f_ce4 x x = 0 := by
    intro x
    ext i
    simp only [f_ce4_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
      smul_eq_mul, PiLp.zero_apply]
    ring
  have hnot_inj : ¬ Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦
      x - ((1 : ℝ) * (1 / 2)) • f_ce4 x x) := by
    intro hinj
    have h01 : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![1] :=
      hinj (by dsimp only; rw [hzero, hzero])
    have hnorm := congrArg norm h01
    rw [norm_zero, norm_toLp_fin1_one] at hnorm
    linarith
  exact ⟨assumptionDanbian_iff.mpr ⟨1, zero_lt_one, hdb⟩, ⟨zero_lt_one, hdb⟩, zero_lt_one,
    by norm_num, by norm_num, hnot_inj, fun hbij ↦ hnot_inj hbij.1⟩

end DanbianCounterexample

/-! ### 5. Non-Strict-Positivity of the Example 1 and Example 2 Delays -/

section DelayExamplesCounterexample

/-- Counterexample for `main.tex:593, 685`: the delays `τ₁(t) = (1/10) * (1 - |sin t|)` and
`τ₂(t) = (1/10) * |sin t|` are `BoundedDelay (1 / 10)` but vanish at `t = π / 2` and `t = 0`
respectively, hence neither satisfies `StrictlyPosBoundedDelay (1 / 10)`. -/
theorem examples_delay_not_strictlyPos :
    let τ : ℝ≥0 := ⟨1 / 10, by norm_num⟩
    let τ₁ : ℝ≥0 → ℝ := fun t ↦ (1 / 10 : ℝ) * (1 - |Real.sin (t : ℝ)|)
    let τ₂ : ℝ≥0 → ℝ := fun t ↦ (1 / 10 : ℝ) * |Real.sin (t : ℝ)|
    BoundedDelay τ τ₁ ∧ BoundedDelay τ τ₂ ∧
      ¬ StrictlyPosBoundedDelay τ τ₁ ∧ ¬ StrictlyPosBoundedDelay τ τ₂ := by
  let τ : ℝ≥0 := ⟨1 / 10, by norm_num⟩
  let τ₁ : ℝ≥0 → ℝ := fun t ↦ (1 / 10 : ℝ) * (1 - |Real.sin (t : ℝ)|)
  let τ₂ : ℝ≥0 → ℝ := fun t ↦ (1 / 10 : ℝ) * |Real.sin (t : ℝ)|
  have hm₁ : Measurable τ₁ :=
    ((continuous_const.sub (Real.continuous_sin.comp NNReal.continuous_coe).abs).const_mul
      (1 / 10 : ℝ)).measurable
  have hm₂ : Measurable τ₂ :=
    ((Real.continuous_sin.comp NNReal.continuous_coe).abs.const_mul (1 / 10 : ℝ)).measurable
  have hb₁ : BoundedDelay τ τ₁ := by
    refine boundedDelay_iff.mpr ⟨hm₁, fun t ↦ ⟨?_, ?_⟩⟩
    · have h1 := Real.abs_sin_le_one (t : ℝ)
      change 0 ≤ (1 / 10 : ℝ) * (1 - |Real.sin (t : ℝ)|)
      linarith
    · have h0 : 0 ≤ |Real.sin (t : ℝ)| := abs_nonneg _
      change (1 / 10 : ℝ) * (1 - |Real.sin (t : ℝ)|) ≤ (1 / 10 : ℝ)
      linarith
  have hb₂ : BoundedDelay τ τ₂ := by
    refine boundedDelay_iff.mpr ⟨hm₂, fun t ↦ ⟨?_, ?_⟩⟩
    · exact mul_nonneg (by norm_num) (abs_nonneg _)
    · have h1 := Real.abs_sin_le_one (t : ℝ)
      change (1 / 10 : ℝ) * |Real.sin (t : ℝ)| ≤ (1 / 10 : ℝ)
      linarith
  have hns₁ : ¬ StrictlyPosBoundedDelay τ τ₁ := by
    intro h
    have ht := (strictlyPosBoundedDelay_iff.mp h).2 ⟨Real.pi / 2, by positivity⟩
    have hval : τ₁ ⟨Real.pi / 2, by positivity⟩ = 0 := by
      dsimp only [τ₁]
      change (1 / 10 : ℝ) * (1 - |Real.sin (Real.pi / 2)|) = 0
      rw [Real.sin_pi_div_two]
      norm_num
    linarith [ht.1]
  have hns₂ : ¬ StrictlyPosBoundedDelay τ τ₂ := by
    intro h
    have ht := (strictlyPosBoundedDelay_iff.mp h).2 0
    have hval : τ₂ 0 = 0 := by simp [τ₂]
    linarith [ht.1]
  exact ⟨hb₁, hb₂, hns₁, hns₂⟩

end DelayExamplesCounterexample

end Papers.arxiv_2306_12116

end
end
