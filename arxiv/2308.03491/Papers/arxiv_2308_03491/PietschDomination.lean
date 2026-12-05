module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.BlochIdeals

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Weak* Unit Ball of $\widehat{\mathcal{B}}(\mathbb{D})$ and Pietsch Domination

Formalizes Section 1.4 of `arXiv:2308.03491v2` under standard Lean axioms:

1. **Weak* unit ball `WeakStarBlochUnitBall`**: the closed unit ball
   $B_{\widehat{\mathcal{B}}(\mathbb{D})}$ equipped with its weak* topology induced via
   $\widehat{\mathcal{B}}(\mathbb{D}) \simeq \mathcal{G}(\mathbb{D})^*$, proved compact Hausdorff
   (`CompactSpace`, `T2Space`).
2. **Pietsch domination (`Theorem 1.4`)**: equivalence between
   $p$-summing Bloch mappings ($1 \le p < \infty$) and integral domination against a regular Borel
   probability measure $\mu \in \mathcal{P}(B_{\widehat{\mathcal{B}}(\mathbb{D})})$, with
   infimum attainment $\pi_p^{\mathcal{B}}(f) = c_{\min}$.

## Main declarations

* `WeakStarBlochUnitBall`, `WeakStarBlochUnitBall.toWeakDualBallHomeomorph`,
  `WeakStarBlochUnitBall.continuous_deriv_eval`, `WeakStarBlochUnitBall.continuous_norm_deriv`.
* `IsPietschBlochDominated`, `pietsch_domination_iff` (`Theorem 1.4`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 1.4
(`\label{Pietsch}`, lines 348–408).
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Real

/-! ### 1. Weak* Compact Unit Ball of $\widehat{\mathcal{B}}(\mathbb{D})$ -/

/-- The closed unit ball $B_{\widehat{\mathcal{B}}(\mathbb{D})}$ equipped with the weak*
topology induced via $\widehat{\mathcal{B}}(\mathbb{D}) \simeq \mathcal{G}(\mathbb{D})^*$. -/
@[ext]
structure WeakStarBlochUnitBall where
  /-- The underlying normalized Bloch function in the closed unit ball. -/
  val : NormBlochSpace ℂ
  /-- Norm bound `‖val‖ ≤ 1`. -/
  norm_le_one : ‖val‖ ≤ 1

namespace WeakStarBlochUnitBall

/-- The zero function as an element of `WeakStarBlochUnitBall`. -/
noncomputable def zero : WeakStarBlochUnitBall := ⟨0, by simp⟩

@[simp] lemma zero_val : zero.val = 0 := by simp [zero]

noncomputable instance : Inhabited WeakStarBlochUnitBall := ⟨zero⟩

/-- Coercion to `closedBall (0 : NormBlochSpace ℂ) 1`. -/
@[expose] def toClosedBall (g : WeakStarBlochUnitBall) : closedBall (0 : NormBlochSpace ℂ) 1 :=
  ⟨g.val, mem_closedBall_zero_iff.mpr g.norm_le_one⟩

/-- Constructor from `closedBall (0 : NormBlochSpace ℂ) 1`. -/
@[expose] def ofClosedBall (g : closedBall (0 : NormBlochSpace ℂ) 1) : WeakStarBlochUnitBall :=
  ⟨g.1, mem_closedBall_zero_iff.mp g.2⟩

@[simp] lemma toClosedBall_ofClosedBall (g : closedBall (0 : NormBlochSpace ℂ) 1) :
    toClosedBall (ofClosedBall g) = g := rfl

@[simp] lemma ofClosedBall_toClosedBall (g : WeakStarBlochUnitBall) :
    ofClosedBall (toClosedBall g) = g := by cases g; rfl

/-- Map from `WeakStarBlochUnitBall` into the weak* unit ball of `(BlochFreeSpace)*`. -/
@[expose] noncomputable def toWeakDualBall (g : WeakStarBlochUnitBall) :
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ BlochFreeSpace) 1 :=
  ⟨StrongDual.toWeakDual (normBlochDualFreeEquiv g.val), by
    rw [mem_preimage, mem_closedBall_zero_iff]
    change ‖normBlochDualFreeEquiv g.val‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact g.norm_le_one⟩

/-- Inverse map from the weak* unit ball of `(BlochFreeSpace)*` to `WeakStarBlochUnitBall`. -/
@[expose] noncomputable def ofWeakDualBall
    (ψ : WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ BlochFreeSpace) 1) :
    WeakStarBlochUnitBall :=
  ⟨normBlochDualFreeEquiv.symm (WeakDual.toStrongDual ψ.1), by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp ψ.2⟩

private lemma toWeakDualBall_left_inv (g : WeakStarBlochUnitBall) :
    ofWeakDualBall (toWeakDualBall g) = g := by
  ext1
  exact normBlochDualFreeEquiv.symm_apply_apply g.val

private lemma toWeakDualBall_right_inv
    (ψ : WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ BlochFreeSpace) 1) :
    toWeakDualBall (ofWeakDualBall ψ) = ψ :=
  Subtype.ext <| DFunLike.ext _ _ fun γ ↦ DFunLike.congr_fun
    (normBlochDualFreeEquiv.apply_symm_apply (WeakDual.toStrongDual ψ.1)) γ

noncomputable instance instTopologicalSpace : TopologicalSpace WeakStarBlochUnitBall :=
  TopologicalSpace.induced toWeakDualBall inferInstance

/-- Homeomorphism between `WeakStarBlochUnitBall` and the closed unit ball of
`WeakDual ℂ BlochFreeSpace`. -/
noncomputable def toWeakDualBallHomeomorph :
    WeakStarBlochUnitBall ≃ₜ
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ BlochFreeSpace) 1 where
  toFun := toWeakDualBall
  invFun := ofWeakDualBall
  left_inv := toWeakDualBall_left_inv
  right_inv := toWeakDualBall_right_inv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    change Continuous (toWeakDualBall ∘ ofWeakDualBall)
    have heq : toWeakDualBall ∘ ofWeakDualBall = id := funext toWeakDualBall_right_inv
    rw [heq]; exact continuous_id

instance instCompactSpace : CompactSpace WeakStarBlochUnitBall :=
  have : CompactSpace
      (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ BlochFreeSpace) 1) :=
    isCompact_iff_compactSpace.mp
      (WeakDual.isCompact_closedBall (0 : StrongDual ℂ BlochFreeSpace) 1)
  toWeakDualBallHomeomorph.symm.compactSpace

instance instT2Space : T2Space WeakStarBlochUnitBall :=
  toWeakDualBallHomeomorph.isEmbedding.t2Space

noncomputable instance instMeasurableSpace : MeasurableSpace WeakStarBlochUnitBall :=
  borel WeakStarBlochUnitBall

instance instBorelSpace : BorelSpace WeakStarBlochUnitBall := ⟨rfl⟩

/-- Pointwise derivative evaluation `g ↦ deriv g.val z` is weak* continuous on
`WeakStarBlochUnitBall` for every `z ∈ ball (0 : ℂ) 1`. -/
theorem continuous_deriv_eval {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (fun g : WeakStarBlochUnitBall ↦ deriv g.val z) := by
  have heq : (fun g : WeakStarBlochUnitBall ↦ deriv g.val z) =
      fun g ↦ (toWeakDualBall g).1 (blochAtom hz) := by
    ext g
    exact (normBlochDualFreeEquiv_apply_blochAtom g.val hz).symm
  rw [heq]
  exact (WeakDual.eval_continuous (blochAtom hz)).comp
    (continuous_subtype_val.comp (continuous_induced_dom : Continuous toWeakDualBall))

/-- Pointwise derivative norm `g ↦ ‖deriv g.val z‖` is weak* continuous on
`WeakStarBlochUnitBall` for every `z ∈ ball (0 : ℂ) 1`. -/
theorem continuous_norm_deriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖) :=
  (continuous_deriv_eval hz).norm

end WeakStarBlochUnitBall

/-! ### 2. Pietsch Domination Theorem (`Theorem 1.4`) -/

section PietschDomination

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma one_sub_sq_pos_pm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma toReal_pos_pm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))

private lemma continuous_finset_sum_pm {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_pm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_pm s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `c ≥ 0` is a Pietsch domination constant for `f : ℂ → X` at exponent `1 ≤ p < ∞` if there
exists a regular Borel probability measure `μ` on `WeakStarBlochUnitBall` such that
`‖deriv f z‖ ≤ c * (∫ g, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)` for all `z ∈ 𝔻`. -/
def IsPietschBlochDominated (p : ℝ≥0∞) (f : ℂ → X) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ (μ : Measure WeakStarBlochUnitBall), IsProbabilityMeasure μ ∧ μ.Regular ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv f z‖ ≤
        c * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)

private lemma integrable_norm_deriv_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure WeakStarBlochUnitBall) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖ ^ p.toReal) μ := by
  have hr := toReal_pos_pm hp
  have hcont : Continuous (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖ ^ p.toReal) :=
    (WeakStarBlochUnitBall.continuous_norm_deriv hz).rpow_const (fun _ ↦ Or.inr hr.le)
  have hpos := one_sub_sq_pos_pm hz
  refine Integrable.mono' (integrable_const (((1 - ‖z‖ ^ 2)⁻¹) ^ p.toReal))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le
  rw [← one_div, le_div_iff₀' hpos]
  simpa using (g.val.one_sub_sq_mul_norm_deriv_le_norm hz).trans g.norm_le_one

private lemma isPSummingBlochBound_of_pietsch {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : ℂ → X} {c : ℝ} (hc : IsPietschBlochDominated p f c) :
    IsPSummingBlochBound p f c := by
  rcases hc with ⟨hc0, μ, hprob, _, hdom⟩
  have hr := toReal_pos_pm hp
  refine isPSummingBlochBound_iff.mpr ⟨hc0, fun n lam z ↦ ?_⟩
  rw [pSummingLHS_of_ne_top hp]
  have hint_i (i : Fin n) : Integrable
      (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) μ := by
    have hterm :
        (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) =
        fun g : WeakStarBlochUnitBall ↦ ‖lam i‖ ^ p.toReal * ‖deriv g.val (z i)‖ ^ p.toReal :=
      funext fun g ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    rw [hterm]
    exact (integrable_norm_deriv_rpow hp μ (z i).2).const_mul _
  have hint_sum : Integrable
      (fun g : WeakStarBlochUnitBall ↦
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) μ :=
    integrable_finset_sum_pm Finset.univ fun i _ ↦ hint_i i
  have hsum_le : ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal ≤
      c ^ p.toReal * ∫ g : WeakStarBlochUnitBall,
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ := by
    rw [integral_finset_sum_pm Finset.univ fun i _ ↦ hint_i i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint_nn : 0 ≤ ∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpt_i : ‖lam i‖ * ‖deriv f (z i)‖ ≤
        c * (‖lam i‖ * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
          (1 / p.toReal)) := by
      calc
        ‖lam i‖ * ‖deriv f (z i)‖
            ≤ ‖lam i‖ * (c * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
                (1 / p.toReal)) :=
              mul_le_mul_of_nonneg_left (hdom (z i).1 (z i).2) (norm_nonneg _)
        _ = c * (‖lam i‖ * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
              (1 / p.toReal)) := by ring
    calc
      (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal
          ≤ (c * (‖lam i‖ * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
              (1 / p.toReal))) ^ p.toReal :=
            Real.rpow_le_rpow (by positivity) hpt_i hr.le
      _ = c ^ p.toReal * (‖lam i‖ ^ p.toReal *
            ∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) := by
            rw [Real.mul_rpow hc0 (by positivity),
              Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hint_nn _),
              ← Real.rpow_mul hint_nn, one_div_mul_cancel hr.ne', Real.rpow_one]
      _ = c ^ p.toReal *
            ∫ g : WeakStarBlochUnitBall, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ := by
            congr 1
            have hterm :
                (fun g : WeakStarBlochUnitBall ↦
                  (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) =
                fun g : WeakStarBlochUnitBall ↦
                  ‖lam i‖ ^ p.toReal * ‖deriv g.val (z i)‖ ^ p.toReal :=
              funext fun g ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
            rw [hterm, integral_const_mul]
  have hint_le_rhs : ∫ g : WeakStarBlochUnitBall,
      ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ ≤
        pSummingRHS p lam z ^ p.toReal := by
    have hpt (g : WeakStarBlochUnitBall) :
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ≤
          pSummingRHS p lam z ^ p.toReal := by
      have h1 := pSummingLHS_le_pSummingRHS p lam z g.norm_le_one
      rw [pSummingLHS_of_ne_top hp] at h1
      have h2 := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) h1 hr.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr.ne', Real.rpow_one] at h2
    calc
      ∫ g : WeakStarBlochUnitBall, ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ
          ≤ ∫ _ : WeakStarBlochUnitBall, pSummingRHS p lam z ^ p.toReal ∂μ :=
            integral_mono_ae hint_sum (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = pSummingRHS p lam z ^ p.toReal := by simp
  calc
    (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (c ^ p.toReal * pSummingRHS p lam z ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (hsum_le.trans (mul_le_mul_of_nonneg_left hint_le_rhs (Real.rpow_nonneg hc0 _)))
            (div_nonneg zero_le_one hr.le)
    _ = c * pSummingRHS p lam z := by
          rw [Real.mul_rpow (Real.rpow_nonneg hc0 _)
              (Real.rpow_nonneg (pSummingRHS_nonneg p lam z) _),
            ← Real.rpow_mul hc0, ← Real.rpow_mul (pSummingRHS_nonneg p lam z),
            mul_one_div_cancel hr.ne', Real.rpow_one, Real.rpow_one]

private lemma pietsch_domination_of_isPSummingBloch {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : ℂ → X} (hf : IsPSummingBloch p f) :
    IsPietschBlochDominated p f (pSummingBlochConst p f) := by
  classical
  have hr := toReal_pos_pm hp
  set c₀ : ℝ := pSummingBlochConst p f
  have hc₀_nn : 0 ≤ c₀ := pSummingBlochConst_nonneg p f
  rcases hc₀_nn.eq_or_lt with hc₀_zero | hc₀_pos
  · let K := WeakStarBlochUnitBall
    let Λ₁ : (K →C_c ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun φ ↦ φ default
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        monotone' := fun _ _ h ↦ h default }
    let μ₀ : Measure K := RealRMK.rieszMeasure Λ₁
    have hμ₀_prob : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      let oneC : K →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace _⟩
      have hint1 : ∫ g : K, oneC g ∂μ₀ = 1 := RealRMK.integral_rieszMeasure Λ₁ oneC
      have hmeas_one : ∫ g : K, oneC g ∂μ₀ = μ₀.real Set.univ := by simp [oneC]
      rw [hmeas_one, measureReal_def] at hint1
      exact (ENNReal.toReal_eq_one_iff _).mp hint1
    refine ⟨hc₀_nn, μ₀, hμ₀_prob, inferInstance, fun z hz ↦ ?_⟩
    have hfz0 : ‖deriv f z‖ = 0 := by
      have h1 := one_sub_sq_mul_norm_deriv_le_pSummingBlochConst hf hz
      have hpos := one_sub_sq_pos_pm hz
      nlinarith [norm_nonneg (deriv f z)]
    rw [hfz0, ← hc₀_zero, zero_mul]
  · let K := WeakStarBlochUnitBall
    let U : Set C(K, ℝ) := {φ : C(K, ℝ) | ∀ g : K, 0 < φ g}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro φ hφ
      obtain ⟨gmin, _, hgmin⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
      have hmin_pos : 0 < φ gmin := hφ gmin
      refine ⟨φ gmin / 2, half_pos hmin_pos, fun ψ hψ g ↦ ?_⟩
      have hdist : ‖ψ - φ‖ < φ gmin / 2 := dist_eq_norm ψ φ ▸ hψ
      have hpt : |ψ g - φ g| < φ gmin / 2 :=
        (ContinuousMap.norm_coe_le_norm (ψ - φ) g).trans_lt hdist
      have hge : φ gmin ≤ φ g := hgmin (Set.mem_univ g)
      linarith [(abs_lt.mp hpt).1]
    have hU_conv : Convex ℝ U := by
      intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab g
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hφ₂ g
      · have h1 : 0 < a * φ₁ g := mul_pos ha_pos (hφ₁ g)
        have h2 : 0 ≤ b * φ₂ g := mul_nonneg hb (hφ₂ g).le
        change 0 < a * φ₁ g + b * φ₂ g; linarith
    let Φ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) : C(K, ℝ) :=
      { toFun := fun g : K ↦
          c₀⁻¹ ^ p.toReal * ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal -
            ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal
        continuous_toFun :=
          continuous_const.sub (continuous_finset_sum_pm Finset.univ fun i _ ↦
            (continuous_const.mul
              (WeakStarBlochUnitBall.continuous_norm_deriv (z i).2)).rpow_const
                (fun _ ↦ Or.inr hr.le)) }
    let S : Set C(K, ℝ) :=
      {ψ : C(K, ℝ) | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1), ψ = Φ n lam z}
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨n₁, lam₁, z₁, rfl⟩ _ ⟨n₂, lam₂, z₂, rfl⟩ a b ha hb hab
      let lam₃ : Fin (n₁ + n₂) → ℂ := Fin.addCases
        (fun i ↦ ((a ^ (1 / p.toReal) : ℝ) : ℂ) * lam₁ i)
        (fun j ↦ ((b ^ (1 / p.toReal) : ℝ) : ℂ) * lam₂ j)
      let z₃ : Fin (n₁ + n₂) → ball (0 : ℂ) 1 := Fin.addCases z₁ z₂
      refine ⟨n₁ + n₂, lam₃, z₃, ContinuousMap.ext fun g ↦ ?_⟩
      change a * (Φ n₁ lam₁ z₁ g) + b * (Φ n₂ lam₂ z₂ g) = Φ (n₁ + n₂) lam₃ z₃ g
      dsimp only [Φ, ContinuousMap.coe_mk]
      have hterm1' (x : Fin n₁ → ℝ) (hx : ∀ i, 0 ≤ x i) :
          ∑ i : Fin n₁, (‖lam₃ (Fin.castAdd n₂ i)‖ * x i) ^ p.toReal =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * x i) ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [lam₃]
        rw [Fin.addCases_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ha _), mul_assoc,
          Real.mul_rpow (Real.rpow_nonneg ha _) (mul_nonneg (norm_nonneg _) (hx i)),
          ← Real.rpow_mul ha, one_div_mul_cancel hr.ne', Real.rpow_one]
      have hterm2' (y : Fin n₂ → ℝ) (hy : ∀ j, 0 ≤ y j) :
          ∑ j : Fin n₂, (‖lam₃ (Fin.natAdd n₁ j)‖ * y j) ^ p.toReal =
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * y j) ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [lam₃]
        rw [Fin.addCases_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hb _), mul_assoc,
          Real.mul_rpow (Real.rpow_nonneg hb _) (mul_nonneg (norm_nonneg _) (hy j)),
          ← Real.rpow_mul hb, one_div_mul_cancel hr.ne', Real.rpow_one]
      have hsum_g :
          ∑ i : Fin (n₁ + n₂), (‖lam₃ i‖ * ‖deriv g.val (z₃ i)‖) ^ p.toReal =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv g.val (z₁ i)‖) ^ p.toReal +
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv g.val (z₂ j)‖) ^ p.toReal := by
        rw [Fin.sum_univ_add]
        have hl : (∑ i : Fin n₁,
            (‖lam₃ (Fin.castAdd n₂ i)‖ * ‖deriv g.val (z₃ (Fin.castAdd n₂ i))‖) ^ p.toReal) =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv g.val (z₁ i)‖) ^ p.toReal := by
          simp_rw [show ∀ i : Fin n₁, z₃ (Fin.castAdd n₂ i) = z₁ i from
            fun i ↦ Fin.addCases_left i]
          exact hterm1' _ (fun _ ↦ norm_nonneg _)
        have hr2 : (∑ j : Fin n₂,
            (‖lam₃ (Fin.natAdd n₁ j)‖ * ‖deriv g.val (z₃ (Fin.natAdd n₁ j))‖) ^ p.toReal) =
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv g.val (z₂ j)‖) ^ p.toReal := by
          simp_rw [show ∀ j : Fin n₂, z₃ (Fin.natAdd n₁ j) = z₂ j from
            fun j ↦ Fin.addCases_right j]
          exact hterm2' _ (fun _ ↦ norm_nonneg _)
        rw [hl, hr2]
      have hsum_f :
          ∑ i : Fin (n₁ + n₂), (‖lam₃ i‖ * ‖deriv f (z₃ i)‖) ^ p.toReal =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv f (z₁ i)‖) ^ p.toReal +
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv f (z₂ j)‖) ^ p.toReal := by
        rw [Fin.sum_univ_add]
        have hl : (∑ i : Fin n₁,
            (‖lam₃ (Fin.castAdd n₂ i)‖ * ‖deriv f (z₃ (Fin.castAdd n₂ i))‖) ^ p.toReal) =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv f (z₁ i)‖) ^ p.toReal := by
          simp_rw [show ∀ i : Fin n₁, z₃ (Fin.castAdd n₂ i) = z₁ i from
            fun i ↦ Fin.addCases_left i]
          exact hterm1' _ (fun _ ↦ norm_nonneg _)
        have hr2 : (∑ j : Fin n₂,
            (‖lam₃ (Fin.natAdd n₁ j)‖ * ‖deriv f (z₃ (Fin.natAdd n₁ j))‖) ^ p.toReal) =
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv f (z₂ j)‖) ^ p.toReal := by
          simp_rw [show ∀ j : Fin n₂, z₃ (Fin.natAdd n₁ j) = z₂ j from
            fun j ↦ Fin.addCases_right j]
          exact hterm2' _ (fun _ ↦ norm_nonneg _)
        rw [hl, hr2]
      rw [hsum_g, hsum_f]; ring
    have hdisj : Disjoint S U := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, lam, z, rfl⟩ hmemU
      let H : C(K, ℝ) :=
        { toFun := fun g : K ↦ ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal
          continuous_toFun := continuous_finset_sum_pm Finset.univ fun i _ ↦
            (continuous_const.mul
              (WeakStarBlochUnitBall.continuous_norm_deriv (z i).2)).rpow_const
                (fun _ ↦ Or.inr hr.le) }
      obtain ⟨gmax, _, hgmax⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty H.continuous.continuousOn
      have hstrict :
          H gmax < c₀⁻¹ ^ p.toReal * ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal := by
        have h1 := hmemU gmax
        dsimp only [Φ, H, ContinuousMap.coe_mk] at h1 ⊢
        linarith
      have hrhs_le_H : pSummingRHS p lam z ^ p.toReal ≤ H gmax := by
        have hHmax_nn : 0 ≤ H gmax :=
          Finset.sum_nonneg (s := Finset.univ)
            (f := fun i : Fin n ↦ (‖lam i‖ * ‖deriv gmax.val (z i)‖) ^ p.toReal)
            fun _ _ ↦ by positivity
        have hrhs_le : pSummingRHS p lam z ≤ H gmax ^ (1 / p.toReal) := by
          rw [pSummingRHS_def]
          refine ciSup_le fun g ↦ ?_
          rw [pSummingLHS_of_ne_top hp]
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (hgmax (Set.mem_univ (WeakStarBlochUnitBall.ofClosedBall g)))
            (div_nonneg zero_le_one hr.le)
        have h2 := Real.rpow_le_rpow (pSummingRHS_nonneg p lam z) hrhs_le hr.le
        rwa [← Real.rpow_mul hHmax_nn, one_div_mul_cancel hr.ne', Real.rpow_one] at h2
      have hdom :=
        (isPSummingBlochBound_iff.mp (isPSummingBlochBound_pSummingBlochConst hf)).2 n lam z
      rw [pSummingLHS_of_ne_top hp] at hdom
      have hdom_rpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hdom hr.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr.ne', Real.rpow_one,
        Real.mul_rpow hc₀_nn (pSummingRHS_nonneg p lam z)] at hdom_rpow
      have hmul :=
        mul_le_mul_of_nonneg_left hdom_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc₀_nn) p.toReal)
      rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hc₀_nn) hc₀_nn,
        inv_mul_cancel₀ hc₀_pos.ne', Real.one_rpow, one_mul] at hmul
      linarith
    obtain ⟨Λ, u, hU_lt, hS_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hS_conv hdisj.symm
    have h0_mem : (0 : C(K, ℝ)) ∈ S :=
      ⟨0, fun _ ↦ 0, fun _ ↦ ⟨0, mem_ball_self zero_lt_one⟩, ContinuousMap.ext fun g ↦ by
        simp [Φ]⟩
    have hu_le_zero : u ≤ 0 := by
      have h1 := hS_ge 0 h0_mem; rw [map_zero] at h1; exact h1
    have hΛ_nonpos_of_nonneg : ∀ φ : C(K, ℝ), (∀ g : K, 0 ≤ φ g) → Λ φ ≤ u := by
      intro φ hφ
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε_pos : 0 < ε / (|Λ 1| + 1) := div_pos hε (by positivity)
      have hmem : φ + (ε / (|Λ 1| + 1)) • (1 : C(K, ℝ)) ∈ U := fun g ↦ by
        change 0 < φ g + (ε / (|Λ 1| + 1)) * 1; linarith [hφ g]
      have hlt := (hU_lt _ hmem).le
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hbound : -(ε / (|Λ 1| + 1) * Λ 1) ≤ ε := by
        calc
          -(ε / (|Λ 1| + 1) * Λ 1) = (ε / (|Λ 1| + 1)) * (-Λ 1) := by ring
          _ ≤ (ε / (|Λ 1| + 1)) * |Λ 1| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
          _ ≤ (ε / (|Λ 1| + 1)) * (|Λ 1| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ = ε := div_mul_cancel₀ _ (by positivity)
      linarith
    have hnegΛ1_pos : 0 < -Λ 1 := by
      have h1 : Λ 1 < u := hU_lt (1 : C(K, ℝ)) (fun _ ↦ zero_lt_one)
      linarith
    have hS_nonneg : ∀ ψ ∈ S, 0 ≤ Λ ψ := by
      rintro _ ⟨n, lam, z, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_pos : 0 < (|u| + 1) / ε := div_pos (by positivity) hε
      let lam_t : Fin n → ℂ := fun i ↦ ((((|u| + 1) / ε) ^ (1 / p.toReal) : ℝ) : ℂ) * lam i
      have hscale : ((|u| + 1) / ε) • Φ n lam z = Φ n lam_t z := by
        refine ContinuousMap.ext fun g ↦ ?_
        change ((|u| + 1) / ε) * (Φ n lam z g) = Φ n lam_t z g
        dsimp only [Φ, ContinuousMap.coe_mk]
        have hterm (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
            ∑ i : Fin n, (‖lam_t i‖ * x i) ^ p.toReal =
              ((|u| + 1) / ε) * ∑ i : Fin n, (‖lam i‖ * x i) ^ p.toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [lam_t]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
            mul_assoc,
            Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (mul_nonneg (norm_nonneg _) (hx i)),
            ← Real.rpow_mul ht_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
        rw [hterm _ (fun _ ↦ norm_nonneg _), hterm _ (fun _ ↦ norm_nonneg _)]; ring
      have hge := hS_ge (Φ n lam_t z) ⟨n, lam_t, z, rfl⟩
      rw [← hscale, map_smul, smul_eq_mul] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (div_nonneg hε.le (by positivity : 0 ≤ |u| + 1))
      have hcancel : ε / (|u| + 1) * ((|u| + 1) / ε * Λ (Φ n lam z)) = Λ (Φ n lam z) := by
        field_simp [hε.ne', (by positivity : |u| + 1 ≠ 0)]
      have hbound : -ε ≤ ε / (|u| + 1) * u := by
        calc
          -ε = ε / (|u| + 1) * (-(|u| + 1)) := by field_simp [(by positivity : |u| + 1 ≠ 0)]
          _ ≤ ε / (|u| + 1) * (-|u|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ ε / (|u| + 1) * u := mul_le_mul_of_nonneg_left (neg_abs_le u) (by positivity)
      linarith
    let Λ_pos : (K →C_c ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun φ ↦ (-Λ 1)⁻¹ * (-Λ φ.toContinuousMap)
        map_add' := fun φ ψ ↦ by
          change (-Λ 1)⁻¹ * (-Λ (φ.toContinuousMap + ψ.toContinuousMap)) = _
          rw [map_add]; ring
        map_smul' := fun r φ ↦ by
          change (-Λ 1)⁻¹ * (-Λ (r • φ.toContinuousMap)) =
            r * ((-Λ 1)⁻¹ * (-Λ φ.toContinuousMap))
          rw [map_smul, smul_eq_mul]; ring
        monotone' := fun φ ψ hφψ ↦ by
          change (-Λ 1)⁻¹ * (-Λ φ.toContinuousMap) ≤ (-Λ 1)⁻¹ * (-Λ ψ.toContinuousMap)
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnegΛ1_pos.le)
          have hsub : Λ (ψ.toContinuousMap - φ.toContinuousMap) ≤ u :=
            hΛ_nonpos_of_nonneg _ fun g ↦ sub_nonneg.mpr (hφψ g)
          rw [map_sub] at hsub
          linarith }
    let μ : Measure K := RealRMK.rieszMeasure Λ_pos
    have hμ_prob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      let oneC : K →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace _⟩
      have hint1 : ∫ g : K, oneC g ∂μ = 1 := by
        rw [RealRMK.integral_rieszMeasure Λ_pos oneC]
        change (-Λ 1)⁻¹ * (-Λ 1) = 1
        exact inv_mul_cancel₀ hnegΛ1_pos.ne'
      have hmeas_one : ∫ g : K, oneC g ∂μ = μ.real Set.univ := by simp [oneC]
      rw [hmeas_one, measureReal_def] at hint1
      exact (ENNReal.toReal_eq_one_iff _).mp hint1
    refine ⟨hc₀_nn, ⟨μ, hμ_prob, inferInstance, fun z hz ↦ ?_⟩⟩
    let ψz : K →C_c ℝ :=
      ⟨Φ 1 (fun _ ↦ 1) (fun _ ↦ ⟨z, hz⟩), HasCompactSupport.of_compactSpace _⟩
    have hint_ψz : 0 ≥ ∫ g : K, ψz g ∂μ := by
      rw [RealRMK.integral_rieszMeasure Λ_pos ψz]
      change (-Λ 1)⁻¹ * (-Λ (Φ 1 (fun _ ↦ 1) (fun _ ↦ ⟨z, hz⟩))) ≤ 0
      have hnonneg := hS_nonneg _ ⟨1, fun _ ↦ 1, fun _ ↦ ⟨z, hz⟩, rfl⟩
      nlinarith [inv_nonneg.mpr hnegΛ1_pos.le]
    have hψz_eq : (ψz : K → ℝ) =
        fun g : K ↦ c₀⁻¹ ^ p.toReal * ‖deriv f z‖ ^ p.toReal - ‖deriv g.val z‖ ^ p.toReal :=
      funext fun g ↦ by simp [ψz, Φ]
    have hint_diff :
        ∫ g : K, (c₀⁻¹ ^ p.toReal * ‖deriv f z‖ ^ p.toReal -
          ‖deriv g.val z‖ ^ p.toReal) ∂μ ≤ 0 := by
      simpa [hψz_eq] using hint_ψz
    rw [integral_sub (integrable_const _) (integrable_norm_deriv_rpow hp μ hz),
      integral_const, probReal_univ, one_smul] at hint_diff
    have hint_nn : 0 ≤ ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hrpow_le :
        ‖deriv f z‖ ^ p.toReal ≤ c₀ ^ p.toReal * ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ := by
      have h1 :
          c₀⁻¹ ^ p.toReal * ‖deriv f z‖ ^ p.toReal ≤ ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc₀_nn p.toReal)
      rwa [← mul_assoc, ← Real.mul_rpow hc₀_nn (inv_nonneg.mpr hc₀_nn),
        mul_inv_cancel₀ hc₀_pos.ne', Real.one_rpow, one_mul] at h2
    calc
      ‖deriv f z‖ = (‖deriv f z‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ (c₀ ^ p.toReal * ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow_le
            (div_nonneg zero_le_one hr.le)
      _ = c₀ * (∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hc₀_nn _) hint_nn,
            ← Real.rpow_mul hc₀_nn, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- **Theorem 1.4 (`\label{Pietsch}`, Pietsch Domination)**: For `1 ≤ p < ∞` and
`f : NormBlochSpace X`, `f` is $p$-summing Bloch if and only if it satisfies Pietsch domination
against some regular Borel probability measure on `WeakStarBlochUnitBall`, and the infimum of
Pietsch domination constants equals `pSummingBlochConst p f` and is attained. -/
theorem pietsch_domination_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : NormBlochSpace X) :
    (IsPSummingBloch p f ↔ ∃ c : ℝ, IsPietschBlochDominated p f c) ∧
      (IsPSummingBloch p f →
        IsPietschBlochDominated p f (pSummingBlochConst p f) ∧
          sInf {c : ℝ | IsPietschBlochDominated p f c} = pSummingBlochConst p f) := by
  refine ⟨⟨fun hf ↦ ⟨pSummingBlochConst p f, pietsch_domination_of_isPSummingBloch hp hf⟩,
      fun ⟨c, hc⟩ ↦ isPSummingBloch_iff.mpr
        ⟨f.differentiableOn, c, isPSummingBlochBound_of_pietsch hp hc⟩⟩,
    fun hf ↦ ?_⟩
  have hatt := pietsch_domination_of_isPSummingBloch hp hf
  refine ⟨hatt, le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hatt) ?_⟩
  refine le_csInf ⟨pSummingBlochConst p f, hatt⟩ fun c hc ↦ ?_
  exact pSummingBlochConst_le_of_bound (isPSummingBlochBound_of_pietsch hp hc)

end PietschDomination

end Papers.arxiv_2308_03491
