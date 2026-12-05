module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import Papers.arxiv_2302_09538.Properties

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Classical Morrey Space Embeddings and Properness of Inclusions

This module formalizes the classical Morrey and central Morrey embedding properties and the
strictness (properness) of both inclusions on `ℝ^n` under standard Lean axioms:

* **Volume-normalized classical Morrey seminorm and canonical Morrey bridge**:
  `classicalMorreyBallENorm`, `classicalMorreyENorm`, `memMorrey_iff_classicalMorreyENorm_lt_top`,
  and `memCentralMorreyOrlicz_powerYoung_of_memMorrey`, bridging volume-normalized open-ball Morrey
  seminorms on `EuclideanSpace ℝ (Fin n)` with `MeasureTheory.MemMorrey` and
  `MemCentralMorreyOrlicz (powerYoung p)`.
* **Classical Morrey embedding with constant `1`**: `classicalMorreyBallENorm_le`,
  `classicalMorreyENorm_le`, `classical_morrey_embedding`, and `classical_morrey_embedding_lt_one`,
  establishing `M^{q, μ}(ℝ^n) ↪ M^{p, λ}(ℝ^n)` with norm constant `1` when `1 ≤ p ≤ q` and
  `(1 - λ) / p = (1 - μ) / q`.
* **Properness of both classical and central Morrey inclusions**:
  `not_embeddingCondII_power_of_lt`, `exists_memCentralMorrey_not_memCentralMorrey` (derived from
  the Orlicz inclusion characterization), the simultaneous sparse unit-ball indicator construction
  `morreySparseCenter`, `morreySparseSet`, `morreySparseIndicator`,
  `memMorrey_morreySparseIndicator`, `not_memCentralMorreyOrlicz_morreySparseIndicator`,
  `exists_memMorrey_not_memMorrey`, and `classical_embeddings_and_properness`, separating both
  `M^{q, μ}(ℝ^n) ⊊ M^{p, λ}(ℝ^n)` and `M^{q, μ}(0) ⊊ M^{p, λ}(0)` simultaneously when
  `0 ≤ μ < λ < 1`.

## Source correspondence

Corresponds to `arXiv:2302.09538v1` (`main.tex`, Section 3,
`\eqref{embeddings}`, lines 645–655), completing the classical Morrey and central Morrey inclusion
statements alongside `Papers.arxiv_2302_09538.Properties`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section ClassicalMorreyBridge

private lemma ball_volume_center_eq_ofReal {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    volume (Metric.ball x₀ r) =
      ENNReal.ofReal
        (r ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
  have h1_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hhaar :=
    Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ hr
  rw [finrank_euclideanSpace_fin] at hhaar
  conv_lhs =>
    rw [hhaar, ← ENNReal.ofReal_toReal h1_top, ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]

private lemma unit_ball_volume_toReal_pos (n : ℕ) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Volume-normalized classical Morrey functional on the open ball `B(x₀, r) ⊆ ℝ^n`, equal to
`|B(x₀, r)| ^ (-λ / p) * ‖f‖_{L^p(B(x₀, r))}` for `r > 0` and `0` for `r ≤ 0`. -/
def classicalMorreyBallENorm {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (p lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → E) : ℝ≥0∞ :=
  if r ≤ 0 then 0
  else volume (Metric.ball x₀ r) ^ (-lam / p) *
    eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r))

/-- Definitional unfolding of `classicalMorreyBallENorm`. -/
theorem classicalMorreyBallENorm_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (p lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    classicalMorreyBallENorm p lam x₀ r f =
      if r ≤ 0 then 0
      else volume (Metric.ball x₀ r) ^ (-lam / p) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) := by
  rfl

/-- Evaluation of `classicalMorreyBallENorm` for nonpositive radius `r ≤ 0`. -/
@[simp, grind =]
theorem classicalMorreyBallENorm_of_nonpos {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : r ≤ 0)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    classicalMorreyBallENorm p lam x₀ r f = 0 := by
  rw [classicalMorreyBallENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Evaluation of `classicalMorreyBallENorm` for positive radius `r > 0`. -/
theorem classicalMorreyBallENorm_of_pos {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    classicalMorreyBallENorm p lam x₀ r f =
      volume (Metric.ball x₀ r) ^ (-lam / p) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) := by
  rw [classicalMorreyBallENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h)]

/-- The classical Morrey ball functional vanishes on the zero function. -/
@[simp, grind =]
theorem classicalMorreyBallENorm_zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (p lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    classicalMorreyBallENorm p lam x₀ r (0 : EuclideanSpace ℝ (Fin n) → E) = 0 := by
  rw [classicalMorreyBallENorm_def]
  split_ifs <;> simp

/-- At center `x₀ = 0`, `classicalMorreyBallENorm p lam 0 r f` coincides with the Orlicz ball
seminorm `centralMorreyBallENorm (powerYoung p) lam r f` when `1 ≤ p`. -/
theorem classicalMorreyBallENorm_zero_center {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (lam r : ℝ) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r))) :
    classicalMorreyBallENorm p lam 0 r f = centralMorreyBallENorm (powerYoung p) lam r f := by
  rw [centralMorreyBallENorm_powerYoung hp lam r hf]
  rcases le_or_gt r 0 with hr | hr
  · simp [hr, Metric.ball_eq_empty.2 hr]
  · exact classicalMorreyBallENorm_of_pos hr f

/-- Global volume-normalized classical Morrey seminorm on `ℝ^n`, taking the supremum of
`classicalMorreyBallENorm p lam x₀ r f` over all centers `x₀` and radii `r > 0`. -/
def classicalMorreyENorm {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (p lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    classicalMorreyBallENorm p lam x₀ r f

/-- Definitional unfolding of `classicalMorreyENorm`. -/
theorem classicalMorreyENorm_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (p lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    classicalMorreyENorm p lam f =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        classicalMorreyBallENorm p lam x₀ r f := by
  rfl

/-- Pointwise ball bound by the global classical Morrey seminorm for `r > 0`. -/
theorem classicalMorreyBallENorm_le_classicalMorreyENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (p lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    classicalMorreyBallENorm p lam x₀ r f ≤ classicalMorreyENorm p lam f :=
  le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- Upper-bound characterization for `classicalMorreyENorm`. -/
theorem classicalMorreyENorm_le_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E} {a : ℝ≥0∞} :
    classicalMorreyENorm p lam f ≤ a ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        classicalMorreyBallENorm p lam x₀ r f ≤ a := by
  simp [classicalMorreyENorm_def]

/-- The global classical Morrey seminorm vanishes on the zero function. -/
@[simp, grind =]
theorem classicalMorreyENorm_zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] (p lam : ℝ) :
    classicalMorreyENorm p lam (0 : EuclideanSpace ℝ (Fin n) → E) = 0 := by
  simp [classicalMorreyENorm_def]

private lemma classicalMorreyBallENorm_eq_openBall_rpow {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    classicalMorreyBallENorm p lam x₀ r f =
      ENNReal.ofReal ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (-lam / p)) *
        (ENNReal.ofReal (r ^ (-((n : ℝ) * lam))) *
          ∫⁻ y in Metric.ball x₀ r, ‖f y‖ₑ ^ p) ^ (1 / p) := by
  set v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv₁ : 0 < v₁ := unit_ball_volume_toReal_pos n
  rw [classicalMorreyBallENorm_of_pos hr, ball_volume_center_eq_ofReal x₀ hr,
    ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr n) hv₁),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      hf.restrict,
    ENNReal.toReal_ofReal hp.le]
  have hsplit : (r ^ n * v₁) ^ (-lam / p) =
      v₁ ^ (-lam / p) * (r ^ (-((n : ℝ) * lam))) ^ (1 / p) := by
    rw [Real.mul_rpow (pow_nonneg hr.le n) hv₁.le, ← Real.rpow_natCast r n,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, mul_comm]
    congr 2
    ring
  rw [hsplit, ENNReal.ofReal_mul (Real.rpow_nonneg hv₁.le _),
    ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le)]

private lemma classicalMorreyENorm_le_const_mul_eMorreySeminorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    classicalMorreyENorm p lam f ≤
      ENNReal.ofReal ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (-lam / p)) *
        MeasureTheory.eMorreySeminorm volume p ((n : ℝ) * lam) f := by
  rw [MeasureTheory.eMorreySeminorm_def, classicalMorreyENorm_le_iff]
  intro x₀ r hr
  rw [classicalMorreyBallENorm_eq_openBall_rpow hp lam x₀ hr hf]
  refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hp.le)) zero_le
  exact (mul_le_mul_of_nonneg_left (lintegral_mono_set Metric.ball_subset_closedBall) zero_le).trans
    (MeasureTheory.le_eMorreySeminormPow x₀ hr)

private lemma eMorreySeminorm_le_const_mul_classicalMorreyENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    MeasureTheory.eMorreySeminorm volume p ((n : ℝ) * lam) f ≤
      ENNReal.ofReal (max 1 (2 ^ ((n : ℝ) * lam))) ^ (1 / p) *
        ENNReal.ofReal
          ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (lam / p)) *
        classicalMorreyENorm p lam f := by
  set v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv₁ : 0 < v₁ := unit_ball_volume_toReal_pos n
  have hS : (⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-((n : ℝ) * lam))) * ∫⁻ y in Metric.ball x₀ r, ‖f y‖ₑ ^ p) ≤
      (ENNReal.ofReal (v₁ ^ (lam / p)) * classicalMorreyENorm p lam f) ^ p := by
    refine iSup_le fun x₀ ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    have hball := classicalMorreyBallENorm_le_classicalMorreyENorm p lam x₀ hr f
    rw [classicalMorreyBallENorm_eq_openBall_rpow hp lam x₀ hr hf] at hball
    have hmul := mul_le_mul_of_nonneg_left hball (zero_le : 0 ≤ ENNReal.ofReal (v₁ ^ (lam / p)))
    have hcancel : ENNReal.ofReal (v₁ ^ (lam / p)) * ENNReal.ofReal (v₁ ^ (-lam / p)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hv₁.le _), ← Real.rpow_add hv₁,
        show lam / p + -lam / p = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    have hpow := ENNReal.rpow_le_rpow hmul hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
  have hpow_le := (MeasureTheory.eMorreySeminormPow_le_max_mul_iSup_openBall
    volume p ((n : ℝ) * lam) f).trans (mul_le_mul_of_nonneg_left hS zero_le)
  rw [MeasureTheory.eMorreySeminorm_def]
  refine (ENNReal.rpow_le_rpow hpow_le (one_div_nonneg.2 hp.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, mul_assoc]

/-- Canonical Morrey bridge: on `EuclideanSpace ℝ (Fin n)` with `1 ≤ p`, membership in
`MeasureTheory.MemMorrey volume p (n * λ)` is equivalent to a.e. strong measurability and
finiteness of the volume-normalized open-ball seminorm `classicalMorreyENorm p λ f`. -/
theorem memMorrey_iff_classicalMorreyENorm_lt_top {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] {p : ℝ} (hp : 1 ≤ p) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → G} :
    MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f ↔
      AEStronglyMeasurable f volume ∧ classicalMorreyENorm p lam f < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [MeasureTheory.memMorrey_iff]
  refine and_congr_right fun hf ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · exact (classicalMorreyENorm_le_const_mul_eMorreySeminorm hp0 lam hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  · refine (eMorreySeminorm_le_const_mul_classicalMorreyENorm hp0 lam hf).trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top) hlt
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) ENNReal.ofReal_ne_top

/-- Restricting classical Morrey balls to `x₀ = 0` bounds `centralMorreyOrliczENorm (powerYoung p)`
by `classicalMorreyENorm p λ` with constant `1` whenever `1 ≤ p`. -/
theorem centralMorreyOrliczENorm_powerYoung_le_classicalMorreyENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    centralMorreyOrliczENorm (powerYoung p) lam f ≤ classicalMorreyENorm p lam f := by
  refine centralMorreyOrliczENorm_le_iff.2 fun r hr ↦ ?_
  rw [← classicalMorreyBallENorm_zero_center hp lam r hf.restrict]
  exact classicalMorreyBallENorm_le_classicalMorreyENorm p lam 0 hr f

/-- Every function in the classical Morrey space `MemMorrey volume p (n * λ)` (`1 ≤ p`) belongs
to the classical central Morrey space `MemCentralMorreyOrlicz (powerYoung p) λ` with
`centralMorreyOrliczENorm (powerYoung p) λ f ≤ classicalMorreyENorm p λ f`. -/
theorem memCentralMorreyOrlicz_powerYoung_of_memMorrey {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → G}
    (hf : MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f) :
    MemCentralMorreyOrlicz (powerYoung p) lam f ∧
      centralMorreyOrliczENorm (powerYoung p) lam f ≤ classicalMorreyENorm p lam f := by
  obtain ⟨hf_meas, hcl_lt⟩ := (memMorrey_iff_classicalMorreyENorm_lt_top hp lam).1 hf
  have hle := centralMorreyOrliczENorm_powerYoung_le_classicalMorreyENorm hp lam hf_meas
  refine ⟨⟨?_, hle.trans_lt hcl_lt⟩, hle⟩
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max 1 R₀
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hKR : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    hKR₀.trans (Metric.ball_subset_ball (le_max_right 1 R₀))
  have hball_lt : classicalMorreyBallENorm p lam 0 R f < ∞ :=
    (classicalMorreyBallENorm_le_classicalMorreyENorm p lam 0 hR0 f).trans_lt hcl_lt
  rw [classicalMorreyBallENorm_of_pos hR0] at hball_lt
  set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hR0
  have hV_top : V ≠ ∞ := measure_ball_lt_top.ne
  have hV_rpow_ne : V ^ (-lam / p) ≠ 0 := (ENNReal.rpow_pos hV_pos hV_top).ne'
  have heLp_lt : eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hV_rpow_ne] at hball_lt
    exact lt_irrefl ∞ hball_lt
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hmemLp : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) :=
    memLp_iff.mpr heLp_lt
  exact IntegrableOn.mono_set (hmemLp.integrable (ENNReal.one_le_ofReal.2 hp)) hKR

end ClassicalMorreyBridge

section ClassicalMorreyEmbedding

/-- Ball-level Hölder inequality for classical Morrey spaces: when `1 ≤ p ≤ q` and
`(1 - λ) / p = (1 - μ) / q`, `classicalMorreyBallENorm p λ x₀ r f ≤
classicalMorreyBallENorm q μ x₀ r f` on every ball `B(x₀, r)`. -/
theorem classicalMorreyBallENorm_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {lam mu : ℝ}
    (hrel : (1 - lam) / p = (1 - mu) / q) {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball x₀ r))) :
    classicalMorreyBallENorm p lam x₀ r f ≤ classicalMorreyBallENorm q mu x₀ r f := by
  rcases le_or_gt r 0 with hr | hr
  · simp [hr]
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hq0 : 0 < q := hp0.trans_le hpq
    rw [classicalMorreyBallENorm_of_pos hr, classicalMorreyBallENorm_of_pos hr]
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.ofReal_le_ofReal hpq) hf
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal hq0.le] at hholder
    set V : ℝ≥0∞ := volume (Metric.ball x₀ r)
    have hV_pos : 0 < V := Metric.measure_ball_pos volume x₀ hr
    have hV_top : V < ∞ := measure_ball_lt_top
    have hexp : -lam / p + (1 / p - 1 / q) = -mu / q := by
      calc -lam / p + (1 / p - 1 / q) = (1 - lam) / p - 1 / q := by ring
        _ = (1 - mu) / q - 1 / q := by rw [hrel]
        _ = -mu / q := by ring
    calc V ^ (-lam / p) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r))
        ≤ V ^ (-lam / p) *
            (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)) *
              V ^ (1 / p - 1 / q)) :=
          mul_le_mul_of_nonneg_left hholder zero_le
      _ = eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)) *
            (V ^ (-lam / p) * V ^ (1 / p - 1 / q)) := by ring
      _ = eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)) *
            V ^ (-lam / p + (1 / p - 1 / q)) := by
          rw [← ENNReal.rpow_add _ _ hV_pos.ne' hV_top.ne]
      _ = V ^ (-mu / q) * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)) := by
          rw [hexp, mul_comm]

/-- Global norm-`1` inequality for classical Morrey spaces: when `1 ≤ p ≤ q` and
`(1 - λ) / p = (1 - μ) / q`, `classicalMorreyENorm p λ f ≤ classicalMorreyENorm q μ f`. -/
theorem classicalMorreyENorm_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {lam mu : ℝ}
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) :
    classicalMorreyENorm p lam f ≤ classicalMorreyENorm q mu f :=
  iSup_mono fun _ ↦ iSup₂_mono fun _ _ ↦ classicalMorreyBallENorm_le hp hpq hrel hf.restrict

/-- Classical Morrey space embedding `M^{q, μ}(ℝ^n) ↪ M^{p, λ}(ℝ^n)` with norm constant `1`
when `1 ≤ p ≤ q` and `(1 - λ) / p = (1 - μ) / q`. -/
theorem classical_morrey_embedding {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {lam mu : ℝ}
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → G}
    (hf : MeasureTheory.MemMorrey volume q ((n : ℝ) * mu) f) :
    MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f ∧
      classicalMorreyENorm p lam f ≤ classicalMorreyENorm q mu f := by
  have hq : 1 ≤ q := hp.trans hpq
  obtain ⟨hf_meas, hq_fin⟩ := (memMorrey_iff_classicalMorreyENorm_lt_top hq mu).1 hf
  have hle := classicalMorreyENorm_le hp hpq hrel hf_meas
  exact ⟨(memMorrey_iff_classicalMorreyENorm_lt_top hp lam).2 ⟨hf_meas, hle.trans_lt hq_fin⟩, hle⟩

private lemma lt_of_morrey_scaling {p q lam mu : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hmu_lt : mu < lam) (hlam1 : lam < 1) (hrel : (1 - lam) / p = (1 - mu) / q) : p < q := by
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  have hmul : (1 - lam) * q = (1 - mu) * p := (div_eq_div_iff hp0.ne' hq0.ne').1 hrel
  have hlt : (1 - lam) * p < (1 - lam) * q := by
    rw [hmul]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left hmu_lt 1) hp0
  exact lt_of_mul_lt_mul_left hlt h1lam.le

/-- Classical Morrey space embedding in the sub-unit growth regime `μ < λ < 1`, where
`(1 - λ) / p = (1 - μ) / q` automatically implies `p < q`. -/
theorem classical_morrey_embedding_lt_one {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) {lam mu : ℝ} (hmu_lt : mu < lam) (hlam1 : lam < 1)
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → G}
    (hf : MeasureTheory.MemMorrey volume q ((n : ℝ) * mu) f) :
    MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f ∧
      classicalMorreyENorm p lam f ≤ classicalMorreyENorm q mu f :=
  classical_morrey_embedding hp
    (lt_of_morrey_scaling (zero_lt_one.trans_le hp) hq hmu_lt hlam1 hrel).le hrel hf

end ClassicalMorreyEmbedding

section ProperInclusions

private lemma ofRealYoung_power_eq {p : ℝ} (hp : 1 ≤ p) :
    ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp) = powerYoung p := by
  ext u
  rw [ofRealYoung_apply, MusielakOrliczSeq.OrliczFun.power_apply, powerYoung_apply,
    ← ENNReal.ofReal_rpow_of_nonneg u.coe_nonneg (zero_le_one.trans hp), ENNReal.ofReal_coe_nnreal]

/-- When `1 ≤ p < q`, the reverse Orlicz condition `EmbeddingCondII` fails for the power pair
`Φ(u) = u ^ q` and `Ψ(u) = u ^ p` at `r = 1` as `u → ∞`. -/
theorem not_embeddingCondII_power_of_lt {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) (mu lam : ℝ) :
    ¬ EmbeddingCondII (MusielakOrliczSeq.OrliczFun.power q (hp.trans hpq.le))
      (MusielakOrliczSeq.OrliczFun.power p hp) mu lam := by
  rw [embeddingCondII_iff]
  rintro ⟨A₂, hA₂, hcond⟩
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hAq : 0 < A₂ ^ q := Real.rpow_pos_of_pos hA₂ q
  set u : ℝ := max 2 ((2 * A₂ ^ q) ^ (1 / (q - p)))
  have hu_ge2 : 2 ≤ u := le_max_left _ _
  have hu0 : 0 < u := by linarith
  have hinv1 : (MusielakOrliczSeq.OrliczFun.power p hp).inv ((1 : ℝ) ^ (lam - 1)) < u := by
    rw [Real.one_rpow, MusielakOrliczSeq.OrliczFun.inv_power p hp zero_le_one, Real.one_rpow]
    linarith
  have hle := hcond u 1 hu0 zero_lt_one hinv1
  simp only [MusielakOrliczSeq.OrliczFun.power_apply, Real.one_rpow, mul_one,
    Real.div_rpow hu0.le hA₂.le] at hle
  have h1 : u ^ q ≤ u ^ p * A₂ ^ q := (div_le_iff₀ hAq).1 hle
  rw [show u ^ q = u ^ (q - p) * u ^ p by rw [← Real.rpow_add hu0, sub_add_cancel],
    mul_comm (u ^ p) (A₂ ^ q)] at h1
  have hu_qp_le : u ^ (q - p) ≤ A₂ ^ q := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hu0 p)
  have hu_qp_ge : 2 * A₂ ^ q ≤ u ^ (q - p) := by
    have hbase : (2 * A₂ ^ q) ^ (1 / (q - p)) ≤ u := le_max_right _ _
    have hrpow := Real.rpow_le_rpow (by positivity) hbase hqp.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hqp.ne', Real.rpow_one] at hrpow
  linarith

/-- Properness of the central Morrey inclusion via the Orlicz inclusion characterization:
for `n ≥ 1`, `1 ≤ p < q`, `0 ≤ μ < λ < 1`, and `(1 - λ) / p = (1 - μ) / q`, there exists
`f ∈ M^{p, λ}(0)` with `f ∉ M^{q, μ}(0)`. -/
theorem exists_memCentralMorrey_not_memCentralMorrey {n : ℕ} (hn : 0 < n) {p q : ℝ}
    (hp : 1 ≤ p) (hq : 0 < q) {lam mu : ℝ} (hmu0 : 0 ≤ mu) (hmu_lt : mu < lam)
    (hlam1 : lam < 1) (hrel : (1 - lam) / p = (1 - mu) / q) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (powerYoung p) lam f ∧
        ¬ MemCentralMorreyOrlicz (powerYoung q) mu f := by
  have hpq : p < q := lt_of_morrey_scaling (zero_lt_one.trans_le hp) hq hmu_lt hlam1 hrel
  have hq1 : 1 ≤ q := hp.trans hpq.le
  have hnot_inc : ¬ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp)) lam f →
        MemCentralMorreyOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq1)) mu f := by
    rw [proposition2 hn (MusielakOrliczSeq.OrliczFun.power q hq1)
      (MusielakOrliczSeq.OrliczFun.power p hp) hmu0 (hmu_lt.trans hlam1)
      (hmu0.trans hmu_lt.le) hlam1]
    exact fun h ↦ not_embeddingCondII_power_of_lt hp hpq mu lam h.2
  push Not at hnot_inc
  rwa [ofRealYoung_power_eq hp, ofRealYoung_power_eq hq1] at hnot_inc

/-- Sparse lattice center `x_m ∈ ℝ^n` (`m : Fin n → ℕ`) with coordinates
`4 * (m_i + 1) ^ (1 / λ)`. -/
def morreySparseCenter {n : ℕ} (lam : ℝ) (m : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ 4 * ((m i : ℝ) + 1) ^ (1 / lam))

/-- Definitional unfolding of `morreySparseCenter`. -/
theorem morreySparseCenter_def {n : ℕ} (lam : ℝ) (m : Fin n → ℕ) :
    morreySparseCenter lam m = WithLp.toLp 2 (fun i ↦ 4 * ((m i : ℝ) + 1) ^ (1 / lam)) := by rfl

/-- Coordinate evaluation of `morreySparseCenter`. -/
@[simp, grind =]
theorem morreySparseCenter_apply {n : ℕ} (lam : ℝ) (m : Fin n → ℕ) (i : Fin n) :
    morreySparseCenter lam m i = 4 * ((m i : ℝ) + 1) ^ (1 / lam) := by rfl

/-- Sparse union of open unit balls centered at `morreySparseCenter λ m` over `m : Fin n → ℕ`. -/
def morreySparseSet (n : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ m : Fin n → ℕ, Metric.ball (morreySparseCenter lam m) 1

/-- Definitional unfolding of `morreySparseSet`. -/
theorem morreySparseSet_def (n : ℕ) (lam : ℝ) :
    morreySparseSet n lam = ⋃ m : Fin n → ℕ, Metric.ball (morreySparseCenter lam m) 1 := by rfl

/-- Membership characterization for `morreySparseSet`. -/
@[simp, grind =]
theorem mem_morreySparseSet_iff {n : ℕ} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ morreySparseSet n lam ↔ ∃ m : Fin n → ℕ, x ∈ Metric.ball (morreySparseCenter lam m) 1 := by
  rw [morreySparseSet_def, mem_iUnion]

/-- Indicator function `χ_{morreySparseSet n λ}` separating both classical Morrey spaces and
classical central Morrey spaces when `0 ≤ μ < λ < 1`. -/
def morreySparseIndicator (n : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (morreySparseSet n lam).indicator (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `morreySparseIndicator`. -/
theorem morreySparseIndicator_def (n : ℕ) (lam : ℝ) :
    morreySparseIndicator n lam = (morreySparseSet n lam).indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- Pointwise evaluation of `morreySparseIndicator`. -/
@[simp, grind =]
theorem morreySparseIndicator_apply (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    morreySparseIndicator n lam x = (morreySparseSet n lam).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

private lemma measurableSet_morreySparseSet (n : ℕ) (lam : ℝ) :
    MeasurableSet (morreySparseSet n lam) := by
  rw [morreySparseSet_def]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_ball

private lemma rpow_sub_ge_one_of_lt {a b : ℕ} (hab : a < b) {α : ℝ} (hα : 1 ≤ α) :
    1 ≤ ((b : ℝ) + 1) ^ α - ((a : ℝ) + 1) ^ α := by
  set u : ℝ := (a : ℝ) + 1
  set v : ℝ := (b : ℝ) + 1
  have hu1 : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) a]
  have huv1 : u + 1 ≤ v := by
    dsimp [u, v]
    have hnat : a + 1 ≤ b := Nat.succ_le_of_lt hab
    exact_mod_cast Nat.add_le_add_right hnat 1
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hv0 : 0 < v := by linarith
  have hα0 : 0 ≤ α - 1 := sub_nonneg.2 hα
  have hu_pow1 : 1 ≤ u ^ (α - 1) := Real.one_le_rpow hu1 hα0
  have huv_pow : u ^ (α - 1) ≤ v ^ (α - 1) := Real.rpow_le_rpow hu0.le (by linarith) hα0
  have hv_split : v ^ α = v * v ^ (α - 1) := by
    rw [show v * v ^ (α - 1) = v ^ (1 : ℝ) * v ^ (α - 1) by simp, ← Real.rpow_add hv0,
      add_sub_cancel]
  have hu_split : u ^ α = u * u ^ (α - 1) := by
    rw [show u * u ^ (α - 1) = u ^ (1 : ℝ) * u ^ (α - 1) by simp, ← Real.rpow_add hu0,
      add_sub_cancel]
  rw [hv_split, hu_split]
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (v - u) * u ^ (α - 1) :=
      mul_le_mul (by linarith) hu_pow1 zero_le_one (by linarith)
    _ = v * u ^ (α - 1) - u * u ^ (α - 1) := by ring
    _ ≤ v * v ^ (α - 1) - u * u ^ (α - 1) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left huv_pow hv0.le) _

private lemma pairwise_disjoint_morreySparseBalls {n : ℕ} {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    Pairwise fun m m' : Fin n → ℕ ↦
      Disjoint (Metric.ball (morreySparseCenter lam m) 1)
        (Metric.ball (morreySparseCenter lam m') 1) := by
  intro m m' hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hα : 1 ≤ 1 / lam := (one_le_div hlam0).2 hlam1.le
  have hdiff1 : 1 ≤ |((m' i : ℝ) + 1) ^ (1 / lam) - ((m i : ℝ) + 1) ^ (1 / lam)| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact (rpow_sub_ge_one_of_lt hlt hα).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (rpow_sub_ge_one_of_lt hgt hα).trans (le_abs_self _)
  have hcoord : 4 ≤ ‖(morreySparseCenter lam m - morreySparseCenter lam m') i‖ := by
    rw [PiLp.sub_apply, morreySparseCenter_apply, morreySparseCenter_apply, Real.norm_eq_abs,
      abs_sub_comm]
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ 4 * |((m' i : ℝ) + 1) ^ (1 / lam) - ((m i : ℝ) + 1) ^ (1 / lam)| :=
        mul_le_mul_of_nonneg_left hdiff1 (by positivity)
      _ = |4 * ((m' i : ℝ) + 1) ^ (1 / lam) - 4 * ((m i : ℝ) + 1) ^ (1 / lam)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hdist : 1 + 1 ≤ dist (morreySparseCenter lam m) (morreySparseCenter lam m') := by
    rw [dist_eq_norm]
    exact (by norm_num : (1 : ℝ) + 1 ≤ 4).trans
      (hcoord.trans (PiLp.norm_apply_le (morreySparseCenter lam m - morreySparseCenter lam m') i))
  exact Metric.ball_disjoint_ball hdist

private lemma rpow_sub_le_sub_rpow {u v lam : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    v ^ lam - u ^ lam ≤ (v - u) ^ lam := by
  rcases eq_or_lt_of_le (hu.trans huv) with hv0 | hv_pos
  · have hu0 : u = 0 := le_antisymm (huv.trans_eq hv0.symm) hu
    simp [hu0, hv0.symm, Real.zero_rpow hlam0.ne']
  · have hle_rpow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ lam := fun t ht0 ht1 ↦ by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [Real.zero_rpow hlam0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hlam1
    have hθ₁ : u / v ≤ (u / v) ^ lam :=
      hle_rpow (u / v) (div_nonneg hu hv_pos.le) ((div_le_one hv_pos).2 huv)
    have hθ₂ : (v - u) / v ≤ ((v - u) / v) ^ lam :=
      hle_rpow ((v - u) / v) (div_nonneg (sub_nonneg.2 huv) hv_pos.le)
        ((div_le_one hv_pos).2 (sub_le_self v hu))
    have hsum1 : 1 ≤ (u / v) ^ lam + ((v - u) / v) ^ lam := by
      calc (1 : ℝ) = u / v + (v - u) / v := by field_simp [hv_pos.ne']; ring
        _ ≤ (u / v) ^ lam + ((v - u) / v) ^ lam := add_le_add hθ₁ hθ₂
    have hvlam_pos : 0 < v ^ lam := Real.rpow_pos_of_pos hv_pos lam
    have hmul := mul_le_mul_of_nonneg_right hsum1 hvlam_pos.le
    rw [one_mul, add_mul, Real.div_rpow hu hv_pos.le, Real.div_rpow (sub_nonneg.2 huv) hv_pos.le,
      div_mul_cancel₀ _ hvlam_pos.ne', div_mul_cancel₀ _ hvlam_pos.ne'] at hmul
    linarith

/-- For `0 < λ < 1` and `1 ≤ p`, the sparse unit-ball indicator `morreySparseIndicator n λ`
belongs to the classical Morrey space `MeasureTheory.MemMorrey volume p (n * λ)`. -/
theorem memMorrey_morreySparseIndicator (n : ℕ) {p lam : ℝ} (hp : 1 ≤ p) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) (morreySparseIndicator n lam) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmeas_S : MeasurableSet (morreySparseSet n lam) := measurableSet_morreySparseSet n lam
  have hf_meas : AEStronglyMeasurable (morreySparseIndicator n lam) volume := by
    rw [morreySparseIndicator_def]
    exact aestronglyMeasurable_const.indicator hmeas_S
  rw [MeasureTheory.memMorrey_iff]
  refine ⟨hf_meas, ?_⟩
  set v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv₁ : 0 < v₁ := unit_ball_volume_toReal_pos n
  have hpow_bound :
      MeasureTheory.eMorreySeminormPow volume p ((n : ℝ) * lam) (morreySparseIndicator n lam) ≤
        ENNReal.ofReal ((4 : ℝ) ^ n * v₁) := by
    refine MeasureTheory.eMorreySeminormPow_le_iff.2 fun z r hr ↦ ?_
    have hint_le :
        (∫⁻ y in Metric.closedBall z r, ‖morreySparseIndicator n lam y‖ₑ ^ p) ≤
          volume (Metric.closedBall z r ∩ morreySparseSet n lam) := by
      have hpt : ∀ y, ‖morreySparseIndicator n lam y‖ₑ ^ p =
          (morreySparseSet n lam).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
        by_cases hy : y ∈ morreySparseSet n lam
        · simp [morreySparseIndicator_apply, hy]
        · simp [morreySparseIndicator_apply, hy, ENNReal.zero_rpow_of_pos hp0]
      simp_rw [hpt]
      rw [lintegral_indicator hmeas_S, setLIntegral_const, one_mul,
        Measure.restrict_apply hmeas_S, inter_comm]
    refine (mul_le_mul_of_nonneg_left hint_le zero_le).trans ?_
    rcases le_or_gt r 1 with hr1 | hr1
    · have hvol_cb : volume (Metric.closedBall z r ∩ morreySparseSet n lam) ≤
          ENNReal.ofReal ((2 * r) ^ n * v₁) := by
        calc volume (Metric.closedBall z r ∩ morreySparseSet n lam)
            ≤ volume (Metric.closedBall z r) := measure_mono inter_subset_left
          _ ≤ volume (Metric.ball z (2 * r)) :=
            measure_mono (Metric.closedBall_subset_ball (lt_two_mul_self hr))
          _ = ENNReal.ofReal ((2 * r) ^ n * v₁) :=
            ball_volume_center_eq_ofReal z (by positivity)
      refine (mul_le_mul_of_nonneg_left hvol_cb zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr_pow : r ^ (-((n : ℝ) * lam)) * (2 * r) ^ n =
          (2 : ℝ) ^ n * r ^ ((n : ℝ) * (1 - lam)) := by
        rw [mul_pow, ← mul_assoc, mul_comm (r ^ (-((n : ℝ) * lam))) ((2 : ℝ) ^ n), mul_assoc,
          ← Real.rpow_natCast r n, ← Real.rpow_add hr]
        congr 2
        ring
      rw [← mul_assoc, hr_pow]
      have hr_le1 : r ^ ((n : ℝ) * (1 - lam)) ≤ 1 :=
        Real.rpow_le_one hr.le hr1 (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hlam1.le))
      have h2_le_4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := by gcongr; norm_num
      calc (2 : ℝ) ^ n * r ^ ((n : ℝ) * (1 - lam)) * v₁
          ≤ (2 : ℝ) ^ n * 1 * v₁ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_le1 (by positivity)) hv₁.le
        _ ≤ (4 : ℝ) ^ n * v₁ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h2_le_4 hv₁.le
    · set A : Fin n → ℝ := fun i ↦ max 0 (z i / 4 - r / 2)
      set B : Fin n → ℝ := fun i ↦ max 0 (z i / 4 + r / 2)
      set L : Fin n → ℕ := fun i ↦ ⌊(A i) ^ lam⌋₊ - 1
      set U : Fin n → ℕ := fun i ↦ ⌊(B i) ^ lam⌋₊ + 1
      let M : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.Ico (L i) (U i)
      have hsub : Metric.closedBall z r ∩ morreySparseSet n lam ⊆
          ⋃ m ∈ M, Metric.ball (morreySparseCenter lam m) 1 := by
        rintro y ⟨hyz, hym⟩
        rw [mem_morreySparseSet_iff] at hym
        obtain ⟨m, hym⟩ := hym
        refine mem_iUnion₂.2 ⟨m, Fintype.mem_piFinset.2 fun i ↦ ?_, hym⟩
        have hdist : ‖morreySparseCenter lam m - z‖ ≤ 2 * r := by
          rw [← dist_eq_norm]
          have h1 := dist_triangle (morreySparseCenter lam m) y z
          rw [dist_comm _ y] at h1
          linarith [mem_ball.1 hym, mem_closedBall.1 hyz]
        have hcoord : |4 * ((m i : ℝ) + 1) ^ (1 / lam) - z i| ≤ 2 * r := by
          have hle := (PiLp.norm_apply_le (morreySparseCenter lam m - z) i).trans hdist
          simpa [PiLp.sub_apply, morreySparseCenter_apply, Real.norm_eq_abs] using hle
        have habs := abs_sub_le_iff.1 hcoord
        have hAi : A i ≤ ((m i : ℝ) + 1) ^ (1 / lam) :=
          max_le (by positivity) (by linarith [habs.2])
        have hBi : ((m i : ℝ) + 1) ^ (1 / lam) ≤ B i :=
          le_trans (by linarith [habs.1]) (le_max_right 0 (z i / 4 + r / 2))
        have hA_lam : (A i) ^ lam ≤ (m i : ℝ) + 1 := by
          have h := Real.rpow_le_rpow (le_max_left 0 _) hAi hlam0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hlam0.ne', Real.rpow_one] at h
        have hB_lam : (m i : ℝ) + 1 ≤ (B i) ^ lam := by
          have h := Real.rpow_le_rpow (by positivity) hBi hlam0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hlam0.ne', Real.rpow_one] at h
        rw [Finset.mem_Ico]
        have hfl_A : ⌊(A i) ^ lam⌋₊ ≤ m i + 1 := Nat.floor_le_of_le (by exact_mod_cast hA_lam)
        have hfl_B : m i ≤ ⌊(B i) ^ lam⌋₊ :=
          Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans hB_lam)
        exact ⟨by dsimp [L]; omega, by dsimp [U]; omega⟩
      have hcard_i : ∀ i : Fin n, ((Finset.Ico (L i) (U i)).card : ℝ) ≤ 4 * r ^ lam := by
        intro i
        have hAB : A i ≤ B i := max_le_max le_rfl (by linarith)
        have hBA_le : B i - A i ≤ r := by
          rcases le_total (z i / 4 + r / 2) 0 with hneg | hpos
          · linarith [max_eq_left hneg, le_max_left 0 (z i / 4 - r / 2)]
          · linarith [max_eq_right hpos, le_max_right 0 (z i / 4 - r / 2)]
        have hrpow_diff : (B i) ^ lam - (A i) ^ lam ≤ r ^ lam :=
          (rpow_sub_le_sub_rpow (le_max_left 0 _) hAB hlam0 hlam1.le).trans
            (Real.rpow_le_rpow (sub_nonneg.2 hAB) hBA_le hlam0.le)
        have hfl_mono : ⌊(A i) ^ lam⌋₊ ≤ ⌊(B i) ^ lam⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow (le_max_left 0 _) hAB hlam0.le)
        have hnat_card : (Finset.Ico (L i) (U i)).card ≤
            (⌊(B i) ^ lam⌋₊ - ⌊(A i) ^ lam⌋₊) + 2 := by
          rw [Nat.card_Ico]; dsimp [L, U]; omega
        have hcast_le : ((Finset.Ico (L i) (U i)).card : ℝ) ≤
            ((⌊(B i) ^ lam⌋₊ : ℝ) - (⌊(A i) ^ lam⌋₊ : ℝ)) + 2 := by
          refine (Nat.cast_le.2 hnat_card).trans_eq ?_
          rw [Nat.cast_add, Nat.cast_sub hfl_mono, Nat.cast_ofNat]
        have hflB_le : (⌊(B i) ^ lam⌋₊ : ℝ) ≤ (B i) ^ lam :=
          Nat.floor_le (Real.rpow_nonneg (le_max_left 0 _) _)
        linarith [Nat.lt_floor_add_one ((A i) ^ lam), Real.one_le_rpow hr1.le hlam0.le]
      have hcard_M : (M.card : ℝ) ≤ (4 : ℝ) ^ n * r ^ ((n : ℝ) * lam) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
        have hprod : (∏ i : Fin n, ((Finset.Ico (L i) (U i)).card : ℝ)) ≤
            ∏ _ : Fin n, (4 * r ^ lam) := by gcongr with i; exact hcard_i i
        refine hprod.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
          ← Real.rpow_natCast (r ^ lam) n, ← Real.rpow_mul hr.le, mul_comm lam (n : ℝ)]
      have hvol_M : volume (Metric.closedBall z r ∩ morreySparseSet n lam) ≤
          ENNReal.ofReal ((M.card : ℝ) * v₁) := by
        calc volume (Metric.closedBall z r ∩ morreySparseSet n lam)
            ≤ volume (⋃ m ∈ M, Metric.ball (morreySparseCenter lam m) 1) := measure_mono hsub
          _ ≤ ∑ m ∈ M, volume (Metric.ball (morreySparseCenter lam m) 1) :=
            measure_biUnion_finset_le M _
          _ = ∑ _ ∈ M, ENNReal.ofReal v₁ := Finset.sum_congr rfl fun m _ ↦ by
            simpa using ball_volume_center_eq_ofReal (morreySparseCenter lam m) zero_lt_one
          _ = (M.card : ℝ≥0∞) * ENNReal.ofReal v₁ := by simp
          _ = ENNReal.ofReal ((M.card : ℝ) * v₁) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (mul_le_mul_of_nonneg_left hvol_M zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc r ^ (-((n : ℝ) * lam)) * ((M.card : ℝ) * v₁)
          ≤ r ^ (-((n : ℝ) * lam)) * ((4 : ℝ) ^ n * r ^ ((n : ℝ) * lam) * v₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_M hv₁.le) (Real.rpow_nonneg hr.le _)
        _ = (4 : ℝ) ^ n * (r ^ (-((n : ℝ) * lam)) * r ^ ((n : ℝ) * lam)) * v₁ := by ring
        _ = (4 : ℝ) ^ n * v₁ := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [MeasureTheory.eMorreySeminorm_def]
  exact (ENNReal.rpow_le_rpow hpow_bound (one_div_nonneg.2 hp0.le)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) ENNReal.ofReal_ne_top)

/-- For `n ≥ 1`, `1 ≤ q`, and `0 ≤ μ < λ < 1`, the sparse unit-ball indicator
`morreySparseIndicator n λ` does not belong to `MemCentralMorreyOrlicz (powerYoung q) μ`. -/
theorem not_memCentralMorreyOrlicz_morreySparseIndicator {n : ℕ} (hn : 0 < n) {q mu lam : ℝ}
    (hq : 1 ≤ q) (hmu0 : 0 ≤ mu) (hmu_lt : mu < lam) (hlam1 : lam < 1) :
    ¬ MemCentralMorreyOrlicz (powerYoung q) mu (morreySparseIndicator n lam) := by
  intro hf
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hlam0 : 0 < lam := hmu0.trans_lt hmu_lt
  set v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv₁ : 0 < v₁ := unit_ball_volume_toReal_pos n
  set K : ℝ := 4 * Real.sqrt n + 1
  have hK0 : 0 < K := by positivity
  set c : ℝ := (K ^ n * v₁) ^ (-mu / q) * v₁ ^ (1 / q)
  have hc0 : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos (pow_pos hK0 n) hv₁) _) (Real.rpow_pos_of_pos hv₁ _)
  set γ : ℝ := ((n : ℝ) / q) * (1 - mu / lam)
  have hγ0 : 0 < γ :=
    mul_pos (div_pos (Nat.cast_pos.2 hn) hq0) (sub_pos.2 ((div_lt_one hlam0).2 hmu_lt))
  have hlow : ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (c * (N : ℝ) ^ γ) ≤
        centralMorreyOrliczENorm (powerYoung q) mu (morreySparseIndicator n lam) := by
    intro N hN
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN_real
    set R : ℝ := K * (N : ℝ) ^ (1 / lam)
    have hR0 : 0 < R := mul_pos hK0 (Real.rpow_pos_of_pos hN_pos _)
    let T : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ Finset.range N
    have hT_card : T.card = N ^ n := by simp [T, Fintype.card_piFinset]
    have hsub : (⋃ m ∈ T, Metric.ball (morreySparseCenter lam m) 1) ⊆
        Metric.ball 0 R ∩ morreySparseSet n lam := by
      refine iUnion₂_subset fun m hm y hy ↦ ⟨?_, mem_morreySparseSet_iff.2 ⟨m, hy⟩⟩
      have hm_le : ∀ i : Fin n, ‖morreySparseCenter lam m i‖ ≤ 4 * (N : ℝ) ^ (1 / lam) := by
        intro i
        have hi : m i < N := Finset.mem_range.1 (Fintype.mem_piFinset.1 hm i)
        have hi_le : (m i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        rw [morreySparseCenter_apply, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hi_le (one_div_nonneg.2 hlam0.le)) (by positivity)
      have hcenter_norm : ‖morreySparseCenter lam m‖ ≤
          Real.sqrt n * (4 * (N : ℝ) ^ (1 / lam)) := by
        rw [PiLp.norm_eq_of_L2]
        have hsum_le : (∑ i : Fin n, ‖morreySparseCenter lam m i‖ ^ 2) ≤
            (n : ℝ) * (4 * (N : ℝ) ^ (1 / lam)) ^ 2 := by
          refine (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hm_le i) 2).trans_eq (by simp)
        exact (Real.sqrt_le_sqrt hsum_le).trans_eq
          (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)])
      rw [mem_ball_zero_iff]
      have hy_dist : ‖y - morreySparseCenter lam m‖ < 1 := by
        simpa [dist_eq_norm] using mem_ball.1 hy
      have h1_le_N : 1 ≤ (N : ℝ) ^ (1 / lam) :=
        Real.one_le_rpow hN_real (one_div_nonneg.2 hlam0.le)
      calc ‖y‖ ≤ ‖morreySparseCenter lam m‖ + ‖y - morreySparseCenter lam m‖ :=
            norm_le_insert' y (morreySparseCenter lam m)
        _ < Real.sqrt n * (4 * (N : ℝ) ^ (1 / lam)) + 1 :=
            add_lt_add_of_le_of_lt hcenter_norm hy_dist
        _ ≤ 4 * Real.sqrt n * (N : ℝ) ^ (1 / lam) + (N : ℝ) ^ (1 / lam) := by linarith
        _ = R := by dsimp [R, K]; ring
    have hdisj : (T : Set (Fin n → ℕ)).PairwiseDisjoint
        (fun m ↦ Metric.ball (morreySparseCenter lam m) 1) :=
      fun _ _ _ _ hne ↦ pairwise_disjoint_morreySparseBalls hlam0 hlam1 hne
    have hvol_inter : ENNReal.ofReal ((N : ℝ) ^ n * v₁) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ morreySparseSet n lam) := by
      calc ENNReal.ofReal ((N : ℝ) ^ n * v₁)
          = (T.card : ℝ≥0∞) * ENNReal.ofReal v₁ := by
            rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast, hT_card]
        _ = ∑ m ∈ T, volume (Metric.ball (morreySparseCenter lam m) 1) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simpa using (ball_volume_center_eq_ofReal (morreySparseCenter lam m) zero_lt_one).symm
        _ = volume (⋃ m ∈ T, Metric.ball (morreySparseCenter lam m) 1) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
        _ ≤ volume (Metric.ball 0 R ∩ morreySparseSet n lam) := measure_mono hsub
    have heLp_ge : ENNReal.ofReal (((N : ℝ) ^ n * v₁) ^ (1 / q)) ≤
        eLpNorm (morreySparseIndicator n lam) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball 0 R)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal hq0.le,
        ← ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hN_pos n) hv₁)]
      refine ENNReal.rpow_le_rpow (hvol_inter.trans ?_) (one_div_nonneg.2 hq0.le)
      have hmeas_S : MeasurableSet (morreySparseSet n lam) := measurableSet_morreySparseSet n lam
      have hpt : ∀ y, (morreySparseSet n lam).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤
          ‖morreySparseIndicator n lam y‖ₑ ^ q := fun y ↦ by
        by_cases hy : y ∈ morreySparseSet n lam <;> simp [morreySparseIndicator_apply, hy]
      calc volume (Metric.ball 0 R ∩ morreySparseSet n lam)
          = ∫⁻ y in Metric.ball 0 R,
              (morreySparseSet n lam).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
            rw [lintegral_indicator hmeas_S, setLIntegral_const, one_mul,
              Measure.restrict_apply hmeas_S, inter_comm]
        _ ≤ ∫⁻ y in Metric.ball 0 R, ‖morreySparseIndicator n lam y‖ₑ ^ q := lintegral_mono hpt
    have hball_le := centralMorreyBallENorm_le_centralMorreyOrliczENorm (powerYoung q) mu hR0
      (morreySparseIndicator n lam)
    rw [centralMorreyBallENorm_powerYoung hq mu R hf.aestronglyMeasurable.restrict,
      ball_volume_center_eq_ofReal 0 hR0,
      ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hR0 n) hv₁)] at hball_le
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left heLp_ge zero_le)).trans hball_le
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (pow_nonneg hR0.le n) hv₁.le) _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hRn : R ^ n * v₁ = (K ^ n * v₁) * (N : ℝ) ^ ((n : ℝ) / lam) := by
      dsimp [R]
      rw [mul_pow, mul_right_comm (K ^ n) _ v₁, ← Real.rpow_natCast ((N : ℝ) ^ (1 / lam)) n,
        ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div]
    rw [hRn, Real.mul_rpow (mul_nonneg (pow_nonneg hK0.le n) hv₁.le) (Real.rpow_nonneg hN_pos.le _),
      Real.mul_rpow (pow_nonneg hN_pos.le n) hv₁.le, ← Real.rpow_natCast (N : ℝ) n,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
    calc c * (N : ℝ) ^ γ
        = (K ^ n * v₁) ^ (-mu / q) * v₁ ^ (1 / q) *
            ((N : ℝ) ^ ((n : ℝ) / lam * (-mu / q)) * (N : ℝ) ^ ((n : ℝ) * (1 / q))) := by
          dsimp [c, γ]
          rw [← Real.rpow_add hN_pos]
          congr 2
          field_simp [hq0.ne', hlam0.ne']
          ring
      _ = _ := by ring
  set M : ℝ := (centralMorreyOrliczENorm (powerYoung q) mu (morreySparseIndicator n lam)).toReal
  set B₀ : ℝ := max 1 (M / c + 1)
  set N₀ : ℕ := max 1 (⌊B₀ ^ (1 / γ)⌋₊ + 1)
  have hle_M := hlow N₀ (le_max_left _ _)
  rw [← ENNReal.ofReal_toReal hf.centralMorreyOrliczENorm_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_M
  have hN₀_gt : B₀ ^ (1 / γ) < (N₀ : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast le_max_right 1 (⌊B₀ ^ (1 / γ)⌋₊ + 1))
  have hB₀_lt : M / c + 1 < (N₀ : ℝ) ^ γ := by
    have hrpow := Real.rpow_lt_rpow (by positivity) hN₀_gt hγ0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one] at hrpow
    exact (le_max_right 1 (M / c + 1)).trans_lt hrpow
  linarith [(le_div_iff₀ hc0).2 (by linarith : (N₀ : ℝ) ^ γ * c ≤ M)]

/-- Simultaneous properness witness: for `n ≥ 1`, `1 ≤ p`, `1 ≤ q`, and `0 ≤ μ < λ < 1`, there
exists a single function `f : ℝ^n → ℝ` belonging to both `M^{p, λ}(ℝ^n)` and `M^{p, λ}(0)` while
belonging to neither `M^{q, μ}(0)` nor `M^{q, μ}(ℝ^n)`. -/
theorem exists_memMorrey_not_memMorrey {n : ℕ} (hn : 0 < n) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {lam mu : ℝ} (hmu0 : 0 ≤ mu) (hmu_lt : mu < lam) (hlam1 : lam < 1) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f ∧
        MemCentralMorreyOrlicz (powerYoung p) lam f ∧
        ¬ MemCentralMorreyOrlicz (powerYoung q) mu f ∧
        ¬ MeasureTheory.MemMorrey volume q ((n : ℝ) * mu) f := by
  have hlam0 : 0 < lam := hmu0.trans_lt hmu_lt
  have hf_morrey_p := memMorrey_morreySparseIndicator n hp hlam0 hlam1
  have hf_not_cm_q := not_memCentralMorreyOrlicz_morreySparseIndicator hn hq hmu0 hmu_lt hlam1
  refine ⟨morreySparseIndicator n lam, hf_morrey_p,
    (memCentralMorreyOrlicz_powerYoung_of_memMorrey hp hf_morrey_p).1, hf_not_cm_q,
    fun hf_morrey_q ↦ hf_not_cm_q
      (memCentralMorreyOrlicz_powerYoung_of_memMorrey hq hf_morrey_q).1⟩

/-- Complete statement of the classical Morrey and central Morrey norm-`1` embeddings together
with properness of both inclusions (`n ≥ 1`, `1 ≤ p < q`, `0 ≤ μ < λ < 1`, and
`(1 - λ) / p = (1 - μ) / q`). -/
theorem classical_embeddings_and_properness {n : ℕ} (hn : 0 < n) {p q : ℝ} (hp : 1 ≤ p)
    (hpq : p < q) {lam mu : ℝ} (hmu0 : 0 ≤ mu) (hmu_lt : mu < lam) (hlam1 : lam < 1)
    (hrel : (1 - lam) / p = (1 - mu) / q) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MeasureTheory.MemMorrey volume q ((n : ℝ) * mu) f →
          MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f ∧
            classicalMorreyENorm p lam f ≤ classicalMorreyENorm q mu f) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCentralMorreyOrlicz (powerYoung q) mu f →
          MemCentralMorreyOrlicz (powerYoung p) lam f ∧
            centralMorreyOrliczENorm (powerYoung p) lam f ≤
              centralMorreyOrliczENorm (powerYoung q) mu f) ∧
      (∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MeasureTheory.MemMorrey volume p ((n : ℝ) * lam) f ∧
          ¬ MeasureTheory.MemMorrey volume q ((n : ℝ) * mu) f) ∧
      (∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCentralMorreyOrlicz (powerYoung p) lam f ∧
          ¬ MemCentralMorreyOrlicz (powerYoung q) mu f) := by
  obtain ⟨f, hfp, hf_cmp, hfn_cmq, hfn_q⟩ :=
    exists_memMorrey_not_memMorrey hn hp (hp.trans hpq.le) hmu0 hmu_lt hlam1
  exact ⟨fun _ hf ↦ classical_morrey_embedding hp hpq.le hrel hf,
    fun _ hf ↦ classical_centralMorrey_embedding hp hpq.le hrel hf,
    ⟨f, hfp, hfn_q⟩, ⟨f, hf_cmp, hfn_cmq⟩⟩

end ProperInclusions

end Papers.arxiv_2302_09538
