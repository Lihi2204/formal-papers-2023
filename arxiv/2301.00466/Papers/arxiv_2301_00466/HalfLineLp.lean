module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhiyong Sun, "A gathering of Barbalat's lemmas and their (unsung) cousins", arXiv:2301.00466
   (v1), https://arxiv.org/abs/2301.00466v1. Original paper copyright (c) 2023 Zhiyong Sun,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2301_00466.Defs

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Half-Line $L^p$ Spaces, Vector-Norm Invariance, and $L^p$ Barbalat Foundations

This module formalizes the half-line function-space bridges and vector-norm invariance results
from Section 1 (including Footnote 1) of Zhiyong Sun, *A gathering of Barbalat's lemmas and their
(unsung) cousins* (`arXiv:2301.00466v1`), together with automatic derivative measurability on
half-lines, the universal $L^p$ Barbalat vanishing and limit-vanishing lemmas (including Section 4,
Remark 3, Bullet 3), and $L^p \cap L^\infty \subseteq L^r$ interpolation for signals valued in
normed vector spaces.

## Main declarations

* `Papers.arxiv_2301_00466.toReal_eLpNorm_Ici_eq_halfLineLpNorm`:
  agreement between `(eLpNorm f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))).toReal` and
  `halfLineLpNorm f p` for $p \in (0, \infty)$.
* `Papers.arxiv_2301_00466.memLp_Ici_iff_integrableOn_rpow_of_aestronglyMeasurable`,
  `Papers.arxiv_2301_00466.aestronglyMeasurable_Ici_of_locallyIntegrableOn`,
  `Papers.arxiv_2301_00466.memLp_Ici_iff_integrableOn_rpow_of_locallyIntegrableOn`,
  `Papers.arxiv_2301_00466.memLp_Ici_iff_integrableOn_rpow_of_continuousOn`:
  equivalence between canonical `MemLp` membership on $[0, \infty)$ and Section 1's condition
  $\int_0^\infty \|f(s)\|^p\,ds < \infty$ for $p \in (0, \infty)$.
* `Papers.arxiv_2301_00466.memLp_top_Ici_of_aestronglyMeasurable_of_isBoundedOnHalfLine`,
  `Papers.arxiv_2301_00466.isBoundedOnHalfLine_iff_memLp_top_of_continuousOn`,
  `Papers.arxiv_2301_00466.toReal_eLpNorm_top_Ici_eq_halfLineSupNorm_of_continuousOn`:
  exact bridges between `IsBoundedOnHalfLine` / `halfLineSupNorm` and `MemLp f ∞` / `eLpNorm f ∞`.
* `Papers.arxiv_2301_00466.memLp_Ici_comp_continuousLinearEquiv_iff`,
  `Papers.arxiv_2301_00466.isBoundedOnHalfLine_comp_continuousLinearEquiv_iff`,
  `Papers.arxiv_2301_00466.memLp_Ici_euclideanSpace_iff_pi`,
  `Papers.arxiv_2301_00466.isBoundedOnHalfLine_euclideanSpace_iff_pi`,
  `Papers.arxiv_2301_00466.memLp_Ici_iff_of_finiteDimensional`,
  `Papers.arxiv_2301_00466.isBoundedOnHalfLine_iff_of_finiteDimensional`:
  Footnote 1 invariance of half-line $L^p$ and $L^\infty$ spaces under continuous linear
  equivalences, between Euclidean $\mathbb{R}^n$ and coordinate supremum norm, and across any two
  norms on a finite-dimensional real vector space.
* `Papers.arxiv_2301_00466.continuousOn_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2301_00466.aestronglyMeasurable_deriv_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2301_00466.aestronglyMeasurable_derivWithin_Ici`,
  `Papers.arxiv_2301_00466.memLp_top_Ici_of_hasDerivWithinAt_of_bddAbove`:
  automatic continuity of $f$ and strong measurability of half-line derivatives $f'$ on
  $[a, \infty)$ via right-hand difference quotients.
* `Papers.arxiv_2301_00466.bddAbove_and_memLp_top_Ici_of_continuousOn_of_tendsto`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_of_uniformContinuousOn`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_real_of_uniformContinuousOn`,
  `bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn`,
  `Papers.arxiv_2301_00466.memLp_of_ge_of_memLp_of_memLp_top`,
  `Papers.arxiv_2301_00466.memLp_real_of_ge_of_memLp_of_memLp_top`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_tendsto_of_memLp`:
  universal $L^p$ Barbalat vanishing, $L^p \cap L^\infty \subseteq L^r$ interpolation, and direct
  vanishing of convergent $L^p([a, \infty))$ signals ($0 < p < \infty$).

## Source correspondence

* `arXiv:2301.00466v1`, Section 1 ("Definitions and notations", lines 130–134) and Footnote 1.
* `arXiv:2301.00466v1`, Section 4, Remark 3, Bullet 3 ($\lim_{t \to \infty} f(t) = L$ with
  $f \in L^p$ implies $L = 0$): `Papers.arxiv_2301_00466.tendsto_zero_of_tendsto_of_memLp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology ODE
open scoped ENNReal

section HalfLineLpBridges

variable {E : Type*} [NormedAddCommGroup E]

/-- For `0 < p` and `f ∈ L^p([0, ∞))`, the real value of the measure-theoretic `eLpNorm` on
`[0, ∞)` coincides with `halfLineLpNorm f p`. -/
theorem toReal_eLpNorm_Ici_eq_halfLineLpNorm {f : ℝ → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici (0 : ℝ)))) :
    (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Set.Ici (0 : ℝ)))).toReal =
      halfLineLpNorm f p := by
  rw [halfLineLpNorm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← one_div]

/-- For `0 < p` and an a.e. strongly measurable signal `f` on `[0, ∞)`, membership in
`MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))` is equivalent to integrability of
`s ↦ ‖f s‖ ^ p` on `[0, ∞)`. -/
theorem memLp_Ici_iff_integrableOn_rpow_of_aestronglyMeasurable {f : ℝ → E} {p : ℝ}
    (hp : 0 < p) (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici (0 : ℝ)))) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici (0 : ℝ))) ↔
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Set.Ici (0 : ℝ)) volume := by
  rw [IntegrableOn, ← integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

/-- Any locally integrable function on `[0, ∞)` is a.e. strongly measurable with respect to
Lebesgue measure restricted to `[0, ∞)`. -/
theorem aestronglyMeasurable_Ici_of_locallyIntegrableOn {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Set.Ici (0 : ℝ)) volume) :
    AEStronglyMeasurable f (volume.restrict (Set.Ici (0 : ℝ))) := by
  have hcov : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ) := by
    ext x
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcov]
  refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
  exact (hf.integrableOn_compact_subset
    (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) (n : ℝ)) ↦ hx.1) isCompact_Icc).aestronglyMeasurable

/-- For a locally integrable signal `f : ℝ → E` on `[0, ∞)` and `0 < p`, membership in `MemLp`
with exponent `ENNReal.ofReal p` is equivalent to `∫_0^∞ ‖f(s)‖^p ds < ∞` (`IntegrableOn`). -/
theorem memLp_Ici_iff_integrableOn_rpow_of_locallyIntegrableOn {f : ℝ → E} {p : ℝ}
    (hp : 0 < p) (hf : LocallyIntegrableOn f (Set.Ici (0 : ℝ)) volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici (0 : ℝ))) ↔
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Set.Ici (0 : ℝ)) volume :=
  memLp_Ici_iff_integrableOn_rpow_of_aestronglyMeasurable hp
    (aestronglyMeasurable_Ici_of_locallyIntegrableOn hf)

/-- For a signal `f : ℝ → E` continuous on `[0, ∞)` and `0 < p`, membership in `MemLp` with
exponent `ENNReal.ofReal p` is equivalent to `IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Set.Ici 0)`. -/
theorem memLp_Ici_iff_integrableOn_rpow_of_continuousOn {f : ℝ → E} {p : ℝ}
    (hp : 0 < p) (hf : ContinuousOn f (Set.Ici (0 : ℝ))) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici (0 : ℝ))) ↔
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Set.Ici (0 : ℝ)) volume :=
  memLp_Ici_iff_integrableOn_rpow_of_aestronglyMeasurable hp
    (hf.aestronglyMeasurable measurableSet_Ici)

end HalfLineLpBridges

section HalfLineLinftyBridges

variable {E : Type*} [NormedAddCommGroup E]

/-- An a.e. strongly measurable signal bounded on `[0, ∞)` belongs to `L^∞([0, ∞))`. -/
theorem memLp_top_Ici_of_aestronglyMeasurable_of_isBoundedOnHalfLine {f : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici (0 : ℝ))))
    (hf_bdd : IsBoundedOnHalfLine f) :
    MemLp f ∞ (volume.restrict (Set.Ici (0 : ℝ))) := by
  obtain ⟨M, hM⟩ := isBoundedOnHalfLine_iff.mp hf_bdd
  exact memLp_top_of_bound hf_meas M
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hM))

private lemma norm_le_toReal_eLpNorm_top_of_continuousOn {f : ℝ → E} {a : ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hf_lp : MemLp f ∞ (volume.restrict (Set.Ici a)))
    {t₀ : ℝ} (ht₀ : a ≤ t₀) :
    ‖f t₀‖ ≤ (eLpNorm f ∞ (volume.restrict (Set.Ici a))).toReal := by
  by_contra hlt
  push Not at hlt
  let C : ℝ := (eLpNorm f ∞ (volume.restrict (Set.Ici a))).toReal
  let ε : ℝ := (‖f t₀‖ - C) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have hcont_norm : ContinuousWithinAt (fun t ↦ ‖f t‖) (Set.Ici a) t₀ :=
    (hf t₀ ht₀).norm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_norm ε hε
  let J : Set ℝ := Set.Icc t₀ (t₀ + δ / 2)
  have hJ_sub_a : J ⊆ Set.Ici a := fun t ht ↦ ht₀.trans ht.1
  have hJ_gt : ∀ t ∈ J, C < ‖f t‖ := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hclose : |‖f t‖ - ‖f t₀‖| < ε := by
      simpa [Real.dist_eq] using hδ (hJ_sub_a ht) hdist
    have hlow : -((‖f t₀‖ - C) / 2) < ‖f t‖ - ‖f t₀‖ := (abs_lt.mp hclose).1
    linarith
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici a)), ‖f t‖ ≤ C :=
    ae_le_lpNorm_exponent_top hf_lp
  have hnull : (volume.restrict (Set.Ici a)) {t | ¬ ‖f t‖ ≤ C} = 0 :=
    ae_iff.mp hae
  have hJ_zero : volume J = 0 := by
    have h1 : (volume.restrict (Set.Ici a)) J ≤
        (volume.restrict (Set.Ici a)) {t | ¬ ‖f t‖ ≤ C} :=
      measure_mono fun t ht ↦ not_le.mpr (hJ_gt t ht)
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hJ_sub_a, hnull] at h1
    exact nonpos_iff_eq_zero.mp h1
  have hJ_pos : 0 < volume J := by
    rw [Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr (half_pos hδ_pos)
  exact hJ_pos.ne' hJ_zero

/-- For a continuous signal `f : ℝ → E` on `[0, ∞)`, pointwise norm boundedness
`IsBoundedOnHalfLine f` is equivalent to measure-theoretic `MemLp f ∞` on `[0, ∞)`. -/
theorem isBoundedOnHalfLine_iff_memLp_top_of_continuousOn {f : ℝ → E}
    (hf : ContinuousOn f (Set.Ici (0 : ℝ))) :
    IsBoundedOnHalfLine f ↔ MemLp f ∞ (volume.restrict (Set.Ici (0 : ℝ))) := by
  refine ⟨memLp_top_Ici_of_aestronglyMeasurable_of_isBoundedOnHalfLine
    (hf.aestronglyMeasurable measurableSet_Ici), fun hf_lp ↦ ?_⟩
  exact isBoundedOnHalfLine_iff.mpr
    ⟨(eLpNorm f ∞ (volume.restrict (Set.Ici (0 : ℝ)))).toReal,
      fun t ht ↦ norm_le_toReal_eLpNorm_top_of_continuousOn hf hf_lp ht⟩

/-- For a continuous bounded signal `f : ℝ → E` on `[0, ∞)`, the essential supremum norm
`(eLpNorm f ∞ (volume.restrict (Set.Ici 0))).toReal` equals the pointwise supremum norm
`halfLineSupNorm f`. -/
theorem toReal_eLpNorm_top_Ici_eq_halfLineSupNorm_of_continuousOn {f : ℝ → E}
    (hf : ContinuousOn f (Set.Ici (0 : ℝ))) (hf_bdd : IsBoundedOnHalfLine f) :
    (eLpNorm f ∞ (volume.restrict (Set.Ici (0 : ℝ)))).toReal = halfLineSupNorm f := by
  have hf_lp : MemLp f ∞ (volume.restrict (Set.Ici (0 : ℝ))) :=
    (isBoundedOnHalfLine_iff_memLp_top_of_continuousOn hf).mp hf_bdd
  refine le_antisymm ?_ ?_
  · have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), ‖f t‖ ≤ halfLineSupNorm f :=
      (ae_restrict_iff' measurableSet_Ici).mpr
        (Eventually.of_forall fun t ht ↦ norm_le_halfLineSupNorm hf_bdd ht)
    have hle : eLpNorm f ∞ (volume.restrict (Set.Ici (0 : ℝ))) ≤
        ENNReal.ofReal (halfLineSupNorm f) := by
      rw [eLpNorm_exponent_top hf_lp.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hae
    calc (eLpNorm f ∞ (volume.restrict (Set.Ici (0 : ℝ)))).toReal
        ≤ (ENNReal.ofReal (halfLineSupNorm f)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = halfLineSupNorm f := ENNReal.toReal_ofReal (halfLineSupNorm_nonneg f)
  · exact (halfLineSupNorm_le_iff hf_bdd).mpr fun t ht ↦
      norm_le_toReal_eLpNorm_top_of_continuousOn hf hf_lp ht

end HalfLineLinftyBridges

section VectorNormEquivalence

/-- Composing a half-line signal with a continuous linear equivalence `e : E ≃L[ℝ] F` preserves
`MemLp` on `[0, ∞)` for every exponent `p : ℝ≥0∞`. -/
theorem memLp_Ici_comp_continuousLinearEquiv_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {f : ℝ → E} {p : ℝ≥0∞} :
    MemLp (fun t ↦ e (f t)) p (volume.restrict (Set.Ici (0 : ℝ))) ↔
      MemLp f p (volume.restrict (Set.Ici (0 : ℝ))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuousLinearMap_comp (e : E →L[ℝ] F)⟩
  simpa using h.continuousLinearMap_comp (e.symm : F →L[ℝ] E)

private lemma isBoundedOnHalfLine_comp_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : IsBoundedOnHalfLine f) :
    IsBoundedOnHalfLine (fun t ↦ L (f t)) := by
  obtain ⟨M, hM⟩ := isBoundedOnHalfLine_iff.mp hf
  refine isBoundedOnHalfLine_iff.mpr ⟨‖L‖ * max M 0, fun t ht ↦ ?_⟩
  calc ‖L (f t)‖ ≤ ‖L‖ * ‖f t‖ := L.le_opNorm (f t)
    _ ≤ ‖L‖ * max M 0 :=
      mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg L)

/-- Composing a half-line signal with a continuous linear equivalence `e : E ≃L[ℝ] F` preserves
`IsBoundedOnHalfLine`. -/
@[simp]
theorem isBoundedOnHalfLine_comp_continuousLinearEquiv_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {f : ℝ → E} :
    IsBoundedOnHalfLine (fun t ↦ e (f t)) ↔ IsBoundedOnHalfLine f := by
  refine ⟨fun h ↦ ?_, isBoundedOnHalfLine_comp_continuousLinearMap (e : E →L[ℝ] F)⟩
  simpa using isBoundedOnHalfLine_comp_continuousLinearMap (e.symm : F →L[ℝ] E) h

/-- Equivalence of half-line `MemLp` between Euclidean space `EuclideanSpace ℝ (Fin n)` ($L^2$
vector norm) and `Fin n → ℝ` (coordinate supremum norm) for all `p : ℝ≥0∞`. -/
theorem memLp_Ici_euclideanSpace_iff_pi {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ≥0∞} :
    MemLp f p (volume.restrict (Set.Ici (0 : ℝ))) ↔
      MemLp (fun t ↦ (f t).ofLp) p (volume.restrict (Set.Ici (0 : ℝ))) :=
  (memLp_Ici_comp_continuousLinearEquiv_iff (EuclideanSpace.equiv (Fin n) ℝ)).symm

/-- Equivalence of `IsBoundedOnHalfLine` between `EuclideanSpace ℝ (Fin n)` ($L^2$ vector norm)
and `Fin n → ℝ` (coordinate supremum norm). -/
theorem isBoundedOnHalfLine_euclideanSpace_iff_pi {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsBoundedOnHalfLine f ↔ IsBoundedOnHalfLine (fun t ↦ (f t).ofLp) :=
  (isBoundedOnHalfLine_comp_continuousLinearEquiv_iff (EuclideanSpace.equiv (Fin n) ℝ)).symm

private def NormCopy (V : Type*) : Type _ := V

private noncomputable def finiteDimensionalNormEquiv {V : Type*}
    (inst1 inst2 : NormedAddCommGroup V)
    (ns1 : @NormedSpace ℝ V _ inst1.toSeminormedAddCommGroup)
    (ns2 : @NormedSpace ℝ V _ inst2.toSeminormedAddCommGroup)
    [@FiniteDimensional ℝ V _ inst1.toAddCommGroup ns1.toModule]
    (hadd : ∀ x y : V, @Add.add V inst1.toAdd x y = @Add.add V inst2.toAdd x y)
    (hsmul : ∀ (c : ℝ) (x : V),
      @SMul.smul ℝ V ns1.toSMul c x = @SMul.smul ℝ V ns2.toSMul c x) :
    @ContinuousLinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      V inst1.toUniformSpace.toTopologicalSpace inst1.toAddCommMonoid
      V inst2.toUniformSpace.toTopologicalSpace inst2.toAddCommMonoid
      ns1.toModule ns2.toModule := by
  let _ : NormedAddCommGroup V := inst1
  let _ : NormedSpace ℝ V := ns1
  let _ : NormedAddCommGroup (NormCopy V) := inst2
  let _ : NormedSpace ℝ (NormCopy V) := ns2
  let lin : V ≃ₗ[ℝ] NormCopy V :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := hadd
      map_smul' := hsmul }
  exact lin.toContinuousLinearEquiv

/-- On any finite-dimensional real vector space `V`, half-line `MemLp` membership for any
`p : ℝ≥0∞` is independent of the choice of real vector-space norm (`inst1` vs `inst2` sharing the
same vector-space operations). -/
theorem memLp_Ici_iff_of_finiteDimensional {V : Type*}
    (inst1 inst2 : NormedAddCommGroup V)
    (ns1 : @NormedSpace ℝ V _ inst1.toSeminormedAddCommGroup)
    (ns2 : @NormedSpace ℝ V _ inst2.toSeminormedAddCommGroup)
    [@FiniteDimensional ℝ V _ inst1.toAddCommGroup ns1.toModule]
    (hadd : ∀ x y : V, @Add.add V inst1.toAdd x y = @Add.add V inst2.toAdd x y)
    (hsmul : ∀ (c : ℝ) (x : V),
      @SMul.smul ℝ V ns1.toSMul c x = @SMul.smul ℝ V ns2.toSMul c x)
    {f : ℝ → V} {p : ℝ≥0∞} :
    @MemLp ℝ V _ (let _ := inst1; inferInstance) (let _ := inst1; inferInstance)
        f p (volume.restrict (Set.Ici (0 : ℝ))) ↔
      @MemLp ℝ V _ (let _ := inst2; inferInstance) (let _ := inst2; inferInstance)
        f p (volume.restrict (Set.Ici (0 : ℝ))) :=
  (@memLp_Ici_comp_continuousLinearEquiv_iff V V inst1 ns1 inst2 ns2
    (finiteDimensionalNormEquiv inst1 inst2 ns1 ns2 hadd hsmul) f p).symm

/-- On any finite-dimensional real vector space `V`, `IsBoundedOnHalfLine` is independent of the
choice of real vector-space norm (`inst1` vs `inst2` sharing the same vector-space operations). -/
theorem isBoundedOnHalfLine_iff_of_finiteDimensional {V : Type*}
    (inst1 inst2 : NormedAddCommGroup V)
    (ns1 : @NormedSpace ℝ V _ inst1.toSeminormedAddCommGroup)
    (ns2 : @NormedSpace ℝ V _ inst2.toSeminormedAddCommGroup)
    [@FiniteDimensional ℝ V _ inst1.toAddCommGroup ns1.toModule]
    (hadd : ∀ x y : V, @Add.add V inst1.toAdd x y = @Add.add V inst2.toAdd x y)
    (hsmul : ∀ (c : ℝ) (x : V),
      @SMul.smul ℝ V ns1.toSMul c x = @SMul.smul ℝ V ns2.toSMul c x)
    {f : ℝ → V} :
    @IsBoundedOnHalfLine V inst1 f ↔ @IsBoundedOnHalfLine V inst2 f :=
  (@isBoundedOnHalfLine_comp_continuousLinearEquiv_iff V V inst1 ns1 inst2 ns2
    (finiteDimensionalNormEquiv inst1 inst2 ns1 ns2 hadd hsmul) f).symm

end VectorNormEquivalence

section DerivMeasurability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f : ℝ → E` has a derivative `f' t` within `[a, ∞)` at every `t ≥ a`, then `f` is
continuous on `[a, ∞)`. -/
theorem continuousOn_of_hasDerivWithinAt_Ici {f f' : ℝ → E} {a : ℝ}
    (hderiv : ∀ t ≥ a, HasDerivWithinAt f (f' t) (Set.Ici a) t) :
    ContinuousOn f (Set.Ici a) :=
  fun t ht ↦ (hderiv t ht).continuousWithinAt

/-- If `f : ℝ → E` has derivative `f' t` within `[a, ∞)` at every `t ≥ a`, then `f'` is
automatically a.e. strongly measurable on `[a, ∞)` with respect to Lebesgue measure (as the
pointwise limit of continuous right-hand difference quotients). -/
theorem aestronglyMeasurable_deriv_of_hasDerivWithinAt_Ici {f f' : ℝ → E} {a : ℝ}
    (hderiv : ∀ t ≥ a, HasDerivWithinAt f (f' t) (Set.Ici a) t) :
    AEStronglyMeasurable f' (volume.restrict (Set.Ici a)) := by
  have hf_cont : ContinuousOn f (Set.Ici a) := continuousOn_of_hasDerivWithinAt_Ici hderiv
  let g : ℕ → ℝ → E := fun k t ↦ ((k : ℝ) + 1) • (f (t + 1 / ((k : ℝ) + 1)) - f t)
  have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Set.Ici a)) := fun k ↦ by
    have hshift : ContinuousOn (fun t : ℝ ↦ f (t + 1 / ((k : ℝ) + 1))) (Set.Ici a) :=
      hf_cont.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ by
        simp only [mem_Ici] at ht ⊢
        have hpos : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have hg_cont : ContinuousOn (g k) (Set.Ici a) :=
      (continuousOn_const (c := ((k : ℝ) + 1))).smul (hshift.sub hf_cont)
    exact hg_cont.aestronglyMeasurable measurableSet_Ici
  have hlim : ∀ t ∈ Set.Ici a, Tendsto (fun k : ℕ ↦ g k t) atTop (𝓝 (f' t)) := fun t ht ↦ by
    have hslope : Tendsto (slope f t) (𝓝[Set.Ici a \ {t}] t) (𝓝 (f' t)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hderiv t ht)
    let u : ℕ → ℝ := fun k ↦ t + 1 / ((k : ℝ) + 1)
    have hu_nhds : Tendsto u atTop (𝓝 t) := by
      simpa [u] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hu_mem : ∀ᶠ k : ℕ in atTop, u k ∈ Set.Ici a \ {t} :=
      Eventually.of_forall fun k ↦ by
        have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
        refine ⟨?_, ?_⟩
        · simp only [u, mem_Ici]
          linarith [mem_Ici.mp ht]
        · simp only [u, mem_singleton_iff]
          linarith
    have hcomp : Tendsto (fun k : ℕ ↦ slope f t (u k)) atTop (𝓝 (f' t)) :=
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_nhds hu_mem)
    refine hcomp.congr fun k ↦ ?_
    simp [slope, u, g]
  exact aestronglyMeasurable_of_tendsto_ae atTop hg_meas
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hlim))

/-- For any function `f : ℝ → E` differentiable on `[a, ∞)`, `derivWithin f (Set.Ici a)` is
a.e. strongly measurable on `[a, ∞)`. -/
theorem aestronglyMeasurable_derivWithin_Ici {f : ℝ → E} {a : ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ici a)) :
    AEStronglyMeasurable (derivWithin f (Set.Ici a)) (volume.restrict (Set.Ici a)) :=
  aestronglyMeasurable_deriv_of_hasDerivWithinAt_Ici fun t ht ↦ (hf t ht).hasDerivWithinAt

/-- If `f : ℝ → E` has derivative `f' t` within `[a, ∞)` for all `t ≥ a` and `‖f' t‖` is bounded
above on `[a, ∞)`, then `f' ∈ L^∞([a, ∞))` without any auxiliary measurability hypothesis. -/
theorem memLp_top_Ici_of_hasDerivWithinAt_of_bddAbove {f f' : ℝ → E} {a : ℝ}
    (hderiv : ∀ t ≥ a, HasDerivWithinAt f (f' t) (Set.Ici a) t)
    (hbdd : BddAbove ((fun t ↦ ‖f' t‖) '' Set.Ici a)) :
    MemLp f' ∞ (volume.restrict (Set.Ici a)) := by
  obtain ⟨M, hM⟩ := hbdd
  exact memLp_top_of_bound (aestronglyMeasurable_deriv_of_hasDerivWithinAt_Ici hderiv) M
    ((ae_restrict_iff' measurableSet_Ici).mpr
      (Eventually.of_forall fun t ht ↦ hM ⟨t, ht, rfl⟩))

end DerivMeasurability

section LpBarbalatAndInterpolation

variable {E : Type*} [NormedAddCommGroup E]

/-- Any signal `f : ℝ → E` that is continuous on `[a, ∞)` and converges to a finite limit `L` as
`t → +∞` has bounded norm on `[a, ∞)` and belongs to `L^∞([a, ∞))`. -/
theorem bddAbove_and_memLp_top_Ici_of_continuousOn_of_tendsto {f : ℝ → E} {a : ℝ} {L : E}
    (hf_cont : ContinuousOn f (Set.Ici a)) (hf_lim : Tendsto f atTop (𝓝 L)) :
    BddAbove ((fun t ↦ ‖f t‖) '' Set.Ici a) ∧ MemLp f ∞ (volume.restrict (Set.Ici a)) := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf_lim 1 zero_lt_one
  have hcomp_bdd : BddAbove ((fun t ↦ ‖f t‖) '' Set.Icc a (max a T)) :=
    (isCompact_Icc.image_of_continuousOn
      ((hf_cont.mono fun _ (ht : _ ∈ Set.Icc a (max a T)) ↦ ht.1).norm)).bddAbove
  obtain ⟨M₁, hM₁⟩ := hcomp_bdd
  let M : ℝ := max M₁ (1 + ‖L‖)
  have hbound : ∀ t ∈ Set.Ici a, ‖f t‖ ≤ M := fun t ht ↦ by
    rcases le_or_gt t (max a T) with hle | hgt
    · exact (hM₁ ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
    · have htT : T ≤ t := (le_max_right a T).trans hgt.le
      have hdist : ‖f t - L‖ < 1 := by simpa [dist_eq_norm] using hT t htT
      have hnorm : ‖f t‖ ≤ 1 + ‖L‖ := by
        calc ‖f t‖ = ‖f t - L + L‖ := by rw [sub_add_cancel]
          _ ≤ ‖f t - L‖ + ‖L‖ := norm_add_le _ _
          _ ≤ 1 + ‖L‖ := by linarith
      exact hnorm.trans (le_max_right _ _)
  have hbdd : BddAbove ((fun t ↦ ‖f t‖) '' Set.Ici a) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hbound t ht
  exact ⟨hbdd, memLp_top_of_bound (hf_cont.aestronglyMeasurable measurableSet_Ici) M
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hbound))⟩

/-- **Universal $L^p$ Barbalat theorem** (`ℝ≥0∞` exponent): if `u : ℝ → E` belongs to
`L^p([a, ∞))` for some `0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`) and is uniformly continuous on `[a, ∞)`,
then `u t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_of_uniformContinuousOn {u : ℝ → E} {a : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hu_lp : MemLp u p (volume.restrict (Set.Ici a)))
    (hu_uc : UniformContinuousOn u (Set.Ici a)) :
    Tendsto u atTop (𝓝 0) := by
  let q : ℝ := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hptop
  have hint : IntegrableOn (fun t ↦ ‖u t‖ ^ q) (Set.Ici a) volume :=
    hu_lp.integrable_norm_rpow hp0 hptop
  let w : ℝ → ℝ := fun t ↦ min ‖u t‖ 1
  let v : ℝ → ℝ := fun t ↦ (w t) ^ q
  have hw_uc : UniformContinuousOn w (Set.Ici a) := by
    have hmin_uc : UniformContinuous fun x : ℝ ↦ min x 1 :=
      (LipschitzWith.id.min (LipschitzWith.const (1 : ℝ))).uniformContinuous
    exact hmin_uc.comp_uniformContinuousOn (uniformContinuous_norm.comp_uniformContinuousOn hu_uc)
  have hw_maps : Set.MapsTo w (Set.Ici a) (Set.Icc 0 1) :=
    fun t _ ↦ ⟨le_min (norm_nonneg (u t)) zero_le_one, min_le_right _ _⟩
  have hrpow_uc : UniformContinuousOn (fun x : ℝ ↦ x ^ q) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).continuousOn
  have hv_uc : UniformContinuousOn v (Set.Ici a) :=
    hrpow_uc.comp hw_uc hw_maps
  have hv_int : IntegrableOn v (Set.Ici a) volume := by
    refine Integrable.mono' hint (hv_uc.continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
    exact Eventually.of_forall fun t ↦ by
      have hw_nonneg : 0 ≤ w t := le_min (norm_nonneg (u t)) zero_le_one
      have hv_nonneg : 0 ≤ v t := Real.rpow_nonneg hw_nonneg q
      rw [Real.norm_of_nonneg hv_nonneg]
      exact Real.rpow_le_rpow hw_nonneg (min_le_left _ _) hq.le
  have hv_lim : Tendsto v atTop (𝓝 0) :=
    tendsto_zero_of_integrableOn_of_uniformContinuousOn hv_int hv_uc
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hv_lim (r ^ q) (Real.rpow_pos_of_pos hr_pos q)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hv_lt : v t < r ^ q := by
    have h1 := hT t ht
    have hv_nonneg : 0 ≤ v t := Real.rpow_nonneg (le_min (norm_nonneg (u t)) zero_le_one) q
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hv_nonneg] at h1
  have hw_lt : w t < r := by
    by_contra hge
    have hle : r ^ q ≤ v t := Real.rpow_le_rpow hr_pos.le (not_lt.mp hge) hq.le
    linarith
  have hw_lt_one : w t < 1 := hw_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hw_eq : w t = ‖u t‖ := min_eq_left_of_lt (by
    by_contra hge
    have : w t = 1 := min_eq_right (not_lt.mp hge)
    linarith)
  rw [dist_zero_right, ← hw_eq]
  exact hw_lt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))

/-- **Universal $L^p$ Barbalat theorem** (real exponent `0 < p`): if `u : ℝ → E` belongs to
`MemLp u (ENNReal.ofReal p) (volume.restrict (Set.Ici a))` and is uniformly continuous on
`[a, ∞)`, then `u t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_real_of_uniformContinuousOn {u : ℝ → E} {a p : ℝ} (hp : 0 < p)
    (hu_lp : MemLp u (ENNReal.ofReal p) (volume.restrict (Set.Ici a)))
    (hu_uc : UniformContinuousOn u (Set.Ici a)) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_memLp_of_uniformContinuousOn
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hu_lp hu_uc

/-- If `u : ℝ → E` belongs to `L^p([a, ∞))` for some `0 < p < ∞` and is uniformly continuous on
`[a, ∞)`, then `u` is norm-bounded on `[a, ∞)`, belongs to `L^∞([a, ∞))`, and satisfies
`u t → 0` as `t → +∞`. -/
theorem bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn {u : ℝ → E}
    {a : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hu_lp : MemLp u p (volume.restrict (Set.Ici a)))
    (hu_uc : UniformContinuousOn u (Set.Ici a)) :
    BddAbove ((fun t ↦ ‖u t‖) '' Set.Ici a) ∧
      MemLp u ∞ (volume.restrict (Set.Ici a)) ∧
      Tendsto u atTop (𝓝 0) := by
  have hlim : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_memLp_of_uniformContinuousOn hp0 hptop hu_lp hu_uc
  obtain ⟨hbdd, htop⟩ :=
    bddAbove_and_memLp_top_Ici_of_continuousOn_of_tendsto hu_uc.continuousOn hlim
  exact ⟨hbdd, htop, hlim⟩

/-- **$L^p \cap L^\infty \subseteq L^r$ interpolation on `[a, ∞)`** (`0 < p ≤ r ≤ ∞`): if
`u ∈ L^p([a, ∞))` (`p ≠ 0`) and `u ∈ L^∞([a, ∞))`, then `u ∈ L^r([a, ∞))` for every `r` with
`p ≤ r`. -/
theorem memLp_of_ge_of_memLp_of_memLp_top {u : ℝ → E} {a : ℝ} {p r : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpr : p ≤ r)
    (hu_p : MemLp u p (volume.restrict (Set.Ici a)))
    (hu_top : MemLp u ∞ (volume.restrict (Set.Ici a))) :
    MemLp u r (volume.restrict (Set.Ici a)) := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact hu_top
  rcases eq_or_lt_of_le hpr with rfl | hpr_lt
  · exact hu_p
  have hp_top : p ≠ ∞ := (hpr_lt.trans_le le_top).ne
  have hr0 : r ≠ 0 := (pos_iff_ne_zero.mpr hp0 |>.trans hpr_lt).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hpr_real : p.toReal ≤ r.toReal := ENNReal.toReal_mono hr_top hpr
  have hsub_nonneg : 0 ≤ r.toReal - p.toReal := sub_nonneg.mpr hpr_real
  set μ : Measure ℝ := volume.restrict (Set.Ici a)
  have hu_meas : AEStronglyMeasurable u μ := hu_p.aestronglyMeasurable
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hu_meas]
  have hdom : ∀ᵐ x ∂μ,
      ‖u x‖ₑ ^ r.toReal ≤ eLpNormEssSup u μ ^ (r.toReal - p.toReal) * ‖u x‖ₑ ^ p.toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup u μ] with x hx
    rcases eq_or_ne ‖u x‖ₑ 0 with h0 | hne
    · simp [h0, ENNReal.zero_rpow_of_pos hr_pos]
    · calc ‖u x‖ₑ ^ r.toReal
          = ‖u x‖ₑ ^ (r.toReal - p.toReal + p.toReal) := by rw [sub_add_cancel]
        _ = ‖u x‖ₑ ^ (r.toReal - p.toReal) * ‖u x‖ₑ ^ p.toReal :=
            ENNReal.rpow_add (r.toReal - p.toReal) p.toReal hne eNorm_ne_top
        _ ≤ eLpNormEssSup u μ ^ (r.toReal - p.toReal) * ‖u x‖ₑ ^ p.toReal := by
            gcongr
  have hlint_p : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ < ∞ := by
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_pos,
      ← eLpNorm_eq_eLpNorm' hp0 hp_top hu_meas]
    exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le hu_p.ne
  have hess_lt : eLpNormEssSup u μ ^ (r.toReal - p.toReal) < ∞ := by
    have h1 : eLpNormEssSup u μ < ∞ := by
      simpa [eLpNorm_exponent_top hu_meas] using hu_top.eLpNorm_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg hsub_nonneg h1.ne
  have hlint_r : ∫⁻ x, ‖u x‖ₑ ^ r.toReal ∂μ < ∞ := by
    calc ∫⁻ x, ‖u x‖ₑ ^ r.toReal ∂μ
        ≤ ∫⁻ x, eLpNormEssSup u μ ^ (r.toReal - p.toReal) * ‖u x‖ₑ ^ p.toReal ∂μ :=
          lintegral_mono_ae hdom
      _ = eLpNormEssSup u μ ^ (r.toReal - p.toReal) * ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ :=
          lintegral_const_mul'' _ (hu_meas.eNorm.pow_const p.toReal)
      _ < ∞ := ENNReal.mul_lt_top hess_lt hlint_p
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_r.ne

/-- **$L^p \cap L^\infty \subseteq L^r$ interpolation on `[a, ∞)`** (real exponents `0 < p ≤ r`). -/
theorem memLp_real_of_ge_of_memLp_of_memLp_top {u : ℝ → E} {a p r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r)
    (hu_p : MemLp u (ENNReal.ofReal p) (volume.restrict (Set.Ici a)))
    (hu_top : MemLp u ∞ (volume.restrict (Set.Ici a))) :
    MemLp u (ENNReal.ofReal r) (volume.restrict (Set.Ici a)) :=
  memLp_of_ge_of_memLp_of_memLp_top (ENNReal.ofReal_pos.mpr hp).ne'
    (ENNReal.ofReal_le_ofReal hpr) hu_p hu_top

/-- **Convergent $L^p$ half-line signals vanish at $+\infty$** (`arXiv:2301.00466v1`, Section 4,
Remark 3, Bullet 3): if `u : ℝ → E` belongs to `L^p([a, ∞))` for some `0 < p < ∞` (`p ≠ 0`,
`p ≠ ∞`) and `u t → L` as `t → +∞`, then `L = 0` and `u t → 0`. -/
theorem tendsto_zero_of_tendsto_of_memLp {u : ℝ → E} {a : ℝ} {L : E} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hu_lp : MemLp u p (volume.restrict (Set.Ici a)))
    (hu_lim : Tendsto u atTop (𝓝 L)) :
    L = 0 ∧ Tendsto u atTop (𝓝 0) := by
  suffices hL : L = 0 from ⟨hL, hL ▸ hu_lim⟩
  by_contra hne
  have hc : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hne)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hu_lim (‖L‖ / 2) hc
  let T : ℝ := max a T₁
  have hnorm : ∀ t ∈ Set.Ici T, ‖L‖ / 2 ≤ ‖u t‖ := fun t ht ↦ by
    have htT₁ : T₁ ≤ t := (le_max_right a T₁).trans (mem_Ici.mp ht)
    have hdist : ‖u t - L‖ < ‖L‖ / 2 := by simpa [dist_eq_norm] using hT₁ t htT₁
    have hrev : ‖L‖ - ‖u t‖ ≤ ‖u t - L‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le L (u t)
    linarith
  let q : ℝ := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hptop
  have hcq_pos : 0 < (‖L‖ / 2) ^ q := Real.rpow_pos_of_pos hc q
  have hint_a : IntegrableOn (fun t ↦ ‖u t‖ ^ q) (Set.Ici a) volume :=
    hu_lp.integrable_norm_rpow hp0 hptop
  have hint_T : IntegrableOn (fun t ↦ ‖u t‖ ^ q) (Set.Ici T) volume :=
    hint_a.mono_set (Ici_subset_Ici.mpr (le_max_left a T₁))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (‖L‖ / 2) ^ q) (Set.Ici T) volume := by
    refine hint_T.mono' aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_))
    rw [Real.norm_of_nonneg hcq_pos.le]
    exact Real.rpow_le_rpow hc.le (hnorm t ht) hq.le
  rcases (integrableOn_const_iff).mp hint_const with hzero | hfin
  · exact hcq_pos.ne' (eNorm_eq_zero.mp hzero)
  · simp [Real.volume_Ici] at hfin

end LpBarbalatAndInterpolation

end Papers.arxiv_2301_00466
