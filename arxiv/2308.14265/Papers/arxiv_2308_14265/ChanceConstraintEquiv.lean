module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14265.RiskCBFCore
public import Papers.arxiv_2308_14265.MomentMatrixDuality

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral

/-!
# Worst-Case CVaR Chance-Constraint Equivalence and Risk-Aware CBF Comparison

Formalization under standard Lean axioms of Section IV of Masako Kishida, *"A Risk-Aware Control:
Integrating Worst-Case CVaR with Control Barrier Function"* (`arXiv:2308.14265v1`,
`2023arxiv.tex`):

- Remark IV.2 Part 1 (`\eqref{eq:CBF}` $\implies$ `\eqref{eq:CBF2}`, lines 310--313):
  `erealCVaR_le_zero_imp_probReal_ge`, `erealWcCVaR_le_zero_imp_probReal_ge`,
  `isRiskCBFAdmissible_imp_probReal_ge`, `isRiskCBFAdmissible_imp_iInf_probReal_ge`,
  `isRiskCBFAdmissible_imp_sInf_probReal_ge`.
- Remark IV.2 Part 2A (concave `-h(x^+)`, lines 314--315):
  `erealWcCVaR_le_zero_iff_probReal_ge_of_concave`,
  `isRiskCBFAdmissible_iff_probReal_ge_of_concave`.
- Remark IV.2 Part 2B (quadratic `-h(x^+)`, lines 314--315):
  `wcCVaR_quadLoss_le_zero_iff_probReal_ge`, `isRiskCBFAdmissible_iff_probReal_ge_of_quad`.
- Remark IV.3 (lines 319--326): `neg_wcCVaR_le_wcCVaR_neg`,
  `isRiskCBFAdmissible_imp_wcCVaR_ge`, `exists_wcCVaR_ge_and_not_isRiskCBFAdmissible`.

Source discrepancies: None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2308_14265

/-! ### General sufficiency for distributionally robust chance constraints -/

section GeneralSufficiency

private lemma erealCvarObj_ge_of_tail_ge {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hZ : Measurable Z) {q δ : ℝ} (hδ : 0 ≤ δ) (hq : δ ≤ P.real {w | q ≤ Z w}) (β : ℝ) :
    (if q ≤ β then (β : EReal) else ((β + ε⁻¹ * (q - β) * δ : ℝ) : EReal)) ≤
      erealCvarObj P ε Z β := by
  split_ifs with hqβ
  · rw [erealCvarObj_apply]; exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  · push Not at hqβ; let E : Set (EuclideanSpace ℝ (Fin n)) := {w | q ≤ Z w}
    have hEm : MeasurableSet E := measurableSet_le measurable_const hZ
    have hlin : ENNReal.ofReal (q - β) * ENNReal.ofReal δ ≤
        ∫⁻ w, ENNReal.ofReal (max (Z w - β) 0) ∂P :=
      calc ENNReal.ofReal (q - β) * ENNReal.ofReal δ
        _ ≤ ENNReal.ofReal (q - β) * P E := by
            gcongr; rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
            exact ENNReal.ofReal_le_ofReal hq
        _ = ∫⁻ _ in E, ENNReal.ofReal (q - β) ∂P := (setLIntegral_const E _).symm
        _ ≤ ∫⁻ w in E, ENNReal.ofReal (max (Z w - β) 0) ∂P := setLIntegral_mono' hEm fun w hw ↦
            ENNReal.ofReal_le_ofReal ((sub_le_sub_right hw β).trans (le_max_left _ _))
        _ ≤ ∫⁻ w, ENNReal.ofReal (max (Z w - β) 0) ∂P := setLIntegral_le_lintegral E _
    have hmul : ENNReal.ofReal (ε⁻¹ * (q - β) * δ) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ w, ENNReal.ofReal (max (Z w - β) 0) ∂P := by
      rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
        ENNReal.ofReal_mul (sub_nonneg.mpr hqβ.le)]; exact mul_le_mul_right hlin _
    rw [erealCvarObj_apply, EReal.coe_add, show ((ε⁻¹ * (q - β) * δ : ℝ) : EReal) =
      ((ENNReal.ofReal (ε⁻¹ * (q - β) * δ) : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]]
    exact add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmul) (β : EReal)

/-- If `erealCVaR P ε Z ≤ 0` for `ε ∈ Set.Ioo 0 1`, then `1 - ε ≤ P.real {w | Z w ≤ 0}`. -/
theorem erealCVaR_le_zero_imp_probReal_ge {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hZ : Measurable Z) (hcv : erealCVaR P ε Z ≤ 0) : 1 - ε ≤ P.real {w | Z w ≤ 0} := by
  by_contra! hlt; let E : Set (EuclideanSpace ℝ (Fin n)) := {w | Z w ≤ 0}
  have hE : MeasurableSet E := measurableSet_le hZ measurable_const
  have hEc_eq : Eᶜ = {w | 0 < Z w} := by ext w; simp [E]
  have hEc_gt : ε < P.real Eᶜ := by
    have h1 := probReal_compl_eq_one_sub hE (μ := P); change P.real Eᶜ = 1 - P.real E at h1
    linarith
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {w | (1 : ℝ) / (k + 1 : ℝ) ≤ Z w}
  have hA_mono : Monotone A := fun i j hij w (hw : (1 : ℝ) / (i + 1 : ℝ) ≤ Z w) ↦
    le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) hw
  have hA_union : (⋃ k : ℕ, A k) = Eᶜ := by
    ext w; simp only [mem_iUnion, A, mem_ofPred_eq, hEc_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk, fun hw ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hw; exact ⟨k, hk.le⟩
  have htend_real : Tendsto (fun k ↦ P.real (A k)) atTop (nhds (P.real Eᶜ)) := by
    change Tendsto (ENNReal.toReal ∘ (P ∘ A)) atTop (nhds (ENNReal.toReal (P Eᶜ)))
    exact (ENNReal.tendsto_toReal (measure_ne_top P Eᶜ)).comp
      (by simpa only [hA_union] using tendsto_measure_iUnion_atTop (μ := P) hA_mono)
  obtain ⟨k, hk⟩ := (htend_real.eventually (Ioi_mem_nhds hEc_gt)).exists
  let δ : ℝ := (1 : ℝ) / (k + 1 : ℝ)
  have hlb : (δ : EReal) ≤ erealCVaR P ε Z := by
    rw [erealCVaR_apply]; refine le_iInf fun β ↦ (?_ : (δ : EReal) ≤ _).trans
      (erealCvarObj_ge_of_tail_ge P hε.1 hZ hε.1.le hk.le β)
    split_ifs with hδβ
    · exact EReal.coe_le_coe_iff.mpr hδβ
    · exact EReal.coe_le_coe_iff.mpr (by
        have hmul : ε⁻¹ * (δ - β) * ε = δ - β := by field_simp [hε.1.ne']
        linarith)
  have hle0 : (δ : EReal) ≤ 0 := hlb.trans hcv
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle0; linarith [show (0 : ℝ) < δ by positivity]

/-- Nonpositive worst-case $\mathrm{CVaR}$ implies `1 - ε ≤ P.real {w | Z w ≤ 0}` for every
`P ∈ ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem erealWcCVaR_le_zero_imp_probReal_ge {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} (hZ : Measurable Z) (hcv : erealWcCVaR μ S ε Z ≤ 0) :
    ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, 1 - ε ≤ P.real {w | Z w ≤ 0} :=
  fun P hP ↦ by
    have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
    exact erealCVaR_le_zero_imp_probReal_ge hε hZ
      ((le_biSup (fun Q ↦ erealCVaR Q ε Z) hP).trans (by rwa [← erealWcCVaR_apply]))

private lemma measurable_cbfResidual {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (α : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun w ↦ α * h x - h (controlAffineStep f g x u w)) := by
  have hstep : Measurable (fun w ↦ controlAffineStep f g x u w) := by
    simp_rw [controlAffineStep_apply]; exact (continuous_const.add continuous_id).measurable
  exact measurable_const.sub (hh.comp hstep)

private lemma erealWcCVaR_cbfResidual_le_zero_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    {ε α : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} : IsRiskCBFAdmissible f g S_w ε α h x u ↔
      erealWcCVaR 0 S_w ε (fun w ↦ α * h x - h (controlAffineStep f g x u w)) ≤ 0 := by
  rw [isRiskCBFAdmissible_iff, show (fun w ↦ α * h x - h (controlAffineStep f g x u w)) =
      fun w ↦ (-h (controlAffineStep f g x u w)) + α * h x by ext w; ring,
    erealWcCVaR_add_const, show -(α * h x : EReal) = ((-(α * h x) : ℝ) : EReal) by
      rw [← EReal.coe_mul, EReal.coe_neg]]
  cases erealWcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) with
  | bot => simp
  | top => rw [EReal.top_add_coe, ← EReal.coe_zero]; simp only [top_le_iff, EReal.coe_ne_top]
  | coe r => simp only [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
             exact ⟨fun hr ↦ by linarith, fun hr ↦ by linarith⟩

/-- Pointwise risk-aware CBF admissibility implies the safety chance constraint. -/
theorem isRiskCBFAdmissible_imp_probReal_ge {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    {ε α : ℝ} (hε : ε ∈ Set.Ioo 0 1) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hadm : IsRiskCBFAdmissible f g S_w ε α h x u) :
    ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet 0 S_w,
      1 - ε ≤ P.real {w | α * h x - h (controlAffineStep f g x u w) ≤ 0} :=
  erealWcCVaR_le_zero_imp_probReal_ge hε (measurable_cbfResidual f g α hh x u)
    (erealWcCVaR_cbfResidual_le_zero_iff.mp hadm)

/-- Subtype-infimum safety chance constraint implied by `IsRiskCBFAdmissible`. -/
theorem isRiskCBFAdmissible_imp_iInf_probReal_ge {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε α : ℝ} (hε : ε ∈ Set.Ioo 0 1) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hadm : IsRiskCBFAdmissible f g S_w ε α h x u) :
    1 - ε ≤ ⨅ P : ChanceConstrained.meanCovAmbiguitySet 0 S_w,
      P.1.real {w | α * h x - h (controlAffineStep f g x u w) ≤ 0} := by
  have : Nonempty (ChanceConstrained.meanCovAmbiguitySet 0 S_w) :=
    (ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).to_subtype
  exact le_ciInf fun P ↦ isRiskCBFAdmissible_imp_probReal_ge hε hh hadm P.1 P.2

/-- Image-infimum safety chance constraint implied by `IsRiskCBFAdmissible`. -/
theorem isRiskCBFAdmissible_imp_sInf_probReal_ge {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε α : ℝ} (hε : ε ∈ Set.Ioo 0 1) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hadm : IsRiskCBFAdmissible f g S_w ε α h x u) :
    1 - ε ≤ sInf ((fun P : Measure (EuclideanSpace ℝ (Fin n)) ↦
      P.real {w | α * h x - h (controlAffineStep f g x u w) ≤ 0}) ''
        ChanceConstrained.meanCovAmbiguitySet 0 S_w) := by
  refine le_csInf ((ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).image _) ?_
  rintro _ ⟨P, hP, rfl⟩; exact isRiskCBFAdmissible_imp_probReal_ge hε hh hadm P hP

end GeneralSufficiency

/-! ### Exact equivalence for concave losses -/

section ConcaveLossEquiv

private lemma concaveOn_univ_continuous {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConcaveOn ℝ Set.univ L) : Continuous L :=
  continuousOn_univ.mp (hL.continuousOn isOpen_univ)

private lemma exists_linear_upper_bound_of_concave {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConcaveOn ℝ Set.univ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n), L w ≤ C * (1 + ‖w‖) := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).bddAbove_image
    (concaveOn_univ_continuous hL).abs.continuousOn
  let M : ℝ := max 0 B₀; have hM_nn : 0 ≤ M := le_max_left 0 B₀
  have hball : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 → |L u| ≤ M := fun u hu ↦
    (hB₀ ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu, rfl⟩).trans
      (le_max_right 0 B₀)
  refine ⟨2 * M, by positivity, fun w ↦ ?_⟩; by_cases hw : ‖w‖ ≤ 1
  · nlinarith [(le_abs_self _).trans (hball w hw), norm_nonneg w]
  · push Not at hw; have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw
    let u : EuclideanSpace ℝ (Fin n) := -(‖w‖⁻¹ • w)
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    have hu_lb : -M ≤ L u := by linarith [(abs_le.mp (hball u hu_norm)).1]
    let t : ℝ := (1 + ‖w‖)⁻¹; have h1w : 0 < 1 + ‖w‖ := by positivity
    have ha_nn : 0 ≤ 1 - t := sub_nonneg.mpr (inv_le_one_iff₀.mpr (.inr (by linarith)))
    have ha_eq : 1 - t = ‖w‖ * t := by dsimp [t]; field_simp [h1w.ne']; ring
    have hcomb : (1 - t) • u + t • w = 0 := by
      rw [ha_eq]; dsimp [u]
      rw [smul_neg, smul_smul, mul_right_comm, mul_inv_cancel₀ hw_pos.ne', one_mul, neg_add_cancel]
    have hconc := hL.2 (mem_univ u) (mem_univ w) ha_nn (inv_nonneg.mpr h1w.le) (by ring)
    rw [hcomb, ha_eq] at hconc; simp only [smul_eq_mul] at hconc
    have h0_le : L 0 ≤ M := (le_abs_self _).trans (hball 0 (by simp))
    have hmul := mul_le_mul_of_nonneg_left hconc h1w.le
    rw [show (1 + ‖w‖) * (‖w‖ * t * L u + t * L w) = ‖w‖ * L u + L w by
      dsimp [t]; field_simp [h1w.ne']] at hmul
    nlinarith [mul_le_mul_of_nonneg_left hu_lb hw_pos.le]

private lemma integrable_max_sub_of_concave {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ ChanceConstrained.meanCovAmbiguitySet μ S) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConcaveOn ℝ Set.univ L) (β : ℝ) : Integrable (fun w ↦ max (L w - β) 0) P := by
  have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  have hLp : MemLp id 2 P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).2.1
  obtain ⟨C, _, hLb⟩ := exists_linear_upper_bound_of_concave hL
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ C * (1 + ‖w‖) + |β|) P :=
    (((integrable_const (1 : ℝ)).add (hLp.integrable one_le_two).norm).const_mul C).add
      (integrable_const |β|)
  refine hdom.mono' (((concaveOn_univ_continuous hL).measurable.sub measurable_const).max
    measurable_const).aestronglyMeasurable (ae_of_all P fun w ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [hLb w, neg_abs_le β]) (by positivity)

private lemma exists_tail_prob_ge_concave {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (L : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : δ < 1) :
    ∃ q : ℝ, δ ≤ P.real {w | q ≤ L w} := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {w | -(k : ℝ) ≤ L w}
  have hA_mono : Monotone A := fun i j hij w (hw : -(i : ℝ) ≤ L w) ↦
    le_trans (neg_le_neg (Nat.cast_le.mpr hij)) hw
  have hA_union : (⋃ k : ℕ, A k) = Set.univ := by
    ext w; simp only [mem_iUnion, A, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (-L w); exact ⟨k, neg_le.mp hk⟩
  have htend_real : Tendsto (fun k ↦ P.real (A k)) atTop (nhds 1) := by
    change Tendsto (ENNReal.toReal ∘ (P ∘ A)) atTop (nhds (ENNReal.toReal 1))
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (by
      simpa only [hA_union, measure_univ] using tendsto_measure_iUnion_atTop (μ := P) hA_mono)
  obtain ⟨k, hk⟩ := (htend_real.eventually (Ioi_mem_nhds hδ)).exists; exact ⟨-(k : ℝ), hk.le⟩

private lemma exists_isMinOn_realCvarObj {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : Measurable L) (hInt : ∀ β : ℝ, Integrable (fun w ↦ max (L w - β) 0) P) :
    ∃ βstar : ℝ, ∀ β : ℝ,
      βstar + ε⁻¹ * ∫ w, max (L w - βstar) 0 ∂P ≤ β + ε⁻¹ * ∫ w, max (L w - β) 0 ∂P := by
  let φ : ℝ → ℝ := fun β ↦ β + ε⁻¹ * ∫ w, max (L w - β) 0 ∂P
  have hcont : Continuous φ := by
    refine continuous_id.add (continuous_const.mul (Metric.continuous_iff.mpr fun β₁ δ hδ ↦ ?_))
    refine ⟨δ, hδ, fun {β₂} hβ ↦ ?_⟩; rw [Real.dist_eq] at hβ ⊢
    have hlip : ∀ w, |max (L w - β₂) 0 - max (L w - β₁) 0| ≤ |β₂ - β₁| := fun w ↦
      (abs_max_sub_max_le_max (L w - β₂) 0 (L w - β₁) 0).trans (max_le
        (by rw [show (L w - β₂) - (L w - β₁) = -(β₂ - β₁) by ring, abs_neg])
        (by rw [sub_zero, abs_zero]; exact abs_nonneg _))
    calc |∫ w, max (L w - β₂) 0 ∂P - ∫ w, max (L w - β₁) 0 ∂P|
      _ = |∫ w, (max (L w - β₂) 0 - max (L w - β₁) 0) ∂P| := by
          rw [integral_sub (hInt β₂) (hInt β₁)]
      _ ≤ ∫ w, |max (L w - β₂) 0 - max (L w - β₁) 0| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _, |β₂ - β₁| ∂P :=
          integral_mono ((hInt β₂).sub (hInt β₁)).norm (integrable_const _) hlip
      _ = |β₂ - β₁| := by rw [integral_const, probReal_univ, one_smul]
      _ < δ := hβ
  let S₀ : Set ℝ := {β : ℝ | φ β ≤ φ 0}
  obtain ⟨q, hq⟩ := exists_tail_prob_ge_concave P L (by linarith [hε.2] : (1 + ε) / 2 < 1)
  have hcompact : IsCompact S₀ := by
    refine (isCompact_Icc (a := min q (((1 + ε) * q - 2 * ε * φ 0) / (1 - ε)))
        (b := φ 0)).of_isClosed_subset (isClosed_le hcont continuous_const) fun β hβ ↦ ⟨?_, ?_⟩
    · by_cases hqβ : q ≤ β
      · exact (min_le_left _ _).trans hqβ
      · refine (min_le_right _ _).trans ?_
        have hge := erealCvarObj_ge_of_tail_ge P hε.1 hL
          (by linarith [hε.1] : 0 ≤ (1 + ε) / 2) hq β
        rw [ite_eq_right hqβ, erealCvarObj_eq_coe_of_integrable_max hε.1.le (hInt β),
          EReal.coe_le_coe_iff] at hge
        have hlin : β + ε⁻¹ * (q - β) * ((1 + ε) / 2) ≤ φ 0 := hge.trans hβ
        have hmul2ε : 2 * ε * (β + ε⁻¹ * (q - β) * ((1 + ε) / 2)) =
            (1 + ε) * q - (1 - ε) * β := by field_simp [hε.1.ne']; ring
        rw [div_le_iff₀ (sub_pos.mpr hε.2)]
        linarith [mul_le_mul_of_nonneg_left hlin (by linarith [hε.1] : 0 ≤ 2 * ε)]
    · have hnn : 0 ≤ ε⁻¹ * ∫ w, max (L w - β) 0 ∂P :=
        mul_nonneg (inv_nonneg.mpr hε.1.le) (integral_nonneg fun w ↦ le_max_right (L w - β) 0)
      have hβ' : β + ε⁻¹ * ∫ w, max (L w - β) 0 ∂P ≤ φ 0 := hβ; linarith
  obtain ⟨βstar, _, hmin⟩ := hcompact.exists_isMinOn ⟨0, (le_rfl : φ 0 ≤ φ 0)⟩ hcont.continuousOn
  refine ⟨βstar, fun β ↦ ?_⟩
  by_cases hmem : β ∈ S₀ <;> [exact hmin hmem;
    exact (hmin (show φ 0 ≤ φ 0 from le_rfl)).trans (lt_of_not_ge hmem).le]

private lemma realCvar_subdiff_nonneg {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] {ε : ℝ} (s₀ : ℝ) {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g_lim : EuclideanSpace ℝ (Fin n) → ℝ} (hFm : ∀ k, AEStronglyMeasurable (F k) P)
    (hF_bd : ∀ k, ∀ᵐ w ∂P, ‖F k w‖ ≤ (1 : ℝ))
    (hF_lim : ∀ᵐ w ∂P, Tendsto (fun k ↦ F k w) atTop (nhds (g_lim w)))
    (hnn : ∀ k, 0 ≤ s₀ + ε⁻¹ * ∫ w, F k w ∂P) : 0 ≤ s₀ + ε⁻¹ * ∫ w, g_lim w ∂P :=
  ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hFm (integrable_const 1)
      hF_bd hF_lim))) (.of_forall hnn)

private lemma probReal_gt_le_and_le_probReal_ge_of_isMin {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P] {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L)
    (hInt : ∀ β : ℝ, Integrable (fun w ↦ max (L w - β) 0) P) {βstar : ℝ}
    (hmin : ∀ β : ℝ,
      βstar + ε⁻¹ * ∫ w, max (L w - βstar) 0 ∂P ≤ β + ε⁻¹ * ∫ w, max (L w - β) 0 ∂P) :
    P.real {w | βstar < L w} ≤ ε ∧ ε ≤ P.real {w | βstar ≤ L w} := by
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by positivity
  have ht_lim : Tendsto t atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hkt : ∀ k : ℕ, ((k : ℝ) + 1) * t k = 1 := fun k ↦ by dsimp [t]; field_simp
  have hmeas_diff : ∀ s : ℝ, ∀ k : ℕ, AEStronglyMeasurable (fun w ↦
      ((k : ℝ) + 1) * (max (L w - (βstar + s * t k)) 0 - max (L w - βstar) 0)) P :=
    fun s k ↦ (((hL.sub measurable_const).max measurable_const).sub
      ((hL.sub measurable_const).max measurable_const)).const_mul _ |>.aestronglyMeasurable
  have hstep_nn : ∀ (s : ℝ) (k : ℕ), 0 ≤ s + ε⁻¹ * (((k : ℝ) + 1) *
      ((∫ w, max (L w - (βstar + s * t k)) 0 ∂P) - ∫ w, max (L w - βstar) 0 ∂P)) := fun s k ↦ by
    rw [show s + ε⁻¹ * (((k : ℝ) + 1) *
        ((∫ w, max (L w - (βstar + s * t k)) 0 ∂P) - ∫ w, max (L w - βstar) 0 ∂P)) =
      ((k : ℝ) + 1) * ((βstar + s * t k + ε⁻¹ * ∫ w, max (L w - (βstar + s * t k)) 0 ∂P) -
        (βstar + ε⁻¹ * ∫ w, max (L w - βstar) 0 ∂P)) by linear_combination -s * (hkt k)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmin (βstar + s * t k)))
  constructor
  · let F := fun (k : ℕ) w ↦ ((k : ℝ) + 1) * (max (L w - (βstar + t k)) 0 - max (L w - βstar) 0)
    let g_lim := -Set.indicator {w | βstar < L w} (fun _ ↦ (1 : ℝ))
    have hlim_nn := realCvar_subdiff_nonneg (ε := ε) 1 (F := F) (g_lim := g_lim)
      (fun k ↦ by simpa only [one_mul] using hmeas_diff 1 k) (fun k ↦ ae_of_all P fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hdiff : |max (L w - (βstar + t k)) 0 - max (L w - βstar) 0| ≤ t k :=
          (abs_max_sub_max_le_max _ 0 _ 0).trans (max_le (by
            rw [show (L w - (βstar + t k)) - (L w - βstar) = -t k by ring, abs_neg,
              abs_of_pos (ht_pos k)]) (by rw [sub_zero, abs_zero]; exact (ht_pos k).le))
        exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (hkt k))
      (ae_of_all P fun w ↦ by
        by_cases hw : βstar < L w
        · rw [show g_lim w = -1 by simp [g_lim, hw]]; refine tendsto_const_nhds.congr' ?_
          filter_upwards [ht_lim.eventually (Iio_mem_nhds (sub_pos.mpr hw))] with k hk
          dsimp [F]; rw [max_eq_left (by linarith : 0 ≤ L w - (βstar + t k)),
            max_eq_left (sub_pos.mpr hw).le,
            show (L w - (βstar + t k)) - (L w - βstar) = -t k by ring, mul_neg, hkt k]
        · push Not at hw; rw [show g_lim w = 0 by simp [g_lim, hw]]
          exact tendsto_const_nhds.congr' (.of_forall fun k ↦ by
            dsimp [F]; rw [max_eq_right (by linarith [ht_pos k] : L w - (βstar + t k) ≤ 0),
              max_eq_right (by linarith : L w - βstar ≤ 0), sub_self, mul_zero]))
      fun k ↦ by simpa [F, integral_const_mul, integral_sub (hInt (βstar + t k)) (hInt βstar)]
        using hstep_nn 1 k
    rw [show (∫ w, g_lim w ∂P) = -P.real {w | βstar < L w} by
      change (∫ w, -Set.indicator {w | βstar < L w} (fun _ ↦ (1 : ℝ)) w ∂P) = _
      rw [integral_neg, integral_indicator (measurableSet_lt measurable_const hL),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]] at hlim_nn
    have := mul_le_mul_of_nonneg_left hlim_nn hε.1.le
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul, mul_one] at this
    linarith
  · let G := fun (k : ℕ) w ↦ ((k : ℝ) + 1) * (max (L w - (βstar - t k)) 0 - max (L w - βstar) 0)
    let h_lim := Set.indicator {w | βstar ≤ L w} (fun _ ↦ (1 : ℝ))
    have hlim_nn := realCvar_subdiff_nonneg (ε := ε) (-1) (F := G) (g_lim := h_lim)
      (fun k ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using hmeas_diff (-1) k)
      (fun k ↦ ae_of_all P fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hdiff : |max (L w - (βstar - t k)) 0 - max (L w - βstar) 0| ≤ t k :=
          (abs_max_sub_max_le_max _ 0 _ 0).trans (max_le (by
            rw [show (L w - (βstar - t k)) - (L w - βstar) = t k by ring,
              abs_of_pos (ht_pos k)]) (by rw [sub_zero, abs_zero]; exact (ht_pos k).le))
        exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (hkt k))
      (ae_of_all P fun w ↦ by
        by_cases hw : βstar ≤ L w
        · rw [show h_lim w = 1 by simp [h_lim, hw]]
          exact tendsto_const_nhds.congr' (.of_forall fun k ↦ by
            dsimp [G]; rw [max_eq_left (by linarith [ht_pos k] : 0 ≤ L w - (βstar - t k)),
              max_eq_left (sub_nonneg.mpr hw),
              show (L w - (βstar - t k)) - (L w - βstar) = t k by ring, hkt k])
        · push Not at hw; rw [show h_lim w = 0 by simp [h_lim, hw]]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ht_lim.eventually (Iio_mem_nhds (sub_pos.mpr hw))] with k hk
          dsimp [G]; rw [max_eq_right (by linarith : L w - (βstar - t k) ≤ 0),
            max_eq_right (sub_neg.mpr hw).le, sub_self, mul_zero])
      fun k ↦ by simpa [G, neg_one_mul, ← sub_eq_add_neg, integral_const_mul,
        integral_sub (hInt (βstar - t k)) (hInt βstar)] using hstep_nn (-1) k
    rw [show (∫ w, h_lim w ∂P) = P.real {w | βstar ≤ L w} by
      change (∫ w, Set.indicator {w | βstar ≤ L w} (fun _ ↦ (1 : ℝ)) w ∂P) = _
      rw [integral_indicator (measurableSet_le measurable_const hL), setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def]] at hlim_nn
    have := mul_le_mul_of_nonneg_left hlim_nn hε.1.le
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul, mul_neg_one] at this
    linarith

private lemma sq_integral_mul_le {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ w, f w * g w ∂P) ^ 2 ≤ (∫ w, f w ^ 2 ∂P) * (∫ w, g w ^ 2 ∂P) := by
  let A : ℝ := ∫ w, f w ^ 2 ∂P; let B : ℝ := ∫ w, g w ^ 2 ∂P; let C : ℝ := ∫ w, f w * g w ∂P
  have hf2 : Integrable (fun w ↦ f w ^ 2) P := by simp_rw [sq]; exact hf.integrable_mul hf
  have hg2 : Integrable (fun w ↦ g w ^ 2) P := by simp_rw [sq]; exact hg.integrable_mul hg
  have hfg : Integrable (fun w ↦ f w * g w) P := hf.integrable_mul hg
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := fun t ↦ by
    have hpos : 0 ≤ ∫ w, (t * f w - g w) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun w ↦ (t * f w - g w) ^ 2) =
        fun w ↦ (t ^ 2 * f w ^ 2 - (2 * t) * (f w * g w)) + g w ^ 2 by ext w; ring,
      integral_add (f := fun w ↦ t ^ 2 * f w ^ 2 - (2 * t) * (f w * g w)) (g := fun w ↦ g w ^ 2)
        ((hf2.const_mul _).sub (hfg.const_mul _)) hg2,
      integral_sub (f := fun w ↦ t ^ 2 * f w ^ 2) (g := fun w ↦ (2 * t) * (f w * g w))
        (hf2.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul] at hpos
    change 0 ≤ t ^ 2 * A - 2 * t * C + B at hpos; linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hC
      have hq := hquad ((B + 1) / (2 * C)); rw [← hA0, zero_mul, zero_sub] at hq
      have hmul : 2 * C * ((B + 1) / (2 * C)) = B + 1 := by field_simp [hC]
      linarith
    change C ^ 2 ≤ A * B; rw [← hA0, hC0]; norm_num
  · have hq := mul_le_mul_of_nonneg_left (hquad (C / A)) hA_pos.le
    rw [mul_zero, show A * (A * (C / A) ^ 2 - 2 * C * (C / A) + B) = A * B - C ^ 2 by
      field_simp [hA_pos.ne']; ring] at hq
    change C ^ 2 ≤ A * B; linarith

private lemma integrable_homogVec_mul {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure P] (hLp : MemLp id 2 P) (a b : Fin n ⊕ Unit) :
    Integrable (fun w ↦ homogVec w a * homogVec w b) P := by
  have hmem : ∀ c : Fin n ⊕ Unit, MemLp (fun w ↦ homogVec w c) 2 P := fun c ↦ by
    rcases c with i | ⟨⟩
    · simpa using hLp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
    · simpa using memLp_const (1 : ℝ)
  exact (hmem a).integrable_mul (hmem b)

private lemma exists_dirac_gaussian_witness_of_cov_dom {n : ℕ} {μ d : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous L) (hL_pos : 0 < L (μ + d))
    (hΔ : (S - (ε / (1 - ε)) • Matrix.vecMulVec d.ofLp d.ofLp).PosSemidef) :
    ∃ P_bad ∈ ChanceConstrained.meanCovAmbiguitySet μ S, P_bad.real {w | L w ≤ 0} < 1 - ε := by
  have ht_open : IsOpen {s : ℝ | 0 < L (μ + s • d)} := isOpen_lt continuous_const
    (hL_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp ht_open 1 (by simpa using hL_pos)
  let t : ℝ := max (1 / 2 : ℝ) (1 - η / 2)
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hLt_pos : 0 < L (μ + t • d) := hη_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2)], by linarith [ht_Ioo.2]⟩)
  let p : ℝ := ε / (ε + t ^ 2 * (1 - ε))
  have ht2_Ioo : t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos ht_Ioo.1, by nlinarith [ht_Ioo.1, ht_Ioo.2]⟩
  have hden_pos : 0 < ε + t ^ 2 * (1 - ε) := add_pos hε.1 (mul_pos ht2_Ioo.1 (sub_pos.mpr hε.2))
  have hden_lt : ε + t ^ 2 * (1 - ε) < 1 := by nlinarith [hε.2, ht2_Ioo.2]
  have hp_Ioo : p ∈ Set.Ioo ε 1 := ⟨by rw [lt_div_iff₀ hden_pos]; nlinarith [hε.1, hden_lt],
    by rw [div_lt_one hden_pos]; linarith [mul_pos ht2_Ioo.1 (sub_pos.mpr hε.2)]⟩
  have hp_pos : 0 < p := hε.1.trans hp_Ioo.1; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_Ioo.2
  let x₁ := μ + t • d; let x₂ := μ - (p / (1 - p)) • (t • d); let P₁ := Measure.dirac x₁
  let P₂ := ProbabilityTheory.multivariateGaussian x₂
    ((1 - p)⁻¹ • (S - (ε / (1 - ε)) • Matrix.vecMulVec d.ofLp d.ofLp))
  have hP₁_mem := ChanceConstrained.dirac_mem_meanCovAmbiguitySet_zero x₁
  have hP₂_mem := ChanceConstrained.multivariateGaussian_mem_meanCovAmbiguitySet x₂
    (hΔ.smul (inv_nonneg.mpr h1p_pos.le))
  let P_bad := ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • P₂
  refine ⟨P_bad, ?_, ?_⟩
  · rcases mem_meanCovAmbiguitySet_iff_secondMomentMatrix.mp hP₁_mem with ⟨_, hLp₁, hmom₁⟩
    rcases mem_meanCovAmbiguitySet_iff_secondMomentMatrix.mp hP₂_mem with ⟨_, hLp₂, hmom₂⟩
    have hprob_bad : IsProbabilityMeasure P_bad := ⟨by
      dsimp only [P_bad]; rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp_pos.le h1p_pos.le,
        add_sub_cancel, ENNReal.ofReal_one]⟩
    rw [mem_meanCovAmbiguitySet_iff_secondMomentMatrix]
    refine ⟨hprob_bad, (memLp_add_measure).mpr ⟨hLp₁.smul_measure ENNReal.ofReal_ne_top,
      hLp₂.smul_measure ENNReal.ofReal_ne_top⟩, fun a b ↦ ?_⟩
    rw [integral_add_measure ((integrable_homogVec_mul hLp₁ a b).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_homogVec_mul hLp₂ a b).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp_pos.le,
      ENNReal.toReal_ofReal h1p_pos.le, smul_eq_mul, smul_eq_mul, hmom₁ a b, hmom₂ a b]
    have hp_ratio : p / (1 - p) * t ^ 2 = ε / (1 - ε) := by
      have h1p_eq : 1 - p = t ^ 2 * (1 - ε) / (ε + t ^ 2 * (1 - ε)) := by
        dsimp [p]; field_simp [hden_pos.ne']; ring
      dsimp [p]; rw [h1p_eq]
      field_simp [hden_pos.ne', ht_Ioo.1.ne', ht2_Ioo.1.ne', (sub_pos.mpr hε.2).ne']
    rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
    · simp only [secondMomentMatrix_inl_inl, Matrix.zero_apply, zero_add, Matrix.smul_apply,
        smul_eq_mul, x₁, x₂, Matrix.sub_apply, Matrix.vecMulVec_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply]
      rw [show p * ((μ.ofLp i + t * d.ofLp i) * (μ.ofLp j + t * d.ofLp j)) +
          (1 - p) * ((1 - p)⁻¹ * (S i j - ε / (1 - ε) * (d.ofLp i * d.ofLp j)) +
            (μ.ofLp i - p / (1 - p) * (t * d.ofLp i)) *
              (μ.ofLp j - p / (1 - p) * (t * d.ofLp j))) =
          S i j + μ.ofLp i * μ.ofLp j - ε / (1 - ε) * (d.ofLp i * d.ofLp j) +
            (p / (1 - p) * t ^ 2) * (d.ofLp i * d.ofLp j) by field_simp [h1p_pos.ne']; ring,
        hp_ratio]; ring
    · simp only [secondMomentMatrix_inl_inr, x₁, x₂, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; field_simp [h1p_pos.ne']; ring
    · simp only [secondMomentMatrix_inr_inl, x₁, x₂, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; field_simp [h1p_pos.ne']; ring
    · simp only [secondMomentMatrix_inr_inr]; ring
  · have hEm : MeasurableSet {w | L w ≤ 0} := measurableSet_le hL_cont.measurable measurable_const
    have hx₁ : x₁ ∉ {w | L w ≤ 0} := by simp only [mem_ofPred_eq, not_le]; exact hLt_pos
    have hP₂_le : P₂ {w | L w ≤ 0} ≤ 1 := by
      have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP₂_mem).1; exact prob_le_one
    have hmeas_le : P_bad {w | L w ≤ 0} ≤ ENNReal.ofReal (1 - p) := by
      dsimp only [P_bad]; rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        show P₁ {w | L w ≤ 0} = 0 by simp [P₁, Measure.dirac_apply' _ hEm, hx₁], mul_zero, zero_add]
      exact mul_le_of_le_one_right bot_le hP₂_le
    have hreal_le : P_bad.real {w | L w ≤ 0} ≤ 1 - p := by
      simpa only [Measure.real_def, ENNReal.toReal_ofReal h1p_pos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    linarith [hp_Ioo.1]

/-- **Exact equivalence for concave losses**: for `S.PosSemidef`, `ε ∈ Set.Ioo 0 1`, and a
concave loss `L : EuclideanSpace ℝ (Fin n) → ℝ` on `Set.univ`,
`erealWcCVaR μ S ε L ≤ 0` holds if and only if
`1 - ε ≤ P.real {w | L w ≤ 0}` for all `P ∈ ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem erealWcCVaR_le_zero_iff_probReal_ge_of_concave {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : ConcaveOn ℝ Set.univ L) :
    erealWcCVaR μ S ε L ≤ 0 ↔
      ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, 1 - ε ≤ P.real {w | L w ≤ 0} := by
  have hL_cont := concaveOn_univ_continuous hL; have hL_meas := hL_cont.measurable
  refine ⟨erealWcCVaR_le_zero_imp_probReal_ge hε hL_meas, fun hall ↦ ?_⟩; by_contra! hpos
  obtain ⟨P, hP, hP_pos⟩ : ∃ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
      (0 : EReal) < erealCVaR P ε L := by
    by_contra! hle; exact hpos.not_ge (by rw [erealWcCVaR_apply]; exact iSup₂_le hle)
  have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  have hInt := integrable_max_sub_of_concave hP hL
  have hP_ne_top : erealCVaR P ε L ≠ ⊤ := fun htop ↦ by
    have hle0 := erealCVaR_apply (P := P) (ε := ε) (L := L) ▸ iInf_le _ 0
    rw [htop, erealCvarObj_eq_coe_of_integrable_max hε.1.le (hInt 0)] at hle0
    exact EReal.coe_ne_top _ (top_le_iff.mp hle0)
  let δ := (erealCVaR P ε L).toReal
  have hcoe_P : (δ : EReal) = erealCVaR P ε L :=
    EReal.coe_toReal hP_ne_top (erealCVaR_ne_bot P hε hL_meas)
  have hδ_pos : 0 < δ := by rwa [← hcoe_P, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hP_pos
  obtain ⟨βstar, hβ_min⟩ := exists_isMinOn_realCvarObj hε hL_meas hInt
  have hδ_le_min : δ ≤ βstar + ε⁻¹ * ∫ w, max (L w - βstar) 0 ∂P := by
    have hle := erealCVaR_apply (P := P) (ε := ε) (L := L) ▸ iInf_le _ βstar
    rwa [← hcoe_P, erealCvarObj_eq_coe_of_integrable_max hε.1.le (hInt βstar),
      EReal.coe_le_coe_iff] at hle
  obtain ⟨hp_gt_le, hp_ge_ge⟩ := probReal_gt_le_and_le_probReal_ge_of_isMin hε hL_meas hInt hβ_min
  let E_gt : Set (EuclideanSpace ℝ (Fin n)) := {w | βstar < L w}
  let E_eq : Set (EuclideanSpace ℝ (Fin n)) := {w | L w = βstar}
  have hE_gt_m : MeasurableSet E_gt := measurableSet_lt measurable_const hL_meas
  have hE_eq_m : MeasurableSet E_eq := (isClosed_eq hL_cont continuous_const).measurableSet
  have hE_disj : Disjoint E_gt E_eq := Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
    change βstar < L w at hw1; change L w = βstar at hw2; linarith
  have hp_sum : P.real E_gt + P.real E_eq = P.real {w | βstar ≤ L w} := by
    rw [← measureReal_union hE_disj hE_eq_m]; congr 1; ext w
    simp only [mem_union, E_gt, E_eq, mem_ofPred_eq, le_iff_lt_or_eq, eq_comm]
  let c : ℝ := if P.real E_eq = 0 then 0 else (ε - P.real E_gt) / P.real E_eq
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [c]; split_ifs with heq0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm heq0)
      exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩
  have hZ_sum : P.real E_gt + c * P.real E_eq = ε := by
    dsimp [c]; split_ifs with heq0
    · rw [heq0, add_zero] at hp_sum; rw [heq0, mul_zero, add_zero]; linarith
    · rw [div_mul_cancel₀ _ heq0]; ring
  let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    ε⁻¹ * (Set.indicator E_gt (fun _ ↦ (1 : ℝ)) w + c * Set.indicator E_eq (fun _ ↦ (1 : ℝ)) w)
  have hZ_meas : Measurable Z := ((measurable_const.indicator hE_gt_m).add
    ((measurable_const.indicator hE_eq_m).const_mul c)).const_mul ε⁻¹
  have hZ_bounds : ∀ w, 0 ≤ Z w ∧ Z w ≤ ε⁻¹ := fun w ↦ by
    dsimp [Z]; have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.1.le
    by_cases hgt : w ∈ E_gt
    · simp [hgt, Set.disjoint_left.mp hE_disj hgt, hinv]
    · by_cases heq : w ∈ E_eq <;>
        simp [hgt, heq, mul_nonneg hinv hc_Icc.1, mul_le_of_le_one_right hinv hc_Icc.2, hε.1.le]
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable ε⁻¹
    (ae_of_all P fun w ↦ by rw [Real.norm_of_nonneg (hZ_bounds w).1]; exact (hZ_bounds w).2)
  have hZ_integral : (∫ w, Z w ∂P) = 1 := by
    change (∫ w, ε⁻¹ * (Set.indicator E_gt (fun _ ↦ (1 : ℝ)) w +
      c * Set.indicator E_eq (fun _ ↦ (1 : ℝ)) w) ∂P) = 1
    rw [integral_const_mul, integral_add ((integrable_const 1).indicator hE_gt_m)
        (((integrable_const 1).indicator hE_eq_m).const_mul c), integral_const_mul,
      integral_indicator hE_gt_m, integral_indicator hE_eq_m, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    change ε⁻¹ * (P.real E_gt + c * P.real E_eq) = 1; rw [hZ_sum, inv_mul_cancel₀ hε.1.ne']
  have hZL_eq : (fun w ↦ Z w * L w) = fun w ↦ ε⁻¹ * max (L w - βstar) 0 + βstar * Z w := by
    ext w; suffices Z w * (L w - βstar) = ε⁻¹ * max (L w - βstar) 0 by linarith
    rcases lt_trichotomy (L w) βstar with hlt | heq | hgt
    · rw [show Z w = 0 by simp [Z, E_gt, E_eq, hlt.not_gt, hlt.ne], zero_mul,
        max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]
    · rw [sub_eq_zero.mpr heq, mul_zero, max_self, mul_zero]
    · have hm1 : w ∈ E_gt := hgt
      rw [show Z w = ε⁻¹ by simp [Z, hm1, Set.disjoint_left.mp hE_disj hm1],
        max_eq_left (sub_nonneg.mpr hgt.le)]
  have hZL_int : Integrable (fun w ↦ Z w * L w) P :=
    hZL_eq ▸ ((hInt βstar).const_mul ε⁻¹).add (hZ_int.const_mul βstar)
  have hZL_integral : (∫ w, Z w * L w ∂P) = βstar + ε⁻¹ * ∫ w, max (L w - βstar) 0 ∂P := by
    rw [hZL_eq, integral_add ((hInt βstar).const_mul ε⁻¹) (hZ_int.const_mul βstar),
      integral_const_mul, integral_const_mul, hZ_integral]; ring
  let Znn : EuclideanSpace ℝ (Fin n) → ℝ≥0 := fun w ↦ Real.toNNReal (Z w)
  have hZnn_meas : Measurable Znn := hZ_meas.real_toNNReal
  have hZnn_coe : ∀ w, (Znn w : ℝ) = Z w := fun w ↦ Real.coe_toNNReal (Z w) (hZ_bounds w).1
  let Q := P.withDensity (fun w ↦ (Znn w : ℝ≥0∞))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      show (∫⁻ w, (Znn w : ℝ≥0∞) ∂P) = ∫⁻ w, ENNReal.ofReal (Z w) ∂P from rfl,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all P fun w ↦ (hZ_bounds w).1),
      hZ_integral, ENNReal.ofReal_one]⟩
  have hLp_P : MemLp id 2 P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).2.1
  have hQ_id_int : Integrable id Q := by
    rw [integrable_withDensity_iff_integrable_smul hZnn_meas, show (fun w ↦ Znn w • id w) =
      fun w ↦ Z w • w from funext fun w ↦ by simp [NNReal.smul_def, hZnn_coe w]]
    refine ((hLp_P.integrable one_le_two).norm.const_mul ε⁻¹).mono'
      (hZ_meas.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all P fun w ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hZ_bounds w).1]
    exact mul_le_mul_of_nonneg_right (hZ_bounds w).2 (norm_nonneg w)
  have hQ_L_int : Integrable (L ∘ id) Q := by
    rw [integrable_withDensity_iff_integrable_smul hZnn_meas]
    simpa only [Function.comp_def, id_eq, NNReal.smul_def, smul_eq_mul, hZnn_coe] using hZL_int
  have hjensen := hL.le_map_integral hL_cont.continuousOn isClosed_univ
    (ae_of_all Q fun _ ↦ mem_univ _) hQ_id_int hQ_L_int
  have hQ_L_integral : (∫ w, (L ∘ id) w ∂Q) = βstar + ε⁻¹ * ∫ w, max (L w - βstar) 0 ∂P := by
    rw [integral_withDensity_eq_integral_smul hZnn_meas]
    simpa only [Function.comp_def, id_eq, NNReal.smul_def, smul_eq_mul, hZnn_coe] using hZL_integral
  let mQ := ∫ w, w ∂Q; let d := mQ - μ
  have hL_md_pos : 0 < L (μ + d) := by
    simp only [Function.comp_def, id_eq] at hjensen hQ_L_integral
    rw [show μ + d = mQ by dsimp [d]; abel]; linarith
  have hinner_d : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, d⟫ = ∫ w, (Z w - 1) * ⟪v, w - μ⟫ ∂P :=
    fun v ↦ by
      have hv_int :=
        (ChanceConstrained.memLp_inner_of_mem_meanCovAmbiguitySet hP v).integrable one_le_two
      have hvQ : ⟪v, mQ⟫ = ∫ w, Z w * ⟪v, w⟫ ∂P := by
        have h1 := ((innerSL ℝ v).integral_comp_comm hQ_id_int).symm
        simp only [innerSL_apply_apply, id_eq] at h1
        rw [h1, integral_withDensity_eq_integral_smul hZnn_meas]
        exact integral_congr_ae (.of_forall fun w ↦ by simp [NNReal.smul_def, hZnn_coe])
      have hZv_int : Integrable (fun w ↦ Z w * ⟪v, w⟫) P := (hv_int.norm.const_mul ε⁻¹).mono'
        (hZ_meas.aestronglyMeasurable.mul hv_int.aestronglyMeasurable) (ae_of_all P fun w ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hZ_bounds w).1, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hZ_bounds w).2 (abs_nonneg _))
      rw [inner_sub_right, hvQ, show (fun w ↦ (Z w - 1) * ⟪v, w - μ⟫) =
          fun w ↦ (Z w * ⟪v, w⟫ - ⟪v, μ⟫ * Z w) - (⟪v, w⟫ - ⟪v, μ⟫) by
            ext w; rw [inner_sub_right]; ring,
        integral_sub (f := fun w ↦ Z w * ⟪v, w⟫ - ⟪v, μ⟫ * Z w) (g := fun w ↦ ⟪v, w⟫ - ⟪v, μ⟫)
          (hZv_int.sub (hZ_int.const_mul _)) (hv_int.sub (integrable_const _)),
        integral_sub (f := fun w ↦ Z w * ⟪v, w⟫) (g := fun w ↦ ⟪v, μ⟫ * Z w)
          hZv_int (hZ_int.const_mul _),
        integral_sub (f := fun w ↦ ⟪v, w⟫) (g := fun _ ↦ ⟪v, μ⟫) hv_int (integrable_const _),
        integral_const_mul, hZ_integral,
        ChanceConstrained.integral_inner_of_mem_meanCovAmbiguitySet hP v,
        integral_const, probReal_univ, one_smul]; ring
  have hZ_Lp : MemLp Z 2 P :=
    memLp_of_bounded (ae_of_all P fun w ↦ hZ_bounds w) hZ_meas.aestronglyMeasurable 2
  have hZ1_sq : (∫ w, (Z w - 1) ^ 2 ∂P) ≤ (1 - ε) / ε := by
    have hZ2_int : Integrable (fun w ↦ Z w ^ 2) P := by
      simp_rw [sq]; exact hZ_Lp.integrable_mul hZ_Lp
    have hZ2_le : (∫ w, Z w ^ 2 ∂P) ≤ ε⁻¹ :=
      (integral_mono hZ2_int (hZ_int.const_mul ε⁻¹) fun w ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hZ_bounds w).2 (hZ_bounds w).1).trans_eq
        (by rw [integral_const_mul, hZ_integral, mul_one])
    rw [show (fun w ↦ (Z w - 1) ^ 2) = fun w ↦ (Z w ^ 2 - 2 * Z w) + 1 by ext w; ring,
      integral_add (f := fun w ↦ Z w ^ 2 - 2 * Z w) (g := fun _ ↦ (1 : ℝ))
        (hZ2_int.sub (hZ_int.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun w ↦ Z w ^ 2) (g := fun w ↦ 2 * Z w) hZ2_int (hZ_int.const_mul 2),
      integral_const_mul, hZ_integral, integral_const, probReal_univ, one_smul]
    linarith [show ε⁻¹ - 1 = (1 - ε) / ε by field_simp [hε.1.ne']]
  have hΔ_psd : (S - (ε / (1 - ε)) • Matrix.vecMulVec d.ofLp d.ofLp).PosSemidef := by
    have hS_symm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
    have hvmv_symm : (Matrix.vecMulVec d.ofLp d.ofLp).IsSymm := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      (hS_symm.sub (hvmv_symm.smul (ε / (1 - ε))))) fun x ↦ ?_
    let v := WithLp.toLp 2 x
    have hv_Lp : MemLp (fun w ↦ ⟪v, w - μ⟫) 2 P := by
      have hm := (ChanceConstrained.memLp_inner_of_mem_meanCovAmbiguitySet hP v).sub
        (memLp_const ⟪v, μ⟫)
      rwa [show ((fun ζ ↦ ⟪v, ζ⟫) - fun _ ↦ ⟪v, μ⟫) = fun w ↦ ⟪v, w - μ⟫ from
        funext fun w ↦ (inner_sub_right v w μ).symm] at hm
    have hv_var : (∫ w, ⟪v, w - μ⟫ ^ 2 ∂P) = x ⬝ᵥ (S *ᵥ x) := by
      have hv_var' := ChanceConstrained.variance_inner_of_mem_meanCovAmbiguitySet hP v
      rw [variance_eq_integral (ChanceConstrained.memLp_inner_of_mem_meanCovAmbiguitySet hP
            v).aemeasurable, ChanceConstrained.integral_inner_of_mem_meanCovAmbiguitySet hP v]
        at hv_var'
      have hquad : ⟪v, S.toEuclideanLin v⟫ = x ⬝ᵥ (S *ᵥ x) := by
        simp [v, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
      rw [← show (fun w ↦ (⟪v, w⟫ - ⟪v, μ⟫) ^ 2) = fun w ↦ ⟪v, w - μ⟫ ^ 2 from
        funext fun w ↦ by rw [inner_sub_right], hv_var', hquad]
    have hcs := sq_integral_mul_le (hZ_Lp.sub (memLp_const 1)) hv_Lp
    change (∫ w, (Z w - 1) * ⟪v, w - μ⟫ ∂P) ^ 2 ≤
      (∫ w, (Z w - 1) ^ 2 ∂P) * ∫ w, ⟪v, w - μ⟫ ^ 2 ∂P at hcs
    rw [← hinner_d v, hv_var] at hcs
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
    have hS_nn : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
    have hbd : (ε / (1 - ε)) * ⟪v, d⟫ ^ 2 ≤ x ⬝ᵥ (S *ᵥ x) := by
      have hmul := mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_right hZ1_sq hS_nn)) (div_pos hε.1 h1ε_pos).le
      rwa [← mul_assoc, show (ε / (1 - ε)) * ((1 - ε) / ε) = 1 by
        field_simp [hε.1.ne', h1ε_pos.ne'], one_mul] at hmul
    have hvd_sq : x ⬝ᵥ (Matrix.vecMulVec d.ofLp d.ofLp *ᵥ x) = ⟪v, d⟫ ^ 2 := by
      rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm d.ofLp x, show x ⬝ᵥ d.ofLp = ⟪v, d⟫ by
          simp [v, PiLp.inner_apply, dotProduct, mul_comm], sq]
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hvd_sq]; linarith
  obtain ⟨P_bad, hP_bad_mem, hP_bad_lt⟩ :=
    exists_dirac_gaussian_witness_of_cov_dom hε hL_cont hL_md_pos hΔ_psd
  exact absurd (hall P_bad hP_bad_mem) hP_bad_lt.not_ge

/-- **Exact equivalence for concave CBF residuals**: when `w ↦ -h (controlAffineStep f g x u w)`
is concave on `Set.univ`, `S_w.PosSemidef`, and `ε ∈ Set.Ioo 0 1`, `IsRiskCBFAdmissible` holds iff
`1 - ε ≤ P.real {w | α * h x - h (controlAffineStep f g x u w) ≤ 0}` for all
`P ∈ ChanceConstrained.meanCovAmbiguitySet 0 S_w`. -/
theorem isRiskCBFAdmissible_iff_probReal_ge_of_concave {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε α : ℝ} (hε : ε ∈ Set.Ioo 0 1) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hL : ConcaveOn ℝ Set.univ (fun w ↦ -h (controlAffineStep f g x u w))) :
    IsRiskCBFAdmissible f g S_w ε α h x u ↔
      ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet 0 S_w,
        1 - ε ≤ P.real {w | α * h x - h (controlAffineStep f g x u w) ≤ 0} := by
  have hconc : ConcaveOn ℝ Set.univ (fun w ↦ α * h x - h (controlAffineStep f g x u w)) := by
    rw [show (fun w ↦ α * h x - h (controlAffineStep f g x u w)) =
        (fun _ ↦ α * h x) + (fun w ↦ -h (controlAffineStep f g x u w)) by
      ext w; simp only [Pi.add_apply]; ring]
    exact (concaveOn_const (α * h x) convex_univ).add hL
  exact erealWcCVaR_cbfResidual_le_zero_iff.trans
    (erealWcCVaR_le_zero_iff_probReal_ge_of_concave hS hε hconc)

end ConcaveLossEquiv

/-! ### Exact equivalence for quadratic losses -/

section QuadLossEquiv

private lemma hasQuadGrowth_quadLoss {n : ℕ} (Pmat : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) : HasQuadGrowth (quadLoss Pmat q r) :=
  hasQuadGrowth_quadForm Pmat q r

private lemma sum_update_two_eq {Idx M : Type*} [Fintype Idx] [DecidableEq Idx] [AddCommMonoid M]
    {i j : Idx} (hij : i ≠ j) (v : Idx → (Idx → ℝ)) (u₁ u₂ : Idx → ℝ) (f : (Idx → ℝ) → M)
    (hpair : f u₁ + f u₂ = f (v i) + f (v j)) :
    (∑ k : Idx, f (Function.update (Function.update v i u₁) j u₂ k)) = ∑ k : Idx, f (v k) := by
  let v' := Function.update (Function.update v i u₁) j u₂
  have hv'i : v' i = u₁ := by dsimp [v']; rw [Function.update_of_ne hij, Function.update_self]
  have hv'j : v' j = u₂ := Function.update_self _ _ _
  have hv'k : ∀ k, k ≠ i → k ≠ j → v' k = v k := fun k hki hkj ↦ by
    dsimp [v']; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hj_erase : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  change (∑ k : Idx, f (v' k)) = ∑ k : Idx, f (v k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_erase,
    ← Finset.add_sum_erase _ (fun k ↦ f (v k)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ f (v k)) hj_erase]
  have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, f (v' k)) =
      ∑ k ∈ (Finset.univ.erase i).erase j, f (v k) := Finset.sum_congr rfl fun k hk ↦ by
    have h1 := Finset.mem_erase.mp hk; rw [hv'k k (Finset.mem_erase.mp h1.2).1 h1.1]
  rw [hv'i, hv'j, hrest, ← add_assoc, ← add_assoc, hpair]

private lemma posSemidef_rankOne_decomp_aux {Idx : Type*} [Fintype Idx] {H : Matrix Idx Idx ℝ}
    (hH : H.IsSymm) : ∀ (N : ℕ) (v : Idx → (Idx → ℝ)),
      (Finset.univ.filter fun k ↦ v k ⬝ᵥ (H *ᵥ v k) ≠ 0).card ≤ N →
      0 ≤ (∑ k : Idx, v k ⬝ᵥ (H *ᵥ v k)) →
      ∃ u : Idx → (Idx → ℝ),
        (∑ k : Idx, Matrix.vecMulVec (u k) (u k)) = (∑ k : Idx, Matrix.vecMulVec (v k) (v k)) ∧
        ∀ k : Idx, 0 ≤ u k ⬝ᵥ (H *ᵥ u k) := by
  classical
  intro N; induction N with
  | zero =>
    intro v hcard _; have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨v, rfl, fun k ↦ ?_⟩; by_contra! hk_neg
    have hmem : k ∈ Finset.univ.filter fun k ↦ v k ⬝ᵥ (H *ᵥ v k) ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg.ne⟩
    rw [h0] at hmem; exact Finset.notMem_empty k hmem
  | succ N ih =>
    intro v hcard hsum; by_cases hall : ∀ k : Idx, 0 ≤ v k ⬝ᵥ (H *ᵥ v k)
    · exact ⟨v, rfl, hall⟩
    · push Not at hall; obtain ⟨i, hi_neg⟩ := hall
      have hj_ex : ∃ j : Idx, 0 < v j ⬝ᵥ (H *ᵥ v j) := by
        by_contra! hle; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ.erase i) ↦ hle k]
      obtain ⟨j, hj_pos⟩ := hj_ex; have hij : i ≠ j := fun h ↦ by subst h; linarith
      let φ : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - t) • v i + Real.sqrt t • v j) ⬝ᵥ
        (H *ᵥ (Real.sqrt (1 - t) • v i + Real.sqrt t • v j))
      obtain ⟨t, ht_Icc, ht_zero⟩ := intermediate_value_Icc zero_le_one
        (by dsimp [φ]; fun_prop : Continuous φ).continuousOn
        ⟨(by simpa [φ] using hi_neg.le : φ 0 ≤ 0), (by simpa [φ] using hj_pos.le : 0 ≤ φ 1)⟩
      let c := Real.sqrt (1 - t); let s := Real.sqrt t
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s]; rw [Real.sq_sqrt (sub_nonneg.mpr ht_Icc.2), Real.sq_sqrt ht_Icc.1]; ring
      let u₁ := c • v i + s • v j; let u₂ := (-s) • v i + c • v j
      have huv_vmv : Matrix.vecMulVec u₁ u₁ + Matrix.vecMulVec u₂ u₂ =
          Matrix.vecMulVec (v i) (v i) + Matrix.vecMulVec (v j) (v j) := by
        ext a b; simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, u₁, u₂]
        rw [show (c * v i a + s * v j a) * (c * v i b + s * v j b) +
            (-s * v i a + c * v j a) * (-s * v i b + c * v j b) =
          (c ^ 2 + s ^ 2) * (v i a * v i b) + (c ^ 2 + s ^ 2) * (v j a * v j b) by ring,
          hcs, one_mul, one_mul]
      have hcomm : v j ⬝ᵥ (H *ᵥ v i) = v i ⬝ᵥ (H *ᵥ v j) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
      have huv_quad : u₁ ⬝ᵥ (H *ᵥ u₁) + u₂ ⬝ᵥ (H *ᵥ u₂) =
          v i ⬝ᵥ (H *ᵥ v i) + v j ⬝ᵥ (H *ᵥ v j) := by
        dsimp [u₁, u₂]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
          add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm]
        rw [show (c * (c * (v i ⬝ᵥ H *ᵥ v i) + s * (v i ⬝ᵥ H *ᵥ v j)) +
              s * (c * (v i ⬝ᵥ H *ᵥ v j) + s * (v j ⬝ᵥ H *ᵥ v j))) +
            ((-s) * ((-s) * (v i ⬝ᵥ H *ᵥ v i) + c * (v i ⬝ᵥ H *ᵥ v j)) +
              c * ((-s) * (v i ⬝ᵥ H *ᵥ v j) + c * (v j ⬝ᵥ H *ᵥ v j))) =
          (c ^ 2 + s ^ 2) * (v i ⬝ᵥ H *ᵥ v i) + (c ^ 2 + s ^ 2) * (v j ⬝ᵥ H *ᵥ v j) by ring,
          hcs, one_mul, one_mul]
      let v' := Function.update (Function.update v i u₁) j u₂
      have hS'_sub : (Finset.univ.filter fun k ↦ v' k ⬝ᵥ (H *ᵥ v' k) ≠ 0) ⊆
          (Finset.univ.filter fun k ↦ v k ⬝ᵥ (H *ᵥ v k) ≠ 0).erase i := by
        intro k hk; rw [Finset.mem_filter] at hk
        have hki : k ≠ i := fun hki ↦ by
          subst hki; dsimp [v'] at hk
          rw [Function.update_of_ne hij, Function.update_self] at hk; exact hk.2 ht_zero
        refine Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
        by_cases hkj : k = j
        · subst hkj; exact hj_pos.ne'
        · dsimp [v'] at hk
          rw [Function.update_of_ne hkj, Function.update_of_ne hki] at hk; exact hk.2
      have hcard' : (Finset.univ.filter fun k ↦ v' k ⬝ᵥ (H *ᵥ v' k) ≠ 0).card ≤ N := by
        have h1 := Finset.card_le_card hS'_sub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_neg.ne⟩)]
          at h1; omega
      obtain ⟨u, hu_vmv, hu_nn⟩ := ih v' hcard'
        ((sum_update_two_eq hij v u₁ u₂ (fun x ↦ x ⬝ᵥ (H *ᵥ x)) huv_quad).symm ▸ hsum)
      exact ⟨u, hu_vmv.trans (sum_update_two_eq hij v u₁ u₂ (fun x ↦ Matrix.vecMulVec x x) huv_vmv),
        hu_nn⟩

private lemma exists_rankOne_nonneg_of_trace_nonneg {Idx : Type*} [Fintype Idx]
    {W₁ H : Matrix Idx Idx ℝ} (hW : W₁.PosSemidef) (hH : H.IsSymm) (htr : 0 ≤ (H * W₁).trace) :
    ∃ u : Idx → (Idx → ℝ), (∑ k : Idx, Matrix.vecMulVec (u k) (u k)) = W₁ ∧
      ∀ k : Idx, 0 ≤ u k ⬝ᵥ (H *ᵥ u k) := by
  classical
  let R : Matrix Idx Idx ℝ := CFC.sqrt W₁
  have hR : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W₁)).isHermitian
  let v : Idx → (Idx → ℝ) := fun k a ↦ R a k
  have hv_sum : (∑ k : Idx, Matrix.vecMulVec (v k) (v k)) = W₁ := by
    ext a b; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, v]
    calc ∑ k : Idx, R a k * R b k = ∑ k : Idx, R a k * R k b :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hR.apply k b]
      _ = (R * R) a b := (Matrix.mul_apply (M := R) (N := R) (i := a) (k := b)).symm
      _ = W₁ a b := by rw [CFC.sqrt_mul_sqrt_self W₁ hW.nonneg]
  have htr_sum : (∑ k : Idx, v k ⬝ᵥ (H *ᵥ v k)) = (H * W₁).trace := by
    simp_rw [fun k ↦ show v k ⬝ᵥ (H *ᵥ v k) = (H * Matrix.vecMulVec (v k) (v k)).trace by
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm],
      ← Matrix.trace_sum, ← Matrix.mul_sum, hv_sum]
  obtain ⟨u, hu_vmv, hu_nn⟩ := posSemidef_rankOne_decomp_aux hH (Fintype.card Idx) v
    (Finset.card_filter_le _ _) (htr_sum.symm ▸ htr)
  exact ⟨u, hu_vmv.trans hv_sum, hu_nn⟩

private lemma sdp_uniform_gap_of_wcCVaR_pos {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (Pmat : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (r cStar : ℝ)
    (hc_pos : 0 < cStar) (hc_eq : cStar = wcCVaR μ S ε (quadLoss Pmat q r)) :
    let E₀₀ := Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 1
    let H'₀ := Matrix.homogQuadMatrix Pmat q.ofLp (r - cStar / 2)
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (τ : ℝ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      0 ≤ τ → M.PosSemidef → (M - E₀₀ - τ • H'₀).PosSemidef →
      ε + δ₀ ≤ (secondMomentMatrix μ S * M).trace := by
  intro E₀₀ H'₀; set Ω := secondMomentMatrix μ S
  have hε_pos : 0 < ε := hε.1; have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  let r' : ℝ := r - cStar / 2
  have hwc_L' : wcCVaR μ S ε (quadLoss Pmat q r') = cStar / 2 := by
    rw [show quadLoss Pmat q r' = fun w ↦ quadLoss Pmat q r w + (-cStar / 2) by
        ext w; simp only [quadLoss_apply, r']; ring,
      wcCVaR_add_const hS hε (hasQuadGrowth_quadLoss Pmat q r) (-cStar / 2), ← hc_eq]; ring
  have htau_pos : ∀ (τ : ℝ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      0 < τ → M.PosSemidef → (M - E₀₀ - τ • H'₀).PosSemidef →
        ε + ε * (cStar / 2) * τ ≤ (Ω * M).trace := fun τ M hτ hM hM_sub ↦ by
    have hfeas : IsQuadCVaRSDPFeasible Pmat q r' (-τ⁻¹) (τ⁻¹ • M) := by
      refine ⟨hM.smul (inv_nonneg.mpr hτ.le), ?_⟩
      rw [show Matrix.homogQuadMatrix Pmat q.ofLp (r' - (-τ⁻¹)) = τ⁻¹ • E₀₀ + H'₀ by
          ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [E₀₀, H'₀, r', sub_neg_eq_add]; ring,
        show τ⁻¹ • M - (τ⁻¹ • E₀₀ + H'₀) = τ⁻¹ • (M - E₀₀ - τ • H'₀) by
          rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]; abel]
      exact hM_sub.smul (inv_nonneg.mpr hτ.le)
    have hL'_qg := hasQuadGrowth_quadLoss Pmat q r'
    have hinf_le : wcCVaR μ S ε (quadLoss Pmat q r') ≤ (-τ⁻¹) + ε⁻¹ *
        sSup ((fun prob ↦ ∫ ξ, max (quadLoss Pmat q r' ξ - (-τ⁻¹)) 0 ∂prob) ''
          ChanceConstrained.meanCovAmbiguitySet μ S) :=
      (wcCVaR_eq_sInf_sSup hS hε hL'_qg).symm ▸
        csInf_le (bddBelow_range_wcCvarObj_of_hasQuadGrowth μ hS hε hL'_qg) ⟨-τ⁻¹, rfl⟩
    have hsup_le : sSup ((fun prob ↦ ∫ ξ, max (quadLoss Pmat q r' ξ - (-τ⁻¹)) 0 ∂prob) ''
        ChanceConstrained.meanCovAmbiguitySet μ S) ≤ τ⁻¹ * (Ω * M).trace := by
      refine csSup_le ((ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).image _) ?_
      rintro _ ⟨prob, hprob, rfl⟩
      simpa only [Ω, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] using
        integral_max_quadLoss_le_trace_of_sdpFeasible hprob hfeas
    rw [hwc_L'] at hinf_le
    have hmul := mul_le_mul_of_nonneg_left (hinf_le.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hε.1.le)) _))
      (mul_pos hε.1 hτ).le
    rw [show (ε * τ) * (-τ⁻¹ + ε⁻¹ * (τ⁻¹ * (Ω * M).trace)) = -ε + (Ω * M).trace by
      field_simp [hε.1.ne', hτ.ne']] at hmul; linarith
  obtain ⟨prob₀, hprob₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  have hprob₀_inst := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hprob₀).1
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {w | ‖w‖ ≤ (k : ℝ)}
  have hB_mono : Monotone B := fun i j hij _ (hw : ‖_‖ ≤ (i : ℝ)) ↦
    le_trans hw (Nat.cast_le.mpr hij)
  have hB_union : (⋃ k : ℕ, B k) = Set.univ := by
    ext w; simp only [mem_iUnion, B, mem_ofPred_eq, mem_univ, iff_true]; exact exists_nat_ge ‖w‖
  have htend_real : Tendsto (fun k ↦ prob₀.real (B k)) atTop (nhds 1) := by
    change Tendsto (ENNReal.toReal ∘ (prob₀ ∘ B)) atTop (nhds (ENNReal.toReal 1))
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (by
      simpa only [hB_union, measure_univ] using tendsto_measure_iUnion_atTop (μ := prob₀) hB_mono)
  obtain ⟨R, hR⟩ := (htend_real.eventually
    (Ioi_mem_nhds (by linarith [hε.2] : (3 + ε) / 4 < 1))).exists
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_quadLoss_growth_bound Pmat q r'
  let C_R : ℝ := C * (1 + (R : ℝ) ^ 2); have hCR1 : C_R + 1 ≠ 0 := by positivity
  have h3ε : 3 + ε ≠ 0 := by linarith
  let τ₀ : ℝ := (1 - ε) / (2 * (3 + ε) * (C_R + 1)); have hτ₀_pos : 0 < τ₀ := by positivity
  let δ₀ : ℝ := min (5 * (1 - ε) / 8) (ε * (cStar / 2) * τ₀)
  refine ⟨δ₀, lt_min (by positivity) (by positivity), fun τ M hτ hM hM_sub ↦ ?_⟩
  rcases le_or_gt τ τ₀ with hτ_le | hτ_gt
  · have hBm : MeasurableSet (B R) := measurableSet_le continuous_norm.measurable measurable_const
    have hlow_coeff_nn : 0 ≤ 1 - τ * C_R := by
      have h1 : τ * C_R ≤ τ₀ * (C_R + 1) :=
        mul_le_mul hτ_le (by linarith) (by positivity) hτ₀_pos.le
      have h2 : τ₀ * (C_R + 1) = (1 - ε) / (2 * (3 + ε)) := by dsimp [τ₀]; field_simp [hCR1, h3ε]
      have h3 : (1 - ε) / (2 * (3 + ε)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith : 0 < 2 * (3 + ε))]; linarith
      linarith
    have hpt_lb : ∀ w, Set.indicator (B R) (fun _ ↦ 1 - τ * C_R) w ≤
        homogVec w ⬝ᵥ (M *ᵥ homogVec w) := fun w ↦ by
      by_cases hw : w ∈ B R
      · simp only [hw, Set.indicator_of_mem]
        have hdiff : 0 ≤ homogVec w ⬝ᵥ ((M - E₀₀ - τ • H'₀) *ᵥ homogVec w) := by
          simpa only [star_trivial] using hM_sub.dotProduct_mulVec_nonneg (homogVec w)
        have hE : homogVec w ⬝ᵥ (E₀₀ *ᵥ homogVec w) = 1 := by
          simpa [E₀₀] using
            (quadLoss_sub_eq_homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 1 0 w).symm
        have hH : homogVec w ⬝ᵥ (H'₀ *ᵥ homogVec w) = quadLoss Pmat q r' w := by
          simpa [H'₀, r'] using (quadLoss_sub_eq_homogQuadMatrix Pmat q r' 0 w).symm
        have hLw : -C_R ≤ quadLoss Pmat q r' w := by
          have h1w : 1 + ‖w‖ ^ 2 ≤ 1 + (R : ℝ) ^ 2 := by
            linarith [pow_le_pow_left₀ (norm_nonneg w) hw 2]
          linarith [(abs_le.mp ((hC_bd w).trans (mul_le_mul_of_nonneg_left h1w hC_nn))).1]
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hE, hH] at hdiff; nlinarith
      · simp only [hw, not_false_eq_true, Set.indicator_of_notMem]
        simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (homogVec w)
    have hint_lb : (1 - τ * C_R) * prob₀.real (B R) ≤ (Ω * M).trace := by
      rw [← integral_dotProduct_homogVec_eq_trace hprob₀
          (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian),
        show (1 - τ * C_R) * prob₀.real (B R) =
          ∫ w, Set.indicator (B R) (fun _ ↦ 1 - τ * C_R) w ∂prob₀ by
            rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]]
      exact integral_mono ((integrable_const _).indicator hBm)
        (integrable_dotProduct_homogVec hprob₀ M) hpt_lb
    have hmul_lb := mul_le_mul_of_nonneg_left hR.le hlow_coeff_nn
    have hτ_bd : τ * C_R * ((3 + ε) / 4) ≤ τ₀ * (C_R + 1) * ((3 + ε) / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hτ_le (by linarith) (by positivity) hτ₀_pos.le)
        (by linarith)
    linarith [min_le_left (5 * (1 - ε) / 8) (ε * (cStar / 2) * τ₀), show
      τ₀ * (C_R + 1) * ((3 + ε) / 4) = (1 - ε) / 8 by dsimp [τ₀]; field_simp [hCR1, h3ε]; ring]
  · linarith [htau_pos τ M (hτ₀_pos.trans hτ_gt) hM hM_sub,
      mul_le_mul_of_nonneg_left hτ_gt.le (by positivity : 0 ≤ ε * (cStar / 2)),
      min_le_right (5 * (1 - ε) / 8) (ε * (cStar / 2) * τ₀)]

private abbrev EquivSepSpace (n : ℕ) : Type :=
  WithLp 2 (Matrix.SymmFrobenius (Fin n ⊕ Unit) ×
    WithLp 2 (Matrix.SymmFrobenius (Fin n ⊕ Unit) × ℝ))

private def equivSepPack {n : ℕ} (A B : Matrix.SymmFrobenius (Fin n ⊕ Unit)) (t : ℝ) :
    EquivSepSpace n := WithLp.toLp 2 (A, WithLp.toLp 2 (B, t))

private lemma equivSepPack_add {n : ℕ} (A₁ A₂ B₁ B₂ : Matrix.SymmFrobenius (Fin n ⊕ Unit))
    (t₁ t₂ : ℝ) : equivSepPack (A₁ + A₂) (B₁ + B₂) (t₁ + t₂) =
      equivSepPack A₁ B₁ t₁ + equivSepPack A₂ B₂ t₂ := rfl

private lemma equivSepPack_smul {n : ℕ} (c : ℝ) (A B : Matrix.SymmFrobenius (Fin n ⊕ Unit))
    (t : ℝ) : equivSepPack (c • A) (c • B) (c * t) = c • equivSepPack A B t := rfl

private lemma inner_equivSepPack {n : ℕ} (M₀ M₁ A B : Matrix.SymmFrobenius (Fin n ⊕ Unit))
    (γ t : ℝ) : inner ℝ (equivSepPack M₀ M₁ γ) (equivSepPack A B t) =
      inner ℝ M₀ A + inner ℝ M₁ B + γ * t := by
  simp only [equivSepPack, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) :
    0 ≤ b := by
  by_contra! hb
  let t : ℝ := (|a| + 1) / (-b); have ht := h t (div_pos (by positivity) (by linarith))
  rw [show t * b = -(|a| + 1) by have := hb.ne; dsimp [t]; field_simp] at ht
  linarith [le_abs_self a]

private lemma exists_chance_dual_psd_decomp {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {Pmat : Matrix (Fin n) (Fin n) ℝ} (hP : Pmat.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r' ε δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hgap : ∀ (τ : ℝ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      0 ≤ τ → M.PosSemidef →
      (M - Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 1 -
        τ • Matrix.homogQuadMatrix Pmat q.ofLp r').PosSemidef →
      ε + δ₀ ≤ (secondMomentMatrix μ S * M).trace) :
    ∃ W₀ W₁ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      W₀.PosSemidef ∧ W₁.PosSemidef ∧ W₁ + W₀ = secondMomentMatrix μ S ∧
      ε + δ₀ / 2 ≤ (Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 1 * W₁).trace ∧
      0 ≤ (Matrix.homogQuadMatrix Pmat q.ofLp r' * W₁).trace := by
  let Idx := Fin n ⊕ Unit; let K := ProperCone.psdCone Idx; let Ωmat := secondMomentMatrix μ S
  have hΩ_psd := posSemidef_secondMomentMatrix μ hS
  let Ωs := Matrix.SymmFrobenius.ofIsSymm Ωmat (Matrix.isHermitian_iff_isSymm.mp hΩ_psd.isHermitian)
  let E₀₀ := Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 1
  let E₀₀s := Matrix.SymmFrobenius.ofIsSymm E₀₀ (Matrix.isSymm_zero.homogQuadMatrix 0 1)
  let H'₀ := Matrix.homogQuadMatrix Pmat q.ofLp r'
  let H's := Matrix.SymmFrobenius.ofIsSymm H'₀ (hP.homogQuadMatrix q.ofLp r')
  let c₀ : ℝ := ε + δ₀ / 2; let W : Set (EquivSepSpace n) :=
    {z | ∃ (Ms Y₀ Y₁ : Matrix.SymmFrobenius Idx) (τ δ : ℝ), Y₀ ∈ K ∧ Y₁ ∈ K ∧ 0 ≤ τ ∧ 0 < δ ∧
      z = equivSepPack (Y₀ - Ms) (Y₁ - (Ms - E₀₀s - τ • H's)) (inner ℝ Ωs Ms - c₀ + δ)}
  have hW_ne : W.Nonempty := ⟨equivSepPack 0 E₀₀s (inner ℝ Ωs 0 - c₀ + 1),
    0, 0, 0, 0, 1, K.zero_mem, K.zero_mem, le_rfl, zero_lt_one, by simp⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨Ms₁, Y₀₁, Y₁₁, τ₁, δ₁, hY₀₁, hY₁₁, hτ₁, hδ₁, rfl⟩
      _ ⟨Ms₂, Y₀₂, Y₁₂, τ₂, δ₂, hY₀₂, hY₁₂, hτ₂, hδ₂, rfl⟩ u v hu hv huv
    have hδ : 0 < u * δ₁ + v * δ₂ := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hδ₁) (mul_nonneg hv hδ₂.le)
    refine ⟨u • Ms₁ + v • Ms₂, u • Y₀₁ + v • Y₀₂, u • Y₁₁ + v • Y₁₂,
      u * τ₁ + v * τ₂, u * δ₁ + v * δ₂, K.convex hY₀₁ hY₀₂ hu hv huv,
      K.convex hY₁₁ hY₁₂ hu hv huv, add_nonneg (mul_nonneg hu hτ₁) (mul_nonneg hv hτ₂), hδ, ?_⟩
    rw [← equivSepPack_smul, ← equivSepPack_smul, ← equivSepPack_add]; congr 1
    · module
    · rw [show u • (Y₁₁ - (Ms₁ - E₀₀s - τ₁ • H's)) + v • (Y₁₂ - (Ms₂ - E₀₀s - τ₂ • H's)) =
          (u • Y₁₁ + v • Y₁₂) - ((u • Ms₁ + v • Ms₂) - (u + v) • E₀₀s -
            (u * τ₁ + v * τ₂) • H's) by module, huv, one_smul]
    · rw [inner_add_right, inner_smul_right, inner_smul_right, show u * (inner ℝ Ωs Ms₁ - c₀ + δ₁)
          + v * (inner ℝ Ωs Ms₂ - c₀ + δ₂) = u * inner ℝ Ωs Ms₁ + v * inner ℝ Ωs Ms₂ -
            (u + v) * c₀ + (u * δ₁ + v * δ₂) by ring, huv, one_mul]
  have h0_not_mem : (0 : EquivSepSpace n) ∉ W := by
    rintro ⟨Ms, Y₀, Y₁, τ, δ, hY₀, hY₁, hτ, hδ, heq⟩
    have h1 : Y₀ - Ms = 0 := congrArg (fun z : EquivSepSpace n ↦ z.ofLp.1) heq.symm
    have h2 : Y₁ - (Ms - E₀₀s - τ • H's) = 0 :=
      congrArg (fun z : EquivSepSpace n ↦ z.ofLp.2.ofLp.1) heq.symm
    have h3 : inner ℝ Ωs Ms - c₀ + δ = 0 :=
      congrArg (fun z : EquivSepSpace n ↦ z.ofLp.2.ofLp.2) heq.symm
    have hM_psd : Ms.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp (sub_eq_zero.mp h1 ▸ hY₀)
    have hM_sub : (Ms.toMatrix - E₀₀ - τ • H'₀).PosSemidef := by
      have hp := ProperCone.mem_psdCone_iff.mp (sub_eq_zero.mp h2 ▸ hY₁)
      rwa [map_sub, map_sub, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hp
    have hgap_tr := hgap τ Ms.toMatrix hτ hM_psd hM_sub
    have htr_eq : inner ℝ Ωs Ms = (secondMomentMatrix μ S * Ms.toMatrix).trace := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; rfl
    rw [← htr_eq] at hgap_tr; dsimp [c₀] at h3; linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let W₀s := v.ofLp.1; let W₁s := v.ofLp.2.ofLp.1; let γ : ℝ := v.ofLp.2.ofLp.2
  have hv_eq : v = equivSepPack W₀s W₁s γ := rfl
  have hsep : ∀ (Ms Y₀ Y₁ : Matrix.SymmFrobenius Idx) (τ δ : ℝ),
      Y₀ ∈ K → Y₁ ∈ K → 0 ≤ τ → 0 < δ → 0 ≤ inner ℝ W₀s (Y₀ - Ms) +
        inner ℝ W₁s (Y₁ - (Ms - E₀₀s - τ • H's)) + γ * (inner ℝ Ωs Ms - c₀ + δ) :=
    fun Ms Y₀ Y₁ τ δ hY₀ hY₁ hτ hδ ↦ by
      have h := hvW _ ⟨Ms, Y₀, Y₁, τ, δ, hY₀, hY₁, hτ, hδ, rfl⟩
      rwa [hv_eq, inner_equivSepPack] at h
  have hγ_nn : 0 ≤ γ := nonneg_of_forall_pos_add_mul_nonneg (a := inner ℝ W₁s E₀₀s - γ * c₀)
      (b := γ) fun δ hδ ↦ by
    have hle := hsep 0 0 0 0 δ K.zero_mem K.zero_mem le_rfl hδ
    simp only [sub_zero, zero_smul, zero_sub, neg_neg, inner_zero_right, zero_add] at hle; linarith
  have hW₀_K : W₀s ∈ K := ProperCone.mem_psdCone_iff_forall_inner_nonneg.mpr fun B hB ↦
    nonneg_of_forall_pos_add_mul_nonneg (a := inner ℝ W₁s E₀₀s + γ * (1 - c₀))
        (b := inner ℝ W₀s B) fun t ht ↦ by
      have hle := hsep 0 (t • B) 0 0 1 (K.smul_mem hB ht.le) K.zero_mem le_rfl zero_lt_one
      simp only [sub_zero, zero_smul, zero_sub, neg_neg, inner_zero_right, inner_smul_right] at hle
      linarith
  have hW₁_K : W₁s ∈ K := ProperCone.mem_psdCone_iff_forall_inner_nonneg.mpr fun B hB ↦
    nonneg_of_forall_pos_add_mul_nonneg (a := inner ℝ W₁s E₀₀s + γ * (1 - c₀))
        (b := inner ℝ W₁s B) fun t ht ↦ by
      have hle := hsep 0 0 (t • B) 0 1 K.zero_mem (K.smul_mem hB ht.le) le_rfl zero_lt_one
      simp only [sub_zero, zero_smul, zero_sub, inner_zero_right, zero_add, sub_neg_eq_add,
        inner_add_right, inner_smul_right] at hle; linarith
  have hSum_γ : W₀s + W₁s = γ • Ωs := by
    let D := γ • Ωs - (W₀s + W₁s); suffices hD0 : D = 0 from (sub_eq_zero.mp hD0).symm
    by_contra hD_ne; have hDn_pos : 0 < ‖D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hD_ne)
    have hle := nonneg_of_forall_pos_add_mul_nonneg (a := inner ℝ W₁s E₀₀s + γ * (1 - c₀))
        (b := -‖D‖ ^ 2) fun t _ ↦ by
      have h1 := hsep ((-t) • D) 0 0 0 1 K.zero_mem K.zero_mem le_rfl zero_lt_one
      rw [show (0 : Matrix.SymmFrobenius Idx) - (-t) • D = t • D by module,
        show (0 : Matrix.SymmFrobenius Idx) - ((-t) • D - E₀₀s - (0 : ℝ) • H's) = t • D + E₀₀s by
          module, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right] at h1
      have hD_eq : inner ℝ (γ • Ωs - (W₀s + W₁s)) D = ‖D‖ ^ 2 := real_inner_self_eq_norm_sq D
      rw [inner_sub_left, inner_add_left, inner_smul_left] at hD_eq
      simp only [conj_trivial] at hD_eq
      rw [show t * inner ℝ W₀s D + (t * inner ℝ W₁s D + inner ℝ W₁s E₀₀s) +
          γ * (-t * inner ℝ Ωs D - c₀ + 1) = inner ℝ W₁s E₀₀s + γ * (1 - c₀) +
            t * -(γ * inner ℝ Ωs D - (inner ℝ W₀s D + inner ℝ W₁s D)) by ring, hD_eq] at h1
      linarith
    linarith
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn fun h0 ↦ by
    have h0' : γ = 0 := h0.symm; rw [h0', zero_smul] at hSum_γ
    have hW₁_eq : W₁s = -W₀s := eq_neg_of_add_eq_zero_right hSum_γ
    have hnn := ProperCone.inner_nonneg_of_mem_psdCone hW₀_K (hW₁_eq ▸ hW₁_K)
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at hnn
    have hW₀_zero : W₀s = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    apply hv0; rw [hv_eq, hW₀_zero, hW₁_eq, hW₀_zero, neg_zero, h0']; rfl
  let U₀ := γ⁻¹ • W₀s; let U₁ := γ⁻¹ • W₁s
  have hU_sum : U₁.toMatrix + U₀.toMatrix = Ωmat := by
    have hm := congrArg Matrix.SymmFrobenius.toMatrix (by dsimp [U₀, U₁]; rw [add_comm, ← smul_add,
      hSum_γ, inv_smul_smul₀ hγ_pos.ne'] : U₁ + U₀ = Ωs)
    rwa [map_add, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hm
  have hc₀_le_E : c₀ ≤ (E₀₀ * U₁.toMatrix).trace := by
    rw [show (E₀₀ * U₁.toMatrix).trace = inner ℝ U₁ E₀₀s by rw [real_inner_comm,
      Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hle := mul_le_mul_of_nonneg_left
      (hsep 0 0 0 0 δ K.zero_mem K.zero_mem le_rfl hδ) (inv_nonneg.mpr hγ_pos.le)
    simp only [sub_zero, zero_smul, zero_sub, neg_neg, inner_zero_right, zero_add] at hle
    rw [show γ⁻¹ * (inner ℝ W₁s E₀₀s + γ * (-c₀ + δ)) = inner ℝ U₁ E₀₀s - c₀ + δ by
      dsimp [U₁]; rw [inner_smul_left]; simp only [conj_trivial]; field_simp [hγ_pos.ne']; ring]
      at hle; linarith
  have h0_le_H : 0 ≤ (H'₀ * U₁.toMatrix).trace := by
    rw [show (H'₀ * U₁.toMatrix).trace = inner ℝ U₁ H's by rw [real_inner_comm,
      Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]]
    refine nonneg_of_forall_pos_add_mul_nonneg (a := inner ℝ U₁ E₀₀s - c₀ + 1)
        (b := inner ℝ U₁ H's) fun τ hτ ↦ ?_
    have hle := mul_le_mul_of_nonneg_left
      (hsep 0 0 0 τ 1 K.zero_mem K.zero_mem hτ.le zero_lt_one) (inv_nonneg.mpr hγ_pos.le)
    rw [show (0 : Matrix.SymmFrobenius Idx) - (0 - E₀₀s - τ • H's) = E₀₀s + τ • H's by module,
      sub_zero, inner_zero_right, zero_add, inner_add_right, inner_smul_right, inner_zero_right,
      zero_sub, show γ⁻¹ * (inner ℝ W₁s E₀₀s + τ * inner ℝ W₁s H's + γ * (-c₀ + 1)) =
        inner ℝ U₁ E₀₀s - c₀ + 1 + τ * inner ℝ U₁ H's by
      dsimp [U₁]; rw [inner_smul_left, inner_smul_left]; simp only [conj_trivial]
      field_simp [hγ_pos.ne']; ring, mul_zero] at hle; exact hle
  exact ⟨U₀.toMatrix, U₁.toMatrix, ProperCone.mem_psdCone_iff.mp (K.smul_mem hW₀_K
    (inv_nonneg.mpr hγ_pos.le)), ProperCone.mem_psdCone_iff.mp (K.smul_mem hW₁_K
    (inv_nonneg.mpr hγ_pos.le)), hU_sum, hc₀_le_E, h0_le_H⟩

private lemma posSemidef_sum_col_mul_col_local {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (a b : ι) :
    let _ := Classical.decEq ι; (∑ k : ι, CFC.sqrt M a k * CFC.sqrt M b k) = M a b := by
  classical
  let R : Matrix ι ι ℝ := CFC.sqrt M
  have hR : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
  calc ∑ k : ι, R a k * R b k = ∑ k : ι, R a k * R k b :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hR.apply k b]
    _ = (R * R) a b := (Matrix.mul_apply (M := R) (N := R) (i := a) (k := b)).symm
    _ = M a b := by rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]

private lemma memLp_finset_sum_smul_dirac_local {α : Type*} {n : ℕ} (s : Finset α)
    (c : α → ℝ≥0) (x : α → EuclideanSpace ℝ (Fin n)) :
    MemLp id 2 (∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact memLp_measure_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, memLp_add_measure]
    exact ⟨(memLp_dirac (by simp)).smul_measure ENNReal.coe_ne_top, ih⟩

private lemma isProbabilityMeasure_finset_sum_smul_dirac_local {α : Type*} {n : ℕ} {s : Finset α}
    {c : α → ℝ≥0} (x : α → EuclideanSpace ℝ (Fin n)) (hsum : (∑ i ∈ s, (c i : ℝ)) = 1) :
    IsProbabilityMeasure (∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i)) := by
  refine ⟨?_⟩; rw [sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact_mod_cast (by ext; rw [NNReal.coe_sum, NNReal.coe_one]; exact hsum : (∑ i ∈ s, c i) = 1)

private lemma integral_finset_sum_smul_dirac_local {α : Type*} {n : ℕ} (s : Finset α)
    (c : α → ℝ≥0) (x : α → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ ξ, f ξ ∂(∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i))) =
      ∑ i ∈ s, (c i : ℝ) * f (x i) := by
  rw [integral_finsetSum_measure
    (fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac]; rfl

private lemma finset_sum_dirac_real_ge_of_subset {α : Type*} {n : ℕ} (s t : Finset α)
    (hst : t ⊆ s) (c : α → ℝ≥0) (x : α → EuclideanSpace ℝ (Fin n))
    {E : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E) (hx : ∀ i ∈ t, x i ∈ E) :
    (∑ i ∈ t, (c i : ℝ)) ≤ (∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i)).real E := by
  rw [measureReal_def, sum_apply]; simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ ENNReal.toReal_nonneg)
  rw [ENNReal.toReal_mul, Measure.dirac_apply' _ hEm, Set.indicator_of_mem (hx i hi)]; simp

/-- **Exact equivalence for quadratic losses** (Zymler--Kuhn--Rustem). -/
theorem wcCVaR_quadLoss_le_zero_iff_probReal_ge {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {Pmat : Matrix (Fin n) (Fin n) ℝ} (hP : Pmat.IsSymm) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    wcCVaR μ S ε (quadLoss Pmat q r) ≤ 0 ↔
      ∀ prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S,
        1 - ε ≤ prob.real {w | quadLoss Pmat q r w ≤ 0} := by
  have hL_qg := hasQuadGrowth_quadLoss Pmat q r; refine ⟨fun hwc ↦ ?_, fun hall ↦ ?_⟩
  · exact erealWcCVaR_le_zero_imp_probReal_ge hε hL_qg.measurable (by
      rw [← coe_wcCVaR hS hε hL_qg, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hwc)
  · by_contra! hpos; let cStar := wcCVaR μ S ε (quadLoss Pmat q r); let r' := r - cStar / 2
    let E₀₀ := Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 1
    let H'₀ := Matrix.homogQuadMatrix Pmat q.ofLp r'
    obtain ⟨δ₀, hδ₀_pos, hgap⟩ := sdp_uniform_gap_of_wcCVaR_pos hS hε Pmat q r cStar hpos rfl
    obtain ⟨W₀, W₁, hW₀, hW₁, hSum, hE₀₀_tr, hH'₀_tr⟩ :=
      exists_chance_dual_psd_decomp μ hS hP q r' ε δ₀ hδ₀_pos hgap
    let Idx := Fin n ⊕ Unit; let BIdx := Bool × Idx
    obtain ⟨u, hu_sum, hu_nn⟩ :=
      exists_rankOne_nonneg_of_trace_nonneg hW₁ (hP.homogQuadMatrix q.ofLp r') hH'₀_tr
    let w : BIdx → Idx → ℝ := fun idx a ↦ if idx.1 then CFC.sqrt W₀ a idx.2 else u idx.2 a
    have hw_W₀ : ∀ a b : Idx, (∑ k : Idx, w (true, k) a * w (true, k) b) = W₀ a b :=
      fun a b ↦ posSemidef_sum_col_mul_col_local hW₀ a b
    have hw_false : ∀ k : Idx, w (false, k) = u k := fun k ↦ funext fun a ↦ by simp [w]
    have hw_W₁ : ∀ a b : Idx, (∑ k : Idx, w (false, k) a * w (false, k) b) = W₁ a b := fun a b ↦
      by simp_rw [hw_false]; simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply] using
        congrFun (congrFun hu_sum a) b
    have hw_sum : ∀ a b : Idx, (∑ idx : BIdx, w idx a * w idx b) = secondMomentMatrix μ S a b :=
      fun a b ↦ by rw [Fintype.sum_prod_type, Fintype.sum_bool, hw_W₀ a b, hw_W₁ a b, add_comm]
                   exact congrFun (congrFun hSum a) b
    let t : BIdx → ℝ := fun idx ↦ w idx (.inr ()); let v : BIdx → EuclideanSpace ℝ (Fin n) :=
      fun idx ↦ WithLp.toLp 2 fun i ↦ w idx (.inl i)
    let ξAct : BIdx → EuclideanSpace ℝ (Fin n) := fun idx ↦ (t idx)⁻¹ • v idx
    let Active := Finset.univ.filter fun idx : BIdx ↦ t idx ≠ 0
    let Recess := Finset.univ.filter fun idx : BIdx ↦ t idx = 0
    let ActFalse := Active.filter fun idx : BIdx ↦ idx.1 = false
    have hpart_sum : ∀ f : BIdx → ℝ, (∑ idx ∈ Active, f idx) + (∑ idx ∈ Recess, f idx) =
        ∑ idx : BIdx, f idx := fun f ↦ by
      simpa [Active, Recess] using Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun idx : BIdx ↦ t idx ≠ 0) f
    have ht_sum_act : (∑ idx ∈ Active, t idx ^ 2) = 1 := by
      have htot : (∑ idx : BIdx, t idx ^ 2) = 1 := by
        simpa only [t, sq, secondMomentMatrix_inr_inr] using hw_sum (.inr ()) (.inr ())
      have hrec0 : (∑ idx ∈ Recess, t idx ^ 2) = 0 :=
        Finset.sum_eq_zero fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]; norm_num
      linarith [hpart_sum fun idx ↦ t idx ^ 2]
    have hAct_ne : Active.Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at ht_sum_act
      norm_num at ht_sum_act
    have hact_homog : ∀ {idx : BIdx}, idx ∈ Active → ∀ a : Idx,
        t idx * homogVec (ξAct idx) a = w idx a := fun {idx} hidx a ↦ by
      rcases a with i | ⟨⟩
      · simpa [ξAct, v] using mul_inv_cancel_left₀ (Finset.mem_filter.mp hidx).2 (w idx (.inl i))
      · simp [t]
    have hact_prod : ∀ {idx : BIdx}, idx ∈ Active → ∀ a b : Idx,
        t idx ^ 2 * (homogVec (ξAct idx) a * homogVec (ξAct idx) b) = w idx a * w idx b :=
      fun hidx a b ↦ by
        rw [show t _ ^ 2 * (homogVec (ξAct _) a * homogVec (ξAct _) b) =
          (t _ * homogVec (ξAct _) a) * (t _ * homogVec (ξAct _) b) by ring,
          hact_homog hidx a, hact_homog hidx b]
    have hact_false_sum : ε + δ₀ / 2 ≤ ∑ idx ∈ ActFalse, t idx ^ 2 := by
      have hE₀₀_val : (E₀₀ * W₁).trace = W₁ (.inr ()) (.inr ()) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E₀₀]
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            rcases b with j | ⟨⟩ <;> simp, Fintype.sum_unique, Fintype.sum_sum_type]; simp
      have hsplit := hpart_sum (fun idx ↦ if idx.1 = false then t idx ^ 2 else 0)
      have hrec0 : (∑ idx ∈ Recess, if idx.1 = false then t idx ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun idx hidx ↦ by
          by_cases h : idx.1 = false <;> simp [h, (Finset.mem_filter.mp hidx).2]
      have htot : (∑ idx : BIdx, if idx.1 = false then t idx ^ 2 else 0) = W₁ (.inr ()) (.inr ()) :=
        by rw [← hw_W₁ (.inr ()) (.inr ()), Fintype.sum_prod_type, Fintype.sum_bool]; simp [t, sq]
      have hfilt : (∑ idx ∈ Active, if idx.1 = false then t idx ^ 2 else 0) =
          ∑ idx ∈ ActFalse, t idx ^ 2 := by dsimp [ActFalse]; rw [← Finset.sum_filter]
      linarith
    have hact_pos : ∀ {idx : BIdx}, idx ∈ ActFalse → 0 < quadLoss Pmat q r (ξAct idx) := by
      intro idx hidx; have hidx_act : idx ∈ Active := (Finset.mem_filter.mp hidx).1
      have hquad_eq : t idx ^ 2 * quadLoss Pmat q r' (ξAct idx) = w idx ⬝ᵥ (H'₀ *ᵥ w idx) := by
        have h := quadLoss_sub_eq_homogQuadMatrix Pmat q r' 0 (ξAct idx); rw [sub_zero] at h
        rw [h]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hH_sub : Pmat.homogQuadMatrix q.ofLp (r' - 0) a b = H'₀ a b := by simp [H'₀]
        rw [show t idx ^ 2 * (homogVec (ξAct idx) a *
              (Pmat.homogQuadMatrix q.ofLp (r' - 0) a b * homogVec (ξAct idx) b)) =
            H'₀ a b * (t idx ^ 2 * (homogVec (ξAct idx) a * homogVec (ξAct idx) b)) by
              rw [hH_sub]; ring, hact_prod hidx_act a b]; ring
      have hw_nn : 0 ≤ w idx ⬝ᵥ (H'₀ *ᵥ w idx) := by
        rw [show w idx = u idx.2 by simp [w, (Finset.mem_filter.mp hidx).2]]; exact hu_nn idx.2
      have hL'_nn := nonneg_of_mul_nonneg_right (hquad_eq.symm ▸ hw_nn)
        (sq_pos_of_ne_zero (Finset.mem_filter.mp hidx_act).2)
      linarith [show quadLoss Pmat q r (ξAct idx) = quadLoss Pmat q r' (ξAct idx) + cStar / 2 by
        simp only [quadLoss_apply, r']; ring]
    let E_gt : Set (EuclideanSpace ℝ (Fin n)) := {ξ | 0 < quadLoss Pmat q r ξ}
    let E_le : Set (EuclideanSpace ℝ (Fin n)) := {ξ | quadLoss Pmat q r ξ ≤ 0}
    have hE_gt_m : MeasurableSet E_gt := measurableSet_lt measurable_const hL_qg.measurable
    have hE_le_m : MeasurableSet E_le := measurableSet_le hL_qg.measurable measurable_const
    have hcontra : ∀ prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S, ε < prob.real E_gt → False :=
      fun prob hprob hgt ↦ by
        have := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hprob).1
        have hbad := hall prob hprob; have hcompl := probReal_compl_eq_one_sub hE_le_m (μ := prob)
        change prob.real E_leᶜ = 1 - prob.real E_le at hcompl
        rw [show E_leᶜ = E_gt by ext ξ; simp [E_le, E_gt]] at hcompl; linarith
    by_cases hRec : Recess.Nonempty
    · obtain ⟨idx₀, hidx₀⟩ := hAct_ne
      let p₀ := t idx₀ ^ 2; let ξ₀ := ξAct idx₀; let m := Recess.card
      have hp₀_pos : 0 < p₀ := sq_pos_of_ne_zero (Finset.mem_filter.mp hidx₀).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hRec.card_pos
      let η := min (p₀ / 2) (δ₀ / 4); have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      let α := √((m : ℝ) / η); let wtRec := η / (2 * (m : ℝ))
      have hα_sq : α ^ 2 = (m : ℝ) / η := Real.sq_sqrt (div_nonneg hm_pos.le hη_pos.le)
      have hwt_nn : 0 ≤ wtRec := div_nonneg hη_pos.le (by positivity)
      have hwt_sum : (m : ℝ) * (2 * wtRec) = η := by dsimp [wtRec]; field_simp [hm_pos.ne']
      have hwt_α : 2 * wtRec * α ^ 2 = 1 := by
        rw [hα_sq]; dsimp [wtRec]; field_simp [hm_pos.ne', hη_pos.ne']
      let SAtom := Active.disjSum (Recess ×ˢ (Finset.univ : Finset Bool))
      let cAtom : BIdx ⊕ (BIdx × Bool) → ℝ≥0 := fun
        | .inl idx => Real.toNNReal (if idx = idx₀ then p₀ - η else t idx ^ 2)
        | .inr _ => Real.toNNReal wtRec
      let xAtom : BIdx ⊕ (BIdx × Bool) → EuclideanSpace ℝ (Fin n) := fun
        | .inl idx => ξAct idx | .inr (idx, b) => if b then ξ₀ + α • v idx else ξ₀ - α • v idx
      have hc_inl : ∀ {idx : BIdx}, idx ∈ Active → (cAtom (.inl idx) : ℝ) =
          if idx = idx₀ then p₀ - η else t idx ^ 2 := fun _ ↦ Real.coe_toNNReal _
        (by split_ifs <;> [linarith [min_le_left (p₀ / 2) (δ₀ / 4)]; positivity])
      have hc_inr : ∀ p : BIdx × Bool, (cAtom (.inr p) : ℝ) = wtRec := fun _ ↦
        Real.coe_toNNReal _ hwt_nn
      let prob_η := ∑ a ∈ SAtom, ((cAtom a : ℝ≥0) : ℝ≥0∞) • Measure.dirac (xAtom a)
      have hsum_eval : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          (∑ a ∈ SAtom, (cAtom a : ℝ) * f (xAtom a)) =
            (∑ idx ∈ Active, t idx ^ 2 * f (ξAct idx)) - η * f ξ₀ +
              ∑ idx ∈ Recess, wtRec * (f (ξ₀ + α • v idx) + f (ξ₀ - α • v idx)) := fun f ↦ by
        rw [Finset.sum_disjSum]
        have hact : (∑ idx ∈ Active, (cAtom (.inl idx) : ℝ) * f (xAtom (.inl idx))) =
            (∑ idx ∈ Active, t idx ^ 2 * f (ξAct idx)) - η * f ξ₀ := by
          rw [← Finset.add_sum_erase Active _ hidx₀,
            ← Finset.add_sum_erase Active (fun idx ↦ t idx ^ 2 * f (ξAct idx)) hidx₀,
            show (cAtom (.inl idx₀) : ℝ) * f (xAtom (.inl idx₀)) = p₀ * f ξ₀ - η * f ξ₀ by
              rw [hc_inl hidx₀]; simp [xAtom, ξ₀]; ring,
            Finset.sum_congr rfl fun idx hm ↦ by
              rw [hc_inl (Finset.mem_erase.mp hm).2, ite_eq_right (Finset.mem_erase.mp hm).1]]
          dsimp [p₀, ξ₀]; ring
        have hrec : (∑ p ∈ Recess ×ˢ (Finset.univ : Finset Bool),
              (cAtom (.inr p) : ℝ) * f (xAtom (.inr p))) =
            ∑ idx ∈ Recess, wtRec * (f (ξ₀ + α • v idx) + f (ξ₀ - α • v idx)) := by
          simp_rw [hc_inr]; rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_; rw [Fintype.sum_bool]
          change wtRec * f (ξ₀ + α • v idx) + wtRec * f (ξ₀ - α • v idx) = _; ring
        rw [hact, hrec]
      have hprob_wt : (∑ a ∈ SAtom, (cAtom a : ℝ)) = 1 := by
        have h1 := hsum_eval fun _ ↦ 1; simp only [mul_one] at h1
        have hrec1 : (∑ _idx ∈ Recess, wtRec * ((1 : ℝ) + 1)) = η := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp [m] at hwt_sum; linarith
        rw [h1, ht_sum_act, hrec1]; ring
      have hprob_mem : prob_η ∈ ChanceConstrained.meanCovAmbiguitySet μ S := by
        rw [mem_meanCovAmbiguitySet_iff_secondMomentMatrix]
        refine ⟨isProbabilityMeasure_finset_sum_smul_dirac_local xAtom hprob_wt,
          memLp_finset_sum_smul_dirac_local SAtom cAtom xAtom, fun a b ↦ ?_⟩
        rw [integral_finset_sum_smul_dirac_local, hsum_eval (fun ξ ↦ homogVec ξ a * homogVec ξ b),
          Finset.sum_congr rfl fun idx hidx ↦ hact_prod hidx a b]
        have hsh : ∀ (idx : BIdx) (s : ℝ) (c : Idx), idx ∈ Recess →
            homogVec (ξ₀ + s • v idx) c = homogVec ξ₀ c + s * w idx c := fun idx s c hidx ↦ by
          have ht0 : w idx (.inr ()) = 0 := (Finset.mem_filter.mp hidx).2
          rcases c with i | ⟨⟩ <;> simp [v, ht0]
        have hrec_pair : ∀ {idx : BIdx}, idx ∈ Recess →
            wtRec * (homogVec (ξ₀ + α • v idx) a * homogVec (ξ₀ + α • v idx) b +
              homogVec (ξ₀ - α • v idx) a * homogVec (ξ₀ - α • v idx) b) =
              2 * wtRec * (homogVec ξ₀ a * homogVec ξ₀ b) + w idx a * w idx b := fun {idx} hidx ↦ by
          rw [show ξ₀ - α • v idx = ξ₀ + (-α) • v idx by rw [sub_eq_add_neg, neg_smul],
            hsh idx α a hidx, hsh idx α b hidx, hsh idx (-α) a hidx, hsh idx (-α) b hidx,
            show wtRec * ((homogVec ξ₀ a + α * w idx a) * (homogVec ξ₀ b + α * w idx b) +
                (homogVec ξ₀ a + -α * w idx a) * (homogVec ξ₀ b + -α * w idx b)) =
              2 * wtRec * (homogVec ξ₀ a * homogVec ξ₀ b) +
                (2 * wtRec * α ^ 2) * (w idx a * w idx b) by ring, hwt_α, one_mul]
        have hrec_ab : (∑ idx ∈ Recess, wtRec * (homogVec (ξ₀ + α • v idx) a *
              homogVec (ξ₀ + α • v idx) b + homogVec (ξ₀ - α • v idx) a *
              homogVec (ξ₀ - α • v idx) b)) =
            η * (homogVec ξ₀ a * homogVec ξ₀ b) + ∑ idx ∈ Recess, w idx a * w idx b := by
          rw [Finset.sum_congr rfl fun idx hidx ↦ hrec_pair hidx, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; dsimp [m] at hwt_sum; rw [hwt_sum]
        rw [hrec_ab]; linarith [hpart_sum fun idx ↦ w idx a * w idx b, hw_sum a b]
      have hsub_act : ActFalse.image Sum.inl ⊆ SAtom := fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨idx, hidx, rfl⟩
        exact Finset.mem_disjSum.mpr (.inl ⟨idx, Finset.filter_subset _ _ hidx, rfl⟩)
      have hgt_lb : (∑ idx ∈ ActFalse, t idx ^ 2) - η ≤ prob_η.real E_gt := by
        have h1 := finset_sum_dirac_real_ge_of_subset SAtom (ActFalse.image Sum.inl) hsub_act cAtom
          xAtom hE_gt_m fun a ha ↦ by
            rcases Finset.mem_image.mp ha with ⟨idx, hidx, rfl⟩; exact hact_pos hidx
        rw [Finset.sum_image (fun x _ y _ h ↦ Sum.inl.inj h)] at h1
        have hite : (∑ idx ∈ ActFalse, if idx = idx₀ then η else 0) ≤ η := by
          rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hη_pos.le]
        have hle : (∑ idx ∈ ActFalse, (t idx ^ 2 - if idx = idx₀ then η else 0)) ≤
            ∑ idx ∈ ActFalse, (cAtom (.inl idx) : ℝ) := Finset.sum_le_sum fun idx hidx ↦ by
          rw [hc_inl (Finset.filter_subset _ _ hidx)]; by_cases h0 : idx = idx₀ <;> simp [h0, p₀]
        rw [Finset.sum_sub_distrib] at hle; linarith
      exact hcontra prob_η hprob_mem (by linarith [min_le_right (p₀ / 2) (δ₀ / 4)])
    · have hRec_empty : Recess = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRec
      let cAct : BIdx → ℝ≥0 := fun idx ↦ Real.toNNReal (t idx ^ 2)
      have hcAct : ∀ idx : BIdx, (cAct idx : ℝ) = t idx ^ 2 := fun _ ↦
        Real.coe_toNNReal _ (sq_nonneg _)
      let prob₀ := ∑ idx ∈ Active, ((cAct idx : ℝ≥0) : ℝ≥0∞) • Measure.dirac (ξAct idx)
      have hprob₀_mem : prob₀ ∈ ChanceConstrained.meanCovAmbiguitySet μ S := by
        rw [mem_meanCovAmbiguitySet_iff_secondMomentMatrix]
        refine ⟨isProbabilityMeasure_finset_sum_smul_dirac_local ξAct
            (by simp_rw [hcAct]; exact ht_sum_act),
          memLp_finset_sum_smul_dirac_local Active cAct ξAct, fun a b ↦ ?_⟩
        rw [integral_finset_sum_smul_dirac_local]; simp_rw [hcAct]
        rw [Finset.sum_congr rfl fun idx hidx ↦ hact_prod hidx a b]
        have htot := hpart_sum fun idx ↦ w idx a * w idx b
        rw [hRec_empty, Finset.sum_empty, add_zero] at htot; rw [htot, hw_sum a b]
      have hgt_lb : (∑ idx ∈ ActFalse, t idx ^ 2) ≤ prob₀.real E_gt := by
        simpa only [hcAct] using finset_sum_dirac_real_ge_of_subset Active ActFalse
          (Finset.filter_subset _ _) cAct ξAct hE_gt_m fun _ h ↦ hact_pos h
      exact hcontra prob₀ hprob₀_mem (by linarith)

/-- **Exact equivalence for quadratic CBF residuals**. -/
theorem isRiskCBFAdmissible_iff_probReal_ge_of_quad {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε α : ℝ} (hε : ε ∈ Set.Ioo 0 1) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {Pmat : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pmat.IsSymm) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hq : (fun w ↦ α * h x - h (controlAffineStep f g x u w)) = quadLoss Pmat q r) :
    IsRiskCBFAdmissible f g S_w ε α h x u ↔ ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet 0 S_w,
      1 - ε ≤ P.real {w | α * h x - h (controlAffineStep f g x u w) ≤ 0} := by
  have hq_pt : ∀ w, α * h x - h (controlAffineStep f g x u w) = quadLoss Pmat q r w := congrFun hq
  rw [erealWcCVaR_cbfResidual_le_zero_iff, hq]; simp_rw [hq_pt]
  rw [← coe_wcCVaR hS hε (hasQuadGrowth_quadLoss Pmat q r), ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact wcCVaR_quadLoss_le_zero_iff_probReal_ge hS hε hP q r

end QuadLossEquiv

/-! ### Comparison with lower-tail worst-case CVaR of `h(x^+)` -/

section RemarkIV3Comparison

/-- Coherent negation inequality: `-wcCVaR μ S ε L ≤ wcCVaR μ S ε (-L)`. -/
theorem neg_wcCVaR_le_wcCVaR_neg {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : HasQuadGrowth L) :
    -wcCVaR μ S ε L ≤ wcCVaR μ S ε (-L) := by
  have hadd := wcCVaR_add_le (μ := μ) hS hε hL hL.neg
  rw [add_neg_cancel, wcCVaR_zero hS hε] at hadd; linarith

/-- Risk-aware CBF admissibility implies `α * h x ≤ wcCVaR 0 S_w ε (fun w ↦ h (x^+))`. -/
theorem isRiskCBFAdmissible_imp_wcCVaR_ge {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε α : ℝ} (hε : ε ∈ Set.Ioo 0 1) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hL : HasQuadGrowth (fun w ↦ h (controlAffineStep f g x u w)))
    (hadm : IsRiskCBFAdmissible f g S_w ε α h x u) :
    α * h x ≤ wcCVaR 0 S_w ε (fun w ↦ h (controlAffineStep f g x u w)) := by
  have hneg := (isRiskCBFAdmissible_iff_wcCVaR hS hε α hL.neg).mp hadm
  have hcoh := neg_wcCVaR_le_wcCVaR_neg (μ := 0) hS hε hL.neg
  rw [neg_neg] at hcoh
  change -wcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤ _ at hcoh; linarith

private lemma wcCVaR_inner_one_half_eq_one {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (hq : ‖q‖ = 1) :
    wcCVaR 0 (1 : Matrix (Fin n) (Fin n) ℝ) (1 / 2) (fun w ↦ ⟪q, w⟫) = 1 := by
  have hS : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hnorm : ‖(CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin q‖ = 1 := by
    rw [ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner hS q, show
      ⟪q, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin q⟫ = 1 by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, hq], Real.sqrt_one]
  rw [wcCVaR_eq_sInf_sSup hS (by norm_num) (hasQuadGrowth_inner q)]
  simp_rw [fun β : ℝ ↦ show β + (1 / 2 : ℝ)⁻¹ * sSup ((fun prob ↦ ∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = √(1 + β ^ 2) by
    rw [sSup_integral_max_inner_sub_eq hS q β, hnorm, one_pow]; ring]
  refine le_antisymm (csInf_le ⟨1, ?_⟩ ⟨0, by norm_num⟩) (le_csInf (Set.range_nonempty _) ?_) <;>
    exact fun _ ⟨β, hb⟩ ↦ hb ▸ Real.one_le_sqrt.mpr (by linarith [sq_nonneg β])

/-- **Strict non-equivalence with lower-tail worst-case CVaR** on `EuclideanSpace ℝ (Fin 1)`:
`α * h x ≤ wcCVaR 0 S_w ε (fun w ↦ h (controlAffineStep f g x u w))` can hold when
`IsRiskCBFAdmissible f g S_w ε α h x u` fails. -/
theorem exists_wcCVaR_ge_and_not_isRiskCBFAdmissible :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (S_w : Matrix (Fin 1) (Fin 1) ℝ) (ε α : ℝ) (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x u : EuclideanSpace ℝ (Fin 1)),
      S_w.PosDef ∧ ε ∈ Set.Ioo 0 1 ∧ α ∈ Set.Icc 0 1 ∧ Continuous f ∧ Continuous g ∧
        ContDiff ℝ 1 h ∧ HasQuadGrowth (fun w ↦ h (controlAffineStep f g x u w)) ∧
        α * h x ≤ wcCVaR 0 S_w ε (fun w ↦ h (controlAffineStep f g x u w)) ∧
        ¬ IsRiskCBFAdmissible f g S_w ε α h x u := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := 0
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hL_eq : (fun w ↦ h (controlAffineStep f g 0 0 w)) = fun w ↦ ⟪e₀, w⟫ := by
    ext w; simp [controlAffineStep_apply, f, g, h, e₀, EuclideanSpace.inner_single_left]
  have hneg_eq : (fun w ↦ -h (controlAffineStep f g 0 0 w)) = fun w ↦ ⟪-e₀, w⟫ := by
    ext w; simp [controlAffineStep_apply, f, g, h, e₀, EuclideanSpace.inner_single_left]
  have hL_qg : HasQuadGrowth (fun w ↦ h (controlAffineStep f g 0 0 w)) :=
    hL_eq ▸ hasQuadGrowth_inner e₀
  have hwc_pos : wcCVaR 0 1 (1 / 2) (fun w ↦ h (controlAffineStep f g 0 0 w)) = 1 :=
    hL_eq ▸ wcCVaR_inner_one_half_eq_one e₀ he₀
  have hwc_neg : wcCVaR 0 1 (1 / 2) (fun w ↦ -h (controlAffineStep f g 0 0 w)) = 1 :=
    hneg_eq ▸ wcCVaR_inner_one_half_eq_one (-e₀) (by rwa [norm_neg])
  refine ⟨f, g, 1, 1 / 2, 1 / 2, h, 0, 0, Matrix.PosDef.one, by norm_num, by norm_num,
    continuous_zero, continuous_zero, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff, hL_qg,
    by rw [hwc_pos]; simp [h], ?_⟩
  rw [isRiskCBFAdmissible_iff_wcCVaR Matrix.PosDef.one.posSemidef (by norm_num) (1 / 2) hL_qg.neg,
    hwc_neg]; simp [h]

end RemarkIV3Comparison

end Papers.arxiv_2308_14265
