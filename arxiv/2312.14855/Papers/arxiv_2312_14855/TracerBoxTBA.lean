module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.Integrability
public import Papers.arxiv_2312_14855.ScaledDelta

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Homogeneous Finite-Box Tracer TBA and Polynomial-Charge TBA Specialization

This module formalizes the homogeneous sharp-box specializations `TakesTracerTBAForm` and
`TakesTBAForm` (`Definition \ref{defiTBAtracer}` and `Definition \ref{defiTBA}`) for
semiclassical Bethe systems under standard Lean axioms. Because sharp spatial box boundaries at
$x = \pm 1/2$ violate uniform continuity (`\eqref{eq:uniformcontinuity}` of
`Theorem \ref{theoTBA2}`), the infinite-volume limit $L \to \infty$ is established directly for all
couplings $0 \le A < 1$ via a 1D Picard contraction and finite-range propagation estimate on
$[-1/2, 1/2]$:

1. Exact equivalence between the sharp-box partition function on $[-L/2, L/2]^N \times \mathbb{R}^N$
   and `tracerLDAPartitionFunction` with the step potential `boxBeta`.
2. Fixed point `boxDeltaInf` of the homogeneous 1D Picard operator and finite-speed propagation
   bound $|\Delta_L(x, \theta) - \delta_k(\theta)| \le u^{k+1}$ for $|x| + k \varepsilon / L < 1/2$.
3. Dominated convergence and Fubini specialization proving `takesTracerTBAForm_hamiltonian` and
   `takesTBAForm_hamiltonian`.

## Main declarations

- `takesTracerTBAForm_hamiltonian`, `takesTBAForm_hamiltonian`

## Source correspondence

- `main.tex`, Section 2.4 (`Remark` at lines 475–477, text at
  lines 422–435), Section 3.5 (`Definition \ref{defiTBA}`, `Definition \ref{defiTBAtracer}`,
  lines 755–835), Section 5.3 (lines 1188–1189).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

/-! ### 1. Sharp-Box Chemical Potential and Partition Function Equivalence -/

private def boxBeta (β : ℝ → EReal) (q : ℝ × ℝ) : EReal :=
  if q.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) then β q.2 else ⊤

private lemma exp_neg_boxBeta (β : ℝ → EReal) (q : ℝ × ℝ) :
    EReal.exp (-boxBeta β q) =
      if q.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) then EReal.exp (-β q.2) else 0 := by
  dsimp only [boxBeta]
  split_ifs <;> simp

private lemma measurable_exp_neg_boxBeta {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) :
    Measurable fun q : ℝ × ℝ ↦ EReal.exp (-boxBeta β q) := by
  rw [funext (exp_neg_boxBeta β)]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst)
    (hβ.comp measurable_snd) measurable_const

private lemma boltzmannLIntegral_boxBeta {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) :
    boltzmannLIntegral (boxBeta β) = ∫⁻ θ : ℝ, EReal.exp (-β θ) := by
  rw [boltzmannLIntegral_apply, funext (exp_neg_boxBeta β),
    Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  have heq : (fun q : ℝ × ℝ ↦ if q.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) then EReal.exp (-β q.2) else 0) =
      fun q : ℝ × ℝ ↦
        (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 * EReal.exp (-β q.2) := by
    ext q
    by_cases hq : q.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [ite_eq_left hq, indicator_of_mem hq, one_mul]
    · rw [ite_eq_right hq, indicator_of_notMem hq, zero_mul]
  rw [heq, lintegral_prod_mul (Measurable.indicator measurable_const measurableSet_Icc).aemeasurable
    hβ.aemeasurable, lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma boltzmannSup_boxBeta (β : ℝ → EReal) :
    boltzmannSup (boxBeta β) = ⨆ θ : ℝ, EReal.exp (-β θ) := by
  rw [boltzmannSup_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun q ↦ ?_
    rw [exp_neg_boxBeta]
    split_ifs
    · exact le_iSup (fun θ : ℝ ↦ EReal.exp (-β θ)) q.2
    · exact bot_le
  · refine iSup_le fun θ ↦ ?_
    have h0 : ((0 : ℝ), θ).1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hle := le_iSup (fun q : ℝ × ℝ ↦ EReal.exp (-boxBeta β q)) (0, θ)
    rwa [exp_neg_boxBeta, ite_eq_left h0] at hle

private lemma tbaCoupling_boxBeta (P : BethePotential) (β : ℝ → EReal) :
    tbaCoupling P (boxBeta β) =
      Real.exp 1 * (⨆ θ : ℝ, EReal.exp (-β θ)).toReal * totalScatteringShift P / (2 * Real.pi) :=
  by rw [tbaCoupling_def, boltzmannSup_boxBeta]

private lemma tracerBoxZ_eq_tracerLDA (P : BethePotential) (β : ℝ → EReal) {L : ℝ}
    (hL : 0 < L) :
    (∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z in boxPhaseSet L N, ∏ i : Fin N, EReal.exp (-β (asymptoticTheta P z i))) =
      tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) (boxBeta β) L := by
  rw [tracerLDAPartitionFunction_def]
  refine tsum_congr fun N ↦ ?_
  congr 1
  rw [← lintegral_indicator (measurableSet_boxPhaseSet L N)]
  refine lintegral_congr fun z ↦ ?_
  have hmem : z ∈ boxPhaseSet L N ↔ ∀ i : Fin N, z.1 i / L ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    simp only [mem_boxPhaseSet_iff, mem_Icc]
    refine forall_congr' fun i ↦ ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    · rw [le_div_iff₀ hL]; linarith
    · rw [div_le_iff₀ hL]; linarith
    · rw [le_div_iff₀ hL] at h1; linarith
    · rw [div_le_iff₀ hL] at h2; linarith
  by_cases hz : z ∈ boxPhaseSet L N
  · rw [indicator_of_mem hz]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [boxBeta, ite_eq_left (hmem.mp hz i)]
  · rw [indicator_of_notMem hz]
    symm
    obtain ⟨i, hi⟩ := not_forall.mp (mt hmem.mpr hz)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [boxBeta, ite_eq_right hi]
    simp

/-! ### 2. 1D Picard Contraction and Finite-Speed Propagation -/

private def boxPicardOp (P : BethePotential) (β : ℝ → EReal) (δ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(2 * Real.pi)⁻¹ * ∫ θ' : ℝ, scatteringShift P (θ - θ') *
    ((EReal.exp (-β θ')).toReal * Real.exp (-δ θ'))

private def boxDeltaSeq (P : BethePotential) (β : ℝ → EReal) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => boxPicardOp P β (boxDeltaSeq P β k)

private def boxDeltaInf (P : BethePotential) (β : ℝ → EReal) (θ : ℝ) : ℝ :=
  limUnder atTop (fun k : ℕ ↦ boxDeltaSeq P β k θ)

private lemma integrable_scaledMixedDeriv_box (P : BethePotential)
    (hφ : Integrable (scatteringShift P)) {L : ℝ} (hL : 0 < L) (x θ : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2)) ∧
      (∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x - q.1)) (θ - q.2)) = totalScatteringShift P := by
  let f : ℝ × ℝ → ℝ := fun q ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2)
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦ mul_nonneg hL.le (mixedDeriv_nonneg P _ _)
  have hf_cont : Continuous f := continuous_const.mul ((continuous_mixedDeriv P).comp
    (((continuous_const.sub continuous_fst).const_mul L).prodMk
      (continuous_const.sub continuous_snd)))
  have hf_enn : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (f q)) = ENNReal.ofReal (totalScatteringShift P) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    rw [MeasureTheory.lintegral_prod_symm (fun q : ℝ × ℝ ↦ ENNReal.ofReal (f q))
      (ENNReal.measurable_ofReal.comp hf_cont.measurable).aemeasurable]
    have hinner : ∀ θ' : ℝ,
        (∫⁻ x' : ℝ, ENNReal.ofReal (f (x', θ'))) = ENNReal.ofReal (scatteringShift P (θ - θ')) :=
      fun θ' ↦ by
        dsimp only [f]
        have hm1 : Measurable fun y : ℝ ↦ ENNReal.ofReal (mixedDeriv P y (θ - θ')) :=
          ENNReal.measurable_ofReal.comp (continuous_mixedDeriv_left P (θ - θ')).measurable
        have hm2 : Measurable fun u : ℝ ↦ ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ')) :=
          hm1.comp (measurable_const_mul L)
        calc (∫⁻ x' : ℝ, ENNReal.ofReal (L * mixedDeriv P (L * (x - x')) (θ - θ')))
          _ = ENNReal.ofReal L *
                ∫⁻ x' : ℝ, ENNReal.ofReal (mixedDeriv P (L * (x - x')) (θ - θ')) := by
              simp_rw [ENNReal.ofReal_mul hL.le]
              exact lintegral_const_mul _ (hm2.comp (measurable_const.sub measurable_id))
          _ = ENNReal.ofReal L * ∫⁻ u : ℝ, ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ')) := by
              congr 1
              exact MeasureTheory.lintegral_sub_left_eq_self
                (fun u ↦ ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ'))) x
          _ = ∫⁻ y : ℝ, ENNReal.ofReal (mixedDeriv P y (θ - θ')) := by
              have hmap := lintegral_map hm1 (measurable_const_mul L) (μ := (volume : Measure ℝ))
              rw [Real.map_volume_mul_left hL.ne', abs_inv, abs_of_pos hL, lintegral_smul_measure,
                smul_eq_mul] at hmap
              change ENNReal.ofReal L *
                (∫⁻ u : ℝ, ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ'))) = _
              rw [← hmap, ← mul_assoc, ENNReal.ofReal_inv_of_pos hL,
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top,
                one_mul]
          _ = ENNReal.ofReal (scatteringShift P (θ - θ')) := by
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrable_mixedDeriv P _)
                (Eventually.of_forall fun y ↦ mixedDeriv_nonneg P y _),
                ← scatteringShift_eq_integral]
    rw [show (fun θ' : ℝ ↦ ∫⁻ x' : ℝ, ENNReal.ofReal (f (x', θ'))) =
        fun θ' : ℝ ↦ ENNReal.ofReal (scatteringShift P (θ - θ')) from funext hinner]
    have hsub : (∫⁻ θ' : ℝ, ENNReal.ofReal (scatteringShift P (θ - θ'))) =
        ∫⁻ t : ℝ, ENNReal.ofReal (scatteringShift P t) :=
      MeasureTheory.lintegral_sub_left_eq_self
        (fun t ↦ ENNReal.ofReal (scatteringShift P t)) θ
    rw [hsub, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ
      (Eventually.of_forall fun t ↦ scatteringShift_nonneg P t), totalScatteringShift_apply]
  have hf_int : Integrable f := by
    refine integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp
      hf_cont.measurable).aemeasurable (hf_enn ▸ ENNReal.ofReal_ne_top) |>.congr
      (Eventually.of_forall fun q ↦ ENNReal.toReal_ofReal (hf_nn q))
  have hf_eq : (∫ q : ℝ × ℝ, f q) = totalScatteringShift P := by
    have h1 : ENNReal.ofReal (∫ q : ℝ × ℝ, f q) = ENNReal.ofReal (totalScatteringShift P) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
        hf_enn]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn)
      (totalScatteringShift_nonneg P)).mp h1
  exact ⟨hf_int, hf_eq⟩

private lemma scaledMixedDeriv_integral_x (P : BethePotential) {L : ℝ} (hL : 0 < L)
    (x ξ : ℝ) :
    (∫ q₁ : ℝ, L * mixedDeriv P (L * (x - q₁)) ξ) = scatteringShift P ξ := by
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun u : ℝ ↦ L * mixedDeriv P (L * u) ξ) volume x
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ ↦ mixedDeriv P y ξ) L
  rw [abs_inv, abs_of_pos hL, smul_eq_mul] at hcomp
  rw [hsub, integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul,
    ← scatteringShift_eq_integral]

private lemma measurable_boxDeltaSeq (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) :
    ∀ k : ℕ, Measurable (boxDeltaSeq P β k) := by
  intro k; induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let K : ℝ × ℝ → ℝ := fun p ↦ scatteringShift P (p.1 - p.2) *
      ((EReal.exp (-β p.2)).toReal * Real.exp (-boxDeltaSeq P β k p.2))
    have hm_K : StronglyMeasurable K :=
      (((contDiff_scatteringShift P).continuous.comp (continuous_fst.sub
        continuous_snd)).measurable.mul
        ((ENNReal.measurable_toReal.comp (hβ.comp measurable_snd)).mul
          (Real.continuous_exp.measurable.comp (ih.neg.comp measurable_snd)))).stronglyMeasurable
    exact measurable_const.mul hm_K.integral_prod_right'.measurable

private lemma integrable_boxPicard_of_bound (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) (hφ : Integrable (scatteringShift P))
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤) {u : ℝ} {δ : ℝ → ℝ} (hδ_meas : Measurable δ)
    (hδ_lo : ∀ θ' : ℝ, -u ≤ δ θ') (θ : ℝ) :
    Integrable (fun θ' : ℝ ↦ scatteringShift P (θ - θ') *
      ((EReal.exp (-β θ')).toReal * Real.exp (-δ θ'))) := by
  let M₁ := (⨆ θ' : ℝ, EReal.exp (-β θ')).toReal
  have hw_le : ∀ θ' : ℝ, (EReal.exp (-β θ')).toReal ≤ M₁ := fun θ' ↦
    ENNReal.toReal_mono hβ_sup.ne (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  have hφ_sub : Integrable (fun θ' : ℝ ↦ scatteringShift P (θ - θ')) := hφ.comp_sub_left θ
  have hm : AEStronglyMeasurable (fun θ' : ℝ ↦ scatteringShift P (θ - θ') *
      ((EReal.exp (-β θ')).toReal * Real.exp (-δ θ'))) volume :=
    (((contDiff_scatteringShift P).continuous.comp (continuous_const.sub
      continuous_id)).measurable.mul ((ENNReal.measurable_toReal.comp hβ).mul
        (Real.continuous_exp.measurable.comp hδ_meas.neg))).aestronglyMeasurable
  refine (hφ_sub.mul_const (M₁ * Real.exp u)).mono' hm (Eventually.of_forall fun θ' ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scatteringShift_nonneg P _),
    abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hw_le θ')
    (Real.exp_le_exp.mpr (by linarith [hδ_lo θ'])) (Real.exp_pos _).le ENNReal.toReal_nonneg)
    (scatteringShift_nonneg P _)

private lemma boxDeltaSeq_bound_nat (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) (hφ : Integrable (scatteringShift P))
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤) {u : ℝ} (hu_nn : 0 ≤ u)
    (hu_D : ((⨆ θ : ℝ, EReal.exp (-β θ)).toReal * Real.exp u) *
      totalScatteringShift P / (2 * Real.pi) = u) :
    ∀ (k : ℕ) (θ : ℝ), -u ≤ boxDeltaSeq P β k θ ∧ boxDeltaSeq P β k θ ≤ 0 := by
  let M₁ := (⨆ θ' : ℝ, EReal.exp (-β θ')).toReal
  have hw_le : ∀ θ' : ℝ, (EReal.exp (-β θ')).toReal ≤ M₁ := fun θ' ↦
    ENNReal.toReal_mono hβ_sup.ne (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  intro k; induction k with
  | zero => intro θ; exact ⟨neg_nonpos.mpr hu_nn, le_rfl⟩
  | succ k ih =>
    intro θ
    change -u ≤ boxPicardOp P β (boxDeltaSeq P β k) θ ∧
      boxPicardOp P β (boxDeltaSeq P β k) θ ≤ 0
    dsimp only [boxPicardOp]
    have hint := integrable_boxPicard_of_bound P hβ hφ hβ_sup (measurable_boxDeltaSeq P hβ k)
      (fun θ' ↦ (ih θ').1) θ
    have hnn : 0 ≤ ∫ θ' : ℝ, scatteringShift P (θ - θ') *
        ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaSeq P β k θ')) :=
      integral_nonneg fun θ' ↦ mul_nonneg (scatteringShift_nonneg P _)
        (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    have hle_int : (∫ θ' : ℝ, scatteringShift P (θ - θ') *
          ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaSeq P β k θ'))) ≤
        ∫ θ' : ℝ, scatteringShift P (θ - θ') * (M₁ * Real.exp u) :=
      integral_mono hint ((hφ.comp_sub_left θ).mul_const _) fun θ' ↦
        mul_le_mul_of_nonneg_left (mul_le_mul (hw_le θ')
          (Real.exp_le_exp.mpr (by linarith [(ih θ').1])) (Real.exp_pos _).le
          ENNReal.toReal_nonneg) (scatteringShift_nonneg P _)
    rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (scatteringShift P) volume θ,
      ← totalScatteringShift_apply] at hle_int
    have hle_u : (2 * Real.pi)⁻¹ * ∫ θ' : ℝ, scatteringShift P (θ - θ') *
        ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaSeq P β k θ')) ≤ u := by
      calc (2 * Real.pi)⁻¹ * _
        _ ≤ (2 * Real.pi)⁻¹ * (totalScatteringShift P * (M₁ * Real.exp u)) :=
            mul_le_mul_of_nonneg_left hle_int (by positivity)
        _ = (M₁ * Real.exp u) * totalScatteringShift P / (2 * Real.pi) := by ring
        _ = u := hu_D
    exact ⟨by linarith, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hnn⟩

private lemma boxDeltaSeq_step_le (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) (hφ : Integrable (scatteringShift P))
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤) {u : ℝ} (hu_nn : 0 ≤ u)
    (hu_D : ((⨆ θ : ℝ, EReal.exp (-β θ)).toReal * Real.exp u) *
      totalScatteringShift P / (2 * Real.pi) = u) :
    ∀ (k : ℕ) (θ : ℝ), |boxDeltaSeq P β (k + 1) θ - boxDeltaSeq P β k θ| ≤ u ^ k * u := by
  let M₁ := (⨆ θ' : ℝ, EReal.exp (-β θ')).toReal
  have hw_le : ∀ θ' : ℝ, (EReal.exp (-β θ')).toReal ≤ M₁ := fun θ' ↦
    ENNReal.toReal_mono hβ_sup.ne (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  have hbd := boxDeltaSeq_bound_nat P hβ hφ hβ_sup hu_nn hu_D
  intro k; induction k with
  | zero =>
    intro θ
    rw [pow_zero, one_mul]
    have h1 := hbd 1 θ
    change |boxDeltaSeq P β 1 θ - 0| ≤ u
    rw [sub_zero, abs_le]
    exact ⟨h1.1, h1.2.trans hu_nn⟩
  | succ k ih =>
    intro θ
    change |boxPicardOp P β (boxDeltaSeq P β (k + 1)) θ -
        boxPicardOp P β (boxDeltaSeq P β k) θ| ≤ u ^ (k + 1) * u
    dsimp only [boxPicardOp]
    have hint₁ := integrable_boxPicard_of_bound P hβ hφ hβ_sup
      (measurable_boxDeltaSeq P hβ (k + 1)) (fun θ' ↦ (hbd (k + 1) θ').1) θ
    have hint₀ := integrable_boxPicard_of_bound P hβ hφ hβ_sup
      (measurable_boxDeltaSeq P hβ k) (fun θ' ↦ (hbd k θ').1) θ
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      ← integral_sub hint₁ hint₀]
    have hmono := (abs_integral_le_integral_abs).trans <|
      integral_mono (hint₁.sub hint₀).norm
        ((hφ.comp_sub_left θ).mul_const (M₁ * Real.exp u * (u ^ k * u))) fun θ' ↦ by
        dsimp only [Pi.sub_apply]
        rw [← mul_sub, abs_mul, abs_of_nonneg (scatteringShift_nonneg P _), ← mul_sub, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg]
        have hex := abs_exp_sub_exp_le (a := -boxDeltaSeq P β (k + 1) θ')
          (b := -boxDeltaSeq P β k θ') (M := u)
          (by linarith [(hbd (k + 1) θ').1]) (by linarith [(hbd k θ').1])
        rw [show |-boxDeltaSeq P β (k + 1) θ' - -boxDeltaSeq P β k θ'| =
          |boxDeltaSeq P β (k + 1) θ' - boxDeltaSeq P β k θ'| by
            rw [← abs_neg]; congr 1; ring] at hex
        have h1 := mul_le_mul (hw_le θ')
          (hex.trans (mul_le_mul_of_nonneg_left (ih θ') (Real.exp_pos u).le))
          (abs_nonneg _) ENNReal.toReal_nonneg
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 (scatteringShift_nonneg P _)).trans_eq (by ring)
    rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (scatteringShift P) volume θ,
      ← totalScatteringShift_apply] at hmono
    calc (2 * Real.pi)⁻¹ * _
      _ ≤ (2 * Real.pi)⁻¹ * (totalScatteringShift P * (M₁ * Real.exp u * (u ^ k * u))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((M₁ * Real.exp u) * totalScatteringShift P / (2 * Real.pi)) * (u ^ k * u) := by ring
      _ = u * (u ^ k * u) := by rw [hu_D]
      _ = u ^ (k + 1) * u := by rw [pow_succ]; ring

private lemma boxDeltaSeq_tendsto (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) (hφ : Integrable (scatteringShift P))
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤) {u : ℝ} (huIco : u ∈ Ico (0 : ℝ) 1)
    (hu_D : ((⨆ θ : ℝ, EReal.exp (-β θ)).toReal * Real.exp u) *
      totalScatteringShift P / (2 * Real.pi) = u) (θ : ℝ) :
    Tendsto (fun k : ℕ ↦ boxDeltaSeq P β k θ) atTop (𝓝 (boxDeltaInf P β θ)) := by
  have hc : CauchySeq (fun k : ℕ ↦ boxDeltaSeq P β k θ) :=
    cauchySeq_of_le_geometric u u huIco.2 fun k ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (boxDeltaSeq_step_le P hβ hφ hβ_sup huIco.1 hu_D k θ).trans_eq (mul_comm _ _)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

private lemma boxDeltaInf_spec (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) (hφ : Integrable (scatteringShift P))
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤) {u : ℝ} (huIco : u ∈ Ico (0 : ℝ) 1)
    (hu_D : ((⨆ θ : ℝ, EReal.exp (-β θ)).toReal * Real.exp u) *
      totalScatteringShift P / (2 * Real.pi) = u) :
    Measurable (boxDeltaInf P β) ∧
      (∀ θ : ℝ, -u ≤ boxDeltaInf P β θ ∧ boxDeltaInf P β θ ≤ 0) ∧
      (∀ (k : ℕ) (θ : ℝ), |boxDeltaSeq P β k θ - boxDeltaInf P β θ| ≤ u * u ^ k / (1 - u)) ∧
      (∀ θ : ℝ, boxDeltaInf P β θ = boxPicardOp P β (boxDeltaInf P β) θ) := by
  let M₁ := (⨆ θ' : ℝ, EReal.exp (-β θ')).toReal
  have hw_le : ∀ θ' : ℝ, (EReal.exp (-β θ')).toReal ≤ M₁ := fun θ' ↦
    ENNReal.toReal_mono hβ_sup.ne (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  have hbd := boxDeltaSeq_bound_nat P hβ hφ hβ_sup huIco.1 hu_D
  have htend := boxDeltaSeq_tendsto P hβ hφ hβ_sup huIco hu_D
  have hm_inf : Measurable (boxDeltaInf P β) :=
    measurable_of_tendsto_metrizable (measurable_boxDeltaSeq P hβ) (tendsto_pi_nhds.mpr htend)
  have hinf_bd : ∀ θ : ℝ, -u ≤ boxDeltaInf P β θ ∧ boxDeltaInf P β θ ≤ 0 := fun θ ↦
    ⟨ge_of_tendsto (htend θ) (Eventually.of_forall fun k ↦ (hbd k θ).1),
     le_of_tendsto (htend θ) (Eventually.of_forall fun k ↦ (hbd k θ).2)⟩
  have hdist : ∀ (k : ℕ) (θ : ℝ),
      |boxDeltaSeq P β k θ - boxDeltaInf P β θ| ≤ u * u ^ k / (1 - u) := fun k θ ↦ by
    rw [← Real.dist_eq]
    exact dist_le_of_le_geometric_of_tendsto u u huIco.2
      (fun m ↦ by
        rw [Real.dist_eq, abs_sub_comm]
        exact (boxDeltaSeq_step_le P hβ hφ hβ_sup huIco.1 hu_D m θ).trans_eq (mul_comm _ _))
      (htend θ) k
  have hfp : ∀ θ : ℝ, boxDeltaInf P β θ = boxPicardOp P β (boxDeltaInf P β) θ := fun θ ↦ by
    let F (k : ℕ) (θ' : ℝ) : ℝ := -(2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') *
      ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaSeq P β k θ')))
    let bd (θ' : ℝ) : ℝ := (2 * Real.pi)⁻¹ * (M₁ * Real.exp u) * scatteringShift P (θ - θ')
    have hbd_int : Integrable bd := (hφ.comp_sub_left θ).const_mul _
    have hF_meas : ∀ᶠ k : ℕ in atTop, AEStronglyMeasurable (F k) volume :=
      Eventually.of_forall fun k ↦
        (measurable_const.mul (((contDiff_scatteringShift P).continuous.comp
          (continuous_const.sub continuous_id)).measurable.mul
          ((ENNReal.measurable_toReal.comp hβ).mul (Real.continuous_exp.measurable.comp
            (measurable_boxDeltaSeq P hβ k).neg)))).aestronglyMeasurable
    have hF_bd : ∀ᶠ k : ℕ in atTop, ∀ᵐ θ' : ℝ, ‖F k θ'‖ ≤ bd θ' :=
      Eventually.of_forall fun k ↦ Eventually.of_forall fun θ' ↦ by
        dsimp only [F, bd]
        rw [Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
          abs_mul, abs_of_nonneg (scatteringShift_nonneg P _),
          abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
        have h1 := mul_le_mul (hw_le θ')
          (Real.exp_le_exp.mpr (by linarith [(hbd k θ').1] : -boxDeltaSeq P β k θ' ≤ u))
          (Real.exp_pos _).le ENNReal.toReal_nonneg
        calc (2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') *
              ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaSeq P β k θ')))
          _ ≤ (2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') * (M₁ * Real.exp u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (scatteringShift_nonneg P _)) (by positivity)
          _ = (2 * Real.pi)⁻¹ * (M₁ * Real.exp u) * scatteringShift P (θ - θ') := by ring
    have hF_lim : ∀ᵐ θ' : ℝ, Tendsto (fun k : ℕ ↦ F k θ') atTop
        (𝓝 (-(2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') *
          ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaInf P β θ'))))) :=
      Eventually.of_forall fun θ' ↦
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul
          ((Real.continuous_exp.tendsto _).comp (htend θ').neg)))
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bd hF_meas hF_bd hbd_int hF_lim
    have hlim_eq : (∫ θ' : ℝ, -(2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') *
          ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaInf P β θ')))) =
        boxPicardOp P β (boxDeltaInf P β) θ :=
      integral_const_mul _ _
    have hdom' : Tendsto (fun k : ℕ ↦ boxDeltaSeq P β (k + 1) θ) atTop
        (𝓝 (boxPicardOp P β (boxDeltaInf P β) θ)) := by
      rw [← hlim_eq]
      refine hdom.congr fun k ↦ ?_
      dsimp only [F]
      rw [integral_const_mul]
      rfl
    exact tendsto_nhds_unique ((htend θ).comp (tendsto_add_atTop_nat 1)) hdom'
  exact ⟨hm_inf, hinf_bd, hdist, hfp⟩

private lemma abs_scaledDelta_boxBeta_sub_seq_le_prop (P : BethePotential) {β : ℝ → EReal}
    (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ)) (hφ : Integrable (scatteringShift P))
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤)
    (hA : Real.exp 1 * (⨆ θ : ℝ, EReal.exp (-β θ)).toReal * totalScatteringShift P /
      (2 * Real.pi) < 1) :
    ∃ u ∈ Ico (0 : ℝ) 1,
      ((⨆ θ : ℝ, EReal.exp (-β θ)).toReal * Real.exp u) * totalScatteringShift P /
        (2 * Real.pi) = u ∧
      Real.exp u ≤ (1 - tbaCoupling P (boxBeta β))⁻¹ ∧
      ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ x θ : ℝ, |x| + (k : ℝ) * (P.ε / L) < 1 / 2 →
        |scaledDelta P (boxBeta β) L x θ - boxDeltaSeq P β k θ| ≤ u ^ k * u := by
  have hβ_box_meas := measurable_exp_neg_boxBeta hβ
  have hsup_box : boltzmannSup (boxBeta β) < ⊤ := by rwa [boltzmannSup_boxBeta]
  have hA_box : tbaCoupling P (boxBeta β) < 1 := by rwa [tbaCoupling_boxBeta]
  obtain ⟨u, huIco, hu_D_box, hu_inv, hΔ_bdd⟩ :=
    scaledDelta_bounds P hβ_box_meas hφ hsup_box hA_box
  have hu_D : ((⨆ θ : ℝ, EReal.exp (-β θ)).toReal * Real.exp u) * totalScatteringShift P /
      (2 * Real.pi) = u := by
    rwa [boltzmannSup_boxBeta] at hu_D_box
  obtain ⟨w, _, _, _, _, _, _, hY_bdd⟩ :=
    exists_lambert_bound_of_lt_one P hβ_box_meas hφ hsup_box hA_box
  let M₁ := (⨆ θ' : ℝ, EReal.exp (-β θ')).toReal
  have hw_le : ∀ θ' : ℝ, (EReal.exp (-β θ')).toReal ≤ M₁ := fun θ' ↦
    ENNReal.toReal_mono hβ_sup.ne (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  have hbd_seq := boxDeltaSeq_bound_nat P hβ hφ hβ_sup huIco.1 hu_D
  refine ⟨u, huIco, hu_D, hu_inv, ?_⟩
  intro k; induction k with
  | zero =>
    intro L hL x θ _
    rw [pow_zero, one_mul]
    change |scaledDelta P (boxBeta β) L x θ - 0| ≤ u
    rw [sub_zero, abs_le]
    have hΔ := hΔ_bdd hL x θ
    exact ⟨hΔ.1, hΔ.2.trans huIco.1⟩
  | succ k ih =>
    intro L hL x θ hxk
    let F (q : ℝ × ℝ) : ℝ := L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      (treeGeneratingFun (boltzmannWeight (boxBeta β) L) (betheEdgeKernel P)
        (betheEdgeKernel_symm P) (L * q.1, q.2)).toReal
    let G (q : ℝ × ℝ) : ℝ := L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      ((EReal.exp (-β q.2)).toReal * Real.exp (-boxDeltaSeq P β k q.2))
    have hm_mix : Measurable fun q : ℝ × ℝ ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2) :=
      (continuous_const.mul ((continuous_mixedDeriv P).comp
        (((continuous_const.sub continuous_fst).const_mul L).prodMk
          (continuous_const.sub continuous_snd)))).measurable
    have hm_Y : Measurable fun q : ℝ × ℝ ↦ (treeGeneratingFun (boltzmannWeight (boxBeta β) L)
        (betheEdgeKernel P) (betheEdgeKernel_symm P) (L * q.1, q.2)).toReal :=
      ENNReal.measurable_toReal.comp ((measurable_treeGeneratingFun (betheEdgeKernel_symm P)
        (measurable_boltzmannWeight hβ_box_meas L) (measurable_uncurry_betheEdgeKernel P)).comp
          ((continuous_fst.const_mul L).prodMk continuous_snd).measurable)
    have hint_F : Integrable F := by
      refine ((integrable_scaledMixedDeriv_box P hφ hL x θ).1.mul_const
        ((boltzmannSup (boxBeta β)).toReal * Real.exp w)).mono'
        (hm_mix.mul hm_Y).aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _)),
        abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hY_bdd L (L * q.1, q.2))
      rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos w).le)] at hle
    have hint_G : Integrable G := by
      have hm_G : AEStronglyMeasurable G volume :=
        (hm_mix.mul ((ENNReal.measurable_toReal.comp (hβ.comp measurable_snd)).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_boxDeltaSeq P hβ k).neg.comp measurable_snd)))).aestronglyMeasurable
      refine ((integrable_scaledMixedDeriv_box P hφ hL x θ).1.mul_const
        (M₁ * Real.exp u)).mono' hm_G (Eventually.of_forall fun q ↦ ?_)
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _)),
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hw_le q.2)
        (Real.exp_le_exp.mpr (by linarith [(hbd_seq k q.2).1]))
        (Real.exp_pos _).le ENNReal.toReal_nonneg) (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
    have hseq_eq : boxDeltaSeq P β (k + 1) θ = -(2 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ, G q := by
      change boxPicardOp P β (boxDeltaSeq P β k) θ = _
      dsimp only [boxPicardOp]; congr 1; symm
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ),
        MeasureTheory.integral_prod_symm _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_G)]
      refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
      dsimp only [G]
      rw [integral_mul_const, scaledMixedDeriv_integral_x P hL x (θ - θ')]
    have hΔ_eq : scaledDelta P (boxBeta β) L x θ = -(2 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ, F q := by
      rw [scaledDelta_def]
    have hpt_diff : ∀ q : ℝ × ℝ, |F q - G q| ≤
        (L * mixedDeriv P (L * (x - q.1)) (θ - q.2)) * (M₁ * Real.exp u * (u ^ k * u)) :=
      fun q ↦ by
        by_cases hrange : P.ε ≤ |L * (x - q.1)|
        · have hmd0 := mixedDeriv_eq_zero_of_abs_ge P (θ - q.2) hrange
          dsimp only [F, G]; simp [hmd0]
        · rw [not_le] at hrange
          have hq_sub : |x - q.1| < P.ε / L := by
            rw [abs_mul, abs_of_pos hL] at hrange
            rw [lt_div_iff₀ hL]; linarith
          have hq_dist : |q.1| + (k : ℝ) * (P.ε / L) < 1 / 2 := by
            have htri : |q.1| ≤ |x| + |x - q.1| := by
              calc |q.1| = |x - (x - q.1)| := by ring_nf
                _ ≤ |x| + |x - q.1| := abs_sub x (x - q.1)
            have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            rw [hcast] at hxk
            linarith
          have hq_box : q.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
            have hk_nn : 0 ≤ (k : ℝ) * (P.ε / L) :=
              mul_nonneg (Nat.cast_nonneg k) (div_nonneg P.ε_pos.le hL.le)
            have hq_abs : |q.1| < 1 / 2 := by linarith
            exact ⟨by linarith [(abs_lt.mp hq_abs).1], by linarith [(abs_lt.mp hq_abs).2]⟩
          have hβ_eq : (EReal.exp (-boxBeta β q)).toReal = (EReal.exp (-β q.2)).toReal := by
            rw [exp_neg_boxBeta, ite_eq_left hq_box]
          dsimp only [F, G]
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
          rw [exp_neg_finiteVolPseudoEnergy_scaled P hβ_box_meas hφ hsup_box hA_box hL q.1 q.2,
            show (q.1, q.2) = q from rfl, hβ_eq, ← mul_sub, abs_mul,
            abs_of_nonneg ENNReal.toReal_nonneg]
          have hex := abs_exp_sub_exp_le (a := -scaledDelta P (boxBeta β) L q.1 q.2)
            (b := -boxDeltaSeq P β k q.2) (M := u)
            (by linarith [(hΔ_bdd hL q.1 q.2).1]) (by linarith [(hbd_seq k q.2).1])
          rw [show |-scaledDelta P (boxBeta β) L q.1 q.2 - -boxDeltaSeq P β k q.2| =
            |scaledDelta P (boxBeta β) L q.1 q.2 - boxDeltaSeq P β k q.2| by
              rw [← abs_neg]; congr 1; ring] at hex
          calc (EReal.exp (-β q.2)).toReal *
                |Real.exp (-scaledDelta P (boxBeta β) L q.1 q.2) -
                  Real.exp (-boxDeltaSeq P β k q.2)|
            _ ≤ M₁ * (Real.exp u * (u ^ k * u)) :=
                mul_le_mul (hw_le q.2)
                  (hex.trans (mul_le_mul_of_nonneg_left (ih hL q.1 q.2 hq_dist)
                    (Real.exp_pos u).le)) (abs_nonneg _) ENNReal.toReal_nonneg
            _ = M₁ * Real.exp u * (u ^ k * u) := by ring
    rw [hΔ_eq, hseq_eq, ← mul_sub, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), ← integral_sub hint_F hint_G]
    have hmono := (abs_integral_le_integral_abs).trans <|
      integral_mono (hint_F.sub hint_G).norm
        ((integrable_scaledMixedDeriv_box P hφ hL x θ).1.mul_const (M₁ * Real.exp u * (u ^ k * u)))
        hpt_diff
    rw [integral_mul_const, (integrable_scaledMixedDeriv_box P hφ hL x θ).2] at hmono
    calc (2 * Real.pi)⁻¹ * _
      _ ≤ (2 * Real.pi)⁻¹ * (totalScatteringShift P * (M₁ * Real.exp u * (u ^ k * u))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((M₁ * Real.exp u) * totalScatteringShift P / (2 * Real.pi)) * (u ^ k * u) := by ring
      _ = u * (u ^ k * u) := by rw [hu_D]
      _ = u ^ (k + 1) * u := by rw [pow_succ]; ring

/-! ### 3. Main Homogeneous Tracer and Polynomial-Charge TBA Theorems -/

/-- Homogeneous sharp-box tracer TBA theorem (`Definition \ref{defiTBAtracer}`): for every
semiclassical Bethe system and generalized chemical potential $\beta : \mathbb{R} \to
\mathbb{R} \cup \{+\infty\}$ with $e^{-\beta} \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$
and $A = e (\sup e^{-\beta}) \varphi_{\mathrm{tot}} / (2\pi) < 1$, the sharp-box partition
function on $[-L/2, L/2]^N \times \mathbb{R}^N$ is finite for all $L > 0$ and its specific free
energy converges as $L \to \infty$ to the Maxwell–Boltzmann TBA free energy. -/
theorem takesTracerTBAForm_hamiltonian (P : BethePotential) (hφ : Integrable (scatteringShift P))
    {β : ℝ → EReal} (hβ : Measurable fun θ : ℝ ↦ EReal.exp (-β θ))
    (hβ_int : (∫⁻ θ : ℝ, EReal.exp (-β θ)) < ⊤) (hβ_sup : (⨆ θ : ℝ, EReal.exp (-β θ)) < ⊤)
    (hA : Real.exp 1 * (⨆ θ : ℝ, EReal.exp (-β θ)).toReal * totalScatteringShift P /
      (2 * Real.pi) < 1) :
    TakesTracerTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) := by
  have hβ_box_meas := measurable_exp_neg_boxBeta hβ
  have hF_box : boltzmannLIntegral (boxBeta β) < ⊤ := by rwa [boltzmannLIntegral_boxBeta hβ]
  have hsup_box : boltzmannSup (boxBeta β) < ⊤ := by rwa [boltzmannSup_boxBeta]
  have hA_box : tbaCoupling P (boxBeta β) < 1 := by rwa [tbaCoupling_boxBeta]
  obtain ⟨u, huIco, hu_D, _, hprop⟩ :=
    abs_scaledDelta_boxBeta_sub_seq_le_prop P hβ hφ hβ_sup hA
  obtain ⟨u', hu'Ico, _, _, hΔ_bdd⟩ :=
    scaledDelta_bounds P hβ_box_meas hφ hsup_box hA_box
  obtain ⟨hm_inf, hinf_bd, hdist_inf, hfp_inf⟩ :=
    boxDeltaInf_spec P hβ hφ hβ_sup huIco hu_D
  let M₁ := (⨆ θ' : ℝ, EReal.exp (-β θ')).toReal
  have hw_le : ∀ θ' : ℝ, (EReal.exp (-β θ')).toReal ≤ M₁ := fun θ' ↦
    ENNReal.toReal_mono hβ_sup.ne (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  have hβ_ne_bot : ∀ θ' : ℝ, β θ' ≠ ⊥ := fun θ' hb ↦ hβ_sup.ne <| top_le_iff.mp <|
    (by simp [hb] : (⊤ : ℝ≥0∞) = EReal.exp (-β θ')).trans_le
      (le_iSup (fun t : ℝ ↦ EReal.exp (-β t)) θ')
  let ε₁ : ℝ → EReal := fun θ ↦ β θ + (boxDeltaInf P β θ : EReal)
  have hexp_ε₁ : ∀ θ : ℝ, (EReal.exp (-ε₁ θ)).toReal =
      (EReal.exp (-β θ)).toReal * Real.exp (-boxDeltaInf P β θ) := fun θ ↦ by
    dsimp only [ε₁]
    cases hv : β θ using EReal.rec with
    | bot => exact (hβ_ne_bot θ hv).elim
    | top => simp
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_add, Real.exp_add]
  have hint_w₁ : Integrable (fun θ : ℝ ↦ (EReal.exp (-β θ)).toReal) :=
    integrable_toReal_of_lintegral_ne_top hβ.aemeasurable hβ_int.ne
  have hint_ε₁ : Integrable (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ θ)) := by
    have heq : (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ θ)) = fun θ ↦
        -(2 * Real.pi)⁻¹ * ((EReal.exp (-β θ)).toReal * Real.exp (-boxDeltaInf P β θ)) :=
      funext fun θ ↦ by rw [mbFreeEnergy_def, hexp_ε₁ θ]; ring
    rw [heq]
    have hm_f : Measurable fun θ : ℝ ↦ -(2 * Real.pi)⁻¹ *
        ((EReal.exp (-β θ)).toReal * Real.exp (-boxDeltaInf P β θ)) :=
      measurable_const.mul ((ENNReal.measurable_toReal.comp hβ).mul
        (Real.continuous_exp.measurable.comp hm_inf.neg))
    refine (hint_w₁.const_mul ((2 * Real.pi)⁻¹ * Real.exp u)).mono' hm_f.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [(hinf_bd θ).1] : -boxDeltaInf P β θ ≤ u))
      (ENNReal.toReal_nonneg (a := EReal.exp (-β θ)))
    calc (2 * Real.pi)⁻¹ * ((EReal.exp (-β θ)).toReal * Real.exp (-boxDeltaInf P β θ))
      _ ≤ (2 * Real.pi)⁻¹ * ((EReal.exp (-β θ)).toReal * Real.exp u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β θ)).toReal := by ring
  have hint_conv : ∀ θ : ℝ, Integrable (fun θ' : ℝ ↦
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ θ')) := fun θ ↦ by
    have heq : (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ θ')) =
        fun θ' ↦ -(2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') *
          ((EReal.exp (-β θ')).toReal * Real.exp (-boxDeltaInf P β θ'))) := funext fun θ' ↦ by
      rw [mbFreeEnergy_def, hexp_ε₁ θ', show scatteringShift P (θ - θ') =
        scatteringShift P (θ' - θ) by rw [← scatteringShift_neg P (θ' - θ), neg_sub]]; ring
    rw [heq]
    exact (integrable_boxPicard_of_bound P hβ hφ hβ_sup hm_inf
      (fun θ' ↦ (hinf_bd θ').1) θ).const_mul _
  have hsol_ε₁ : ∀ θ : ℝ, ε₁ θ = β θ + ((∫ θ' : ℝ,
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ θ') : ℝ) : EReal) :=
    fun θ ↦ by
      have heq_int : (∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
          mbFreeEnergy (ε₁ θ')) = boxDeltaInf P β θ := by
        rw [hfp_inf θ]; dsimp only [boxPicardOp]; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
        dsimp only
        rw [mbFreeEnergy_def, hexp_ε₁ θ', show scatteringShift P (θ - θ') =
          scatteringShift P (θ' - θ) by rw [← scatteringShift_neg P (θ' - θ), neg_sub]]; ring
      rw [heq_int]
  let Z_box := fun L : ℝ ↦ ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
    ∫⁻ z in boxPhaseSet L N, ∏ i : Fin N, EReal.exp (-β (asymptoticTheta P z i))
  have hZ_lt : ∀ L : ℝ, 0 < L → Z_box L < ⊤ := fun L hL ↦ by
    dsimp only [Z_box]; rw [tracerBoxZ_eq_tracerLDA P β hL]
    exact (finiteVolFreeEnergy_eq_tba P hβ_box_meas hφ hF_box hsup_box hA_box hL).1
  have hconv_Ioo : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ θ : ℝ,
      Tendsto (fun L : ℝ ↦ scaledDelta P (boxBeta β) L x θ) atTop (𝓝 (boxDeltaInf P β θ)) := by
    intro x hx θ
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    have hx_abs : |x| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpow_lim : Tendsto (fun k : ℕ ↦ u ^ k * u * (1 + (1 - u)⁻¹)) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one huIco.1 huIco.2).mul_const
        (u * (1 + (1 - u)⁻¹))
      simpa [mul_assoc] using h1
    obtain ⟨k, hk⟩ := (hpow_lim.eventually (gt_mem_nhds hε₀)).exists
    let L₀ : ℝ := ((k : ℝ) * P.ε + 1) / (1 / 2 - |x|)
    have h12 : 0 < 1 / 2 - |x| := sub_pos.mpr hx_abs
    have hL₀_pos : 0 < L₀ := div_pos (by positivity [P.ε_pos]) h12
    refine ⟨L₀, fun L hL ↦ ?_⟩
    have hL_pos : 0 < L := hL₀_pos.trans_le hL
    have hk_step : |x| + (k : ℝ) * (P.ε / L) < 1 / 2 := by
      have hdiv : (k : ℝ) * P.ε / L < (1 / 2 - |x|) := by
        rw [div_lt_iff₀ hL_pos]
        have h1 : (k : ℝ) * P.ε + 1 ≤ L * (1 / 2 - |x|) := (div_le_iff₀ h12).mp hL
        linarith
      linarith [show (k : ℝ) * (P.ε / L) = (k : ℝ) * P.ε / L by ring]
    have h1 := hprop k hL_pos x θ hk_step
    have h2 := hdist_inf k θ
    have h3 : |scaledDelta P (boxBeta β) L x θ - boxDeltaInf P β θ| ≤
        u ^ k * u * (1 + (1 - u)⁻¹) := by
      calc |scaledDelta P (boxBeta β) L x θ - boxDeltaInf P β θ|
        _ ≤ |scaledDelta P (boxBeta β) L x θ - boxDeltaSeq P β k θ| +
            |boxDeltaSeq P β k θ - boxDeltaInf P β θ| := abs_sub_le _ _ _
        _ ≤ u ^ k * u + u * u ^ k / (1 - u) := add_le_add h1 h2
        _ = u ^ k * u * (1 + (1 - u)⁻¹) := by ring
    rw [Real.dist_eq]
    exact h3.trans_lt hk
  let f : ℝ := ∫ θ : ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ θ)
  let limFn (p : ℝ × ℝ) : ℝ :=
    (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) p.1 *
      ((2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p.2))
  have hlim_eq : f = ∫ p : ℝ × ℝ, limFn p := by
    have hbox : (∫ x : ℝ, (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real_def,
        Real.volume_Ioo, show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
    have hmul : (∫ p : ℝ × ℝ, limFn p) =
        (∫ x : ℝ, (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) x) * f := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact MeasureTheory.integral_prod_mul
        (fun x : ℝ ↦ (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) x)
        (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ θ))
    rw [hmul, hbox, one_mul]
  let g (L : ℝ) (p : ℝ × ℝ) : ℝ :=
    (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P (boxBeta β) L (L * p.1, p.2))
  have hg_eq : ∀ {L : ℝ}, 0 < L → ∀ p : ℝ × ℝ, g L p = -(2 * Real.pi)⁻¹ *
      ((EReal.exp (-boxBeta β p)).toReal * Real.exp (-scaledDelta P (boxBeta β) L p.1 p.2)) :=
    fun hL p ↦ by
      dsimp only [g]
      rw [mbFreeEnergy_finiteVolPseudoEnergy,
        exp_neg_finiteVolPseudoEnergy_scaled P hβ_box_meas hφ hsup_box hA_box hL p.1 p.2]
      ring
  have hint_bd : Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi)⁻¹ * Real.exp u' * (EReal.exp (-boxBeta β p)).toReal) :=
    (integrable_boltzmann_toReal hβ_box_meas hF_box).const_mul _
  have hg_meas : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable (g L) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [funext (hg_eq hL)]
    exact (measurable_const.mul ((ENNReal.measurable_toReal.comp hβ_box_meas).mul
      (Real.continuous_exp.measurable.comp
        (measurable_scaledDelta P hβ_box_meas L).neg))).aestronglyMeasurable
  have hg_bd : ∀ᶠ L : ℝ in atTop, ∀ᵐ p : ℝ × ℝ,
      ‖g L p‖ ≤ (2 * Real.pi)⁻¹ * Real.exp u' * (EReal.exp (-boxBeta β p)).toReal := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    refine Eventually.of_forall fun p ↦ ?_
    rw [hg_eq hL p, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.exp_pos _).le]
    have hmul : (EReal.exp (-boxBeta β p)).toReal *
        Real.exp (-scaledDelta P (boxBeta β) L p.1 p.2) ≤
        (EReal.exp (-boxBeta β p)).toReal * Real.exp u' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL p.1 p.2).1]))
        ENNReal.toReal_nonneg
    calc (2 * Real.pi)⁻¹ * ((EReal.exp (-boxBeta β p)).toReal *
          Real.exp (-scaledDelta P (boxBeta β) L p.1 p.2))
      _ ≤ (2 * Real.pi)⁻¹ * ((EReal.exp (-boxBeta β p)).toReal * Real.exp u') :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 * Real.pi)⁻¹ * Real.exp u' * (EReal.exp (-boxBeta β p)).toReal := by ring
  have hae_p : ∀ᵐ p : ℝ × ℝ, p.1 ≠ -1 / 2 ∧ p.1 ≠ 1 / 2 := by
    have h1 : ∀ᵐ x : ℝ, x ≠ -1 / 2 := ae_iff.mpr (by simp)
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 / 2 := ae_iff.mpr (by simp)
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)
  have hg_lim : ∀ᵐ p : ℝ × ℝ, Tendsto (fun L : ℝ ↦ g L p) atTop (𝓝 (limFn p)) := by
    filter_upwards [hae_p] with p hp
    by_cases hx : p.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · have hIcc : p.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Icc_self hx
      have hlim_val : limFn p = -(2 * Real.pi)⁻¹ *
          ((EReal.exp (-β p.2)).toReal * Real.exp (-boxDeltaInf P β p.2)) := by
        dsimp only [limFn]
        rw [indicator_of_mem hx, one_mul, mbFreeEnergy_def, hexp_ε₁ p.2]; ring
      rw [hlim_val]
      have htexp : Tendsto (fun L : ℝ ↦ -(2 * Real.pi)⁻¹ * ((EReal.exp (-β p.2)).toReal *
          Real.exp (-scaledDelta P (boxBeta β) L p.1 p.2))) atTop
          (𝓝 (-(2 * Real.pi)⁻¹ * ((EReal.exp (-β p.2)).toReal *
            Real.exp (-boxDeltaInf P β p.2)))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul
          ((Real.continuous_exp.tendsto _).comp (hconv_Ioo p.1 hx p.2).neg))
      refine htexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [hg_eq hL p, exp_neg_boxBeta, ite_eq_left hIcc]
    · have hnIcc : p.1 ∉ Icc (-1 / 2 : ℝ) (1 / 2) := fun ⟨h1, h2⟩ ↦
        hx ⟨lt_of_le_of_ne h1 hp.1.symm, lt_of_le_of_ne h2 hp.2⟩
      have hlim_val : limFn p = 0 := by dsimp only [limFn]; rw [indicator_of_notMem hx, zero_mul]
      rw [hlim_val]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [hg_eq hL p, exp_neg_boxBeta, ite_eq_right hnIcc]; simp
  have hfL_eq : ∀ᶠ L : ℝ in atTop, finiteVolFreeEnergy Z_box L = ∫ p : ℝ × ℝ, g L p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hZL : Z_box L = tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P)
        (boxBeta β) L := tracerBoxZ_eq_tracerLDA P β hL
    rw [finiteVolFreeEnergy_apply, hZL, ← finiteVolFreeEnergy_apply]
    rw [(finiteVolFreeEnergy_eq_tba P hβ_box_meas hφ hF_box hsup_box hA_box hL).2.2.1]
    have hint_L := integrable_mbFreeEnergy_finiteVolPseudoEnergy P hβ_box_meas hφ hF_box hsup_box
      hA_box hL
    have hint_g : Integrable (g L) := by
      rw [funext (hg_eq hL)]
      refine hint_bd.mono' ((measurable_const.mul ((ENNReal.measurable_toReal.comp hβ_box_meas).mul
        (Real.continuous_exp.measurable.comp
          (measurable_scaledDelta P hβ_box_meas L).neg))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
        abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.exp_pos _).le]
      have hmul : (EReal.exp (-boxBeta β p)).toReal *
          Real.exp (-scaledDelta P (boxBeta β) L p.1 p.2) ≤
          (EReal.exp (-boxBeta β p)).toReal * Real.exp u' :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL p.1 p.2).1]))
          ENNReal.toReal_nonneg
      calc (2 * Real.pi)⁻¹ * ((EReal.exp (-boxBeta β p)).toReal *
            Real.exp (-scaledDelta P (boxBeta β) L p.1 p.2))
        _ ≤ (2 * Real.pi)⁻¹ * ((EReal.exp (-boxBeta β p)).toReal * Real.exp u') :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 * Real.pi)⁻¹ * Real.exp u' * (EReal.exp (-boxBeta β p)).toReal := by ring
    have h1 : (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ *
          mbFreeEnergy (finiteVolPseudoEnergy P (boxBeta β) L p)) =
        ∫ θ : ℝ, ∫ x' : ℝ, (2 * Real.pi)⁻¹ *
          mbFreeEnergy (finiteVolPseudoEnergy P (boxBeta β) L (x', θ)) := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact MeasureTheory.integral_prod_symm _
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_L)
    have h2 : ∀ θ : ℝ, (∫ x' : ℝ, (2 * Real.pi)⁻¹ *
          mbFreeEnergy (finiteVolPseudoEnergy P (boxBeta β) L (x', θ))) =
        L * ∫ x : ℝ, g L (x, θ) := fun θ ↦ by
      have hcomp := MeasureTheory.Measure.integral_comp_mul_left
        (fun x' : ℝ ↦ (2 * Real.pi)⁻¹ *
          mbFreeEnergy (finiteVolPseudoEnergy P (boxBeta β) L (x', θ))) L
      rw [abs_inv, abs_of_pos hL, smul_eq_mul] at hcomp
      have hmul := congrArg (L * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
      exact hmul.symm
    rw [h1]; simp_rw [h2]; rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact (MeasureTheory.integral_prod_symm (g L)
      (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_g)).symm
  have htend_f : Tendsto (finiteVolFreeEnergy Z_box) atTop (𝓝 f) := by
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp u' * (EReal.exp (-boxBeta β p)).toReal)
      hg_meas hg_bd hint_bd hg_lim
    rw [hlim_eq]
    exact hdom.congr' (hfL_eq.mono fun _ h ↦ h.symm)
  rw [takesTracerTBAForm_iff]
  exact ⟨isFiniteRangeLiouvilleIntegrable_hamiltonian P, isFiniteRangeTracerDynamics_hamiltonian P,
    hZ_lt, ε₁, f, hint_ε₁, hint_conv, htend_f, rfl, Eventually.of_forall hsol_ε₁⟩

/-- Homogeneous polynomial-charge TBA theorem (`Definition \ref{defiTBA}`): specializing
`takesTracerTBAForm_hamiltonian` to $\beta(\theta) = \sum_{a=0}^b \beta_a \theta^a$ yields
`TakesTBAForm` for the semiclassical Bethe Hamiltonian and conserved charges `betheCharge P a`
($a = 0, \ldots, b$) on $[-L/2, L/2]^N \times \mathbb{R}^N$. -/
theorem takesTBAForm_hamiltonian (P : BethePotential) (hφ : Integrable (scatteringShift P))
    (b : ℕ) (β : Fin (b + 1) → ℝ)
    (hβ_int : (∫⁻ θ : ℝ, EReal.exp (-((∑ a : Fin (b + 1), β a * θ ^ a.1 : ℝ) : EReal))) < ⊤)
    (hβ_sup : (⨆ θ : ℝ, EReal.exp (-((∑ a : Fin (b + 1), β a * θ ^ a.1 : ℝ) : EReal))) < ⊤)
    (hA : Real.exp 1 *
      (⨆ θ : ℝ, EReal.exp (-((∑ a : Fin (b + 1), β a * θ ^ a.1 : ℝ) : EReal))).toReal *
      totalScatteringShift P / (2 * Real.pi) < 1) :
    TakesTBAForm (fun N ↦ hamiltonian (N := N) P) (betheCharge P) b β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) := by
  let β₁ : ℝ → EReal := fun θ ↦ ((∑ a : Fin (b + 1), β a * θ ^ a.1 : ℝ) : EReal)
  have hβ₁_cont : Continuous fun θ : ℝ ↦ ∑ a : Fin (b + 1), β a * θ ^ a.1 :=
    (ContDiff.sum (𝕜 := ℝ) (n := (1 : ℕ)) fun a _ ↦
      contDiff_const.mul (contDiff_id.pow a.1)).continuous
  have hβ₁_meas : Measurable fun θ : ℝ ↦ EReal.exp (-β₁ θ) := by
    have heq : (fun θ : ℝ ↦ EReal.exp (-β₁ θ)) =
        fun θ ↦ ENNReal.ofReal (Real.exp (-∑ a : Fin (b + 1), β a * θ ^ a.1)) := funext fun θ ↦ by
      dsimp only [β₁]; rw [← EReal.coe_neg, EReal.exp_coe]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp hβ₁_cont.neg.measurable)
  have htr := takesTracerTBAForm_hamiltonian P hφ hβ₁_meas hβ_int hβ_sup hA
  rw [takesTracerTBAForm_iff] at htr
  obtain ⟨_, _, hZ_lt, ε, f, hint_ε, hint_conv, htend_f, hf_eq, hsol⟩ := htr
  have hZ_eq : ∀ L : ℝ,
      boxPartitionFunction (fun N z ↦ ((∑ a : Fin (b + 1), β a * betheCharge P a.1 N z : ℝ) :
        EReal)) L =
      ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z in boxPhaseSet L N, ∏ i : Fin N, EReal.exp (-β₁ (asymptoticTheta P z i)) := by
    intro L
    rw [boxPartitionFunction_def]
    refine tsum_congr fun N ↦ ?_
    congr 1
    refine setLIntegral_congr_fun (measurableSet_boxPhaseSet L N) fun z _ ↦ ?_
    have hsum : (∑ a : Fin (b + 1), β a * betheCharge P a.1 N z) =
        ∑ i : Fin N, ∑ a : Fin (b + 1), β a * (asymptoticTheta P z i) ^ a.1 := by
      simp_rw [betheCharge_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum, ← EReal.coe_neg, EReal.exp_coe, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [β₁]; rw [← EReal.coe_neg, EReal.exp_coe]
  rw [takesTBAForm_iff]
  refine ⟨isFiniteRangeLiouvilleIntegrable_hamiltonian P,
    hasElasticFactorisedScattering_hamiltonian P,
    fun L hL ↦ by rw [hZ_eq L]; exact hZ_lt L hL, ε, f, hint_ε, hint_conv, ?_, hf_eq, ?_⟩
  · simpa only [show (fun L ↦ finiteVolFreeEnergy (boxPartitionFunction fun N z ↦
      ((∑ a : Fin (b + 1), β a * betheCharge P a.1 N z : ℝ) : EReal)) L) =
      fun L ↦ finiteVolFreeEnergy (fun L' ↦ ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z in boxPhaseSet L' N, ∏ i : Fin N, EReal.exp (-β₁ (asymptoticTheta P z i))) L from
      funext fun L ↦ by simp only [finiteVolFreeEnergy_apply, hZ_eq L]] using htend_f
  · filter_upwards [hsol] with θ hθ
    rw [hθ]
    dsimp only [β₁]
    rw [← EReal.coe_add]

end Papers.arxiv_2312_14855
