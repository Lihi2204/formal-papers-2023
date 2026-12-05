module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01281.Concentration
public import Papers.arxiv_2305_01281.RKHSModel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# RKHS Operator and Empirical Gram/Right-Hand-Side Concentration

Formalizes the RKHS operator concentration bounds (Lemma 1) and the empirical Gram-matrix and
right-hand-side inner-product concentration bounds (Lemma 5) in Appendix A (`\label{sec:method}`)
of `arXiv:2305.01281v1`:
- `lem1_target_cov`, `lem1_iw_cov`, `lem1_iw_cov_apply`, `lem1_iw_rhs`, `lem1_explicit`,
  `lem1_log_two_div`, `lem1`: Lemma 1 (`\label{lem1}`, Eqs. `\label{1st_lem1}`,
  `\label{2nd_lem1}`, `\label{3rd_lem1}`).
- `inner_agg_lem_explicit`, `inner_agg_lem_log_two_div`, `inner_agg_lem`: Lemma 5
  (`\label{inner_agg_lem}`).

## Source correspondence
- Appendix A (`\label{sec:method}`): Lemma 1 (`\label{lem1}`, Eqs. `\label{1st_lem1}`–
  `\label{3rd_lem1}`) and Lemma 5 (`\label{inner_agg_lem}`).

## Formalization notes
In Lemma 1 (`\label{lem1}`) and Lemma 5 (`\label{inner_agg_lem}`), the literal factor
`√(log(1 / δ))` vanishes as `δ → 1⁻`; we establish both the sharp `log(2 / δ)` forms valid for
all `δ ∈ (0, 1)` (`lem1_log_two_div`, `inner_agg_lem_log_two_div`) and the literal `log(1 / δ)`
forms valid for all `δ ∈ (0, 1 / 2]` (`lem1`, `inner_agg_lem`). See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ProbabilityTheory ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ENNReal

public section

section Lemma1AndLemma5

private def hsToCLMLinear (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : TauCeti.HilbertSchmidtOp ℝ H H →ₗ[ℝ] (H →L[ℝ] H) where
  toFun T := T.toContinuousLinearMap
  map_add' := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add
  map_smul' := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul

private lemma pinelis_iid_concentration_borel {α U : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U]
    {n : ℕ} (hn : 1 ≤ n) {g : α → U} (hg_meas : StronglyMeasurable g)
    (hg_int : Integrable g μ) (hg_mean : ∫ a, g a ∂μ = 0)
    {D : ℝ} (hD : 0 < D) (hg_bound : ∀ᵐ a ∂μ, ‖g a‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real {w |
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g (w i)‖ ≤
        D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n} := by
  let P_pi := Measure.pi fun _ : Fin n ↦ μ
  let ξ : Fin n → (Fin n → α) → U := fun i w ↦ g (w i)
  have h_indep : iIndepFun ξ P_pi := iIndepFun_pi fun _ ↦ hg_meas.measurable.aemeasurable
  have h_int (i : Fin n) : Integrable (ξ i) P_pi := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hmp.aemeasurable).mp
      (hmp.map_eq.symm ▸ hg_int)
  have h_mean (i : Fin n) : ∫ w, ξ i w ∂P_pi = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    calc
      ∫ w, g (w i) ∂P_pi = ∫ a, g a ∂(P_pi.map (Function.eval i)) :=
        (integral_map hmp.aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ a, g a ∂μ := by rw [hmp.map_eq]
      _ = 0 := hg_mean
  have h_bound (i : Fin n) : ∀ᵐ w ∂P_pi, ‖ξ i w‖ ≤ D :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hg_bound
  exact pinelis_hilbert_concentration hn h_indep h_int h_mean hD h_bound hδ₀ hδ₁

private lemma pinelis_iid_concentration {α U : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {n : ℕ} (hn : 1 ≤ n) {g : α → U} (hg_meas : StronglyMeasurable g)
    (hg_int : Integrable g μ) (hg_mean : ∫ a, g a ∂μ = 0)
    {D : ℝ} (hD : 0 < D) (hg_bound : ∀ᵐ a ∂μ, ‖g a‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real {w |
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g (w i)‖ ≤
        D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n} :=
  @pinelis_iid_concentration_borel α U _ μ _ _ _ _ (borel U) (@BorelSpace.mk U _ (borel U) rfl)
    n hn g hg_meas hg_int hg_mean D hD hg_bound δ hδ₀ hδ₁

private lemma measureReal_inter_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) {a b : ℝ} (ha : 1 - a ≤ P.real A) (hb : 1 - b ≤ P.real B) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have hAc : P.real Aᶜ ≤ a := by rw [measureReal_compl₀ hA, probReal_univ]; linarith
  have hBc : P.real Bᶜ ≤ b := by rw [measureReal_compl₀ hB, probReal_univ]; linarith
  have h_compl : P.real (A ∩ B)ᶜ ≤ a + b := by
    rw [Set.compl_inter]; exact (measureReal_union_le Aᶜ Bᶜ).trans (add_le_add hAc hBc)
  have hAB : P.real (A ∩ B)ᶜ = 1 - P.real (A ∩ B) := by
    rw [measureReal_compl₀ (hA.inter hB), probReal_univ]
  linarith

private lemma half_le_log_two_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h2_le : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ₀]; linarith
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) (hexp_le.trans h2_le))

private lemma log_six_div_le_three_mul_log_two_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Real.log (6 / δ) ≤ 3 * Real.log (2 / δ) := by
  have h2_le : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ₀]; linarith
  have h_cube : 6 / δ ≤ (2 / δ) ^ 3 := by
    rw [show 6 / δ = 3 * (2 / δ) by ring]; nlinarith [sq_nonneg (2 / δ - 2)]
  exact (Real.log_le_log (by positivity) h_cube).trans_eq (by rw [Real.log_pow]; norm_num)

private lemma sqrt_two_mul_log_six_div_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Real.sqrt (2 * Real.log (6 / δ)) ≤ Real.sqrt 6 * Real.sqrt (Real.log (2 / δ)) := by
  have h_le : 2 * Real.log (6 / δ) ≤ 6 * Real.log (2 / δ) := by
    linarith [log_six_div_le_three_mul_log_two_div hδ₀ hδ₁]
  exact (Real.sqrt_le_sqrt h_le).trans_eq (Real.sqrt_mul (by positivity) _)

private lemma log_two_div_le_two_mul_log_one_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 1 / 2) :
    Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h2_le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ₀]; linarith
  have h_sq : 2 / δ ≤ (1 / δ) ^ 2 := by rw [show 2 / δ = 2 * (1 / δ) by ring]; nlinarith
  exact (Real.log_le_log (by positivity) h_sq).trans_eq (by rw [Real.log_pow]; norm_num)

/-- **Lemma 1, Eq. `\eqref{1st_lem1}` (`lem1_target_cov`, explicit constant)**:
under Hypothesis 1 (`IsRKHSModelSpace H κ`), for `m ≥ 1` and `δ ∈ (0, 1]`, with probability at
least `1 - δ` under `sampleMeasure p q n m`,
`‖popCovOp H q.fst - empTargetCovOp H ω.2‖` is bounded by its Hilbert–Schmidt norm, which is at
most `2 * κ * √(2 * log(2 / δ)) / √m`. -/
theorem lem1_target_cov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      ‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
        (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ∧
      (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ≤
        2 * κ * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt m} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : X → TauCeti.HilbertSchmidtOp ℝ H H := fun x ↦ popCovHSOp hH q.fst - pointwiseHSOp hH x
  have hg_meas : StronglyMeasurable g :=
    stronglyMeasurable_const.sub hH.stronglyMeasurable_pointwiseHSOp
  have hg_int : Integrable g q.fst :=
    (integrable_const _).sub (hH.integrable_pointwiseHSOp q.fst)
  have hg_mean : ∫ x, g x ∂q.fst = 0 := by
    dsimp only [g]
    rw [integral_sub (integrable_const _) (hH.integrable_pointwiseHSOp q.fst),
      integral_const, probReal_univ, one_smul, ← popCovHSOp_def, sub_self]
  have hpop_le : ‖popCovHSOp hH q.fst‖ ≤ κ := by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, toContinuousLinearMap_popCovHSOp]
    have hchain := hH.popCovOp_norm_chain q.fst
    exact hchain.2.2.2.1.trans hchain.2.2.2.2.2.1
  have hg_bdd : ∀ᵐ x ∂q.fst, ‖g x‖ ≤ 2 * κ := ae_of_all _ fun x ↦ by
    calc
      ‖popCovHSOp hH q.fst - pointwiseHSOp hH x‖
          ≤ ‖popCovHSOp hH q.fst‖ + ‖pointwiseHSOp hH x‖ := norm_sub_le _ _
      _ ≤ κ + κ := add_le_add hpop_le (hH.norm_pointwiseHSOp_le x)
      _ = 2 * κ := by ring
  have h_pin := pinelis_iid_concentration hm hg_meas hg_int hg_mean (by positivity) hg_bdd hδ₀ hδ₁
  let r := 2 * κ * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt m
  have h_clm (x' : Fin m → X) :
      ((m : ℝ)⁻¹ • ∑ j : Fin m, g (x' j)).toContinuousLinearMap =
        popCovOp H q.fst - empTargetCovOp H x' := by
    change hsToCLMLinear H
        ((m : ℝ)⁻¹ • ∑ j : Fin m, (popCovHSOp hH q.fst - pointwiseHSOp hH (x' j))) =
      popCovOp H q.fst - empTargetCovOp H x'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul,
      map_sub, map_smul, map_sum]
    simp only [hsToCLMLinear, LinearMap.coe_mk, AddHom.coe_mk, toContinuousLinearMap_popCovHSOp,
      toContinuousLinearMap_pointwiseHSOp, empTargetCovOp_def]
  have h_op_le_hs (x' : Fin m → X) :
      ‖popCovOp H q.fst - empTargetCovOp H x'‖ ≤
        (popCovOp H q.fst - empTargetCovOp H x').hilbertSchmidtNorm := by
    rw [← h_clm x']
    exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _
      (exists_hilbertBasis ℝ H).choose_spec.choose
      ((m : ℝ)⁻¹ • ∑ j : Fin m, g (x' j)).isHilbertSchmidt_toContinuousLinearMap
  have h_hs_eq (x' : Fin m → X) :
      ‖(m : ℝ)⁻¹ • ∑ j : Fin m, g (x' j)‖ =
        (popCovOp H q.fst - empTargetCovOp H x').hilbertSchmidtNorm := by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, h_clm x']
  let E₂ : Set (Fin m → X) := {x' | ‖(m : ℝ)⁻¹ • ∑ j : Fin m, g (x' j)‖ ≤ r}
  have hE₂_meas : MeasurableSet E₂ := by
    have hm_avg : StronglyMeasurable (fun x' : Fin m → X ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, g (x' j)) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        hg_meas.comp_measurable (measurable_pi_apply j)).const_smul (m : ℝ)⁻¹
    exact measurableSet_le hm_avg.norm.measurable measurable_const
  have hmp_snd : MeasurePreserving Prod.snd (sampleMeasure p q n m)
      (Measure.pi fun _ : Fin m ↦ q.fst) := by
    rw [sampleMeasure_def]; exact measurePreserving_snd
  have h_pre_eq : (sampleMeasure p q n m).real (Prod.snd ⁻¹' E₂) =
      (Measure.pi fun _ : Fin m ↦ q.fst).real E₂ := by
    simp only [Measure.real, hmp_snd.measure_preimage hE₂_meas.nullMeasurableSet]
  refine (h_pin.trans_eq h_pre_eq.symm).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_preimage, Set.mem_ofPred_eq, h_hs_eq ω.2] at hω
  exact ⟨h_op_le_hs ω.2, hω⟩

/-- **Lemma 1, Eq. `\eqref{2nd_lem1}` (`lem1_iw_cov`, operator norm, explicit constant)**:
under Hypothesis 1 (`IsRKHSModelSpace H κ`) and `HasBoundedDensityRatio p q β B`, for `n, m ≥ 1`
and `δ ∈ (0, 1]`, with probability at least `1 - δ` under `sampleMeasure p q n m`,
`‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖` is bounded by
`(1 + √(2 * log(2 / δ))) * κ * √(B² / n + 1 / m)`. -/
theorem lem1_iw_cov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      ‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖ ≤
        (1 + Real.sqrt (2 * Real.log (2 / δ))) * κ * Real.sqrt (B ^ 2 / n + 1 / m)} := by
  have h_huang := huang_importance_weighted_concentration hbdr hH.stronglyMeasurable_pointwiseHSOp
    hH.norm_pointwiseHSOp_le hn hm hδ₀ hδ₁
  refine h_huang.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  let U_diff : TauCeti.HilbertSchmidtOp ℝ H H :=
    (m : ℝ)⁻¹ • ∑ j : Fin m, pointwiseHSOp hH (ω.2 j) -
      (n : ℝ)⁻¹ • ∑ i : Fin n, β (ω.1 i).1 • pointwiseHSOp hH (ω.1 i).1
  have h_clm : U_diff.toContinuousLinearMap =
      empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1) := by
    change hsToCLMLinear H U_diff = empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)
    dsimp only [U_diff]
    rw [map_sub, map_smul, map_smul, map_sum, map_sum]
    simp only [map_smul, hsToCLMLinear, LinearMap.coe_mk, AddHom.coe_mk,
      toContinuousLinearMap_pointwiseHSOp, empTargetCovOp_def, empIwCovOp_def]
  have h_le : ‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖ ≤ ‖U_diff‖ := by
    rw [← h_clm, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
    exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _
      (exists_hilbertBasis ℝ H).choose_spec.choose U_diff.isHilbertSchmidt_toContinuousLinearMap
  exact h_le.trans hω

/-- **Lemma 1, Eq. `\eqref{2nd_lem1}` pointwise form (`lem1_iw_cov_apply`)**:
for any `f : H`, applying `huang_importance_weighted_concentration` to `x ↦ T_x f` gives
`‖empTargetCovOp H ω.2 f - empIwCovOp H β (fun i ↦ (ω.1 i).1) f‖ ≤`
`(1 + √(2 * log(2 / δ))) * κ * ‖f‖ * √(B² / n + 1 / m)` with probability at least `1 - δ`. -/
theorem lem1_iw_cov_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    (f : H) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      ‖empTargetCovOp H ω.2 f - empIwCovOp H β (fun i ↦ (ω.1 i).1) f‖ ≤
        (1 + Real.sqrt (2 * Real.log (2 / δ))) * κ * ‖f‖ * Real.sqrt (B ^ 2 / n + 1 / m)} := by
  let φ_f : X → H := fun x ↦ pointwiseOp H x f
  have hφ_meas : StronglyMeasurable φ_f :=
    (ContinuousLinearMap.apply ℝ H f).continuous.comp_stronglyMeasurable
      hH.stronglyMeasurable_pointwiseOp
  have hφ_bdd (x : X) : ‖φ_f x‖ ≤ κ * ‖f‖ := by
    rcases hH.pointwiseOp_norm_chain x with ⟨h1, h2, h3, _, _⟩
    have hop : ‖pointwiseOp H x‖ ≤ κ := h1.trans (h2.trans_le h3)
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg f))
  have h_huang := huang_importance_weighted_concentration hbdr hφ_meas hφ_bdd hn hm hδ₀ hδ₁
  refine h_huang.trans_eq ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, empTargetCovOp_apply, empIwCovOp_apply, φ_f, pointwiseOp_apply]
  rw [mul_assoc (_ + _) κ ‖f‖]

/-- **Lemma 1, Eq. `\eqref{3rd_lem1}` (`lem1_iw_rhs`, explicit constant)**:
under Hypothesis 1, bounded labels `HasBoundedLabels p y₀` (`0 < y₀`), covariate shift
`HasCovariateShift p q`, bounded density ratio `HasBoundedDensityRatio p q β B` (`0 < B`), and
`fReg =ᵐ[q.fst] targetRegressionFn q`, for `n ≥ 1` and `δ ∈ (0, 1]`, with probability at least
`1 - δ` under `sampleMeasure p q n m`, the empirical residual norm is at most
`2 * y₀ * B * √κ * √(2 * log(2 / δ)) / √n`. -/
theorem lem1_iw_rhs {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {n m : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      ‖empIwCovOp H β (fun i ↦ (ω.1 i).1) fReg -
          empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)‖ ≤
        2 * y₀ * B * Real.sqrt κ * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  rcases (hasBoundedDensityRatio_iff p q β B).mp hbdr with ⟨hβ_meas, hβ_nn, hβ_le, hq_wd⟩
  let g : X × Y → H := fun z ↦ β z.1 • RKHS.kerFun H z.1 (fReg z.1 - z.2)
  have hg_meas : StronglyMeasurable g := by
    have hm_sub : Measurable (fun z : X × Y ↦ fReg z.1 - z.2) :=
      ((hH.stronglyMeasurable_eval fReg).measurable.comp measurable_fst).sub measurable_snd
    exact (hβ_meas.comp measurable_fst).stronglyMeasurable.smul
      (hH.stronglyMeasurable_kerFun_uncurry.comp_measurable (measurable_fst.prodMk hm_sub))
  have hae_wd : ∀ᵐ x ∂p.fst, ENNReal.ofReal (β x) ≠ 0 → fReg x = targetRegressionFn q x :=
    (ae_withDensity_iff hβ_meas.ennreal_ofReal).mp (hq_wd ▸ hfReg)
  have hae_pfst : ∀ᵐ x ∂p.fst,
      β x = 0 ∨ (fReg x = sourceRegressionFn p x ∧ ‖sourceRegressionFn p x‖ ≤ y₀) := by
    filter_upwards [hae_wd, hcs.sourceRegressionFn_ae_eq, hbl.ae_norm_regressionFn_le] with
      x hwd hfp hnorm
    by_cases hβ0 : β x = 0
    · exact Or.inl hβ0
    · right
      have hpos : 0 < β x := lt_of_le_of_ne (hβ_nn x) (Ne.symm hβ0)
      have hne : ENNReal.ofReal (β x) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      rw [sourceRegressionFn_def] at hfp ⊢
      exact ⟨(hwd hne).trans hfp.symm, hnorm⟩
  have hqmp : QuasiMeasurePreserving Prod.fst p p.fst :=
    ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  set D := 2 * y₀ * B * Real.sqrt κ
  have hD_pos : 0 < D := by positivity
  have hg_bdd : ∀ᵐ z ∂p, ‖g z‖ ≤ D := by
    filter_upwards [hqmp.ae hae_pfst, (hasBoundedLabels_iff p y₀).mp hbl] with z hz hyz
    dsimp only [g]
    rcases hz with hβ0 | ⟨hf_eq, hfp_le⟩
    · rw [hβ0, zero_smul, norm_zero]; exact hD_pos.le
    · rw [hf_eq, norm_smul, Real.norm_of_nonneg (hβ_nn z.1)]
      have h_sub : ‖sourceRegressionFn p z.1 - z.2‖ ≤ 2 * y₀ :=
        (norm_sub_le _ _).trans ((add_le_add hfp_le hyz).trans_eq (by ring))
      have h_ker :
          ‖RKHS.kerFun H z.1 (sourceRegressionFn p z.1 - z.2)‖ ≤ Real.sqrt κ * (2 * y₀) :=
        (le_opNorm _ _).trans
          (mul_le_mul (hH.norm_kerFun_le_sqrt z.1) h_sub (norm_nonneg _) (Real.sqrt_nonneg _))
      exact (mul_le_mul (hβ_le z.1) h_ker (norm_nonneg _) hB.le).trans_eq (by dsimp only [D]; ring)
  have hg_int : Integrable g p := Integrable.of_bound hg_meas.aestronglyMeasurable D hg_bdd
  have hg_mean : ∫ z, g z ∂p = 0 := by
    have hy_int : Integrable (fun z : X × Y ↦ z.2) p := integrable_snd_of_hasBoundedLabels hbl
    rw [← Measure.integral_condKernel hg_int]
    refine (integral_congr_ae ?_).trans (integral_zero X H)
    filter_upwards [hae_pfst, hy_int.condKernel_ae] with x hx hyx
    rcases hx with hβ0 | ⟨hf_eq, _⟩
    · simp [g, hβ0]
    · let L : Y →L[ℝ] H := β x • RKHS.kerFun H x
      have h_pt : (fun y : Y ↦ g (x, y)) = fun y ↦ L (sourceRegressionFn p x - y) := by
        funext y; dsimp only [g, L]; rw [hf_eq, smul_apply]
      have h_sub_int : Integrable (fun y : Y ↦ sourceRegressionFn p x - y) (p.condKernel x) :=
        (integrable_const _).sub hyx
      rw [h_pt, L.integral_comp_comm h_sub_int, integral_sub (integrable_const _) hyx,
        integral_const, probReal_univ, one_smul]
      have hreg : ∫ y, y ∂(p.condKernel x) = sourceRegressionFn p x := by
        rw [sourceRegressionFn_def, regressionFn_def]
      rw [hreg, sub_self, map_zero]
  have h_pin := pinelis_iid_concentration hn hg_meas hg_int hg_mean hD_pos hg_bdd hδ₀ hδ₁
  let r := D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n
  have h_avg_eq (w : Fin n → X × Y) :
      (n : ℝ)⁻¹ • ∑ i : Fin n, g (w i) =
        empIwCovOp H β (fun i ↦ (w i).1) fReg -
          empIwRhsElem H β (fun i ↦ (w i).1) (fun i ↦ (w i).2) := by
    rw [empIwCovOp_apply, empIwRhsElem_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]; rw [map_sub, smul_sub]
  let E₁ : Set (Fin n → X × Y) := {w | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g (w i)‖ ≤ r}
  have hE₁_meas : MeasurableSet E₁ := by
    have hm_avg : StronglyMeasurable (fun w : Fin n → X × Y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g (w i)) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        hg_meas.comp_measurable (measurable_pi_apply i)).const_smul (n : ℝ)⁻¹
    exact measurableSet_le hm_avg.norm.measurable measurable_const
  have hmp_fst : MeasurePreserving Prod.fst (sampleMeasure p q n m)
      (Measure.pi fun _ : Fin n ↦ p) := by
    rw [sampleMeasure_def]; exact measurePreserving_fst
  have h_pre_eq : (sampleMeasure p q n m).real (Prod.fst ⁻¹' E₁) =
      (Measure.pi fun _ : Fin n ↦ p).real E₁ := by
    simp only [Measure.real, hmp_fst.measure_preimage hE₁_meas.nullMeasurableSet]
  refine (h_pin.trans_eq h_pre_eq.symm).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_preimage, Set.mem_ofPred_eq, h_avg_eq ω.1] at hω
  exact hω

/-- **Simultaneous explicit-constant Lemma 1 (`lem1_explicit`)**:
applying a three-way union bound at `δ / 3` to `lem1_target_cov`, `lem1_iw_cov`, and `lem1_iw_rhs`
shows that for `n, m ≥ 1` and `δ ∈ (0, 1]`, all three bounds of Lemma 1 (`\label{lem1}`) hold
simultaneously with probability at least `1 - δ` and explicit prefactors depending only on
`κ, B, y₀`. -/
theorem lem1_explicit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      (‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
          (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ∧
        (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ≤
          (2 * Real.sqrt 6 * κ) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m) ∧
      ‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖ ≤
        ((Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * Real.sqrt (Real.log (2 / δ)) *
          (1 / Real.sqrt n + 1 / Real.sqrt m) ∧
      ‖empIwCovOp H β (fun i ↦ (ω.1 i).1) fReg -
          empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)‖ ≤
        (2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt n} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  rcases (hasBoundedDensityRatio_iff p q β B).mp hbdr with ⟨hβ_meas, _, _, _⟩
  have hδ3_pos : 0 < δ / 3 := by positivity
  have hδ3_le : δ / 3 ≤ 1 := by linarith
  have h6_div : 2 / (δ / 3) = 6 / δ := by ring
  have h1 := lem1_target_cov (p := p) (q := q) (n := n) hH hm hδ3_pos hδ3_le
  have h2 := lem1_iw_cov hH hbdr hn hm hδ3_pos hδ3_le
  have h3 := lem1_iw_rhs (m := m) hH hy₀ hbl hcs hB hbdr hfReg hn hδ3_pos hδ3_le
  let E₁ : Set ((Fin n → X × Y) × (Fin m → X)) := {ω |
    ‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
      (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ∧
    (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ≤
      2 * κ * Real.sqrt (2 * Real.log (2 / (δ / 3))) / Real.sqrt m}
  let E₂ : Set ((Fin n → X × Y) × (Fin m → X)) := {ω |
    ‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖ ≤
      (1 + Real.sqrt (2 * Real.log (2 / (δ / 3)))) * κ * Real.sqrt (B ^ 2 / n + 1 / m)}
  let E₃ : Set ((Fin n → X × Y) × (Fin m → X)) := {ω |
    ‖empIwCovOp H β (fun i ↦ (ω.1 i).1) fReg -
        empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)‖ ≤
      2 * y₀ * B * Real.sqrt κ * Real.sqrt (2 * Real.log (2 / (δ / 3))) / Real.sqrt n}
  have hm_empT : StronglyMeasurable
      (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ empTargetCovOp H ω.2) := by
    have h_eq : (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ empTargetCovOp H ω.2) =
        fun ω ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, pointwiseOp H (ω.2 j) :=
      funext fun ω ↦ empTargetCovOp_def H ω.2
    rw [h_eq]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      hH.stronglyMeasurable_pointwiseOp.comp_measurable
        ((measurable_pi_apply j).comp measurable_snd)).const_smul (m : ℝ)⁻¹
  have hm_empIw : StronglyMeasurable
      (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ empIwCovOp H β (fun i ↦ (ω.1 i).1)) := by
    have h_eq : (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ empIwCovOp H β (fun i ↦ (ω.1 i).1)) =
        fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, β (ω.1 i).1 • pointwiseOp H (ω.1 i).1 :=
      funext fun ω ↦ empIwCovOp_def H β (fun i ↦ (ω.1 i).1)
    rw [h_eq]
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
    have h_fst : Measurable (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ (ω.1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    exact (hβ_meas.comp h_fst).stronglyMeasurable.smul
      (hH.stronglyMeasurable_pointwiseOp.comp_measurable h_fst)
  have hm_hs_diff : Measurable (fun ω : (Fin n → X × Y) × (Fin m → X) ↦
      (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm) := by
    let U_hs : (Fin n → X × Y) × (Fin m → X) → TauCeti.HilbertSchmidtOp ℝ H H :=
      fun ω ↦ popCovHSOp hH q.fst - (m : ℝ)⁻¹ • ∑ j : Fin m, pointwiseHSOp hH (ω.2 j)
    have hU_meas : StronglyMeasurable U_hs :=
      stronglyMeasurable_const.sub ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        hH.stronglyMeasurable_pointwiseHSOp.comp_measurable
          ((measurable_pi_apply j).comp measurable_snd)).const_smul (m : ℝ)⁻¹)
    have h_eq : (fun ω : (Fin n → X × Y) × (Fin m → X) ↦
        (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm) = fun ω ↦ ‖U_hs ω‖ := by
      funext ω
      rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
      congr 1
      change popCovOp H q.fst - empTargetCovOp H ω.2 = hsToCLMLinear H (U_hs ω)
      dsimp only [U_hs]
      rw [map_sub, map_smul, map_sum]
      simp only [hsToCLMLinear, LinearMap.coe_mk, AddHom.coe_mk, toContinuousLinearMap_popCovHSOp,
        toContinuousLinearMap_pointwiseHSOp, empTargetCovOp_def]
    rw [h_eq]; exact hU_meas.norm.measurable
  have hE₁_meas : MeasurableSet E₁ :=
    (measurableSet_le (stronglyMeasurable_const.sub hm_empT).norm.measurable hm_hs_diff).inter
      (measurableSet_le hm_hs_diff measurable_const)
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_le (hm_empT.sub hm_empIw).norm.measurable measurable_const
  have hE₃_meas : MeasurableSet E₃ := by
    have hm_rhs : StronglyMeasurable (fun ω : (Fin n → X × Y) × (Fin m → X) ↦
        empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)) := by
      have h_eq : (fun ω : (Fin n → X × Y) × (Fin m → X) ↦
          empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)) =
          fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, β (ω.1 i).1 • RKHS.kerFun H (ω.1 i).1 (ω.1 i).2 :=
        funext fun ω ↦ empIwRhsElem_def H β _ _
      rw [h_eq]
      refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
      have h_i : Measurable (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ ω.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      exact (hβ_meas.comp (measurable_fst.comp h_i)).stronglyMeasurable.smul
        (hH.stronglyMeasurable_kerFun_uncurry.comp_measurable h_i)
    have hm_app : StronglyMeasurable (fun ω : (Fin n → X × Y) × (Fin m → X) ↦
        empIwCovOp H β (fun i ↦ (ω.1 i).1) fReg) :=
      (ContinuousLinearMap.apply ℝ H fReg).continuous.comp_stronglyMeasurable hm_empIw
    exact measurableSet_le (hm_app.sub hm_rhs).norm.measurable measurable_const
  have h12 := measureReal_inter_ge hE₁_meas.nullMeasurableSet hE₂_meas.nullMeasurableSet h1 h2
  have h123 := measureReal_inter_ge (hE₁_meas.inter hE₂_meas).nullMeasurableSet
    hE₃_meas.nullMeasurableSet h12 h3
  have h_sum_δ : 1 - (δ / 3 + δ / 3 + δ / 3) = 1 - δ := by ring
  rw [h_sum_δ] at h123
  refine h123.trans (measureReal_mono ?_)
  rintro ω ⟨⟨⟨hω1a, hω1b⟩, hω2⟩, hω3⟩
  have h_sqrt6 := sqrt_two_mul_log_six_div_le hδ₀ hδ₁
  have h_half := half_le_log_two_div hδ₀ hδ₁
  have h_one_le : 1 ≤ Real.sqrt 2 * Real.sqrt (Real.log (2 / δ)) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le (by linarith)
  have h_bm_sqrt : Real.sqrt (B ^ 2 / n + 1 / m) ≤
      (B + 1) * (1 / Real.sqrt n + 1 / Real.sqrt m) := by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h_step1 : Real.sqrt (B ^ 2 / n + 1 / m) ≤ B / Real.sqrt n + 1 / Real.sqrt m := by
      have h_nonneg : 0 ≤ B / Real.sqrt n + 1 / Real.sqrt m := by positivity
      rw [← Real.sqrt_sq h_nonneg]
      refine Real.sqrt_le_sqrt ?_
      have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_nn
      have hsq_m : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_nn
      have hcross : 0 ≤ 2 * (B / Real.sqrt n) * (1 / Real.sqrt m) := by positivity
      have hexp : (B / Real.sqrt n + 1 / Real.sqrt m) ^ 2 =
          B ^ 2 / Real.sqrt n ^ 2 + 1 / Real.sqrt m ^ 2 +
            2 * (B / Real.sqrt n) * (1 / Real.sqrt m) := by ring
      rw [hexp, hsq_n, hsq_m]; linarith
    refine h_step1.trans ?_
    have h1n : B / Real.sqrt n ≤ (B + 1) * (1 / Real.sqrt n) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)
    have h1m : 1 * (1 / Real.sqrt m) ≤ (B + 1) * (1 / Real.sqrt m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨⟨hω1a, ?_⟩, ?_, ?_⟩
  · rw [h6_div] at hω1b
    exact hω1b.trans (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg m))
  · dsimp only [E₂, Set.mem_ofPred_eq] at hω2
    rw [h6_div] at hω2
    have h_log_part : 1 + Real.sqrt (2 * Real.log (6 / δ)) ≤
        (Real.sqrt 2 + Real.sqrt 6) * Real.sqrt (Real.log (2 / δ)) := by nlinarith
    exact hω2.trans ((mul_le_mul (mul_le_mul_of_nonneg_right h_log_part hκ_pos.le) h_bm_sqrt
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
  · dsimp only [E₃, Set.mem_ofPred_eq] at hω3
    rw [h6_div] at hω3
    refine hω3.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg n))
    exact (mul_le_mul_of_nonneg_left h_sqrt6 (by positivity)).trans_eq (by ring)

/-- **Lemma 1 (`\label{lem1}`, repaired `log(2 / δ)` form for all `δ ∈ (0, 1)`)**:
there exists `C > 0` independent of `n, m, δ` such that for all `n, m ≥ 1` and `δ ∈ (0, 1)`,
Eqs. `\eqref{1st_lem1}`, `\eqref{2nd_lem1}`, and `\eqref{3rd_lem1}` hold simultaneously with
probability at least `1 - δ`. -/
theorem lem1_log_two_div {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    ∃ C > 0, ∀ n ≥ 1, ∀ m ≥ 1, ∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        (‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
            (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ∧
          (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ≤
            C * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m) ∧
        ‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖ ≤
          C * Real.sqrt (Real.log (2 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m) ∧
        ‖empIwCovOp H β (fun i ↦ (ω.1 i).1) fReg -
            empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)‖ ≤
          C * Real.sqrt (Real.log (2 / δ)) / Real.sqrt n} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  let c₁ := 2 * Real.sqrt 6 * κ
  let c₂ := (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)
  let c₃ := 2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ
  let C := max c₁ (max c₂ c₃)
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨C, hc₁_pos.trans_le (le_max_left _ _), fun n hn m hm δ hδ₀ hδ₁ ↦ ?_⟩
  have hexp := lem1_explicit hH hy₀ hbl hcs hB hbdr hfReg hn hm hδ₀ hδ₁.le
  refine hexp.trans (measureReal_mono ?_)
  rintro ω ⟨⟨h1a, h1b⟩, h2, h3⟩
  have hlog_nn : 0 ≤ Real.sqrt (Real.log (2 / δ)) := Real.sqrt_nonneg _
  have hc₁_le : c₁ ≤ C := le_max_left _ _
  have hc₂_le : c₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₃_le : c₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨h1a, h1b.trans ?_⟩, h2.trans ?_, h3.trans ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁_le hlog_nn)
      (Real.sqrt_nonneg m)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂_le hlog_nn) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₃_le hlog_nn)
      (Real.sqrt_nonneg n)

/-- **Lemma 1 (`\label{lem1}`, literal `log(1 / δ)` form for all `δ ∈ (0, 1 / 2]`)**:
there exists `C > 0` independent of `n, m, δ` such that for all `n, m ≥ 1` and `δ ∈ (0, 1 / 2]`,
Eqs. `\eqref{1st_lem1}`, `\eqref{2nd_lem1}`, and `\eqref{3rd_lem1}` hold simultaneously with
probability at least `1 - δ`. -/
theorem lem1 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    ∃ C > 0, ∀ n ≥ 1, ∀ m ≥ 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        (‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
            (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ∧
          (popCovOp H q.fst - empTargetCovOp H ω.2).hilbertSchmidtNorm ≤
            C * Real.sqrt (Real.log (1 / δ)) / Real.sqrt m) ∧
        ‖empTargetCovOp H ω.2 - empIwCovOp H β (fun i ↦ (ω.1 i).1)‖ ≤
          C * Real.sqrt (Real.log (1 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m) ∧
        ‖empIwCovOp H β (fun i ↦ (ω.1 i).1) fReg -
            empIwRhsElem H β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2)‖ ≤
          C * Real.sqrt (Real.log (1 / δ)) / Real.sqrt n} := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem1_log_two_div hH hy₀ hbl hcs hB hbdr hfReg
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun n hn m hm δ hδ₀ hδ₂ ↦ ?_⟩
  have hδ₁ : δ < 1 := by linarith
  have h_log : Real.sqrt (Real.log (2 / δ)) ≤ Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) :=
    (Real.sqrt_le_sqrt (log_two_div_le_two_mul_log_one_div hδ₀ hδ₂)).trans_eq
      (Real.sqrt_mul (by positivity) _)
  have h_prod : C₀ * Real.sqrt (Real.log (2 / δ)) ≤
      (C₀ * Real.sqrt 2) * Real.sqrt (Real.log (1 / δ)) :=
    (mul_le_mul_of_nonneg_left h_log hC₀_pos.le).trans_eq (by ring)
  refine (hC₀ n hn m hm δ hδ₀ hδ₁).trans (measureReal_mono ?_)
  rintro ω ⟨⟨h1a, h1b⟩, h2, h3⟩
  refine ⟨⟨h1a, h1b.trans ?_⟩, h2.trans ?_, h3.trans ?_⟩
  · exact div_le_div_of_nonneg_right h_prod (Real.sqrt_nonneg m)
  · exact mul_le_mul_of_nonneg_right h_prod (by positivity)
  · exact div_le_div_of_nonneg_right h_prod (Real.sqrt_nonneg n)

/-- **Lemma 5 (`\label{inner_agg_lem}`, explicit `l`-independent constants)**:
given candidate models `f : Fin l → H` with `‖f k‖ ≤ γ` (`0 ≤ γ`), for all `n, m ≥ 1` and
`δ ∈ (0, 1]`, with probability at least `1 - δ` under `sampleMeasure p q n m`, every entry `(k, u)`
of the empirical Gram matrix and every entry `k` of the empirical right-hand side vector satisfy
explicit high-probability approximation bounds whose prefactors depend only on `κ, B, y₀, γ, ‖fReg‖`
(and are completely independent of `l, n, m, δ`). -/
theorem inner_agg_lem_explicit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : ∀ k : Fin l, ‖f k‖ ≤ γ)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      (∀ k u : Fin l,
        |⟪CFC.sqrt (popCovOp H q.fst) (f u), CFC.sqrt (popCovOp H q.fst) (f k)⟫_ℝ -
            empGramMatrix (fun i z ↦ f i z) ω.2 k u| ≤
          (2 * Real.sqrt 6 * κ * γ ^ 2) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m) ∧
      (∀ k : Fin l,
        |⟪CFC.sqrt (popCovOp H q.fst) (f k), CFC.sqrt (popCovOp H q.fst) fReg⟫_ℝ -
            empRhsVector (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) k| ≤
          (((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
              2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ) *
            Real.sqrt (Real.log (2 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m))} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  have hexp := lem1_explicit hH hy₀ hbl hcs hB hbdr hfReg hn hm hδ₀ hδ₁
  refine hexp.trans (measureReal_mono ?_)
  rintro ω ⟨⟨h1a, h1b⟩, h2, h3⟩
  have h1_op : ‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
      (2 * Real.sqrt 6 * κ) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m :=
    h1a.trans h1b
  refine ⟨fun k u ↦ ?_, fun k ↦ ?_⟩
  · have h_lhs1 :
        ⟪CFC.sqrt (popCovOp H q.fst) (f u), CFC.sqrt (popCovOp H q.fst) (f k)⟫_ℝ =
          ⟪popCovOp H q.fst (f k), f u⟫_ℝ := by
      rw [real_inner_comm,
        ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner (hH.popCovOp_nonneg q.fst)]
    have h_id :
        ⟪CFC.sqrt (popCovOp H q.fst) (f u), CFC.sqrt (popCovOp H q.fst) (f k)⟫_ℝ -
          empGramMatrix (fun i z ↦ f i z) ω.2 k u =
          ⟪(popCovOp H q.fst - empTargetCovOp H ω.2) (f k), f u⟫_ℝ := by
      rw [h_lhs1, empGramMatrix_eq_inner_empTargetCovOp H f ω.2 k u, ← inner_sub_left, sub_apply]
    rw [h_id]
    have h_prod_γ : ‖f k‖ * ‖f u‖ ≤ γ ^ 2 := by
      rw [sq]; exact mul_le_mul (hγ k) (hγ u) (norm_nonneg _) hγ₀
    calc
      |⟪(popCovOp H q.fst - empTargetCovOp H ω.2) (f k), f u⟫_ℝ|
          ≤ ‖(popCovOp H q.fst - empTargetCovOp H ω.2) (f k)‖ * ‖f u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖popCovOp H q.fst - empTargetCovOp H ω.2‖ * ‖f k‖) * ‖f u‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = ‖popCovOp H q.fst - empTargetCovOp H ω.2‖ * (‖f k‖ * ‖f u‖) := by ring
      _ ≤ ((2 * Real.sqrt 6 * κ) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m) * γ ^ 2 :=
        mul_le_mul h1_op h_prod_γ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (2 * Real.sqrt 6 * κ * γ ^ 2) * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m := by ring
  · let x := fun i : Fin n ↦ (ω.1 i).1
    let y := fun i : Fin n ↦ (ω.1 i).2
    have h_sym := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (hH.popCovOp_nonneg q.fst)).inner_left_eq_inner_right (f k) fReg
    have h_id :
        ⟪CFC.sqrt (popCovOp H q.fst) (f k), CFC.sqrt (popCovOp H q.fst) fReg⟫_ℝ -
          empRhsVector (fun i z ↦ f i z) β x y k =
          ⟪f k, popCovOp H q.fst fReg - empIwRhsElem H β x y⟫_ℝ := by
      rw [ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner (hH.popCovOp_nonneg q.fst),
        h_sym, empRhsVector_eq_inner_empIwRhsElem H f β x y k, ← inner_sub_right]
    rw [h_id]
    have h_tel : popCovOp H q.fst fReg - empIwRhsElem H β x y =
        (popCovOp H q.fst - empTargetCovOp H ω.2) fReg +
          (empTargetCovOp H ω.2 - empIwCovOp H β x) fReg +
          (empIwCovOp H β x fReg - empIwRhsElem H β x y) := by
      simp only [sub_apply]; abel
    set L := Real.sqrt (Real.log (2 / δ))
    set S := 1 / Real.sqrt n + 1 / Real.sqrt m
    have h1m_le_S : 1 / Real.sqrt m ≤ S := by
      dsimp only [S]; linarith [show 0 ≤ 1 / Real.sqrt n by positivity]
    have h1n_le_S : 1 / Real.sqrt n ≤ S := by
      dsimp only [S]; linarith [show 0 ≤ 1 / Real.sqrt m by positivity]
    have h1_op' : ‖popCovOp H q.fst - empTargetCovOp H ω.2‖ ≤
        (2 * Real.sqrt 6 * κ) * L * (1 / Real.sqrt m) :=
      h1_op.trans_eq (by ring)
    have hp1 : ‖(popCovOp H q.fst - empTargetCovOp H ω.2) fReg‖ ≤
        (2 * Real.sqrt 6 * κ * ‖fReg‖) * L * S := by
      calc
        ‖(popCovOp H q.fst - empTargetCovOp H ω.2) fReg‖
            ≤ ‖popCovOp H q.fst - empTargetCovOp H ω.2‖ * ‖fReg‖ := le_opNorm _ _
        _ ≤ ((2 * Real.sqrt 6 * κ) * L * (1 / Real.sqrt m)) * ‖fReg‖ :=
          mul_le_mul_of_nonneg_right h1_op' (norm_nonneg _)
        _ ≤ ((2 * Real.sqrt 6 * κ) * L * S) * ‖fReg‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m_le_S (by positivity))
            (norm_nonneg _)
        _ = (2 * Real.sqrt 6 * κ * ‖fReg‖) * L * S := by ring
    have hp2 : ‖(empTargetCovOp H ω.2 - empIwCovOp H β x) fReg‖ ≤
        ((Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1) * ‖fReg‖) * L * S :=
      ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans_eq (by ring)
    have hp3 : ‖empIwCovOp H β x fReg - empIwRhsElem H β x y‖ ≤
        (2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * L * S :=
      (h3.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h1n_le_S (by positivity))
    have h_rhs_norm : ‖popCovOp H q.fst fReg - empIwRhsElem H β x y‖ ≤
        ((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
          2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * L * S := by
      rw [h_tel]
      have htri : ‖(popCovOp H q.fst - empTargetCovOp H ω.2) fReg +
            (empTargetCovOp H ω.2 - empIwCovOp H β x) fReg +
            (empIwCovOp H β x fReg - empIwRhsElem H β x y)‖ ≤
          ‖(popCovOp H q.fst - empTargetCovOp H ω.2) fReg‖ +
            ‖(empTargetCovOp H ω.2 - empIwCovOp H β x) fReg‖ +
            ‖empIwCovOp H β x fReg - empIwRhsElem H β x y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hγ k) h_rhs_norm (norm_nonneg _) hγ₀)).trans_eq (by ring)

/-- **Lemma 5 (`\label{inner_agg_lem}`, repaired `log(2 / δ)` form for all `δ ∈ (0, 1)`)**:
there exists `C > 0` independent of `n, m, δ` such that for all `n, m ≥ 1` and `δ ∈ (0, 1)`,
all entries of the Gram matrix `G` and right-hand side vector `ḡ` are approximated within the
stated `m^{-1/2}` and `n^{-1/2} + m^{-1/2}` rates simultaneously with probability at least
`1 - δ`. -/
theorem inner_agg_lem_log_two_div {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    ∃ C > 0, ∀ n ≥ 1, ∀ m ≥ 1, ∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        (∀ k u : Fin l,
          |⟪CFC.sqrt (popCovOp H q.fst) (f u), CFC.sqrt (popCovOp H q.fst) (f k)⟫_ℝ -
              empGramMatrix (fun i z ↦ f i z) ω.2 k u| ≤
            C * Real.sqrt (Real.log (2 / δ)) / Real.sqrt m) ∧
        (∀ k : Fin l,
          |⟪CFC.sqrt (popCovOp H q.fst) (f k), CFC.sqrt (popCovOp H q.fst) fReg⟫_ℝ -
              empRhsVector (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) k| ≤
            C * Real.sqrt (Real.log (2 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m))} := by
  have hκ_pos : 0 < κ := ((isRKHSModelSpace_iff H κ).mp hH).1
  let γ : ℝ := ∑ k : Fin l, ‖f k‖
  have hγ₀ : 0 ≤ γ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (f k)
  have hγ (k : Fin l) : ‖f k‖ ≤ γ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ k)
  let cG := 2 * Real.sqrt 6 * κ * γ ^ 2
  let cR := ((2 * Real.sqrt 6 * κ + (Real.sqrt 2 + Real.sqrt 6) * κ * (B + 1)) * ‖fReg‖ +
    2 * Real.sqrt 6 * y₀ * B * Real.sqrt κ) * γ
  let C := max cG cR + 1
  have hcG_nn : 0 ≤ cG := by positivity
  refine ⟨C, by linarith [le_max_left cG cR], fun n hn m hm δ hδ₀ hδ₁ ↦ ?_⟩
  have hexp := inner_agg_lem_explicit hH hy₀ hbl hcs hB hbdr f hγ₀ hγ hfReg hn hm hδ₀ hδ₁.le
  refine hexp.trans (measureReal_mono ?_)
  rintro ω ⟨hG_ω, hR_ω⟩
  have hlog_nn : 0 ≤ Real.sqrt (Real.log (2 / δ)) := Real.sqrt_nonneg _
  have hcG_le : cG ≤ C := by linarith [le_max_left cG cR]
  have hcR_le : cR ≤ C := by linarith [le_max_right cG cR]
  refine ⟨fun k u ↦ (hG_ω k u).trans ?_, fun k ↦ (hR_ω k).trans ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcG_le hlog_nn)
      (Real.sqrt_nonneg m)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcR_le hlog_nn) (by positivity)

/-- **Lemma 5 (`\label{inner_agg_lem}`, literal `log(1 / δ)` form for all `δ ∈ (0, 1 / 2]`)**:
there exists `C > 0` independent of `n, m, δ` such that for all `n, m ≥ 1` and `δ ∈ (0, 1 / 2]`,
the entrywise Gram and right-hand side bounds hold simultaneously with probability at least `1 - δ`
and factor `√(log(1 / δ))`. -/
theorem inner_agg_lem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [BorelSpace Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℝ H X Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hbl : HasBoundedLabels p y₀)
    (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hB : 0 < B) (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    ∃ C > 0, ∀ n ≥ 1, ∀ m ≥ 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      1 - δ ≤ (sampleMeasure p q n m).real {ω |
        (∀ k u : Fin l,
          |⟪CFC.sqrt (popCovOp H q.fst) (f u), CFC.sqrt (popCovOp H q.fst) (f k)⟫_ℝ -
              empGramMatrix (fun i z ↦ f i z) ω.2 k u| ≤
            C * Real.sqrt (Real.log (1 / δ)) / Real.sqrt m) ∧
        (∀ k : Fin l,
          |⟪CFC.sqrt (popCovOp H q.fst) (f k), CFC.sqrt (popCovOp H q.fst) fReg⟫_ℝ -
              empRhsVector (fun i z ↦ f i z) β (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) k| ≤
            C * Real.sqrt (Real.log (1 / δ)) * (1 / Real.sqrt n + 1 / Real.sqrt m))} := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := inner_agg_lem_log_two_div hH hy₀ hbl hcs hB hbdr f hfReg
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun n hn m hm δ hδ₀ hδ₂ ↦ ?_⟩
  have hδ₁ : δ < 1 := by linarith
  have h_log : Real.sqrt (Real.log (2 / δ)) ≤ Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) :=
    (Real.sqrt_le_sqrt (log_two_div_le_two_mul_log_one_div hδ₀ hδ₂)).trans_eq
      (Real.sqrt_mul (by positivity) _)
  have h_prod : C₀ * Real.sqrt (Real.log (2 / δ)) ≤
      (C₀ * Real.sqrt 2) * Real.sqrt (Real.log (1 / δ)) :=
    (mul_le_mul_of_nonneg_left h_log hC₀_pos.le).trans_eq (by ring)
  refine (hC₀ n hn m hm δ hδ₀ hδ₁).trans (measureReal_mono ?_)
  rintro ω ⟨hG_ω, hR_ω⟩
  refine ⟨fun k u ↦ (hG_ω k u).trans ?_, fun k ↦ (hR_ω k).trans ?_⟩
  · exact div_le_div_of_nonneg_right h_prod (Real.sqrt_nonneg m)
  · exact mul_le_mul_of_nonneg_right h_prod (by positivity)

end Lemma1AndLemma5

end

end Papers.arxiv_2305_01281
