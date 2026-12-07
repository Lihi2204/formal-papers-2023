module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Tasche, "Sparse joint shift in
   multinomial classification", arXiv:2303.16971 (v3), https://arxiv.org/abs/2303.16971, DOI:
   https://doi.org/10.3934/fods.2024012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16971.MeasureHelpers

import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Factorizable Density and Posterior-Ratio Identities

Formalizes the class-conditional absolute continuity and density decomposition results from
Tasche (2022) used throughout `arXiv:2303.16971v3`: `cond_trim_ac_of_sup_ac`, the product-density
representation on `σ(H ∪ A)`, its sub-`σ`-algebra marginalization, and the
class-posterior ratio formula.

## Main declarations

* `Papers.arxiv_2303_16971.cond_trim_ac_of_sup_ac`: class-conditional absolute continuity
  on `H` from `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}`.
* `Papers.arxiv_2303_16971.withDensity_sup_labelSigma_of_cond`: joint density representation on
  `σ(H ∪ A)` from class-conditional feature densities.
* `Papers.arxiv_2303_16971.rnDeriv_sup_labelSigma_eq`: `\label{eq:form}` representation of the
  `σ(H ∪ A)`-Radon–Nikodym derivative.
* `Papers.arxiv_2303_16971.withDensity_subSigma_of_cond` and
  `Papers.arxiv_2303_16971.condExp_indicator_eq_ratio_of_density`: marginalized feature density
  and posterior-ratio formula on any sub-`σ`-algebra `G ≤ H`.

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v3`):
  Eqs. `\label{eq:hi}`, and Section 4.1 / Appendix B
  preliminary density identities.

## Formalization Notes

None for the results in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace Papers.arxiv_2303_16971

section FactorizableFormulas

variable {Ω : Type*}

/-- Under `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}`, each target class-conditional distribution `Q_i|_H` is
absolutely continuous with respect to `P_i|_H` (Tasche 2022). -/
lemma cond_trim_ac_of_sup_ac {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P]
    {H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (i : Fin ℓ) :
    (Q[|A i]).trim h.sub_sigma ≪ (P[|A i]).trim h.sub_sigma := by
  intro s hPs
  obtain ⟨t, hst, htm, ht0⟩ :=
    @exists_measurable_superset_of_null Ω H ((P[|A i]).trim h.sub_sigma) s hPs
  rw [trim_measurableSet_eq h.sub_sigma htm, cond_apply (h.measurable_class i)] at ht0
  have ht_inter : P (A i ∩ t) = 0 := by
    rcases mul_eq_zero.1 ht0 with hinv | h0
    · exact absurd hinv (ENNReal.inv_ne_zero.2 (measure_ne_top P (A i)))
    · exact h0
  have hAt_meas : MeasurableSet[H ⊔ labelSigma A] (A i ∩ t) :=
    ((le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)).inter
      ((le_sup_left : H ≤ H ⊔ labelSigma A) _ htm)
  rw [← trim_measurableSet_eq h.toIsClassificationSetting.sup_le hAt_meas] at ht_inter
  have hQt_inter := h.ac_sup ht_inter
  rw [trim_measurableSet_eq h.toIsClassificationSetting.sup_le hAt_meas] at hQt_inter
  have hQt0 : (Q[|A i]).trim h.sub_sigma t = 0 := by
    rw [trim_measurableSet_eq h.sub_sigma htm, cond_apply (h.measurable_class i), hQt_inter,
      mul_zero]
  exact measure_mono_null hst hQt0

/-- Given `H`-measurable densities `hd i` of `Q_i|_H` with respect to `P_i|_H`,
`∑ i, 1_{A_i} * hd i * (Q A_i / P A_i)` is a `σ(H ∪ A)`-measurable density of `Q|_{σ(H ∪ A)}`
with respect to `P|_{σ(H ∪ A)}` (Tasche 2022). -/
theorem withDensity_sup_labelSigma_of_cond {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure Q]
    {H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A)
    {hd : Fin ℓ → Ω → ℝ≥0∞} (hhm : ∀ i, Measurable[H] (hd i))
    (hhd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (hd i)) :
    Q.trim h.sup_le =
      (P.trim h.sup_le).withDensity
        (fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ hd i ω' * (Q (A i) / P (A i))) ω) := by
  let D : Ω → ℝ≥0∞ :=
    fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ hd i ω' * (Q (A i) / P (A i))) ω
  have hDm : Measurable[H ⊔ labelSigma A] D := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin ℓ)) fun i _ ↦ ?_
    refine ((hhm i).mul_const _ |>.mono le_sup_left le_rfl).indicator ?_
    exact (le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)
  refine @Measure.ext Ω (H ⊔ labelSigma A) _ _ fun s hs ↦ ?_
  rw [@withDensity_apply Ω (H ⊔ labelSigma A) (P.trim h.sup_le) D s hs,
    trim_measurableSet_eq h.sup_le hs]
  obtain ⟨G, hG, rfl⟩ :=
    (sup_labelSigma_measurableSet_iff H h.pairwise_disjoint h.iUnion_eq_univ s).1 hs
  have h_disj_AG : Pairwise (Disjoint on fun i ↦ A i ∩ G i) :=
    fun i j hij ↦ (h.pairwise_disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
  have h_meas_AG : ∀ i, MeasurableSet[H ⊔ labelSigma A] (A i ∩ G i) :=
    fun i ↦ ((le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _
      (measurableSet_labelSigma_of_mem i)).inter ((le_sup_left : H ≤ H ⊔ labelSigma A) _ (hG i))
  have h_meas_AG₀ : ∀ i, MeasurableSet[m₀] (A i ∩ G i) :=
    fun i ↦ h.sup_le _ (h_meas_AG i)
  rw [measure_iUnion h_disj_AG h_meas_AG₀,
    lintegral_iUnion (μ := P.trim h.sup_le) h_meas_AG h_disj_AG]
  refine tsum_congr fun i ↦ ?_
  have h_D_eq : ∀ ω ∈ A i ∩ G i, D ω = hd i ω * (Q (A i) / P (A i)) := by
    intro ω ⟨hωAi, _⟩
    dsimp only [D]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (Set.indicator_of_mem hωAi _)
    have hnot : ω ∉ A j := fun hωAj ↦ (h.pairwise_disjoint hji).le_bot ⟨hωAj, hωAi⟩
    simp [Set.indicator_of_notMem hnot]
  rw [setLIntegral_congr_fun (μ := P.trim h.sup_le) (h_meas_AG i) h_D_eq]
  have h_meas_sub : Measurable[H ⊔ labelSigma A] (fun ω ↦ hd i ω * (Q (A i) / P (A i))) :=
    ((hhm i).mul_const _).mono le_sup_left le_rfl
  rw [setLIntegral_trim h.sup_le h_meas_sub (h_meas_AG i)]
  have h_eq_Q : Q (A i ∩ G i) = Q (A i) * (Q[|A i]).trim h.sub_sigma (G i) := by
    rw [trim_measurableSet_eq h.sub_sigma (hG i), cond_apply (h.measurable_class i),
      ← mul_assoc, ENNReal.mul_inv_cancel (h.pos_target_ne_zero i) (measure_ne_top Q (A i)),
      one_mul]
  have h_dens_Q : (Q[|A i]).trim h.sub_sigma (G i) =
      (P (A i))⁻¹ * ∫⁻ ω in A i ∩ G i, hd i ω ∂P := by
    rw [hhd i, @withDensity_apply Ω H ((P[|A i]).trim h.sub_sigma) (hd i) (G i) (hG i),
      setLIntegral_trim h.sub_sigma (hhm i) (hG i)]
    change ∫⁻ ω in G i, hd i ω ∂((P (A i))⁻¹ • P.restrict (A i)) = _
    rw [setLIntegral_smul_measure, Measure.restrict_restrict (h.sub_sigma _ (hG i)),
      Set.inter_comm (G i) (A i), smul_eq_mul]
  rw [h_eq_Q, h_dens_Q, ← mul_assoc, mul_comm (Q (A i)) (P (A i))⁻¹, ← ENNReal.div_eq_inv_mul,
    lintegral_mul_const _ ((hhm i).mono h.sub_sigma le_rfl), mul_comm]

/-- Representation `\label{eq:form}` for the `σ(H ∪ A)`-Radon–Nikodym derivative of `Q` with
respect to `P`. -/
theorem rnDeriv_sup_labelSigma_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    (Q.trim h.toIsClassificationSetting.sup_le).rnDeriv
        (P.trim h.toIsClassificationSetting.sup_le) =ᵐ[P]
      fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦
        ((Q[|A i]).trim h.sub_sigma).rnDeriv ((P[|A i]).trim h.sub_sigma) ω' *
          (Q (A i) / P (A i))) ω := by
  let hd : Fin ℓ → Ω → ℝ≥0∞ :=
    fun i ↦ ((Q[|A i]).trim h.sub_sigma).rnDeriv ((P[|A i]).trim h.sub_sigma)
  have hhm : ∀ i, Measurable[H] (hd i) := fun i ↦ @Measure.measurable_rnDeriv Ω H _ _
  have hhd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (hd i) :=
    fun i ↦ (@Measure.withDensity_rnDeriv_eq Ω H _ _ _ (cond_trim_ac_of_sup_ac h i)).symm
  have hD_eq := withDensity_sup_labelSigma_of_cond h.toIsClassificationSetting hhm hhd
  have hDm : Measurable[H ⊔ labelSigma A]
      (fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ hd i ω' * (Q (A i) / P (A i))) ω) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin ℓ)) fun i _ ↦ ?_
    refine ((hhm i).mul_const _ |>.mono le_sup_left le_rfl).indicator ?_
    exact (le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)
  have htrim : (Q.trim h.toIsClassificationSetting.sup_le).rnDeriv
      (P.trim h.toIsClassificationSetting.sup_le) =ᵐ[P.trim h.toIsClassificationSetting.sup_le]
      fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ hd i ω' * (Q (A i) / P (A i))) ω := by
    rw [hD_eq]
    exact @Measure.rnDeriv_withDensity Ω (H ⊔ labelSigma A)
      (P.trim h.toIsClassificationSetting.sup_le) _ _ hDm
  exact ae_eq_of_ae_eq_trim htrim

private lemma setLIntegral_subSigma_term_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {G H : MeasurableSpace Ω} (hGH : G ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A)
    {fd : Ω → ℝ≥0∞} (hfm : Measurable[G] fd) {i : Fin ℓ}
    (hfd : (Q[|A i]).trim (hGH.trans h.sub_sigma) =
      ((P[|A i]).trim (hGH.trans h.sub_sigma)).withDensity fd)
    {s : Set Ω} (hs : MeasurableSet[G] s) :
    ∫⁻ ω in s, fd ω * (Q (A i) / P (A i)) *
        P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂P = Q (s ∩ A i) := by
  let hG := hGH.trans h.sub_sigma
  have : @SigmaFinite Ω G (P.trim hG) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hG)
  have hs₀ : MeasurableSet[m₀] s := hG s hs
  let indA : Ω → ℝ≥0∞ := (A i).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have h_indA_meas : Measurable[m₀] indA := measurable_const.indicator (h.measurable_class i)
  have h_step := TauCeti.MeasureTheory.setLIntegral_mul_condLExp (P := P) (Z := indA) hG
    h_indA_meas.aemeasurable (hfm.mul_const (Q (A i) / P (A i))) hs
  have h_mul_pull :
      ∫⁻ ω in s, fd ω * (Q (A i) / P (A i)) *
          P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂P =
        (Q (A i) / P (A i)) *
          ∫⁻ ω in s, fd ω * (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
    calc ∫⁻ ω in s, fd ω * (Q (A i) / P (A i)) * P⁻[indA | G] ω ∂P
      _ = ∫⁻ ω in s, fd ω * (Q (A i) / P (A i)) * indA ω ∂P := h_step
      _ = ∫⁻ ω in s, (Q (A i) / P (A i)) * (fd ω * indA ω) ∂P := by
          refine setLIntegral_congr_fun hs₀ fun ω _ ↦ by ring
      _ = (Q (A i) / P (A i)) * ∫⁻ ω in s, fd ω * indA ω ∂P :=
          lintegral_const_mul _ ((hfm.mono hG le_rfl).mul h_indA_meas)
  have h_ind_eq :
      ∫⁻ ω in s, fd ω * (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P =
        ∫⁻ ω in A i ∩ s, fd ω ∂P := by
    rw [← lintegral_indicator hs₀, ← lintegral_indicator ((h.measurable_class i).inter hs₀)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hωs : ω ∈ s <;> by_cases hωA : ω ∈ A i <;> simp [hωs, hωA]
  have h_cond_eq : Q (s ∩ A i) = Q (A i) * (Q[|A i]).trim hG s := by
    rw [trim_measurableSet_eq hG hs, cond_apply (h.measurable_class i), Set.inter_comm s (A i),
      ← mul_assoc, ENNReal.mul_inv_cancel (h.pos_target_ne_zero i) (measure_ne_top Q (A i)),
      one_mul]
  have h_dens_Q : (Q[|A i]).trim hG s = (P (A i))⁻¹ * ∫⁻ ω in A i ∩ s, fd ω ∂P := by
    rw [hfd, @withDensity_apply Ω G ((P[|A i]).trim hG) fd s hs,
      setLIntegral_trim hG hfm hs]
    change ∫⁻ ω in s, fd ω ∂((P (A i))⁻¹ • P.restrict (A i)) = _
    rw [setLIntegral_smul_measure, Measure.restrict_restrict hs₀, Set.inter_comm s (A i),
      smul_eq_mul]
  rw [h_mul_pull, h_ind_eq, h_cond_eq, h_dens_Q, ENNReal.div_eq_inv_mul]
  ring

/-- For any `G ≤ H` and `G`-measurable densities `fd i` of `Q_i|_G` with respect to `P_i|_G`,
`∑ i, fd i * (Q A_i / P A_i) * P⁻[1_{A_i} | G]` is a `G`-measurable density of `Q|_G` with
respect to `P|_G` (Tasche 2022). -/
theorem withDensity_subSigma_of_cond {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {G H : MeasurableSpace Ω} (hGH : G ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A)
    {fd : Fin ℓ → Ω → ℝ≥0∞} (hfm : ∀ i, Measurable[G] (fd i))
    (hfd : ∀ i, (Q[|A i]).trim (hGH.trans h.sub_sigma) =
      ((P[|A i]).trim (hGH.trans h.sub_sigma)).withDensity (fd i)) :
    Q.trim (hGH.trans h.sub_sigma) =
      (P.trim (hGH.trans h.sub_sigma)).withDensity
        (fun ω ↦ ∑ i, fd i ω * (Q (A i) / P (A i)) *
          P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω) := by
  let hG := hGH.trans h.sub_sigma
  have : @SigmaFinite Ω G (P.trim hG) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hG)
  let f : Ω → ℝ≥0∞ :=
    fun ω ↦ ∑ i, fd i ω * (Q (A i) / P (A i)) * P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω
  have hfm_all : Measurable[G] f := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin ℓ)) fun i _ ↦ ?_
    exact ((hfm i).mul_const _).mul (measurable_condLExp G P _)
  refine @Measure.ext Ω G _ _ fun s hs ↦ ?_
  rw [@withDensity_apply Ω G (P.trim hG) f s hs, trim_measurableSet_eq hG hs,
    setLIntegral_trim hG hfm_all hs]
  have hs₀ : MeasurableSet[m₀] s := hG s hs
  have hQ_part : Q s = ∑ i : Fin ℓ, Q (s ∩ A i) := by
    have h_eq : s = ⋃ i, s ∩ A i := by rw [← Set.inter_iUnion, h.iUnion_eq_univ, Set.inter_univ]
    have h_disj : Pairwise (Disjoint on fun i ↦ s ∩ A i) :=
      fun i j hij ↦ (h.pairwise_disjoint hij).mono Set.inter_subset_right Set.inter_subset_right
    have h_meas : ∀ i, MeasurableSet[m₀] (s ∩ A i) := fun i ↦ hs₀.inter (h.measurable_class i)
    conv_lhs => rw [h_eq]
    rw [measure_iUnion h_disj h_meas, tsum_fintype]
  rw [hQ_part]
  have h_sum_int : ∫⁻ ω in s, f ω ∂P =
      ∑ i : Fin ℓ, ∫⁻ ω in s, fd i ω * (Q (A i) / P (A i)) *
        P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂P := by
    change ∫⁻ ω in s, ∑ i ∈ (Finset.univ : Finset (Fin ℓ)),
        fd i ω * (Q (A i) / P (A i)) * P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂P =
      ∑ i ∈ (Finset.univ : Finset (Fin ℓ)), ∫⁻ ω in s, fd i ω * (Q (A i) / P (A i)) *
        P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂P
    induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      have hterm : Measurable[m₀] (fun ω ↦ fd a ω * (Q (A a) / P (A a)) *
          P⁻[(A a).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω) :=
        (((hfm a).mul_const _).mul (measurable_condLExp G P _)).mono hG le_rfl
      have hrest : Measurable[m₀] (fun ω ↦ ∑ i ∈ t, fd i ω * (Q (A i) / P (A i)) *
          P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω) :=
        Finset.measurable_sum t fun i _ ↦
          (((hfm i).mul_const _).mul (measurable_condLExp G P _)).mono hG le_rfl
      simpa only [Pi.add_apply] using
        (lintegral_add_left hterm _ (μ := P.restrict s)).trans (congrArg _ ih)
  rw [h_sum_int]
  exact Finset.sum_congr rfl fun i _ ↦
    (setLIntegral_subSigma_term_eq hGH h (hfm i) (hfd i) hs).symm

/-- Posterior-ratio representation: for any `G ≤ H` and `G`-measurable
densities `fd i` of `Q_i|_G` with respect to `P_i|_G`, letting
`f = ∑ i, fd i * (Q A_i / P A_i) * P⁻[1_{A_i} | G]`, one has `0 < (f ω).toReal` `Q`-a.s. and
`Q[A_i | G] =ᵐ[Q] (fd i).toReal * ((Q A_i).toReal / (P A_i).toReal) * P[A_i | G] / f.toReal`
(Tasche 2022). -/
theorem condExp_indicator_eq_ratio_of_density {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {G H : MeasurableSpace Ω} (hGH : G ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A)
    {fd : Fin ℓ → Ω → ℝ≥0∞} (hfm : ∀ i, Measurable[G] (fd i))
    (hfd : ∀ i, (Q[|A i]).trim (hGH.trans h.sub_sigma) =
      ((P[|A i]).trim (hGH.trans h.sub_sigma)).withDensity (fd i)) :
    let f : Ω → ℝ≥0∞ :=
      fun ω ↦ ∑ i, fd i ω * (Q (A i) / P (A i)) *
        P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω
    (∀ᵐ ω ∂Q, 0 < (f ω).toReal) ∧
      ∀ i : Fin ℓ, Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[Q]
        fun ω ↦ (fd i ω).toReal * ((Q (A i)).toReal / (P (A i)).toReal) *
          P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω / (f ω).toReal := by
  intro f
  let hG := hGH.trans h.sub_sigma
  have hf_meas : Measurable[G] f := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin ℓ)) fun i _ ↦ ?_
    exact ((hfm i).mul_const _).mul (measurable_condLExp G P _)
  have hQ_dens : Q.trim hG = (P.trim hG).withDensity f :=
    withDensity_subSigma_of_cond hGH h.toIsClassificationSetting hfm hfd
  have : @SigmaFinite Ω G (P.trim hG) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hG)
  have hf_pos : ∀ᵐ ω ∂Q, 0 < f ω := by
    have h1 : ∀ᵐ ω ∂(P.trim hG).withDensity f, f ω ≠ 0 :=
      (ae_withDensity_iff (μ := P.trim hG) hf_meas).2 (Filter.Eventually.of_forall fun _ hx ↦ hx)
    rw [← hQ_dens] at h1
    exact (ae_of_ae_trim hG h1).mono fun ω h0 ↦ pos_iff_ne_zero.2 h0
  have hf_ne_top_P : ∀ᵐ ω ∂P, f ω ≠ ∞ := by
    have hrn : (Q.trim hG).rnDeriv (P.trim hG) =ᵐ[P.trim hG] f := by
      rw [hQ_dens]
      exact @Measure.rnDeriv_withDensity Ω G (P.trim hG) _ _ hf_meas
    have hrn_top : ∀ᵐ ω ∂P.trim hG, (Q.trim hG).rnDeriv (P.trim hG) ω ≠ ∞ :=
      Measure.rnDeriv_ne_top (Q.trim hG) (P.trim hG)
    refine ae_of_ae_trim hG ?_
    filter_upwards [hrn, hrn_top] with ω heq hnt
    rwa [heq] at hnt
  have hQ_ac_G : Q.trim hG ≪ P.trim hG :=
    ac_trim_of_le hGH h.sub_sigma h.ac_H
  have hf_ne_top_Q : ∀ᵐ ω ∂Q, f ω ≠ ∞ := by
    have hset : {a : Ω | ¬f a ≠ ∞} = f ⁻¹' {∞} := by ext a; simp
    have h_null_P : P.trim hG (f ⁻¹' {∞}) = 0 := by
      rw [trim_measurableSet_eq hG (hf_meas (measurableSet_singleton ∞)), ← hset]
      exact ae_iff.1 hf_ne_top_P
    have h_null_Q : Q (f ⁻¹' {∞}) = 0 := by
      rw [← trim_measurableSet_eq hG (hf_meas (measurableSet_singleton ∞))]
      exact hQ_ac_G h_null_P
    rw [ae_iff, hset]
    exact h_null_Q
  have hf_toReal_pos : ∀ᵐ ω ∂Q, 0 < (f ω).toReal := by
    filter_upwards [hf_pos, hf_ne_top_Q] with ω hpos htop
    exact ENNReal.toReal_pos hpos.ne' htop
  refine ⟨hf_toReal_pos, fun i ↦ ?_⟩
  let g_enn : Ω → ℝ≥0∞ :=
    fun ω ↦ fd i ω * (Q (A i) / P (A i)) * P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω
  have hg_enn_meas : Measurable[G] g_enn :=
    ((hfm i).mul_const _).mul (measurable_condLExp G P _)
  have hg_le_f : ∀ ω, g_enn ω ≤ f ω := by
    intro ω
    dsimp only [g_enn, f]
    exact Finset.single_le_sum (f := fun j ↦ fd j ω * (Q (A j) / P (A j)) *
      P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have h_g_ne_top_Q : ∀ᵐ ω ∂Q, g_enn ω ≠ ∞ :=
    hf_ne_top_Q.mono fun ω htop ↦ ne_top_of_le_ne_top htop (hg_le_f ω)
  have h_ind_P : P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω) := by
    have h_eq : (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal ((A i).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω
      by_cases hω : ω ∈ A i <;> simp [hω]
    rw [h_eq]
    exact condLExp_ofReal G ((integrable_const (1 : ℝ)).indicator (h.measurable_class i))
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h_ind_Q : P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω) :=
    ae_ac_transfer_of_measurable hG hQ_ac_G (measurable_condLExp G P _)
      (ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable) h_ind_P
  have hP_nonneg_P : 0 ≤ᵐ[P] P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hP_nonneg_Q : 0 ≤ᵐ[Q] P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] := by
    have h_meas_nonneg :
        MeasurableSet[G] {ω | ¬ 0 ≤ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω} :=
      ((@stronglyMeasurable_const Ω ℝ G _ 0).measurableSet_le
        (stronglyMeasurable_condExp (m := G) (μ := P))).compl
    have h_null : P.trim hG {ω | ¬ 0 ≤ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω} = 0 := by
      rw [trim_measurableSet_eq hG h_meas_nonneg]
      exact ae_iff.1 hP_nonneg_P
    have h_null_Q : Q {ω | ¬ 0 ≤ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω} = 0 := by
      rw [← trim_measurableSet_eq hG h_meas_nonneg]
      exact hQ_ac_G h_null
    exact ae_iff.2 h_null_Q
  let rhs : Ω → ℝ := fun ω ↦
    (fd i ω).toReal * ((Q (A i)).toReal / (P (A i)).toReal) *
      P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω / (f ω).toReal
  have hrhs_meas : Measurable[G] rhs :=
    (((ENNReal.measurable_toReal.comp (hfm i)).mul_const _).mul
      stronglyMeasurable_condExp.measurable).div (ENNReal.measurable_toReal.comp hf_meas)
  have hrhs_nonneg : 0 ≤ᵐ[Q] rhs := by
    filter_upwards [hP_nonneg_Q] with ω hPω
    exact div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hPω) ENNReal.toReal_nonneg
  have hc_top : Q (A i) / P (A i) ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top Q (A i)) (h.pos_source_ne_zero i)
  have hc_pos : Q (A i) / P (A i) ≠ 0 := by
    rw [ENNReal.div_eq_inv_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top P (A i))) (h.pos_target_ne_zero i)
  have hrhs_eq_enn : ∀ᵐ ω ∂Q, ENNReal.ofReal (rhs ω) = g_enn ω / f ω := by
    filter_upwards [hf_pos, hf_ne_top_Q, h_g_ne_top_Q, h_ind_Q, hP_nonneg_Q] with
        ω hfp hft hgt hind hPω
    have h_c_ofReal : ENNReal.ofReal ((Q (A i)).toReal / (P (A i)).toReal) =
        Q (A i) / P (A i) := by
      rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal hc_top]
    have h_f_ofReal : ENNReal.ofReal (f ω).toReal = f ω := ENNReal.ofReal_toReal hft
    have h_p_ofReal : ENNReal.ofReal (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω) =
        P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω := hind.symm
    by_cases hfd_top : fd i ω = ∞
    · have h_p0 : P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω = 0 := by
        by_contra hp0
        have h_eq_top : g_enn ω = ∞ := by
          dsimp only [g_enn]
          rw [hfd_top, ENNReal.top_mul hc_pos, ENNReal.top_mul hp0]
        exact hgt h_eq_top
      have h_P0 : P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω = 0 := by
        have h_o0 : ENNReal.ofReal (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω) = 0 := by
          rw [h_p_ofReal, h_p0]
        exact le_antisymm (ENNReal.ofReal_eq_zero.1 h_o0) hPω
      have h_g0 : g_enn ω = 0 := by
        dsimp only [g_enn]
        rw [h_p0, mul_zero]
      simp [rhs, hfd_top, h_P0, h_g0]
    · have h_fd_ofReal : ENNReal.ofReal (fd i ω).toReal = fd i ω := ENNReal.ofReal_toReal hfd_top
      dsimp only [rhs, g_enn]
      rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hfp.ne' hft), h_f_ofReal,
        ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, h_fd_ofReal, h_c_ofReal, h_p_ofReal]
  have hrhs_setLInt : ∀ s : Set Ω, MeasurableSet[G] s →
      ∫⁻ ω in s, ENNReal.ofReal (rhs ω) ∂Q = Q (s ∩ A i) := by
    intro s hs
    rw [lintegral_congr_ae (ae_restrict_of_ae hrhs_eq_enn)]
    have h_ratio_m : Measurable[G] (fun ω ↦ g_enn ω / f ω) := hg_enn_meas.div hf_meas
    rw [← setLIntegral_trim hG h_ratio_m hs, hQ_dens,
      @setLIntegral_withDensity_eq_lintegral_mul₀ Ω G (P.trim hG) f hf_meas.aemeasurable
        _ h_ratio_m.aemeasurable s hs]
    have h_mul_eq : (f * fun ω ↦ g_enn ω / f ω) =ᵐ[P.trim hG] g_enn := by
      have h_top_trim : ∀ᵐ ω ∂P.trim hG, f ω ≠ ∞ := by
        have hset : {a : Ω | ¬f a ≠ ∞} = f ⁻¹' {∞} := by ext a; simp
        rw [ae_iff, hset, trim_measurableSet_eq hG (hf_meas (measurableSet_singleton ∞)), ← hset]
        exact ae_iff.1 hf_ne_top_P
      filter_upwards [h_top_trim] with ω hft
      exact ENNReal.mul_div_cancel' (fun hf0 ↦ le_antisymm (hf0 ▸ hg_le_f ω) bot_le)
        (fun h ↦ absurd h hft)
    rw [lintegral_congr_ae (ae_restrict_of_ae h_mul_eq), setLIntegral_trim hG hg_enn_meas hs]
    exact setLIntegral_subSigma_term_eq hGH h.toIsClassificationSetting (hfm i) (hfd i) hs
  have hrhs_int : Integrable rhs Q := by
    refine ⟨(hrhs_meas.mono hG le_rfl).stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hrhs_nonneg]
    have hu := hrhs_setLInt Set.univ (@MeasurableSet.univ Ω G)
    rw [Measure.restrict_univ, Set.univ_inter] at hu
    rw [hu]
    exact measure_lt_top Q (A i)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG
    ((integrable_const (1 : ℝ)).indicator (h.measurable_class i))
    (fun _ _ _ ↦ hrhs_int.integrableOn) ?_
    hrhs_meas.stronglyMeasurable.aestronglyMeasurable).symm
  intro s hs _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hrhs_nonneg)
      (hrhs_meas.mono hG le_rfl).stronglyMeasurable.aestronglyMeasurable.restrict,
    hrhs_setLInt s hs, setIntegral_indicator (h.measurable_class i), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, Set.inter_comm s (A i)]

end FactorizableFormulas

end Papers.arxiv_2303_16971
