module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.MkvHistory

import Mathlib.Probability.Independence.Integration

/-!
# McKean--Vlasov Macro-Scale Recurrence and Stationary Half-Equilibrium

This module proves Proposition 3.1 (`\label{propP}`) giving the macro-scale recurrence for
$\mathbf{P}^{\mathrm{MKV}}(t)$ in `arXiv:2306.16553v1`, together with the Subsection 5.1
analytical equilibrium property (`P^{\mathrm{MKV}}(t) = 1/2` for all `t` when $\xi_n \sim
\mathrm{Bernoulli}(1/2)$, $X^0 \equiv 1$, and $c^0 = (1 - c)/2$), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».mkvPublicOpinion_succ_ae_eq`: Proposition 3.1 (`\label{propP}`)
  expressing $\mathbf{P}^{\mathrm{MKV}}(t + 1)$ in terms of `(1 - h) * P^{\mathrm{MKV}}(t) +
  h * meanInfluence(P^{\mathrm{MKV}}(t), X^0(t))`.
* `Papers.«arxiv-2306.16553».meanInfluence_half_equilibrium`,
  `Papers.«arxiv-2306.16553».mkvPublicOpinion_ae_eq_half_of_const_one`: Subsection 5.1 analytical
  equilibrium identity showing that `mkvPublicOpinion` remains constantly equal to `1 / 2` almost
  surely for every real social-influence parameter `c : ℝ`.

## Source correspondence

* Subsection 3.3, Proposition 3.1 (`\label{propP}`, lines 864--880): macro-scale recurrence
  $\mathbf{P}^{\mathrm{MKV}}(t + 1) = (1 - h)\mathbf{P}^{\mathrm{MKV}}(t) +
  h\boldsymbol{\phi}(\mathbf{P}^{\mathrm{MKV}}(t), \mathbf{X}^0(t))$.
* Subsection 5.1 (lines 1662--1664): stationary $1/2$ mean-field equilibrium for arbitrary real
  $c$ under $\xi_n \sim \mathrm{Bernoulli}(1/2)$, $X^0 \equiv 1$, and $c^0 = (1 - c)/2$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

section MkvRecurrence

private lemma indepFun_last_clock_agent_prefix {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (t : ℕ) :
    IndepFun (B t 0) (fun ω ↦ (χ 0 ω, fun s : Fin t ↦ B s.1 0 ω)) P := by
  let h_ui : unitInterval := hclocks.rateUnitInterval
  let μ₀ := P.map (χ 0)
  let m_b : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 h_ui
  let mB_succ : Measure (Fin (t + 1) → Fin 2) := Measure.pi fun _ : Fin (t + 1) ↦ m_b
  obtain ⟨hlaw, _⟩ := hasLaw_agent_clocks_prefix hiid hclocks 0 (t + 1)
  let π₁ : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) → Fin 2 := fun q ↦ q.2 (Fin.last t)
  let π₂ : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) → AgentFeatures K M₀ × (Fin t → Fin 2) :=
    fun q ↦ (q.1, fun s ↦ q.2 s.castSucc)
  have hπ₁ : Measurable π₁ := (measurable_pi_apply (Fin.last t)).comp measurable_snd
  have hπ₂ : Measurable π₂ := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s.castSucc).comp measurable_snd)
  have hind_B : IndepFun (fun b : Fin (t + 1) → Fin 2 ↦ b (Fin.last t))
      (fun b : Fin (t + 1) → Fin 2 ↦ fun s : Fin t ↦ b s.castSucc) mB_succ := by
    have hiid_pi : iIndepFun (fun i : Fin (t + 1) ↦ fun b : Fin (t + 1) → Fin 2 ↦ b i) mB_succ :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    let S₁ : Finset (Fin (t + 1)) := {Fin.last t}
    let S₂ : Finset (Fin (t + 1)) := Finset.univ.map Fin.castSuccEmb
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [Finset.mem_singleton] at hi₁
      rcases Finset.mem_map.mp hi₂ with ⟨s, _, hs⟩
      have hlt : (Fin.castSuccEmb s).1 < (Fin.last t).1 := s.isLt
      rw [hs, hi₁] at hlt
      exact lt_irrefl _ hlt
    have hfin := hiid_pi.indepFun_finset S₁ S₂ hdisj fun i ↦ measurable_pi_apply i
    exact hfin.comp (measurable_pi_apply ⟨Fin.last t, Finset.mem_singleton_self _⟩)
      (measurable_pi_iff.mpr fun s : Fin t ↦
        measurable_pi_apply ⟨s.castSucc, Finset.mem_map_of_mem Fin.castSuccEmb (Finset.mem_univ s)⟩)
  have hind_prod : IndepFun π₁ π₂ (μ₀.prod mB_succ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hπ₁.aemeasurable hπ₂.aemeasurable]
    let b_last : (Fin (t + 1) → Fin 2) → Fin 2 := fun b ↦ b (Fin.last t)
    let b_init : (Fin (t + 1) → Fin 2) → (Fin t → Fin 2) := fun b s ↦ b s.castSucc
    have hbl_m : Measurable b_last := measurable_pi_apply (Fin.last t)
    have hbi_m : Measurable b_init := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.castSucc
    have hmap_B : mB_succ.map (fun b ↦ (b_last b, b_init b)) =
        (mB_succ.map b_last).prod (mB_succ.map b_init) :=
      hind_B.map_prod_eq_prod_map_map hbl_m.aemeasurable hbi_m.aemeasurable
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply (hπ₁.prodMk hπ₂) (hA.prod hB)]
    have hsec (f : AgentFeatures K M₀) :
        mB_succ (Prod.mk f ⁻¹' ((fun q ↦ (π₁ q, π₂ q)) ⁻¹' (A ×ˢ B))) =
          mB_succ (b_last ⁻¹' A) * mB_succ (b_init ⁻¹' (Prod.mk f ⁻¹' B)) := by
      have hpre_f : Prod.mk f ⁻¹' ((fun q ↦ (π₁ q, π₂ q)) ⁻¹' (A ×ˢ B)) =
          (fun b ↦ (b_last b, b_init b)) ⁻¹' (A ×ˢ (Prod.mk f ⁻¹' B)) := rfl
      have hBf : MeasurableSet (Prod.mk f ⁻¹' B) :=
        hB.preimage (measurable_const.prodMk measurable_id)
      rw [hpre_f, ← Measure.map_apply (hbl_m.prodMk hbi_m) (hA.prod hBf), hmap_B,
        Measure.prod_prod, Measure.map_apply hbl_m hA, Measure.map_apply hbi_m hBf]
    have h_lhs : ∫⁻ f, mB_succ (Prod.mk f ⁻¹' ((fun q ↦ (π₁ q, π₂ q)) ⁻¹' (A ×ˢ B))) ∂μ₀ =
        mB_succ (b_last ⁻¹' A) * ((μ₀.prod mB_succ).map π₂ B) := by
      simp_rw [hsec]
      rw [lintegral_const_mul' _ _ (measure_ne_top mB_succ _)]
      congr 1
      rw [Measure.map_apply hπ₂ hB, Measure.prod_apply (hπ₂ hB)]
      rfl
    rw [Measure.prod_apply ((hπ₁.prodMk hπ₂) (hA.prod hB)), h_lhs,
      Measure.prod_prod, Measure.map_apply hπ₁ hA]
    congr 1
    have hπ₁_pre : π₁ ⁻¹' A = Set.univ ×ˢ (b_last ⁻¹' A) := by
      ext q; simp [π₁, b_last]
    rw [hπ₁_pre, Measure.prod_prod, measure_univ, one_mul]
  let U : Ω → AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) :=
    fun ω ↦ (χ 0 ω, fun s : Fin (t + 1) ↦ B s.1 0 ω)
  have hU_m : Measurable U :=
    (hiid.1 0).prodMk (measurable_pi_iff.mpr fun s : Fin (t + 1) ↦ hclocks.2.1 s.1 0)
  have hpair_t_m : Measurable fun ω ↦ (χ 0 ω, fun s : Fin t ↦ B s.1 0 ω) :=
    (hiid.1 0).prodMk (measurable_pi_iff.mpr fun s : Fin t ↦ hclocks.2.1 s.1 0)
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (hclocks.2.1 t 0).aemeasurable hpair_t_m.aemeasurable).mpr ?_
  have hc12 : (fun ω ↦ (B t 0 ω, (χ 0 ω, fun s : Fin t ↦ B s.1 0 ω))) =
      (fun q ↦ (π₁ q, π₂ q)) ∘ U := rfl
  have hc1 : B t 0 = π₁ ∘ U := rfl
  have hc2 : (fun ω ↦ (χ 0 ω, fun s : Fin t ↦ B s.1 0 ω)) = π₂ ∘ U := rfl
  rw [hc12, hc1, hc2, ← Measure.map_map (hπ₁.prodMk hπ₂) hU_m, ← Measure.map_map hπ₁ hU_m,
    ← Measure.map_map hπ₂ hU_m, hlaw.map_eq]
  exact hind_prod.map_prod_eq_prod_map_map hπ₁.aemeasurable hπ₂.aemeasurable

/-- **Proposition 3.1** (`\label{propP}`): the McKean--Vlasov public opinion process satisfies the
macro-scale recurrence
$\mathbf{P}^{\mathrm{MKV}}(t + 1) = (1 - h)\mathbf{P}^{\mathrm{MKV}}(t) +
h\boldsymbol{\phi}(\mathbf{P}^{\mathrm{MKV}}(t), \mathbf{X}^0(t))$ almost surely for every
$t \in \mathbb{N}$. -/
theorem mkvPublicOpinion_succ_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (t : ℕ) :
    ∀ᵐ ω ∂P, ∀ k : Fin K,
      mkvPublicOpinion P c χ X0 B (t + 1) ω k =
        (1 - h) * mkvPublicOpinion P c χ X0 B t ω k +
          h * meanInfluence P c (χ 0) (mkvPublicOpinion P c χ X0 B t ω) (X0 t ω) k := by
  let h_ui : unitInterval := hclocks.rateUnitInterval
  obtain ⟨_, hind_t⟩ := hasLaw_agent_clocks_prefix hiid hclocks 0 t
  obtain ⟨_, hind_succ⟩ := hasLaw_agent_clocks_prefix hiid hclocks 0 (t + 1)
  have hind_Blast := indepFun_last_clock_agent_prefix hiid hclocks t
  have hind_B_χ0 : IndepFun (B t 0) (χ 0) P :=
    hind_Blast.comp measurable_id measurable_fst
  have hall : ∀ k : Fin K, ∀ᵐ ω ∂P,
      mkvPublicOpinion P c χ X0 B (t + 1) ω k =
        (1 - h) * mkvPublicOpinion P c χ X0 B t ω k +
          h * meanInfluence P c (χ 0) (mkvPublicOpinion P c χ X0 B t ω) (X0 t ω) k := by
    intro k
    let μ₀ := P.map (χ 0)
    let g_succ : (AgentFeatures K M₀ × (Fin (t + 1) → Fin 2)) →
        (Fin (t + 2) → Fin M₀ → Fin 2) → ℝ :=
      fun fb w ↦ if fb.1.community = k then
        opinionVal (mkvDetOpinion c μ₀ h_ui (t + 1)
          (fb.1, fun s : Fin (t + 1) ↦ (fb.2 s, w s.castSucc)))
      else 0
    have hg_succ : Measurable (Function.uncurry g_succ) :=
      measurable_mkvDetIndicator c μ₀ h_ui (t + 1) k
    have hU_succ_m : Measurable fun ω ↦ (χ 0 ω, fun s : Fin (t + 1) ↦ B s.1 0 ω) :=
      (hiid.1 0).prodMk (measurable_pi_iff.mpr fun s : Fin (t + 1) ↦ hclocks.2.1 s.1 0)
    have hcond_succ := condExp_influencerFiltration_ae_eq (P := P) hU_succ_m hiid.2.1 hind_succ
      (t + 1) g_succ hg_succ (C := 1) (fun fb w ↦ by
        simp only [g_succ]; split_ifs
        · rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
        · norm_num)
    have hae_succ : (fun ω' ↦ if (χ 0 ω').community = k
        then opinionVal (mkvOpinion P c χ X0 B (t + 1) 0 ω') else 0) =ᵐ[P]
        (fun ω' ↦ g_succ (χ 0 ω', fun s : Fin (t + 1) ↦ B s.1 0 ω')
          (fun s : Fin (t + 2) ↦ X0 s.1 ω')) := by
      filter_upwards [mkvOpinion_ae_eq_mkvDetOpinion c hiid hclocks (t + 1) 0] with ω' hω'
      simp [g_succ, μ₀, h_ui, hω', Fin.val_castSucc]
    let g_t : (AgentFeatures K M₀ × (Fin t → Fin 2)) → (Fin (t + 1) → Fin M₀ → Fin 2) → ℝ :=
      fun fb w ↦ if fb.1.community = k then
        opinionVal (mkvDetOpinion c μ₀ h_ui t (fb.1, fun s : Fin t ↦ (fb.2 s, w s.castSucc)))
      else 0
    have hg_t : Measurable (Function.uncurry g_t) :=
      measurable_mkvDetIndicator c μ₀ h_ui t k
    have hU_t_m : Measurable fun ω ↦ (χ 0 ω, fun s : Fin t ↦ B s.1 0 ω) :=
      (hiid.1 0).prodMk (measurable_pi_iff.mpr fun s : Fin t ↦ hclocks.2.1 s.1 0)
    have hcond_t := condExp_influencerFiltration_ae_eq (P := P) hU_t_m hiid.2.1 hind_t
      t g_t hg_t (C := 1) (fun fb w ↦ by
        simp only [g_t]; split_ifs
        · rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
        · norm_num)
    have hae_t : (fun ω' ↦ if (χ 0 ω').community = k
        then opinionVal (mkvOpinion P c χ X0 B t 0 ω') else 0) =ᵐ[P]
        (fun ω' ↦ g_t (χ 0 ω', fun s : Fin t ↦ B s.1 0 ω')
          (fun s : Fin (t + 1) ↦ X0 s.1 ω')) := by
      filter_upwards [mkvOpinion_ae_eq_mkvDetOpinion c hiid hclocks t 0] with ω' hω'
      simp [g_t, μ₀, h_ui, hω', Fin.val_castSucc]
    filter_upwards [condExp_congr_ae hae_succ, hcond_succ,
      condExp_congr_ae hae_t, hcond_t,
      mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks t] with ω hs1 hs2 ht1 ht2 hPt_det
    rw [mkvPublicOpinion_def, hs1, hs2, mkvPublicOpinion_def, ht1, ht2]
    let p_t : Fin K → ℝ := mkvDetPublicOpinion c μ₀ h_ui t (fun s : Fin t ↦ X0 s.1 ω)
    have hp_eq : mkvPublicOpinion P c χ X0 B t ω = p_t := hPt_det
    rw [hp_eq]
    let Y : Ω → ℝ := fun ω' ↦ g_t (χ 0 ω', fun s : Fin t ↦ B s.1 0 ω')
      (fun s : Fin (t + 1) ↦ X0 s.1 ω)
    let Z : Ω → ℝ := fun ω' ↦
      if opinionScore c (χ 0 ω') p_t (X0 t ω) > (χ 0 ω').threshold ∧ (χ 0 ω').community = k
      then 1 else 0
    have hsplit_pt (ω' : Ω) :
        g_succ (χ 0 ω', fun s : Fin (t + 1) ↦ B s.1 0 ω') (fun s : Fin (t + 2) ↦ X0 s.1 ω) =
          (1 - opinionVal (B t 0 ω')) * Y ω' + opinionVal (B t 0 ω') * Z ω' := by
      simp only [g_succ, mkvDetOpinion_succ, Fin.val_last, Fin.val_castSucc, Y, Z, g_t, p_t]
      rcases fin2_eq_zero_or_one (B t 0 ω') with hb0 | hb1
      · simp [hb0]
      · simp only [hb1, ite_true, opinionVal_one, sub_self, zero_mul, zero_add, one_mul]
        by_cases hk : (χ 0 ω').community = k <;>
          by_cases hsc : opinionScore c (χ 0 ω')
            (mkvDetPublicOpinion c μ₀ h_ui t fun s : Fin t ↦ X0 s.1 ω) (X0 t ω) >
            (χ 0 ω').threshold <;>
          simp [hk, hsc]
    simp_rw [hsplit_pt]
    have hB1_m : Measurable fun b : Fin 2 ↦ 1 - opinionVal b :=
      measurable_const.sub measurable_opinionVal
    have hYt_m : Measurable fun fb : AgentFeatures K M₀ × (Fin t → Fin 2) ↦
        g_t fb (fun s : Fin (t + 1) ↦ X0 s.1 ω) :=
      hg_t.comp (measurable_id.prodMk (measurable_const (a := fun s : Fin (t + 1) ↦ X0 s.1 ω)))
    have hZt_m : Measurable fun f : AgentFeatures K M₀ ↦
        if opinionScore c f p_t (X0 t ω) > f.threshold ∧ f.community = k then (1 : ℝ) else 0 :=
      measurable_const.ite
        ((measurableSet_lt AgentFeatures.measurable_threshold
          (measurable_opinionScore c measurable_id measurable_const measurable_const)).inter
          (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const))
        measurable_const
    have hTerm1_int : Integrable (fun ω' ↦ (1 - opinionVal (B t 0 ω')) * Y ω') P := by
      refine Integrable.of_bound
        (((hB1_m.comp (hclocks.2.1 t 0)).mul (hYt_m.comp hU_t_m)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |1 - opinionVal (B t 0 ω')| ≤ 1 := by
        rcases fin2_eq_zero_or_one (B t 0 ω') with hb | hb <;> simp [hb]
      have h2 : |Y ω'| ≤ 1 := by
        simp only [Y, g_t]; split_ifs
        · rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
        · norm_num
      nlinarith [abs_nonneg (Y ω')]
    have hTerm2_int : Integrable (fun ω' ↦ opinionVal (B t 0 ω') * Z ω') P := by
      refine Integrable.of_bound
        (((measurable_opinionVal.comp (hclocks.2.1 t 0)).mul
          (hZt_m.comp (hiid.1 0))).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |opinionVal (B t 0 ω')| ≤ 1 := by
        rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
      have h2 : |Z ω'| ≤ 1 := by simp only [Z]; split_ifs <;> norm_num
      nlinarith [abs_nonneg (Z ω')]
    rw [integral_add hTerm1_int hTerm2_int]
    have hfac1 : ∫ ω', (1 - opinionVal (B t 0 ω')) * Y ω' ∂P =
        (∫ ω', (1 - opinionVal (B t 0 ω')) ∂P) * ∫ ω', Y ω' ∂P := by
      simpa [Function.comp_def, Y] using
        (hind_Blast.comp hB1_m hYt_m).integral_mul_eq_mul_integral
          (hB1_m.comp (hclocks.2.1 t 0)).aestronglyMeasurable
          (hYt_m.comp hU_t_m).aestronglyMeasurable
    have hfac2 : ∫ ω', opinionVal (B t 0 ω') * Z ω' ∂P =
        (∫ ω', opinionVal (B t 0 ω') ∂P) * ∫ ω', Z ω' ∂P := by
      simpa [Function.comp_def, Z] using
        (hind_B_χ0.comp measurable_opinionVal hZt_m).integral_mul_eq_mul_integral
          (measurable_opinionVal.comp (hclocks.2.1 t 0)).aestronglyMeasurable
          (hZt_m.comp (hiid.1 0)).aestronglyMeasurable
    have hint_B : ∫ ω', opinionVal (B t 0 ω') ∂P = h := by
      have hind_B1 : (fun ω' ↦ opinionVal (B t 0 ω')) =
          {ω' | B t 0 ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'; rcases fin2_eq_zero_or_one (B t 0 ω') with hb | hb <;> simp [Set.indicator, hb]
      rw [hind_B1,
        integral_indicator_const _ (measurableSet_eq_fun (hclocks.2.1 t 0) measurable_const),
        smul_eq_mul, mul_one, hclocks.2.2.2.1 t 0]
    have hint_1B : ∫ ω', (1 - opinionVal (B t 0 ω')) ∂P = 1 - h := by
      have hB_int : Integrable (fun ω' ↦ opinionVal (B t 0 ω')) P :=
        Integrable.of_bound (measurable_opinionVal.comp (hclocks.2.1 t 0)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _)
      rw [integral_sub (integrable_const 1) hB_int, integral_const, probReal_univ, smul_eq_mul,
        mul_one, hint_B]
    have hint_Z : ∫ ω', Z ω' ∂P = meanInfluence P c (χ 0) p_t (X0 t ω) k := by
      let A : Set Ω := {ω' | opinionScore c (χ 0 ω') p_t (X0 t ω) > (χ 0 ω').threshold ∧
        (χ 0 ω').community = k}
      have hAm : MeasurableSet A :=
        (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hiid.1 0))
          (measurable_opinionScore c (hiid.1 0) measurable_const measurable_const)).inter
          (measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hiid.1 0))
            measurable_const)
      have hZ_ind : Z = A.indicator (fun _ ↦ (1 : ℝ)) := by ext ω'; simp [Z, A, Set.indicator]
      rw [hZ_ind, integral_indicator_const _ hAm, smul_eq_mul, mul_one, meanInfluence_def]
    rw [hfac1, hfac2, hint_1B, hint_B, hint_Z]
  filter_upwards [ae_all_iff.mpr hall] with ω hω k
  exact hω k

/-- Subsection 5.1 equilibrium calculation: in the single-community ($K = 1$), single-influencer
($M_0 = 1$) model with uniform `[0, 1]` thresholds and deterministic influencer weight
$c^0 = (1 - c)/2$ (for any real $c \in \mathbb{R}$, including $c > 1$), at $p = 1/2$ and
$x^0 = 1$ the score equals $c \cdot (1/2) + (1 - c)/2 = 1/2$, so `meanInfluence` equals `1 / 2`. -/
theorem meanInfluence_half_equilibrium {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : ℝ)
    {f₀ : Ω → AgentFeatures 1 1}
    (hc0 : ∀ᵐ ω ∂P, (f₀ ω).influencerWeight 0 = (1 - c) / 2)
    (hs : HasLaw (fun ω ↦ (f₀ ω).threshold) (TauCeti.Probability.uniformMeasure 0 1) P) :
    meanInfluence P (Matrix.of fun _ _ ↦ c) f₀ (fun _ ↦ 1 / 2) (fun _ ↦ 1) 0 = 1 / 2 := by
  have hae : ({ω | opinionScore (Matrix.of fun _ _ ↦ c) (f₀ ω) (fun _ ↦ 1 / 2) (fun _ ↦ 1) >
        (f₀ ω).threshold ∧ (f₀ ω).community = 0} : Set Ω) =ᵐ[P]
      {ω | (f₀ ω).threshold < 1 / 2} := by
    filter_upwards [hc0] with ω hwt
    have hκ : (f₀ ω).community = 0 := Subsingleton.elim _ _
    simp only [hκ, and_true, opinionScore_def, Fin.sum_univ_one, Matrix.of_apply,
      opinionVal_one, mul_one, hwt, gt_iff_lt]
    have hlin : c * (1 / 2 : ℝ) + (1 - c) / 2 = 1 / 2 := by ring
    rw [hlin]
  rw [meanInfluence_def, measureReal_congr hae, hs.measureReal_eq measurableSet_Iio,
    measureReal_def, show ({x : ℝ | x < 1 / 2} : Set ℝ) = Set.Iio (1 / 2) from rfl,
    TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  simp

/-- Subsection 5.1 stationary $1/2$ trajectory: when $\mathbb{P}(\xi_0 = 1) = 1/2$,
$X^0(t) = 1$ almost surely for all $t$, $c^0 = (1 - c)/2$ a.s., and thresholds follow
$\mathrm{Uniform}[0, 1]$, `mkvPublicOpinion` equals `1 / 2` almost surely for every $t \in
\mathbb{N}$ and every real $c \in \mathbb{R}$. -/
theorem mkvPublicOpinion_ae_eq_half_of_const_one {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 1 / 2)
    (hX0_one : ∀ t, ∀ᵐ ω ∂P, X0 t ω = fun _ ↦ 1)
    (hc0 : ∀ᵐ ω ∂P, (χ 0 ω).influencerWeight 0 = (1 - c) / 2)
    (hs : HasLaw (fun ω ↦ (χ 0 ω).threshold) (TauCeti.Probability.uniformMeasure 0 1) P)
    (t : ℕ) :
    ∀ᵐ ω ∂P, mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) χ X0 B t ω = fun _ ↦ 1 / 2 := by
  induction t with
  | zero =>
      filter_upwards [mkvPublicOpinion_zero_ae_eq (Matrix.of fun _ _ ↦ c) hiid hclocks] with ω hω
      ext k; rw [Subsingleton.elim k 0, hω 0]
      have hset : ({ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = 0} : Set Ω) =
          {ω' | (χ 0 ω').initOpinion = 1} := by
        ext ω'; simp [Subsingleton.elim (χ 0 ω').community 0]
      rw [hset, hinit]
  | succ t ih =>
      filter_upwards [ih, mkvPublicOpinion_succ_ae_eq (Matrix.of fun _ _ ↦ c) hiid hclocks t,
        hX0_one t] with ω hih hrec hx0
      ext k; rw [Subsingleton.elim k 0, hrec 0, hih, hx0,
        meanInfluence_half_equilibrium c hc0 hs]
      ring

end MkvRecurrence

end Papers.arxiv_2306_16553
