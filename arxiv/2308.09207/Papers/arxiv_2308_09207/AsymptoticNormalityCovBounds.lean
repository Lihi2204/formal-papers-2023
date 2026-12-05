module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.AsymptoticNormalityCore

/-!
# Foldwise Quadratic Nuisance Remainder Bounds (`thm:clt`)

Uniform `o_𝒫(1)` convergence of the three cross-fitted foldwise quadratic error sums
`\tilde a^{(n,k)}_l`, `\tilde b_f^{(n,k)}_l`, and `\tilde b_\rho^{(n,k)}_l` used in proving
consistency of the plug-in covariance estimator `\hat\Sigma^{(n)}` in Theorem 2
of Harvey Klyne and Rajen D. Shah, *Average partial effect estimation using double machine
learning* (`main_aos.tex`, Appendix A).
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

private lemma measurable_finset_sup_ennreal {α β : Type*} [MeasurableSpace α]
    (s : Finset β) {f : β → α → ℝ≥0∞} (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun a ↦ s.sup (fun b ↦ f b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert b s' hb ih =>
      have heq : (fun a ↦ (insert b s').sup (fun c ↦ f c a)) =
          fun a ↦ max (f b a) (s'.sup (fun c ↦ f c a)) := by
        ext a; simp [Finset.sup_insert]
      rw [heq]
      exact (hf b (Finset.mem_insert_self b s')).sup
        (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma markov_infold_sq_tail_le {Ω ι_obs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι_obs] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {obs : ℕ → Ω → ι_obs} (hobs : ∀ i, Measurable (obs i))
    (hIdent : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    (S : Finset ℕ) (n : ℕ) (hn : S.card ≤ n) {g : ι_obs → ℝ}
    (hg_aem : AEMeasurable g (μ.map (obs 0))) (hg_nn : ∀ x, 0 ≤ g x)
    {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hle : ∫⁻ x, ENNReal.ofReal (g x) ∂(μ.map (obs 0)) ≤ ENNReal.ofReal M) :
    (μ.map (fun ω (i : ↥S) ↦ obs i.1 ω)).real
        {v | R * M < (n : ℝ)⁻¹ * ∑ i : ↥S, g (v i)} ≤ R⁻¹ := by
  let V : Ω → (↥S → ι_obs) := fun ω i ↦ obs i.1 ω
  have hV : Measurable V := Measurable.of_eval fun i ↦ hobs i.1
  let PV : Measure (↥S → ι_obs) := μ.map V
  have hPV_prob : IsProbabilityMeasure PV :=
    ⟨by rw [Measure.map_apply hV .univ, Set.preimage_univ, measure_univ]⟩
  let sumG : (↥S → ι_obs) → ℝ := fun v ↦ (n : ℝ)⁻¹ * ∑ i : ↥S, g (v i)
  have hsumG_aem : AEMeasurable sumG PV :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      aemeasurable_eval_infold hobs hIdent S i hg_aem).const_mul _
  have hsub : {v | R * M < sumG v} ⊆ {v | ENNReal.ofReal (R * M) ≤ ENNReal.ofReal (sumG v)} :=
    fun v hv ↦ ENNReal.ofReal_le_ofReal (le_of_lt hv)
  have hmarkov := mul_meas_ge_le_lintegral₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hsumG_aem) (ENNReal.ofReal (R * M))
  have hlint := lintegral_sum_infold_nonneg_le hobs hIdent S hg_aem hg_nn n hn
  have hle_enn : ENNReal.ofReal (R * M) * PV {v | R * M < sumG v} ≤ ENNReal.ofReal M :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans (hlint.trans hle))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hR.le hM.le),
    ENNReal.toReal_ofReal hM.le] at hreal
  change R * M * PV.real {v | R * M < sumG v} ≤ M at hreal
  have hRM : 0 < R * M := mul_pos hR hM
  calc PV.real {v | R * M < sumG v}
      ≤ M / (R * M) := (le_div_iff₀' hRM).mpr hreal
    _ = R⁻¹ := by field_simp [hR.ne', hM.ne']

private lemma card_fold_le_cov {K : ℕ} {I : ℕ → Fin K → Finset ℕ}
    (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n) (k : Fin K) (n : ℕ) :
    (I n k).card ≤ n := by
  have hsub : I n k ⊆ Finset.range n := by
    rw [← hI_cover n]; exact Finset.subset_biUnion_of_mem (I n) (Finset.mem_univ k)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)

private lemma condScore_aemeasurable_snd_cov {Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure Ω} {P_Z : Measure 𝒵} [SFinite P_Z]
    {obs0 : Ω → ℝ × EuclideanSpace ℝ ι × 𝒵} {p_P : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (j' : ι)
    (hXZ : (P.map obs0).map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p_P xz.1 xz.2)))
    (hp_aem : AEMeasurable (Function.uncurry p_P) (volume.prod P_Z))
    (hp_cond : ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P (coordUpdate x j' t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P x z) :
    AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condScore p_P xz.1 xz.2 j')
      ((P.map obs0).map Prod.snd) := by
  rw [hXZ]
  exact (aemeasurable_condScore j' hp_aem hp_cond).mono_ac (withDensity_absolutelyContinuous _ _)

private lemma fP_aemeasurable_snd_cov {Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure Ω} {P_Z : Measure 𝒵}
    {obs0 : Ω → ℝ × EuclideanSpace ℝ ι × 𝒵} {p_P f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hXZ : (P.map obs0).map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p_P xz.1 xz.2)))
    (hfP_aem : AEMeasurable (Function.uncurry f_P) (volume.prod P_Z)) :
    AEMeasurable (Function.uncurry f_P) ((P.map obs0).map Prod.snd) := by
  rw [hXZ]; exact hfP_aem.mono_ac (withDensity_absolutelyContinuous _ _)

private lemma ape_cov_fold_a_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    {Δ : κ → ℕ → Fin K → Type*} [∀ p n k, MeasurableSpace (Δ p n k)]
    {D : ∀ p n k, Ω → Δ p n k} (hD_meas : ∀ p n k, Measurable (D p n k))
    (hD_indep : ∀ p n k, IndepFun (D p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p))
    (fHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hfHat_aem : ∀ p n k, AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hrhoHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (k : Fin K)
    (hA_prod : IsLittleOUniformENNReal P
      (fun p n ω ↦ (n : ℝ≥0∞) *
        apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω)) *
        apeErrorA_rho ((P p).map (obs p 0)) (condScore (p_P p))
          (rhoHatModel p n k (D p n k ω))))
    (l : ι) :
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 l) ^ 2 *
      (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
        fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2) := by
  classical
  have hI_le (n : ℕ) := card_fold_le_cov hI_cover k n
  have hρ_aem (p : κ) (j' : ι) :=
    condScore_aemeasurable_snd_cov j' (hXZ p) (hp_aem p) (hp_cond p j')
  have hfP_map (p : κ) := fP_aemeasurable_snd_cov (p_P := p_P p) (hXZ p) (hfP_aem p)
  rw [isLittleOUniformENNReal_iff] at hA_prod
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let R : ℝ := 4 / δ
  let η : ℝ := Real.sqrt ε / R
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hA_prod (η ^ 2) (sq_pos_of_pos hη_pos) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩; let P_obs := (P p).map (obs p 0)
  let P_XZ := P_obs.map Prod.snd; let P_D := (P p).map (D p n k)
  let V : Ω → (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω i ↦ obs p i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas p i.1
  let PV : Measure (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := (P p).map V
  have hPV_prob : IsProbabilityMeasure PV :=
    ⟨by rw [Measure.map_apply hV_meas .univ, Set.preimage_univ, measure_univ]⟩
  let g_f : Δ p n k → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d xz ↦
    (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2) ^ 2
  let g_r : Δ p n k → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d xz ↦
    (condScore (p_P p) xz.1 xz.2 l - rhoHatModel p n k d xz.1 xz.2 l) ^ 2
  let F : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ := fun dv ↦
    (n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_r dv.1 (dv.2 i).2 * g_f dv.1 (dv.2 i).2
  have hF_eq (ω : Ω) : F (D p n k ω, V ω) = (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 l) ^ 2 *
      (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
        fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 := by
    dsimp only [F, g_r, g_f, V]; rw [← Finset.sum_coe_sort (I n k)]
  simp only [Real.norm_eq_abs, ← hF_eq]
  have hgf_prod : AEMeasurable (Function.uncurry g_f) (P_D.prod P_XZ) :=
    (((hfP_map p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hfHat_aem p n k)).pow_const 2
  have hgr_prod (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        (condScore (p_P p) p'.2.1 p'.2.2 j' - rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j') ^ 2)
      (P_D.prod P_XZ) :=
    (((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hrhoHat_aem p n k j')).pow_const 2
  have hgrl_prod : AEMeasurable (Function.uncurry g_r) (P_D.prod P_XZ) := hgr_prod l
  have hF_aem : AEMeasurable F (P_D.prod PV) := by
    have hcoord (i : ↥(I n k)) : AEMeasurable
        (fun dv : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          g_r dv.1 (dv.2 i).2 * g_f dv.1 (dv.2 i).2) (P_D.prod PV) :=
      (aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
        measurable_snd (I n k) i hgrl_prod).mul
        (aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
          measurable_snd (I n k) i hgf_prod)
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
  let F_m := hF_aem.mk F
  have hF_m_meas : Measurable F_m := hF_aem.measurable_mk
  obtain ⟨fHat_m, N_fHat, hfm_meas, hNfHat_meas, hNfHat_zero, hfHat_slice⟩ :=
    exists_measurable_slice_null_set (hfHat_aem p n k)
  choose rHat_m N_rHat hrm_meas hNrHat_meas hNrHat_zero hrHat_slice using fun j' : ι ↦
    exists_measurable_slice_null_set (hrhoHat_aem p n k j')
  let N_rHatAll : Set (Δ p n k) := ⋃ j' : ι, N_rHat j'
  have hNrHatAll_meas : MeasurableSet N_rHatAll := MeasurableSet.iUnion hNrHat_meas
  have hNrHatAll_zero : P_D N_rHatAll = 0 := measure_iUnion_null hNrHat_zero
  have hAf_ver : ∃ (L_f : Δ p n k → ℝ≥0∞) (N_f : Set (Δ p n k)),
      Measurable L_f ∧ MeasurableSet N_f ∧ P_D N_f = 0 ∧
      ∀ d ∉ N_f, apeErrorA_f P_obs (f_P p) (fHatModel p n k d) = L_f d := by
    obtain ⟨L_f, N_f0, hLf, hNf0, hNf0_zero, hEq⟩ := exists_measurable_lintegral_version
      (g := fun (d : Δ p n k) (xz : EuclideanSpace ℝ ι × 𝒵) ↦
        (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2) ^ 2) hgf_prod
    refine ⟨L_f, N_f0 ∪ N_fHat, hLf, hNf0.union hNfHat_meas,
      measure_union_null hNf0_zero hNfHat_zero, fun d hd ↦ ?_⟩
    have hd_N0 : d ∉ N_f0 := fun h ↦ hd (Or.inl h)
    have hd_NfHat : d ∉ N_fHat := fun h ↦ hd (Or.inr h)
    have hfHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ fHatModel p n k d xz.1 xz.2) P_XZ :=
      (hfm_meas.comp measurable_prodMk_left).aemeasurable.congr (hfHat_slice d hd_NfHat).symm
    rw [apeErrorA_f_def, ← hEq d hd_N0]
    exact (lintegral_map'
      (f := fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal ((f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2) ^ 2))
      (ENNReal.measurable_ofReal.comp_aemeasurable (((hfP_map p).sub hfHat_d).pow_const 2))
      measurable_snd.aemeasurable).symm
  have hArho_ver : ∃ (L_ρ : Δ p n k → ℝ≥0∞) (N_ρ : Set (Δ p n k)),
      Measurable L_ρ ∧ MeasurableSet N_ρ ∧ P_D N_ρ = 0 ∧
      ∀ d ∉ N_ρ, apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k d) = L_ρ d := by
    choose L_j N_j hLj hNj hNj0 hEqj using fun j' : ι ↦
      exists_measurable_lintegral_version
        (g := fun (d : Δ p n k) (xz : EuclideanSpace ℝ ι × 𝒵) ↦
          (condScore (p_P p) xz.1 xz.2 j' - rhoHatModel p n k d xz.1 xz.2 j') ^ 2)
        (hgr_prod j')
    refine ⟨fun d ↦ Finset.univ.sup fun j' ↦ L_j j' d, (⋃ j' : ι, N_j j') ∪ N_rHatAll,
      measurable_finset_sup_ennreal Finset.univ fun j' _ ↦ hLj j',
      (MeasurableSet.iUnion hNj).union hNrHatAll_meas,
      measure_union_null (measure_iUnion_null hNj0) hNrHatAll_zero, fun d hd ↦ ?_⟩
    rw [apeErrorA_rho_def]
    refine Finset.sup_congr rfl fun j' _ ↦ ?_
    have hnot : d ∉ N_j j' := fun h ↦ hd (Or.inl (Set.mem_iUnion.mpr ⟨j', h⟩))
    have hnot_r : d ∉ N_rHat j' := fun h ↦ hd (Or.inr (Set.mem_iUnion.mpr ⟨j', h⟩))
    have hrHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ rhoHatModel p n k d xz.1 xz.2 j') P_XZ :=
      ((hrm_meas j').comp measurable_prodMk_left).aemeasurable.congr
        (hrHat_slice j' d hnot_r).symm
    rw [← hEqj j' d hnot]
    exact (lintegral_map'
      (f := fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal ((condScore (p_P p) xz.1 xz.2 j' -
          rhoHatModel p n k d xz.1 xz.2 j') ^ 2))
      (ENNReal.measurable_ofReal.comp_aemeasurable (((hρ_aem p j').sub hrHat_d).pow_const 2))
      measurable_snd.aemeasurable).symm
  obtain ⟨L_f, N_f, hLf_meas, hNf_meas, hNf_zero, hLf_eq⟩ := hAf_ver
  obtain ⟨L_ρ, N_ρ, hLρ_meas, hNρ_meas, hNρ_zero, hLρ_eq⟩ := hArho_ver
  have hae_F_slice : ∀ᵐ d ∂P_D, (fun v ↦ F (d, v)) =ᵐ[PV] fun v ↦ F_m (d, v) :=
    Measure.ae_ae_of_ae_prod hF_aem.ae_eq_mk
  obtain ⟨N_Fsl, hsub_Fsl, hNFsl_meas, hNFsl_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hae_F_slice)
  have hF_slice (d : Δ p n k) (hd : d ∉ N_Fsl) :
      (fun v ↦ F (d, v)) =ᵐ[PV] fun v ↦ F_m (d, v) := by
    by_contra hnot; exact hd (hsub_Fsl hnot)
  let N_all : Set (Δ p n k) := N_f ∪ N_ρ ∪ N_Fsl ∪ N_fHat ∪ N_rHatAll
  have hNall_meas : MeasurableSet N_all :=
    (((hNf_meas.union hNρ_meas).union hNFsl_meas).union hNfHat_meas).union hNrHatAll_meas
  have hNall_zero : P_D N_all = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_union_null hNf_zero hNρ_zero) hNFsl_zero) hNfHat_zero) hNrHatAll_zero
  let G : Set (Δ p n k) :=
    {d | (n : ℝ≥0∞) * L_f d * L_ρ d ≤ ENNReal.ofReal (η ^ 2)} \ N_all
  have hG_meas : MeasurableSet G :=
    (measurableSet_le ((measurable_const.mul hLf_meas).mul hLρ_meas) measurable_const).diff
      hNall_meas
  let E_m : Set (Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵)) := {dv | ε < |F_m dv|}
  have hEm_meas : MeasurableSet E_m :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hF_m_meas)
  have hG_bound (d : Δ p n k) (hd : d ∈ G) : PV.real {v | (d, v) ∈ E_m} ≤ δ / 2 := by
    rcases hd with ⟨hd_le, hd_N⟩
    have hd_Nf : d ∉ N_f := fun h ↦ hd_N (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hd_Nρ : d ∉ N_ρ := fun h ↦ hd_N (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hd_NFsl : d ∉ N_Fsl := fun h ↦ hd_N (Or.inl (Or.inl (Or.inr h)))
    have hd_NfHat : d ∉ N_fHat := fun h ↦ hd_N (Or.inl (Or.inr h))
    have hd_NrHatAll : d ∉ N_rHatAll := fun h ↦ hd_N (Or.inr h)
    have hslice_eq : {v | (d, v) ∈ E_m} =ᵐ[PV] {v | ε < |F (d, v)|} := by
      filter_upwards [hF_slice d hd_NFsl] with v hv
      change (ε < |F_m (d, v)|) ↔ (ε < |F (d, v)|)
      rw [hv]
    rw [measureReal_congr hslice_eq]
    by_cases hn0 : n = 0
    · subst hn0
      have hI0 : I 0 k = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hI_le 0))
      have hempty : {v | ε < |F (d, v)|} = ∅ := by
        ext v; simp [F, not_lt.mpr hε.le]
      rw [hempty, measureReal_empty]; linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hfHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ fHatModel p n k d xz.1 xz.2) P_XZ :=
      (hfm_meas.comp measurable_prodMk_left).aemeasurable.congr (hfHat_slice d hd_NfHat).symm
    have hrHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ rhoHatModel p n k d xz.1 xz.2 l) P_XZ :=
      ((hrm_meas l).comp measurable_prodMk_left).aemeasurable.congr
        (hrHat_slice l d (fun h ↦ hd_NrHatAll (Set.mem_iUnion.mpr ⟨l, h⟩))).symm
    have hgf_d_aem : AEMeasurable (fun xz ↦ g_f d xz) P_XZ :=
      ((hfP_map p).sub hfHat_d).pow_const 2
    have hgr_d_aem : AEMeasurable (fun xz ↦ g_r d xz) P_XZ :=
      ((hρ_aem p l).sub hrHat_d).pow_const 2
    have hgf_d_obs : AEMeasurable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ g_f d yxz.2) P_obs :=
      hgf_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have hgr_d_obs : AEMeasurable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ g_r d yxz.2) P_obs :=
      hgr_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have hqmp_infold (i : ↥(I n k)) :
        QuasiMeasurePreserving (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ v i) PV P_obs :=
      ⟨(measurable_pi_apply i).aemeasurable, by
        dsimp only [PV, P_obs, V]
        rw [Measure.map_map (measurable_pi_apply i) hV_meas]
        change (P p).map (obs p i.1) ≪ (P p).map (obs p 0)
        rw [(hobs_ident p i.1).map_eq]⟩
    have hzero_case
        (hnull : (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ F (d, v)) =ᵐ[PV] 0) :
        PV.real {v | ε < |F (d, v)|} ≤ δ / 2 := by
      have hempty : {v | ε < |F (d, v)|} =ᵐ[PV] (∅ : Set _) := by
        filter_upwards [hnull] with v hv
        simp only [Pi.zero_apply] at hv
        simp [hv, not_lt.mpr hε.le]
      rw [measureReal_congr hempty, measureReal_empty]; linarith
    change (n : ℝ≥0∞) * L_f d * L_ρ d ≤ ENNReal.ofReal (η ^ 2) at hd_le
    rw [← hLf_eq d hd_Nf, ← hLρ_eq d hd_Nρ] at hd_le
    by_cases hLf0 : apeErrorA_f P_obs (f_P p) (fHatModel p n k d) = 0
    · rw [apeErrorA_f_def] at hLf0
      have hae_f : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ENNReal.ofReal (g_f d yxz.2)) =ᵐ[P_obs]
          0 :=
        (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hgf_d_obs)).mp hLf0
      have hae_coord : ∀ i : ↥(I n k),
          ∀ᵐ v ∂PV, g_f d (v i).2 = 0 := fun i ↦ by
        filter_upwards [(hqmp_infold i).ae hae_f] with v hv
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hv) (sq_nonneg _)
      refine hzero_case ?_
      filter_upwards [ae_all_iff.mpr hae_coord] with v hv
      simp [F, hv]
    by_cases hLρ0 : apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k d) = 0
    · rw [apeErrorA_rho_def] at hLρ0
      have hlr0 : ∫⁻ yxz, ENNReal.ofReal (g_r d yxz.2) ∂P_obs = 0 :=
        le_antisymm ((Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
          ((condScore (p_P p) yxz.2.1 yxz.2.2 j' -
            rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2) ∂P_obs) (Finset.mem_univ l)).trans_eq
          hLρ0) zero_le
      have hae_r : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ENNReal.ofReal (g_r d yxz.2)) =ᵐ[P_obs]
          0 :=
        (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hgr_d_obs)).mp hlr0
      have hae_coord : ∀ i : ↥(I n k),
          ∀ᵐ v ∂PV, g_r d (v i).2 = 0 := fun i ↦ by
        filter_upwards [(hqmp_infold i).ae hae_r] with v hv
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hv) (sq_nonneg _)
      refine hzero_case ?_
      filter_upwards [ae_all_iff.mpr hae_coord] with v hv
      simp [F, hv]
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0
    have hAf_ne_top : apeErrorA_f P_obs (f_P p) (fHatModel p n k d) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top hn_ne0, ENNReal.top_mul hLρ0] at hd_le
      exact absurd hd_le (not_le.mpr ENNReal.ofReal_lt_top)
    have hAρ_ne_top : apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k d) ≠ ⊤ := by
      intro htop
      have hne0 : (n : ℝ≥0∞) * apeErrorA_f P_obs (f_P p) (fHatModel p n k d) ≠ 0 :=
        mul_ne_zero hn_ne0 hLf0
      rw [htop, ENNReal.mul_top hne0] at hd_le
      exact absurd hd_le (not_le.mpr ENNReal.ofReal_lt_top)
    set M_f : ℝ := (apeErrorA_f P_obs (f_P p) (fHatModel p n k d)).toReal
    set M_ρ : ℝ := (apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k d)).toReal
    have hMf_pos : 0 < M_f :=
      ENNReal.toReal_pos hLf0 hAf_ne_top
    have hMρ_pos : 0 < M_ρ :=
      ENNReal.toReal_pos hLρ0 hAρ_ne_top
    have hMf_eq : ENNReal.ofReal M_f = apeErrorA_f P_obs (f_P p) (fHatModel p n k d) :=
      ENNReal.ofReal_toReal hAf_ne_top
    have hMρ_eq : ENNReal.ofReal M_ρ =
        apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k d) :=
      ENNReal.ofReal_toReal hAρ_ne_top
    have hprod_le : (n : ℝ) * M_f * M_ρ ≤ η ^ 2 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg η),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_natCast, hMf_eq, hMρ_eq]
      exact hd_le
    let S_f : (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ :=
      fun v ↦ (n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_f d (v i).2
    let S_r : (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ :=
      fun v ↦ (n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_r d (v i).2
    have hF_nn (v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) : 0 ≤ F (d, v) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hF_split_le (v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) :
        F (d, v) ≤ (n : ℝ) * S_r v * S_f v := by
      have hsum_le :
          (∑ i : ↥(I n k), g_r d (v i).2 * g_f d (v i).2) ≤
            (∑ i : ↥(I n k), g_r d (v i).2) * (∑ j : ↥(I n k), g_f d (v j).2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.single_le_sum (f := fun j ↦ g_r d (v i).2 * g_f d (v j).2)
          (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
      calc F (d, v)
          ≤ (n : ℝ)⁻¹ * ((∑ i : ↥(I n k), g_r d (v i).2) *
              (∑ j : ↥(I n k), g_f d (v j).2)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = (n : ℝ) * S_r v * S_f v := by
            dsimp only [S_r, S_f]; field_simp [hn_pos.ne']
    have hsub_ev : {v | ε < |F (d, v)|} ⊆ {v | R * M_f < S_f v} ∪ {v | R * M_ρ < S_r v} := by
      intro v hv
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hv
      have hS_f_le : S_f v ≤ R * M_f := hnot.1
      have hS_r_le : S_r v ≤ R * M_ρ := hnot.2
      have hS_r_nn : 0 ≤ S_r v :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hS_f_nn : 0 ≤ S_f v :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hF_abs : |F (d, v)| ≤ ε := by
        rw [abs_of_nonneg (hF_nn v)]
        calc F (d, v) ≤ (n : ℝ) * S_r v * S_f v := hF_split_le v
          _ ≤ (n : ℝ) * (R * M_ρ) * (R * M_f) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hS_r_le (Nat.cast_nonneg n))
                hS_f_le hS_f_nn (by positivity)
          _ = R ^ 2 * ((n : ℝ) * M_f * M_ρ) := by ring
          _ ≤ R ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg R)
          _ = ε := by
              calc R ^ 2 * η ^ 2 = (R * η) ^ 2 := by ring
                _ = Real.sqrt ε ^ 2 := by
                    dsimp only [η]; rw [mul_div_cancel₀ _ hR_pos.ne']
                _ = ε := Real.sq_sqrt hε.le
      exact absurd hF_abs (not_le.mpr hv)
    have hMf_eq' : ∫⁻ yxz, ENNReal.ofReal (g_f d yxz.2) ∂P_obs = ENNReal.ofReal M_f := by
      dsimp only [g_f]; rw [← apeErrorA_f_def, hMf_eq]
    have hMρ_eq' : ∫⁻ yxz, ENNReal.ofReal (g_r d yxz.2) ∂P_obs ≤ ENNReal.ofReal M_ρ := by
      dsimp only [g_r]; rw [hMρ_eq, apeErrorA_rho_def]
      exact Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
        ((condScore (p_P p) yxz.2.1 yxz.2.2 j' -
          rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2) ∂P_obs) (Finset.mem_univ l)
    have htf := markov_infold_sq_tail_le (hobs_meas p) (hobs_ident p) (I n k) n (hI_le n)
      hgf_d_obs (fun _ ↦ sq_nonneg _) hMf_pos hR_pos hMf_eq'.le
    have htr := markov_infold_sq_tail_le (hobs_meas p) (hobs_ident p) (I n k) n (hI_le n)
      hgr_d_obs (fun _ ↦ sq_nonneg _) hMρ_pos hR_pos hMρ_eq'
    have hR_inv : R⁻¹ + R⁻¹ = δ / 2 := by dsimp only [R]; field_simp [hδ.ne']; norm_num
    exact ((measureReal_mono hsub_ev).trans (measureReal_union_le _ _)).trans
      (by linarith [htf, htr, hR_inv])
  have hprod_le := indepFun_prod_measureReal_le (hD_meas p n k).aemeasurable hV_meas.aemeasurable
    (hD_indep p n k) hEm_meas hG_meas (by linarith) hG_bound
  have hmap_eq : (P p).map (fun ω ↦ (D p n k ω, V ω)) = P_D.prod PV :=
    (hD_indep p n k).map_prod_eq_prod_map_map (hD_meas p n k).aemeasurable hV_meas.aemeasurable
  have hae_map : F =ᵐ[(P p).map (fun ω ↦ (D p n k ω, V ω))] F_m := by
    rw [hmap_eq]; exact hF_aem.ae_eq_mk
  have hae_F : (fun ω ↦ F (D p n k ω, V ω)) =ᵐ[P p] fun ω ↦ F_m (D p n k ω, V ω) :=
    ae_of_ae_map ((hD_meas p n k).aemeasurable.prodMk hV_meas.aemeasurable) hae_map
  have hev_congr : {ω | ε < |F (D p n k ω, V ω)|} =ᵐ[P p]
      {ω | (D p n k ω, V ω) ∈ E_m} := by
    filter_upwards [hae_F] with ω hω
    simp only [Set.mem_ofPred_eq, E_m, hω]
  have hbad : (P p).real {ω | D p n k ω ∉ G} < δ / 2 := by
    have hsub := mem_goodEvent_measureReal_sub (hD_meas p n k) (G := G) hNall_meas hNall_zero
      (B := fun ω ↦ ENNReal.ofReal (η ^ 2) < (n : ℝ≥0∞) *
        apeErrorA_f P_obs (f_P p) (fHatModel p n k (D p n k ω)) *
        apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k (D p n k ω))) fun ω hω ↦ by
      by_cases hmem : D p n k ω ∈ N_all
      · exact Or.inl hmem
      · refine Or.inr ?_
        by_contra hle
        have hd_Nf : D p n k ω ∉ N_f := fun h ↦ hmem (Or.inl (Or.inl (Or.inl (Or.inl h))))
        have hd_Nρ : D p n k ω ∉ N_ρ := fun h ↦ hmem (Or.inl (Or.inl (Or.inl (Or.inr h))))
        rw [hLf_eq _ hd_Nf, hLρ_eq _ hd_Nρ] at hle
        exact hω ⟨not_lt.mp hle, hmem⟩
    exact hsub.trans_lt (hN n hn p)
  rw [measureReal_congr hev_congr]
  linarith

private lemma ape_cov_fold_bf_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    (hfP_diff : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P p (coordUpdate x j t) z))
    {Δ : κ → ℕ → Fin K → Type*} [∀ p n k, MeasurableSpace (Δ p n k)]
    {D : ∀ p n k, Ω → Δ p n k} (hD_meas : ∀ p n k, Measurable (D p n k))
    (hD_indep : ∀ p n k, IndepFun (D p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p))
    (fHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (hfHat_aem : ∀ p n k, AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hgrad_fHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (k : Fin K)
    (hE_f : IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))
        (condScore (p_P p))))
    (l : ι) :
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 l +
        condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2) := by
  classical
  have hI_le (n : ℕ) := card_fold_le_cov hI_cover k n
  have hρ_aem (p : κ) (j' : ι) :=
    condScore_aemeasurable_snd_cov j' (hXZ p) (hp_aem p) (hp_cond p j')
  have hfP_map (p : κ) := fP_aemeasurable_snd_cov (p_P := p_P p) (hXZ p) (hfP_aem p)
  have hgradP_map (p : κ) (j' : ι) : AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
      condGrad (f_P p) xz.1 xz.2 j') (((P p).map (obs p 0)).map Prod.snd) :=
    aemeasurable_condGrad_of_diff j' (hXZ p) (hfP_aem p) (hfP_diff p j')
  rw [isLittleOUniformENNReal_iff] at hE_f
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := ε * δ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hE_f η hη_pos (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩; let P_obs := (P p).map (obs p 0)
  let P_XZ := P_obs.map Prod.snd; let P_D := (P p).map (D p n k)
  let V : Ω → (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω i ↦ obs p i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas p i.1
  let g_bf : Δ p n k → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d xz ↦
    (condGrad (f_P p) xz.1 xz.2 l - condGrad (fHatModel p n k d) xz.1 xz.2 l +
      condScore (p_P p) xz.1 xz.2 l * (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)) ^ 2
  let F : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ := fun dv ↦
    (n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_bf dv.1 (dv.2 i).2
  have hF_eq (ω : Ω) : F (D p n k ω, V ω) = (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 l +
        condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2 := by
    dsimp only [F, g_bf, V]; rw [← Finset.sum_coe_sort (I n k)]
  simp only [Real.norm_eq_abs, ← hF_eq]
  have hgb_prod_j (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        (condGrad (f_P p) p'.2.1 p'.2.2 j' - condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j' +
          condScore (p_P p) p'.2.1 p'.2.2 j' *
            (f_P p p'.2.1 p'.2.2 - fHatModel p n k p'.1 p'.2.1 p'.2.2)) ^ 2)
      (P_D.prod P_XZ) :=
    ((((hgradP_map p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hgrad_fHat_aem p n k j')).add
      (((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (((hfP_map p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
          (hfHat_aem p n k)))).pow_const 2
  have hgbf_aem : AEMeasurable (Function.uncurry g_bf) (P_D.prod P_XZ) := hgb_prod_j l
  have hF_aem : AEMeasurable F (P_D.prod ((P p).map V)) := by
    have hcoord (i : ↥(I n k)) : AEMeasurable
        (fun dv : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ↦ g_bf dv.1 (dv.2 i).2)
        (P_D.prod ((P p).map V)) :=
      aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
        measurable_snd (I n k) i hgbf_aem
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
  obtain ⟨fHat_m, N_fHat, hfm_meas, hNfHat_meas, hNfHat_zero, hfHat_slice⟩ :=
    exists_measurable_slice_null_set (hfHat_aem p n k)
  choose gHat_m N_gHat hgm_meas hNgHat_meas hNgHat_zero hgHat_slice using fun j' : ι ↦
    exists_measurable_slice_null_set (hgrad_fHat_aem p n k j')
  let N_gHatAll : Set (Δ p n k) := ⋃ j' : ι, N_gHat j'
  have hNgHatAll_meas : MeasurableSet N_gHatAll := MeasurableSet.iUnion hNgHat_meas
  have hNgHatAll_zero : P_D N_gHatAll = 0 := measure_iUnion_null hNgHat_zero
  have hEf_ver : ∃ (L_Ef : Δ p n k → ℝ≥0∞) (N_Ef : Set (Δ p n k)),
      Measurable L_Ef ∧ MeasurableSet N_Ef ∧ P_D N_Ef = 0 ∧
      ∀ d ∉ N_Ef, apeErrorE_f P_obs (f_P p) (fHatModel p n k d) (condScore (p_P p)) = L_Ef d := by
    choose L_j N_j hLj hNj hNj0 hEqj using fun j' : ι ↦
      exists_measurable_lintegral_version
        (g := fun (d : Δ p n k) (xz : EuclideanSpace ℝ ι × 𝒵) ↦
          (condGrad (f_P p) xz.1 xz.2 j' - condGrad (fHatModel p n k d) xz.1 xz.2 j' +
            condScore (p_P p) xz.1 xz.2 j' *
              (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)) ^ 2)
        (hgb_prod_j j')
    refine ⟨fun d ↦ Finset.univ.sup fun j' ↦ L_j j' d,
      (⋃ j' : ι, N_j j') ∪ (N_fHat ∪ N_gHatAll),
      measurable_finset_sup_ennreal Finset.univ fun j' _ ↦ hLj j',
      (MeasurableSet.iUnion hNj).union (hNfHat_meas.union hNgHatAll_meas),
      measure_union_null (measure_iUnion_null hNj0)
        (measure_union_null hNfHat_zero hNgHatAll_zero), fun d hd ↦ ?_⟩
    rw [apeErrorE_f_def]
    refine Finset.sup_congr rfl fun j' _ ↦ ?_
    have hnot : d ∉ N_j j' := fun h ↦ hd (Or.inl (Set.mem_iUnion.mpr ⟨j', h⟩))
    have hd_NfHat : d ∉ N_fHat := fun h ↦ hd (Or.inr (Or.inl h))
    have hd_NgHat : d ∉ N_gHat j' := fun h ↦ hd (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j', h⟩)))
    have hfHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ fHatModel p n k d xz.1 xz.2) P_XZ :=
      (hfm_meas.comp measurable_prodMk_left).aemeasurable.congr (hfHat_slice d hd_NfHat).symm
    have hgHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condGrad (fHatModel p n k d) xz.1 xz.2 j') P_XZ :=
      ((hgm_meas j').comp measurable_prodMk_left).aemeasurable.congr
        (hgHat_slice j' d hd_NgHat).symm
    rw [← hEqj j' d hnot]
    exact (lintegral_map'
      (f := fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal ((condGrad (f_P p) xz.1 xz.2 j' -
          condGrad (fHatModel p n k d) xz.1 xz.2 j' +
          condScore (p_P p) xz.1 xz.2 j' *
            (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)) ^ 2))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hgradP_map p j').sub hgHat_d).add
          ((hρ_aem p j').mul ((hfP_map p).sub hfHat_d))).pow_const 2))
      measurable_snd.aemeasurable).symm
  obtain ⟨L_Ef, N_Ef, hLEf_meas, hNEf_meas, hNEf_zero, hLEf_eq⟩ := hEf_ver
  obtain ⟨hgb_m, N_gbsl, hgbm_meas, hNgbsl_meas, hNgbsl_zero, hgb_slice⟩ :=
    exists_measurable_slice_null_set hgbf_aem
  let N_all : Set (Δ p n k) := N_Ef ∪ N_gbsl
  have hNall_meas : MeasurableSet N_all := hNEf_meas.union hNgbsl_meas
  have hNall_zero : P_D N_all = 0 := measure_union_null hNEf_zero hNgbsl_zero
  let G : Set (Δ p n k) := {d | L_Ef d ≤ ENNReal.ofReal η} \ N_all
  have hG_meas : MeasurableSet G := (measurableSet_le hLEf_meas measurable_const).diff hNall_meas
  have hG_bound (d : Δ p n k) (hd : d ∈ G) :
      ∫⁻ v, ENNReal.ofReal (|F (d, v)| ^ (1 : ℝ)) ∂((P p).map V) ≤ ENNReal.ofReal η := by
    rcases hd with ⟨hd_Ef, hd_N⟩
    have hd_NEf : d ∉ N_Ef := fun h ↦ hd_N (Or.inl h)
    have hd_Ngbsl : d ∉ N_gbsl := fun h ↦ hd_N (Or.inr h)
    have hgbf_d_aem : AEMeasurable (fun xz ↦ g_bf d xz) P_XZ :=
      (hgbm_meas.comp measurable_prodMk_left).aemeasurable.congr (hgb_slice d hd_Ngbsl).symm
    have hgbf_d_obs : AEMeasurable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ g_bf d yxz.2)
        P_obs :=
      hgbf_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have hF_nn (v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) : 0 ≤ F (d, v) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hF_eq_abs : (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal (|F (d, v)| ^ (1 : ℝ))) =
        fun v ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_bf d (v i).2) := by
      ext v; rw [Real.rpow_one, abs_of_nonneg (hF_nn v)]
    change L_Ef d ≤ ENNReal.ofReal η at hd_Ef
    rw [hF_eq_abs]
    rw [← hLEf_eq d hd_NEf] at hd_Ef
    have hlint := lintegral_sum_infold_nonneg_le (hobs_meas p) (hobs_ident p) (I n k)
      hgbf_d_obs (fun _ ↦ sq_nonneg _) n (hI_le n)
    have hEf_l : ∫⁻ yxz, ENNReal.ofReal (g_bf d yxz.2) ∂P_obs ≤
        apeErrorE_f P_obs (f_P p) (fHatModel p n k d) (condScore (p_P p)) := by
      rw [apeErrorE_f_def]
      exact Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
        ((condGrad (f_P p) yxz.2.1 yxz.2.2 j' - condGrad (fHatModel p n k d) yxz.2.1 yxz.2.2 j' +
          condScore (p_P p) yxz.2.1 yxz.2.2 j' *
            (f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2)) ^ 2) ∂P_obs)
        (Finset.mem_univ l)
    exact hlint.trans (hEf_l.trans hd_Ef)
  have hmarkov := indepFun_markov_on_goodEvent (hD_meas p n k).aemeasurable hV_meas.aemeasurable
    (hD_indep p n k) hF_aem hG_meas zero_lt_one hε hη_pos hG_bound
  have hbad : (P p).real {ω | D p n k ω ∉ G} < δ / 2 := by
    have hsub := mem_goodEvent_measureReal_sub (hD_meas p n k) (G := G) hNall_meas hNall_zero
      (B := fun ω ↦ ENNReal.ofReal η < apeErrorE_f P_obs (f_P p) (fHatModel p n k (D p n k ω))
        (condScore (p_P p))) fun ω hω ↦ by
      by_cases hmem : D p n k ω ∈ N_all
      · exact Or.inl hmem
      · refine Or.inr ?_
        by_contra hle
        have hd_NEf : D p n k ω ∉ N_Ef := fun h ↦ hmem (Or.inl h)
        rw [hLEf_eq _ hd_NEf] at hle
        exact hω ⟨not_lt.mp hle, hmem⟩
    exact hsub.trans_lt (hN n hn p)
  have hdiv : (ε ^ (1 : ℝ))⁻¹ * η = δ / 2 := by
    rw [Real.rpow_one]; dsimp only [η]; field_simp [hε.ne']
  linarith

private lemma ape_cov_fold_brho_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    {Δ : κ → ℕ → Fin K → Type*} [∀ p n k, MeasurableSpace (Δ p n k)]
    {D : ∀ p n k, Ω → Δ p n k} (hD_meas : ∀ p n k, Measurable (D p n k))
    (hD_indep : ∀ p n k, IndepFun (D p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p))
    (rhoHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hrhoHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (k : Fin K)
    (hE_ρ : IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_rho ((P p).map (obs p 0)) (f_P p) (condScore (p_P p))
        (rhoHatModel p n k (D p n k ω))))
    (l : ι) :
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 l) ^ 2 *
      ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2) := by
  classical
  have hI_le (n : ℕ) := card_fold_le_cov hI_cover k n
  have hρ_aem (p : κ) (j' : ι) :=
    condScore_aemeasurable_snd_cov j' (hXZ p) (hp_aem p) (hp_cond p j')
  have hfP_map (p : κ) := fP_aemeasurable_snd_cov (p_P := p_P p) (hXZ p) (hfP_aem p)
  rw [isLittleOUniformENNReal_iff] at hE_ρ
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := ε * δ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hE_ρ η hη_pos (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩; let P_obs := (P p).map (obs p 0)
  let P_XZ := P_obs.map Prod.snd; let P_D := (P p).map (D p n k)
  let V : Ω → (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω i ↦ obs p i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas p i.1
  let g_br : Δ p n k → ℝ × EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d yxz ↦
    (condScore (p_P p) yxz.2.1 yxz.2.2 l - rhoHatModel p n k d yxz.2.1 yxz.2.2 l) ^ 2 *
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2
  let F : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ := fun dv ↦
    (n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_br dv.1 (dv.2 i)
  have hF_eq (ω : Ω) : F (D p n k ω, V ω) = (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 l) ^ 2 *
      ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 := by
    dsimp only [F, g_br, V]; rw [← Finset.sum_coe_sort (I n k)]
  simp only [Real.norm_eq_abs, ← hF_eq]
  have hgr_prod_j (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
        (condScore (p_P p) p'.2.2.1 p'.2.2.2 j' -
          rhoHatModel p n k p'.1 p'.2.2.1 p'.2.2.2 j') ^ 2 *
          (p'.2.1 - f_P p p'.2.2.1 p'.2.2.2) ^ 2)
      (P_D.prod P_obs) := by
    have hqmp_snd :
        QuasiMeasurePreserving (Prod.map id (Prod.snd : ℝ × EuclideanSpace ℝ ι × 𝒵 → _))
          (P_D.prod P_obs) (P_D.prod P_XZ) :=
      (QuasiMeasurePreserving.id _).prodMap ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have h1 : AEMeasurable
        (fun p' : Δ p n k × (ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          (condScore (p_P p) p'.2.2.1 p'.2.2.2 j' -
            rhoHatModel p n k p'.1 p'.2.2.1 p'.2.2.2 j') ^ 2)
        (P_D.prod P_obs) :=
      ((((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
        (hrhoHat_aem p n k j')).pow_const 2).comp_quasiMeasurePreserving hqmp_snd
    have h2 : AEMeasurable
        (fun p' : Δ p n k × (ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          (p'.2.1 - f_P p p'.2.2.1 p'.2.2.2) ^ 2) (P_D.prod P_obs) :=
      ((measurable_fst.comp measurable_snd).aemeasurable.sub
        (((hfP_map p).comp_quasiMeasurePreserving
          ⟨measurable_snd.aemeasurable,
            Measure.AbsolutelyContinuous.rfl⟩).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).pow_const 2
    exact h1.mul h2
  have hgbr_aem : AEMeasurable (Function.uncurry g_br) (P_D.prod P_obs) := hgr_prod_j l
  have hF_aem : AEMeasurable F (P_D.prod ((P p).map V)) := by
    have hcoord (i : ↥(I n k)) : AEMeasurable
        (fun dv : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ↦ g_br dv.1 (dv.2 i))
        (P_D.prod ((P p).map V)) :=
      aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
        measurable_id (I n k) i (by simpa using hgbr_aem)
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
  have hEρ_ver : ∃ (L_Eρ : Δ p n k → ℝ≥0∞) (N_Eρ : Set (Δ p n k)),
      Measurable L_Eρ ∧ MeasurableSet N_Eρ ∧ P_D N_Eρ = 0 ∧
      ∀ d ∉ N_Eρ, apeErrorE_rho_obs P_obs (f_P p) (condScore (p_P p)) (rhoHatModel p n k d) =
        L_Eρ d := by
    choose L_j N_j hLj hNj hNj0 hEqj using fun j' : ι ↦
      exists_measurable_lintegral_version
        (g := fun (d : Δ p n k) (yxz : ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          (condScore (p_P p) yxz.2.1 yxz.2.2 j' -
            rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2 *
            (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2)
        (hgr_prod_j j')
    refine ⟨fun d ↦ Finset.univ.sup fun j' ↦ L_j j' d, ⋃ j' : ι, N_j j',
      measurable_finset_sup_ennreal Finset.univ fun j' _ ↦ hLj j',
      MeasurableSet.iUnion hNj, measure_iUnion_null hNj0, fun d hd ↦ ?_⟩
    rw [apeErrorE_rho_obs_def]
    refine Finset.sup_congr rfl fun j' _ ↦ ?_
    have hnot : d ∉ N_j j' := fun h ↦ hd (Set.mem_iUnion.mpr ⟨j', h⟩)
    exact hEqj j' d hnot
  obtain ⟨L_Eρ, N_Eρ, hLEρ_meas, hNEρ_meas, hNEρ_zero, hLEρ_eq⟩ := hEρ_ver
  have hrho_diff_prod (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condScore (p_P p) p'.2.1 p'.2.2 j' - rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j')
      (P_D.prod P_XZ) :=
    ((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hrhoHat_aem p n k j')
  choose hrho_m N_rsl hrhom_meas hNrsl_meas hNrsl_zero hrho_slice using fun j' : ι ↦
    exists_measurable_slice_null_set (hrho_diff_prod j')
  obtain ⟨hgbr_m, N_gbrsl, hgbrm_meas, hNgbrsl_meas, hNgbrsl_zero, hgbr_slice⟩ :=
    exists_measurable_slice_null_set hgbr_aem
  let N_rall : Set (Δ p n k) := ⋃ j' : ι, N_rsl j'
  have hNrall_meas : MeasurableSet N_rall := MeasurableSet.iUnion hNrsl_meas
  have hNrall_zero : P_D N_rall = 0 := measure_iUnion_null hNrsl_zero
  let N_all : Set (Δ p n k) := N_Eρ ∪ N_rall ∪ N_gbrsl
  have hNall_meas : MeasurableSet N_all :=
    (hNEρ_meas.union hNrall_meas).union hNgbrsl_meas
  have hNall_zero : P_D N_all = 0 :=
    measure_union_null (measure_union_null hNEρ_zero hNrall_zero) hNgbrsl_zero
  let G : Set (Δ p n k) := {d | L_Eρ d ≤ ENNReal.ofReal η} \ N_all
  have hG_meas : MeasurableSet G :=
    (measurableSet_le hLEρ_meas measurable_const).diff hNall_meas
  have hG_bound (d : Δ p n k) (hd : d ∈ G) :
      ∫⁻ v, ENNReal.ofReal (|F (d, v)| ^ (1 : ℝ)) ∂((P p).map V) ≤ ENNReal.ofReal η := by
    rcases hd with ⟨hd_Eρ, hd_N⟩
    have hd_NEρ : d ∉ N_Eρ := fun h ↦ hd_N (Or.inl (Or.inl h))
    have hd_Nrall : d ∉ N_rall := fun h ↦ hd_N (Or.inl (Or.inr h))
    have hd_Ngbrsl : d ∉ N_gbrsl := fun h ↦ hd_N (Or.inr h)
    have hrho_d_aem (j' : ι) : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
          condScore (p_P p) xz.1 xz.2 j' - rhoHatModel p n k d xz.1 xz.2 j') P_XZ :=
      ((hrhom_meas j').comp measurable_prodMk_left).aemeasurable.congr
        (hrho_slice j' d (fun h ↦ hd_Nrall (Set.mem_iUnion.mpr ⟨j', h⟩))).symm
    have hgbr_d_aem : AEMeasurable (fun yxz ↦ g_br d yxz) P_obs :=
      (hgbrm_meas.comp measurable_prodMk_left).aemeasurable.congr (hgbr_slice d hd_Ngbrsl).symm
    have heq_obs := apeErrorE_rho_eq_obs (hξ_sq p) hrho_d_aem
    change L_Eρ d ≤ ENNReal.ofReal η at hd_Eρ
    rw [← hLEρ_eq d hd_NEρ, ← heq_obs] at hd_Eρ
    have hF_nn (v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) : 0 ≤ F (d, v) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hF_eq_abs : (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal (|F (d, v)| ^ (1 : ℝ))) =
        fun v ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : ↥(I n k), g_br d (v i)) := by
      ext v; rw [Real.rpow_one, abs_of_nonneg (hF_nn v)]
    rw [hF_eq_abs]
    have hlint := lintegral_sum_infold_nonneg_le (hobs_meas p) (hobs_ident p) (I n k)
      hgbr_d_aem (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) n (hI_le n)
    have hEρ_l : ∫⁻ yxz, ENNReal.ofReal (g_br d yxz) ∂P_obs ≤
        apeErrorE_rho_obs P_obs (f_P p) (condScore (p_P p)) (rhoHatModel p n k d) := by
      rw [apeErrorE_rho_obs_def]
      exact Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
        ((condScore (p_P p) yxz.2.1 yxz.2.2 j' - rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2 *
          (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ∂P_obs) (Finset.mem_univ l)
    exact hlint.trans (hEρ_l.trans (heq_obs ▸ hd_Eρ))
  have hmarkov := indepFun_markov_on_goodEvent (hD_meas p n k).aemeasurable hV_meas.aemeasurable
    (hD_indep p n k) hF_aem hG_meas zero_lt_one hε hη_pos hG_bound
  have hbad : (P p).real {ω | D p n k ω ∉ G} < δ / 2 := by
    have hsub := mem_goodEvent_measureReal_sub (hD_meas p n k) (G := G) hNall_meas hNall_zero
      (B := fun ω ↦ ENNReal.ofReal η < apeErrorE_rho P_obs (f_P p) (condScore (p_P p))
        (rhoHatModel p n k (D p n k ω))) fun ω hω ↦ by
      by_cases hmem : D p n k ω ∈ N_all
      · exact Or.inl hmem
      · refine Or.inr ?_
        by_contra hle
        have hd_NEρ : D p n k ω ∉ N_Eρ := fun h ↦ hmem (Or.inl (Or.inl h))
        have hd_Nrall : D p n k ω ∉ N_rall := fun h ↦ hmem (Or.inl (Or.inr h))
        have hrho_d_aem (j' : ι) : AEMeasurable
            (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
              condScore (p_P p) xz.1 xz.2 j' -
                rhoHatModel p n k (D p n k ω) xz.1 xz.2 j') P_XZ :=
          ((hrhom_meas j').comp measurable_prodMk_left).aemeasurable.congr
            (hrho_slice j' _ (fun h ↦ hd_Nrall (Set.mem_iUnion.mpr ⟨j', h⟩))).symm
        have heq := apeErrorE_rho_eq_obs (hξ_sq p) hrho_d_aem
        rw [heq, hLEρ_eq _ hd_NEρ] at hle
        exact hω ⟨not_lt.mp hle, hmem⟩
    exact hsub.trans_lt (hN n hn p)
  have hdiv : (ε ^ (1 : ℝ))⁻¹ * η = δ / 2 := by
    rw [Real.rpow_one]; dsimp only [η]; field_simp [hε.ne']
  linarith

/-- Foldwise uniform `o_𝒫(1)` convergence of the three quadratic nuisance error sums `\tilde a`,
`\tilde b_f`, and `\tilde b_\rho` used in the plug-in covariance consistency proof
(`\hat\Sigma^{(n)}` in Theorem 2). -/
theorem ape_cov_fold_remainder_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    (hfP_diff : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P p (coordUpdate x j t) z))
    {Δ : κ → ℕ → Fin K → Type*} [∀ p n k, MeasurableSpace (Δ p n k)]
    {D : ∀ p n k, Ω → Δ p n k} (hD_meas : ∀ p n k, Measurable (D p n k))
    (hD_indep : ∀ p n k, IndepFun (D p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p))
    (fHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hfHat_aem : ∀ p n k, AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hgrad_fHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hrhoHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (k : Fin K)
    (hA_prod : IsLittleOUniformENNReal P
      (fun p n ω ↦ (n : ℝ≥0∞) *
        apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω)) *
        apeErrorA_rho ((P p).map (obs p 0)) (condScore (p_P p))
          (rhoHatModel p n k (D p n k ω))))
    (hE_f : IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))
        (condScore (p_P p))))
    (hE_ρ : IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_rho ((P p).map (obs p 0)) (f_P p) (condScore (p_P p))
        (rhoHatModel p n k (D p n k ω))))
    (l : ι) :
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 l) ^ 2 *
      (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
        fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2) ∧
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 l +
        condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2) ∧
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 l -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 l) ^ 2 *
      ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2) :=
  ⟨ape_cov_fold_a_isLittleO hI_cover hobs_meas hobs_ident hXZ hp_aem hfP_aem hp_cond
      hD_meas hD_indep fHatModel rhoHatModel hfHat_aem hrhoHat_aem k hA_prod l,
   ape_cov_fold_bf_isLittleO hI_cover hobs_meas hobs_ident hXZ hp_aem hfP_aem hp_cond hfP_diff
      hD_meas hD_indep fHatModel hfHat_aem hgrad_fHat_aem k hE_f l,
   ape_cov_fold_brho_isLittleO hI_cover hobs_meas hobs_ident hξ_sq hXZ hp_aem hfP_aem hp_cond
      hD_meas hD_indep rhoHatModel hrhoHat_aem k hE_ρ l⟩

end Papers.arxiv_2308_09207
