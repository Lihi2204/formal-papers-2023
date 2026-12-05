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
# Foldwise Linear Nuisance Remainder Bounds (`thm:clt`)

Uniform `o_𝒫(1)` convergence of the three cross-fitted foldwise remainder terms `a^{(n,k)}_j`,
`b_f^{(n,k)}_j`, and `b_\rho^{(n,k)}_j` appearing in Theorem 2 of Harvey
Klyne and Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`, Appendix A).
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

private lemma card_fold_le_fold {K : ℕ} {I : ℕ → Fin K → Finset ℕ}
    (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n) (k : Fin K) (n : ℕ) :
    (I n k).card ≤ n := by
  have hsub : I n k ⊆ Finset.range n := by
    rw [← hI_cover n]; exact Finset.subset_biUnion_of_mem (I n) (Finset.mem_univ k)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)

private lemma condScore_aemeasurable_snd_fold {Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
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

private lemma fP_aemeasurable_snd_fold {Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {P : Measure Ω} {P_Z : Measure 𝒵}
    {obs0 : Ω → ℝ × EuclideanSpace ℝ ι × 𝒵} {p_P f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hXZ : (P.map obs0).map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p_P xz.1 xz.2)))
    (hfP_aem : AEMeasurable (Function.uncurry f_P) (volume.prod P_Z)) :
    AEMeasurable (Function.uncurry f_P) ((P.map obs0).map Prod.snd) := by
  rw [hXZ]; exact hfP_aem.mono_ac (withDensity_absolutelyContinuous _ _)

private lemma ape_clt_fold_a_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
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
    (j : ι) :
    IsLittleOUniform P (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j) *
      (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
        fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) := by
  classical
  have hI_le (n : ℕ) := card_fold_le_fold hI_cover k n
  have hρ_aem (p : κ) (j' : ι) :=
    condScore_aemeasurable_snd_fold j' (hXZ p) (hp_aem p) (hp_cond p j')
  have hfP_map (p : κ) := fP_aemeasurable_snd_fold (p_P := p_P p) (hXZ p) (hfP_aem p)
  rw [isLittleOUniformENNReal_iff] at hA_prod
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := ε * δ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hA_prod (η ^ 2) (sq_pos_of_pos hη_pos) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩
  let P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := (P p).map (obs p 0)
  let P_XZ := P_obs.map Prod.snd; let P_D := (P p).map (D p n k)
  let V : Ω → (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω i ↦ obs p i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas p i.1
  let g_a : Δ p n k → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d xz ↦
    (condScore (p_P p) xz.1 xz.2 j - rhoHatModel p n k d xz.1 xz.2 j) *
      (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)
  let F : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ := fun dv ↦
    (Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥(I n k), g_a dv.1 (dv.2 i).2
  have hF_eq (ω : Ω) : F (D p n k ω, V ω) = (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j) *
      (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
        fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) := by
    dsimp only [F, g_a, V]; rw [← Finset.sum_coe_sort (I n k)]
  simp only [Real.norm_eq_abs, ← hF_eq]
  have hga_aem : AEMeasurable (Function.uncurry g_a) (P_D.prod P_XZ) := by
    have h1 := ((hρ_aem p j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hrhoHat_aem p n k j)
    have h2 := ((hfP_map p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hfHat_aem p n k)
    exact h1.mul h2
  have hF_aem : AEMeasurable F (P_D.prod ((P p).map V)) := by
    have hcoord (i : ↥(I n k)) : AEMeasurable
        (fun dv : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ↦ g_a dv.1 (dv.2 i).2)
        (P_D.prod ((P p).map V)) :=
      aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
        measurable_snd (I n k) i hga_aem
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
  obtain ⟨fHat_m, N_fHat, hfm_meas, hNfHat_meas, hNfHat_zero, hfHat_slice⟩ :=
    exists_measurable_slice_null_set (hfHat_aem p n k)
  choose rHat_m N_rHat hrm_meas hNrHat_meas hNrHat_zero hrHat_slice using fun j' : ι ↦
    exists_measurable_slice_null_set (hrhoHat_aem p n k j')
  let N_rHatAll : Set (Δ p n k) := ⋃ j' : ι, N_rHat j'
  have hNrHatAll_meas : MeasurableSet N_rHatAll := MeasurableSet.iUnion hNrHat_meas
  have hNrHatAll_zero : P_D N_rHatAll = 0 := measure_iUnion_null hNrHat_zero
  have hf_diff_prod : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        (f_P p p'.2.1 p'.2.2 - fHatModel p n k p'.1 p'.2.1 p'.2.2) ^ 2)
      (P_D.prod P_XZ) :=
    (((hfP_map p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hfHat_aem p n k)).pow_const 2
  have hrho_diff_prod (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        (condScore (p_P p) p'.2.1 p'.2.2 j' - rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j') ^ 2)
      (P_D.prod P_XZ) :=
    (((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hrhoHat_aem p n k j')).pow_const 2
  have hAf_ver : ∃ (L_f : Δ p n k → ℝ≥0∞) (N_f : Set (Δ p n k)),
      Measurable L_f ∧ MeasurableSet N_f ∧ P_D N_f = 0 ∧
      ∀ d ∉ N_f, apeErrorA_f P_obs (f_P p) (fHatModel p n k d) = L_f d := by
    obtain ⟨L_f, N_f0, hLf, hNf0, hNf0_zero, hEq⟩ := exists_measurable_lintegral_version
      (g := fun (d : Δ p n k) (xz : EuclideanSpace ℝ ι × 𝒵) ↦
        (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2) ^ 2) hf_diff_prod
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
        (hrho_diff_prod j')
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
  obtain ⟨ga_m, N_ga, hga_m_meas, hNga_meas, hNga_zero, hga_slice⟩ :=
    exists_measurable_slice_null_set hga_aem
  let N_all : Set (Δ p n k) := N_f ∪ N_ρ ∪ N_ga ∪ N_fHat ∪ N_rHatAll
  have hNall_meas : MeasurableSet N_all :=
    (((hNf_meas.union hNρ_meas).union hNga_meas).union hNfHat_meas).union hNrHatAll_meas
  have hNall_zero : P_D N_all = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_union_null hNf_zero hNρ_zero) hNga_zero) hNfHat_zero) hNrHatAll_zero
  let G : Set (Δ p n k) :=
    {d | (n : ℝ≥0∞) * L_f d * L_ρ d ≤ ENNReal.ofReal (η ^ 2)} \ N_all
  have hG_meas : MeasurableSet G :=
    (measurableSet_le ((measurable_const.mul hLf_meas).mul hLρ_meas) measurable_const).diff
      hNall_meas
  have hG_bound (d : Δ p n k) (hd : d ∈ G) :
      ∫⁻ v, ENNReal.ofReal (|F (d, v)| ^ (1 : ℝ)) ∂((P p).map V) ≤ ENNReal.ofReal η := by
    rcases hd with ⟨hd_le, hd_N⟩
    have hd_Nf : d ∉ N_f := fun h ↦ hd_N (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hd_Nρ : d ∉ N_ρ := fun h ↦ hd_N (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hd_Nga : d ∉ N_ga := fun h ↦ hd_N (Or.inl (Or.inl (Or.inr h)))
    have hd_NfHat : d ∉ N_fHat := fun h ↦ hd_N (Or.inl (Or.inr h))
    have hd_NrHatAll : d ∉ N_rHatAll := fun h ↦ hd_N (Or.inr h)
    by_cases hn0 : n = 0
    · subst hn0
      have hF0 : ∀ v, F (d, v) = 0 := fun v ↦ by simp [F]
      simp [hF0]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hga_d_aem : AEMeasurable (fun xz ↦ g_a d xz) P_XZ :=
      (hga_m_meas.comp measurable_prodMk_left).aemeasurable.congr (hga_slice d hd_Nga).symm
    have hfHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ fHatModel p n k d xz.1 xz.2) P_XZ :=
      (hfm_meas.comp measurable_prodMk_left).aemeasurable.congr (hfHat_slice d hd_NfHat).symm
    have hrHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ rhoHatModel p n k d xz.1 xz.2 j) P_XZ :=
      ((hrm_meas j).comp measurable_prodMk_left).aemeasurable.congr
        (hrHat_slice j d (fun h ↦ hd_NrHatAll (Set.mem_iUnion.mpr ⟨j, h⟩))).symm
    have hf_d_aem : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)
        P_XZ :=
      (hfP_map p).sub hfHat_d
    have hrho_d_aem : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
          condScore (p_P p) xz.1 xz.2 j - rhoHatModel p n k d xz.1 xz.2 j) P_XZ :=
      (hρ_aem p j).sub hrHat_d
    have hf_d_obs : AEMeasurable
        (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
          f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2) P_obs :=
      hf_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have hrho_d_obs : AEMeasurable
        (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
          condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j) P_obs :=
      hrho_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have hga_d_obs : AEMeasurable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ |g_a d yxz.2|)
        P_obs :=
      continuous_abs.measurable.comp_aemeasurable
        (hga_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
          Measure.AbsolutelyContinuous.rfl⟩)
    have hF_le (v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) :
        ENNReal.ofReal (|F (d, v)| ^ (1 : ℝ)) ≤
          ENNReal.ofReal (Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : ↥(I n k), |g_a d (v i).2|)) := by
      rw [Real.rpow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |F (d, v)| ≤ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥(I n k), |g_a d (v i).2| := by
        dsimp only [F]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      refine h1.trans_eq ?_
      have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
        calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
            = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = (Real.sqrt n)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
      rw [← mul_assoc, hsq]
    have hsum_le :
        ∫⁻ v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵,
          ENNReal.ofReal (Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : ↥(I n k), |g_a d (v i).2|))
          ∂((P p).map V) ≤
        ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ yxz, ENNReal.ofReal (|g_a d yxz.2|) ∂P_obs := by
      have hmul_eq : (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
          ENNReal.ofReal (Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : ↥(I n k), |g_a d (v i).2|))) =
          fun v ↦ ENNReal.ofReal (Real.sqrt n) *
            ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : ↥(I n k), |g_a d (v i).2|) := by
        ext v; rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      rw [hmul_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right
        (lintegral_sum_infold_nonneg_le (hobs_meas p) (hobs_ident p) (I n k) hga_d_obs
          (fun _ ↦ abs_nonneg _) n (hI_le n)) _
    have hinner_le : ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ yxz, ENNReal.ofReal (|g_a d yxz.2|) ∂P_obs ≤ ENNReal.ofReal η := by
      have hga_abs (yxz : ℝ × EuclideanSpace ℝ ι × 𝒵) : |g_a d yxz.2| =
          |condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j| *
            |f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2| :=
        abs_mul _ _
      simp_rw [hga_abs]
      change (n : ℝ≥0∞) * L_f d * L_ρ d ≤ ENNReal.ofReal (η ^ 2) at hd_le
      rw [← hLf_eq d hd_Nf, ← hLρ_eq d hd_Nρ] at hd_le
      by_cases hLf0 : apeErrorA_f P_obs (f_P p) (fHatModel p n k d) = 0
      · rw [apeErrorA_f_def] at hLf0
        have hz := lintegral_mul_eq_zero_of_sq_eq_zero hf_d_obs
          (b := fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
            condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j) hLf0
        have hz' : ∫⁻ yxz, ENNReal.ofReal
            (|condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j| *
              |f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2|) ∂P_obs = 0 := by
          simpa only [mul_comm] using hz
        rw [hz', mul_zero]; exact zero_le
      by_cases hLρ0 : apeErrorA_rho P_obs (condScore (p_P p)) (rhoHatModel p n k d) = 0
      · rw [apeErrorA_rho_def] at hLρ0
        have hj0 : ∫⁻ yxz, ENNReal.ofReal
            ((condScore (p_P p) yxz.2.1 yxz.2.2 j -
              rhoHatModel p n k d yxz.2.1 yxz.2.2 j) ^ 2) ∂P_obs = 0 :=
          le_antisymm ((Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
            ((condScore (p_P p) yxz.2.1 yxz.2.2 j' -
              rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2) ∂P_obs) (Finset.mem_univ j)).trans_eq
            hLρ0) zero_le
        have hz := lintegral_mul_eq_zero_of_sq_eq_zero hrho_d_obs
          (b := fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
            f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2) hj0
        rw [hz, mul_zero]; exact zero_le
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
      have hMf_eq' : ∫⁻ yxz, ENNReal.ofReal
          ((f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2) ^ 2) ∂P_obs =
          ENNReal.ofReal M_f := by
        rw [← apeErrorA_f_def, hMf_eq]
      have hMρ_eq' : ∫⁻ yxz, ENNReal.ofReal
          ((condScore (p_P p) yxz.2.1 yxz.2.2 j -
            rhoHatModel p n k d yxz.2.1 yxz.2.2 j) ^ 2) ∂P_obs ≤ ENNReal.ofReal M_ρ := by
        rw [hMρ_eq, apeErrorA_rho_def]
        exact Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
          ((condScore (p_P p) yxz.2.1 yxz.2.2 j' -
            rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2) ∂P_obs) (Finset.mem_univ j)
      have hcs := lintegral_abs_mul_le_sqrt hrho_d_obs hf_d_obs ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg hMρ_eq' hMf_eq'.le
      calc ENNReal.ofReal (Real.sqrt n) *
            ∫⁻ yxz, ENNReal.ofReal
              (|condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j| *
                |f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2|) ∂P_obs
          ≤ ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal (Real.sqrt (M_ρ * M_f)) :=
            mul_le_mul_of_nonneg_left hcs zero_le
        _ = ENNReal.ofReal (Real.sqrt ((n : ℝ) * M_f * M_ρ)) := by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg n)]
            congr 2; ring
        _ ≤ ENNReal.ofReal (Real.sqrt (η ^ 2)) :=
            ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hprod_le)
        _ = ENNReal.ofReal η := by rw [Real.sqrt_sq hη_pos.le]
    exact (lintegral_mono hF_le).trans (hsum_le.trans hinner_le)
  have hmarkov := indepFun_markov_on_goodEvent (hD_meas p n k).aemeasurable hV_meas.aemeasurable
    (hD_indep p n k) hF_aem hG_meas zero_lt_one hε hη_pos hG_bound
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
  have hdiv : (ε ^ (1 : ℝ))⁻¹ * η = δ / 2 := by
    rw [Real.rpow_one]; dsimp only [η]; field_simp [hε.ne']
  linarith

private lemma ape_clt_fold_bf_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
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
    (hfHat_diff : ∀ p n k (j : ι), ∀ᵐ d ∂((P p).map (D p n k)), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι,
        Differentiable ℝ (fun t : ℝ ↦ fHatModel p n k d (coordUpdate x j t) z))
    (k : Fin K)
    (hA_f : IsBigOUniformENNReal P
      (fun p n ω ↦ apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))))
    (hE_f : IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))
        (condScore (p_P p))))
    (j : ι) :
    IsLittleOUniform P (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 j +
        condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2))) := by
  classical
  have hI_le (n : ℕ) := card_fold_le_fold hI_cover k n
  have hρ_aem (p : κ) (j' : ι) :=
    condScore_aemeasurable_snd_fold j' (hXZ p) (hp_aem p) (hp_cond p j')
  have hfP_map (p : κ) := fP_aemeasurable_snd_fold (p_P := p_P p) (hXZ p) (hfP_aem p)
  have hgradP_map (p : κ) (j' : ι) : AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
      condGrad (f_P p) xz.1 xz.2 j') (((P p).map (obs p 0)).map Prod.snd) :=
    aemeasurable_condGrad_of_diff j' (hXZ p) (hfP_aem p) (hfP_diff p j')
  have hP_Z_ac (p : κ) : volume.prod (P_Z p) ≪ ((P p).map (obs p 0)).map Prod.snd := by
    rw [hXZ p]
    exact prod_volume_ac_withDensity (hp_aem p)
      ((Measure.quasiMeasurePreserving_snd.ae (hp_cond p j)).mono fun _ h ↦ h.2 _)
  rw [isBigOUniformENNReal_iff] at hA_f
  rw [isLittleOUniformENNReal_iff] at hE_f
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := δ * ε ^ 2 / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨M_f, hMf_pos, N₁, hN₁⟩ := hA_f (δ / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hE_f η hη_pos (δ / 4) (by linarith)
  refine ⟨max N₁ N₂, fun n hn p ↦ ?_⟩
  let P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := (P p).map (obs p 0)
  let P_XZ := P_obs.map Prod.snd; let P_D := (P p).map (D p n k)
  let V : Ω → (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω i ↦ obs p i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas p i.1
  let g_b : Δ p n k → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d xz ↦
    condGrad (f_P p) xz.1 xz.2 j - condGrad (fHatModel p n k d) xz.1 xz.2 j +
      condScore (p_P p) xz.1 xz.2 j * (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)
  let F : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ := fun dv ↦
    (Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥(I n k), g_b dv.1 (dv.2 i).2
  have hF_eq (ω : Ω) : F (D p n k ω, V ω) = (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 j +
        condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) := by
    dsimp only [F, g_b, V]; rw [← Finset.sum_coe_sort (I n k)]
  simp only [Real.norm_eq_abs, ← hF_eq]
  have hgb_prod_j (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condGrad (f_P p) p'.2.1 p'.2.2 j' - condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j' +
          condScore (p_P p) p'.2.1 p'.2.2 j' *
            (f_P p p'.2.1 p'.2.2 - fHatModel p n k p'.1 p'.2.1 p'.2.2))
      (P_D.prod P_XZ) :=
    (((hgradP_map p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hgrad_fHat_aem p n k j')).add
      (((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (((hfP_map p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
          (hfHat_aem p n k)))
  have hgb_aem : AEMeasurable (Function.uncurry g_b) (P_D.prod P_XZ) := hgb_prod_j j
  have hF_aem : AEMeasurable F (P_D.prod ((P p).map V)) := by
    have hcoord (i : ↥(I n k)) : AEMeasurable
        (fun dv : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ↦ g_b dv.1 (dv.2 i).2)
        (P_D.prod ((P p).map V)) :=
      aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
        measurable_snd (I n k) i hgb_aem
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
  obtain ⟨fHat_m, N_fHat, hfm_meas, hNfHat_meas, hNfHat_zero, hfHat_slice⟩ :=
    exists_measurable_slice_null_set (hfHat_aem p n k)
  choose gHat_m N_gHat hgm_meas hNgHat_meas hNgHat_zero hgHat_slice using fun j' : ι ↦
    exists_measurable_slice_null_set (hgrad_fHat_aem p n k j')
  let N_gHatAll : Set (Δ p n k) := ⋃ j' : ι, N_gHat j'
  have hNgHatAll_meas : MeasurableSet N_gHatAll := MeasurableSet.iUnion hNgHat_meas
  have hNgHatAll_zero : P_D N_gHatAll = 0 := measure_iUnion_null hNgHat_zero
  have hf_diff_prod : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        (f_P p p'.2.1 p'.2.2 - fHatModel p n k p'.1 p'.2.1 p'.2.2) ^ 2)
      (P_D.prod P_XZ) :=
    (((hfP_map p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hfHat_aem p n k)).pow_const 2
  have hAf_ver : ∃ (L_f : Δ p n k → ℝ≥0∞) (N_f : Set (Δ p n k)),
      Measurable L_f ∧ MeasurableSet N_f ∧ P_D N_f = 0 ∧
      ∀ d ∉ N_f, apeErrorA_f P_obs (f_P p) (fHatModel p n k d) = L_f d := by
    obtain ⟨L_f, N_f0, hLf, hNf0, hNf0_zero, hEq⟩ := exists_measurable_lintegral_version
      (g := fun (d : Δ p n k) (xz : EuclideanSpace ℝ ι × 𝒵) ↦
        (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2) ^ 2) hf_diff_prod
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
  have hEf_ver : ∃ (L_Ef : Δ p n k → ℝ≥0∞) (N_Ef : Set (Δ p n k)),
      Measurable L_Ef ∧ MeasurableSet N_Ef ∧ P_D N_Ef = 0 ∧
      ∀ d ∉ N_Ef, apeErrorE_f P_obs (f_P p) (fHatModel p n k d) (condScore (p_P p)) = L_Ef d := by
    choose L_j N_j hLj hNj hNj0 hEqj using fun j' : ι ↦
      exists_measurable_lintegral_version
        (g := fun (d : Δ p n k) (xz : EuclideanSpace ℝ ι × 𝒵) ↦
          (condGrad (f_P p) xz.1 xz.2 j' - condGrad (fHatModel p n k d) xz.1 xz.2 j' +
            condScore (p_P p) xz.1 xz.2 j' *
              (f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)) ^ 2)
        ((hgb_prod_j j').pow_const 2)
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
  obtain ⟨L_f, N_f, hLf_meas, hNf_meas, hNf_zero, hLf_eq⟩ := hAf_ver
  obtain ⟨L_Ef, N_Ef, hLEf_meas, hNEf_meas, hNEf_zero, hLEf_eq⟩ := hEf_ver
  obtain ⟨hgb_m, N_gbsl, hgbm_meas, hNgbsl_meas, hNgbsl_zero, hgb_slice⟩ :=
    exists_measurable_slice_null_set hgb_aem
  have hdiff_null : P_D {d | ¬ ∀ᵐ z ∂(P_Z p), ∀ x : EuclideanSpace ℝ ι,
      Differentiable ℝ (fun t : ℝ ↦ fHatModel p n k d (coordUpdate x j t) z)} = 0 :=
    ae_iff.mp (hfHat_diff p n k j)
  obtain ⟨N_diff, hsub_diff, hNdiff_meas, hNdiff_zero⟩ :=
    exists_measurable_superset_of_null hdiff_null
  let N_all : Set (Δ p n k) := N_f ∪ N_Ef ∪ N_gbsl ∪ N_diff ∪ N_fHat
  have hNall_meas : MeasurableSet N_all :=
    (((hNf_meas.union hNEf_meas).union hNgbsl_meas).union hNdiff_meas).union hNfHat_meas
  have hNall_zero : P_D N_all = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_union_null hNf_zero hNEf_zero) hNgbsl_zero) hNdiff_zero) hNfHat_zero
  let G : Set (Δ p n k) :=
    {d | L_f d ≤ ENNReal.ofReal M_f ∧ L_Ef d ≤ ENNReal.ofReal η} \ N_all
  have hG_meas : MeasurableSet G :=
    ((measurableSet_le hLf_meas measurable_const).inter
      (measurableSet_le hLEf_meas measurable_const)).diff hNall_meas
  have hG_bound (d : Δ p n k) (hd : d ∈ G) :
      ∫⁻ v, ENNReal.ofReal (|F (d, v)| ^ (2 : ℝ)) ∂((P p).map V) ≤ ENNReal.ofReal η := by
    rcases hd with ⟨⟨hd_f, hd_Ef⟩, hd_N⟩
    have hd_Nf : d ∉ N_f := fun h ↦ hd_N (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hd_NEf : d ∉ N_Ef := fun h ↦ hd_N (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hd_Ngbsl : d ∉ N_gbsl := fun h ↦ hd_N (Or.inl (Or.inl (Or.inr h)))
    have hd_Ndiff : d ∉ N_diff := fun h ↦ hd_N (Or.inl (Or.inr h))
    have hd_NfHat : d ∉ N_fHat := fun h ↦ hd_N (Or.inr h)
    have hfHat_d : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ fHatModel p n k d xz.1 xz.2) P_XZ :=
      (hfm_meas.comp measurable_prodMk_left).aemeasurable.congr (hfHat_slice d hd_NfHat).symm
    have hf_d_aem : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ f_P p xz.1 xz.2 - fHatModel p n k d xz.1 xz.2)
        P_XZ :=
      (hfP_map p).sub hfHat_d
    have hgb_d_aem : AEMeasurable (fun xz ↦ g_b d xz) P_XZ :=
      (hgbm_meas.comp measurable_prodMk_left).aemeasurable.congr (hgb_slice d hd_Ngbsl).symm
    have hf_d_obs : AEMeasurable
        (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
          f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2) P_obs :=
      hf_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have hgb_d_obs : AEMeasurable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ g_b d yxz.2) P_obs :=
      hgb_d_aem.comp_quasiMeasurePreserving ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    change L_f d ≤ ENNReal.ofReal M_f at hd_f
    change L_Ef d ≤ ENNReal.ofReal η at hd_Ef
    rw [← hLf_eq d hd_Nf, apeErrorA_f_def] at hd_f
    rw [← hLEf_eq d hd_NEf, apeErrorE_f_def] at hd_Ef
    have hEf_j : ∫⁻ yxz, ENNReal.ofReal (g_b d yxz.2 ^ 2) ∂P_obs ≤ ENNReal.ofReal η :=
      (Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
        ((condGrad (f_P p) yxz.2.1 yxz.2.2 j' - condGrad (fHatModel p n k d) yxz.2.1 yxz.2.2 j' +
          condScore (p_P p) yxz.2.1 yxz.2.2 j' *
            (f_P p yxz.2.1 yxz.2.2 - fHatModel p n k d yxz.2.1 yxz.2.2)) ^ 2) ∂P_obs)
        (Finset.mem_univ j)).trans hd_Ef
    obtain ⟨-, -, hu_int, -⟩ :=
      integrable_of_lintegral_ofReal_sq_le hf_d_obs hMf_pos.le hd_f
    obtain ⟨-, hgb_sq_int, hgb_int, hgb_le⟩ :=
      integrable_of_lintegral_ofReal_sq_le hgb_d_obs hη_pos.le hEf_j
    have hd_fHat_diff : ∀ᵐ z ∂(P_Z p), ∀ x : EuclideanSpace ℝ ι,
        Differentiable ℝ (fun t : ℝ ↦ fHatModel p n k d (coordUpdate x j t) z) := by
      by_contra hnot; exact hd_Ndiff (hsub_diff hnot)
    let u : EuclideanSpace ℝ ι → 𝒵 → ℝ := fun x z ↦ f_P p x z - fHatModel p n k d x z
    have hu_aem : AEMeasurable (Function.uncurry u) (volume.prod (P_Z p)) :=
      hf_d_aem.mono_ac (hP_Z_ac p)
    have hu_diff : ∀ᵐ z ∂(P_Z p), ∀ x : EuclideanSpace ℝ ι,
        Differentiable ℝ (fun t : ℝ ↦ u (coordUpdate x j t) z) := by
      filter_upwards [hfP_diff p j, hd_fHat_diff] with z h1 h2 x
      exact (h1 x).sub (h2 x)
    have hgrad_ae : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        coordDeriv j (fun s ↦ u s yxz.2.2) yxz.2.1 +
          condScore (p_P p) yxz.2.1 yxz.2.2 j * u yxz.2.1 yxz.2.2) =ᵐ[P_obs]
        fun yxz ↦ g_b d yxz.2 := by
      have hboth_ae : ∀ᵐ z ∂(P_Z p),
          (∀ x, Differentiable ℝ (fun s ↦ f_P p (coordUpdate x j s) z)) ∧
            ∀ x, Differentiable ℝ (fun s ↦ fHatModel p n k d (coordUpdate x j s) z) :=
        (hfP_diff p j).and hd_fHat_diff
      have hxz_ae : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂P_XZ,
          (∀ x, Differentiable ℝ (fun s ↦ f_P p (coordUpdate x j s) xz.2)) ∧
            ∀ x, Differentiable ℝ (fun s ↦ fHatModel p n k d (coordUpdate x j s) xz.2) := by
        dsimp only [P_XZ, P_obs]; rw [hXZ p]
        exact (withDensity_absolutelyContinuous _ _).ae_le
          (Measure.quasiMeasurePreserving_snd.ae hboth_ae)
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hxz_ae] with yxz ⟨h1, h2⟩
      dsimp only [g_b, u]
      have h1' : DifferentiableAt ℝ (fun t ↦ f_P p (coordUpdate yxz.2.1 j t) yxz.2.2)
          (yxz.2.1 j) := (h1 yxz.2.1) (yxz.2.1 j)
      have h2' : DifferentiableAt ℝ
          (fun t ↦ fHatModel p n k d (coordUpdate yxz.2.1 j t) yxz.2.2) (yxz.2.1 j) :=
        (h2 yxz.2.1) (yxz.2.1 j)
      rw [condGrad_apply, condGrad_apply, coordDeriv_apply, coordDeriv_apply, coordDeriv_apply]
      change deriv ((fun t ↦ f_P p (coordUpdate yxz.2.1 j t) yxz.2.2) -
          fun t ↦ fHatModel p n k d (coordUpdate yxz.2.1 j t) yxz.2.2) (yxz.2.1 j) + _ = _
      rw [deriv_sub h1' h2']
    have hint_ibp : Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        coordDeriv j (fun s ↦ u s yxz.2.2) yxz.2.1 +
          condScore (p_P p) yxz.2.1 yxz.2.2 j * u yxz.2.1 yxz.2.2) P_obs :=
      hgb_int.congr hgrad_ae.symm
    have hmean0 : ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵, g_b d yxz.2 ∂P_obs = 0 := by
      rw [← integral_congr_ae hgrad_ae]
      exact integral_coordDeriv_add_condScore_mul_eq_zero_of_integrable j (hp_aem p) hu_aem
        (hXZ p) (hp_cond p j) hu_diff hu_int hint_ibp
    have hsq_bound := lintegral_sum_sq_infold_le (hobs_indep p) (hobs_ident p) (hobs_meas p)
      hgb_d_obs hgb_sq_int hmean0 n (hI_le n)
    have hF_abs_sq : (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal (|F (d, v)| ^ (2 : ℝ))) =
        fun v ↦ ENNReal.ofReal (((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥(I n k), g_b d (v i).2) ^ 2) := by
      ext v
      rw [Real.rpow_two]
      congr 1
      simp only [F, abs_mul, mul_pow, sq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hF_abs_sq]
    exact hsq_bound.trans (ENNReal.ofReal_le_ofReal hgb_le)
  have hmarkov := indepFun_markov_on_goodEvent (hD_meas p n k).aemeasurable hV_meas.aemeasurable
    (hD_indep p n k) hF_aem hG_meas two_pos hε hη_pos hG_bound
  have hbad : (P p).real {ω | D p n k ω ∉ G} < δ / 2 := by
    have hsub := mem_goodEvent_measureReal_sub (hD_meas p n k) (G := G) hNall_meas hNall_zero
      (B := fun ω ↦ ENNReal.ofReal M_f < apeErrorA_f P_obs (f_P p) (fHatModel p n k (D p n k ω)) ∨
        ENNReal.ofReal η < apeErrorE_f P_obs (f_P p) (fHatModel p n k (D p n k ω))
          (condScore (p_P p))) fun ω hω ↦ by
      by_cases hmem : D p n k ω ∈ N_all
      · exact Or.inl hmem
      · refine Or.inr ?_
        by_contra hnone
        push Not at hnone
        have hd_Nf : D p n k ω ∉ N_f := fun h ↦ hmem (Or.inl (Or.inl (Or.inl (Or.inl h))))
        have hd_NEf : D p n k ω ∉ N_Ef := fun h ↦ hmem (Or.inl (Or.inl (Or.inl (Or.inr h))))
        rw [hLf_eq _ hd_Nf] at hnone
        rw [hLEf_eq _ hd_NEf] at hnone
        exact hω ⟨hnone, hmem⟩
    have hunion : (P p).real {ω |
        ENNReal.ofReal M_f < apeErrorA_f P_obs (f_P p) (fHatModel p n k (D p n k ω)) ∨
        ENNReal.ofReal η < apeErrorE_f P_obs (f_P p) (fHatModel p n k (D p n k ω))
          (condScore (p_P p))} ≤
        (P p).real {ω | ENNReal.ofReal M_f <
          apeErrorA_f P_obs (f_P p) (fHatModel p n k (D p n k ω))} +
        (P p).real {ω | ENNReal.ofReal η <
          apeErrorE_f P_obs (f_P p) (fHatModel p n k (D p n k ω)) (condScore (p_P p))} := by
      rw [Set.ofPred_or]
      exact measureReal_union_le _ _
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn) p
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn) p
    linarith
  have hdiv : (ε ^ (2 : ℝ))⁻¹ * η = δ / 4 := by
    rw [Real.rpow_two]; dsimp only [η]; field_simp [hε.ne']
  linarith

private lemma ape_clt_fold_brho_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hY_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1)
      ((P p).map (obs p 0)))
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hfP_ce : ∀ p, ((P p).map (obs p 0))[fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[(P p).map (obs p 0)]
      fun yxz ↦ f_P p yxz.2.1 yxz.2.2)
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
    (j : ι) :
    IsLittleOUniform P (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j) *
      ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2)) := by
  classical
  have hI_le (n : ℕ) := card_fold_le_fold hI_cover k n
  have hρ_aem (p : κ) (j' : ι) :=
    condScore_aemeasurable_snd_fold j' (hXZ p) (hp_aem p) (hp_cond p j')
  have hfP_map (p : κ) := fP_aemeasurable_snd_fold (p_P := p_P p) (hXZ p) (hfP_aem p)
  rw [isLittleOUniformENNReal_iff] at hE_ρ
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := δ * ε ^ 2 / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hE_ρ η hη_pos (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩
  let P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := (P p).map (obs p 0)
  let P_XZ := P_obs.map Prod.snd; let P_D := (P p).map (D p n k)
  let V : Ω → (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω i ↦ obs p i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas p i.1
  let g_c : Δ p n k → ℝ × EuclideanSpace ℝ ι × 𝒵 → ℝ := fun d yxz ↦
    (condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j) *
      (yxz.1 - f_P p yxz.2.1 yxz.2.2)
  let F : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → ℝ := fun dv ↦
    (Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥(I n k), g_c dv.1 (dv.2 i)
  have hF_eq (ω : Ω) : F (D p n k ω, V ω) = (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j) *
      ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) := by
    dsimp only [F, g_c, V]; rw [← Finset.sum_coe_sort (I n k)]
  simp only [Real.norm_eq_abs, ← hF_eq]
  have hgc_prod_j (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
        (condScore (p_P p) p'.2.2.1 p'.2.2.2 j' -
          rhoHatModel p n k p'.1 p'.2.2.1 p'.2.2.2 j') *
          (p'.2.1 - f_P p p'.2.2.1 p'.2.2.2))
      (P_D.prod P_obs) := by
    have hqmp_snd :
        QuasiMeasurePreserving (Prod.map id (Prod.snd : ℝ × EuclideanSpace ℝ ι × 𝒵 → _))
          (P_D.prod P_obs) (P_D.prod P_XZ) :=
      (QuasiMeasurePreserving.id _).prodMap ⟨measurable_snd.aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
    have h1 : AEMeasurable
        (fun p' : Δ p n k × (ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          condScore (p_P p) p'.2.2.1 p'.2.2.2 j' -
            rhoHatModel p n k p'.1 p'.2.2.1 p'.2.2.2 j')
        (P_D.prod P_obs) :=
      (((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
        (hrhoHat_aem p n k j')).comp_quasiMeasurePreserving hqmp_snd
    have h2 : AEMeasurable
        (fun p' : Δ p n k × (ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          p'.2.1 - f_P p p'.2.2.1 p'.2.2.2) (P_D.prod P_obs) :=
      (measurable_fst.comp measurable_snd).aemeasurable.sub
        (((hfP_map p).comp_quasiMeasurePreserving
          ⟨measurable_snd.aemeasurable,
            Measure.AbsolutelyContinuous.rfl⟩).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
    exact h1.mul h2
  have hgc_aem : AEMeasurable (Function.uncurry g_c) (P_D.prod P_obs) := hgc_prod_j j
  have hF_aem : AEMeasurable F (P_D.prod ((P p).map V)) := by
    have hcoord (i : ↥(I n k)) : AEMeasurable
        (fun dv : Δ p n k × (↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ↦ g_c dv.1 (dv.2 i))
        (P_D.prod ((P p).map V)) :=
      aemeasurable_prod_eval_infold (hD_meas p n k) (hobs_meas p) (hobs_ident p)
        measurable_id (I n k) i (by simpa using hgc_aem)
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
  have hEρ_ver : ∃ (L_Eρ : Δ p n k → ℝ≥0∞) (N_Eρ : Set (Δ p n k)),
      Measurable L_Eρ ∧ MeasurableSet N_Eρ ∧ P_D N_Eρ = 0 ∧
      ∀ d ∉ N_Eρ, apeErrorE_rho_obs P_obs (f_P p) (condScore (p_P p)) (rhoHatModel p n k d) =
        L_Eρ d := by
    choose L_j N_j hLj hNj hNj0 hEqj using fun j' : ι ↦
      exists_measurable_lintegral_version
        (g := fun (d : Δ p n k) (yxz : ℝ × EuclideanSpace ℝ ι × 𝒵) ↦
          ((condScore (p_P p) yxz.2.1 yxz.2.2 j' -
            rhoHatModel p n k d yxz.2.1 yxz.2.2 j') *
            (yxz.1 - f_P p yxz.2.1 yxz.2.2)) ^ 2)
        ((hgc_prod_j j').pow_const 2)
    refine ⟨fun d ↦ Finset.univ.sup fun j' ↦ L_j j' d, ⋃ j' : ι, N_j j',
      measurable_finset_sup_ennreal Finset.univ fun j' _ ↦ hLj j',
      MeasurableSet.iUnion hNj, measure_iUnion_null hNj0, fun d hd ↦ ?_⟩
    rw [apeErrorE_rho_obs_def]
    refine Finset.sup_congr rfl fun j' _ ↦ ?_
    have hnot : d ∉ N_j j' := fun h ↦ hd (Set.mem_iUnion.mpr ⟨j', h⟩)
    rw [← hEqj j' d hnot]
    refine lintegral_congr_ae (.of_forall fun yxz ↦ ?_)
    simp only [mul_pow]
  obtain ⟨L_Eρ, N_Eρ, hLEρ_meas, hNEρ_meas, hNEρ_zero, hLEρ_eq⟩ := hEρ_ver
  have hrho_diff_prod (j' : ι) : AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condScore (p_P p) p'.2.1 p'.2.2 j' - rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j')
      (P_D.prod P_XZ) :=
    ((hρ_aem p j').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hrhoHat_aem p n k j')
  choose hrho_m N_rsl hrhom_meas hNrsl_meas hNrsl_zero hrho_slice using fun j' : ι ↦
    exists_measurable_slice_null_set (hrho_diff_prod j')
  obtain ⟨hgc_m, N_gcsl, hgcm_meas, hNgcsl_meas, hNgcsl_zero, hgc_slice⟩ :=
    exists_measurable_slice_null_set hgc_aem
  let N_rall : Set (Δ p n k) := ⋃ j' : ι, N_rsl j'
  have hNrall_meas : MeasurableSet N_rall := MeasurableSet.iUnion hNrsl_meas
  have hNrall_zero : P_D N_rall = 0 := measure_iUnion_null hNrsl_zero
  let N_all : Set (Δ p n k) := N_Eρ ∪ N_rall ∪ N_gcsl
  have hNall_meas : MeasurableSet N_all :=
    (hNEρ_meas.union hNrall_meas).union hNgcsl_meas
  have hNall_zero : P_D N_all = 0 :=
    measure_union_null (measure_union_null hNEρ_zero hNrall_zero) hNgcsl_zero
  let G : Set (Δ p n k) := {d | L_Eρ d ≤ ENNReal.ofReal η} \ N_all
  have hG_meas : MeasurableSet G :=
    (measurableSet_le hLEρ_meas measurable_const).diff hNall_meas
  have hG_bound (d : Δ p n k) (hd : d ∈ G) :
      ∫⁻ v, ENNReal.ofReal (|F (d, v)| ^ (2 : ℝ)) ∂((P p).map V) ≤ ENNReal.ofReal η := by
    rcases hd with ⟨hd_Eρ, hd_N⟩
    have hd_NEρ : d ∉ N_Eρ := fun h ↦ hd_N (Or.inl (Or.inl h))
    have hd_Nrall : d ∉ N_rall := fun h ↦ hd_N (Or.inl (Or.inr h))
    have hd_Ngcsl : d ∉ N_gcsl := fun h ↦ hd_N (Or.inr h)
    have hrho_d_aem (j' : ι) : AEMeasurable
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦
          condScore (p_P p) xz.1 xz.2 j' - rhoHatModel p n k d xz.1 xz.2 j') P_XZ :=
      ((hrhom_meas j').comp measurable_prodMk_left).aemeasurable.congr
        (hrho_slice j' d (fun h ↦ hd_Nrall (Set.mem_iUnion.mpr ⟨j', h⟩))).symm
    have hgc_d_aem : AEMeasurable (fun yxz ↦ g_c d yxz) P_obs :=
      (hgcm_meas.comp measurable_prodMk_left).aemeasurable.congr (hgc_slice d hd_Ngcsl).symm
    have heq_obs := apeErrorE_rho_eq_obs (hξ_sq p) hrho_d_aem
    change L_Eρ d ≤ ENNReal.ofReal η at hd_Eρ
    rw [← hLEρ_eq d hd_NEρ, ← heq_obs] at hd_Eρ
    have hEρ_j : ∫⁻ yxz, ENNReal.ofReal (g_c d yxz ^ 2) ∂P_obs ≤ ENNReal.ofReal η := by
      have h1 : ∫⁻ yxz, ENNReal.ofReal (g_c d yxz ^ 2) ∂P_obs ≤
          apeErrorE_rho_obs P_obs (f_P p) (condScore (p_P p)) (rhoHatModel p n k d) := by
        rw [apeErrorE_rho_obs_def]
        have hfin := Finset.le_sup (f := fun j' : ι ↦ ∫⁻ yxz, ENNReal.ofReal
          ((condScore (p_P p) yxz.2.1 yxz.2.2 j' - rhoHatModel p n k d yxz.2.1 yxz.2.2 j') ^ 2 *
            (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ∂P_obs) (Finset.mem_univ j)
        simpa only [g_c, mul_pow] using hfin
      exact h1.trans (heq_obs ▸ hd_Eρ)
    obtain ⟨-, hgc_sq_int, hgc_int, hgc_le⟩ :=
      integrable_of_lintegral_ofReal_sq_le hgc_d_aem hη_pos.le hEρ_j
    have hint_comm : Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        (yxz.1 - f_P p yxz.2.1 yxz.2.2) *
          (condScore (p_P p) yxz.2.1 yxz.2.2 j - rhoHatModel p n k d yxz.2.1 yxz.2.2 j)) P_obs :=
      hgc_int.congr (.of_forall fun yxz ↦ mul_comm _ _)
    have hmean0 : ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵, g_c d yxz ∂P_obs = 0 := by
      have heq_int : ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵, g_c d yxz ∂P_obs =
          ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵, (yxz.1 - f_P p yxz.2.1 yxz.2.2) *
            (condScore (p_P p) yxz.2.1 yxz.2.2 j -
              rhoHatModel p n k d yxz.2.1 yxz.2.2 j) ∂P_obs :=
        integral_congr_ae (.of_forall fun yxz ↦ mul_comm _ _)
      rw [heq_int]
      exact integral_sub_mul_eq_zero_of_condExp_eq (hY_int p) (hfP_map p) (hfP_ce p)
        (hrho_d_aem j) hint_comm
    have hsq_bound := lintegral_sum_sq_infold_le (hobs_indep p) (hobs_ident p) (hobs_meas p)
      hgc_d_aem hgc_sq_int hmean0 n (hI_le n)
    have hF_abs_sq : (fun v : ↥(I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        ENNReal.ofReal (|F (d, v)| ^ (2 : ℝ))) =
        fun v ↦ ENNReal.ofReal (((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥(I n k), g_c d (v i)) ^ 2) := by
      ext v
      rw [Real.rpow_two]
      congr 1
      simp only [F, abs_mul, mul_pow, sq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hF_abs_sq]
    exact hsq_bound.trans (ENNReal.ofReal_le_ofReal hgc_le)
  have hmarkov := indepFun_markov_on_goodEvent (hD_meas p n k).aemeasurable hV_meas.aemeasurable
    (hD_indep p n k) hF_aem hG_meas two_pos hε hη_pos hG_bound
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
  have hdiv : (ε ^ (2 : ℝ))⁻¹ * η = δ / 2 := by
    rw [Real.rpow_two]; dsimp only [η]; field_simp [hε.ne']
  linarith

/-- Foldwise uniform `o_𝒫(1)` convergence of all three remainder terms `a^{(n,k)}_j`,
`b_f^{(n,k)}_j`, and `b_\rho^{(n,k)}_j` appearing in `R_{P,j}^{(n,k)}` in Theorem 2. -/
theorem ape_clt_fold_remainder_isLittleO {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ} (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hY_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1)
      ((P p).map (obs p 0)))
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hfP_ce : ∀ p, ((P p).map (obs p 0))[fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[(P p).map (obs p 0)]
      fun yxz ↦ f_P p yxz.2.1 yxz.2.2)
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
    (hfHat_diff : ∀ p n k (j : ι), ∀ᵐ d ∂((P p).map (D p n k)), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι,
        Differentiable ℝ (fun t : ℝ ↦ fHatModel p n k d (coordUpdate x j t) z))
    (k : Fin K)
    (hA_f : IsBigOUniformENNReal P
      (fun p n ω ↦ apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))))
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
    (j : ι) :
    IsLittleOUniform P (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j) *
      (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
        fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ∧
    IsLittleOUniform P (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 j +
        condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2))) ∧
    IsLittleOUniform P (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
      (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
        rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j) *
      ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2)) :=
  ⟨ape_clt_fold_a_isLittleO hI_cover hobs_meas hobs_ident hXZ hp_aem hfP_aem hp_cond
      hD_meas hD_indep fHatModel rhoHatModel hfHat_aem hrhoHat_aem k hA_prod j,
   ape_clt_fold_bf_isLittleO hI_cover hobs_meas hobs_indep hobs_ident hXZ hp_aem hfP_aem
      hp_cond hfP_diff hD_meas hD_indep fHatModel hfHat_aem hgrad_fHat_aem hfHat_diff k hA_f hE_f j,
   ape_clt_fold_brho_isLittleO hI_cover hobs_meas hobs_indep hobs_ident hY_int hξ_sq hfP_ce hXZ
      hp_aem hfP_aem hp_cond hD_meas hD_indep rhoHatModel hrhoHat_aem k hE_ρ j⟩

end Papers.arxiv_2308_09207
