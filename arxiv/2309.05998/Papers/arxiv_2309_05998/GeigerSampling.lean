module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2309_05998.GeigerLineage

import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
import TauCeti.Probability.Independence.InfinitePi

/-!
# Geiger's Leftmost Surviving Ancestral Lineage Sampling for Bellman–Harris Trees

Formalizes Section 6 (Theorem 6.1, Equation (6.1)) of Jan Lukas Igelbrink and Jasper
Ischebeck, *Ancestral reproductive bias
in continuous-time branching trees under various sampling schemes* (`arXiv:2309.05998`,
`II.tex:336-355`), building on the ancestral marker selection
definitions and `cons` decompositions in `Papers/arxiv_2309_05998/GeigerLineage.lean`.

## Main declarations

- `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq`,
  `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq_of_offspringMean`,
  `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq_of_one_le`: joint law of `(J, T_1, ...,
  T_J, L_1, ..., L_J, K_1, ..., K_J)` (Theorem 6.1, Equation (6.1)).
- `Papers.arxiv_2309_05998.exists_bhGeiger_witness`: concrete non-vacuity witness showing
  positive joint mass both at `k = ![1, 0]` and at `k = ![0, 0]`.

## Source correspondence

- `II.tex`: Section 6 (Theorem 6.1, `II.tex:336-355`).

## Formalization Notes

- `II.tex:345` writes `k_i \in \{1, \ldots, \ell_i - 1\}`, omitting `k_i = 0` (which occurs with
  positive probability whenever the surviving sibling has the minimal marker, as in `Figure 3` /
  `geiger.tikz` and `Lemma 6.2` `k < \ell`). `measure_bhGeiger_lineage_eq` proves
  Equation (6.1) for all `k i < ℓ i`, and `measure_bhGeiger_lineage_eq_of_one_le`
  specializes to `1 ≤ k i ∧ k i ≤ ℓ i - 1`.
- `II.tex:348` writes `\tau_{j+1} \ge T`; we use the strict renewal slice `bhRenewalSlice T j`
  (`\tau_j \le T < \tau_{j+1}`) matching `B_u \le T < D_u`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

/-! ### 2. Joint ancestral lineage law for Geiger's leftmost surviving individual -/

section MainTheorem

private def geigerLineageCons {α : Type*} (j : ℕ) [Add α] (t : α) (x : Fin j → α) :
    Fin (j + 1) → α := Fin.cons t (fun i ↦ t + x i)

private lemma measurable_geigerLineageCons (j : ℕ) :
    Measurable (fun p : ℝ≥0 × (Fin j → ℝ≥0) ↦ geigerLineageCons j p.1 p.2) :=
  measurable_pi_iff.mpr fun k ↦ Fin.cases measurable_fst
    (fun i ↦ measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)) k

private lemma bhLineageTimesLen_cons_eq' (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ) (v : List ℕ) :
    bhLineageTimesLen (j + 1) ω (c :: v) =
      geigerLineageCons j (ω []).2 (bhLineageTimesLen j (bhShift [c] ω) v) := by
  ext k; refine Fin.cases ?_ ?_ k <;> simp [geigerLineageCons]

private lemma bhRenewalVec_cons_eq' (j : ℕ) (ξ : ℕ → ℝ≥0) :
    bhRenewalVec (j + 1) ξ =
      geigerLineageCons j (ξ 0) (bhRenewalVec j (fun r ↦ ξ (r + 1))) := by
  ext k; refine Fin.cases ?_ ?_ k <;> simp [geigerLineageCons]

private lemma bhLineageOffspringLen_cons_eq_iff' (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ)
    (v : List ℕ) (ℓ : Fin (j + 1) → ℕ) :
    bhLineageOffspringLen (j + 1) ω (c :: v) = ℓ ↔
      (ω []).1 = ℓ 0 ∧ bhLineageOffspringLen j (bhShift [c] ω) v = fun i ↦ ℓ i.succ := by
  rw [funext_iff, Fin.forall_fin_succ, funext_iff]; simp

private def bhEraseRootMarker (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) := (ω.1, fun w ↦ if w = [] then 0 else ω.2 w)

private lemma measurable_bhEraseRootMarker : Measurable bhEraseRootMarker :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun w ↦ by
    rcases w with _ | ⟨a, tl⟩; · exact measurable_const
    · exact (measurable_pi_apply (a :: tl)).comp measurable_snd)

private lemma measurable_extinctProb_of_measurable {α : Type*} [MeasurableSpace α]
    (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : α → ℝ≥0} (hf : Measurable f) :
    Measurable fun x : α ↦ (bhTreeMeasure ν μ) {ω₁ | bhPopSize ω₁ (f x) = 0} := by
  let S : Set (α × (List ℕ → ℕ × ℝ≥0)) := {q | bhPopSize q.2 (f q.1) = 0}
  have hset : MeasurableSet S :=
    (measurable_uncurry_bhPopSize.comp (measurable_snd.prodMk (hf.comp measurable_fst)))
      (measurableSet_singleton 0)
  rw [show (fun x : α ↦ (bhTreeMeasure ν μ) {ω₁ | bhPopSize ω₁ (f x) = 0}) =
      fun x ↦ ∫⁻ ω₁, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, ω₁) ∂(bhTreeMeasure ν μ) from
    funext fun x ↦ by
      have h1 := @lintegral_indicator_const _ _ (bhTreeMeasure ν μ) (Prod.mk x ⁻¹' S)
        (hset.preimage measurable_prodMk_left) 1
      rw [one_mul] at h1; exact h1.symm]
  exact (measurable_const.indicator hset).lintegral_prod_right'

private def bhGeigerEvent (T : ℝ≥0) (j : ℕ) (A : Set (Fin j → ℝ≥0)) (ℓ : Fin j → ℕ)
    (k : Fin j → ℕ) : Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :=
  {ω | 0 < bhPopSize ω.1 T ∧ (bhGeigerPicked T ω).length = j ∧
    bhLineageTimesLen j ω.1 (bhGeigerPicked T ω) ∈ A ∧
    bhLineageOffspringLen j ω.1 (bhGeigerPicked T ω) = ℓ ∧
    (fun i : Fin j ↦ bhGeigerLeftSiblings T ω i.1) = k}

private lemma measurableSet_bhGeigerEvent (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin j → ℕ) (k : Fin j → ℕ) :
    MeasurableSet (bhGeigerEvent T j A ℓ k) := by
  have hm_times : Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
      bhLineageTimesLen j ω.1 (bhGeigerPicked T ω) := fun S hS ↦ by
    rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
          bhLineageTimesLen j ω.1 (bhGeigerPicked T ω)) ⁻¹' S =
        ⋃ u : List ℕ, {ω | bhGeigerPicked T ω = u} ∩ {ω | bhLineageTimesLen j ω.1 u ∈ S} from by
      ext ω; simp]
    exact MeasurableSet.iUnion fun u ↦ (measurableSet_bhGeigerPicked_eq T u).inter
      (measurable_fst ((measurable_bhLineageTimesLen j u) hS))
  have hm_off : Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
      bhLineageOffspringLen j ω.1 (bhGeigerPicked T ω) := fun S hS ↦ by
    rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
          bhLineageOffspringLen j ω.1 (bhGeigerPicked T ω)) ⁻¹' S =
        ⋃ u : List ℕ, {ω | bhGeigerPicked T ω = u} ∩
          {ω | bhLineageOffspringLen j ω.1 u ∈ S} from by ext ω; simp]
    exact MeasurableSet.iUnion fun u ↦ (measurableSet_bhGeigerPicked_eq T u).inter
      (measurable_fst ((measurable_bhLineageOffspringLen j u) hS))
  exact (measurable_fst ((measurable_bhPopSize T) measurableSet_Ioi)).inter
    ((((TauCeti.measurable_list_length.comp (measurable_bhGeigerPicked T))
        (measurableSet_singleton j))).inter
      ((hm_times hA).inter ((hm_off (measurableSet_singleton ℓ)).inter
        ((measurable_pi_iff.mpr fun i ↦ measurable_bhGeigerLeftSiblings T i.1)
          (measurableSet_singleton k)))))

private lemma bhEraseRootMarker_preimage_bhGeigerEvent (T : ℝ≥0) (j : ℕ)
    (A : Set (Fin j → ℝ≥0)) (ℓ : Fin j → ℕ) (k : Fin j → ℕ) :
    bhEraseRootMarker ⁻¹' bhGeigerEvent T j A ℓ k = bhGeigerEvent T j A ℓ k := by
  ext ω; simp only [Set.mem_preimage, bhGeigerEvent, bhEraseRootMarker, Set.mem_ofPred_eq,
    bhGeigerPicked_eraseRoot]
  refine and_congr_right fun _ ↦ and_congr_right fun hlen ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [show (fun i : Fin j ↦
        bhGeigerLeftSiblings T (ω.1, fun w ↦ if w = [] then 0 else ω.2 w) i.1) =
      fun i : Fin j ↦ bhGeigerLeftSiblings T ω i.1 from
    funext fun i ↦ bhGeigerLeftSiblings_eraseRoot_of_lt T (hlen ▸ i.2)]

private lemma indepFun_prod_right_of_indepFun' {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  have hYZ : IndepFun Y Z P := hXYZ.comp measurable_snd measurable_id
  let μL : Measure (β × γ) := (P.restrict (X ⁻¹' A)).map (fun ω ↦ (Y ω, Z ω))
  let μR : Measure (β × γ) := P (X ⁻¹' A) • P.map (fun ω ↦ (Y ω, Z ω))
  have hfinR : IsFiniteMeasure μR := ⟨by simp [μR]⟩
  have heq : μL = μR := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩
      rw [Measure.map_apply (hY.prodMk hZ) (hS₁.prod hS₂), Measure.restrict_apply' (hX hA),
        smul_apply, smul_eq_mul, Measure.map_apply (hY.prodMk hZ) (hS₁.prod hS₂),
        show (fun ω ↦ (Y ω, Z ω)) ⁻¹' (S₁ ×ˢ S₂) ∩ X ⁻¹' A =
          (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ S₁) ∩ Z ⁻¹' S₂ from by ext ω; simp; tauto,
        hXYZ.measure_inter_preimage_eq_mul (A ×ˢ S₁) S₂ (hA.prod hS₁) hS₂,
        show (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ S₁) = X ⁻¹' A ∩ Y ⁻¹' S₁ from rfl,
        hXY.measure_inter_preimage_eq_mul A S₁ hA hS₁,
        show (fun ω ↦ (Y ω, Z ω)) ⁻¹' (S₁ ×ˢ S₂) = Y ⁻¹' S₁ ∩ Z ⁻¹' S₂ from rfl,
        hYZ.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂, mul_assoc]
    · simp [μL, μR, Measure.map_apply (hY.prodMk hZ) MeasurableSet.univ,
        Measure.restrict_apply' (hX hA)]
  have hB_eq := congrArg (fun m : Measure (β × γ) ↦ m B) heq
  rwa [Measure.map_apply (hY.prodMk hZ) hB, Measure.restrict_apply' (hX hA),
    smul_apply, smul_eq_mul, Measure.map_apply (hY.prodMk hZ) hB, Set.inter_comm] at hB_eq

private lemma iIndepFun_prodMk_of_indepFun' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {X : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i}
    (hX_ind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hY_ind : iIndepFun Y P) (hY_meas : ∀ i, Measurable (Y i))
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  classical
  let π (i : ι) : Set (Set Ω) := {s | ∃ (A : Set (α i)) (B : Set (β i)),
    MeasurableSet A ∧ MeasurableSet B ∧ s = (fun ω ↦ (X i ω, Y i ω)) ⁻¹' (A ×ˢ B)}
  have hpi : ∀ i, IsPiSystem (π i) := by
    rintro i _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen : ∀ i, MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance =
      MeasurableSpace.generateFrom (π i) := fun i ↦ by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]; congr 1; ext s
    simp only [π, Set.mem_image, Set.mem_ofPred_eq, Set.mem_image2]
    exact ⟨by rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩,
      by rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩⟩
  refine iIndepSets.iIndep (fun i ↦ ((hX_meas i).prodMk (hY_meas i)).comap_le) π hpi hgen ?_
  rw [iIndepSets_iff]; intro S f hf
  choose A B hA hB hf_eq using fun i : S ↦ hf i.1 i.2
  have hf_rew (i : S) : f i.1 = X i.1 ⁻¹' A i ∩ Y i.1 ⁻¹' B i := by rw [hf_eq i]; ext ω; simp
  let AX : Set (∀ i, α i) := (S : Set ι).pi fun i ↦ if hi : i ∈ S then A ⟨i, hi⟩ else Set.univ
  let BY : Set (∀ i, β i) := (S : Set ι).pi fun i ↦ if hi : i ∈ S then B ⟨i, hi⟩ else Set.univ
  have hAX_m : MeasurableSet AX := MeasurableSet.pi S.countable_toSet fun i hi ↦ by
    simp only [Finset.mem_coe] at hi; simp [hi, hA ⟨i, hi⟩]
  have hBY_m : MeasurableSet BY := MeasurableSet.pi S.countable_toSet fun i hi ↦ by
    simp only [Finset.mem_coe] at hi; simp [hi, hB ⟨i, hi⟩]
  have hS_eq : (⋂ i ∈ S, f i) = (fun ω i ↦ X i ω) ⁻¹' AX ∩ (fun ω i ↦ Y i ω) ⁻¹' BY := by
    ext ω; simp only [AX, BY, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
      Finset.mem_coe]
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
    · have := h i hi; rw [hf_rew ⟨i, hi⟩] at this; simpa [hi] using this.1
    · have := h i hi; rw [hf_rew ⟨i, hi⟩] at this; simpa [hi] using this.2
    · rw [hf_rew ⟨i, hi⟩]; exact ⟨by simpa [hi] using h1 i hi, by simpa [hi] using h2 i hi⟩
  rw [hS_eq, hXY.measure_inter_preimage_eq_mul AX BY hAX_m hBY_m,
    show (fun ω i ↦ X i ω) ⁻¹' AX = ⋂ i ∈ S, X i ⁻¹'
      if hi : i ∈ S then A ⟨i, hi⟩ else Set.univ from by ext ω; simp [AX],
    show (fun ω i ↦ Y i ω) ⁻¹' BY = ⋂ i ∈ S, Y i ⁻¹'
      if hi : i ∈ S then B ⟨i, hi⟩ else Set.univ from by ext ω; simp [BY],
    hX_ind.measure_inter_preimage_eq_mul S fun i hi ↦ by simp [hi, hA ⟨i, hi⟩],
    hY_ind.measure_inter_preimage_eq_mul S fun i hi ↦ by simp [hi, hB ⟨i, hi⟩],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hXYi : IndepFun (X i) (Y i) P := hXY.comp (measurable_pi_apply i) (measurable_pi_apply i)
  rw [hf_rew ⟨i, hi⟩, hXYi.measure_inter_preimage_eq_mul (A ⟨i, hi⟩) (B ⟨i, hi⟩)
    (hA ⟨i, hi⟩) (hB ⟨i, hi⟩)]
  simp [hi]

private lemma iIndepFun_of_map_eq' {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure (ℕ → β)} {f : Ω → ℕ → β} (hf : Measurable f)
    (hmap : P.map f = Q) (hQ : iIndepFun (fun c (y : ℕ → β) ↦ y c) Q) :
    iIndepFun (fun c ω ↦ f ω c) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro F sets hsets
  have hFm : MeasurableSet (⋂ c ∈ F, (fun y : ℕ → β ↦ y c) ⁻¹' sets c) :=
    Finset.measurableSet_biInter F fun c hc ↦ (measurable_pi_apply c) (hsets c hc)
  rw [show (⋂ c ∈ F, (fun ω ↦ f ω c) ⁻¹' sets c) =
        f ⁻¹' (⋂ c ∈ F, (fun y : ℕ → β ↦ y c) ⁻¹' sets c) from by ext ω; simp,
      ← Measure.map_apply hf hFm, hmap, hQ.measure_inter_preimage_eq_mul F hsets]
  exact Finset.prod_congr rfl fun c hc ↦ by
    rw [show (fun ω ↦ f ω c) ⁻¹' sets c = f ⁻¹' ((fun y ↦ y c) ⁻¹' sets c) from rfl,
      ← Measure.map_apply hf ((measurable_pi_apply c) (hsets c hc)), hmap]

private lemma bhRootSubtree_geiger_laws (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) :
    let P := bhUnifMeasure ν μ
    let X : ℕ → (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) :=
      fun c ω ↦ bhEraseRootMarker (bhUnifShift [c] ω)
    let N : ℕ → (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → ℕ := bhRootChildPop t
    let U : ℕ → (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → ℝ := fun c ω ↦ ω.2 [c]
    iIndepFun (fun c ω ↦ (X c ω, N c ω)) P ∧
      (∀ c, IdentDistrib (fun ω ↦ (X c ω, N c ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P) ∧
      iIndepFun U P ∧ (∀ c, HasLaw (U c) (uniformMeasure 0 1) P) ∧
      IndepFun (fun ω c ↦ (X c ω, N c ω)) (fun ω c ↦ U c ω) P ∧
      (∀ c, P.map (X c) = P.map bhEraseRootMarker) ∧
      (∀ c, P {ω | N c ω = 0} = bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ t = 0}) := by
  intro P X N U
  let P₁ := bhTreeMeasure ν μ
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  have hmap_fst : P.map Prod.fst = P₁ := by
    dsimp only [P, P₁]; rw [bhUnifMeasure_def, Measure.map_fst_prod]; simp
  have hmap_snd : P.map Prod.snd = P₂ := by
    dsimp only [P, P₂]; rw [bhUnifMeasure_def, Measure.map_snd_prod]; simp
  have hfst_snd_ind : IndepFun (Prod.fst : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → _) Prod.snd P := by
    dsimp only [P]; rw [bhUnifMeasure_def]; exact indepFun_prod measurable_id measurable_id
  let M₂ : (List ℕ → ℝ) → (ℕ → List ℕ → ℝ) := fun ω₂ c w ↦ if w = [] then 0 else ω₂ (c :: w)
  have hM₂_meas : Measurable M₂ := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun w ↦ by
    by_cases hw : w = [] <;> simp only [M₂, hw, ↓reduceIte]
    exacts [measurable_const, measurable_pi_apply (c :: w)]
  have hU₂_meas : Measurable (fun ω₂ : List ℕ → ℝ ↦ fun c : ℕ ↦ ω₂ [c]) :=
    measurable_pi_iff.mpr fun c ↦ measurable_pi_apply [c]
  have hU_M₂_ind : IndepFun (fun ω₂ : List ℕ → ℝ ↦ fun c : ℕ ↦ ω₂ [c]) M₂ P₂ := by
    let S_U : Set (List ℕ) := Set.range fun c : ℕ ↦ [c]
    let S_M : Set (List ℕ) := Set.range fun p : ℕ × {w : List ℕ // w ≠ []} ↦ p.1 :: p.2.1
    have hdisj : Disjoint S_U S_M := Set.disjoint_left.mpr fun _ ⟨c, h1⟩ ⟨⟨d, ⟨w, hw⟩⟩, h2⟩ ↦
      hw (List.cons.inj (h1.trans h2.symm)).2.symm
    let ψ : (↥S_M → ℝ) → ℕ → List ℕ → ℝ := fun y c w ↦
      if hw : w = [] then 0 else y ⟨c :: w, ⟨c, ⟨w, hw⟩⟩, rfl⟩
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun w ↦ by
      by_cases hw : w = [] <;> simp only [ψ, hw, ↓reduceDIte]
      exacts [measurable_const, measurable_pi_apply _]
    have hcomp := (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : List ℕ ↦ uniformMeasure 0 1) hdisj).comp
      (measurable_pi_iff.mpr fun c : ℕ ↦ measurable_pi_apply (⟨[c], c, rfl⟩ : ↥S_U)) hψ
    rwa [show ψ ∘ S_M.domRestrict = M₂ from funext fun ω₂ ↦ funext fun c ↦ funext fun w ↦ by
      by_cases hw : w = [] <;> simp [ψ, M₂, hw]] at hcomp
  let R : (List ℕ → ℕ × ℝ≥0) → (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) :=
    fun ω₁ ↦ (ω₁ [], fun c ↦ bhShift [c] ω₁)
  have hR_meas : Measurable R :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun c ↦ measurable_bhShift [c])
  let S_tree : ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) → (ℕ → List ℕ → ℕ × ℝ≥0) :=
    fun ω c ↦ bhShift [c] ω.1
  have hS_tree_meas : Measurable S_tree :=
    measurable_pi_iff.mpr fun c ↦ (measurable_bhShift [c]).comp measurable_fst
  have hS_tree_map : P.map S_tree = Measure.infinitePi fun _ : ℕ ↦ P₁ := by
    rw [show S_tree = Prod.snd ∘ R ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd (hR_meas.comp measurable_fst),
      ← Measure.map_map hR_meas measurable_fst, hmap_fst, bhTreeMeasure_map_root_shift,
      Measure.map_snd_prod]; simp; rfl
  have hU_meas : ∀ c, Measurable (U c) := fun c ↦ (measurable_pi_apply [c]).comp measurable_snd
  have hX_meas : ∀ c, Measurable (X c) := fun c ↦
    measurable_bhEraseRootMarker.comp (measurable_bhUnifShift [c])
  have hM₂_ind_P₂ : iIndepFun (fun c (ω₂ : List ℕ → ℝ) ↦ M₂ ω₂ c) P₂ := by
    let s : ℕ → Set (List ℕ) := fun c ↦ {u | ∃ w ≠ [], u = c :: w}
    let φ : ∀ c, (↥(s c) → ℝ) → List ℕ → ℝ := fun c y w ↦
      if hw : w = [] then 0 else y ⟨c :: w, w, hw, rfl⟩
    have hφ_m : ∀ c, Measurable (φ c) := fun c ↦ measurable_pi_iff.mpr fun w ↦ by
      by_cases hw : w = [] <;> simp only [φ, hw, ↓reduceDIte]
      exacts [measurable_const, measurable_pi_apply _]
    have hφ_eq : ∀ c, φ c ∘ (s c).domRestrict = fun ω₂ : List ℕ → ℝ ↦ M₂ ω₂ c := fun c ↦
      funext fun ω₂ ↦ funext fun w ↦ by by_cases hw : w = [] <;> simp [φ, M₂, hw]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro F sets hsets
    induction F using Finset.induction_on with
    | empty => simp
    | @insert c₀ F' hc₀ ih =>
      have hdisj' : Disjoint (s c₀) (⋃ c ∈ F', s c) := Set.disjoint_iUnion_right.mpr fun c ↦
        Set.disjoint_iUnion_right.mpr fun hc ↦ Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩
          ⟨_, _, h2⟩ ↦ hc₀ ((List.cons.inj (h1.symm.trans h2)).1 ▸ hc)
      let proj (c : F') : (↥(⋃ d ∈ F', s d) → ℝ) → ↥(s c.1) → ℝ :=
        fun y x ↦ y ⟨x.1, Set.mem_biUnion c.2 x.2⟩
      have hproj : ∀ c : F', Measurable (proj c) := fun c ↦
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      let ψ : (↥(⋃ c ∈ F', s c) → ℝ) → ∀ c : F', List ℕ → ℝ := fun y c ↦ φ c.1 (proj c y)
      have hψ_m : Measurable ψ := measurable_pi_iff.mpr fun c ↦ (hφ_m c.1).comp (hproj c)
      have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : List ℕ ↦ uniformMeasure 0 1) hdisj').comp (hφ_m c₀) hψ_m
      have hψ_pre : (ψ ∘ (⋃ c ∈ F', s c).domRestrict) ⁻¹'
            (Set.pi Set.univ fun c : F' ↦ sets c.1) =
          ⋂ c ∈ F', (fun ω₂ : List ℕ → ℝ ↦ M₂ ω₂ c) ⁻¹' sets c := by
        ext ω₂; simp only [Function.comp_apply, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
          forall_true_left, Subtype.forall, Set.mem_iInter]
        refine forall₂_congr fun c hc ↦ ?_
        have h1 : ψ ((⋃ c ∈ F', s c).domRestrict ω₂) ⟨c, hc⟩ = (φ c ∘ (s c).domRestrict) ω₂ := rfl
        rw [h1, hφ_eq c]
      have hpi_m : MeasurableSet (Set.pi Set.univ fun c : F' ↦ sets c.1) :=
        MeasurableSet.pi Set.countable_univ fun c _ ↦ hsets c.1 (Finset.mem_insert_of_mem c.2)
      rw [Finset.set_biInter_insert, Finset.prod_insert hc₀, ← hφ_eq c₀, ← hψ_pre,
        hind.measure_inter_preimage_eq_mul _ _
          (hsets c₀ (Finset.mem_insert_self c₀ F')) hpi_m,
        hψ_pre, ih fun c hc ↦ hsets c (Finset.mem_insert_of_mem hc)]
  have hX_map_eval : ∀ c, P.map (X c) = P.map bhEraseRootMarker := fun c ↦ by
    rw [show X c = bhEraseRootMarker ∘ bhUnifShift [c] from rfl,
      ← Measure.map_map measurable_bhEraseRootMarker (measurable_bhUnifShift [c]),
      bhUnifMeasure_map_bhUnifShift]
  have hM₂_ind_map : iIndepFun (fun c (y : ℕ → List ℕ → ℝ) ↦ y c) (P₂.map M₂) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro F sets hsets
    rw [Measure.map_apply hM₂_meas
        (Finset.measurableSet_biInter F fun c hc ↦ (measurable_pi_apply c) (hsets c hc))]
    convert hM₂_ind_P₂.measure_inter_preimage_eq_mul F hsets using 1
    · congr 1; ext ω₂; simp
    · exact Finset.prod_congr rfl fun c hc ↦ by
        rw [Measure.map_apply hM₂_meas ((measurable_pi_apply c) (hsets c hc))]; rfl
  have hX_ind : iIndepFun X P := iIndepFun_prodMk_of_indepFun'
    (iIndepFun_of_map_eq' hS_tree_meas hS_tree_map (iIndepFun_eval_infinitePi _))
    (fun c ↦ (measurable_bhShift [c]).comp measurable_fst)
    (iIndepFun_of_map_eq' (hM₂_meas.comp measurable_snd) (by
      rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ fun c w ↦
            if w = [] then 0 else (bhUnifShift [c] ω).2 w) = M₂ ∘ Prod.snd from rfl,
        ← Measure.map_map hM₂_meas measurable_snd, hmap_snd]) hM₂_ind_map)
    (fun c ↦ (measurable_pi_apply c).comp (hM₂_meas.comp measurable_snd))
    (hfst_snd_ind.comp (measurable_pi_iff.mpr fun c ↦ measurable_bhShift [c]) hM₂_meas)
  have hmap_U :
      P.map (fun ω c ↦ ω.2 [c]) = Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1 := by
    rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ fun c : ℕ ↦ ω.2 [c]) =
        (fun ω₂ : List ℕ → ℝ ↦ fun c : ℕ ↦ ω₂ [c]) ∘ Prod.snd from rfl,
      ← Measure.map_map hU₂_meas measurable_snd, hmap_snd]
    exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ List.singleton_inj.mp h
  have hU_ind : iIndepFun U P := by
    rw [show U = fun c (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) ↦ ω.2 [c] from rfl,
      iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas, hmap_U]
    refine congrArg Measure.infinitePi (funext fun c ↦ ?_)
    have hm_eval_U : Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
        fun k : ℕ ↦ ω.2 [k] :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply [k]).comp measurable_snd
    rw [show U c = (fun z : ℕ → ℝ ↦ z c) ∘ (fun ω ↦ fun k : ℕ ↦ ω.2 [k]) from rfl,
      ← Measure.map_map (f := fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ fun k : ℕ ↦ ω.2 [k])
        (g := fun z : ℕ → ℝ ↦ z c) (measurable_pi_apply c) hm_eval_U,
      hmap_U, Measure.infinitePi_map_eval]
  have hXNU_ind : IndepFun (fun ω c ↦ (X c ω, N c ω)) (fun ω c ↦ U c ω) P := by
    have hm_reg : Measurable (fun p : (ℕ → List ℕ → ℕ × ℝ≥0) × (ℕ → List ℕ → ℝ) ↦
        fun c ↦ ((p.1 c, p.2 c), bhPopSize (p.1 c) t)) :=
      measurable_pi_iff.mpr fun c ↦ (((measurable_pi_apply c).comp measurable_fst).prodMk
        ((measurable_pi_apply c).comp measurable_snd)).prodMk
        ((measurable_bhPopSize t).comp ((measurable_pi_apply c).comp measurable_fst))
    have hind_M_U : IndepFun (fun ω ↦ M₂ ω.2) (fun ω ↦ fun c : ℕ ↦ ω.2 [c]) P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S₁ S₂ hS₁ hS₂
      rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ M₂ ω.2) ⁻¹' S₁ ∩
            (fun ω ↦ fun c : ℕ ↦ ω.2 [c]) ⁻¹' S₂ =
          Prod.snd ⁻¹' (M₂ ⁻¹' S₁ ∩ (fun ω₂ : List ℕ → ℝ ↦ fun c : ℕ ↦ ω₂ [c]) ⁻¹' S₂) from rfl,
        show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ M₂ ω.2) ⁻¹' S₁ =
          Prod.snd ⁻¹' (M₂ ⁻¹' S₁) from rfl,
        show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ fun c : ℕ ↦ ω.2 [c]) ⁻¹' S₂ =
          Prod.snd ⁻¹' ((fun ω₂ : List ℕ → ℝ ↦ fun c : ℕ ↦ ω₂ [c]) ⁻¹' S₂) from rfl,
        ← Measure.map_apply measurable_snd ((hM₂_meas hS₁).inter (hU₂_meas hS₂)),
        ← Measure.map_apply measurable_snd (hM₂_meas hS₁),
        ← Measure.map_apply measurable_snd (hU₂_meas hS₂), hmap_snd]
      exact hU_M₂_ind.symm.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    exact (((indepFun_prod_right_of_indepFun' (measurable_pi_iff.mpr hU_meas)
      (hM₂_meas.comp measurable_snd) hS_tree_meas hind_M_U.symm
      ((hfst_snd_ind.comp (measurable_pi_iff.mpr fun c ↦ measurable_bhShift [c])
        (hU₂_meas.prodMk hM₂_meas)).symm)).comp measurable_id measurable_swap).symm).comp
      hm_reg measurable_id
  refine ⟨hX_ind.comp (fun _ x ↦ (x, bhPopSize x.1 t))
      (fun _ ↦ measurable_id.prodMk ((measurable_bhPopSize t).comp measurable_fst)),
    fun c ↦ (⟨(hX_meas c).aemeasurable, (hX_meas 0).aemeasurable,
      (hX_map_eval c).trans (hX_map_eval 0).symm⟩ : IdentDistrib (X c) (X 0) P P).comp
      (measurable_id.prodMk ((measurable_bhPopSize t).comp measurable_fst)),
    hU_ind,
    fun c ↦ ⟨(hU_meas c).aemeasurable, by
      rw [show U c = (fun ω₂ : List ℕ → ℝ ↦ ω₂ [c]) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply [c]) measurable_snd, hmap_snd,
        Measure.infinitePi_map_eval]⟩,
    hXNU_ind, hX_map_eval, fun c ↦ by
      rw [show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | N c ω = 0} =
          S_tree ⁻¹' ((fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦ g c) ⁻¹'
            ((fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ bhPopSize ω₁ t) ⁻¹' {0})) from rfl,
        ← Measure.map_apply hS_tree_meas
          ((measurable_pi_apply c) ((measurable_bhPopSize t) (measurableSet_singleton 0))),
        hS_tree_map, ← Measure.map_apply (measurable_pi_apply c)
          ((measurable_bhPopSize t) (measurableSet_singleton 0)), Measure.infinitePi_map_eval]
      rfl⟩

private abbrev GeigerRootDomain : Type :=
  (ℕ × ℝ≥0) × ((ℕ → ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ))) × (ℕ → ℝ))

private def geigerRootU (c : ℕ) (q : GeigerRootDomain) : ℝ := q.2.2 c

private def geigerRootN (T : ℝ≥0) (c : ℕ) (q : GeigerRootDomain) : ℕ :=
  bhPopSize (q.2.1 c).1 (T - q.1.2)

private lemma measurable_geigerRootU (c : ℕ) : Measurable (geigerRootU c) :=
  (measurable_pi_apply c).comp (measurable_snd.comp measurable_snd)

private lemma measurable_bhPopSize_comp {α : Type*} [MeasurableSpace α]
    {f₁ : α → List ℕ → ℕ × ℝ≥0} {f₂ : α → ℝ≥0} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun x ↦ bhPopSize (f₁ x) (f₂ x) :=
  measurable_uncurry_bhPopSize.comp (hf₁.prodMk hf₂)

private lemma measurable_geigerRootN (T : ℝ≥0) (c : ℕ) : Measurable (geigerRootN T c) :=
  measurable_bhPopSize_comp
    (measurable_fst.comp ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd)))
    (measurable_const.sub (measurable_snd.comp measurable_fst))

private def geigerSubEventSet (T : ℝ≥0) (j : ℕ) (A : Set (Fin (j + 1) → ℝ≥0))
    (ℓ : Fin (j + 1) → ℕ) (k : Fin (j + 1) → ℕ) (c₀ : ℕ) : Set GeigerRootDomain :=
  {q | q.2.1 c₀ ∈ bhGeigerEvent (T - q.1.2) j {x | geigerLineageCons j q.1.2 x ∈ A}
    (fun i ↦ ℓ i.succ) (fun i ↦ k i.succ)}

private def geigerSubEventPiece (T : ℝ≥0) (j : ℕ) (A : Set (Fin (j + 1) → ℝ≥0))
    (ℓ : Fin (j + 1) → ℕ) (k : Fin (j + 1) → ℕ) (c₀ : ℕ) (u : List ℕ) : Set GeigerRootDomain :=
  {q : GeigerRootDomain | bhGeigerPicked (T - q.1.2) (q.2.1 c₀) = u} ∩
  {q : GeigerRootDomain | 0 < bhPopSize (q.2.1 c₀).1 (T - q.1.2)} ∩
  {_q : GeigerRootDomain | u.length = j} ∩
  {q : GeigerRootDomain | geigerLineageCons j q.1.2 (bhLineageTimesLen j (q.2.1 c₀).1 u) ∈ A} ∩
  {q : GeigerRootDomain | bhLineageOffspringLen j (q.2.1 c₀).1 u = fun i ↦ ℓ i.succ} ∩
  {q : GeigerRootDomain | (fun i : Fin j ↦
    ((Finset.range ((q.2.1 c₀).1 (u.take i.1)).1).filter fun c ↦
      (q.2.1 c₀).2 (u.take i.1 ++ [c]) < (q.2.1 c₀).2 (u.take (i.1 + 1))).card) =
    fun i ↦ k i.succ}

private def geigerRootStepSet (T : ℝ≥0) (j : ℕ) (A : Set (Fin (j + 1) → ℝ≥0))
    (ℓ : Fin (j + 1) → ℕ) (k : Fin (j + 1) → ℕ) : Set GeigerRootDomain :=
  (((((fun q : GeigerRootDomain ↦ q.1.1) ⁻¹' {ℓ 0}) ∩
     ((fun q : GeigerRootDomain ↦ q.1.2) ⁻¹' Iic T)) ∩
    ((fun q : GeigerRootDomain ↦ ∑ c ∈ Finset.range (ℓ 0), geigerRootN T c q) ⁻¹' Ioi 0)) ∩
   (geigerLeftCount (ℓ 0) geigerRootU (geigerRootN T) ⁻¹' {k 0})) ∩
  ⋃ c₀ : ℕ,
    (geigerArgmin (ℓ 0) geigerRootU (geigerRootN T) ⁻¹' {c₀}) ∩
    geigerSubEventSet T j A ℓ k c₀

private lemma measurableSet_geigerSubEvent_piece (T : ℝ≥0) (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ) (k : Fin (j + 1) → ℕ) (c₀ : ℕ) (u : List ℕ) :
    MeasurableSet (geigerSubEventPiece T j A ℓ k c₀ u) := by
  have hm_sub : Measurable fun q : GeigerRootDomain ↦ T - q.1.2 :=
    measurable_const.sub (measurable_snd.comp measurable_fst)
  have hc₀_fst : Measurable fun q : GeigerRootDomain ↦ (q.2.1 c₀).1 :=
    measurable_fst.comp ((measurable_pi_apply c₀).comp (measurable_fst.comp measurable_snd))
  have hc₀_snd : Measurable fun q : GeigerRootDomain ↦ (q.2.1 c₀).2 :=
    measurable_snd.comp ((measurable_pi_apply c₀).comp (measurable_fst.comp measurable_snd))
  have hm_sib_i : ∀ i : Fin j, Measurable fun q : GeigerRootDomain ↦
      ((Finset.range ((q.2.1 c₀).1 (u.take i.1)).1).filter fun c ↦
        (q.2.1 c₀).2 (u.take i.1 ++ [c]) < (q.2.1 c₀).2 (u.take (i.1 + 1))).card := fun i ↦
    measurable_to_countable' fun m ↦ by
      change MeasurableSet {q : GeigerRootDomain |
        ((Finset.range ((q.2.1 c₀).1 (u.take i.1)).1).filter fun c ↦
          (q.2.1 c₀).2 (u.take i.1 ++ [c]) < (q.2.1 c₀).2 (u.take (i.1 + 1))).card = m}
      rw [show {q : GeigerRootDomain |
            ((Finset.range ((q.2.1 c₀).1 (u.take i.1)).1).filter fun c ↦
              (q.2.1 c₀).2 (u.take i.1 ++ [c]) < (q.2.1 c₀).2 (u.take (i.1 + 1))).card = m} =
          ⋃ n : ℕ, {q : GeigerRootDomain | ((q.2.1 c₀).1 (u.take i.1)).1 = n} ∩
            {q : GeigerRootDomain | ((Finset.range n).filter fun c ↦
              (q.2.1 c₀).2 (u.take i.1 ++ [c]) <
                (q.2.1 c₀).2 (u.take (i.1 + 1))).card = m} from by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hm ↦ ⟨_, rfl, hm⟩, fun ⟨n, hn, hm⟩ ↦ hn ▸ hm⟩]
      have hm_card (n : ℕ) : Measurable fun ω₂ : List ℕ → ℝ ↦
          ((Finset.range n).filter fun c ↦
            ω₂ (u.take i.1 ++ [c]) < ω₂ (u.take (i.1 + 1))).card := by
        rw [show (fun ω₂ : List ℕ → ℝ ↦ ((Finset.range n).filter fun c ↦
              ω₂ (u.take i.1 ++ [c]) < ω₂ (u.take (i.1 + 1))).card) =
            fun ω₂ ↦ ∑ c ∈ Finset.range n,
              if ω₂ (u.take i.1 ++ [c]) < ω₂ (u.take (i.1 + 1)) then 1 else 0 from
          funext fun ω₂ ↦ Finset.card_filter _ _]
        exact Finset.measurable_sum _ fun c _ ↦ Measurable.ite
          (measurableSet_lt (measurable_pi_apply (u.take i.1 ++ [c]))
            (measurable_pi_apply (u.take (i.1 + 1)))) measurable_const measurable_const
      exact MeasurableSet.iUnion fun n ↦
        ((measurable_fst.comp ((measurable_pi_apply (u.take i.1)).comp hc₀_fst))
          (measurableSet_singleton n)).inter
          (((hm_card n).comp hc₀_snd) (measurableSet_singleton m))
  exact (((((measurableSet_bhGeigerPicked_apply_eq hc₀_fst hc₀_snd hm_sub u).inter
      ((measurable_bhPopSize_comp hc₀_fst hm_sub) measurableSet_Ioi)).inter
      (if h : u.length = j then by simp [h] else by simp [h])).inter
    (((measurable_geigerLineageCons j).comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_bhLineageTimesLen j u).comp hc₀_fst))) hA)).inter
    (((measurable_bhLineageOffspringLen j u).comp hc₀_fst) (measurableSet_singleton _))).inter
    ((measurable_pi_iff.mpr hm_sib_i) (measurableSet_singleton _))

private lemma measurableSet_geigerRootStepSet (T : ℝ≥0) (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ) (k : Fin (j + 1) → ℕ) :
    MeasurableSet (geigerRootStepSet T j A ℓ k) := by
  have hm_U : ∀ c ∈ Finset.range (ℓ 0), Measurable (geigerRootU c) :=
    fun c _ ↦ measurable_geigerRootU c
  have hm_N : ∀ c ∈ Finset.range (ℓ 0), Measurable (geigerRootN T c) :=
    fun c _ ↦ measurable_geigerRootN T c
  have hsub_m : ∀ c₀, MeasurableSet (geigerSubEventSet T j A ℓ k c₀) := fun c₀ ↦ by
    rw [show geigerSubEventSet T j A ℓ k c₀ =
        ⋃ u : List ℕ, geigerSubEventPiece T j A ℓ k c₀ u from by
      ext q; simp only [geigerSubEventSet, geigerSubEventPiece, bhGeigerEvent,
        bhGeigerLeftSiblings_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨_, ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩,
        fun ⟨_, ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩]
    exact MeasurableSet.iUnion fun u ↦ measurableSet_geigerSubEvent_piece T j hA ℓ k c₀ u
  exact (((((measurable_fst.comp measurable_fst) (measurableSet_singleton (ℓ 0))).inter
      ((measurable_snd.comp measurable_fst) measurableSet_Iic)).inter
    ((Finset.measurable_sum _ hm_N) measurableSet_Ioi)).inter
    ((measurable_geigerLeftCount (ℓ 0) hm_U hm_N) (measurableSet_singleton (k 0)))).inter
    (MeasurableSet.iUnion fun c₀ ↦
      ((measurable_geigerArgmin (ℓ 0) hm_U hm_N) (measurableSet_singleton c₀)).inter (hsub_m c₀))

private lemma measure_bhGeiger_rootStep (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ)
    {A : Set (Fin (j + 1) → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ)
    (k : Fin (j + 1) → ℕ) (hk₀ : k 0 < ℓ 0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤) :
    bhUnifMeasure ν μ (bhGeigerEvent T (j + 1) A ℓ k) =
      ν {ℓ 0} * ∫⁻ t₁ in Iic T,
        (bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ (T - t₁) = 0}) ^ k 0 *
          bhUnifMeasure ν μ
            (bhGeigerEvent (T - t₁) j {x | geigerLineageCons j t₁ x ∈ A}
              (fun i ↦ ℓ i.succ) (fun i ↦ k i.succ)) ∂μ := by
  let P := bhUnifMeasure ν μ; let P₁ := bhTreeMeasure ν μ
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  let ℓ₀ := ℓ 0; let k₀ := k 0; let ℓ' : Fin j → ℕ := fun i ↦ ℓ i.succ
  let k' : Fin j → ℕ := fun i ↦ k i.succ
  let A_slice : ℝ≥0 → Set (Fin j → ℝ≥0) := fun t₁ ↦ {x | geigerLineageCons j t₁ x ∈ A}
  have hA_slice_meas : ∀ t₁ : ℝ≥0, MeasurableSet (A_slice t₁) := fun t₁ ↦
    ((measurable_geigerLineageCons j).comp (measurable_const.prodMk measurable_id)) hA
  have hmap_f : P.map Prod.fst = P₁ := by
    dsimp only [P, P₁]; rw [bhUnifMeasure_def, Measure.map_fst_prod]; simp
  have hmap_s : P.map Prod.snd = P₂ := by
    dsimp only [P, P₂]; rw [bhUnifMeasure_def, Measure.map_snd_prod]; simp
  have hae_fin : ∀ᵐ ω ∂P, bhPopCount ω.1 T < ⊤ := by
    have hnull : P (Prod.fst ⁻¹' {ω₁ | ¬ bhBornCount ω₁ T < ⊤}) = 0 := by
      rw [show {ω₁ : List ℕ → ℕ × ℝ≥0 | ¬ bhBornCount ω₁ T < ⊤} =
            ((fun ω₁ ↦ bhBornCount ω₁ T) ⁻¹' Iio ⊤)ᶜ from rfl,
        ← Measure.map_apply measurable_fst (measurable_bhBornCount T measurableSet_Iio).compl,
        hmap_f]; exact ae_iff.mp hfin
    filter_upwards [ae_iff.mpr hnull] with ω hω
    exact (bhPopCount_le_bhBornCount ω.1 T).trans_lt hω
  have hae_inj : ∀ᵐ ω ∂P, Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1) := by
    have hmp : MeasurePreserving Prod.snd P P₂ := by
      dsimp only [P, P₂]; rw [bhUnifMeasure_def]; exact measurePreserving_snd
    have hU_ind :
        iIndepFun (fun (u : List ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) ↦ ω.2 u) P := by
      rw [show (fun (u : List ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) ↦ ω.2 u) =
          fun u ω ↦ (Prod.snd ω) u from rfl, iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro F sets hsets
      rw [show (⋂ u ∈ F, (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ ω.2 u) ⁻¹' sets u) =
            Prod.snd ⁻¹' (⋂ u ∈ F, (fun ω₂ : List ℕ → ℝ ↦ ω₂ u) ⁻¹' sets u) from by ext ω; simp,
        hmp.measure_preimage ((Finset.measurableSet_biInter F fun u hu ↦
          (measurable_pi_apply u) (hsets u hu))).nullMeasurableSet,
        (iIndepFun_eval_infinitePi (fun _ : List ℕ ↦ uniformMeasure 0 1))
          |>.measure_inter_preimage_eq_mul F hsets]
      exact Finset.prod_congr rfl fun u hu ↦ by
        rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ ω.2 u) ⁻¹' sets u =
            Prod.snd ⁻¹' ((fun ω₂ : List ℕ → ℝ ↦ ω₂ u) ⁻¹' sets u) from rfl,
          hmp.measure_preimage ((measurable_pi_apply u) (hsets u hu)).nullMeasurableSet]
    have hU_law : ∀ u : List ℕ,
        HasLaw (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ ω.2 u) (uniformMeasure 0 1) P :=
      fun u ↦ ⟨(measurable_pi_apply u).comp measurable_snd |>.aemeasurable, by
        rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ ω.2 u) =
            (fun ω₂ : List ℕ → ℝ ↦ ω₂ u) ∘ Prod.snd from rfl,
          ← Measure.map_map (measurable_pi_apply u) measurable_snd, hmap_s,
          Measure.infinitePi_map_eval]⟩
    filter_upwards [ae_pairwise_ne_of_iIndepFun_uniform hU_ind hU_law] with ω hpair c₁ _ c₂ _ hceq
    by_contra hne; exact hpair (fun h ↦ hne (List.singleton_inj.mp h)) hceq
  let Z_root : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → ℕ × ℝ≥0 := fun ω ↦ ω.1 []
  let R_full : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → GeigerRootDomain :=
    fun ω ↦ (ω.1 [], (fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]))
  have hZ_meas : Measurable Z_root := (measurable_pi_apply []).comp measurable_fst
  have hrest_meas : Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
      (fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) :=
    (measurable_pi_iff.mpr fun c ↦
      measurable_bhEraseRootMarker.comp (measurable_bhUnifShift [c])).prodMk
      (measurable_pi_iff.mpr fun c ↦ (measurable_pi_apply [c]).comp measurable_snd)
  have hR_full_meas : Measurable R_full := hZ_meas.prodMk hrest_meas
  have hae_eq : bhGeigerEvent T (j + 1) A ℓ k =ᵐ[P] R_full ⁻¹' geigerRootStepSet T j A ℓ k := by
    rw [ae_eq_set]
    have hnull : P {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | ¬ (bhPopCount ω.1 T < ⊤ ∧
        Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1))} = 0 :=
      ae_iff.mp (hae_fin.and hae_inj)
    have hiff : ∀ ω, bhPopCount ω.1 T < ⊤ →
        Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1) →
        (ω ∈ bhGeigerEvent T (j + 1) A ℓ k ↔ ω ∈ R_full ⁻¹' geigerRootStepSet T j A ℓ k) := by
      intro ω hfin_ω hinj_ω
      simp only [geigerRootStepSet, geigerRootN, geigerSubEventSet, R_full, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      constructor
      · intro ⟨hpos, hlen, htimes, hoff, hsib⟩
        have ht : (ω.1 []).2 ≤ T := by
          by_contra hnot; have hlt : T < (ω.1 []).2 := lt_of_not_ge hnot
          have hnil : bhGeigerPicked T ω = [] := bhGeigerPicked_eq_nil_of_lt_rootLifetime hlt
          simp [hnil] at hlen
        have hcons := bhGeigerPicked_cons ht hpos hfin_ω hinj_ω
        have hL0 : (ω.1 []).1 = ℓ₀ := by
          have h0 := congrFun hoff 0; rw [hcons] at h0; simpa [ℓ₀] using h0
        have hsum : 0 < ∑ c ∈ Finset.range ℓ₀, bhRootChildPop (T - (ω.1 []).2) c ω := by
          have hpop := bhPopSize_of_rootLifetime_le_of_lt_top ht hfin_ω; rwa [hpop, hL0] at hpos
        let c₀ := geigerArgmin ℓ₀ (fun c ω' ↦ ω'.2 [c]) (bhRootChildPop (T - (ω.1 []).2)) ω
        have hcons' : bhGeigerPicked T ω =
            c₀ :: bhGeigerPicked (T - (ω.1 []).2) (bhUnifShift [c₀] ω) := by
          simpa only [hL0, c₀] using hcons
        have hsib_all := bhGeigerLeftSiblings_cons ht hpos hfin_ω hinj_ω j; rw [hsib] at hsib_all
        have hsub_ev : bhUnifShift [c₀] ω ∈
            bhGeigerEvent (T - (ω.1 []).2) j (A_slice (ω.1 []).2) ℓ' k' := by
          refine ⟨pos_apply_geigerArgmin _ _ hsum, ?_, ?_, ?_, ?_⟩
          · rw [hcons', List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen
          · rw [hcons', bhLineageTimesLen_cons_eq'] at htimes; exact htimes
          · rw [hcons', bhLineageOffspringLen_cons_eq_iff'] at hoff; exact hoff.2
          · ext i; have hi := (congrFun hsib_all i.succ).symm; simpa [hL0, k', c₀] using hi
        rw [← bhEraseRootMarker_preimage_bhGeigerEvent] at hsub_ev
        refine ⟨⟨⟨⟨hL0, ht⟩, hsum⟩, ?_⟩, c₀, ?_, hsub_ev⟩
        · have hk0_l := (congrFun hsib_all 0).symm
          rw [hL0] at hk0_l
          have hk0_id : geigerLeftCount ℓ₀ geigerRootU (geigerRootN T)
              (ω.1 [], fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) =
              geigerLeftCount ℓ₀ (fun c ω' ↦ ω'.2 [c])
                (bhRootChildPop (T - (ω.1 []).2)) ω :=
            geigerLeftCount_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          exact hk0_id.trans hk0_l
        · have hc0_id : geigerArgmin ℓ₀ geigerRootU (geigerRootN T)
              (ω.1 [], fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) =
              c₀ :=
            geigerArgmin_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          exact hc0_id
      · rintro ⟨⟨⟨⟨hL0, ht⟩, hsum⟩, hk0_eq⟩, c₀, hc₀_eq, hsub⟩
        have hsub' : bhUnifShift [c₀] ω ∈ bhEraseRootMarker ⁻¹'
            bhGeigerEvent (T - (ω.1 []).2) j {x | geigerLineageCons j (ω.1 []).2 x ∈ A}
              (fun i ↦ ℓ i.succ) (fun i ↦ k i.succ) := hsub
        rw [bhEraseRootMarker_preimage_bhGeigerEvent] at hsub'
        rcases hsub' with ⟨hpos_sub, hlen_sub, htimes_sub, hoff_sub, hsib_sub⟩
        have hc₀_id : geigerArgmin (ℓ 0) (fun c ω' ↦ ω'.2 [c])
              (bhRootChildPop (T - (ω.1 []).2)) ω =
            geigerArgmin (ℓ 0) geigerRootU (geigerRootN T)
              (ω.1 [], fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) :=
          geigerArgmin_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        have hc₀' : geigerArgmin (ℓ 0) (fun c ω' ↦ ω'.2 [c])
            (bhRootChildPop (T - (ω.1 []).2)) ω = c₀ :=
          hc₀_id.trans hc₀_eq
        have hk0_id : geigerLeftCount (ℓ 0) (fun c ω' ↦ ω'.2 [c])
              (bhRootChildPop (T - (ω.1 []).2)) ω =
            geigerLeftCount (ℓ 0) geigerRootU (geigerRootN T)
              (ω.1 [], fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) :=
          geigerLeftCount_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        have hk0' : geigerLeftCount (ℓ 0) (fun c ω' ↦ ω'.2 [c])
            (bhRootChildPop (T - (ω.1 []).2)) ω = k₀ :=
          hk0_id.trans hk0_eq
        have hpop : 0 < ∑ c ∈ Finset.range ℓ₀, bhPopSize (bhShift [c] ω.1) (T - (ω.1 []).2) := by
          refine lt_of_lt_of_le hpos_sub
            (Finset.single_le_sum (f := fun c ↦ bhPopSize (bhShift [c] ω.1) (T - (ω.1 []).2))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr ?_))
          rw [← hc₀']
          exact geigerArgmin_lt (fun c ω' ↦ ω'.2 [c]) (bhRootChildPop (T - (ω.1 []).2)) hsum
        have hpos : 0 < bhPopSize ω.1 T := by
          rw [bhPopSize_of_rootLifetime_le_of_lt_top ht hfin_ω, hL0]; exact hpop
        have hcons' : bhGeigerPicked T ω =
            c₀ :: bhGeigerPicked (T - (ω.1 []).2) (bhUnifShift [c₀] ω) := by
          have hc := bhGeigerPicked_cons ht hpos hfin_ω hinj_ω
          dsimp only at hc; rw [hL0] at hc; exact hc₀' ▸ hc
        refine ⟨hpos, by rw [hcons', List.length_cons, hlen_sub],
          by rw [hcons', bhLineageTimesLen_cons_eq']; exact htimes_sub,
          by rw [hcons', bhLineageOffspringLen_cons_eq_iff']; exact ⟨hL0, hoff_sub⟩, ?_⟩
        rw [bhGeigerLeftSiblings_cons ht hpos hfin_ω hinj_ω j]
        ext i; refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]; rw [hL0]; exact hk0'
        · intro r; simp only [Fin.cons_succ]; rw [hL0, hc₀']; exact congrFun hsib_sub r
    refine ⟨measure_mono_null ?_ hnull, measure_mono_null ?_ hnull⟩
    · intro ω hx hn; exact hx.2 ((hiff ω hn.1 hn.2).mp hx.1)
    · intro ω hx hn; exact hx.2 ((hiff ω hn.1 hn.2).mpr hx.1)
  let E_sub : ℝ≥0 → Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) := fun t₁ ↦
    {ω | 0 < ∑ c ∈ Finset.range ℓ₀, bhRootChildPop (T - t₁) c ω ∧
      geigerLeftCount ℓ₀ (fun c ω' ↦ ω'.2 [c]) (bhRootChildPop (T - t₁)) ω = k₀ ∧
      bhEraseRootMarker
        (bhUnifShift [geigerArgmin ℓ₀ (fun c ω' ↦ ω'.2 [c]) (bhRootChildPop (T - t₁)) ω] ω) ∈
        bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k'}
  have hE_sub_val : ∀ t₁ : ℝ≥0, P (E_sub t₁) =
      (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ *
        P (bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k') := fun t₁ ↦ by
    obtain ⟨hXN_ind, hXN_id, hU_ind, hU_law, hXNU_ind, hX_map, hN_zero⟩ :=
      bhRootSubtree_geiger_laws ν μ (T - t₁)
    let X := fun c ω ↦ bhEraseRootMarker (bhUnifShift [c] ω)
    let N := bhRootChildPop (T - t₁)
    let U : ℕ → (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → ℝ := fun c ω ↦ ω.2 [c]
    let B := bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k'
    have hB : MeasurableSet B := measurableSet_bhGeigerEvent (T - t₁) j (hA_slice_meas t₁) ℓ' k'
    let D (c₀ : ℕ) : Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :=
      {ω | 0 < ∑ c ∈ Finset.range ℓ₀, N c ω ∧ geigerArgmin ℓ₀ U N ω = c₀ ∧
        geigerLeftCount ℓ₀ U N ω = k₀ ∧ X c₀ ω ∈ B}
    have hpart : E_sub t₁ = ⋃ c₀ ∈ Finset.range ℓ₀, D c₀ := by
      ext ω; simp only [E_sub, D, X, N, U, B, ℓ₀, k₀, ℓ', k', A_slice, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨hsum, hk0, hBω⟩ ↦ ⟨geigerArgmin ℓ₀ U N ω, geigerArgmin_lt U N hsum,
        hsum, rfl, hk0, by dsimp only [U, N]; exact hBω⟩,
        fun ⟨_, _, hsum, heq_c₀, hk0, hBω⟩ ↦ ⟨hsum, hk0, heq_c₀.symm ▸ hBω⟩⟩
    have hD_meas : ∀ c₀ ∈ Finset.range ℓ₀, MeasurableSet (D c₀) := fun c₀ _ ↦
      ((Finset.measurable_sum _ fun c _ ↦ measurable_bhRootChildPop (T - t₁) c)
        measurableSet_Ioi).inter
        (((measurable_geigerArgmin ℓ₀ (fun c _ ↦ (measurable_pi_apply [c]).comp measurable_snd)
            (fun c _ ↦ measurable_bhRootChildPop (T - t₁) c)) (measurableSet_singleton c₀)).inter
          (((measurable_geigerLeftCount ℓ₀
            (fun c _ ↦ (measurable_pi_apply [c]).comp measurable_snd)
            (fun c _ ↦ measurable_bhRootChildPop (T - t₁) c)) (measurableSet_singleton k₀)).inter
            ((measurable_bhEraseRootMarker.comp (measurable_bhUnifShift [c₀])) hB)))
    have hD_val : ∀ c₀ ∈ Finset.range ℓ₀,
        P (D c₀) = (ℓ₀ : ℝ≥0∞)⁻¹ * (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ * P B := by
      intro c₀ hc₀
      have hsymm := measure_geigerArgmin_eq_and_geigerLeftCount_eq
        hXN_ind hXN_id hU_ind hU_law hXNU_ind (Finset.mem_range.mp hc₀) hk₀ hB
      have hBX0 : P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} = P B := by
        rw [show {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} =
              (fun ω ↦ bhEraseRootMarker (bhUnifShift [0] ω)) ⁻¹' B from by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, bhGeigerEvent, X,
              bhEraseRootMarker, N, bhRootChildPop_def]; exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩,
          ← Measure.map_apply (f := fun ω ↦ bhEraseRootMarker (bhUnifShift [0] ω))
            (measurable_bhEraseRootMarker.comp (measurable_bhUnifShift [0])) hB,
          hX_map 0, Measure.map_apply measurable_bhEraseRootMarker hB,
          bhEraseRootMarker_preimage_bhGeigerEvent]
      rwa [hN_zero 0, hBX0] at hsymm
    rw [show P (E_sub t₁) = P (⋃ c₀ ∈ Finset.range ℓ₀, D c₀) from congrArg P hpart,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω (ha : ω ∈ D a)
        (hb : ω ∈ D b) ↦ hab (ha.2.1.symm.trans hb.2.1)) hD_meas,
      Finset.sum_congr rfl hD_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hk₀).ne') (ENNReal.natCast_ne_top ℓ₀), one_mul]
  have hZ_rest_ind : IndepFun Z_root
      (fun ω ↦ (fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c])) P := by
    let R_tree : (List ℕ → ℕ × ℝ≥0) → (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) :=
      fun ω₁ ↦ (ω₁ [], fun c ↦ bhShift [c] ω₁)
    have hR_tree_m : Measurable R_tree :=
      (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun c ↦ measurable_bhShift [c])
    have hfst_snd : IndepFun (Prod.fst : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → _) Prod.snd P := by
      dsimp only [P]; rw [bhUnifMeasure_def]; exact indepFun_prod measurable_id measurable_id
    have hZ_ST : IndepFun Z_root (fun ω c ↦ bhShift [c] ω.1) P := by
      have hZ_R : IndepFun Prod.fst Prod.snd (P₁.map R_tree) := by
        rw [bhTreeMeasure_map_root_shift]; exact indepFun_prod measurable_id measurable_id
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S₁ S₂ hS₁ hS₂
      rw [show Z_root ⁻¹' S₁ ∩ (fun ω c ↦ bhShift [c] ω.1) ⁻¹' S₂ =
            (R_tree ∘ Prod.fst) ⁻¹' (Prod.fst ⁻¹' S₁ ∩ Prod.snd ⁻¹' S₂) from rfl,
        show Z_root ⁻¹' S₁ = (R_tree ∘ Prod.fst) ⁻¹' (Prod.fst ⁻¹' S₁) from rfl,
        show (fun ω c ↦ bhShift [c] ω.1) ⁻¹' S₂ =
          (R_tree ∘ Prod.fst) ⁻¹' (Prod.snd ⁻¹' S₂) from rfl,
        ← Measure.map_apply (hR_tree_m.comp measurable_fst)
          ((measurable_fst hS₁).inter (measurable_snd hS₂)),
        ← Measure.map_apply (hR_tree_m.comp measurable_fst) (measurable_fst hS₁),
        ← Measure.map_apply (hR_tree_m.comp measurable_fst) (measurable_snd hS₂),
        ← Measure.map_map hR_tree_m measurable_fst, hmap_f]
      exact hZ_R.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    have hm_post : Measurable fun p : (ℕ → List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
        (fun c ↦ (p.1 c, fun w ↦ if w = [] then 0 else p.2 (c :: w)), fun c ↦ p.2 [c]) :=
      (measurable_pi_iff.mpr fun c ↦ ((measurable_pi_apply c).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun w ↦ by
          rcases w with _ | ⟨a, tl⟩; · exact measurable_const
          · exact (measurable_pi_apply (c :: a :: tl)).comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun c ↦ (measurable_pi_apply [c]).comp measurable_snd)
    exact (indepFun_prod_right_of_indepFun' hZ_meas
      (measurable_pi_iff.mpr fun c ↦ (measurable_bhShift [c]).comp measurable_fst)
      measurable_snd hZ_ST (hfst_snd.comp hR_tree_m measurable_id)).comp measurable_id hm_post
  have hP_fst_eq : P.map Z_root = ν.prod μ := by
    rw [show Z_root = (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ []) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply []) measurable_fst, hmap_f, bhTreeMeasure_map_eval]
  let Q_rest := P.map fun ω ↦ (fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c])
  have hW_meas : MeasurableSet (geigerRootStepSet T j A ℓ k) :=
    measurableSet_geigerRootStepSet T j hA ℓ k
  rw [measure_congr hae_eq, ← Measure.map_apply hR_full_meas hW_meas,
    show R_full = fun ω ↦ (Z_root ω,
      (fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c])) from rfl,
    hZ_rest_ind.map_prod_eq_prod_map_map hZ_meas.aemeasurable hrest_meas.aemeasurable, hP_fst_eq,
    Measure.prod_apply hW_meas,
    lintegral_prod _ (measurable_measure_prodMk_left hW_meas).aemeasurable]
  have hsec_W : ∀ (k_r : ℕ) (t₁ : ℝ≥0),
      Q_rest (Prod.mk (k_r, t₁) ⁻¹' geigerRootStepSet T j A ℓ k) =
        if k_r = ℓ₀ ∧ t₁ ≤ T then
          (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ *
            P (bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k')
        else 0 := fun k_r t₁ ↦ by
    by_cases hk_r : k_r = ℓ₀ ∧ t₁ ≤ T
    · have hpre_Q : (fun ω ↦
          (fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c])) ⁻¹'
          (Prod.mk (k_r, t₁) ⁻¹' geigerRootStepSet T j A ℓ k) = E_sub t₁ := by
        ext ω; simp only [geigerRootStepSet, geigerSubEventSet, E_sub, hk_r.1, hk_r.2, ℓ₀, k₀, ℓ',
          k', A_slice, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic, Set.mem_Ioi,
          Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, true_and]
        have hlc : geigerLeftCount (ℓ 0) geigerRootU (geigerRootN T)
            ((ℓ 0, t₁), fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) =
          geigerLeftCount (ℓ 0) (fun c ω' ↦ ω'.2 [c]) (bhRootChildPop (T - t₁)) ω :=
          geigerLeftCount_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        have hag : geigerArgmin (ℓ 0) geigerRootU (geigerRootN T)
            ((ℓ 0, t₁), fun c ↦ bhEraseRootMarker (bhUnifShift [c] ω), fun c ↦ ω.2 [c]) =
          geigerArgmin (ℓ 0) (fun c ω' ↦ ω'.2 [c]) (bhRootChildPop (T - t₁)) ω :=
          geigerArgmin_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        rw [hlc, hag]
        simp only [geigerRootN, bhEraseRootMarker]
        exact ⟨fun ⟨⟨hsum, hk0⟩, c₀, hc₀, hsub⟩ ↦ ⟨hsum, hk0, hc₀ ▸ hsub⟩,
          fun ⟨hsum, hk0, hsub⟩ ↦ ⟨⟨hsum, hk0⟩, _, rfl, hsub⟩⟩
      rw [ite_eq_left hk_r]; dsimp only [Q_rest]
      rw [Measure.map_apply hrest_meas (hW_meas.preimage measurable_prodMk_left),
        hpre_Q, hE_sub_val t₁]
    · rw [ite_eq_right hk_r]
      have hemp : Prod.mk (k_r, t₁) ⁻¹' geigerRootStepSet T j A ℓ k = ∅ := by
        ext z; simp only [geigerRootStepSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic,
          Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hk_r ⟨h.1.1.1.1, h.1.1.1.2⟩
      rw [hemp, measure_empty]
  rw [lintegral_congr fun k_r ↦ lintegral_congr fun t₁ ↦ hsec_W k_r t₁]
  have hinner_k : ∀ k_r : ℕ, (∫⁻ t₁ : ℝ≥0,
      (if k_r = ℓ₀ ∧ t₁ ≤ T then
        (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ *
          P (bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k')
      else 0) ∂μ) =
      ({ℓ₀} : Set ℕ).indicator (fun _ ↦ ∫⁻ t₁ in Iic T,
        (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ *
          P (bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k') ∂μ) k_r := fun k_r ↦ by
    by_cases hkr : k_r = ℓ₀
    · subst hkr
      rw [show (fun t₁ : ℝ≥0 ↦ if ℓ₀ = ℓ₀ ∧ t₁ ≤ T then
            (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ *
              P (bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k')
          else 0) = (Iic T).indicator (fun t₁ ↦
            (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k₀ *
              P (bhGeigerEvent (T - t₁) j (A_slice t₁) ℓ' k')) from by
          ext t₁; simp [Set.indicator_apply],
        Set.indicator_of_mem (Set.mem_singleton ℓ₀), lintegral_indicator measurableSet_Iic]
    · simp [hkr]
  rw [lintegral_congr hinner_k, lintegral_indicator (measurableSet_singleton ℓ₀),
    setLIntegral_const, mul_comm]

/-- **Geiger's leftmost surviving ancestral lineage law** (Theorem 6.1,
Equation (6.1), `II.tex:344-352`). -/
theorem measure_bhGeiger_lineage_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    (k : Fin j → ℕ) (hk : ∀ i, k i < ℓ i) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T ∧ (bhGeigerPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhGeigerPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhGeigerPicked T ω) = ℓ ∧
        (fun i : Fin j ↦ bhGeigerLeftSiblings T ω i.1) = k} =
      (∏ i : Fin j, ν {ℓ i}) *
        ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
          (∏ i : Fin j,
            ((bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ (T - bhRenewalVec j ξ i) = 0}) ^ k i))
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let P := bhUnifMeasure ν μ; let P₁ := bhTreeMeasure ν μ
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  induction j generalizing T with
  | zero =>
    let x₀ : Fin 0 → ℝ≥0 := Fin.elim0
    have hev : {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) |
          0 < bhPopSize ω.1 T ∧ (bhGeigerPicked T ω).length = 0 ∧
          bhLineageTimesLen 0 ω.1 (bhGeigerPicked T ω) ∈ A ∧
          bhLineageOffspringLen 0 ω.1 (bhGeigerPicked T ω) = ℓ ∧
          (fun i : Fin 0 ↦ bhGeigerLeftSiblings T ω i.1) = k} =
        Prod.fst ⁻¹' {ω₁ : List ℕ → ℕ × ℝ≥0 | T < (ω₁ []).2 ∧ x₀ ∈ A} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage,
        show ∀ ω₁ u, bhLineageTimesLen 0 ω₁ u = x₀ from fun _ _ ↦ funext fun i ↦ i.elim0,
        show ∀ ω₁ u, bhLineageOffspringLen 0 ω₁ u = ℓ from fun _ _ ↦ funext fun i ↦ i.elim0,
        show ∀ ω, (fun i : Fin 0 ↦ bhGeigerLeftSiblings T ω i.1) = k from
          fun _ ↦ funext fun i ↦ i.elim0, and_true]
      refine ⟨fun ⟨hpos, hlen, hA0⟩ ↦ ⟨?_, hA0⟩, fun ⟨hlt, hA0⟩ ↦ ⟨?_, ?_, hA0⟩⟩
      · have hfin : bhPopCount ω.1 T < ⊤ := by
          by_contra hnot; have htop : bhPopCount ω.1 T = ⊤ := top_le_iff.mp (not_lt.mp hnot)
          rw [bhPopSize_def, htop, ENNReal.toReal_top, Nat.floor_zero] at hpos; exact hpos.false
        have hmem := bhGeigerPicked_mem_bhAliveFinset hpos
        rwa [List.eq_nil_of_length_eq_zero hlen, mem_bhAliveFinset hfin,
          nil_mem_bhAliveAtSet_iff] at hmem
      · rw [bhPopSize_of_lt_rootLifetime hlt]; exact Nat.zero_lt_one
      · rw [bhGeigerPicked_eq_nil_of_lt_rootLifetime hlt, List.length_nil]
    have hmap_f : P.map Prod.fst = P₁ := by
      dsimp only [P, P₁]; rw [bhUnifMeasure_def, Measure.map_fst_prod]; simp
    have hsub_r : ∀ ξ, bhRenewalVec 0 ξ = x₀ := fun _ ↦ funext fun i ↦ i.elim0
    by_cases hx : x₀ ∈ A
    · have hmeas0 : MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | T < (ω₁ []).2 ∧ x₀ ∈ A} := by
        rw [show {ω₁ : List ℕ → ℕ × ℝ≥0 | T < (ω₁ []).2 ∧ x₀ ∈ A} =
          (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ []) ⁻¹' {p : ℕ × ℝ≥0 | T < p.2} from by ext ω₁; simp [hx]]
        exact (measurable_pi_apply []) (measurableSet_lt measurable_const measurable_snd)
      rw [hev, ← Measure.map_apply measurable_fst hmeas0, hmap_f,
        show {ω₁ : List ℕ → ℕ × ℝ≥0 | T < (ω₁ []).2 ∧ x₀ ∈ A} =
          (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ []) ⁻¹' {p : ℕ × ℝ≥0 | T < p.2} from by ext ω₁; simp [hx],
        ← Measure.map_apply (measurable_pi_apply [])
          (measurableSet_lt measurable_const measurable_snd),
        bhTreeMeasure_map_eval,
        show bhRenewalSlice T 0 ∩ bhRenewalVec 0 ⁻¹' A = bhRenewalSlice T 0 from by
          ext ξ; simp [hsub_r ξ, hx]]
      simp only [Fin.prod_univ_zero, one_mul, setLIntegral_one]
      rw [infinitePi_bhRenewalSlice_zero,
        Measure.prod_apply (measurableSet_lt measurable_const measurable_snd)]
      have hinner : ∀ n : ℕ, μ (Prod.mk n ⁻¹' {p : ℕ × ℝ≥0 | T < p.2}) = μ (Ioi T) := fun _ ↦ rfl
      simp_rw [hinner]; rw [lintegral_const, measure_univ, mul_one]
    · rw [hev, show {ω₁ : List ℕ → ℕ × ℝ≥0 | T < (ω₁ []).2 ∧ x₀ ∈ A} = ∅ from by ext ω₁; simp [hx],
        show bhRenewalSlice T 0 ∩ bhRenewalVec 0 ⁻¹' A = ∅ from by ext ξ; simp [hsub_r ξ, hx],
        Set.preimage_empty, measure_empty]
      simp only [Fin.prod_univ_zero, one_mul, setLIntegral_empty]
  | succ j ih =>
    change bhUnifMeasure ν μ (bhGeigerEvent T (j + 1) A ℓ k) = _
    rw [measure_bhGeiger_rootStep ν μ T j hA ℓ k (hk 0) hfin]
    let ℓ' : Fin j → ℕ := fun i ↦ ℓ i.succ; let k' : Fin j → ℕ := fun i ↦ k i.succ
    let A_slice : ℝ≥0 → Set (Fin j → ℝ≥0) := fun t₁ ↦ {x | geigerLineageCons j t₁ x ∈ A}
    have hA_slice_meas : ∀ t₁ : ℝ≥0, MeasurableSet (A_slice t₁) := fun t₁ ↦
      ((measurable_geigerLineageCons j).comp (measurable_const.prodMk measurable_id)) hA
    have hstep : ∀ t₁ : ℝ≥0,
        (bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ (T - t₁) = 0}) ^ k 0 *
          bhUnifMeasure ν μ
            (bhGeigerEvent (T - t₁) j {x | geigerLineageCons j t₁ x ∈ A}
              (fun i ↦ ℓ i.succ) (fun i ↦ k i.succ)) =
        (∏ i : Fin j, ν {ℓ' i}) *
          ((P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k 0 *
            ∫⁻ η in bhRenewalSlice (T - t₁) j ∩ bhRenewalVec j ⁻¹' (A_slice t₁),
              (∏ i : Fin j,
                ((P₁ {ω₁ | bhPopSize ω₁ ((T - t₁) - bhRenewalVec j η i) = 0}) ^ k' i))
              ∂Pμ) := fun t₁ ↦ by
      dsimp only [bhGeigerEvent]
      rw [ih (T - t₁) (hfin.mono fun ω₁ hω₁ ↦ (bhBornCount_mono ω₁ tsub_le_self).trans_lt hω₁)
        (hA_slice_meas t₁) ℓ' k' (fun i ↦ hk i.succ)]
      dsimp only [P₁, Pμ, ℓ', k', A_slice]; ring
    rw [show (fun t₁ : ℝ≥0 ↦ (bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ (T - t₁) = 0}) ^ k 0 *
          bhUnifMeasure ν μ (bhGeigerEvent (T - t₁) j {x | geigerLineageCons j t₁ x ∈ A}
            (fun i ↦ ℓ i.succ) (fun i ↦ k i.succ))) =
        fun t₁ : ℝ≥0 ↦ (∏ i : Fin j, ν {ℓ' i}) *
          ((P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k 0 *
            ∫⁻ η in bhRenewalSlice (T - t₁) j ∩ bhRenewalVec j ⁻¹' (A_slice t₁),
              (∏ i : Fin j,
                ((P₁ {ω₁ | bhPopSize ω₁ ((T - t₁) - bhRenewalVec j η i) = 0}) ^ k' i))
              ∂Pμ) from funext hstep]
    let F_prod : ℝ≥0 × (ℕ → ℝ≥0) → ℝ≥0∞ := fun q ↦
      (P₁ {ω' | bhPopSize ω' (T - q.1) = 0}) ^ k 0 *
        ∏ i : Fin j, ((P₁ {ω₁ | bhPopSize ω₁ ((T - q.1) - bhRenewalVec j q.2 i) = 0}) ^ k' i)
    have hF_meas : Measurable F_prod :=
      ((measurable_extinctProb_of_measurable ν μ
        (measurable_const.sub measurable_id)).pow_const (k 0) |>.comp measurable_fst).mul
        (Finset.measurable_prod _ fun i _ ↦
          (measurable_extinctProb_of_measurable ν μ
            ((measurable_const.sub measurable_fst).sub
              ((measurable_pi_apply i).comp
                ((measurable_bhRenewalVec j).comp measurable_snd)))).pow_const (k' i))
    let E_step : Set (ℝ≥0 × (ℕ → ℝ≥0)) :=
      {q | q.1 ≤ T ∧ q.2 ∈ bhRenewalSlice (T - q.1) j ∧
        geigerLineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
    have hE_step_meas : MeasurableSet E_step := by
      have hm_sub : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ T - q.1 :=
        measurable_const.sub measurable_fst
      let arr : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := TauCeti.Probability.arrival fun n (w : ℕ → ℝ≥0) ↦ w n
      rw [show E_step = {q : ℝ≥0 × (ℕ → ℝ≥0) | q.1 ≤ T} ∩
            (({q | arr j q.2 ≤ T - q.1} ∩ {q | T - q.1 < arr (j + 1) q.2}) ∩
              {q | geigerLineageCons j q.1 (bhRenewalVec j q.2) ∈ A}) from by
          ext q; simp [E_step, arr, mem_bhRenewalSlice_iff]]
      exact (measurableSet_le measurable_fst measurable_const).inter
        (((measurableSet_le ((TauCeti.Probability.measurable_arrival
            (T := fun n (w : ℕ → ℝ≥0) ↦ w n) (fun n ↦ measurable_pi_apply n) j).comp
            measurable_snd) hm_sub).inter
          (measurableSet_lt hm_sub ((TauCeti.Probability.measurable_arrival
            (T := fun n (w : ℕ → ℝ≥0) ↦ w n) (fun n ↦ measurable_pi_apply n) (j + 1)).comp
            measurable_snd))).inter
          (((measurable_geigerLineageCons j).comp
            (measurable_fst.prodMk ((measurable_bhRenewalVec j).comp measurable_snd))) hA))
    have hsec_F : ∀ t₁ : ℝ≥0,
        (Iic T).indicator (fun t₁ ↦ (P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k 0 *
          ∫⁻ η in bhRenewalSlice (T - t₁) j ∩ bhRenewalVec j ⁻¹' (A_slice t₁),
            (∏ i : Fin j,
              ((P₁ {ω₁ | bhPopSize ω₁ ((T - t₁) - bhRenewalVec j η i) = 0}) ^ k' i))
            ∂Pμ) t₁ =
        ∫⁻ η, E_step.indicator F_prod (t₁, η) ∂Pμ := fun t₁ ↦ by
      by_cases ht₁ : t₁ ≤ T
      · have hS_m : MeasurableSet (bhRenewalSlice (T - t₁) j ∩ bhRenewalVec j ⁻¹' (A_slice t₁)) :=
          (measurableSet_bhRenewalSlice (T - t₁) j).inter
            ((measurable_bhRenewalVec j) (hA_slice_meas t₁))
        have hg_m : Measurable fun η : ℕ → ℝ≥0 ↦
            ∏ i : Fin j, ((P₁ {ω₁ | bhPopSize ω₁ ((T - t₁) - bhRenewalVec j η i) = 0}) ^ k' i) :=
          Finset.measurable_prod _ fun i _ ↦ (measurable_extinctProb_of_measurable ν μ
            (measurable_const.sub ((measurable_pi_apply i).comp
              ((measurable_bhRenewalVec j).comp measurable_id)))).pow_const (k' i)
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht₁), ← lintegral_indicator hS_m,
          ← lintegral_const_mul _ (hg_m.indicator hS_m)]
        refine lintegral_congr fun η ↦ ?_
        by_cases hη : η ∈ bhRenewalSlice (T - t₁) j ∩ bhRenewalVec j ⁻¹' (A_slice t₁)
        · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (⟨ht₁, hη.1, hη.2⟩ : (t₁, η) ∈ E_step)]
        · rw [Set.indicator_of_notMem hη, mul_zero,
            Set.indicator_of_notMem (fun h : (t₁, η) ∈ E_step ↦ hη ⟨h.2.1, h.2.2⟩)]
      · rw [Set.indicator_of_notMem (fun h ↦ ht₁ (Set.mem_Iic.mp h))]
        simp only [Set.indicator_of_notMem (fun h : (t₁, _) ∈ E_step ↦ ht₁ h.1),
          lintegral_const, zero_mul]
    rw [← lintegral_indicator measurableSet_Iic,
      show (Iic T).indicator (fun t₁ ↦ (∏ i : Fin j, ν {ℓ' i}) *
          ((P₁ {ω' | bhPopSize ω' (T - t₁) = 0}) ^ k 0 *
            ∫⁻ η in bhRenewalSlice (T - t₁) j ∩ bhRenewalVec j ⁻¹' (A_slice t₁),
              (∏ i : Fin j,
                ((P₁ {ω₁ | bhPopSize ω₁ ((T - t₁) - bhRenewalVec j η i) = 0}) ^ k' i))
              ∂Pμ)) =
        fun t₁ ↦ (∏ i : Fin j, ν {ℓ' i}) * ∫⁻ η, E_step.indicator F_prod (t₁, η) ∂Pμ from
      funext fun t₁ ↦ by
        by_cases ht₁ : t₁ ∈ Iic T
        · rw [Set.indicator_of_mem ht₁, ← hsec_F t₁, Set.indicator_of_mem ht₁]
        · rw [Set.indicator_of_notMem ht₁]; symm
          rw [← hsec_F t₁, Set.indicator_of_notMem ht₁, mul_zero],
      lintegral_const_mul (∏ i : Fin j, ν {ℓ' i})
        (hF_meas.indicator hE_step_meas).lintegral_prod_right', ← mul_assoc,
      (Fin.prod_univ_succ fun i : Fin (j + 1) ↦ ν {ℓ i}).symm]
    congr 1
    rw [← lintegral_prod _ (hF_meas.indicator hE_step_meas).aemeasurable]
    have hht_map : Pμ.map (fun ξ : ℕ → ℝ≥0 ↦ (ξ 0, fun r ↦ ξ (r + 1))) = μ.prod Pμ := by
      have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ)
          (by simp : Disjoint ({0} : Set ℕ) (Set.range fun r : ℕ ↦ r + 1))).comp
        (measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ↥({0} : Set ℕ)))
        (measurable_pi_iff.mpr fun r : ℕ ↦
          measurable_pi_apply (⟨r + 1, r, rfl⟩ : ↥(Set.range fun r : ℕ ↦ r + 1)))
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
        (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1)).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0,
        Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
    rw [← hht_map, lintegral_map (hF_meas.indicator hE_step_meas) ((measurable_pi_apply 0).prodMk
        (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1))),
      ← lintegral_indicator ((measurableSet_bhRenewalSlice T (j + 1)).inter
        ((measurable_bhRenewalVec (j + 1)) hA))]
    refine lintegral_congr fun ξ ↦ ?_
    have hpre_mem : (ξ 0, fun r ↦ ξ (r + 1)) ∈ E_step ↔
        ξ ∈ bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A := by
      simp [E_step, mem_bhRenewalSlice_succ_iff, bhRenewalVec_cons_eq', and_assoc]
    by_cases hξ : ξ ∈ bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A
    · rw [Set.indicator_of_mem (hpre_mem.mpr hξ), Set.indicator_of_mem hξ]
      dsimp only [F_prod, P₁, k']; conv_rhs => rw [Fin.prod_univ_succ]
      exact congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun i _ ↦ by
        rw [bhRenewalVec_cons_succ, tsub_add_eq_tsub_tsub])
    · rw [Set.indicator_of_notMem (fun h ↦ hξ (hpre_mem.mp h)), Set.indicator_of_notMem hξ]

/-- Finite-offspring-mean version of `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq`
under `offspringMean ν * μ.real {0} < 1`. -/
theorem measure_bhGeiger_lineage_eq_of_offspringMean (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    (k : Fin j → ℕ) (hk : ∀ i, k i < ℓ i) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T ∧ (bhGeigerPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhGeigerPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhGeigerPicked T ω) = ℓ ∧
        (fun i : Fin j ↦ bhGeigerLeftSiblings T ω i.1) = k} =
      (∏ i : Fin j, ν {ℓ i}) *
        ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
          (∏ i : Fin j,
            ((bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ (T - bhRenewalVec j ξ i) = 0}) ^ k i))
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
  measure_bhGeiger_lineage_eq ν μ T
    ((ae_forall_bhBornCount_lt_top ν μ h0).mono fun _ h ↦ h T) j hA ℓ k hk

/-- Specialization of `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq` to
`1 ≤ k i ∧ k i ≤ ℓ i - 1` (`II.tex:345`, Equation (6.1)). -/
theorem measure_bhGeiger_lineage_eq_of_one_le (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    (k : Fin j → ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ ℓ i - 1) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T ∧ (bhGeigerPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhGeigerPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhGeigerPicked T ω) = ℓ ∧
        (fun i : Fin j ↦ bhGeigerLeftSiblings T ω i.1) = k} =
      (∏ i : Fin j, ν {ℓ i}) *
        ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
          (∏ i : Fin j,
            ((bhTreeMeasure ν μ {ω₁ | bhPopSize ω₁ (T - bhRenewalVec j ξ i) = 0}) ^ k i))
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
  measure_bhGeiger_lineage_eq ν μ T hfin j hA ℓ k fun i ↦ by have hi := hk i; omega

end MainTheorem

/-! ### 3. Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness for `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq`
(`ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `T = 2`, `j = 2`,
`ℓ = fun _ ↦ 2`) with positive mass both at `k = ![1, 0]` (`9 / 64`) and
at `k = ![0, 0]` (`9 / 16`). -/
theorem exists_bhGeiger_witness :
    ∃ (ν : Measure ℕ) (μ : Measure ℝ≥0),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ 2 < ⊤) ∧
      0 < bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 2 ∧ (bhGeigerPicked 2 ω).length = 2 ∧
          bhLineageTimesLen 2 ω.1 (bhGeigerPicked 2 ω) ∈ (Set.univ : Set (Fin 2 → ℝ≥0)) ∧
          bhLineageOffspringLen 2 ω.1 (bhGeigerPicked 2 ω) = (fun _ ↦ 2) ∧
          (fun i : Fin 2 ↦ bhGeigerLeftSiblings 2 ω i.1) = ![1, 0]} ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 2 ∧ (bhGeigerPicked 2 ω).length = 2 ∧
          bhLineageTimesLen 2 ω.1 (bhGeigerPicked 2 ω) ∈ (Set.univ : Set (Fin 2 → ℝ≥0)) ∧
          bhLineageOffspringLen 2 ω.1 (bhGeigerPicked 2 ω) = (fun _ ↦ 2) ∧
          (fun i : Fin 2 ↦ bhGeigerLeftSiblings 2 ω i.1) = ![1, 0]} =
        ENNReal.ofReal (9 / 64) ∧
      0 < bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 2 ∧ (bhGeigerPicked 2 ω).length = 2 ∧
          bhLineageTimesLen 2 ω.1 (bhGeigerPicked 2 ω) ∈ (Set.univ : Set (Fin 2 → ℝ≥0)) ∧
          bhLineageOffspringLen 2 ω.1 (bhGeigerPicked 2 ω) = (fun _ ↦ 2) ∧
          (fun i : Fin 2 ↦ bhGeigerLeftSiblings 2 ω i.1) = ![0, 0]} ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 2 ∧ (bhGeigerPicked 2 ω).length = 2 ∧
          bhLineageTimesLen 2 ω.1 (bhGeigerPicked 2 ω) ∈ (Set.univ : Set (Fin 2 → ℝ≥0)) ∧
          bhLineageOffspringLen 2 ω.1 (bhGeigerPicked 2 ω) = (fun _ ↦ 2) ∧
          (fun i : Fin 2 ↦ bhGeigerLeftSiblings 2 ω i.1) = ![0, 0]} =
        ENNReal.ofReal (9 / 16) := by
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hν_mean : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h0 : offspringMean ν * μ.real {0} < 1 := by
    simp [Measure.real, μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ 2 < ⊤ :=
    (ae_forall_bhBornCount_lt_top ν μ h0).mono fun _ h ↦ h 2
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  have hae_one : ∀ᵐ ξ ∂Pμ, ξ = fun _ : ℕ ↦ (1 : ℝ≥0) :=
    (ae_all_iff.mpr fun n ↦ by
      rw [ae_iff, show {ξ : ℕ → ℝ≥0 | ¬ ξ n = 1} = (fun ξ : ℕ → ℝ≥0 ↦ ξ n) ⁻¹' ({1}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton 1).compl,
        Measure.infinitePi_map_eval]
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]).mono
      fun _ h ↦ funext h
  have hξ_mem : (fun _ : ℕ ↦ (1 : ℝ≥0)) ∈
      bhRenewalSlice 2 2 ∩ bhRenewalVec 2 ⁻¹' (Set.univ : Set (Fin 2 → ℝ≥0)) :=
    ⟨by rw [mem_bhRenewalSlice_iff]; simp [TauCeti.Probability.arrival_def]; norm_num,
      Set.mem_univ _⟩
  have hslice_prob : Pμ (bhRenewalSlice 2 2 ∩ bhRenewalVec 2 ⁻¹' Set.univ) = 1 := by
    have hae_set : (bhRenewalSlice 2 2 ∩ bhRenewalVec 2 ⁻¹' (Set.univ : Set (Fin 2 → ℝ≥0))) =ᵐ[Pμ]
        Set.univ := by
      rw [ae_eq_set]; refine ⟨by simp, measure_mono_null (fun ξ hx ↦ ?_) (ae_iff.mp hae_one)⟩
      by_contra hnot; rw [Set.mem_ofPred_eq, not_not] at hnot; exact hx.2 (hnot ▸ hξ_mem)
    rw [measure_congr hae_set, measure_univ]
  have hpref : (∏ i : Fin 2, ν {(fun _ : Fin 2 ↦ 2) i}) = ENNReal.ofReal (9 / 16) := by
    rw [Fin.prod_univ_two]; dsimp only; rw [binaryOffspringMeasure_apply]
    simp [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
  let P₁ := bhTreeMeasure ν μ
  have hae_tree : ∀ᵐ ω₁ ∂P₁, ∀ u : List ℕ, (ω₁ u).2 = 1 := ae_all_iff.mpr fun u ↦ by
    rw [ae_iff, show {ω₁ : List ℕ → ℕ × ℝ≥0 | ¬ (ω₁ u).2 = 1} =
        (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ u) ⁻¹' (Prod.snd ⁻¹' ({1}ᶜ)) from rfl,
      ← Measure.map_apply (measurable_pi_apply u)
        (measurable_snd (measurableSet_singleton (1 : ℝ≥0)).compl),
      bhTreeMeasure_map_eval, Measure.prod_apply
        (measurable_snd (measurableSet_singleton (1 : ℝ≥0)).compl)]; simp [μ]
  have hext1 : P₁ {ω₁ | bhPopSize ω₁ 1 = 0} = ENNReal.ofReal (1 / 4) := by
    have hnull : P₁ {ω₁ : List ℕ → ℕ × ℝ≥0 | ¬ ∀ u : List ℕ, (ω₁ u).2 = 1} = 0 :=
      ae_iff.mp hae_tree
    have hpop_eq : ∀ ω₁ : List ℕ → ℕ × ℝ≥0, (∀ u, (ω₁ u).2 = 1) →
        bhPopSize ω₁ 1 = (ω₁ []).1 := fun ω₁ h ↦ by
      rw [← h []]; exact bhPopSize_rootLifetime_eq fun i _ ↦ by rw [h [i]]; exact zero_lt_one
    have hae_ext : {ω₁ : List ℕ → ℕ × ℝ≥0 | bhPopSize ω₁ 1 = 0} =ᵐ[P₁] {ω₁ | (ω₁ []).1 = 0} := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun ω₁ hx ↦ ?_) hnull,
        measure_mono_null (fun ω₁ hx ↦ ?_) hnull⟩
      · by_contra hnot; rw [Set.mem_ofPred_eq, not_not] at hnot
        exact hx.2 ((hpop_eq ω₁ hnot).symm.trans hx.1)
      · by_contra hnot; rw [Set.mem_ofPred_eq, not_not] at hnot
        exact hx.2 ((hpop_eq ω₁ hnot).trans hx.1)
    rw [measure_congr hae_ext,
      show {ω₁ : List ℕ → ℕ × ℝ≥0 | (ω₁ []).1 = 0} =
        (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ []) ⁻¹' (Prod.fst ⁻¹' {0}) from rfl,
      ← Measure.map_apply (measurable_pi_apply []) (measurable_fst (measurableSet_singleton 0)),
      bhTreeMeasure_map_eval, Measure.prod_apply (measurable_fst (measurableSet_singleton 0))]
    simp_rw [fun n : ℕ ↦ (by by_cases hn : n = 0 <;> simp [hn, μ] :
      μ (Prod.mk n ⁻¹' (Prod.fst ⁻¹' {0})) = ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ≥0∞)) n)]
    rw [lintegral_indicator (measurableSet_singleton 0), setLIntegral_const, one_mul,
      binaryOffspringMeasure_apply]; simp
  have hmass_10 : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 2 ∧ (bhGeigerPicked 2 ω).length = 2 ∧
      bhLineageTimesLen 2 ω.1 (bhGeigerPicked 2 ω) ∈ (Set.univ : Set (Fin 2 → ℝ≥0)) ∧
      bhLineageOffspringLen 2 ω.1 (bhGeigerPicked 2 ω) = (fun _ ↦ 2) ∧
      (fun i : Fin 2 ↦ bhGeigerLeftSiblings 2 ω i.1) = ![1, 0]} = ENNReal.ofReal (9 / 64) := by
    rw [measure_bhGeiger_lineage_eq ν μ 2 hfin 2 MeasurableSet.univ
        (fun _ ↦ 2) ![1, 0] (fun i ↦ by fin_cases i <;> decide), hpref,
      Set.preimage_univ, Set.inter_univ, ← lintegral_indicator (measurableSet_bhRenewalSlice 2 2)]
    have hae_ind : (bhRenewalSlice 2 2).indicator
          (fun ξ ↦ ∏ i : Fin 2,
            ((P₁ {ω₁ | bhPopSize ω₁ (2 - bhRenewalVec 2 ξ i) = 0}) ^ (![1, 0] i))) =ᵐ[Pμ]
        fun _ ↦ ENNReal.ofReal (1 / 4) := by
      filter_upwards [hae_one] with ξ hξ
      rw [Set.indicator_of_mem (hξ.symm ▸ hξ_mem.1)]; subst hξ; rw [Fin.prod_univ_two]
      have hrv0 : bhRenewalVec 2 (fun _ : ℕ ↦ (1 : ℝ≥0)) 0 = 1 := by simp
      have hrv1 : bhRenewalVec 2 (fun _ : ℕ ↦ (1 : ℝ≥0)) 1 = 2 := by
        simp [bhRenewalVec_def, TauCeti.Probability.arrival_def]
      have hsub1 : (2 : ℝ≥0) - 1 = 1 := NNReal.coe_injective (by norm_num)
      simp only [hrv0, hrv1, Matrix.cons_val_zero, Matrix.cons_val_one,
        pow_one, pow_zero, mul_one, hsub1, tsub_self]
      exact hext1
    rw [lintegral_congr_ae hae_ind, lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hmass_00 : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 2 ∧ (bhGeigerPicked 2 ω).length = 2 ∧
      bhLineageTimesLen 2 ω.1 (bhGeigerPicked 2 ω) ∈ (Set.univ : Set (Fin 2 → ℝ≥0)) ∧
      bhLineageOffspringLen 2 ω.1 (bhGeigerPicked 2 ω) = (fun _ ↦ 2) ∧
      (fun i : Fin 2 ↦ bhGeigerLeftSiblings 2 ω i.1) = ![0, 0]} = ENNReal.ofReal (9 / 16) := by
    rw [measure_bhGeiger_lineage_eq ν μ 2 hfin 2 MeasurableSet.univ
        (fun _ ↦ 2) ![0, 0] (fun i ↦ by fin_cases i <;> decide), hpref,
      show (fun ξ : ℕ → ℝ≥0 ↦ ∏ i : Fin 2,
          ((P₁ {ω₁ | bhPopSize ω₁ (2 - bhRenewalVec 2 ξ i) = 0}) ^ (![0, 0] i))) =
        fun _ ↦ (1 : ℝ≥0∞) from funext fun ξ ↦ by rw [Fin.prod_univ_two]; simp,
      setLIntegral_one, hslice_prob, mul_one]
  exact ⟨ν, μ, hν_prob, inferInstance, hfin,
    by rw [hmass_10]; exact ENNReal.ofReal_pos.mpr (by norm_num), hmass_10,
    by rw [hmass_00]; exact ENNReal.ofReal_pos.mpr (by norm_num), hmass_00⟩

end Witness

end Papers.arxiv_2309_05998
