module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2301_07448.GroupApplication
public import Papers.arxiv_2301_07448.GroupRieszApplication

/-!
# Harmonic-Analysis Counterexamples and Non-Abelian Group Witness (Section 4)

Counterexamples on `(ℝ, ℤ)` refuting the unrestricted converses in Theorems 4.1 and 4.2, together
with a non-abelian locally compact group witness on `DihedralGroup 3` illustrating the full
Section 4 theory (`main.tex`, `arXiv:2301.07448v1`).

## Main declarations

* `Papers.«arxiv-2301.07448».thm_4_1_iv_not_to_iii`,
  `Papers.«arxiv-2301.07448».not_thm_4_1_iv_to_iii`,
  `Papers.«arxiv-2301.07448».thm_4_1_iii_not_to_ii`,
  `Papers.«arxiv-2301.07448».not_thm_4_1_iii_to_ii`: counterexamples on `(ℝ, ℤ)` and universal
  `(G : Type)` refutations of the unrestricted converses `(iv) → (iii)` and `(iii) → (ii)` / `(i)`
  of Theorem 4.1.
* `Papers.«arxiv-2301.07448».thm_4_2_local_converse_counterexample`,
  `Papers.«arxiv-2301.07448».not_thm_4_2_local_converse`,
  `Papers.«arxiv-2301.07448».not_thm_4_2_local_converse_all`: counterexample, direct negation on
  `(ℝ, ℤ)`, and universal `(G : Type)` refutation of the unrestricted pointwise local converse in
  Theorem 4.2(ii).
* `Papers.«arxiv-2301.07448».thm_4_2_nonabelian_witness`: explicit non-abelian topological group
  witness on `DihedralGroup 3` with counting Haar measure and cyclic subgroup
  `Γ = Subgroup.zpowers (DihedralGroup.r 1)`, exhibiting distinct `Γ`-TI subspaces `V ≠ W` with
  `R(V, W) = R(W, V) = 2⁻¹`, an oblique TG-dual pair, and biorthogonal `Γ`-TG Riesz bases.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2301.07448v1`), Section 4
  (`\label{Application}`, lines 965–1027).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

section Counterexamples

open scoped Papers.arxiv_2301_07448

private lemma standingHypotheses_real_int :
    LocallyCompactSpace (Multiplicative ℝ) ∧
    T2Space (Multiplicative ℝ) ∧
    SecondCountableTopology (Multiplicative ℝ) ∧
    IsTopologicalGroup (Multiplicative ℝ) ∧
    BorelSpace (Multiplicative ℝ) ∧
    SigmaFinite μℝ ∧
    μℝ.IsMulLeftInvariant ∧
    DiscreteTopology Γℤ ∧
    IsMulCommutative Γℤ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

private def zakPullback {ι : Type*} (C : ι → Lp HCoset 2 μDual) : ι → Lp ℂ 2 μℝ :=
  fun i ↦ (groupZakTransform Γℤ μℝ).symm (C i)

private lemma groupZakTransform_zakPullback {ι : Type*} (C : ι → Lp HCoset 2 μDual) :
    (fun i ↦ groupZakTransform Γℤ μℝ (zakPullback C i)) = C :=
  funext fun i ↦ (groupZakTransform Γℤ μℝ).apply_symm_apply (C i)

/-- Concrete harmonic-analysis counterexample on `(ℝ, ℤ)` showing that a.e. strict positivity
of both Zak range-function infimum cosine angles does not imply existence of `L²(ℝ)` families
forming a.e. Zak-fiberwise local reproducing frames. -/
theorem thm_4_1_iv_not_to_iii :
    (LocallyCompactSpace (Multiplicative ℝ) ∧
      T2Space (Multiplicative ℝ) ∧
      SecondCountableTopology (Multiplicative ℝ) ∧
      IsTopologicalGroup (Multiplicative ℝ) ∧
      BorelSpace (Multiplicative ℝ) ∧
      SigmaFinite μℝ ∧
      μℝ.IsMulLeftInvariant ∧
      DiscreteTopology Γℤ ∧
      IsMulCommutative Γℤ) ∧
    ∃ A B : Fin 1 → Lp ℂ 2 μℝ,
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ),
        0 < (zakRangeFunction Γℤ μℝ A α).infCosineAngle (zakRangeFunction Γℤ μℝ B α) ∧
          0 < (zakRangeFunction Γℤ μℝ B α).infCosineAngle (zakRangeFunction Γℤ μℝ A α)) ∧
      ¬ ZakLocalFramesReproducingExists Γℤ μℝ A B := by
  refine ⟨standingHypotheses_real_int, ?_⟩
  obtain ⟨A₀, B₀, _, hpos, hnot⟩ := thm_1_3_iv_not_to_iii
  refine ⟨zakPullback A₀, zakPullback B₀, ?_, ?_⟩
  · simpa only [zakRangeFunction_apply, groupZakTransform_zakPullback] using hpos
  · rw [zakLocalFramesReproducingExists_iff_localFramesReproducingExists,
      groupZakTransform_zakPullback, groupZakTransform_zakPullback]
    exact hnot

/-- Universal refutation of `(iv) → (iii)` in Theorem 4.1 under all standing Section 4
hypotheses (`G`, `μG`, `Γ`, and `(1, 1)`-continuous TG frames for `tgSpace Γ μG A` and
`tgSpace Γ μG B`). -/
theorem not_thm_4_1_iv_to_iii :
    ¬ ∀ (G ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
      [BorelSpace G] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
      (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
      [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] [Countable Γ]
      [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
      [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
      (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG),
      IsTranslationInvariant Γ μG (tgSpace Γ μG A) →
      IsTranslationInvariant Γ μG (tgSpace Γ μG B) →
      IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A) (tgSpace Γ μG A) 1 1 →
      IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG B) (tgSpace Γ μG B) 1 1 →
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        0 < (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
          0 < (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α)) →
      ZakLocalFramesReproducingExists Γ μG A B := by
  intro hall
  let B_dFun : Fin 1 → Lp HCoset 2 μDual :=
    B_rot dFun measurable_dFun.aestronglyMeasurable fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  let A : Fin 1 → Lp ℂ 2 μℝ := zakPullback A_e₀
  let B : Fin 1 → Lp ℂ 2 μℝ := zakPullback B_dFun
  have hZA : (fun i ↦ groupZakTransform Γℤ μℝ (A i)) = A_e₀ := groupZakTransform_zakPullback A_e₀
  have hZB : (fun i ↦ groupZakTransform Γℤ μℝ (B i)) = B_dFun :=
    groupZakTransform_zakPullback B_dFun
  have hfrA : IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (tgSystem Γℤ μℝ A) (tgSpace Γℤ μℝ A) 1 1 := by
    rw [isContinuousFrame_tgSystem_iff, hZA]
    exact isContinuousFrame_mgSpace_A_e₀
  have hfrB : IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (tgSystem Γℤ μℝ B) (tgSpace Γℤ μℝ B) 1 1 := by
    rw [isContinuousFrame_tgSystem_iff, hZB]
    exact isContinuousFrame_mgSpace_B_rot dFun measurable_dFun.aestronglyMeasurable
      fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  have hae : ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ),
      0 < (zakRangeFunction Γℤ μℝ A α).infCosineAngle (zakRangeFunction Γℤ μℝ B α) ∧
        0 < (zakRangeFunction Γℤ μℝ B α).infCosineAngle (zakRangeFunction Γℤ μℝ A α) := by
    simp only [zakRangeFunction_apply, hZA, hZB]
    filter_upwards
      [infCosineAngle_rangeFunction_A_e₀_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩),
      infCosineAngle_rangeFunction_B_rot_A_e₀_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩), ae_dFun_pos] with α h1 h2 hpos
    exact ⟨h1.symm ▸ hpos, h2.symm ▸ hpos⟩
  have hloc := hall (Multiplicative ℝ) (Fin 1) (Fin 1) μℝ Γℤ A B
    (isTranslationInvariant_tgSpace Γℤ μℝ A) (isTranslationInvariant_tgSpace Γℤ μℝ B)
    hfrA hfrB hae
  rw [zakLocalFramesReproducingExists_iff_localFramesReproducingExists, hZA, hZB,
    localFramesReproducingExists_iff] at hloc
  obtain ⟨r, f', g', hae_loc⟩ := hloc
  exact not_exists_local_reproducing_dFun f' g'
    (fun i ↦ hae_loc.mono fun α hα ↦ (hα.2.2.1 i).2)
    (hae_loc.mono fun α hα ↦ hα.2.2.2.1)

/-- Concrete harmonic-analysis counterexample on `(ℝ, ℤ)` showing that existence of
unrestricted `L²(ℝ)` Zak-fiberwise local reproducing frames does not imply global positive
infimum cosine angles of `tgSpace` or existence of an oblique TG-dual pair. -/
theorem thm_4_1_iii_not_to_ii :
    (LocallyCompactSpace (Multiplicative ℝ) ∧
      T2Space (Multiplicative ℝ) ∧
      SecondCountableTopology (Multiplicative ℝ) ∧
      IsTopologicalGroup (Multiplicative ℝ) ∧
      BorelSpace (Multiplicative ℝ) ∧
      SigmaFinite μℝ ∧
      μℝ.IsMulLeftInvariant ∧
      DiscreteTopology Γℤ ∧
      IsMulCommutative Γℤ) ∧
    ∃ A B : Fin 1 → Lp ℂ 2 μℝ,
      ZakLocalFramesReproducingExists Γℤ μℝ A B ∧
      ¬ (0 < (tgSpace Γℤ μℝ A).infCosineAngle (tgSpace Γℤ μℝ B) ∧
          0 < (tgSpace Γℤ μℝ B).infCosineAngle (tgSpace Γℤ μℝ A)) ∧
      ¬ ObliqueTGDualExists Γℤ μℝ A B := by
  refine ⟨standingHypotheses_real_int, ?_⟩
  obtain ⟨A₀, B₀, _, hloc, hnot_ang, hnot_obl⟩ := thm_1_3_iii_not_to_ii
  refine ⟨zakPullback A₀, zakPullback B₀, ?_, ?_, ?_⟩
  · rw [zakLocalFramesReproducingExists_iff_localFramesReproducingExists,
      groupZakTransform_zakPullback, groupZakTransform_zakPullback]
    exact hloc
  · rw [infCosineAngle_tgSpace, infCosineAngle_tgSpace,
      groupZakTransform_zakPullback, groupZakTransform_zakPullback]
    exact hnot_ang
  · rw [obliqueTGDualExists_iff_obliqueMGDualExists,
      groupZakTransform_zakPullback, groupZakTransform_zakPullback]
    exact hnot_obl

/-- Universal refutation of `(iii) → (ii)` (and hence `(iii) → (i)`) in Theorem 4.1 under all
standing Section 4 hypotheses. -/
theorem not_thm_4_1_iii_to_ii :
    ¬ ∀ (G ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
      [BorelSpace G] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
      (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
      [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] [Countable Γ]
      [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
      [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
      (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG),
      IsTranslationInvariant Γ μG (tgSpace Γ μG A) →
      IsTranslationInvariant Γ μG (tgSpace Γ μG B) →
      IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A) (tgSpace Γ μG A) 1 1 →
      IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG B) (tgSpace Γ μG B) 1 1 →
      ZakLocalFramesReproducingExists Γ μG A B →
      0 < (tgSpace Γ μG A).infCosineAngle (tgSpace Γ μG B) ∧
        0 < (tgSpace Γ μG B).infCosineAngle (tgSpace Γ μG A) := by
  intro hall
  let w : XDual → ℝ := fun α ↦ Real.sqrt (dFun α)
  have hw_meas : AEStronglyMeasurable w μDual := measurable_dFun.sqrt.aestronglyMeasurable
  have hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1 := fun α ↦
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (dFun_le_one α)).trans_eq Real.sqrt_one⟩
  let B_sqrt_dFun : Fin 1 → Lp HCoset 2 μDual := B_rot w hw_meas hw_bnd
  let A : Fin 1 → Lp ℂ 2 μℝ := zakPullback A_e₀
  let B : Fin 1 → Lp ℂ 2 μℝ := zakPullback B_sqrt_dFun
  have hZA : (fun i ↦ groupZakTransform Γℤ μℝ (A i)) = A_e₀ := groupZakTransform_zakPullback A_e₀
  have hZB : (fun i ↦ groupZakTransform Γℤ μℝ (B i)) = B_sqrt_dFun :=
    groupZakTransform_zakPullback B_sqrt_dFun
  have hfrA : IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (tgSystem Γℤ μℝ A) (tgSpace Γℤ μℝ A) 1 1 := by
    rw [isContinuousFrame_tgSystem_iff, hZA]
    exact isContinuousFrame_mgSpace_A_e₀
  have hfrB : IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (tgSystem Γℤ μℝ B) (tgSpace Γℤ μℝ B) 1 1 := by
    rw [isContinuousFrame_tgSystem_iff, hZB]
    exact isContinuousFrame_mgSpace_B_rot w hw_meas hw_bnd
  have hloc : ZakLocalFramesReproducingExists Γℤ μℝ A B := by
    rw [zakLocalFramesReproducingExists_iff_localFramesReproducingExists, hZA, hZB,
      localFramesReproducingExists_iff]
    obtain ⟨f', g', h1, h2, h3⟩ := exists_local_frames_reproducing_sqrt_dFun
    refine ⟨1, f', g', ?_⟩
    filter_upwards [h1, h2, h3] with α ⟨A₀, B₀, hfA, hgB⟩ hmem ⟨hrA, hrB⟩
    exact ⟨⟨A₀, B₀, hfA⟩, ⟨A₀, B₀, hgB⟩, hmem, hrA, hrB⟩
  obtain ⟨hpos, _⟩ := hall (Multiplicative ℝ) (Fin 1) (Fin 1) μℝ Γℤ A B
    (isTranslationInvariant_tgSpace Γℤ μℝ A) (isTranslationInvariant_tgSpace Γℤ μℝ B)
    hfrA hfrB hloc
  rw [infCosineAngle_tgSpace, hZA, hZB] at hpos
  have h0 := infCosineAngle_mgSpace_A_e₀_B_rot_eq_zero w hw_meas hw_bnd
    fun _ hε ↦ measure_sqrt_dFun_lt_pos hε
  dsimp only [B_sqrt_dFun] at hpos
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

/-- Concrete harmonic-analysis counterexample on `(ℝ, ℤ)` showing that the unrestricted
pointwise local converse in the Riesz-basis setup fails: all standing global hypotheses and
a.e. positive Zak range-function infimum cosine angles hold, yet no `A'` in `tgSpace Γℤ μℝ B`
can be a.e. Zak-fiberwise biorthogonal to `A`. -/
theorem thm_4_2_local_converse_counterexample :
    (LocallyCompactSpace (Multiplicative ℝ) ∧
      T2Space (Multiplicative ℝ) ∧
      SecondCountableTopology (Multiplicative ℝ) ∧
      IsTopologicalGroup (Multiplicative ℝ) ∧
      BorelSpace (Multiplicative ℝ) ∧
      SigmaFinite μℝ ∧
      μℝ.IsMulLeftInvariant ∧
      DiscreteTopology Γℤ ∧
      IsMulCommutative Γℤ) ∧
    ∃ A B : Fin 1 → Lp ℂ 2 μℝ,
      IsTranslationInvariant Γℤ μℝ (tgSpace Γℤ μℝ A) ∧
      IsTranslationInvariant Γℤ μℝ (tgSpace Γℤ μℝ B) ∧
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γℤ × Fin 1 ↦
          (⟨tgSystem Γℤ μℝ A p, tgSystem_mem_tgSpace Γℤ μℝ A p⟩ : tgSpace Γℤ μℝ A))
        1 1 ∧
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ),
        0 < (zakRangeFunction Γℤ μℝ A α).infCosineAngle (zakRangeFunction Γℤ μℝ B α) ∧
        0 < (zakRangeFunction Γℤ μℝ B α).infCosineAngle (zakRangeFunction Γℤ μℝ A α)) ∧
      ¬ ∃ A' : Fin 1 → Lp ℂ 2 μℝ,
        (∀ i : Fin 1, A' i ∈ tgSpace Γℤ μℝ B) ∧
        (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ), ∀ i j : Fin 1,
          ⟪(groupZakTransform Γℤ μℝ (A i) : XDual → HCoset) α,
            (groupZakTransform Γℤ μℝ (A' j) : XDual → HCoset) α⟫_ℂ =
            if i = j then 1 else 0) := by
  refine ⟨standingHypotheses_real_int, ?_⟩
  obtain ⟨_, g₀, A₀, B₀, rfl, _, _, _, _, _, hbA₀, hae_pos, hnot⟩ :=
    thm_1_4_local_converse_counterexample
  let gΓ : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  let A : Fin 1 → Lp ℂ 2 μℝ := zakPullback A₀
  let B : Fin 1 → Lp ℂ 2 μℝ := zakPullback B₀
  have hZA : (fun i ↦ groupZakTransform Γℤ μℝ (A i)) = A₀ := groupZakTransform_zakPullback A₀
  have hZB : (fun i ↦ groupZakTransform Γℤ μℝ (B i)) = B₀ := groupZakTransform_zakPullback B₀
  let eA : tgSpace Γℤ μℝ A ≃ₗᵢ[ℂ] mgSpace gΓ A₀ :=
    (submoduleMapEquiv (groupZakTransform Γℤ μℝ) (tgSpace Γℤ μℝ A)).trans
      (LinearIsometryEquiv.ofEq _ _ (by rw [map_tgSpace_groupZakTransform, hZA]))
  have hsubA :
      (fun p : Γℤ × Fin 1 ↦
        eA ⟨tgSystem Γℤ μℝ A p, tgSystem_mem_tgSpace Γℤ μℝ A p⟩) =
      fun p : Γℤ × Fin 1 ↦
        ⟨mgSystem gΓ A₀ p, mgSystem_mem_mgSpace gΓ A₀ p⟩ := funext fun p ↦ by
    apply Subtype.ext
    dsimp only [eA, gΓ]
    change ((submoduleMapEquiv (groupZakTransform Γℤ μℝ) (tgSpace Γℤ μℝ A)
      ⟨tgSystem Γℤ μℝ A p, tgSystem_mem_tgSpace Γℤ μℝ A p⟩ :
        (tgSpace Γℤ μℝ A).map (groupZakTransform Γℤ μℝ).toLinearMap) : Lp HCoset 2 μDual) = _
    rw [coe_submoduleMapEquiv]
    change groupZakTransform Γℤ μℝ (tgSystem Γℤ μℝ A p) = _
    rw [groupZakTransform_tgSystem, hZA]
  have hZA_i : ∀ i : Fin 1, groupZakTransform Γℤ μℝ (A i) = A₀ i := congr_fun hZA
  have hbA : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨tgSystem Γℤ μℝ A p, tgSystem_mem_tgSpace Γℤ μℝ A p⟩ : tgSpace Γℤ μℝ A)) 1 1 :=
    (InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff eA).1 (hsubA ▸ hbA₀)
  refine ⟨A, B, isTranslationInvariant_tgSpace Γℤ μℝ A, isTranslationInvariant_tgSpace Γℤ μℝ B,
    hbA, ?_, ?_⟩
  · simpa only [zakRangeFunction_apply, hZA, hZB] using hae_pos
  · rintro ⟨A', hA'B, hbio⟩
    refine hnot ⟨fun i ↦ groupZakTransform Γℤ μℝ (A' i), fun i ↦ ?_, ?_⟩
    · have hmem := (mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γℤ μℝ B (A' i)).1 (hA'B i)
      simpa only [hZB] using hmem
    · simpa only [hZA_i] using hbio

/-- Direct negation of the unrestricted pointwise local Zak-fiberwise converse in Theorem 4.2(ii)
on `(Multiplicative ℝ, μℝ, Γℤ)` under all standing topological and Haar-measure hypotheses. -/
theorem not_thm_4_2_local_converse :
    ¬ ∀ (A B : Fin 1 → Lp ℂ 2 μℝ),
      IsTranslationInvariant Γℤ μℝ (tgSpace Γℤ μℝ A) →
      IsTranslationInvariant Γℤ μℝ (tgSpace Γℤ μℝ B) →
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γℤ × Fin 1 ↦
          (⟨tgSystem Γℤ μℝ A p, tgSystem_mem_tgSpace Γℤ μℝ A p⟩ : tgSpace Γℤ μℝ A)) 1 1 →
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ),
        0 < (zakRangeFunction Γℤ μℝ A α).infCosineAngle (zakRangeFunction Γℤ μℝ B α) ∧
        0 < (zakRangeFunction Γℤ μℝ B α).infCosineAngle (zakRangeFunction Γℤ μℝ A α)) →
      ∃ A' : Fin 1 → Lp ℂ 2 μℝ,
        (∀ i : Fin 1, A' i ∈ tgSpace Γℤ μℝ B) ∧
        (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ), ∀ i j : Fin 1,
          ⟪(groupZakTransform Γℤ μℝ (A i) : XDual → HCoset) α,
            (groupZakTransform Γℤ μℝ (A' j) : XDual → HCoset) α⟫_ℂ =
            if i = j then 1 else 0) := by
  intro hall
  obtain ⟨_, A, B, htiA, htiB, hbA, hae, hnot⟩ := thm_4_2_local_converse_counterexample
  exact hnot (hall A B htiA htiB hbA hae)

private lemma isRieszBasis_tgSpace_zakPullback (C : Fin 1 → Lp HCoset 2 μDual)
    (hbC : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) C p,
          mgSystem_mem_mgSpace _ C p⟩ :
          mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) C)) 1 1) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨tgSystem Γℤ μℝ (zakPullback C) p,
          tgSystem_mem_tgSpace Γℤ μℝ (zakPullback C) p⟩ :
          tgSpace Γℤ μℝ (zakPullback C))) 1 1 := by
  let gΓ : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  have hZC : (fun i ↦ groupZakTransform Γℤ μℝ (zakPullback C i)) = C :=
    groupZakTransform_zakPullback C
  let eC : tgSpace Γℤ μℝ (zakPullback C) ≃ₗᵢ[ℂ] mgSpace gΓ C :=
    (submoduleMapEquiv (groupZakTransform Γℤ μℝ) (tgSpace Γℤ μℝ (zakPullback C))).trans
      (LinearIsometryEquiv.ofEq _ _ (by rw [map_tgSpace_groupZakTransform, hZC]))
  have hsubC :
      (fun p : Γℤ × Fin 1 ↦
        eC ⟨tgSystem Γℤ μℝ (zakPullback C) p,
          tgSystem_mem_tgSpace Γℤ μℝ (zakPullback C) p⟩) =
      fun p : Γℤ × Fin 1 ↦
        ⟨mgSystem gΓ C p, mgSystem_mem_mgSpace gΓ C p⟩ := funext fun p ↦ by
    apply Subtype.ext
    dsimp only [eC, gΓ]
    change ((submoduleMapEquiv (groupZakTransform Γℤ μℝ) (tgSpace Γℤ μℝ (zakPullback C))
      ⟨tgSystem Γℤ μℝ (zakPullback C) p, tgSystem_mem_tgSpace Γℤ μℝ (zakPullback C) p⟩ :
        (tgSpace Γℤ μℝ (zakPullback C)).map (groupZakTransform Γℤ μℝ).toLinearMap) :
        Lp HCoset 2 μDual) = _
    rw [coe_submoduleMapEquiv]
    change groupZakTransform Γℤ μℝ (tgSystem Γℤ μℝ (zakPullback C) p) = _
    rw [groupZakTransform_tgSystem, hZC]
  exact (InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff eC).1 (hsubC ▸ hbC)

/-- Universal refutation of the unrestricted pointwise local converse in Theorem 4.2(ii) under all
standing Section 4 hypotheses, including `(1, 1)`-Riesz basis hypotheses for both `tgSpace Γ μG A`
and `tgSpace Γ μG B`. -/
theorem not_thm_4_2_local_converse_all :
    ¬ ∀ (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
      [BorelSpace G] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
      (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
      [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
      [Fintype ι] [DecidableEq ι] (A B : ι → Lp ℂ 2 μG),
      IsTranslationInvariant Γ μG (tgSpace Γ μG A) →
      IsTranslationInvariant Γ μG (tgSpace Γ μG B) →
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γ × ι ↦
          (⟨tgSystem Γ μG A p, tgSystem_mem_tgSpace Γ μG A p⟩ : tgSpace Γ μG A)) 1 1 →
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γ × ι ↦
          (⟨tgSystem Γ μG B p, tgSystem_mem_tgSpace Γ μG B p⟩ : tgSpace Γ μG B)) 1 1 →
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        0 < (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
        0 < (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α)) →
      ∃ A' : ι → Lp ℂ 2 μG,
        (∀ i : ι, A' i ∈ tgSpace Γ μG B) ∧
        (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ), ∀ i j : ι,
          ⟪(groupZakTransform Γ μG (A i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α,
            (groupZakTransform Γ μG (A' j) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α⟫_ℂ =
            if i = j then 1 else 0) := by
  intro hall
  let B_dFun : Fin 1 → Lp HCoset 2 μDual :=
    B_rot dFun measurable_dFun.aestronglyMeasurable fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  let A : Fin 1 → Lp ℂ 2 μℝ := zakPullback A_e₀
  let B : Fin 1 → Lp ℂ 2 μℝ := zakPullback B_dFun
  have hZA : (fun i ↦ groupZakTransform Γℤ μℝ (A i)) = A_e₀ := groupZakTransform_zakPullback A_e₀
  have hZB : (fun i ↦ groupZakTransform Γℤ μℝ (B i)) = B_dFun :=
    groupZakTransform_zakPullback B_dFun
  have hbA : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨tgSystem Γℤ μℝ A p, tgSystem_mem_tgSpace Γℤ μℝ A p⟩ : tgSpace Γℤ μℝ A)) 1 1 :=
    isRieszBasis_tgSpace_zakPullback A_e₀ isRieszBasis_mgSpace_A_e₀
  have hbB : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨tgSystem Γℤ μℝ B p, tgSystem_mem_tgSpace Γℤ μℝ B p⟩ : tgSpace Γℤ μℝ B)) 1 1 :=
    isRieszBasis_tgSpace_zakPullback B_dFun
      (isRieszBasis_mgSpace_B_rot dFun measurable_dFun.aestronglyMeasurable
        fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩)
  have hae : ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γℤ),
      0 < (zakRangeFunction Γℤ μℝ A α).infCosineAngle (zakRangeFunction Γℤ μℝ B α) ∧
      0 < (zakRangeFunction Γℤ μℝ B α).infCosineAngle (zakRangeFunction Γℤ μℝ A α) := by
    simp only [zakRangeFunction_apply, hZA, hZB]
    filter_upwards
      [infCosineAngle_rangeFunction_A_e₀_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩),
      infCosineAngle_rangeFunction_B_rot_A_e₀_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩), ae_dFun_pos] with α h1 h2 hpos
    exact ⟨h1.symm ▸ hpos, h2.symm ▸ hpos⟩
  obtain ⟨A', hA'B, hbio⟩ := hall (Multiplicative ℝ) (Fin 1) μℝ Γℤ A B
    (isTranslationInvariant_tgSpace Γℤ μℝ A) (isTranslationInvariant_tgSpace Γℤ μℝ B)
    hbA hbB hae
  let F' : Fin 1 → Lp HCoset 2 μDual := fun i ↦ groupZakTransform Γℤ μℝ (A' i)
  have hfmem : ∀ᵐ α ∂μDual, (F' 0 : XDual → HCoset) α ∈ rangeFunction B_dFun α := by
    have hmem := (mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γℤ μℝ B (A' 0)).1 (hA'B 0)
    rw [hZB] at hmem
    exact (mem_mgSpace_iff_ae isParsevalDetermining_XDual B_dFun (F' 0)).1 hmem
  have hbio0 : ∀ᵐ α ∂μDual, ⟪(A_e₀ 0 : XDual → HCoset) α, (F' 0 : XDual → HCoset) α⟫_ℂ = 1 := by
    filter_upwards [hbio] with α hα
    have h0 := hα 0 0
    rw [congr_fun hZA 0] at h0
    simpa using h0
  exact not_exists_local_biorthogonal_dFun F' hfmem hbio0

end Counterexamples

section NonAbelianWitness

private lemma count_isMulLeftInvariant {G : Type*} [Group G] [hm : MeasurableSpace G]
    (hm_eq : hm = ⊤) :
    (Measure.count : Measure G).IsMulLeftInvariant := by
  refine ⟨fun g ↦ Measure.ext fun s hs ↦ ?_⟩
  have hpre : MeasurableSet (((g * ·) : G → G) ⁻¹' s) := by rw [hm_eq]; trivial
  have hmul : Measurable ((g * ·) : G → G) := fun _ _ ↦ by rw [hm_eq]; trivial
  rw [Measure.map_apply hmul hs, Measure.count_apply hs, Measure.count_apply hpre]
  have hs_eq : s = ⇑(Equiv.mulLeft g) '' (((g * ·) : G → G) ⁻¹' s) :=
    ((Equiv.mulLeft g).preimage_eq_iff_eq_image s _).1 rfl
  conv_rhs => rw [hs_eq]
  exact congrArg ENat.toENNReal ((Equiv.mulLeft g).injective.encard_image _).symm

private lemma ae_count_eq_forall {G : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] {p : G → Prop}
    (hp : ∀ᵐ x ∂(Measure.count : Measure G), p x) (x : G) :
    p x := by
  by_contra hx
  have h0 : (Measure.count : Measure G) {z | ¬ p z} = 0 := ae_iff.mp hp
  have hle : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = (Measure.count : Measure G) {x} := by simp
      _ ≤ (Measure.count : Measure G) {z | ¬ p z} :=
        measure_mono (Set.singleton_subset_iff.2 hx)
      _ = 0 := h0
  exact not_le_of_gt zero_lt_one hle

private def countDelta {G : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] (g : G) :
    Lp ℂ 2 (Measure.count : Measure G) :=
  indicatorConstLp (μ := Measure.count) 2 (measurableSet_singleton g) (by simp) (1 : ℂ)

private lemma countDelta_apply {G : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] (g y : G) :
    (countDelta g : G → ℂ) y = ({g} : Set G).indicator (fun _ ↦ (1 : ℂ)) y :=
  ae_count_eq_forall
    (indicatorConstLp_coeFn (p := 2) (μ := Measure.count) (hs := measurableSet_singleton g)
      (hμs := by simp) (c := (1 : ℂ))) y

private lemma countDelta_inner {G : Type*} [Finite G] [DecidableEq G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (g h : G) :
    ⟪countDelta g, countDelta h⟫_ℂ = if g = h then 1 else 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [L2.inner_def]
  have hae : (fun x : G ↦ ⟪(countDelta g : G → ℂ) x, (countDelta h : G → ℂ) x⟫_ℂ) =
      fun x ↦ ⟪({g} : Set G).indicator (fun _ ↦ (1 : ℂ)) x,
        ({h} : Set G).indicator (fun _ ↦ (1 : ℂ)) x⟫_ℂ := by
    ext x
    rw [countDelta_apply, countDelta_apply]
  rw [hae, integral_countable (Integrable.of_finite), tsum_fintype]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [Finset.sum_eq_single g]
  · by_cases hgh : g = h <;> simp [hgh]
  · intro x _ hxg
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hxg)]
  · intro hg_mem
    exact absurd (Finset.mem_univ g) hg_mem

private lemma countDelta_trans {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [(Measure.count : Measure G).IsMulLeftInvariant] (η g : G) :
    leftTranslateLp (Measure.count : Measure G) η (countDelta g) =
      countDelta (η * g) := by
  apply Lp.ext
  filter_upwards [coeFn_leftTranslateLp (Measure.count : Measure G) η
    (countDelta g)] with x hx
  rw [hx, countDelta_apply g (η⁻¹ * x), countDelta_apply (η * g) x]
  by_cases hxeq : x = η * g
  · subst hxeq; simp
  · have hneq : η⁻¹ * x ≠ g := fun h ↦ hxeq (eq_mul_of_inv_mul_eq h)
    simp [hxeq, hneq]

private lemma finite_tgSpace_eq_span {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Finite Γ] (μG : Measure G) [μG.IsMulLeftInvariant]
    (C : Fin 1 → Lp ℂ 2 μG) :
    tgSpace Γ μG C = Submodule.span ℂ (Set.range (tgSystem Γ μG C)) := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (tgSystem Γ μG C))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [tgSpace_def]
  exact le_antisymm
    (Submodule.topologicalClosure_minimal _ le_rfl (Submodule.isClosed_of_finiteDimensional _))
    (Submodule.le_topologicalClosure _)

private lemma finite_rieszBasis_of_orthonormal_tgSystem {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {Γ : Subgroup G} [Finite Γ] {μG : Measure G} [μG.IsMulLeftInvariant]
    {C : Fin 1 → Lp ℂ 2 μG} (hC : Orthonormal ℂ (tgSystem Γ μG C)) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG C p, tgSystem_mem_tgSpace Γ μG C p⟩ : tgSpace Γ μG C))
      1 1 := by
  classical
  let U := tgSpace Γ μG C
  let vU : Γ × Fin 1 → U := fun p ↦ ⟨tgSystem Γ μG C p, tgSystem_mem_tgSpace Γ μG C p⟩
  have hvU_orth : Orthonormal ℂ vU := by
    rw [orthonormal_iff_ite] at hC ⊢
    exact hC
  have hU_eq : U = Submodule.span ℂ (Set.range (tgSystem Γ μG C)) :=
    finite_tgSpace_eq_span Γ μG C
  have hspan_top : Submodule.span ℂ (Set.range vU) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨x, hx⟩
    rw [hU_eq] at hx
    have hlift : ∀ y ∈ Submodule.span ℂ (Set.range (tgSystem Γ μG C)),
        ∀ hy : y ∈ U, (⟨y, hy⟩ : U) ∈ Submodule.span ℂ (Set.range vU) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hp =>
        intro _
        obtain ⟨p, rfl⟩ := hp
        exact Submodule.subset_span ⟨p, rfl⟩
      | zero =>
        intro _
        exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro _
        exact Submodule.add_mem _ (iha (hU_eq ▸ ha)) (ihb (hU_eq ▸ hb))
      | smul c a ha iha =>
        intro _
        exact Submodule.smul_mem _ c (iha (hU_eq ▸ ha))
    exact hlift x hx (hU_eq ▸ hx)
  refine InnerProductSpace.isRieszBasis_iff.2 ⟨hvU_orth.isRieszSequence, ?_⟩
  rw [hspan_top, Submodule.top_coe]
  exact dense_univ

private lemma finite_norm_proj_eq_half {Γ E : Type*} [Finite Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V₁ V₂ : Submodule ℂ E) [V₂.HasOrthogonalProjection]
    (v₁ : Γ × Fin 1 → E) (v₂ : Γ → E) (u₁ : Γ → E) {c₀ : ℂ}
    (hv₁_span : V₁ = Submodule.span ℂ (Set.range v₁))
    (hv₁_eq : ∀ p : Γ × Fin 1, v₁ p = u₁ p.1)
    (hu₁_orth : Orthonormal ℂ u₁) (hv₂_orth : Orthonormal ℂ v₂)
    (hproj : ∀ γ : Γ, V₂.starProjection (u₁ γ) = c₀ • v₂ γ)
    (hc₀ : ‖c₀‖ = 2⁻¹) (f : E) (hf : f ∈ V₁) :
    ‖V₂.starProjection f‖ = 2⁻¹ * ‖f‖ := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  rw [hv₁_span] at hf
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have hf_sum : f = ∑ γ : Γ, c (γ, 0) • u₁ γ := by
    rw [← hc, Finsupp.sum_fintype _ _ (by intros; simp), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · rw [hv₁_eq]
    · intro i _ hi
      exact absurd (Subsingleton.elim i 0) hi
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hPf_sum : V₂.starProjection f = c₀ • ∑ γ : Γ, c (γ, 0) • v₂ γ := by
    rw [hf_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, hproj γ, smul_smul, smul_smul, mul_comm]
  have hnorm_f : ‖f‖ ^ 2 = ∑ γ : Γ, ‖c (γ, 0)‖ ^ 2 := by
    rw [hf_sum]
    simpa [LinearIsometry.toSpanSingleton_apply] using
      hu₁_orth.orthogonalFamily.norm_sum (fun γ ↦ c (γ, 0)) Finset.univ
  have hnorm_v₂ : ‖∑ γ : Γ, c (γ, 0) • v₂ γ‖ ^ 2 = ∑ γ : Γ, ‖c (γ, 0)‖ ^ 2 := by
    simpa [LinearIsometry.toSpanSingleton_apply] using
      hv₂_orth.orthogonalFamily.norm_sum (fun γ ↦ c (γ, 0)) Finset.univ
  have hnorm_eq : ‖∑ γ : Γ, c (γ, 0) • v₂ γ‖ = ‖f‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_v₂.trans hnorm_f.symm)
  rw [hPf_sum, norm_smul, hc₀, hnorm_eq]

/-- Explicit non-abelian second-countable locally compact Hausdorff topological group witness on
`DihedralGroup 3` with counting Haar measure and cyclic rotation subgroup
`Γ = Subgroup.zpowers (DihedralGroup.r 1)`, exhibiting non-equal non-orthogonal `Γ`-TI
subspaces `V ≠ W` (`R(V, W) = R(W, V) = 2⁻¹`), an oblique TG-dual pair, and biorthogonal
`Γ`-TG Riesz bases with unconditional reproducing formulas. -/
theorem thm_4_2_nonabelian_witness :
    (DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 ≠
      DihedralGroup.r 1 * DihedralGroup.sr 0) ∧
    let _ : TopologicalSpace (DihedralGroup 3) := ⊥
    let _ : MeasurableSpace (DihedralGroup 3) := ⊤
    ∃ (_ : DiscreteTopology (DihedralGroup 3))
      (_ : IsTopologicalGroup (DihedralGroup 3))
      (_ : SecondCountableTopology (DihedralGroup 3))
      (_ : LocallyCompactSpace (DihedralGroup 3))
      (_ : T2Space (DihedralGroup 3))
      (_ : BorelSpace (DihedralGroup 3))
      (μG : Measure (DihedralGroup 3))
      (_ : SigmaFinite μG)
      (_ : μG.IsMulLeftInvariant)
      (Γ : Subgroup (DihedralGroup 3))
      (_ : DiscreteTopology Γ)
      (_ : IsMulCommutative Γ)
      (A B : Fin 1 → Lp ℂ 2 μG),
      let V := tgSpace Γ μG A
      let W := tgSpace Γ μG B
      IsTranslationInvariant Γ μG V ∧
      IsTranslationInvariant Γ μG W ∧
      V ≠ W ∧
      V.infCosineAngle W = 2⁻¹ ∧
      W.infCosineAngle V = 2⁻¹ ∧
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG A p, tgSystem_mem_tgSpace Γ μG A p⟩ : V))
        1 1 ∧
      ObliqueTGDualExists Γ μG A B ∧
      ∃ (A' : Fin 1 → Lp ℂ 2 μG) (hA'W : ∀ p : Γ × Fin 1, tgSystem Γ μG A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ
          (fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W)) 4 4 ∧
        (∀ γ γ' : Γ, ∀ i i' : Fin 1,
          ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
            if i = i' ∧ γ = γ' then 1 else 0) ∧
        (∀ f ∈ V, HasSum (fun p : Γ × Fin 1 ↦
          ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p) f) ∧
        (∀ h ∈ W, HasSum (fun p : Γ × Fin 1 ↦
          ⟪tgSystem Γ μG A p, h⟫_ℂ • tgSystem Γ μG A' p) h) := by
  classical
  have hnonab : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 ≠
      DihedralGroup.r 1 * DihedralGroup.sr 0 := by
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub]
    intro h
    injection h with h'
    exact absurd h' (by decide)
  refine ⟨hnonab, ?_⟩
  let _ : TopologicalSpace (DihedralGroup 3) := ⊥
  let _ : MeasurableSpace (DihedralGroup 3) := ⊤
  have hdisc : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
  have htopgrp : IsTopologicalGroup (DihedralGroup 3) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hsc : SecondCountableTopology (DihedralGroup 3) := inferInstance
  have hlc : LocallyCompactSpace (DihedralGroup 3) := inferInstance
  have ht2 : T2Space (DihedralGroup 3) := inferInstance
  have hborel : BorelSpace (DihedralGroup 3) :=
    ⟨by
      ext s
      exact iff_of_true trivial
        (MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))⟩
  let μG : Measure (DihedralGroup 3) := Measure.count
  have hsf : SigmaFinite μG := inferInstance
  have hinv : μG.IsMulLeftInvariant := count_isMulLeftInvariant rfl
  let Γ : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.r 1)
  have hΓ_disc : DiscreteTopology Γ := inferInstance
  have hΓ_comm : IsMulCommutative Γ := inferInstance
  have hΓ_ne : ∀ γ₁ γ₂ : Γ,
      (γ₁ : DihedralGroup 3) * DihedralGroup.r 0 ≠
        (γ₂ : DihedralGroup 3) * DihedralGroup.sr 0 := by
    rintro ⟨_, k₁, rfl⟩ ⟨_, k₂, rfl⟩ h
    dsimp only at h
    rw [DihedralGroup.r_one_zpow, DihedralGroup.r_one_zpow, DihedralGroup.r_mul_r,
      DihedralGroup.r_mul_sr] at h
    injection h
  let c₀ : ℂ := ((2⁻¹ : ℝ) : ℂ)
  let s₀ : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hcs_sq : c₀ * c₀ + s₀ * s₀ = 1 := by
    dsimp only [c₀, s₀]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hreal : (2⁻¹ : ℝ) * 2⁻¹ + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 := by
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hreal, Complex.ofReal_one]
  have hc₀_conj : (starRingEnd ℂ) c₀ = c₀ := Complex.conj_ofReal _
  have hs₀_conj : (starRingEnd ℂ) s₀ = s₀ := Complex.conj_ofReal _
  let A : Fin 1 → Lp ℂ 2 μG := fun _ ↦ countDelta (DihedralGroup.r 0)
  let B : Fin 1 → Lp ℂ 2 μG :=
    fun _ ↦ c₀ • countDelta (DihedralGroup.r 0) + s₀ • countDelta (DihedralGroup.sr 0)
  let V := tgSpace Γ μG A
  let W := tgSpace Γ μG B
  let u : Γ → Lp ℂ 2 μG := fun γ ↦ countDelta ((γ : DihedralGroup 3) * DihedralGroup.r 0)
  let w : Γ → Lp ℂ 2 μG := fun γ ↦ countDelta ((γ : DihedralGroup 3) * DihedralGroup.sr 0)
  have hu_eq : ∀ p : Γ × Fin 1, tgSystem Γ μG A p = u p.1 := fun ⟨γ, i⟩ ↦ by
    fin_cases i
    rw [tgSystem_apply]
    exact countDelta_trans (γ : DihedralGroup 3) (DihedralGroup.r 0)
  have hv_eq : ∀ p : Γ × Fin 1, tgSystem Γ μG B p = c₀ • u p.1 + s₀ • w p.1 :=
    fun ⟨γ, i⟩ ↦ by
      fin_cases i
      rw [tgSystem_apply]
      dsimp only [B, u, w]
      rw [map_add, map_smul, map_smul, countDelta_trans, countDelta_trans]
  have hu_orth : Orthonormal ℂ u := orthonormal_iff_ite.2 fun γ₁ γ₂ ↦ by
    rw [countDelta_inner]
    by_cases hγ : γ₁ = γ₂ <;> simp [hγ]
  have hw_orth : Orthonormal ℂ w := orthonormal_iff_ite.2 fun γ₁ γ₂ ↦ by
    rw [countDelta_inner]
    by_cases hγ : γ₁ = γ₂ <;> simp [hγ]
  have huw_zero : ∀ γ₁ γ₂ : Γ, ⟪u γ₁, w γ₂⟫_ℂ = 0 := fun γ₁ γ₂ ↦ by
    rw [countDelta_inner, ite_eq_right_iff.2 fun h ↦ absurd h (hΓ_ne γ₁ γ₂)]
  have hwu_zero : ∀ γ₁ γ₂ : Γ, ⟪w γ₁, u γ₂⟫_ℂ = 0 := fun γ₁ γ₂ ↦ by
    rw [← inner_conj_symm, huw_zero, map_zero]
  have hv_orth : Orthonormal ℂ (tgSystem Γ μG B) := by
    rw [orthonormal_iff_ite]
    rintro ⟨γ₁, i₁⟩ ⟨γ₂, i₂⟩
    fin_cases i₁; fin_cases i₂
    rw [hv_eq, hv_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      huw_zero, hwu_zero, mul_zero, add_zero, zero_add]
    rw [orthonormal_iff_ite.1 hu_orth γ₁ γ₂, orthonormal_iff_ite.1 hw_orth γ₁ γ₂]
    by_cases hγ : γ₁ = γ₂
    · subst hγ; simp only [↓reduceIte, mul_one, hc₀_conj, hs₀_conj]; exact hcs_sq
    · simp [hγ]
  have hA_orth : Orthonormal ℂ (tgSystem Γ μG A) := by
    rw [orthonormal_iff_ite]
    rintro ⟨γ₁, i₁⟩ ⟨γ₂, i₂⟩
    fin_cases i₁; fin_cases i₂
    rw [hu_eq, hu_eq, orthonormal_iff_ite.1 hu_orth γ₁ γ₂]
    simp
  have hbA : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG A p, tgSystem_mem_tgSpace Γ μG A p⟩ : V)) 1 1 :=
    finite_rieszBasis_of_orthonormal_tgSystem hA_orth
  have hbB : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG B p, tgSystem_mem_tgSpace Γ μG B p⟩ : W)) 1 1 :=
    finite_rieszBasis_of_orthonormal_tgSystem hv_orth
  have hV_span : V = Submodule.span ℂ (Set.range (tgSystem Γ μG A)) :=
    finite_tgSpace_eq_span Γ μG A
  have hW_span : W = Submodule.span ℂ (Set.range (tgSystem Γ μG B)) :=
    finite_tgSpace_eq_span Γ μG B
  have hprojW_u : ∀ γ : Γ, W.starProjection (u γ) = c₀ • tgSystem Γ μG B (γ, 0) :=
    fun γ ↦ by
      let vPerp : Lp ℂ 2 μG := s₀ • u γ - c₀ • w γ
      have hvPerp_orth : vPerp ∈ Wᗮ := by
        rw [hW_span, Submodule.mem_orthogonal]
        intro z hz
        induction hz using Submodule.span_induction with
        | mem _ hp =>
          obtain ⟨⟨γ', i'⟩, rfl⟩ := hp
          fin_cases i'
          rw [hv_eq]
          dsimp only [vPerp]
          simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
            huw_zero, hwu_zero, mul_zero]
          rw [orthonormal_iff_ite.1 hu_orth γ' γ, orthonormal_iff_ite.1 hw_orth γ' γ]
          by_cases hγ : γ' = γ
          · subst hγ; simp only [↓reduceIte, mul_one, hc₀_conj, hs₀_conj]; ring
          · simp [hγ]
        | zero => simp
        | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
      have hdecomp : u γ - c₀ • tgSystem Γ μG B (γ, 0) = s₀ • vPerp := by
        rw [hv_eq]
        dsimp only [vPerp]
        have h1c : (1 : ℂ) - c₀ * c₀ = s₀ * s₀ := by linear_combination -hcs_sq
        calc u γ - c₀ • (c₀ • u γ + s₀ • w γ)
            = (1 - c₀ * c₀) • u γ - (c₀ * s₀) • w γ := by
              rw [smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub, sub_smul, one_smul]
          _ = s₀ • (s₀ • u γ - c₀ • w γ) := by
              rw [h1c, smul_sub, smul_smul, smul_smul, mul_comm s₀ c₀]
      exact Submodule.eq_starProjection_of_mem_orthogonal
        (Submodule.smul_mem W c₀ (tgSystem_mem_tgSpace Γ μG B (γ, 0)))
        (hdecomp ▸ Submodule.smul_mem Wᗮ _ hvPerp_orth)
  have hprojV_v : ∀ γ : Γ, V.starProjection (tgSystem Γ μG B (γ, 0)) = c₀ • u γ :=
    fun γ ↦ by
      have hw_orthV : s₀ • w γ ∈ Vᗮ := by
        refine Submodule.smul_mem Vᗮ _ ?_
        rw [hV_span, Submodule.mem_orthogonal]
        intro z hz
        induction hz using Submodule.span_induction with
        | mem _ hp =>
          obtain ⟨⟨γ', i'⟩, rfl⟩ := hp; fin_cases i'; rw [hu_eq]; exact huw_zero γ' γ
        | zero => simp
        | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
      have hdecomp : tgSystem Γ μG B (γ, 0) - c₀ • u γ = s₀ • w γ := by
        rw [hv_eq]; dsimp only; abel
      have hu_mem : c₀ • u γ ∈ V := by
        rw [← hu_eq (γ, 0)]
        exact Submodule.smul_mem V c₀ (tgSystem_mem_tgSpace Γ μG A (γ, 0))
      exact Submodule.eq_starProjection_of_mem_orthogonal hu_mem (hdecomp ▸ hw_orthV)
  have hnorm_c₀ : ‖c₀‖ = 2⁻¹ := by
    dsimp only [c₀]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hv_orth_γ : Orthonormal ℂ (fun γ : Γ ↦ tgSystem Γ μG B (γ, 0)) :=
    orthonormal_iff_ite.2 fun γ₁ γ₂ ↦ by simpa using orthonormal_iff_ite.1 hv_orth (γ₁, 0) (γ₂, 0)
  have hnorm_projW : ∀ f ∈ V, ‖W.starProjection f‖ = 2⁻¹ * ‖f‖ :=
    finite_norm_proj_eq_half V W (tgSystem Γ μG A) (fun γ ↦ tgSystem Γ μG B (γ, 0)) u
      hV_span hu_eq hu_orth hv_orth_γ hprojW_u hnorm_c₀
  have hnorm_projV : ∀ g ∈ W, ‖V.starProjection g‖ = 2⁻¹ * ‖g‖ :=
    finite_norm_proj_eq_half W V (tgSystem Γ μG B) u (fun γ ↦ tgSystem Γ μG B (γ, 0))
      hW_span (fun ⟨γ, i⟩ ↦ by rw [Fin.eq_zero i]) hv_orth_γ hu_orth hprojV_v hnorm_c₀
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by
    have hu1 : tgSystem Γ μG A (1, 0) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ tgSystem_mem_tgSpace Γ μG A (1, 0))
    have hnorm : ‖tgSystem Γ μG A (1, 0)‖ = 1 := hA_orth.1 (1, 0)
    rw [hu1, norm_zero] at hnorm
    norm_num at hnorm
  have hW_ne : W ≠ ⊥ := fun hbot ↦ by
    have hv1 : tgSystem Γ μG B (1, 0) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ tgSystem_mem_tgSpace Γ μG B (1, 0))
    have hnorm : ‖tgSystem Γ μG B (1, 0)‖ = 1 := hv_orth.1 (1, 0)
    rw [hv1, norm_zero] at hnorm
    norm_num at hnorm
  have hVW_eq : V.infCosineAngle W = 2⁻¹ := by
    refine le_antisymm ?_ ((Submodule.le_infCosineAngle_iff V W hV_ne).2 fun f hf ↦
      (hnorm_projW f hf).ge)
    have hle := Submodule.infCosineAngle_mul_norm_le V W (tgSystem_mem_tgSpace Γ μG A (1, 0))
    rw [hnorm_projW _ (tgSystem_mem_tgSpace Γ μG A (1, 0)), hA_orth.1 (1, 0),
      mul_one, mul_one] at hle
    exact hle
  have hWV_eq : W.infCosineAngle V = 2⁻¹ := by
    refine le_antisymm ?_ ((Submodule.le_infCosineAngle_iff W V hW_ne).2 fun g hg ↦
      (hnorm_projV g hg).ge)
    have hle := Submodule.infCosineAngle_mul_norm_le W V (tgSystem_mem_tgSpace Γ μG B (1, 0))
    rw [hnorm_projV _ (tgSystem_mem_tgSpace Γ μG B (1, 0)), hv_orth.1 (1, 0),
      mul_one, mul_one] at hle
    exact hle
  have hVW_ne : V ≠ W := fun heq ↦ by
    have h1 := hVW_eq
    rw [heq, Submodule.infCosineAngle_self] at h1
    norm_num at h1
  have hObl : ObliqueTGDualExists Γ μG A B :=
    (thm_4_1_i_iff_ii Γ μG A B).2 ⟨hVW_eq ▸ by norm_num, hWV_eq ▸ by norm_num⟩
  let A' : Fin 1 → Lp ℂ 2 μG := fun _ ↦ (2 : ℂ) • B 0
  have hA'_eq : ∀ p : Γ × Fin 1, tgSystem Γ μG A' p = (2 : ℂ) • tgSystem Γ μG B p :=
    fun ⟨γ, i⟩ ↦ by
      fin_cases i
      rw [tgSystem_apply, tgSystem_apply]
      exact map_smul (leftTranslateLp μG (γ : DihedralGroup 3)) (2 : ℂ) (B 0)
  have hA'W : ∀ p : Γ × Fin 1, tgSystem Γ μG A' p ∈ W := fun p ↦
    hA'_eq p ▸ Submodule.smul_mem W (2 : ℂ) (tgSystem_mem_tgSpace Γ μG B p)
  have hbA' : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W)) 4 4 := by
    refine InnerProductSpace.isRieszBasis_iff.mpr
      ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨by norm_num, le_rfl, fun s c ↦ ?_⟩, ?_⟩
    · have hsum_eq :
          ((∑ p ∈ s, c p • (⟨tgSystem Γ μG A' p, hA'W p⟩ : W) : W) : Lp ℂ 2 μG) =
            (2 : ℂ) • ∑ p ∈ s, c p • tgSystem Γ μG B p := by
        rw [Submodule.coe_sum]
        simp_rw [Submodule.coe_smul_of_tower, hA'_eq, Finset.smul_sum, smul_smul, mul_comm]
      have hnorm : ‖∑ p ∈ s, c p • (⟨tgSystem Γ μG A' p, hA'W p⟩ : W)‖ ^ 2 =
          4 * ∑ p ∈ s, ‖c p‖ ^ 2 := by
        rw [← Submodule.norm_coe, hsum_eq, norm_smul, mul_pow]
        have hpyth : ‖∑ p ∈ s, c p • tgSystem Γ μG B p‖ ^ 2 = ∑ p ∈ s, ‖c p‖ ^ 2 := by
          simpa [LinearIsometry.toSpanSingleton_apply] using
            hv_orth.orthogonalFamily.norm_sum c s
        rw [hpyth]
        norm_num
      exact ⟨hnorm.ge, hnorm.le⟩
    · obtain ⟨_, hdenseB⟩ := InnerProductSpace.isRieszBasis_iff.1 hbB
      have hspan_eq :
          Submodule.span ℂ
              (Set.range fun p : Γ × Fin 1 ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W)) =
            Submodule.span ℂ
              (Set.range fun p : Γ × Fin 1 ↦
                (⟨tgSystem Γ μG B p, tgSystem_mem_tgSpace Γ μG B p⟩ : W)) := by
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨p, rfl⟩
          dsimp only
          rw [show (⟨tgSystem Γ μG A' p, hA'W p⟩ : W) =
              (2 : ℂ) • (⟨tgSystem Γ μG B p, tgSystem_mem_tgSpace Γ μG B p⟩ : W) from
            Subtype.ext (hA'_eq p)]
          exact Submodule.smul_mem _ (2 : ℂ) (Submodule.subset_span ⟨p, rfl⟩)
        · rintro _ ⟨p, rfl⟩
          dsimp only
          rw [show (⟨tgSystem Γ μG B p, tgSystem_mem_tgSpace Γ μG B p⟩ : W) =
              (2⁻¹ : ℂ) • (⟨tgSystem Γ μG A' p, hA'W p⟩ : W) from Subtype.ext (by
                simp only [Submodule.coe_smul_of_tower, hA'_eq p, smul_smul]; norm_num)]
          exact Submodule.smul_mem _ (2⁻¹ : ℂ) (Submodule.subset_span ⟨p, rfl⟩)
      rwa [hspan_eq]
  have hbio : ∀ γ γ' : Γ, ∀ i i' : Fin 1,
      ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
        if i = i' ∧ γ = γ' then 1 else 0 := fun γ γ' i i' ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : i' = 0 := Subsingleton.elim i' 0
    rw [hA'_eq (γ', 0), hu_eq (γ, 0), hv_eq (γ', 0)]
    simp only [smul_add, smul_smul, inner_add_right, inner_smul_right, huw_zero, mul_zero,
      add_zero]
    rw [orthonormal_iff_ite.1 hu_orth γ γ']
    by_cases hγ : γ = γ'
    · subst hγ; simp only [↓reduceIte, mul_one, true_and]; dsimp only [c₀]; norm_num
    · simp [hγ]
  obtain ⟨_, hrepV, hrepW, _, _⟩ :=
    thm_4_2_global_forward (tgSystem_mem_tgSpace Γ μG A) hbA hA'W hbA' hbio
  exact ⟨hdisc, htopgrp, hsc, hlc, ht2, hborel, μG, hsf, hinv, Γ, hΓ_disc, hΓ_comm,
    A, B, isTranslationInvariant_tgSpace Γ μG A, isTranslationInvariant_tgSpace Γ μG B,
    hVW_ne, hVW_eq, hWV_eq, hbA, hObl, A', hA'W, hbA', hbio, hrepV, hrepW⟩

end NonAbelianWitness

end Papers.arxiv_2301_07448
