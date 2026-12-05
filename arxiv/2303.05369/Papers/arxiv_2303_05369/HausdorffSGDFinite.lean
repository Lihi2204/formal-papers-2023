module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.SGDGridCoverings

import PaperLib.Probability.Moments.SquaredSubgaussianMGF
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Appendix B: Finite-Sample Grid-Covering Generalization Bound (`eq:HausdorffNumber2`)

Formalization of the finite-sample grid covering generalization tail bound (`eq:HausdorffNumber2`,
`main.tex` l. 613) under Assumption `\label{a:M}`
(`HasSGDMCoupling`) and standard Lean axioms. The asymptotic Hausdorff / upper-box dimension bound
of Şimşekli et al. `[Theorem 2]` and its non-vacuity witness live in
`Papers/arxiv-2303.05369/HausdorffSGD.lean`.

## Main declarations

* `Papers.«arxiv-2303.05369».prob_supTrajAbsGenError_le_of_sgdGridCover`: finite-sample grid
  covering generalization tail bound (`eq:HausdorffNumber2`).

## Source correspondence

* Eq. `(eq:HausdorffNumber2)` & Proof of `[simsekli2020hausdorff, Theorem 2]`, steps `(a)`–`(b)`
  (`main.tex`, ll. 612–639): `prob_supTrajAbsGenError_le_of_sgdGridCover`.

## Source notes

* Line 628 picks `q` uniform over `N^*_ε(s|u)` while eq. `(eq:HausdorffNumber3)` evaluates
  `D_KL` at `log N_ε(s|u)`; using `q` uniform over `N_ε(s|u)` ensures `sgdGridSigma`-measurability
  in eq. `(eq:HausdorffNumber4)` and supports the deterministic `p` in `N^*_ε ⊆ N_ε`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set Bornology
open scoped ENNReal NNReal Topology

section FiniteSampleCoveringBound

private lemma klDiv_dirac_le_of_singleton_pos {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x₀ : α) (μ : Measure α) [IsProbabilityMeasure μ]
    (hpos : 0 < μ {x₀}) :
    klDiv (Measure.dirac x₀) μ ≤ ENNReal.ofReal (-Real.log (μ.real {x₀})) := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hf_int : Integrable f (Measure.dirac x₀) :=
    Integrable.of_mem_Icc (-C) C hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.mp (hC x))
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) μ :=
    Integrable.of_mem_Icc 0 (Real.exp C) hf.exp.aemeasurable
      (ae_of_all _ fun x ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (abs_le.mp (hC x)).2⟩)
  have hdir_eq : ∫ x, f x ∂(Measure.dirac x₀) = f x₀ := integral_dirac f x₀
  have hind_int : Integrable (({x₀} : Set α).indicator fun x ↦ Real.exp (f x)) μ :=
    hexp_int.indicator (measurableSet_singleton x₀)
  have hle_exp : ∫ x, ({x₀} : Set α).indicator (fun x ↦ Real.exp (f x)) x ∂μ ≤
      ∫ x, Real.exp (f x) ∂μ := by
    refine integral_mono_ae hind_int hexp_int (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ ({x₀} : Set α)
    · simp [hx]
    · simp [hx, (Real.exp_pos _).le]
  have hind_val : ∫ x, ({x₀} : Set α).indicator (fun x ↦ Real.exp (f x)) x ∂μ =
      μ.real {x₀} * Real.exp (f x₀) := by
    have hfun : (({x₀} : Set α).indicator fun x ↦ Real.exp (f x)) =
        ({x₀} : Set α).indicator (fun _ ↦ Real.exp (f x₀)) := by
      ext x
      by_cases hx : x = x₀
      · simp [hx]
      · simp [hx]
    rw [hfun, integral_indicator_const _ (measurableSet_singleton x₀), smul_eq_mul]
  have hμ_ne_top : μ {x₀} ≠ ⊤ := measure_ne_top μ {x₀}
  have hreal_pos : 0 < μ.real {x₀} := ENNReal.toReal_pos hpos.ne' hμ_ne_top
  have hlog_le : Real.log (μ.real {x₀}) + f x₀ ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
    have hprod_pos : 0 < μ.real {x₀} * Real.exp (f x₀) := mul_pos hreal_pos (Real.exp_pos _)
    calc Real.log (μ.real {x₀}) + f x₀
        = Real.log (μ.real {x₀} * Real.exp (f x₀)) := by
          rw [Real.log_mul hreal_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (∫ x, Real.exp (f x) ∂μ) :=
          Real.log_le_log hprod_pos (hind_val ▸ hle_exp)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hdir_eq]
  linarith

private lemma measurable_uncurry_of_countable_right {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [Countable B] [MeasurableSingletonClass B]
    {f : A → B → C} (hf : ∀ b : B, Measurable fun a ↦ f a b) :
    Measurable (Function.uncurry f) := by
  intro S hS
  have heq : Function.uncurry f ⁻¹' S = ⋃ b : B, ((fun a ↦ f a b) ⁻¹' S) ×ˢ {b} := by
    ext ⟨a, b⟩
    simp [Function.uncurry_apply_pair]
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦ ((hf b hS).prod (measurableSet_singleton b))

private noncomputable def sgdGridUniformWeight (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d → ℤ) : ℝ≥0∞ := by
  classical
  exact if 0 < sgdGridCount d ε A ∧ sgdGridCount d ε A < ⊤ then
    (if j ∈ sgdGridIndices d ε A then (sgdGridCount d ε A)⁻¹ else 0)
  else if j = 0 then 1 else 0

private lemma tsum_sgdGridUniformWeight (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    ∑' j : Fin d → ℤ, sgdGridUniformWeight d ε A j = 1 := by
  classical
  by_cases hcond : 0 < sgdGridCount d ε A ∧ sgdGridCount d ε A < ⊤
  · have hfin : (sgdGridIndices d ε A).Finite := sgdGridCount_lt_top_iff.mp hcond.2
    have hne : (sgdGridIndices d ε A).Nonempty := sgdGridCount_pos_iff.mp hcond.1
    have hcard_pos : 0 < hfin.toFinset.card := Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne)
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · have hsum : ∑ j ∈ hfin.toFinset, sgdGridUniformWeight d ε A j =
          ∑ _j ∈ hfin.toFinset, ((hfin.toFinset.card : ℝ≥0∞))⁻¹ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_mem : j ∈ sgdGridIndices d ε A := hfin.mem_toFinset.mp hj
        dsimp only [sgdGridUniformWeight]
        rw [ite_eq_left hcond, ite_eq_left hj_mem, sgdGridCount_eq_of_finite hfin]
      rw [hsum, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)]
    · intro j hj
      have hnot : j ∉ sgdGridIndices d ε A := fun h ↦ hj (hfin.mem_toFinset.mpr h)
      dsimp only [sgdGridUniformWeight]
      rw [ite_eq_left hcond, ite_eq_right hnot]
  · rw [tsum_eq_sum (s := ({0} : Finset (Fin d → ℤ)))]
    · simp [sgdGridUniformWeight, hcond]
    · intro j hj
      have hne0 : j ≠ 0 := by simpa using hj
      simp [sgdGridUniformWeight, hcond, hne0]

private noncomputable def sgdGridUniformMeasure (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Measure (Fin d → ℤ) :=
  Measure.sum fun j : Fin d → ℤ ↦ sgdGridUniformWeight d ε A j • Measure.dirac j

private lemma isProbabilityMeasure_sgdGridUniformMeasure (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (sgdGridUniformMeasure d ε A) := by
  refine ⟨?_⟩
  rw [sgdGridUniformMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact tsum_sgdGridUniformWeight d ε A

private lemma sgdGridUniformMeasure_apply (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (S : Set (Fin d → ℤ)) :
    sgdGridUniformMeasure d ε A S =
      ∑' j : Fin d → ℤ, S.indicator (sgdGridUniformWeight d ε A) j := by
  rw [sgdGridUniformMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j ∈ S
  · simp [hj, Measure.dirac_apply_of_mem]
  · simp [hj, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma lintegral_sgdGridUniformMeasure (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (φ : (Fin d → ℤ) → ℝ≥0∞) :
    ∫⁻ j, φ j ∂(sgdGridUniformMeasure d ε A) =
      ∑' j : Fin d → ℤ, sgdGridUniformWeight d ε A j * φ j := by
  rw [sgdGridUniformMeasure, lintegral_sum_measure]
  refine tsum_congr fun j ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete]
  rfl

private lemma measurable_sgdGridUniformWeight_of_meas {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {d : ℕ} {ε : ℝ} {W_set : Ω → Set (EuclideanSpace ℝ (Fin d))}
    (hW : ∀ j : Fin d → ℤ, MeasurableSet[mΩ] {x : Ω | j ∈ sgdGridIndices d ε (W_set x)})
    (j : Fin d → ℤ) :
    @Measurable Ω ℝ≥0∞ mΩ _ (fun x ↦ sgdGridUniformWeight d ε (W_set x) j) := by
  let : MeasurableSpace Ω := mΩ
  classical
  have hcnt := measurable_sgdGridCount_of_meas mΩ hW
  have hcond_meas : MeasurableSet[mΩ]
      {x : Ω | 0 < sgdGridCount d ε (W_set x) ∧ sgdGridCount d ε (W_set x) < ⊤} :=
    (measurableSet_lt measurable_const hcnt).inter (measurableSet_lt hcnt measurable_const)
  have hinv_meas : @Measurable Ω ℝ≥0∞ mΩ _ (fun x ↦ (sgdGridCount d ε (W_set x))⁻¹) :=
    measurable_inv.comp hcnt
  have htrue : @Measurable Ω ℝ≥0∞ mΩ _ (fun x ↦
      if j ∈ sgdGridIndices d ε (W_set x) then (sgdGridCount d ε (W_set x))⁻¹ else 0) :=
    Measurable.ite (hW j) hinv_meas measurable_const
  exact Measurable.ite hcond_meas htrue measurable_const

section MaxGridSelector

private noncomputable def sgdMaxGridAt {d : ℕ} {ε : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (gp : (Fin d → ℤ) → ℝ) (enc : (Fin d → ℤ) → ℕ)
    (hcond : 0 < sgdGridCount d ε A ∧ sgdGridCount d ε A < ⊤) : Fin d → ℤ := by
  classical
  let hfin : (sgdGridIndices d ε A).Finite := sgdGridCount_lt_top_iff.mp hcond.2
  have hFne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr (sgdGridCount_pos_iff.mp hcond.1)
  let m := hfin.toFinset.sup' hFne gp
  let F_max := hfin.toFinset.filter (fun j ↦ gp j = m)
  have hF_max_ne : F_max.Nonempty := by
    obtain ⟨j, hjF, hj_eq⟩ := Finset.exists_mem_eq_sup' hFne gp
    exact ⟨j, Finset.mem_filter.mpr ⟨hjF, hj_eq.symm⟩⟩
  exact (Finset.exists_min_image F_max enc hF_max_ne).choose

private lemma sgdMaxGridAt_spec {d : ℕ} {ε : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (gp : (Fin d → ℤ) → ℝ) (enc : (Fin d → ℤ) → ℕ)
    (hcond : 0 < sgdGridCount d ε A ∧ sgdGridCount d ε A < ⊤) :
    sgdMaxGridAt gp enc hcond ∈ sgdGridIndices d ε A ∧
    (∀ k ∈ sgdGridIndices d ε A, gp k ≤ gp (sgdMaxGridAt gp enc hcond)) ∧
    (∀ k, enc k < enc (sgdMaxGridAt gp enc hcond) → k ∈ sgdGridIndices d ε A →
      gp k < gp (sgdMaxGridAt gp enc hcond)) := by
  classical
  let hfin : (sgdGridIndices d ε A).Finite := sgdGridCount_lt_top_iff.mp hcond.2
  have hFne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr (sgdGridCount_pos_iff.mp hcond.1)
  let m := hfin.toFinset.sup' hFne gp
  let F_max := hfin.toFinset.filter (fun j ↦ gp j = m)
  have hF_max_ne : F_max.Nonempty := by
    obtain ⟨j, hjF, hj_eq⟩ := Finset.exists_mem_eq_sup' hFne gp
    exact ⟨j, Finset.mem_filter.mpr ⟨hjF, hj_eq.symm⟩⟩
  have hch := (Finset.exists_min_image F_max enc hF_max_ne).choose_spec
  have hj_def : sgdMaxGridAt gp enc hcond =
      (Finset.exists_min_image F_max enc hF_max_ne).choose := rfl
  rw [← hj_def] at hch
  have hmem_filt := Finset.mem_filter.mp hch.1
  refine ⟨hfin.mem_toFinset.mp hmem_filt.1, ?_, ?_⟩
  · intro k hk
    rw [hmem_filt.2]
    exact Finset.le_sup' gp (hfin.mem_toFinset.mpr hk)
  · intro k hlt hk
    have hle : gp k ≤ gp (sgdMaxGridAt gp enc hcond) := by
      rw [hmem_filt.2]
      exact Finset.le_sup' gp (hfin.mem_toFinset.mpr hk)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hk_max : k ∈ F_max :=
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hk, heq.trans hmem_filt.2⟩
    have hmin := hch.2 k hk_max
    omega

private noncomputable def sgdMaxGridIndex {Ω : Type*} {d : ℕ} (ε : ℝ)
    (W_at : Ω → Set (EuclideanSpace ℝ (Fin d))) (g : Ω → (Fin d → ℤ) → ℝ)
    (enc : (Fin d → ℤ) → ℕ) (p : Ω) : Fin d → ℤ := by
  classical
  exact if hcond : 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤
    then sgdMaxGridAt (g p) enc hcond
    else 0

private lemma sgdMaxGridIndex_spec {Ω : Type*} {d : ℕ} {ε : ℝ}
    {W_at : Ω → Set (EuclideanSpace ℝ (Fin d))} {g : Ω → (Fin d → ℤ) → ℝ}
    {enc : (Fin d → ℤ) → ℕ} {p : Ω}
    (hcond : 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤) :
    sgdMaxGridIndex ε W_at g enc p ∈ sgdGridIndices d ε (W_at p) ∧
    (∀ k ∈ sgdGridIndices d ε (W_at p), g p k ≤ g p (sgdMaxGridIndex ε W_at g enc p)) ∧
    (∀ k, enc k < enc (sgdMaxGridIndex ε W_at g enc p) →
      k ∈ sgdGridIndices d ε (W_at p) → g p k < g p (sgdMaxGridIndex ε W_at g enc p)) := by
  dsimp only [sgdMaxGridIndex]
  rw [dite_eq_left hcond]
  exact sgdMaxGridAt_spec (g p) enc hcond

private lemma sgdMaxGridIndex_unique {Ω : Type*} {d : ℕ} {ε : ℝ}
    {W_at : Ω → Set (EuclideanSpace ℝ (Fin d))} {g : Ω → (Fin d → ℤ) → ℝ}
    {enc : (Fin d → ℤ) → ℕ} (henc_inj : Function.Injective enc) {p : Ω} {j₀ : Fin d → ℤ}
    (hcond : 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤)
    (hj₀ : j₀ ∈ sgdGridIndices d ε (W_at p) ∧
      (∀ k, k ∈ sgdGridIndices d ε (W_at p) → g p k ≤ g p j₀) ∧
      (∀ k, enc k < enc j₀ → k ∈ sgdGridIndices d ε (W_at p) → g p k < g p j₀)) :
    sgdMaxGridIndex ε W_at g enc p = j₀ := by
  have hs := sgdMaxGridIndex_spec (ε := ε) (W_at := W_at) (g := g) (enc := enc) hcond
  by_contra hne
  have henc_ne : enc (sgdMaxGridIndex ε W_at g enc p) ≠ enc j₀ := fun h ↦ hne (henc_inj h)
  rcases lt_or_gt_of_ne henc_ne with hlt | hgt
  · have h1 := hj₀.2.2 (sgdMaxGridIndex ε W_at g enc p) hlt hs.1
    have h2 := hs.2.1 j₀ hj₀.1
    linarith
  · have h1 := hs.2.2 j₀ hgt hj₀.1
    have h2 := hj₀.2.1 (sgdMaxGridIndex ε W_at g enc p) hs.1
    linarith

private lemma measurable_sgdMaxGridIndex {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {ε : ℝ}
    {W_at : Ω → Set (EuclideanSpace ℝ (Fin d))}
    (hgrid : ∀ j : Fin d → ℤ, MeasurableSet {p : Ω | j ∈ sgdGridIndices d ε (W_at p)})
    {g : Ω → (Fin d → ℤ) → ℝ} (hg : ∀ k : Fin d → ℤ, Measurable fun p : Ω ↦ g p k)
    {enc : (Fin d → ℤ) → ℕ} (henc_inj : Function.Injective enc) :
    Measurable (sgdMaxGridIndex ε W_at g enc) := by
  have hcnt := measurable_sgdGridCount_of_meas inferInstance hgrid
  have hcond_meas : MeasurableSet {p : Ω |
      0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤} :=
    (measurableSet_lt measurable_const hcnt).inter (measurableSet_lt hcnt measurable_const)
  have hIsMax_meas : ∀ j₀ : Fin d → ℤ, MeasurableSet {p : Ω |
      j₀ ∈ sgdGridIndices d ε (W_at p) ∧
      (∀ k : Fin d → ℤ, k ∈ sgdGridIndices d ε (W_at p) → g p k ≤ g p j₀) ∧
      (∀ k : Fin d → ℤ, enc k < enc j₀ →
        k ∈ sgdGridIndices d ε (W_at p) → g p k < g p j₀)} := by
    intro j₀
    have h2 : MeasurableSet (⋂ k : Fin d → ℤ,
        {p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k ≤ g p j₀}) :=
      MeasurableSet.iInter fun k ↦ (hgrid k).compl.union (measurableSet_le (hg k) (hg j₀))
    have h3 : MeasurableSet (⋂ k : Fin d → ℤ,
        {p | enc k < enc j₀}ᶜ ∪
          ({p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k < g p j₀})) :=
      MeasurableSet.iInter fun k ↦ by
        by_cases hk : enc k < enc j₀
        · have hsub : {p : Ω | enc k < enc j₀}ᶜ ∪
              ({p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k < g p j₀}) =
              {p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k < g p j₀} := by
            ext p; simp [hk]
          rw [hsub]
          exact (hgrid k).compl.union (measurableSet_lt (hg k) (hg j₀))
        · have hsub : {p : Ω | enc k < enc j₀}ᶜ ∪
              ({p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k < g p j₀}) = Set.univ := by
            ext p; simp [hk]
          rw [hsub]
          exact MeasurableSet.univ
    have heq : {p : Ω |
        j₀ ∈ sgdGridIndices d ε (W_at p) ∧
        (∀ k : Fin d → ℤ, k ∈ sgdGridIndices d ε (W_at p) → g p k ≤ g p j₀) ∧
        (∀ k : Fin d → ℤ, enc k < enc j₀ →
          k ∈ sgdGridIndices d ε (W_at p) → g p k < g p j₀)} =
        {p | j₀ ∈ sgdGridIndices d ε (W_at p)} ∩
        ((⋂ k : Fin d → ℤ,
          {p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k ≤ g p j₀}) ∩
        (⋂ k : Fin d → ℤ,
          {p | enc k < enc j₀}ᶜ ∪
            ({p | k ∈ sgdGridIndices d ε (W_at p)}ᶜ ∪ {p | g p k < g p j₀}))) := by
      ext p
      simp [or_iff_not_imp_left]
    rw [heq]
    exact (hgrid j₀).inter (h2.inter h3)
  intro S _
  have hpre : sgdMaxGridIndex ε W_at g enc ⁻¹' S =
      ⋃ j₀ ∈ S, sgdMaxGridIndex ε W_at g enc ⁻¹' {j₀} := by
    ext p; simp
  rw [hpre]
  refine MeasurableSet.iUnion fun j₀ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have heq : sgdMaxGridIndex ε W_at g enc ⁻¹' {j₀} =
      ({p | 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤} ∩
        {p | j₀ ∈ sgdGridIndices d ε (W_at p) ∧
          (∀ k, k ∈ sgdGridIndices d ε (W_at p) → g p k ≤ g p j₀) ∧
          (∀ k, enc k < enc j₀ → k ∈ sgdGridIndices d ε (W_at p) → g p k < g p j₀)}) ∪
      (if j₀ = 0 then
        {p | 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤}ᶜ
      else ∅) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    by_cases hcond : 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤
    · have hj0_false : ¬ (p ∈ if j₀ = 0 then
          {p | 0 < sgdGridCount d ε (W_at p) ∧ sgdGridCount d ε (W_at p) < ⊤}ᶜ
          else ∅) := by
        by_cases h0 : j₀ = 0 <;> simp [h0, hcond]
      simp only [hcond, true_and, hj0_false, or_false]
      constructor
      · rintro rfl
        exact sgdMaxGridIndex_spec hcond
      · exact fun hs ↦ sgdMaxGridIndex_unique henc_inj hcond hs
    · have hj_0 : sgdMaxGridIndex ε W_at g enc p = 0 := by
        dsimp only [sgdMaxGridIndex]
        exact dite_eq_right hcond
      rw [hj_0]
      by_cases h0 : j₀ = 0 <;> simp [h0, hcond, eq_comm]
  rw [heq]
  refine (hcond_meas.inter (hIsMax_meas j₀)).union ?_
  by_cases h0 : j₀ = 0
  · simp [h0, hcond_meas.compl]
  · simp [h0]

end MaxGridSelector

section ExponentialMomentDecoupling

private lemma sgdGridExpMomentBound {U Z : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    {n d : ℕ} (hn : 1 ≤ n) (P_U : Measure U) [IsProbabilityMeasure P_U]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    (W_set : U → (k : ℕ) → (Fin k → Z) → Set (EuclideanSpace ℝ (Fin d)))
    (hW_slice_meas : ∀ (u : U) (k : ℕ), 1 ≤ k → ∀ (r : ℚ), 0 < r → ∀ (j : Fin d → ℤ),
      MeasurableSet {ω : ℕ → Z | j ∈ sgdGridIndices d (r : ℝ) (W_set u k (sgdPrefix k ω))})
    {M : ℝ} (hM : 1 ≤ M)
    (hM_coup : ∀ u : U, HasSGDMCoupling (Measure.infinitePi fun _ : ℕ ↦ μ)
      (sgdEmpRiskSigma ℓ) (sgdGridSigma (fun k s ↦ W_set u k s)) M)
    {ε : ℚ} (hε : 0 < ε)
    (g : (U × (ℕ → Z)) → (Fin d → ℤ) → ℝ)
    (hg_eq : ∀ p j, g p j = genError μ ℓ (sgdPrefix n p.2) (sgdGridCenter d (ε : ℝ) j) ^ 2)
    (hg_meas : Measurable (Function.uncurry g))
    (q_ker : Kernel (U × (ℕ → Z)) (Fin d → ℤ)) [IsMarkovKernel q_ker]
    (hq_apply : ∀ x, q_ker x = sgdGridUniformMeasure d (ε : ℝ) (W_set x.1 n (sgdPrefix n x.2))) :
    let P_inf : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ ↦ μ
    let lam : ℝ := 2 * (n : ℝ) - 1
    ∫⁻ x : (U × (ℕ → Z)) × (Fin d → ℤ),
        EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂((P_U.prod P_inf) ⊗ₘ q_ker) ≤
      ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) := by
  intro P_inf lam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let W_at (p : U × (ℕ → Z)) : Set (EuclideanSpace ℝ (Fin d)) :=
    W_set p.1 n (sgdPrefix n p.2)
  have hofReal : (fun x : (U × (ℕ → Z)) × (Fin d → ℤ) ↦
      EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal)) =
      fun x ↦ ENNReal.ofReal (Real.exp (lam * g x.1 x.2)) := by
    ext x; rw [EReal.exp_coe]
  have hmeas_exp : Measurable fun x : (U × (ℕ → Z)) × (Fin d → ℤ) ↦
      ENNReal.ofReal (Real.exp (lam * g x.1 x.2)) :=
    ((hg_meas.const_mul lam).exp).ennreal_ofReal
  rw [hofReal, Measure.lintegral_compProd hmeas_exp]
  rw [lintegral_prod _ hmeas_exp.lintegral_kernel_prod_right'.aemeasurable]
  refine (lintegral_mono fun u ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  dsimp only
  have hlin_u : ∫⁻ ω : ℕ → Z, ∫⁻ j : Fin d → ℤ,
      ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) ∂(q_ker (u, ω)) ∂P_inf =
      ∑' j : Fin d → ℤ, ∫⁻ ω : ℕ → Z,
        ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) *
          sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf := by
    have hterm_eq : (fun ω : ℕ → Z ↦ ∫⁻ j : Fin d → ℤ,
        ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) ∂(q_ker (u, ω))) =
        fun ω : ℕ → Z ↦ ∑' j : Fin d → ℤ,
          ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) *
            sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j := by
      ext ω
      rw [hq_apply (u, ω)]
      change ∫⁻ j, ENNReal.ofReal (Real.exp (lam * g (u, ω) j))
          ∂(sgdGridUniformMeasure d (ε : ℝ) (W_at (u, ω))) = _
      rw [lintegral_sgdGridUniformMeasure]
      exact tsum_congr fun j ↦ mul_comm _ _
    rw [hterm_eq]
    refine lintegral_tsum fun j ↦ ?_
    have h1 : Measurable fun ω : ℕ → Z ↦ ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) :=
      hmeas_exp.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have h2 := measurable_sgdGridUniformWeight_of_meas inferInstance (hW_slice_meas u n hn ε hε) j
    exact (h1.mul h2).aemeasurable
  rw [hlin_u]
  have hF_le : sgdEmpRiskSigma ℓ ≤ (inferInstance : MeasurableSpace (ℕ → Z)) :=
    sgdEmpRiskSigma_le fun w ↦ hℓ.comp (measurable_id.prodMk measurable_const)
  have hG_le : sgdGridSigma (fun k s ↦ W_set u k s) ≤
      (inferInstance : MeasurableSpace (ℕ → Z)) :=
    sgdGridSigma_le (hW_slice_meas u)
  have hterm_le : ∀ j : Fin d → ℤ,
      ∫⁻ ω : ℕ → Z, ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) *
        sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf ≤
      ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) *
        ∫⁻ ω : ℕ → Z, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf := by
    intro j
    have hg_fun : (fun ω : ℕ → Z ↦ ENNReal.ofReal (Real.exp (lam * g (u, ω) j))) =
        fun ω ↦ ENNReal.ofReal (Real.exp (lam * genError μ ℓ (sgdPrefix n ω)
          (sgdGridCenter d (ε : ℝ) j) ^ 2)) := by
      ext ω; rw [hg_eq]
    have hf_j : @Measurable (ℕ → Z) ℝ≥0∞ (sgdEmpRiskSigma ℓ) _
        (fun ω ↦ ENNReal.ofReal (Real.exp (lam * g (u, ω) j))) := by
      rw [hg_fun]
      exact measurable_exp_genError_sgdEmpRiskSigma μ hn lam (sgdGridCenter d (ε : ℝ) j)
    have hg_j : @Measurable (ℕ → Z) ℝ≥0∞ (sgdGridSigma (fun k s ↦ W_set u k s)) _
        (fun ω ↦ sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j) :=
      measurable_sgdGridUniformWeight_of_meas (sgdGridSigma (fun k s ↦ W_set u k s))
        (fun k ↦ measurableSet_sgdGridSigma_mem _ hn hε k) j
    have hdec := (hM_coup u).lintegral_mul_le hF_le hG_le hf_j hg_j
    have hsubG_j : ∫⁻ ω : ℕ → Z, ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) ∂P_inf ≤
        ENNReal.ofReal (Real.sqrt (2 * (n : ℝ))) := by
      let P_S : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
      have hmap : Measure.map (sgdPrefix n) P_inf = P_S := map_sgdPrefix_infinitePi μ n
      have hℓ_j : Measurable fun z : Z ↦ ℓ z (sgdGridCenter d (ε : ℝ) j) :=
        hℓ.comp measurable_prodMk_right
      have hgen_j : Measurable fun s : Fin n → Z ↦
          genError μ ℓ s (sgdGridCenter d (ε : ℝ) j) :=
        measurable_genError μ hℓ_j
      have hmeas_s : Measurable fun s : Fin n → Z ↦
          ENNReal.ofReal (Real.exp (lam * genError μ ℓ s (sgdGridCenter d (ε : ℝ) j) ^ 2)) :=
        ((hgen_j.pow_const 2).const_mul lam).exp.ennreal_ofReal
      have hlin_s : ∫⁻ ω : ℕ → Z, ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) ∂P_inf =
          ∫⁻ s : Fin n → Z, ENNReal.ofReal
            (Real.exp (lam * genError μ ℓ s (sgdGridCenter d (ε : ℝ) j) ^ 2)) ∂P_S := by
        rw [hg_fun, ← hmap, lintegral_map hmeas_s (measurable_sgdPrefix n)]
      rw [hlin_s]
      let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 / n
      have hc_pos : 0 < c := by
        dsimp [c]
        exact div_pos (pow_pos (by norm_num) 2) (Nat.cast_pos.mpr hn)
      have hc_val : (c : ℝ) = 1 / (4 * (n : ℝ)) := by dsimp [c]; push_cast; norm_num; ring
      have hsubG : HasSubgaussianMGF
          (fun s : Fin n → Z ↦ genError μ ℓ s (sgdGridCenter d (ε : ℝ) j)) c P_S :=
        genError_hasSubgaussianMGF_of_mem_Icc hn hℓ_j.aemeasurable
          (ae_of_all _ fun z ↦ hℓ01 z _)
      have hsq_mgf := hsubG.integral_exp_two_mul_sub_one_sq_div_le hc_pos hn
      have hsq_int := hsubG.integrable_exp_two_mul_sub_one_sq_div hc_pos hn
      have hfun_eq : (fun s : Fin n → Z ↦
          Real.exp ((2 * (n : ℝ) - 1) *
            genError μ ℓ s (sgdGridCenter d (ε : ℝ) j) ^ 2 / (4 * (n : ℝ) * (c : ℝ)))) =
          fun s ↦ Real.exp (lam * genError μ ℓ s (sgdGridCenter d (ε : ℝ) j) ^ 2) := by
        ext s; congr 1; dsimp [lam]; rw [hc_val]; field_simp [hn_pos.ne']
      rw [hfun_eq] at hsq_mgf hsq_int
      rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hsq_mgf
    calc ∫⁻ ω : ℕ → Z, ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) *
            sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf
        ≤ ENNReal.ofReal M *
            (∫⁻ ω : ℕ → Z, ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) ∂P_inf) *
            (∫⁻ ω : ℕ → Z, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf) := hdec
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.sqrt (2 * (n : ℝ))) *
            (∫⁻ ω : ℕ → Z, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf) := by
          gcongr
      _ = ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) *
            (∫⁻ ω : ℕ → Z, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf) := by
          rw [ENNReal.ofReal_mul hM_pos.le]
  calc ∑' j : Fin d → ℤ, ∫⁻ ω : ℕ → Z, ENNReal.ofReal (Real.exp (lam * g (u, ω) j)) *
          sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf
      ≤ ∑' j : Fin d → ℤ, ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) *
          ∫⁻ ω : ℕ → Z, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf :=
        tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) *
          ∑' j : Fin d → ℤ,
            ∫⁻ ω : ℕ → Z, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) *
          ∫⁻ ω : ℕ → Z,
            ∑' j : Fin d → ℤ, sgdGridUniformWeight d (ε : ℝ) (W_at (u, ω)) j ∂P_inf := by
        congr 1
        exact (lintegral_tsum fun j ↦
          (measurable_sgdGridUniformWeight_of_meas inferInstance
            (hW_slice_meas u n hn ε hε) j).aemeasurable).symm
    _ = ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) := by
        simp_rw [tsum_sgdGridUniformWeight]
        rw [lintegral_const, measure_univ, one_mul, mul_one]

end ExponentialMomentDecoupling

/-- **Finite-sample grid-covering generalization tail bound** (`main.tex`, eq.
`(eq:HausdorffNumber2)`, l. 613): for `1 ≤ n`, `1 ≤ d`, rational `0 < ε`, and `0 < δ`, under
Assumption `a:M`,
$$\mathbb{P}_{U, S}\!\left(\mathrm{IsBounded}(\mathcal{W}_{S|U}) \wedge
\sup_{w \in \mathcal{W}_{S|U}} |\mathrm{gen}(S, w)| >
\sqrt{\frac{\log N_\epsilon(S|U) + \log(2Mn/\delta)}{2n - 1} +
4\mathfrak{L}\epsilon}\right) \le \delta.$$ -/
theorem prob_supTrajAbsGenError_le_of_sgdGridCover {U Z : Type*}
    [MeasurableSpace U] [MeasurableSpace Z] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P_U : Measure U) [IsProbabilityMeasure P_U]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {𝔏 : ℝ} (h𝔏 : 0 ≤ 𝔏) (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * dist w wh)
    (W_set : U → (k : ℕ) → (Fin k → Z) → Set (EuclideanSpace ℝ (Fin d)))
    (hsup_meas : Measurable fun p : U × (ℕ → Z) ↦
      supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2)))
    (hgrid_meas : ∀ (k : ℕ), 1 ≤ k → ∀ (r : ℚ), 0 < r → ∀ (j : Fin d → ℤ),
      MeasurableSet {p : U × (ℕ → Z) |
        j ∈ sgdGridIndices d (r : ℝ) (W_set p.1 k (sgdPrefix k p.2))})
    {M : ℝ} (hM : 1 ≤ M)
    (hM_coup : ∀ u : U, HasSGDMCoupling (Measure.infinitePi fun _ : ℕ ↦ μ)
      (sgdEmpRiskSigma ℓ) (sgdGridSigma (fun k s ↦ W_set u k s)) M)
    {ε : ℚ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    let P_inf : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ ↦ μ
    (P_U.prod P_inf) {p : U × (ℕ → Z) |
      Bornology.IsBounded (W_set p.1 n (sgdPrefix n p.2)) ∧
      Real.sqrt ((Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) +
        Real.log (2 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)) <
        supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))} ≤
      ENNReal.ofReal δ := by
  intro P_inf
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hδ1)
  have hε_real : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h2Mn_gt : 1 < 2 * M * (n : ℝ) / δ := by
    rw [one_lt_div hδ]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith
  have hlog_const_pos : 0 < Real.log (2 * M * (n : ℝ) / δ) := Real.log_pos h2Mn_gt
  have hW_slice_meas : ∀ (u : U) (k : ℕ) (hk : 1 ≤ k) (r : ℚ) (hr : 0 < r) (j : Fin d → ℤ),
      MeasurableSet {ω : ℕ → Z |
        j ∈ sgdGridIndices d (r : ℝ) (W_set u k (sgdPrefix k ω))} := fun u k hk r hr j ↦
    (hgrid_meas k hk r hr j).preimage measurable_prodMk_left
  have hgrid_prod_meas : ∀ j : Fin d → ℤ, MeasurableSet {p : U × (ℕ → Z) |
      j ∈ sgdGridIndices d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2))} :=
    fun j ↦ hgrid_meas n hn ε hε j
  let W_at (p : U × (ℕ → Z)) : Set (EuclideanSpace ℝ (Fin d)) :=
    W_set p.1 n (sgdPrefix n p.2)
  let f : (U × (ℕ → Z)) → Unit → ℝ := fun p _ ↦
    supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_at p) ^ 2
  have hf_meas : Measurable (Function.uncurry f) :=
    (hsup_meas.pow_const 2).comp measurable_fst
  let Δ_val (p : U × (ℕ → Z)) : ℝ :=
    (Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) +
      Real.log (2 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)
  let Δ : (U × (ℕ → Z)) → Unit → ℝ := fun p _ ↦
    if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
    then Δ_val p else 1
  have hcnt_prod_meas : Measurable fun p : U × (ℕ → Z) ↦
      sgdGridCount d (ε : ℝ) (W_at p) :=
    measurable_sgdGridCount_of_meas inferInstance hgrid_prod_meas
  have hcond_meas : MeasurableSet {p : U × (ℕ → Z) |
      0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤} :=
    (measurableSet_lt measurable_const hcnt_prod_meas).inter
      (measurableSet_lt hcnt_prod_meas measurable_const)
  have hcard_real_meas : Measurable fun p : U × (ℕ → Z) ↦
      (sgdGridCount d (ε : ℝ) (W_at p)).toReal :=
    hcnt_prod_meas.ennreal_toReal
  have hΔ_raw_meas : Measurable fun p : U × (ℕ → Z) ↦
      if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
      then (Real.log (sgdGridCount d (ε : ℝ) (W_at p)).toReal +
        Real.log (2 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ) else 1 :=
    Measurable.ite hcond_meas
      (((hcard_real_meas.log.add measurable_const).div_const _).add measurable_const)
      measurable_const
  have hΔ_eq : (fun p : U × (ℕ → Z) ↦ Δ p ()) = fun p : U × (ℕ → Z) ↦
      if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
      then (Real.log (sgdGridCount d (ε : ℝ) (W_at p)).toReal +
        Real.log (2 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ) else 1 := by
    ext p
    by_cases hcond : 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
    · have hfin := sgdGridCount_lt_top_iff.mp hcond.2
      simp only [Δ, Δ_val, hcond, sgdGridCount_toReal_eq hfin]
    · simp only [Δ, hcond, ite_false]
  have hΔ_meas : Measurable (Function.uncurry Δ) := by
    change Measurable ((fun q : U × (ℕ → Z) ↦ Δ q ()) ∘ Prod.fst)
    rw [hΔ_eq]
    exact hΔ_raw_meas.comp measurable_fst
  have hΔ_nonneg : ∀ p : U × (ℕ → Z), 0 ≤ Δ p () := by
    intro p
    by_cases hcond : 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
    · have hfin := sgdGridCount_lt_top_iff.mp hcond.2
      have hne := sgdGridCount_pos_iff.mp hcond.1
      have h1 : 1 ≤ sgdGridCoverCard d (ε : ℝ) (W_at p) := by
        rw [sgdGridCoverCard_def]
        exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne)
      have hlog1 : 0 ≤ Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr h1)
      simp only [Δ, Δ_val, hcond]
      positivity
    · simp [Δ, hcond]
  let P_W : Kernel (U × (ℕ → Z)) Unit := Kernel.const (U × (ℕ → Z)) (Measure.dirac ())
  let P_joint : Measure ((U × (ℕ → Z)) × Unit) := (P_U.prod P_inf) ⊗ₘ P_W
  have hP_fst : P_joint.map Prod.fst = P_U.prod P_inf :=
    Measure.fst_compProd (P_U.prod P_inf) P_W
  have hevent_sub : {p : U × (ℕ → Z) |
      Bornology.IsBounded (W_at p) ∧ Real.sqrt (Δ_val p) <
        supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_at p)} ⊆
      Prod.fst '' {z : (U × (ℕ → Z)) × Unit | Δ z.1 z.2 < f z.1 z.2} := by
    rintro p ⟨hp_bdd, hp_lt⟩
    refine ⟨(p, ()), ?_, rfl⟩
    have hp_pos_sup : 0 < supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_at p) :=
      (Real.sqrt_nonneg _).trans_lt hp_lt
    have hp_ne : (W_at p).Nonempty := by
      by_contra h
      have he : W_at p = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      rw [he, supTrajAbsGenError_empty] at hp_pos_sup
      exact absurd hp_pos_sup (lt_irrefl 0)
    have hp_fin : (sgdGridIndices d (ε : ℝ) (W_at p)).Finite :=
      sgdGridIndices_finite_of_isBounded hd hε_real hp_bdd
    have hp_cond : 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤ :=
      ⟨sgdGridCount_pos_iff.mpr (sgdGridIndices_nonempty hd hε_real hp_ne),
        sgdGridCount_lt_top_iff.mpr hp_fin⟩
    have hΔ_eq_val : Δ p () = Δ_val p := by simp [Δ, hp_cond]
    change Δ p () < f p ()
    rw [hΔ_eq_val]
    have hΔ_nn : 0 ≤ Δ_val p := hΔ_eq_val ▸ hΔ_nonneg p
    calc Δ_val p = Real.sqrt (Δ_val p) ^ 2 := (Real.sq_sqrt hΔ_nn).symm
      _ < f p () := pow_lt_pow_left₀ hp_lt (Real.sqrt_nonneg _) two_ne_zero
  refine (measure_mono hevent_sub).trans ?_
  have hmap_eq : (P_U.prod P_inf)
      (Prod.fst '' {z : (U × (ℕ → Z)) × Unit | Δ z.1 z.2 < f z.1 z.2}) =
      P_joint {z : (U × (ℕ → Z)) × Unit | Δ z.1 z.2 < f z.1 z.2} := by
    have heq1 : Prod.fst '' {z : (U × (ℕ → Z)) × Unit | Δ z.1 z.2 < f z.1 z.2} =
        {p : U × (ℕ → Z) | Δ p () < f p ()} := by
      ext p
      exact ⟨fun ⟨z, hz, hzp⟩ ↦ hzp ▸ hz, fun hp ↦ ⟨(p, ()), hp, rfl⟩⟩
    have heq2 : {z : (U × (ℕ → Z)) × Unit | Δ z.1 z.2 < f z.1 z.2} =
        Prod.fst ⁻¹' {p : U × (ℕ → Z) | Δ p () < f p ()} := by
      ext ⟨p, ⟨⟩⟩; simp
    have hset : MeasurableSet {p : U × (ℕ → Z) | Δ p () < f p ()} :=
      measurableSet_lt (hΔ_meas.comp (measurable_id.prodMk (measurable_const (a := ()))))
        (hf_meas.comp (measurable_id.prodMk (measurable_const (a := ()))))
    rw [heq1, heq2, ← hP_fst, Measure.map_apply measurable_fst hset]
  rw [hmap_eq]
  let g : (U × (ℕ → Z)) → (Fin d → ℤ) → ℝ := fun p j ↦
    genError μ ℓ (sgdPrefix n p.2) (sgdGridCenter d (ε : ℝ) j) ^ 2
  have hg_meas : Measurable (Function.uncurry g) := by
    refine measurable_uncurry_of_countable_right fun j ↦ ?_
    have h1 : Measurable fun z : Z ↦ ℓ z (sgdGridCenter d (ε : ℝ) j) :=
      hℓ.comp (measurable_id.prodMk measurable_const)
    exact ((measurable_genError μ h1).comp
      ((measurable_sgdPrefix n).comp measurable_snd)).pow_const 2
  refine prob_le_of_cond_renyi_kl_with_rand P_U P_inf P_W hf_meas hΔ_meas hg_meas
    (ε := 4 * 𝔏 * (ε : ℝ)) hδ ?_
  intro ν hν
  let νm : Measure ((U × (ℕ → Z)) × Unit) := (ν : Measure ((U × (ℕ → Z)) × Unit))
  have : IsProbabilityMeasure νm := ν.prop
  have hν_ae : ∀ᵐ z ∂νm, Δ z.1 z.2 < f z.1 z.2 := (mem_fDeltaSet_iff.1 hν).2.2
  have hν_cond_ae : ∀ᵐ z ∂νm,
      0 < sgdGridCount d (ε : ℝ) (W_at z.1) ∧ sgdGridCount d (ε : ℝ) (W_at z.1) < ⊤ := by
    filter_upwards [hν_ae] with z hz
    have hf1 : f z.1 z.2 ≤ 1 := by
      have h1 := supTrajAbsGenError_le_one hn μ hℓ hℓ01 (sgdPrefix n z.1.2) (W_at z.1)
      have h0 := supTrajAbsGenError_nonneg μ ℓ (sgdPrefix n z.1.2) (W_at z.1)
      dsimp [f]; nlinarith
    by_contra hnot
    have hΔ1 : Δ z.1 z.2 = 1 := by simp [Δ, hnot]
    linarith
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat (Fin d → ℤ)
  let j_star : (U × (ℕ → Z)) → (Fin d → ℤ) := sgdMaxGridIndex (ε : ℝ) W_at g enc
  have hj_star_meas : Measurable j_star :=
    measurable_sgdMaxGridIndex hgrid_prod_meas
      (fun k ↦ hg_meas.comp (measurable_id.prodMk measurable_const)) henc_inj
  let p_ker : Kernel (U × (ℕ → Z)) (Fin d → ℤ) := Kernel.deterministic j_star hj_star_meas
  let q_ker : Kernel (U × (ℕ → Z)) (Fin d → ℤ) :=
    ⟨fun x ↦ sgdGridUniformMeasure d (ε : ℝ) (W_at x),
      Measure.measurable_of_measurable_coe _ fun S _ ↦ by
        simp_rw [sgdGridUniformMeasure_apply]
        refine Measurable.tsum fun j ↦ ?_
        by_cases hj : j ∈ S
        · simp only [Set.indicator_of_mem hj]
          exact measurable_sgdGridUniformWeight_of_meas inferInstance hgrid_prod_meas j
        · simp only [Set.indicator_of_notMem hj]
          exact measurable_const⟩
  have hq_markov : IsMarkovKernel q_ker :=
    ⟨fun x ↦ isProbabilityMeasure_sgdGridUniformMeasure _ _ _⟩
  have hg_bdd : ∀ x j, g x j ∈ Set.Icc (0 : ℝ) 1 := by
    intro x j
    have h1 : Measurable fun z : Z ↦ ℓ z (sgdGridCenter d (ε : ℝ) j) :=
      hℓ.comp measurable_prodMk_right
    have habs := abs_genError_le_of_mem_Icc (μ := μ) hn h1.aemeasurable
      (ae_of_all _ fun z ↦ hℓ01 z _) (fun i ↦ hℓ01 (sgdPrefix n x.2 i) _)
    exact ⟨sq_nonneg _, by nlinarith [abs_le.mp habs]⟩
  have hf_bdd : ∀ x u, f x u ∈ Set.Icc (0 : ℝ) 1 := by
    intro x u
    have h1 := supTrajAbsGenError_le_one hn μ hℓ hℓ01 (sgdPrefix n x.2) (W_at x)
    have h0 := supTrajAbsGenError_nonneg μ ℓ (sgdPrefix n x.2) (W_at x)
    exact ⟨sq_nonneg _, by nlinarith⟩
  have hΔ_bdd_ae : ∀ᵐ z ∂νm, Δ z.1 z.2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hν_ae] with z hz
    exact ⟨hΔ_nonneg z.1, hz.le.trans (hf_bdd z.1 z.2).2⟩
  have hΔ_int : Integrable (Function.uncurry Δ) νm :=
    Integrable.of_mem_Icc 0 1 hΔ_meas.aemeasurable hΔ_bdd_ae
  have hp_mem : p_ker ∈ tailDistortionSet νm Δ g (4 * 𝔏 * (ε : ℝ)) := by
    have hg_int : Integrable (Function.uncurry g) (νm.fst ⊗ₘ p_ker) :=
      Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable (ae_of_all _ fun x ↦ hg_bdd x.1 x.2)
    let p_comap : Kernel ((U × (ℕ → Z)) × Unit) (Fin d → ℤ) :=
      p_ker.comap Prod.fst measurable_fst
    have hsub_int : Integrable (fun z : ((U × (ℕ → Z)) × Unit) × (Fin d → ℤ) ↦
        Δ z.1.1 z.1.2 - g z.1.1 z.2) (νm ⊗ₘ p_comap) := by
      have h1 : Integrable (fun z : ((U × (ℕ → Z)) × Unit) × (Fin d → ℤ) ↦ Δ z.1.1 z.1.2)
          (νm ⊗ₘ p_comap) := by
        have hfst : (νm ⊗ₘ p_comap).map Prod.fst = νm := Measure.fst_compProd _ _
        have hΔm : Integrable (Function.uncurry Δ) ((νm ⊗ₘ p_comap).map Prod.fst) := by
          rw [hfst]; exact hΔ_int
        exact (integrable_map_measure hΔm.aestronglyMeasurable
          measurable_fst.aemeasurable).mp hΔm
      have h2 : Integrable (fun z : ((U × (ℕ → Z)) × Unit) × (Fin d → ℤ) ↦ g z.1.1 z.2)
          (νm ⊗ₘ p_comap) :=
        Integrable.of_mem_Icc 0 1
          (hg_meas.comp (measurable_fst.fst.prodMk measurable_snd)).aemeasurable
          (ae_of_all _ fun z ↦ hg_bdd z.1.1 z.2)
      exact h1.sub h2
    refine mem_tailDistortionSet_iff.mpr ⟨inferInstance, hsub_int, hΔ_int, hg_int, ?_⟩
    have hcomp_ae : ∀ᵐ z ∂(νm ⊗ₘ p_comap),
        Δ z.1.1 z.1.2 < f z.1.1 z.1.2 ∧
        (0 < sgdGridCount d (ε : ℝ) (W_at z.1.1) ∧ sgdGridCount d (ε : ℝ) (W_at z.1.1) < ⊤) ∧
        z.2 = j_star z.1.1 := by
      have h1 : ∀ x : (U × (ℕ → Z)) × Unit,
          ∀ᵐ j ∂(p_comap x), j = j_star x.1 := fun x ↦ by
        dsimp only [p_comap, p_ker]
        rw [Kernel.comap_apply, Kernel.deterministic_apply]
        exact ae_dirac_iff (measurableSet_singleton _) |>.mpr rfl
      have h2 : ∀ᵐ z ∂(νm ⊗ₘ p_comap), z.2 = j_star z.1.1 :=
        Measure.ae_compProd_of_ae_ae
          (measurableSet_eq_fun measurable_snd (hj_star_meas.comp measurable_fst.fst))
          (ae_of_all νm h1)
      have h3 := Measure.ae_compProd_of_ae_fst p_comap (measurableSet_lt hΔ_meas hf_meas) hν_ae
      have h4 := Measure.ae_compProd_of_ae_fst p_comap
        (hcond_meas.preimage measurable_fst) hν_cond_ae
      filter_upwards [h3, h4, h2] with z hz1 hz2 hz3
      exact ⟨hz1, hz2, hz3⟩
    have hpt_ae : ∀ᵐ z ∂(νm ⊗ₘ p_comap),
        Δ z.1.1 z.1.2 - g z.1.1 z.2 ≤ 4 * 𝔏 * (ε : ℝ) := by
      filter_upwards [hcomp_ae] with z ⟨hz_lt, hz_cond, hz_j⟩
      have hne : (W_at z.1.1).Nonempty := by
        obtain ⟨j, hj⟩ := sgdGridCount_pos_iff.mp hz_cond.1
        obtain ⟨w, -, hw⟩ := (mem_sgdGridIndices_iff d (ε : ℝ) (W_at z.1.1) j).mp hj
        exact ⟨w, hw⟩
      have hsup_bound := supTrajAbsGenError_sq_le_of_sgdGridIndices hd hn μ hℓ hℓ01 h𝔏 hLip
        hε_real (sgdPrefix n z.1.1.2) hne (j_star := j_star z.1.1)
        (fun k hk ↦ (sgdMaxGridIndex_spec (g := g) hz_cond).2.1 k hk)
      rw [hz_j]
      have hf_eq : f z.1.1 z.1.2 =
          supTrajAbsGenError μ ℓ (sgdPrefix n z.1.1.2) (W_at z.1.1) ^ 2 := rfl
      have hg_eq : g z.1.1 (j_star z.1.1) =
          genError μ ℓ (sgdPrefix n z.1.1.2) (sgdGridCenter d (ε : ℝ) (j_star z.1.1)) ^ 2 := rfl
      linarith
    exact (integral_mono_ae hsub_int (integrable_const (4 * 𝔏 * (ε : ℝ))) hpt_ae).trans_eq (by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  let lam : ℝ := 2 * (n : ℝ) - 1
  refine iInf_le_of_le p_ker (iInf_le_of_le hp_mem (iInf_le_of_le q_ker
    (iInf_le_of_le hq_markov (iInf_le_of_le lam (iInf_le_of_le h2n1_pos ?_)))))
  have hkl_vanish : klDiv νm (νm.fst ⊗ₘ P_W) = 0 := by
    have heq : νm = νm.fst ⊗ₘ P_W := by
      ext S hS
      rw [Measure.compProd_apply hS, Measure.fst]
      have hpair_meas : Measurable (fun p : U × (ℕ → Z) ↦ (p, ())) :=
        measurable_id.prodMk (measurable_const (a := ()))
      have hmap : νm = (νm.map Prod.fst).map (fun p : U × (ℕ → Z) ↦ (p, ())) := by
        rw [Measure.map_map hpair_meas measurable_fst]
        exact Measure.map_id.symm
      nth_rw 1 [hmap]
      rw [Measure.map_apply hpair_meas hS,
        ← setLIntegral_one ((fun p : U × (ℕ → Z) ↦ (p, ())) ⁻¹' S),
        ← lintegral_indicator (MeasurableSet.preimage hS hpair_meas)]
      refine lintegral_congr fun p ↦ ?_
      simp only [P_W, Kernel.const_apply]
      rw [Measure.dirac_apply' () MeasurableSet.of_discrete]
      by_cases hp : (p, ()) ∈ S <;> simp [hp]
    rw [← heq, klDiv_self]
  rw [hkl_vanish, EReal.coe_ennreal_zero]
  have hae_fst : ∀ᵐ p : U × (ℕ → Z) ∂νm.fst,
      0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤ := by
    have hcompl_eq : {p : U × (ℕ → Z) |
        ¬(0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤)} =
        {p : U × (ℕ → Z) |
          0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤}ᶜ := rfl
    rw [ae_iff, Measure.fst, hcompl_eq, Measure.map_apply measurable_fst hcond_meas.compl]
    exact ae_iff.mp hν_cond_ae
  have hdiv_bound : ∫⁻ p : U × (ℕ → Z), renyiDiv 1 (p_ker p) (q_ker p) ∂νm.fst ≤
      ∫⁻ p : U × (ℕ → Z), ENNReal.ofReal (Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ))
        ∂νm.fst := by
    refine lintegral_mono_ae (hae_fst.mono fun p hp ↦ ?_)
    rw [renyiDiv_one]
    have hfin := sgdGridCount_lt_top_iff.mp hp.2
    have hj_mem := (sgdMaxGridIndex_spec (g := g) (enc := enc) hp).1
    have hq_val : q_ker p {j_star p} = (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ≥0∞)⁻¹ := by
      change sgdGridUniformMeasure d (ε : ℝ) (W_at p) {j_star p} = _
      rw [sgdGridUniformMeasure_apply, tsum_eq_single (j_star p)]
      · rw [Set.indicator_of_mem (Set.mem_singleton (j_star p))]
        dsimp only [sgdGridUniformWeight]
        rw [ite_eq_left hp, ite_eq_left hj_mem, sgdGridCount_eq_of_finite hfin,
          sgdGridCoverCard_def, ← Set.ncard_coe_finset, hfin.coe_toFinset]
      · intro j hj; simp [hj]
    have hq_pos : 0 < q_ker p {j_star p} := by
      rw [hq_val, ENNReal.inv_pos]
      exact ENNReal.natCast_ne_top _
    refine (klDiv_dirac_le_of_singleton_pos (j_star p) (q_ker p) hq_pos).trans_eq ?_
    have hreal : (q_ker p).real {j_star p} = (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ)⁻¹ := by
      rw [Measure.real, hq_val, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hreal, Real.log_inv, neg_neg]
  have hcard_int : Integrable (fun p : U × (ℕ → Z) ↦
      if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
      then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) νm.fst := by
    have h_ae : ∀ᵐ p ∂νm.fst,
        (if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
          then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) ∈
          Set.Icc (0 : ℝ) (2 * (n : ℝ) - 1) := by
      have hΔ_ae : ∀ᵐ p : U × (ℕ → Z) ∂νm.fst, Δ p () ≤ 1 := by
        have h2 : ∀ᵐ z ∂νm, Δ z.1 () ≤ 1 := hν_ae.mono fun z hz ↦ hz.le.trans (hf_bdd z.1 z.2).2
        have hm : MeasurableSet {p : U × (ℕ → Z) | Δ p () ≤ 1} :=
          measurableSet_le (hΔ_meas.comp (measurable_id.prodMk (measurable_const (a := ()))))
            measurable_const
        have hcompl : {a : U × (ℕ → Z) | ¬Δ a () ≤ 1} = {p : U × (ℕ → Z) | Δ p () ≤ 1}ᶜ := rfl
        rw [ae_iff, Measure.fst, hcompl, Measure.map_apply measurable_fst hm.compl]
        exact ae_iff.mp h2
      filter_upwards [hae_fst, hΔ_ae] with p hp hΔ1
      have hfin := sgdGridCount_lt_top_iff.mp hp.2
      have hne := sgdGridCount_pos_iff.mp hp.1
      have h1 : 1 ≤ sgdGridCoverCard d (ε : ℝ) (W_at p) := by
        rw [sgdGridCoverCard_def]; exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne)
      rw [ite_eq_left hp]
      refine ⟨Real.log_nonneg (Nat.one_le_cast.mpr h1), ?_⟩
      have hΔ_eq_val : Δ p () = Δ_val p := by simp [Δ, hp]
      rw [hΔ_eq_val] at hΔ1
      dsimp [Δ_val] at hΔ1
      have h4 : 0 ≤ 4 * 𝔏 * (ε : ℝ) := by positivity
      have hdiv_le : (Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) +
          Real.log (2 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) ≤ 1 := by linarith
      have hdiv_le' := (div_le_iff₀ h2n1_pos).mp hdiv_le
      linarith
    have hmeas_fn : Measurable (fun p : U × (ℕ → Z) ↦
        if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
        then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) := by
      have heq : (fun p : U × (ℕ → Z) ↦
          if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
          then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) =
          fun p ↦ if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
            then Real.log (sgdGridCount d (ε : ℝ) (W_at p)).toReal else 0 := by
        ext p
        by_cases hp : 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
        · simp [hp, sgdGridCount_toReal_eq (sgdGridCount_lt_top_iff.mp hp.2)]
        · simp [hp]
      rw [heq]
      exact Measurable.ite hcond_meas hcard_real_meas.log measurable_const
    exact Integrable.of_mem_Icc 0 (2 * (n : ℝ) - 1) hmeas_fn.aemeasurable h_ae
  have hae_nonneg : ∀ᵐ p : U × (ℕ → Z) ∂νm.fst, 0 ≤
      if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
      then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0 := by
    filter_upwards [hae_fst] with p hp
    have hfin := sgdGridCount_lt_top_iff.mp hp.2
    have hne := sgdGridCount_pos_iff.mp hp.1
    have h1 : 1 ≤ sgdGridCoverCard d (ε : ℝ) (W_at p) := by
      rw [sgdGridCoverCard_def]; exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne)
    simp [hp, Real.log_nonneg (Nat.one_le_cast.mpr h1)]
  have hdiv_eq_int : ∫⁻ p : U × (ℕ → Z),
      ENNReal.ofReal (Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ)) ∂νm.fst =
      ENNReal.ofReal (∫ p : U × (ℕ → Z),
        (if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
        then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) ∂νm.fst) := by
    rw [ofReal_integral_eq_lintegral_ofReal hcard_int hae_nonneg]
    refine lintegral_congr_ae (hae_fst.mono fun p hp ↦ ?_)
    simp [hp]
  have hdiv_ne_top : ∫⁻ p : U × (ℕ → Z), renyiDiv 1 (p_ker p) (q_ker p) ∂νm.fst ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiv_bound.trans_eq hdiv_eq_int)
  have hexp_bound : ∫⁻ x : (U × (ℕ → Z)) × (Fin d → ℤ),
      EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂((P_U.prod P_inf) ⊗ₘ q_ker) ≤
      ENNReal.ofReal (M * Real.sqrt (2 * (n : ℝ))) :=
    sgdGridExpMomentBound hn P_U μ hℓ hℓ01 W_set hW_slice_meas hM hM_coup hε g (fun _ _ ↦ rfl)
      hg_meas q_ker (fun _ ↦ rfl)
  rw [frakTEReal_of_ne_top _ hdiv_ne_top]
  have hlog_exp_le : ENNReal.log (∫⁻ x : (U × (ℕ → Z)) × (Fin d → ℤ),
      EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂((P_U.prod P_inf) ⊗ₘ q_ker)) ≤
      ((Real.log (M * Real.sqrt (2 * (n : ℝ))) : ℝ) : EReal) :=
    (ENNReal.log_monotone hexp_bound).trans_eq
      (ENNReal.log_ofReal_of_pos (mul_pos hM_pos (Real.sqrt_pos.mpr (by positivity))))
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hlog_sqrt_le : Real.log (M * Real.sqrt (2 * (n : ℝ))) ≤ Real.log (2 * M * (n : ℝ)) := by
    refine Real.log_le_log (mul_pos hM_pos (Real.sqrt_pos.mpr (by positivity))) ?_
    nlinarith
  have hlog_int_eq : ∫ p : U × (ℕ → Z),
      (if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
      then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) ∂νm.fst =
      lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) - Real.log (2 * M * (n : ℝ) / δ) := by
    have hΔ_int_fst : ∫ z : (U × (ℕ → Z)) × Unit, Δ z.1 z.2 ∂νm =
        ∫ p : U × (ℕ → Z), Δ p () ∂νm.fst := by
      have heq : (fun z : (U × (ℕ → Z)) × Unit ↦ Δ z.1 z.2) = fun z ↦ Δ z.1 () := by
        ext ⟨p, ⟨⟩⟩; rfl
      rw [heq]
      exact (integral_map measurable_fst.aemeasurable (hΔ_meas.comp
        (measurable_id.prodMk (measurable_const (a := ())))).aestronglyMeasurable).symm
    have hΔ_fst_int : Integrable (fun p : U × (ℕ → Z) ↦ Δ p ()) νm.fst := by
      have hm : Measurable (fun p : U × (ℕ → Z) ↦ Δ p ()) :=
        hΔ_meas.comp (measurable_id.prodMk (measurable_const (a := ())))
      have heq : (fun p : U × (ℕ → Z) ↦ Δ p ()) ∘ Prod.fst = Function.uncurry Δ := by
        ext ⟨p, ⟨⟩⟩; rfl
      rw [Measure.fst]
      exact (integrable_map_measure (μ := νm) hm.aestronglyMeasurable
        measurable_fst.aemeasurable).mpr (heq ▸ hΔ_int)
    have hae_pt : ∀ᵐ p : U × (ℕ → Z) ∂νm.fst,
        (if 0 < sgdGridCount d (ε : ℝ) (W_at p) ∧ sgdGridCount d (ε : ℝ) (W_at p) < ⊤
        then Real.log (sgdGridCoverCard d (ε : ℝ) (W_at p) : ℝ) else 0) =
        lam * (Δ p () - 4 * 𝔏 * (ε : ℝ)) - Real.log (2 * M * (n : ℝ) / δ) := by
      filter_upwards [hae_fst] with p hp
      have hΔ_eq_val : Δ p () = Δ_val p := by simp [Δ, hp]
      rw [hΔ_eq_val, ite_eq_left hp]
      dsimp [Δ_val, lam]
      field_simp [h2n1_pos.ne']
      ring
    have hsub2 : Integrable (fun p : U × (ℕ → Z) ↦ Δ p () - 4 * 𝔏 * (ε : ℝ)) νm.fst :=
      hΔ_fst_int.sub (integrable_const _)
    have hsub1 : Integrable (fun p : U × (ℕ → Z) ↦ lam * (Δ p () - 4 * 𝔏 * (ε : ℝ))) νm.fst :=
      hsub2.const_mul lam
    rw [integral_congr_ae hae_pt, hΔ_int_fst,
      integral_sub hsub1 (integrable_const _),
      integral_const_mul, integral_sub hΔ_fst_int (integrable_const _),
      integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul, one_smul]
  have hdiv_real_le : (∫⁻ p : U × (ℕ → Z), renyiDiv 1 (p_ker p) (q_ker p) ∂νm.fst : ℝ≥0∞) ≤
      ENNReal.ofReal (lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) -
        Real.log (2 * M * (n : ℝ) / δ)) :=
    (hdiv_bound.trans_eq hdiv_eq_int).trans_eq (congrArg ENNReal.ofReal hlog_int_eq)
  have hR_nonneg : 0 ≤ lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) -
      Real.log (2 * M * (n : ℝ) / δ) :=
    hlog_int_eq ▸ integral_nonneg_of_ae hae_nonneg
  have hdiv_ereal :
      ((∫⁻ p : U × (ℕ → Z), renyiDiv 1 (p_ker p) (q_ker p) ∂νm.fst : ℝ≥0∞) : EReal) ≤
      ((lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) -
        Real.log (2 * M * (n : ℝ) / δ) : ℝ) : EReal) :=
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdiv_real_le).trans_eq (by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hR_nonneg])
  have hlog_split : Real.log (2 * M * (n : ℝ)) - Real.log (2 * M * (n : ℝ) / δ) = Real.log δ := by
    rw [Real.log_div (mul_pos (mul_pos two_pos hM_pos) hn_pos).ne' hδ.ne']
    ring
  calc ((∫⁻ p : U × (ℕ → Z), renyiDiv 1 (p_ker p) (q_ker p) ∂νm.fst : ℝ≥0∞) : EReal) +
        ENNReal.log (∫⁻ x : (U × (ℕ → Z)) × (Fin d → ℤ),
          EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂((P_U.prod P_inf) ⊗ₘ q_ker)) -
        0 - ((lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) : ℝ) : EReal)
      ≤ ((lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) -
            Real.log (2 * M * (n : ℝ) / δ) : ℝ) : EReal) +
          ((Real.log (2 * M * (n : ℝ)) : ℝ) : EReal) - 0 -
          ((lam * (∫ z, Δ z.1 z.2 ∂νm - 4 * 𝔏 * (ε : ℝ)) : ℝ) : EReal) :=
        EReal.sub_le_sub (EReal.sub_le_sub (add_le_add hdiv_ereal
          (hlog_exp_le.trans (EReal.coe_le_coe_iff.mpr hlog_sqrt_le))) le_rfl) le_rfl
    _ = (Real.log δ : EReal) := by
        rw [sub_zero, ← EReal.coe_add, ← EReal.coe_sub]
        congr 1
        linarith [hlog_split]

end FiniteSampleCoveringBound

end Papers.arxiv_2303_05369
