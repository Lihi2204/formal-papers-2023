module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01781.MinimumConditions

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximum-Norm Superdifferential Selector and Pointwise Minimum Conditions (`arXiv:2305.01781v1`)

Existence of a bounded measurable maximum-norm vertex selector over
$\overline\partial I(x(t), z(t))$, the $L^2$ selector
`exists_max_norm_totalGeneralSelectorL2`, and the pointwise a.e. equality versions
`thm62_necessity_totalGeneral_ae` and `thm52_necessity_totalSpecial_ae` of Theorems 6.2 and 5.2.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Section 7: Maximum-norm superdifferential selector and steepest descent -/

private lemma norm_mkPhasePair_le {n : ℕ} (x z : PhaseVec n) : ‖mkPhasePair x z‖ ≤ ‖x‖ + ‖z‖ := by
  have h := norm_sq_phasePair (mkPhasePair x z)
  rw [phaseFst_mkPhasePair, phaseSnd_mkPhasePair] at h
  nlinarith [norm_nonneg (mkPhasePair x z), norm_nonneg x, norm_nonneg z,
    mul_nonneg (norm_nonneg x) (norm_nonneg z)]

private lemma bdd_closedBall {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [SeminormedAddCommGroup F] {g : E → F} (hg : Continuous g) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (0 : E) R, ‖g y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp
    ((isCompact_closedBall (0 : E) R).image hg).isBounded
  exact ⟨max C 0, le_max_right _ _, fun y hy ↦
    (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left _ _)⟩

private lemma ii_of_meas_bdd {E : Type*} [NormedAddCommGroup E]
    {T M : ℝ} {f : ℝ → E}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hM : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable f volume a b := by
  have hint : IntegrableOn f (Icc 0 T) volume :=
    (memLp_top_of_bound hf_m M (ae_restrict_of_forall_mem measurableSet_Icc hM)).integrable le_top
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint.mono_set (Icc_subset_Icc ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hint.mono_set (Icc_subset_Icc hb.1 ha.2))).symm

private lemma convex_sublevel_norm_sq_affine {n : ℕ} (c : PhasePair n) (a M : ℝ) :
    Convex ℝ {q : PhasePair n | ‖c + a • q‖ ^ 2 ≤ M} := by
  intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ hsum
  have hcomb : c + a • (t₁ • q₁ + t₂ • q₂) = t₁ • (c + a • q₁) + t₂ • (c + a • q₂) := by
    calc c + a • (t₁ • q₁ + t₂ • q₂) = (t₁ + t₂) • c + (a * t₁) • q₁ + (a * t₂) • q₂ := by
          rw [hsum, one_smul]; module
      _ = t₁ • (c + a • q₁) + t₂ • (c + a • q₂) := by module
  have hn : ‖c + a • (t₁ • q₁ + t₂ • q₂)‖ ≤ t₁ * ‖c + a • q₁‖ + t₂ * ‖c + a • q₂‖ := by
    rw [hcomb]; exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht₁,
        abs_of_nonneg ht₂])
  have hA : ‖c + a • q₁‖ ^ 2 ≤ M := hq₁; have hB : ‖c + a • q₂‖ ^ 2 ≤ M := hq₂
  calc ‖c + a • (t₁ • q₁ + t₂ • q₂)‖ ^ 2
      ≤ (t₁ * ‖c + a • q₁‖ + t₂ * ‖c + a • q₂‖) ^ 2 +
          t₁ * t₂ * (‖c + a • q₁‖ - ‖c + a • q₂‖) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg _)))
    _ = (t₁ + t₂) * (t₁ * ‖c + a • q₁‖ ^ 2 + t₂ * ‖c + a • q₂‖ ^ 2) := by ring
    _ ≤ 1 * (t₁ * M + t₂ * M) := by rw [hsum]; gcongr
    _ = M := by rw [one_mul, ← add_mul, hsum, one_mul]

private lemma finset_sum_mem_sum_loc {E ι : Type*} [AddCommMonoid E] (s : Finset ι)
    (S : ι → Set E) {x : ι → E} (hx : ∀ i ∈ s, x i ∈ S i) : (∑ i ∈ s, x i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact Set.add_mem_add (hx i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

private lemma exists_finset_sum_mem_loc {E ι : Type*} [AddCommMonoid E] (s : Finset ι)
    (F : ι → Set E) {u : E} (hu : u ∈ ∑ i ∈ s, F i) :
    ∃ f : ι → E, (∀ i ∈ s, f i ∈ F i) ∧ u = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp only [Finset.sum_empty, Set.mem_zero] at hu; exact ⟨0, by simp, hu⟩
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Set.mem_add] at hu; rcases hu with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨f, hf, rfl⟩ := ih hb
    refine ⟨Function.update f i a, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simp [ha]
      · rw [Function.update_of_ne (by rintro rfl; exact his hjs)]; exact hf j hjs
    · rw [Finset.sum_insert his, Function.update_self]; congr 1
      exact Finset.sum_congr rfl fun j hjs ↦
        (Function.update_of_ne (by rintro rfl; exact his hjs) a f).symm

private lemma measurable_of_isPiecewiseContinuousOn_loc {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) :
    ∃ g : ℝ → E, Measurable g ∧ ∀ t ∈ Icc a b, g t = f t := by
  classical
  rcases hf.exists_finset_continuousOn with ⟨S, hfc⟩
  let D : Set ℝ := Icc a b \ (S : Set ℝ)
  have hD : MeasurableSet D := measurableSet_Icc.diff S.measurableSet
  let g₀ : ℝ → E := D.piecewise f 0
  have hg₀ : Measurable g₀ := measurable_of_isOpen fun U hU ↦ by
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp (hU.preimage hfc.domRestrict)
    have hDE : D ∩ f ⁻¹' U = D ∩ V := by
      ext t; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      · exact show (⟨t, h1⟩ : D) ∈ Subtype.val ⁻¹' V from hVeq ▸ h2
      · exact show (⟨t, h1⟩ : D) ∈ (Subtype.val ⁻¹' (f ⁻¹' U) : Set D) from hVeq.symm ▸ h2
    have hsub : g₀ ⁻¹' U = (D ∩ f ⁻¹' U) ∪ (if (0 : E) ∈ U then Dᶜ else ∅) := by
      ext t; by_cases ht : t ∈ D <;> by_cases h0 : (0 : E) ∈ U <;> simp [g₀, ht, h0]
    rw [hsub, hDE]; refine (hD.inter hVopen.measurableSet).union ?_
    by_cases h0 : (0 : E) ∈ U <;> simp [h0, hD.compl]
  refine ⟨fun t ↦ if t ∈ S then f t else g₀ t, fun U hU ↦ ?_, fun t ht ↦ ?_⟩
  · have hpre : (fun t ↦ if t ∈ S then f t else g₀ t) ⁻¹' U =
        ((S : Set ℝ) ∩ f ⁻¹' U) ∪ (((S : Set ℝ))ᶜ ∩ g₀ ⁻¹' U) := by
      ext t; by_cases ht : t ∈ S <;> simp [ht]
    rw [hpre]; exact (S.finite_toSet.subset inter_subset_left).measurableSet.union
      (S.measurableSet.compl.inter (hg₀ hU))
  · by_cases htS : t ∈ S <;> simp [htS, g₀, D, ht]

private lemma contOn_prim_zero_loc {n : ℕ} {T : ℝ} {f : ℝ → PhaseVec n}
    (hf : IsPiecewiseContinuousOn f 0 T) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hTlt | hT; · simp [Icc_eq_empty (not_le.mpr hTlt)]
  obtain ⟨M, hM₀, hM⟩ := hf.exists_norm_le
  have hii : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable f volume a b :=
    fun ha hb ↦ ii_of_meas_bdd hf.aestronglyMeasurable hM ha hb
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
  rw [Real.coe_toNNReal M hM₀, dist_eq_norm, Real.dist_eq]
  have hdiff : (∫ τ in (0 : ℝ)..t₁, f τ) - (∫ τ in (0 : ℝ)..t₂, f τ) =
      -(∫ τ in t₁..t₂, f τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii ⟨le_rfl, hT⟩ ht₁) (hii ht₁ ht₂)]
    abel
  rw [hdiff, norm_neg, abs_sub_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hM τ ?_
  rcases le_total t₁ t₂ with hle | hge
  · rw [uIoc_of_le hle] at hτ; exact ⟨ht₁.1.trans hτ.1.le, hτ.2.trans ht₂.2⟩
  · rw [uIoc_of_ge hge] at hτ; exact ⟨ht₂.1.trans hτ.1.le, hτ.2.trans ht₁.2⟩

private lemma continuousOn_totalSmoothGradCurve {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    ContinuousOn (totalSmoothGradCurve T x₀ J xT s x z) (Icc 0 T) := by
  have homega : ContinuousOn (omegaGradCurve s x) (Icc 0 T) := by
    rw [omegaGradCurve_def]; exact (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
      ((continuousOn_finsetSum Finset.univ fun i _ ↦ ((hs i).continuous.comp_continuousOn hx).smul
        ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.comp_continuousOn
          (((hs i).continuous_fderiv one_ne_zero).comp_continuousOn hx))).prodMk continuousOn_const)
  have hr_cont : ContinuousOn (fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ) (Icc 0 T) :=
    (hx.sub continuousOn_const).sub (contOn_prim_zero_loc hz)
  have hr_pc := isPiecewiseContinuousOn_of_continuousOn hr_cont
  have hu_right : ContinuousOn
      (fun t ↦ -(∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ))) (Icc 0 T) := by
    refine ((contOn_prim_zero_loc hr_pc).sub
      (continuousOn_const (c := ∫ τ in (0 : ℝ)..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ)))).congr
      fun t ht ↦ ?_
    have hint := hr_pc.intervalIntegrable hT
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht)))
      (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hT ▸ ht)))
    dsimp only [Pi.sub_apply]; rw [← hsplit, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [totalSmoothGradCurve_def, chiGradCurve_def, upsilonGradCurve_def]
  exact (continuousOn_const.add homega).add
    ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn (hr_cont.prodMk hu_right))

private lemma continuous_ellGeneral_loc {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (i : Fin n) (ψ : ℝ) :
    Continuous fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) := by
  have hfst : Continuous fun y : PhasePair n ↦ phaseFst y :=
    (ContinuousLinearMap.fst ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  have hsnd : Continuous fun y : PhasePair n ↦ phaseSnd y :=
    (ContinuousLinearMap.snd ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  rw [show (fun y : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst y) (phaseSnd y)) =
      fun y ↦ phaseSnd y i * ψ - ψ * ⟪matrixRowVec A i, phaseFst y⟫ -
        ∑ j : Fin r, aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst y) * ψ by
    ext y; simp only [ellGeneral_def, generalSupportCoord_def, inner_matrixRowVec]; ring]
  exact ((((EuclideanSpace.proj i).continuous.comp hsnd).mul continuous_const).sub
    (continuous_const.mul (continuous_const.inner hfst))).sub
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun q _ ↦
        ((hf i j q).continuous.comp hfst).mul continuous_const))

private lemma continuous_hGeneralCoord_loc {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (i : Fin n) :
    Continuous fun p : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) := by
  rw [show (fun p : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p)) =
      fun p ↦ max 0 (max (ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p))
        (ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p))) by
    ext p; simp [hGeneralCoord_def]]
  exact continuous_const.max ((continuous_ellGeneral_loc A k aBar hf i 1).max
    (continuous_ellGeneral_loc A k aBar hf i (-1)))

private lemma measurable_argmax_fin_loc {K : ℕ} [NeZero K] {P : ℝ → Fin K → Prop}
    {val : ℝ → Fin K → ℝ} (hP_ne : ∀ t, ∃ p, P t p)
    (hP_meas : ∀ p, MeasurableSet {t | P t p}) (hval_meas : ∀ p, Measurable fun t ↦ val t p) :
    ∃ sel : ℝ → Fin K, Measurable sel ∧
      (∀ t, P t (sel t)) ∧ (∀ t p, P t p → val t p ≤ val t (sel t)) := by
  classical
  let sInf : ℝ → ℝ := fun t ↦ Finset.univ.inf' Finset.univ_nonempty (val t)
  have hsInf : Measurable sInf := by
    rw [show sInf = Finset.univ.inf' Finset.univ_nonempty (fun q t ↦ val t q) by
      ext t; simp [sInf, Finset.inf'_apply]]
    exact Finset.inf'_induction Finset.univ_nonempty _ (fun _ hf _ hg ↦ hf.inf hg) fun q _ ↦
      hval_meas q
  let sMax : ℝ → ℝ := fun t ↦
    Finset.univ.sup' Finset.univ_nonempty fun p : Fin K ↦ if P t p then val t p else sInf t - 1
  have hsMax : Measurable sMax := by
    rw [show sMax = Finset.univ.sup' Finset.univ_nonempty
        (fun (p : Fin K) t ↦ if P t p then val t p else sInf t - 1) by
      ext t; simp [sMax, Finset.sup'_apply]]
    exact Finset.measurable_sup' Finset.univ_nonempty fun p _ ↦
      Measurable.ite (hP_meas p) (hval_meas p) (hsInf.sub measurable_const)
  have hEx : ∀ t, ∃ p : Fin K, P t p ∧ val t p = sMax t := fun t ↦ by
    obtain ⟨p₀, hp₀⟩ := hP_ne t
    let f : Fin K → ℝ := fun p ↦ if P t p then val t p else sInf t - 1
    obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    have hpP : P t p := by
      by_contra hnp
      have h1 : f p = sInf t - 1 := ite_eq_right_iff.mpr fun h ↦ (hnp h).elim
      have h2 : f p₀ = val t p₀ := ite_eq_left_iff.mpr fun h ↦ (h hp₀).elim
      linarith [hp_eq ▸ Finset.le_sup' f (Finset.mem_univ p₀),
        Finset.inf'_le (val t) (Finset.mem_univ p₀)]
    exact ⟨p, hpP, by simpa [sMax, f, hpP] using hp_eq.symm⟩
  have hGe : ∀ t p, P t p → val t p ≤ sMax t := fun t p hp ↦
    (by simp [hp] : val t p ≤ if P t p then val t p else sInf t - 1).trans
      (Finset.le_sup' (fun q : Fin K ↦ if P t q then val t q else sInf t - 1) (Finset.mem_univ p))
  let S_t : ℝ → Finset (Fin K) :=
    fun t ↦ Finset.univ.filter fun p : Fin K ↦ P t p ∧ val t p = sMax t
  have hS_ne : ∀ t, (S_t t).Nonempty := fun t ↦
    let ⟨p, hp⟩ := hEx t; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let sel : ℝ → Fin K := fun t ↦ (S_t t).min' (hS_ne t)
  have hsel : ∀ t, P t (sel t) ∧ val t (sel t) = sMax t := fun t ↦
    (Finset.mem_filter.mp ((S_t t).min'_mem (hS_ne t))).2
  refine ⟨sel, measurable_to_countable fun t₀ ↦ ?_, fun t ↦ (hsel t).1,
    fun t p hp ↦ (hGe t p hp).trans_eq (hsel t).2.symm⟩
  let p : Fin K := sel t₀
  have hpre : sel ⁻¹' {p} = {t | P t p ∧ val t p = sMax t} ∩
      ⋂ q ∈ (Finset.univ.filter fun q : Fin K ↦ q < p), {t | ¬ (P t q ∧ val t q = sMax t)} := by
    ext t; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun (h : sel t = p) ↦ ⟨h ▸ hsel t, fun q hq hn ↦
        absurd (h ▸ (S_t t).min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hn⟩)) hq.not_ge⟩,
      fun ⟨hp, hlt⟩ ↦ le_antisymm
        ((S_t t).min'_le p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)) ?_⟩
    by_contra hnot; exact hlt (sel t) (lt_of_not_ge hnot) (hsel t)
  rw [hpre]; exact ((hP_meas p).inter (measurableSet_eq_fun (hval_meas p) hsMax)).inter
    (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      ((hP_meas q).inter (measurableSet_eq_fun (hval_meas q) hsMax)).compl)

private lemma convex_max_norm_minkowski_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (b : PhasePair n) (c : ι → ℝ) (V : ι → Set (PhasePair n))
    (hV_ne : ∀ α ∈ s, (V α).Nonempty) (hV_fin : ∀ α ∈ s, (V α).Finite)
    (y : ι → PhasePair n) (hy : ∀ α ∈ s, y α ∈ convexHull ℝ (V α)) :
    ∃ v : ι → PhasePair n, (∀ α ∈ s, v α ∈ V α) ∧
      ‖b + ∑ α ∈ s, c α • y α‖ ^ 2 ≤ ‖b + ∑ α ∈ s, c α • v α‖ ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s his ih =>
    have hb₁ : b + ∑ α ∈ insert i s, c α • y α = (b + c i • y i) + ∑ α ∈ s, c α • y α := by
      rw [Finset.sum_insert his]; abel
    obtain ⟨v', hv'_mem, hv'_le⟩ := ih (b + c i • y i)
      (fun α hα ↦ hV_ne α (Finset.mem_insert_of_mem hα))
      (fun α hα ↦ hV_fin α (Finset.mem_insert_of_mem hα))
      (fun α hα ↦ hy α (Finset.mem_insert_of_mem hα))
    let b₂ : PhasePair n := b + ∑ α ∈ s, c α • v' α
    let F := (hV_fin i (Finset.mem_insert_self i s)).toFinset
    have hF_ne : F.Nonempty := let ⟨q, hq⟩ := hV_ne i (Finset.mem_insert_self i s)
      ⟨q, (Set.Finite.mem_toFinset _).mpr hq⟩
    obtain ⟨q₀, hq₀F, hq₀_eq⟩ := F.exists_mem_eq_sup' hF_ne fun q ↦ ‖b₂ + c i • q‖ ^ 2
    let M := F.sup' hF_ne fun q ↦ ‖b₂ + c i • q‖ ^ 2
    have hmem : ‖b₂ + c i • y i‖ ^ 2 ≤ M :=
      convexHull_min (fun q hq ↦ Finset.le_sup' (f := fun q ↦ ‖b₂ + c i • q‖ ^ 2)
        ((Set.Finite.mem_toFinset _).mpr hq)) (convex_sublevel_norm_sq_affine b₂ (c i) M)
        (hy i (Finset.mem_insert_self i s))
    refine ⟨Function.update v' i q₀, fun α hα ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hα with rfl | hαs
      · simp [(Set.Finite.mem_toFinset _).mp hq₀F]
      · rw [Function.update_of_ne (by rintro rfl; exact his hαs)]; exact hv'_mem α hαs
    · have hsum_upd : ∑ α ∈ insert i s, c α • Function.update v' i q₀ α =
          c i • q₀ + ∑ α ∈ s, c α • v' α := by
        rw [Finset.sum_insert his, Function.update_self]; congr 1
        exact Finset.sum_congr rfl fun α hαs ↦ by
          rw [Function.update_of_ne (by rintro rfl; exact his hαs)]
      rw [hb₁, hsum_upd]
      calc ‖b + c i • y i + ∑ α ∈ s, c α • y α‖ ^ 2
          ≤ ‖b₂ + c i • y i‖ ^ 2 :=
            hv'_le.trans_eq (by dsimp [b₂]; rw [add_right_comm b (c i • y i) (∑ α ∈ s, c α • v' α)])
        _ ≤ ‖b₂ + c i • q₀‖ ^ 2 := hmem.trans_eq hq₀_eq
        _ = ‖b + (c i • q₀ + ∑ α ∈ s, c α • v' α)‖ ^ 2 := by dsimp [b₂]; abel_nf

private noncomputable def totalVertex {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n)
    (p : (i : Fin n) → (j : Fin r) → Fin (k j)) (t : ℝ) : PhasePair n :=
  (∑ i : Fin n, if 0 < hGeneralCoord A k aBar f i (x t) (z t) then
      let ψ := activePsiGeneral A k aBar f i (x t) (z t)
      hGeneralCoord A k aBar f i (x t) (z t) •
        ((ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0) +
          ∑ j : Fin r, mkPhasePair ((-aBar i j * ψ) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j (p i j)) (x t))) 0)
    else 0) + totalSmoothGradCurve T x₀ J xT s x z t

private lemma totalVertex_mem {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) (p : (i : Fin n) → (j : Fin r) → Fin (k j)) (t : ℝ)
    (hp : ∀ i j, p i j ∈ activeMaxBranchSet f i j (activePsiGeneral A k aBar f i (x t) (z t))
      (x t)) : totalVertex T A k aBar f x₀ J xT s x z p t ∈
      pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t := by
  rw [pointwiseTotalGeneralSuperdiff_def, totalVertex]; refine Set.add_mem_add ?_ (mem_singleton _)
  rw [halfHGeneralVecSuperdiff_def]; refine finset_sum_mem_sum_loc Finset.univ _ fun i _ ↦ ?_
  rw [halfHGeneralCoordSuperdiff_def]; dsimp only; split_ifs with hpos
  · exact ⟨_, Set.add_mem_add (mem_singleton _) (finset_sum_mem_sum_loc Finset.univ _ fun j _ ↦
      subset_convexHull ℝ _ ⟨p i j, hp i j, rfl⟩), rfl⟩
  · exact mem_singleton 0

private lemma exists_vertex_ge_norm_sq {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) (t : ℝ) {u : PhasePair n}
    (hu : u ∈ pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t) :
    ∃ p : (i : Fin n) → (j : Fin r) → Fin (k j), (∀ i j,
      p i j ∈ activeMaxBranchSet f i j (activePsiGeneral A k aBar f i (x t) (z t)) (x t)) ∧
      ‖u‖ ^ 2 ≤ ‖totalVertex T A k aBar f x₀ J xT s x z p t‖ ^ 2 := by
  classical
  rw [pointwiseTotalGeneralSuperdiff_def, Set.mem_add] at hu
  rcases hu with ⟨uh, huh, _, rfl, rfl⟩; rw [halfHGeneralVecSuperdiff_def] at huh
  obtain ⟨uᵢ, huᵢ_mem, rfl⟩ := exists_finset_sum_mem_loc Finset.univ _ huh
  let ψ : Fin n → ℝ := fun i ↦ activePsiGeneral A k aBar f i (x t) (z t)
  let h : Fin n → ℝ := fun i ↦ hGeneralCoord A k aBar f i (x t) (z t)
  let b₀ : Fin n → PhasePair n := fun i ↦
    ψ i • mkPhasePair 0 (phaseBasis i) - ψ i • mkPhasePair (matrixRowVec A i) 0
  let vtx : (ij : Fin n × Fin r) → Fin (k ij.2) → PhasePair n := fun ij q ↦ mkPhasePair
    ((-aBar ij.1 ij.2 * ψ ij.1) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
      (fderiv ℝ (f ij.1 ij.2 q) (x t))) 0
  let V : Fin n × Fin r → Set (PhasePair n) :=
    fun ij ↦ vtx ij '' activeMaxBranchSet f ij.1 ij.2 (ψ ij.1) (x t)
  have hy_ex : ∀ i : Fin n, ∃ yᵢ : Fin r → PhasePair n, (∀ j, yᵢ j ∈ convexHull ℝ (V (i, j))) ∧
      uᵢ i = (if 0 < h i then h i • (b₀ i + ∑ j : Fin r, yᵢ j) else 0) := fun i ↦ by
    have hi := huᵢ_mem i (Finset.mem_univ i); rw [halfHGeneralCoordSuperdiff_def] at hi
    dsimp only at hi; split_ifs at hi with hpos
    · rcases hi with ⟨v, hv, heq⟩; rw [Set.mem_add] at hv; rcases hv with ⟨_, rfl, w, hw, rfl⟩
      obtain ⟨yᵢ, hyᵢ, rfl⟩ := exists_finset_sum_mem_loc Finset.univ _ hw
      exact ⟨yᵢ, fun j ↦ hyᵢ j (Finset.mem_univ j), by
        dsimp only [h, ψ, b₀]; rw [ite_eq_left_iff.mpr fun hm ↦ (hm hpos).elim]; exact heq.symm⟩
    · choose q₀ hq₀ using fun j : Fin r ↦ activeMaxBranchSet_nonempty f i j (ψ i) (x t)
      exact ⟨fun j ↦ vtx (i, j) (q₀ j), fun j ↦ subset_convexHull ℝ _ ⟨q₀ j, hq₀ j, rfl⟩, by
        dsimp only [h]; rw [ite_eq_right_iff.mpr fun hm ↦ (hpos hm).elim]
        exact mem_singleton_iff.mp hi⟩
  choose y hy_mem hy_eq using hy_ex
  let b : PhasePair n := (∑ i : Fin n, if 0 < h i then h i • b₀ i else 0) +
    totalSmoothGradCurve T x₀ J xT s x z t
  let c : Fin n × Fin r → ℝ := fun ij ↦ if 0 < h ij.1 then h ij.1 else 0
  have hexpr : ∀ (m : Fin n → Fin r → PhasePair n),
      (∑ i : Fin n, if 0 < h i then h i • (b₀ i + ∑ j : Fin r, m i j) else 0) +
        totalSmoothGradCurve T x₀ J xT s x z t = b + ∑ ij : Fin n × Fin r, c ij • m ij.1 ij.2 :=
    fun m ↦ by
      dsimp only [b, c]; rw [add_right_comm _ (totalSmoothGradCurve T x₀ J xT s x z t)]; congr 1
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [smul_add, Finset.smul_sum]
  obtain ⟨v, hv_mem, hv_le⟩ := convex_max_norm_minkowski_sum Finset.univ b c V
    (fun ij _ ↦ let ⟨q, hq⟩ := activeMaxBranchSet_nonempty f ij.1 ij.2 (ψ ij.1) (x t)
      ⟨vtx ij q, q, hq, rfl⟩)
    (fun ij _ ↦ (Set.toFinite _).image (vtx ij)) (fun ij ↦ y ij.1 ij.2) fun ij _ ↦ hy_mem ij.1 ij.2
  choose p hp_act hp_eq using fun i j ↦ hv_mem (i, j) (Finset.mem_univ _)
  refine ⟨p, hp_act, ?_⟩; rw [Finset.sum_congr rfl fun i _ ↦ hy_eq i, hexpr y]
  exact hv_le.trans_eq (by
    rw [Finset.sum_congr rfl fun ij _ ↦ congrArg (c ij • ·) (hp_eq ij.1 ij.2).symm,
      ← hexpr (fun i j ↦ vtx (i, j) (p i j))]; rfl)

/-- Section 7: existence of a bounded measurable vertex selector maximizing
$\|w\|^2$ at every $t \in [0, T]$ over $\overline\partial I(x(t), z(t))$. -/
theorem exists_max_norm_pointwiseTotalGeneralSuperdiff {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {x z : ℝ → PhaseVec n}
    (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    ∃ wBar : ℝ → PhasePair n, Measurable wBar ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖wBar t‖ ≤ M) ∧
      (∀ t ∈ Icc 0 T, wBar t ∈ pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t) ∧
      (∀ t ∈ Icc 0 T, IsMaxOn (fun u : PhasePair n ↦ ‖u‖ ^ 2)
        (pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t) (wBar t)) := by
  classical
  obtain ⟨xm, hxm_m, hxm_eq⟩ :=
    measurable_of_isPiecewiseContinuousOn_loc (isPiecewiseContinuousOn_of_continuousOn hx)
  obtain ⟨zm, hzm_m, hzm_eq⟩ := measurable_of_isPiecewiseContinuousOn_loc hz
  have hsm_c := continuousOn_totalSmoothGradCurve hT x₀ J xT hs hx hz
  obtain ⟨gm, hgm_m, hgm_eq⟩ :=
    measurable_of_isPiecewiseContinuousOn_loc (isPiecewiseContinuousOn_of_continuousOn hsm_c)
  let P_type := (i : Fin n) → (j : Fin r) → Fin (k j)
  let K : ℕ := Fintype.card P_type; have hK : NeZero K := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin P_type
  have hp_m : Measurable fun t ↦ mkPhasePair (xm t) (zm t) :=
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hxm_m.prodMk hzm_m)
  have hpsi_m : ∀ i : Fin n, Measurable fun t ↦ activePsiGeneral A k aBar f i (xm t) (zm t) :=
    fun i ↦ by
      rw [show (fun t ↦ activePsiGeneral A k aBar f i (xm t) (zm t)) =
          fun t ↦ if 0 < ellGeneral A k aBar f i 1 (xm t) (zm t) then (1 : ℝ) else -1 by
        ext t; simp [activePsiGeneral_def]]
      exact Measurable.ite (measurableSet_lt measurable_const
        ((continuous_ellGeneral_loc A k aBar hf i 1).measurable.comp hp_m))
        measurable_const measurable_const
  have hh_m : ∀ i : Fin n, Measurable fun t ↦ hGeneralCoord A k aBar f i (xm t) (zm t) :=
    fun i ↦ by
      rw [show (fun t ↦ hGeneralCoord A k aBar f i (xm t) (zm t)) =
          fun t ↦ hGeneralCoord A k aBar f i (phaseFst (mkPhasePair (xm t) (zm t)))
            (phaseSnd (mkPhasePair (xm t) (zm t))) by ext t; simp]
      exact (continuous_hGeneralCoord_loc A k aBar hf i).measurable.comp hp_m
  let vtxMeas : P_type → ℝ → PhasePair n := fun p t ↦
    (∑ i : Fin n, if 0 < hGeneralCoord A k aBar f i (xm t) (zm t) then
        let ψ := activePsiGeneral A k aBar f i (xm t) (zm t)
        hGeneralCoord A k aBar f i (xm t) (zm t) •
          ((ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0) +
            ∑ j : Fin r, mkPhasePair ((-aBar i j * ψ) •
              (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j (p i j)) (xm t))) 0)
      else 0) + gm t
  have hvtx_m : ∀ p : P_type, Measurable (vtxMeas p) := fun p ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      (measurableSet_lt measurable_const (hh_m i)) ((hh_m i).smul ((((hpsi_m i).smul
        measurable_const).sub ((hpsi_m i).smul measurable_const)).add
        (Finset.measurable_sum Finset.univ fun j _ ↦ (WithLp.prod_continuous_toLp 2 _ _).measurable
          |>.comp (((measurable_const.mul (hpsi_m i)).smul
            ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.measurable.comp
              (((hf i j (p i j)).continuous_fderiv one_ne_zero).measurable.comp hxm_m))).prodMk
            measurable_const)))) measurable_const).add hgm_m
  let actPred : ℝ → Fin K → Prop := fun t idx ↦ ∀ i j, (e.symm idx) i j ∈
    activeMaxBranchSet f i j (activePsiGeneral A k aBar f i (xm t) (zm t)) (xm t)
  have hact_ne : ∀ t, ∃ idx : Fin K, actPred t idx := fun t ↦ by
    choose p hp using fun i j ↦
      activeMaxBranchSet_nonempty f i j (activePsiGeneral A k aBar f i (xm t) (zm t)) (xm t)
    exact ⟨e p, by simpa [actPred] using hp⟩
  have hact_m : ∀ idx : Fin K, MeasurableSet {t | actPred t idx} := fun idx ↦ by
    rw [show {t | actPred t idx} = ⋂ (i : Fin n) (j : Fin r),
        {t | f i j ((e.symm idx) i j) (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t) =
          Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
            f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t)} by
      ext t; simp [actPred, mem_activeMaxBranchSet_iff]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      (((hf i j ((e.symm idx) i j)).continuous.measurable.comp hxm_m).mul (hpsi_m i)) ?_
    rw [show (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
          f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t)) =
        Finset.univ.sup' Finset.univ_nonempty fun q t ↦
          f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t) by
      ext t; simp [Finset.sup'_apply]]
    exact Finset.measurable_sup' Finset.univ_nonempty fun q _ ↦
      ((hf i j q).continuous.measurable.comp hxm_m).mul (hpsi_m i)
  obtain ⟨sel, hsel_m, hsel_act, hsel_max⟩ := measurable_argmax_fin_loc hact_ne hact_m
    fun idx ↦ (continuous_norm.pow 2).measurable.comp (hvtx_m (e.symm idx))
  let wBar : ℝ → PhasePair n := fun t ↦ vtxMeas (e.symm (sel t)) t
  have hw_m : Measurable wBar := by
    rw [show wBar = fun t ↦ ∑ idx : Fin K, if idx = sel t then vtxMeas (e.symm idx) t else 0 by
      ext1 t; simp [wBar]]
    exact Finset.measurable_sum Finset.univ fun idx _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_const hsel_m) (hvtx_m _) measurable_const
  have hw_eq : ∀ t ∈ Icc 0 T, wBar t = totalVertex T A k aBar f x₀ J xT s x z (e.symm (sel t)) t :=
    fun t ht ↦ by simp only [wBar, vtxMeas, totalVertex, hgm_eq t ht, hxm_eq t ht, hzm_eq t ht]
  have hw_mem : ∀ t ∈ Icc 0 T,
      wBar t ∈ pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t := fun t ht ↦ by
    rw [hw_eq t ht]; refine totalVertex_mem T A k aBar f x₀ J xT s x z _ t fun i j ↦ ?_
    simpa [actPred, hxm_eq t ht, hzm_eq t ht] using hsel_act t i j
  have hw_max : ∀ t ∈ Icc 0 T, IsMaxOn (fun u : PhasePair n ↦ ‖u‖ ^ 2)
      (pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t) (wBar t) := fun t ht u hu ↦ by
    obtain ⟨p, hp_act, hp_le⟩ := exists_vertex_ge_norm_sq T A k aBar f x₀ J xT s x z t hu
    have hle := hsel_max t (e p) (by simpa [actPred, hxm_eq t ht, hzm_eq t ht] using hp_act)
    dsimp only [Function.comp_apply] at hle
    have heq_p : vtxMeas (e.symm (e p)) t = totalVertex T A k aBar f x₀ J xT s x z p t := by
      rw [Equiv.symm_apply_apply]
      simp [vtxMeas, totalVertex, hgm_eq t ht, hxm_eq t ht, hzm_eq t ht]
    rw [heq_p] at hle; exact hp_le.trans (by simpa [wBar, hw_eq t ht] using hle)
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖wBar t‖ ≤ M := by
    obtain ⟨Msm, hMsm₀, hMsm⟩ := (isPiecewiseContinuousOn_of_continuousOn hsm_c).exists_norm_le
    obtain ⟨Mx, _, hMx⟩ := (isPiecewiseContinuousOn_of_continuousOn hx).exists_norm_le
    obtain ⟨Mz, _, hMz⟩ := hz.exists_norm_le
    choose Cf hCf₀ hCf using fun i j (q : Fin (k j)) ↦
      bdd_closedBall ((hf i j q).continuous_fderiv one_ne_zero) Mx
    choose Ch hCh₀ hCh using fun i : Fin n ↦
      bdd_closedBall (continuous_hGeneralCoord_loc A k aBar hf i) (Mx + Mz)
    let C := fun i : Fin n ↦ Ch i * (‖mkPhasePair (0 : PhaseVec n) (phaseBasis i)‖ +
      ‖mkPhasePair (matrixRowVec A i) 0‖ + ∑ j : Fin r, |aBar i j| *
        Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ Cf i j q)
    have hC0 : ∀ i, 0 ≤ C i := fun i ↦ mul_nonneg (hCh₀ i) (add_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
        ((hCf₀ i j 0).trans (Finset.le_sup' (f := fun q ↦ Cf i j q) (Finset.mem_univ 0)))))
    refine ⟨(∑ i : Fin n, C i) + Msm, add_nonneg (Finset.sum_nonneg fun i _ ↦ hC0 i) hMsm₀,
      fun t ht ↦ ?_⟩
    rw [hw_eq t ht, totalVertex]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun i _ ↦ ?_) (hMsm t ht))
    split_ifs with hpos
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      have hψ := abs_activePsiGeneral A k aBar f i (x t) (z t)
      have hChi : hGeneralCoord A k aBar f i (x t) (z t) ≤ Ch i := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using hCh i _ (mem_closedBall_zero_iff.mpr
          ((norm_mkPhasePair_le _ _).trans (add_le_add (hMx t ht) (hMz t ht)))))
      refine mul_le_mul hChi ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (by simp [norm_smul, hψ]) (by simp [norm_smul, hψ])))
        (norm_sum_le_of_le _ fun j _ ↦ ?_))) (norm_nonneg _) (hCh₀ i)
      have hn : ‖mkPhasePair ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
            (fderiv ℝ (f i j (e.symm (sel t) i j)) (x t))) 0‖ ≤
          |aBar i j| * ‖fderiv ℝ (f i j (e.symm (sel t) i j)) (x t)‖ := by
        refine (norm_mkPhasePair_le _ _).trans ?_
        rw [norm_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hψ, mul_one,
          LinearIsometryEquiv.norm_map]
      exact hn.trans (mul_le_mul_of_nonneg_left ((hCf i j _ (x t)
        (mem_closedBall_zero_iff.mpr (hMx t ht))).trans
        (Finset.le_sup' (f := fun q ↦ Cf i j q) (Finset.mem_univ _))) (abs_nonneg _))
    · rw [norm_zero]; exact hC0 i
  exact ⟨wBar, hw_m, hbdd, hw_mem, hw_max⟩

private lemma max_norm_selectorL2_of_pointwise {n : ℕ} {T : ℝ} {P : ℝ → Set (PhasePair n)}
    {S : Set (IntervalL2 n T)}
    (hS : S = {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ P t})
    {w : ℝ → PhasePair n} (hw_m : Measurable w) {M : ℝ} (hM : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M)
    (hw_mem : ∀ t ∈ Icc 0 T, w t ∈ P t)
    (hw_max : ∀ t ∈ Icc 0 T, IsMaxOn (fun u : PhasePair n ↦ ‖u‖ ^ 2) (P t) (w t)) :
    ∃ hw_lp : MemLp w 2 (volume.restrict (Icc 0 T)),
      hw_lp.toLp w ∈ S ∧ IsMaxOn (fun u : IntervalL2 n T ↦ ‖u‖ ^ 2) S (hw_lp.toLp w) := by
  have hw_lp : MemLp w 2 (volume.restrict (Icc 0 T)) :=
    (memLp_top_of_bound hw_m.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Icc hM)).mono_exponent le_top
  refine ⟨hw_lp, ?_, fun u hu ↦ ?_⟩
  · rw [hS]; filter_upwards [hw_lp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hwt ht
    rw [hwt]; exact hw_mem t ht
  · have hsq : ∀ v : IntervalL2 n T, ‖v‖ ^ 2 = ∫ t, ‖v t‖ ^ 2 ∂(volume.restrict (Icc 0 T)) :=
      fun v ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
    have hint : ∀ v : IntervalL2 n T, Integrable (fun t ↦ ‖v t‖ ^ 2) (volume.restrict (Icc 0 T)) :=
      fun v ↦ by simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
    change ‖u‖ ^ 2 ≤ ‖hw_lp.toLp w‖ ^ 2; rw [hsq u, hsq (hw_lp.toLp w)]
    refine integral_mono_ae (hint u) (hint (hw_lp.toLp w)) ?_; rw [hS] at hu
    filter_upwards [hu, hw_lp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hut hwt ht
    rw [hwt]; exact hw_max t ht hut

/-- Section 7: existence of a maximum-norm selector $\overline w
\in \overline\partial I(x, z)$ in `IntervalL2 n T`, whose squared $L^2$-norm equals the integral
of the pointwise maximum squared norms. -/
theorem exists_max_norm_totalGeneralSelectorL2 {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {x z : ℝ → PhaseVec n}
    (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    ∃ wBar : IntervalL2 n T, wBar ∈ totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z ∧
      IsMaxOn (fun w : IntervalL2 n T ↦ ‖w‖ ^ 2)
        (totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z) wBar ∧
      ‖wBar‖ ^ 2 = ∫ t in (0 : ℝ)..T, sSup ((fun u : PhasePair n ↦ ‖u‖ ^ 2) ''
        pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t) := by
  obtain ⟨w, hw_m, ⟨M, _, hM⟩, hw_mem, hw_max⟩ :=
    exists_max_norm_pointwiseTotalGeneralSuperdiff hT A k hf x₀ J xT hs hx hz
  obtain ⟨hw_lp, hwLp_mem, hwLp_max⟩ := max_norm_selectorL2_of_pointwise
    (totalGeneralSelectorSetL2_def _ _ _ _ _ _ _ _ _ _ _) hw_m hM hw_mem hw_max
  refine ⟨hw_lp.toLp w, hwLp_mem, hwLp_max, ?_⟩
  have heq_sup : ∀ t ∈ Icc 0 T, sSup ((fun u : PhasePair n ↦ ‖u‖ ^ 2) ''
      pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t) = ‖w t‖ ^ 2 := fun t ht ↦
    IsGreatest.csSup_eq ⟨⟨w t, hw_mem t ht, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hw_max t ht hu⟩
  rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw_lp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hwt ht
  rw [real_inner_self_eq_norm_sq, hwt, heq_sup t ht]

/-- Pointwise a.e. equality version of Theorem 6.2: at any
minimizer $(x^*, z^*)$, $\overline\partial I(x^*(t), z^*(t)) = \{0\}$ for a.e. $t \in [0, T]$. -/
theorem thm62_necessity_totalGeneral_ae {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x z : ℝ → PhaseVec n, ContinuousOn x (Icc 0 T) →
      IsPiecewiseContinuousOn z 0 T →
      totalGeneral T A k aBar f x₀ J xT s xStar zStar ≤
        totalGeneral T A k aBar f x₀ J xT s x z) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s xStar zStar t = {0} := by
  obtain ⟨hl2, h0ae⟩ := thm62_necessity_totalGeneralL2 hT A k ha hf x₀ J xT hs hx hz hmin
  obtain ⟨w, hw_m, ⟨M, _, hM⟩, hw_mem, hw_max⟩ :=
    exists_max_norm_pointwiseTotalGeneralSuperdiff hT A k hf x₀ J xT hs hx hz
  obtain ⟨hw_lp, hwLp_mem, _⟩ := max_norm_selectorL2_of_pointwise
    (totalGeneralSelectorSetL2_def _ _ _ _ _ _ _ _ _ _ _) hw_m hM hw_mem hw_max
  have hzero : hw_lp.toLp w = 0 := by rw [hl2] at hwLp_mem; exact hwLp_mem
  have hwae : w =ᵐ[volume.restrict (Icc 0 T)] 0 := by
    filter_upwards [hw_lp.coeFn_toLp, Lp.coeFn_zero (PhasePair n) 2 (volume.restrict (Icc 0 T))]
      with t hwt h0t
    rw [← hwt, hzero, h0t]
  filter_upwards [hwae, h0ae, ae_restrict_mem measurableSet_Icc] with t hwt h0t ht
  ext u; simp only [mem_singleton_iff]
  refine ⟨fun hu ↦ norm_eq_zero.mp ?_, fun hu ↦ hu ▸ h0t⟩
  have hsq : ‖u‖ ^ 2 ≤ ‖w t‖ ^ 2 := hw_max t ht hu
  rw [hwt, Pi.zero_apply, norm_zero] at hsq
  exact le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u)

/-- Pointwise a.e. equality version of Theorem 5.2: at any
minimizer $(x^*, z^*)$, $\overline\partial I(x^*(t), z^*(t)) = \{0\}$ for a.e. $t \in [0, T]$. -/
theorem thm52_necessity_totalSpecial_ae {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin n → ℝ} (ha : ∀ i, 0 ≤ aBar i)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x z : ℝ → PhaseVec n, ContinuousOn x (Icc 0 T) →
      IsPiecewiseContinuousOn z 0 T →
      totalSpecial T A aBar x₀ J xT s xStar zStar ≤ totalSpecial T A aBar x₀ J xT s x z) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      pointwiseTotalSpecialSuperdiff T A aBar x₀ J xT s xStar zStar t = {0} := by
  have hgen := thm62_necessity_totalGeneral_ae hT A (fun _ : Fin n ↦ 2) (fun i _ ↦ ha i)
    (fun _ j p ↦ by
      fin_cases p
      · have hfn : specialBranchFun n j 0 = fun y : PhaseVec n ↦ y j := by
          ext y; simp [specialBranchFun_apply]
        change ContDiff ℝ 1 (specialBranchFun n j 0)
        rw [hfn]; exact (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).contDiff
      · have hfn : specialBranchFun n j 1 = fun y : PhaseVec n ↦ -y j := by
          ext y; simp [specialBranchFun_apply]
        change ContDiff ℝ 1 (specialBranchFun n j 1)
        rw [hfn]; exact (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).contDiff.neg)
    x₀ J xT hs hx hz (by simpa only [totalGeneral_specialBranchFun] using hmin)
  simpa only [pointwiseTotalGeneralSuperdiff_specialBranchFun] using hgen

end Papers.arxiv_2305_01781
