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

public import Papers.arxiv_2305_01781.SurrogateBranches

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Surrogate Line Derivatives and Lemma 8.3 Quadratic Bounds (`arXiv:2305.01781v1`, Section 8)

General quadratic upper bound `quadratic_upper_bound_of_lip_grad`, exact line
derivative `hasDerivAt_convBranchSurrogateTotal_line` along directions in
`PiecewisePairSpace n T`, and surrogate quadratic bound
`convBranchSurrogateTotal_quadratic_upper_bound`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

private lemma bounded_closedBall_image {E F : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [SeminormedAddCommGroup F] {G : E → F} (hG : Continuous G) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (0 : E) R, ‖G y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp
    ((isCompact_closedBall (0 : E) R).image hG).isBounded
  exact ⟨max C 0, le_max_right C 0, fun y hy ↦
    (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left C 0)⟩

private lemma cont_phaseFst {n : ℕ} : Continuous (phaseFst : PhasePair n → PhaseVec n) :=
  (ContinuousLinearMap.fst ℝ _ _).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous

private lemma cont_phaseSnd {n : ℕ} : Continuous (phaseSnd : PhasePair n → PhaseVec n) :=
  (ContinuousLinearMap.snd ℝ _ _).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous

private lemma cont_finset_sum_loc {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ii_piecewise_comp {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {T a b : ℝ} (Q : E → ℝ) (hQ : Continuous Q) (y : ℝ → E)
    (hy : IsPiecewiseContinuousOn y 0 T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    IntervalIntegrable (fun τ ↦ Q (y τ)) volume a b := by
  obtain ⟨M, _, hM⟩ := hy.exists_norm_le
  obtain ⟨C, _, hC⟩ := bounded_closedBall_image hQ M
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  refine (memLp_top_of_bound ((hQ.comp_aestronglyMeasurable hy.aestronglyMeasurable).mono_measure
    (Measure.restrict_mono hsub le_rfl)) C ?_).integrable le_top
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact hC (y τ) (mem_closedBall_zero_iff.mpr (hM τ (hsub hτ)))

private lemma norm_phaseFst_le {n : ℕ} (p : PhasePair n) : ‖phaseFst p‖ ≤ ‖p‖ := by
  nlinarith [norm_sq_phasePair p, norm_nonneg (phaseFst p), norm_nonneg p, sq_nonneg ‖phaseSnd p‖]

private lemma norm_phaseSnd_le {n : ℕ} (p : PhasePair n) : ‖phaseSnd p‖ ≤ ‖p‖ := by
  nlinarith [norm_sq_phasePair p, norm_nonneg (phaseSnd p), norm_nonneg p, sq_nonneg ‖phaseFst p‖]

private lemma norm_mkPhasePair_le {n : ℕ} (a b : PhaseVec n) : ‖mkPhasePair a b‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq := norm_sq_phasePair (mkPhasePair a b); simp at hsq
  nlinarith [norm_nonneg (mkPhasePair a b), norm_nonneg a, norm_nonneg b]

private lemma inner_toDual_symm {n : ℕ} (L : PhaseVec n →L[ℝ] ℝ) (v : PhaseVec n) :
    ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm L, v⟫ = L v := by
  change (InnerProductSpace.toDual ℝ (PhaseVec n)
    ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm L)) v = L v
  rw [LinearIsometryEquiv.apply_symm_apply]

private lemma phaseFst_sum {ι : Type*} {n : ℕ} (s : Finset ι) (v : ι → PhasePair n) :
    phaseFst (∑ i ∈ s, v i) = ∑ i ∈ s, phaseFst (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma phaseSnd_sum {ι : Type*} {n : ℕ} (s : Finset ι) (v : ι → PhasePair n) :
    phaseSnd (∑ i ∈ s, v i) = ∑ i ∈ s, phaseSnd (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma ii_inner_memLp {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {w : ℝ → PhasePair n}
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) (g : PiecewisePairSpace n T) :
    IntervalIntegrable (fun t ↦ ⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫)
      volume 0 T := by
  have hli : Integrable (fun t ↦ ⟪(hw.toLp w) t, g.l2Map t⟫) (volume.restrict (Icc 0 T)) :=
    L2.integrable_inner (hw.toLp w) g.l2Map
  have hl2 : g.l2Map = (memLp_piecewisePair g).toLp fun t ↦ mkPhasePair (g.fst t) (g.snd t) :=
    g.l2Map_eq_toLp
  have hae : (fun t ↦ ⟪(hw.toLp w) t, g.l2Map t⟫) =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ ⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫ := by
    rw [hl2]
    filter_upwards [hw.coeFn_toLp, (memLp_piecewisePair g).coeFn_toLp] with t hwt hgt
    rw [hwt, hgt, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (hli.congr hae).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

/-- General quadratic upper bound Lemma 8.3. -/
theorem quadratic_upper_bound_of_lip_grad {φ φ' : ℝ → ℝ} {αHat L α : ℝ}
    (hderiv : ∀ τ ∈ Icc 0 αHat, HasDerivAt φ (φ' τ) τ)
    (hlip : ∀ τ ∈ Icc 0 αHat, φ' τ - φ' 0 ≤ L * τ) (hα : α ∈ Icc 0 αHat) :
    φ α ≤ φ 0 + α * φ' 0 + α ^ 2 * L / 2 := by
  let res : ℝ → ℝ := fun τ ↦ φ τ - φ 0 - τ * φ' 0 - τ ^ 2 * L / 2
  have hres_cont : ContinuousOn res (Icc 0 αHat) := fun τ hτ ↦
    ((((hderiv τ hτ).continuousAt.sub continuousAt_const).sub
      (continuousAt_id.mul continuousAt_const)).sub
      (((continuousAt_id.pow 2).mul continuousAt_const).div_const 2)).continuousWithinAt
  have hres_deriv : ∀ τ ∈ interior (Icc 0 αHat),
      HasDerivWithinAt res (φ' τ - φ' 0 - L * τ) (interior (Icc 0 αHat)) τ := fun τ hτ ↦
    (((((hderiv τ (interior_subset hτ)).sub (hasDerivAt_const τ (φ 0))).sub
      ((hasDerivAt_id τ).mul_const (φ' 0))).sub
      (((hasDerivAt_pow 2 τ).mul_const L).div_const 2)).hasDerivWithinAt
      (s := interior (Icc 0 αHat))).congr_deriv (by ring)
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 αHat) hres_cont hres_deriv
    (fun τ hτ ↦ sub_nonpos.mpr (hlip τ (interior_subset hτ))) ⟨le_rfl, hα.1.trans hα.2⟩ hα hα.1
  dsimp only [res] at hle; linarith

private lemma hasDerivAt_convBranchEll_line {n r : ℕ} {T : ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (ψ : Fin n → ℝ → ℝ)
    (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (u g : PiecewisePairSpace n T) (i : Fin n) (t σ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ convBranchEll A aBar f ψ lam i t
        (u.fst t + τ • g.fst t) (u.snd t + τ • g.snd t))
      (⟪-(ψ i t • matrixRowVec A i) + ∑ j : Fin r, ∑ p : Fin (k j),
          (-aBar i j * ψ i t * lam i j p t) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
              (fderiv ℝ (f i j p) (u.fst t + σ • g.fst t)), g.fst t⟫ +
        ⟪ψ i t • phaseBasis i, g.snd t⟫) σ := by
  have hline : HasDerivAt (fun τ : ℝ ↦ u.fst t + τ • g.fst t) (g.fst t) σ := by
    simpa using ((hasDerivAt_id σ).smul_const (g.fst t)).const_add (u.fst t)
  have h1 : HasDerivAt (fun τ : ℝ ↦ (u.snd t + τ • g.snd t) i * ψ i t) (g.snd t i * ψ i t) σ := by
    simpa [Pi.add_apply, Pi.smul_apply] using
      (((hasDerivAt_id σ).mul_const (g.snd t i)).const_add (u.snd t i)).mul_const (ψ i t)
  have h2 : HasDerivAt (fun τ : ℝ ↦ ψ i t * matrixRowDot A i (u.fst t + τ • g.fst t))
      (ψ i t * ⟪matrixRowVec A i, g.fst t⟫) σ := by
    simp_rw [← inner_matrixRowVec]
    exact ((InnerProductSpace.toDual ℝ (PhaseVec n)
      (matrixRowVec A i)).hasFDerivAt.comp_hasDerivAt σ hline).const_mul (ψ i t)
  have h3 : HasDerivAt (fun τ : ℝ ↦ ∑ j : Fin r, aBar i j * ∑ p : Fin (k j),
      lam i j p t * f i j p (u.fst t + τ • g.fst t) * ψ i t)
      (∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t *
        fderiv ℝ (f i j p) (u.fst t + σ • g.fst t) (g.fst t) * ψ i t) σ :=
    HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun p _ ↦
      ((((hf i j p).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        σ hline).const_mul (lam i j p t)).mul_const (ψ i t)).const_mul (aBar i j)
  simp_rw [convBranchEll_def]
  refine (h1.sub (h2.add h3)).congr_deriv ?_
  simp only [inner_add_left, inner_neg_left, sum_inner, real_inner_smul_left,
    inner_phaseBasis_left, inner_toDual_symm, Finset.mul_sum]
  have hs : (∑ j : Fin r, ∑ p : Fin (k j), aBar i j *
      (lam i j p t * fderiv ℝ (f i j p) (u.fst t + σ • g.fst t) (g.fst t) * ψ i t)) =
      -(∑ j : Fin r, ∑ p : Fin (k j), (-aBar i j * ψ i t * lam i j p t) *
        fderiv ℝ (f i j p) (u.fst t + σ • g.fst t) (g.fst t)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hs]; ring

private lemma hasDerivAt_chi_line {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (u g : PiecewisePairSpace n T) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ chiFunctional T x₀ J xT (fun t ↦ u.snd t + σ • g.snd t))
      (∫ t in (0 : ℝ)..T, (⟪phaseFst (chiGradCurve T x₀ J xT (u + τ • g).snd t), g.fst t⟫ +
        ⟪phaseSnd (chiGradCurve T x₀ J xT (u + τ • g).snd t), g.snd t⟫)) τ := by
  let c : Fin n → ℝ := fun j ↦ x₀ j + (∫ t in (0 : ℝ)..T, u.snd t j) - xT j
  let d : Fin n → ℝ := fun j ↦ ∫ t in (0 : ℝ)..T, g.snd t j
  have hu_j : ∀ j : Fin n, IntervalIntegrable (fun t ↦ u.snd t j) volume 0 T := fun j ↦
    ii_piecewise_comp (EuclideanSpace.proj j) (EuclideanSpace.proj j).continuous u.snd
      u.isPiecewiseContinuousOn_snd ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hg_j : ∀ j : Fin n, IntervalIntegrable (fun t ↦ g.snd t j) volume 0 T := fun j ↦
    ii_piecewise_comp (EuclideanSpace.proj j) (EuclideanSpace.proj j).continuous g.snd
      g.isPiecewiseContinuousOn_snd ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hfn : (fun σ : ℝ ↦ chiFunctional T x₀ J xT (fun t ↦ u.snd t + σ • g.snd t)) =
      fun σ ↦ 2⁻¹ * ∑ j ∈ J, (c j + σ * d j) ^ 2 := by
    ext σ; rw [chiFunctional_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlin : (fun t ↦ (u.snd t + σ • g.snd t) j) = fun t ↦ u.snd t j + σ * g.snd t j := by
      ext t; simp
    rw [hlin, intervalIntegral.integral_add (hu_j j) ((hg_j j).const_mul σ),
      intervalIntegral.integral_const_mul]; dsimp [c, d]; ring
  rw [hfn]; refine ((HasDerivAt.fun_sum fun j (_ : j ∈ J) ↦
    (((hasDerivAt_id τ).mul_const (d j)).const_add (c j)).pow 2).const_mul (2⁻¹ : ℝ)).congr_deriv ?_
  have hcongr : (fun t ↦ ⟪phaseFst (chiGradCurve T x₀ J xT (u + τ • g).snd t), g.fst t⟫ +
      ⟪phaseSnd (chiGradCurve T x₀ J xT (u + τ • g).snd t), g.snd t⟫) =
      fun t ↦ ∑ j ∈ J, (c j + τ * d j) * g.snd t j := by
    ext t
    have hcj : ∀ j ∈ J, x₀ j + (∫ s in (0 : ℝ)..T, (u + τ • g).snd s j) - xT j =
        c j + τ * d j := fun j _ ↦ by
      have hlin : (fun s ↦ (u + τ • g).snd s j) = fun s ↦ u.snd s j + τ * g.snd s j := by
        ext s; simp [PiecewisePairSpace.snd_add, PiecewisePairSpace.snd_smul]
      rw [hlin, intervalIntegral.integral_add (hu_j j) ((hg_j j).const_mul τ),
        intervalIntegral.integral_const_mul]; dsimp [c, d]; ring
    simp only [chiGradCurve_apply, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, inner_zero_left,
      zero_add, sum_inner, real_inner_smul_left, inner_phaseBasis_left]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hcj j hj]
  rw [hcongr]
  have hsum_int : (∫ t in (0 : ℝ)..T, ∑ j ∈ J, (c j + τ * d j) * g.snd t j) =
      ∑ j ∈ J, (c j + τ * d j) * d j := by
    have haux : ∀ S : Finset (Fin n),
        IntervalIntegrable (fun t ↦ ∑ j ∈ S, (c j + τ * d j) * g.snd t j) volume 0 T ∧
        (∫ t in (0 : ℝ)..T, ∑ j ∈ S, (c j + τ * d j) * g.snd t j) =
          ∑ j ∈ S, (c j + τ * d j) * d j := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hjs ih =>
        have hj := (hg_j j).const_mul (c j + τ * d j)
        simp only [Finset.sum_insert hjs]
        exact ⟨hj.add ih.1, by rw [intervalIntegral.integral_add hj ih.1,
          intervalIntegral.integral_const_mul, ih.2]⟩
    exact (haux J).2
  rw [hsum_int, Finset.mul_sum]; simp only [id_eq]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma contOn_prim_zero_loc {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {w : ℝ → PhaseVec n}
    (hw : IsPiecewiseContinuousOn w 0 T) :
    IsPiecewiseContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) 0 T := by
  obtain ⟨M, hM0, hM⟩ := hw.exists_norm_le
  refine isPiecewiseContinuousOn_of_continuousOn
    ((LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn)
  rw [Real.coe_toNNReal M hM0, dist_eq_norm, Real.dist_eq]
  have hii : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, IntervalIntegrable w volume a b := fun a ha b hb ↦ by
    rcases le_total a b with hab | hba
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hw.memLp_top.integrable
        le_top).mono_measure (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl))
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr ((hw.memLp_top.integrable
        le_top).mono_measure (Measure.restrict_mono (Icc_subset_Icc hb.1 ha.2) le_rfl))).symm
  have hdiff : (∫ s in (0 : ℝ)..t₁, w s) - (∫ s in (0 : ℝ)..t₂, w s) = -(∫ s in t₁..t₂, w s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 ⟨le_rfl, hT⟩ t₁ ht₁)
      (hii t₁ ht₁ t₂ ht₂)]; abel
  rw [hdiff, norm_neg, abs_sub_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hM τ ?_
  rcases le_total t₁ t₂ with hle | hge
  · rw [uIoc_of_le hle] at hτ; exact ⟨ht₁.1.trans hτ.1.le, hτ.2.trans ht₂.2⟩
  · rw [uIoc_of_ge hge] at hτ; exact ⟨ht₂.1.trans hτ.1.le, hτ.2.trans ht₁.2⟩

private lemma hasDerivAt_upsilon_line {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : PhaseVec n)
    (u g : PiecewisePairSpace n T) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ upsilonFunctional T x₀ (fun t ↦ u.fst t + σ • g.fst t)
        (fun t ↦ u.snd t + σ • g.snd t))
      (∫ t in (0 : ℝ)..T, (⟪phaseFst (upsilonGradCurve T x₀ (u + τ • g).fst
          (u + τ • g).snd t), g.fst t⟫ +
        ⟪phaseSnd (upsilonGradCurve T x₀ (u + τ • g).fst (u + τ • g).snd t), g.snd t⟫)) τ := by
  let r : ℝ → PhaseVec n := fun t ↦ u.fst t - x₀ - ∫ s in (0 : ℝ)..t, u.snd s
  let δ : ℝ → PhaseVec n := fun t ↦ g.fst t - ∫ s in (0 : ℝ)..t, g.snd s
  have hr := (u.isPiecewiseContinuousOn_fst.sub (isPiecewiseContinuousOn_const x₀ 0 T)).sub
    (contOn_prim_zero_loc hT u.isPiecewiseContinuousOn_snd)
  have hδ :=
    g.isPiecewiseContinuousOn_fst.sub (contOn_prim_zero_loc hT g.isPiecewiseContinuousOn_snd)
  have hr2 := ii_piecewise_comp (fun v : PhaseVec n ↦ ‖v‖ ^ 2) (continuous_norm.pow 2) r hr
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hδ2 := ii_piecewise_comp (fun v : PhaseVec n ↦ ‖v‖ ^ 2) (continuous_norm.pow 2) δ hδ
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hrδ := ii_piecewise_comp (fun p : PhasePair n ↦ ⟪phaseFst p, phaseSnd p⟫)
    (cont_phaseFst.inner cont_phaseSnd) (fun t ↦ mkPhasePair (r t) (δ t))
    (isPiecewiseContinuousOn_mkPhasePair hr hδ) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [phaseFst_mkPhasePair, phaseSnd_mkPhasePair] at hrδ
  let c₀ : ℝ := 2⁻¹ * ∫ t in (0 : ℝ)..T, ‖r t‖ ^ 2
  let c₁ : ℝ := ∫ t in (0 : ℝ)..T, ⟪r t, δ t⟫
  let c₂ : ℝ := 2⁻¹ * ∫ t in (0 : ℝ)..T, ‖δ t‖ ^ 2
  have hquad : ∀ σ : ℝ, upsilonFunctional T x₀ (fun t ↦ u.fst t + σ • g.fst t)
      (fun t ↦ u.snd t + σ • g.snd t) = c₀ + σ * c₁ + σ ^ 2 * c₂ := fun σ ↦ by
    rw [upsilonFunctional_def]
    have hae : ∀ t ∈ uIoc 0 T, ‖u.fst t + σ • g.fst t - x₀ -
        ∫ s in (0 : ℝ)..t, (u.snd s + σ • g.snd s)‖ ^ 2 =
        ‖r t‖ ^ 2 + (2 * σ) * ⟪r t, δ t⟫ + σ ^ 2 * ‖δ t‖ ^ 2 := fun t ht ↦ by
      rw [uIoc_of_le hT] at ht
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
      have hi_u : IntervalIntegrable u.snd volume 0 t :=
        (u.isPiecewiseContinuousOn_snd.intervalIntegrable hT).mono_set
          (by rw [uIcc_of_le hT, uIcc_of_le ht.1.le]; exact hsub)
      have hi_g : IntervalIntegrable (fun s ↦ σ • g.snd s) volume 0 t :=
        ((g.isPiecewiseContinuousOn_snd.intervalIntegrable hT).mono_set
          (by rw [uIcc_of_le hT, uIcc_of_le ht.1.le]; exact hsub)).smul σ
      rw [intervalIntegral.integral_add hi_u hi_g, intervalIntegral.integral_smul]
      have hvec : u.fst t + σ • g.fst t - x₀ - ((∫ s in (0 : ℝ)..t, u.snd s) +
          σ • ∫ s in (0 : ℝ)..t, g.snd s) = r t + σ • δ t := by dsimp [r, δ]; module
      rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow,
        sq_abs]; ring
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hae),
      intervalIntegral.integral_add (hr2.add (hrδ.const_mul (2 * σ))) (hδ2.const_mul (σ ^ 2)),
      intervalIntegral.integral_add hr2 (hrδ.const_mul (2 * σ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [c₀, c₁, c₂]; ring
  have hd_poly : HasDerivAt (fun σ : ℝ ↦ c₀ + σ * c₁ + σ ^ 2 * c₂) (c₁ + 2 * τ * c₂) τ :=
    (((hasDerivAt_const τ c₀).add ((hasDerivAt_id τ).mul_const c₁)).add
      ((hasDerivAt_pow 2 τ).mul_const c₂)).congr_deriv (by ring)
  have hdir_poly : HasRightDirDerivAt (fun v : PiecewisePairSpace n T ↦
      upsilonFunctional T x₀ (fun t ↦ (u + τ • g).fst t + v.fst t)
        (fun t ↦ (u + τ • g).snd t + v.snd t)) 0 g (c₁ + 2 * τ * c₂) := by
    rw [hasRightDirDerivAt_def]
    have hev : (fun α : ℝ ↦ α⁻¹ * (upsilonFunctional T x₀ (fun t ↦ (u + τ • g).fst t +
        (0 + α • g).fst t) (fun t ↦ (u + τ • g).snd t + (0 + α • g).snd t) -
        upsilonFunctional T x₀ (fun t ↦ (u + τ • g).fst t + (0 : PiecewisePairSpace n T).fst t)
          (fun t ↦ (u + τ • g).snd t + (0 : PiecewisePairSpace n T).snd t))) =ᶠ[𝓝[>] 0]
        fun α : ℝ ↦ c₁ + 2 * τ * c₂ + α * c₂ := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [zero_add, PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero,
        Pi.zero_apply, add_zero, PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul,
        PiecewisePairSpace.fst_add, PiecewisePairSpace.snd_add, Pi.add_apply, Pi.smul_apply]
      have hf1 : (fun t ↦ u.fst t + τ • g.fst t + α • g.fst t) =
          fun t ↦ u.fst t + (τ + α) • g.fst t := funext fun t ↦ by module
      have hs1 : (fun t ↦ u.snd t + τ • g.snd t + α • g.snd t) =
          fun t ↦ u.snd t + (τ + α) • g.snd t := funext fun t ↦ by module
      rw [hf1, hs1, hquad (τ + α), hquad τ]; field_simp [hα.ne']; ring
    rw [tendsto_congr' hev]
    simpa using tendsto_const_nhds.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const c₂)
  rw [hdir_poly.unique (hasRightDirDerivAt_upsilon_piecewise hT x₀
    (u + τ • g).isPiecewiseContinuousOn_fst (u + τ • g).isPiecewiseContinuousOn_snd g)] at hd_poly
  exact hd_poly.congr_of_eventuallyEq (Eventually.of_forall hquad)

/-- Exact derivative of $t \mapsto \hat I_{\psi, \lambda}(u + t \cdot g)$ along any line
$u + t \cdot g$ in $P_n[0, T] \times P_n[0, T]$. -/
theorem hasDerivAt_convBranchSurrogateTotal_line {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ)
    (aBar : Fin n → Fin r → ℝ) {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ} (hlam : IsSimplexBranchWeights k lam)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) (u g : PiecewisePairSpace n T) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s
        (fun t ↦ u.fst t + σ • g.fst t) (fun t ↦ u.snd t + σ • g.snd t))
      ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s
        (u + τ • g).fst (u + τ • g).snd, g.l2Map⟫ τ := by
  let qs : PhaseVec n → ℝ := fun y ↦ 2⁻¹ * ‖s y‖ ^ 2
  have hs_cont : Continuous qs := by
    simp_rw [qs, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact continuous_const.mul (cont_finset_sum_loc Finset.univ fun i _ ↦ (hs i).continuous.pow 2)
  have hu_fst : ∀ (σ t : ℝ), (u + σ • g).fst t = u.fst t + σ • g.fst t := fun σ t ↦ by
    simp [PiecewisePairSpace.fst_add, PiecewisePairSpace.fst_smul]
  have hu_snd : ∀ (σ t : ℝ), (u + σ • g).snd t = u.snd t + σ • g.snd t := fun σ t ↦ by
    simp [PiecewisePairSpace.snd_add, PiecewisePairSpace.snd_smul]
  have hphi_omega : HasDerivAt
      (fun σ : ℝ ↦ convBranchSurrogatePhi T A aBar f ψ lam (fun t ↦ u.fst t + σ • g.fst t)
        (fun t ↦ u.snd t + σ • g.snd t) + omegaFunctional T s (fun t ↦ u.fst t + σ • g.fst t))
      (∫ t in (0 : ℝ)..T, (⟪phaseFst (convBranchPhiGradCurve A aBar f ψ lam
          (u + τ • g).fst (u + τ • g).snd t + omegaGradCurve s (u + τ • g).fst t), g.fst t⟫ +
        ⟪phaseSnd (convBranchPhiGradCurve A aBar f ψ lam (u + τ • g).fst (u + τ • g).snd t +
          omegaGradCurve s (u + τ • g).fst t), g.snd t⟫)) τ := by
    let F : ℝ → ℝ → ℝ := fun σ t ↦ 2⁻¹ * ∑ i : Fin n, convBranchEll A aBar f ψ lam i t
      (u.fst t + σ • g.fst t) (u.snd t + σ • g.snd t) ^ 2 + qs (u.fst t + σ • g.fst t)
    let F' : ℝ → ℝ → ℝ := fun σ t ↦
      ⟪phaseFst (convBranchPhiGradCurve A aBar f ψ lam (u + σ • g).fst (u + σ • g).snd t +
        omegaGradCurve s (u + σ • g).fst t), g.fst t⟫ +
      ⟪phaseSnd (convBranchPhiGradCurve A aBar f ψ lam (u + σ • g).fst (u + σ • g).snd t +
        omegaGradCurve s (u + σ • g).fst t), g.snd t⟫
    obtain ⟨Mu₁, _, hMu₁⟩ := u.isPiecewiseContinuousOn_fst.exists_norm_le
    obtain ⟨Mu₂, _, hMu₂⟩ := u.isPiecewiseContinuousOn_snd.exists_norm_le
    obtain ⟨Mg₁, _, hMg₁⟩ := g.isPiecewiseContinuousOn_fst.exists_norm_le
    obtain ⟨Mg₂, _, hMg₂⟩ := g.isPiecewiseContinuousOn_snd.exists_norm_le
    let Rx : ℝ := Mu₁ + (|τ| + 1) * Mg₁; let Rz : ℝ := Mu₂ + (|τ| + 1) * Mg₂
    obtain ⟨Me, Mv, _, _, hbdd⟩ := convBranch_uniform_bounds A k aBar hf
      (Rx := Rx) (Rz := Rz) (by positivity) (by positivity)
    obtain ⟨Co, hCo0, hCo⟩ := bounded_closedBall_image
      (cont_finset_sum_loc (Finset.univ : Finset (Fin m)) fun i _ ↦
        (hs i).continuous.smul ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.comp
          ((hs i).continuous_fderiv one_ne_zero))) Rx
    let B : ℝ := ((n : ℝ) * (Me * Mv) + Co) * (Mg₁ + Mg₂)
    have hF_ii : ∀ σ : ℝ, IntervalIntegrable (F σ) volume 0 T := fun σ ↦ by
      have hi1 := (convBranchSurrogate_integrand_integrable hT A k aBar hf hψ hlam
        (u + σ • g).isPiecewiseContinuousOn_fst
        (u + σ • g).isPiecewiseContinuousOn_snd).const_mul 2⁻¹
      have hi2 := ii_piecewise_comp qs hs_cont (u + σ • g).fst
        (u + σ • g).isPiecewiseContinuousOn_fst ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
      convert hi1.add hi2 using 2 with t; simp [F, hu_fst, hu_snd]
    have hF_meas : ∀ σ : ℝ, AEStronglyMeasurable (F σ) (volume.restrict (Icc 0 T)) := fun σ ↦ by
      have hm := (hF_ii σ).1.aestronglyMeasurable
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hm
    have hF_int : Integrable (F τ) (volume.restrict (Icc 0 T)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hF_ii τ)
    have hF'_meas : AEStronglyMeasurable (F' τ) (volume.restrict (Icc 0 T)) := by
      have hgrad := (memLp_convBranchPhiGradCurve A k aBar hf hψ hlam
        (u + τ • g).isPiecewiseContinuousOn_fst
        (u + τ • g).isPiecewiseContinuousOn_snd).aestronglyMeasurable.add
        (memLp_omegaGradCurve hs (u + τ • g).isPiecewiseContinuousOn_fst).aestronglyMeasurable
      exact ((cont_phaseFst.comp_aestronglyMeasurable hgrad).inner
        g.isPiecewiseContinuousOn_fst.aestronglyMeasurable).add
        ((cont_phaseSnd.comp_aestronglyMeasurable hgrad).inner
          g.isPiecewiseContinuousOn_snd.aestronglyMeasurable)
    have h_bound : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ σ ∈ ball τ 1, ‖F' σ t‖ ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht σ hσ
      have hσ_abs : |σ| ≤ |τ| + 1 := by
        rw [mem_ball, Real.dist_eq] at hσ; linarith [abs_sub_abs_le_abs_sub σ τ]
      have hxt : ‖(u + σ • g).fst t‖ ≤ Rx := (hu_fst σ t) ▸ (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (hMu₁ t ht)
          (mul_le_mul hσ_abs (hMg₁ t ht) (norm_nonneg _) (by positivity)))
      have hzt : ‖(u + σ • g).snd t‖ ≤ Rz := (hu_snd σ t) ▸ (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (hMu₂ t ht)
          (mul_le_mul hσ_abs (hMg₂ t ht) (norm_nonneg _) (by positivity)))
      have hphi_n := (hbdd hψ hlam).2 t (u + σ • g).fst (u + σ • g).snd hxt hzt
      have hom_n : ‖omegaGradCurve s (u + σ • g).fst t‖ ≤ Co := by
        rw [omegaGradCurve_apply]
        exact (norm_mkPhasePair_le _ _).trans
          (by simpa using hCo _ (mem_closedBall_zero_iff.mpr hxt))
      have hsum_n := (norm_add_le _ _).trans (add_le_add hphi_n hom_n)
      rw [Real.norm_eq_abs]
      calc |F' σ t| ≤ ‖phaseFst _‖ * ‖g.fst t‖ + ‖phaseSnd _‖ * ‖g.snd t‖ :=
            (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
              (abs_real_inner_le_norm _ _))
        _ ≤ ((n : ℝ) * (Me * Mv) + Co) * Mg₁ + ((n : ℝ) * (Me * Mv) + Co) * Mg₂ :=
            add_le_add (mul_le_mul ((norm_phaseFst_le _).trans hsum_n) (hMg₁ t ht)
                (norm_nonneg _) (by positivity))
              (mul_le_mul ((norm_phaseSnd_le _).trans hsum_n) (hMg₂ t ht)
                (norm_nonneg _) (by positivity))
        _ = B := by dsimp only [B]; ring
    have h_diff : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ σ ∈ ball τ 1,
        HasDerivAt (F · t) (F' σ t) σ := Eventually.of_forall fun t σ _ ↦ by
      have hphi_t : HasDerivAt (fun α : ℝ ↦ 2⁻¹ * ∑ i : Fin n, convBranchEll A aBar f ψ lam i t
            (u.fst t + α • g.fst t) (u.snd t + α • g.snd t) ^ 2)
          (⟪phaseFst (convBranchPhiGradCurve A aBar f ψ lam (u + σ • g).fst (u + σ • g).snd t),
              g.fst t⟫ +
            ⟪phaseSnd (convBranchPhiGradCurve A aBar f ψ lam (u + σ • g).fst (u + σ • g).snd t),
              g.snd t⟫) σ := by
        refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          ((hasDerivAt_convBranchEll_line A aBar hf ψ lam u g i t σ).pow 2)).const_mul
          (2⁻¹ : ℝ)).congr_deriv ?_
        simp only [convBranchPhiGradCurve_def, phaseFst_sum, phaseSnd_sum, phaseFst_smul,
          phaseSnd_smul, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, sum_inner,
          real_inner_smul_left, hu_fst, hu_snd, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hom_t : HasDerivAt (fun α : ℝ ↦ qs (u.fst t + α • g.fst t))
          (⟪phaseFst (omegaGradCurve s (u + σ • g).fst t), g.fst t⟫ +
            ⟪phaseSnd (omegaGradCurve s (u + σ • g).fst t), g.snd t⟫) σ := by
        have hsq : ∀ α : ℝ, qs (u.fst t + α • g.fst t) =
            ∑ i : Fin m, 2⁻¹ * (s (u.fst t + α • g.fst t) i) ^ 2 := fun α ↦ by
          simp [qs, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        simp_rw [hsq]
        have hline : HasDerivAt (fun α : ℝ ↦ u.fst t + α • g.fst t) (g.fst t) σ := by
          simpa using ((hasDerivAt_id σ).smul_const (g.fst t)).const_add (u.fst t)
        refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          ((((hs i).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt σ hline).pow
            2).const_mul (2⁻¹ : ℝ)).congr_deriv ?_
        simp only [omegaGradCurve_apply, phaseFst_mkPhasePair, phaseSnd_mkPhasePair,
          inner_zero_left, add_zero, sum_inner, real_inner_smul_left, inner_toDual_symm,
          hu_fst, Function.comp_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact (hphi_t.add hom_t).congr_deriv (by
        simp only [F', phaseFst_add, phaseSnd_add, inner_add_left]; ring)
    obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds τ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) h_diff
    have hfun_eq : (fun σ ↦ ∫ a in Icc 0 T, F σ a) = fun σ : ℝ ↦
        convBranchSurrogatePhi T A aBar f ψ lam (fun t ↦ u.fst t + σ • g.fst t)
          (fun t ↦ u.snd t + σ • g.snd t) +
          omegaFunctional T s (fun t ↦ u.fst t + σ • g.fst t) := by
      ext σ; rw [convBranchSurrogatePhi_def, omegaFunctional_def]
      have hi1 := (convBranchSurrogate_integrand_integrable hT A k aBar hf hψ hlam
        (u + σ • g).isPiecewiseContinuousOn_fst
        (u + σ • g).isPiecewiseContinuousOn_snd).const_mul 2⁻¹
      have hi2 := ii_piecewise_comp qs hs_cont (u + σ • g).fst
        (u + σ • g).isPiecewiseContinuousOn_fst ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT]
      have hsplit : (∫ t in (0 : ℝ)..T, F σ t) =
          (∫ t in (0 : ℝ)..T, 2⁻¹ * ∑ i : Fin n, convBranchEll A aBar f ψ lam i t
            ((u + σ • g).fst t) ((u + σ • g).snd t) ^ 2) +
          ∫ t in (0 : ℝ)..T, qs ((u + σ • g).fst t) := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
          simp [F, hu_fst, hu_snd])
      rw [hsplit, intervalIntegral.integral_const_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [hu_fst, hu_snd]
      · dsimp only [qs]; simp only [hu_fst, intervalIntegral.integral_const_mul]
    rw [hfun_eq] at hd; refine hd.congr_deriv ?_
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hsum := (hphi_omega.add (hasDerivAt_chi_line hT x₀ J xT u g τ)).add
    (hasDerivAt_upsilon_line hT x₀ u g τ)
  have hmem := memLp_convBranchSurrogateGradCurve A k aBar hf hψ hlam x₀ J xT hs
    (u + τ • g).isPiecewiseContinuousOn_fst (u + τ • g).isPiecewiseContinuousOn_snd
  have hgrad_eq : convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s
      (u + τ • g).fst (u + τ • g).snd = hmem.toLp _ :=
    convBranchSurrogateGrad_eq_toLp A aBar x₀ J xT s hmem
  rw [hgrad_eq, inner_toLp_l2Map hT hmem g]
  have hpo_lp : MemLp (fun t ↦ convBranchPhiGradCurve A aBar f ψ lam (u + τ • g).fst
      (u + τ • g).snd t + omegaGradCurve s (u + τ • g).fst t) 2 (volume.restrict (Icc 0 T)) :=
    (memLp_convBranchPhiGradCurve A k aBar hf hψ hlam (u + τ • g).isPiecewiseContinuousOn_fst
      (u + τ • g).isPiecewiseContinuousOn_snd).add
      (memLp_omegaGradCurve hs (u + τ • g).isPiecewiseContinuousOn_fst)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by
    simp only [Pi.add_apply, convBranchSurrogateTotal_def]; ring)).congr_deriv ?_
  rw [← intervalIntegral.integral_add (ii_inner_memLp hT hpo_lp g)
      (ii_inner_memLp hT (memLp_chiGradCurve T x₀ J xT (u + τ • g).snd) g),
    ← intervalIntegral.integral_add ((ii_inner_memLp hT hpo_lp g).add
      (ii_inner_memLp hT (memLp_chiGradCurve T x₀ J xT (u + τ • g).snd) g))
      (ii_inner_memLp hT (memLp_upsilonGradCurve x₀
        (u + τ • g).isPiecewiseContinuousOn_fst (u + τ • g).isPiecewiseContinuousOn_snd) g)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
  simp only [convBranchSurrogateGradCurve_def, phaseFst_add, phaseSnd_add, inner_add_left]; ring

/-- Surrogate quadratic upper bound Lemma 8.3. -/
theorem convBranchSurrogateTotal_quadratic_upper_bound {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ} (hlam : IsSimplexBranchWeights k lam)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {R' αHat L α : ℝ}
    {u g : PiecewisePairSpace n T} (hu : ‖u.l2Map‖ ≤ R') (hg : ‖g.l2Map‖ = 1) (hα : α ∈ Icc 0 αHat)
    (hlip : ∀ v₁ v₂ : PiecewisePairSpace n T, ‖v₁.l2Map‖ ≤ R' + αHat → ‖v₂.l2Map‖ ≤ R' + αHat →
      ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₁.fst v₁.snd -
          convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₂.fst v₂.snd‖ ≤
        L * ‖v₁.l2Map - v₂.l2Map‖) :
    convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s
        (fun t ↦ u.fst t + α • g.fst t) (fun t ↦ u.snd t + α • g.snd t) ≤
      convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s u.fst u.snd +
        α * ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s u.fst u.snd, g.l2Map⟫ +
        α ^ 2 * L / 2 := by
  let φ : ℝ → ℝ := fun σ ↦ convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s
    (fun t ↦ u.fst t + σ • g.fst t) (fun t ↦ u.snd t + σ • g.snd t)
  let φ' : ℝ → ℝ := fun σ ↦ ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s
    (u + σ • g).fst (u + σ • g).snd, g.l2Map⟫
  have hq := quadratic_upper_bound_of_lip_grad (φ := φ) (φ' := φ') (αHat := αHat) (L := L)
    (fun σ _ ↦ hasDerivAt_convBranchSurrogateTotal_line hT A k aBar hf hψ hlam x₀ J xT hs u g σ)
    (fun σ hσ ↦ by
      have h1 : ‖(u + σ • g).l2Map‖ ≤ R' + αHat := by
        rw [PiecewisePairSpace.l2Map.map_add, PiecewisePairSpace.l2Map.map_smul]
        exact (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1, hg, mul_one]; linarith [hσ.2])
      have hl := hlip (u + σ • g) u h1 (hu.trans (le_add_of_nonneg_right (hσ.1.trans hσ.2)))
      rw [map_add, map_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hσ.1, hg, mul_one] at hl
      have hcs : φ' σ - φ' 0 ≤
          ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (u + σ • g).fst (u + σ • g).snd -
            convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s u.fst u.snd‖ *
          ‖g.l2Map‖ := by
        dsimp only [φ']
        exact (le_abs_self _).trans (by
          simpa only [zero_smul, add_zero, ← inner_sub_left] using abs_real_inner_le_norm _ _)
      rw [hg, mul_one] at hcs; exact hcs.trans hl) hα
  simpa only [φ, φ', zero_smul, add_zero] using hq


end Papers.arxiv_2305_01781
