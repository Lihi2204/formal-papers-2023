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

public import Papers.arxiv_2305_01781.SurrogateDescentBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Tangent Surrogates and Slope Inequalities (`arXiv:2305.01781v1`, Section 8)

Construction of measurable tangent surrogates `exists_convBranchSurrogate_tangent_dirDeriv`
(`template.tex:981–990`), directional upper bound
`piecewiseRightDirDeriv_le_convBranchSurrogateGrad`, uniform gradient norm bound
`norm_convBranchSurrogateGrad_le`, and steepest-slope nonpositivity, monotonicity, and optimality on
$P_n[0, T] \times P_n[0, T]$.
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

private lemma cont_ellGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ)
    [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, Continuous (f i j p)) (i : Fin n) (ψ : ℝ) :
    Continuous fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) := by
  have h1 : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =
      fun p ↦ phaseSnd p i * ψ - (ψ * ⟪matrixRowVec A i, phaseFst p⟫ +
        ∑ j : Fin r, aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) := by
    ext p; rw [ellGeneral_def, generalSupportCoord_def, inner_matrixRowVec]
  rw [h1]; exact (((EuclideanSpace.proj i).continuous.comp cont_phaseSnd).mul continuous_const).sub
    ((continuous_const.mul (continuous_const.inner cont_phaseFst)).add
      (cont_finset_sum_loc Finset.univ fun j _ ↦ continuous_const.mul
        (Continuous.finset_sup'_apply Finset.univ_nonempty fun q _ ↦
          ((hf i j q).comp cont_phaseFst).mul continuous_const)))

private lemma cont_hGeneralVec_norm_sq {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ)
    [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, Continuous (f i j p)) :
    Continuous fun p : PhasePair n ↦ ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 := by
  have heq : (fun p : PhasePair n ↦ ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2) =
      fun p ↦ ∑ i : Fin n, max 0 (max (ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p))
        (ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p))) ^ 2 := by
    ext p; simp [EuclideanSpace.norm_sq_eq, hGeneralCoord_def]
  rw [heq]; exact cont_finset_sum_loc Finset.univ fun i _ ↦ (continuous_const.max
    ((cont_ellGeneral A k aBar hf i 1).max (cont_ellGeneral A k aBar hf i (-1)))).pow 2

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

/-! ### Tangent surrogate, Theorem 8.4, and Remark 8.5 -/

private lemma abs_sup'_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u v : ι → ℝ) :
    |s.sup' hs u - s.sup' hs v| ≤ s.sup' hs fun q ↦ |u q - v q| := by
  rw [abs_sub_le_iff]; refine ⟨sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_),
    sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_)⟩
  · linarith [Finset.le_sup' (fun r ↦ |u r - v r|) hq, Finset.le_sup' v hq, le_abs_self (u q - v q)]
  · linarith [Finset.le_sup' (fun r ↦ |u r - v r|) hq, Finset.le_sup' u hq, neg_le_abs (u q - v q)]

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_), sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · linarith [le_max_left a₂ b₂, le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
  · linarith [le_max_right a₂ b₂, le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
  · linarith [le_max_left a₁ b₁, neg_le_abs (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
  · linarith [le_max_right a₁ b₁, neg_le_abs (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]

private lemma hasRightDirDerivAt_finset_sum_loc {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {h : ι → E → ℝ} {x d : E} {v : ι → ℝ}
    (hh : ∀ i ∈ s, HasRightDirDerivAt (h i) x d (v i)) :
    HasRightDirDerivAt (fun y ↦ ∑ i ∈ s, h i y) x d (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasRightDirDerivAt.const 0 x d
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hh i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hh j (Finset.mem_insert_of_mem hj))

private lemma hasRightDirDerivAt_totalGeneral_piecewise {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) (g : PiecewisePairSpace n T) :
    HasRightDirDerivAt (fun u : PiecewisePairSpace n T ↦
        totalGeneral T A k aBar f x₀ J xT s (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
      0 g ((∫ t in (0 : ℝ)..T, ∑ i : Fin n, rightDirDeriv (fun p : PhasePair n ↦
          2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
          (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t))) +
        ∫ t in (0 : ℝ)..T, (⟪phaseFst (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
            upsilonGradCurve T x₀ x z t), g.fst t⟫ +
          ⟪phaseSnd (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
            upsilonGradCurve T x₀ x z t), g.snd t⟫)) := by
  let Q : PhasePair n → ℝ := fun p ↦ 2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2
  have hQ_cont : Continuous Q :=
    continuous_const.mul (cont_hGeneralVec_norm_sq A k aBar fun i j p ↦ (hf i j p).continuous)
  have hQ_lip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ p₁ ∈ closedBall (0 : PhasePair n) R,
      ∀ p₂ ∈ closedBall (0 : PhasePair n) R, |Q p₁ - Q p₂| ≤ L * ‖p₁ - p₂‖ := fun R hR ↦ by
    have hK : ∀ i j (p : Fin (k j)), ∃ C : ℝ, 0 ≤ C ∧ ∀ y₁ ∈ closedBall (0 : PhaseVec n) R,
        ∀ y₂ ∈ closedBall (0 : PhaseVec n) R, |f i j p y₁ - f i j p y₂| ≤ C * ‖y₁ - y₂‖ :=
      fun i j p ↦ by
        obtain ⟨C, _, hC⟩ := bounded_closedBall_image ((hf i j p).continuous_fderiv one_ne_zero) R
        exact ⟨C, le_trans (norm_nonneg _) (hC 0 (mem_closedBall_self hR)), fun y₁ hy₁ y₂ hy₂ ↦ by
          simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ ↦ (hf i j p).differentiable one_ne_zero y)
            (fun y hy ↦ hC y hy) (convex_closedBall 0 R) hy₂ hy₁⟩
    choose Cf hCf0 hCf using hK
    let Lc : Fin n → ℝ := fun i ↦ 1 + ‖matrixRowVec A i‖ + ∑ j : Fin r, |aBar i j| *
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ Cf i j p
    have hLc0 : ∀ i, 0 ≤ Lc i := fun i ↦ add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
        ((hCf0 i j 0).trans (Finset.le_sup' (fun p ↦ Cf i j p) (Finset.mem_univ 0))))
    let Mh : Fin n → ℝ := fun i ↦ |hGeneralCoord A k aBar f i 0 0| + Lc i * R
    refine ⟨∑ i : Fin n, Mh i * Lc i, Finset.sum_nonneg fun i _ ↦
      mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (hLc0 i) hR)) (hLc0 i),
      fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    have hQ_eq : ∀ p : PhasePair n,
        Q p = ∑ i : Fin n, 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2 :=
      fun p ↦ by simp [Q, hGeneralVec_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rw [hQ_eq p₁, hQ_eq p₂, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfst_ball : ∀ p ∈ closedBall (0 : PhasePair n) R,
        phaseFst p ∈ closedBall (0 : PhaseVec n) R := fun p hp ↦
      mem_closedBall_zero_iff.mpr ((norm_phaseFst_le p).trans (mem_closedBall_zero_iff.mp hp))
    have hell_lip : ∀ q₁ ∈ closedBall (0 : PhasePair n) R, ∀ q₂ ∈ closedBall (0 : PhasePair n) R,
        ∀ ψ : ℝ, |ψ| = 1 →
        |ellGeneral A k aBar f i ψ (phaseFst q₁) (phaseSnd q₁) -
          ellGeneral A k aBar f i ψ (phaseFst q₂) (phaseSnd q₂)| ≤ Lc i * ‖q₁ - q₂‖ :=
      fun q₁ hq₁ q₂ hq₂ ψ hψ ↦ by
        have hfl : ‖phaseFst q₁ - phaseFst q₂‖ ≤ ‖q₁ - q₂‖ := by
          simpa only [phaseFst_sub] using norm_phaseFst_le (q₁ - q₂)
        have hsl : |phaseSnd q₁ i - phaseSnd q₂ i| ≤ ‖q₁ - q₂‖ := by
          have hc : (phaseSnd q₁ - phaseSnd q₂) i = phaseSnd q₁ i - phaseSnd q₂ i := rfl
          exact hc ▸ (PiLp.norm_apply_le _ i).trans (norm_phaseSnd_le (q₁ - q₂))
        have hsub : ellGeneral A k aBar f i ψ (phaseFst q₁) (phaseSnd q₁) -
            ellGeneral A k aBar f i ψ (phaseFst q₂) (phaseSnd q₂) =
            (phaseSnd q₁ i - phaseSnd q₂ i) * ψ -
              ψ * ⟪matrixRowVec A i, phaseFst q₁ - phaseFst q₂⟫ -
              ∑ j : Fin r, aBar i j *
                ((Finset.univ.sup' Finset.univ_nonempty
                    fun q : Fin (k j) ↦ f i j q (phaseFst q₁) * ψ) -
                  Finset.univ.sup' Finset.univ_nonempty
                    fun q : Fin (k j) ↦ f i j q (phaseFst q₂) * ψ) := by
          simp only [ellGeneral_def, generalSupportCoord_def, inner_sub_right,
            inner_matrixRowVec, mul_sub, Finset.sum_sub_distrib]; ring
        rw [hsub]
        have ht1 : |(phaseSnd q₁ i - phaseSnd q₂ i) * ψ| ≤ 1 * ‖q₁ - q₂‖ := by
          rw [abs_mul, hψ, mul_one, one_mul]; exact hsl
        have ht2 : |ψ * ⟪matrixRowVec A i, phaseFst q₁ - phaseFst q₂⟫| ≤
            ‖matrixRowVec A i‖ * ‖q₁ - q₂‖ := by
          rw [abs_mul, hψ, one_mul, ← Real.norm_eq_abs]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfl (norm_nonneg _))
        have ht3 : |∑ j : Fin r, aBar i j * ((Finset.univ.sup' Finset.univ_nonempty
              fun q : Fin (k j) ↦ f i j q (phaseFst q₁) * ψ) -
            Finset.univ.sup' Finset.univ_nonempty
              fun q : Fin (k j) ↦ f i j q (phaseFst q₂) * ψ)| ≤
            (∑ j : Fin r, |aBar i j| *
              Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ Cf i j q) * ‖q₁ - q₂‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left
            ((abs_sup'_sub_sup'_le Finset.univ_nonempty _ _).trans ?_) (abs_nonneg _)
          rw [Finset.sup'_le_iff]; intro q _
          have hmul : |f i j q (phaseFst q₁) * ψ - f i j q (phaseFst q₂) * ψ| =
              |f i j q (phaseFst q₁) - f i j q (phaseFst q₂)| := by
            rw [← sub_mul, abs_mul, hψ, mul_one]
          rw [hmul]; exact (hCf i j q _ (hfst_ball q₁ hq₁) _ (hfst_ball q₂ hq₂)).trans
            (mul_le_mul (Finset.le_sup' (fun r ↦ Cf i j r) (Finset.mem_univ q)) hfl
              (norm_nonneg _) ((hCf0 i j q).trans (Finset.le_sup' (fun r ↦ Cf i j r)
                (Finset.mem_univ q))))
        have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦
          (abs_sub (a - b) c).trans (add_le_add (abs_sub a b) le_rfl)
        exact (htri _ _ _).trans (by dsimp [Lc]; linarith)
    have hh_lip : ∀ q₁ ∈ closedBall (0 : PhasePair n) R, ∀ q₂ ∈ closedBall (0 : PhasePair n) R,
        |hGeneralCoord A k aBar f i (phaseFst q₁) (phaseSnd q₁) -
          hGeneralCoord A k aBar f i (phaseFst q₂) (phaseSnd q₂)| ≤ Lc i * ‖q₁ - q₂‖ :=
      fun q₁ hq₁ q₂ hq₂ ↦ by
        rw [hGeneralCoord_def, hGeneralCoord_def]
        refine (abs_max_sub_max_le _ _ _ _).trans (max_le (by
          rw [sub_self, abs_zero]; exact mul_nonneg (hLc0 i) (norm_nonneg _))
          ((abs_max_sub_max_le _ _ _ _).trans (max_le (hell_lip q₁ hq₁ q₂ hq₂ 1 (by norm_num))
            (hell_lip q₁ hq₁ q₂ hq₂ (-1) (by norm_num)))))
    have hbd : ∀ q ∈ closedBall (0 : PhasePair n) R,
        |hGeneralCoord A k aBar f i (phaseFst q) (phaseSnd q)| ≤ Mh i := fun q hq ↦ by
      have h0 := hh_lip q hq 0 (mem_closedBall_self hR)
      simp only [phaseFst_zero, phaseSnd_zero, sub_zero] at h0
      have htri := (abs_sub_abs_le_abs_sub (hGeneralCoord A k aBar f i (phaseFst q) (phaseSnd q))
        (hGeneralCoord A k aBar f i 0 0)).trans h0
      have hqR : ‖q‖ ≤ R := mem_closedBall_zero_iff.mp hq
      calc |hGeneralCoord A k aBar f i (phaseFst q) (phaseSnd q)|
          ≤ |hGeneralCoord A k aBar f i 0 0| + Lc i * ‖q‖ := by linarith
        _ ≤ Mh i := add_le_add le_rfl (mul_le_mul_of_nonneg_left hqR (hLc0 i))
    have hdiff : |2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) ^ 2 -
        2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂) ^ 2| =
        2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| *
        |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) -
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), sq_sub_sq, abs_mul]; ring
    rw [hdiff]
    have hhalf : 2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
        hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ Mh i := by
      calc 2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
            hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)|
          ≤ 2⁻¹ * (|hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁)| +
            |hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
        _ ≤ 2⁻¹ * (Mh i + Mh i) :=
            mul_le_mul_of_nonneg_left (add_le_add (hbd p₁ hp₁) (hbd p₂ hp₂)) (by norm_num)
        _ = Mh i := by ring
    exact (mul_le_mul hhalf (hh_lip p₁ hp₁ p₂ hp₂) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (mul_nonneg (hLc0 i) hR))).trans_eq (by ring)
  have hphi := hasRightDirDerivAt_integral_lip hT hQ_cont hQ_lip hx hz g
    (v := fun t ↦ ∑ i : Fin n, rightDirDeriv (fun p : PhasePair n ↦
        2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
      (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t)))
    fun t _ ↦ by
      have heq : Q = fun p : PhasePair n ↦
          ∑ i : Fin n, 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2 := by
        ext p; simp [Q, hGeneralVec_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      rw [heq]; refine hasRightDirDerivAt_finset_sum_loc Finset.univ fun i _ ↦ ?_
      have hsup := hasSuperdiffAt_half_hGeneralCoord_sq A k (ha i)
        (fun j p ↦ (hf i j p).differentiable one_ne_zero (x t)) (z := z t)
      rw [hasSuperdiffAt_def] at hsup
      obtain ⟨_, hd, _⟩ := hsup.2.2.2 (mkPhasePair (g.fst t) (g.snd t))
      exact hd.rightDirDeriv_eq ▸ hd
  have hphi' : HasRightDirDerivAt (fun u : PiecewisePairSpace n T ↦
      phiGeneral T A k aBar f (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t)) 0 g
      (∫ t in (0 : ℝ)..T, ∑ i : Fin n, rightDirDeriv (fun p : PhasePair n ↦
        2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
        (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t))) := by
    rw [hasRightDirDerivAt_def] at hphi ⊢
    refine hphi.congr fun α ↦ ?_
    simp only [phiGeneral_def, Q, phaseFst_mkPhasePair, phaseSnd_mkPhasePair]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsm := ((hasRightDirDerivAt_chi_piecewise hT x₀ J xT hz g).add
    (hasRightDirDerivAt_omega_piecewise hT hs hx g)).add
    (hasRightDirDerivAt_upsilon_piecewise hT x₀ hx hz g)
  have heq_sm : (∫ t in (0 : ℝ)..T, (⟪phaseFst (chiGradCurve T x₀ J xT z t), g.fst t⟫ +
        ⟪phaseSnd (chiGradCurve T x₀ J xT z t), g.snd t⟫)) +
      (∫ t in (0 : ℝ)..T, (⟪phaseFst (omegaGradCurve s x t), g.fst t⟫ +
        ⟪phaseSnd (omegaGradCurve s x t), g.snd t⟫)) +
      (∫ t in (0 : ℝ)..T, (⟪phaseFst (upsilonGradCurve T x₀ x z t), g.fst t⟫ +
        ⟪phaseSnd (upsilonGradCurve T x₀ x z t), g.snd t⟫)) =
      ∫ t in (0 : ℝ)..T, (⟪phaseFst (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
          upsilonGradCurve T x₀ x z t), g.fst t⟫ +
        ⟪phaseSnd (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
          upsilonGradCurve T x₀ x z t), g.snd t⟫) := by
    rw [← intervalIntegral.integral_add (ii_inner_memLp hT (memLp_chiGradCurve T x₀ J xT z) g)
        (ii_inner_memLp hT (memLp_omegaGradCurve hs hx) g),
      ← intervalIntegral.integral_add ((ii_inner_memLp hT (memLp_chiGradCurve T x₀ J xT z) g).add
        (ii_inner_memLp hT (memLp_omegaGradCurve hs hx) g))
        (ii_inner_memLp hT (memLp_upsilonGradCurve x₀ hx hz) g)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    simp only [phaseFst_add, phaseSnd_add, inner_add_left]; ring
  rw [heq_sm] at hsm; simpa only [totalGeneral_def, add_assoc] using hphi'.add hsm

private lemma measurable_argmin_fin {K : ℕ} {P : ℝ → Fin K → Prop}
    {val : ℝ → Fin K → ℝ} (hP_ne : ∀ t, ∃ p, P t p) (hP : ∀ p, MeasurableSet {t | P t p})
    (hval : ∀ p, Measurable fun t ↦ val t p) :
    ∃ sel : ℝ → Fin K, Measurable sel ∧
      (∀ t, P t (sel t)) ∧ (∀ t p, P t p → val t (sel t) ≤ val t p) := by
  classical
  let opt : ℝ → Fin K → Prop := fun t p ↦ P t p ∧ ∀ q : Fin K, P t q → val t p ≤ val t q
  have hex : ∀ t, ∃ m : ℕ, ∃ hm : m < K, opt t ⟨m, hm⟩ := fun t ↦ by
    obtain ⟨p₀, hp₀⟩ := hP_ne t
    obtain ⟨p, hp, hmin⟩ := (Finset.univ.filter (P t)).exists_min_image (val t)
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
    exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, fun q hq ↦
      hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)⟩
  let sel : ℝ → Fin K := fun t ↦ ⟨Nat.find (hex t), (Nat.find_spec (hex t)).1⟩
  have hspec : ∀ t, opt t (sel t) := fun t ↦ (Nat.find_spec (hex t)).2
  have hopt_m : ∀ p : Fin K, MeasurableSet {t | opt t p} := fun p ↦ by
    have hset : {t | opt t p} =
        {t | P t p} ∩ ⋂ q : Fin K, ({t | P t q}ᶜ ∪ {t | val t p ≤ val t q}) := by
      ext t; simp only [opt, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun q ↦ imp_iff_not_or.mp (h2 q)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun q ↦ imp_iff_not_or.mpr (h2 q)⟩⟩
    rw [hset]; exact (hP p).inter (MeasurableSet.iInter fun q ↦
      (hP q).compl.union (measurableSet_le (hval p) (hval q)))
  have hmeas : Measurable sel := fun s _ ↦ by
    have heq : sel ⁻¹' s = ⋃ p ∈ s.toFinite.toFinset, {t | sel t = p} := by ext t; simp
    rw [heq]; refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
    have hset : {t | sel t = p} =
        {t | opt t p} ∩ ⋂ q ∈ Finset.univ.filter (· < p), {t | opt t q}ᶜ := by
      ext t; constructor
      · rintro rfl; refine ⟨hspec t, ?_⟩
        simp only [mem_iInter, mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        intro q hqp hq; exact Nat.find_min (hex t) (m := q.1) hqp ⟨q.2, hq⟩
      · rintro ⟨hp, hnot⟩
        simp only [mem_iInter, mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        refine Fin.ext (le_antisymm (Nat.find_le ⟨p.2, hp⟩) ?_)
        by_contra hlt; exact hnot (sel t) (not_le.mp hlt) (hspec t)
    rw [hset]; exact (hopt_m p).inter (Finset.measurableSet_biInter _ fun q _ ↦ (hopt_m q).compl)
  exact ⟨sel, hmeas, fun t ↦ (hspec t).1, fun t p hp ↦ (hspec t).2 p hp⟩

/-- Exact measurable tangent surrogate $\hat I_{\psi, \lambda} \in \mathcal{I}^*$ at $(x, z)$
along any direction $g \in P_n[0, T] \times P_n[0, T]$ (`template.tex:981–990`). -/
theorem exists_convBranchSurrogate_tangent_dirDeriv {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) (g : PiecewisePairSpace n T) :
    ∃ (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ),
      IsBranchSignCurve n ψ ∧ IsSimplexBranchWeights k lam ∧
      convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s x z =
        totalGeneral T A k aBar f x₀ J xT s x z ∧
      HasRightDirDerivAt (fun u : PiecewisePairSpace n T ↦
          totalGeneral T A k aBar f x₀ J xT s (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
        0 g ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z, g.l2Map⟫ := by
  classical
  let xm := hx.aestronglyMeasurable.mk x
  let zm := hz.aestronglyMeasurable.mk z
  let gm1 := g.isPiecewiseContinuousOn_fst.aestronglyMeasurable.mk g.fst
  have hxm_m : Measurable xm := hx.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hzm_m : Measurable zm := hz.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm1_m : Measurable gm1 :=
    g.isPiecewiseContinuousOn_fst.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hp_m : Measurable fun t ↦ mkPhasePair (xm t) (zm t) :=
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hxm_m.prodMk hzm_m)
  let ψ : Fin n → ℝ → ℝ := fun i t ↦ activePsiGeneral A k aBar f i (xm t) (zm t)
  have hψ_m : ∀ i : Fin n, Measurable (ψ i) := fun i ↦ by
    have h1 := (cont_ellGeneral A k aBar (fun i j p ↦ (hf i j p).continuous) i 1).measurable.comp
      hp_m
    have hfun : ψ i = fun t ↦ if 0 < ellGeneral A k aBar f i 1 (xm t) (zm t) then (1 : ℝ) else -1 :=
      by ext t; simp [ψ, activePsiGeneral_def]
    rw [hfun]; exact Measurable.ite (measurableSet_lt measurable_const h1) measurable_const
      measurable_const
  have hψ : IsBranchSignCurve n ψ := (isBranchSignCurve_def n ψ).mpr fun i ↦ ⟨hψ_m i, fun t ↦ by
    dsimp [ψ]; rw [activePsiGeneral_def]; split_ifs <;> [left; right] <;> rfl⟩
  have hh_m : ∀ i : Fin n, Measurable fun t ↦ hGeneralCoord A k aBar f i (xm t) (zm t) := fun i ↦ by
    have h1 := cont_ellGeneral A k aBar (fun i j p ↦ (hf i j p).continuous) i 1
    have hm1 := cont_ellGeneral A k aBar (fun i j p ↦ (hf i j p).continuous) i (-1)
    have hfun : (fun t ↦ hGeneralCoord A k aBar f i (xm t) (zm t)) = fun t ↦
        max 0 (max (ellGeneral A k aBar f i 1 (phaseFst (mkPhasePair (xm t) (zm t)))
            (phaseSnd (mkPhasePair (xm t) (zm t))))
          (ellGeneral A k aBar f i (-1) (phaseFst (mkPhasePair (xm t) (zm t)))
            (phaseSnd (mkPhasePair (xm t) (zm t))))) := by
      ext t; simp [hGeneralCoord_def]
    rw [hfun]; exact (continuous_const.max (h1.max hm1)).measurable.comp hp_m
  have h_best : ∀ (i : Fin n) (j : Fin r), ∃ pBest : ℝ → Fin (k j), Measurable pBest ∧
      (∀ t, pBest t ∈ activeMaxBranchSet f i j (ψ i t) (xm t)) ∧
      (∀ t p, p ∈ activeMaxBranchSet f i j (ψ i t) (xm t) →
        ⟪(-aBar i j * ψ i t) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
            (fderiv ℝ (f i j (pBest t)) (xm t)), gm1 t⟫ ≤
          ⟪(-aBar i j * ψ i t) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
            (fderiv ℝ (f i j p) (xm t)), gm1 t⟫) := fun i j ↦ by
    refine measurable_argmin_fin (fun t ↦ activeMaxBranchSet_nonempty f i j _ _) (fun p ↦ ?_)
      fun p ↦ (continuous_inner : Continuous fun pq : PhaseVec n × PhaseVec n ↦ ⟪pq.1, pq.2⟫
        ).measurable.comp (((measurable_const.mul (hψ_m i)).smul
          ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.measurable.comp
            (((hf i j p).continuous_fderiv one_ne_zero).measurable.comp hxm_m))).prodMk hgm1_m)
    have hlhs : Measurable fun t ↦ f i j p (xm t) * ψ i t :=
      ((hf i j p).continuous.measurable.comp hxm_m).mul (hψ_m i)
    have hrhs : Measurable fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        fun q : Fin (k j) ↦ f i j q (xm t) * ψ i t := by
      have heq : (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (xm t) * ψ i t) =
          Finset.univ.sup' Finset.univ_nonempty fun q t ↦ f i j q (xm t) * ψ i t := by
        ext t; simp [Finset.sup'_apply]
      rw [heq]; exact Finset.measurable_sup' Finset.univ_nonempty fun q _ ↦
        ((hf i j q).continuous.measurable.comp hxm_m).mul (hψ_m i)
    have hset : {t | p ∈ activeMaxBranchSet f i j (ψ i t) (xm t)} =
        (fun t ↦ f i j p (xm t) * ψ i t - Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (xm t) * ψ i t) ⁻¹' {0} := by
      ext t; simp [mem_activeMaxBranchSet_iff, sub_eq_zero]
    rw [hset]; exact (measurableSet_singleton 0).preimage (hlhs.sub hrhs)
  choose pBest hpBest_m hpBest_mem hpBest_min using h_best
  have h_ext : ∀ (i : Fin n) (j : Fin r), ∃ pMin pMax : ℝ → Fin (k j),
      Measurable pMin ∧ Measurable pMax ∧ (∀ t p, f i j (pMin t) (xm t) ≤ f i j p (xm t)) ∧
      (∀ t p, f i j p (xm t) ≤ f i j (pMax t) (xm t)) := fun i j ↦ by
    obtain ⟨pMin, h1, _, h3⟩ := measurable_argmin_fin (K := k j) (P := fun _ _ ↦ True)
      (val := fun t p ↦ f i j p (xm t)) (fun _ ↦ ⟨0, trivial⟩) (fun _ ↦ MeasurableSet.univ)
      fun p ↦ (hf i j p).continuous.measurable.comp hxm_m
    obtain ⟨pMax, h2, _, h4⟩ := measurable_argmin_fin (K := k j) (P := fun _ _ ↦ True)
      (val := fun t p ↦ -f i j p (xm t)) (fun _ ↦ ⟨0, trivial⟩) (fun _ ↦ MeasurableSet.univ)
      fun p ↦ ((hf i j p).continuous.measurable.comp hxm_m).neg
    exact ⟨pMin, pMax, h1, h2, fun t p ↦ h3 t p trivial, fun t p ↦ by linarith [h4 t p trivial]⟩
  choose pMin pMax hpMin_m hpMax_m hpMin_le hpMax_le using h_ext
  let L_val : Fin n → ℝ → ℝ := fun i t ↦ ∑ j : Fin r, aBar i j * f i j (pMin i j t) (xm t)
  let U_val : Fin n → ℝ → ℝ := fun i t ↦ ∑ j : Fin r, aBar i j * f i j (pMax i j t) (xm t)
  let d_val : Fin n → ℝ → ℝ := fun i t ↦ zm t i - matrixRowDot A i (xm t)
  let θ : Fin n → ℝ → ℝ := fun i t ↦ max 0 (min 1 (if U_val i t ≤ L_val i t then 0
    else (d_val i t - L_val i t) / (U_val i t - L_val i t)))
  let lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ := fun i j p t ↦
    if 0 < hGeneralCoord A k aBar f i (xm t) (zm t) then (if pBest i j t = p then 1 else 0)
    else (1 - θ i t) * (if pMin i j t = p then 1 else 0) +
      θ i t * (if pMax i j t = p then 1 else 0)
  have hθ_m : ∀ i : Fin n, Measurable (θ i) := fun i ↦ by
    have hm_sel : ∀ sel : (j : Fin r) → ℝ → Fin (k j), (∀ j, Measurable (sel j)) →
        Measurable fun t ↦ ∑ j : Fin r, aBar i j * f i j (sel j t) (xm t) := fun sel hs_m ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (by
        have hfn : (fun t ↦ f i j (sel j t) (xm t)) = fun t ↦ ∑ p : Fin (k j),
            if sel j t = p then f i j p (xm t) else 0 := funext fun t ↦ by simp
        rw [hfn]; exact Finset.measurable_sum Finset.univ fun p _ ↦
          Measurable.ite ((measurableSet_singleton p).preimage (hs_m j))
            ((hf i j p).continuous.measurable.comp hxm_m) measurable_const)
    have hLm := hm_sel (pMin i) (hpMin_m i)
    have hUm := hm_sel (pMax i) (hpMax_m i)
    have hdm : Measurable (d_val i) :=
      ((EuclideanSpace.proj i).continuous.measurable.comp hzm_m).sub (by
        have heq : (fun t ↦ matrixRowDot A i (xm t)) = fun t ↦ ⟪matrixRowVec A i, xm t⟫ := by
          ext t; rw [inner_matrixRowVec]
        rw [heq]; exact (continuous_const.inner continuous_id).measurable.comp hxm_m)
    exact measurable_const.max (measurable_const.min (Measurable.ite (measurableSet_le hUm hLm)
      measurable_const ((hdm.sub hLm).div (hUm.sub hLm))))
  have hlam : IsSimplexBranchWeights k lam := by
    rw [isSimplexBranchWeights_def]
    refine ⟨fun i j p ↦ ?_, fun i j p t ↦ ?_, fun i j t ↦ ?_⟩
    · refine Measurable.ite (measurableSet_lt measurable_const (hh_m i))
        (Measurable.ite ((measurableSet_singleton p).preimage (hpBest_m i j))
          measurable_const measurable_const)
        (((measurable_const.sub (hθ_m i)).mul (Measurable.ite
          ((measurableSet_singleton p).preimage (hpMin_m i j))
          measurable_const measurable_const)).add
          ((hθ_m i).mul (Measurable.ite
            ((measurableSet_singleton p).preimage (hpMax_m i j))
            measurable_const measurable_const)))
    · dsimp only [lam]
      by_cases hpos : 0 < hGeneralCoord A k aBar f i (xm t) (zm t)
      · simp only [hpos, ↓reduceIte]; positivity
      · simp only [hpos, ↓reduceIte]
        have h0 : 0 ≤ θ i t := le_max_left 0 _
        have h1 : θ i t ≤ 1 := max_le zero_le_one (min_le_left 1 _)
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by positivity))
          (mul_nonneg h0 (by positivity))
    · dsimp only [lam]; split_ifs with hpos
      · simp
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hpt : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ i : Fin n,
      convBranchEll A aBar f ψ lam i t (x t) (z t) = hGeneralCoord A k aBar f i (x t) (z t) ∧
      convBranchEll A aBar f ψ lam i t (x t) (z t) * (⟪phaseFst (mkPhasePair (-(ψ i t •
          matrixRowVec A i) + ∑ j : Fin r, ∑ p : Fin (k j), (-aBar i j * ψ i t * lam i j p t) •
            (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)))
          (ψ i t • phaseBasis i)), g.fst t⟫ +
        ⟪phaseSnd (mkPhasePair (-(ψ i t • matrixRowVec A i) + ∑ j : Fin r, ∑ p : Fin (k j),
            (-aBar i j * ψ i t * lam i j p t) •
              (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)))
            (ψ i t • phaseBasis i)), g.snd t⟫) =
        rightDirDeriv (fun p : PhasePair n ↦ 2⁻¹ * hGeneralCoord A k aBar f i
            (phaseFst p) (phaseSnd p) ^ 2)
          (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t)) := by
    filter_upwards [hx.aestronglyMeasurable.ae_eq_mk, hz.aestronglyMeasurable.ae_eq_mk,
      g.isPiecewiseContinuousOn_fst.aestronglyMeasurable.ae_eq_mk] with t hxe hze hge
    change x t = xm t at hxe; change z t = zm t at hze; change g.fst t = gm1 t at hge
    intro i
    have hrdd := rightDirDeriv_half_hGeneralCoord_sq A k (ha i)
      (fun j p ↦ (hf i j p).differentiable one_ne_zero (x t)) (z := z t)
      (mkPhasePair (g.fst t) (g.snd t))
    dsimp only at hrdd
    by_cases hpos : 0 < hGeneralCoord A k aBar f i (x t) (z t)
    · have hpos_m : 0 < hGeneralCoord A k aBar f i (xm t) (zm t) := hxe ▸ hze ▸ hpos
      have hψ_eq : ψ i t = activePsiGeneral A k aBar f i (x t) (z t) := by
        dsimp only [ψ]; rw [← hxe, ← hze]
      have hmem : ψ i t ∈ ({activePsiGeneral A k aBar f i (x t) (z t)} : Set ℝ) := by simp [hψ_eq]
      rw [← unique_argmax_ellGeneral_of_pos A k f (ha i) hpos] at hmem
      have hlam_eq : ∀ j p, lam i j p t = if pBest i j t = p then 1 else 0 := fun j p ↦ by
        simp only [lam, hpos_m, ↓reduceIte]
      have hell_eq : convBranchEll A aBar f ψ lam i t (x t) (z t) =
          hGeneralCoord A k aBar f i (x t) (z t) := by
        rw [← hmem.2, convBranchEll_def, ellGeneral_def, generalSupportCoord_def]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ congrArg (aBar i j * ·) ?_
        have hact := mem_activeMaxBranchSet_iff.mp (hxe ▸ hpBest_mem i j t)
        simp only [hlam_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, hact]
      refine ⟨hell_eq, ?_⟩
      rw [hell_eq, hrdd, ← hψ_eq]
      simp only [phaseFst_mkPhasePair, phaseSnd_mkPhasePair, inner_add_left, inner_neg_left,
        inner_phaseBasis_left, real_inner_smul_left, sum_inner, hlam_eq]
      congr 1
      have hsum_j : (∑ j : Fin r, ∑ p : Fin (k j), (-aBar i j * ψ i t *
          (if pBest i j t = p then (1 : ℝ) else 0)) * ⟪(InnerProductSpace.toDual ℝ
            (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)), g.fst t⟫) =
          ∑ j : Fin r, sInf ((fun p : Fin (k j) ↦ (-aBar i j * ψ i t) *
            ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)),
              g.fst t⟫) '' activeMaxBranchSet f i j (ψ i t) (x t)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hs_eq : (∑ p : Fin (k j), (-aBar i j * ψ i t *
              (if pBest i j t = p then (1 : ℝ) else 0)) *
              ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)),
                g.fst t⟫) =
              (-aBar i j * ψ i t) * ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                (fderiv ℝ (f i j (pBest i j t)) (x t)), g.fst t⟫ := by
            simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]; ring
          rw [hs_eq]
          have hleast : IsLeast ((fun p : Fin (k j) ↦ (-aBar i j * ψ i t) *
              ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)),
                g.fst t⟫) '' activeMaxBranchSet f i j (ψ i t) (x t))
              ((-aBar i j * ψ i t) * ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                (fderiv ℝ (f i j (pBest i j t)) (x t)), g.fst t⟫) := by
            refine ⟨⟨pBest i j t, hxe ▸ hpBest_mem i j t, rfl⟩, ?_⟩
            rintro _ ⟨p, hp, rfl⟩
            have hm := hxe ▸ hge ▸ hpBest_min i j t p (hxe ▸ hp)
            simp only [real_inner_smul_left] at hm; exact hm
          exact hleast.csInf_eq.symm
      rw [hsum_j]; ring
    · have hx0 : hGeneralCoord A k aBar f i (x t) (z t) = 0 :=
        le_antisymm (not_lt.mp hpos) (by rw [hGeneralCoord_def]; exact le_max_left 0 _)
      have hnot : ¬ 0 < hGeneralCoord A k aBar f i (xm t) (zm t) := hxe ▸ hze ▸ hpos
      have hLU : L_val i t ≤ U_val i t := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hpMin_le i j t (pMax i j t)) (ha i j)
      have hx0' : max 0 (max (ellGeneral A k aBar f i 1 (x t) (z t))
          (ellGeneral A k aBar f i (-1) (x t) (z t))) ≤ 0 := by
        rw [← hGeneralCoord_def]; exact hx0.le
      have h1_le : ellGeneral A k aBar f i 1 (x t) (z t) ≤ 0 :=
        (le_max_left _ _).trans ((le_max_right 0 _).trans hx0')
      have hm1_le : ellGeneral A k aBar f i (-1) (x t) (z t) ≤ 0 :=
        (le_max_right _ _).trans ((le_max_right 0 _).trans hx0')
      have hdU : d_val i t ≤ U_val i t := by
        have hsup : ∀ j : Fin r, (Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
            f i j q (xm t) * 1) = f i j (pMax i j t) (xm t) := fun j ↦ le_antisymm
          (Finset.sup'_le _ _ fun q _ ↦ by simpa using hpMax_le i j t q)
          (le_trans (by simp) (Finset.le_sup' (fun q : Fin (k j) ↦ f i j q (xm t) * 1)
            (Finset.mem_univ (pMax i j t))))
        rw [ellGeneral_def, generalSupportCoord_def, hxe, hze] at h1_le
        dsimp only [d_val, U_val]; simp_rw [hsup] at h1_le; linarith
      have hLd : L_val i t ≤ d_val i t := by
        have hsup : ∀ j : Fin r, (Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
            f i j q (xm t) * (-1)) = -f i j (pMin i j t) (xm t) := fun j ↦ le_antisymm
          (Finset.sup'_le _ _ fun q _ ↦ by linarith [hpMin_le i j t q])
          (le_trans (by simp) (Finset.le_sup' (fun q : Fin (k j) ↦ f i j q (xm t) * (-1))
            (Finset.mem_univ (pMin i j t))))
        rw [ellGeneral_def, generalSupportCoord_def, hxe, hze] at hm1_le
        simp_rw [hsup] at hm1_le
        simp only [mul_neg, Finset.sum_neg_distrib] at hm1_le
        dsimp only [d_val, L_val]; linarith
      have hell0 : convBranchEll A aBar f ψ lam i t (x t) (z t) = 0 := by
        rw [convBranchEll_def, hxe, hze]
        have hsum_lam : (∑ j : Fin r, aBar i j * ∑ p : Fin (k j),
            lam i j p t * f i j p (xm t) * ψ i t) =
            ψ i t * ((1 - θ i t) * L_val i t + θ i t * U_val i t) := by
          have h1 : ∀ j : Fin r, (∑ p : Fin (k j), lam i j p t * f i j p (xm t) * ψ i t) =
              ψ i t * ((1 - θ i t) * f i j (pMin i j t) (xm t) +
                θ i t * f i j (pMax i j t) (xm t)) := fun j ↦ by
            have hadd : ∀ p : Fin (k j), lam i j p t * f i j p (xm t) * ψ i t =
                ψ i t * ((1 - θ i t) * (if pMin i j t = p then f i j p (xm t) else 0) +
                  θ i t * (if pMax i j t = p then f i j p (xm t) else 0)) := fun p ↦ by
              dsimp only [lam]; simp only [hnot, ↓reduceIte]; split_ifs <;> ring
            simp only [hadd, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
          simp_rw [h1]; dsimp only [L_val, U_val]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hlin : (1 - θ i t) * L_val i t + θ i t * U_val i t = d_val i t := by
          dsimp only [θ]; split_ifs with hle
          · have heq : L_val i t = U_val i t := le_antisymm hLU hle
            have hd_eq : d_val i t = L_val i t := le_antisymm (hdU.trans_eq heq.symm) hLd
            rw [← heq, hd_eq]; ring
          · have hlt : L_val i t < U_val i t := lt_of_not_ge hle
            have h01 : (d_val i t - L_val i t) / (U_val i t - L_val i t) ∈ Icc 0 1 :=
              ⟨div_nonneg (sub_nonneg.mpr hLd) (sub_pos.mpr hlt).le,
               (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
            rw [min_eq_right h01.2, max_eq_right h01.1]; field_simp [(sub_pos.mpr hlt).ne']; ring
        rw [hsum_lam, hlin]; dsimp only [d_val]; ring
      rw [hrdd, hell0, hx0]; simp
  refine ⟨ψ, lam, hψ, hlam, ?_, ?_⟩
  · rw [convBranchSurrogateTotal_def, totalGeneral_def, convBranchSurrogatePhi_def, phiGeneral_def]
    congr 3; congr 1
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hpt] with t ht
    simp only [EuclideanSpace.norm_sq_eq, hGeneralVec_apply, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(ht i).1]
  · have hrdd := hasRightDirDerivAt_totalGeneral_piecewise hT A k aBar ha hf x₀ J xT hs hx hz g
    have hmem := memLp_convBranchSurrogateGradCurve A k aBar hf hψ hlam x₀ J xT hs hx hz
    have hgrad_eq : convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z = hmem.toLp _ :=
      convBranchSurrogateGrad_eq_toLp A aBar x₀ J xT s hmem
    rw [hgrad_eq, inner_toLp_l2Map hT hmem g]
    have hpo : IntervalIntegrable (fun t ↦
        ⟪phaseFst (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
            upsilonGradCurve T x₀ x z t), g.fst t⟫ +
          ⟪phaseSnd (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
            upsilonGradCurve T x₀ x z t), g.snd t⟫) volume 0 T :=
      ii_inner_memLp hT (((memLp_chiGradCurve T x₀ J xT z).add
        (memLp_omegaGradCurve hs hx)).add (memLp_upsilonGradCurve x₀ hx hz)) g
    have hphi_i : (∫ t in (0 : ℝ)..T, (⟪phaseFst (convBranchPhiGradCurve A aBar f ψ lam x z t),
          g.fst t⟫ + ⟪phaseSnd (convBranchPhiGradCurve A aBar f ψ lam x z t), g.snd t⟫)) =
        ∫ t in (0 : ℝ)..T, ∑ i : Fin n, rightDirDeriv (fun p : PhasePair n ↦
            2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
          (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t)) := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hpt] with t ht
      rw [convBranchPhiGradCurve_def, phaseFst_sum, phaseSnd_sum, sum_inner, sum_inner,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [phaseFst_smul, phaseSnd_smul, real_inner_smul_left]
      rw [← mul_add, (ht i).2]
    have htot_eq : (∫ t in (0 : ℝ)..T, (⟪phaseFst (convBranchSurrogateGradCurve T A aBar f ψ lam
        x₀ J xT s x z t), g.fst t⟫ + ⟪phaseSnd (convBranchSurrogateGradCurve T A aBar f ψ lam
        x₀ J xT s x z t), g.snd t⟫)) =
        (∫ t in (0 : ℝ)..T, ∑ i : Fin n, rightDirDeriv (fun p : PhasePair n ↦
            2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
          (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t))) +
        ∫ t in (0 : ℝ)..T, (⟪phaseFst (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
            upsilonGradCurve T x₀ x z t), g.fst t⟫ +
          ⟪phaseSnd (chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
            upsilonGradCurve T x₀ x z t), g.snd t⟫) := by
      rw [← hphi_i, ← intervalIntegral.integral_add
        (ii_inner_memLp hT (memLp_convBranchPhiGradCurve A k aBar hf hψ hlam hx hz) g) hpo]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
      simp only [convBranchSurrogateGradCurve_def, phaseFst_add, phaseSnd_add, inner_add_left]; ring
    rw [← htot_eq] at hrdd; exact hrdd

theorem norm_toLp_le_of_ae_bound {E : Type*} [NormedAddCommGroup E] {T M : ℝ}
    (hT : 0 ≤ T) (hM₀ : 0 ≤ M) {w : ℝ → E} (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖w t‖ ≤ M) :
    ‖hw.toLp w‖ ≤ M * Real.sqrt T := by
  rw [Lp.norm_def]
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖(hw.toLp w) t‖ ≤ M := by
    filter_upwards [hw.coeFn_toLp, hb] with t hwt hbt; rw [hwt]; exact hbt
  have hel := eLpNorm_le_of_ae_bound (p := 2) (Lp.memLp (hw.toLp w)).aestronglyMeasurable hae
  have hμ : (volume.restrict (Icc 0 T)) univ = ENNReal.ofReal T := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  rw [hμ] at hel; norm_num at hel
  have hrpow : ENNReal.ofReal T ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt T) := by
    rw [Real.sqrt_eq_rpow]; exact ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)
  rw [hrpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg T)] at hel
  exact (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.sqrt_nonneg T) hM₀) hel).trans_eq
    (mul_comm _ _)

theorem norm_convBranchSurrogateGrad_le {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ψ : Fin n → ℝ → ℝ} {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ},
        IsBranchSignCurve n ψ → IsSimplexBranchWeights k lam →
        ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z‖ ≤ C := by
  obtain ⟨Mx, hMx0, hMx⟩ := hx.exists_norm_le
  obtain ⟨Mz, hMz0, hMz⟩ := hz.exists_norm_le
  obtain ⟨Me, Mv, hMe0, hMv0, hbdd⟩ := convBranch_uniform_bounds A k aBar hf hMx0 hMz0
  let hchi := memLp_chiGradCurve T x₀ J xT z
  let hom := memLp_omegaGradCurve hs hx
  let hup := memLp_upsilonGradCurve x₀ hx hz
  let C₀ := ‖hchi.toLp _‖ + ‖hom.toLp _‖ + ‖hup.toLp _‖
  refine ⟨((n : ℝ) * (Me * Mv)) * Real.sqrt T + C₀, by positivity, fun {ψ lam} hψ hlam ↦ ?_⟩
  have hphi := memLp_convBranchPhiGradCurve A k aBar hf hψ hlam hx hz
  have hmem := memLp_convBranchSurrogateGradCurve A k aBar hf hψ hlam x₀ J xT hs hx hz
  have hgrad_eq : convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z =
      hphi.toLp _ + hchi.toLp _ + hom.toLp _ + hup.toLp _ := by
    rw [convBranchSurrogateGrad_eq_toLp A aBar x₀ J xT s hmem]
    ext1
    filter_upwards [hmem.coeFn_toLp, hphi.coeFn_toLp, hchi.coeFn_toLp, hom.coeFn_toLp,
      hup.coeFn_toLp, Lp.coeFn_add (hphi.toLp _ + hchi.toLp _ + hom.toLp _) (hup.toLp _),
      Lp.coeFn_add (hphi.toLp _ + hchi.toLp _) (hom.toLp _),
      Lp.coeFn_add (hphi.toLp _) (hchi.toLp _)] with t h1 h2 h3 h4 h5 ha1 ha2 ha3
    rw [h1, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, h2, h3, h4, h5,
      convBranchSurrogateGradCurve_def]
  have hphi_le : ‖hphi.toLp (convBranchPhiGradCurve A aBar f ψ lam x z)‖ ≤
      ((n : ℝ) * (Me * Mv)) * Real.sqrt T :=
    norm_toLp_le_of_ae_bound hT (by positivity) hphi
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (hbdd hψ hlam).2 t x z (hMx t ht) (hMz t ht))
  rw [hgrad_eq]
  exact (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hphi_le le_rfl)) le_rfl)) le_rfl))).trans
    (by dsimp only [C₀]; linarith)

/-- Tangent surrogate directional upper bound: if $\hat I_{\psi, \lambda}(x, z) = I(x, z)$,
then $\frac{\partial I(x, z)}{\partial g} \le
\langle \nabla \hat I_{\psi, \lambda}(x, z), g \rangle$
for every direction $g \in P_n[0, T] \times P_n[0, T]$. -/
theorem piecewiseRightDirDeriv_le_convBranchSurrogateGrad {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ} (hlam : IsSimplexBranchWeights k lam)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T)
    (htang : convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s x z =
      totalGeneral T A k aBar f x₀ J xT s x z) (g : PiecewisePairSpace n T) :
    piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g ≤
      ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z, g.l2Map⟫ := by
  let u : PiecewisePairSpace n T := PiecewisePairSpace.mkPair x z hx hz
  have hder := hasDerivAt_convBranchSurrogateTotal_line hT A k aBar hf hψ hlam x₀ J xT hs u g 0
  simp only [zero_smul, add_zero, u, PiecewisePairSpace.fst_mkPair,
    PiecewisePairSpace.snd_mkPair] at hder
  have hsurr : HasRightDirDerivAt (fun v : PiecewisePairSpace n T ↦
      convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s (fun t ↦ x t + v.fst t)
        (fun t ↦ z t + v.snd t)) 0 g
      ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z, g.l2Map⟫ := by
    rw [hasRightDirDerivAt_def]
    have htend : Tendsto (fun α : ℝ ↦ α⁻¹ * (convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s
        (fun t ↦ x t + α • g.fst t) (fun t ↦ z t + α • g.snd t) -
        convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s x z)) (𝓝[>] 0)
        (𝓝 ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z, g.l2Map⟫) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ h ↦ ne_of_gt h)
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α _
      simp [slope, smul_eq_mul]
    simpa only [zero_add, PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero, Pi.zero_apply,
      add_zero, PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul, Pi.smul_apply] using htend
  have hrdd := hasRightDirDerivAt_totalGeneral_piecewise hT A k aBar ha hf x₀ J xT hs hx hz g
  rw [piecewiseRightDirDeriv_def, hrdd.rightDirDeriv_eq]
  refine le_of_tendsto_of_tendsto ((hasRightDirDerivAt_def _ _ _ _).mp hrdd)
    ((hasRightDirDerivAt_def _ _ _ _).mp hsurr) ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hαpos : 0 < α := hα
  simp only [zero_add, PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero, Pi.zero_apply,
    add_zero, PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul, Pi.smul_apply]
  refine mul_le_mul_of_nonneg_left (sub_le_sub (totalGeneral_le_convBranchSurrogateTotal hT A k ha
    hf hψ hlam x₀ J xT s (hx.add (g.isPiecewiseContinuousOn_fst.smul α))
    (hz.add (g.isPiecewiseContinuousOn_snd.smul α))) htang.le) (inv_nonneg.mpr hαpos.le)

private lemma bddBelow_piecewiseRightDirDeriv_sphere {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : PiecewisePairSpace n T, ‖g.l2Map‖ = 1 →
      -C ≤ piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g := by
  obtain ⟨C, hC0, hC⟩ := norm_convBranchSurrogateGrad_le hT A k hf x₀ J xT hs hx hz
  refine ⟨C, hC0, fun g hg ↦ ?_⟩
  obtain ⟨ψ, lam, hψ, hlam, _, hd⟩ :=
    exists_convBranchSurrogate_tangent_dirDeriv hT A k ha hf x₀ J xT hs hx hz g
  rw [piecewiseRightDirDeriv_def, hd.rightDirDeriv_eq]
  have hcs := abs_real_inner_le_norm (convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z)
    g.l2Map
  rw [hg, mul_one, abs_le] at hcs
  linarith [hcs.1, hC hψ hlam]

private lemma functionalRightDirDeriv_eq_piecewise {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) (g : StateControlSpace n T) :
    functionalRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g =
      piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g.toPiecewisePairSpace := by
  have hdir := hasRightDirDerivAt_totalGeneral_piecewise hT A k aBar ha hf x₀ J xT hs hx hz
    g.toPiecewisePairSpace
  have hdir' : HasRightDirDerivAt (fun u : StateControlSpace n T ↦
      totalGeneral T A k aBar f x₀ J xT s (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
      0 g (piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z
        g.toPiecewisePairSpace) := by
    rw [piecewiseRightDirDeriv_def, hdir.rightDirDeriv_eq]
    rw [hasRightDirDerivAt_def] at hdir ⊢
    simpa only [zero_add, StateControlSpace.fst_zero, StateControlSpace.snd_zero, Pi.zero_apply,
      add_zero, StateControlSpace.fst_smul, StateControlSpace.snd_smul, Pi.smul_apply,
      PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero, PiecewisePairSpace.fst_smul,
      PiecewisePairSpace.snd_smul, StateControlSpace.fst_toPiecewisePairSpace,
      StateControlSpace.snd_toPiecewisePairSpace] using hdir
  rw [functionalRightDirDeriv_def, hdir'.rightDirDeriv_eq]

/-- Nonpositivity $\Psi_P(x, z) \le 0$ when $T > 0$ and $n \ge 1$. -/
theorem totalGeneralPiecewiseSteepestSlope_nonpos {n m r : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s x z ≤ 0 := by
  obtain ⟨C, _, hC⟩ := bddBelow_piecewiseRightDirDeriv_sphere hT.le A k ha hf x₀ J xT hs hx hz
  have hbb : BddBelow ((piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
      {g : PiecewisePairSpace n T | ‖g.l2Map‖ = 1}) :=
    ⟨-C, by rintro _ ⟨g, hg, rfl⟩; exact hC g hg⟩
  obtain ⟨g₀, hg₀⟩ := unit_l2Map_piecewisePair_nonempty (n := n) hT
  have hneg : ‖(-g₀).l2Map‖ = 1 := by
    rw [PiecewisePairSpace.l2Map.map_neg, norm_neg]; exact hg₀
  obtain ⟨ψ, lam, hψ, hlam, htang, hd⟩ :=
    exists_convBranchSurrogate_tangent_dirDeriv hT.le A k ha hf x₀ J xT hs hx hz g₀
  have hd_eq : piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g₀ =
      ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z, g₀.l2Map⟫ := by
    rw [piecewiseRightDirDeriv_def, hd.rightDirDeriv_eq]
  have hd_neg := piecewiseRightDirDeriv_le_convBranchSurrogateGrad hT.le A k ha hf hψ hlam x₀ J
    xT hs hx hz htang (-g₀)
  rw [PiecewisePairSpace.l2Map.map_neg, inner_neg_right, ← hd_eq] at hd_neg
  rw [totalGeneralPiecewiseSteepestSlope_def]
  by_cases h0 : piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g₀ ≤ 0
  · exact (csInf_le hbb ⟨g₀, hg₀, rfl⟩).trans h0
  · exact (csInf_le hbb ⟨-g₀, hneg, rfl⟩).trans (by linarith)

/-- Slope monotonicity $\Psi_P(x, z) \le \Psi(x, z)$ from $C_n \times P_n \hookrightarrow
P_n \times P_n$. -/
theorem totalGeneralPiecewiseSteepestSlope_le_totalGeneralSteepestSlope {n m r : ℕ} [NeZero n]
    {T : ℝ} (hT : 0 < T) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T) :
    totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s x z ≤
      totalGeneralSteepestSlope T A k aBar f x₀ J xT s x z := by
  obtain ⟨C, _, hC⟩ := bddBelow_piecewiseRightDirDeriv_sphere hT.le A k ha hf x₀ J xT hs hx hz
  have hbb : BddBelow ((piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
      {g : PiecewisePairSpace n T | ‖g.l2Map‖ = 1}) :=
    ⟨-C, by rintro _ ⟨g, hg, rfl⟩; exact hC g hg⟩
  rw [totalGeneralPiecewiseSteepestSlope_def, totalGeneralSteepestSlope_def]
  refine le_csInf ((unit_sphere_stateControl_nonempty (n := n) hT).image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  have hg' : ‖g.toPiecewisePairSpace.l2Map‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, g.norm_l2Map_toPiecewisePairSpace hT.le] using hg
  rw [functionalRightDirDeriv_eq_piecewise hT.le A k ha hf x₀ J xT hs hx hz g]
  exact csInf_le hbb ⟨g.toPiecewisePairSpace, hg', rfl⟩

/-- Nonpositivity $\Psi(x, z) \le 0$ when $T > 0$ and $n \ge 1$. -/
theorem totalGeneralSteepestSlope_nonpos {n m r : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    totalGeneralSteepestSlope T A k aBar f x₀ J xT s x z ≤ 0 := by
  obtain ⟨C, _, hC⟩ := bddBelow_piecewiseRightDirDeriv_sphere hT.le A k ha hf x₀ J xT hs hx hz
  have hEq := fun g ↦ functionalRightDirDeriv_eq_piecewise hT.le A k ha hf x₀ J xT hs hx hz g
  have hbb : BddBelow ((functionalRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
      Metric.sphere (0 : StateControlSpace n T) 1) := ⟨-C, by
    rintro _ ⟨g, hg, rfl⟩; rw [hEq g]
    exact hC g.toPiecewisePairSpace (by
      simpa [Metric.mem_sphere, dist_zero_right, g.norm_l2Map_toPiecewisePairSpace hT.le] using hg)⟩
  obtain ⟨g₀, hg₀⟩ := unit_sphere_stateControl_nonempty (n := n) hT
  have hneg : -g₀ ∈ Metric.sphere (0 : StateControlSpace n T) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using hg₀
  obtain ⟨ψ, lam, hψ, hlam, htang, hd⟩ :=
    exists_convBranchSurrogate_tangent_dirDeriv hT.le A k ha hf x₀ J xT hs hx hz
      g₀.toPiecewisePairSpace
  have hd_eq : functionalRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g₀ =
      ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z, g₀.toPiecewisePairSpace.l2Map⟫ := by
    rw [hEq g₀, piecewiseRightDirDeriv_def, hd.rightDirDeriv_eq]
  have hd_neg := piecewiseRightDirDeriv_le_convBranchSurrogateGrad hT.le A k ha hf hψ hlam x₀ J
    xT hs hx hz htang (-g₀).toPiecewisePairSpace
  have hmap : (-g₀).toPiecewisePairSpace.l2Map = -g₀.toPiecewisePairSpace.l2Map := by
    rw [StateControlSpace.l2Map_toPiecewisePairSpace hT.le,
      StateControlSpace.l2Map_toPiecewisePairSpace hT.le, map_neg]
  rw [hmap, inner_neg_right, ← hd_eq, ← hEq (-g₀)] at hd_neg
  rw [totalGeneralSteepestSlope_def]
  by_cases h0 : functionalRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z g₀ ≤ 0
  · exact (csInf_le hbb ⟨g₀, hg₀, rfl⟩).trans h0
  · exact (csInf_le hbb ⟨-g₀, hneg, rfl⟩).trans (by linarith)

/-- Necessary optimality condition $\Psi_P(x^*, z^*) = 0$ on $P_n[0, T] \times P_n[0, T]$. -/
theorem totalGeneralPiecewiseSteepestSlope_nonneg_of_isMin {n m r : ℕ} [NeZero n] {T : ℝ}
    (hT : 0 < T) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {xStar zStar : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn xStar 0 T) (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x' z' : ℝ → PhaseVec n, IsPiecewiseContinuousOn x' 0 T →
      IsPiecewiseContinuousOn z' 0 T →
      totalGeneral T A k aBar f x₀ J xT s xStar zStar ≤
        totalGeneral T A k aBar f x₀ J xT s x' z') :
    0 ≤ totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s xStar zStar ∧
      totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s xStar zStar = 0 := by
  have hnn : 0 ≤ totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s xStar zStar := by
    rw [totalGeneralPiecewiseSteepestSlope_def]
    refine le_csInf ((unit_l2Map_piecewisePair_nonempty (n := n) hT).image _) ?_
    rintro _ ⟨g, _, rfl⟩
    have hd := hasRightDirDerivAt_totalGeneral_piecewise hT.le A k aBar ha hf x₀ J xT hs hx hz g
    rw [piecewiseRightDirDeriv_def, hd.rightDirDeriv_eq]
    refine nonneg_of_isMin_of_hasRightDirDerivAt (fun α _ ↦ ?_) hd
    simpa only [zero_add, PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero, Pi.zero_apply,
      add_zero] using hmin _ _
      (by rw [PiecewisePairSpace.fst_smul]; exact hx.add (g.isPiecewiseContinuousOn_fst.smul α))
      (by rw [PiecewisePairSpace.snd_smul]; exact hz.add (g.isPiecewiseContinuousOn_snd.smul α))
  exact ⟨hnn, le_antisymm (totalGeneralPiecewiseSteepestSlope_nonpos hT A k ha hf x₀ J xT hs hx hz)
    hnn⟩

end Papers.arxiv_2305_01781
