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

public import Papers.arxiv_2305_01781.SurrogateTangent

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Functional Steepest Descent Convergence (`arXiv:2305.01781v1`, Section 8)

Functional steepest-descent sequences `IsFunctionalSteepestDescentSeq`, monotone objective descent,
Theorem 8.4 and Remark 8.5 (`template.tex:1007–1009`) stationarity
$\lim_{k \to \infty} \Psi(x_k, z_k) = 0$ via $\Psi_P$, and joint non-vacuity witnesses.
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

private lemma pp_fst_sub {n : ℕ} {T : ℝ} (u v : PiecewisePairSpace n T) :
    (u - v).fst = u.fst - v.fst := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, PiecewisePairSpace.fst_add,
    PiecewisePairSpace.fst_smul, neg_one_smul, sub_eq_add_neg]

private lemma pp_snd_sub {n : ℕ} {T : ℝ} (u v : PiecewisePairSpace n T) :
    (u - v).snd = u.snd - v.snd := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, PiecewisePairSpace.snd_add,
    PiecewisePairSpace.snd_smul, neg_one_smul, sub_eq_add_neg]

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


/-- Functional steepest-descent sequence $\{u_k\}_{k \in \mathbb{N}} \subset P_n[0, T] \times
P_n[0, T]$ (`template.tex:893–900, 964`). -/
def IsFunctionalSteepestDescentSeq {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (u : ℕ → PiecewisePairSpace n T) : Prop :=
  let I := totalGeneral T A k aBar f x₀ J xT s
  let Ψ := totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s
  ∀ j : ℕ, (Ψ (u j).fst (u j).snd = 0 ∧ u (j + 1) = u j) ∨
    (Ψ (u j).fst (u j).snd < 0 ∧ ∃ (αj : ℝ) (gj : PiecewisePairSpace n T),
      0 ≤ αj ∧ ‖gj.l2Map‖ = 1 ∧
      piecewiseRightDirDeriv I (u j).fst (u j).snd gj = Ψ (u j).fst (u j).snd ∧
      u (j + 1) = u j + αj • gj ∧
      ∀ α : ℝ, 0 ≤ α → I (u (j + 1)).fst (u (j + 1)).snd ≤
        I (fun t ↦ (u j).fst t + α • gj.fst t) (fun t ↦ (u j).snd t + α • gj.snd t))

theorem isFunctionalSteepestDescentSeq_def {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (u : ℕ → PiecewisePairSpace n T) :
    IsFunctionalSteepestDescentSeq T A k aBar f x₀ J xT s u =
      (let I := totalGeneral T A k aBar f x₀ J xT s
       let Ψ := totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s
       ∀ j : ℕ, (Ψ (u j).fst (u j).snd = 0 ∧ u (j + 1) = u j) ∨
         (Ψ (u j).fst (u j).snd < 0 ∧ ∃ (αj : ℝ) (gj : PiecewisePairSpace n T),
           0 ≤ αj ∧ ‖gj.l2Map‖ = 1 ∧
           piecewiseRightDirDeriv I (u j).fst (u j).snd gj = Ψ (u j).fst (u j).snd ∧
           u (j + 1) = u j + αj • gj ∧
           ∀ α : ℝ, 0 ≤ α → I (u (j + 1)).fst (u (j + 1)).snd ≤
             I (fun t ↦ (u j).fst t + α • gj.fst t) (fun t ↦ (u j).snd t + α • gj.snd t))) := by
  rfl

/-- Monotone descent $I(u_{k+1}) \le I(u_k)$ along any functional steepest-descent sequence. -/
theorem IsFunctionalSteepestDescentSeq.antitone_obj {n m r : ℕ} {T : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {x₀ : PhaseVec n} {J : Finset (Fin n)} {xT : Fin n → ℝ} {s : PhaseVec n → PhaseVec m}
    {u : ℕ → PiecewisePairSpace n T}
    (hseq : IsFunctionalSteepestDescentSeq T A k aBar f x₀ J xT s u) :
    Antitone (fun j ↦ totalGeneral T A k aBar f x₀ J xT s (u j).fst (u j).snd) :=
  antitone_nat_of_succ_le fun j ↦ by
    rcases (isFunctionalSteepestDescentSeq_def _ _ _ _ _ _ _ _ _ _).mp hseq j with
      ⟨_, huj⟩ | ⟨_, _, _, _, _, _, _, hmin⟩
    · rw [huj]
    · have h0 := hmin 0 le_rfl; simpa only [zero_smul, add_zero] using h0

/-- Theorem 8.4 and Remark 8.5 (`template.tex:1007–1009`) for $\Psi_P$. -/
theorem tendsto_totalGeneralPiecewiseSteepestSlope_zero {n m r : ℕ} [NeZero n] {T : ℝ}
    (hT : 0 < T) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {R' αHat L : ℝ} (hαHat : 0 < αHat)
    (hL : 0 ≤ L) {u : ℕ → PiecewisePairSpace n T} (hu : ∀ j : ℕ, ‖(u j).l2Map‖ ≤ R')
    (hlip : ∀ {ψ : Fin n → ℝ → ℝ} {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ},
      IsBranchSignCurve n ψ → IsSimplexBranchWeights k lam →
      ∀ v₁ v₂ : PiecewisePairSpace n T, ‖v₁.l2Map‖ ≤ R' + αHat → ‖v₂.l2Map‖ ≤ R' + αHat →
        ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₁.fst v₁.snd -
            convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₂.fst v₂.snd‖ ≤
          L * ‖v₁.l2Map - v₂.l2Map‖)
    (hseq : IsFunctionalSteepestDescentSeq T A k aBar f x₀ J xT s u) :
    0 ≤ Filter.liminf (fun j ↦ totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s
        (u j).fst (u j).snd) Filter.atTop ∧
      Filter.Tendsto (fun j ↦ totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s
        (u j).fst (u j).snd) Filter.atTop (𝓝 0) := by
  let I := totalGeneral T A k aBar f x₀ J xT s
  let Ψ := totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s
  let ψs : ℕ → ℝ := fun j ↦ Ψ (u j).fst (u j).snd
  have hR' : 0 ≤ R' := (norm_nonneg _).trans (hu 0)
  obtain ⟨C₀, _, hC₀_bdd⟩ := norm_convBranchSurrogateGrad_le hT.le A k hf x₀ J xT hs
    (0 : PiecewisePairSpace n T).isPiecewiseContinuousOn_fst
    (0 : PiecewisePairSpace n T).isPiecewiseContinuousOn_snd
  have hgrad_bdd : ∀ (j : ℕ) {ψ lam}, IsBranchSignCurve n ψ → IsSimplexBranchWeights k lam →
      ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (u j).fst (u j).snd‖ ≤ L * R' + C₀ := by
    intro j ψ lam hψ hlam
    have hl := hlip hψ hlam (u j) 0 ((hu j).trans (by linarith)) (by simp; linarith)
    rw [PiecewisePairSpace.l2Map.map_zero, sub_zero] at hl
    have h0 : ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (0 : PiecewisePairSpace n T).fst
        (0 : PiecewisePairSpace n T).snd‖ ≤ C₀ := hC₀_bdd hψ hlam
    have htri := (norm_le_norm_sub_add (convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s
      (u j).fst (u j).snd) (convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s
      (0 : PiecewisePairSpace n T).fst (0 : PiecewisePairSpace n T).snd)).trans (add_le_add hl h0)
    exact htri.trans (by linarith [mul_le_mul_of_nonneg_left (hu j) hL])
  have hψ_nonpos : ∀ j : ℕ, ψs j ≤ 0 := fun j ↦ totalGeneralPiecewiseSteepestSlope_nonpos hT A k
    ha hf x₀ J xT hs (u j).isPiecewiseContinuousOn_fst (u j).isPiecewiseContinuousOn_snd
  have hψ_lb : ∀ j : ℕ, -(L * R' + C₀) ≤ ψs j := fun j ↦ by
    dsimp only [ψs, Ψ]; rw [totalGeneralPiecewiseSteepestSlope_def]
    refine le_csInf ((unit_l2Map_piecewisePair_nonempty (n := n) hT).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨ψ, lam, hψ, hlam, _, hd⟩ := exists_convBranchSurrogate_tangent_dirDeriv hT.le A k ha hf
      x₀ J xT hs (u j).isPiecewiseContinuousOn_fst (u j).isPiecewiseContinuousOn_snd g
    rw [piecewiseRightDirDeriv_def, hd.rightDirDeriv_eq]
    have hcs := abs_real_inner_le_norm
      (convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (u j).fst (u j).snd) g.l2Map
    rw [hg, mul_one, abs_le] at hcs; linarith [hcs.1, hgrad_bdd j hψ hlam]
  have hbu : IsBoundedUnder (· ≤ ·) atTop ψs :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hψ_nonpos)⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop ψs := hbu.isCobounded_ge
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop ψs :=
    ⟨-(L * R' + C₀), eventually_map.mpr (Eventually.of_forall hψ_lb)⟩
  have hliminf : 0 ≤ Filter.liminf ψs atTop := by
    by_contra hlt; push Not at hlt
    let b : ℝ := -(Filter.liminf ψs atTop) / 2
    have hb_pos : 0 < b := by linarith [show b = -(Filter.liminf ψs atTop) / 2 from rfl]
    have hfreq : ∃ᶠ j in atTop, ψs j < -b :=
      frequently_lt_of_liminf_lt hcob (by dsimp [b]; linarith)
    let αBar : ℝ := min αHat (b / (L + 1))
    have hαBar_pos : 0 < αBar := lt_min hαHat (div_pos hb_pos (by linarith))
    have hαBar_mem : αBar ∈ Icc 0 αHat := ⟨hαBar_pos.le, min_le_left _ _⟩
    have hαBar_L : αBar * L ≤ b := by
      have h1 : αBar ≤ b / (L + 1) := min_le_right _ _
      calc αBar * L ≤ (b / (L + 1)) * L := mul_le_mul_of_nonneg_right h1 hL
        _ ≤ (b / (L + 1)) * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = b := div_mul_cancel₀ b (by linarith)
    have hstep_dec : ∀ j : ℕ, ψs j < -b → I (u (j + 1)).fst (u (j + 1)).snd ≤
        I (u j).fst (u j).snd - αBar * b / 2 := fun j hj_lt ↦ by
      rcases (isFunctionalSteepestDescentSeq_def _ _ _ _ _ _ _ _ _ _).mp hseq j with
        ⟨hj0, _⟩ | ⟨_, αj, gj, _, hgj_norm, hgj_dir, _, hgj_min⟩
      · exact absurd hj0 (hj_lt.trans (neg_lt_zero.mpr hb_pos)).ne
      obtain ⟨ψ, lam, hψ, hlam, htang, hdir⟩ := exists_convBranchSurrogate_tangent_dirDeriv hT.le
        A k ha hf x₀ J xT hs (u j).isPiecewiseContinuousOn_fst (u j).isPiecewiseContinuousOn_snd gj
      have hgrad_le : ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (u j).fst (u j).snd,
          gj.l2Map⟫ < -b := by
        rw [← hdir.rightDirDeriv_eq, ← piecewiseRightDirDeriv_def I (u j).fst (u j).snd gj]
        linarith [hgj_dir]
      have hquad := convBranchSurrogateTotal_quadratic_upper_bound hT.le A k aBar hf hψ hlam x₀ J
        xT hs (hu j) hgj_norm hαBar_mem (hlip hψ hlam)
      have hmaj := totalGeneral_le_convBranchSurrogateTotal hT.le A k ha hf hψ hlam x₀ J xT s
        ((u j).isPiecewiseContinuousOn_fst.add (gj.isPiecewiseContinuousOn_fst.smul αBar))
        ((u j).isPiecewiseContinuousOn_snd.add (gj.isPiecewiseContinuousOn_snd.smul αBar))
      have hdec := hgj_min αBar hαBar_pos.le
      have hpoly : αBar * ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (u j).fst (u j).snd,
          gj.l2Map⟫ + αBar ^ 2 * L / 2 ≤ -(αBar * b / 2) := by
        have h1 : αBar * ⟪convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s (u j).fst (u j).snd,
            gj.l2Map⟫ ≤ αBar * (-b) := mul_le_mul_of_nonneg_left hgrad_le.le hαBar_pos.le
        nlinarith [sq_nonneg αBar, mul_le_mul_of_nonneg_left hαBar_L hαBar_pos.le]
      change I (u (j + 1)).fst (u (j + 1)).snd ≤ I (u j).fst (u j).snd - αBar * b / 2; linarith
    have hI_bdd : BddBelow (Set.range fun j ↦ I (u j).fst (u j).snd) :=
      ⟨0, by
        rintro _ ⟨j, rfl⟩
        exact totalGeneral_nonneg hT.le A k aBar f x₀ J xT s (u j).fst (u j).snd⟩
    let IStar : ℝ := ⨅ j, I (u j).fst (u j).snd
    have hev_close : ∀ᶠ j in atTop, I (u j).fst (u j).snd < IStar + αBar * b / 2 :=
      (tendsto_atTop_ciInf hseq.antitone_obj hI_bdd).eventually
        (gt_mem_nhds (by linarith [mul_pos hαBar_pos hb_pos]))
    obtain ⟨jBar, hjBar_lt, hjBar_close⟩ := (hfreq.and_eventually hev_close).exists
    linarith [hstep_dec jBar hjBar_lt, ciInf_le hI_bdd (jBar + 1)]
  refine ⟨hliminf, tendsto_order.mpr ⟨fun a ha ↦
    eventually_lt_of_lt_liminf (ha.trans_le hliminf) hbdd_ge,
    fun b hb ↦ Eventually.of_forall fun j ↦ (hψ_nonpos j).trans_lt hb⟩⟩

/-- Remark 8.5 (`template.tex:1007–1009`): $\lim_{k \to \infty} \Psi(x_k, z_k) = 0$. -/
theorem tendsto_totalGeneralSteepestSlope_zero {n m r : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {R' αHat L : ℝ} (hαHat : 0 < αHat) (hL : 0 ≤ L) {u : ℕ → PiecewisePairSpace n T}
    (hu : ∀ j : ℕ, ‖(u j).l2Map‖ ≤ R')
    (hlip : ∀ {ψ : Fin n → ℝ → ℝ} {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ},
      IsBranchSignCurve n ψ → IsSimplexBranchWeights k lam →
      ∀ v₁ v₂ : PiecewisePairSpace n T, ‖v₁.l2Map‖ ≤ R' + αHat → ‖v₂.l2Map‖ ≤ R' + αHat →
        ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₁.fst v₁.snd -
            convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₂.fst v₂.snd‖ ≤
          L * ‖v₁.l2Map - v₂.l2Map‖)
    (hseq : IsFunctionalSteepestDescentSeq T A k aBar f x₀ J xT s u) :
    Filter.Tendsto (fun j ↦ totalGeneralSteepestSlope T A k aBar f x₀ J xT s
      (u j).fst (u j).snd) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_totalGeneralPiecewiseSteepestSlope_zero hT A k ha hf x₀ J xT hs hαHat hL
      hu hlip hseq).2 tendsto_const_nhds
    (fun j ↦ totalGeneralPiecewiseSteepestSlope_le_totalGeneralSteepestSlope hT A k ha hf x₀ J xT
      hs (u j).isPiecewiseContinuousOn_fst (u j).isPiecewiseContinuousOn_snd)
    (fun j ↦ totalGeneralSteepestSlope_nonpos hT A k ha hf x₀ J xT hs
      (u j).isPiecewiseContinuousOn_fst (u j).isPiecewiseContinuousOn_snd)

/-- Theorem 8.4: $\liminf_{k \to \infty} \Psi(x_k, z_k) \ge 0$. -/
theorem liminf_totalGeneralSteepestSlope_ge_zero {n m r : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {R' αHat L : ℝ} (hαHat : 0 < αHat) (hL : 0 ≤ L) {u : ℕ → PiecewisePairSpace n T}
    (hu : ∀ j : ℕ, ‖(u j).l2Map‖ ≤ R')
    (hlip : ∀ {ψ : Fin n → ℝ → ℝ} {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ},
      IsBranchSignCurve n ψ → IsSimplexBranchWeights k lam →
      ∀ v₁ v₂ : PiecewisePairSpace n T, ‖v₁.l2Map‖ ≤ R' + αHat → ‖v₂.l2Map‖ ≤ R' + αHat →
        ‖convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₁.fst v₁.snd -
            convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s v₂.fst v₂.snd‖ ≤
          L * ‖v₁.l2Map - v₂.l2Map‖)
    (hseq : IsFunctionalSteepestDescentSeq T A k aBar f x₀ J xT s u) :
    0 ≤ Filter.liminf (fun j ↦ totalGeneralSteepestSlope T A k aBar f x₀ J xT s
      (u j).fst (u j).snd) Filter.atTop := by
  rw [(tendsto_totalGeneralSteepestSlope_zero hT A k ha hf x₀ J xT hs hαHat hL hu hlip
    hseq).liminf_eq]

private lemma l1_norm_le_l2_pair (d : PiecewisePairSpace 1 1) :
    (∫ t in (0 : ℝ)..1, ‖d.fst t‖ ≤ ‖d.l2Map‖) ∧
      (∫ t in (0 : ℝ)..1, ‖d.snd t‖ ≤ ‖d.l2Map‖) := by
  have hbound : ∀ (w : ℝ → PhaseVec 1), IsPiecewiseContinuousOn w 0 1 →
      (∀ t, ‖w t‖ ≤ ‖mkPhasePair (d.fst t) (d.snd t)‖) →
      ∫ t in (0 : ℝ)..1, ‖w t‖ ≤ ‖d.l2Map‖ := fun w hw hle ↦ by
    let hn : MemLp (fun t ↦ ‖w t‖) 2 (volume.restrict (Icc 0 1)) := hw.memLp_two.norm
    let h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc 0 1)) := memLp_const 1
    have h1_norm : ‖h1.toLp _‖ ≤ 1 := by
      simpa using norm_toLp_le_of_ae_bound zero_le_one zero_le_one h1
        (Eventually.of_forall fun _ ↦ by norm_num)
    have hnw : ‖hn.toLp _‖ ≤ ‖d.l2Map‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp d.l2Map).eLpNorm_ne_top
        (eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable ?_)
      have hl2 : d.l2Map = (memLp_piecewisePair d).toLp _ := d.l2Map_eq_toLp
      filter_upwards [hn.coeFn_toLp, (memLp_piecewisePair d).coeFn_toLp] with t ht1 ht2
      rw [ht1, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      conv_rhs => rw [hl2, ht2]
      exact hle t
    have hin_eq : ⟪hn.toLp _, h1.toLp _⟫ = ∫ t in (0 : ℝ)..1, ‖w t‖ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hn.coeFn_toLp, h1.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2]; simp
    calc ∫ t in (0 : ℝ)..1, ‖w t‖ ≤ |⟪hn.toLp _, h1.toLp _⟫| := by rw [hin_eq]; exact le_abs_self _
      _ ≤ ‖hn.toLp _‖ * ‖h1.toLp _‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖d.l2Map‖ * 1 := mul_le_mul hnw h1_norm (norm_nonneg _) (norm_nonneg _)
      _ = ‖d.l2Map‖ := mul_one _
  exact ⟨hbound d.fst d.isPiecewiseContinuousOn_fst fun t ↦
      norm_phaseFst_le (mkPhasePair (d.fst t) (d.snd t)),
    hbound d.snd d.isPiecewiseContinuousOn_snd fun t ↦
      norm_phaseSnd_le (mkPhasePair (d.fst t) (d.snd t))⟩

private lemma zero_data_surrogate_lip :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let k₁ : Fin 1 → ℕ := fun _ ↦ 1
    let a₀ : Fin 1 → Fin 1 → ℝ := 0
    let f₀ : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → PhaseVec 1 → ℝ := 0
    ∀ {ψ : Fin 1 → ℝ → ℝ} {lam : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → ℝ → ℝ},
      IsBranchSignCurve 1 ψ → IsSimplexBranchWeights k₁ lam →
      ∀ v₁ v₂ : PiecewisePairSpace 1 1,
        ‖convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₁.fst v₁.snd -
            convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₂.fst v₂.snd‖ ≤
          5 * ‖v₁.l2Map - v₂.l2Map‖ := by
  intro A₀ k₁ a₀ f₀ ψ lam hψ hlam v₁ v₂
  have hf₀ : ∀ i j p, ContDiff ℝ 1 (f₀ i j p) := fun _ _ _ ↦ contDiff_const
  have hs_id : ∀ i : Fin 1, ContDiff ℝ 1 (fun y : PhaseVec 1 ↦ id y i) := fun i ↦
    (EuclideanSpace.proj i : PhaseVec 1 →L[ℝ] ℝ).contDiff
  have hψ_sq : ∀ t : ℝ, ψ 0 t * ψ 0 t = 1 := fun t ↦ by
    rcases ((isBranchSignCurve_def 1 ψ).mp hψ 0).2 t with h | h <;> simp [h]
  have hbasis1 : ∀ w : PhaseVec 1, w 0 • phaseBasis 0 = w := fun w ↦ by
    have hp1 := inner_phaseBasis_left (0 : Fin 1) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    simp [PiLp.inner_apply] at hp1; ext i; fin_cases i; simp [hp1]
  have hdual1 : (InnerProductSpace.toDual ℝ (PhaseVec 1)).symm
      (EuclideanSpace.proj 0 : PhaseVec 1 →L[ℝ] ℝ) = phaseBasis 0 := by
    apply ext_inner_right ℝ; intro w; rw [inner_toDual_symm, inner_phaseBasis_left]; rfl
  have hm1 := memLp_convBranchSurrogateGradCurve A₀ k₁ a₀ hf₀ hψ hlam 0 ∅ 0 hs_id
    v₁.isPiecewiseContinuousOn_fst v₁.isPiecewiseContinuousOn_snd
  have hm2 := memLp_convBranchSurrogateGradCurve A₀ k₁ a₀ hf₀ hψ hlam 0 ∅ 0 hs_id
    v₂.isPiecewiseContinuousOn_fst v₂.isPiecewiseContinuousOn_snd
  have hg1 : convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₁.fst v₁.snd = hm1.toLp _ :=
    convBranchSurrogateGrad_eq_toLp A₀ a₀ 0 ∅ 0 id hm1
  have hg2 : convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₂.fst v₂.snd = hm2.toLp _ :=
    convBranchSurrogateGrad_eq_toLp A₀ a₀ 0 ∅ 0 id hm2
  let d := v₁ - v₂
  have hdl2 : d.l2Map = v₁.l2Map - v₂.l2Map := PiecewisePairSpace.l2Map.map_sub v₁ v₂
  let F₁ : ℝ → PhaseVec 1 := fun t ↦ ∫ τ in (0 : ℝ)..t, d.snd τ
  have hF₁_pc : IsPiecewiseContinuousOn F₁ 0 1 :=
    contOn_prim_zero_loc zero_le_one d.isPiecewiseContinuousOn_snd
  let r : ℝ → PhaseVec 1 := fun t ↦ d.fst t - F₁ t
  have hr_pc : IsPiecewiseContinuousOn r 0 1 := d.isPiecewiseContinuousOn_fst.sub hF₁_pc
  let G₂ : ℝ → PhaseVec 1 := fun t ↦ (∫ τ in (0 : ℝ)..t, r τ) - ∫ τ in (0 : ℝ)..1, r τ
  have hG₂_pc : IsPiecewiseContinuousOn G₂ 0 1 :=
    (contOn_prim_zero_loc zero_le_one hr_pc).sub (isPiecewiseContinuousOn_const _ 0 1)
  let p_fst : PiecewisePairSpace 1 1 := PiecewisePairSpace.mkPair d.fst 0
    d.isPiecewiseContinuousOn_fst (isPiecewiseContinuousOn_const 0 0 1)
  let p_rem : PiecewisePairSpace 1 1 := PiecewisePairSpace.mkPair (-F₁) G₂ hF₁_pc.neg hG₂_pc
  have hii_sub : ∀ {w : ℝ → PhaseVec 1}, IsPiecewiseContinuousOn w 0 1 →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable w volume a b :=
    fun hw a ha b hb ↦ by
      rcases le_total a b with hab | hba
      · exact (hw.intervalIntegrable zero_le_one).mono_set
          (by rw [uIcc_of_le zero_le_one, uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2)
      · exact ((hw.intervalIntegrable zero_le_one).mono_set
          (by rw [uIcc_of_le zero_le_one, uIcc_of_le hba]; exact Icc_subset_Icc hb.1 ha.2)).symm
  have hcurve : ∀ t ∈ Icc (0 : ℝ) 1,
      convBranchSurrogateGradCurve 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₁.fst v₁.snd t -
        convBranchSurrogateGradCurve 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₂.fst v₂.snd t =
        mkPhasePair (d.fst t) (d.snd t) + mkPhasePair (p_fst.fst t) (p_fst.snd t) +
          mkPhasePair (p_rem.fst t) (p_rem.snd t) := fun t ht ↦ by
    have hsub_u : ∀ w : ℝ → PhaseVec 1, IsPiecewiseContinuousOn w 0 1 →
        ∀ (v : PiecewisePairSpace 1 1), IsPiecewiseContinuousOn
          (fun τ ↦ v.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v.snd σ) 0 1 := fun _ _ v ↦
      (v.isPiecewiseContinuousOn_fst.sub (isPiecewiseContinuousOn_const 0 0 1)).sub
        (contOn_prim_zero_loc zero_le_one v.isPiecewiseContinuousOn_snd)
    have hphi_v : ∀ v : PiecewisePairSpace 1 1,
        convBranchPhiGradCurve A₀ a₀ f₀ ψ lam v.fst v.snd t =
          mkPhasePair 0 (v.snd t) := fun v ↦ by
      have hdot0 : matrixRowDot A₀ 0 (v.fst t) = 0 := by rw [matrixRowDot_def]; simp [A₀]
      have hvec0 : matrixRowVec A₀ 0 = 0 := by
        apply ext_inner_right ℝ; intro w; rw [inner_matrixRowVec, matrixRowDot_def]; simp [A₀]
      simp only [convBranchPhiGradCurve_def, Fin.sum_univ_one, convBranchEll_def, hdot0, hvec0,
        a₀, f₀, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero,
        smul_zero, neg_zero, zero_add, add_zero]
      apply phasePair_ext
      · simp
      · simp only [phaseSnd_smul, phaseSnd_mkPhasePair, smul_smul]
        rw [mul_assoc, hψ_sq t, mul_one, hbasis1]
    have hom_v : ∀ v : PiecewisePairSpace 1 1,
        omegaGradCurve id v.fst t = mkPhasePair (v.fst t) 0 := fun v ↦ by
      simp only [omegaGradCurve_apply, Fin.sum_univ_one, id_eq]
      have hfder : fderiv ℝ (fun y : PhaseVec 1 ↦ y 0) (v.fst t) =
          (EuclideanSpace.proj 0 : PhaseVec 1 →L[ℝ] ℝ) :=
        (EuclideanSpace.proj 0 : PhaseVec 1 →L[ℝ] ℝ).hasFDerivAt.fderiv
      rw [hfder, hdual1, hbasis1]
    have hF₁_eq : ∀ τ ∈ Icc (0 : ℝ) 1,
        (v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ) -
          (v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ) = r τ := fun τ hτ ↦ by
      have hfn : (fun σ ↦ v₁.snd σ - v₂.snd σ) = d.snd := by ext σ; simp [d, pp_snd_sub]
      have hi := intervalIntegral.integral_sub
        (hii_sub v₁.isPiecewiseContinuousOn_snd 0 ⟨le_rfl, zero_le_one⟩ τ hτ)
        (hii_sub v₂.isPiecewiseContinuousOn_snd 0 ⟨le_rfl, zero_le_one⟩ τ hτ)
      rw [hfn] at hi
      have hfst : v₁.fst τ - v₂.fst τ = d.fst τ := by simp [d, pp_fst_sub]
      have hsub : (v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ) -
          (v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ) =
          (v₁.fst τ - v₂.fst τ) - ((∫ σ in (0 : ℝ)..τ, v₁.snd σ) -
            ∫ σ in (0 : ℝ)..τ, v₂.snd σ) := by abel
      dsimp only [r, F₁]; rw [hsub, ← hi, hfst]
    have hG₂_eq : (-(∫ τ in t..1, v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ)) -
        (-(∫ τ in t..1, v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ)) = G₂ t := by
      have hi1 :=
        hii_sub (hsub_u _ v₁.isPiecewiseContinuousOn_snd v₁) t ht 1 ⟨zero_le_one, le_rfl⟩
      have hi2 :=
        hii_sub (hsub_u _ v₂.isPiecewiseContinuousOn_snd v₂) t ht 1 ⟨zero_le_one, le_rfl⟩
      have hcon : ∫ τ in t..1, ((v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ) -
          (v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ)) = ∫ τ in t..1, r τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ hF₁_eq τ (by
          rw [uIcc_of_le ht.2] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2⟩)
      have hsub_int : -(∫ τ in t..1, r τ) = G₂ t := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hii_sub hr_pc 0 ⟨le_rfl, zero_le_one⟩ t ht)
          (hii_sub hr_pc t ht 1 ⟨zero_le_one, le_rfl⟩)
        dsimp only [G₂]; rw [← hadj]; abel
      calc -(∫ τ in t..1, (v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ)) -
          (-(∫ τ in t..1, (v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ)))
          = -((∫ τ in t..1, (v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ)) -
              (∫ τ in t..1, (v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ))) := by abel
        _ = -(∫ τ in t..1, ((v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ) -
              (v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ))) := by
            rw [intervalIntegral.integral_sub hi1 hi2]
        _ = -(∫ τ in t..1, r τ) := by rw [hcon]
        _ = G₂ t := hsub_int
    have hchi0 : ∀ v : PiecewisePairSpace 1 1, chiGradCurve 1 0 ∅ 0 v.snd t = 0 := fun v ↦ by
      simp [chiGradCurve_apply]
    rw [convBranchSurrogateGradCurve_def, convBranchSurrogateGradCurve_def,
      hphi_v v₁, hphi_v v₂, hom_v v₁, hom_v v₂, hchi0 v₁, hchi0 v₂, add_zero, add_zero]
    apply phasePair_ext
    · simp only [phaseFst_sub, phaseFst_add, phaseFst_mkPhasePair, upsilonGradCurve_apply,
        p_fst, p_rem, PiecewisePairSpace.fst_mkPair, zero_add]
      have h1 : v₁.fst t - v₂.fst t = d.fst t := by simp [d, pp_fst_sub]
      have h2 := hF₁_eq t ht
      calc v₁.fst t + (v₁.fst t - 0 - ∫ σ in (0 : ℝ)..t, v₁.snd σ) -
            (v₂.fst t + (v₂.fst t - 0 - ∫ σ in (0 : ℝ)..t, v₂.snd σ))
          = (v₁.fst t - v₂.fst t) +
              ((v₁.fst t - 0 - ∫ σ in (0 : ℝ)..t, v₁.snd σ) -
                (v₂.fst t - 0 - ∫ σ in (0 : ℝ)..t, v₂.snd σ)) := by abel
        _ = d.fst t + d.fst t + (-F₁ t) := by rw [h1, h2]; dsimp only [r]; abel
    · simp only [phaseSnd_sub, phaseSnd_add, phaseSnd_mkPhasePair, upsilonGradCurve_apply,
        p_fst, p_rem, PiecewisePairSpace.snd_mkPair, add_zero]
      have h1 : v₁.snd t - v₂.snd t = d.snd t := by simp [d, pp_snd_sub]
      calc v₁.snd t + (-(∫ τ in t..1, v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ)) -
            (v₂.snd t + (-(∫ τ in t..1, v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ)))
          = (v₁.snd t - v₂.snd t) +
              ((-(∫ τ in t..1, v₁.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₁.snd σ)) -
                (-(∫ τ in t..1, v₂.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, v₂.snd σ))) := by abel
        _ = d.snd t + 0 + G₂ t := by rw [h1, hG₂_eq]; abel
  have hsplit : hm1.toLp _ - hm2.toLp _ = d.l2Map + p_fst.l2Map + p_rem.l2Map := by
    ext1
    have hd_l2 : d.l2Map = (memLp_piecewisePair d).toLp _ := d.l2Map_eq_toLp
    have hpf_l2 : p_fst.l2Map = (memLp_piecewisePair p_fst).toLp _ := p_fst.l2Map_eq_toLp
    have hpr_l2 : p_rem.l2Map = (memLp_piecewisePair p_rem).toLp _ := p_rem.l2Map_eq_toLp
    filter_upwards [ae_restrict_mem measurableSet_Icc, hm1.coeFn_toLp, hm2.coeFn_toLp,
      (memLp_piecewisePair d).coeFn_toLp, (memLp_piecewisePair p_fst).coeFn_toLp,
      (memLp_piecewisePair p_rem).coeFn_toLp, Lp.coeFn_sub (hm1.toLp _) (hm2.toLp _),
      Lp.coeFn_add (d.l2Map + p_fst.l2Map) p_rem.l2Map,
      Lp.coeFn_add d.l2Map p_fst.l2Map] with t ht h1 h2 hd hp1 hp2 hsub hadd1 hadd2
    simp only [hd_l2, hpf_l2, hpr_l2] at hadd1 hadd2 ⊢
    rw [hsub, Pi.sub_apply, h1, h2, hcurve t ht, hadd1, Pi.add_apply, hadd2, Pi.add_apply,
      hd, hp1, hp2]
  have hl1 := l1_norm_le_l2_pair d
  have hii_norm : ∀ {w : ℝ → PhaseVec 1}, IsPiecewiseContinuousOn w 0 1 →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      IntervalIntegrable (fun τ ↦ ‖w τ‖) volume a b := fun {w} hw a ha b hb hab ↦
    ii_piecewise_comp norm continuous_norm w hw ha hb hab
  have hF₁_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖F₁ t‖ ≤ ‖d.l2Map‖ := fun t ht ↦ by
    have hsub : ∫ τ in (0 : ℝ)..t, ‖d.snd τ‖ ≤ ∫ τ in (0 : ℝ)..1, ‖d.snd τ‖ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hii_norm d.isPiecewiseContinuousOn_snd 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1)
        (hii_norm d.isPiecewiseContinuousOn_snd t ht 1 ⟨zero_le_one, le_rfl⟩ ht.2)
      have hnn : 0 ≤ ∫ τ in t..1, ‖d.snd τ‖ :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
      linarith
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (hsub.trans hl1.2)
  have hp_fst_bd : ‖p_fst.l2Map‖ ≤ ‖d.l2Map‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp d.l2Map).eLpNorm_ne_top
      (eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable ?_)
    have hd_l2 : d.l2Map = (memLp_piecewisePair d).toLp _ := d.l2Map_eq_toLp
    have hp_l2 : p_fst.l2Map = (memLp_piecewisePair p_fst).toLp _ := p_fst.l2Map_eq_toLp
    filter_upwards [(memLp_piecewisePair d).coeFn_toLp,
      (memLp_piecewisePair p_fst).coeFn_toLp] with t hdt hpt
    conv_lhs => rw [hp_l2, hpt]
    conv_rhs => rw [hd_l2, hdt]
    simp only [p_fst, PiecewisePairSpace.fst_mkPair, PiecewisePairSpace.snd_mkPair, Pi.zero_apply]
    have hsq1 := norm_sq_phasePair (mkPhasePair (d.fst t) 0)
    have hsq2 := norm_sq_phasePair (mkPhasePair (d.fst t) (d.snd t))
    simp only [phaseFst_mkPhasePair, phaseSnd_mkPhasePair, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hsq1 hsq2
    nlinarith [norm_nonneg (mkPhasePair (d.fst t) 0),
      norm_nonneg (mkPhasePair (d.fst t) (d.snd t)), sq_nonneg ‖d.snd t‖]
  have hG₂_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖G₂ t‖ ≤ 2 * ‖d.l2Map‖ := fun t ht ↦ by
    have hG_eq : G₂ t = -(∫ τ in t..1, r τ) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hii_sub hr_pc 0 ⟨le_rfl, zero_le_one⟩ t ht)
        (hii_sub hr_pc t ht 1 ⟨zero_le_one, le_rfl⟩)
      dsimp only [G₂]; rw [← hadj]; abel
    have hr_int : ∫ τ in (0 : ℝ)..1, ‖r τ‖ ≤ 2 * ‖d.l2Map‖ := by
      have h1 := hii_norm hr_pc 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
      have h2 := (hii_norm d.isPiecewiseContinuousOn_fst 0 ⟨le_rfl, zero_le_one⟩
        1 ⟨zero_le_one, le_rfl⟩ zero_le_one).add (intervalIntegrable_const (c := ‖d.l2Map‖))
      have hmono := intervalIntegral.integral_mono_on zero_le_one h1 h2 fun τ hτ ↦
        (norm_sub_le (d.fst τ) (F₁ τ)).trans (add_le_add le_rfl (hF₁_bd τ hτ))
      rw [intervalIntegral.integral_add
          (hii_norm d.isPiecewiseContinuousOn_fst 0 ⟨le_rfl, zero_le_one⟩
            1 ⟨zero_le_one, le_rfl⟩ zero_le_one) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul] at hmono
      linarith [hl1.1]
    have hsub : ∫ τ in t..1, ‖r τ‖ ≤ ∫ τ in (0 : ℝ)..1, ‖r τ‖ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hii_norm hr_pc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1)
        (hii_norm hr_pc t ht 1 ⟨zero_le_one, le_rfl⟩ ht.2)
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖r τ‖ :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
      linarith
    rw [hG_eq, norm_neg]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.2).trans (hsub.trans hr_int)
  rw [hg1, hg2, hsplit, ← hdl2]
  have hp_rem_bd : ‖p_rem.l2Map‖ ≤ 3 * ‖d.l2Map‖ := by
    rw [p_rem.l2Map_eq_toLp]
    exact (norm_toLp_le_of_ae_bound (M := 3 * ‖d.l2Map‖) zero_le_one
      (mul_nonneg (by norm_num) (norm_nonneg _)) (memLp_piecewisePair p_rem) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        refine (norm_mkPhasePair_le _ _).trans ?_
        simp only [p_rem, PiecewisePairSpace.fst_mkPair, PiecewisePairSpace.snd_mkPair,
          Pi.neg_apply, norm_neg]
        linarith [hF₁_bd t ht, hG₂_bd t ht])).trans_eq (by rw [Real.sqrt_one, mul_one])
  linarith [norm_add_le d.l2Map p_fst.l2Map, norm_add_le (d.l2Map + p_fst.l2Map) p_rem.l2Map]

/-- Non-vacuity witness for `IsFunctionalSteepestDescentSeq` and
`tendsto_totalGeneralSteepestSlope_zero` with $n = m = r = T = 1$, $A = 0$, $\overline a = 0$,
$f = 0$, $x_0 = 0$, $J = \emptyset$, $s = \mathrm{id}$, $u_k = 0$, $R' = 0$, $\hat\alpha = 1$,
$L = 5$. -/
theorem zero_functionalSteepestDescent_nonvacuous :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let k₁ : Fin 1 → ℕ := fun _ ↦ 1
    let a₀ : Fin 1 → Fin 1 → ℝ := 0
    let f₀ : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → PhaseVec 1 → ℝ := 0
    let u₀ : ℕ → PiecewisePairSpace 1 1 := fun _ ↦ 0
    IsFunctionalSteepestDescentSeq 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id u₀ ∧
      (∀ j : ℕ, ‖(u₀ j).l2Map‖ ≤ 0) ∧
      (∀ {ψ : Fin 1 → ℝ → ℝ} {lam : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → ℝ → ℝ},
        IsBranchSignCurve 1 ψ → IsSimplexBranchWeights k₁ lam →
        ∀ v₁ v₂ : PiecewisePairSpace 1 1, ‖v₁.l2Map‖ ≤ 0 + 1 → ‖v₂.l2Map‖ ≤ 0 + 1 →
          ‖convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₁.fst v₁.snd -
              convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₂.fst v₂.snd‖ ≤
            5 * ‖v₁.l2Map - v₂.l2Map‖) ∧
      Filter.Tendsto (fun j ↦ totalGeneralSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id
        (u₀ j).fst (u₀ j).snd) Filter.atTop (𝓝 0) := by
  intro A₀ k₁ a₀ f₀ u₀
  have ha₀ : ∀ i j, 0 ≤ a₀ i j := fun _ _ ↦ le_rfl
  have hf₀ : ∀ i j p, ContDiff ℝ 1 (f₀ i j p) := fun _ _ _ ↦ contDiff_const
  have hs_id : ∀ i : Fin 1, ContDiff ℝ 1 (fun y : PhaseVec 1 ↦ id y i) := fun i ↦
    (EuclideanSpace.proj i : PhaseVec 1 →L[ℝ] ℝ).contDiff
  have h0_min : ∀ x' z' : ℝ → PhaseVec 1, IsPiecewiseContinuousOn x' 0 1 →
      IsPiecewiseContinuousOn z' 0 1 →
      totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id 0 0 ≤
        totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id x' z' := fun x' z' _ _ ↦ by
    have h0 : totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id 0 0 = 0 := by
      have hh0 : hGeneralVec A₀ k₁ a₀ f₀ 0 0 = 0 := by
        ext i; fin_cases i
        simp [hGeneralVec_apply, hGeneralCoord_def, ellGeneral_def, generalSupportCoord_def,
          A₀, a₀, f₀]
      rw [totalGeneral_def, phiGeneral_def, chiFunctional_def, omegaFunctional_def,
        upsilonFunctional_def]; simp [hh0]
    rw [h0]; exact totalGeneral_nonneg zero_le_one A₀ k₁ a₀ f₀ 0 ∅ 0 id x' z'
  have hΨ0 : totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id 0 0 = 0 :=
    (totalGeneralPiecewiseSteepestSlope_nonneg_of_isMin zero_lt_one A₀ k₁ ha₀ hf₀ 0 ∅ 0 hs_id
      (isPiecewiseContinuousOn_const 0 0 1) (isPiecewiseContinuousOn_const 0 0 1) h0_min).2
  have hseq : IsFunctionalSteepestDescentSeq 1 A₀ k₁ a₀ f₀ 0 ∅ 0 id u₀ := fun j ↦
    Or.inl ⟨by simpa [u₀] using hΨ0, rfl⟩
  have hu : ∀ j : ℕ, ‖(u₀ j).l2Map‖ ≤ 0 := fun _ ↦ by simp [u₀]
  have hlip : ∀ {ψ : Fin 1 → ℝ → ℝ} {lam : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → ℝ → ℝ},
      IsBranchSignCurve 1 ψ → IsSimplexBranchWeights k₁ lam →
      ∀ v₁ v₂ : PiecewisePairSpace 1 1, ‖v₁.l2Map‖ ≤ 0 + 1 → ‖v₂.l2Map‖ ≤ 0 + 1 →
        ‖convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₁.fst v₁.snd -
            convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 id v₂.fst v₂.snd‖ ≤
          5 * ‖v₁.l2Map - v₂.l2Map‖ := fun hψ hlam v₁ v₂ _ _ ↦
    zero_data_surrogate_lip hψ hlam v₁ v₂
  exact ⟨hseq, hu, hlip, tendsto_totalGeneralSteepestSlope_zero zero_lt_one A₀ k₁ ha₀ hf₀ 0 ∅ 0
    hs_id (R' := 0) (αHat := 1) (L := 5) zero_lt_one (by positivity) hu hlip hseq⟩

/-- Nontrivial joint non-vacuity witness for `IsFunctionalSteepestDescentSeq`,
`tendsto_totalGeneralPiecewiseSteepestSlope_zero`, and `tendsto_totalGeneralSteepestSlope_zero`
starting from a nonzero initial point $u_0 \neq 0$ (reaching $0$ in one exact line-search step). -/
theorem nontrivial_functionalSteepestDescent_nonvacuous :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let k₁ : Fin 1 → ℕ := fun _ ↦ 1
    let a₀ : Fin 1 → Fin 1 → ℝ := 0
    let f₀ : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → PhaseVec 1 → ℝ := 0
    let s₀ : PhaseVec 1 → PhaseVec 1 := id
    let c₀ : PhaseVec 1 := WithLp.toLp 2 ![1]
    let uStart : PiecewisePairSpace 1 1 := PiecewisePairSpace.mkPair
      (fun t ↦ Real.sin (Real.pi * t / 2) • c₀)
      (fun t ↦ (-(2 / Real.pi) * Real.cos (Real.pi * t / 2)) • c₀)
      (isPiecewiseContinuousOn_of_continuousOn
        (((Real.continuous_sin.comp
            ((continuous_const.mul continuous_id).div_const 2)).smul
            continuous_const).continuousOn))
      (isPiecewiseContinuousOn_of_continuousOn
        (((continuous_const.mul
            (Real.continuous_cos.comp
              ((continuous_const.mul continuous_id).div_const 2))).smul
            continuous_const).continuousOn))
    let uSeq : ℕ → PiecewisePairSpace 1 1 := fun j ↦ if j = 0 then uStart else 0
    uSeq 0 ≠ 0 ∧ 0 < ‖(uSeq 0).l2Map‖ ∧
      totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀
        (uSeq 0).fst (uSeq 0).snd < 0 ∧
      totalGeneralSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀
        (uSeq 0).fst (uSeq 0).snd < 0 ∧
      IsFunctionalSteepestDescentSeq 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uSeq ∧
      (∀ j : ℕ, ‖(uSeq j).l2Map‖ ≤ 2) ∧
      (∀ {ψ : Fin 1 → ℝ → ℝ}
        {lam : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → ℝ → ℝ},
        IsBranchSignCurve 1 ψ → IsSimplexBranchWeights k₁ lam →
        ∀ v₁ v₂ : PiecewisePairSpace 1 1, ‖v₁.l2Map‖ ≤ 2 + 1 → ‖v₂.l2Map‖ ≤ 2 + 1 →
          ‖convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 s₀ v₁.fst v₁.snd -
              convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 s₀ v₂.fst v₂.snd‖ ≤
            5 * ‖v₁.l2Map - v₂.l2Map‖) ∧
      Filter.Tendsto (fun j ↦ totalGeneralSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀
        (uSeq j).fst (uSeq j).snd) Filter.atTop (𝓝 0) := by
  intro A₀ k₁ a₀ f₀ s₀ c₀ uStart uSeq
  have ha₀ : ∀ i j, 0 ≤ a₀ i j := fun _ _ ↦ le_rfl
  have hf₀ : ∀ i j p, ContDiff ℝ 1 (f₀ i j p) := fun _ _ _ ↦ contDiff_const
  have hs₀ : ∀ i : Fin 1, ContDiff ℝ 1 (fun y : PhaseVec 1 ↦ s₀ y i) := fun i ↦
    (EuclideanSpace.proj i : PhaseVec 1 →L[ℝ] ℝ).contDiff
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc₀_norm : ‖c₀‖ = 1 := by
    have hsq : ‖c₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [c₀]
    nlinarith [norm_nonneg c₀]
  have hnorm_uStart : ‖uStart.l2Map‖ ≤ 2 := by
    rw [uStart.l2Map_eq_toLp]
    refine (norm_toLp_le_of_ae_bound (M := 2) zero_le_one (by norm_num)
      (memLp_piecewisePair uStart) ?_).trans_eq (by rw [Real.sqrt_one, mul_one])
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    refine (norm_mkPhasePair_le _ _).trans ?_
    simp only [uStart, PiecewisePairSpace.fst_mkPair, PiecewisePairSpace.snd_mkPair, norm_smul,
      Real.norm_eq_abs, hc₀_norm, mul_one]
    have h1 : |Real.sin (Real.pi * t / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |-(2 / Real.pi) * Real.cos (Real.pi * t / 2)| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
      have hcos : |Real.cos (Real.pi * t / 2)| ≤ 1 := Real.abs_cos_le_one _
      have h2pi : (2 : ℝ) / Real.pi ≤ 1 :=
        (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
      nlinarith [abs_nonneg (Real.cos (Real.pi * t / 2))]
    linarith
  have hnorm_uStart_pos : 0 < ‖uStart.l2Map‖ := by
    by_contra hle; push Not at hle
    have hl2 : uStart.l2Map = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have h0 : (∫ t in (0 : ℝ)..1, (⟪phaseFst (mkPhasePair (uStart.fst t) (uStart.snd t)),
        uStart.fst t⟫ + ⟪phaseSnd (mkPhasePair (uStart.fst t) (uStart.snd t)),
          uStart.snd t⟫)) = 0 := by
      rw [← inner_toLp_l2Map zero_le_one (memLp_piecewisePair uStart) uStart,
        ← uStart.l2Map_eq_toLp, hl2, inner_zero_right]
    have hcon : (fun t : ℝ ↦ ⟪phaseFst (mkPhasePair (uStart.fst t) (uStart.snd t)),
        uStart.fst t⟫ + ⟪phaseSnd (mkPhasePair (uStart.fst t) (uStart.snd t)),
          uStart.snd t⟫) =
        fun t ↦ Real.sin (Real.pi * t / 2) ^ 2 +
          ((-(2 / Real.pi)) * Real.cos (Real.pi * t / 2)) ^ 2 := by
      ext t
      simp only [uStart, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, PiecewisePairSpace.fst_mkPair,
        PiecewisePairSpace.snd_mkPair, real_inner_self_eq_norm_sq]
      rw [norm_smul, norm_smul, hc₀_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    rw [hcon] at h0
    have hcont_f : Continuous (fun t : ℝ ↦
        Real.sin (Real.pi * t / 2) ^ 2 +
          ((-(2 / Real.pi)) * Real.cos (Real.pi * t / 2)) ^ 2) := by fun_prop
    have hi : IntervalIntegrable (fun t : ℝ ↦
        Real.sin (Real.pi * t / 2) ^ 2 +
          ((-(2 / Real.pi)) * Real.cos (Real.pi * t / 2)) ^ 2) volume 0 1 :=
      hcont_f.intervalIntegrable 0 1
    have hmin_pt : ∀ t : ℝ, (2 / Real.pi) ^ 2 ≤
        Real.sin (Real.pi * t / 2) ^ 2 +
          ((-(2 / Real.pi)) * Real.cos (Real.pi * t / 2)) ^ 2 := fun t ↦ by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
      have h2pi : (2 / Real.pi) ^ 2 ≤ 1 := by
        have h : (2 : ℝ) / Real.pi ≤ 1 :=
          (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
        nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2) Real.pi_pos.le]
      nlinarith [sq_nonneg (Real.sin (Real.pi * t / 2)),
        sq_nonneg (Real.cos (Real.pi * t / 2))]
    have hpos : (0 : ℝ) < ∫ t in (0 : ℝ)..1,
        (Real.sin (Real.pi * t / 2) ^ 2 +
          ((-(2 / Real.pi)) * Real.cos (Real.pi * t / 2)) ^ 2) := by
      calc (0 : ℝ) < (2 / Real.pi) ^ 2 := by positivity
        _ = ∫ _ in (0 : ℝ)..1, (2 / Real.pi) ^ 2 := by simp
        _ ≤ ∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * t / 2) ^ 2 +
            ((-(2 / Real.pi)) * Real.cos (Real.pi * t / 2)) ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
            fun t _ ↦ hmin_pt t
    linarith
  have hne0 : uSeq 0 ≠ 0 := fun h0 ↦ by
    have h1 : ‖(uSeq 0).l2Map‖ = 0 := by
      rw [h0, PiecewisePairSpace.l2Map.map_zero, norm_zero]
    exact absurd h1 (by simpa [uSeq] using hnorm_uStart_pos.ne')
  have hu : ∀ j : ℕ, ‖(uSeq j).l2Map‖ ≤ 2 := fun j ↦ by
    cases j with
    | zero => simpa [uSeq] using hnorm_uStart
    | succ _ => simp [uSeq]
  have hlip : ∀ {ψ : Fin 1 → ℝ → ℝ}
      {lam : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → ℝ → ℝ},
      IsBranchSignCurve 1 ψ → IsSimplexBranchWeights k₁ lam →
      ∀ v₁ v₂ : PiecewisePairSpace 1 1, ‖v₁.l2Map‖ ≤ 2 + 1 → ‖v₂.l2Map‖ ≤ 2 + 1 →
        ‖convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 s₀ v₁.fst v₁.snd -
            convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ lam 0 ∅ 0 s₀ v₂.fst v₂.snd‖ ≤
          5 * ‖v₁.l2Map - v₂.l2Map‖ :=
    fun hψ hlam v₁ v₂ _ _ ↦ zero_data_surrogate_lip hψ hlam v₁ v₂
  have hI_zero : totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ 0 0 = 0 := by
    have hh0 : hGeneralVec A₀ k₁ a₀ f₀ 0 0 = 0 := by
      ext i; fin_cases i
      simp [hGeneralVec_apply, hGeneralCoord_def, ellGeneral_def,
        generalSupportCoord_def, A₀, a₀, f₀]
    rw [totalGeneral_def, phiGeneral_def, chiFunctional_def, omegaFunctional_def,
      upsilonFunctional_def]
    simp [hh0, s₀]
  have h0_min : ∀ x' z' : ℝ → PhaseVec 1, IsPiecewiseContinuousOn x' 0 1 →
      IsPiecewiseContinuousOn z' 0 1 →
      totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ 0 0 ≤
        totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ x' z' := fun x' z' _ _ ↦ by
    rw [hI_zero]; exact totalGeneral_nonneg zero_le_one A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ x' z'
  have hΨ0 : totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ 0 0 = 0 :=
    (totalGeneralPiecewiseSteepestSlope_nonneg_of_isMin zero_lt_one A₀ k₁ ha₀ hf₀ 0 ∅ 0 hs₀
      (isPiecewiseContinuousOn_const 0 0 1) (isPiecewiseContinuousOn_const 0 0 1) h0_min).2
  let ψ₀ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let lam₀ : (i : Fin 1) → (j : Fin 1) → Fin (k₁ j) → ℝ → ℝ := fun _ _ _ _ ↦ 1
  have hψ₀ : IsBranchSignCurve 1 ψ₀ := (isBranchSignCurve_def 1 ψ₀).mpr fun _ ↦
    ⟨measurable_const, fun _ ↦ Or.inl rfl⟩
  have hlam₀ : IsSimplexBranchWeights k₁ lam₀ := (isSimplexBranchWeights_def k₁ lam₀).mpr
    ⟨fun _ _ _ ↦ measurable_const, fun _ _ _ _ ↦ zero_le_one,
      fun _ _ _ ↦ by simp [lam₀, k₁]⟩
  have hsurr_eq_total : ∀ x z : ℝ → PhaseVec 1,
      convBranchSurrogateTotal 1 A₀ a₀ f₀ ψ₀ lam₀ 0 ∅ 0 s₀ x z =
        totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ x z := fun x z ↦ by
    have hphi : convBranchSurrogatePhi 1 A₀ a₀ f₀ ψ₀ lam₀ x z =
        phiGeneral 1 A₀ k₁ a₀ f₀ x z := by
      rw [convBranchSurrogatePhi_def, phiGeneral_def]; congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      have hdot0 : matrixRowDot A₀ 0 (x t) = 0 := by rw [matrixRowDot_def]; simp [A₀]
      have hhc : hGeneralVec A₀ k₁ a₀ f₀ (x t) (z t) 0 = |z t 0| := by
        rw [hGeneralVec_apply, hGeneralCoord_def, ellGeneral_def, ellGeneral_def,
          generalSupportCoord_def, generalSupportCoord_def, hdot0, mul_zero, mul_zero,
          zero_add, zero_add]
        simp only [a₀, f₀, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          sub_zero, mul_one, mul_neg]
        rcases le_total (z t 0) 0 with hw | hw
        · rw [abs_of_nonpos hw]; simp only [max_def]; split_ifs <;> linarith
        · rw [abs_of_nonneg hw]; simp only [max_def]; split_ifs <;> linarith
      rw [hGeneralVec_apply] at hhc
      simp [hhc, convBranchEll_def, hdot0, a₀, f₀, ψ₀, sq_abs]
    rw [convBranchSurrogateTotal_def, totalGeneral_def, hphi]
  have hdir_eq : ∀ u g : PiecewisePairSpace 1 1,
      piecewiseRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀) u.fst u.snd g =
        ⟪convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ₀ lam₀ 0 ∅ 0 s₀ u.fst u.snd, g.l2Map⟫ :=
    fun u g ↦ by
      have hder := hasDerivAt_convBranchSurrogateTotal_line zero_le_one A₀ k₁ a₀ hf₀ hψ₀ hlam₀
        0 ∅ 0 hs₀ u g 0
      simp only [zero_smul, add_zero, hsurr_eq_total] at hder
      have hrdd : HasRightDirDerivAt (fun v : PiecewisePairSpace 1 1 ↦
          totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ (fun t ↦ u.fst t + v.fst t)
            (fun t ↦ u.snd t + v.snd t)) 0 g
          ⟪convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ₀ lam₀ 0 ∅ 0 s₀ u.fst u.snd, g.l2Map⟫ := by
        rw [hasRightDirDerivAt_def]
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ h ↦ ne_of_gt h)
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α _
        simp [slope, smul_eq_mul, PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul]
      rw [piecewiseRightDirDeriv_def, hrdd.rightDirDeriv_eq]
  have hSnd_int : ∀ a b : ℝ,
      ∫ τ in a..b, uStart.snd τ =
        ((-(4 / Real.pi ^ 2)) * (Real.sin (Real.pi * b / 2) -
          Real.sin (Real.pi * a / 2))) • c₀ := fun a b ↦ by
    have hd : ∀ t : ℝ, HasDerivAt
        (fun τ : ℝ ↦ ((-(4 / Real.pi ^ 2)) * Real.sin (Real.pi * τ / 2)) • c₀)
        (uStart.snd t) t := fun t ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ Real.pi * τ / 2) (Real.pi / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
      have hsin := (Real.hasDerivAt_sin (Real.pi * t / 2)).comp t harg
      have hsc : HasDerivAt
          (fun τ : ℝ ↦ (-(4 / Real.pi ^ 2)) * Real.sin (Real.pi * τ / 2))
          (-(2 / Real.pi) * Real.cos (Real.pi * t / 2)) t := by
        refine (hsin.const_mul (-(4 / Real.pi ^ 2))).congr_deriv ?_
        field_simp [hpi_ne]; ring
      simpa only [uStart, PiecewisePairSpace.snd_mkPair] using hsc.smul_const c₀
    have hint : IntervalIntegrable uStart.snd volume a b := by
      have hcont : Continuous uStart.snd := by
        simp only [uStart, PiecewisePairSpace.snd_mkPair]; fun_prop
      exact hcont.intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint, ← sub_smul]
    congr 1; ring
  have hr_eq : ∀ t : ℝ,
      uStart.fst t - 0 - ∫ τ in (0 : ℝ)..t, uStart.snd τ =
        (1 + 4 / Real.pi ^ 2) • uStart.fst t := fun t ↦ by
    rw [hSnd_int 0 t, mul_zero, zero_div, Real.sin_zero, sub_zero]
    simp only [uStart, PiecewisePairSpace.fst_mkPair, sub_zero, smul_smul]
    rw [← sub_smul]; congr 1; ring
  have hFst_int : ∀ t : ℝ,
      -(∫ τ in t..1, uStart.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, uStart.snd σ) =
        (1 + 4 / Real.pi ^ 2) • uStart.snd t := fun t ↦ by
    have hd : ∀ τ : ℝ, HasDerivAt
        (fun s : ℝ ↦ (-(2 / Real.pi)) * Real.cos (Real.pi * s / 2))
        (Real.sin (Real.pi * τ / 2)) τ := fun τ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul Real.pi).div_const 2
      refine (((Real.hasDerivAt_cos (Real.pi * τ / 2)).comp τ harg).const_mul
        (-(2 / Real.pi))).congr_deriv ?_
      field_simp [hpi_ne]
    have hcon : (fun τ : ℝ ↦ uStart.fst τ - 0 - ∫ σ in (0 : ℝ)..τ, uStart.snd σ) =
        fun τ ↦ ((1 + 4 / Real.pi ^ 2) * Real.sin (Real.pi * τ / 2)) • c₀ := by
      ext τ; rw [hr_eq τ]; simp [uStart, smul_smul]
    have hint : IntervalIntegrable
        (fun τ : ℝ ↦ ((1 + 4 / Real.pi ^ 2) * Real.sin (Real.pi * τ / 2)) • c₀) volume t 1 :=
      (by fun_prop : Continuous fun τ : ℝ ↦
        ((1 + 4 / Real.pi ^ 2) * Real.sin (Real.pi * τ / 2)) • c₀).intervalIntegrable t 1
    rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦
        ((hd τ).const_mul (1 + 4 / Real.pi ^ 2)).smul_const c₀) hint]
    rw [mul_one, Real.cos_pi_div_two, mul_zero, mul_zero, zero_smul, zero_sub, neg_neg]
    simp only [uStart, PiecewisePairSpace.snd_mkPair, smul_smul]
  let lamEig : ℝ := 2 + 4 / Real.pi ^ 2
  have hlamEig_pos : 0 < lamEig := by positivity
  have hgrad_l2 :
      convBranchSurrogateGrad 1 A₀ a₀ f₀ ψ₀ lam₀ 0 ∅ 0 s₀ uStart.fst uStart.snd =
        lamEig • uStart.l2Map := by
    have hcurve : ∀ t ∈ Icc (0 : ℝ) 1,
        convBranchSurrogateGradCurve 1 A₀ a₀ f₀ ψ₀ lam₀ 0 ∅ 0 s₀ uStart.fst uStart.snd t =
          lamEig • mkPhasePair (uStart.fst t) (uStart.snd t) := fun t _ ↦ by
      have hdot0 : matrixRowDot A₀ 0 (uStart.fst t) = 0 := by rw [matrixRowDot_def]; simp [A₀]
      have hvec0 : matrixRowVec A₀ 0 = 0 := by
        apply ext_inner_right ℝ; intro w; rw [inner_matrixRowVec, matrixRowDot_def]; simp [A₀]
      have hbasis1 : ∀ w : PhaseVec 1, w 0 • phaseBasis 0 = w := fun w ↦ by
        have hp1 := inner_phaseBasis_left (0 : Fin 1) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
        simp [PiLp.inner_apply] at hp1; ext i; fin_cases i; simp [hp1]
      have hdual1 : (InnerProductSpace.toDual ℝ (PhaseVec 1)).symm
          (EuclideanSpace.proj 0 : PhaseVec 1 →L[ℝ] ℝ) = phaseBasis 0 := by
        apply ext_inner_right ℝ; intro w; rw [inner_toDual_symm, inner_phaseBasis_left]; rfl
      have hphi0 : convBranchPhiGradCurve A₀ a₀ f₀ ψ₀ lam₀ uStart.fst uStart.snd t =
          mkPhasePair 0 (uStart.snd t) := by
        simp only [convBranchPhiGradCurve_def, Fin.sum_univ_one, convBranchEll_def, hdot0, hvec0,
          a₀, f₀, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero,
          smul_zero, neg_zero, zero_add, add_zero, ψ₀]
        apply phasePair_ext <;> simp [hbasis1]
      have hchi0 : chiGradCurve 1 0 ∅ 0 uStart.snd t = 0 := by simp [chiGradCurve_apply]
      have hom0 : omegaGradCurve s₀ uStart.fst t = mkPhasePair (uStart.fst t) 0 := by
        simp only [omegaGradCurve_apply, Fin.sum_univ_one, s₀, id_eq]
        have hfder : fderiv ℝ (fun y : PhaseVec 1 ↦ y 0) (uStart.fst t) =
            (EuclideanSpace.proj 0 : PhaseVec 1 →L[ℝ] ℝ) :=
          (EuclideanSpace.proj 0 : PhaseVec 1 →L[ℝ] ℝ).hasFDerivAt.fderiv
        rw [hfder, hdual1, hbasis1]
      have hups0 : upsilonGradCurve 1 0 uStart.fst uStart.snd t =
          mkPhasePair ((1 + 4 / Real.pi ^ 2) • uStart.fst t)
            ((1 + 4 / Real.pi ^ 2) • uStart.snd t) := by
        rw [upsilonGradCurve_apply, hr_eq t, hFst_int t]
      rw [convBranchSurrogateGradCurve_def, hphi0, hchi0, hom0, hups0, add_zero]
      apply phasePair_ext
      · simp only [phaseFst_add, phaseFst_mkPhasePair, phaseFst_smul, zero_add]
        dsimp only [lamEig]; module
      · simp only [phaseSnd_add, phaseSnd_mkPhasePair, phaseSnd_smul, add_zero]
        dsimp only [lamEig]; module
    have hm := memLp_convBranchSurrogateGradCurve A₀ k₁ a₀ hf₀ hψ₀ hlam₀ 0 ∅ 0 hs₀
      uStart.isPiecewiseContinuousOn_fst uStart.isPiecewiseContinuousOn_snd
    rw [convBranchSurrogateGrad_eq_toLp A₀ a₀ 0 ∅ 0 s₀ hm,
      ← PiecewisePairSpace.l2Map.map_smul, (lamEig • uStart).l2Map_eq_toLp]
    ext1
    filter_upwards [ae_restrict_mem measurableSet_Icc, hm.coeFn_toLp,
      (memLp_piecewisePair (lamEig • uStart)).coeFn_toLp] with t ht h1 h2
    rw [h1, h2, hcurve t ht]
    simp [PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul]
  let gDir : PiecewisePairSpace 1 1 := (‖uStart.l2Map‖⁻¹) • (-uStart)
  have hnorm_gDir : ‖gDir.l2Map‖ = 1 := by
    dsimp only [gDir]
    rw [PiecewisePairSpace.l2Map.map_smul, PiecewisePairSpace.l2Map.map_neg, norm_smul, norm_neg,
      Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_uStart_pos.ne']
  have hdir_gDir :
      piecewiseRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀)
          uStart.fst uStart.snd gDir = -(lamEig * ‖uStart.l2Map‖) := by
    rw [hdir_eq, hgrad_l2]
    dsimp only [gDir]
    rw [PiecewisePairSpace.l2Map.map_smul, PiecewisePairSpace.l2Map.map_neg, real_inner_smul_left,
      real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_uStart_pos.ne']
  have hΨP_uStart :
      totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uStart.fst uStart.snd =
        -(lamEig * ‖uStart.l2Map‖) := by
    rw [totalGeneralPiecewiseSteepestSlope_def]
    refine le_antisymm ?_ ?_
    · have hbb : BddBelow ((piecewiseRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀)
          uStart.fst uStart.snd) '' {g : PiecewisePairSpace 1 1 | ‖g.l2Map‖ = 1}) := by
        refine ⟨-(lamEig * ‖uStart.l2Map‖), ?_⟩
        rintro _ ⟨g, hg, rfl⟩
        rw [hdir_eq, hgrad_l2, real_inner_smul_left]
        have hcs := abs_real_inner_le_norm uStart.l2Map g.l2Map
        rw [hg, mul_one, abs_le] at hcs
        nlinarith [hcs.1]
      exact (csInf_le hbb ⟨gDir, hnorm_gDir, rfl⟩).trans_eq hdir_gDir
    · refine le_csInf ((unit_l2Map_piecewisePair_nonempty (n := 1) zero_lt_one).image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [hdir_eq, hgrad_l2, real_inner_smul_left]
      have hcs := abs_real_inner_le_norm uStart.l2Map g.l2Map
      rw [hg, mul_one, abs_le] at hcs
      nlinarith [hcs.1]
  have hΨP_lt :
      totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀
        (uSeq 0).fst (uSeq 0).snd < 0 := by
    change totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uStart.fst uStart.snd < 0
    rw [hΨP_uStart]; nlinarith [mul_pos hlamEig_pos hnorm_uStart_pos]
  have hdir_sc_eq : ∀ g : StateControlSpace 1 1,
      functionalRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀) uStart.fst uStart.snd g =
        ⟪lamEig • uStart.l2Map, g.toPiecewisePairSpace.l2Map⟫ := fun g ↦ by
    have hder := hasDerivAt_convBranchSurrogateTotal_line zero_le_one A₀ k₁ a₀ hf₀ hψ₀ hlam₀
      0 ∅ 0 hs₀ uStart g.toPiecewisePairSpace 0
    simp only [zero_smul, add_zero, hsurr_eq_total] at hder
    have hrdd : HasRightDirDerivAt (fun v : StateControlSpace 1 1 ↦
        totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ (fun t ↦ uStart.fst t + v.fst t)
          (fun t ↦ uStart.snd t + v.snd t)) 0 g
        ⟪lamEig • uStart.l2Map, g.toPiecewisePairSpace.l2Map⟫ := by
      rw [hasRightDirDerivAt_def, ← hgrad_l2]
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ h ↦ ne_of_gt h)
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α _
      simp [slope, smul_eq_mul, StateControlSpace.fst_smul, StateControlSpace.snd_smul]
    rw [functionalRightDirDeriv_def, hrdd.rightDirDeriv_eq]
  let gDirSC : StateControlSpace 1 1 := StateControlSpace.mkPair
    gDir.fst gDir.snd
    (by
      have hfst : gDir.fst = fun t ↦ (-(‖uStart.l2Map‖⁻¹) * Real.sin (Real.pi * t / 2)) • c₀ := by
        ext t i
        dsimp only [gDir]
        rw [← neg_one_smul ℝ uStart, smul_smul, PiecewisePairSpace.fst_smul]
        simp [uStart]; ring
      rw [hfst]
      exact (((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const 2))).smul
        continuous_const).continuousOn))
    gDir.isPiecewiseContinuousOn_snd
  have hgDirSC_l2 : gDirSC.toPiecewisePairSpace.l2Map = gDir.l2Map := by
    rw [gDirSC.toPiecewisePairSpace.l2Map_eq_toLp, gDir.l2Map_eq_toLp]
    ext1
    filter_upwards [(memLp_piecewisePair gDirSC.toPiecewisePairSpace).coeFn_toLp,
      (memLp_piecewisePair gDir).coeFn_toLp] with t h1 h2
    rw [h1, h2, StateControlSpace.fst_toPiecewisePairSpace,
      StateControlSpace.snd_toPiecewisePairSpace]
    simp [gDirSC]
  have hnorm_gDirSC : gDirSC ∈ Metric.sphere (0 : StateControlSpace 1 1) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← gDirSC.norm_l2Map_toPiecewisePairSpace zero_le_one,
      hgDirSC_l2, hnorm_gDir]
  have hΨ_lt :
      totalGeneralSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ (uSeq 0).fst (uSeq 0).snd < 0 := by
    change totalGeneralSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uStart.fst uStart.snd < 0
    have hbb : BddBelow ((functionalRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀)
        uStart.fst uStart.snd) '' Metric.sphere (0 : StateControlSpace 1 1) 1) := by
      refine ⟨-(lamEig * ‖uStart.l2Map‖), ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      rw [hdir_sc_eq g, real_inner_smul_left]
      have hg1 : ‖g.toPiecewisePairSpace.l2Map‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right,
          g.norm_l2Map_toPiecewisePairSpace zero_le_one] using hg
      have hcs := abs_real_inner_le_norm uStart.l2Map g.toPiecewisePairSpace.l2Map
      rw [hg1, mul_one, abs_le] at hcs
      nlinarith [hcs.1]
    have hle : totalGeneralSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uStart.fst uStart.snd ≤
        functionalRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀)
          uStart.fst uStart.snd gDirSC := by
      rw [totalGeneralSteepestSlope_def]
      exact csInf_le hbb ⟨gDirSC, hnorm_gDirSC, rfl⟩
    have heq : functionalRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀)
        uStart.fst uStart.snd gDirSC = -(lamEig * ‖uStart.l2Map‖) := by
      rw [hdir_sc_eq gDirSC, hgDirSC_l2]
      dsimp only [gDir]
      rw [PiecewisePairSpace.l2Map.map_smul, PiecewisePairSpace.l2Map.map_neg,
        real_inner_smul_left, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_uStart_pos.ne']
    linarith [mul_pos hlamEig_pos hnorm_uStart_pos]
  have hseq : IsFunctionalSteepestDescentSeq 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uSeq := fun j ↦ by
    cases j with
    | zero =>
      refine Or.inr ⟨hΨP_lt, ‖uStart.l2Map‖, gDir, norm_nonneg _, hnorm_gDir, ?_, ?_, fun α _ ↦ ?_⟩
      · change piecewiseRightDirDeriv (totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀)
            uStart.fst uStart.snd gDir =
          totalGeneralPiecewiseSteepestSlope 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ uStart.fst uStart.snd
        rw [hdir_gDir, hΨP_uStart]
      · change (0 : PiecewisePairSpace 1 1) = uStart + ‖uStart.l2Map‖ • gDir
        dsimp only [gDir]
        rw [smul_smul, mul_inv_cancel₀ hnorm_uStart_pos.ne', one_smul, add_neg_cancel]
      · change totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ (0 : PiecewisePairSpace 1 1).fst
            (0 : PiecewisePairSpace 1 1).snd ≤
          totalGeneral 1 A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ _ _
        rw [PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero, hI_zero]
        exact totalGeneral_nonneg zero_le_one A₀ k₁ a₀ f₀ 0 ∅ 0 s₀ _ _
    | succ j => exact Or.inl ⟨by simpa [uSeq] using hΨ0, rfl⟩
  exact ⟨hne0, hnorm_uStart_pos, hΨP_lt, hΨ_lt, hseq, hu, hlip,
    tendsto_totalGeneralSteepestSlope_zero zero_lt_one A₀ k₁ ha₀ hf₀ 0 ∅ 0 hs₀
      (R' := 2) (αHat := 1) (L := 5) zero_lt_one (by norm_num) hu hlip hseq⟩

end Papers.arxiv_2305_01781
