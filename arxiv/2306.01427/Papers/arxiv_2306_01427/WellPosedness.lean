module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_01427.Model

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Global Well-Posedness, Positivity, Uniform Bounds, and Drug-Action Monotonicity

Global Carathéodory trajectory existence, uniqueness, forward nonnegativity, strict forward
positivity, uniform $L^\infty$ bounds, and instantaneous Multi-Drug Therapy (MDT) monotonicity for
the nine-compartment Type-I Lepra reaction ODE system in `Papers.arxiv-2306.01427.Model`, formalized
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_01427.exists_uniform_bound_of_nonneg_populations`: uniform $L^\infty$
  trajectory bound across nonnegative-population trajectories without a control cap.
* `Papers.arxiv_2306_01427.existsUnique_stateTrajectory`,
  `Papers.arxiv_2306_01427.nonneg_populations_of_isStateTrajectory`,
  `Papers.arxiv_2306_01427.pos_populations_of_isStateTrajectory`,
  `Papers.arxiv_2306_01427.exists_uniform_bound_stateTrajectory`: global Carathéodory existence,
  uniqueness, forward nonnegativity, strict positivity, and uniform $L^\infty$ bounds on `[0, T]`
  under `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`.
* `Papers.arxiv_2306_01427.stateRHS_idxS_strictMono_clofazimine`,
  `Papers.arxiv_2306_01427.stateRHS_idxS_strictAnti_rifampin`,
  `Papers.arxiv_2306_01427.stateRHS_idxS_strictAnti_dapsone`,
  `Papers.arxiv_2306_01427.stateRHS_idxI_le_zeroControl`,
  `Papers.arxiv_2306_01427.stateRHS_idxI_lt_zeroControl`,
  `Papers.arxiv_2306_01427.stateRHS_idxB_le_zeroControl`,
  `Papers.arxiv_2306_01427.stateRHS_idxB_lt_zeroControl`: instantaneous MDT drug-action
  monotonicity and suppression inequalities on `(S, I, B)`.
* `Papers.arxiv_2306_01427.exists_zeroControl_classicalTrajectory`,
  `Papers.arxiv_2306_01427.diseaseFree_invariance_zeroControl`: zero-control $C^1$ baseline and
  disease-free `(I = B = 0)` invariance.

## Source correspondence

* `arXiv:2306.01427v1`, Section 2 (`\label{sec11equ1}`–`\label{sec11equ3}`) and Section 6:
  `stateRHS_idxS_strictMono_clofazimine`, `stateRHS_idxS_strictAnti_rifampin`,
  `stateRHS_idxS_strictAnti_dapsone`, `stateRHS_idxI_le_zeroControl`,
  `stateRHS_idxI_lt_zeroControl`, `stateRHS_idxB_le_zeroControl`, `stateRHS_idxB_lt_zeroControl`.
* `arXiv:2306.01427v1`, Section 3: `exists_zeroControl_classicalTrajectory`,
  `diseaseFree_invariance_zeroControl`.
* `arXiv:2306.01427v1`, Section 4 (Theorem 1 hypotheses):
  `exists_uniform_bound_of_nonneg_populations`, `existsUnique_stateTrajectory`,
  `nonneg_populations_of_isStateTrajectory`, `pos_populations_of_isStateTrajectory`,
  `exists_uniform_bound_stateTrajectory`.

## Formalization Notes

* Unconditional forward nonnegativity of $B(t)$ and global trajectory existence on $[0, T]$ for
  arbitrary $(S_0, I_0, B_0) \ge 0$ hold under $D_{23,\max}^2 + D_{33,\max} \le \alpha$; for
  arbitrary $D_{\max} \ge 0$, uniform $L^\infty$ bounds hold under `IsNonnegPopTrajectory`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2306_01427

/-! ### Elementary norm, clamping, differential-inequality, and Grönwall helpers -/

private lemma abs_coord_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma norm_euclidean_le_sum_abs {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ ∑ j : Fin n, |z j| := by
  refine (sq_le_sq₀ (norm_nonneg z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j : Fin n, (z j) ^ 2
    _ = ∑ j : Fin n, |z j| ^ 2 := by simp [sq_abs]
    _ ≤ ∑ j : Fin n, |z j| * ∑ l : Fin n, |z l| := Finset.sum_le_sum fun j _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l : Fin n ↦ |z l|)
          (fun l _ ↦ abs_nonneg (z l)) (Finset.mem_univ j)) (abs_nonneg (z j))
    _ = (∑ j : Fin n, |z j|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine ((hasDerivAt_pow 2 r).congr_deriv
      (by rw [min_eq_left hr.le]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs; rw [min_eq_left hs.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [min_self, sq, mul_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (min_le_right s 0) (min_le_right s 0))]
    have hmin : -min s 0 ≤ |s| := by
      rcases le_total s 0 with hle | hge
      · rw [min_eq_left hle, abs_of_nonpos hle]
      · rw [min_eq_right hge, neg_zero]; exact abs_nonneg s
    nlinarith [min_le_right s 0, abs_nonneg s]
  · refine ((hasDerivAt_const r (0 : ℝ)).congr_deriv
      (by rw [min_eq_right hr.le, mul_zero])).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs; rw [min_eq_right hs.le, sq, zero_mul]

private lemma hasDerivAt_sq_min_zero_comp {g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ (min (g t) 0) ^ 2) (2 * min (g s) 0 * g') s := by
  change HasDerivAt ((fun r ↦ (min r 0) ^ 2) ∘ g) (2 * min (g s) 0 * g') s
  exact (hasDerivAt_sq_min_zero (g s)).comp s hg

private lemma contDiff_sq_min_zero : ContDiff ℝ 1 (fun s : ℝ ↦ (min s 0) ^ 2) :=
  contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hasDerivAt_sq_min_zero r).differentiableAt, by
    rw [show deriv (fun s : ℝ ↦ (min s 0) ^ 2) = fun r : ℝ ↦ 2 * min r 0 from
      funext fun r ↦ (hasDerivAt_sq_min_zero r).deriv]
    exact continuous_const.mul (continuous_id.min continuous_const)⟩

private lemma min_zero_mul_self (r : ℝ) : min r 0 * r = (min r 0) ^ 2 := by
  rcases le_total r 0 with h | h
  · simp [min_eq_left h, sq]
  · simp [min_eq_right h]

private lemma min_zero_mul_le_min_zero_mul_min_zero {u v : ℝ} :
    min u 0 * v ≤ min u 0 * min v 0 := by
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu]; exact mul_le_mul_of_nonpos_left (min_le_left v 0) hu
  · rw [min_eq_right hu, zero_mul, zero_mul]

private lemma clm_apply_eq_add_intervalIntegral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : ℝ → E} {T t : ℝ} {x0 xt : E}
    (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) (hxt : xt = x0 + ∫ s in (0 : ℝ)..t, g s) :
    L xt = L x0 + ∫ s in (0 : ℝ)..t, L (g s) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))
  rw [hxt, map_add, ← L.intervalIntegral_comp_comm hi]

private lemma coord_eq_add_intervalIntegral {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {T t : ℝ} {x0 xt : EuclideanSpace ℝ (Fin n)} (j : Fin n)
    (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) (hxt : xt = x0 + ∫ s in (0 : ℝ)..t, g s) :
    xt j = x0 j + ∫ s in (0 : ℝ)..t, g s j :=
  clm_apply_eq_add_intervalIntegral (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    hg ht hxt

private lemma continuousOn_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} (j : Fin n) (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ x t j) s :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn hx
private lemma integrableOn_coord {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} (j : Fin n) (hg : IntegrableOn g s) : IntegrableOn (fun t ↦ g t j) s :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hg
private lemma intervalIntegrable_coord {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (j : Fin n) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ g s j) volume a b :=
  ⟨(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hg.1,
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hg.2⟩

private lemma integrableOn_continuousOn_mul {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : IntegrableOn v (Icc a b)) :
    IntegrableOn (fun s ↦ u s * v s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hv.norm.const_mul (max M 0)).mono'
    ((hu.aestronglyMeasurable measurableSet_Icc).mul hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma mul_exp_neg_le_of_ae_hasDerivAt {u u' : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T)
    (hu_ac : AbsolutelyContinuousOnInterval u 0 T) (hu'_int : IntegrableOn u' (Icc 0 T))
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt u (u' s) s)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), -K * u s ≤ u' s) :
    ∀ t ∈ Icc 0 T, u 0 * Real.exp (-K * t) ≤ u t := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (K * s) * u s
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (K * u s + u' s)
  have hexp_cd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (K * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      fun _ _ ↦ hexp_cd.contDiffAt).mul hu_ac
  have hu_cont : ContinuousOn u (Icc 0 T) := uIcc_of_le hT ▸ hu_ac.continuousOn'
  have hg_int : IntegrableOn g (Icc 0 T) :=
    integrableOn_continuousOn_mul hexp_cd.continuous.continuousOn
      (((hu_cont.const_mul K).integrableOn_Icc).add hu'_int)
  have hw_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt w (g s) s :=
    hderiv.mono fun s hds ↦ by
      have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s :=
        (((hasDerivAt_id s).const_mul K).exp).congr_deriv (by simp)
      exact (hd_exp.mul hds).congr_deriv (by dsimp only [g]; ring)
  have hw_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := w) hT hg_int).mp ⟨hw_ac, hw_deriv⟩
  intro t ht
  have hi_g : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right ht.2))
  have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_ae_restrict ht.1
        (intervalIntegrable_const (c := (0 : ℝ))) hi_g
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
          (hbound.mono fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (by linarith)))
  have hwt : u 0 ≤ Real.exp (K * t) * u t := by
    have h0 := hw_eq t ht; dsimp only [w] at h0
    rw [mul_zero, Real.exp_zero, one_mul] at h0; linarith
  calc u 0 * Real.exp (-K * t)
    _ ≤ (Real.exp (K * t) * u t) * Real.exp (-K * t) :=
        mul_le_mul_of_nonneg_right hwt (Real.exp_nonneg _)
    _ = u t * (Real.exp (K * t) * Real.exp (-K * t)) := by ring
    _ = u t := by rw [← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, mul_one]

private lemma eq_zero_of_ac_ae_hasDerivAt_le_mul {e e' : ℝ → ℝ} {T K : ℝ}
    (hT : 0 ≤ T) (he_nn : ∀ t ∈ Icc 0 T, 0 ≤ e t) (he0 : e 0 = 0)
    (he_ac : AbsolutelyContinuousOnInterval e 0 T) (he'_int : IntegrableOn e' (Icc 0 T))
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt e (e' s) s)
    (hle : ∀ᵐ s ∂volume.restrict (Icc 0 T), e' s ≤ K * e s) :
    ∀ t ∈ Icc 0 T, e t = 0 := by
  have hbound := mul_exp_neg_le_of_ae_hasDerivAt (u := fun s ↦ -e s) (u' := fun s ↦ -e' s)
    (K := -K) hT he_ac.neg he'_int.neg (hderiv.mono fun _ hs ↦ hs.neg)
    (hle.mono fun _ hs ↦ by linarith)
  intro t ht
  have h1 := hbound t ht; simp only [he0, neg_zero, zero_mul] at h1
  exact le_antisymm (by linarith) (he_nn t ht)

private lemma gronwall_const_affine {u g : ℝ → ℝ} {T c0 a k : ℝ}
    (hT : 0 ≤ T) (hc0 : 0 ≤ c0) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hg_int : IntegrableOn g (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T, u t ≤ c0 + ∫ s in (0 : ℝ)..t, g s)
    (hg_le : ∀ s ∈ Icc 0 T, g s ≤ a + k * u s) :
    ∀ t ∈ Icc 0 T, u t ≤ (c0 + a * T) * Real.exp (k * T) := by
  have hgron : ∀ t ∈ Icc 0 T, u t ≤ (c0 + a * T) + ∫ s in (0 : ℝ)..t, k * u s := by
    intro t ht
    have hi_g : IntervalIntegrable g volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2))
    have hi_ku : IntervalIntegrable (fun s ↦ k * u s) volume 0 t :=
      ((hu_cont.const_mul k).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hmono := intervalIntegral.integral_mono_on ht.1 hi_g (intervalIntegrable_const.add hi_ku)
      fun s hs ↦ hg_le s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_add intervalIntegrable_const hi_ku,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hmono
    linarith [hu_eq t ht, mul_le_mul_of_nonneg_left ht.2 ha]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (C := k) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hk) hgron
  intro t ht
  refine (hres t ht).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk))
    (add_nonneg hc0 (mul_nonneg ha hT))

/-! ### Cytokine affine-linear subsystem and clamped population vector field helpers -/

private noncomputable def projCyt : State →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap).comp <|
    ContinuousLinearMap.pi
      ![EuclideanSpace.proj idxIgamma, EuclideanSpace.proj idxTalpha,
        EuclideanSpace.proj idxI10, EuclideanSpace.proj idxI12,
        EuclideanSpace.proj idxI15, EuclideanSpace.proj idxI17]

private lemma projCyt_apply_0 (x : State) : projCyt x 0 = x idxIgamma := rfl
private lemma projCyt_apply_1 (x : State) : projCyt x 1 = x idxTalpha := rfl
private lemma projCyt_apply_2 (x : State) : projCyt x 2 = x idxI10 := rfl
private lemma projCyt_apply_3 (x : State) : projCyt x 3 = x idxI12 := rfl
private lemma projCyt_apply_4 (x : State) : projCyt x 4 = x idxI15 := rfl
private lemma projCyt_apply_5 (x : State) : projCyt x 5 = x idxI17 := rfl

private lemma norm_sq_eq_pop_add_projCyt (x : State) :
    ‖x‖ ^ 2 = (x idxS) ^ 2 + (x idxI) ^ 2 + (x idxB) ^ 2 + ‖projCyt x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [Finset.sum_congr rfl fun j _ ↦ (by fin_cases j <;> rfl :
    (x j.succ.succ.succ) ^ 2 = (projCyt x j) ^ 2)]
  change (x idxS) ^ 2 + ((x idxI) ^ 2 + ((x idxB) ^ 2 + ∑ j : Fin 6, (projCyt x j) ^ 2)) = _
  ring

private lemma norm_projCyt_le (x : State) : ‖projCyt x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_pop_add_projCyt]
  linarith [sq_nonneg (x idxS), sq_nonneg (x idxI), sq_nonneg (x idxB)]

private noncomputable def cytokineLinOp (p : LepraParams) (iVal : ℝ) :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap).comp <|
    ContinuousLinearMap.pi
      ![(-p.muIgamma) • EuclideanSpace.proj (0 : Fin 6) -
          (p.deltaIgammaTalpha * iVal) • EuclideanSpace.proj (1 : Fin 6) -
          (p.deltaIgammaI12 * iVal) • EuclideanSpace.proj (3 : Fin 6) -
          (p.deltaIgammaI15 * iVal) • EuclideanSpace.proj (4 : Fin 6) -
          (p.deltaIgammaI17 * iVal) • EuclideanSpace.proj (5 : Fin 6),
        (p.betaTalpha * iVal) • EuclideanSpace.proj (0 : Fin 6) -
          p.muTalpha • EuclideanSpace.proj (1 : Fin 6),
        (-p.deltaI10Igamma) • EuclideanSpace.proj (0 : Fin 6) -
          p.muI10 • EuclideanSpace.proj (2 : Fin 6),
        (p.betaI12 * iVal) • EuclideanSpace.proj (0 : Fin 6) -
          p.muI12 • EuclideanSpace.proj (3 : Fin 6),
        (p.betaI15 * iVal) • EuclideanSpace.proj (0 : Fin 6) -
          p.muI15 • EuclideanSpace.proj (4 : Fin 6),
        (p.betaI17 * iVal) • EuclideanSpace.proj (0 : Fin 6) -
          p.muI17 • EuclideanSpace.proj (5 : Fin 6)]

private lemma cytokineLinOp_apply_0 (p : LepraParams) (iVal : ℝ)
    (z : EuclideanSpace ℝ (Fin 6)) :
    cytokineLinOp p iVal z 0 = -p.muIgamma * z 0 - p.deltaIgammaTalpha * iVal * z 1 -
      p.deltaIgammaI12 * iVal * z 3 - p.deltaIgammaI15 * iVal * z 4 -
      p.deltaIgammaI17 * iVal * z 5 := rfl
private lemma cytokineLinOp_apply_1 (p : LepraParams) (iVal : ℝ)
    (z : EuclideanSpace ℝ (Fin 6)) :
    cytokineLinOp p iVal z 1 = p.betaTalpha * iVal * z 0 - p.muTalpha * z 1 := rfl
private lemma cytokineLinOp_apply_2 (p : LepraParams) (iVal : ℝ)
    (z : EuclideanSpace ℝ (Fin 6)) :
    cytokineLinOp p iVal z 2 = -p.deltaI10Igamma * z 0 - p.muI10 * z 2 := rfl
private lemma cytokineLinOp_apply_3 (p : LepraParams) (iVal : ℝ)
    (z : EuclideanSpace ℝ (Fin 6)) :
    cytokineLinOp p iVal z 3 = p.betaI12 * iVal * z 0 - p.muI12 * z 3 := rfl
private lemma cytokineLinOp_apply_4 (p : LepraParams) (iVal : ℝ)
    (z : EuclideanSpace ℝ (Fin 6)) :
    cytokineLinOp p iVal z 4 = p.betaI15 * iVal * z 0 - p.muI15 * z 4 := rfl
private lemma cytokineLinOp_apply_5 (p : LepraParams) (iVal : ℝ)
    (z : EuclideanSpace ℝ (Fin 6)) :
    cytokineLinOp p iVal z 5 = p.betaI17 * iVal * z 0 - p.muI17 * z 5 := rfl

private def cytokineConstVec (p : LepraParams) (iVal : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![p.alphaIgamma * iVal + p.muIgamma * p.qIgamma, p.muTalpha * p.qTalpha,
      p.alphaI10 * iVal + p.muI10 * p.qI10, p.muI12 * p.qI12,
      p.muI15 * p.qI15, p.muI17 * p.qI17]

private lemma cytokine_rhs_eq (p : LepraParams) (x : State) (u : Control) :
    projCyt (stateRHS p x u) =
      cytokineLinOp p (x idxI) (projCyt x) + cytokineConstVec p (x idxI) := by
  ext j
  have hc0 : cytokineConstVec p (x idxI) 0 = p.alphaIgamma * x idxI + p.muIgamma * p.qIgamma := rfl
  have hc1 : cytokineConstVec p (x idxI) 1 = p.muTalpha * p.qTalpha := rfl
  have hc2 : cytokineConstVec p (x idxI) 2 = p.alphaI10 * x idxI + p.muI10 * p.qI10 := rfl
  have hc3 : cytokineConstVec p (x idxI) 3 = p.muI12 * p.qI12 := rfl
  have hc4 : cytokineConstVec p (x idxI) 4 = p.muI15 * p.qI15 := rfl
  have hc5 : cytokineConstVec p (x idxI) 5 = p.muI17 * p.qI17 := rfl
  fin_cases j
  · change projCyt (stateRHS p x u) 0 =
      cytokineLinOp p (x idxI) (projCyt x) 0 + cytokineConstVec p (x idxI) 0
    rw [projCyt_apply_0, stateRHS_idxIgamma, cytokineLinOp_apply_0, hc0,
      projCyt_apply_0, projCyt_apply_1, projCyt_apply_3, projCyt_apply_4, projCyt_apply_5]; ring
  · change projCyt (stateRHS p x u) 1 =
      cytokineLinOp p (x idxI) (projCyt x) 1 + cytokineConstVec p (x idxI) 1
    rw [projCyt_apply_1, stateRHS_idxTalpha, cytokineLinOp_apply_1, hc1,
      projCyt_apply_0, projCyt_apply_1]; ring
  · change projCyt (stateRHS p x u) 2 =
      cytokineLinOp p (x idxI) (projCyt x) 2 + cytokineConstVec p (x idxI) 2
    rw [projCyt_apply_2, stateRHS_idxI10, cytokineLinOp_apply_2, hc2,
      projCyt_apply_0, projCyt_apply_2]; ring
  · change projCyt (stateRHS p x u) 3 =
      cytokineLinOp p (x idxI) (projCyt x) 3 + cytokineConstVec p (x idxI) 3
    rw [projCyt_apply_3, stateRHS_idxI12, cytokineLinOp_apply_3, hc3,
      projCyt_apply_0, projCyt_apply_3]; ring
  · change projCyt (stateRHS p x u) 4 =
      cytokineLinOp p (x idxI) (projCyt x) 4 + cytokineConstVec p (x idxI) 4
    rw [projCyt_apply_4, stateRHS_idxI15, cytokineLinOp_apply_4, hc4,
      projCyt_apply_0, projCyt_apply_4]; ring
  · change projCyt (stateRHS p x u) 5 =
      cytokineLinOp p (x idxI) (projCyt x) 5 + cytokineConstVec p (x idxI) 5
    rw [projCyt_apply_5, stateRHS_idxI17, cytokineLinOp_apply_5, hc5,
      projCyt_apply_0, projCyt_apply_5]; ring

private def cytokineBaseRate (p : LepraParams) : ℝ :=
  |p.muIgamma| + |p.muTalpha| + |p.muI10| + |p.muI12| + |p.muI15| + |p.muI17| + |p.deltaI10Igamma|

private def cytokineInfRate (p : LepraParams) : ℝ :=
  |p.deltaIgammaTalpha| + |p.deltaIgammaI12| + |p.deltaIgammaI15| + |p.deltaIgammaI17| +
    |p.betaTalpha| + |p.betaI12| + |p.betaI15| + |p.betaI17|

private lemma norm_cytokineLinOp_le (p : LepraParams) (iVal : ℝ) :
    ‖cytokineLinOp p iVal‖ ≤ cytokineBaseRate p + cytokineInfRate p * |iVal| := by
  have hK : 0 ≤ cytokineBaseRate p + cytokineInfRate p * |iVal| := by
    unfold cytokineBaseRate cytokineInfRate; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun z ↦ ?_
  have hz (m : Fin 6) : |z m| ≤ ‖z‖ := abs_coord_le_norm z m
  have hpair (a b : ℝ) (m : Fin 6) :
      |a * iVal * z 0 - b * z m| ≤ (|b| + |a| * |iVal|) * ‖z‖ := by
    have ht := abs_sub (a * iVal * z 0) (b * z m); simp only [abs_mul] at ht
    have h1 := mul_le_mul_of_nonneg_left (hz 0) (mul_nonneg (abs_nonneg a) (abs_nonneg iVal))
    have h2 := mul_le_mul_of_nonneg_left (hz m) (abs_nonneg b)
    have hr : |a| * |iVal| * ‖z‖ + |b| * ‖z‖ = (|b| + |a| * |iVal|) * ‖z‖ := by ring
    linarith
  refine (norm_euclidean_le_sum_abs _).trans ?_
  rw [Fin.sum_univ_six]
  have h0 : |cytokineLinOp p iVal z 0| ≤
      (|p.muIgamma| + (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| +
        |p.deltaIgammaI15| + |p.deltaIgammaI17|) * |iVal|) * ‖z‖ := by
    rw [cytokineLinOp_apply_0]
    have t1 := abs_sub (-p.muIgamma * z 0 - p.deltaIgammaTalpha * iVal * z 1 -
      p.deltaIgammaI12 * iVal * z 3 - p.deltaIgammaI15 * iVal * z 4)
      (p.deltaIgammaI17 * iVal * z 5)
    have t2 := abs_sub (-p.muIgamma * z 0 - p.deltaIgammaTalpha * iVal * z 1 -
      p.deltaIgammaI12 * iVal * z 3) (p.deltaIgammaI15 * iVal * z 4)
    have t3 := abs_sub (-p.muIgamma * z 0 - p.deltaIgammaTalpha * iVal * z 1)
      (p.deltaIgammaI12 * iVal * z 3)
    have t4 := abs_sub (-p.muIgamma * z 0) (p.deltaIgammaTalpha * iVal * z 1)
    simp only [abs_mul, abs_neg] at t1 t2 t3 t4
    have b0 := mul_le_mul_of_nonneg_left (hz 0) (abs_nonneg p.muIgamma)
    have b1 := mul_le_mul_of_nonneg_left (hz 1) (by positivity : 0 ≤ |p.deltaIgammaTalpha| * |iVal|)
    have b3 := mul_le_mul_of_nonneg_left (hz 3) (by positivity : 0 ≤ |p.deltaIgammaI12| * |iVal|)
    have b4 := mul_le_mul_of_nonneg_left (hz 4) (by positivity : 0 ≤ |p.deltaIgammaI15| * |iVal|)
    have b5 := mul_le_mul_of_nonneg_left (hz 5) (by positivity : 0 ≤ |p.deltaIgammaI17| * |iVal|)
    have hr : |p.muIgamma| * ‖z‖ + |p.deltaIgammaTalpha| * |iVal| * ‖z‖ +
        |p.deltaIgammaI12| * |iVal| * ‖z‖ + |p.deltaIgammaI15| * |iVal| * ‖z‖ +
        |p.deltaIgammaI17| * |iVal| * ‖z‖ =
        (|p.muIgamma| + (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| +
          |p.deltaIgammaI15| + |p.deltaIgammaI17|) * |iVal|) * ‖z‖ := by ring
    linarith
  have h1 := cytokineLinOp_apply_1 p iVal z ▸ hpair p.betaTalpha p.muTalpha 1
  have h2 : |cytokineLinOp p iVal z 2| ≤ (|p.muI10| + |p.deltaI10Igamma|) * ‖z‖ := by
    rw [cytokineLinOp_apply_2]
    have ht := abs_sub (-p.deltaI10Igamma * z 0) (p.muI10 * z 2)
    simp only [abs_mul, abs_neg] at ht
    have b0 := mul_le_mul_of_nonneg_left (hz 0) (abs_nonneg p.deltaI10Igamma)
    have b2 := mul_le_mul_of_nonneg_left (hz 2) (abs_nonneg p.muI10)
    have hr : |p.deltaI10Igamma| * ‖z‖ + |p.muI10| * ‖z‖ =
      (|p.muI10| + |p.deltaI10Igamma|) * ‖z‖ := by ring
    linarith
  have h3 := cytokineLinOp_apply_3 p iVal z ▸ hpair p.betaI12 p.muI12 3
  have h4 := cytokineLinOp_apply_4 p iVal z ▸ hpair p.betaI15 p.muI15 4
  have h5 := cytokineLinOp_apply_5 p iVal z ▸ hpair p.betaI17 p.muI17 5
  have hsum_rhs :
      (|p.muIgamma| + (|p.deltaIgammaTalpha| + |p.deltaIgammaI12| +
          |p.deltaIgammaI15| + |p.deltaIgammaI17|) * |iVal|) * ‖z‖ +
        (|p.muTalpha| + |p.betaTalpha| * |iVal|) * ‖z‖ +
        (|p.muI10| + |p.deltaI10Igamma|) * ‖z‖ +
        (|p.muI12| + |p.betaI12| * |iVal|) * ‖z‖ +
        (|p.muI15| + |p.betaI15| * |iVal|) * ‖z‖ +
        (|p.muI17| + |p.betaI17| * |iVal|) * ‖z‖ =
      (cytokineBaseRate p + cytokineInfRate p * |iVal|) * ‖z‖ := by
    unfold cytokineBaseRate cytokineInfRate; ring
  linarith

private def cytokineConstBound (p : LepraParams) : ℝ :=
  |p.muIgamma * p.qIgamma| + |p.muTalpha * p.qTalpha| + |p.muI10 * p.qI10| +
    |p.muI12 * p.qI12| + |p.muI15 * p.qI15| + |p.muI17 * p.qI17|

private lemma norm_cytokineConstVec_le (p : LepraParams) (iVal : ℝ) :
    ‖cytokineConstVec p iVal‖ ≤
      cytokineConstBound p + (|p.alphaIgamma| + |p.alphaI10|) * |iVal| := by
  refine (norm_euclidean_le_sum_abs _).trans ?_
  rw [Fin.sum_univ_six]
  have hev0 : cytokineConstVec p iVal 0 = p.alphaIgamma * iVal + p.muIgamma * p.qIgamma := rfl
  have hev1 : cytokineConstVec p iVal 1 = p.muTalpha * p.qTalpha := rfl
  have hev2 : cytokineConstVec p iVal 2 = p.alphaI10 * iVal + p.muI10 * p.qI10 := rfl
  have hev3 : cytokineConstVec p iVal 3 = p.muI12 * p.qI12 := rfl
  have hev4 : cytokineConstVec p iVal 4 = p.muI15 * p.qI15 := rfl
  have hev5 : cytokineConstVec p iVal 5 = p.muI17 * p.qI17 := rfl
  rw [hev0, hev1, hev2, hev3, hev4, hev5]
  have ha0 := abs_add_le (p.alphaIgamma * iVal) (p.muIgamma * p.qIgamma)
  have ha2 := abs_add_le (p.alphaI10 * iVal) (p.muI10 * p.qI10)
  rw [abs_mul] at ha0 ha2
  unfold cytokineConstBound; linarith

private lemma continuous_cytokineLinOp (p : LepraParams) : Continuous (cytokineLinOp p) := by
  refine ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 6)) (Fin 6 → ℝ)
      (EuclideanSpace ℝ (Fin 6))
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap) |>.continuous.comp ?_
  refine continuous_clm_apply.mpr fun z ↦ continuous_pi fun j ↦ ?_
  fin_cases j
  · change Continuous fun r : ℝ ↦ -p.muIgamma * z 0 - p.deltaIgammaTalpha * r * z 1 -
      p.deltaIgammaI12 * r * z 3 - p.deltaIgammaI15 * r * z 4 - p.deltaIgammaI17 * r * z 5
    fun_prop
  · change Continuous fun r : ℝ ↦ p.betaTalpha * r * z 0 - p.muTalpha * z 1; fun_prop
  · change Continuous fun r : ℝ ↦ -p.deltaI10Igamma * z 0 - p.muI10 * z 2; fun_prop
  · change Continuous fun r : ℝ ↦ p.betaI12 * r * z 0 - p.muI12 * z 3; fun_prop
  · change Continuous fun r : ℝ ↦ p.betaI15 * r * z 0 - p.muI15 * z 4; fun_prop
  · change Continuous fun r : ℝ ↦ p.betaI17 * r * z 0 - p.muI17 * z 5; fun_prop

private lemma continuous_cytokineConstVec (p : LepraParams) : Continuous (cytokineConstVec p) := by
  rw [show cytokineConstVec p = (EuclideanSpace.equiv (Fin 6) ℝ).symm ∘
    fun r : ℝ ↦ fun j : Fin 6 ↦ cytokineConstVec p r j by ext r j; rfl]
  refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  fin_cases j <;> first
    | (change Continuous fun r : ℝ ↦ p.alphaIgamma * r + p.muIgamma * p.qIgamma; fun_prop)
    | (change Continuous fun r : ℝ ↦ p.alphaI10 * r + p.muI10 * p.qI10; fun_prop)
    | exact continuous_const

private def clampScalar (hi : ℝ) (r : ℝ) : ℝ := max 0 (min hi r)

private lemma clampScalar_mem {hi : ℝ} (hhi : 0 ≤ hi) (r : ℝ) :
    0 ≤ clampScalar hi r ∧ clampScalar hi r ≤ hi :=
  ⟨le_max_left _ _, max_le hhi (min_le_left _ _)⟩

private lemma clampScalar_eq_of_mem {hi r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ hi) :
    clampScalar hi r = r := by rw [clampScalar, min_eq_right h1, max_eq_right h0]

private lemma abs_clampScalar_sub_le (hi r1 r2 : ℝ) :
    |clampScalar hi r1 - clampScalar hi r2| ≤ |r1 - r2| := by
  have h : LipschitzWith 1 (clampScalar hi) := (LipschitzWith.id.const_min hi).const_max 0
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h.dist_le_mul r1 r2

private def fPopVec (p : LepraParams) (mSI mB : ℝ) (u : Control)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let infTerm := p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2)
  WithLp.toLp 2
    ![p.omega - infTerm - (p.gamma + p.mu1 + u ctrlD11 + u ctrlD21 - u ctrlD31) * y 0,
      infTerm - (p.delta + p.mu1 + u ctrlD12 + u ctrlD22) * y 1,
      (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * y 1 - (p.y + p.mu2 + (u ctrlD13) ^ 2) * y 2]

private lemma fPopVec_apply_0 (p : LepraParams) (mSI mB : ℝ) (u : Control)
    (y : EuclideanSpace ℝ (Fin 3)) :
    fPopVec p mSI mB u y 0 = p.omega - p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2) -
      (p.gamma + p.mu1 + u ctrlD11 + u ctrlD21 - u ctrlD31) * y 0 := rfl
private lemma fPopVec_apply_1 (p : LepraParams) (mSI mB : ℝ) (u : Control)
    (y : EuclideanSpace ℝ (Fin 3)) :
    fPopVec p mSI mB u y 1 = p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2) -
      (p.delta + p.mu1 + u ctrlD12 + u ctrlD22) * y 1 := rfl
private lemma fPopVec_apply_2 (p : LepraParams) (mSI mB : ℝ) (u : Control)
    (y : EuclideanSpace ℝ (Fin 3)) :
    fPopVec p mSI mB u y 2 = (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * y 1 -
      (p.y + p.mu2 + (u ctrlD13) ^ 2) * y 2 := rfl

private def kPopBound (p : LepraParams) (dMax : Control) (mSI mB : ℝ) : ℝ :=
  2 * p.beta * (mSI + mB) + p.gamma + 2 * p.mu1 + p.delta + p.alpha + p.y + p.mu2 +
    dMax ctrlD11 + dMax ctrlD21 + dMax ctrlD31 + dMax ctrlD12 + dMax ctrlD22 +
    (dMax ctrlD13) ^ 2

private lemma isCaratheodoryLipschitzOn_fPopVec {p : LepraParams} (hp : p.HasNonnegRates)
    {T mSI mB : ℝ} (hT : 0 ≤ T) (hmSI_nn : 0 ≤ mSI) (hmB_nn : 0 ≤ mB)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {uClamp : ℝ → Control} (huC_meas : AEStronglyMeasurable uClamp (volume.restrict (Icc 0 T)))
    (huC_box : ∀ t : ℝ, uClamp t ∈ controlBox dMax) :
    ODE.IsCaratheodoryLipschitzOn (fun t y ↦ fPopVec p mSI mB (uClamp t) y) 0 T
      (fun _ ↦ kPopBound p dMax mSI mB) := by
  rcases hp with ⟨_hω, hβ, hγ, hμ1, hδ, hα, hy, hμ2⟩
  have hkPop_nn : 0 ≤ kPopBound p dMax mSI mB := by
    unfold kPopBound
    positivity [hdMax ctrlD11, hdMax ctrlD21, hdMax ctrlD31, hdMax ctrlD12, hdMax ctrlD22]
  have hg_cont (y : EuclideanSpace ℝ (Fin 3)) :
      Continuous (fun u : Control ↦ fPopVec p mSI mB u y) := by
    rw [show (fun u : Control ↦ fPopVec p mSI mB u y) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun u : Control ↦
        ![fPopVec p mSI mB u y 0, fPopVec p mSI mB u y 1, fPopVec p mSI mB u y 2] by
      ext u j; fin_cases j <;> rfl]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
    have hu_k (k : Fin 8) : Continuous (fun u : Control ↦ u k) := continuous_apply k
    fin_cases j
    · change Continuous fun u : Control ↦ fPopVec p mSI mB u y 0
      simp only [fPopVec_apply_0]; fun_prop
    · change Continuous fun u : Control ↦ fPopVec p mSI mB u y 1
      simp only [fPopVec_apply_1]; fun_prop
    · change Continuous fun u : Control ↦ fPopVec p mSI mB u y 2
      simp only [fPopVec_apply_2]; fun_prop
  have hf0_int : IntegrableOn (fun t ↦ fPopVec p mSI mB (uClamp t) 0) (Icc 0 T) := by
    rw [show (fun t ↦ fPopVec p mSI mB (uClamp t) 0) = fun _ ↦ WithLp.toLp 2 ![p.omega, 0, 0] by
      ext t j; have hc0 := clampScalar_eq_of_mem le_rfl hmSI_nn
      fin_cases j <;> simp [fPopVec, hc0]]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hkPop_nn,
    fun y ↦ (hg_cont y).comp_aestronglyMeasurable huC_meas, hf0_int,
    Eventually.of_forall fun t y z ↦ ?_⟩
  have hyz (m : Fin 3) : |y m - z m| ≤ ‖y - z‖ := abs_coord_le_norm (y - z) m
  have habs_sub_mul {A B c d C : ℝ} (hC : 0 ≤ C) (hA : |A| ≤ B * ‖y - z‖)
      (hc : |c| ≤ C) (hd : |d| ≤ ‖y - z‖) : |A - c * d| ≤ (B + C) * ‖y - z‖ := by
    have htri := abs_sub A (c * d); rw [abs_mul] at htri
    have hcd := mul_le_mul hc hd (abs_nonneg d) hC
    have hrhs : B * ‖y - z‖ + C * ‖y - z‖ = (B + C) * ‖y - z‖ := by ring
    linarith
  have hinf_diff :
      |p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2) -
        p.beta * clampScalar mSI (z 0) * clampScalar mB (z 2)| ≤
        p.beta * (mB + mSI) * ‖y - z‖ := by
    rw [show p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2) -
        p.beta * clampScalar mSI (z 0) * clampScalar mB (z 2) =
        p.beta * clampScalar mB (y 2) * (clampScalar mSI (y 0) - clampScalar mSI (z 0)) +
        p.beta * clampScalar mSI (z 0) * (clampScalar mB (y 2) - clampScalar mB (z 2)) by ring]
    have hb1 := clampScalar_mem hmB_nn (y 2)
    have hb2 := clampScalar_mem hmSI_nn (z 0)
    have hl0 := (abs_clampScalar_sub_le mSI (y 0) (z 0)).trans (hyz 0)
    have hl2 := (abs_clampScalar_sub_le mB (y 2) (z 2)).trans (hyz 2)
    have ht := abs_add_le
      (p.beta * clampScalar mB (y 2) * (clampScalar mSI (y 0) - clampScalar mSI (z 0)))
      (p.beta * clampScalar mSI (z 0) * (clampScalar mB (y 2) - clampScalar mB (z 2)))
    simp only [abs_mul, abs_of_nonneg hβ, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1] at ht
    have p1 := mul_le_mul (mul_le_mul_of_nonneg_left hb1.2 hβ) hl0
      (abs_nonneg _) (mul_nonneg hβ hmB_nn)
    have p2 := mul_le_mul (mul_le_mul_of_nonneg_left hb2.2 hβ) hl2
      (abs_nonneg _) (mul_nonneg hβ hmSI_nn)
    have hr : p.beta * mB * ‖y - z‖ + p.beta * mSI * ‖y - z‖ = p.beta * (mB + mSI) * ‖y - z‖ := by
      ring
    linarith
  have hu_t := huC_box t
  refine (norm_euclidean_le_sum_abs _).trans ?_
  rw [Fin.sum_univ_three]
  have hc0 : |(fPopVec p mSI mB (uClamp t) y - fPopVec p mSI mB (uClamp t) z) 0| ≤
      (p.beta * (mB + mSI) + (p.gamma + p.mu1 + dMax ctrlD11 + dMax ctrlD21 + dMax ctrlD31)) *
        ‖y - z‖ := by
    rw [show (fPopVec p mSI mB (uClamp t) y - fPopVec p mSI mB (uClamp t) z) 0 =
        -(p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2) -
          p.beta * clampScalar mSI (z 0) * clampScalar mB (z 2)) -
        (p.gamma + p.mu1 + uClamp t ctrlD11 + uClamp t ctrlD21 - uClamp t ctrlD31) *
          (y 0 - z 0) by
      change fPopVec p mSI mB (uClamp t) y 0 - fPopVec p mSI mB (uClamp t) z 0 = _
      rw [fPopVec_apply_0, fPopVec_apply_0]; ring]
    refine habs_sub_mul (by linarith [hdMax ctrlD11, hdMax ctrlD21, hdMax ctrlD31])
      (by rwa [abs_neg]) ?_ (hyz 0)
    rw [abs_le]; constructor <;>
      linarith [(hu_t ctrlD11).1, (hu_t ctrlD11).2, (hu_t ctrlD21).1, (hu_t ctrlD21).2,
        (hu_t ctrlD31).1, (hu_t ctrlD31).2, hdMax ctrlD11, hdMax ctrlD21, hdMax ctrlD31]
  have hc1 : |(fPopVec p mSI mB (uClamp t) y - fPopVec p mSI mB (uClamp t) z) 1| ≤
      (p.beta * (mB + mSI) + (p.delta + p.mu1 + dMax ctrlD12 + dMax ctrlD22)) * ‖y - z‖ := by
    rw [show (fPopVec p mSI mB (uClamp t) y - fPopVec p mSI mB (uClamp t) z) 1 =
        (p.beta * clampScalar mSI (y 0) * clampScalar mB (y 2) -
          p.beta * clampScalar mSI (z 0) * clampScalar mB (z 2)) -
        (p.delta + p.mu1 + uClamp t ctrlD12 + uClamp t ctrlD22) * (y 1 - z 1) by
      change fPopVec p mSI mB (uClamp t) y 1 - fPopVec p mSI mB (uClamp t) z 1 = _
      rw [fPopVec_apply_1, fPopVec_apply_1]; ring]
    refine habs_sub_mul (by linarith [hdMax ctrlD12, hdMax ctrlD22]) hinf_diff ?_ (hyz 1)
    rw [abs_of_nonneg (by linarith [(hu_t ctrlD12).1, (hu_t ctrlD22).1])]
    linarith [(hu_t ctrlD12).2, (hu_t ctrlD22).2]
  have hc2 : |(fPopVec p mSI mB (uClamp t) y - fPopVec p mSI mB (uClamp t) z) 2| ≤
      (p.alpha + (p.y + p.mu2 + (dMax ctrlD13) ^ 2)) * ‖y - z‖ := by
    rw [show (fPopVec p mSI mB (uClamp t) y - fPopVec p mSI mB (uClamp t) z) 2 =
        (p.alpha - (uClamp t ctrlD23) ^ 2 - uClamp t ctrlD33) * (y 1 - z 1) -
        (p.y + p.mu2 + (uClamp t ctrlD13) ^ 2) * (y 2 - z 2) by
      change fPopVec p mSI mB (uClamp t) y 2 - fPopVec p mSI mB (uClamp t) z 2 = _
      rw [fPopVec_apply_2, fPopVec_apply_2]; ring]
    have hsq23 := sq_le_sq_of_nonneg (hu_t ctrlD23).1 (hu_t ctrlD23).2
    have hcoeffB_abs : |p.alpha - (uClamp t ctrlD23) ^ 2 - uClamp t ctrlD33| ≤ p.alpha := by
      rw [abs_of_nonneg (by linarith [(hu_t ctrlD33).2])]
      linarith [sq_nonneg (uClamp t ctrlD23), (hu_t ctrlD33).1]
    refine habs_sub_mul (by positivity) ?_ ?_ (hyz 2)
    · rw [abs_mul]; exact mul_le_mul hcoeffB_abs (hyz 1) (abs_nonneg _) hα
    · rw [abs_of_nonneg (by positivity)]
      linarith [sq_le_sq_of_nonneg (hu_t ctrlD13).1 (hu_t ctrlD13).2]
  have hsum_k :
      (p.beta * (mB + mSI) + (p.gamma + p.mu1 + dMax ctrlD11 + dMax ctrlD21 + dMax ctrlD31)) *
          ‖y - z‖ +
        (p.beta * (mB + mSI) + (p.delta + p.mu1 + dMax ctrlD12 + dMax ctrlD22)) * ‖y - z‖ +
        (p.alpha + (p.y + p.mu2 + (dMax ctrlD13) ^ 2)) * ‖y - z‖ =
      kPopBound p dMax mSI mB * ‖y - z‖ := by unfold kPopBound; ring
  linarith

private lemma fPopVec_sol_nonneg {p : LepraParams} (hp : p.HasNonnegRates)
    {T mSI mB : ℝ} (hT : 0 ≤ T) (hmSI_nn : 0 ≤ mSI) (hmB_nn : 0 ≤ mB)
    {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {uClamp : ℝ → Control} (huC_box : ∀ t : ℝ, uClamp t ∈ controlBox dMax)
    {y0 : EuclideanSpace ℝ (Fin 3)} (hy0_nn : 0 ≤ y0 0 ∧ 0 ≤ y0 1 ∧ 0 ≤ y0 2)
    {yTraj : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy_ac : AbsolutelyContinuousOnInterval yTraj 0 T) (hy_init : yTraj 0 = y0)
    (hy_int : IntegrableOn (fun t ↦ fPopVec p mSI mB (uClamp t) (yTraj t)) (Icc 0 T))
    (hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt yTraj (fPopVec p mSI mB (uClamp t) (yTraj t)) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ yTraj t 0 ∧ 0 ≤ yTraj t 1 ∧ 0 ≤ yTraj t 2 := by
  rcases hp with ⟨hω, hβ, hγ, hμ1, hδ, hα, hy, hμ2⟩
  have hy_cont : ContinuousOn yTraj (Icc 0 T) := uIcc_of_le hT ▸ hy_ac.continuousOn'
  let proj3 (m : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj m
  have hy_coord_ac (m : Fin 3) : AbsolutelyContinuousOnInterval (fun t ↦ yTraj t m) 0 T :=
    (proj3 m).lipschitzWith.comp_absolutelyContinuousOnInterval hy_ac
  have hy_coord_deriv (m : Fin 3) : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ yTraj r m) (fPopVec p mSI mB (uClamp s) (yTraj s) m) s :=
    hy_deriv.mono fun s hds ↦ (proj3 m).hasFDerivAt.comp_hasDerivAt s hds
  have hy0_all : ∀ t ∈ Icc 0 T, 0 ≤ yTraj t 0 := by
    let e0 : ℝ → ℝ := fun t ↦ (min (yTraj t 0) 0) ^ 2
    let e0' : ℝ → ℝ := fun s ↦ 2 * min (yTraj s 0) 0 * fPopVec p mSI mB (uClamp s) (yTraj s) 0
    let k0 : ℝ := 2 * (p.gamma + p.mu1 + dMax ctrlD11 + dMax ctrlD21 + dMax ctrlD31)
    have he0_ac : AbsolutelyContinuousOnInterval e0 0 T :=
      (hy_coord_ac 0).comp_of_contDiffAt fun _ _ ↦ contDiff_sq_min_zero.contDiffAt
    have he0'_int : IntegrableOn e0' (Icc 0 T) :=
      integrableOn_continuousOn_mul
        (continuousOn_const.mul ((continuousOn_coord 0 hy_cont).inf continuousOn_const))
        (integrableOn_coord 0 hy_int)
    have he0_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt e0 (e0' s) s :=
      (hy_coord_deriv 0).mono fun _ hds ↦ hasDerivAt_sq_min_zero_comp hds
    have he0_le : ∀ᵐ s ∂volume.restrict (Icc 0 T), e0' s ≤ k0 * e0 s := by
      refine Eventually.of_forall fun s ↦ ?_
      dsimp only [e0', e0, k0]; rw [fPopVec_apply_0]
      set m : ℝ := min (yTraj s 0) 0
      have hm_le : m ≤ 0 := min_le_right _ _
      have hm_zero_mul : m * clampScalar mSI (yTraj s 0) = 0 := by
        rcases le_total (yTraj s 0) 0 with h | h
        · rw [clampScalar, min_eq_right (h.trans hmSI_nn), max_eq_left h, mul_zero]
        · simp [m, min_eq_right h]
      have hu_s := huC_box s
      have hterm1 : 2 * m * p.omega ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hω
      have hterm2 : 2 * m * (p.beta * clampScalar mSI (yTraj s 0) *
          clampScalar mB (yTraj s 2)) = 0 := by
        rw [show 2 * m * (p.beta * clampScalar mSI (yTraj s 0) * clampScalar mB (yTraj s 2)) =
          2 * p.beta * clampScalar mB (yTraj s 2) * (m * clampScalar mSI (yTraj s 0)) by ring,
          hm_zero_mul, mul_zero]
      have hterm3 : -(2 * (p.gamma + p.mu1 + uClamp s ctrlD11 + uClamp s ctrlD21 -
          uClamp s ctrlD31)) * (m * yTraj s 0) ≤
          2 * (p.gamma + p.mu1 + dMax ctrlD11 + dMax ctrlD21 + dMax ctrlD31) * m ^ 2 := by
        rw [min_zero_mul_self]
        exact mul_le_mul_of_nonneg_right
          (by linarith [(hu_s ctrlD11).1, (hu_s ctrlD21).1, (hu_s ctrlD31).2,
            hdMax ctrlD11, hdMax ctrlD21, hdMax ctrlD31]) (sq_nonneg m)
      have hexp : 2 * m * (p.omega -
          p.beta * clampScalar mSI (yTraj s 0) * clampScalar mB (yTraj s 2) -
          (p.gamma + p.mu1 + uClamp s ctrlD11 + uClamp s ctrlD21 - uClamp s ctrlD31) *
            yTraj s 0) =
          2 * m * p.omega - 2 * m * (p.beta * clampScalar mSI (yTraj s 0) *
            clampScalar mB (yTraj s 2)) +
          (-(2 * (p.gamma + p.mu1 + uClamp s ctrlD11 + uClamp s ctrlD21 -
            uClamp s ctrlD31)) * (m * yTraj s 0)) := by ring
      linarith
    have he0_zero := eq_zero_of_ac_ae_hasDerivAt_le_mul hT (fun _ _ ↦ sq_nonneg _)
      (by simp [hy_init, min_eq_right hy0_nn.1]) he0_ac he0'_int he0_deriv he0_le
    exact fun t ht ↦ min_eq_right_iff.mp (sq_eq_zero_iff.mp (he0_zero t ht))
  let e12 : ℝ → ℝ := fun t ↦ (min (yTraj t 1) 0) ^ 2 + (min (yTraj t 2) 0) ^ 2
  let e12' : ℝ → ℝ := fun s ↦
    2 * min (yTraj s 1) 0 * fPopVec p mSI mB (uClamp s) (yTraj s) 1 +
      2 * min (yTraj s 2) 0 * fPopVec p mSI mB (uClamp s) (yTraj s) 2
  let k12 : ℝ := p.beta * mSI + p.alpha +
    2 * (p.delta + p.mu1 + dMax ctrlD12 + dMax ctrlD22 + p.y + p.mu2 + (dMax ctrlD13) ^ 2)
  have he12_ac : AbsolutelyContinuousOnInterval e12 0 T :=
    ((hy_coord_ac 1).comp_of_contDiffAt fun _ _ ↦ contDiff_sq_min_zero.contDiffAt).add
      ((hy_coord_ac 2).comp_of_contDiffAt fun _ _ ↦ contDiff_sq_min_zero.contDiffAt)
  have he12'_int : IntegrableOn e12' (Icc 0 T) :=
    (integrableOn_continuousOn_mul
      (continuousOn_const.mul ((continuousOn_coord 1 hy_cont).inf continuousOn_const))
      (integrableOn_coord 1 hy_int)).add
    (integrableOn_continuousOn_mul
      (continuousOn_const.mul ((continuousOn_coord 2 hy_cont).inf continuousOn_const))
      (integrableOn_coord 2 hy_int))
  have he12_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt e12 (e12' s) s :=
    ((hy_coord_deriv 1).and (hy_coord_deriv 2)).mono fun _ ⟨hd1, hd2⟩ ↦
      (hasDerivAt_sq_min_zero_comp hd1).add (hasDerivAt_sq_min_zero_comp hd2)
  have he12_le : ∀ᵐ s ∂volume.restrict (Icc 0 T), e12' s ≤ k12 * e12 s := by
    refine Eventually.of_forall fun s ↦ ?_
    dsimp only [e12', e12, k12]; rw [fPopVec_apply_1, fPopVec_apply_2]
    have hu_s := huC_box s
    have hc0_bnd := clampScalar_mem hmSI_nn (yTraj s 0)
    have hsq23 := sq_le_sq_of_nonneg (hu_s ctrlD23).1 (hu_s ctrlD23).2
    have hcoeffB_nn : 0 ≤ p.alpha - (uClamp s ctrlD23) ^ 2 - uClamp s ctrlD33 := by
      linarith [(hu_s ctrlD33).2]
    have hcoeffB_le : p.alpha - (uClamp s ctrlD23) ^ 2 - uClamp s ctrlD33 ≤ p.alpha := by
      linarith [sq_nonneg (uClamp s ctrlD23), (hu_s ctrlD33).1]
    set m1 : ℝ := min (yTraj s 1) 0
    set m2 : ℝ := min (yTraj s 2) 0
    have hm1_le : m1 ≤ 0 := min_le_right _ _
    have hm2_le : m2 ≤ 0 := min_le_right _ _
    have hm12_nn : 0 ≤ m1 * m2 := mul_nonneg_of_nonpos_of_nonpos hm1_le hm2_le
    have htwo_am {a A : ℝ} (hA : 0 ≤ A) (haA : a ≤ A) :
        2 * a * (m1 * m2) ≤ A * (m1 ^ 2 + m2 ^ 2) := by
      have h := mul_le_mul_of_nonneg_right haA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm12_nn)
      linarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq m1 m2) hA]
    have h2_clamp : m1 * clampScalar mB (yTraj s 2) ≤ m1 * m2 := by
      rcases le_total (yTraj s 2) 0 with h2 | h2
      · rw [clampScalar, min_eq_right (h2.trans hmB_nn), max_eq_left h2, mul_zero]; exact hm12_nn
      · rw [show m2 = 0 from min_eq_right h2, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hm1_le (clampScalar_mem hmB_nn _).1
    have hcross1 : 2 * m1 * (p.beta * clampScalar mSI (yTraj s 0) *
        clampScalar mB (yTraj s 2)) ≤ p.beta * mSI * (m1 ^ 2 + m2 ^ 2) := by
      have hs1 := mul_le_mul_of_nonneg_left h2_clamp
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hβ hc0_bnd.1))
      linarith [htwo_am (mul_nonneg hβ hmSI_nn) (mul_le_mul_of_nonneg_left hc0_bnd.2 hβ)]
    have hcross2 : 2 * m2 * ((p.alpha - (uClamp s ctrlD23) ^ 2 - uClamp s ctrlD33) *
        yTraj s 1) ≤ p.alpha * (m1 ^ 2 + m2 ^ 2) := by
      have h1 : m2 * yTraj s 1 ≤ m1 * m2 := by
        simpa only [mul_comm] using min_zero_mul_le_min_zero_mul_min_zero (u := yTraj s 2)
      have hs1 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcoeffB_nn)
      linarith [htwo_am hα hcoeffB_le]
    have hdiag1 := mul_le_mul_of_nonneg_right
      (by linarith [(hu_s ctrlD12).1, (hu_s ctrlD22).1, hdMax ctrlD12, hdMax ctrlD22] :
        -2 * (p.delta + p.mu1 + uClamp s ctrlD12 + uClamp s ctrlD22) ≤
          2 * (p.delta + p.mu1 + dMax ctrlD12 + dMax ctrlD22)) (sq_nonneg m1)
    have hdiag2 := mul_le_mul_of_nonneg_right
      (by linarith [sq_nonneg (uClamp s ctrlD13), sq_nonneg (dMax ctrlD13)] :
        -2 * (p.y + p.mu2 + (uClamp s ctrlD13) ^ 2) ≤
          2 * (p.y + p.mu2 + (dMax ctrlD13) ^ 2)) (sq_nonneg m2)
    have hexp1 : 2 * m1 * (p.beta * clampScalar mSI (yTraj s 0) * clampScalar mB (yTraj s 2) -
        (p.delta + p.mu1 + uClamp s ctrlD12 + uClamp s ctrlD22) * yTraj s 1) =
        2 * m1 * (p.beta * clampScalar mSI (yTraj s 0) * clampScalar mB (yTraj s 2)) +
          (-2 * (p.delta + p.mu1 + uClamp s ctrlD12 + uClamp s ctrlD22)) * (m1 * yTraj s 1) := by
      ring
    have hexp2 : 2 * m2 * ((p.alpha - (uClamp s ctrlD23) ^ 2 - uClamp s ctrlD33) * yTraj s 1 -
        (p.y + p.mu2 + (uClamp s ctrlD13) ^ 2) * yTraj s 2) =
        2 * m2 * ((p.alpha - (uClamp s ctrlD23) ^ 2 - uClamp s ctrlD33) * yTraj s 1) +
          (-2 * (p.y + p.mu2 + (uClamp s ctrlD13) ^ 2)) * (m2 * yTraj s 2) := by ring
    rw [hexp1, hexp2, min_zero_mul_self, min_zero_mul_self]
    have hpad1 : 0 ≤ 2 * (p.delta + p.mu1 + dMax ctrlD12 + dMax ctrlD22) * m2 ^ 2 :=
      mul_nonneg (by linarith [hdMax ctrlD12, hdMax ctrlD22]) (sq_nonneg m2)
    have hpad2 : 0 ≤ 2 * (p.y + p.mu2 + (dMax ctrlD13) ^ 2) * m1 ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg m1)
    linarith
  have he12_zero := eq_zero_of_ac_ae_hasDerivAt_le_mul hT
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by simp [hy_init, min_eq_right hy0_nn.2.1, min_eq_right hy0_nn.2.2])
    he12_ac he12'_int he12_deriv he12_le
  intro t ht
  have h0 := he12_zero t ht
  exact ⟨hy0_all t ht,
    min_eq_right_iff.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (min (yTraj t 2) 0)]) (sq_nonneg _))),
    min_eq_right_iff.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (min (yTraj t 1) 0)]) (sq_nonneg _)))⟩

private lemma pop_sum_rhs_le {p : LepraParams} (hp : p.HasNonnegRates) {dMax u : Control}
    (hdMax : ∀ k, 0 ≤ dMax k) (hu : u ∈ controlBox dMax) {infTerm sVal iVal : ℝ}
    (hs : 0 ≤ sVal) (hi : 0 ≤ iVal) :
    (p.omega - infTerm - (p.gamma + p.mu1 + u ctrlD11 + u ctrlD21 - u ctrlD31) * sVal) +
      (infTerm - (p.delta + p.mu1 + u ctrlD12 + u ctrlD22) * iVal) ≤
      p.omega + dMax ctrlD31 * (sVal + iVal) := by
  rcases hp with ⟨_, _, hγ, hμ1, hδ, _, _, _⟩
  have h1 := mul_nonneg (by linarith [(hu ctrlD11).1, (hu ctrlD21).1] :
    0 ≤ p.gamma + p.mu1 + u ctrlD11 + u ctrlD21) hs
  have h2 := mul_le_mul_of_nonneg_right (hu ctrlD31).2 hs
  have h3 := mul_nonneg (by linarith [(hu ctrlD12).1, (hu ctrlD22).1] :
    0 ≤ p.delta + p.mu1 + u ctrlD12 + u ctrlD22) hi
  have h4 := mul_nonneg (hdMax ctrlD31) hi
  linarith

private lemma pop_B_rhs_le {p : LepraParams} (hp : p.HasNonnegRates) {dMax u : Control}
    (hu : u ∈ controlBox dMax) {mSI iVal bVal : ℝ} (hi0 : 0 ≤ iVal) (hi_ub : iVal ≤ mSI)
    (hb0 : 0 ≤ bVal) :
    (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * iVal -
      (p.y + p.mu2 + (u ctrlD13) ^ 2) * bVal ≤ p.alpha * mSI + 0 * bVal := by
  rcases hp with ⟨_, _, _, _, _, hα, hy, hμ2⟩
  have h1 := mul_le_mul_of_nonneg_left hi_ub hα
  have h2 := mul_nonneg (add_nonneg (sq_nonneg (u ctrlD23)) (hu ctrlD33).1) hi0
  have h3 := mul_nonneg (by positivity : 0 ≤ p.y + p.mu2 + (u ctrlD13) ^ 2) hb0
  linarith

/-! ### Uniform $L^\infty$ bounds, Carathéodory well-posedness, and forward positivity -/

/-- **Uniform $L^\infty$ trajectory bound under nonnegative population compartments:** for
`p.HasNonnegRates`, `0 ≤ T`, `∀ k, 0 ≤ dMax k`, and any admissible trajectory `xTraj` satisfying
`IsNonnegPopTrajectory T xTraj` (without requiring `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`),
there exists an explicit constant `M ≥ 0` depending only on `(p, T, dMax, x0)` such that
`‖xTraj t‖ ≤ M` for all `t ∈ [0, T]`. -/
theorem exists_uniform_bound_of_nonneg_populations {p : LepraParams} (hp : p.HasNonnegRates)
    {T : ℝ} (hT : 0 ≤ T) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k) (x0 : State) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
      IsStateTrajectory p T x0 dCtrl xTraj → IsNonnegPopTrajectory T xTraj →
      ∀ t ∈ Icc 0 T, ‖xTraj t‖ ≤ M := by
  have ⟨hω, _hβ, _hγ, _hμ1, _hδ, hα, _hy, _hμ2⟩ := hp
  let c0SI : ℝ := max (x0 idxS + x0 idxI) 0
  have hc0SI_nn : 0 ≤ c0SI := le_max_right _ _
  let mSI : ℝ := (c0SI + p.omega * T) * Real.exp (dMax ctrlD31 * T)
  have hmSI_nn : 0 ≤ mSI := mul_nonneg (add_nonneg hc0SI_nn (by positivity)) (Real.exp_nonneg _)
  let c0B : ℝ := max (x0 idxB) 0
  have hc0B_nn : 0 ≤ c0B := le_max_right _ _
  let mB : ℝ := c0B + p.alpha * mSI * T
  have hmB_nn : 0 ≤ mB := add_nonneg hc0B_nn (by positivity)
  have hcb_nn : 0 ≤ cytokineBaseRate p := by unfold cytokineBaseRate; positivity
  have hci_nn : 0 ≤ cytokineInfRate p := by unfold cytokineInfRate; positivity
  have hcc_nn : 0 ≤ cytokineConstBound p := by unfold cytokineConstBound; positivity
  let kCyt : ℝ := cytokineBaseRate p + cytokineInfRate p * mSI
  have hkCyt_nn : 0 ≤ kCyt := add_nonneg hcb_nn (mul_nonneg hci_nn hmSI_nn)
  let cCyt : ℝ := cytokineConstBound p + (|p.alphaIgamma| + |p.alphaI10|) * mSI
  have hcCyt_nn : 0 ≤ cCyt := add_nonneg hcc_nn (by positivity)
  let mCyt : ℝ := (‖x0‖ + cCyt * T) * Real.exp (kCyt * T)
  have hmCyt_nn : 0 ≤ mCyt :=
    mul_nonneg (add_nonneg (norm_nonneg x0) (mul_nonneg hcCyt_nn hT)) (Real.exp_nonneg _)
  refine ⟨2 * mSI + mB + mCyt, by positivity, fun dCtrl hu xTraj hx hpop ↦ ?_⟩
  have hint := integrableOn_stateRHS p hx.1 hu
  have hSI_le : ∀ t ∈ Icc 0 T, xTraj t idxS + xTraj t idxI ≤ mSI := by
    refine gronwall_const_affine
      (u := fun t ↦ xTraj t idxS + xTraj t idxI)
      (g := fun s ↦ stateRHS p (xTraj s) (dCtrl s) idxS + stateRHS p (xTraj s) (dCtrl s) idxI)
      hT hc0SI_nn hω (hdMax ctrlD31)
      ((continuousOn_coord idxS hx.1).add (continuousOn_coord idxI hx.1))
      ((integrableOn_coord idxS hint).add (integrableOn_coord idxI hint))
      (fun t ht ↦ ?_) (fun s hs ↦ ?_)
    · have hi : IntervalIntegrable (fun s ↦ stateRHS p (xTraj s) (dCtrl s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hint.mono_set (Icc_subset_Icc_right ht.2))
      rw [coord_eq_add_intervalIntegral idxS hint ht (hx.2 t ht),
        coord_eq_add_intervalIntegral idxI hint ht (hx.2 t ht),
        intervalIntegral.integral_add (intervalIntegrable_coord idxS hi)
          (intervalIntegrable_coord idxI hi)]
      linarith [le_max_left (x0 idxS + x0 idxI) 0]
    · obtain ⟨hSs, hIs, _⟩ := hpop s hs
      have h := pop_sum_rhs_le hp hdMax (hu.2 s hs)
        (infTerm := p.beta * xTraj s idxS * xTraj s idxB) hSs hIs
      simp only [stateRHS_idxS, stateRHS_idxI]; linarith
  have hB_le : ∀ t ∈ Icc 0 T, xTraj t idxB ≤ mB := by
    have hgr := gronwall_const_affine
      (u := fun t ↦ xTraj t idxB) (g := fun s ↦ stateRHS p (xTraj s) (dCtrl s) idxB)
      hT hc0B_nn (mul_nonneg hα hmSI_nn) le_rfl
      (continuousOn_coord idxB hx.1) (integrableOn_coord idxB hint)
      (fun t ht ↦ ?_) (fun s hs ↦ ?_)
    · intro t ht; have h := hgr t ht
      simp only [zero_mul, Real.exp_zero, mul_one] at h; dsimp only [mB]; linarith
    · rw [coord_eq_add_intervalIntegral idxB hint ht (hx.2 t ht)]
      linarith [le_max_left (x0 idxB) 0]
    · obtain ⟨hSs, hIs, hBs⟩ := hpop s hs
      have h := pop_B_rhs_le hp (hu.2 s hs) hIs (by linarith [hSI_le s hs] : xTraj s idxI ≤ mSI) hBs
      simp only [stateRHS_idxB]; linarith
  have hz_le : ∀ t ∈ Icc 0 T, ‖projCyt (xTraj t)‖ ≤ mCyt := by
    refine gronwall_const_affine (u := fun t ↦ ‖projCyt (xTraj t)‖)
      (g := fun s ↦ ‖projCyt (stateRHS p (xTraj s) (dCtrl s))‖)
      hT (norm_nonneg x0) hcCyt_nn hkCyt_nn
      (projCyt.continuous.comp_continuousOn hx.1).norm (projCyt.integrable_comp hint).norm
      (fun t ht ↦ ?_) (fun s hs ↦ ?_)
    · rw [clm_apply_eq_add_intervalIntegral projCyt hint ht (hx.2 t ht)]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_projCyt_le x0) (intervalIntegral.norm_integral_le_integral_norm ht.1))
    · obtain ⟨hSs, hIs, _⟩ := hpop s hs
      have hIs_le : |xTraj s idxI| ≤ mSI := by rw [abs_of_nonneg hIs]; linarith [hSI_le s hs]
      rw [cytokine_rhs_eq p (xTraj s) (dCtrl s)]
      have h1 := (norm_add_le (cytokineLinOp p (xTraj s idxI) (projCyt (xTraj s)))
        (cytokineConstVec p (xTraj s idxI))).trans
        (add_le_add ((cytokineLinOp p (xTraj s idxI)).le_opNorm (projCyt (xTraj s))) le_rfl)
      have h2 := (norm_cytokineLinOp_le p (xTraj s idxI)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIs_le hci_nn))
      have h3 := (norm_cytokineConstVec_le p (xTraj s idxI)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIs_le (by positivity)))
      have h4 := add_le_add (mul_le_mul_of_nonneg_right h2 (norm_nonneg (projCyt (xTraj s)))) h3
      dsimp only [kCyt, cCyt] at *; linarith
  intro t ht; obtain ⟨hSt, hIt, hBt⟩ := hpop t ht
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_pop_add_projCyt (xTraj t)]
  have h0_sq := sq_le_sq_of_nonneg hSt (by linarith [hSI_le t ht] : xTraj t idxS ≤ mSI)
  have h1_sq := sq_le_sq_of_nonneg hIt (by linarith [hSI_le t ht] : xTraj t idxI ≤ mSI)
  have h2_sq := sq_le_sq_of_nonneg hBt (hB_le t ht)
  have hz_sq := sq_le_sq_of_nonneg (norm_nonneg _) (hz_le t ht)
  have hcross : 0 ≤ 2 * mSI ^ 2 + 4 * (mSI * mB) + 4 * (mSI * mCyt) + 2 * (mB * mCyt) := by
    positivity
  have hid : (2 * mSI + mB + mCyt) ^ 2 = mSI ^ 2 + mSI ^ 2 + mB ^ 2 + mCyt ^ 2 +
      (2 * mSI ^ 2 + 4 * (mSI * mB) + 4 * (mSI * mCyt) + 2 * (mB * mCyt)) := by ring
  linarith

/-- **Global Carathéodory existence and uniqueness under the replication-inhibition cap:**
for `p.HasNonnegRates`, `0 ≤ T`, `∀ k, 0 ≤ dMax k`, `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`,
and `0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB`, every admissible control
`dCtrl ∈ admissibleControls T dMax` admits a global trajectory `xTraj` on `[0, T]` satisfying both
`IsStateTrajectory p T x0 dCtrl xTraj` and `IsNonnegPopTrajectory T xTraj`, unique on `[0, T]`. -/
theorem existsUnique_stateTrajectory {p : LepraParams} (hp : p.HasNonnegRates)
    {T : ℝ} (hT : 0 ≤ T) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB)
    {dCtrl : ℝ → Control} (hu : dCtrl ∈ admissibleControls T dMax) :
    ∃ xTraj : ℝ → State, IsStateTrajectory p T x0 dCtrl xTraj ∧ IsNonnegPopTrajectory T xTraj ∧
      ∀ yTraj : ℝ → State, IsStateTrajectory p T x0 dCtrl yTraj → EqOn yTraj xTraj (Icc 0 T) := by
  have ⟨hω, _hβ, _hγ, _hμ1, _hδ, hα, _hy, _hμ2⟩ := hp
  let mSI : ℝ := (x0 idxS + x0 idxI + p.omega * T) * Real.exp (dMax ctrlD31 * T)
  have hmSI_nn : 0 ≤ mSI :=
    mul_nonneg (add_nonneg (add_nonneg hx0_nn.1 hx0_nn.2.1) (by positivity)) (Real.exp_nonneg _)
  let mB : ℝ := x0 idxB + p.alpha * mSI * T
  have hmB_nn : 0 ≤ mB := add_nonneg hx0_nn.2.2 (by positivity)
  let uClamp : ℝ → Control := fun t ↦ clampControl dMax (dCtrl t)
  have huC_meas : AEStronglyMeasurable uClamp (volume.restrict (Icc 0 T)) :=
    (continuous_clampControl dMax).comp_aestronglyMeasurable hu.1
  have huC_box (t : ℝ) : uClamp t ∈ controlBox dMax := clampControl_mem_controlBox hdMax (dCtrl t)
  have huC_eq_on (t : ℝ) (ht : t ∈ Icc 0 T) : uClamp t = dCtrl t :=
    clampControl_eq_self_of_mem (hu.2 t ht)
  let fPop : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun t y ↦ fPopVec p mSI mB (uClamp t) y
  have hfPop_cara := isCaratheodoryLipschitzOn_fPopVec hp hT hmSI_nn hmB_nn hdMax hcap
    huC_meas huC_box
  let y0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x0 idxS, x0 idxI, x0 idxB]
  let yTraj : ℝ → EuclideanSpace ℝ (Fin 3) := hfPop_cara.forwardSol y0
  have hy_cont : ContinuousOn yTraj (Icc 0 T) := hfPop_cara.continuousOn_forwardSol y0
  have hy_int : IntegrableOn (fun t ↦ fPop t (yTraj t)) (Icc 0 T) :=
    hfPop_cara.integrableOn_comp hy_cont
  have hy_eq : ∀ t ∈ Icc 0 T, yTraj t = y0 + ∫ s in (0 : ℝ)..t, fPop s (yTraj s) :=
    hfPop_cara.forwardSol_eq_add_intervalIntegral y0
  have hy_nn := fPopVec_sol_nonneg hp hT hmSI_nn hmB_nn hdMax hcap huC_box hx0_nn
    (hfPop_cara.absolutelyContinuousOnInterval_forwardSol y0)
    (hfPop_cara.forwardSol_initial y0) hy_int (hfPop_cara.ae_hasDerivAt_forwardSol y0)
  have hySI_le : ∀ t ∈ Icc 0 T, yTraj t 0 + yTraj t 1 ≤ mSI := by
    refine gronwall_const_affine (u := fun t ↦ yTraj t 0 + yTraj t 1)
      (g := fun s ↦ fPop s (yTraj s) 0 + fPop s (yTraj s) 1)
      hT (add_nonneg hx0_nn.1 hx0_nn.2.1) hω (hdMax ctrlD31)
      ((continuousOn_coord 0 hy_cont).add (continuousOn_coord 1 hy_cont))
      ((integrableOn_coord 0 hy_int).add (integrableOn_coord 1 hy_int))
      (fun t ht ↦ ?_) (fun s hs ↦ ?_)
    · have hi : IntervalIntegrable (fun s ↦ fPop s (yTraj s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hy_int.mono_set (Icc_subset_Icc_right ht.2))
      rw [coord_eq_add_intervalIntegral 0 hy_int ht (hy_eq t ht),
        coord_eq_add_intervalIntegral 1 hy_int ht (hy_eq t ht),
        intervalIntegral.integral_add (intervalIntegrable_coord 0 hi)
          (intervalIntegrable_coord 1 hi)]
      have hy00 : y0 0 = x0 idxS := rfl; have hy01 : y0 1 = x0 idxI := rfl; linarith
    · obtain ⟨hy0s, hy1s, _⟩ := hy_nn s hs; dsimp only [fPop]; rw [fPopVec_apply_0, fPopVec_apply_1]
      exact pop_sum_rhs_le hp hdMax (huC_box s) hy0s hy1s
  have hyB_le : ∀ t ∈ Icc 0 T, yTraj t 2 ≤ mB := by
    have hgr := gronwall_const_affine (u := fun t ↦ yTraj t 2) (g := fun s ↦ fPop s (yTraj s) 2)
      hT hx0_nn.2.2 (mul_nonneg hα hmSI_nn) le_rfl
      (continuousOn_coord 2 hy_cont) (integrableOn_coord 2 hy_int)
      (fun t ht ↦ ?_) (fun s hs ↦ ?_)
    · intro t ht; have h := hgr t ht
      simp only [zero_mul, Real.exp_zero, mul_one] at h; dsimp only [mB]; linarith
    · rw [coord_eq_add_intervalIntegral 2 hy_int ht (hy_eq t ht)]; exact le_rfl
    · obtain ⟨hy0s, hy1s, hy2s⟩ := hy_nn s hs; dsimp only [fPop]; rw [fPopVec_apply_2]
      exact pop_B_rhs_le hp (huC_box s) hy1s (by linarith [hySI_le s hs] : yTraj s 1 ≤ mSI) hy2s
  let fCyt : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) := fun t z ↦
    cytokineLinOp p (yTraj t 1) z + cytokineConstVec p (yTraj t 1)
  have hcb_nn : 0 ≤ cytokineBaseRate p := by unfold cytokineBaseRate; positivity
  have hci_nn : 0 ≤ cytokineInfRate p := by unfold cytokineInfRate; positivity
  let kCyt : ℝ := cytokineBaseRate p + cytokineInfRate p * mSI
  have hkCyt_nn : 0 ≤ kCyt := add_nonneg hcb_nn (mul_nonneg hci_nn hmSI_nn)
  have hy1_cont := continuousOn_coord 1 hy_cont
  have hfCyt_cont (z : EuclideanSpace ℝ (Fin 6)) : ContinuousOn (fun t ↦ fCyt t z) (Icc 0 T) :=
    (((continuous_cytokineLinOp p).clm_apply continuous_const).comp_continuousOn hy1_cont).add
      ((continuous_cytokineConstVec p).comp_continuousOn hy1_cont)
  have hfCyt_cara : ODE.IsCaratheodoryLipschitzOn fCyt 0 T (fun _ ↦ kCyt) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hkCyt_nn,
      fun z ↦ (hfCyt_cont z).aestronglyMeasurable measurableSet_Icc,
      (hfCyt_cont 0).integrableOn_Icc, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z1 z2
    have hy1_abs : |yTraj t 1| ≤ mSI := by
      rw [abs_of_nonneg (hy_nn t ht).2.1]; linarith [(hy_nn t ht).1, hySI_le t ht]
    rw [show fCyt t z1 - fCyt t z2 = cytokineLinOp p (yTraj t 1) (z1 - z2) by
      simp only [fCyt, add_sub_add_right_eq_sub, map_sub]]
    refine ((cytokineLinOp p (yTraj t 1)).le_opNorm (z1 - z2)).trans
      (mul_le_mul_of_nonneg_right ((norm_cytokineLinOp_le p (yTraj t 1)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy1_abs hci_nn))) (norm_nonneg _))
  let z0 : EuclideanSpace ℝ (Fin 6) := projCyt x0
  let zTraj : ℝ → EuclideanSpace ℝ (Fin 6) := hfCyt_cara.forwardSol z0
  have hz_cont := hfCyt_cara.continuousOn_forwardSol z0
  have hz_eq : ∀ t ∈ Icc 0 T, zTraj t = z0 + ∫ s in (0 : ℝ)..t, fCyt s (zTraj s) :=
    hfCyt_cara.forwardSol_eq_add_intervalIntegral z0
  let xTraj : ℝ → State := fun t ↦ mkState (yTraj t 0) (yTraj t 1) (yTraj t 2)
    (zTraj t 0) (zTraj t 1) (zTraj t 2) (zTraj t 3) (zTraj t 4) (zTraj t 5)
  have hx_cont : ContinuousOn xTraj (Icc 0 T) := by
    rw [show xTraj = (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
      fun t ↦ ![yTraj t 0, yTraj t 1, yTraj t 2,
        zTraj t 0, zTraj t 1, zTraj t 2, zTraj t 3, zTraj t 4, zTraj t 5] by ext t j; rfl]
    refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ ?_)
    fin_cases j <;> first | exact continuousOn_coord _ hy_cont | exact continuousOn_coord _ hz_cont
  have hx_rhs_int := integrableOn_stateRHS p hx_cont hu
  have hy_eq_rhs : ∀ s ∈ Icc 0 T,
      fPop s (yTraj s) 0 = stateRHS p (xTraj s) (dCtrl s) idxS ∧
      fPop s (yTraj s) 1 = stateRHS p (xTraj s) (dCtrl s) idxI ∧
      fPop s (yTraj s) 2 = stateRHS p (xTraj s) (dCtrl s) idxB := by
    intro s hs; obtain ⟨h0_nn, _, h2_nn⟩ := hy_nn s hs
    have hc0 := clampScalar_eq_of_mem h0_nn (by linarith [hySI_le s hs] : yTraj s 0 ≤ mSI)
    have hc2 := clampScalar_eq_of_mem h2_nn (hyB_le s hs)
    have huc := huC_eq_on s hs
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fPop, xTraj]; rw [fPopVec_apply_0, hc0, hc2, huc, stateRHS_idxS]
      simp only [mkState_idxS, mkState_idxB]; ring
    · dsimp only [fPop, xTraj]; rw [fPopVec_apply_1, hc0, hc2, huc, stateRHS_idxI]
      simp only [mkState_idxS, mkState_idxI, mkState_idxB]; ring
    · dsimp only [fPop, xTraj]; rw [fPopVec_apply_2, huc, stateRHS_idxB]
      simp only [mkState_idxI, mkState_idxB]; ring
  have hz_eq_rhs (s : ℝ) : fCyt s (zTraj s) = projCyt (stateRHS p (xTraj s) (dCtrl s)) := by
    have hcyt := cytokine_rhs_eq p (xTraj s) (dCtrl s)
    have hx_eta : projCyt (xTraj s) = zTraj s := by ext j; fin_cases j <;> rfl
    rw [hcyt, hx_eta]; rfl
  have hx_state : IsStateTrajectory p T x0 dCtrl xTraj := by
    refine ⟨hx_cont, fun t ht ↦ ?_⟩
    let rhsInt : State := x0 + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) (dCtrl s)
    have hproj_x (j : Fin 9) :
        rhsInt j = x0 j + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) (dCtrl s) j :=
      coord_eq_add_intervalIntegral j hx_rhs_int ht rfl
    have hproj_y (m : Fin 3) : yTraj t m = y0 m + ∫ s in (0 : ℝ)..t, fPop s (yTraj s) m :=
      coord_eq_add_intervalIntegral m hy_int ht (hy_eq t ht)
    have hz_proj : zTraj t = projCyt rhsInt := by
      rw [hz_eq t ht, clm_apply_eq_add_intervalIntegral projCyt hx_rhs_int ht rfl]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ hz_eq_rhs s
    refine state_ext ?_ ?_ ?_
      (congrArg (fun v ↦ v 0) hz_proj) (congrArg (fun v ↦ v 1) hz_proj)
      (congrArg (fun v ↦ v 2) hz_proj) (congrArg (fun v ↦ v 3) hz_proj)
      (congrArg (fun v ↦ v 4) hz_proj) (congrArg (fun v ↦ v 5) hz_proj)
    · rw [hproj_x idxS]; exact (hproj_y 0).trans (congrArg (x0 idxS + ·)
        (intervalIntegral.integral_congr fun s hs ↦
          (hy_eq_rhs s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩).1))
    · rw [hproj_x idxI]; exact (hproj_y 1).trans (congrArg (x0 idxI + ·)
        (intervalIntegral.integral_congr fun s hs ↦
          (hy_eq_rhs s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩).2.1))
    · rw [hproj_x idxB]; exact (hproj_y 2).trans (congrArg (x0 idxB + ·)
        (intervalIntegral.integral_congr fun s hs ↦
          (hy_eq_rhs s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩).2.2))
  exact ⟨xTraj, hx_state, hy_nn, fun yTraj' hy ↦ eqOn_of_isStateTrajectory hT hu.1
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ norm_le_of_mem_controlBox (hu.2 t ht))
    hy hx_state⟩

/-- **Unconditional forward nonnegativity of `(S, I, B)` under the replication-inhibition cap:**
if `p.HasNonnegRates`, `0 ≤ T`, `∀ k, 0 ≤ dMax k`, `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`, and
`0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB`, then every Carathéodory trajectory on `[0, T]` with
`dCtrl ∈ admissibleControls T dMax` satisfies `IsNonnegPopTrajectory T xTraj`. -/
theorem nonneg_populations_of_isStateTrajectory {p : LepraParams} (hp : p.HasNonnegRates)
    {T : ℝ} (hT : 0 ≤ T) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB)
    {dCtrl : ℝ → Control} (hu : dCtrl ∈ admissibleControls T dMax)
    {xTraj : ℝ → State} (hx : IsStateTrajectory p T x0 dCtrl xTraj) :
    IsNonnegPopTrajectory T xTraj := by
  obtain ⟨xRef, _, hpop, huniq⟩ := existsUnique_stateTrajectory hp hT hdMax hcap hx0_nn hu
  intro t ht; rw [huniq xTraj hx ht]; exact hpop t ht

/-- **Strict forward positivity of `(S, I, B)` under the replication-inhibition cap:**
if `p.HasNonnegRates`, `0 ≤ T`, `∀ k, 0 ≤ dMax k`, `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`,
and `0 < x0 idxS ∧ 0 < x0 idxI ∧ 0 < x0 idxB`, then every Carathéodory trajectory on `[0, T]` with
`dCtrl ∈ admissibleControls T dMax` maintains `0 < xTraj t idxS`, `0 < xTraj t idxI`, and
`0 < xTraj t idxB` for all `t ∈ [0, T]`. -/
theorem pos_populations_of_isStateTrajectory {p : LepraParams} (hp : p.HasNonnegRates)
    {T : ℝ} (hT : 0 ≤ T) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_pos : 0 < x0 idxS ∧ 0 < x0 idxI ∧ 0 < x0 idxB)
    {dCtrl : ℝ → Control} (hu : dCtrl ∈ admissibleControls T dMax)
    {xTraj : ℝ → State} (hx : IsStateTrajectory p T x0 dCtrl xTraj) :
    ∀ t ∈ Icc 0 T, 0 < xTraj t idxS ∧ 0 < xTraj t idxI ∧ 0 < xTraj t idxB := by
  have hpop := nonneg_populations_of_isStateTrajectory hp hT hdMax hcap
    ⟨hx0_pos.1.le, hx0_pos.2.1.le, hx0_pos.2.2.le⟩ hu hx
  have ⟨hac, hx0_eq, hderiv⟩ :=
    (isStateTrajectory_iff_absolutelyContinuousOnInterval hT hu).mp hx
  have hint := integrableOn_stateRHS p hx.1 hu
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.1
  let M : ℝ := max Mx 0
  have hB_ub : ∀ s ∈ Icc 0 T, xTraj s idxB ≤ M := fun s hs ↦ (le_abs_self _).trans <|
    (abs_coord_le_norm (xTraj s) idxB).trans ((hMx s hs).trans (le_max_left Mx 0))
  let proj9 (j : Fin 9) : State →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcoord_ac (j : Fin 9) : AbsolutelyContinuousOnInterval (fun s ↦ xTraj s j) 0 T :=
    (proj9 j).lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hcoord_deriv (j : Fin 9) : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ xTraj r j) (stateRHS p (xTraj s) (dCtrl s) j) s :=
    hderiv.mono fun s hds ↦ (proj9 j).hasFDerivAt.comp_hasDerivAt s hds
  rcases hp with ⟨hω, hβ, _hγ, _hμ1, _hδ, _hα, _hy, _hμ2⟩
  let kS : ℝ := p.beta * M + p.gamma + p.mu1 + dMax ctrlD11 + dMax ctrlD21
  have hS_lb := mul_exp_neg_le_of_ae_hasDerivAt (K := kS) hT (hcoord_ac idxS)
    (integrableOn_coord idxS hint) (hcoord_deriv idxS) <|
    (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      have hSs := (hpop s hs).1; have hu_s := hu.2 s hs
      dsimp only [kS]; simp only [stateRHS_idxS]
      have h1 := mul_le_mul_of_nonneg_left (hB_ub s hs) (mul_nonneg hβ hSs)
      have h2 := mul_le_mul_of_nonneg_right (hu_s ctrlD11).2 hSs
      have h3 := mul_le_mul_of_nonneg_right (hu_s ctrlD21).2 hSs
      have h4 := mul_nonneg (hu_s ctrlD31).1 hSs; linarith
  let kI : ℝ := p.delta + p.mu1 + dMax ctrlD12 + dMax ctrlD22
  have hI_lb := mul_exp_neg_le_of_ae_hasDerivAt (K := kI) hT (hcoord_ac idxI)
    (integrableOn_coord idxI hint) (hcoord_deriv idxI) <|
    (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      obtain ⟨hSs, hIs, hBs⟩ := hpop s hs; have hu_s := hu.2 s hs
      dsimp only [kI]; simp only [stateRHS_idxI]
      have h1 := mul_nonneg (mul_nonneg hβ hSs) hBs
      have h2 := mul_le_mul_of_nonneg_right (hu_s ctrlD12).2 hIs
      have h3 := mul_le_mul_of_nonneg_right (hu_s ctrlD22).2 hIs; linarith
  let kB : ℝ := p.y + p.mu2 + (dMax ctrlD13) ^ 2
  have hB_lb := mul_exp_neg_le_of_ae_hasDerivAt (K := kB) hT (hcoord_ac idxB)
    (integrableOn_coord idxB hint) (hcoord_deriv idxB) <|
    (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      obtain ⟨_, hIs, hBs⟩ := hpop s hs; have hu_s := hu.2 s hs
      have hsq23 := sq_le_sq_of_nonneg (hu_s ctrlD23).1 (hu_s ctrlD23).2
      have hsq13 := sq_le_sq_of_nonneg (hu_s ctrlD13).1 (hu_s ctrlD13).2
      have hrep_nn : 0 ≤ p.alpha - (dCtrl s ctrlD23) ^ 2 - dCtrl s ctrlD33 := by
        linarith [(hu_s ctrlD33).2]
      dsimp only [kB]; simp only [stateRHS_idxB]
      have h1 := mul_nonneg hrep_nn hIs; have h2 := mul_le_mul_of_nonneg_right hsq13 hBs; linarith
  intro t ht
  exact ⟨(mul_pos (hx0_eq.symm ▸ hx0_pos.1) (Real.exp_pos _)).trans_le (hS_lb t ht),
    (mul_pos (hx0_eq.symm ▸ hx0_pos.2.1) (Real.exp_pos _)).trans_le (hI_lb t ht),
    (mul_pos (hx0_eq.symm ▸ hx0_pos.2.2) (Real.exp_pos _)).trans_le (hB_lb t ht)⟩

/-- **Uniform $L^\infty$ trajectory bound under the replication-inhibition cap:** if
`p.HasNonnegRates`, `0 ≤ T`, `∀ k, 0 ≤ dMax k`, `(dMax ctrlD23)^2 + dMax ctrlD33 ≤ p.alpha`, and
`0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB`, then there exists `M ≥ 0` bounding `‖xTraj t‖ ≤ M`
uniformly across all admissible controls `dCtrl ∈ admissibleControls T dMax` and all
`t ∈ [0, T]`. -/
theorem exists_uniform_bound_stateTrajectory {p : LepraParams} (hp : p.HasNonnegRates)
    {T : ℝ} (hT : 0 ≤ T) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hcap : (dMax ctrlD23) ^ 2 + dMax ctrlD33 ≤ p.alpha)
    {x0 : State} (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
      IsStateTrajectory p T x0 dCtrl xTraj → ∀ t ∈ Icc 0 T, ‖xTraj t‖ ≤ M := by
  obtain ⟨M, hM_nn, hM⟩ := exists_uniform_bound_of_nonneg_populations hp hT hdMax x0
  exact ⟨M, hM_nn, fun dCtrl hu xTraj hx ↦
    hM dCtrl hu xTraj hx (nonneg_populations_of_isStateTrajectory hp hT hdMax hcap hx0_nn hu hx)⟩

/-! ### Instantaneous Multi-Drug Therapy drug-mechanism monotonicity -/

/-- **Clofazimine protective monotonicity on susceptible Schwann cells:** when `0 < x idxS`,
increasing the Clofazimine immunosuppressive control `ctrlD31` (holding other drug controls fixed)
strictly increases the instantaneous growth rate `stateRHS p x · idxS`. -/
theorem stateRHS_idxS_strictMono_clofazimine (p : LepraParams) {x : State} (hx : 0 < x idxS)
    (u : Control) :
    StrictMono (fun d31 : ℝ ↦ stateRHS p x (Function.update u ctrlD31 d31) idxS) := by
  intro a b hab; simp only [stateRHS_idxS, Function.update_self]
  rw [Function.update_of_ne (by decide : ctrlD11 ≠ ctrlD31),
    Function.update_of_ne (by decide : ctrlD11 ≠ ctrlD31),
    Function.update_of_ne (by decide : ctrlD21 ≠ ctrlD31),
    Function.update_of_ne (by decide : ctrlD21 ≠ ctrlD31)]; nlinarith

/-- **Rifampin instantaneous reduction of susceptible Schwann cells:** when `0 < x idxS`,
increasing the Rifampin control `ctrlD11` (holding other drug controls fixed) strictly decreases
the instantaneous rate `stateRHS p x · idxS`. -/
theorem stateRHS_idxS_strictAnti_rifampin (p : LepraParams) {x : State} (hx : 0 < x idxS)
    (u : Control) :
    StrictAnti (fun d11 : ℝ ↦ stateRHS p x (Function.update u ctrlD11 d11) idxS) := by
  intro a b hab; simp only [stateRHS_idxS, Function.update_self]
  rw [Function.update_of_ne (by decide : ctrlD21 ≠ ctrlD11),
    Function.update_of_ne (by decide : ctrlD21 ≠ ctrlD11),
    Function.update_of_ne (by decide : ctrlD31 ≠ ctrlD11),
    Function.update_of_ne (by decide : ctrlD31 ≠ ctrlD11)]; nlinarith

/-- **Dapsone instantaneous direct reduction of susceptible Schwann cells:** when `0 < x idxS`,
increasing the Dapsone control `ctrlD21` (holding other drug controls fixed) strictly decreases
the instantaneous rate `stateRHS p x · idxS`. -/
theorem stateRHS_idxS_strictAnti_dapsone (p : LepraParams) {x : State} (hx : 0 < x idxS)
    (u : Control) :
    StrictAnti (fun d21 : ℝ ↦ stateRHS p x (Function.update u ctrlD21 d21) idxS) := by
  intro a b hab; simp only [stateRHS_idxS, Function.update_self]
  rw [Function.update_of_ne (by decide : ctrlD11 ≠ ctrlD21),
    Function.update_of_ne (by decide : ctrlD11 ≠ ctrlD21),
    Function.update_of_ne (by decide : ctrlD31 ≠ ctrlD21),
    Function.update_of_ne (by decide : ctrlD31 ≠ ctrlD21)]; nlinarith

/-- **MDT suppression of infected Schwann cells relative to zero control:** for `0 ≤ x idxI` and
any admissible dosage `u ∈ controlBox dMax`, `stateRHS p x u idxI ≤ stateRHS p x 0 idxI`. -/
theorem stateRHS_idxI_le_zeroControl (p : LepraParams) {x : State} {u dMax : Control}
    (hI : 0 ≤ x idxI) (hu : u ∈ controlBox dMax) :
    stateRHS p x u idxI ≤ stateRHS p x 0 idxI := by
  simp only [stateRHS_idxI, Pi.zero_apply, zero_mul, sub_zero]
  nlinarith [(hu ctrlD12).1, (hu ctrlD22).1]

/-- **Strict MDT suppression of infected Schwann cells:** when `0 < x idxI`, `u ∈ controlBox dMax`,
and `0 < u ctrlD12 + u ctrlD22`, `stateRHS p x u idxI < stateRHS p x 0 idxI`. -/
theorem stateRHS_idxI_lt_zeroControl (p : LepraParams) {x : State} {u dMax : Control}
    (hI : 0 < x idxI) (_hu : u ∈ controlBox dMax) (hact : 0 < u ctrlD12 + u ctrlD22) :
    stateRHS p x u idxI < stateRHS p x 0 idxI := by
  simp only [stateRHS_idxI, Pi.zero_apply, zero_mul, sub_zero]; nlinarith

/-- **MDT suppression of bacterial load relative to zero control:** for `0 ≤ x idxI`, `0 ≤ x idxB`,
and any admissible dosage `u ∈ controlBox dMax`, `stateRHS p x u idxB ≤ stateRHS p x 0 idxB`. -/
theorem stateRHS_idxB_le_zeroControl (p : LepraParams) {x : State} {u dMax : Control}
    (hI : 0 ≤ x idxI) (hB : 0 ≤ x idxB) (hu : u ∈ controlBox dMax) :
    stateRHS p x u idxB ≤ stateRHS p x 0 idxB := by
  simp only [stateRHS_idxB, Pi.zero_apply, sq, zero_mul, sub_zero]
  nlinarith [mul_self_nonneg (u ctrlD23), (hu ctrlD33).1, mul_self_nonneg (u ctrlD13)]

/-- **Strict MDT suppression of bacterial load:** for `0 ≤ x idxI`, `0 ≤ x idxB`, and
`u ∈ controlBox dMax`, if either `0 < x idxI ∧ 0 < (u ctrlD23)^2 + u ctrlD33` (active Dapsone or
Clofazimine replication inhibition) or `0 < x idxB ∧ 0 < u ctrlD13` (active Rifampin bactericidal
killing), then `stateRHS p x u idxB < stateRHS p x 0 idxB`. -/
theorem stateRHS_idxB_lt_zeroControl (p : LepraParams) {x : State} {u dMax : Control}
    (hI : 0 ≤ x idxI) (hB : 0 ≤ x idxB) (hu : u ∈ controlBox dMax)
    (hact : (0 < x idxI ∧ 0 < (u ctrlD23) ^ 2 + u ctrlD33) ∨ (0 < x idxB ∧ 0 < u ctrlD13)) :
    stateRHS p x u idxB < stateRHS p x 0 idxB := by
  have hrep_nn := mul_nonneg (add_nonneg (sq_nonneg (u ctrlD23)) (hu ctrlD33).1) hI
  have hkill_nn := mul_nonneg (sq_nonneg (u ctrlD13)) hB
  have hdiff : stateRHS p x 0 idxB - stateRHS p x u idxB =
      ((u ctrlD23) ^ 2 + u ctrlD33) * x idxI + (u ctrlD13) ^ 2 * x idxB := by
    simp only [stateRHS_idxB, Pi.zero_apply]; ring
  rcases hact with ⟨hI_pos, hrep_pos⟩ | ⟨hB_pos, h13_pos⟩
  · linarith [mul_pos hrep_pos hI_pos]
  · linarith [mul_pos (sq_pos_of_pos h13_pos) hB_pos]

/-! ### Zero-control classical baseline and disease-free invariance -/

/-- **Global classical zero-control baseline trajectory:** for `p.HasNonnegRates`, `0 < T`, and
nonnegative initial populations `(S_0, I_0, B_0) ≥ 0`, there exists a classical $C^1$ trajectory
`xTraj` on `[0, T]` under zero drug intervention (`dCtrl = 0`) satisfying
`IsNonnegPopTrajectory T xTraj`, unique among all Carathéodory trajectories on `[0, T]`. -/
theorem exists_zeroControl_classicalTrajectory {p : LepraParams} (hp : p.HasNonnegRates)
    {T : ℝ} (hT : 0 < T) {x0 : State}
    (hx0_nn : 0 ≤ x0 idxS ∧ 0 ≤ x0 idxI ∧ 0 ≤ x0 idxB) :
    ∃ xTraj : ℝ → State, IsClassicalTrajectory p T x0 0 xTraj ∧ IsNonnegPopTrajectory T xTraj ∧
      ∀ yTraj : ℝ → State, IsStateTrajectory p T x0 0 yTraj → EqOn yTraj xTraj (Icc 0 T) := by
  have hdMax0 : ∀ k : Fin 8, 0 ≤ (0 : Control) k := fun _ ↦ le_rfl
  have hcap0 : ((0 : Control) ctrlD23) ^ 2 + (0 : Control) ctrlD33 ≤ p.alpha := by
    simpa using hp.2.2.2.2.2.1
  obtain ⟨xTraj, hx_state, hx_pop, huniq⟩ := existsUnique_stateTrajectory hp hT.le hdMax0 hcap0
    hx0_nn (zero_mem_admissibleControls hdMax0)
  exact ⟨xTraj, (isClassicalTrajectory_iff_isStateTrajectory hT continuousOn_const).mpr hx_state,
    hx_pop, huniq⟩

/-- **Disease-free $(I = B = 0)$ invariance under zero control:** if `x0 idxI = 0` and
`x0 idxB = 0`, then any Carathéodory trajectory under `dCtrl = 0` on `[0, T]` (`0 ≤ T`) maintains
`xTraj t idxI = 0` and `xTraj t idxB = 0` for all `t ∈ [0, T]`. -/
theorem diseaseFree_invariance_zeroControl {p : LepraParams} {T : ℝ} (hT : 0 ≤ T) {x0 : State}
    {xTraj : ℝ → State} (hx : IsStateTrajectory p T x0 0 xTraj)
    (hI0 : x0 idxI = 0) (hB0 : x0 idxB = 0) :
    ∀ t ∈ Icc 0 T, xTraj t idxI = 0 ∧ xTraj t idxB = 0 := by
  have hdMax0 : ∀ k : Fin 8, 0 ≤ (0 : Control) k := fun _ ↦ le_rfl
  have hint := integrableOn_stateRHS p hx.1 (zero_mem_admissibleControls hdMax0)
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.1
  let M : ℝ := max Mx 0
  have hM_nn : 0 ≤ M := le_max_right Mx 0
  let K : ℝ := |p.beta| * M + |p.delta + p.mu1| + |p.alpha| + |p.y + p.mu2|
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hiI_int : IntegrableOn (fun s ↦ |stateRHS p (xTraj s) 0 idxI|) (Icc 0 T) := by
    unfold IntegrableOn
    simpa only [Real.norm_eq_abs, Pi.zero_apply] using (integrableOn_coord idxI hint).norm
  have hiB_int : IntegrableOn (fun s ↦ |stateRHS p (xTraj s) 0 idxB|) (Icc 0 T) := by
    unfold IntegrableOn
    simpa only [Real.norm_eq_abs, Pi.zero_apply] using (integrableOn_coord idxB hint).norm
  have hgr := gronwall_const_affine (u := fun t ↦ |xTraj t idxI| + |xTraj t idxB|)
    (g := fun s ↦ |stateRHS p (xTraj s) 0 idxI| + |stateRHS p (xTraj s) 0 idxB|)
    hT le_rfl le_rfl hK_nn
    (((continuousOn_coord idxI hx.1).abs).add ((continuousOn_coord idxB hx.1).abs))
    (hiI_int.add hiB_int) (fun t ht ↦ ?_) (fun s hs ↦ ?_)
  · intro t ht
    have h0 : |xTraj t idxI| + |xTraj t idxB| ≤ 0 := by
      simpa only [zero_mul, add_zero] using hgr t ht
    exact ⟨abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (xTraj t idxB)]) (abs_nonneg _)),
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (xTraj t idxI)]) (abs_nonneg _))⟩
  · rw [zero_add]
    have hiI_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hiI_int.mono_set (Icc_subset_Icc_right ht.2))
    have hiB_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hiB_int.mono_set (Icc_subset_Icc_right ht.2))
    have hIt : xTraj t idxI = ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) 0 idxI := by
      have h1 := coord_eq_add_intervalIntegral idxI hint ht (hx.2 t ht)
      change xTraj t idxI = x0 idxI + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) 0 idxI at h1
      rwa [hI0, zero_add] at h1
    have hBt : xTraj t idxB = ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) 0 idxB := by
      have h1 := coord_eq_add_intervalIntegral idxB hint ht (hx.2 t ht)
      change xTraj t idxB = x0 idxB + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) 0 idxB at h1
      rwa [hB0, zero_add] at h1
    have hnormI : |xTraj t idxI| ≤ ∫ s in (0 : ℝ)..t, |stateRHS p (xTraj s) 0 idxI| := by
      rw [hIt, ← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hnormB : |xTraj t idxB| ≤ ∫ s in (0 : ℝ)..t, |stateRHS p (xTraj s) 0 idxB| := by
      rw [hBt, ← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
    rw [intervalIntegral.integral_add hiI_t hiB_t]; linarith
  · have hSs : |xTraj s idxS| ≤ M :=
      (abs_coord_le_norm (xTraj s) idxS).trans ((hMx s hs).trans (le_max_left Mx 0))
    have hbI : |stateRHS p (xTraj s) 0 idxI| ≤
        |p.beta| * M * |xTraj s idxB| + |p.delta + p.mu1| * |xTraj s idxI| := by
      rw [show stateRHS p (xTraj s) 0 idxI =
          p.beta * xTraj s idxS * xTraj s idxB - (p.delta + p.mu1) * xTraj s idxI by
        simp [stateRHS_idxI]; ring]
      have ht := abs_sub (p.beta * xTraj s idxS * xTraj s idxB) ((p.delta + p.mu1) * xTraj s idxI)
      simp only [abs_mul] at ht
      have hp1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSs (abs_nonneg p.beta))
        (abs_nonneg (xTraj s idxB))
      linarith
    have hbB : |stateRHS p (xTraj s) 0 idxB| ≤
        |p.alpha| * |xTraj s idxI| + |p.y + p.mu2| * |xTraj s idxB| := by
      rw [show stateRHS p (xTraj s) 0 idxB =
          p.alpha * xTraj s idxI - (p.y + p.mu2) * xTraj s idxB by simp [stateRHS_idxB]; ring]
      simpa only [abs_mul] using abs_sub (p.alpha * xTraj s idxI) ((p.y + p.mu2) * xTraj s idxB)
    have hpad1 : 0 ≤ |p.beta| * M * |xTraj s idxI| := by positivity
    have hpad2 : 0 ≤ |p.delta + p.mu1| * |xTraj s idxB| := by positivity
    have hpad3 : 0 ≤ |p.alpha| * |xTraj s idxB| := by positivity
    have hpad4 : 0 ≤ |p.y + p.mu2| * |xTraj s idxI| := by positivity
    dsimp only [K]; linarith

end Papers.arxiv_2306_01427
