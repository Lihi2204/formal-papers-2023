module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12327.GalerkinConvergence
public import Papers.arxiv_2304_12327.MixedEffectsModel
public import Papers.arxiv_2304_12327.TransdermalSystem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Linear Spline Galerkin Subspaces and Verification of C1

Constructs the finite-dimensional piecewise-linear spline subspaces $V^N \le V = H^1(0, 1;
\mathbb{C})$ on uniform partitions of $[0, 1]$, proves $O(1/N)$ nodal interpolation convergence
for $C^2$ functions and density of test functions in $H^1_0(0, 1)$ to establish approximation
condition (**C1**). (Packaging as `transdermalApproxSubspaces` and the end-to-end transdermal
application and `ParamBox` witness live in `TransdermalApplication.lean`.)

## Main declarations

* `Papers.arxiv_2304_12327.hatFn`, `Papers.arxiv_2304_12327.hatDeriv`,
  `Papers.arxiv_2304_12327.hatW1p`, `Papers.arxiv_2304_12327.transdermalSplineSubspace`,
  `Papers.arxiv_2304_12327.finiteDimensional_transdermalSplineSubspace`: uniform-grid linear
  hat basis functions in $W^{1,2}(0, 1; \mathbb{R})$ and finite-dimensional spline subspaces
  $V^N \le H^1(0, 1; \mathbb{C})$.
* `Papers.arxiv_2304_12327.exists_tendsto_transdermalSpline`: strong $H^1(0, 1; \mathbb{C})$
  approximation (**C1**) by linear splines.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6 (`\label{sec:6}`, condition **C1**) and
  Section 7 (`\label{sec:7}`, linear spline discretization on $(0, 1)$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### Linear Spline Subspaces $V^N$ and Verification of Approximation Condition C1 -/

section LinearSplines

/-- Standard piecewise-linear hat basis function $\phi_j^M(\eta) = \max(0, 1 - |M \eta - j|)$
on the uniform partition $\{0, 1/M, \dots, 1\}$ of $[0, 1]$ ($M \ge 1$). -/
@[expose] def hatFn (M : ℕ) (j : Fin (M + 1)) (η : ℝ) : ℝ :=
  max 0 (1 - |(M : ℝ) * η - (j : ℝ)|)

/-- Definitional unfolding of `hatFn`. -/
theorem hatFn_def (M : ℕ) (j : Fin (M + 1)) (η : ℝ) :
    hatFn M j η = max 0 (1 - |(M : ℝ) * η - (j : ℝ)|) := rfl

theorem hatFn_nonneg (M : ℕ) (j : Fin (M + 1)) (η : ℝ) : 0 ≤ hatFn M j η :=
  le_max_left 0 _

theorem hatFn_le_one (M : ℕ) (j : Fin (M + 1)) (η : ℝ) : hatFn M j η ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

/-- Kronecker-delta nodal property $\phi_j^M(k / M) = \delta_{jk}$ for $M \ge 1$. -/
theorem hatFn_node {M : ℕ} (hM : 0 < M) (j k : Fin (M + 1)) :
    hatFn M j ((k : ℝ) / (M : ℝ)) = if j = k then 1 else 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hatFn_def, mul_div_cancel₀ _ hM_ne]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]
    have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    have habs : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h1 : ((k : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_neg (by linarith)]; linarith
    exact max_eq_left (by linarith)

/-- Global `M`-Lipschitz continuity of `hatFn M j` on `ℝ`. -/
theorem lipschitzWith_hatFn (M : ℕ) (j : Fin (M + 1)) :
    LipschitzWith (M : ℝ≥0) (hatFn M j) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, hatFn_def, hatFn_def]
  have h1 : |max (0 : ℝ) (1 - |(M : ℝ) * x - (j : ℝ)|) -
      max (0 : ℝ) (1 - |(M : ℝ) * y - (j : ℝ)|)| ≤
      |(1 - |(M : ℝ) * x - (j : ℝ)|) - (1 - |(M : ℝ) * y - (j : ℝ)|)| :=
    (abs_max_sub_max_le_max 0 _ 0 _).trans (by simp)
  have h2 : |(1 - |(M : ℝ) * x - (j : ℝ)|) - (1 - |(M : ℝ) * y - (j : ℝ)|)| =
      |(|(M : ℝ) * y - (j : ℝ)| - |(M : ℝ) * x - (j : ℝ)|)| := by
    congr 1; ring
  have h3 : |(|(M : ℝ) * y - (j : ℝ)| - |(M : ℝ) * x - (j : ℝ)|)| ≤
      |((M : ℝ) * y - (j : ℝ)) - ((M : ℝ) * x - (j : ℝ))| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have h4 : |((M : ℝ) * y - (j : ℝ)) - ((M : ℝ) * x - (j : ℝ))| = (M : ℝ) * |x - y| := by
    rw [show ((M : ℝ) * y - (j : ℝ)) - ((M : ℝ) * x - (j : ℝ)) = -(M : ℝ) * (x - y) by ring,
      abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
  rw [NNReal.coe_natCast]
  linarith

/-- Piecewise-constant classical derivative of `hatFn M j` off the mesh nodes. -/
@[expose] def hatDeriv (M : ℕ) (j : Fin (M + 1)) (η : ℝ) : ℝ :=
  if (j : ℝ) - 1 < (M : ℝ) * η ∧ (M : ℝ) * η < (j : ℝ) then (M : ℝ)
  else if (j : ℝ) < (M : ℝ) * η ∧ (M : ℝ) * η < (j : ℝ) + 1 then -(M : ℝ)
  else 0

private lemma hasDerivAt_hatFn_of_not_node {M : ℕ} (j : Fin (M + 1)) {η : ℝ}
    (hn1 : (M : ℝ) * η ≠ (j : ℝ) - 1) (hn2 : (M : ℝ) * η ≠ (j : ℝ))
    (hn3 : (M : ℝ) * η ≠ (j : ℝ) + 1) :
    HasDerivAt (hatFn M j) (hatDeriv M j η) η := by
  have hcont_lin : Continuous (fun x : ℝ ↦ (M : ℝ) * x) := continuous_const.mul continuous_id
  rcases lt_or_gt_of_ne hn1 with hlt1 | hgt1
  · have hval : hatDeriv M j η = 0 := by
      rw [hatDeriv, ite_eq_right (fun h ↦ by linarith [h.1]),
        ite_eq_right (fun h ↦ by linarith [h.1])]
    rw [hval]
    refine (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage hcont_lin).mem_nhds hlt1] with x hx
    have hx' : (M : ℝ) * x < (j : ℝ) - 1 := hx
    rw [hatFn_def, max_eq_left]
    rw [abs_of_neg (by linarith)]; linarith
  · rcases lt_or_gt_of_ne hn2 with hlt2 | hgt2
    · have hval : hatDeriv M j η = (M : ℝ) := by
        rw [hatDeriv, ite_eq_left ⟨hgt1, hlt2⟩]
      rw [hval]
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - (j : ℝ) + (M : ℝ) * x) (M : ℝ) η := by
        simpa using ((hasDerivAt_id η).const_mul (M : ℝ)).const_add (1 - (j : ℝ))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_Ioo.preimage hcont_lin).mem_nhds ⟨hgt1, hlt2⟩)] with x hx
      rw [hatFn_def, abs_of_neg (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]
      ring
    · rcases lt_or_gt_of_ne hn3 with hlt3 | hgt3
      · have hval : hatDeriv M j η = -(M : ℝ) := by
          rw [hatDeriv, ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_left ⟨hgt2, hlt3⟩]
        rw [hval]
        have hd : HasDerivAt (fun x : ℝ ↦ 1 + (j : ℝ) - (M : ℝ) * x) (-(M : ℝ)) η := by
          simpa using (((hasDerivAt_id η).const_mul (M : ℝ)).const_sub (1 + (j : ℝ)))
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [((isOpen_Ioo.preimage hcont_lin).mem_nhds ⟨hgt2, hlt3⟩)] with x hx
        rw [hatFn_def, abs_of_pos (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]
        ring
      · have hval : hatDeriv M j η = 0 := by
          rw [hatDeriv, ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_right (fun h ↦ by linarith [h.2])]
        rw [hval]
        refine (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioi.preimage hcont_lin).mem_nhds hgt3] with x hx
        have hx' : (j : ℝ) + 1 < (M : ℝ) * x := hx
        rw [hatFn_def, max_eq_left]
        rw [abs_of_pos (by linarith)]; linarith

private lemma exists_hatW1p {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    ∃ u : TauCeti.W1p volume unitOpen 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict unitOpen] hatFn M j ∧
        TauCeti.W1p.gradient u =ᵐ[volume.restrict unitOpen] hatDeriv M j := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have : IsFiniteMeasure (volume.restrict (unitOpen : Set ℝ)) := ⟨by simp⟩
  have h_val_memLp : MemLp (hatFn M j) 2 (volume.restrict unitOpen) :=
    MemLp.of_bound (lipschitzWith_hatFn M j).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hatFn_nonneg M j η)]
        exact hatFn_le_one M j η)
  have h_deriv_meas : StronglyMeasurable (hatDeriv M j) := by
    unfold hatDeriv
    refine StronglyMeasurable.ite ?_ stronglyMeasurable_const
      (StronglyMeasurable.ite ?_ stronglyMeasurable_const stronglyMeasurable_const)
    · exact (isOpen_Ioi.preimage (continuous_const.mul continuous_id)).measurableSet.inter
        (isOpen_Iio.preimage (continuous_const.mul continuous_id)).measurableSet
    · exact (isOpen_Ioi.preimage (continuous_const.mul continuous_id)).measurableSet.inter
        (isOpen_Iio.preimage (continuous_const.mul continuous_id)).measurableSet
  have h_D_memLp : MemLp (fun η : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (hatDeriv M j η)) 2 (volume.restrict unitOpen) :=
    MemLp.of_bound
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
        h_deriv_meas.aestronglyMeasurable)
      (M : ℝ)
      (Eventually.of_forall fun η ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg M) fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg v)
        simp only [hatDeriv]
        split_ifs
        · rw [abs_of_nonneg (Nat.cast_nonneg M)]
        · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
        · rw [abs_zero]; exact Nat.cast_nonneg M)
  have h_ae : ∀ᵐ η ∂volume, η ∈ (unitOpen : Set ℝ) →
      HasFDerivAt (hatFn M j)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hatDeriv M j η)) η := by
    let S : Set ℝ := {((j : ℝ) - 1) / (M : ℝ), (j : ℝ) / (M : ℝ), ((j : ℝ) + 1) / (M : ℝ)}
    have hS : volume S = 0 := Set.Finite.measure_zero (by simp [S]) volume
    filter_upwards [compl_mem_ae_iff.mpr hS] with η hη _
    have hn1 : (M : ℝ) * η ≠ (j : ℝ) - 1 := fun h ↦
      hη (Or.inl (eq_div_of_mul_eq hM_ne (by linarith)))
    have hn2 : (M : ℝ) * η ≠ (j : ℝ) := fun h ↦
      hη (Or.inr (Or.inl (eq_div_of_mul_eq hM_ne (by linarith))))
    have hn3 : (M : ℝ) * η ≠ (j : ℝ) + 1 := fun h ↦
      hη (Or.inr (Or.inr (eq_div_of_mul_eq hM_ne (by linarith))))
    have hd : HasFDerivAt (hatFn M j)
        (ContinuousLinearMap.toSpanSingleton ℝ (hatDeriv M j η)) η :=
      hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_hatFn_of_not_node j hn1 hn2 hn3)
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (hatDeriv M j η) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hatDeriv M j η) := by
      ext; simp
    rwa [hclm] at hd
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn h_val_memLp h_D_memLp
      ((lipschitzWith_hatFn M j).locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn h_ae)
  refine ⟨u, hu_val, hu_grad.mono fun η hη ↦ ?_⟩
  rw [hη]
  simpa using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ))
    (y := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hatDeriv M j η)))

/-- The $j$-th linear spline basis function $\phi_j^M \in W^{1,2}(0, 1; \mathbb{R})$ on the
uniform mesh with $M \ge 1$ subintervals. -/
def hatW1p (M : ℕ) (hM : 0 < M) (j : Fin (M + 1)) : TauCeti.W1p volume unitOpen 2 :=
  (exists_hatW1p hM j).choose

theorem value_hatW1p_ae {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    TauCeti.W1p.value (hatW1p M hM j) =ᵐ[volume.restrict unitOpen] hatFn M j :=
  (exists_hatW1p hM j).choose_spec.1

theorem gradient_hatW1p_ae {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    TauCeti.W1p.gradient (hatW1p M hM j) =ᵐ[volume.restrict unitOpen] hatDeriv M j :=
  (exists_hatW1p hM j).choose_spec.2

/-- The $N$-th finite-dimensional linear spline subspace $V^N \le V = H^1(0, 1; \mathbb{C})$ on
the uniform mesh $\{0, 1/(N+1), \dots, 1\}$ with $N + 1$ subintervals ($N \ge 0$). -/
def transdermalSplineSubspace (N : ℕ) : Submodule ℂ TransdermalV :=
  Submodule.span ℂ
    (Set.range fun j : Fin (N + 2) ↦
      TauCeti.W12Complex.mk (hatW1p (N + 1) (Nat.succ_pos N) j) 0)

/-- Every linear spline subspace $V^N$ is finite-dimensional over $\mathbb{C}$. -/
instance finiteDimensional_transdermalSplineSubspace (N : ℕ) :
    FiniteDimensional ℂ (transdermalSplineSubspace N) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private def interpW1p (M : ℕ) (hM : 0 < M) (f : ℝ → ℝ) : TauCeti.W1p volume unitOpen 2 :=
  ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) • hatW1p M hM j

private lemma w12Complex_mk_real_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → TauCeti.W1p volume unitOpen 2) :
    TauCeti.W12Complex.mk (∑ i ∈ s, g i) 0 =
      ∑ i ∈ s, TauCeti.W12Complex.mk (g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext <;> simp

private lemma w12Complex_mk_smul_real (a : ℝ) (u : TauCeti.W1p volume unitOpen 2) :
    TauCeti.W12Complex.mk (a • u) 0 = (a : ℂ) • TauCeti.W12Complex.mk u 0 := by
  ext
  · rw [TauCeti.W12Complex.re_smul]
    simp
  · rw [TauCeti.W12Complex.im_smul]
    simp

private lemma interpW1p_mem_transdermalSplineSubspace (N : ℕ) (f : ℝ → ℝ) :
    TauCeti.W12Complex.mk (interpW1p (N + 1) (Nat.succ_pos N) f) 0 ∈
      transdermalSplineSubspace N := by
  have hdecomp : TauCeti.W12Complex.mk (interpW1p (N + 1) (Nat.succ_pos N) f) 0 =
      ∑ j : Fin (N + 2),
        ((f ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
          TauCeti.W12Complex.mk (hatW1p (N + 1) (Nat.succ_pos N) j) 0 := by
    rw [interpW1p, w12Complex_mk_real_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact w12Complex_mk_smul_real _ _
  rw [hdecomp]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma lp_finset_sum_apply_ae {ι : Type*} (s : Finset ι)
    (g : ι → MeasureTheory.Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ))) :
    (∑ i ∈ s, g i : MeasureTheory.Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ)))
      =ᵐ[volume.restrict (unitOpen : Set ℝ)] fun η ↦ ∑ i ∈ s, g i η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (unitOpen : Set ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with η hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma value_interpW1p_ae {M : ℕ} (hM : 0 < M) (f : ℝ → ℝ) :
    TauCeti.W1p.value (interpW1p M hM f) =ᵐ[volume.restrict unitOpen]
      fun η ↦ ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatFn M j η := by
  unfold interpW1p
  have hsum : TauCeti.W1p.value (∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) • hatW1p M hM j) =
      ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) • TauCeti.W1p.value (hatW1p M hM j) := by
    simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul]
  rw [hsum]
  have hall : ∀ j : Fin (M + 1),
      (f ((j : ℝ) / (M : ℝ)) • TauCeti.W1p.value (hatW1p M hM j)) =ᵐ[volume.restrict unitOpen]
        fun η ↦ f ((j : ℝ) / (M : ℝ)) * hatFn M j η := fun j ↦ by
    filter_upwards [Lp.coeFn_smul (f ((j : ℝ) / (M : ℝ))) (TauCeti.W1p.value (hatW1p M hM j)),
      value_hatW1p_ae hM j] with η hsm hval
    rw [hsm, Pi.smul_apply, smul_eq_mul, hval]
  have hfin : ∀ᵐ η ∂volume.restrict unitOpen, ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
      (f ((j : ℝ) / (M : ℝ)) • TauCeti.W1p.value (hatW1p M hM j)) η =
        f ((j : ℝ) / (M : ℝ)) * hatFn M j η :=
    (eventually_all_finset (Finset.univ : Finset (Fin (M + 1)))).mpr fun j _ ↦ hall j
  filter_upwards [lp_finset_sum_apply_ae (Finset.univ : Finset (Fin (M + 1))) _, hfin]
    with η hlp hη
  rw [hlp]
  exact Finset.sum_congr rfl fun j hj ↦ hη j hj

private lemma gradient_interpW1p_ae {M : ℕ} (hM : 0 < M) (f : ℝ → ℝ) :
    TauCeti.W1p.gradient (interpW1p M hM f) =ᵐ[volume.restrict unitOpen]
      fun η ↦ ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η := by
  unfold interpW1p
  have hsum : TauCeti.W1p.gradient (∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) • hatW1p M hM j) =
      ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) • TauCeti.W1p.gradient (hatW1p M hM j) := by
    simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul]
  rw [hsum]
  have hall : ∀ j : Fin (M + 1),
      (f ((j : ℝ) / (M : ℝ)) • TauCeti.W1p.gradient (hatW1p M hM j)) =ᵐ[volume.restrict unitOpen]
        fun η ↦ f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η := fun j ↦ by
    filter_upwards [Lp.coeFn_smul (f ((j : ℝ) / (M : ℝ))) (TauCeti.W1p.gradient (hatW1p M hM j)),
      gradient_hatW1p_ae hM j] with η hsm hgrad
    rw [hsm, Pi.smul_apply, smul_eq_mul, hgrad]
  have hfin : ∀ᵐ η ∂volume.restrict unitOpen, ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
      (f ((j : ℝ) / (M : ℝ)) • TauCeti.W1p.gradient (hatW1p M hM j)) η =
        f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η :=
    (eventually_all_finset (Finset.univ : Finset (Fin (M + 1)))).mpr fun j _ ↦ hall j
  filter_upwards [lp_finset_sum_apply_ae (Finset.univ : Finset (Fin (M + 1))) _, hfin]
    with η hlp hη
  rw [hlp]
  exact Finset.sum_congr rfl fun j hj ↦ hη j hj

private lemma sum_hatFn_cell {M : ℕ} {k : ℕ} (hk : k < M) {η : ℝ}
    (hlo : (k : ℝ) < (M : ℝ) * η) (hhi : (M : ℝ) * η < (k : ℝ) + 1) (c : Fin (M + 1) → ℝ) :
    ∑ j : Fin (M + 1), c j * hatFn M j η =
      c ⟨k, Nat.lt_succ_of_lt hk⟩ * (1 + (k : ℝ) - (M : ℝ) * η) +
        c ⟨k + 1, Nat.succ_lt_succ hk⟩ * ((M : ℝ) * η - (k : ℝ)) := by
  let jk : Fin (M + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let jk1 : Fin (M + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hne : jk ≠ jk1 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k))
  have hother : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
      j ∉ ({jk, jk1} : Finset (Fin (M + 1))) → c j * hatFn M j η = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj_val1 : (j : ℕ) ≠ k := fun h ↦ hj.1 (Fin.ext h)
    have hj_val2 : (j : ℕ) ≠ k + 1 := fun h ↦ hj.2 (Fin.ext h)
    have hzero : hatFn M j η = 0 := by
      rw [hatFn_def, max_eq_left]
      rcases lt_or_gt_of_ne hj_val1 with hlt | hgt
      · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_pos (by linarith)]; linarith
      · have hgt' : k + 1 < (j : ℕ) := lt_of_le_of_ne (Nat.succ_le_of_lt hgt) hj_val2.symm
        have h1 : (k : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
        rw [abs_of_neg (by linarith)]; linarith
    rw [hzero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({jk, jk1} : Finset (Fin (M + 1)))) hother,
    Finset.sum_pair hne]
  have hjk : hatFn M jk η = 1 + (k : ℝ) - (M : ℝ) * η := by
    rw [hatFn_def]; dsimp only [jk]
    rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
  have hjk1 : hatFn M jk1 η = (M : ℝ) * η - (k : ℝ) := by
    rw [hatFn_def]; dsimp only [jk1]; push_cast
    rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  rw [hjk, hjk1]

private lemma sum_hatDeriv_cell {M : ℕ} {k : ℕ} (hk : k < M) {η : ℝ}
    (hlo : (k : ℝ) < (M : ℝ) * η) (hhi : (M : ℝ) * η < (k : ℝ) + 1) (c : Fin (M + 1) → ℝ) :
    ∑ j : Fin (M + 1), c j * hatDeriv M j η =
      (M : ℝ) * (c ⟨k + 1, Nat.succ_lt_succ hk⟩ - c ⟨k, Nat.lt_succ_of_lt hk⟩) := by
  let jk : Fin (M + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let jk1 : Fin (M + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hne : jk ≠ jk1 := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k))
  have hother : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
      j ∉ ({jk, jk1} : Finset (Fin (M + 1))) → c j * hatDeriv M j η = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj_val1 : (j : ℕ) ≠ k := fun h ↦ hj.1 (Fin.ext h)
    have hj_val2 : (j : ℕ) ≠ k + 1 := fun h ↦ hj.2 (Fin.ext h)
    have hzero : hatDeriv M j η = 0 := by
      rcases lt_or_gt_of_ne hj_val1 with hlt | hgt
      · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [hatDeriv, ite_eq_right (fun h ↦ by linarith [h.1]),
          ite_eq_right (fun h ↦ by linarith [h.1])]
      · have hgt' : k + 1 < (j : ℕ) := lt_of_le_of_ne (Nat.succ_le_of_lt hgt) hj_val2.symm
        have h1 : (k : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
        rw [hatDeriv, ite_eq_right (fun h ↦ by linarith [h.2]),
          ite_eq_right (fun h ↦ by linarith [h.2])]
    rw [hzero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({jk, jk1} : Finset (Fin (M + 1)))) hother,
    Finset.sum_pair hne]
  have hjk : hatDeriv M jk η = -(M : ℝ) := by
    dsimp only [jk]
    rw [hatDeriv, ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hlo, hhi⟩]
  have hjk1 : hatDeriv M jk1 η = (M : ℝ) := by
    dsimp only [jk1]
    rw [hatDeriv]; push_cast
    exact ite_eq_left ⟨by linarith, by linarith⟩
  rw [hjk, hjk1]; ring

private lemma pointwise_interp_bound_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {K₂ : ℝ} (hK₂_nn : 0 ≤ K₂) (hK₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) x| ≤ K₂)
    {M : ℕ} (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hnot_node : ∀ k : ℕ, (M : ℝ) * η ≠ (k : ℝ)) :
    |f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatFn M j η| ≤ K₂ / (M : ℝ) ∧
      |deriv f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η| ≤ K₂ / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  set k : ℕ := Nat.floor ((M : ℝ) * η)
  have hk_le : (k : ℝ) ≤ (M : ℝ) * η := Nat.floor_le (mul_nonneg hM_pos.le hη.1.le)
  have hk_lt : (k : ℝ) < (M : ℝ) * η := lt_of_le_of_ne hk_le (hnot_node k).symm
  have hk_succ : (M : ℝ) * η < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_lt_M : k < M := by
    rw [← @Nat.cast_lt ℝ]
    have hltM : (M : ℝ) * η < (M : ℝ) := by nlinarith [hη.2]
    linarith
  set a : ℝ := (k : ℝ) / (M : ℝ)
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hM_pos.le
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    rw [div_le_one hM_pos]
    exact_mod_cast Nat.succ_le_of_lt hk_lt_M
  have haη : a < η := (div_lt_iff₀ hM_pos).mpr (by linarith)
  have hηb : η < b := (lt_div_iff₀ hM_pos).mpr (by push_cast; linarith)
  have hab : a < b := haη.trans hηb
  have hba_eq : b - a = 1 / (M : ℝ) := by
    dsimp only [a, b]; push_cast; field_simp [hM_ne]; ring
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  have hf_diff : Differentiable ℝ f := hf1.differentiable one_ne_zero
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope f hab hf1.continuous.continuousOn
    (fun x _ ↦ hf_diff.differentiableAt.differentiableWithinAt)
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hc_mem.1.le, hc_mem.2.le.trans hb1⟩
  have hderiv_close : ∀ x ∈ Set.Icc a b, |deriv f x - (f b - f a) / (b - a)| ≤ K₂ / (M : ℝ) := by
    intro x hx
    rw [← hc_slope]
    have hmv : |deriv f x - deriv f c| ≤ K₂ * |x - c| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun y _ ↦ (hf'_diff y).hasDerivAt.hasDerivWithinAt)
          (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hK₂ y hy)
          (convex_Icc 0 1) hc_Icc ⟨ha0.trans hx.1, hx.2.trans hb1⟩
    have hxc : |x - c| ≤ 1 / (M : ℝ) := by
      rw [abs_le, ← hba_eq]
      constructor <;> linarith [hx.1, hx.2, hc_mem.1, hc_mem.2]
    calc |deriv f x - deriv f c| ≤ K₂ * |x - c| := hmv
      _ ≤ K₂ * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hxc hK₂_nn
      _ = K₂ / (M : ℝ) := by ring
  have hsum_val : ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatFn M j η =
      f a + ((f b - f a) / (b - a)) * (η - a) := by
    rw [sum_hatFn_cell hk_lt_M hk_lt hk_succ]
    have h1 : 1 + (k : ℝ) - (M : ℝ) * η = (b - η) / (b - a) := by
      rw [hba_eq]; dsimp only [b]; push_cast; field_simp [hM_ne]; ring
    have h2 : (M : ℝ) * η - (k : ℝ) = (η - a) / (b - a) := by
      rw [hba_eq]; dsimp only [a]; field_simp [hM_ne]
    rw [h1, h2]
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    dsimp only [a, b]; field_simp [hba_ne]; ring
  have hsum_der : ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η =
      (f b - f a) / (b - a) := by
    rw [sum_hatDeriv_cell hk_lt_M hk_lt hk_succ, hba_eq]
    dsimp only [a, b]; field_simp [hM_ne]
  rw [hsum_val, hsum_der]
  refine ⟨?_, hderiv_close η ⟨haη.le, hηb.le⟩⟩
  let g : ℝ → ℝ := fun x ↦ f x - (f a + ((f b - f a) / (b - a)) * (x - a))
  have hg_diff : ∀ x ∈ Set.Icc a η,
      HasDerivAt g (deriv f x - (f b - f a) / (b - a)) x := fun x _ ↦ by
    have hd1 := hf_diff.differentiableAt (x := x) |>.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ f a + ((f b - f a) / (b - a)) * (s - a))
        ((f b - f a) / (b - a)) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul ((f b - f a) / (b -
        a))).const_add (f a)
    exact hd1.sub hd2
  have hg_bound : ‖g η - g a‖ ≤ (K₂ / (M : ℝ)) * ‖η - a‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hg_diff x hx).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact hderiv_close x ⟨hx.1, hx.2.trans hηb.le⟩)
      (convex_Icc a η) ⟨le_rfl, haη.le⟩ ⟨haη.le, le_rfl⟩
  have hga : g a = 0 := by simp [g]
  rw [hga, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr haη)] at hg_bound
  have hηa_le : η - a ≤ 1 := by linarith [ha0, hη.2]
  calc |g η| ≤ (K₂ / (M : ℝ)) * (η - a) := hg_bound
    _ ≤ (K₂ / (M : ℝ)) * 1 := mul_le_mul_of_nonneg_left hηa_le (div_nonneg hK₂_nn hM_pos.le)
    _ = K₂ / (M : ℝ) := mul_one _

private lemma tendsto_interpW1p_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : TauCeti.W1p volume unitOpen 2)
    (hu_val : TauCeti.W1p.value u =ᵐ[volume.restrict unitOpen] f)
    (hu_grad : TauCeti.W1p.gradient u =ᵐ[volume.restrict unitOpen] deriv f) :
    Tendsto (fun N : ℕ ↦ interpW1p (N + 1) (Nat.succ_pos N) f) atTop (𝓝 u) := by
  have : IsFiniteMeasure (volume.restrict (unitOpen : Set ℝ)) := ⟨by simp⟩
  have hf2_cont : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp
      ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).2.2.continuous
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2_cont.continuousOn
  set K₂ : ℝ := max K₀ 0
  have hK₂_nn : 0 ≤ K₂ := le_max_right K₀ 0
  have hK₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) x| ≤ K₂ := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hK₀ x hx).trans (le_max_left K₀ 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N : ℕ,
      ‖interpW1p (N + 1) (Nat.succ_pos N) f - u‖ ≤ Real.sqrt 2 * K₂ / ((N + 1 : ℕ) : ℝ) := by
    intro N
    set M : ℕ := N + 1
    have hM : 0 < M := Nat.succ_pos N
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    let S : Set ℝ := Set.range (fun k : ℕ ↦ (k : ℝ) / (M : ℝ))
    have hS : volume S = 0 := Set.Countable.measure_zero (Set.countable_range _) volume
    have hae_Ioo : ∀ᵐ η ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (TauCeti.W1p.value (u - interpW1p M hM f) η) ^ 2 +
          (TauCeti.W1p.gradient (u - interpW1p M hM f) η) ^ 2 ≤
          2 * (K₂ / (M : ℝ)) ^ 2 := by
      have h_sub_val : TauCeti.W1p.value (u - interpW1p M hM f) =
          TauCeti.W1p.value u - TauCeti.W1p.value (interpW1p M hM f) := by
        simp only [← TauCeti.W1p.valueL_apply, map_sub]
      have h_sub_grad : TauCeti.W1p.gradient (u - interpW1p M hM f) =
          TauCeti.W1p.gradient u - TauCeti.W1p.gradient (interpW1p M hM f) := by
        simp only [← TauCeti.W1p.gradientL_apply, map_sub]
      rw [h_sub_val, h_sub_grad]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hS),
        Lp.coeFn_sub (TauCeti.W1p.value u) (TauCeti.W1p.value (interpW1p M hM f)),
        Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient (interpW1p M hM f)),
        hu_val, value_interpW1p_ae hM f, hu_grad, gradient_interpW1p_ae hM f]
        with η hη hnotS hsv hsg huv hiv hug hig
      have hnot_node : ∀ k : ℕ, (M : ℝ) * η ≠ (k : ℝ) := fun k h ↦
        hnotS ⟨k, (eq_div_of_mul_eq hM_ne (by linarith [h])).symm⟩
      obtain ⟨hb1, hb2⟩ := pointwise_interp_bound_of_contDiff hf hK₂_nn hK₂ hM hη hnot_node
      rw [hsv, Pi.sub_apply, huv, hiv, hsg, Pi.sub_apply, hug, hig]
      have hsq1 : (f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatFn M j η) ^ 2 ≤
          (K₂ / (M : ℝ)) ^ 2 := by
        nlinarith [sq_abs (f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatFn M j η),
          abs_nonneg (f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatFn M j η),
          div_nonneg hK₂_nn hM_pos.le]
      have hsq2 : (deriv f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η) ^ 2 ≤
          (K₂ / (M : ℝ)) ^ 2 := by
        nlinarith [sq_abs (deriv f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η),
          abs_nonneg (deriv f η - ∑ j : Fin (M + 1), f ((j : ℝ) / (M : ℝ)) * hatDeriv M j η),
          div_nonneg hK₂_nn hM_pos.le]
      linarith
    have hint_lhs : IntegrableOn
        (fun η ↦ (TauCeti.W1p.value (u - interpW1p M hM f) η) ^ 2 +
          (TauCeti.W1p.gradient (u - interpW1p M hM f) η) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
      have hv_int : Integrable (fun η ↦ (TauCeti.W1p.value (u - interpW1p M hM f) η) ^ 2)
          (volume.restrict (unitOpen : Set ℝ)) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (TauCeti.W1p.value (u - interpW1p M hM f))).norm.integrable_sq
      have hg_int : Integrable (fun η ↦ (TauCeti.W1p.gradient (u - interpW1p M hM f) η) ^ 2)
          (volume.restrict (unitOpen : Set ℝ)) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (TauCeti.W1p.gradient (u - interpW1p M hM f))).norm.integrable_sq
      exact hv_int.add hg_int
    have hfin_Ioo : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hint_le : ∫ η in Set.Ioo (0 : ℝ) 1,
        ((TauCeti.W1p.value (u - interpW1p M hM f) η) ^ 2 +
          (TauCeti.W1p.gradient (u - interpW1p M hM f) η) ^ 2) ≤
        2 * (K₂ / (M : ℝ)) ^ 2 := by
      calc ∫ η in Set.Ioo (0 : ℝ) 1,
            ((TauCeti.W1p.value (u - interpW1p M hM f) η) ^ 2 +
              (TauCeti.W1p.gradient (u - interpW1p M hM f) η) ^ 2)
          ≤ ∫ _η in Set.Ioo (0 : ℝ) 1, (2 * (K₂ / (M : ℝ)) ^ 2) :=
            setIntegral_mono_ae_restrict hint_lhs (integrableOn_const hfin_Ioo) hae_Ioo
        _ = 2 * (K₂ / (M : ℝ)) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
            norm_num
    have hnorm_sq : ‖interpW1p M hM f - u‖ ^ 2 ≤ (Real.sqrt 2 * K₂ / (M : ℝ)) ^ 2 := by
      rw [norm_sub_rev, TauCeti.W1p.norm_sq_eq_setIntegral_Ioo]
      calc ∫ η in Set.Ioo (0 : ℝ) 1,
            ((TauCeti.W1p.value (u - interpW1p M hM f) η) ^ 2 +
              (TauCeti.W1p.gradient (u - interpW1p M hM f) η) ^ 2)
          ≤ 2 * (K₂ / (M : ℝ)) ^ 2 := hint_le
        _ = (Real.sqrt 2 * K₂ / (M : ℝ)) ^ 2 := by
            field_simp; rw [Real.sq_sqrt zero_le_two]; ring
    nlinarith [norm_nonneg (interpW1p M hM f - u),
      div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hK₂_nn) hM_pos.le]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hlim : Tendsto (fun N : ℕ ↦ (Real.sqrt 2 * K₂) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [Nat.cast_add, Nat.cast_one] using hlim

private def splineApproxSubmodule : Submodule ℂ TransdermalV where
  carrier := {ψ : TransdermalV |
    Tendsto (fun N : ℕ ↦ Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV))
      atTop (𝓝 0)}
  zero_mem' := by
    have h0 : ∀ N : ℕ, Metric.infDist (0 : TransdermalV)
        (transdermalSplineSubspace N : Set TransdermalV) = 0 := fun N ↦
      Metric.infDist_zero_of_mem (transdermalSplineSubspace N).zero_mem
    simp [h0]
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    have hsub : ∀ N : ℕ,
        Metric.infDist (ψ₁ + ψ₂) (transdermalSplineSubspace N : Set TransdermalV) ≤
          Metric.infDist ψ₁ (transdermalSplineSubspace N : Set TransdermalV) +
            Metric.infDist ψ₂ (transdermalSplineSubspace N : Set TransdermalV) := by
      intro N
      have hne : (transdermalSplineSubspace N : Set TransdermalV).Nonempty :=
        ⟨0, (transdermalSplineSubspace N).zero_mem⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨φ₁, hφ₁_mem, hφ₁_lt⟩ := (Metric.infDist_lt_iff hne).mp
        (lt_add_of_pos_right (Metric.infDist ψ₁ (transdermalSplineSubspace N : Set TransdermalV))
          (half_pos hε))
      obtain ⟨φ₂, hφ₂_mem, hφ₂_lt⟩ := (Metric.infDist_lt_iff hne).mp
        (lt_add_of_pos_right (Metric.infDist ψ₂ (transdermalSplineSubspace N : Set TransdermalV))
          (half_pos hε))
      have hsum_mem : φ₁ + φ₂ ∈ (transdermalSplineSubspace N : Set TransdermalV) :=
        (transdermalSplineSubspace N).add_mem hφ₁_mem hφ₂_mem
      have htri : dist (ψ₁ + ψ₂) (φ₁ + φ₂) ≤ dist ψ₁ φ₁ + dist ψ₂ φ₂ := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]
        exact norm_add_le _ _
      have hle : Metric.infDist (ψ₁ + ψ₂) (transdermalSplineSubspace N : Set TransdermalV) ≤
          dist (ψ₁ + ψ₂) (φ₁ + φ₂) := Metric.infDist_le_dist_of_mem hsum_mem
      linarith
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hsub (by simpa using h₁.add h₂)
  smul_mem' c {ψ} hψ := by
    by_cases hc : c = 0
    · subst hc
      simpa using (show Tendsto (fun N : ℕ ↦ Metric.infDist (0 : TransdermalV)
        (transdermalSplineSubspace N : Set TransdermalV)) atTop (𝓝 0) by
        simp [Metric.infDist_zero_of_mem (transdermalSplineSubspace _).zero_mem])
    · have hsub : ∀ N : ℕ,
          Metric.infDist (c • ψ) (transdermalSplineSubspace N : Set TransdermalV) ≤
            ‖c‖ * Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV) := by
        intro N
        have hne : (transdermalSplineSubspace N : Set TransdermalV).Nonempty :=
          ⟨0, (transdermalSplineSubspace N).zero_mem⟩
        have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨φ, hφ_mem, hφ_lt⟩ := (Metric.infDist_lt_iff hne).mp
          (lt_add_of_pos_right (Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV))
            (div_pos hε hc_pos))
        have hsm_mem : c • φ ∈ (transdermalSplineSubspace N : Set TransdermalV) :=
          (transdermalSplineSubspace N).smul_mem c hφ_mem
        have hdist_eq : dist (c • ψ) (c • φ) = ‖c‖ * dist ψ φ := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
        have hle : Metric.infDist (c • ψ) (transdermalSplineSubspace N : Set TransdermalV) ≤
            dist (c • ψ) (c • φ) := Metric.infDist_le_dist_of_mem hsm_mem
        calc Metric.infDist (c • ψ) (transdermalSplineSubspace N : Set TransdermalV)
            ≤ ‖c‖ * dist ψ φ := by linarith
          _ ≤ ‖c‖ * (Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV) +
                ε / ‖c‖) := mul_le_mul_of_nonneg_left hφ_lt.le hc_pos.le
          _ = ‖c‖ * Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV) + ε := by
              rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']
      exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hsub (by simpa using hψ.const_mul ‖c‖)

private lemma infDist_triangle_le (x y : TransdermalV) (S : Set TransdermalV) (hS : S.Nonempty) :
    Metric.infDist x S ≤ dist x y + Metric.infDist y S := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨z, hz_mem, hz_lt⟩ :=
    (Metric.infDist_lt_iff hS).mp (lt_add_of_pos_right (Metric.infDist y S) hε)
  have h1 : Metric.infDist x S ≤ dist x z := Metric.infDist_le_dist_of_mem hz_mem
  have h2 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  linarith

private lemma isClosed_splineApproxSubmodule :
    IsClosed (splineApproxSubmodule : Set TransdermalV) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u ψ hu hlim
  change Tendsto (fun N : ℕ ↦ Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV))
    atTop (𝓝 0)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim (ε / 2) (half_pos hε))
  have huK : Tendsto
      (fun N : ℕ ↦ Metric.infDist (u K) (transdermalSplineSubspace N : Set TransdermalV))
      atTop (𝓝 0) := hu K
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp huK) (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have h1 : Metric.infDist (u K) (transdermalSplineSubspace N : Set TransdermalV) < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN₀ N hN
  have h2 : dist ψ (u K) < ε / 2 := dist_comm (u K) ψ ▸ hK K le_rfl
  have hne : (transdermalSplineSubspace N : Set TransdermalV).Nonempty :=
    ⟨0, (transdermalSplineSubspace N).zero_mem⟩
  have htri : Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV) ≤
      dist ψ (u K) + Metric.infDist (u K) (transdermalSplineSubspace N : Set TransdermalV) :=
    infDist_triangle_le ψ (u K) _ hne
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith

private lemma mk_real_mem_splineApproxSubmodule_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u : TauCeti.W1p volume unitOpen 2)
    (hu_val : TauCeti.W1p.value u =ᵐ[volume.restrict unitOpen] f)
    (hu_grad : TauCeti.W1p.gradient u =ᵐ[volume.restrict unitOpen] deriv f) :
    TauCeti.W12Complex.mk u 0 ∈ splineApproxSubmodule := by
  have htend_u := tendsto_interpW1p_of_contDiff hf u hu_val hu_grad
  have htend_c : Tendsto
      (fun N : ℕ ↦ TauCeti.W12Complex.mk (interpW1p (N + 1) (Nat.succ_pos N) f) 0)
      atTop (𝓝 (TauCeti.W12Complex.mk u 0)) := by
    rw [TauCeti.W12Complex.tendsto_iff_re_im]
    exact ⟨htend_u, tendsto_const_nhds⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend_c
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun N ↦ ?_) htend_c
  rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem (interpW1p_mem_transdermalSplineSubspace N f)

/-- **Approximation condition C1** (`main.tex` line 562): for every $\psi \in V = H^1(0, 1;
\mathbb{C})$, there exists a sequence $\psi_N \in V^N$ converging to $\psi$ in $H^1(0, 1;
\mathbb{C})$ as $N \to \infty$. -/
theorem exists_tendsto_transdermalSpline (ψ : TransdermalV) :
    ∃ ψ_seq : ℕ → TransdermalV,
      (∀ N : ℕ, ψ_seq N ∈ transdermalSplineSubspace N) ∧
        Tendsto ψ_seq atTop (𝓝 ψ) := by
  have : IsFiniteMeasure (volume.restrict (unitOpen : Set ℝ)) := ⟨by simp⟩
  have h_real : ∀ u : TauCeti.W1p volume unitOpen 2,
      TauCeti.W12Complex.mk u 0 ∈ splineApproxSubmodule := by
    intro u
    set z : ℝ × ℝ := TauCeti.W1p.intervalTraceL zero_lt_one u
    let lift : TauCeti.W1p volume unitOpen 2 := TauCeti.W1p.intervalLiftL 0 1 z
    have hw_mem : u - lift ∈ TauCeti.w1p0Submodule volume unitOpen 2 :=
      (TauCeti.W1p.intervalTraceL_eq_iff_sub_intervalLiftL_mem
        ENNReal.ofNat_ne_top zero_lt_one u z).mp rfl
    have hcont : Continuous (fun w : TauCeti.W1p volume unitOpen 2 ↦
        TauCeti.W12Complex.mk (lift + w) 0) := by
      rw [continuous_iff_continuousAt]
      intro w
      rw [ContinuousAt, TauCeti.W12Complex.tendsto_iff_re_im]
      exact ⟨continuous_const.add continuous_id |>.continuousAt, tendsto_const_nhds⟩
    have hphi : ∀ φ : 𝓓(unitOpen, ℝ),
        TauCeti.W12Complex.mk (lift + TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ) 0 ∈
          splineApproxSubmodule := by
      intro φ
      let f : ℝ → ℝ := fun t ↦ z.1 + (z.2 - z.1) * t + (φ : ℝ → ℝ) t
      have hf : ContDiff ℝ 2 f := by
        have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ z.1 + (z.2 - z.1) * t) := by fun_prop
        exact hlin.add (φ.contDiff.of_le (by simp))
      have hval : TauCeti.W1p.value (lift + TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ)
          =ᵐ[volume.restrict unitOpen] f := by
        have hsum : TauCeti.W1p.value (lift + TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ) =
            TauCeti.W1p.value lift +
              TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ) := by
          simp only [← TauCeti.W1p.valueL_apply, map_add]
        rw [hsum]
        have hlift_val : TauCeti.W1p.value lift =ᵐ[volume.restrict (unitOpen : Set ℝ)]
            fun t : ℝ ↦ z.1 + (z.2 - z.1) * t := by
          dsimp only [lift]
          filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
              (TauCeti.W1p.intervalLiftL (p := 2) 0 1 z),
            ae_restrict_mem measurableSet_Ioo] with t ht htmem
          rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htmem),
            TauCeti.W1p.intervalRepresentativeL_intervalLiftL]
          simp
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.value lift)
            (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ)),
          hlift_val, TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitOpen)
            (p := 2) φ] with t hadd hl hp
        rw [hadd, Pi.add_apply, hl, hp]
      have hgrad : TauCeti.W1p.gradient (lift + TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ)
          =ᵐ[volume.restrict unitOpen] deriv f := by
        have hsum : TauCeti.W1p.gradient
            (lift + TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ) =
            TauCeti.W1p.gradient lift +
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ) := by
          simp only [← TauCeti.W1p.gradientL_apply, map_add]
        rw [hsum]
        have hlift_val' : TauCeti.W1p.value lift =ᵐ[volume.restrict (unitOpen : Set ℝ)]
            fun t : ℝ ↦ z.1 + (z.2 - z.1) * t := by
          dsimp only [lift]
          filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
              (TauCeti.W1p.intervalLiftL (p := 2) 0 1 z),
            ae_restrict_mem measurableSet_Ioo] with t ht htmem
          rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htmem),
            TauCeti.W1p.intervalRepresentativeL_intervalLiftL]
          simp
        have hlift_grad : TauCeti.W1p.gradient lift =ᵐ[volume.restrict unitOpen]
            fun _ : ℝ ↦ z.2 - z.1 := by
          let lin : TauCeti.W1p volume unitOpen 2 :=
            z.1 • TauCeti.W1p.const 1 +
              (z.2 - z.1) • (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2)
          have hlin_val : TauCeti.W1p.value lin =ᵐ[volume.restrict (unitOpen : Set ℝ)]
              fun t : ℝ ↦ z.1 + (z.2 - z.1) * t := by
            have h1 : TauCeti.W1p.value lin =
                z.1 • TauCeti.W1p.value (TauCeti.W1p.const 1) +
                  (z.2 - z.1) •
                    TauCeti.W1p.value (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2)
                      := by
              simp only [lin, ← TauCeti.W1p.valueL_apply, map_add, map_smul]
            rw [h1, TauCeti.W1p.value_const]
            filter_upwards [Lp.coeFn_add
                (z.1 • Lp.const 2 (volume.restrict (unitOpen : Set ℝ)) (1 : ℝ))
                ((z.2 - z.1) •
                  TauCeti.W1p.value (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2)),
              Lp.coeFn_smul z.1 (Lp.const 2 (volume.restrict (unitOpen : Set ℝ)) (1 : ℝ)),
              Lp.coeFn_const 2 (volume.restrict (unitOpen : Set ℝ)) (1 : ℝ),
              Lp.coeFn_smul (z.2 - z.1)
                (TauCeti.W1p.value (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2)),
              TauCeti.W1p.value_intervalCoord (a := 0) (b := 1) (p := 2)]
              with t hadd hs1 hc1 hs2 hic
            rw [hadd, Pi.add_apply, hs1, Pi.smul_apply, hc1, hs2, Pi.smul_apply, hic]
            simp
          have hlift_eq : lift = lin :=
            TauCeti.W1p.ext_value (Lp.ext (hlift_val'.trans hlin_val.symm))
          rw [hlift_eq]
          have hg1 : TauCeti.W1p.gradient lin =
              (z.2 - z.1) •
                TauCeti.W1p.gradient
                  (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2) := by
            rw [← TauCeti.W1p.gradientL_apply]
            dsimp only [lin]
            rw [map_add, map_smul, map_smul, TauCeti.W1p.gradientL_apply,
              TauCeti.W1p.gradient_const, smul_zero, zero_add]
            exact congrArg ((z.2 - z.1) • ·)
              (TauCeti.W1p.gradientL_apply
                (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2))
          rw [hg1]
          filter_upwards [Lp.coeFn_smul (z.2 - z.1)
              (TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord : TauCeti.W1p volume unitOpen 2)),
            TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)] with t hsm hc
          rw [hsm, Pi.smul_apply, smul_eq_mul, hc, mul_one]
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient lift)
            (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ)),
          hlift_grad,
          TauCeti.gradientTestFunctionLp_apply_ae (E := ℝ) (mu := volume)
            (Omega := unitOpen) 2 φ]
          with t hadd hl hp
        have hderiv_f : deriv f t = (z.2 - z.1) + deriv (φ : ℝ → ℝ) t := by
          have hd1 : HasDerivAt (fun s : ℝ ↦ z.1 + (z.2 - z.1) * s) (z.2 - z.1) t := by
            simpa using (((hasDerivAt_id t).const_mul (z.2 - z.1)).const_add z.1)
          have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
          have hd2 : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t :=
            (hφ1.differentiable one_ne_zero t).hasDerivAt
          exact (hd1.add hd2).deriv
        have hgrad_phi : _root_.gradient (φ : ℝ → ℝ) t = deriv (φ : ℝ → ℝ) t := by
          have hdual : (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (φ : ℝ → ℝ) t) =
              fderiv ℝ (φ : ℝ → ℝ) t 1 := by
            simpa using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ))
              (y := fderiv ℝ (φ : ℝ → ℝ) t))
          rw [_root_.gradient, hdual, fderiv_apply_one_eq_deriv]
        rw [hadd, Pi.add_apply, hl, TauCeti.W1p.gradient_ofTestFunctionₗ, hp, hgrad_phi, hderiv_f]
      exact mk_real_mem_splineApproxSubmodule_of_contDiff hf _ hval hgrad
    have hsub := TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_splineApproxSubmodule.preimage hcont) hphi hw_mem
    have heq : lift + (u - lift) = u := add_sub_cancel lift u
    have hsub' : TauCeti.W12Complex.mk (lift + (u - lift)) 0 ∈ splineApproxSubmodule := hsub
    rwa [heq] at hsub'
  have hdecomp : ψ = TauCeti.W12Complex.mk ψ.re 0 + Complex.I • TauCeti.W12Complex.mk ψ.im 0 := by
    ext <;> simp
  have hψ_mem : ψ ∈ splineApproxSubmodule := by
    rw [hdecomp]
    exact splineApproxSubmodule.add_mem (h_real ψ.re)
      (splineApproxSubmodule.smul_mem Complex.I (h_real ψ.im))
  have hchoose : ∀ N : ℕ, ∃ φ : TransdermalV, φ ∈ transdermalSplineSubspace N ∧
      dist ψ φ < Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV) +
        1 / ((N : ℝ) + 1) := by
    intro N
    have hne : (transdermalSplineSubspace N : Set TransdermalV).Nonempty :=
      ⟨0, (transdermalSplineSubspace N).zero_mem⟩
    exact (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right _ (by positivity))
  refine ⟨fun N ↦ (hchoose N).choose, fun N ↦ (hchoose N).choose_spec.1, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦ Metric.infDist ψ (transdermalSplineSubspace N : Set TransdermalV) +
        1 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hψ_mem.add h1
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun N ↦ dist_comm ψ _ ▸ (hchoose N).choose_spec.2.le) hlim_rhs

end LinearSplines

end Papers.arxiv_2304_12327

end
