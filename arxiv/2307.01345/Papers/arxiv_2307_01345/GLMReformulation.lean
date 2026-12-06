module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Lajos Lóczi, "Linear multistep
   methods with repeated global Richardson extrapolation", arXiv:2307.01345 (v1),
   https://arxiv.org/abs/2307.01345. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.Basic
public import Papers.arxiv_2307_01345.KroneckerStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Companion General Linear Method Reformulation of Linear Multistep Methods

Formalization under standard Lean axioms of the one-step companion general linear method (GLM)
reformulation `\eqref{onestepreformulation}` and Steps 1–4 of Theorem `\label{convergencethm}` in
Section 2 of `arXiv:2307.01345v1`, for a $k$-step linear multistep method ($k \ge 1$,
$\alpha_k \ne 0$, consistent) applied to a smooth ODE $y' = f(t, y)$ on a finite-dimensional real
normed space $E$:

1. **Discrete LMM trajectories and reference stage profiles** (`IsLMMTrajectory`,
   `lmmRefProfile`): exact multistep recurrence on a uniform grid and the backward-ordered
   $k$-stage exact profile $Z(t, h)_j = y(t + (k - 1 - j) h)$.
2. **Smooth ODE bootstrapping and cutoff extension** (`contDiffOn_ode_solution`,
   `exists_contDiff_ode_extension`, `contDiff_lmmRefProfile`): $C^{n+1}$ regularity of an ODE
   solution from $C^n$ right-hand side $f$, smooth global cutoff extension via `ContDiffBump`, and
   joint smoothness of the extended reference stage profile.
3. **Canonical companion GLM and Steps 1–4** (`exists_lmm_glm_reformulation`): construction of
   $G$ with propagation matrix $B = \mathrm{paperCompanionMatrix}\,M$, autonomous increment $\Phi$
   defined via Banach contraction and proved $C^m$ on an open tube $\Omega$ via the implicit
   function theorem (Step 1, Step 2 by $n$-independence), $O(h^{p+1})$ local stage defect from
   order-$p$ consistency (Step 3), strict stability from `SatisfiesPaperStrictRootCondition`
   (Step 4), and exact LMM–GLM trajectory agreement (unconditionally for explicit LMMs, and on
   the contraction branch around $y$ for implicit LMMs).

## Main declarations

- `Papers.arxiv_2307_01345.IsLMMTrajectory`,
  `Papers.arxiv_2307_01345.lmmRefProfile`: LMM discrete trajectory predicate and backward-ordered
  reference stage profile.
- `Papers.arxiv_2307_01345.contDiffOn_ode_solution`,
  `Papers.arxiv_2307_01345.exists_contDiff_ode_extension`,
  `Papers.arxiv_2307_01345.contDiff_lmmRefProfile`: smooth ODE solution bootstrapping and
  global cutoff extension.
- `Papers.arxiv_2307_01345.exists_lmm_glm_reformulation`: one-step companion-GLM reformulation,
  Steps 1–4, local stage defect bound, and trajectory equivalence.

## Source correspondence

- `FL_ArXiv.tex` (`arXiv:2307.01345v1`):
  - Equation `\eqref{ODE}` (`FL_ArXiv.tex:68-70`): `contDiffOn_ode_solution`,
    `exists_contDiff_ode_extension`.
  - Equation `\eqref{multistepdefn}` (`FL_ArXiv.tex:72-75`): `IsLMMTrajectory`.
  - Equation `\eqref{onestepreformulation}` and Theorem `\label{convergencethm}` Steps 1–4
    (`FL_ArXiv.tex:212-232`): `lmmRefProfile`, `exists_lmm_glm_reformulation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_01345

open scoped Topology ContDiff NNReal

section LMMTrajectory

/-- Predicate expressing that a discrete sequence `ySeq : ℕ → E` solves the $k$-step linear
multistep recurrence `M` for $y' = f(t, y)$ on the uniform grid $t_n = t_0 + n h$ for all
steps $0 \le n < N$. -/
def IsLMMTrajectory {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (f : ℝ → E → E) (t₀ h : ℝ) (ySeq : ℕ → E) (N : ℕ) : Prop :=
  ∀ n < N,
    ∑ j : Fin (k + 1), M.alpha j • ySeq (n + (j : ℕ)) =
      ∑ j : Fin (k + 1),
        (h * M.beta j) • f (t₀ + ((n + (j : ℕ) : ℕ) : ℝ) * h) (ySeq (n + (j : ℕ)))

/-- Definitional unfolding of `IsLMMTrajectory`. -/
theorem isLMMTrajectory_def {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (f : ℝ → E → E) (t₀ h : ℝ) (ySeq : ℕ → E) (N : ℕ) :
    IsLMMTrajectory M f t₀ h ySeq N =
      (∀ n < N,
        ∑ j : Fin (k + 1), M.alpha j • ySeq (n + (j : ℕ)) =
          ∑ j : Fin (k + 1),
            (h * M.beta j) • f (t₀ + ((n + (j : ℕ) : ℕ) : ℝ) * h) (ySeq (n + (j : ℕ)))) := by
  rfl

/-- Logical characterization of `IsLMMTrajectory`. -/
@[simp, grind =]
theorem isLMMTrajectory_iff {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : LinearMultistep k} {f : ℝ → E → E} {t₀ h : ℝ} {ySeq : ℕ → E} {N : ℕ} :
    IsLMMTrajectory M f t₀ h ySeq N ↔
      ∀ n < N,
        ∑ j : Fin (k + 1), M.alpha j • ySeq (n + (j : ℕ)) =
          ∑ j : Fin (k + 1),
            (h * M.beta j) •
              f (t₀ + ((n : ℝ) + ((j : ℕ) : ℝ)) * h) (ySeq (n + (j : ℕ))) := by
  simp only [isLMMTrajectory_def, Nat.cast_add]

/-- Backward-ordered $k$-stage reference profile associated with a curve $y : \mathbb{R} \to E$:
`lmmRefProfile k y t h j = y (t + ((k - 1 - j : ℕ) : ℝ) * h)`. -/
def lmmRefProfile {E : Type*} (k : ℕ) (y : ℝ → E) (t h : ℝ) (j : Fin k) : E :=
  y (t + ((k - 1 - (j : ℕ) : ℕ) : ℝ) * h)

/-- Unapplied definitional unfolding of `lmmRefProfile`. -/
theorem lmmRefProfile_def {E : Type*} (k : ℕ) (y : ℝ → E) :
    lmmRefProfile k y = fun (t h : ℝ) (j : Fin k) ↦ y (t + ((k - 1 - (j : ℕ) : ℕ) : ℝ) * h) := by
  rfl

/-- Componentwise evaluation of `lmmRefProfile`. -/
@[simp, grind =]
theorem lmmRefProfile_apply {E : Type*} (k : ℕ) (y : ℝ → E) (t h : ℝ) (j : Fin k) :
    lmmRefProfile k y t h j = y (t + ((k - 1 - (j : ℕ) : ℕ) : ℝ) * h) := by
  rfl

/-- At zero step size $h = 0$, every component of `lmmRefProfile k y t 0` equals `y t`. -/
theorem lmmRefProfile_zero_right {E : Type*} (k : ℕ) (y : ℝ → E) (t : ℝ) (j : Fin k) :
    lmmRefProfile k y t 0 j = y t := by
  simp [lmmRefProfile_apply]

/-- For $k \ge 1$ and $k - 1 \le n$, the top component ($j = 0$) of the shifted reference stage
profile at $t_0 + (n - (k - 1)) h$ recovers the exact state $y(t_0 + n h)$. -/
theorem lmmRefProfile_shifted_top {E : Type*} {k : ℕ} (hk : 1 ≤ k) (y : ℝ → E)
    (t₀ h : ℝ) {n : ℕ} (hn : k - 1 ≤ n) :
    lmmRefProfile k y (t₀ + ((n - (k - 1) : ℕ) : ℝ) * h) h ⟨0, hk⟩ =
      y (t₀ + (n : ℝ) * h) := by
  rw [lmmRefProfile_apply]
  congr 1
  simp only [Nat.sub_zero, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hn]

end LMMTrajectory

section SmoothODEBootstrapping

/-- Bootstrapping regularity of ODE solutions: if $y' = f(t, y)$ on an open set $U \subseteq
\mathbb{R}$ and $f \in C^n(\mathbb{R} \times E, E)$, then $y \in C^{n+1}(U, E)$. -/
theorem contDiffOn_ode_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E → E} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ) (Function.uncurry f))
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t) :
    ContDiffOn ℝ (n + 1 : ℕ) y U := by
  have hdiff : DifferentiableOn ℝ y U :=
    fun t ht ↦ (hy t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ U, deriv y t = f t (y t) := fun t ht ↦ (hy t ht).deriv
  induction n with
  | zero =>
    rw [zero_add, show ((1 : ℕ) : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨hdiff, fun hω ↦ absurd hω (by simp), ?_⟩
    rw [contDiffOn_zero]
    have hf_cont : Continuous (Function.uncurry f) := contDiff_zero.mp hf
    have hcomp : ContinuousOn (fun t ↦ Function.uncurry f (t, y t)) U :=
      hf_cont.comp_continuousOn (continuousOn_id.prodMk hdiff.continuousOn)
    exact hcomp.congr fun t ht ↦ hderiv t ht
  | succ n ih =>
    have hy_prev : ContDiffOn ℝ (n + 1 : ℕ) y U :=
      ih (hf.of_le (by exact_mod_cast Nat.le_succ n))
    rw [show (((n + 1) + 1 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 from by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨hdiff, fun hω ↦ absurd hω (by simp), ?_⟩
    have hpair : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ (t, y t)) U := contDiffOn_id.prodMk hy_prev
    have hcomp : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ Function.uncurry f (t, y t)) U :=
      hf.comp_contDiffOn hpair
    exact hcomp.congr fun t ht ↦ hderiv t ht

/-- Smooth global cutoff extension of an ODE solution: given $y' = f(t, y)$ on an open
neighborhood $U$ of $[t_0, t_{\mathrm{final}}]$ ($t_0 < t_{\mathrm{final}}$) with $f \in C^n$,
there exist $\varepsilon > 0$ and a globally $C^{n+1}$ curve $y_{\mathrm{ext}} : \mathbb{R} \to E$
agreeing with $y$ on $[t_0 - \varepsilon, t_{\mathrm{final}} + \varepsilon]$. -/
theorem exists_contDiff_ode_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    (hsub : Set.Icc t₀ tFinal ⊆ U) {f : ℝ → E → E} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ) (Function.uncurry f))
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t) :
    ∃ (ε : ℝ) (yExt : ℝ → E),
      0 < ε ∧ ContDiff ℝ (n + 1 : ℕ) yExt ∧
        ∀ t ∈ Set.Icc (t₀ - ε) (tFinal + ε), yExt t = y t := by
  have hy_cd : ContDiffOn ℝ (n + 1 : ℕ) y U := contDiffOn_ode_solution hU hf hy
  obtain ⟨r, hr_pos, hr_sub⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
  let ε : ℝ := r / 4
  have hε_pos : 0 < ε := by positivity
  let c : ℝ := (t₀ + tFinal) / 2
  let half : ℝ := (tFinal - t₀) / 2
  let b : ContDiffBump c := ⟨half + ε, half + 2 * ε, by dsimp [half]; linarith, by linarith⟩
  have hrOut_sub : Metric.closedBall c b.rOut ⊆ U := by
    intro t ht_ball
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht_ball
    have h1 : t₀ - 2 * ε ≤ t := by dsimp [c, b, half] at ht_ball; linarith
    have h2 : t ≤ tFinal + 2 * ε := by dsimp [c, b, half] at ht_ball; linarith
    by_cases ht_lo : t < t₀
    · refine hr_sub (Metric.mem_thickening_iff.mpr ⟨t₀, ⟨le_rfl, ht.le⟩, ?_⟩)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lo)]
      dsimp [ε] at h1 ⊢
      linarith
    · by_cases ht_hi : tFinal < t
      · refine hr_sub (Metric.mem_thickening_iff.mpr ⟨tFinal, ⟨ht.le, le_rfl⟩, ?_⟩)
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_hi)]
        dsimp [ε] at h2 ⊢
        linarith
      · refine hr_sub (Metric.mem_thickening_iff.mpr
          ⟨t, ⟨not_lt.mp ht_lo, not_lt.mp ht_hi⟩, ?_⟩)
        simpa [dist_self] using hr_pos
  classical
  let yExt : ℝ → E := fun t ↦ if t ∈ U then b t • y t else 0
  refine ⟨ε, yExt, hε_pos, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases htU : t ∈ U
    · have hb_cd : ContDiffAt ℝ (n + 1 : ℕ) b t := b.contDiffAt
      have hy_at : ContDiffAt ℝ (n + 1 : ℕ) y t := (hy_cd t htU).contDiffAt (hU.mem_nhds htU)
      have hev : yExt =ᶠ[𝓝 t] fun s ↦ b s • y s :=
        Filter.mem_of_superset (hU.mem_nhds htU) fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
      exact (hb_cd.smul hy_at).congr_of_eventuallyEq hev
    · have ht_out : t ∈ (Metric.closedBall c b.rOut)ᶜ := fun hmem ↦ htU (hrOut_sub hmem)
      have hev : yExt =ᶠ[𝓝 t] fun _ ↦ (0 : E) := by
        refine Filter.mem_of_superset
          ((Metric.isClosed_closedBall (x := c) (ε := b.rOut)).isOpen_compl.mem_nhds ht_out)
          fun s hs ↦ ?_
        have hs_dist : b.rOut ≤ dist s c := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hs
          exact hs.le
        have hbs : b s = 0 := b.zero_of_le_dist hs_dist
        by_cases hsU : s ∈ U <;> simp [yExt, hsU, hbs]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro t ht_icc
    have ht_in : t ∈ Metric.closedBall c b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [c, b, half]
      constructor <;> linarith [ht_icc.1, ht_icc.2]
    have htU : t ∈ U := hrOut_sub (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le ht_in)
    simp [yExt, htU, b.one_of_mem_closedBall ht_in]

/-- Joint smoothness of the uncurried reference stage profile `(t, h) ↦ lmmRefProfile k yExt t h`
when `yExt` is $C^m$. -/
theorem contDiff_lmmRefProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {yExt : ℝ → E} {m : ℕ} (hy : ContDiff ℝ (m : ℕ) yExt) :
    ContDiff ℝ (m : ℕ) (Function.uncurry (lmmRefProfile k yExt)) := by
  rw [contDiff_pi]
  intro j
  have hlin : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ ↦ p.1 + ((k - 1 - (j : ℕ) : ℕ) : ℝ) * p.2) :=
    contDiff_fst.add (contDiff_const.mul contDiff_snd)
  exact hy.comp hlin

end SmoothODEBootstrapping

section GLMReformulation

private lemma stageAction_paperCompanionMatrix_top_const
    {k : ℕ} (hk : 1 ≤ k) {M : LinearMultistep k}
    (hcons : M.IsConsistent) (hαk : M.alpha (Fin.last k) ≠ 0)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    NumericalAnalysis.stageAction (paperCompanionMatrix M) (fun _ : Fin k ↦ v) ⟨0, hk⟩ = v := by
  rw [NumericalAnalysis.stageAction_apply, ← Finset.sum_smul]
  have hmul := congr_fun (paperCompanionMatrix_mulVec_ones_of_isConsistent hcons hαk) ⟨0, hk⟩
  simp only [Matrix.mulVec, dotProduct, mul_one] at hmul
  rw [hmul, one_smul]

private lemma stageAction_paperCompanionMatrix_top_eq_neg_sum
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Y : Fin k → E) :
    NumericalAnalysis.stageAction (paperCompanionMatrix M) Y ⟨0, hk⟩ =
      ∑ j : Fin k, (-M.alpha j.castSucc / M.alpha (Fin.last k)) • Y (Fin.rev j) := by
  rw [NumericalAnalysis.stageAction_apply, ← Equiv.sum_comp Fin.revPerm
    (fun s ↦ paperCompanionMatrix M ⟨0, hk⟩ s • Y s)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, paperCompanionMatrix_apply, ↓reduceIte, Fin.rev_rev]

private lemma stageAction_paperCompanionMatrix_succ
    {k : ℕ} {M : LinearMultistep k}
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Y : Fin k → E)
    {r : Fin k} (hr : (r : ℕ) ≠ 0) :
    NumericalAnalysis.stageAction (paperCompanionMatrix M) Y r =
      Y ⟨(r : ℕ) - 1, by omega⟩ := by
  rw [NumericalAnalysis.stageAction_apply]
  have hlt : (r : ℕ) - 1 < k := by omega
  rw [Finset.sum_eq_single ⟨(r : ℕ) - 1, hlt⟩]
  · simp [paperCompanionMatrix_apply, hr, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]
  · intro s _ hs
    have hne : (s : ℕ) + 1 ≠ (r : ℕ) := fun heq ↦ hs (by ext; dsimp; omega)
    simp [paperCompanionMatrix_apply, hr, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma hasSummableGeomSeries_clm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HasSummableGeomSeries (E →L[ℝ] E) := by
  infer_instance

private lemma isInvertible_id_sub_of_norm_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ E - A).IsInvertible := by
  have : HasSummableGeomSeries (E →L[ℝ] E) := hasSummableGeomSeries_clm
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub A hA), ?_⟩
  ext x
  simp

private lemma fderiv_comp_inr_eq
    {X₁ X₂ F : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : X₁ × X₂ → F} {x₁ : X₁} {x₂ : X₂}
    (hΦ : DifferentiableAt ℝ Φ (x₁, x₂)) :
    fderiv ℝ Φ (x₁, x₂) ∘L ContinuousLinearMap.inr ℝ X₁ X₂ =
      fderiv ℝ (fun v ↦ Φ (x₁, v)) x₂ := by
  have hpair : HasFDerivAt (fun v : X₂ ↦ (x₁, v)) (ContinuousLinearMap.inr ℝ X₁ X₂) x₂ := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) x₁ x₂).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₂)
    have h2 : ContinuousLinearMap.inr ℝ X₁ X₂ =
        ContinuousLinearMap.prod (0 : X₂ →L[ℝ] X₁) (ContinuousLinearMap.id ℝ X₂) := by
      ext v <;> simp
    rw [h2]
    exact h1
  exact (hΦ.hasFDerivAt.comp x₂ hpair).fderiv.symm

private lemma fderiv_slice_snd_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} (hf : Differentiable ℝ (Function.uncurry f)) (s : ℝ) (v : E) :
    fderiv ℝ (fun w ↦ f s w) v =
      fderiv ℝ (Function.uncurry f) (s, v) ∘L ContinuousLinearMap.inr ℝ ℝ E :=
  (fderiv_comp_inr_eq (hf (s, v))).symm

private lemma contDiff_uncurry_snd_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {m : ℕ} (hf : ContDiff ℝ (m : ℕ) (Function.uncurry f))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g₁ : X → ℝ} {g₂ : X → E}
    (hg₁ : ContDiff ℝ (m : ℕ) g₁) (hg₂ : ContDiff ℝ (m : ℕ) g₂) :
    ContDiff ℝ (m : ℕ) (fun x ↦ f (g₁ x) (g₂ x)) :=
  hf.comp (hg₁.prodMk hg₂)

private lemma contDiffOn_uncurry_snd_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {m : ℕ} (hf : ContDiff ℝ (m : ℕ) (Function.uncurry f))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set X}
    {g₁ : X → ℝ} {g₂ : X → E}
    (hg₁ : ContDiffOn ℝ (m : ℕ) g₁ Ω) (hg₂ : ContDiffOn ℝ (m : ℕ) g₂ Ω) :
    ContDiffOn ℝ (m : ℕ) (fun x ↦ f (g₁ x) (g₂ x)) Ω :=
  hf.comp_contDiffOn (hg₁.prodMk hg₂)

private lemma exists_yExt_lip_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {yExt : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hy : ContDiff ℝ (2 : ℕ) yExt) :
    ∃ L_y ≥ (0 : ℝ),
      (∀ t ∈ Set.Icc a b, ‖yExt t‖ ≤ L_y) ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖yExt s - yExt t‖ ≤ L_y * |s - t|) := by
  have hy_cont : Continuous yExt := hy.continuous
  have hyd_cont : Continuous (deriv yExt) := hy.continuous_deriv (by decide)
  obtain ⟨My, hMy⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hy_cont.continuousOn
  obtain ⟨Md, hMd⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hyd_cont.continuousOn
  let L_y : ℝ := max 0 (max My Md)
  refine ⟨L_y, le_max_left _ _, fun t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
  · exact (hMy t ht).trans ((le_max_left My Md).trans (le_max_right 0 _))
  · have _ := hab
    have hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ yExt x := fun x _ ↦
      (hy.differentiable (by decide)) x
    have hbound : ∀ x ∈ Set.Icc a b, ‖deriv yExt x‖ ≤ L_y := fun x hx ↦
      (hMd x hx).trans ((le_max_right My Md).trans (le_max_right 0 _))
    simpa [Real.dist_eq] using
      (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hbound ht hs

private lemma exists_f_cylinder_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} (hf : ContDiff ℝ (1 : ℕ) (Function.uncurry f))
    (a b R_ball : ℝ) :
    ∃ M_f ≥ (0 : ℝ), ∃ L_f ≥ (0 : ℝ),
      (∀ s ∈ Set.Icc a b, ∀ v ∈ Metric.closedBall (0 : E) R_ball, ‖f s v‖ ≤ M_f) ∧
      (∀ s ∈ Set.Icc a b, ∀ v ∈ Metric.closedBall (0 : E) R_ball,
        ‖fderiv ℝ (fun w ↦ f s w) v‖ ≤ L_f) ∧
      (∀ s ∈ Set.Icc a b, ∀ v₁ ∈ Metric.closedBall (0 : E) R_ball,
        ∀ v₂ ∈ Metric.closedBall (0 : E) R_ball,
        ‖f s v₁ - f s v₂‖ ≤ L_f * ‖v₁ - v₂‖) := by
  let K : Set (ℝ × E) := Set.Icc a b ×ˢ Metric.closedBall (0 : E) R_ball
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R_ball)
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by decide)
  have hf_cont : Continuous (Function.uncurry f) := hf.continuous
  have hfd_cont : Continuous (fun p : ℝ × E ↦
      fderiv ℝ (Function.uncurry f) p ∘L ContinuousLinearMap.inr ℝ ℝ E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).continuous₂.comp₂
      (hf.continuous_fderiv (by decide)) continuous_const
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn hfd_cont.continuousOn
  let M_f : ℝ := max 0 M₀
  let L_f_nn : ℝ≥0 := ⟨max 0 L₀, le_max_left _ _⟩
  let L_f : ℝ := (L_f_nn : ℝ)
  refine ⟨M_f, le_max_left _ _, L_f, L_f_nn.2, ?_, ?_, ?_⟩
  · intro s hs v hv
    exact (hM₀ (s, v) ⟨hs, hv⟩).trans (le_max_right 0 M₀)
  · intro s hs v hv
    rw [fderiv_slice_snd_eq hf_diff s v]
    exact (hL₀ (s, v) ⟨hs, hv⟩).trans (le_max_right 0 L₀)
  · intro s hs v₁ hv₁ v₂ hv₂
    have hdiff_s : ∀ w ∈ Metric.closedBall (0 : E) R_ball, DifferentiableAt ℝ (fun u ↦ f s u) w :=
      fun w _ ↦ (hf_diff (s, w)).comp w ((differentiableAt_const s).prodMk differentiableAt_id)
    have hbound_s : ∀ w ∈ Metric.closedBall (0 : E) R_ball,
        ‖fderiv ℝ (fun u ↦ f s u) w‖₊ ≤ L_f_nn := fun w hw ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, fderiv_slice_snd_eq hf_diff s w]
      exact (hL₀ (s, w) ⟨hs, hw⟩).trans (le_max_right 0 L₀)
    have hconv := (convex_closedBall (0 : E) R_ball).lipschitzOnWith_of_nnNorm_fderiv_le
      hdiff_s hbound_s
    simpa [dist_eq_norm, L_f] using hconv.dist_le_mul v₁ hv₁ v₂ hv₂

private lemma interval_shift_mem_Icc
    {t₀ tFinal k : ℝ} {t h : ℝ}
    (ht : t ∈ Set.Ioo (t₀ - 1) (tFinal + 1)) (hh : |h| ≤ 1)
    {j : ℝ} (hj0 : 0 ≤ j) (hjk : j ≤ k) :
    t + j * h ∈ Set.Icc (t₀ - 1 - k) (tFinal + 1 + k) := by
  have hjh : |j * h| ≤ k := by
    rw [abs_mul, abs_of_nonneg hj0]
    exact (mul_le_mul_of_nonneg_left hh hj0).trans (by linarith)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hjh
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma lmm_fixedPt_step_eq
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k) (hαk : M.alpha (Fin.last k) ≠ 0)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (ySeq : ℕ → E) {N n : ℕ} (hn : n < N)
    (hlmm : IsLMMTrajectory M f t₀ h ySeq N) :
    ySeq (n + k) =
      NumericalAnalysis.stageAction (paperCompanionMatrix M)
          (fun r : Fin k ↦ ySeq (n + (Fin.rev r : ℕ))) ⟨0, hk⟩ +
        h • ((M.beta (Fin.last k) / M.alpha (Fin.last k)) •
            f (t₀ + (n : ℝ) * h + (k : ℝ) * h) (ySeq (n + k)) +
          ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
            f (t₀ + (n : ℝ) * h + (j : ℝ) * h)
              ((fun r : Fin k ↦ ySeq (n + (Fin.rev r : ℕ))) (Fin.rev j))) := by
  have hrec := hlmm n hn
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hrec
  simp only [Fin.val_last, Fin.val_castSucc] at hrec
  have hcast : ∀ j : ℕ, t₀ + ((n + j : ℕ) : ℝ) * h = t₀ + (n : ℝ) * h + (j : ℝ) * h := fun j ↦ by
    push_cast; ring
  rw [stageAction_paperCompanionMatrix_top_eq_neg_sum hk M]
  have hsum_alpha :
      (∑ j : Fin k,
          (-M.alpha j.castSucc / M.alpha (Fin.last k)) • ySeq (n + (Fin.rev (Fin.rev j) : ℕ))) =
        (M.alpha (Fin.last k))⁻¹ • (- ∑ j : Fin k, M.alpha j.castSucc • ySeq (n + (j : ℕ))) := by
    rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.rev_rev, div_eq_inv_mul, smul_smul]
    rw [mul_neg, neg_smul]
  have hsum_beta :
      (∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
          f (t₀ + (n : ℝ) * h + (j : ℝ) * h) (ySeq (n + (Fin.rev (Fin.rev j) : ℕ)))) =
        (M.alpha (Fin.last k))⁻¹ •
          ∑ j : Fin k, M.beta j.castSucc •
            f (t₀ + ((n + (j : ℕ) : ℕ) : ℝ) * h) (ySeq (n + (j : ℕ))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.rev_rev, hcast, div_eq_inv_mul, smul_smul]
  dsimp only
  rw [hsum_alpha, hsum_beta]
  have hsolve : M.alpha (Fin.last k) • ySeq (n + k) =
      (- ∑ j : Fin k, M.alpha j.castSucc • ySeq (n + (j : ℕ))) +
        h • (M.beta (Fin.last k) • f (t₀ + (n : ℝ) * h + (k : ℝ) * h) (ySeq (n + k)) +
          ∑ j : Fin k, M.beta j.castSucc •
            f (t₀ + ((n + (j : ℕ) : ℕ) : ℝ) * h) (ySeq (n + (j : ℕ)))) := by
    have hadd := eq_sub_of_add_eq hrec
    rw [hadd, hcast k]
    have hsplit : (∑ x : Fin k, (h * M.beta x.castSucc) •
          f (t₀ + ((n + (x : ℕ) : ℕ) : ℝ) * h) (ySeq (n + (x : ℕ)))) =
        h • ∑ x : Fin k, M.beta x.castSucc •
          f (t₀ + ((n + (x : ℕ) : ℕ) : ℝ) * h) (ySeq (n + (x : ℕ))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]
    rw [hsplit]
    module
  have hscaled := congrArg ((M.alpha (Fin.last k))⁻¹ • ·) hsolve
  rw [smul_smul, inv_mul_cancel₀ hαk, one_smul] at hscaled
  conv_lhs => rw [hscaled]
  rw [smul_add, smul_comm (M.alpha (Fin.last k))⁻¹ h, smul_add, smul_smul, div_eq_inv_mul]

/-- Existence of the canonical companion-GLM one-step reformulation `\eqref{onestepreformulation}`
of a consistent $k$-step linear multistep method (`k ≥ 1`, `α_k ≠ 0`) on a smooth ODE
$y' = f(t, y)$, establishing Steps 1–4 of Theorem `\label{convergencethm}`:
- $B = \mathrm{paperCompanionMatrix}\,M$ and an autonomous $n$-independent increment $\Phi$
  (Step 2);
- $C^m$ regularity of $\Phi$ on an open tube $\Omega$ around
  $\{(t, \mathbf{1} \otimes y_{\mathrm{ext}}(t), 0) : t \in [t_0, t_{\mathrm{final}}]\}$
  (Step 1);
- $O(h^{p+1})$ local stage defect from order-$p$ consistency (Step 3);
- strict stability of $G$ from `SatisfiesPaperStrictRootCondition M` (Step 4);
- exact LMM–GLM trajectory equivalence (unconditionally for explicit LMMs, and under the
  branch proximity bound $r_{\mathrm{branch}}$ for implicit LMMs). -/
theorem exists_lmm_glm_reformulation
    {k : ℕ} (hk : 1 ≤ k) (M : LinearMultistep k)
    (hαk : M.alpha (Fin.last k) ≠ 0) (hcons : M.IsConsistent)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiff ℝ (m : ℕ) (Function.uncurry f))
    {t₀ tFinal : ℝ} (ht : t₀ < tFinal)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ tFinal ⊆ U)
    {y : ℝ → E} (hy : ∀ t ∈ U, HasDerivAt y (f t (y t)) t) :
    ∃ (G : NumericalAnalysis.GeneralLinearMethod k E)
      (Ω : Set (ℝ × (Fin k → E) × ℝ)) (yExt : ℝ → E) (h₀ r_branch : ℝ),
      G.propMatrix = paperCompanionMatrix M ∧
      0 < h₀ ∧
      0 < r_branch ∧
      ContDiff ℝ (m + 1 : ℕ) yExt ∧
      (∀ t ∈ Set.Icc t₀ tFinal, yExt t = y t) ∧
      IsOpen Ω ∧
      (∀ t ∈ Set.Icc t₀ tFinal, (t, lmmRefProfile k yExt t 0, (0 : ℝ)) ∈ Ω) ∧
      ContDiffOn ℝ (m : ℕ)
        (fun x : ℝ × (Fin k → E) × ℝ ↦ G.increment x.1 x.2.1 x.2.2) Ω ∧
      (∀ {p : ℕ}, 1 ≤ p → p ≤ m → M.IsConsistentOfOrder p →
        ∃ C_loc ≥ (0 : ℝ), ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Ioc 0 h₀,
          t + (k : ℝ) * h ≤ tFinal →
          ‖lmmRefProfile k yExt (t + h) h - G.step t h (lmmRefProfile k yExt t h)‖ ≤
            C_loc * h ^ (p + 1)) ∧
      (SatisfiesPaperStrictRootCondition M → G.IsStrictlyStable) ∧
      (∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ → ∀ {N : ℕ},
        t₀ + ((N + (k - 1) : ℕ) : ℝ) * h ≤ tFinal →
        ∀ {ySeq : ℕ → E}, IsLMMTrajectory M f t₀ h ySeq N →
        (¬ M.IsExplicit → ∀ n ≤ N + (k - 1), ‖ySeq n - y (t₀ + (n : ℝ) * h)‖ ≤ r_branch) →
        ∀ n ≤ N,
          G.trajectory t₀ h (fun r : Fin k ↦ ySeq (Fin.rev r)) n =
            fun r : Fin k ↦ ySeq (n + (Fin.rev r : ℕ))) := by
  have hcompE : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨ε, yExt, hε_pos, hyExt_cd, hyExt_eq⟩ :=
    exists_contDiff_ode_extension hU ht hsub hf hy
  have hyExt_cd2 : ContDiff ℝ (2 : ℕ) yExt :=
    hyExt_cd.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hf_cd1 : ContDiff ℝ (1 : ℕ) (Function.uncurry f) :=
    hf.of_le (by exact_mod_cast hm)
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf_cd1.differentiable (by decide)
  obtain ⟨M_y, hM_y0, hM_y_ub, -⟩ :=
    exists_yExt_lip_bound (by linarith : t₀ - 1 ≤ tFinal + 1) hyExt_cd2
  obtain ⟨L_y, hL_y0, -, hyExt_lip⟩ :=
    exists_yExt_lip_bound ht.le hyExt_cd2
  obtain ⟨M_f, hM_f0, L_f, hL_f0, hf_ub, hfd_ub, hf_lip⟩ :=
    exists_f_cylinder_bounds hf_cd1 (t₀ - 1 - (k : ℝ)) (tFinal + 1 + (k : ℝ)) (M_y + 2)
  let g₀ : (Fin k → E) → E := fun Y ↦
    NumericalAnalysis.stageAction (paperCompanionMatrix M) Y ⟨0, hk⟩
  let K_A : ℝ := LinearMultistep.matrixInfNorm (paperCompanionMatrix M)
  have hK_A0 : 0 ≤ K_A := LinearMultistep.matrixInfNorm_nonneg _
  let δ_Y : ℝ := 1 / (4 * (K_A + 1))
  have hδ_Y_pos : 0 < δ_Y := by positivity
  have hδ_Y_le : δ_Y ≤ 1 / 4 := by
    dsimp [δ_Y]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hKA_δ : K_A * δ_Y ≤ 1 / 4 := by
    dsimp [δ_Y]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let B_sum : ℝ := (∑ j : Fin (k + 1), |M.beta j|) / |M.alpha (Fin.last k)|
  have hB_sum0 : 0 ≤ B_sum := by
    dsimp [B_sum]
    positivity
  let b_last : ℝ := |M.beta (Fin.last k)| / |M.alpha (Fin.last k)|
  have hb_last0 : 0 ≤ b_last := by positivity
  let h_max : ℝ := min 1 (min (1 / (4 * (B_sum * M_f + 1))) (1 / (2 * (b_last * L_f + 1))))
  have hh_max_pos : 0 < h_max := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hh_max_le_one : h_max ≤ 1 := min_le_left _ _
  have hh_max_Mf : h_max * B_sum * M_f ≤ 1 / 4 := by
    have h1 : h_max ≤ 1 / (4 * (B_sum * M_f + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : h_max * (B_sum * M_f + 1) ≤ 1 / 4 := by
      have hp : 0 < B_sum * M_f + 1 := by positivity
      calc
        h_max * (B_sum * M_f + 1) ≤ (1 / (4 * (B_sum * M_f + 1))) * (B_sum * M_f + 1) :=
          mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 / 4 := by field_simp [hp.ne']
    nlinarith [hh_max_pos]
  have hh_max_Lf : h_max * b_last * L_f ≤ 1 / 2 := by
    have h1 : h_max ≤ 1 / (2 * (b_last * L_f + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : h_max * (b_last * L_f + 1) ≤ 1 / 2 := by
      have hp : 0 < b_last * L_f + 1 := by positivity
      calc
        h_max * (b_last * L_f + 1) ≤ (1 / (2 * (b_last * L_f + 1))) * (b_last * L_f + 1) :=
          mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 / 2 := by field_simp [hp.ne']
    nlinarith [hh_max_pos]
  let Ω : Set (ℝ × (Fin k → E) × ℝ) :=
    {x | x.1 ∈ Set.Ioo (t₀ - 1) (tFinal + 1) ∧
      ‖x.2.1 - (fun _ : Fin k ↦ yExt x.1)‖ < δ_Y ∧ |x.2.2| < h_max}
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {x : ℝ × (Fin k → E) × ℝ | x.1 ∈ Set.Ioo (t₀ - 1) (tFinal + 1)} :=
      isOpen_Ioo.preimage continuous_fst
    have h2 : IsOpen {x : ℝ × (Fin k → E) × ℝ |
        ‖x.2.1 - (fun _ : Fin k ↦ yExt x.1)‖ < δ_Y} :=
      isOpen_Iio.preimage (Continuous.norm (continuous_fst.comp continuous_snd |>.sub
        (continuous_pi fun _ ↦ hyExt_cd2.continuous.comp continuous_fst)))
    have h3 : IsOpen {x : ℝ × (Fin k → E) × ℝ | |x.2.2| < h_max} :=
      isOpen_Iio.preimage (continuous_abs.comp (continuous_snd.comp continuous_snd))
    exact h1.inter (h2.inter h3)
  let T : (ℝ × (Fin k → E) × ℝ) → E → E := fun x v ↦
    g₀ x.2.1 + x.2.2 • ((M.beta (Fin.last k) / M.alpha (Fin.last k)) •
        f (x.1 + (k : ℝ) * x.2.2) v +
      ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
        f (x.1 + (j : ℝ) * x.2.2) (x.2.1 (Fin.rev j)))
  have hT_map : ∀ x ∈ Ω, ∀ v ∈ Metric.closedBall (yExt x.1) 1,
      ‖T x v - yExt x.1‖ ≤ 1 / 2 := by
    intro ⟨t, Y, h⟩ ⟨ht_mem, hY_mem, hh_mem⟩ v hv
    have ht_icc : t ∈ Set.Icc (t₀ - 1) (tFinal + 1) := Set.Ioo_subset_Icc_self ht_mem
    have hy_ub : ‖yExt t‖ ≤ M_y := hM_y_ub t ht_icc
    have hh_le1 : |h| ≤ 1 := hh_mem.le.trans hh_max_le_one
    have hg₀_diff : ‖g₀ Y - yExt t‖ ≤ 1 / 4 := by
      have hg₀_const : g₀ (fun _ : Fin k ↦ yExt t) = yExt t :=
        stageAction_paperCompanionMatrix_top_const hk hcons hαk (yExt t)
      have hsub_act : g₀ Y - yExt t =
          NumericalAnalysis.stageAction (paperCompanionMatrix M)
            (Y - fun _ ↦ yExt t) ⟨0, hk⟩ := by
        conv_lhs => rw [← hg₀_const]
        dsimp [g₀]
        rw [← Pi.sub_apply, ← NumericalAnalysis.stageAction_sub]
      rw [hsub_act]
      have hle := (norm_le_pi_norm _ ⟨0, hk⟩).trans (NumericalAnalysis.norm_stageAction_le
        (paperCompanionMatrix M) (Y - fun _ ↦ yExt t))
      exact hle.trans ((mul_le_mul_of_nonneg_left hY_mem.le hK_A0).trans hKA_δ)
    have hv_ball : v ∈ Metric.closedBall (0 : E) (M_y + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      calc
        ‖v‖ = ‖(v - yExt t) + yExt t‖ := by congr 1; abel
        _ ≤ ‖v - yExt t‖ + ‖yExt t‖ := norm_add_le _ _
        _ ≤ 1 + M_y := add_le_add hv hy_ub
        _ ≤ M_y + 2 := by linarith
    have hY_ball : ∀ r : Fin k, Y r ∈ Metric.closedBall (0 : E) (M_y + 2) := fun r ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hr : ‖Y r - yExt t‖ ≤ δ_Y := (norm_le_pi_norm (Y - fun _ ↦ yExt t) r).trans hY_mem.le
      calc
        ‖Y r‖ = ‖(Y r - yExt t) + yExt t‖ := by congr 1; abel
        _ ≤ ‖Y r - yExt t‖ + ‖yExt t‖ := norm_add_le _ _
        _ ≤ δ_Y + M_y := add_le_add hr hy_ub
        _ ≤ M_y + 2 := by linarith [hδ_Y_le]
    have hfv : ‖f (t + (k : ℝ) * h) v‖ ≤ M_f :=
      hf_ub _ (interval_shift_mem_Icc ht_mem hh_le1 (Nat.cast_nonneg k) le_rfl) v hv_ball
    have hfY : ∀ j : Fin k, ‖f (t + (j : ℝ) * h) (Y (Fin.rev j))‖ ≤ M_f := fun j ↦
      hf_ub _ (interval_shift_mem_Icc ht_mem hh_le1 (Nat.cast_nonneg _) (by
        exact_mod_cast j.isLt.le)) _ (hY_ball (Fin.rev j))
    have htail : ‖h • ((M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (t + (k : ℝ) * h) v +
        ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
          f (t + (j : ℝ) * h) (Y (Fin.rev j)))‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsum_le : ‖(M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (t + (k : ℝ) * h) v +
          ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
            f (t + (j : ℝ) * h) (Y (Fin.rev j))‖ ≤ B_sum * M_f := by
        calc
          ‖(M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (t + (k : ℝ) * h) v +
              ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
                f (t + (j : ℝ) * h) (Y (Fin.rev j))‖
              ≤ ‖(M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (t + (k : ℝ) * h) v‖ +
                ∑ j : Fin k, ‖(M.beta j.castSucc / M.alpha (Fin.last k)) •
                  f (t + (j : ℝ) * h) (Y (Fin.rev j))‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le Finset.univ _))
          _ ≤ (|M.beta (Fin.last k)| / |M.alpha (Fin.last k)|) * M_f +
                ∑ j : Fin k, (|M.beta j.castSucc| / |M.alpha (Fin.last k)|) * M_f := by
              refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
              · rw [norm_smul, Real.norm_eq_abs, abs_div]
                exact mul_le_mul_of_nonneg_left hfv (by positivity)
              · rw [norm_smul, Real.norm_eq_abs, abs_div]
                exact mul_le_mul_of_nonneg_left (hfY j) (by positivity)
          _ = B_sum * M_f := by
              rw [← Finset.sum_mul, ← add_mul, ← Finset.sum_div, ← add_div,
                add_comm (|M.beta (Fin.last k)|), ← Fin.sum_univ_castSucc (fun j ↦ |M.beta j|)]
      exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg h)).trans
        ((mul_le_mul_of_nonneg_right hh_mem.le (mul_nonneg hB_sum0 hM_f0)).trans
          (by linarith [hh_max_Mf]))
    calc
      ‖T (t, Y, h) v - yExt t‖
          = ‖(g₀ Y - yExt t) + h • ((M.beta (Fin.last k) / M.alpha (Fin.last k)) •
              f (t + (k : ℝ) * h) v + ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
              f (t + (j : ℝ) * h) (Y (Fin.rev j)))‖ := by
            dsimp [T]
            congr 1
            abel
      _ ≤ ‖g₀ Y - yExt t‖ + ‖h • ((M.beta (Fin.last k) / M.alpha (Fin.last k)) •
            f (t + (k : ℝ) * h) v + ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
            f (t + (j : ℝ) * h) (Y (Fin.rev j)))‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hg₀_diff htail
      _ = 1 / 2 := by norm_num
  have hT_contr : ∀ x ∈ Ω, ∀ v₁ ∈ Metric.closedBall (yExt x.1) 1,
      ∀ v₂ ∈ Metric.closedBall (yExt x.1) 1,
      dist (T x v₁) (T x v₂) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
    intro ⟨t, Y, h⟩ ⟨ht_mem, _, hh_mem⟩ v₁ hv₁ v₂ hv₂
    have ht_icc : t ∈ Set.Icc (t₀ - 1) (tFinal + 1) := Set.Ioo_subset_Icc_self ht_mem
    have hy_ub : ‖yExt t‖ ≤ M_y := hM_y_ub t ht_icc
    have hh_le1 : |h| ≤ 1 := hh_mem.le.trans hh_max_le_one
    have hv_ball : ∀ v ∈ Metric.closedBall (yExt t) 1, v ∈ Metric.closedBall (0 : E) (M_y + 2) :=
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hv
        calc
          ‖v‖ = ‖(v - yExt t) + yExt t‖ := by congr 1; abel
          _ ≤ ‖v - yExt t‖ + ‖yExt t‖ := norm_add_le _ _
          _ ≤ 1 + M_y := add_le_add hv hy_ub
          _ ≤ M_y + 2 := by linarith
    have hdiff_eq : T (t, Y, h) v₁ - T (t, Y, h) v₂ =
        (h * (M.beta (Fin.last k) / M.alpha (Fin.last k))) •
          (f (t + (k : ℝ) * h) v₁ - f (t + (k : ℝ) * h) v₂) := by
      dsimp [T]
      module
    rw [dist_eq_norm, dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_div]
    have hfl := hf_lip _ (interval_shift_mem_Icc ht_mem hh_le1 (Nat.cast_nonneg k) le_rfl)
      v₁ (hv_ball v₁ hv₁) v₂ (hv_ball v₂ hv₂)
    calc
      |h| * b_last * ‖f (t + (k : ℝ) * h) v₁ - f (t + (k : ℝ) * h) v₂‖
          ≤ |h| * b_last * (L_f * ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left hfl (mul_nonneg (abs_nonneg h) hb_last0)
      _ = (|h| * b_last * L_f) * ‖v₁ - v₂‖ := by ring
      _ ≤ (h_max * b_last * L_f) * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh_mem.le hb_last0) hL_f0)
          (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_right hh_max_Lf (norm_nonneg _)
  let T_sub (x : ℝ × (Fin k → E) × ℝ) (hx : x ∈ Ω) :
      Metric.closedBall (yExt x.1) 1 → Metric.closedBall (yExt x.1) 1 :=
    fun v ↦ ⟨T x v.1, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hT_map x hx v.1 v.2).trans (by norm_num)⟩
  have hT_sub_contr : ∀ (x : ℝ × (Fin k → E) × ℝ) (hx : x ∈ Ω),
      ContractingWith (1 / 2 : ℝ≥0) (T_sub x hx) := fun x hx ↦
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
      simpa [T_sub, Subtype.dist_eq] using hT_contr x hx v₁.1 v₁.2 v₂.1 v₂.2⟩
  classical
  let v_sol : (ℝ × (Fin k → E) × ℝ) → E := fun x ↦
    if hx : x ∈ Ω then
      have : Nonempty (Metric.closedBall (yExt x.1) 1) :=
        ⟨⟨yExt x.1, Metric.mem_closedBall_self zero_le_one⟩⟩
      have : CompleteSpace (Metric.closedBall (yExt x.1) 1) :=
        Metric.isClosed_closedBall.completeSpace_coe
      (ContractingWith.fixedPoint (T_sub x hx) (hT_sub_contr x hx)).1
    else 0
  have hv_mem : ∀ x ∈ Ω, ‖v_sol x - yExt x.1‖ ≤ 1 / 2 := fun x hx ↦ by
    have : Nonempty (Metric.closedBall (yExt x.1) 1) :=
      ⟨⟨yExt x.1, Metric.mem_closedBall_self zero_le_one⟩⟩
    have : CompleteSpace (Metric.closedBall (yExt x.1) 1) :=
      Metric.isClosed_closedBall.completeSpace_coe
    have hfp := (hT_sub_contr x hx).fixedPoint_isFixedPt
    have hfp_val : T x (v_sol x) = v_sol x := by
      have h1 := congrArg Subtype.val hfp
      simpa [v_sol, hx, T_sub] using h1
    have hv_ball : v_sol x ∈ Metric.closedBall (yExt x.1) 1 := by
      simp only [v_sol, hx, ↓reduceDIte]
      exact Subtype.prop _
    rw [← hfp_val]
    exact hT_map x hx (v_sol x) hv_ball
  have hv_fixed : ∀ x ∈ Ω, T x (v_sol x) = v_sol x := fun x hx ↦ by
    have : Nonempty (Metric.closedBall (yExt x.1) 1) :=
      ⟨⟨yExt x.1, Metric.mem_closedBall_self zero_le_one⟩⟩
    have : CompleteSpace (Metric.closedBall (yExt x.1) 1) :=
      Metric.isClosed_closedBall.completeSpace_coe
    have hfp := (hT_sub_contr x hx).fixedPoint_isFixedPt
    have h1 := congrArg Subtype.val hfp
    simpa [v_sol, hx, T_sub] using h1
  have hv_unique : ∀ x ∈ Ω, ∀ w ∈ Metric.closedBall (yExt x.1) 1,
      T x w = w → w = v_sol x := fun x hx w hw_ball hTw ↦ by
    have : Nonempty (Metric.closedBall (yExt x.1) 1) :=
      ⟨⟨yExt x.1, Metric.mem_closedBall_self zero_le_one⟩⟩
    have : CompleteSpace (Metric.closedBall (yExt x.1) 1) :=
      Metric.isClosed_closedBall.completeSpace_coe
    have hfix : Function.IsFixedPt (T_sub x hx) ⟨w, hw_ball⟩ := by
      ext; simpa [T_sub] using hTw
    have heq := (hT_sub_contr x hx).fixedPoint_unique hfix
    simpa [v_sol, hx] using congrArg Subtype.val heq
  have hv_dist_le : ∀ x ∈ Ω, ∀ w ∈ Metric.closedBall (yExt x.1) 1,
      ‖w - v_sol x‖ ≤ 2 * ‖w - T x w‖ := fun x hx w hw_ball ↦ by
    have : Nonempty (Metric.closedBall (yExt x.1) 1) :=
      ⟨⟨yExt x.1, Metric.mem_closedBall_self zero_le_one⟩⟩
    have : CompleteSpace (Metric.closedBall (yExt x.1) 1) :=
      Metric.isClosed_closedBall.completeSpace_coe
    have hle := (hT_sub_contr x hx).dist_fixedPoint_le ⟨w, hw_ball⟩
    have hdist1 :
        dist ⟨w, hw_ball⟩ (ContractingWith.fixedPoint (T_sub x hx) (hT_sub_contr x hx)) =
          ‖w - v_sol x‖ := by
      simp [v_sol, hx, Subtype.dist_eq, dist_eq_norm]
    have hdist2 : dist ⟨w, hw_ball⟩ (T_sub x hx ⟨w, hw_ball⟩) = ‖w - T x w‖ := by
      simp [T_sub, Subtype.dist_eq, dist_eq_norm]
    have hhalf : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hdist1, hdist2, hhalf] at hle
    linarith
  have hv_cd : ContDiffOn ℝ (m : ℕ) v_sol Ω := by
    rw [hΩ_open.contDiffOn_iff]
    intro x₀ hx₀
    let F : (ℝ × (Fin k → E) × ℝ) × E → E := fun p ↦ p.2 - T p.1 p.2
    have hF_cd : ContDiff ℝ (m : ℕ) F := by
      have hg₀_cd : ContDiff ℝ (m : ℕ) (fun p : (ℝ × (Fin k → E) × ℝ) × E ↦ g₀ p.1.2.1) := by
        have heq : (fun p : (ℝ × (Fin k → E) × ℝ) × E ↦ g₀ p.1.2.1) =
            fun p ↦ ∑ j : Fin k, paperCompanionMatrix M ⟨0, hk⟩ j • p.1.2.1 j := by
          ext p; simp [g₀, NumericalAnalysis.stageAction_apply]
        rw [heq]
        exact ContDiff.sum fun j _ ↦ contDiff_const.smul
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
            (φ := fun _ ↦ E) j).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
      have hlast_cd : ContDiff ℝ (m : ℕ) (fun p : (ℝ × (Fin k → E) × ℝ) × E ↦
          (M.beta (Fin.last k) / M.alpha (Fin.last k)) •
            f (p.1.1 + (k : ℝ) * p.1.2.2) p.2) :=
        contDiff_const.smul (contDiff_uncurry_snd_eval hf
          ((contDiff_fst.comp contDiff_fst).add
            (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
          contDiff_snd)
      have hsum_cd : ContDiff ℝ (m : ℕ) (fun p : (ℝ × (Fin k → E) × ℝ) × E ↦
          ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
            f (p.1.1 + (j : ℝ) * p.1.2.2) (p.1.2.1 (Fin.rev j))) :=
        ContDiff.sum fun j _ ↦ contDiff_const.smul (contDiff_uncurry_snd_eval hf
          ((contDiff_fst.comp contDiff_fst).add
            (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
            (φ := fun _ ↦ E) (Fin.rev j)).contDiff.comp
              (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))
      exact contDiff_snd.sub
        (hg₀_cd.add ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).smul
          (hlast_cd.add hsum_cd)))
    have hm_ne : ((m : ℕ) : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : m ≠ 0)
    have hF_diff : Differentiable ℝ F := hF_cd.differentiable hm_ne
    have hcdf : ContDiffAt ℝ (m : ℕ) F (x₀, v_sol x₀) := hF_cd.contDiffAt
    have hfd_eq : fderiv ℝ F (x₀, v_sol x₀) ∘L ContinuousLinearMap.inr ℝ _ E =
        ContinuousLinearMap.id ℝ E -
          (x₀.2.2 * (M.beta (Fin.last k) / M.alpha (Fin.last k))) •
            fderiv ℝ (fun w ↦ f (x₀.1 + (k : ℝ) * x₀.2.2) w) (v_sol x₀) := by
      rw [fderiv_comp_inr_eq (hF_diff (x₀, v_sol x₀))]
      let c_const : E := g₀ x₀.2.1 + x₀.2.2 • ∑ j : Fin k,
        (M.beta j.castSucc / M.alpha (Fin.last k)) •
          f (x₀.1 + (j : ℝ) * x₀.2.2) (x₀.2.1 (Fin.rev j))
      have hslice : (fun w ↦ F (x₀, w)) = fun w ↦
          (w - (x₀.2.2 * (M.beta (Fin.last k) / M.alpha (Fin.last k))) •
            f (x₀.1 + (k : ℝ) * x₀.2.2) w) - c_const := by
        ext w
        dsimp [F, T, c_const]
        module
      have hf_s_diff : DifferentiableAt ℝ (fun w ↦ f (x₀.1 + (k : ℝ) * x₀.2.2) w) (v_sol x₀) :=
        (hf_diff _).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
      have hhd : HasFDerivAt (fun w ↦ F (x₀, w))
          (ContinuousLinearMap.id ℝ E -
            (x₀.2.2 * (M.beta (Fin.last k) / M.alpha (Fin.last k))) •
              fderiv ℝ (fun w ↦ f (x₀.1 + (k : ℝ) * x₀.2.2) w) (v_sol x₀)) (v_sol x₀) := by
        rw [hslice]
        exact ((hasFDerivAt_id (v_sol x₀)).sub
          (hf_s_diff.hasFDerivAt.const_smul _)).sub_const c_const
      exact hhd.fderiv
    have hA_norm : ‖(x₀.2.2 * (M.beta (Fin.last k) / M.alpha (Fin.last k))) •
        fderiv ℝ (fun w ↦ f (x₀.1 + (k : ℝ) * x₀.2.2) w) (v_sol x₀)‖ < 1 := by
      rcases hx₀ with ⟨ht₀_mem, hY₀_mem, hh₀_mem⟩
      have hh₀_le1 : |x₀.2.2| ≤ 1 := hh₀_mem.le.trans hh_max_le_one
      have hs_mem := interval_shift_mem_Icc ht₀_mem hh₀_le1 (Nat.cast_nonneg k) le_rfl
      have hv_ball : v_sol x₀ ∈ Metric.closedBall (0 : E) (M_y + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy_ub : ‖yExt x₀.1‖ ≤ M_y := hM_y_ub x₀.1 (Set.Ioo_subset_Icc_self ht₀_mem)
        have hvm := hv_mem x₀ ⟨ht₀_mem, hY₀_mem, hh₀_mem⟩
        calc
          ‖v_sol x₀‖ = ‖(v_sol x₀ - yExt x₀.1) + yExt x₀.1‖ := by congr 1; abel
          _ ≤ ‖v_sol x₀ - yExt x₀.1‖ + ‖yExt x₀.1‖ := norm_add_le _ _
          _ ≤ 1 / 2 + M_y := add_le_add hvm hy_ub
          _ ≤ M_y + 2 := by linarith
      have hfd_le : ‖fderiv ℝ (fun w ↦ f (x₀.1 + (k : ℝ) * x₀.2.2) w) (v_sol x₀)‖ ≤ L_f :=
        hfd_ub _ hs_mem _ hv_ball
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div]
      calc
        |x₀.2.2| * b_last * ‖fderiv ℝ (fun w ↦ f (x₀.1 + (k : ℝ) * x₀.2.2) w) (v_sol x₀)‖
            ≤ |x₀.2.2| * b_last * L_f := mul_le_mul_of_nonneg_left hfd_le (by positivity)
        _ ≤ h_max * b_last * L_f :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hh₀_mem.le hb_last0) hL_f0
        _ ≤ 1 / 2 := hh_max_Lf
        _ < 1 := by norm_num
    have hif₂ : (fderiv ℝ F (x₀, v_sol x₀) ∘L ContinuousLinearMap.inr ℝ _ E).IsInvertible := by
      rw [hfd_eq]
      exact isInvertible_id_sub_of_norm_lt_one hA_norm
    let ψ := hcdf.implicitFunction hm_ne hif₂
    have hψ_cd : ContDiffAt ℝ (m : ℕ) ψ x₀ := hcdf.contDiffAt_implicitFunction hm_ne hif₂
    have hψ_eq : ∀ᶠ x in 𝓝 x₀, F (x, ψ x) = F (x₀, v_sol x₀) :=
      hcdf.eventually_apply_implicitFunction hm_ne hif₂
    have hF₀ : F (x₀, v_sol x₀) = 0 := by
      dsimp [F]; rw [hv_fixed x₀ hx₀, sub_self]
    have hψ_cont : ContinuousAt ψ x₀ := hψ_cd.continuousAt
    have hnorm_cont : ContinuousAt (fun x : ℝ × (Fin k → E) × ℝ ↦ ‖ψ x - yExt x.1‖) x₀ :=
      (hψ_cont.sub (hyExt_cd2.continuous.continuousAt.comp continuousAt_fst)).norm
    have hnorm_lt : ‖ψ x₀ - yExt x₀.1‖ < 1 := by
      have hψ₀ : ψ x₀ = v_sol x₀ := by
        simpa [ψ] using hcdf.implicitFunction_apply_self hm_ne hif₂
      rw [hψ₀]
      exact (hv_mem x₀ hx₀).trans_lt (by norm_num)
    have hball_nhds : ∀ᶠ x in 𝓝 x₀, ψ x ∈ Metric.closedBall (yExt x.1) 1 := by
      filter_upwards [hnorm_cont.eventually (gt_mem_nhds hnorm_lt)] with x hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx.le
    have hev_eq : v_sol =ᶠ[𝓝 x₀] ψ := by
      filter_upwards [hΩ_open.mem_nhds hx₀, hψ_eq, hball_nhds] with x hxΩ hxF hxball
      have hxT : T x (ψ x) = ψ x := by
        rw [hF₀] at hxF
        exact (sub_eq_zero.mp hxF).symm
      exact (hv_unique x hxΩ (ψ x) hxball hxT).symm
    exact hψ_cd.congr_of_eventuallyEq hev_eq
  let G : NumericalAnalysis.GeneralLinearMethod k E :=
    { propMatrix := paperCompanionMatrix M
      increment := fun t Y h r ↦
        if (r : ℕ) = 0 then
          (M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (t + (k : ℝ) * h) (v_sol (t, Y, h)) +
            ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
              f (t + (j : ℝ) * h) (Y (Fin.rev j))
        else 0 }
  let r_branch : ℝ := min (δ_Y / 3) (1 / 3)
  let h₀ : ℝ :=
    min (h_max / 2) (min (δ_Y / (3 * (L_y * (k : ℝ) + 1))) (1 / (3 * (L_y * (k : ℝ) + 1))))
  have hr_branch_pos : 0 < r_branch := lt_min (by positivity) (by positivity)
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hh₀_lt_hmax : h₀ < h_max :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh_max_pos)
  have hLy_k_δ : L_y * (k : ℝ) * h₀ ≤ δ_Y / 3 := by
    have h1 : h₀ ≤ δ_Y / (3 * (L_y * (k : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hp : 0 < L_y * (k : ℝ) + 1 := by positivity
    have h2 : (L_y * (k : ℝ) + 1) * h₀ ≤ δ_Y / 3 := by
      calc
        (L_y * (k : ℝ) + 1) * h₀
            ≤ (L_y * (k : ℝ) + 1) * (δ_Y / (3 * (L_y * (k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hp.le
        _ = δ_Y / 3 := by field_simp [hp.ne']
    nlinarith [hh₀_pos]
  have hLy_k_one : L_y * (k : ℝ) * h₀ ≤ 1 / 3 := by
    have h1 : h₀ ≤ 1 / (3 * (L_y * (k : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hp : 0 < L_y * (k : ℝ) + 1 := by positivity
    have h2 : (L_y * (k : ℝ) + 1) * h₀ ≤ 1 / 3 := by
      calc
        (L_y * (k : ℝ) + 1) * h₀
            ≤ (L_y * (k : ℝ) + 1) * (1 / (3 * (L_y * (k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hp.le
        _ = 1 / 3 := by field_simp [hp.ne']
    nlinarith [hh₀_pos]
  refine ⟨G, Ω, yExt, h₀, r_branch, rfl, hh₀_pos, hr_branch_pos, hyExt_cd, ?_, hΩ_open,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht_icc
    exact hyExt_eq t ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩
  · intro t ht_icc
    refine ⟨⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩, ?_, ?_⟩
    · have hzero : lmmRefProfile k yExt t 0 = fun _ : Fin k ↦ yExt t := by
        ext j; exact lmmRefProfile_zero_right k yExt t j
      simpa [hzero] using hδ_Y_pos
    · simpa using hh_max_pos
  · rw [contDiffOn_pi]
    intro r
    by_cases hr : (r : ℕ) = 0
    · have heq : (fun x : ℝ × (Fin k → E) × ℝ ↦ G.increment x.1 x.2.1 x.2.2 r) =
          fun x ↦
            (M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (x.1 + (k : ℝ) * x.2.2) (v_sol x) +
              ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
                f (x.1 + (j : ℝ) * x.2.2) (x.2.1 (Fin.rev j)) := by
        ext x; simp [G, hr]
      rw [heq]
      have hfst : ContDiffOn ℝ (m : ℕ) (fun x : ℝ × (Fin k → E) × ℝ ↦ x.1) Ω :=
        contDiff_fst.contDiffOn
      have hsnd_fst : ContDiffOn ℝ (m : ℕ) (fun x : ℝ × (Fin k → E) × ℝ ↦ x.2.1) Ω :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      have hsnd_snd : ContDiffOn ℝ (m : ℕ) (fun x : ℝ × (Fin k → E) × ℝ ↦ x.2.2) Ω :=
        (contDiff_snd.comp contDiff_snd).contDiffOn
      have hterm1 : ContDiffOn ℝ (m : ℕ) (fun x : ℝ × (Fin k → E) × ℝ ↦
          (M.beta (Fin.last k) / M.alpha (Fin.last k)) •
            f (x.1 + (k : ℝ) * x.2.2) (v_sol x)) Ω :=
        contDiffOn_const.smul (contDiffOn_uncurry_snd_eval hf
          (hfst.add (contDiffOn_const.mul hsnd_snd)) hv_cd)
      have hterm2 : ContDiffOn ℝ (m : ℕ) (fun x : ℝ × (Fin k → E) × ℝ ↦
          ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
            f (x.1 + (j : ℝ) * x.2.2) (x.2.1 (Fin.rev j))) Ω :=
        ContDiffOn.sum fun j _ ↦ contDiffOn_const.smul (contDiffOn_uncurry_snd_eval hf
          (hfst.add (contDiffOn_const.mul hsnd_snd))
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
            (φ := fun _ ↦ E) (Fin.rev j)).contDiff.comp_contDiffOn hsnd_fst))
      exact hterm1.add hterm2
    · have heq : (fun x : ℝ × (Fin k → E) × ℝ ↦ G.increment x.1 x.2.1 x.2.2 r) = fun _ ↦ 0 := by
        ext x; simp [G, hr]
      rw [heq]
      exact contDiffOn_const
  · intro p hp1 hpm hordp
    have hyExt_cdp : ContDiff ℝ (p + 1 : ℕ) yExt :=
      hyExt_cd.of_le (by exact_mod_cast (by omega : p + 1 ≤ m + 1))
    have hcont_p1 : Continuous (iteratedDeriv (p + 1) yExt) :=
      (contDiff_nat_iff_iteratedDeriv.mp hyExt_cdp).1 (p + 1) le_rfl
    obtain ⟨M_p1, hMp1⟩ := (isCompact_Icc (a := t₀) (b := tFinal)).exists_bound_of_continuousOn
      hcont_p1.continuousOn
    let M_bound : ℝ := max 0 M_p1
    have hM_bound0 : 0 ≤ M_bound := le_max_left _ _
    let C_def_sum : ℝ := ∑ j : Fin (k + 1),
      ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |M.alpha j| +
        (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.beta j|)
    have hC_def_sum0 : 0 ≤ C_def_sum := Finset.sum_nonneg fun j _ ↦ by positivity
    let C_loc : ℝ := (2 / |M.alpha (Fin.last k)|) * (M_bound * C_def_sum)
    refine ⟨C_loc, by positivity, fun t ht_icc h hh htk ↦ ?_⟩
    have hh_pos : 0 < h := hh.1
    have hh_le : h ≤ h₀ := hh.2
    let Z : Fin k → E := lmmRefProfile k yExt t h
    have hxZ : (t, Z, h) ∈ Ω := by
      refine ⟨⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩, ?_, ?_⟩
      · refine lt_of_le_of_lt
          ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ_Y / 3)).mpr fun r ↦ ?_)
          (by linarith [hδ_Y_pos])
        rw [Pi.sub_apply]
        have hs_mem : t + ((k - 1 - (r : ℕ) : ℕ) : ℝ) * h ∈ Set.Icc t₀ tFinal := by
          have hrk : ((k - 1 - (r : ℕ) : ℕ) : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by omega : k - 1 - (r : ℕ) ≤ k)
          exact ⟨by linarith [ht_icc.1, mul_nonneg (Nat.cast_nonneg (k - 1 - (r : ℕ))) hh_pos.le],
            by linarith [htk, mul_le_mul_of_nonneg_right hrk hh_pos.le]⟩
        calc
          ‖Z r - yExt t‖ = ‖yExt (t + ((k - 1 - (r : ℕ) : ℕ) : ℝ) * h) - yExt t‖ := rfl
          _ ≤ L_y * |((k - 1 - (r : ℕ) : ℕ) : ℝ) * h| := by
              simpa [add_sub_cancel_left] using hyExt_lip _ hs_mem t ht_icc
          _ ≤ L_y * ((k : ℝ) * h₀) := by
              rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)]
              have hrk : ((k - 1 - (r : ℕ) : ℕ) : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (by omega : k - 1 - (r : ℕ) ≤ k)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hrk hh_le hh_pos.le (Nat.cast_nonneg k)) hL_y0
          _ = L_y * (k : ℝ) * h₀ := by ring
          _ ≤ δ_Y / 3 := hLy_k_δ
      · rw [abs_of_pos hh_pos]
        exact hh_le.trans_lt hh₀_lt_hmax
    let w : E := yExt (t + (k : ℝ) * h)
    have hwk_mem : t + (k : ℝ) * h ∈ Set.Icc t₀ tFinal :=
      ⟨by linarith [ht_icc.1, mul_nonneg (Nat.cast_nonneg k) hh_pos.le], htk⟩
    have hw_ball : w ∈ Metric.closedBall (yExt t) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖w - yExt t‖ ≤ L_y * |(k : ℝ) * h| := by
            simpa [w, add_sub_cancel_left] using hyExt_lip _ hwk_mem t ht_icc
        _ ≤ L_y * ((k : ℝ) * h₀) := by
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg k)) hL_y0
        _ = L_y * (k : ℝ) * h₀ := by ring
        _ ≤ 1 / 3 := hLy_k_one
        _ ≤ 1 := by norm_num
    have hyExt_deriv : ∀ j : Fin (k + 1),
        deriv yExt (t + (j : ℝ) * h) =
          f (t + (j : ℝ) * h) (yExt (t + (j : ℝ) * h)) := fun j ↦ by
      have hj_mem : t + (j : ℝ) * h ∈ Set.Icc t₀ tFinal := by
        have hj_le : ((j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
        exact ⟨by linarith [ht_icc.1, mul_nonneg (Nat.cast_nonneg (j : ℕ)) hh_pos.le],
          by linarith [htk, mul_le_mul_of_nonneg_right hj_le hh_pos.le]⟩
      have hs_U : t + (j : ℝ) * h ∈ U := hsub hj_mem
      have hs_ioo : t + (j : ℝ) * h ∈ Set.Ioo (t₀ - ε) (tFinal + ε) :=
        ⟨by linarith [hj_mem.1], by linarith [hj_mem.2]⟩
      have hev : yExt =ᶠ[𝓝 (t + (j : ℝ) * h)] y :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_ioo) fun s hs ↦
          hyExt_eq s (Set.Ioo_subset_Icc_self hs)
      rw [hev.deriv_eq, (hy _ hs_U).deriv, hyExt_eq _ (Set.Ioo_subset_Icc_self hs_ioo)]
    have hw_T_eq : w - T (t, Z, h) w =
        (M.alpha (Fin.last k))⁻¹ • M.multistepDefect yExt (deriv yExt) t h := by
      rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_castSucc, smul_add, Finset.smul_sum]
      have hterm_last : (M.alpha (Fin.last k))⁻¹ •
          (M.alpha (Fin.last k) • yExt (t + ((Fin.last k : ℕ) : ℝ) * h) -
            (h * M.beta (Fin.last k)) • deriv yExt (t + ((Fin.last k : ℕ) : ℝ) * h)) =
          w - h • ((M.beta (Fin.last k) / M.alpha (Fin.last k)) • f (t + (k : ℝ) * h) w) := by
        rw [hyExt_deriv (Fin.last k)]
        simp only [Fin.val_last, smul_sub, smul_smul, inv_mul_cancel₀ hαk, one_smul,
          w, div_eq_inv_mul]
        congr 2; ring
      have hterm_cast :
          (∑ j : Fin k, (M.alpha (Fin.last k))⁻¹ •
            (M.alpha j.castSucc • yExt (t + (j.castSucc : ℕ) * h) -
              (h * M.beta j.castSucc) • deriv yExt (t + (j.castSucc : ℕ) * h))) =
          -g₀ Z - h • ∑ j : Fin k, (M.beta j.castSucc / M.alpha (Fin.last k)) •
            f (t + (j : ℝ) * h) (Z (Fin.rev j)) := by
        have hg₀_eq : g₀ Z = ∑ j : Fin k,
            (-M.alpha j.castSucc / M.alpha (Fin.last k)) • yExt (t + (j : ℝ) * h) := by
          dsimp [g₀]
          rw [stageAction_paperCompanionMatrix_top_eq_neg_sum hk M]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [Z]
          rw [lmmRefProfile_apply, Fin.val_rev]
          have hj : k - 1 - (k - ((j : ℕ) + 1)) = (j : ℕ) := by
            have := j.isLt
            omega
          rw [hj]
        have hfZ_eq : ∀ j : Fin k,
            Z (Fin.rev j) = yExt (t + (j : ℝ) * h) := fun j ↦ by
          dsimp [Z]
          rw [lmmRefProfile_apply, Fin.val_rev]
          have hj : k - 1 - (k - ((j : ℕ) + 1)) = (j : ℕ) := by
            have := j.isLt
            omega
          rw [hj]
        rw [hg₀_eq, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hyExt_deriv j.castSucc, hfZ_eq j]
        simp only [Fin.val_castSucc, div_eq_inv_mul, smul_sub, smul_smul]
        module
      have hcast_last : (∑ x : Fin k, (M.alpha (Fin.last k))⁻¹ •
            (M.alpha x.castSucc • yExt (t + (x.castSucc : ℕ) * h) -
              (h * M.beta x.castSucc) • deriv yExt (t + (x.castSucc : ℕ) * h))) +
          (M.alpha (Fin.last k))⁻¹ •
            (M.alpha (Fin.last k) • yExt (t + ((Fin.last k : ℕ) : ℝ) * h) -
              (h * M.beta (Fin.last k)) • deriv yExt (t + ((Fin.last k : ℕ) : ℝ) * h)) =
          w - T (t, Z, h) w := by
        rw [hterm_cast, hterm_last]
        dsimp [T]
        module
      exact hcast_last.symm
    have hdef_le := LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder M hp1 hordp
      hyExt_cdp (t := t) (h := h) (M_bound := M_bound) hh_pos.le fun s hs ↦
        (hMp1 s ⟨by linarith [ht_icc.1, hs.1], by linarith [htk, hs.2]⟩).trans
          (le_max_right 0 M_p1)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hh_pos.le _))]
    intro r
    by_cases hr : (r : ℕ) = 0
    · have hr0 : r = ⟨0, hk⟩ := Fin.ext hr
      subst hr0
      have hlhs : lmmRefProfile k yExt (t + h) h ⟨0, hk⟩ = w := by
        rw [lmmRefProfile_apply]
        simp only [Nat.sub_zero, w]
        congr 1
        have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk]
          ring
        rw [← hk1]
        ring
      have hrhs : G.step t h Z ⟨0, hk⟩ = v_sol (t, Z, h) := by
        rw [← hv_fixed (t, Z, h) hxZ, NumericalAnalysis.GeneralLinearMethod.step_apply]
        simp [G, T, g₀]
      rw [Pi.sub_apply, hlhs, hrhs]
      calc
        ‖w - v_sol (t, Z, h)‖ ≤ 2 * ‖w - T (t, Z, h) w‖ :=
          hv_dist_le (t, Z, h) hxZ w hw_ball
        _ = (2 / |M.alpha (Fin.last k)|) * ‖M.multistepDefect yExt (deriv yExt) t h‖ := by
            rw [hw_T_eq, norm_smul, Real.norm_eq_abs, abs_inv]
            ring
        _ ≤ (2 / |M.alpha (Fin.last k)|) * (M_bound * h ^ (p + 1) * C_def_sum) :=
            mul_le_mul_of_nonneg_left hdef_le (by positivity)
        _ = C_loc * h ^ (p + 1) := by dsimp [C_loc]; ring
    · have hsucc_eq : G.step t h Z r = lmmRefProfile k yExt (t + h) h r := by
        rw [NumericalAnalysis.GeneralLinearMethod.step_apply, Pi.add_apply, Pi.smul_apply]
        have hinc : G.increment t Z h r = 0 := by simp [G, hr]
        rw [hinc, smul_zero, add_zero, stageAction_paperCompanionMatrix_succ]
        · dsimp [Z]
          rw [lmmRefProfile_apply, lmmRefProfile_apply]
          congr 1
          have hsub_eq : k - 1 - ((r : ℕ) - 1) = k - 1 - (r : ℕ) + 1 := by
            have := r.isLt; omega
          rw [hsub_eq, Nat.cast_add, Nat.cast_one]
          ring
        · exact hr
      rw [Pi.sub_apply, hsucc_eq, sub_self, norm_zero]
      positivity
  · intro ha4
    rw [NumericalAnalysis.GeneralLinearMethod.isStrictlyStable_iff]
    exact ⟨paperCompanionMatrix_powerBounded_of_strictRootCondition hαk ha4,
      aeval_one_charpoly_paperCompanionMatrix_of_isConsistent hcons hαk,
      (satisfiesPaperStrictRootCondition_iff.mp ha4).1⟩
  · intro h hh N hNk ySeq hlmm hbranch n hn
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hn_lt : n < N := Nat.lt_of_succ_le hn
      have ihn := ih hn_lt.le
      rw [NumericalAnalysis.GeneralLinearMethod.trajectory_succ, ihn]
      let Y_n : Fin k → E := fun r : Fin k ↦ ySeq (n + (Fin.rev r : ℕ))
      let t_n : ℝ := t₀ + (n : ℝ) * h
      have hstep_top : G.step t_n h Y_n ⟨0, hk⟩ = ySeq (n + k) := by
        have hfp_y : ySeq (n + k) = T (t_n, Y_n, h) (ySeq (n + k)) :=
          lmm_fixedPt_step_eq hk M hαk f t₀ h ySeq hn_lt hlmm
        by_cases hexp : M.IsExplicit
        · have hbl : M.beta (Fin.last k) = 0 := LinearMultistep.isExplicit_iff.mp hexp
          have hstep_eq : G.step t_n h Y_n ⟨0, hk⟩ = T (t_n, Y_n, h) (ySeq (n + k)) := by
            rw [NumericalAnalysis.GeneralLinearMethod.step_apply]
            simp [G, T, g₀, hbl]
          rw [hstep_eq, ← hfp_y]
        · have hbr := hbranch hexp
          have htn_icc : t_n ∈ Set.Icc t₀ tFinal := by
            have hle : n ≤ N + (k - 1) := by omega
            have h1 : (n : ℝ) ≤ ((N + (k - 1) : ℕ) : ℝ) := by exact_mod_cast hle
            dsimp only [t_n]
            exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hh.1.le],
              by linarith [hNk, mul_le_mul_of_nonneg_right h1 hh.1.le]⟩
          have hx_in : (t_n, Y_n, h) ∈ Ω := by
            refine ⟨⟨by linarith [htn_icc.1], by linarith [htn_icc.2]⟩, ?_, ?_⟩
            · refine lt_of_le_of_lt
                ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ_Y / 3 + δ_Y / 3)).mpr
                  fun r ↦ ?_)
                (by linarith [hδ_Y_pos])
              rw [Pi.sub_apply]
              have hidx_le : n + (Fin.rev r : ℕ) ≤ N + (k - 1) := by
                have hr_lt := (Fin.rev r).isLt
                omega
              let s_r : ℝ := t₀ + ((n + (Fin.rev r : ℕ) : ℕ) : ℝ) * h
              have hs_icc : s_r ∈ Set.Icc t₀ tFinal := by
                have h1 : ((n + (Fin.rev r : ℕ) : ℕ) : ℝ) ≤ ((N + (k - 1) : ℕ) : ℝ) := by
                  exact_mod_cast hidx_le
                have hmul0 : 0 ≤ ((n + (Fin.rev r : ℕ) : ℕ) : ℝ) * h :=
                  mul_nonneg (Nat.cast_nonneg _) hh.1.le
                dsimp only [s_r]
                exact ⟨by linarith [hmul0],
                  by linarith [hNk, mul_le_mul_of_nonneg_right h1 hh.1.le]⟩
              have hys : yExt s_r = y s_r :=
                hyExt_eq s_r ⟨by linarith [hs_icc.1], by linarith [hs_icc.2]⟩
              have hdiff_s : |s_r - t_n| = ((Fin.rev r : ℕ) : ℝ) * h := by
                dsimp only [s_r, t_n]
                rw [show t₀ + ((n + (Fin.rev r : ℕ) : ℕ) : ℝ) * h - (t₀ + (n : ℝ) * h) =
                    ((Fin.rev r : ℕ) : ℝ) * h by push_cast; ring,
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.1.le)]
              calc
                ‖Y_n r - yExt t_n‖
                    = ‖(ySeq (n + (Fin.rev r : ℕ)) - y s_r) + (yExt s_r - yExt t_n)‖ := by
                      dsimp only [Y_n]; rw [hys]; congr 1; abel
                _ ≤ ‖ySeq (n + (Fin.rev r : ℕ)) - y s_r‖ + ‖yExt s_r - yExt t_n‖ :=
                    norm_add_le _ _
                _ ≤ r_branch + L_y * |s_r - t_n| :=
                    add_le_add (hbr _ hidx_le) (hyExt_lip _ hs_icc _ htn_icc)
                _ ≤ δ_Y / 3 + L_y * (k : ℝ) * h₀ := by
                    rw [hdiff_s]
                    have hrk : ((Fin.rev r : ℕ) : ℝ) ≤ (k : ℝ) := by
                      exact_mod_cast (Fin.rev r).isLt.le
                    have hl := mul_le_mul_of_nonneg_left
                      (mul_le_mul hrk hh.2 hh.1.le (Nat.cast_nonneg k)) hL_y0
                    linarith [min_le_left (δ_Y / 3) (1 / 3 : ℝ)]
                _ ≤ δ_Y / 3 + δ_Y / 3 := add_le_add le_rfl hLy_k_δ
            · rw [abs_of_pos hh.1]
              exact hh.2.trans_lt hh₀_lt_hmax
          have hnk_le : n + k ≤ N + (k - 1) := by omega
          let s_k : ℝ := t₀ + ((n + k : ℕ) : ℝ) * h
          have hsk_icc : s_k ∈ Set.Icc t₀ tFinal := by
            have h1 : ((n + k : ℕ) : ℝ) ≤ ((N + (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnk_le
            dsimp only [s_k]
            exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (n + k)) hh.1.le],
              by linarith [hNk, mul_le_mul_of_nonneg_right h1 hh.1.le]⟩
          have hy_ball : ySeq (n + k) ∈ Metric.closedBall (yExt t_n) 1 := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hys : yExt s_k = y s_k :=
              hyExt_eq s_k ⟨by linarith [hsk_icc.1], by linarith [hsk_icc.2]⟩
            have hdiff_k : |s_k - t_n| = (k : ℝ) * h := by
              dsimp only [s_k, t_n]
              rw [show t₀ + ((n + k : ℕ) : ℝ) * h - (t₀ + (n : ℝ) * h) = (k : ℝ) * h by
                  push_cast; ring,
                abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh.1.le)]
            calc
              ‖ySeq (n + k) - yExt t_n‖
                  = ‖(ySeq (n + k) - y s_k) + (yExt s_k - yExt t_n)‖ := by
                    rw [hys]; congr 1; abel
              _ ≤ ‖ySeq (n + k) - y s_k‖ + ‖yExt s_k - yExt t_n‖ := norm_add_le _ _
              _ ≤ r_branch + L_y * |s_k - t_n| :=
                  add_le_add (hbr _ hnk_le) (hyExt_lip _ hsk_icc _ htn_icc)
              _ ≤ 1 / 3 + L_y * (k : ℝ) * h₀ := by
                  rw [hdiff_k]
                  have hl := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg k)) hL_y0
                  linarith [min_le_right (δ_Y / 3) (1 / 3 : ℝ)]
              _ ≤ 1 / 3 + 1 / 3 := add_le_add le_rfl hLy_k_one
              _ ≤ 1 := by norm_num
          have heq_v : ySeq (n + k) = v_sol (t_n, Y_n, h) :=
            hv_unique (t_n, Y_n, h) hx_in (ySeq (n + k)) hy_ball hfp_y.symm
          have hstep_v : G.step t_n h Y_n ⟨0, hk⟩ = T (t_n, Y_n, h) (v_sol (t_n, Y_n, h)) := by
            rw [NumericalAnalysis.GeneralLinearMethod.step_apply]
            simp [G, T, g₀]
          rw [hstep_v, hv_fixed (t_n, Y_n, h) hx_in, ← heq_v]
      ext r
      by_cases hr : (r : ℕ) = 0
      · have hr0 : r = ⟨0, hk⟩ := Fin.ext hr
        subst hr0
        rw [hstep_top]
        congr 1
        rw [Fin.val_rev]
        dsimp
        omega
      · rw [NumericalAnalysis.GeneralLinearMethod.step_apply, Pi.add_apply, Pi.smul_apply]
        have hinc : G.increment t_n Y_n h r = 0 := by simp [G, hr]
        rw [hinc, smul_zero, add_zero, stageAction_paperCompanionMatrix_succ _ hr]
        dsimp [Y_n]
        congr 1
        have := r.isLt
        omega

end GLMReformulation

end Papers.arxiv_2307_01345
