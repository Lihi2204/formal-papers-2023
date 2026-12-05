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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2305_01781.PointwiseSuperdifferential
public import Papers.arxiv_2305_01781.SmoothPenalties

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Functional Superdifferentials (`arXiv:2305.01781v1`, Sections 5–6)

Selector sets $\overline\partial \varphi(x, z)$, weak$^*$
convexity and compactness, measurable selector integral-min interchange,
superdifferentiability of $\varphi(x, z)$ via dominated convergence (Theorems 5.1 and 6.1), and
the total functional superdifferential.

## Main declarations

* `Papers.arxiv_2305_01781.phiGeneralSelectorSet`,
  `Papers.arxiv_2305_01781.phiSpecialSelectorSet`: selector sets
  $\overline\partial \varphi(x, z)$.
* `Papers.arxiv_2305_01781.isCompact_weakDual_phiGeneralSelectorSet`: weak$^*$ convexity and
  compactness of $\overline\partial \varphi(x, z)$ (`template.tex:571, 681`).
* `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_phiGeneral`,
  `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_phiSpecial`,
  `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_totalGeneral`,
  `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_totalSpecial`: Theorems 6.1 and 5.1 and
  total functional superdifferential.

## Source correspondence & errata

* `template.tex:410–434`: Section 5 Theorem 5.1 and total
  superdifferential.
* `template.tex:540–685`:
  Section 6 Theorem 6.1, dominated convergence, measurable selection, and weak$^*$ compactness.
* Eq. sign erratum affects the underlying pointwise superdifferential proved in
  `PointwiseSuperdifferential.lean` (`errata_eq57_sign_counterexample`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Functional superdifferential of $\varphi(x, z)$ (Theorems 5.1 and 6.1) and $I(x, z)$ -/

/-- General selector set in $L^2_n[0, T] \times L^2_n[0, T]$:
$\{w \in L^2_n[0, T] \times L^2_n[0, T] \mid w(t) \in \overline\partial(\frac{1}{2} h^2(x(t), z(t)))
\text{ a.e. on } [0, T]\}$. -/
def phiGeneralSelectorSetL2 {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : ℝ → PhaseVec n) : Set (IntervalL2 n T) :=
  {w : IntervalL2 n T |
    ∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)}

theorem phiGeneralSelectorSetL2_def {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : ℝ → PhaseVec n) :
    phiGeneralSelectorSetL2 T A k aBar f x z =
      {w : IntervalL2 n T |
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          w t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)} := by rfl

/-- Selector set $\overline\partial \varphi(x, z) \subset \big(C_n[0, T] \times P_n[0, T],
\|\cdot\|_{L^2 \times L^2}\big)^*$ in the general Section 6 setting. -/
noncomputable def phiGeneralSelectorSet {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : ℝ → PhaseVec n) : Set (WeakDual ℝ (StateControlSpace n T)) :=
  l2ToWeakDual '' phiGeneralSelectorSetL2 T A k aBar f x z

theorem phiGeneralSelectorSet_def {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x z : ℝ → PhaseVec n) :
    phiGeneralSelectorSet T A k aBar f x z =
      l2ToWeakDual '' phiGeneralSelectorSetL2 T A k aBar f x z := by rfl

/-- Selector set $\overline\partial \varphi(x, z) \subset L^2_n[0, T] \times L^2_n[0, T]$ in the
special Section 3–5 setting. -/
def phiSpecialSelectorSetL2 {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)
    (x z : ℝ → PhaseVec n) : Set (IntervalL2 n T) :=
  {w : IntervalL2 n T |
    ∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ halfHSpecialVecSuperdiff A aBar (x t) (z t)}

/-- Selector set $\overline\partial \varphi(x, z) \subset \big(C_n[0, T] \times P_n[0, T],
\|\cdot\|_{L^2 \times L^2}\big)^*$ in the special Section 3–5 setting. -/
noncomputable def phiSpecialSelectorSet {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : ℝ → PhaseVec n) :
    Set (WeakDual ℝ (StateControlSpace n T)) :=
  l2ToWeakDual '' phiSpecialSelectorSetL2 T A aBar x z

@[simp]
theorem phiGeneralSelectorSetL2_specialBranchFun {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : ℝ → PhaseVec n) :
    phiGeneralSelectorSetL2 T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) x z = phiSpecialSelectorSetL2 T A aBar x z := by
  ext w; simp [phiGeneralSelectorSetL2, phiSpecialSelectorSetL2]

@[simp]
theorem phiGeneralSelectorSet_specialBranchFun {n : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : ℝ → PhaseVec n) :
    phiGeneralSelectorSet T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) x z = phiSpecialSelectorSet T A aBar x z := by
  simp [phiGeneralSelectorSet_def, phiSpecialSelectorSet]

private lemma finset_sum_mem_sum {E : Type*} [AddCommMonoid E] {ι : Type*}
    (s : Finset ι) (S : ι → Set E) {x : ι → E} (hx : ∀ i ∈ s, x i ∈ S i) :
    (∑ i ∈ s, x i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact Set.add_mem_add (hx i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

private lemma norm_sum_finset_mem_le {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (S : ι → Set E) (B : ι → ℝ)
    (hB : ∀ i ∈ s, ∀ x ∈ S i, ‖x‖ ≤ B i) {w : E} (hw : w ∈ ∑ i ∈ s, S i) :
    ‖w‖ ≤ ∑ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero] at hw
    simp [hw]
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Set.mem_add] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    rw [Finset.sum_insert his]
    exact (norm_add_le u v).trans (add_le_add (hB i (Finset.mem_insert_self i s) u hu)
      (ih (fun j hj ↦ hB j (Finset.mem_insert_of_mem hj)) hv))

private lemma continuousAt_finset_sum_loc {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} {a : α} (hg : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_ellGeneral_loc {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {i : Fin n} {x : PhaseVec n} (hf : ∀ j p, ContinuousAt (f i j p) x)
    (z : PhaseVec n) (ψ : ℝ) :
    ContinuousAt (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p))
      (mkPhasePair x z) := by
  have hfst : Continuous fun p : PhasePair n ↦ phaseFst p :=
    (ContinuousLinearMap.fst ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  have hsnd : Continuous fun p : PhasePair n ↦ phaseSnd p :=
    (ContinuousLinearMap.snd ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  have h1 : ContinuousAt (fun p : PhasePair n ↦ phaseSnd p i * ψ) (mkPhasePair x z) :=
    ((EuclideanSpace.proj i).continuous.comp hsnd).continuousAt.mul continuousAt_const
  have h2 : ContinuousAt (fun p : PhasePair n ↦ ψ * matrixRowDot A i (phaseFst p))
      (mkPhasePair x z) := by
    have hdot : (fun p : PhasePair n ↦ ψ * matrixRowDot A i (phaseFst p)) =
        fun p ↦ ψ * ⟪matrixRowVec A i, phaseFst p⟫ := by ext p; simp
    rw [hdot]; exact continuousAt_const.mul (continuous_const.inner hfst).continuousAt
  have hsup_cont : ∀ j : Fin r, ContinuousAt (fun p : PhasePair n ↦
      aBar i j * Finset.univ.sup' Finset.univ_nonempty
        fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) (mkPhasePair x z) := by
    intro j; refine continuousAt_const.mul ?_
    have hcont : ∀ s : Finset (Fin (k j)), (hs : s.Nonempty) →
        ContinuousAt (fun p : PhasePair n ↦ s.sup' hs fun q ↦ f i j q (phaseFst p) * ψ)
          (mkPhasePair x z) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton q =>
        simp only [Finset.sup'_singleton]
        exact ((hf j q).comp hfst.continuousAt).mul continuousAt_const
      | cons q t hqt htne ih =>
        simp only [Finset.sup'_cons htne]
        exact (((hf j q).comp hfst.continuousAt).mul continuousAt_const).max ih
    exact hcont Finset.univ Finset.univ_nonempty
  have heq : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =
      fun p ↦ phaseSnd p i * ψ - (ψ * matrixRowDot A i (phaseFst p) +
        ∑ j : Fin r, aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) := by
    ext p; rw [ellGeneral_def, generalSupportCoord_def]
  rw [heq]
  exact h1.sub (h2.add (continuousAt_finset_sum_loc Finset.univ fun j _ ↦ hsup_cont j))

private lemma convex_compact_halfHGeneralVecSuperdiff {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hf : ∀ i j p, DifferentiableAt ℝ (f i j p) x) :
    (halfHGeneralVecSuperdiff A k aBar f x z).Nonempty ∧
      Convex ℝ (halfHGeneralVecSuperdiff A k aBar f x z) ∧
      IsCompact (halfHGeneralVecSuperdiff A k aBar f x z) := by
  have hs := hasSuperdiffAt_half_hGeneralVec_sq A k ha (z := z) hf
  rw [hasSuperdiffAt_def] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

private lemma halfHGeneralVecSuperdiff_uniform_bound {n r : ℕ} {T : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ w ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t),
      ‖w‖ ≤ M := by
  rcases lt_or_ge T 0 with hTlt | hT
  · refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
    exact ((not_le.mpr hTlt) (ht.1.trans ht.2)).elim
  · obtain ⟨Mx, hMx₀, hMx⟩ := (isPiecewiseContinuousOn_of_continuousOn hx).exists_norm_le
    obtain ⟨Mz, hMz₀, hMz⟩ := hz.exists_norm_le
    have hcont_h : ∀ i : Fin n, Continuous fun p : PhasePair n ↦
        hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) := fun i ↦
      continuous_iff_continuousAt.mpr fun p ↦ by
        have h1 := continuousAt_ellGeneral_loc A k aBar
          (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) 1 (x := phaseFst p)
        have h2 := continuousAt_ellGeneral_loc A k aBar
          (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) (-1) (x := phaseFst p)
        rw [mkPhasePair_eta] at h1 h2
        have hmax : ContinuousAt (fun q : PhasePair n ↦
            max 0 (max (ellGeneral A k aBar f i 1 (phaseFst q) (phaseSnd q))
              (ellGeneral A k aBar f i (-1) (phaseFst q) (phaseSnd q)))) p :=
          continuousAt_const.max (h1.max h2)
        have hfun : (fun q : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst q) (phaseSnd q)) =
            fun q ↦ max 0 (max (ellGeneral A k aBar f i 1 (phaseFst q) (phaseSnd q))
              (ellGeneral A k aBar f i (-1) (phaseFst q) (phaseSnd q))) := by
          ext q; simp [hGeneralCoord_def]
        rw [hfun]; exact hmax
    have hK_df : ∀ i j (p : Fin (k j)), ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ closedBall (0 : PhaseVec n) Mx, ‖fderiv ℝ (f i j p) y‖ ≤ C := fun i j p ↦ by
      obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseVec n →L[ℝ] ℝ)).mp
        ((isCompact_closedBall (0 : PhaseVec n) Mx).image
          ((hf i j p).continuous_fderiv one_ne_zero)).isBounded
      exact ⟨max C 0, le_max_right C 0, fun y hy ↦
        (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left C 0)⟩
    choose Cf hCf₀ hCf using hK_df
    obtain ⟨Ch, hCh⟩ : ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ i : Fin n, ∀ t ∈ Icc 0 T,
        |hGeneralCoord A k aBar f i (x t) (z t)| ≤ Ch := by
      have hbdd : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
          |hGeneralCoord A k aBar f i (x t) (z t)| ≤ C := fun i ↦ by
        obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
          (((isCompact_closedBall (0 : PhasePair n) (Mx + Mz)).image (hcont_h i)).isBounded)
        refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
        have hp_mem : mkPhasePair (x t) (z t) ∈ closedBall (0 : PhasePair n) (Mx + Mz) := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖mkPhasePair (x t) (z t)‖ ^ 2 = ‖x t‖ ^ 2 + ‖z t‖ ^ 2 := by
            rw [norm_sq_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair]
          have h1 := hMx t ht; have h2 := hMz t ht
          nlinarith [norm_nonneg (mkPhasePair (x t) (z t)), norm_nonneg (x t), norm_nonneg (z t),
            hMx₀, hMz₀]
        have hm := mem_closedBall_zero_iff.mp (hC ⟨mkPhasePair (x t) (z t), hp_mem, rfl⟩)
        simpa [Real.norm_eq_abs] using hm.trans (le_max_left C 0)
      choose C hC₀ hC using hbdd
      refine ⟨∑ i : Fin n, C i, Finset.sum_nonneg fun i _ ↦ hC₀ i, fun i t ht ↦ ?_⟩
      exact (hC i t ht).trans (Finset.single_le_sum (fun j _ ↦ hC₀ j) (Finset.mem_univ i))
    let B : Fin n → ℝ := fun i ↦
      Ch * (1 + ‖matrixRowVec A i‖ + ∑ j : Fin r, |aBar i j| *
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ Cf i j p)
    refine ⟨∑ i : Fin n, B i, Finset.sum_nonneg fun i _ ↦ ?_, fun t ht w hw ↦ ?_⟩
    · refine mul_nonneg hCh.1 (add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
          ((hCf₀ i j 0).trans (Finset.le_sup' (f := fun p ↦ Cf i j p) (Finset.mem_univ 0)))))
    · rw [halfHGeneralVecSuperdiff_def] at hw
      refine norm_sum_finset_mem_le Finset.univ
        (fun i ↦ halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t)) B (fun i _ u hu ↦ ?_) hw
      rw [halfHGeneralCoordSuperdiff_def] at hu
      dsimp only at hu
      split_ifs at hu with hpos
      · rcases hu with ⟨v, hv, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        refine mul_le_mul ((le_abs_self _).trans (hCh.2 i t ht)) ?_ (norm_nonneg v) hCh.1
        rw [Set.mem_add] at hv
        rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rcases mem_singleton_iff.mp hv₁ with rfl
        have hψ : |activePsiGeneral A k aBar f i (x t) (z t)| = 1 :=
          abs_activePsiGeneral A k aBar f i (x t) (z t)
        have hnorm1 : ‖activePsiGeneral A k aBar f i (x t) (z t) • mkPhasePair 0 (phaseBasis i) -
            activePsiGeneral A k aBar f i (x t) (z t) •
              mkPhasePair (matrixRowVec A i) 0‖ ≤ 1 + ‖matrixRowVec A i‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, hψ, one_mul]
            have hsq : ‖mkPhasePair (0 : PhaseVec n) (phaseBasis i)‖ ^ 2 ≤ 1 := by
              rw [norm_sq_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, norm_zero]
              have h1 : ‖phaseBasis i‖ ≤ 1 := by
                have hinj : ∀ v : PhaseVec n, ⟪phaseBasis i, v⟫ ≤ ‖v‖ := fun v ↦ by
                  rw [inner_phaseBasis_left]
                  exact (le_abs_self (v i)).trans (PiLp.norm_apply_le v i)
                rcases eq_or_ne (phaseBasis i) 0 with hz | hne
                · simp [hz]
                · have hpos : 0 < ‖phaseBasis i‖ := norm_pos_iff.mpr hne
                  have hs := hinj (phaseBasis i)
                  rw [real_inner_self_eq_norm_sq, sq] at hs
                  exact le_of_mul_le_mul_right (by simpa using hs) hpos
              nlinarith [norm_nonneg (phaseBasis i)]
            nlinarith [norm_nonneg (mkPhasePair (0 : PhaseVec n) (phaseBasis i))]
          · rw [norm_smul, Real.norm_eq_abs, hψ, one_mul]
            have hsq : ‖mkPhasePair (matrixRowVec A i) (0 : PhaseVec n)‖ ^ 2 =
                ‖matrixRowVec A i‖ ^ 2 := by
              rw [norm_sq_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, norm_zero]; ring
            nlinarith [norm_nonneg (mkPhasePair (matrixRowVec A i) (0 : PhaseVec n)),
              norm_nonneg (matrixRowVec A i)]
        have hnorm2 : ‖v₂‖ ≤ ∑ j : Fin r, |aBar i j| *
            Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ Cf i j p := by
          refine norm_sum_finset_mem_le Finset.univ (fun j ↦ convexHull ℝ _)
            (fun j ↦ |aBar i j| *
              Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ Cf i j p)
            (fun j _ z₁ hz₁ ↦ ?_) hv₂
          have hball_j : convexHull ℝ
              ((fun p : Fin (k j) ↦
                mkPhasePair ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                    (fderiv ℝ (f i j p) (x t))) 0) ''
                activeMaxBranchSet f i j (activePsiGeneral A k aBar f i (x t) (z t)) (x t)) ⊆
              closedBall 0 (|aBar i j| *
                Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ Cf i j p) := by
            refine convexHull_min ?_ (convex_closedBall 0 _)
            rintro _ ⟨p, _, rfl⟩
            rw [mem_closedBall_zero_iff]
            have hsq : ‖mkPhasePair ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                  (fderiv ℝ (f i j p) (x t))) 0‖ ^ 2 =
                ‖(-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                    (fderiv ℝ (f i j p) (x t))‖ ^ 2 := by
              rw [norm_sq_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, norm_zero]; ring
            have h1 : ‖(-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                  (fderiv ℝ (f i j p) (x t))‖ =
                |aBar i j| * ‖fderiv ℝ (f i j p) (x t)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hψ, mul_one,
                LinearIsometryEquiv.norm_map]
            have hnorm_eq : ‖mkPhasePair ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                  (fderiv ℝ (f i j p) (x t))) 0‖ =
                |aBar i j| * ‖fderiv ℝ (f i j p) (x t)‖ := by
              rw [← h1]
              nlinarith [norm_nonneg (mkPhasePair
                ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                    (fderiv ℝ (f i j p) (x t))) 0),
                norm_nonneg ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) •
                  (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
                    (fderiv ℝ (f i j p) (x t)))]
            rw [hnorm_eq]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (hCf i j p (x t) (mem_closedBall_zero_iff.mpr (hMx t ht))).trans
              (Finset.le_sup' (f := fun q ↦ Cf i j q) (Finset.mem_univ p))
          simpa [mem_closedBall_zero_iff] using hball_j hz₁
        exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
      · rcases mem_singleton_iff.mp hu with rfl
        rw [norm_zero]; refine mul_nonneg hCh.1 (by
          refine add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
              ((hCf₀ i j 0).trans (Finset.le_sup' (f := fun p ↦ Cf i j p) (Finset.mem_univ 0)))))

/-- Weak$^*$ convexity and compactness of `phiGeneralSelectorSet` in
`WeakDual ℝ (StateControlSpace n T)` (`template.tex:571, 681`). -/
theorem isCompact_weakDual_phiGeneralSelectorSet {n r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    Convex ℝ (phiGeneralSelectorSet T A k aBar f x z) ∧
      IsCompact (phiGeneralSelectorSet T A k aBar f x z) := by
  refine isCompact_l2ToWeakDual_image ?_ ?_ ?_
  · intro u hu v hv c₁ c₂ hc₁ hc₂ hsum
    change ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (c₁ • u + c₂ • v) t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)
    filter_upwards [hu, hv, Lp.coeFn_add (c₁ • u) (c₂ • v), Lp.coeFn_smul c₁ u,
      Lp.coeFn_smul c₂ v] with t htu htv hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    exact (convex_compact_halfHGeneralVecSuperdiff A k ha
      (fun i j p ↦ (hf i j p).differentiable one_ne_zero (x t))).2.1 htu htv hc₁ hc₂ hsum
  · rw [← isSeqClosed_iff_isClosed]
    intro u l hu hul
    have him := tendstoInMeasure_of_tendsto_Lp hul
    obtain ⟨ns, _, hae⟩ := him.exists_seq_tendsto_ae
    have hall : ∀ k_idx : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        u (ns k_idx) t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t) :=
      fun k_idx ↦ hu (ns k_idx)
    change ∀ᵐ t ∂volume.restrict (Icc 0 T),
      l t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)
    filter_upwards [hae, ae_all_iff.mpr hall] with t htlim htm
    exact (convex_compact_halfHGeneralVecSuperdiff A k ha
      (fun i j p ↦ (hf i j p).differentiable one_ne_zero (x t))).2.2.isClosed.mem_of_tendsto
      htlim (Eventually.of_forall htm)
  · obtain ⟨M, hM₀, hM⟩ := halfHGeneralVecSuperdiff_uniform_bound A k hf hx hz
    rw [Metric.isBounded_iff_subset_closedBall (0 : IntervalL2 n T)]
    refine ⟨M * Real.sqrt T, fun w hw ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Lp.norm_def]
    have hnorm : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖w t‖ ≤ M := by
      filter_upwards [hw, ae_restrict_mem measurableSet_Icc] with t hwt ht
      exact hM t ht (w t) hwt
    have hel : eLpNorm (w : ℝ → PhasePair n) 2 (volume.restrict (Icc 0 T)) ≤
        (volume.restrict (Icc 0 T)) univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal M :=
      eLpNorm_le_of_ae_bound (Lp.memLp w).aestronglyMeasurable hnorm
    have hμ : (volume.restrict (Icc 0 T)) univ = ENNReal.ofReal T := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rw [hμ] at hel
    norm_num at hel
    have hrpow : ENNReal.ofReal T ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt T) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)
    rw [hrpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg T)] at hel
    exact (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.sqrt_nonneg T) hM₀) hel).trans_eq
      (mul_comm _ _)

private lemma measurable_of_isPiecewiseContinuousOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) :
    ∃ g : ℝ → E, Measurable g ∧ ∀ t ∈ Icc a b, g t = f t := by
  classical
  rcases hf.exists_finset_continuousOn with ⟨S, hfc⟩
  let D : Set ℝ := Icc a b \ (S : Set ℝ)
  have hD : MeasurableSet D := measurableSet_Icc.diff S.measurableSet
  have hf_meas : Measurable (D.piecewise f 0) := by
    have hpre : ∀ U : Set E, IsOpen U → MeasurableSet ((D.piecewise f 0) ⁻¹' U) := fun U hU ↦ by
      have hsub : (D.piecewise f 0) ⁻¹' U =
          (D ∩ f ⁻¹' U) ∪ (if (0 : E) ∈ U then Dᶜ else ∅) := by
        ext t
        by_cases ht : t ∈ D
        · simp [ht]
        · by_cases h0 : (0 : E) ∈ U <;> simp [ht, h0]
      have hopen : IsOpen (Subtype.val ⁻¹' (f ⁻¹' U) : Set D) :=
        hU.preimage hfc.domRestrict
      obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen
      have hDE : D ∩ f ⁻¹' U = D ∩ V := by
        ext t; refine ⟨fun ⟨htD, htU⟩ ↦ ?_, fun ⟨htD, htV⟩ ↦ ?_⟩
        · have hmem : (⟨t, htD⟩ : D) ∈ Subtype.val ⁻¹' V :=
            hVeq ▸ (show f t ∈ U from htU)
          exact ⟨htD, hmem⟩
        · have hmem : (⟨t, htD⟩ : D) ∈ (Subtype.val ⁻¹' (f ⁻¹' U) : Set D) :=
            hVeq.symm ▸ (show t ∈ V from htV)
          exact ⟨htD, hmem⟩
      rw [hsub, hDE]
      refine (hD.inter hVopen.measurableSet).union ?_
      by_cases h0 : (0 : E) ∈ U
      · simp [h0, hD.compl]
      · simp [h0]
    exact measurable_of_isOpen hpre
  let g0 : ℝ → E := D.piecewise f 0
  have hfold : ∀ (L : List ℝ) (base : ℝ → E), Measurable base →
      ∃ g' : ℝ → E, Measurable g' ∧
        (∀ s ∈ L, g' s = f s) ∧ (∀ t ∉ L, g' t = base t) := by
    intro L
    induction L with
    | nil => intro base hbase; exact ⟨base, hbase, fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩
    | cons s L ih =>
      intro base hbase
      obtain ⟨g1, hg1, hmem1, hnot1⟩ := ih base hbase
      refine ⟨fun t ↦ if t = s then f s else g1 t, ?_, ?_, ?_⟩
      · exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
          measurable_const hg1
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | huL
        · simp
        · by_cases hus : u = s
          · subst hus; simp
          · simp [hus, hmem1 u huL]
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        simp [hu.1, hnot1 u hu.2]
  obtain ⟨g', hg', hS, hnotS⟩ := hfold S.toList g0 hf_meas
  refine ⟨g', hg', fun t ht ↦ ?_⟩
  by_cases htS : t ∈ S.toList
  · exact hS t htS
  · rw [hnotS t htS]
    have htD : t ∈ D := ⟨ht, fun h ↦ htS (Finset.mem_toList.mpr (Finset.mem_coe.mp h))⟩
    simp [g0, htD]

private lemma measurable_finset_inf'_loc {α δ ι : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [MeasurableSpace δ] [LinearOrder α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] [OrderClosedTopology α] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → δ → α} (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (s.inf' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have heq : (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) f =
        fun x ↦ min (f a x) ((t.inf' ht f) x) := by
      ext x
      have hc := Finset.inf'_cons (H := ht) (f := fun i ↦ f i x) (hb := hat)
      simpa using hc
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_finset_sup'_loc {α δ ι : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [MeasurableSpace δ] [LinearOrder α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] [OrderClosedTopology α] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → δ → α} (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (s.sup' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have heq : (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) f =
        fun x ↦ max (f a x) ((t.sup' ht f) x) := by
      ext x
      have hc := Finset.sup'_cons (H := ht) (f := fun i ↦ f i x) (hb := hat)
      simpa using hc
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_argmin_fin {K : ℕ} [NeZero K] {P : ℝ → Fin K → Prop}
    {val : ℝ → Fin K → ℝ} (hP_ne : ∀ t, ∃ p, P t p)
    (hP_meas : ∀ p, MeasurableSet {t | P t p}) (hval_meas : ∀ p, Measurable fun t ↦ val t p) :
    ∃ sel : ℝ → Fin K, Measurable sel ∧
      (∀ t, P t (sel t)) ∧ (∀ t p, P t p → val t (sel t) ≤ val t p) := by
  classical
  let sSup : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (val t)
  have hsSup_meas : Measurable sSup := by
    have hfun : sSup = Finset.univ.sup' Finset.univ_nonempty (fun q t ↦ val t q) := by
      ext t; simp [sSup, Finset.sup'_apply]
    rw [hfun]
    exact measurable_finset_sup'_loc Finset.univ_nonempty fun q _ ↦ hval_meas q
  let sMin : ℝ → ℝ := fun t ↦
    Finset.univ.inf' Finset.univ_nonempty fun p : Fin K ↦
      if P t p then val t p else 1 + sSup t
  have hsMin_meas : Measurable sMin := by
    have hfun : sMin = Finset.univ.inf' Finset.univ_nonempty
        (fun (p : Fin K) t ↦ if P t p then val t p else 1 + sSup t) := by
      ext t; simp [sMin, Finset.inf'_apply]
    rw [hfun]
    exact measurable_finset_inf'_loc Finset.univ_nonempty fun p _ ↦
      Measurable.ite (hP_meas p) (hval_meas p) (measurable_const.add hsSup_meas)
  have hsMin_eq : ∀ t, ∃ p : Fin K, P t p ∧ val t p = sMin t := by
    intro t
    obtain ⟨p₀, hp₀⟩ := hP_ne t
    let f : Fin K → ℝ := fun p ↦ if P t p then val t p else 1 + sSup t
    obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    have hpP : P t p := by
      by_contra hnp
      have h1 : f p = 1 + sSup t := ite_eq_right_iff.mpr fun h ↦ (hnp h).elim
      have h2 : f p₀ = val t p₀ := ite_eq_left_iff.mpr fun h ↦ (h hp₀).elim
      have hle : f p ≤ f p₀ := hp_eq ▸ Finset.inf'_le f (Finset.mem_univ p₀)
      have hsup : val t p₀ ≤ sSup t := Finset.le_sup' (val t) (Finset.mem_univ p₀)
      linarith
    exact ⟨p, hpP, by simpa [sMin, f, hpP] using hp_eq.symm⟩
  have hsMin_le : ∀ t p, P t p → sMin t ≤ val t p := fun t p hp ↦ by
    have hle := Finset.inf'_le (fun q : Fin K ↦ if P t q then val t q else 1 + sSup t)
      (Finset.mem_univ p)
    exact hle.trans (by simp [hp])
  let sel : ℝ → Fin K := fun t ↦
    (Finset.univ.filter fun p : Fin K ↦ P t p ∧ val t p = sMin t).min' (by
      obtain ⟨p, hpP, hpv⟩ := hsMin_eq t
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpP, hpv⟩⟩)
  have hsel_mem : ∀ t, P t (sel t) ∧ val t (sel t) = sMin t := fun t ↦ by
    have hmem : sel t ∈ Finset.univ.filter fun p : Fin K ↦ P t p ∧ val t p = sMin t :=
      Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨sel, ?_, fun t ↦ (hsel_mem t).1, ?_⟩
  · refine measurable_to_countable fun t₀ ↦ ?_
    let p : Fin K := sel t₀
    have hpre : sel ⁻¹' {p} =
        {t | P t p ∧ val t p = sMin t} ∩
          ⋂ q ∈ (Finset.univ.filter fun q : Fin K ↦ q < p),
            {t | ¬ (P t q ∧ val t q = sMin t)} := by
      ext t; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro (h : sel t = p)
        rw [← h]
        refine ⟨hsel_mem t, fun q hq hn ↦ ?_⟩
        exact absurd (Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hn⟩)) hq.not_ge
      · rintro ⟨hp, hlt⟩
        refine le_antisymm ?_ ?_
        · exact Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
        · by_contra hnot
          have hlt' : sel t < p := lt_of_not_ge hnot
          exact hlt (sel t) hlt' (hsel_mem t)
    rw [hpre]
    refine MeasurableSet.inter ((hP_meas p).inter (measurableSet_eq_fun (hval_meas p) hsMin_meas))
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
        ((hP_meas q).inter (measurableSet_eq_fun (hval_meas q) hsMin_meas)).compl)
  · intro t p hp
    exact (hsel_mem t).2.trans_le (hsMin_le t p hp)

/-- Every coordinate selector of `activeMaxBranchSet` gives an explicit measurable
minimizing curve for $\frac{1}{2} h_i^2(x(t), z(t))$ along any direction $g$. -/
private lemma exists_measurable_argmin_halfHGeneralCoordSuperdiff {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    {T : ℝ} {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) (g : StateControlSpace n T) (i : Fin n) :
    ∃ w : ℝ → PhasePair n,
      Measurable w ∧
      (∀ t ∈ Icc 0 T, w t ∈ halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t)) ∧
      ∀ t ∈ Icc 0 T,
        IsLeast
          ((fun u : PhasePair n ↦ ⟪u, mkPhasePair (g.fst t) (g.snd t)⟫) ''
            halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t))
          ⟪w t, mkPhasePair (g.fst t) (g.snd t)⟫ := by
  classical
  obtain ⟨xm, hxm_meas, hxm_eq⟩ :=
    measurable_of_isPiecewiseContinuousOn (isPiecewiseContinuousOn_of_continuousOn hx)
  obtain ⟨zm, hzm_meas, hzm_eq⟩ := measurable_of_isPiecewiseContinuousOn hz
  obtain ⟨gm1, hgm1_meas, hgm1_eq⟩ :=
    measurable_of_isPiecewiseContinuousOn
      (isPiecewiseContinuousOn_of_continuousOn g.continuousOn_fst)
  have hcont_ell : ∀ ψ : ℝ, Continuous fun p : PhasePair n ↦
      ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) := fun ψ ↦
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hc := continuousAt_ellGeneral_loc A k aBar
        (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) ψ (x := phaseFst p)
      rwa [mkPhasePair_eta] at hc
  have hpsi_meas : Measurable fun t ↦ activePsiGeneral A k aBar f i (xm t) (zm t) := by
    have hp_meas : Measurable fun t ↦ mkPhasePair (xm t) (zm t) :=
      (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hxm_meas.prodMk hzm_meas)
    have h1_meas : Measurable fun t ↦ ellGeneral A k aBar f i 1 (xm t) (zm t) :=
      (hcont_ell 1).measurable.comp hp_meas
    have hfun : (fun t ↦ activePsiGeneral A k aBar f i (xm t) (zm t)) =
        fun t ↦ if 0 < ellGeneral A k aBar f i 1 (xm t) (zm t) then (1 : ℝ) else -1 := by
      ext t; simp [activePsiGeneral_def]
    rw [hfun]
    exact Measurable.ite (measurableSet_lt measurable_const h1_meas)
      measurable_const measurable_const
  have hh_meas : Measurable fun t ↦ hGeneralCoord A k aBar f i (xm t) (zm t) := by
    have hp_meas : Measurable fun t ↦ mkPhasePair (xm t) (zm t) :=
      (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hxm_meas.prodMk hzm_meas)
    have hfun : (fun t ↦ hGeneralCoord A k aBar f i (xm t) (zm t)) =
        fun t ↦ max 0 (max (ellGeneral A k aBar f i 1 (phaseFst (mkPhasePair (xm t) (zm t)))
            (phaseSnd (mkPhasePair (xm t) (zm t))))
          (ellGeneral A k aBar f i (-1) (phaseFst (mkPhasePair (xm t) (zm t)))
            (phaseSnd (mkPhasePair (xm t) (zm t))))) := by
      ext t; simp [hGeneralCoord_def]
    rw [hfun]
    exact (continuous_const.max ((hcont_ell 1).max (hcont_ell (-1)))).measurable.comp hp_meas
  have hfderiv_meas : ∀ j (p : Fin (k j)),
      Measurable fun t ↦ (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
        (fderiv ℝ (f i j p) (xm t)) := fun j p ↦
    (InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.measurable.comp
      (((hf i j p).continuous_fderiv one_ne_zero).measurable.comp hxm_meas)
  have hsel : ∀ j : Fin r, ∃ pBest : ℝ → Fin (k j),
      Measurable pBest ∧
      (∀ t, pBest t ∈ activeMaxBranchSet f i j (activePsiGeneral A k aBar f i (xm t) (zm t))
        (xm t)) ∧
      (∀ t (p : Fin (k j)), p ∈ activeMaxBranchSet f i j
        (activePsiGeneral A k aBar f i (xm t) (zm t)) (xm t) →
        ⟪(-aBar i j * activePsiGeneral A k aBar f i (xm t) (zm t)) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j (pBest t)) (xm t)),
          gm1 t⟫ ≤
        ⟪(-aBar i j * activePsiGeneral A k aBar f i (xm t) (zm t)) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (xm t)), gm1 t⟫) := by
    intro j
    refine measurable_argmin_fin
      (P := fun t p ↦ p ∈ activeMaxBranchSet f i j
        (activePsiGeneral A k aBar f i (xm t) (zm t)) (xm t))
      (val := fun t p ↦ ⟪(-aBar i j * activePsiGeneral A k aBar f i (xm t) (zm t)) •
        (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (xm t)), gm1 t⟫)
      (fun t ↦ activeMaxBranchSet_nonempty f i j _ _) (fun p ↦ ?_) (fun p ↦ ?_)
    · have hlhs : Measurable fun t ↦
          f i j p (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t) :=
        ((hf i j p).continuous.measurable.comp hxm_meas).mul hpsi_meas
      have hrhs : Measurable fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
          f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t) := by
        have hsup_eq : (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
            f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t)) =
            Finset.univ.sup' Finset.univ_nonempty fun q t ↦
              f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t) := by
          ext t; simp [Finset.sup'_apply]
        rw [hsup_eq]
        exact measurable_finset_sup'_loc Finset.univ_nonempty fun q _ ↦
          ((hf i j q).continuous.measurable.comp hxm_meas).mul hpsi_meas
      have hset : {t | p ∈ activeMaxBranchSet f i j
          (activePsiGeneral A k aBar f i (xm t) (zm t)) (xm t)} =
          {t | f i j p (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t) =
            Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
              f i j q (xm t) * activePsiGeneral A k aBar f i (xm t) (zm t)} := by
        ext t; simp [mem_activeMaxBranchSet_iff]
      rw [hset]
      exact measurableSet_eq_fun hlhs hrhs
    · exact (continuous_inner : Continuous fun pq : PhaseVec n × PhaseVec n ↦ ⟪pq.1, pq.2⟫
        ).measurable.comp
        (((measurable_const.mul hpsi_meas).smul (hfderiv_meas j p)).prodMk hgm1_meas)
  choose pBest hpBest_meas hpBest_mem hpBest_min using hsel
  let w : ℝ → PhasePair n := fun t ↦
    let h := hGeneralCoord A k aBar f i (xm t) (zm t)
    let ψ := activePsiGeneral A k aBar f i (xm t) (zm t)
    if 0 < h then
      h • ((ψ • mkPhasePair 0 (phaseBasis i) - ψ • mkPhasePair (matrixRowVec A i) 0) +
        ∑ j : Fin r, mkPhasePair
          ((-aBar i j * ψ) • (InnerProductSpace.toDual ℝ (PhaseVec n)).symm
            (fderiv ℝ (f i j (pBest j t)) (xm t))) 0)
    else 0
  have hw_meas : Measurable w := by
    refine Measurable.ite (measurableSet_lt measurable_const hh_meas) ?_ measurable_const
    refine hh_meas.smul (Measurable.add ?_ ?_)
    · exact (hpsi_meas.smul measurable_const).sub (hpsi_meas.smul measurable_const)
    · refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hterm : (fun t ↦ mkPhasePair ((-aBar i j * activePsiGeneral A k aBar f i (xm t) (zm t)) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j (pBest j t)) (xm t))) 0) =
          fun t ↦ ∑ p : Fin (k j), if pBest j t = p then
            mkPhasePair ((-aBar i j * activePsiGeneral A k aBar f i (xm t) (zm t)) •
              (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (xm t))) 0
          else 0 := by
        ext1 t; simp
      rw [hterm]
      refine Finset.measurable_sum Finset.univ fun p _ ↦
        Measurable.ite (measurableSet_eq_fun (hpBest_meas j) measurable_const) ?_ measurable_const
      exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp
        (((measurable_const.mul hpsi_meas).smul (hfderiv_meas j p)).prodMk measurable_const)
  refine ⟨w, hw_meas, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hxe := hxm_eq t ht; have hze := hzm_eq t ht
    rw [halfHGeneralCoordSuperdiff_def]
    dsimp only [w]; rw [hxe, hze]
    split_ifs with hpos
    · refine ⟨_, Set.add_mem_add (mem_singleton _)
        (finset_sum_mem_sum Finset.univ _ fun j _ ↦ ?_), rfl⟩
      exact subset_convexHull ℝ _ ⟨pBest j t, hxe ▸ hze ▸ hpBest_mem j t, rfl⟩
    · exact mem_singleton 0
  · have hxe := hxm_eq t ht; have hze := hzm_eq t ht; have hge := hgm1_eq t ht
    have hsup := hasSuperdiffAt_half_hGeneralCoord_sq A k (ha i)
      (fun j p ↦ (hf i j p).differentiable one_ne_zero (x t)) (z := z t)
    rw [hasSuperdiffAt_def] at hsup
    obtain ⟨v, hd, hleast⟩ := hsup.2.2.2 (mkPhasePair (g.fst t) (g.snd t))
    suffices hvw : ⟪w t, mkPhasePair (g.fst t) (g.snd t)⟫ = v by exact hvw ▸ hleast
    have hv_eq : v = rightDirDeriv
        (fun p : PhasePair n ↦ 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2)
        (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t)) := hd.rightDirDeriv_eq.symm
    rw [hv_eq, rightDirDeriv_half_hGeneralCoord_sq A k (ha i)
      (fun j p ↦ (hf i j p).differentiable one_ne_zero (x t))]
    dsimp only [w]; rw [hxe, hze]
    split_ifs with hpos
    · rw [real_inner_smul_left, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, inner_phasePair, inner_phasePair, sum_inner]
      simp only [phaseFst_mkPhasePair, phaseSnd_mkPhasePair, inner_zero_left, add_zero, zero_add,
        inner_phaseBasis_left, real_inner_smul_left]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_phasePair]; simp only [phaseFst_mkPhasePair, phaseSnd_mkPhasePair,
        inner_zero_left, add_zero, real_inner_smul_left]
      let S_num := (fun p : Fin (k j) ↦
        (-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) *
          ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)),
            g.fst t⟫) ''
        activeMaxBranchSet f i j (activePsiGeneral A k aBar f i (x t) (z t)) (x t)
      have hisLeast : IsLeast S_num
          ((-aBar i j * activePsiGeneral A k aBar f i (x t) (z t)) *
            ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm
              (fderiv ℝ (f i j (pBest j t)) (x t)), g.fst t⟫) := by
        refine ⟨⟨pBest j t, hxe ▸ hze ▸ hpBest_mem j t, rfl⟩, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hmin := hpBest_min j t p (hxe ▸ hze ▸ hp)
        rw [hxe, hze, hge, real_inner_smul_left, real_inner_smul_left] at hmin
        exact hmin
      exact hisLeast.csInf_eq.symm
    · have hx0 : hGeneralCoord A k aBar f i (x t) (z t) = 0 :=
        le_antisymm (not_lt.mp hpos) (by rw [hGeneralCoord_def]; exact le_max_left 0 _)
      simp [hx0]

/-- Measurable minimum-selector curve for $\overline\partial(\frac{1}{2} h^2(x(t), z(t)))$ along
$g \in C_n[0, T] \times P_n[0, T]$. -/
private lemma exists_memLp_argmin_halfHGeneralVecSuperdiff {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    {T : ℝ} {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) (g : StateControlSpace n T) :
    ∃ w : ℝ → PhasePair n,
      MemLp w 2 (volume.restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, w t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)) ∧
      ∀ t ∈ Icc 0 T,
        IsLeast
          ((fun u : PhasePair n ↦ ⟪u, mkPhasePair (g.fst t) (g.snd t)⟫) ''
            halfHGeneralVecSuperdiff A k aBar f (x t) (z t))
          ⟪w t, mkPhasePair (g.fst t) (g.snd t)⟫ := by
  choose wᵢ hwᵢ_meas hwᵢ_mem hwᵢ_min using fun i : Fin n ↦
    exists_measurable_argmin_halfHGeneralCoordSuperdiff A k ha hf hx hz g i
  let w : ℝ → PhasePair n := fun t ↦ ∑ i : Fin n, wᵢ i t
  have hw_meas : Measurable w := Finset.measurable_sum Finset.univ fun i _ ↦ hwᵢ_meas i
  have hw_mem : ∀ t ∈ Icc 0 T, w t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t) := by
    intro t ht; rw [halfHGeneralVecSuperdiff_def]
    exact finset_sum_mem_sum Finset.univ _ fun i _ ↦ hwᵢ_mem i t ht
  obtain ⟨M, hM₀, hM⟩ := halfHGeneralVecSuperdiff_uniform_bound A k hf hx hz
  have hw_memLp : MemLp w 2 (volume.restrict (Icc 0 T)) :=
    (memLp_top_of_bound hw_meas.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Icc
        fun t ht ↦ hM t ht (w t) (hw_mem t ht))).mono_exponent le_top
  refine ⟨w, hw_memLp, hw_mem, fun t ht ↦ ?_⟩
  refine ⟨⟨w t, hw_mem t ht, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [halfHGeneralVecSuperdiff_def] at hu
  obtain ⟨uᵢ, huᵢ_mem, rfl⟩ : ∃ uᵢ : Fin n → PhasePair n,
      (∀ i : Fin n, uᵢ i ∈ halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t)) ∧
      u = ∑ i : Fin n, uᵢ i := by
    clear hw_meas hw_mem hw_memLp M hM₀ hM
    suffices hfin : ∀ s : Finset (Fin n), ∀ u ∈ ∑ i ∈ s,
        halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t),
        ∃ uᵢ : Fin n → PhasePair n,
          (∀ i ∈ s, uᵢ i ∈ halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t)) ∧
          u = ∑ i ∈ s, uᵢ i by
      obtain ⟨uᵢ, h1, h2⟩ := hfin Finset.univ u hu
      exact ⟨uᵢ, fun i ↦ h1 i (Finset.mem_univ i), h2⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      simp only [Finset.sum_empty, Set.mem_zero] at hu
      exact ⟨fun _ ↦ 0, fun _ h ↦ by simp at h, by simp [hu]⟩
    | @insert i s his ih =>
      intro u hu
      rw [Finset.sum_insert his, Set.mem_add] at hu
      rcases hu with ⟨a, ha_mem, b, hb_mem, rfl⟩
      obtain ⟨uᵢ, huᵢ_mem, rfl⟩ := ih b hb_mem
      refine ⟨Function.update uᵢ i a, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · simp [ha_mem]
        · have hne : j ≠ i := fun h ↦ his (h ▸ hjs)
          rw [Function.update_of_ne hne]; exact huᵢ_mem j hjs
      · rw [Finset.sum_insert his, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hjs ↦ ?_
        have hne : j ≠ i := fun h ↦ his (h ▸ hjs)
        exact (Function.update_of_ne hne a uᵢ).symm
  dsimp only [w]
  simp only [sum_inner]
  exact Finset.sum_le_sum fun i _ ↦ (hwᵢ_min i t ht).2 ⟨uᵢ i, huᵢ_mem i, rfl⟩

private lemma continuous_finset_sum_loc {ι α β : Type*} [TopologicalSpace α]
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

/-- Right-hand directional derivative of $\varphi(x, z)$ on $C_n[0, T] \times P_n[0, T]$ equals
$\int_0^T \min_{w \in \overline\partial(\frac{1}{2} h^2(x(t), z(t)))} \langle w, g(t)\rangle\,dt$
via Lebesgue dominated convergence. -/
private lemma hasRightDirDerivAt_phiGeneral_integral {n r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) (g : StateControlSpace n T)
    {w : ℝ → PhasePair n} (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hw_min : ∀ t ∈ Icc 0 T,
      IsLeast
        ((fun u : PhasePair n ↦ ⟪u, mkPhasePair (g.fst t) (g.snd t)⟫) ''
          halfHGeneralVecSuperdiff A k aBar f (x t) (z t))
        ⟪w t, mkPhasePair (g.fst t) (g.snd t)⟫) :
    HasRightDirDerivAt
      (fun u : StateControlSpace n T ↦
        phiGeneral T A k aBar f (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
      0 g (l2ToWeakDual (hw.toLp w) g) := by
  let gp : PiecewisePairSpace n T :=
    PiecewisePairSpace.mkPair g.fst g.snd
      (isPiecewiseContinuousOn_of_continuousOn g.continuousOn_fst) g.isPiecewiseContinuousOn_snd
  have hgp_fst : gp.fst = g.fst := PiecewisePairSpace.fst_mkPair _ _ _ _
  have hgp_snd : gp.snd = g.snd := PiecewisePairSpace.snd_mkPair _ _ _ _
  let hx_pc := isPiecewiseContinuousOn_of_continuousOn hx
  let Q : PhasePair n → ℝ := fun p ↦ 2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2
  have hQ_cont : Continuous Q := by
    have hcont_h : ∀ i : Fin n, Continuous fun p : PhasePair n ↦
        hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) := fun i ↦
      continuous_iff_continuousAt.mpr fun p ↦ by
        have h1 := continuousAt_ellGeneral_loc A k aBar
          (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) 1 (x := phaseFst p)
        have h2 := continuousAt_ellGeneral_loc A k aBar
          (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) (-1) (x := phaseFst p)
        rw [mkPhasePair_eta] at h1 h2
        have hmax : ContinuousAt (fun q : PhasePair n ↦
            max 0 (max (ellGeneral A k aBar f i 1 (phaseFst q) (phaseSnd q))
              (ellGeneral A k aBar f i (-1) (phaseFst q) (phaseSnd q)))) p :=
          continuousAt_const.max (h1.max h2)
        have hfun : (fun q : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst q) (phaseSnd q)) =
            fun q ↦ max 0 (max (ellGeneral A k aBar f i 1 (phaseFst q) (phaseSnd q))
              (ellGeneral A k aBar f i (-1) (phaseFst q) (phaseSnd q))) := by
          ext q; simp [hGeneralCoord_def]
        rw [hfun]; exact hmax
    have hQ_eq : Q = fun p ↦ 2⁻¹ * ∑ i : Fin n, hGeneralCoord A k aBar f i (phaseFst p)
        (phaseSnd p) ^ 2 := by
      ext p; simp [Q, hGeneralVec_def, EuclideanSpace.norm_sq_eq]
    rw [hQ_eq]
    exact continuous_const.mul (continuous_finset_sum_loc Finset.univ fun i _ ↦ (hcont_h i).pow 2)
  have hQ_lip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ p₁ ∈ closedBall (0 : PhasePair n) R, ∀ p₂ ∈ closedBall (0 : PhasePair n) R,
        |Q p₁ - Q p₂| ≤ L * ‖p₁ - p₂‖ := by
    intro R _
    have hK_df : ∀ i j (p : Fin (k j)), ∃ C : ℝ, 0 ≤ C ∧
        ∀ y₁ ∈ closedBall (0 : PhaseVec n) R, ∀ y₂ ∈ closedBall (0 : PhaseVec n) R,
          |f i j p y₁ - f i j p y₂| ≤ C * ‖y₁ - y₂‖ := fun i j p ↦ by
      obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseVec n →L[ℝ] ℝ)).mp
        ((isCompact_closedBall (0 : PhaseVec n) R).image
          ((hf i j p).continuous_fderiv one_ne_zero)).isBounded
      refine ⟨max C 0, le_max_right C 0, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hf i j p).differentiable one_ne_zero y)
        (fun y hy ↦ (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left C 0))
        (convex_closedBall 0 R) hy₂ hy₁
    choose Cf hCf₀ hCf using hK_df
    have hMh : ∀ i : Fin n, ∃ Mh : ℝ, 0 ≤ Mh ∧
        ∀ p ∈ closedBall (0 : PhasePair n) R,
          |hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p)| ≤ Mh := fun i ↦ by
      have hcont_i : Continuous fun p : PhasePair n ↦
          hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) :=
        continuous_iff_continuousAt.mpr fun p ↦ by
          have h1 := continuousAt_ellGeneral_loc A k aBar
            (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) 1 (x := phaseFst p)
          have h2 := continuousAt_ellGeneral_loc A k aBar
            (fun j q ↦ (hf i j q).continuous.continuousAt) (phaseSnd p) (-1) (x := phaseFst p)
          rw [mkPhasePair_eta] at h1 h2
          have hmax : ContinuousAt (fun q : PhasePair n ↦
              max 0 (max (ellGeneral A k aBar f i 1 (phaseFst q) (phaseSnd q))
                (ellGeneral A k aBar f i (-1) (phaseFst q) (phaseSnd q)))) p :=
            continuousAt_const.max (h1.max h2)
          have hfun : (fun q : PhasePair n ↦
              hGeneralCoord A k aBar f i (phaseFst q) (phaseSnd q)) =
              fun q ↦ max 0 (max (ellGeneral A k aBar f i 1 (phaseFst q) (phaseSnd q))
                (ellGeneral A k aBar f i (-1) (phaseFst q) (phaseSnd q))) := by
            ext q; simp [hGeneralCoord_def]
          rw [hfun]; exact hmax
      obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
        ((isCompact_closedBall (0 : PhasePair n) R).image hcont_i).isBounded
      exact ⟨max C 0, le_max_right C 0, fun p hp ↦ by
        simpa [Real.norm_eq_abs] using
          (mem_closedBall_zero_iff.mp (hC ⟨p, hp, rfl⟩)).trans (le_max_left C 0)⟩
    choose Mh hMh₀ hMh using hMh
    let Lcoord : Fin n → ℝ := fun i ↦
      1 + ‖matrixRowVec A i‖ + ∑ j : Fin r, |aBar i j| *
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ Cf i j p
    refine ⟨∑ i : Fin n, Mh i * Lcoord i, Finset.sum_nonneg fun i _ ↦ ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    · refine mul_nonneg (hMh₀ i) (add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
          ((hCf₀ i j 0).trans (Finset.le_sup' (f := fun p ↦ Cf i j p) (Finset.mem_univ 0)))))
    · have hQ_eq : ∀ p : PhasePair n,
          Q p = ∑ i : Fin n, 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2 :=
        fun p ↦ by simp [Q, hGeneralVec_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      rw [hQ_eq p₁, hQ_eq p₂, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfst_ball : ∀ p ∈ closedBall (0 : PhasePair n) R,
          phaseFst p ∈ closedBall (0 : PhaseVec n) R := fun p hp ↦ by
          rw [mem_closedBall_zero_iff] at hp ⊢
          have hsq := norm_sq_phasePair p
          nlinarith [norm_nonneg p, norm_nonneg (phaseFst p), sq_nonneg ‖phaseSnd p‖]
      have hfst_le : ‖phaseFst p₁ - phaseFst p₂‖ ≤ ‖p₁ - p₂‖ := by
        have hsq := norm_sq_phasePair (p₁ - p₂)
        simp only [phaseFst_sub] at hsq
        nlinarith [norm_nonneg (phaseFst p₁ - phaseFst p₂), norm_nonneg (p₁ - p₂),
          sq_nonneg ‖phaseSnd p₁ - phaseSnd p₂‖]
      have hsnd_le : |phaseSnd p₁ i - phaseSnd p₂ i| ≤ ‖p₁ - p₂‖ := by
        have h1 : |phaseSnd p₁ i - phaseSnd p₂ i| ≤ ‖phaseSnd p₁ - phaseSnd p₂‖ := by
          have hc : (phaseSnd p₁ - phaseSnd p₂) i = phaseSnd p₁ i - phaseSnd p₂ i := rfl
          rw [← hc]
          exact PiLp.norm_apply_le (phaseSnd p₁ - phaseSnd p₂) i
        have hsq := norm_sq_phasePair (p₁ - p₂)
        simp only [phaseSnd_sub] at hsq
        have h2 : ‖phaseSnd p₁ - phaseSnd p₂‖ ≤ ‖p₁ - p₂‖ :=
          by nlinarith [norm_nonneg (phaseSnd p₁ - phaseSnd p₂), norm_nonneg (p₁ - p₂),
            sq_nonneg ‖phaseFst p₁ - phaseFst p₂‖]
        exact h1.trans h2
      have hell_lip : ∀ ψ : ℝ, |ψ| = 1 →
          |ellGeneral A k aBar f i ψ (phaseFst p₁) (phaseSnd p₁) -
            ellGeneral A k aBar f i ψ (phaseFst p₂) (phaseSnd p₂)| ≤
            Lcoord i * ‖p₁ - p₂‖ := by
        intro ψ hψ
        have hsub : ellGeneral A k aBar f i ψ (phaseFst p₁) (phaseSnd p₁) -
            ellGeneral A k aBar f i ψ (phaseFst p₂) (phaseSnd p₂) =
            (phaseSnd p₁ i - phaseSnd p₂ i) * ψ -
              ψ * ⟪matrixRowVec A i, phaseFst p₁ - phaseFst p₂⟫ -
              ∑ j : Fin r, aBar i j *
                ((Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
                    f i j q (phaseFst p₁) * ψ) -
                  Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
                    f i j q (phaseFst p₂) * ψ) := by
          simp only [ellGeneral_def, generalSupportCoord_def, inner_sub_right, inner_matrixRowVec,
            mul_sub, Finset.sum_sub_distrib]; ring
        rw [hsub]
        have ht1 : |(phaseSnd p₁ i - phaseSnd p₂ i) * ψ| ≤ 1 * ‖p₁ - p₂‖ := by
          rw [abs_mul, hψ, mul_one, one_mul]; exact hsnd_le
        have ht2 : |ψ * ⟪matrixRowVec A i, phaseFst p₁ - phaseFst p₂⟫| ≤
            ‖matrixRowVec A i‖ * ‖p₁ - p₂‖ := by
          rw [abs_mul, hψ, one_mul, ← Real.norm_eq_abs]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hfst_le (norm_nonneg _))
        have ht3 : |∑ j : Fin r, aBar i j *
            ((Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
                f i j q (phaseFst p₁) * ψ) -
              Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
                f i j q (phaseFst p₂) * ψ)| ≤
            (∑ j : Fin r, |aBar i j| *
              Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ Cf i j q) *
              ‖p₁ - p₂‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsub_sup : |(Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
              f i j q (phaseFst p₁) * ψ) -
            Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
              f i j q (phaseFst p₂) * ψ| ≤
            Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
              |f i j q (phaseFst p₁) * ψ - f i j q (phaseFst p₂) * ψ| := by
            rw [abs_sub_le_iff]
            refine ⟨sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_),
              sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_)⟩
            · linarith [Finset.le_sup' (f := fun q ↦
                  |f i j q (phaseFst p₁) * ψ - f i j q (phaseFst p₂) * ψ|) hq,
                Finset.le_sup' (f := fun q ↦ f i j q (phaseFst p₂) * ψ) hq,
                le_abs_self (f i j q (phaseFst p₁) * ψ - f i j q (phaseFst p₂) * ψ)]
            · linarith [Finset.le_sup' (f := fun q ↦
                  |f i j q (phaseFst p₁) * ψ - f i j q (phaseFst p₂) * ψ|) hq,
                Finset.le_sup' (f := fun q ↦ f i j q (phaseFst p₁) * ψ) hq,
                neg_le_abs (f i j q (phaseFst p₁) * ψ - f i j q (phaseFst p₂) * ψ)]
          refine hsub_sup.trans ?_
          rw [Finset.sup'_le_iff]
          intro q _
          have hmul : |f i j q (phaseFst p₁) * ψ - f i j q (phaseFst p₂) * ψ| =
              |f i j q (phaseFst p₁) - f i j q (phaseFst p₂)| := by
            rw [← sub_mul, abs_mul, hψ, mul_one]
          rw [hmul]
          have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun r : Fin (k j) ↦ Cf i j r :=
            (hCf₀ i j q).trans (Finset.le_sup' (f := fun r ↦ Cf i j r) (Finset.mem_univ q))
          exact (hCf i j q (phaseFst p₁) (hfst_ball p₁ hp₁) (phaseFst p₂)
            (hfst_ball p₂ hp₂)).trans
            (mul_le_mul (Finset.le_sup' (f := fun r ↦ Cf i j r) (Finset.mem_univ q)) hfst_le
              (norm_nonneg _) hsup_nn)
        have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
          calc |a - b - c| ≤ |a - b| + |c| := abs_sub (a - b) c
            _ ≤ |a| + |b| + |c| := by linarith [abs_sub a b]
        exact (htri _ _ _).trans (by dsimp [Lcoord]; linarith)
      have hmax_lip : ∀ a₁ b₁ a₂ b₂ : ℝ, |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| :=
        fun a₁ b₁ a₂ b₂ ↦ by
          rw [abs_sub_le_iff]
          exact ⟨sub_le_iff_le_add.mpr (max_le
              (by linarith [le_max_left a₂ b₂, le_abs_self (a₁ - a₂),
                le_max_left |a₁ - a₂| |b₁ - b₂|])
              (by linarith [le_max_right a₂ b₂, le_abs_self (b₁ - b₂),
                le_max_right |a₁ - a₂| |b₁ - b₂|])),
            sub_le_iff_le_add.mpr (max_le
              (by linarith [le_max_left a₁ b₁, neg_le_abs (a₁ - a₂),
                le_max_left |a₁ - a₂| |b₁ - b₂|])
              (by linarith [le_max_right a₁ b₁, neg_le_abs (b₁ - b₂),
                le_max_right |a₁ - a₂| |b₁ - b₂|]))⟩
      have hh_lip : |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) -
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ Lcoord i * ‖p₁ - p₂‖ := by
        rw [hGeneralCoord_def, hGeneralCoord_def]
        refine (hmax_lip _ _ _ _).trans (max_le ?_ ((hmax_lip _ _ _ _).trans (max_le ?_ ?_)))
        · rw [sub_self, abs_zero]
          exact mul_nonneg (add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
              ((hCf₀ i j 0).trans (Finset.le_sup' (f := fun p ↦ Cf i j p) (Finset.mem_univ 0)))))
            (norm_nonneg _)
        · exact hell_lip 1 (by norm_num)
        · exact hell_lip (-1) (by norm_num)
      have hdiff : |2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) ^ 2 -
          2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂) ^ 2| =
          2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
            hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| *
          |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) -
            hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), sq_sub_sq, abs_mul]; ring
      rw [hdiff]
      have hsum_le : |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ 2 * Mh i :=
        (abs_add_le _ _).trans (by linarith [hMh i p₁ hp₁, hMh i p₂ hp₂])
      have hhalf_le : 2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ Mh i := by linarith
      calc 2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
              hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| *
            |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) -
              hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)|
          ≤ Mh i * (Lcoord i * ‖p₁ - p₂‖) :=
            mul_le_mul hhalf_le hh_lip (abs_nonneg _) (hMh₀ i)
        _ = (Mh i * Lcoord i) * ‖p₁ - p₂‖ := by ring
  have hmain : HasRightDirDerivAt
      (fun u : PiecewisePairSpace n T ↦
        ∫ t in (0 : ℝ)..T, Q (mkPhasePair (x t + u.fst t) (z t + u.snd t)))
      0 gp (∫ t in (0 : ℝ)..T, ⟪w t, mkPhasePair (gp.fst t) (gp.snd t)⟫) :=
    hasRightDirDerivAt_integral_lip hT hQ_cont hQ_lip hx_pc hz gp fun t ht ↦ by
      have hsup := hasSuperdiffAt_half_hGeneralVec_sq A k ha
        (fun i j p ↦ (hf i j p).differentiable one_ne_zero (x t)) (z := z t)
      rw [hasSuperdiffAt_def] at hsup
      obtain ⟨v, hd, hl⟩ := hsup.2.2.2 (mkPhasePair (gp.fst t) (gp.snd t))
      suffices hvw : ⟪w t, mkPhasePair (gp.fst t) (gp.snd t)⟫ = v by exact hvw ▸ hd
      rw [hgp_fst, hgp_snd] at hl ⊢
      exact (hw_min t ht).unique hl
  rw [hasRightDirDerivAt_def] at hmain ⊢
  have hl2_eq := l2ToWeakDual_apply_integral hT hw g
  have hval_eq : (∫ t in (0 : ℝ)..T, ⟪w t, mkPhasePair (gp.fst t) (gp.snd t)⟫) =
      ∫ t in (0 : ℝ)..T, (⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      rw [inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, hgp_fst, hgp_snd])
  rw [hl2_eq, ← hval_eq]
  have hfst : ∀ α : ℝ, (fun t ↦ x t + (0 + α • g).fst t) =
      fun t ↦ x t + (0 + α • gp).fst t := fun α ↦ by
    ext t; simp [hgp_fst]
  have hsnd : ∀ α : ℝ, (fun t ↦ z t + (0 + α • g).snd t) =
      fun t ↦ z t + (0 + α • gp).snd t := fun α ↦ by
    ext t; simp [hgp_snd]
  have h0fst : (fun t ↦ x t + (0 : StateControlSpace n T).fst t) =
      fun t ↦ x t + (0 : PiecewisePairSpace n T).fst t := by simp
  have h0snd : (fun t ↦ z t + (0 : StateControlSpace n T).snd t) =
      fun t ↦ z t + (0 : PiecewisePairSpace n T).snd t := by simp
  refine hmain.congr fun α ↦ ?_
  simp only [phiGeneral_def, Q, hfst, hsnd, h0fst, h0snd, phaseFst_mkPhasePair,
    phaseSnd_mkPhasePair]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma integrable_inner_phasePair {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PhasePair n} (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    (g : StateControlSpace n T) :
    IntervalIntegrable (fun t ↦ ⟪phaseFst (u t), g.fst t⟫ + ⟪phaseSnd (u t), g.snd t⟫)
      volume 0 T := by
  let gp_fun : ℝ → PhasePair n := fun t ↦ mkPhasePair (g.fst t) (g.snd t)
  have hgp_pc : IsPiecewiseContinuousOn gp_fun 0 T :=
    isPiecewiseContinuousOn_mkPhasePair
      (isPiecewiseContinuousOn_of_continuousOn g.continuousOn_fst) g.isPiecewiseContinuousOn_snd
  have hgp_lp : MemLp gp_fun 2 (volume.restrict (Icc 0 T)) := hgp_pc.memLp_two
  have hint : Integrable (fun t ↦ ⟪(hu.toLp u) t, (hgp_lp.toLp gp_fun) t⟫)
      (volume.restrict (Icc 0 T)) :=
    L2.integrable_inner (hu.toLp u) (hgp_lp.toLp gp_fun)
  have hae : (fun t ↦ ⟪(hu.toLp u) t, (hgp_lp.toLp gp_fun) t⟫) =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ ⟪phaseFst (u t), g.fst t⟫ + ⟪phaseSnd (u t), g.snd t⟫ := by
    filter_upwards [hu.coeFn_toLp, hgp_lp.coeFn_toLp] with t hut hgt
    rw [hut, hgt, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair]
  have hint' : IntegrableOn
      (fun t ↦ ⟪phaseFst (u t), g.fst t⟫ + ⟪phaseSnd (u t), g.snd t⟫) (Icc 0 T) volume :=
    hint.congr hae
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact hint'.mono_set Ioc_subset_Icc_self

private lemma set_add_assoc {E : Type*} [AddSemigroup E] (A B C : Set E) :
    (A + B) + C = A + (B + C) := by
  ext x; simp only [Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

/-- Integral-minimum interchange and Theorem 6.1:
functional superdifferentiability of $\varphi(x, z)$ in the general Section 6 setting. -/
theorem hasFunctionalSuperdiffAt_phiGeneral {n r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    HasFunctionalSuperdiffAt (phiGeneral T A k aBar f) x z
      (phiGeneralSelectorSet T A k aBar f x z) := by
  obtain ⟨hconv, hcomp⟩ := isCompact_weakDual_phiGeneralSelectorSet hT A k ha hf hx hz
  rw [hasFunctionalSuperdiffAt_def]
  have hne : (phiGeneralSelectorSet T A k aBar f x z).Nonempty := by
    obtain ⟨w, hw, hw_mem, _⟩ :=
      exists_memLp_argmin_halfHGeneralVecSuperdiff A k ha hf hx hz 0
    refine ⟨l2ToWeakDual (hw.toLp w), hw.toLp w, ?_, rfl⟩
    change ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (hw.toLp w) t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)
    filter_upwards [hw.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hwt ht
    rw [hwt]; exact hw_mem t ht
  refine ⟨hne, hconv, hcomp, fun g ↦ ?_⟩
  obtain ⟨w, hw, hw_mem, hw_min⟩ :=
    exists_memLp_argmin_halfHGeneralVecSuperdiff A k ha hf hx hz g
  have hwL2 : hw.toLp w ∈ phiGeneralSelectorSetL2 T A k aBar f x z := by
    change ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (hw.toLp w) t ∈ halfHGeneralVecSuperdiff A k aBar f (x t) (z t)
    filter_upwards [hw.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hwt ht
    rw [hwt]; exact hw_mem t ht
  refine ⟨l2ToWeakDual (hw.toLp w) g,
    hasRightDirDerivAt_phiGeneral_integral hT A k ha hf hx hz g hw hw_min, ?_⟩
  refine ⟨⟨l2ToWeakDual (hw.toLp w), ⟨hw.toLp w, hwL2, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have huL2 : u = (Lp.memLp u).toLp (u : ℝ → PhasePair n) := (Lp.toLp_coeFn u (Lp.memLp u)).symm
  change l2ToWeakDual (hw.toLp w) g ≤ l2ToWeakDual u g
  rw [l2ToWeakDual_apply_integral hT hw g]
  conv_rhs => rw [huL2, l2ToWeakDual_apply_integral hT (Lp.memLp u) g]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_mono_ae ?_ ?_ ?_
  · have hi := integrable_inner_phasePair hT hw g
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hi
    exact hi.congr_set_ae Ioc_ae_eq_Icc.symm
  · have hi := integrable_inner_phasePair hT (Lp.memLp u) g
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hi
    exact hi.congr_set_ae Ioc_ae_eq_Icc.symm
  · filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with t hut ht
    have heq1 : ⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫ =
        ⟪w t, mkPhasePair (g.fst t) (g.snd t)⟫ := by rw [inner_phasePair]; rfl
    have heq2 : ⟪phaseFst (u t), g.fst t⟫ + ⟪phaseSnd (u t), g.snd t⟫ =
        ⟪u t, mkPhasePair (g.fst t) (g.snd t)⟫ := by rw [inner_phasePair]; rfl
    rw [heq1, heq2]
    exact (hw_min t ht).2 ⟨u t, hut, rfl⟩

/-- Theorem 5.1: functional superdifferentiability of $\varphi(x, z)$ in the
special Section 3–5 setting. -/
theorem hasFunctionalSuperdiffAt_phiSpecial {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin n → ℝ} (ha : ∀ i, 0 ≤ aBar i)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    HasFunctionalSuperdiffAt (phiSpecial T A aBar) x z
      (phiSpecialSelectorSet T A aBar x z) := by
  have hgen := hasFunctionalSuperdiffAt_phiGeneral hT A (fun _ : Fin n ↦ 2)
    (aBar := fun i _ ↦ aBar i) (f := fun _ ↦ specialBranchFun n) (fun i _ ↦ ha i)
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
    hx hz
  have hfun : phiGeneral T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) =
      phiSpecial T A aBar := by ext y w; simp
  have hset : phiGeneralSelectorSet T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
      (fun _ ↦ specialBranchFun n) x z = phiSpecialSelectorSet T A aBar x z := by
    simp
  rw [← hfun, ← hset]; exact hgen

/-- Total functional superdifferential $\overline\partial I(x, z)$ in the
general Section 6 setting. -/
theorem hasFunctionalSuperdiffAt_totalGeneral {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    HasFunctionalSuperdiffAt (totalGeneral T A k aBar f x₀ J xT s) x z
      (phiGeneralSelectorSet T A k aBar f x z +
        {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx)).toLp
          (omegaGradCurve s x))} +
        {l2ToWeakDual
          ((memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz).toLp
            (upsilonGradCurve T x₀ x z))}) := by
  have hx_pc := isPiecewiseContinuousOn_of_continuousOn hx
  have hsum := ((hasFunctionalSuperdiffAt_phiGeneral hT A k ha hf hx hz).add
    (hasFunctionalSuperdiffAt_chi hT x₀ J xT hz)).add
      ((hasFunctionalSuperdiffAt_omega hT hs hx_pc).add
        (hasFunctionalSuperdiffAt_upsilon hT x₀ hx_pc hz))
  have hfn : totalGeneral T A k aBar f x₀ J xT s = fun y w ↦
      (phiGeneral T A k aBar f y w + chiFunctional T x₀ J xT w) +
        (omegaFunctional T s y + upsilonFunctional T x₀ y w) := by
    ext y w; simp only [totalGeneral_def]; ring
  have hset := set_add_assoc (E := WeakDual ℝ (StateControlSpace n T))
    (phiGeneralSelectorSet T A k aBar f x z +
      {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))})
    {l2ToWeakDual ((memLp_omegaGradCurve hs hx_pc).toLp (omegaGradCurve s x))}
    {l2ToWeakDual ((memLp_upsilonGradCurve x₀ hx_pc hz).toLp (upsilonGradCurve T x₀ x z))}
  rw [hfn, hset]
  exact hsum

/-- Total functional superdifferential $\overline\partial I(x, z)$ in the
special Section 3–5 setting. -/
theorem hasFunctionalSuperdiffAt_totalSpecial {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin n → ℝ} (ha : ∀ i, 0 ≤ aBar i)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    HasFunctionalSuperdiffAt (totalSpecial T A aBar x₀ J xT s) x z
      (phiSpecialSelectorSet T A aBar x z +
        {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx)).toLp
          (omegaGradCurve s x))} +
        {l2ToWeakDual
          ((memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz).toLp
            (upsilonGradCurve T x₀ x z))}) := by
  have hx_pc := isPiecewiseContinuousOn_of_continuousOn hx
  have hsum := ((hasFunctionalSuperdiffAt_phiSpecial hT A ha hx hz).add
    (hasFunctionalSuperdiffAt_chi hT x₀ J xT hz)).add
      ((hasFunctionalSuperdiffAt_omega hT hs hx_pc).add
        (hasFunctionalSuperdiffAt_upsilon hT x₀ hx_pc hz))
  have hfn : totalSpecial T A aBar x₀ J xT s = fun y w ↦
      (phiSpecial T A aBar y w + chiFunctional T x₀ J xT w) +
        (omegaFunctional T s y + upsilonFunctional T x₀ y w) := by
    ext y w; simp only [totalSpecial_def]; ring
  have hset := set_add_assoc (E := WeakDual ℝ (StateControlSpace n T))
    (phiSpecialSelectorSet T A aBar x z +
      {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))})
    {l2ToWeakDual ((memLp_omegaGradCurve hs hx_pc).toLp (omegaGradCurve s x))}
    {l2ToWeakDual ((memLp_upsilonGradCurve x₀ hx_pc hz).toLp (upsilonGradCurve T x₀ x z))}
  rw [hfn, hset]
  exact hsum

end Papers.arxiv_2305_01781
