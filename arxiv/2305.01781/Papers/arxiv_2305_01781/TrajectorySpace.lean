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

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_01781.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Piecewise-Continuous Trajectory Spaces and Weak$^*$ Functional Superdifferentials

Trajectory spaces $C_n[0, T]$, $P_n[0, T]$, $L^2_n[0, T] \times L^2_n[0, T]$, and functional
superdifferentials in $\big(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L^2 \times L^2}\big)^*$ for
Section 2 and Sections 5–6 of `arXiv:2305.01781v1`.

## Main declarations

* `Papers.arxiv_2305_01781.IsPiecewiseContinuousOn`: piecewise continuity and boundedness on
  $[a, b]$ (`template.tex:55`).
* `Papers.arxiv_2305_01781.IntervalL2`, `Papers.arxiv_2305_01781.StateControlSpace`,
  `Papers.arxiv_2305_01781.PiecewisePairSpace`: $L^2_n[0, T] \times L^2_n[0, T]$ and the
  induced normed spaces $C_n[0, T] \times P_n[0, T]$ and $P_n[0, T] \times P_n[0, T]$.
* `Papers.arxiv_2305_01781.l2ToWeakDual`,
  `Papers.arxiv_2305_01781.isCompact_l2ToWeakDual_image`:
  canonical $L^2$ pairing into `WeakDual ℝ (StateControlSpace n T)` and Banach–Alaoglu /
  Hahn–Banach weak$^*$ compactness of convex closed bounded $L^2$ sets.
* `Papers.arxiv_2305_01781.HasFunctionalSuperdiffAt`: functional superdifferentiability and its
  Minkowski sum rule.

## Source correspondence

* `template.tex:54–59, 98–116`: trajectory spaces and functional
  superdifferentials.
* `template.tex:571`: weak$^*$ compactness in
  $\big(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L^2 \times L^2}\big)^*$.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Piecewise-continuous functions $P_n[0, T]$ and $L^2$-normed trajectory spaces -/

/-- Piecewise continuity and boundedness on $[a, b]$ (`template.tex:55`): bounded on $[a, b]$,
continuous outside a finite exceptional set $S \subset \mathbb{R}$, with finite right-hand limits
on $[a, b)$ and finite left-hand limits on $(a, b]$. -/
def IsPiecewiseContinuousOn {E : Type*} [TopologicalSpace E] [Bornology E]
    (f : ℝ → E) (a b : ℝ) : Prop :=
  Bornology.IsBounded (f '' Icc a b) ∧
    (∃ S : Finset ℝ, ContinuousOn f (Icc a b \ (S : Set ℝ))) ∧
    (∀ t ∈ Ico a b, ∃ v : E, Tendsto f (𝓝[>] t) (𝓝 v)) ∧
    (∀ t ∈ Ioc a b, ∃ v : E, Tendsto f (𝓝[<] t) (𝓝 v))

theorem isPiecewiseContinuousOn_def {E : Type*} [TopologicalSpace E] [Bornology E]
    (f : ℝ → E) (a b : ℝ) :
    IsPiecewiseContinuousOn f a b =
      (Bornology.IsBounded (f '' Icc a b) ∧
        (∃ S : Finset ℝ, ContinuousOn f (Icc a b \ (S : Set ℝ))) ∧
        (∀ t ∈ Ico a b, ∃ v : E, Tendsto f (𝓝[>] t) (𝓝 v)) ∧
        (∀ t ∈ Ioc a b, ∃ v : E, Tendsto f (𝓝[<] t) (𝓝 v))) := by rfl

theorem IsPiecewiseContinuousOn.bounded {E : Type*} [TopologicalSpace E] [Bornology E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    Bornology.IsBounded (f '' Icc a b) := hf.1

theorem IsPiecewiseContinuousOn.exists_finset_continuousOn {E : Type*} [TopologicalSpace E]
    [Bornology E] {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    ∃ S : Finset ℝ, ContinuousOn f (Icc a b \ (S : Set ℝ)) := hf.2.1

theorem IsPiecewiseContinuousOn.tendsto_right {E : Type*} [TopologicalSpace E] [Bornology E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ v : E, Tendsto f (𝓝[>] t) (𝓝 v) := hf.2.2.1 t ht

theorem IsPiecewiseContinuousOn.tendsto_left {E : Type*} [TopologicalSpace E] [Bornology E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) {t : ℝ} (ht : t ∈ Ioc a b) :
    ∃ v : E, Tendsto f (𝓝[<] t) (𝓝 v) := hf.2.2.2 t ht

theorem isPiecewiseContinuousOn_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsPiecewiseContinuousOn f a b := by
  refine ⟨(isCompact_Icc.image_of_continuousOn hf).isBounded, ⟨∅, by simpa using hf⟩,
    fun t ht ↦ ⟨f t, ?_⟩, fun t ht ↦ ⟨f t, ?_⟩⟩
  · refine (hf t ⟨ht.1, ht.2.le⟩).mono_left (nhdsWithin_le_iff.mpr ?_)
    exact mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun τ hτ ↦ ⟨ht.1.trans hτ.2.le, hτ.1.le⟩⟩
  · refine (hf t ⟨ht.1.le, ht.2⟩).mono_left (nhdsWithin_le_iff.mpr ?_)
    exact mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, ht.1, fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩⟩

theorem isPiecewiseContinuousOn_const {E : Type*} [SeminormedAddCommGroup E]
    (c : E) (a b : ℝ) : IsPiecewiseContinuousOn (fun _ ↦ c) a b :=
  isPiecewiseContinuousOn_of_continuousOn continuousOn_const

theorem IsPiecewiseContinuousOn.add {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseContinuousOn g a b) :
    IsPiecewiseContinuousOn (fun t ↦ f t + g t) a b := by
  classical
  rcases hf with ⟨hfb, ⟨S₁, hfc⟩, hfr, hfl⟩
  rcases hg with ⟨hgb, ⟨S₂, hgc⟩, hgr, hgl⟩
  refine ⟨(hfb.add hgb).subset ?_, ⟨S₁ ∪ S₂, ?_⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact add_mem_add ⟨t, ht, rfl⟩ ⟨t, ht, rfl⟩
  · refine (hfc.mono ?_).add (hgc.mono ?_)
    · intro t ht; exact ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩
    · intro t ht; exact ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
  · obtain ⟨v₁, hv₁⟩ := hfr t ht; obtain ⟨v₂, hv₂⟩ := hgr t ht
    exact ⟨v₁ + v₂, hv₁.add hv₂⟩
  · obtain ⟨v₁, hv₁⟩ := hfl t ht; obtain ⟨v₂, hv₂⟩ := hgl t ht
    exact ⟨v₁ + v₂, hv₁.add hv₂⟩

theorem IsPiecewiseContinuousOn.neg {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    IsPiecewiseContinuousOn (fun t ↦ -f t) a b := by
  rcases hf with ⟨hfb, ⟨S, hfc⟩, hfr, hfl⟩
  refine ⟨hfb.neg.subset ?_, ⟨S, hfc.neg⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact neg_mem_neg.mpr ⟨t, ht, rfl⟩
  · obtain ⟨v, hv⟩ := hfr t ht; exact ⟨-v, hv.neg⟩
  · obtain ⟨v, hv⟩ := hfl t ht; exact ⟨-v, hv.neg⟩

theorem IsPiecewiseContinuousOn.sub {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseContinuousOn g a b) :
    IsPiecewiseContinuousOn (fun t ↦ f t - g t) a b := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsPiecewiseContinuousOn.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (c : ℝ) (hf : IsPiecewiseContinuousOn f a b) :
    IsPiecewiseContinuousOn (fun t ↦ c • f t) a b := by
  rcases hf with ⟨hfb, ⟨S, hfc⟩, hfr, hfl⟩
  refine ⟨(hfb.smul₀ c).subset ?_, ⟨S, continuousOn_const.smul hfc⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact smul_mem_smul_set ⟨t, ht, rfl⟩
  · obtain ⟨v, hv⟩ := hfr t ht; exact ⟨c • v, tendsto_const_nhds.smul hv⟩
  · obtain ⟨v, hv⟩ := hfl t ht; exact ⟨c • v, tendsto_const_nhds.smul hv⟩

theorem IsPiecewiseContinuousOn.exists_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖f t‖ ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hf.1
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have hmem := hC ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left C 0)

theorem IsPiecewiseContinuousOn.prodMk {E₁ E₂ : Type*} [TopologicalSpace E₁] [Bornology E₁]
    [TopologicalSpace E₂] [Bornology E₂] {f : ℝ → E₁} {g : ℝ → E₂} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseContinuousOn g a b) :
    IsPiecewiseContinuousOn (fun t ↦ (f t, g t)) a b := by
  classical
  rcases hf with ⟨hfb, ⟨S₁, hfc⟩, hfr, hfl⟩
  rcases hg with ⟨hgb, ⟨S₂, hgc⟩, hgr, hgl⟩
  refine ⟨(hfb.prod hgb).subset fun _ ⟨t, ht, h⟩ ↦ h ▸ ⟨⟨t, ht, rfl⟩, ⟨t, ht, rfl⟩⟩,
    ⟨S₁ ∪ S₂, (hfc.mono fun t (ht : t ∈ Icc a b \ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ)) ↦
      ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩).prodMk
      (hgc.mono fun t (ht : t ∈ Icc a b \ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ)) ↦
      ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩)⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨v₁, hv₁⟩ := hfr t ht; obtain ⟨v₂, hv₂⟩ := hgr t ht
    exact ⟨(v₁, v₂), hv₁.prodMk_nhds hv₂⟩
  · obtain ⟨v₁, hv₁⟩ := hfl t ht; obtain ⟨v₂, hv₂⟩ := hgl t ht
    exact ⟨(v₁, v₂), hv₁.prodMk_nhds hv₂⟩

theorem IsPiecewiseContinuousOn.comp_continuous {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [ProperSpace E₁] [SeminormedAddCommGroup E₂] {F : E₁ → E₂} (hF : Continuous F)
    {f : ℝ → E₁} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    IsPiecewiseContinuousOn (fun t ↦ F (f t)) a b := by
  obtain ⟨M, _, hM⟩ := hf.exists_norm_le
  rcases hf with ⟨_, ⟨S, hfc⟩, hfr, hfl⟩
  refine ⟨((isCompact_closedBall (0 : E₁) M).image hF).isBounded.subset
      fun _ ⟨t, ht, h⟩ ↦ h ▸ ⟨f t, by simp [hM t ht], rfl⟩,
    ⟨S, hF.comp_continuousOn hfc⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hfr t ht; exact ⟨F v, hF.continuousAt.tendsto.comp hv⟩
  · obtain ⟨v, hv⟩ := hfl t ht; exact ⟨F v, hF.continuousAt.tendsto.comp hv⟩

theorem IsPiecewiseContinuousOn.congr_of_sdiff_finite {E : Type*} [TopologicalSpace E] [Bornology E]
    {f g : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b)
    (hbdd : Bornology.IsBounded (g '' Icc a b)) (S₀ : Finset ℝ)
    (hfg : ∀ t ∈ Icc a b \ (S₀ : Set ℝ), g t = f t) :
    IsPiecewiseContinuousOn g a b := by
  classical
  rcases hf with ⟨_, ⟨S₁, hfc⟩, hfr, hfl⟩
  refine ⟨hbdd, ⟨S₁ ∪ S₀, (hfc.mono fun t (ht : t ∈ Icc a b \ ((S₁ ∪ S₀ : Finset ℝ) : Set ℝ)) ↦
      ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩).congr
      fun t ht ↦ hfg t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hfr t ht
    refine ⟨v, hv.congr' (eventuallyEq_of_mem (s := {τ | f τ = g τ}) (mem_nhdsWithin.mpr
      ⟨Iio b ∩ ((S₀.erase t : Finset ℝ) : Set ℝ)ᶜ,
        isOpen_Iio.inter (S₀.erase t).isClosed.isOpen_compl,
        ⟨ht.2, Finset.mem_coe.not.mpr (Finset.notMem_erase t S₀)⟩,
        fun τ ⟨⟨hτb, hτS⟩, hτt⟩ ↦ ?_⟩) fun _ h ↦ h)⟩
    have hne : τ ≠ t := ne_of_gt hτt
    have hnot : τ ∉ (S₀ : Set ℝ) := fun h ↦ hτS (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, h⟩))
    exact (hfg τ ⟨⟨ht.1.trans hτt.le, hτb.le⟩, hnot⟩).symm
  · obtain ⟨v, hv⟩ := hfl t ht
    refine ⟨v, hv.congr' (eventuallyEq_of_mem (s := {τ | f τ = g τ}) (mem_nhdsWithin.mpr
      ⟨Ioi a ∩ ((S₀.erase t : Finset ℝ) : Set ℝ)ᶜ,
        isOpen_Ioi.inter (S₀.erase t).isClosed.isOpen_compl,
        ⟨ht.1, Finset.mem_coe.not.mpr (Finset.notMem_erase t S₀)⟩,
        fun τ ⟨⟨hτa, hτS⟩, hτt⟩ ↦ ?_⟩) fun _ h ↦ h)⟩
    have hne : τ ≠ t := ne_of_lt hτt
    have hnot : τ ∉ (S₀ : Set ℝ) := fun h ↦ hτS (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, h⟩))
    exact (hfg τ ⟨⟨hτa.le, hτt.le.trans ht.2⟩, hnot⟩).symm

theorem IsPiecewiseContinuousOn.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  rcases hf with ⟨_, ⟨S, hfc⟩, _, _⟩
  have hmeas_diff : MeasurableSet (Icc a b \ (S : Set ℝ)) :=
    measurableSet_Icc.diff S.measurableSet
  have hae : (Icc a b \ (S : Set ℝ) : Set ℝ) =ᵐ[volume] Icc a b :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (S.measure_zero volume))
  have h1 : AEStronglyMeasurable f (volume.restrict (Icc a b \ (S : Set ℝ))) :=
    hfc.aestronglyMeasurable hmeas_diff
  exact (Measure.restrict_congr_set hae).symm ▸ h1

theorem IsPiecewiseContinuousOn.memLp_top {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    MemLp f ⊤ (volume.restrict (Icc a b)) := by
  obtain ⟨M, _, hM⟩ := hf.exists_norm_le
  exact memLp_top_of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

theorem IsPiecewiseContinuousOn.memLp_two {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b) :
    MemLp f 2 (volume.restrict (Icc a b)) :=
  hf.memLp_top.mono_exponent le_top

theorem IsPiecewiseContinuousOn.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IsPiecewiseContinuousOn f a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hf.memLp_top.integrable le_top

/-- Hilbert space $L^2_n[0, T] \times L^2_n[0, T]$ realized as `Lp (PhasePair n) 2` on $[0, T]$. -/
abbrev IntervalL2 (n : ℕ) (T : ℝ) : Type :=
  MeasureTheory.Lp (PhasePair n) 2 (volume.restrict (Icc 0 T))

/-- Submodule of trajectories $(x, z)$ on $\mathbb{R}$ with $x \in C_n[0, T]$ and
$z \in P_n[0, T]$. -/
noncomputable def stateControlSubmodule (n : ℕ) (T : ℝ) : Submodule ℝ (ℝ → PhasePair n) where
  carrier := {u | ContinuousOn (fun t ↦ phaseFst (u t)) (Icc 0 T) ∧
    IsPiecewiseContinuousOn (fun t ↦ phaseSnd (u t)) 0 T}
  zero_mem' := ⟨continuousOn_const, isPiecewiseContinuousOn_const 0 0 T⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' c {_} hu := ⟨(continuousOn_const (c := c)).smul hu.1, hu.2.smul c⟩

/-- Submodule of pairs $(x, z)$ on $\mathbb{R}$ with $x, z \in P_n[0, T]$ (ambient descent space
for Section 8 steepest-descent iterates). -/
noncomputable def piecewisePairSubmodule (n : ℕ) (T : ℝ) : Submodule ℝ (ℝ → PhasePair n) where
  carrier := {u | IsPiecewiseContinuousOn (fun t ↦ phaseFst (u t)) 0 T ∧
    IsPiecewiseContinuousOn (fun t ↦ phaseSnd (u t)) 0 T}
  zero_mem' := ⟨isPiecewiseContinuousOn_const 0 0 T, isPiecewiseContinuousOn_const 0 0 T⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' c {_} hu := ⟨hu.1.smul c, hu.2.smul c⟩

/-- The space $C_n[0, T] \times P_n[0, T]$ equipped with the $L^2_n[0, T] \times L^2_n[0, T]$
seminorm (`template.tex:98`). -/
def StateControlSpace (n : ℕ) (T : ℝ) : Type :=
  ↥(stateControlSubmodule n T)

/-- The space $P_n[0, T] \times P_n[0, T]$ equipped with the $L^2_n[0, T] \times L^2_n[0, T]$
seminorm (`template.tex:893–903`). -/
def PiecewisePairSpace (n : ℕ) (T : ℝ) : Type :=
  ↥(piecewisePairSubmodule n T)

private noncomputable abbrev scSub {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    ↥(stateControlSubmodule n T) := g

private noncomputable abbrev ppSub {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    ↥(piecewisePairSubmodule n T) := g

noncomputable instance instAddCommGroupStateControlSpace (n : ℕ) (T : ℝ) :
    AddCommGroup (StateControlSpace n T) :=
  inferInstanceAs (AddCommGroup ↥(stateControlSubmodule n T))

noncomputable instance instModuleStateControlSpace (n : ℕ) (T : ℝ) :
    Module ℝ (StateControlSpace n T) :=
  inferInstanceAs (Module ℝ ↥(stateControlSubmodule n T))

noncomputable instance instAddCommGroupPiecewisePairSpace (n : ℕ) (T : ℝ) :
    AddCommGroup (PiecewisePairSpace n T) :=
  inferInstanceAs (AddCommGroup ↥(piecewisePairSubmodule n T))

noncomputable instance instModulePiecewisePairSpace (n : ℕ) (T : ℝ) :
    Module ℝ (PiecewisePairSpace n T) :=
  inferInstanceAs (Module ℝ ↥(piecewisePairSubmodule n T))

/-- Underlying pair trajectory `ℝ → PhasePair n` of `g : StateControlSpace n T`. -/
noncomputable def StateControlSpace.val {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    ℝ → PhasePair n :=
  (scSub g).1

/-- First trajectory component $g_1 \in C_n[0, T]$ of $g \in C_n[0, T] \times P_n[0, T]$. -/
noncomputable def StateControlSpace.fst {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    ℝ → PhaseVec n :=
  fun t ↦ phaseFst ((scSub g).1 t)

/-- Second trajectory component $g_2 \in P_n[0, T]$ of $g \in C_n[0, T] \times P_n[0, T]$. -/
noncomputable def StateControlSpace.snd {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    ℝ → PhaseVec n :=
  fun t ↦ phaseSnd ((scSub g).1 t)

/-- Constructor for `StateControlSpace n T` from $g_1 \in C_n[0, T]$ and $g_2 \in P_n[0, T]$. -/
noncomputable def StateControlSpace.mkPair {n : ℕ} {T : ℝ}
    (g₁ g₂ : ℝ → PhaseVec n) (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) : StateControlSpace n T :=
  Subtype.mk (fun t ↦ mkPhasePair (g₁ t) (g₂ t)) ⟨hg₁, hg₂⟩

@[simp]
theorem StateControlSpace.fst_mkPair {n : ℕ} {T : ℝ}
    (g₁ g₂ : ℝ → PhaseVec n) (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) :
    (mkPair g₁ g₂ hg₁ hg₂).fst = g₁ := by rfl

@[simp]
theorem StateControlSpace.snd_mkPair {n : ℕ} {T : ℝ}
    (g₁ g₂ : ℝ → PhaseVec n) (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) :
    (mkPair g₁ g₂ hg₁ hg₂).snd = g₂ := by rfl

@[simp]
theorem StateControlSpace.fst_zero {n : ℕ} {T : ℝ} :
    (0 : StateControlSpace n T).fst = 0 := by rfl

@[simp]
theorem StateControlSpace.snd_zero {n : ℕ} {T : ℝ} :
    (0 : StateControlSpace n T).snd = 0 := by rfl

@[simp]
theorem StateControlSpace.fst_add {n : ℕ} {T : ℝ} (u v : StateControlSpace n T) :
    (u + v).fst = u.fst + v.fst := by rfl

@[simp]
theorem StateControlSpace.snd_add {n : ℕ} {T : ℝ} (u v : StateControlSpace n T) :
    (u + v).snd = u.snd + v.snd := by rfl

@[simp]
theorem StateControlSpace.fst_smul {n : ℕ} {T : ℝ} (c : ℝ) (u : StateControlSpace n T) :
    (c • u).fst = c • u.fst := by rfl

@[simp]
theorem StateControlSpace.snd_smul {n : ℕ} {T : ℝ} (c : ℝ) (u : StateControlSpace n T) :
    (c • u).snd = c • u.snd := by rfl

theorem StateControlSpace.continuousOn_fst {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    ContinuousOn g.fst (Icc 0 T) := (scSub g).2.1

theorem StateControlSpace.isPiecewiseContinuousOn_snd {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    IsPiecewiseContinuousOn g.snd 0 T := (scSub g).2.2

/-- Underlying pair trajectory `ℝ → PhasePair n` of `g : PiecewisePairSpace n T`. -/
noncomputable def PiecewisePairSpace.val {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    ℝ → PhasePair n :=
  (ppSub g).1

/-- First trajectory component of $g \in P_n[0, T] \times P_n[0, T]$. -/
noncomputable def PiecewisePairSpace.fst {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    ℝ → PhaseVec n :=
  fun t ↦ phaseFst ((ppSub g).1 t)

/-- Second trajectory component of $g \in P_n[0, T] \times P_n[0, T]$. -/
noncomputable def PiecewisePairSpace.snd {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    ℝ → PhaseVec n :=
  fun t ↦ phaseSnd ((ppSub g).1 t)

/-- Constructor for `PiecewisePairSpace n T` from $g_1, g_2 \in P_n[0, T]$. -/
noncomputable def PiecewisePairSpace.mkPair {n : ℕ} {T : ℝ}
    (g₁ g₂ : ℝ → PhaseVec n) (hg₁ : IsPiecewiseContinuousOn g₁ 0 T)
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) : PiecewisePairSpace n T :=
  Subtype.mk (fun t ↦ mkPhasePair (g₁ t) (g₂ t)) ⟨hg₁, hg₂⟩

@[simp]
theorem PiecewisePairSpace.fst_mkPair {n : ℕ} {T : ℝ}
    (g₁ g₂ : ℝ → PhaseVec n) (hg₁ : IsPiecewiseContinuousOn g₁ 0 T)
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) :
    (mkPair g₁ g₂ hg₁ hg₂).fst = g₁ := by rfl

@[simp]
theorem PiecewisePairSpace.snd_mkPair {n : ℕ} {T : ℝ}
    (g₁ g₂ : ℝ → PhaseVec n) (hg₁ : IsPiecewiseContinuousOn g₁ 0 T)
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) :
    (mkPair g₁ g₂ hg₁ hg₂).snd = g₂ := by rfl

@[simp]
theorem PiecewisePairSpace.fst_zero {n : ℕ} {T : ℝ} :
    (0 : PiecewisePairSpace n T).fst = 0 := by rfl

@[simp]
theorem PiecewisePairSpace.snd_zero {n : ℕ} {T : ℝ} :
    (0 : PiecewisePairSpace n T).snd = 0 := by rfl

@[simp]
theorem PiecewisePairSpace.fst_add {n : ℕ} {T : ℝ} (u v : PiecewisePairSpace n T) :
    (u + v).fst = u.fst + v.fst := by rfl

@[simp]
theorem PiecewisePairSpace.snd_add {n : ℕ} {T : ℝ} (u v : PiecewisePairSpace n T) :
    (u + v).snd = u.snd + v.snd := by rfl

@[simp]
theorem PiecewisePairSpace.fst_smul {n : ℕ} {T : ℝ} (c : ℝ) (u : PiecewisePairSpace n T) :
    (c • u).fst = c • u.fst := by rfl

@[simp]
theorem PiecewisePairSpace.snd_smul {n : ℕ} {T : ℝ} (c : ℝ) (u : PiecewisePairSpace n T) :
    (c • u).snd = c • u.snd := by rfl

theorem PiecewisePairSpace.isPiecewiseContinuousOn_fst {n : ℕ} {T : ℝ}
    (g : PiecewisePairSpace n T) :
    IsPiecewiseContinuousOn g.fst 0 T := (ppSub g).2.1

theorem PiecewisePairSpace.isPiecewiseContinuousOn_snd {n : ℕ} {T : ℝ}
    (g : PiecewisePairSpace n T) :
    IsPiecewiseContinuousOn g.snd 0 T := (ppSub g).2.2

theorem PiecewisePairSpace.memLp_two {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    MemLp g.val 2 (volume.restrict (Icc 0 T)) :=
  ((g.isPiecewiseContinuousOn_fst.prodMk g.isPiecewiseContinuousOn_snd).comp_continuous
    (WithLp.prod_continuous_toLp 2 (PhaseVec n) (PhaseVec n))).memLp_two

/-- Inclusion $C_n[0, T] \times P_n[0, T] \to P_n[0, T] \times P_n[0, T]$. -/
noncomputable def StateControlSpace.toPiecewisePair {n : ℕ} {T : ℝ} :
    StateControlSpace n T →ₗ[ℝ] PiecewisePairSpace n T where
  toFun g := Subtype.mk (scSub g).1
    ⟨isPiecewiseContinuousOn_of_continuousOn (scSub g).2.1, (scSub g).2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical linear map sending $g \in P_n[0, T] \times P_n[0, T]$ to its $L^2$ class. -/
noncomputable def PiecewisePairSpace.toLp2Linear {n : ℕ} {T : ℝ} :
    PiecewisePairSpace n T →ₗ[ℝ] IntervalL2 n T where
  toFun g := g.memLp_two.toLp g.val
  map_add' u v := by
    ext1
    filter_upwards [u.memLp_two.coeFn_toLp, v.memLp_two.coeFn_toLp,
      (u + v).memLp_two.coeFn_toLp,
      Lp.coeFn_add (u.memLp_two.toLp u.val) (v.memLp_two.toLp v.val)] with t hu hv huv hadd
    rw [huv, hadd, Pi.add_apply, hu, hv]
    rfl
  map_smul' c u := by
    ext1
    filter_upwards [u.memLp_two.coeFn_toLp, (c • u).memLp_two.coeFn_toLp,
      Lp.coeFn_smul c (u.memLp_two.toLp u.val)] with t hu hcu hsmul
    rw [RingHom.id_apply, hcu, hsmul, Pi.smul_apply, hu]
    rfl

/-- Canonical linear map sending $g \in C_n[0, T] \times P_n[0, T]$ to its $L^2$ class. -/
noncomputable def StateControlSpace.toLp2Linear {n : ℕ} {T : ℝ} :
    StateControlSpace n T →ₗ[ℝ] IntervalL2 n T :=
  PiecewisePairSpace.toLp2Linear.comp StateControlSpace.toPiecewisePair

/-- Induced $L^2_n[0, T] \times L^2_n[0, T]$ seminorm on `PiecewisePairSpace n T`. -/
noncomputable instance instSeminormedAddCommGroupPiecewisePairSpace (n : ℕ) (T : ℝ) :
    SeminormedAddCommGroup (PiecewisePairSpace n T) :=
  SeminormedAddCommGroup.induced (PiecewisePairSpace n T) (IntervalL2 n T)
    PiecewisePairSpace.toLp2Linear

/-- Induced normed $\mathbb{R}$-space structure on `PiecewisePairSpace n T`. -/
noncomputable instance instNormedSpacePiecewisePairSpace (n : ℕ) (T : ℝ) :
    NormedSpace ℝ (PiecewisePairSpace n T) :=
  NormedSpace.induced ℝ (PiecewisePairSpace n T) (IntervalL2 n T)
    PiecewisePairSpace.toLp2Linear

/-- Induced $L^2_n[0, T] \times L^2_n[0, T]$ seminorm on `StateControlSpace n T`. -/
noncomputable instance instSeminormedAddCommGroupStateControlSpace (n : ℕ) (T : ℝ) :
    SeminormedAddCommGroup (StateControlSpace n T) :=
  SeminormedAddCommGroup.induced (StateControlSpace n T) (IntervalL2 n T)
    StateControlSpace.toLp2Linear

/-- Induced normed $\mathbb{R}$-space structure on `StateControlSpace n T`. -/
noncomputable instance instNormedSpaceStateControlSpace (n : ℕ) (T : ℝ) :
    NormedSpace ℝ (StateControlSpace n T) :=
  NormedSpace.induced ℝ (StateControlSpace n T) (IntervalL2 n T)
    StateControlSpace.toLp2Linear

/-- Continuous linear isometric-seminorm map `StateControlSpace n T →L[ℝ] IntervalL2 n T`. -/
noncomputable def StateControlSpace.toLp2CLM {n : ℕ} {T : ℝ} :
    StateControlSpace n T →L[ℝ] IntervalL2 n T :=
  LinearMap.mkContinuous StateControlSpace.toLp2Linear 1 fun _ ↦ by
    simp only [one_mul]; exact le_rfl

/-- Continuous linear isometric-seminorm map `PiecewisePairSpace n T →L[ℝ] IntervalL2 n T`. -/
noncomputable def PiecewisePairSpace.toLp2CLM {n : ℕ} {T : ℝ} :
    PiecewisePairSpace n T →L[ℝ] IntervalL2 n T :=
  LinearMap.mkContinuous PiecewisePairSpace.toLp2Linear 1 fun _ ↦ by
    simp only [one_mul]; exact le_rfl

@[simp]
theorem StateControlSpace.norm_toLp2CLM {n : ℕ} {T : ℝ} (g : StateControlSpace n T) :
    ‖g.toLp2CLM‖ = ‖g‖ := by rfl

@[simp]
theorem PiecewisePairSpace.norm_toLp2CLM {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    ‖g.toLp2CLM‖ = ‖g‖ := by rfl

/-- Linear map embedding $L^2_n[0, T] \times L^2_n[0, T]$ into the weak$^*$ dual
$\big(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L^2 \times L^2}\big)^*$ via the $L^2$ inner product
(`template.tex:98–102`). -/
noncomputable def l2ToWeakDual {n : ℕ} {T : ℝ} :
    IntervalL2 n T →ₗ[ℝ] WeakDual ℝ (StateControlSpace n T) where
  toFun w := StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ (IntervalL2 n T) w).comp
    StateControlSpace.toLp2CLM)
  map_add' u v := by
    apply DFunLike.ext; intro g
    simp [ContinuousLinearMap.add_comp]
  map_smul' c u := by
    apply DFunLike.ext; intro g
    simp [ContinuousLinearMap.smul_comp]

@[simp]
theorem l2ToWeakDual_apply {n : ℕ} {T : ℝ} (w : IntervalL2 n T) (g : StateControlSpace n T) :
    l2ToWeakDual w g = ⟪w, g.toLp2CLM⟫ := by rfl

/-- Integral representation of the $L^2$ pairing on $[0, T]$ when $0 \le T$. -/
theorem l2ToWeakDual_apply_integral {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → PhasePair n} (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (g : StateControlSpace n T) :
    l2ToWeakDual (hw.toLp w) g =
      ∫ t in (0 : ℝ)..T, (⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫) := by
  rw [l2ToWeakDual_apply, L2.inner_def, intervalIntegral.integral_of_le hT]
  have hae : (Ioc (0 : ℝ) T : Set ℝ) =ᵐ[volume] Icc 0 T := Ioc_ae_eq_Icc
  rw [Measure.restrict_congr_set hae]
  refine integral_congr_ae ?_
  have hclm : g.toLp2CLM =
      (StateControlSpace.toPiecewisePair g).memLp_two.toLp
        (StateControlSpace.toPiecewisePair g).val := rfl
  rw [hclm]
  filter_upwards [hw.coeFn_toLp,
    (StateControlSpace.toPiecewisePair g).memLp_two.coeFn_toLp] with t hwt hgt
  rw [hwt, hgt, inner_phasePair]
  rfl

/-- Every convex, norm-closed, norm-bounded subset of `IntervalL2 n T` has a convex, weak$^*$
compact image in `WeakDual ℝ (StateControlSpace n T)` (`template.tex:571`). -/
theorem isCompact_l2ToWeakDual_image {n : ℕ} {T : ℝ} {S : Set (IntervalL2 n T)}
    (hconv : Convex ℝ S) (hclosed : IsClosed S) (hbdd : Bornology.IsBounded S) :
    Convex ℝ (l2ToWeakDual '' S) ∧ IsCompact (l2ToWeakDual '' S) := by
  refine ⟨hconv.linear_image l2ToWeakDual, ?_⟩
  let toWD : IntervalL2 n T → WeakDual ℝ (IntervalL2 n T) :=
    fun w ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (IntervalL2 n T) w)
  let pull : WeakDual ℝ (IntervalL2 n T) → WeakDual ℝ (StateControlSpace n T) :=
    fun φ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp StateControlSpace.toLp2CLM)
  have hpull_cont : Continuous pull := by
    refine WeakBilin.continuous_of_continuous_eval _ fun g ↦ ?_
    exact WeakDual.eval_continuous g.toLp2CLM
  have himage : l2ToWeakDual '' S = pull '' (toWD '' S) := by
    rw [← image_comp]
    rfl
  rw [himage]
  refine (WeakDual.isCompact_of_bounded_of_closed (𝕜 := ℝ) (E := IntervalL2 n T) ?_ ?_).image
    hpull_cont
  · rw [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded]
    have hsub : StrongDual.toWeakDual ⁻¹' (toWD '' S) ⊆
        (InnerProductSpace.toDual ℝ (IntervalL2 n T)) '' S := by
      intro f hf
      rcases hf with ⟨w, hw, hw_eq⟩
      refine ⟨w, hw, ?_⟩
      exact StrongDual.toWeakDual.injective hw_eq
    exact ((InnerProductSpace.toDual ℝ (IntervalL2 n T)).lipschitzWith.isBounded_image hbdd).subset
      hsub
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro φ hφ
    let w₀ : IntervalL2 n T :=
      (InnerProductSpace.toDual ℝ (IntervalL2 n T)).symm (WeakDual.toStrongDual φ)
    have hw₀ : w₀ ∉ S := by
      intro hwS
      apply hφ
      refine ⟨w₀, hwS, ?_⟩
      change StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (IntervalL2 n T) w₀) = φ
      simp [w₀]
    obtain ⟨f, u, hfu, huf⟩ := geometric_hahn_banach_closed_point hconv hclosed hw₀
    let y : IntervalL2 n T := (InnerProductSpace.toDual ℝ (IntervalL2 n T)).symm f
    have hfy : ∀ z : IntervalL2 n T, f z = ⟪y, z⟫ := by
      intro z
      change f z = (InnerProductSpace.toDual ℝ (IntervalL2 n T) y) z
      simp [y]
    refine ⟨{ψ : WeakDual ℝ (IntervalL2 n T) | u < ψ y}, ?_,
      isOpen_lt continuous_const (WeakDual.eval_continuous y), ?_⟩
    · rintro ψ hψ ⟨w, hwS, rfl⟩
      have hψy : (toWD w) y = f w := by
        change ⟪w, y⟫ = f w
        rw [real_inner_comm, ← hfy w]
      have hlt : u < (toWD w) y := hψ
      linarith [hfu w hwS]
    · have hφy : φ y = f w₀ := by
        have h1 : (WeakDual.toStrongDual φ) y = ⟪w₀, y⟫ := by
          change (WeakDual.toStrongDual φ) y =
            (InnerProductSpace.toDual ℝ (IntervalL2 n T) w₀) y
          simp [w₀]
        calc φ y = (WeakDual.toStrongDual φ) y := rfl
          _ = ⟪w₀, y⟫ := h1
          _ = ⟪y, w₀⟫ := real_inner_comm y w₀
          _ = f w₀ := (hfy w₀).symm
      change u < φ y
      linarith

/-- Functional superdifferentiability of $I(x, z)$ at $(x, z)$:
$D \subset \big(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L^2 \times L^2}\big)^*$ is nonempty,
convex, and weak$^*$ compact, and for every $g = [g_1, g_2] \in C_n[0, T] \times P_n[0, T]$,
$\frac{\partial I(x, z)}{\partial g} = \min_{w \in D} w(g)$. -/
def HasFunctionalSuperdiffAt {n : ℕ} {T : ℝ}
    (I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ) (x z : ℝ → PhaseVec n)
    (D : Set (WeakDual ℝ (StateControlSpace n T))) : Prop :=
  D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧
    ∀ g : StateControlSpace n T, ∃ v : ℝ,
      HasRightDirDerivAt
        (fun u : StateControlSpace n T ↦ I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
        0 g v ∧
      IsLeast ((fun w : WeakDual ℝ (StateControlSpace n T) ↦ w g) '' D) v

theorem hasFunctionalSuperdiffAt_def {n : ℕ} {T : ℝ}
    (I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ) (x z : ℝ → PhaseVec n)
    (D : Set (WeakDual ℝ (StateControlSpace n T))) :
    HasFunctionalSuperdiffAt I x z D =
      (D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧
        ∀ g : StateControlSpace n T, ∃ v : ℝ,
          HasRightDirDerivAt
            (fun u : StateControlSpace n T ↦
              I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t)) 0 g v ∧
          IsLeast ((fun w : WeakDual ℝ (StateControlSpace n T) ↦ w g) '' D) v) := by rfl

/-- Functional superdifferential sum rule. -/
theorem HasFunctionalSuperdiffAt.add {n : ℕ} {T : ℝ}
    {I₁ I₂ : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ} {x z : ℝ → PhaseVec n}
    {D₁ D₂ : Set (WeakDual ℝ (StateControlSpace n T))}
    (h₁ : HasFunctionalSuperdiffAt I₁ x z D₁) (h₂ : HasFunctionalSuperdiffAt I₂ x z D₂) :
    HasFunctionalSuperdiffAt (fun y w ↦ I₁ y w + I₂ y w) x z (D₁ + D₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, fun g ↦ ?_⟩
  obtain ⟨v₁, hd₁, ⟨⟨w₁, hw₁, rfl⟩, hlb₁⟩⟩ := h₁.2.2.2 g
  obtain ⟨v₂, hd₂, ⟨⟨w₂, hw₂, rfl⟩, hlb₂⟩⟩ := h₂.2.2.2 g
  refine ⟨w₁ g + w₂ g, hd₁.add hd₂, ?_, ?_⟩
  · exact ⟨w₁ + w₂, add_mem_add hw₁ hw₂, rfl⟩
  · rintro _ ⟨w, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
    exact add_le_add (hlb₁ ⟨u₁, hu₁, rfl⟩) (hlb₂ ⟨u₂, hu₂, rfl⟩)

end Papers.arxiv_2305_01781
