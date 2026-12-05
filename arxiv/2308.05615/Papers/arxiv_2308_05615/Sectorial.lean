module

public import PaperLib.Analysis.SectorialCalculus.Generation
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Sectorial Operators and Dunford–Taylor Contour Integrals

Formalizes the sectorial-operator and Dunford–Taylor semigroup machinery from Sections 2–3 of
Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`):
- Pazy sectorial operators (`IsPazySectorial`) on complex Banach spaces and their exact
  correspondence with `LinearPMap.IsSectorialOfAngle`, analytic semigroups
  (`semigroupOfPazy`), and the Dunford–Taylor contour integral `\eqref{DSh}` (`dunfordTaylorOp`).

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter MeasureTheory Metric Set Topology TauCeti.Semigroups
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### Section 1: Pazy Sectorial Operators and Analytic Semigroups -/

section PazySectorial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The open Pazy sector $\Sigma_{a, \varphi} = \{\lambda \in \mathbb{C} \setminus \{a\} :
|\arg(\lambda - a)| < \varphi\}$ from `revision.tex`. -/
def pazySector (a φ : ℝ) : Set ℂ :=
  {lam : ℂ | lam ≠ (a : ℂ) ∧ |(lam - (a : ℂ)).arg| < φ}

lemma pazySector_def (a φ : ℝ) :
    pazySector a φ = {lam : ℂ | lam ≠ (a : ℂ) ∧ |(lam - (a : ℂ)).arg| < φ} := by rfl

@[simp]
lemma mem_pazySector_iff {a φ : ℝ} {lam : ℂ} :
    lam ∈ pazySector a φ ↔ lam ≠ (a : ℂ) ∧ |(lam - (a : ℂ)).arg| < φ := by rfl

lemma pazySector_zero_eq_openSector (φ : ℝ) : pazySector 0 φ = Complex.openSector φ := by
  ext lam; simp [Complex.mem_openSector_iff]

lemma pazySector_mono {a φ₁ φ₂ : ℝ} (hφ : φ₁ ≤ φ₂) : pazySector a φ₁ ⊆ pazySector a φ₂ :=
  fun _ h ↦ ⟨h.1, h.2.trans_le hφ⟩

/-- A closed, densely defined linear operator $A : D(A) \subseteq X \to X$ is *sectorial* in the
sense of Pazy (`Definition 1`, `revision.tex:162-178`) with parameters $a \in \mathbb{R}$,
$\varphi \in (\pi/2, \pi)$, and $K > 0$ if $\Sigma_{a, \varphi} \subseteq \rho(A)$ and
$\|R_A(\lambda)\| \le K / |\lambda - a|$ for all $\lambda \in \Sigma_{a, \varphi}$. -/
def IsPazySectorial (A : X →ₗ.[ℂ] X) (a φ K : ℝ) : Prop :=
  A.IsClosed ∧ Dense (A.domain : Set X) ∧
    Real.pi / 2 < φ ∧ φ < Real.pi ∧ 0 < K ∧
    pazySector a φ ⊆ A.resolventSet ∧
    ∀ lam ∈ pazySector a φ, ‖A.resolvent lam‖ ≤ K / ‖lam - (a : ℂ)‖

lemma isPazySectorial_iff (A : X →ₗ.[ℂ] X) (a φ K : ℝ) :
    IsPazySectorial A a φ K ↔
      A.IsClosed ∧ Dense (A.domain : Set X) ∧
        Real.pi / 2 < φ ∧ φ < Real.pi ∧ 0 < K ∧
        pazySector a φ ⊆ A.resolventSet ∧
        ∀ lam ∈ pazySector a φ, ‖A.resolvent lam‖ ≤ K / ‖lam - (a : ℂ)‖ := by rfl

namespace IsPazySectorial

variable {A : X →ₗ.[ℂ] X} {a φ K : ℝ}

lemma isClosed (hA : IsPazySectorial A a φ K) : A.IsClosed := hA.1
lemma dense_domain (hA : IsPazySectorial A a φ K) : Dense (A.domain : Set X) := hA.2.1
lemma pi_div_two_lt (hA : IsPazySectorial A a φ K) : Real.pi / 2 < φ := hA.2.2.1
lemma lt_pi (hA : IsPazySectorial A a φ K) : φ < Real.pi := hA.2.2.2.1
lemma k_pos (hA : IsPazySectorial A a φ K) : 0 < K := hA.2.2.2.2.1
lemma pazySector_subset (hA : IsPazySectorial A a φ K) : pazySector a φ ⊆ A.resolventSet :=
  hA.2.2.2.2.2.1
lemma norm_resolvent_le (hA : IsPazySectorial A a φ K) {lam : ℂ} (hlam : lam ∈ pazySector a φ) :
    ‖A.resolvent lam‖ ≤ K / ‖lam - (a : ℂ)‖ := hA.2.2.2.2.2.2 lam hlam

end IsPazySectorial

lemma mem_resolventSet_neg_subScalar_iff (A : X →ₗ.[ℂ] X) (a z : ℂ) :
    z ∈ (-LinearPMap.subScalar A a).resolventSet ↔ a - z ∈ A.resolventSet := by
  have h1 : z ∈ (-LinearPMap.subScalar A a).resolventSet ↔
      -z ∈ (LinearPMap.subScalar A a).resolventSet := by
    simpa only [neg_neg] using
      (LinearPMap.mem_resolventSet_neg_iff (A := LinearPMap.subScalar A a) (z := -z))
  rw [h1, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, neg_add_eq_sub]

lemma resolvent_neg_subScalar (A : X →ₗ.[ℂ] X) {a z : ℂ} (hz : a - z ∈ A.resolventSet) :
    (-LinearPMap.subScalar A a).resolvent z = -A.resolvent (a - z) := by
  have hzsub : -z ∈ (LinearPMap.subScalar A a).resolventSet := by
    rw [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, neg_add_eq_sub]
    exact hz
  have hneg := LinearPMap.resolvent_neg (A := LinearPMap.subScalar A a) (z := -z) hzsub
  rw [neg_neg] at hneg
  rw [hneg, TauCeti.LinearPMap.resolvent_subScalar (by simpa [neg_add_eq_sub] using hz),
    neg_add_eq_sub]

lemma isClosed_subScalar_iff (A : X →ₗ.[ℂ] X) (a : ℂ) :
    (LinearPMap.subScalar A a).IsClosed ↔ A.IsClosed := by
  let shiftPlus : X × X → X × X := fun p ↦ (p.1, p.2 + a • p.1)
  let shiftMinus : X × X → X × X := fun p ↦ (p.1, p.2 - a • p.1)
  have hcontP : Continuous shiftPlus :=
    continuous_fst.prodMk (continuous_snd.add (continuous_const.smul continuous_fst))
  have hcontM : Continuous shiftMinus :=
    continuous_fst.prodMk (continuous_snd.sub (continuous_const.smul continuous_fst))
  have hpre1 : (A.graph : Set (X × X)) =
      shiftMinus ⁻¹' ((LinearPMap.subScalar A a).graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff, shiftMinus]
    constructor
    · rintro ⟨z, rfl, rfl⟩
      refine ⟨⟨z, (LinearPMap.subScalar_domain A a).symm ▸ z.2⟩, rfl, ?_⟩
      exact LinearPMap.subScalar_apply A a _
    · rintro ⟨w, rfl, h⟩
      rw [LinearPMap.subScalar_apply] at h
      exact ⟨⟨w, (LinearPMap.subScalar_domain A a) ▸ w.2⟩, rfl, sub_left_inj.mp h⟩
  have hpre2 : ((LinearPMap.subScalar A a).graph : Set (X × X)) =
      shiftPlus ⁻¹' (A.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff, shiftPlus]
    constructor
    · rintro ⟨w, rfl, rfl⟩
      refine ⟨⟨w, (LinearPMap.subScalar_domain A a) ▸ w.2⟩, rfl, ?_⟩
      rw [LinearPMap.subScalar_apply]
      abel
    · rintro ⟨z, rfl, h⟩
      refine ⟨⟨z, (LinearPMap.subScalar_domain A a).symm ▸ z.2⟩, rfl, ?_⟩
      rw [LinearPMap.subScalar_apply, show (⟨(z : X), _⟩ : A.domain) = z from rfl, h]
      abel
  exact ⟨fun h ↦ by rw [LinearPMap.IsClosed, hpre1]; exact h.preimage hcontM,
    fun h ↦ by rw [LinearPMap.IsClosed, hpre2]; exact h.preimage hcontP⟩

lemma isClosed_neg_iff (A : X →ₗ.[ℂ] X) : (-A).IsClosed ↔ A.IsClosed := by
  let flipSnd : X × X → X × X := fun p ↦ (p.1, -p.2)
  have hcont : Continuous flipSnd := continuous_fst.prodMk continuous_snd.neg
  have hpre1 : ((-A).graph : Set (X × X)) = flipSnd ⁻¹' (A.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff, flipSnd]
    constructor
    · rintro ⟨z, rfl, rfl⟩
      refine ⟨⟨z, by rw [← LinearPMap.neg_domain A]; exact z.2⟩, rfl, ?_⟩
      rw [LinearPMap.neg_apply, neg_neg]; rfl
    · rintro ⟨w, rfl, h⟩
      refine ⟨⟨w, by rw [LinearPMap.neg_domain A]; exact w.2⟩, rfl, ?_⟩
      rw [LinearPMap.neg_apply, show (⟨(w : X), _⟩ : A.domain) = w from rfl, h, neg_neg]
  have hpre2 : (A.graph : Set (X × X)) = flipSnd ⁻¹' ((-A).graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff, flipSnd]
    constructor
    · rintro ⟨z, rfl, rfl⟩
      refine ⟨⟨z, by rw [LinearPMap.neg_domain A]; exact z.2⟩, rfl, ?_⟩
      rw [LinearPMap.neg_apply]; rfl
    · rintro ⟨w, rfl, h⟩
      refine ⟨⟨w, by rw [← LinearPMap.neg_domain A]; exact w.2⟩, rfl, ?_⟩
      rw [LinearPMap.neg_apply] at h
      exact neg_inj.mp h
  exact ⟨fun h ↦ by rw [LinearPMap.IsClosed, hpre2]; exact h.preimage hcont,
    fun h ↦ by rw [LinearPMap.IsClosed, hpre1]; exact h.preimage hcont⟩

lemma isPazySectorial_subScalar {A : X →ₗ.[ℂ] X} {a φ K : ℝ} (hA : IsPazySectorial A a φ K) :
    IsPazySectorial (LinearPMap.subScalar A (a : ℂ)) 0 φ K := by
  refine ⟨(isClosed_subScalar_iff A (a : ℂ)).mpr hA.isClosed, ?_, hA.pi_div_two_lt, hA.lt_pi,
    hA.k_pos, ?_, ?_⟩
  · simpa [LinearPMap.subScalar_domain] using hA.dense_domain
  · intro lam hlam
    rw [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff]
    refine hA.pazySector_subset ?_
    simp only [mem_pazySector_iff, Complex.ofReal_zero, sub_zero] at hlam ⊢
    refine ⟨fun h ↦ hlam.1 ?_, by simpa [add_sub_cancel_right] using hlam.2⟩
    have := congrArg (· - (a : ℂ)) h
    simpa [add_sub_cancel_right, sub_self] using this
  · intro lam hlam
    have hlam' : lam + (a : ℂ) ∈ pazySector a φ := by
      simp only [mem_pazySector_iff, Complex.ofReal_zero, sub_zero] at hlam ⊢
      refine ⟨fun h ↦ hlam.1 ?_, by simpa [add_sub_cancel_right] using hlam.2⟩
      have := congrArg (· - (a : ℂ)) h
      simpa [add_sub_cancel_right, sub_self] using this
    rw [TauCeti.LinearPMap.resolvent_subScalar (hA.pazySector_subset hlam')]
    simpa [add_sub_cancel_right] using hA.norm_resolvent_le hlam'

private lemma abs_arg_neg_of_notMem_closedSector {ω : ℝ} (hω : 0 ≤ ω) {z : ℂ}
    (hz : z ∉ Complex.closedSector ω) : |(-z).arg| = Real.pi - |z.arg| := by
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  obtain ⟨hz0, harg⟩ := hz
  have hpi := Complex.abs_arg_le_pi z
  rcases lt_trichotomy z.im 0 with him | him | him
  · have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr him
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
    have h1 : 0 ≤ z.arg + Real.pi := by linarith [(abs_le.mp hpi).1]
    rw [abs_of_nonneg h1, abs_of_neg harg_neg]; ring
  · have hzre : z.re ≠ 0 := fun hre ↦ hz0 (Complex.ext hre him)
    rcases lt_or_gt_of_ne hzre with hlt | hgt
    · have harg_eq : z.arg = Real.pi := by
        rw [show z = (z.re : ℂ) from Complex.ext rfl him, Complex.arg_ofReal_of_neg hlt]
      have hneg_pos : 0 < (-z).re := by simp [hlt]
      have hneg_eq : -z = ((-z).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [harg_eq, abs_of_pos Real.pi_pos, hneg_eq,
        Complex.arg_ofReal_of_nonneg hneg_pos.le, abs_zero, sub_self]
    · have harg0 : z.arg = 0 := by
        rw [show z = (z.re : ℂ) from Complex.ext rfl him, Complex.arg_ofReal_of_nonneg hgt.le]
      rw [harg0, abs_zero] at harg; linarith
  · have harg_nonneg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
    have harg_ne : z.arg ≠ 0 := fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0).2
    have harg_pos : 0 < z.arg := lt_of_le_of_ne harg_nonneg harg_ne.symm
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    have h1 : z.arg - Real.pi ≤ 0 := by linarith [(abs_le.mp hpi).2]
    rw [abs_of_nonpos h1, abs_of_pos harg_pos]; ring

private lemma sub_notMem_closedSector_mem_pazySector {a φ ω : ℝ} (hω : ω = Real.pi - φ)
    (hω0 : 0 ≤ ω) {z : ℂ} (hz : z ∉ Complex.closedSector ω) : (a : ℂ) - z ∈ pazySector a φ := by
  have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ Complex.zero_mem_closedSector ω)
  have hzarg : ω < |z.arg| := by
    rw [Complex.mem_closedSector_iff, not_or, not_le] at hz; exact hz.2
  rw [mem_pazySector_iff, sub_sub_cancel_left]
  refine ⟨fun h ↦ hz0 (neg_eq_zero.mp (sub_eq_zero.mp (by simpa using h))), ?_⟩
  rw [abs_arg_neg_of_notMem_closedSector hω0 hz, hω] at *; linarith

/-- Bridge from Pazy sectoriality (`Definition 1`) to `PaperLib`'s `IsSectorialOfAngle`:
for `IsPazySectorial A a φ K` with `φ ∈ (π/2, π)`, the shifted negated operator `a I - A`
(`-LinearPMap.subScalar A a`) is sectorial of angle `π - φ ∈ (0, π/2)`. -/
theorem IsPazySectorial.isSectorialOfAngle {A : X →ₗ.[ℂ] X} {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) :
    (-LinearPMap.subScalar A (a : ℂ)).IsSectorialOfAngle (Real.pi - φ) := by
  have hω0 : 0 ≤ Real.pi - φ := by linarith [hA.lt_pi]
  have hωπ : Real.pi - φ < Real.pi := by linarith [hA.pi_div_two_lt, Real.pi_pos]
  rw [LinearPMap.isSectorialOfAngle_iff]
  refine ⟨hω0, hωπ, (isClosed_neg_iff _).mpr ((isClosed_subScalar_iff A (a : ℂ)).mpr hA.isClosed),
    ?_, ?_, ?_⟩
  · simpa [LinearPMap.neg_domain, LinearPMap.subScalar_domain] using hA.dense_domain
  · intro z hz
    rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_neg_subScalar_iff] at hz
    by_contra hnot
    exact hz (hA.pazySector_subset (sub_notMem_closedSector_mem_pazySector rfl hω0 hnot))
  · intro θ hθ hθπ
    refine ⟨K, hA.k_pos, fun z hz ↦ ?_⟩
    have hzω : z ∉ Complex.closedSector (Real.pi - φ) :=
      fun h ↦ hz (Complex.closedSector_mono hθ.le h)
    have hmem : (a : ℂ) - z ∈ pazySector a φ :=
      sub_notMem_closedSector_mem_pazySector rfl hω0 hzω
    rw [resolvent_neg_subScalar A (hA.pazySector_subset hmem), norm_smul, norm_neg]
    have hsub : (a : ℂ) - z - (a : ℂ) = -z := by ring
    have hres := hA.norm_resolvent_le hmem
    rw [hsub, norm_neg] at hres
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ hzω (h ▸ Complex.zero_mem_closedSector _)
    calc ‖z‖ * ‖A.resolvent ((a : ℂ) - z)‖
        ≤ ‖z‖ * (K / ‖z‖) := mul_le_mul_of_nonneg_left hres hz0.le
      _ = K := mul_div_cancel₀ K hz0.ne'

variable [CompleteSpace X]

/-- The strongly continuous analytic semigroup generated by a Pazy sectorial operator `A`,
constructed via `StronglyContinuousSemigroup.ofIsSectorialOfAngle` and exponential shifting. -/
def semigroupOfPazy (A : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K) :
    StronglyContinuousSemigroup X :=
  (StronglyContinuousSemigroup.ofIsSectorialOfAngle (-LinearPMap.subScalar A (a : ℂ))
    hA.isSectorialOfAngle (by linarith [hA.pi_div_two_lt])).expShift (-a)

theorem semigroupOfPazy_def (A : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K) :
    semigroupOfPazy A hA =
      (StronglyContinuousSemigroup.ofIsSectorialOfAngle (-LinearPMap.subScalar A (a : ℂ))
        hA.isSectorialOfAngle (by linarith [hA.pi_div_two_lt])).expShift (-a) := by rfl

theorem isComplexLinear_semigroupOfPazy (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) : (semigroupOfPazy A hA).IsComplexLinear :=
  (StronglyContinuousSemigroup.isComplexLinear_ofIsSectorialOfAngle _ _ _).expShift (-a)

theorem isAnalyticSemigroup_semigroupOfPazy (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) :
    (semigroupOfPazy A hA).IsAnalyticSemigroup (isComplexLinear_semigroupOfPazy A hA) :=
  (StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_ofIsSectorialOfAngle _ _ _
    |>.isAnalyticSemigroup).expShift (-a)

@[simp]
theorem complexGenerator_semigroupOfPazy (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) :
    (semigroupOfPazy A hA).complexGenerator (isComplexLinear_semigroupOfPazy A hA) = A := by
  have h1 : (semigroupOfPazy A hA).complexGenerator (isComplexLinear_semigroupOfPazy A hA) =
      ((StronglyContinuousSemigroup.ofIsSectorialOfAngle (-LinearPMap.subScalar A (a : ℂ))
        hA.isSectorialOfAngle (by linarith [hA.pi_div_two_lt])).expShift (-a)).complexGenerator
        ((StronglyContinuousSemigroup.isComplexLinear_ofIsSectorialOfAngle _ _ _).expShift (-a)) :=
    rfl
  rw [h1, StronglyContinuousSemigroup.complexGenerator_expShift _
      (StronglyContinuousSemigroup.isComplexLinear_ofIsSectorialOfAngle _ _ _) (-a),
    StronglyContinuousSemigroup.complexGenerator_ofIsSectorialOfAngle, neg_neg,
    Complex.ofReal_neg, LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero]

theorem generator_semigroupOfPazy (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) :
    (semigroupOfPazy A hA).generator = A.restrictScalars ℝ := by
  rw [← (semigroupOfPazy A hA).complexGenerator_restrictScalars
      (isComplexLinear_semigroupOfPazy A hA),
    complexGenerator_semigroupOfPazy]

theorem semigroupOfPazy_eq_of_complexGenerator {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {A : X →ₗ.[ℂ] X} {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hgen : S.complexGenerator hS = A) : S = semigroupOfPazy A hA := by
  refine StronglyContinuousSemigroup.eq_of_generator_eq ?_
  rw [← S.complexGenerator_restrictScalars hS, hgen, ← generator_semigroupOfPazy A hA]

theorem semigroupOfPazy_apply_mem_domain (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) {t : ℝ} (ht : 0 < t) (x : X) :
    (semigroupOfPazy A hA).realOperator t x ∈ A.domain := by
  rw [semigroupOfPazy_def, StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _
    ht.le, StronglyContinuousSemigroup.realOperator_def,
    StronglyContinuousSemigroup.ofIsSectorialOfAngle_apply_of_pos _ _ _ (Real.toNNReal_pos.mpr ht)]
  refine A.domain.smul_mem _ ?_
  have hmem := LinearPMap.dunfordSemigroupOp_apply_mem_domain hA.isSectorialOfAngle
    (by linarith [hA.lt_pi, hA.pi_div_two_lt] :
      Real.pi - φ < (Real.pi - φ + Real.pi / 2) / 2)
    (by linarith [hA.lt_pi, hA.pi_div_two_lt] :
      (Real.pi - φ + Real.pi / 2) / 2 < Real.pi / 2)
    (Complex.ofReal_mem_openSector (by simpa [Real.coe_toNNReal t ht.le] using ht)
      (by linarith [hA.lt_pi, hA.pi_div_two_lt])) x
  have heq : ((t.toNNReal : ℝ) : ℂ) = (t : ℂ) := by rw [Real.coe_toNNReal t ht.le]
  rw [heq]
  simpa [LinearPMap.neg_domain, LinearPMap.subScalar_domain] using hmem

theorem semigroupOfPazy_comm_apply (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (t : ℝ) (x : A.domain) :
    A ⟨(semigroupOfPazy A hA).realOperator t (x : X), by
      have hx : (x : X) ∈ (semigroupOfPazy A hA).domain := by
        rw [← (semigroupOfPazy A hA).generator_domain, generator_semigroupOfPazy,
          LinearPMap.mem_restrictScalars_domain]
        exact x.2
      have hdom := (semigroupOfPazy A hA).realOperator_mem_domain (s := t) hx
      rwa [← (semigroupOfPazy A hA).generator_domain, generator_semigroupOfPazy,
        LinearPMap.mem_restrictScalars_domain] at hdom⟩ =
      (semigroupOfPazy A hA).realOperator t (A x) := by
  have hx_dom : (x : X) ∈ (semigroupOfPazy A hA).domain := by
    rw [← (semigroupOfPazy A hA).generator_domain, generator_semigroupOfPazy,
      LinearPMap.mem_restrictScalars_domain]
    exact x.2
  have hx : (x : X) ∈ (semigroupOfPazy A hA).generator.domain := by
    rw [(semigroupOfPazy A hA).generator_domain]; exact hx_dom
  have hcomm := (semigroupOfPazy A hA).realOperator_generator_map (s := t) ⟨x, hx_dom⟩
  have hmem : (semigroupOfPazy A hA).realOperator t (x : X) ∈
      (semigroupOfPazy A hA).generator.domain := by
    rw [(semigroupOfPazy A hA).generator_domain]
    exact (semigroupOfPazy A hA).realOperator_mem_domain hx_dom
  have hmemA : (semigroupOfPazy A hA).realOperator t (x : X) ∈ A.domain := by
    rwa [generator_semigroupOfPazy, LinearPMap.mem_restrictScalars_domain] at hmem
  have hL : (semigroupOfPazy A hA).generator ⟨_, hmem⟩ = A ⟨_, hmemA⟩ :=
    LinearPMap.congr_fun_restrictScalars ℝ (generator_semigroupOfPazy A hA) hmem hmemA
  have hR : (semigroupOfPazy A hA).generator ⟨(x : X), hx⟩ = A x :=
    LinearPMap.congr_fun_restrictScalars ℝ (generator_semigroupOfPazy A hA) hx x.2
  rw [← hL, ← hR]
  exact hcomm

end PazySectorial

/-! ### Section 2: Dunford–Taylor Contour Integral `\eqref{DSh}` -/

section DunfordTaylorContour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Point on the circular arc $\Gamma_2(r, \psi)$: $\lambda = r e^{i \alpha}$. -/
def gammaArcPt (r α : ℝ) : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)

lemma gammaArcPt_def (r α : ℝ) :
    gammaArcPt r α = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by rfl

lemma gammaArcPt_ne_zero {r : ℝ} (hr : 0 < r) (α : ℝ) : gammaArcPt r α ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

lemma norm_gammaArcPt {r : ℝ} (hr : 0 < r) (α : ℝ) : ‖gammaArcPt r α‖ = r := by
  simp [gammaArcPt, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

/-- Truncated Dunford–Taylor contour integral $\int_{\Gamma_R} F(\lambda) \, d\lambda$ on
$\Gamma(r, \psi) \cap \overline{B_R(0)}$ (`revision.tex:235-246`, using the oriented lower ray
$s e^{-i\psi}$ from $R$ to $r$, the counterclockwise arc $r e^{i\alpha}$ for
$\alpha \in [-\psi, \psi]$, and the outgoing upper ray $s e^{i\psi}$ from $r$ to $R$). -/
def gammaTruncIntegral (F : ℂ → E) (r ψ R : ℝ) : E :=
  (∫ s in r..R,
      Complex.exp ((ψ : ℂ) * Complex.I) • F (Complex.sectorRay ψ s) -
        Complex.exp (-(ψ : ℂ) * Complex.I) • F (Complex.sectorRay (-ψ) s)) +
    ∫ α in (-ψ)..ψ, (Complex.I * gammaArcPt r α) • F (gammaArcPt r α)

/-- Improper Dunford–Taylor contour integral $\int_\Gamma F(\lambda) \, d\lambda$
(`revision.tex:235`). -/
def gammaIntegral (F : ℂ → E) (r ψ : ℝ) : E :=
  (∫ s in Set.Ioi r,
      Complex.exp ((ψ : ℂ) * Complex.I) • F (Complex.sectorRay ψ s) -
        Complex.exp (-(ψ : ℂ) * Complex.I) • F (Complex.sectorRay (-ψ) s)) +
    ∫ α in (-ψ)..ψ, (Complex.I * gammaArcPt r α) • F (gammaArcPt r α)

lemma gammaTruncIntegral_def (F : ℂ → E) (r ψ R : ℝ) :
    gammaTruncIntegral F r ψ R =
      (∫ s in r..R,
          Complex.exp ((ψ : ℂ) * Complex.I) • F (Complex.sectorRay ψ s) -
            Complex.exp (-(ψ : ℂ) * Complex.I) • F (Complex.sectorRay (-ψ) s)) +
        ∫ α in (-ψ)..ψ, (Complex.I * gammaArcPt r α) • F (gammaArcPt r α) := by rfl

lemma gammaIntegral_def (F : ℂ → E) (r ψ : ℝ) :
    gammaIntegral F r ψ =
      (∫ s in Set.Ioi r,
          Complex.exp ((ψ : ℂ) * Complex.I) • F (Complex.sectorRay ψ s) -
            Complex.exp (-(ψ : ℂ) * Complex.I) • F (Complex.sectorRay (-ψ) s)) +
        ∫ α in (-ψ)..ψ, (Complex.I * gammaArcPt r α) • F (gammaArcPt r α) := by rfl

theorem tendsto_gammaTruncIntegral_atTop {F : ℂ → E} {r ψ : ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦
      Complex.exp ((ψ : ℂ) * Complex.I) • F (Complex.sectorRay ψ s) -
        Complex.exp (-(ψ : ℂ) * Complex.I) • F (Complex.sectorRay (-ψ) s)) (Set.Ioi r)) :
    Tendsto (gammaTruncIntegral F r ψ) atTop (𝓝 (gammaIntegral F r ψ)) :=
  (intervalIntegral_tendsto_integral_Ioi r hint tendsto_id).add_const _

/-- Dunford–Taylor semigroup operator `\eqref{DSh}` (`revision.tex:248-250`) for a sectorial
operator $A$ with $a = 0$:
$T_t = \frac{1}{2\pi i} \int_\Gamma e^{\lambda t} R_A(\lambda)\,d\lambda$. -/
def dunfordTaylorOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (r ψ t : ℝ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam) r ψ

lemma dunfordTaylorOp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (r ψ t : ℝ) :
    dunfordTaylorOp A r ψ t =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam) r ψ := by rfl

private lemma sectorRay_mem_pazySector_zero {ψ φ s : ℝ} (hψ0 : 0 ≤ ψ) (hψφ : ψ < φ)
    (hs : 0 < s) : Complex.sectorRay ψ s ∈ pazySector 0 φ := by
  rw [pazySector_zero_eq_openSector]
  exact Complex.sectorRay_mem_openSector hs (by rwa [abs_of_nonneg hψ0])

private lemma sectorRay_neg_mem_pazySector_zero {ψ φ s : ℝ} (hψ0 : 0 ≤ ψ) (hψφ : ψ < φ)
    (hs : 0 < s) : Complex.sectorRay (-ψ) s ∈ pazySector 0 φ := by
  rw [pazySector_zero_eq_openSector]
  exact Complex.sectorRay_mem_openSector hs (by rwa [abs_neg, abs_of_nonneg hψ0])

private lemma gammaArcPt_mem_pazySector_zero {r ψ φ α : ℝ} (hr : 0 < r)
    (hψφ : ψ < φ) (hα : α ∈ Set.uIcc (-ψ) ψ) (hψ0 : 0 ≤ ψ) :
    gammaArcPt r α ∈ pazySector 0 φ := by
  rw [Set.uIcc_of_le (by linarith)] at hα
  rw [pazySector_zero_eq_openSector, gammaArcPt_def, ← Complex.sectorRay_def]
  exact Complex.sectorRay_mem_openSector hr ((abs_le.mpr hα).trans_lt hψφ)

theorem dunfordTaylorOp_eq_dunfordSemigroupOpAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A : X →ₗ.[ℂ] X) {φ K : ℝ} (hA : IsPazySectorial A 0 φ K)
    {r ψ t : ℝ} (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) :
    dunfordTaylorOp A r ψ t = (-A).dunfordSemigroupOpAt (Real.pi - ψ) r (t : ℂ) := by
  rw [dunfordTaylorOp_def, LinearPMap.dunfordSemigroupOpAt_def, gammaIntegral_def]
  congr 1; congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : r < s) ↦ ?_
    have hs0 : 0 < s := hr.trans hs
    have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
    have hpos : Complex.sectorRay ψ s = -Complex.sectorRay (-(Real.pi - ψ)) s := by
      rw [Complex.sectorRay_def, Complex.sectorRay_def, Complex.ofReal_neg, Complex.ofReal_sub,
        show -((Real.pi : ℂ) - (ψ : ℂ)) * Complex.I =
          (ψ : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    have hneg : Complex.sectorRay (-ψ) s = -Complex.sectorRay (Real.pi - ψ) s := by
      rw [Complex.sectorRay_def, Complex.sectorRay_def, Complex.ofReal_neg, Complex.ofReal_sub,
        show ((Real.pi : ℂ) - (ψ : ℂ)) * Complex.I =
          -(ψ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hexp_pos : Complex.exp ((ψ : ℂ) * Complex.I) =
        -Complex.exp (-((Real.pi - ψ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub,
        show -((Real.pi : ℂ) - (ψ : ℂ)) * Complex.I =
          (ψ : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    have hexp_neg : Complex.exp (-(ψ : ℂ) * Complex.I) =
        -Complex.exp (((Real.pi - ψ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub,
        show ((Real.pi : ℂ) - (ψ : ℂ)) * Complex.I =
          -(ψ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hres1 : Complex.sectorRay ψ s ∈ A.resolventSet :=
      hA.pazySector_subset (sectorRay_mem_pazySector_zero hψ0 hψ2 hs0)
    have hres2 : Complex.sectorRay (-ψ) s ∈ A.resolventSet :=
      hA.pazySector_subset (sectorRay_neg_mem_pazySector_zero hψ0 hψ2 hs0)
    have hr1 : (-A).resolvent (Complex.sectorRay (-(Real.pi - ψ)) s) =
        -A.resolvent (Complex.sectorRay ψ s) := by
      have hres1' : -Complex.sectorRay (-(Real.pi - ψ)) s ∈ A.resolventSet := hpos ▸ hres1
      have h := LinearPMap.resolvent_neg (A := A)
        (z := -Complex.sectorRay (-(Real.pi - ψ)) s) hres1'
      rw [neg_neg] at h
      rw [h, ← hpos]
    have hr2 : (-A).resolvent (Complex.sectorRay (Real.pi - ψ) s) =
        -A.resolvent (Complex.sectorRay (-ψ) s) := by
      have hres2' : -Complex.sectorRay (Real.pi - ψ) s ∈ A.resolventSet := hneg ▸ hres2
      have h := LinearPMap.resolvent_neg (A := A) (z := -Complex.sectorRay (Real.pi - ψ) s) hres2'
      rw [neg_neg] at h
      rw [h, ← hneg]
    rw [hr1, hr2, hpos, hneg, hexp_pos, hexp_neg]
    simp only [smul_smul, smul_neg]
    congr 1
    · rw [← neg_smul,
        show (-Complex.sectorRay (-(Real.pi - ψ)) s) * (t : ℂ) =
          -((t : ℂ) * Complex.sectorRay (-(Real.pi - ψ)) s) by ring]
      congr 1; ring
    · rw [← neg_smul,
        show (-Complex.sectorRay (Real.pi - ψ) s) * (t : ℂ) =
          -((t : ℂ) * Complex.sectorRay (Real.pi - ψ) s) by ring]
      congr 1; ring
  · have hshift := intervalIntegral.integral_comp_add_right
      (fun φ' : ℝ ↦ (Complex.exp (-((t : ℂ) * ((r : ℂ) * Complex.exp ((φ' : ℂ) * Complex.I)))) *
        (Complex.I * ((r : ℂ) * Complex.exp ((φ' : ℂ) * Complex.I)))) •
        (-A).resolvent ((r : ℂ) * Complex.exp ((φ' : ℂ) * Complex.I))) Real.pi
      (a := -ψ) (b := ψ)
    rw [show -ψ + Real.pi = Real.pi - ψ by ring,
      show ψ + Real.pi = 2 * Real.pi - (Real.pi - ψ) by ring] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
    have hmem := hA.pazySector_subset (gammaArcPt_mem_pazySector_zero hr hψ2 hα hψ0)
    have harc : (r : ℂ) * Complex.exp (((α + Real.pi : ℝ) : ℂ) * Complex.I) =
        -gammaArcPt r α := by
      rw [gammaArcPt_def, show ((α + Real.pi : ℝ) : ℂ) * Complex.I =
        (α : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [harc, LinearPMap.resolvent_neg (A := A) (z := gammaArcPt r α) hmem, smul_smul, smul_neg,
      ← neg_smul,
      show gammaArcPt r α * (t : ℂ) = -((t : ℂ) * (-gammaArcPt r α)) by ring,
      gammaArcPt_def]
    congr 1; ring

theorem dunfordTaylorOp_eq_semigroupOfPazy {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) {r ψ t : ℝ} (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ)
    (hψ2 : ψ < φ) (ht : 0 < t) :
    dunfordTaylorOp A r ψ t =
      (semigroupOfPazy A hA).complexLinearOperator (isComplexLinear_semigroupOfPazy A hA)
        t.toNNReal := by
  have hsec := hA.isSectorialOfAngle
  rw [Complex.ofReal_zero, LinearPMap.subScalar_zero] at hsec
  have hγ1 : Real.pi - φ < Real.pi - ψ := by linarith
  have hγ2 : Real.pi - ψ < Real.pi / 2 := by linarith
  have hat := LinearPMap.dunfordSemigroupOpAt_eq_of_pos hsec hγ1 hγ2 hr zero_lt_one
    (Complex.ofReal_mem_openSector ht (by linarith))
  have hgen : (-((semigroupOfPazy A hA).complexGenerator
      (isComplexLinear_semigroupOfPazy A hA))).IsSectorialOfAngle (Real.pi - φ) := by
    rw [complexGenerator_semigroupOfPazy]; exact hsec
  have hcl := LinearPMap.dunfordSemigroupOp_eq_complexLinearOperator hgen hγ1 hγ2 ht
  rw [complexGenerator_semigroupOfPazy] at hcl
  rw [dunfordTaylorOp_eq_dunfordSemigroupOpAt A hA hr hψ1 hψ2, hat,
    ← LinearPMap.dunfordSemigroupOp_def, hcl]

/-- Erratum #3 counterexample (`revision.tex:242`):
In the proof of Lemma 1, the printed parameterization
`\Gamma_1(r, \psi) = {-s e^{i\psi} | s ∈ (-∞, -r]}` lies entirely on the upper closed ray
`{Complex.sectorRay \psi u | u ≥ r}` (`Im(z) > 0` for `r > 0`, `\psi ∈ (\pi/2, \pi)`), is
disjoint from the intended lower ray `{Complex.sectorRay (-\psi) u | u ≥ r}` (`Im(z) < 0`),
and misses the lower arc endpoint `gammaArcPt r (-\psi) = r e^{-i\psi}`. -/
theorem erratum3_gamma1_ray_counterexample {r ψ : ℝ} (hr : 0 < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < Real.pi) :
    (∀ s : ℝ, s ≤ -r →
      (-(s : ℂ)) * Complex.exp ((ψ : ℂ) * Complex.I) = Complex.sectorRay ψ (-s) ∧
        r ≤ -s ∧ 0 < ((-(s : ℂ)) * Complex.exp ((ψ : ℂ) * Complex.I)).im) ∧
    (∀ u : ℝ, r ≤ u → (Complex.sectorRay (-ψ) u).im < 0) ∧
    (gammaArcPt r (-ψ) ∉ {z : ℂ | ∃ s : ℝ, s ≤ -r ∧
      z = (-(s : ℂ)) * Complex.exp ((ψ : ℂ) * Complex.I)}) := by
  have hψ0 : 0 < ψ := by linarith [Real.pi_pos]
  have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψ2
  have him_ray (α u : ℝ) : (Complex.sectorRay α u).im = u * Real.sin α := by
    rw [Complex.sectorRay_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · have hEq : (-(s : ℂ)) * Complex.exp ((ψ : ℂ) * Complex.I) = Complex.sectorRay ψ (-s) := by
      rw [Complex.sectorRay_def, Complex.ofReal_neg]
    refine ⟨hEq, by linarith, ?_⟩
    rw [hEq, him_ray]
    exact mul_pos (lt_of_lt_of_le hr (by linarith)) hsin
  · rw [him_ray, Real.sin_neg, mul_neg]
    exact neg_lt_zero.mpr (mul_pos (lt_of_lt_of_le hr hu) hsin)
  · rintro ⟨s, hs, hmem⟩
    have h1 : (gammaArcPt r (-ψ)).im < 0 := by
      rw [gammaArcPt_def, ← Complex.sectorRay_def, him_ray, Real.sin_neg, mul_neg]
      exact neg_lt_zero.mpr (mul_pos hr hsin)
    have h2 : 0 < ((-(s : ℂ)) * Complex.exp ((ψ : ℂ) * Complex.I)).im := by
      rw [← Complex.ofReal_neg, ← Complex.sectorRay_def, him_ray]
      exact mul_pos (lt_of_lt_of_le hr (by linarith)) hsin
    linarith [congrArg Complex.im hmem]

end DunfordTaylorContour

end Papers.arxiv_2308_05615
end
