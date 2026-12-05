module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2311_15818.ClassGC

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Lower Semicontinuity of Generalized Radii and Weak-$*$ Restricted Centers

This module formalizes **Remark 3.3 (`\label{R2}`)** and **Proposition 3.4 (`\label{P1}`)**
(`main.tex` lines 495–511) of Das and Paul (`arXiv:2311.15818v2`):

* **Remark 3.3 (`\label{R2}`)**: Continuity (`remark_3_3_a`) and norm-coercivity
  (`coercive_radiusFun_of_isCoerciveRadiusFun`, `remark_3_3_a`) of $r_f(\cdot, F)$, weak and
  weak-$*$ lower semicontinuity of $r_\rho(\cdot, F)$ (`remark_3_3_b_weak`,
  `remark_3_3_b_weakStar`), and weak and weak-$*$ lower semicontinuity of $\ell_1$-weighted radius
  functionals $r_\vartheta(\cdot, F)$ (`l1WeightedFun`, `remark_3_3_c_weak`,
  `remark_3_3_c_weakStar`).
* **Proposition 3.4 (`\label{P1}`)**: Existence of restricted $f$-centers in any weak-$*$ closed
  subspace $Y \le E^*$ when $f$ is monotone and coercive and $r_f(\cdot, F)$ is weak-$*$ lower
  semicontinuous (`proposition_3_4`).

## Main declarations

* `isClosed_weakSpace_of_isClosed_convex`, `lowerSemicontinuous_weakDual_norm_sub`
* `coercive_radiusFun_of_isCoerciveRadiusFun`, `remark_3_3_a`
* `remark_3_3_b_weak`, `remark_3_3_b_weakStar`
* `l1WeightedFun`, `l1WeightedFun_def`, `l1WeightedFun_apply`,
  `isMonotoneRadiusFun_l1WeightedFun`, `continuous_l1WeightedFun`
* `remark_3_3_c_weak`, `remark_3_3_c_weakStar`
* `proposition_3_4`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Remark 3.3 (`\label{R2}`, lines 495–502): `coercive_radiusFun_of_isCoerciveRadiusFun`,
    `remark_3_3_a`, `remark_3_3_b_weak`, `remark_3_3_b_weakStar`, `l1WeightedFun`,
    `isMonotoneRadiusFun_l1WeightedFun`, `continuous_l1WeightedFun`, `remark_3_3_c_weak`,
    `remark_3_3_c_weakStar`.
  - Proposition 3.4 (`\label{P1}`, lines 505–511): `proposition_3_4`.
-/

public section

open Filter Function Metric Set Topology WeakDual
open scoped BigOperators NNReal

namespace Papers.arxiv_2311_15818

/-! ### Weak and Weak-$*$ Lower Semicontinuity Helpers -/

section WeakStarCenters

/-- A norm-closed convex subset `S` of a real normed space `X` has closed image in the weak
topology `WeakSpace ℝ X`. -/
theorem isClosed_weakSpace_of_isClosed_convex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    IsClosed ((toWeakSpace ℝ X) '' S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  have hx_not : (toWeakSpace ℝ X).symm w ∉ S := fun hx ↦
    hw ⟨(toWeakSpace ℝ X).symm w, hx, by simp⟩
  obtain ⟨g, u, hgu, hgx⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hx_not
  refine Filter.mem_of_superset ((isOpen_lt continuous_const
    (WeakBilin.eval_continuous (topDualPairing ℝ X).flip g)).mem_nhds hgx) ?_
  rintro z hz ⟨x, hxS, rfl⟩
  have hz' : u < g x := hz
  linarith [hgu x hxS]

private lemma lowerSemicontinuous_weakSpace_norm_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (a : X) :
    LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ ‖(toWeakSpace ℝ X).symm w - a‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {w : WeakSpace ℝ X | ‖(toWeakSpace ℝ X).symm w - a‖ ≤ c}
  have heq : {w : WeakSpace ℝ X | ‖(toWeakSpace ℝ X).symm w - a‖ ≤ c} =
      (toWeakSpace ℝ X) '' {x : X | ‖x - a‖ ≤ c} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨(toWeakSpace ℝ X).symm w, h, by simp⟩,
      by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  rw [heq]
  refine isClosed_weakSpace_of_isClosed_convex
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const) ?_
  intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
  calc ‖(α • x₁ + β • x₂) - a‖
      = ‖(α • x₁ + β • x₂) - (α + β) • a‖ := by rw [hαβ, one_smul]
    _ = ‖α • (x₁ - a) + β • (x₂ - a)‖ := by congr 1; module
    _ ≤ α * ‖x₁ - a‖ + β * ‖x₂ - a‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
    _ ≤ α * c + β * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ hα) (mul_le_mul_of_nonneg_left hx₂ hβ)
    _ = c := by linear_combination c * hαβ

/-- The shifted dual-norm function `φ ↦ ‖φ - a‖` is weak-$*$ lower semicontinuous on
`WeakDual ℝ E`. -/
theorem lowerSemicontinuous_weakDual_norm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : StrongDual ℝ E) :
    LowerSemicontinuous (fun φ : WeakDual ℝ E ↦ ‖WeakDual.toStrongDual φ - a‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {φ : WeakDual ℝ E | ‖WeakDual.toStrongDual φ - a‖ ≤ c}
  by_cases hc : c < 0
  · have hemp : {φ : WeakDual ℝ E | ‖WeakDual.toStrongDual φ - a‖ ≤ c} = ∅ := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [norm_nonneg (WeakDual.toStrongDual φ - a)]
    rw [hemp]
    exact isClosed_empty
  · push Not at hc
    have heq : {φ : WeakDual ℝ E | ‖WeakDual.toStrongDual φ - a‖ ≤ c} =
        ⋂ x : E, {φ : WeakDual ℝ E | |φ x - a x| ≤ c * ‖x‖} := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h x ↦ ?_, fun h ↦ ContinuousLinearMap.opNorm_le_bound _ hc h⟩
      calc |WeakDual.toStrongDual φ x - a x| = ‖(WeakDual.toStrongDual φ - a) x‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual φ - a‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_le
      (continuous_abs.comp ((WeakDual.eval_continuous x).sub continuous_const)) continuous_const

private lemma isClosed_const_mul_le {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    IsClosed {w : α | a * f w ≤ c} := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul]
    by_cases hc : (0 : ℝ) ≤ c
    · simp only [hc, Set.ofPred_true, isClosed_univ]
    · simp only [hc, Set.ofPred_false, isClosed_empty]
  · have heq : {w : α | a * f w ≤ c} = {w : α | f w ≤ c / a} := by
      ext w
      simp only [Set.mem_ofPred_eq, le_div_iff₀' ha_pos]
    rw [heq]
    exact hf.isClosed_preimage (c / a)

private lemma lowerSemicontinuous_const_mul {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) {a : ℝ} (ha : 0 ≤ a) :
    LowerSemicontinuous (fun w : α ↦ a * f w) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  exact isClosed_const_mul_le hf ha c

/-! ### Remark 3.3 (`\label{R2}`) -/

/-- Norm-coercivity half of **Remark 3.3(a)** (`\label{R2}`, `main.tex` lines 499, 510): for
`F ∈ ℬ(X)` and coercive `f : ℓ_∞(F) → ℝ` (without assuming continuity of `f`), `x ↦ r_f(x, F)`
is norm-coercive on `X`. -/
theorem coercive_radiusFun_of_isCoerciveRadiusFun {X : Type*} [NormedAddCommGroup X] {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_coerc : IsCoerciveRadiusFun f) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ x : X, M ≤ ‖x‖ → R ≤ radiusFun F f x := by
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨⟨a₀, ha₀⟩, _, hF_bdd⟩
  intro R
  obtain ⟨M₀, hM₀⟩ := hf_coerc R
  refine ⟨M₀ + ‖a₀‖, fun x hx ↦ hM₀ (distProfile x F) (distProfile_nonneg x F) ?_⟩
  have h1 : |distProfile x F ⟨a₀, ha₀⟩| ≤ ‖distProfile x F‖ :=
    lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (distProfile x F) ⟨a₀, ha₀⟩
  rw [distProfile_apply hF_bdd, abs_of_nonneg (norm_nonneg _)] at h1
  have htri : ‖x‖ ≤ ‖x - a₀‖ + ‖a₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - a₀) a₀
  linarith

/-- **Remark 3.3(a)** (`\label{R2}`, `main.tex` line 499): For `F ∈ ℬ(X)` and a continuous,
coercive functional `f : ℓ_∞(F) → ℝ`, the radius function `x ↦ r_f(x, F)` is continuous and
norm-coercive on `X`. -/
theorem remark_3_3_a {X : Type*} [NormedAddCommGroup X] {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_cont : Continuous f) (hf_coerc : IsCoerciveRadiusFun f) :
    Continuous (radiusFun F f) ∧
      ∀ R : ℝ, ∃ M : ℝ, ∀ x : X, M ≤ ‖x‖ → R ≤ radiusFun F f x :=
  ⟨continuous_radiusFun hf_cont (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2,
    coercive_radiusFun_of_isCoerciveRadiusFun hF hf_coerc⟩

/-- **Remark 3.3(b), weak topology** (`\label{R2}`, `main.tex` line 500): For `F ∈ ℬ(X)` and a
nonnegative weight `ρ ∈ ℓ_∞(F)`, `x ↦ r_ρ(x, F)` is weakly lower semicontinuous. -/
theorem remark_3_3_b_weak {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {ρ : lp (fun _ : F ↦ ℝ) ⊤}
    (hρ : ∀ t : F, 0 ≤ ρ t) :
    LowerSemicontinuous
      (fun w : WeakSpace ℝ X ↦ weightedRadius ρ ((toWeakSpace ℝ X).symm w)) := by
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨hne, _, hF_bdd⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {w : WeakSpace ℝ X | weightedRadius ρ ((toWeakSpace ℝ X).symm w) ≤ c}
  have heq : {w : WeakSpace ℝ X | weightedRadius ρ ((toWeakSpace ℝ X).symm w) ≤ c} =
      ⋂ t : F, {w : WeakSpace ℝ X | ρ t * ‖(toWeakSpace ℝ X).symm w - t.1‖ ≤ c} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact weightedRadius_le_iff hne hF_bdd ρ
  rw [heq]
  exact isClosed_iInter fun t ↦
    isClosed_const_mul_le (lowerSemicontinuous_weakSpace_norm_sub t.1) (hρ t) c

/-- **Remark 3.3(b), weak-$*$ topology** (`\label{R2}`, `main.tex` line 500): For a dual space
`StrongDual ℝ E`, `F ∈ ℬ(E*)`, and a nonnegative weight `ρ ∈ ℓ_∞(F)`, `φ ↦ r_ρ(φ, F)` is
weak-$*$ lower semicontinuous. -/
theorem remark_3_3_b_weakStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set (StrongDual ℝ E)} (hF : F ∈ nonemptyClosedBoundedSubsets (StrongDual ℝ E))
    {ρ : lp (fun _ : F ↦ ℝ) ⊤} (hρ : ∀ t : F, 0 ≤ ρ t) :
    LowerSemicontinuous (fun φ : WeakDual ℝ E ↦ weightedRadius ρ (WeakDual.toStrongDual φ)) := by
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨hne, _, hF_bdd⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {φ : WeakDual ℝ E | weightedRadius ρ (WeakDual.toStrongDual φ) ≤ c}
  have heq : {φ : WeakDual ℝ E | weightedRadius ρ (WeakDual.toStrongDual φ) ≤ c} =
      ⋂ t : F, {φ : WeakDual ℝ E | ρ t * ‖WeakDual.toStrongDual φ - t.1‖ ≤ c} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact weightedRadius_le_iff hne hF_bdd ρ
  rw [heq]
  exact isClosed_iInter fun t ↦
    isClosed_const_mul_le (lowerSemicontinuous_weakDual_norm_sub t.1) (hρ t) c

/-- The $\ell_1$-weighted radius functional
$\varphi \mapsto \sum'_{a \in F} \vartheta(a) \varphi(a)$
on $\ell_\infty(F)$ associated to $\vartheta \in \ell_1(F)$ (`main.tex` lines 495, 501). -/
@[expose] noncomputable def l1WeightedFun {X : Type*} {F : Set X} (ϑ : F → ℝ)
    (φ : lp (fun _ : F ↦ ℝ) ⊤) : ℝ :=
  ∑' a : F, ϑ a * φ a

/-- Definitional unfolding of `l1WeightedFun`. -/
theorem l1WeightedFun_def {X : Type*} {F : Set X} (ϑ : F → ℝ) :
    l1WeightedFun ϑ = fun φ : lp (fun _ : F ↦ ℝ) ⊤ ↦ ∑' a : F, ϑ a * φ a := rfl

/-- Evaluation of `l1WeightedFun ϑ` on `φ : lp (fun _ : F ↦ ℝ) ⊤`. -/
@[simp]
theorem l1WeightedFun_apply {X : Type*} {F : Set X} (ϑ : F → ℝ)
    (φ : lp (fun _ : F ↦ ℝ) ⊤) :
    l1WeightedFun ϑ φ = ∑' a : F, ϑ a * φ a := rfl

/-- When `ϑ : F → ℝ` is nonnegative and summable, `l1WeightedFun ϑ` is monotone on
$\ell_\infty(F)_+$ (`main.tex` line 501). -/
theorem isMonotoneRadiusFun_l1WeightedFun {X : Type*} {F : Set X} {ϑ : F → ℝ}
    (hϑ_nonneg : ∀ a : F, 0 ≤ ϑ a) (hϑ_sum : Summable ϑ) :
    IsMonotoneRadiusFun (l1WeightedFun ϑ) := by
  intro φ₁ φ₂ _ hle
  have hsum (ψ : lp (fun _ : F ↦ ℝ) ⊤) : Summable (fun a : F ↦ ϑ a * ψ a) :=
    Summable.of_norm_bounded (hϑ_sum.mul_right ‖ψ‖) fun a ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϑ_nonneg a)]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ψ a) (hϑ_nonneg a)
  exact (hsum φ₁).tsum_le_tsum (fun a ↦ mul_le_mul_of_nonneg_left (hle a) (hϑ_nonneg a))
    (hsum φ₂)

/-- When `ϑ : F → ℝ` is nonnegative and summable, `l1WeightedFun ϑ` is continuous on
$\ell_\infty(F)$ (`main.tex` line 501). -/
theorem continuous_l1WeightedFun {X : Type*} {F : Set X} {ϑ : F → ℝ}
    (hϑ_nonneg : ∀ a : F, 0 ≤ ϑ a) (hϑ_sum : Summable ϑ) :
    Continuous (l1WeightedFun ϑ) := by
  let C : ℝ := ∑' a : F, ϑ a
  have hC : 0 ≤ C := tsum_nonneg hϑ_nonneg
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk C hC) fun φ₁ φ₂ ↦ ?_).continuous
  have hsum (ψ : lp (fun _ : F ↦ ℝ) ⊤) : Summable (fun a : F ↦ ϑ a * ψ a) :=
    Summable.of_norm_bounded (hϑ_sum.mul_right ‖ψ‖) fun a ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϑ_nonneg a)]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ψ a) (hϑ_nonneg a)
  rw [Real.dist_eq, NNReal.coe_mk]
  calc |l1WeightedFun ϑ φ₁ - l1WeightedFun ϑ φ₂|
      = |∑' a : F, ϑ a * (φ₁ a - φ₂ a)| := by
          simp only [l1WeightedFun_apply, ← (hsum φ₁).tsum_sub (hsum φ₂), ← mul_sub]
    _ ≤ ∑' a : F, |ϑ a * (φ₁ a - φ₂ a)| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun a : F ↦ ϑ a * (φ₁ a - φ₂ a)) (hsum (φ₁ - φ₂)).norm
    _ ≤ ∑' a : F, ϑ a * dist φ₁ φ₂ := by
        refine (hsum (φ₁ - φ₂)).abs.tsum_le_tsum (fun a ↦ ?_) (hϑ_sum.mul_right _)
        have hterm : |ϑ a * (φ₁ a - φ₂ a)| = ϑ a * ‖(φ₁ - φ₂) a‖ := by
          rw [abs_mul, abs_of_nonneg (hϑ_nonneg a), lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
        rw [hterm, dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (φ₁ - φ₂) a) (hϑ_nonneg a)
    _ = C * dist φ₁ φ₂ := tsum_mul_right

private lemma tsum_eq_iSup_finset_of_nonneg {ι : Type*} {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : Summable g) : (∑' i : ι, g i) = ⨆ s : Finset ι, ∑ i ∈ s, g i := by
  have hbdd : BddAbove (Set.range fun s : Finset ι ↦ ∑ i ∈ s, g i) :=
    ⟨∑' i, g i, by rintro _ ⟨s, rfl⟩; exact hg.sum_le_tsum s (fun i _ ↦ hg0 i)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ciSup_le fun s ↦ hg.sum_le_tsum s (fun i _ ↦ hg0 i))
  obtain ⟨s, hs⟩ := ((tendsto_order.mp hg.hasSum).1 (∑' i, g i - ε) (by linarith)).exists
  have h1 : ∑' i, g i - ε ≤ ⨆ s : Finset ι, ∑ i ∈ s, g i := hs.le.trans (le_ciSup hbdd s)
  linarith

private lemma bddAbove_finset_sum_of_nonneg {ι : Type*} {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : Summable g) : BddAbove (Set.range fun s : Finset ι ↦ ∑ i ∈ s, g i) :=
  ⟨∑' i, g i, by rintro _ ⟨s, rfl⟩; exact hg.sum_le_tsum s (fun i _ ↦ hg0 i)⟩

/-- **Remark 3.3(c), weak topology** (`\label{R2}`, `main.tex` line 501): For `F ∈ ℬ(X)` and
summable nonnegative `ϑ : F → ℝ`, `x ↦ r_ϑ(x, F)` is weakly lower semicontinuous. -/
theorem remark_3_3_c_weak {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {ϑ : F → ℝ}
    (hϑ_nonneg : ∀ a : F, 0 ≤ ϑ a) (hϑ_sum : Summable ϑ) :
    LowerSemicontinuous (fun w : WeakSpace ℝ X ↦
      radiusFun F (l1WeightedFun ϑ) ((toWeakSpace ℝ X).symm w)) := by
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨_, _, hF_bdd⟩
  have hsum_x (x : X) : Summable (fun a : F ↦ ϑ a * distProfile x F a) :=
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hϑ_nonneg a) (distProfile_nonneg x F a))
      (fun a ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans
          (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (distProfile x F) a))
        (hϑ_nonneg a)) (hϑ_sum.mul_right ‖distProfile x F‖)
  have heq :
      (fun w : WeakSpace ℝ X ↦ radiusFun F (l1WeightedFun ϑ) ((toWeakSpace ℝ X).symm w)) =
        fun w ↦ ⨆ s : Finset F, ∑ a ∈ s, ϑ a * ‖(toWeakSpace ℝ X).symm w - a.1‖ := by
    ext w
    rw [radiusFun_def, l1WeightedFun_apply,
      tsum_eq_iSup_finset_of_nonneg (ι := F)
        (fun a ↦ mul_nonneg (hϑ_nonneg a) (distProfile_nonneg _ F a)) (hsum_x _)]
    simp_rw [distProfile_apply hF_bdd]
  rw [heq]
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {w : WeakSpace ℝ X |
    (⨆ s : Finset F, ∑ a ∈ s, ϑ a * ‖(toWeakSpace ℝ X).symm w - a.1‖) ≤ c}
  have hpre : {w : WeakSpace ℝ X |
      (⨆ s : Finset F, ∑ a ∈ s, ϑ a * ‖(toWeakSpace ℝ X).symm w - a.1‖) ≤ c} =
      ⋂ s : Finset F,
        {w : WeakSpace ℝ X | ∑ a ∈ s, ϑ a * ‖(toWeakSpace ℝ X).symm w - a.1‖ ≤ c} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hbdd : BddAbove (Set.range fun s : Finset F ↦
        ∑ a ∈ s, ϑ a * ‖(toWeakSpace ℝ X).symm w - a.1‖) := by
      simpa only [distProfile_apply hF_bdd] using bddAbove_finset_sum_of_nonneg
        (fun a ↦ mul_nonneg (hϑ_nonneg a) (distProfile_nonneg ((toWeakSpace ℝ X).symm w) F a))
        (hsum_x ((toWeakSpace ℝ X).symm w))
    exact ciSup_le_iff hbdd
  rw [hpre]
  refine isClosed_iInter fun s ↦ ?_
  have hlsc_s : LowerSemicontinuous
      (fun w : WeakSpace ℝ X ↦ ∑ a ∈ s, ϑ a * ‖(toWeakSpace ℝ X).symm w - a.1‖) :=
    lowerSemicontinuous_sum fun a _ ↦
      lowerSemicontinuous_const_mul (lowerSemicontinuous_weakSpace_norm_sub a.1) (hϑ_nonneg a)
  exact hlsc_s.isClosed_preimage c

/-- **Remark 3.3(c), weak-$*$ topology** (`\label{R2}`, `main.tex` line 501): For a dual space
`StrongDual ℝ E`, `F ∈ ℬ(E*)`, and summable nonnegative `ϑ : F → ℝ`, `φ ↦ r_ϑ(φ, F)` is
weak-$*$ lower semicontinuous. -/
theorem remark_3_3_c_weakStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set (StrongDual ℝ E)} (hF : F ∈ nonemptyClosedBoundedSubsets (StrongDual ℝ E))
    {ϑ : F → ℝ} (hϑ_nonneg : ∀ a : F, 0 ≤ ϑ a) (hϑ_sum : Summable ϑ) :
    LowerSemicontinuous (fun φ : WeakDual ℝ E ↦
      radiusFun F (l1WeightedFun ϑ) (WeakDual.toStrongDual φ)) := by
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨_, _, hF_bdd⟩
  have hsum_φ (φ : StrongDual ℝ E) : Summable (fun a : F ↦ ϑ a * distProfile φ F a) :=
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hϑ_nonneg a) (distProfile_nonneg φ F a))
      (fun a ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans
          (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (distProfile φ F) a))
        (hϑ_nonneg a)) (hϑ_sum.mul_right ‖distProfile φ F‖)
  have heq :
      (fun φ : WeakDual ℝ E ↦ radiusFun F (l1WeightedFun ϑ) (WeakDual.toStrongDual φ)) =
        fun φ ↦ ⨆ s : Finset F, ∑ a ∈ s, ϑ a * ‖WeakDual.toStrongDual φ - a.1‖ := by
    ext φ
    rw [radiusFun_def, l1WeightedFun_apply,
      tsum_eq_iSup_finset_of_nonneg (ι := F)
        (fun a ↦ mul_nonneg (hϑ_nonneg a) (distProfile_nonneg _ F a)) (hsum_φ _)]
    simp_rw [distProfile_apply hF_bdd]
  rw [heq, lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {φ : WeakDual ℝ E |
    (⨆ s : Finset F, ∑ a ∈ s, ϑ a * ‖WeakDual.toStrongDual φ - a.1‖) ≤ c}
  have hpre : {φ : WeakDual ℝ E |
      (⨆ s : Finset F, ∑ a ∈ s, ϑ a * ‖WeakDual.toStrongDual φ - a.1‖) ≤ c} =
      ⋂ s : Finset F,
        {φ : WeakDual ℝ E | ∑ a ∈ s, ϑ a * ‖WeakDual.toStrongDual φ - a.1‖ ≤ c} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hbdd : BddAbove (Set.range fun s : Finset F ↦
        ∑ a ∈ s, ϑ a * ‖WeakDual.toStrongDual φ - a.1‖) := by
      simpa only [distProfile_apply hF_bdd] using bddAbove_finset_sum_of_nonneg
        (fun a ↦ mul_nonneg (hϑ_nonneg a) (distProfile_nonneg (WeakDual.toStrongDual φ) F a))
        (hsum_φ (WeakDual.toStrongDual φ))
    exact ciSup_le_iff hbdd
  rw [hpre]
  refine isClosed_iInter fun s ↦ ?_
  have hlsc_s : LowerSemicontinuous
      (fun φ : WeakDual ℝ E ↦ ∑ a ∈ s, ϑ a * ‖WeakDual.toStrongDual φ - a.1‖) :=
    lowerSemicontinuous_sum fun a _ ↦
      lowerSemicontinuous_const_mul (lowerSemicontinuous_weakDual_norm_sub a.1) (hϑ_nonneg a)
  exact hlsc_s.isClosed_preimage c

/-! ### Proposition 3.4 (`\label{P1}`) -/

/-- **Proposition 3.4** (`\label{P1}`, `main.tex` lines 505–511): If `Y` is a weak-$*$ closed
subspace of a dual space `StrongDual ℝ E`, `F ∈ ℬ(E*)`, and `f : ℓ_∞(F) → ℝ` is monotone and
coercive with `r_f(·, F)` weak-$*$ lower semicontinuous, then `Cent_Y^f(F) ≠ ∅`. -/
theorem proposition_3_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ (StrongDual ℝ E))
    (hY_wstar : IsClosed (WeakDual.toStrongDual ⁻¹' (Y : Set (StrongDual ℝ E))))
    {F : Set (StrongDual ℝ E)} (hF : F ∈ nonemptyClosedBoundedSubsets (StrongDual ℝ E))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc :
      LowerSemicontinuous (fun φ : WeakDual ℝ E ↦ radiusFun F f (WeakDual.toStrongDual φ))) :
    (restrictedCenters (Y : Set (StrongDual ℝ E)) F f).Nonempty := by
  have hbdd := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Y : Set (StrongDual ℝ E)) hf_mono
  set R : ℝ := restrictedRadius (Y : Set (StrongDual ℝ E)) F f
  have hex_seq (n : ℕ) :
      ∃ y : Y, radiusFun F f (y : StrongDual ℝ E) ≤ R + 1 / (n + 1 : ℝ) := by
    have hlt : restrictedRadius (Y : Set (StrongDual ℝ E)) F f < R + 1 / (n + 1 : ℝ) :=
      lt_add_of_pos_right R (by positivity)
    rw [restrictedRadius_def] at hlt
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ :=
      exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨0, Y.zero_mem⟩) hlt
    exact ⟨⟨y, hy⟩, hy_lt.le⟩
  choose y_seq hy_seq using hex_seq
  obtain ⟨M, hM⟩ := coercive_radiusFun_of_isCoerciveRadiusFun hF hf_coerc (R + 2)
  have hy_bdd : ∀ n : ℕ, ‖(y_seq n : StrongDual ℝ E)‖ ≤ max M 0 := fun n ↦ by
    by_contra hgt
    push Not at hgt
    have h1 := hM (y_seq n : StrongDual ℝ E) ((le_max_left M 0).trans_lt hgt).le
    have h2 : 1 / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [hy_seq n]
  let K : Set (WeakDual ℝ E) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (max M 0)) ∩
      (WeakDual.toStrongDual ⁻¹' (Y : Set (StrongDual ℝ E)))
  have hK_comp : IsCompact K := (WeakDual.isCompact_closedBall 0 (max M 0)).inter_right hY_wstar
  let w_seq : ℕ → WeakDual ℝ E := fun n ↦ WeakDual.toStrongDual.symm (y_seq n : StrongDual ℝ E)
  obtain ⟨w₀, hw₀_K, hw₀_cl⟩ := hK_comp.exists_clusterPt (f := Filter.map w_seq atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
      ⟨by simp [w_seq, Metric.mem_closedBall, dist_zero_right, hy_bdd n],
       by simp [w_seq]⟩)))
  let y₀ : StrongDual ℝ E := WeakDual.toStrongDual w₀
  have hy₀_le : radiusFun F f y₀ ≤ R := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (radiusFun F f y₀ - R) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hw₀_mem : R + ε < radiusFun F f (WeakDual.toStrongDual w₀) := by
      change R + ε < radiusFun F f y₀
      dsimp only [ε]
      linarith
    have hfreq : ∃ᶠ n in atTop, R + ε < radiusFun F f (WeakDual.toStrongDual (w_seq n)) :=
      Filter.frequently_map.mp (hw₀_cl.frequently
        ((hf_lsc.isOpen_preimage (R + ε)).mem_nhds hw₀_mem))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    obtain ⟨n, hlt, hn⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop N)).exists
    have h1 : 1 / (n + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h2 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have h2 : WeakDual.toStrongDual (w_seq n) = (y_seq n : StrongDual ℝ E) := by simp [w_seq]
    rw [h2] at hlt
    linarith [hy_seq n]
  rw [restrictedCenters_def]
  exact ⟨y₀, hw₀_K.2, le_antisymm hy₀_le (restrictedRadius_le_radiusFun hbdd hw₀_K.2)⟩

end WeakStarCenters

end Papers.arxiv_2311_15818
