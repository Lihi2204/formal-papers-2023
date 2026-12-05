/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08239.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Reflexive Weight Functions and Integral Moment Functionals

This module constructs the bivariate moment linear functional
`f ↦ ∬_Ω f(x, y) W(x, y) dx dy` for a weight function `W` with finite moments on a region
`Ω ⊆ ℝ × ℝ`, proves that a reflexive weight function induces a reflexive moment functional, and
establishes positive definiteness whenever `W ≥ 0` on `Ω` and `W > 0` on a nonempty open subset
of `Ω`.

## Main declarations

* `IsSymmetricRegion`, `IsReflexiveWeight`, `HasFiniteMoments`: symmetry of regions, reflexive
  weight functions, and finite-moment integrability.
* `weightMomentFunctional`, `weightMomentFunctional_apply`: integral moment linear functional.
* `weightMomentFunctional_isReflexive`: reflexivity of the integral moment functional for a
  reflexive weight function.
* `weightMomentFunctional_isPosDef_of_open`: positive definiteness of the integral moment
  functional when `W ≥ 0` on `Ω` and `W > 0` on a nonempty open subset `U ⊆ Ω`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Sections 3 and 4:
* Section 3 (lines 531–543, `\eqref{ip}`): `HasFiniteMoments`, `weightMomentFunctional`.
* Section 4 (lines 631–648): `IsSymmetricRegion`, `IsReflexiveWeight`,
  `weightMomentFunctional_isReflexive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators
open MeasureTheory

/-- A region `Ω ⊆ ℝ × ℝ` is symmetric under coordinate swap when `(x, y) ∈ Ω ↔ (y, x) ∈ Ω`. -/
def IsSymmetricRegion (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ Ω ↔ (y, x) ∈ Ω

/-- Definitional expansion of `IsSymmetricRegion`. -/
theorem isSymmetricRegion_def (Ω : Set (ℝ × ℝ)) :
    IsSymmetricRegion Ω ↔ ∀ x y : ℝ, (x, y) ∈ Ω ↔ (y, x) ∈ Ω := by rfl

/-- A weight function `W` on `Ω ⊆ ℝ × ℝ` is reflexive when `Ω` is symmetric and
`W (x, y) = W (y, x)` for all `(x, y) ∈ Ω`. -/
def IsReflexiveWeight (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop :=
  IsSymmetricRegion Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (x, y) = W (y, x)

/-- Definitional expansion of `IsReflexiveWeight`. -/
theorem isReflexiveWeight_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) :
    IsReflexiveWeight Ω W ↔
      IsSymmetricRegion Ω ∧ ∀ x y : ℝ, (x, y) ∈ Ω → W (x, y) = W (y, x) := by rfl

/-- A weight function `W` on `Ω ⊆ ℝ × ℝ` has finite moments when `x^m y^n W(x, y)` is
Lebesgue-integrable on `Ω` for all `m, n : ℕ`. -/
def HasFiniteMoments (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Prop :=
  ∀ m n : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n * W p) Ω volume

/-- Definitional expansion of `HasFiniteMoments`. -/
theorem hasFiniteMoments_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) :
    HasFiniteMoments Ω W ↔
      ∀ m n : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n * W p) Ω volume := by rfl

private theorem integrableOn_finset_sum_local {ι : Type*} (s : Finset ι)
    {Ω : Set (ℝ × ℝ)} {g : ι → ℝ × ℝ → ℝ}
    (hg : ∀ i ∈ s, IntegrableOn (g i) Ω volume) :
    IntegrableOn (fun p ↦ ∑ i ∈ s, g i p) Ω volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have hfun : (fun p ↦ ∑ i ∈ insert a t, g i p) =
        fun p ↦ g a p + ∑ i ∈ t, g i p := by
      ext p
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- If `W` has finite moments on `Ω`, then `f(x, y) * W(x, y)` is integrable on `Ω` for every
bivariate polynomial `f`. -/
theorem HasFiniteMoments.integrableOn_eval_mul {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hW : HasFiniteMoments Ω W) (f : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] f * W p) Ω volume := by
  have heq : (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] f * W p) =
      fun p : ℝ × ℝ ↦
        ∑ s ∈ f.support, f.coeff s • (p.1 ^ (s 0) * p.2 ^ (s 1) * W p) := by
    ext p
    conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv f]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [smul_eq_mul, mul_assoc]
  rw [heq]
  exact integrableOn_finset_sum_local f.support fun s _ ↦ (hW (s 0) (s 1)).smul (f.coeff s)

/-- The moment linear functional `f ↦ ∬_Ω f(x, y) W(x, y) dx dy` associated with a weight
function `W` having finite moments on `Ω`. -/
noncomputable def weightMomentFunctional (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (hW : HasFiniteMoments Ω W) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun f := ∫ p in Ω, MvPolynomial.eval ![p.1, p.2] f * W p
  map_add' f g := by
    have hfun : (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] (f + g) * W p) =
        (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] f * W p) +
        (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] g * W p) := by
      ext p
      simp [add_mul]
    rw [hfun]
    exact integral_add (hW.integrableOn_eval_mul f) (hW.integrableOn_eval_mul g)
  map_smul' c f := by
    have hfun : (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] (c • f) * W p) =
        fun p : ℝ × ℝ ↦ c • (MvPolynomial.eval ![p.1, p.2] f * W p) := by
      ext p
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul, mul_assoc]
    rw [hfun, integral_smul, RingHom.id_apply]

/-- Evaluation of `weightMomentFunctional` at a bivariate polynomial `f`. -/
@[simp]
theorem weightMomentFunctional_apply (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (hW : HasFiniteMoments Ω W) (f : MvPolynomial (Fin 2) ℝ) :
    weightMomentFunctional Ω W hW f = ∫ p in Ω, MvPolynomial.eval ![p.1, p.2] f * W p := by rfl

/-- The moment functional of a reflexive weight function on a measurable region is a reflexive
moment functional. -/
theorem weightMomentFunctional_isReflexive {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W) :
    IsReflexiveFunctional (weightMomentFunctional Ω W hW) := by
  rw [isReflexiveFunctional_def]
  intro m n
  simp only [weightMomentFunctional_apply, eval_monomialBiv]
  have hpre : Prod.swap ⁻¹' Ω = Ω := by
    ext ⟨x, y⟩
    exact (href.1 x y).symm
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hswap := hmp.setIntegral_preimage_emb hemb
    (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n * W p) Ω
  rw [hpre] at hswap
  rw [← hswap]
  refine setIntegral_congr_fun hΩ fun ⟨x, y⟩ hxy ↦ ?_
  simp only [Prod.swap_prod_mk]
  rw [← href.2 x y hxy, mul_comm (y ^ m) (x ^ n)]

private noncomputable def slicePoly (f : MvPolynomial (Fin 2) ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ s ∈ f.support.filter (fun s : Fin 2 →₀ ℕ ↦ s 0 = k),
    Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)

private theorem coeff_slicePoly (f : MvPolynomial (Fin 2) ℝ) (k b : ℕ) :
    (slicePoly f k).coeff b = f.coeff (bivExp k b) := by
  classical
  change (Polynomial.lcoeff ℝ b) (slicePoly f k) = f.coeff (bivExp k b)
  rw [slicePoly, map_sum]
  have hterm : ∀ s : Fin 2 →₀ ℕ,
      (Polynomial.lcoeff ℝ b) (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)) =
        if s 1 = b then f.coeff s else 0 := by
    intro s
    change (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)).coeff b = _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : s 1 = b
    · simp [h1]
    · have h1' : b ≠ s 1 := Ne.symm h1
      simp [h1, h1']
  simp only [hterm]
  by_cases hmem : bivExp k b ∈ f.support
  · rw [Finset.sum_eq_single (bivExp k b)]
    · simp
    · intro s hs hne
      have hs0 : s 0 = k := (Finset.mem_filter.mp hs).2
      split_ifs with hs1
      · exfalso
        apply hne
        rw [← bivExp_eta s, hs0, hs1]
      · rfl
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_filter.mpr ⟨hmem, by simp⟩
  · have hzero : f.coeff (bivExp k b) = 0 := by
      rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs0 : s 0 = k := (Finset.mem_filter.mp hs).2
    split_ifs with hs1
    · rw [← bivExp_eta s, hs0, hs1, hzero]
    · rfl

private theorem eval_eq_eval_slicePoly (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] f =
      (∑ k ∈ Finset.range (f.totalDegree + 1),
        Polynomial.C ((slicePoly f k).eval y) * Polynomial.X ^ k).eval x := by
  classical
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv f]
  rw [map_sum]
  have heval_sum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial ℝ),
      (∑ k ∈ S, g k).eval x = ∑ k ∈ S, (g k).eval x := fun S g ↦
    map_sum (Polynomial.evalRingHom x) g S
  have heval_sum_y : ∀ (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → Polynomial ℝ),
      (∑ s ∈ S, g s).eval y = ∑ s ∈ S, (g s).eval y := fun S g ↦
    map_sum (Polynomial.evalRingHom y) g S
  rw [heval_sum]
  have hpart : f.support = (Finset.range (f.totalDegree + 1)).biUnion
      (fun k ↦ f.support.filter (fun s ↦ s 0 = k)) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hs
      refine ⟨s 0, ?_, hs, rfl⟩
      have hle : s.degree ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
      rw [degree_eq_add_fin_two] at hle
      omega
    · rintro ⟨_, _, hs, _⟩
      exact hs
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      slicePoly, heval_sum_y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 : s 0 = k := (Finset.mem_filter.mp hs).2
    change MvPolynomial.eval ![x, y] (MvPolynomial.C (f.coeff s) * monomialBiv (s 0) (s 1)) =
      (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)).eval y * x ^ k
    simp only [map_mul, MvPolynomial.eval_C, eval_monomialBiv, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hs0]
    ring
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hsi hsj
    exact hij ((Finset.mem_filter.mp hsi).2.symm.trans (Finset.mem_filter.mp hsj).2)

private theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_prod {I J : Set ℝ}
    (hI : I.Infinite) (hJ : J.Infinite) (f : MvPolynomial (Fin 2) ℝ)
    (hf : ∀ x ∈ I, ∀ y ∈ J, MvPolynomial.eval ![x, y] f = 0) : f = 0 := by
  have hslice : ∀ k ∈ Finset.range (f.totalDegree + 1), slicePoly f k = 0 := by
    intro k hk
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hJ.mono fun y hy ↦ ?_
    let P : Polynomial ℝ := ∑ j ∈ Finset.range (f.totalDegree + 1),
      Polynomial.C ((slicePoly f j).eval y) * Polynomial.X ^ j
    have hP0 : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine hI.mono fun x hx ↦ ?_
      change P.eval x = 0
      rw [← eval_eq_eval_slicePoly f x y]
      exact hf x hx y hy
    have hcoeff := congrArg (Polynomial.lcoeff ℝ k) hP0
    rw [map_zero, map_sum] at hcoeff
    have hterm : ∀ j : ℕ,
        (Polynomial.lcoeff ℝ k) (Polynomial.C ((slicePoly f j).eval y) * Polynomial.X ^ j) =
          if j = k then (slicePoly f k).eval y else 0 := by
      intro j
      change (Polynomial.C ((slicePoly f j).eval y) * Polynomial.X ^ j).coeff k = _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp only [hterm, Finset.sum_ite_eq', hk, ↓reduceIte] at hcoeff
    exact hcoeff
  ext s
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hle : s 0 < f.totalDegree + 1
  · rw [← bivExp_eta s, ← coeff_slicePoly, hslice (s 0) (Finset.mem_range.mpr hle),
      Polynomial.coeff_zero]
  · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change f.totalDegree < s.degree
    rw [degree_eq_add_fin_two]
    omega

/-- If `W ≥ 0` on a measurable region `Ω` and `W > 0` on a nonempty open subset `U ⊆ Ω`, then
`weightMomentFunctional Ω W hW` is positive definite. -/
theorem weightMomentFunctional_isPosDef_of_open {Ω U : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hUopen : IsOpen U) (hUne : U.Nonempty) (hUsub : U ⊆ Ω) {W : ℝ × ℝ → ℝ}
    (hW : HasFiniteMoments Ω W) (hWnonneg : ∀ p ∈ Ω, 0 ≤ W p) (hWpos : ∀ p ∈ U, 0 < W p) :
    IsPosDefFunctional (weightMomentFunctional Ω W hW) := by
  rw [isPosDefFunctional_def]
  intro f hf
  rw [weightMomentFunctional_apply]
  have hcont : Continuous fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] f := by
    have hfun : (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] f) =
        fun p : ℝ × ℝ ↦ ∑ s ∈ f.support, f.coeff s * (p.1 ^ (s 0) * p.2 ^ (s 1)) := by
      ext p
      conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp
    rw [hfun]
    fun_prop
  obtain ⟨z, hzU, hfz⟩ : ∃ z ∈ U, MvPolynomial.eval ![z.1, z.2] f ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hUne
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen (x₀, y₀) hxy₀
    let I : Set ℝ := Set.Ioo (x₀ - r / 2) (x₀ + r / 2)
    let J : Set ℝ := Set.Ioo (y₀ - r / 2) (y₀ + r / 2)
    have hprod : I ×ˢ J ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      apply hrball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq]
      constructor <;> rw [abs_lt] <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hf0 : f = 0 := mvPolynomial_eq_zero_of_eval_eq_zero_on_prod
      (Set.Ioo_infinite (by linarith)) (Set.Ioo_infinite (by linarith)) f
      (fun x hx y hy ↦ hall (x, y) (hprod ⟨hx, hy⟩))
    exact hf hf0
  let g : ℝ × ℝ → ℝ := fun p ↦ MvPolynomial.eval ![p.1, p.2] (f * f) * W p
  have hg_int : IntegrableOn g Ω volume := hW.integrableOn_eval_mul (f * f)
  have hg_nonneg : ∀ p ∈ Ω, 0 ≤ g p := by
    intro p hp
    simp only [g, map_mul]
    exact mul_nonneg (mul_self_nonneg _) (hWnonneg p hp)
  let V : Set (ℝ × ℝ) := U ∩ {p | MvPolynomial.eval ![p.1, p.2] f ≠ 0}
  have hVopen : IsOpen V := hUopen.inter (isOpen_ne.preimage hcont)
  have hVne : V.Nonempty := ⟨z, hzU, hfz⟩
  have hVsub : V ⊆ Ω := Set.inter_subset_left.trans hUsub
  have hg_pos_V : ∀ p ∈ V, 0 < g p := by
    rintro p ⟨hpU, hpf⟩
    simp only [g, map_mul]
    exact mul_pos (mul_self_pos.mpr hpf) (hWpos p hpU)
  have hVint : IntegrableOn g V volume := hg_int.mono_set hVsub
  have hV_nonneg_ae : 0 ≤ᵐ[volume.restrict V] g :=
    (ae_restrict_iff' hVopen.measurableSet).mpr (Filter.Eventually.of_forall fun p hp ↦
      le_of_lt (hg_pos_V p hp))
  have hposV : 0 < ∫ p in V, g p := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hV_nonneg_ae hVint]
    have hsub_supp : V ⊆ Function.support g ∩ V := fun p hp ↦ ⟨ne_of_gt (hg_pos_V p hp), hp⟩
    exact lt_of_lt_of_le (hVopen.measure_pos volume hVne) (measure_mono hsub_supp)
  have hΩ_nonneg_ae : 0 ≤ᵐ[volume.restrict Ω] g :=
    (ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall hg_nonneg)
  have hmono : ∫ p in V, g p ≤ ∫ p in Ω, g p :=
    setIntegral_mono_set hg_int hΩ_nonneg_ae hVsub.eventuallySubset
  exact lt_of_lt_of_le hposV hmono

end Papers.arxiv_2310_08239
