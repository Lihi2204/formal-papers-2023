/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04609.SemipermeabilityModels

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Semipermeability Existence Theorems and Constraint Examples (Section 5)

Completion of Section 5 of *A Class of Elliptic
Quasi--Variational--Hemivariational Inequalities with Applications*
(`main.tex`, `arXiv:2309.04609v1`):

1. **Implicit semipermeability constraint multifunction (`semipermConstraintSet`, `\label{defU}` /
   `\label{defUs}`)**: closedness, convexity, nonemptiness (`0 ∈ U(u)`), and Mosco convergence
   (`semipermConstraintSet_setTendstoMosco`) under `(\ref{HYPOTU})`, together with the unilateral
   boundary constraint set `unilateralBoundaryConstraintSet` (`C = {v ∈ V | v ≤ k₂ on Σ₃}`).
2. **Interior semipermeability model (`Problem 4`, `Theorem 3`)**: `IsInteriorSemipermWeakSol` and
   `nonempty_and_isCompact_interiorSemipermWeakSol`.
3. **Concrete constraint example (`Example`, lines 1672–1688)**: `example_r_m_hypotheses`.
4. **Boundary-interior semipermeability model (`Problem 6`, `Theorem 4`)**:
`IsBoundaryInteriorSemipermWeakSol` and
   `nonempty_and_isCompact_boundaryInteriorSemipermWeakSol`.

## Main declarations

* `Papers.arxiv_2309_04609.semipermConstraintSet`,
  `Papers.arxiv_2309_04609.semiSourceFunctional`,
  `Papers.arxiv_2309_04609.unilateralBoundaryConstraintSet`.
* `Papers.arxiv_2309_04609.IsInteriorSemipermWeakSol`,
  `Papers.arxiv_2309_04609.nonempty_and_isCompact_interiorSemipermWeakSol`.
* `Papers.arxiv_2309_04609.example_r_m_hypotheses`.
* `Papers.arxiv_2309_04609.IsBoundaryInteriorSemipermWeakSol`,
  `Papers.arxiv_2309_04609.nonempty_and_isCompact_boundaryInteriorSemipermWeakSol`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 5 (`\label{defU}`,
  `(\ref{HYPOTU})`, `Example`, lines 1404–1408, 1516–1820).

## Formalization Notes

* In `arXiv:2309.04609v1` (`main.tex`, Section 5, proof of
  `Theorem 3`, line 1595), the text states that `A` is strongly monotone with constant `m = m_a`,
  where `m_a > 0` is the growth constant from `(\ref{functiona})(c)`; by `(\ref{functiona})(d)`
  and `(\ref{semi_smallness})`, the strong monotonicity constant is `α_a > 0`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2309_04609

section SemipermeabilityApplications

/-- Implicit semipermeability constraint multifunction `U(u) = {w ∈ C | r(w) ≤ m(M u)}`
(`\label{defU}`, line 1406, and `\label{defUs}`, line 1718). -/
def semipermConstraintSet {V X : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (C : Set V) (r : V → ℝ) (M : V →L[ℝ] X) (m : X → ℝ) (u : V) : Set V :=
  {w ∈ C | r w ≤ m (M u)}

lemma semipermConstraintSet_subset {V X : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    (C : Set V) (r : V → ℝ) (M : V →L[ℝ] X) (m : X → ℝ) (u : V) :
    semipermConstraintSet C r M m u ⊆ C :=
  fun _ hw ↦ hw.1

lemma semipermConstraintSet_nonempty {V X : Type*}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {C : Set V} (hC_zero : (0 : V) ∈ C)
    {r : V → ℝ} (M : V →L[ℝ] X) {m : X → ℝ} {ρ : ℝ}
    (hm_ge : ∀ x : X, ρ ≤ m x) (hr0 : r 0 ≤ ρ) (u : V) :
    (semipermConstraintSet C r M m u).Nonempty :=
  ⟨0, hC_zero, hr0.trans (hm_ge (M u))⟩

lemma semipermConstraintSet_convex {V X : Type*}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {C : Set V} (hC_conv : Convex ℝ C)
    {r : V → ℝ} (hr_pos_hom : ∀ (t : ℝ) (v : V), 0 ≤ t → r (t • v) = t * r v)
    (hr_subadd : ∀ u v : V, r (u + v) ≤ r u + r v)
    (M : V →L[ℝ] X) (m : X → ℝ) (u : V) :
    Convex ℝ (semipermConstraintSet C r M m u) := by
  intro v hv w hw a b ha hb hab
  refine ⟨hC_conv hv.1 hw.1 ha hb hab, ?_⟩
  calc r (a • v + b • w) ≤ r (a • v) + r (b • w) := hr_subadd _ _
    _ = a * r v + b * r w := by rw [hr_pos_hom a v ha, hr_pos_hom b w hb]
    _ ≤ a * m (M u) + b * m (M u) :=
        add_le_add (mul_le_mul_of_nonneg_left hv.2 ha) (mul_le_mul_of_nonneg_left hw.2 hb)
    _ = m (M u) := by linear_combination m (M u) * hab

lemma semipermConstraintSet_isClosed {V X : Type*}
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {C : Set V} (hC_closed : IsClosed C) {r : V → ℝ} (hr_lsc : LowerSemicontinuous r)
    (M : V →L[ℝ] X) (m : X → ℝ) (u : V) :
    IsClosed (semipermConstraintSet C r M m u) :=
  hC_closed.inter (hr_lsc.isClosed_preimage (m (M u)))

lemma semipermConstraintSet_setTendstoMosco
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set V} (hC_zero : (0 : V) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {r : V → ℝ} (hr_pos_hom : ∀ (t : ℝ) (v : V), 0 ≤ t → r (t • v) = t * r v)
    (hr_subadd : ∀ u v : V, r (u + v) ≤ r u + r v) (hr_lsc : LowerSemicontinuous r)
    {M : V →L[ℝ] X} (hM : IsCompactOperator M)
    {m : X → ℝ} (hm_cont : Continuous m) {ρ : ℝ} (hρ : 0 < ρ) (hm_ge : ∀ x : X, ρ ≤ m x)
    {v : ℕ → V} {v₀ : V}
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ V (v n)) atTop (𝓝 (toWeakSpace ℝ V v₀))) :
    Variational.SetTendstoMosco (fun n ↦ semipermConstraintSet C r M m (v n))
      (semipermConstraintSet C r M m v₀) := by
  have hm_lim : Tendsto (fun n ↦ m (M (v n))) atTop (𝓝 (m (M v₀))) :=
    (hm_cont.tendsto (M v₀)).comp (tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hM hv_weak)
  have hm0_pos : 0 < m (M v₀) := hρ.trans_le (hm_ge (M v₀))
  have hr_conv : ConvexOn ℝ Set.univ r := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    calc r (a • x + b • y) ≤ r (a • x) + r (b • y) := hr_subadd _ _
      _ = a * r x + b * r y := by rw [hr_pos_hom a x ha, hr_pos_hom b y hb]
  refine Variational.setTendstoMosco_iff.2 ⟨fun φ hφ u_seq u₀ hu_mem hu_weak ↦ ?_, fun u hu ↦ ?_⟩
  · refine ⟨(Variational.setTendstoMosco_const hC_closed hC_conv).mem_of_tendsto_toWeakSpace
      hφ (fun k ↦ (hu_mem k).1) hu_weak, ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in atTop, m (M (v (φ k))) ≤ m (M v₀) + ε :=
      (hm_lim.comp hφ.tendsto_atTop).eventually
        (Iic_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let Sε : Set V := {w : V | r w ≤ m (M v₀) + ε}
    have hSε_closed : IsClosed Sε := hr_lsc.isClosed_preimage (m (M v₀) + ε)
    have hSε_conv : Convex ℝ Sε := by
      simpa [Sε] using hr_conv.convex_le (m (M v₀) + ε)
    have hmem_shift : ∀ k : ℕ, u_seq (k + N) ∈ Sε := fun k ↦
      (hu_mem (k + N)).2.trans (hN (k + N) (Nat.le_add_left N k))
    have hφ_shift : StrictMono (fun k ↦ φ (k + N)) :=
      hφ.comp (strictMono_nat_of_lt_succ fun k ↦ Nat.add_lt_add_right (Nat.lt_succ_self k) N)
    exact (Variational.setTendstoMosco_const hSε_closed hSε_conv).mem_of_tendsto_toWeakSpace
      hφ_shift hmem_shift (hu_weak.comp (tendsto_add_atTop_nat N))
  · let t : ℕ → ℝ := fun n ↦ min 1 (m (M (v n)) / m (M v₀))
    have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := fun n ↦
      le_min zero_le_one (div_nonneg (hρ.le.trans (hm_ge (M (v n)))) hm0_pos.le)
    have ht_le_one : ∀ n : ℕ, t n ≤ 1 := fun _ ↦ min_le_left _ _
    refine ⟨fun n ↦ t n • u, fun n ↦ ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hcomb := hC_conv hC_zero hu.1 (sub_nonneg.2 (ht_le_one n)) (ht_nonneg n)
          (sub_add_cancel 1 (t n))
        simpa using hcomb
      · rw [hr_pos_hom (t n) u (ht_nonneg n)]
        have hr_le : r u ≤ m (M v₀) := hu.2
        have hmul1 : t n * r u ≤ t n * m (M v₀) :=
          mul_le_mul_of_nonneg_left hr_le (ht_nonneg n)
        have hmul2 : t n * m (M v₀) ≤ (m (M (v n)) / m (M v₀)) * m (M v₀) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hm0_pos.le
        rw [div_mul_cancel₀ _ hm0_pos.ne'] at hmul2
        exact hmul1.trans hmul2
    · have ht_lim : Tendsto t atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n ↦ m (M (v n)) / m (M v₀)) atTop (𝓝 1) := by
          simpa [div_self hm0_pos.ne'] using hm_lim.div_const (m (M v₀))
        simpa [t, min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
      simpa using ht_lim.smul (tendsto_const_nhds (x := u))

variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
  {hΓ₁ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}

/-- Linear source functional `f ∈ V^*` induced by `g₁ ∈ L²(Ω)`: `⟨f, v⟩ = ∫_Ω g₁ v dx`
(`(\ref{HYPOTU})`, line 1526). -/
def semiSourceFunctional
    (g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  (innerSL ℝ g₁).comp semiInclL

theorem semiSourceFunctional_apply
    (g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :
    semiSourceFunctional g₁ v =
      ∫ x, g₁ x * semiInclL v x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  change ⟪g₁, semiInclL v⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Unilateral boundary constraint set `C = {v ∈ V | v ≤ k₂ a.e. on Σ₃}` (`line 1722`). -/
def unilateralBoundaryConstraintSet
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) (k₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  {v | ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
    semiTraceL v x ≤ k₂ x}

lemma zero_mem_unilateralBoundaryConstraintSet
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) {k₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₂_nonneg :
      0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃]
        k₂) :
    (0 : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) ∈ unilateralBoundaryConstraintSet S₃ k₂ := by
  have htr0 : (semiTraceL (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁) 0 :
      Lp ℝ 2 _) = 0 := map_zero _
  filter_upwards [hk₂_nonneg, ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 _)] with x hx0 hxz
  rw [htr0, hxz, Pi.zero_apply]
  exact hx0

lemma convex_unilateralBoundaryConstraintSet
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) (k₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ
      (unilateralBoundaryConstraintSet (hd := hd) (hΩ := hΩ) (hconn := hconn)
        (Γ₁ := Γ₁) (hΓ₁ := hΓ₁) S₃ k₂) := by
  intro u hu v hv a b ha hb hab
  have hlin : semiTraceL (a • u + b • v) = a • semiTraceL u + b • semiTraceL v := by
    rw [map_add, map_smul, map_smul]
  filter_upwards [hu, hv, ae_restrict_of_ae (Lp.coeFn_add (a • semiTraceL u) (b • semiTraceL v)),
    ae_restrict_of_ae (Lp.coeFn_smul a (semiTraceL u)),
    ae_restrict_of_ae (Lp.coeFn_smul b (semiTraceL v))] with x hxu hxv hx1 hx2 hx3
  rw [hlin, hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, Pi.smul_apply, smul_eq_mul]
  calc a * semiTraceL u x + b * semiTraceL v x
      ≤ a * k₂ x + b * k₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hxv hb)
    _ = k₂ x := by linear_combination k₂ x * hab

lemma isClosed_unilateralBoundaryConstraintSet
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) (k₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClosed
      (unilateralBoundaryConstraintSet (hd := hd) (hΩ := hΩ) (hconn := hconn)
        (Γ₁ := Γ₁) (hΓ₁ := hΓ₁) S₃ k₂) := by
  refine IsSeqClosed.isClosed fun u u₀ hu hu_lim ↦ ?_
  have htr_lim : Tendsto (fun n ↦ semiTraceL (u n)) atTop (𝓝 (semiTraceL u₀)) :=
    (semiTraceL.continuous.tendsto u₀).comp hu_lim
  obtain ⟨φ, _, _, hae⟩ := exists_subseq_ae_tendsto_and_dominated_L2 htr_lim
  have hall : ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ k : ℕ, semiTraceL (u (φ k)) x ≤ k₂ x :=
    ae_all_iff.2 fun k ↦ hu (φ k)
  filter_upwards [hall, ae_restrict_of_ae hae] with x hxk hxlim
  exact le_of_tendsto_of_tendsto hxlim.2 tendsto_const_nhds (Eventually.of_forall hxk)

private theorem nonempty_and_isCompact_semiperm_weakSol
    {α_X : Type*} [MeasurableSpace α_X] (μ_X : Measure α_X) [IsFiniteMeasure μ_X]
    (Γ_h : Set α_X)
    {C : Set (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁)}
    (hC_zero : (0 : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) ∈ C)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ →
      StrongDual ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁)}
    (hA : Variational.IsPseudomonotoneDualOp A)
    {α_a : ℝ} (hα_a : 0 < α_a) (hsm : Variational.IsStronglyMonotoneDualOp α_a A)
    {M : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ →L[ℝ] Lp ℝ 2 μ_X}
    (hM : IsCompactOperator M)
    {φ : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {h : α_X → ℝ → ℝ}
    (hh_meas : ∀ r : ℝ, Measurable (fun x ↦ h x r))
    (hh_lip : ∀ᵐ x ∂(μ_X.restrict Γ_h), LocallyLipschitz (h x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh_growth : ∀ᵐ x ∂(μ_X.restrict Γ_h), ∀ (r : ℝ) (ζ : StrongDual ℝ ℝ),
      ζ ∈ TauCeti.clarkeSubdiff (h x) r → ‖ζ‖ ≤ c₀ + c₁ * |r|)
    {e_bar : α_X → ℝ} (he_mem : MemLp e_bar 2 μ_X)
    (he_int : Integrable (fun x ↦ h x (e_bar x)) (μ_X.restrict Γ_h))
    {r : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ}
    (hr_pos_hom : ∀ (t : ℝ) (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁),
      0 ≤ t → r (t • v) = t * r v)
    (hr_subadd : ∀ u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁, r (u + v) ≤ r u + r v)
    (hr_lsc : LowerSemicontinuous r)
    {m : Lp ℝ 2 μ_X → ℝ} (hm_cont : Continuous m)
    {ρ : ℝ} (hρ : 0 < ρ) (hm_ge : ∀ w : Lp ℝ 2 μ_X, ρ ≤ m w) (hr0 : r 0 ≤ ρ)
    (f : StrongDual ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁))
    (hsmall : (c₁ * Real.sqrt 2) * ‖M‖ ^ 2 < α_a) :
    let U := semipermConstraintSet C r M m
    let S : Set (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
      {u | u ∈ U u ∧ ∀ z ∈ U u,
        0 ≤ A u (z - u) + (φ z - φ u) +
          (∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (M z x - M u x) ∂(μ_X.restrict Γ_h)) -
          f (z - u)}
    S.Nonempty ∧ IsCompact S := by
  intro U S
  let V := SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁
  let ν := μ_X.restrict Γ_h
  have hV_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ V) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hX_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 μ_X)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hK_mosco : ∀ {v : ℕ → V} {v₀ : V}, (∀ n, v n ∈ C) → v₀ ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ V (v n)) atTop (𝓝 (toWeakSpace ℝ V v₀)) →
        Variational.SetTendstoMosco (fun n ↦ U (v n)) (U v₀) :=
    fun _ _ hv_weak ↦ semipermConstraintSet_setTendstoMosco hC_zero hC_closed hC_conv
      hr_pos_hom hr_subadd hr_lsc hM hm_cont hρ hm_ge hv_weak
  obtain ⟨u_abs, hu_abs⟩ := exists_isQVHVISol_of_isCompact_closure hV_refl hX_refl
    ⟨0, hC_zero⟩ hC_closed hC_conv hA hsm hM hφ_conv hφ_cont.lowerSemicontinuous
    (locallyLipschitz_clarkeIntegralFunctional μ_X Γ_h hh_meas hh_lip hc₀ hc₁ hh_growth
      he_mem he_int)
    (by positivity) (by positivity)
    (fun w ζ hζ ↦ norm_le_of_mem_clarkeSubdiff_clarkeIntegralFunctional μ_X Γ_h hh_meas hh_lip
      hc₀ hc₁ hh_growth he_mem he_int hζ)
    (fun u _ ↦ semipermConstraintSet_subset C r M m u)
    (fun u _ ↦ semipermConstraintSet_nonempty hC_zero M hm_ge hr0 u)
    (fun u _ ↦ semipermConstraintSet_isClosed hC_closed hr_lsc M m u)
    (fun u _ ↦ semipermConstraintSet_convex hC_conv hr_pos_hom hr_subadd M m u)
    hK_mosco (Q := ({0} : Set V))
    (by rw [(isClosed_singleton (x := (0 : V))).closure_eq]; exact isCompact_singleton)
    (fun u _ ↦ ⟨0, ⟨hC_zero, hr0.trans (hm_ge (M u))⟩, mem_singleton 0⟩)
    f hsmall
  have hS_ne : S.Nonempty := by
    refine ⟨u_abs, hu_abs.2.1, fun z hz ↦ ?_⟩
    have hvi := hu_abs.2.2 z hz
    simp only [sub_apply] at hvi
    have hdir := clarkeDirDeriv_clarkeIntegralFunctional_le μ_X Γ_h hh_meas hh_lip hc₀ hc₁
      hh_growth he_mem he_int (M u_abs) (M z - M u_abs)
    have hcongr : ∫ x, TauCeti.clarkeDirDeriv (h x) (M u_abs x) ((M z - M u_abs) x) ∂ν =
        ∫ x, TauCeti.clarkeDirDeriv (h x) (M u_abs x) (M z x - M u_abs x) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (M z) (M u_abs))] with x hx
      rw [hx, Pi.sub_apply]
    linarith
  have hint_bound : ∀ u v : V,
      ∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (M v x) ∂ν ≤
        (c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖) * ‖v‖ +
          (c₁ * ‖M‖ ^ 2) * ‖u‖ * ‖v‖ := fun u v ↦ by
    have hm1 : MemLp (fun x ↦ c₀ + c₁ * |M u x|) 2 ν :=
      (memLp_const c₀).add ((Lp.memLp (M u) |>.restrict Γ_h).norm.const_mul c₁)
    have hm2 : MemLp (fun x ↦ |M v x|) 2 ν := (Lp.memLp (M v) |>.restrict Γ_h).norm
    have hint_dir := integrable_clarkeDirDeriv_comp μ_X Γ_h hh_meas hh_lip hc₀ hc₁ hh_growth
      (M u) (M v)
    have hnorm_le : ∀ w : Lp ℝ 2 μ_X,
        ‖(Lp.memLp w |>.restrict Γ_h).norm.toLp (fun x ↦ |w x|)‖ ≤ ‖w‖ := fun w ↦ by
      have hm_w : MemLp (fun x ↦ |w x|) 2 ν := (Lp.memLp w |>.restrict Γ_h).norm
      refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      have h1 : ∫ x, ⟪hm_w.toLp (fun y ↦ |w y|) x,
          hm_w.toLp (fun y ↦ |w y|) x⟫_ℝ ∂ν = ∫ x, w x ^ 2 ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hm_w.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
      have h2 : ∫ x, ⟪w x, w x⟫_ℝ ∂μ_X = ∫ x, w x ^ 2 ∂μ_X := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
      rw [h1, h2]
      exact setIntegral_le_integral (Lp.memLp w).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hnorm_m1 : ‖hm1.toLp (fun x ↦ c₀ + c₁ * |M u x|)‖ ≤
        c₀ * Real.sqrt (ν.real Set.univ) + c₁ * ‖M u‖ := by
      have hm_u : MemLp (fun x ↦ |M u x|) 2 ν := (Lp.memLp (M u) |>.restrict Γ_h).norm
      have heq_lp : hm1.toLp (fun x ↦ c₀ + c₁ * |M u x|) =
          (memLp_const c₀).toLp (fun _ ↦ c₀) +
            c₁ • hm_u.toLp (fun x ↦ |M u x|) := by
        ext
        filter_upwards [hm1.coeFn_toLp, (memLp_const c₀).coeFn_toLp,
          Lp.coeFn_add ((memLp_const c₀).toLp (fun _ ↦ c₀)) (c₁ • hm_u.toLp (fun x ↦ |M u x|)),
          Lp.coeFn_smul c₁ (hm_u.toLp (fun x ↦ |M u x|)),
          hm_u.coeFn_toLp] with y hy1 hy2 hy3 hy4 hy5
        rw [hy1, hy3, Pi.add_apply, hy2, hy4, Pi.smul_apply, smul_eq_mul, hy5]
      rw [heq_lp]
      calc ‖(memLp_const c₀).toLp (fun _ ↦ c₀) +
              c₁ • hm_u.toLp (fun x ↦ |M u x|)‖
          ≤ ‖(memLp_const c₀).toLp (fun _ ↦ c₀)‖ +
              ‖c₁ • hm_u.toLp (fun x ↦ |M u x|)‖ :=
            norm_add_le _ _
        _ ≤ c₀ * Real.sqrt (ν.real Set.univ) + c₁ * ‖M u‖ := by
            rw [norm_toLp_const_L2, abs_of_nonneg hc₀, norm_smul, Real.norm_of_nonneg hc₁]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnorm_le (M u)) hc₁)
    calc ∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (M v x) ∂ν
        ≤ ∫ x, (c₀ + c₁ * |M u x|) * |M v x| ∂ν := by
          refine integral_mono_ae hint_dir (hm1.integrable_mul hm2) ?_
          filter_upwards [hh_lip, hh_growth] with x hxl hxg
          exact (abs_le.1 (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg
            (M u x) (M v x))).2
      _ ≤ |∫ x, (c₀ + c₁ * |M u x|) * |M v x| ∂ν| := le_abs_self _
      _ ≤ ‖hm1.toLp (fun x ↦ c₀ + c₁ * |M u x|)‖ * ‖hm2.toLp (fun x ↦ |M v x|)‖ :=
          abs_integral_mul_le_L2 hm1 hm2
      _ ≤ (c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (‖M‖ * ‖u‖)) * (‖M‖ * ‖v‖) := by
          refine mul_le_mul ?_ ((hnorm_le (M v)).trans (M.le_opNorm v)) (norm_nonneg _)
            (by positivity)
          exact hnorm_m1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (M.le_opNorm u) hc₁))
      _ = (c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖) * ‖v‖ +
            (c₁ * ‖M‖ ^ 2) * ‖u‖ * ‖v‖ := by ring
  obtain ⟨l_φ, b_φ, hl_φ⟩ :=
    Variational.exists_affine_minorant_of_convexOn_univ hφ_conv hφ_cont.lowerSemicontinuous
  have hc₁_lt : c₁ * ‖M‖ ^ 2 < α_a := by
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have hle : c₁ * ‖M‖ ^ 2 ≤ (c₁ * Real.sqrt 2) * ‖M‖ ^ 2 := by
      calc c₁ * ‖M‖ ^ 2 = (c₁ * 1) * ‖M‖ ^ 2 := by ring
        _ ≤ (c₁ * Real.sqrt 2) * ‖M‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2 hc₁) (sq_nonneg _)
    exact hle.trans_lt hsmall
  let R_apriori : ℝ :=
    (‖A 0‖ + ‖f‖ + ‖l_φ‖ + c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖ + |φ 0 - b_φ|) /
      (α_a - c₁ * ‖M‖ ^ 2) + 1
  have hS_bdd : ∀ u ∈ S, ‖u‖ ≤ R_apriori := fun u huS ↦ by
    have h0U : (0 : V) ∈ U u := ⟨hC_zero, hr0.trans (hm_ge (M u))⟩
    have htest := huS.2 0 h0U
    simp only [zero_sub, map_neg] at htest
    have hsm_u : α_a * ‖u‖ ^ 2 ≤ A u u - A 0 u := by
      have h := Variational.isStronglyMonotoneDualOp_iff.1 hsm u 0
      simpa using h
    have hAu : -(A u u) ≤ -α_a * ‖u‖ ^ 2 + ‖A 0‖ * ‖u‖ := by
      have h1 : -(A 0 u) ≤ ‖A 0‖ * ‖u‖ :=
        (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using (A 0).le_opNorm u)
      linarith [show -α_a * ‖u‖ ^ 2 = -(α_a * ‖u‖ ^ 2) by ring]
    have hφu : φ 0 - φ u ≤ ‖l_φ‖ * ‖u‖ + |φ 0 - b_φ| := by
      have h1 := hl_φ u
      have h2 : -(l_φ u) ≤ ‖l_φ‖ * ‖u‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs, map_neg] using l_φ.le_opNorm (-u))
      linarith [le_abs_self (φ 0 - b_φ)]
    have hfu : -(-(f u)) ≤ ‖f‖ * ‖u‖ := by
      rw [neg_neg]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.le_opNorm u)
    have hju : ∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (-M u x) ∂ν ≤
        (c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖) * ‖u‖ + (c₁ * ‖M‖ ^ 2) * ‖u‖ ^ 2 := by
      have h1 : ∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (-M u x) ∂ν =
          ∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (M (-u) x) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (M u))] with x hx
        rw [map_neg, hx, Pi.neg_apply]
      rw [h1]
      have hb := hint_bound u (-u)
      rw [norm_neg] at hb
      linarith [show (c₁ * ‖M‖ ^ 2) * ‖u‖ * ‖u‖ = (c₁ * ‖M‖ ^ 2) * ‖u‖ ^ 2 by ring]
    have htest' : 0 ≤ -(A u) u + (φ 0 - φ u) +
        (∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (-M u x) ∂ν) - -f u := by
      have heq : ∫ x in Γ_h, TauCeti.clarkeDirDeriv (h x) (M u x) (M 0 x - M u x) ∂μ_X =
          ∫ x, TauCeti.clarkeDirDeriv (h x) (M u x) (-M u x) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 μ_X)] with x hx
        rw [map_zero, hx, Pi.zero_apply, zero_sub]
      rwa [heq] at htest
    have hquad : (α_a - c₁ * ‖M‖ ^ 2) * ‖u‖ ^ 2 ≤
        (‖A 0‖ + ‖f‖ + ‖l_φ‖ + c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖ + |φ 0 - b_φ|) *
          (‖u‖ + 1) := by
      have hnonneg : 0 ≤ (‖A 0‖ + ‖f‖ + ‖l_φ‖ + c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖) * 1 := by
        positivity
      have hnonneg2 : 0 ≤ |φ 0 - b_φ| * ‖u‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      nlinarith
    by_contra hgt
    push Not at hgt
    have hu1 : 1 < ‖u‖ := by
      have : 0 ≤ (‖A 0‖ + ‖f‖ + ‖l_φ‖ + c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖ + |φ 0 - b_φ|) /
          (α_a - c₁ * ‖M‖ ^ 2) := by positivity
      linarith [show R_apriori < ‖u‖ from hgt]
    have hdiv : (‖A 0‖ + ‖f‖ + ‖l_φ‖ + c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖ + |φ 0 - b_φ|) /
        (α_a - c₁ * ‖M‖ ^ 2) < ‖u‖ - 1 := by linarith [show R_apriori < ‖u‖ from hgt]
    have hmul : ‖A 0‖ + ‖f‖ + ‖l_φ‖ + c₀ * Real.sqrt (ν.real Set.univ) * ‖M‖ + |φ 0 - b_φ| <
        (‖u‖ - 1) * (α_a - c₁ * ‖M‖ ^ 2) := (div_lt_iff₀ (sub_pos.2 hc₁_lt)).1 hdiv
    nlinarith [sq_nonneg (‖u‖ - 1)]
  rw [isCompact_iff_isSeqCompact]
  refine ⟨hS_ne, ?_⟩
  intro u huS
  have hball_wseq : IsSeqCompact
      (toWeakSpace ℝ V '' Metric.closedBall (0 : V) R_apriori) :=
    (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact (𝕜 := ℝ)).1
      (TauCeti.isCompact_toWeakSpace_closedBall hV_refl 0 R_apriori)
  obtain ⟨wu₀, ⟨u₀, _, rfl⟩, φs, hφs, hu_weak⟩ :=
    hball_wseq fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hS_bdd (u n) (huS n)))
  have huC : ∀ k : ℕ, u (φs k) ∈ C := fun k ↦ (huS (φs k)).1.1
  have hu₀C : u₀ ∈ C :=
    (Variational.setTendstoMosco_const hC_closed hC_conv).mem_of_tendsto_toWeakSpace
      strictMono_id huC hu_weak
  have hMosco : Variational.SetTendstoMosco (fun k ↦ U (u (φs k))) (U u₀) :=
    hK_mosco huC hu₀C hu_weak
  have hu₀U : u₀ ∈ U u₀ :=
    hMosco.mem_of_tendsto_toWeakSpace strictMono_id (fun k ↦ (huS (φs k)).1) hu_weak
  obtain ⟨w_seq, hw_mem, hw_lim⟩ := hMosco.exists_tendsto hu₀U
  have hMu_lim : Tendsto (fun k ↦ M (u (φs k))) atTop (𝓝 (M u₀)) :=
    tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hM hu_weak
  have hMw_lim : Tendsto (fun k ↦ M (w_seq k)) atTop (𝓝 (M u₀)) :=
    (M.continuous.tendsto u₀).comp hw_lim
  have hAu_bdd : IsBounded (range fun k ↦ A (u (φs k))) := by
    have hsub_bdd : IsBounded (range fun k ↦ u (φs k)) :=
      isBounded_iff_forall_norm_le.2 ⟨R_apriori, by rintro _ ⟨k, rfl⟩; exact hS_bdd _ (huS _)⟩
    exact ((Variational.isBoundedDualOp_iff.1 hA.isBoundedDualOp) hsub_bdd).subset
      (by rintro _ ⟨k, rfl⟩; exact mem_image_of_mem A (mem_range_self k))
  obtain ⟨MA, hMA⟩ := isBounded_iff_forall_norm_le.1 hAu_bdd
  have hAw_zero : Tendsto (fun k ↦ A (u (φs k)) (w_seq k - u₀)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ((A (u (φs k))).le_opNorm (w_seq k - u₀)).trans
      (mul_le_mul_of_nonneg_right ((hMA _ (mem_range_self k)).trans (le_max_left MA 0))
        (norm_nonneg _))) ?_
    simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1
      (by simpa only [sub_self] using hw_lim.sub_const u₀)).const_mul (max MA 0)
  have hφ_wlsc : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, φ u₀ - ε ≤ φ (u (φs k)) := fun ε hε ↦ by
    by_contra hnot
    obtain ⟨ψ, hψ, hlt⟩ := extraction_of_frequently_atTop
      ((Filter.not_eventually.1 hnot).mono fun _ h ↦ not_le.1 h)
    have hmem : ∀ m : ℕ, u (φs (ψ m)) ∈ {x : V | φ x ≤ φ u₀ - ε} := fun m ↦ (hlt m).le
    have hconv_le : Convex ℝ {x : V | φ x ≤ φ u₀ - ε} := by
      simpa using hφ_conv.convex_le (φ u₀ - ε)
    have hle : φ u₀ ≤ φ u₀ - ε :=
      (Variational.setTendstoMosco_const (hφ_cont.lowerSemicontinuous.isClosed_preimage _)
        hconv_le).mem_of_tendsto_toWeakSpace strictMono_id hmem
        (hu_weak.comp hψ.tendsto_atTop)
    linarith
  have hju_zero : Tendsto (fun k ↦
      ∫ x, TauCeti.clarkeDirDeriv (h x) (M (u (φs k)) x) (M (w_seq k) x - M (u (φs k)) x) ∂ν)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun k ↦
        (c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (‖M‖ * R_apriori)) *
          ‖M (w_seq k) - M (u (φs k))‖)
      (fun k ↦ ?_) ?_
    · have habs : |∫ x, TauCeti.clarkeDirDeriv (h x) (M (u (φs k)) x)
          (M (w_seq k) x - M (u (φs k)) x) ∂ν| ≤
          ∫ x, |TauCeti.clarkeDirDeriv (h x) (M (u (φs k)) x)
            (M (w_seq k) x - M (u (φs k)) x)| ∂ν := abs_integral_le_integral_abs
      have hm1 : MemLp (fun x ↦ c₀ + c₁ * |M (u (φs k)) x|) 2 ν :=
        (memLp_const c₀).add ((Lp.memLp (M (u (φs k))) |>.restrict Γ_h).norm.const_mul c₁)
      have hm2 : MemLp (fun x ↦ |M (w_seq k) x - M (u (φs k)) x|) 2 ν := by
        refine ((Lp.memLp (M (w_seq k) - M (u (φs k))) |>.restrict Γ_h).norm).ae_eq ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (M (w_seq k)) (M (u (φs k))))] with x hx
        rw [hx, Real.norm_eq_abs]
        rfl
      have hint_abs : Integrable (fun x ↦
          |TauCeti.clarkeDirDeriv (h x) (M (u (φs k)) x) (M (w_seq k) x - M (u (φs k)) x)|) ν := by
        refine (hm1.integrable_mul hm2).mono' ?_ ?_
        · have hint_d := integrable_clarkeDirDeriv_comp μ_X Γ_h hh_meas hh_lip hc₀ hc₁ hh_growth
            (M (u (φs k))) (M (w_seq k) - M (u (φs k)))
          refine hint_d.aestronglyMeasurable.norm.congr ?_
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (M (w_seq k)) (M (u (φs k))))] with x hx
          rw [hx]
          rfl
        · filter_upwards [hh_lip, hh_growth] with x hxl hxg
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg _ _
      rw [Real.norm_eq_abs]
      calc |∫ x, TauCeti.clarkeDirDeriv (h x) (M (u (φs k)) x)
              (M (w_seq k) x - M (u (φs k)) x) ∂ν|
          ≤ ∫ x, (c₀ + c₁ * |M (u (φs k)) x|) * |M (w_seq k) x - M (u (φs k)) x| ∂ν := by
            refine habs.trans (integral_mono_ae hint_abs (hm1.integrable_mul hm2) ?_)
            filter_upwards [hh_lip, hh_growth] with x hxl hxg
            exact abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg _ _
        _ ≤ |∫ x, (c₀ + c₁ * |M (u (φs k)) x|) * |M (w_seq k) x - M (u (φs k)) x| ∂ν| :=
            le_abs_self _
        _ ≤ ‖hm1.toLp _‖ * ‖hm2.toLp _‖ := abs_integral_mul_le_L2 hm1 hm2
        _ ≤ (c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (‖M‖ * R_apriori)) *
              ‖M (w_seq k) - M (u (φs k))‖ := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · let g_lp := (Lp.memLp (M (u (φs k))) |>.restrict Γ_h).norm.toLp _
              have heq : hm1.toLp (fun x ↦ c₀ + c₁ * |M (u (φs k)) x|) =
                  (memLp_const c₀).toLp (fun _ ↦ c₀) + c₁ • g_lp := by
                ext
                filter_upwards [hm1.coeFn_toLp, (memLp_const c₀).coeFn_toLp,
                  Lp.coeFn_add ((memLp_const c₀).toLp (fun _ ↦ c₀)) (c₁ • g_lp),
                  Lp.coeFn_smul c₁ g_lp,
                  (Lp.memLp (M (u (φs k))) |>.restrict Γ_h).norm.coeFn_toLp] with
                  y hy1 hy2 hy3 hy4 hy5
                rw [hy1, hy3, Pi.add_apply, hy2, hy4, Pi.smul_apply, smul_eq_mul, hy5,
                  Real.norm_eq_abs]
              rw [heq]
              calc ‖(memLp_const c₀).toLp (fun _ ↦ c₀) + c₁ • g_lp‖
                  ≤ ‖(memLp_const c₀).toLp (fun _ ↦ c₀)‖ + ‖c₁ • g_lp‖ :=
                    norm_add_le _ _
                _ ≤ c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (‖M‖ * R_apriori) := by
                    rw [norm_toLp_const_L2, abs_of_nonneg hc₀, norm_smul, Real.norm_of_nonneg hc₁]
                    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc₁)
                    have hle_Mu :
                        ‖(Lp.memLp (M (u (φs k))) |>.restrict Γ_h).norm.toLp
                          (fun x ↦ |M (u (φs k)) x|)‖ ≤ ‖M (u (φs k))‖ := by
                      have hm_u : MemLp (fun x ↦ |M (u (φs k)) x|) 2 ν :=
                        (Lp.memLp (M (u (φs k))) |>.restrict Γ_h).norm
                      refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
                      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                        L2.inner_def, L2.inner_def]
                      have h1 : ∫ x, ⟪hm_u.toLp (fun y ↦ |M (u (φs k)) y|) x,
                          hm_u.toLp (fun y ↦ |M (u (φs k)) y|) x⟫_ℝ ∂ν =
                          ∫ x, M (u (φs k)) x ^ 2 ∂ν := by
                        refine integral_congr_ae ?_
                        filter_upwards [hm_u.coeFn_toLp] with x hx
                        rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
                      have h2 : ∫ x, ⟪M (u (φs k)) x, M (u (φs k)) x⟫_ℝ ∂μ_X =
                          ∫ x, M (u (φs k)) x ^ 2 ∂μ_X :=
                        integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
                      rw [h1, h2]
                      exact setIntegral_le_integral (Lp.memLp _).integrable_sq
                        (Eventually.of_forall fun _ ↦ sq_nonneg _)
                    exact hle_Mu.trans ((M.le_opNorm _).trans
                      (mul_le_mul_of_nonneg_left (hS_bdd _ (huS _)) (norm_nonneg M)))
            · refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                L2.inner_def, L2.inner_def]
              have h1 : ∫ x, ⟪hm2.toLp (fun y ↦ |M (w_seq k) y - M (u (φs k)) y|) x,
                  hm2.toLp (fun y ↦ |M (w_seq k) y - M (u (φs k)) y|) x⟫_ℝ ∂ν =
                  ∫ x, (M (w_seq k) - M (u (φs k))) x ^ 2 ∂ν := by
                refine integral_congr_ae ?_
                filter_upwards [hm2.coeFn_toLp,
                  ae_restrict_of_ae (Lp.coeFn_sub (M (w_seq k)) (M (u (φs k))))] with x hx1 hx2
                rw [hx1, hx2, Pi.sub_apply, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
              have h2 : ∫ x, ⟪(M (w_seq k) - M (u (φs k))) x,
                  (M (w_seq k) - M (u (φs k))) x⟫_ℝ ∂μ_X =
                  ∫ x, (M (w_seq k) - M (u (φs k))) x ^ 2 ∂μ_X :=
                integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
              rw [h1, h2]
              exact setIntegral_le_integral (Lp.memLp _).integrable_sq
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
    · simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1
        (by simpa only [sub_self] using hMw_lim.sub hMu_lim)).const_mul
        (c₀ * Real.sqrt (ν.real Set.univ) + c₁ * (‖M‖ * R_apriori))
  have hu_norm_lim : Tendsto (fun k ↦ ‖u (φs k) - u₀‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := α_a * (ε / 2) ^ 2
    have hδ : 0 < δ := by positivity
    have hev1 := ((hφ_cont.tendsto u₀).comp hw_lim).eventually
      (Ioo_mem_nhds (sub_lt_self _ (by positivity : 0 < δ / 5))
        (lt_add_of_pos_right _ (by positivity : 0 < δ / 5)))
    have hev2 := hφ_wlsc (δ / 5) (by positivity)
    have hev3 := hju_zero.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 (by positivity : 0 < δ / 5))
        (by positivity : 0 < δ / 5))
    have hev4 := hAw_zero.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 (by positivity : 0 < δ / 5))
        (by positivity : 0 < δ / 5))
    have hf_weak : Tendsto (fun k ↦ f (w_seq k - u (φs k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ f (w_seq k)) atTop (𝓝 (f u₀)) :=
        (f.continuous.tendsto u₀).comp hw_lim
      have h2 : Tendsto (fun k ↦ f (u (φs k))) atTop (𝓝 (f u₀)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu_weak) f
      simpa [map_sub] using h1.sub h2
    have hAu₀_weak : Tendsto (fun k ↦ A u₀ (u (φs k) - u₀)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k ↦ A u₀ (u (φs k))) atTop (𝓝 (A u₀ u₀)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu_weak) (A u₀)
      simpa [map_sub] using h2.sub_const (A u₀ u₀)
    have hev5 := hf_weak.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 (by positivity : 0 < δ / 10))
        (by positivity : 0 < δ / 10))
    have hev6 := hAu₀_weak.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 (by positivity : 0 < δ / 10))
        (by positivity : 0 < δ / 10))
    refine (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hev6))))).mono
      fun k ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_
    have htest := (huS (φs k)).2 (w_seq k) (hw_mem k)
    have hsplit : u (φs k) - u₀ = -(w_seq k - u (φs k)) + (w_seq k - u₀) := by abel
    have hA_split : A (u (φs k)) (u (φs k) - u₀) =
        -(A (u (φs k)) (w_seq k - u (φs k))) + A (u (φs k)) (w_seq k - u₀) := by
      rw [hsplit, map_add, map_neg]
    have hsm_k := Variational.isStronglyMonotoneDualOp_iff.1 hsm (u (φs k)) u₀
    rw [sub_apply] at hsm_k
    have hnorm_sq : α_a * ‖u (φs k) - u₀‖ ^ 2 < α_a * (ε / 2) ^ 2 := by
      dsimp [δ] at h1 h2 h3 h4 h5 h6
      linarith [h1.2, h3.2, h4.2, h5.1, h6.1]
    have hlt_sq : ‖u (φs k) - u₀‖ ^ 2 < (ε / 2) ^ 2 := (mul_lt_mul_iff_of_pos_left hα_a).1 hnorm_sq
    have hlt_norm : ‖u (φs k) - u₀‖ < ε / 2 := by
      by_contra hge; push Not at hge; nlinarith [norm_nonneg (u (φs k) - u₀)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  have hu_strong : Tendsto (fun k ↦ u (φs k)) atTop (𝓝 u₀) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hu_norm_lim).add_const u₀
  refine ⟨u₀, ⟨hu₀U, fun z hz ↦ ?_⟩, φs, hφs, hu_strong⟩
  obtain ⟨z_seq, hz_mem, hz_lim⟩ := hMosco.exists_tendsto hz
  have hA_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      A (u (φs k)) (z_seq k - u (φs k)) ≤ A u₀ (z - u₀) + ε := fun ε hε ↦ by
    have hpair0 : Tendsto (fun k ↦ A (u (φs k)) (u (φs k) - u₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ((A (u (φs k))).le_opNorm (u (φs k) - u₀)).trans
        (mul_le_mul_of_nonneg_right ((hMA _ (mem_range_self k)).trans (le_max_left MA 0))
          (norm_nonneg _))) ?_
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1
        (by simpa only [sub_self] using hu_strong.sub_const u₀)).const_mul (max MA 0)
    have hls_A : limsup (fun k ↦ (((A (u (φs k))) (u (φs k) - u₀) : ℝ) : EReal)) atTop ≤ 0 :=
      (EReal.tendsto_coe.2 hpair0).limsup_eq.le
    have hAz_zero : Tendsto (fun k ↦ A (u (φs k)) (z_seq k - z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ((A (u (φs k))).le_opNorm (z_seq k - z)).trans
        (mul_le_mul_of_nonneg_right ((hMA _ (mem_range_self k)).trans (le_max_left MA 0))
          (norm_nonneg _))) ?_
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1
        (by simpa only [sub_self] using hz_lim.sub_const z)).const_mul (max MA 0)
    have hpseudo := (Variational.isPseudomonotoneDualOp_iff.1 hA).2 hu_weak hls_A z
    have h1 : u₀ - z = -(z - u₀) := (neg_sub z u₀).symm
    rw [h1, map_neg, EReal.coe_neg] at hpseudo
    have hlt : (((-(A u₀) (z - u₀) - ε / 2 : ℝ) : EReal)) <
        liminf (fun k ↦ (((A (u (φs k))) (u (φs k) - z) : ℝ) : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.2 (sub_lt_self _ (half_pos hε))).trans_le hpseudo
    have hev1 := eventually_lt_of_lt_liminf hlt
    have hev2 := hAz_zero.eventually (Ioo_mem_nhds (neg_lt_zero.2 (by positivity : 0 < ε / 2))
      (by positivity : 0 < ε / 2))
    refine (hev1.and hev2).mono fun k ⟨hn1, hn2⟩ ↦ ?_
    have hn1' := EReal.coe_lt_coe_iff.1 hn1
    have hsplit : (A (u (φs k))) (u (φs k) - z) =
        -(A (u (φs k))) (z_seq k - u (φs k)) + (A (u (φs k))) (z_seq k - z) := by
      have hv : u (φs k) - z = -(z_seq k - u (φs k)) + (z_seq k - z) := by abel
      rw [hv, map_add, map_neg]
    linarith [hn2.2]
  have hφ_lim : Tendsto (fun k ↦ φ (z_seq k) - φ (u (φs k))) atTop (𝓝 (φ z - φ u₀)) :=
    ((hφ_cont.tendsto z).comp hz_lim).sub ((hφ_cont.tendsto u₀).comp hu_strong)
  have hf_lim : Tendsto (fun k ↦ f (z_seq k - u (φs k))) atTop (𝓝 (f (z - u₀))) :=
    (f.continuous.tendsto (z - u₀)).comp (hz_lim.sub hu_strong)
  have hj_ls : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∫ x, TauCeti.clarkeDirDeriv (h x) (M (u (φs k)) x) (M (z_seq k) x - M (u (φs k)) x) ∂ν ≤
        (∫ x, TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) ∂ν) + ε := fun ε hε ↦ by
    by_contra hnot
    obtain ⟨ψ, hψ, hgt⟩ := extraction_of_frequently_atTop
      ((Filter.not_eventually.1 hnot).mono fun _ h ↦ not_le.1 h)
    have hMuψ : Tendsto (fun m ↦ M (u (φs (ψ m)))) atTop (𝓝 (M u₀)) :=
      (M.continuous.tendsto u₀).comp (hu_strong.comp hψ.tendsto_atTop)
    have hMzψ : Tendsto (fun m ↦ M (z_seq (ψ m))) atTop (𝓝 (M z)) :=
      (M.continuous.tendsto z).comp (hz_lim.comp hψ.tendsto_atTop)
    obtain ⟨χ₁, S₁, hχ₁, hχ₁_ae⟩ := exists_subseq_ae_tendsto_and_dominated_L2 hMuψ
    obtain ⟨χ₂, S₂, hχ₂, hχ₂_ae⟩ := exists_subseq_ae_tendsto_and_dominated_L2
      (hMzψ.comp hχ₁.tendsto_atTop)
    let idx : ℕ → ℕ := fun m ↦ ψ (χ₁ (χ₂ m))
    let G : α_X → ℝ := fun x ↦ (c₀ + c₁ * S₁ x) * (S₂ x + S₁ x)
    have hG_int : Integrable G ν := by
      have hm1 : MemLp (fun x ↦ c₀ + c₁ * S₁ x) 2 ν :=
        (memLp_const c₀).add ((Lp.memLp S₁ |>.restrict Γ_h).const_mul c₁)
      have hm2 : MemLp (fun x ↦ S₂ x + S₁ x) 2 ν :=
        (Lp.memLp S₂ |>.restrict Γ_h).add (Lp.memLp S₁ |>.restrict Γ_h)
      exact hm1.integrable_mul hm2
    let Q : ℕ → α_X → ℝ := fun m x ↦
      TauCeti.clarkeDirDeriv (h x) (M (u (φs (idx m))) x)
        (M (z_seq (idx m)) x - M (u (φs (idx m))) x)
    have hQ_int : ∀ m : ℕ, Integrable (Q m) ν := fun m ↦ by
      refine (integrable_clarkeDirDeriv_comp μ_X Γ_h hh_meas hh_lip hc₀ hc₁ hh_growth
        (M (u (φs (idx m)))) (M (z_seq (idx m)) - M (u (φs (idx m))))).congr ?_
      filter_upwards [ae_restrict_of_ae
        (Lp.coeFn_sub (M (z_seq (idx m))) (M (u (φs (idx m)))))] with x hx
      dsimp only [Q]
      rw [hx, Pi.sub_apply]
    have hQ_bd : ∀ m : ℕ, ∀ᵐ x ∂ν, |Q m x| ≤ G x := fun m ↦ by
      filter_upwards [hh_lip, hh_growth, ae_restrict_of_ae hχ₁_ae, ae_restrict_of_ae hχ₂_ae] with
        x hxl hxg ⟨hx1_le, _⟩ ⟨hx2_le, _⟩
      have h1 : |M (u (φs (idx m))) x| ≤ S₁ x := hx1_le (χ₂ m)
      have h2 : |M (z_seq (idx m)) x - M (u (φs (idx m))) x| ≤ S₂ x + S₁ x := by
        calc |M (z_seq (idx m)) x - M (u (φs (idx m))) x|
            ≤ |M (z_seq (idx m)) x| + |M (u (φs (idx m))) x| := abs_sub _ _
          _ ≤ S₂ x + S₁ x := add_le_add (hx2_le m) h1
      calc |Q m x| ≤ (c₀ + c₁ * |M (u (φs (idx m))) x|) *
              |M (z_seq (idx m)) x - M (u (φs (idx m))) x| :=
            abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg _ _
        _ ≤ G x := mul_le_mul (by gcongr) h2 (abs_nonneg _)
              (add_nonneg hc₀ (mul_nonneg hc₁ ((abs_nonneg _).trans h1)))
    let F : ℕ → α_X → ℝ≥0∞ := fun m x ↦ ENNReal.ofReal (G x - Q m x)
    have hfatou : ∫⁻ x, liminf (fun m ↦ F m x) atTop ∂ν ≤
        liminf (fun m ↦ ∫⁻ x, F m x ∂ν) atTop :=
      MeasureTheory.lintegral_liminf_le' fun m ↦
        (hG_int.sub (hQ_int m)).aemeasurable.ennreal_ofReal
    have hdir0_int : Integrable (fun x ↦
        TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x)) ν := by
      refine (integrable_clarkeDirDeriv_comp μ_X Γ_h hh_meas hh_lip hc₀ hc₁ hh_growth
        (M u₀) (M z - M u₀)).congr ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (M z) (M u₀))] with x hx
      rw [hx, Pi.sub_apply]
    have hpoint : (fun x ↦ ENNReal.ofReal (G x -
        TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x))) ≤ᵐ[ν]
        fun x ↦ liminf (fun m ↦ F m x) atTop := by
      have hall_bd := ae_all_iff.2 hQ_bd
      filter_upwards [hall_bd, hh_lip, ae_restrict_of_ae hχ₁_ae, ae_restrict_of_ae hχ₂_ae] with
        x hxk hxl ⟨_, hx1_lim⟩ ⟨_, hx2_lim⟩
      have hbdd_neg : IsBoundedUnder (· ≥ ·) atTop (fun m ↦ G x - Q m x) :=
        ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun m : ℕ ↦ by
          have := (abs_le.1 (hxk m)).2; linarith)⟩
      have hcobdd_neg : IsCoboundedUnder (· ≥ ·) atTop (fun m ↦ G x - Q m x) :=
        ⟨2 * G x, fun a ha ↦ by
          rw [Filter.eventually_map] at ha
          obtain ⟨m, hm1, hm2⟩ :=
            (ha.and (Eventually.of_forall fun m : ℕ ↦ (abs_le.1 (hxk m)).1)).exists
          linarith⟩
      have hUSC := TauCeti.upperSemicontinuousOn_clarkeDirDeriv isOpen_univ
        hxl.locallyLipschitzOn (M u₀ x, M z x - M u₀ x) ⟨mem_univ _, mem_univ _⟩
      simp only [SemicontinuousWithinAt, univ_prod_univ, nhdsWithin_univ] at hUSC
      have hpair : Tendsto (fun m ↦
          (M (u (φs (idx m))) x, M (z_seq (idx m)) x - M (u (φs (idx m))) x)) atTop
          (𝓝 (M u₀ x, M z x - M u₀ x)) :=
        (hx1_lim.comp hχ₂.tendsto_atTop).prodMk_nhds
          (hx2_lim.sub (hx1_lim.comp hχ₂.tendsto_atTop))
      have hliminf_ge : G x - TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) ≤
          liminf (fun m ↦ G x - Q m x) atTop := by
        rw [le_liminf_iff hcobdd_neg hbdd_neg]
        intro a ha
        have hev := hpair.eventually (hUSC (G x - a) (by linarith))
        exact hev.mono fun m hm ↦ by dsimp [Q] at *; linarith
      calc ENNReal.ofReal (G x - TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x))
          ≤ ENNReal.ofReal (liminf (fun m ↦ G x - Q m x) atTop) :=
            ENNReal.ofReal_le_ofReal hliminf_ge
        _ = liminf (fun m ↦ F m x) atTop :=
            Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
              (fun m ↦ G x - Q m x) ENNReal.continuous_ofReal.continuousAt hcobdd_neg hbdd_neg
    have hLHS : ∫⁻ x, ENNReal.ofReal (G x -
        TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x)) ∂ν =
        ENNReal.ofReal (∫ x, G x ∂ν -
          ∫ x, TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) ∂ν) := by
      have hnn : ∀ᵐ x ∂ν, 0 ≤ G x - TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) := by
        filter_upwards [hh_lip, hh_growth, ae_restrict_of_ae hχ₁_ae, ae_restrict_of_ae hχ₂_ae] with
          x hxl hxg ⟨hx1_le, hx1_lim⟩ ⟨hx2_le, hx2_lim⟩
        have h1 : |M u₀ x| ≤ S₁ x :=
          le_of_tendsto (continuous_abs.tendsto _ |>.comp hx1_lim) (Eventually.of_forall hx1_le)
        have h2 : |M z x| ≤ S₂ x :=
          le_of_tendsto (continuous_abs.tendsto _ |>.comp hx2_lim) (Eventually.of_forall hx2_le)
        have h3 : |M z x - M u₀ x| ≤ S₂ x + S₁ x :=
          (abs_sub _ _).trans (add_le_add h2 h1)
        have hdir := (abs_le.1
          (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hxl hxg (M u₀ x) (M z x - M u₀ x))).2
        have hG : (c₀ + c₁ * |M u₀ x|) * |M z x - M u₀ x| ≤ G x := by
          dsimp only [G]
          exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hc₁)) h3
            (abs_nonneg _) (add_nonneg hc₀ (mul_nonneg hc₁ ((abs_nonneg _).trans h1)))
        linarith
      have hint_diff0 : Integrable (fun x ↦
          G x - TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x)) ν :=
        hG_int.sub hdir0_int
      rw [← ofReal_integral_eq_lintegral_ofReal hint_diff0 hnn,
        integral_sub hG_int hdir0_int]
    have hRHS_eq : ∀ m : ℕ, ∫⁻ x, F m x ∂ν =
        ENNReal.ofReal (∫ x, G x ∂ν - ∫ x, Q m x ∂ν) := fun m ↦ by
      have hnn : ∀ᵐ x ∂ν, 0 ≤ G x - Q m x :=
        (hQ_bd m).mono fun x hx ↦ by have := (abs_le.1 hx).2; linarith
      have hint_diff_m : Integrable (fun x ↦ G x - Q m x) ν := hG_int.sub (hQ_int m)
      dsimp only [F]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_diff_m hnn,
        integral_sub hG_int (hQ_int m)]
    have hinf_le : liminf (fun m ↦ ∫⁻ x, F m x ∂ν) atTop ≤
        ENNReal.ofReal (∫ x, G x ∂ν -
          ((∫ x, TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) ∂ν) + ε)) := by
      have hconst := liminf_const (f := (atTop : Filter ℕ))
        (ENNReal.ofReal (∫ x, G x ∂ν -
          ((∫ x, TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) ∂ν) + ε)))
      rw [← hconst]
      refine liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
      rw [hRHS_eq m]
      exact ENNReal.ofReal_le_ofReal (by linarith [hgt (χ₁ (χ₂ m))])
    have h_enn := ((lintegral_mono_ae hpoint).trans hfatou).trans hinf_le
    have hnonneg : 0 ≤ ∫ x, G x ∂ν -
        ((∫ x, TauCeti.clarkeDirDeriv (h x) (M u₀ x) (M z x - M u₀ x) ∂ν) + ε) := by
      have h0 : 0 ≤ ∫ x, G x ∂ν - ∫ x, Q 0 x ∂ν := by
        rw [← integral_sub hG_int (hQ_int 0)]
        refine integral_nonneg_of_ae (f := fun x ↦ G x - Q 0 x) ?_
        filter_upwards [hQ_bd 0] with x hx
        dsimp only [Pi.zero_apply]
        have := (abs_le.1 hx).2
        linarith
      linarith [hgt (χ₁ (χ₂ 0))]
    rw [hLHS, ENNReal.ofReal_le_ofReal_iff hnonneg] at h_enn
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hevA := hA_bound (ε / 4) (by positivity)
  have hevφ := hφ_lim.eventually (Ioo_mem_nhds (sub_lt_self _ (by positivity : 0 < ε / 4))
    (lt_add_of_pos_right _ (by positivity : 0 < ε / 4)))
  have hevf := hf_lim.eventually (Ioo_mem_nhds (sub_lt_self _ (by positivity : 0 < ε / 4))
    (lt_add_of_pos_right _ (by positivity : 0 < ε / 4)))
  have hevj := hj_ls (ε / 4) (by positivity)
  obtain ⟨k, hkA, hkφ, hkf, hkj⟩ := (hevA.and (hevφ.and (hevf.and hevj))).exists
  have hsol_k := (huS (φs k)).2 (z_seq k) (hz_mem k)
  linarith [hkA, hkφ.2, hkf.1, hkj, hsol_k]

/-- Weak formulation predicate for the interior semipermeability model (`Problem 4`, lines
1531–1543). -/
def IsInteriorSemipermWeakSol
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    (Γ₂ : Set (EuclideanSpace ℝ (Fin d))) (k : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (r : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ)
    (m : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → ℝ)
    (g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) : Prop :=
  let U := semipermConstraintSet Set.univ r semiInclL m
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  u ∈ U u ∧
    ∀ z ∈ U u,
      0 ≤ semiEllipticOp a ha_meas ha_cont hm_a ha_growth u (z - u) +
        (convIntegralFunctional σ Γ₂ k (semiTraceL z) -
          convIntegralFunctional σ Γ₂ k (semiTraceL u)) +
        (∫ x, TauCeti.clarkeDirDeriv (h x) (semiInclL u x)
          (semiInclL z x - semiInclL u x) ∂μ) -
        semiSourceFunctional g₁ (z - u)

/-- **Theorem 3 (`\label{existencesemi4}`, lines 1545–1551)**:
Under conditions `(\ref{functiona})`–`(\ref{HYPOTU})` and the smallness condition
`\overline{c}_1 \sqrt{2} \|i\|^2 < \alpha_a` (`(\ref{semi_smallness})`), `Problem 4` has a
nonempty and compact solution set in `V`. -/
theorem nonempty_and_isCompact_interiorSemipermWeakSol
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_mono : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ₁ ξ₂, α_a * ‖ξ₁ - ξ₂‖ ^ 2 ≤ ⟪a x ξ₁ - a x ξ₂, ξ₁ - ξ₂⟫_ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hh_meas : ∀ s : ℝ, Measurable (fun x ↦ h x s))
    (hh_lip : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), LocallyLipschitz (h x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ (s : ℝ) (ζ : StrongDual ℝ ℝ), ζ ∈ TauCeti.clarkeSubdiff (h x) s → ‖ζ‖ ≤ c₀ + c₁ * |s|)
    {e_bar : EuclideanSpace ℝ (Fin d) → ℝ}
    (he_mem : MemLp e_bar 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (he_int : Integrable (fun x ↦ h x (e_bar x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Γ₂ : Set (EuclideanSpace ℝ (Fin d))} {k : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hk_meas : ∀ s : ℝ, Measurable (fun x ↦ k x s))
    (hk_cont : ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂), Continuous (k x))
    (hk_conv : ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂), ConvexOn ℝ Set.univ (k x))
    (hk_int : ∀ w : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Integrable (fun x ↦ k x (w x))
        ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂))
    {r : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ}
    (hr_pos_hom : ∀ (t : ℝ) (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁),
      0 ≤ t → r (t • v) = t * r v)
    (hr_subadd : ∀ u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁, r (u + v) ≤ r u + r v)
    (hr_lsc : LowerSemicontinuous r)
    {m : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → ℝ}
    (hm_cont : Continuous m) {ρ : ℝ} (hρ : 0 < ρ)
    (hm_ge : ∀ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), ρ ≤ m w)
    (hr0 : r 0 ≤ ρ)
    (g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsmall : (c₁ * Real.sqrt 2) *
      ‖semiInclL (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)‖ ^ 2 < α_a) :
    let S : Set (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
      {u | IsInteriorSemipermWeakSol a ha_meas ha_cont hm_a ha_growth Γ₂ k h r m g₁ u}
    S.Nonempty ∧ IsCompact S := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (MeasureTheory.isBoundedLipschitzDomain_iff.1 hΩ).1.measure_lt_top⟩
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hσ_fin : IsFiniteMeasure σ :=
    TauCeti.PDE.isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hφ_conv : ConvexOn ℝ Set.univ
      (fun v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ ↦
        convIntegralFunctional σ Γ₂ k (semiTraceL v)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h1 := (convexOn_convIntegralFunctional σ Γ₂ hk_conv hk_int).2
      (mem_univ (semiTraceL u)) (mem_univ (semiTraceL v)) ha hb hab
    simpa [map_add, map_smul] using h1
  have hφ_cont : Continuous
      (fun v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ ↦
        convIntegralFunctional σ Γ₂ k (semiTraceL v)) :=
    (continuous_convIntegralFunctional σ hk_meas hk_cont hk_conv hk_int).comp
      semiTraceL.continuous
  have hres := nonempty_and_isCompact_semiperm_weakSol (M := semiInclL) μ Set.univ
    (mem_univ (0 : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁)) isClosed_univ convex_univ
    (semiEllipticOp_isPseudomonotoneDualOp a ha_meas ha_cont hm_a ha_growth hα_a ha_mono)
    hα_a (semiEllipticOp_isStronglyMonotoneDualOp a ha_meas ha_cont hm_a ha_growth ha_mono)
    isCompactOperator_semiInclL hφ_conv hφ_cont hh_meas
    (by rwa [Measure.restrict_univ]) hc₀ hc₁
    (by rwa [Measure.restrict_univ]) he_mem
    (by rwa [Measure.restrict_univ])
    hr_pos_hom hr_subadd hr_lsc hm_cont hρ hm_ge hr0 (semiSourceFunctional g₁) hsmall
  simpa [IsInteriorSemipermWeakSol] using hres

/-- **Example (lines 1672–1688)**:
For `ϱ₁, ϱ₂ ∈ L²(Ω)` with `ϱ₁, ϱ₂ ≥ 0` a.e. and `m₀ > 0`, the functionals
`r(v) = ∫_Ω ‖∇v(x)‖ ϱ₁(x) dx` and `m(w) = m₀ + ∫_Ω |w(x)| ϱ₂(x) dx` satisfy `(\ref{HYPOTU})`. -/
theorem example_r_m_hypotheses
    (ϱ₁ ϱ₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hϱ₁ : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ϱ₁)
    (hϱ₂ : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ϱ₂)
    {m₀ : ℝ} (hm₀ : 0 < m₀) :
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    let r : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ := fun v ↦
      ∫ x, ‖TauCeti.W1p.gradient v.toW1p x‖ * ϱ₁ x ∂μ
    let m : Lp ℝ 2 μ → ℝ := fun w ↦ m₀ + ∫ x, |w x| * ϱ₂ x ∂μ
    (∀ (t : ℝ) (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁), 0 ≤ t → r (t • v) = t * r v) ∧
      (∀ u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁, r (u + v) ≤ r u + r v) ∧
      Continuous r ∧
      Continuous m ∧
      (∀ w : Lp ℝ 2 μ, m₀ ≤ m w) ∧
      r 0 ≤ m₀ := by
  intro μ r m
  have hr_pos_hom : ∀ (t : ℝ) (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁),
      0 ≤ t → r (t • v) = t * r v := fun t v ht ↦ by
    dsimp only [r]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hgrad : TauCeti.W1p.gradient (t • v).toW1p = t • TauCeti.W1p.gradient v.toW1p := by
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply]; exact map_smul _ t _
    rw [hgrad]
    filter_upwards [Lp.coeFn_smul t (TauCeti.W1p.gradient v.toW1p)] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht, mul_assoc]
  have hr_subadd : ∀ u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁, r (u + v) ≤ r u + r v :=
    fun u v ↦ by
      dsimp only [r]
      have hiu : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖ * ϱ₁ x) μ :=
        (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.integrable_mul (Lp.memLp ϱ₁)
      have hiv : Integrable (fun x ↦ ‖TauCeti.W1p.gradient v.toW1p x‖ * ϱ₁ x) μ :=
        (Lp.memLp (TauCeti.W1p.gradient v.toW1p)).norm.integrable_mul (Lp.memLp ϱ₁)
      have hiuv : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (u + v).toW1p x‖ * ϱ₁ x) μ :=
        (Lp.memLp (TauCeti.W1p.gradient (u + v).toW1p)).norm.integrable_mul (Lp.memLp ϱ₁)
      rw [← integral_add hiu hiv]
      refine integral_mono_ae hiuv (hiu.add hiv) ?_
      have hgrad : TauCeti.W1p.gradient (u + v).toW1p =
          TauCeti.W1p.gradient u.toW1p + TauCeti.W1p.gradient v.toW1p :=
        TauCeti.W1p.gradient_add _ _
      rw [hgrad]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u.toW1p) (TauCeti.W1p.gradient v.toW1p),
        hϱ₁] with x hx hϱ
      rw [hx, Pi.add_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hϱ
  have hr_cont : Continuous r := by
    refine Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε / (‖ϱ₁‖ + 1), by positivity, fun v hvu ↦ ?_⟩
    have hdiff : |r v - r u| ≤ ‖ϱ₁‖ * ‖v - u‖ := by
      have h1 : r v - r u ≤ r (v - u) := by
        have h := hr_subadd (v - u) u
        simpa [sub_add_cancel] using h
      have h2 : r u - r v ≤ r (u - v) := by
        have h := hr_subadd (u - v) v
        simpa [sub_add_cancel] using h
      have hr_bound : ∀ w : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁, r w ≤ ‖ϱ₁‖ * ‖w‖ := fun w ↦ by
        dsimp only [r]
        have hnorm : ‖(Lp.memLp (TauCeti.W1p.gradient w.toW1p)).norm.toLp
            (fun x ↦ ‖TauCeti.W1p.gradient w.toW1p x‖)‖ = ‖w‖ := by
          rw [norm_semipermeabilitySpace_eq]
          refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (TauCeti.W1p.gradient w.toW1p)).norm.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, sq]
        calc ∫ x, ‖TauCeti.W1p.gradient w.toW1p x‖ * ϱ₁ x ∂μ
            ≤ |∫ x, ‖TauCeti.W1p.gradient w.toW1p x‖ * ϱ₁ x ∂μ| := le_abs_self _
          _ ≤ ‖(Lp.memLp (TauCeti.W1p.gradient w.toW1p)).norm.toLp _‖ *
                ‖(Lp.memLp ϱ₁).toLp ϱ₁‖ :=
              abs_integral_mul_le_L2 (Lp.memLp _).norm (Lp.memLp ϱ₁)
          _ = ‖ϱ₁‖ * ‖w‖ := by
              rw [hnorm, congrArg norm (Lp.ext (Lp.memLp ϱ₁).coeFn_toLp), mul_comm]
      have hneg : r (u - v) = r (v - u) := by
        dsimp only [r]
        refine integral_congr_ae ?_
        have hgrad : TauCeti.W1p.gradient (u - v).toW1p = -TauCeti.W1p.gradient (v - u).toW1p := by
          rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
            show (u - v).toW1p = -(v - u).toW1p from (neg_sub v.toW1p u.toW1p).symm, map_neg]
        rw [hgrad]
        filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient (v - u).toW1p)] with x hx
        rw [hx, Pi.neg_apply, norm_neg]
      rw [abs_le]
      exact ⟨by linarith [hr_bound (v - u), hneg], (h1.trans (hr_bound (v - u)))⟩
    rw [Real.dist_eq]
    calc |r v - r u| ≤ ‖ϱ₁‖ * ‖v - u‖ := hdiff
      _ < (‖ϱ₁‖ + 1) * (ε / (‖ϱ₁‖ + 1)) := by
          rw [dist_eq_norm] at hvu
          nlinarith [norm_nonneg ϱ₁, norm_nonneg (v - u),
            div_pos hε (by linarith [norm_nonneg ϱ₁] : 0 < ‖ϱ₁‖ + 1)]
      _ = ε := mul_div_cancel₀ _ (by linarith [norm_nonneg ϱ₁] : ‖ϱ₁‖ + 1 ≠ 0)
  have hm_cont : Continuous m := by
    refine Metric.continuous_iff.2 fun w₁ ε hε ↦ ⟨ε / (‖ϱ₂‖ + 1), by positivity, fun w₂ hw ↦ ?_⟩
    have hdiff : |m w₂ - m w₁| ≤ ‖ϱ₂‖ * ‖w₂ - w₁‖ := by
      dsimp only [m]
      have hi1 : Integrable (fun x ↦ |w₁ x| * ϱ₂ x) μ :=
        (Lp.memLp w₁).norm.integrable_mul (Lp.memLp ϱ₂)
      have hi2 : Integrable (fun x ↦ |w₂ x| * ϱ₂ x) μ :=
        (Lp.memLp w₂).norm.integrable_mul (Lp.memLp ϱ₂)
      have hid : Integrable (fun x ↦ |w₂ x - w₁ x| * ϱ₂ x) μ := by
        refine (Lp.memLp (w₂ - w₁)).norm.integrable_mul (Lp.memLp ϱ₂) |>.congr ?_
        filter_upwards [Lp.coeFn_sub w₂ w₁] with x hx
        dsimp only [Pi.mul_apply]
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]
      have hnorm_d : ‖(Lp.memLp (w₂ - w₁)).norm.toLp (fun x ↦ ‖(w₂ - w₁) x‖)‖ = ‖w₂ - w₁‖ := by
        refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp (w₂ - w₁)).norm.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, sq]
      have hub : ∫ x, |w₂ x - w₁ x| * ϱ₂ x ∂μ ≤ ‖ϱ₂‖ * ‖w₂ - w₁‖ := by
        have habs_eq : |∫ x, |w₂ x - w₁ x| * ϱ₂ x ∂μ| =
            |∫ x, ‖(w₂ - w₁) x‖ * ϱ₂ x ∂μ| := by
          refine congrArg abs (integral_congr_ae ?_)
          filter_upwards [Lp.coeFn_sub w₂ w₁] with x hx
          rw [hx, Pi.sub_apply, Real.norm_eq_abs]
        calc ∫ x, |w₂ x - w₁ x| * ϱ₂ x ∂μ
            ≤ |∫ x, |w₂ x - w₁ x| * ϱ₂ x ∂μ| := le_abs_self _
          _ ≤ ‖(Lp.memLp (w₂ - w₁)).norm.toLp _‖ * ‖(Lp.memLp ϱ₂).toLp ϱ₂‖ := by
              rw [habs_eq]
              exact abs_integral_mul_le_L2 (Lp.memLp _).norm (Lp.memLp ϱ₂)
          _ = ‖ϱ₂‖ * ‖w₂ - w₁‖ := by
              rw [hnorm_d, congrArg norm (Lp.ext (Lp.memLp ϱ₂).coeFn_toLp), mul_comm]
      have h1 : ∫ x, |w₂ x| * ϱ₂ x ∂μ - ∫ x, |w₁ x| * ϱ₂ x ∂μ ≤ ∫ x, |w₂ x - w₁ x| * ϱ₂ x ∂μ := by
        rw [← integral_sub hi2 hi1]
        refine integral_mono_ae (hi2.sub hi1) hid ?_
        filter_upwards [hϱ₂] with x hϱ
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub _ _) hϱ
      have h2 : ∫ x, |w₁ x| * ϱ₂ x ∂μ - ∫ x, |w₂ x| * ϱ₂ x ∂μ ≤ ∫ x, |w₂ x - w₁ x| * ϱ₂ x ∂μ := by
        rw [← integral_sub hi1 hi2]
        refine integral_mono_ae (hi1.sub hi2) hid ?_
        filter_upwards [hϱ₂] with x hϱ
        rw [← sub_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub _ _) hϱ
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    calc |m w₂ - m w₁| ≤ ‖ϱ₂‖ * ‖w₂ - w₁‖ := hdiff
      _ < (‖ϱ₂‖ + 1) * (ε / (‖ϱ₂‖ + 1)) := by
          rw [dist_eq_norm] at hw
          nlinarith [norm_nonneg ϱ₂, norm_nonneg (w₂ - w₁),
            div_pos hε (by linarith [norm_nonneg ϱ₂] : 0 < ‖ϱ₂‖ + 1)]
      _ = ε := mul_div_cancel₀ _ (by linarith [norm_nonneg ϱ₂] : ‖ϱ₂‖ + 1 ≠ 0)
  have hm_ge : ∀ w : Lp ℝ 2 μ, m₀ ≤ m w := fun w ↦ by
    dsimp only [m]
    have hnonneg : 0 ≤ ∫ x, |w x| * ϱ₂ x ∂μ :=
      integral_nonneg_of_ae (hϱ₂.mono fun x hϱ ↦ mul_nonneg (abs_nonneg _) hϱ)
    linarith
  have hr0 : r 0 ≤ m₀ := by
    have h0 := hr_pos_hom 0 0 le_rfl
    rw [zero_smul, zero_mul] at h0
    linarith
  exact ⟨hr_pos_hom, hr_subadd, hr_cont, hm_cont, hm_ge, hr0⟩

/-- Weak formulation predicate for the mixed boundary-interior semipermeability model with
unilateral boundary constraint (`Problem 6`, lines 1777–1788). -/
def IsBoundaryInteriorSemipermWeakSol
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    (S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))) (k₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (r : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ)
    (m : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) → ℝ)
    (g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) : Prop :=
  let C := unilateralBoundaryConstraintSet (hd := hd) (hΩ := hΩ) (hconn := hconn)
    (Γ₁ := Γ₁) (hΓ₁ := hΓ₁) S₃ k₂
  let U := semipermConstraintSet C r semiTraceL m
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  u ∈ U u ∧
    ∀ z ∈ U u,
      0 ≤ semiEllipticOp a ha_meas ha_cont hm_a ha_growth u (z - u) +
        (∫ x, TauCeti.clarkeDirDeriv (h₂ x) (semiTraceL u x)
          (semiTraceL z x - semiTraceL u x) ∂(σ.restrict S₂)) +
        (convIntegralFunctional μ Set.univ p (semiInclL z) -
          convIntegralFunctional μ Set.univ p (semiInclL u)) -
        semiSourceFunctional g₁ (z - u)

/-- **Theorem 4 (`\label{existencesemi5}`, lines 1813–1820)**:
Under conditions `(\ref{functiona})`, `(\ref{HYPOTU})`, and `(\ref{functionj2})`–`(\ref{funck2})`,
and the smallness condition `\overline{c}_1 \sqrt{2} \|\gamma\|^2 < \alpha_a`, `Problem 6` has a
nonempty and compact solution set in `V`. -/
theorem nonempty_and_isCompact_boundaryInteriorSemipermWeakSol
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_mono : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ₁ ξ₂, α_a * ‖ξ₁ - ξ₂‖ ^ 2 ≤ ⟪a x ξ₁ - a x ξ₂, ξ₁ - ξ₂⟫_ℝ)
    {S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))} {k₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₂_nonneg :
      0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃]
        k₂)
    {h₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hh₂_meas : ∀ s : ℝ, Measurable (fun x ↦ h₂ x s))
    (hh₂_lip : ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₂), LocallyLipschitz (h₂ x))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hh₂_growth : ∀ᵐ x ∂((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₂),
      ∀ (s : ℝ) (ζ : StrongDual ℝ ℝ), ζ ∈ TauCeti.clarkeSubdiff (h₂ x) s → ‖ζ‖ ≤ c₀ + c₁ * |s|)
    {e_bar : EuclideanSpace ℝ (Fin d) → ℝ}
    (he_mem : MemLp e_bar 2 (TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (he_int : Integrable (fun x ↦ h₂ x (e_bar x))
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₂))
    {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hp_meas : ∀ s : ℝ, Measurable (fun x ↦ p x s))
    (hp_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (p x))
    (hp_conv : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ConvexOn ℝ Set.univ (p x))
    (hp_int : ∀ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Integrable (fun x ↦ p x (w x)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {r : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ → ℝ}
    (hr_pos_hom : ∀ (t : ℝ) (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁),
      0 ≤ t → r (t • v) = t * r v)
    (hr_subadd : ∀ u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁, r (u + v) ≤ r u + r v)
    (hr_lsc : LowerSemicontinuous r)
    {m : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) → ℝ}
    (hm_cont : Continuous m) {ρ : ℝ} (hρ : 0 < ρ)
    (hm_ge : ∀ w : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))), ρ ≤ m w)
    (hr0 : r 0 ≤ ρ)
    (g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsmall : (c₁ * Real.sqrt 2) *
      ‖semiTraceL (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)‖ ^ 2 < α_a) :
    let S : Set (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
      {u | IsBoundaryInteriorSemipermWeakSol a ha_meas ha_cont hm_a ha_growth S₂ S₃ k₂ h₂ p
        r m g₁ u}
    S.Nonempty ∧ IsCompact S := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (MeasureTheory.isBoundedLipschitzDomain_iff.1 hΩ).1.measure_lt_top⟩
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hσ_fin : IsFiniteMeasure σ :=
    TauCeti.PDE.isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hp_cont' : ∀ᵐ x ∂(μ.restrict Set.univ), Continuous (p x) := by
    rwa [Measure.restrict_univ]
  have hp_conv' : ∀ᵐ x ∂(μ.restrict Set.univ), ConvexOn ℝ Set.univ (p x) := by
    rwa [Measure.restrict_univ]
  have hp_int' : ∀ w : Lp ℝ 2 μ, Integrable (fun x ↦ p x (w x)) (μ.restrict Set.univ) := by
    rwa [Measure.restrict_univ]
  have hφ_conv : ConvexOn ℝ Set.univ
      (fun v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ ↦
        convIntegralFunctional μ Set.univ p (semiInclL v)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h1 := (convexOn_convIntegralFunctional μ Set.univ hp_conv' hp_int').2
      (mem_univ (semiInclL u)) (mem_univ (semiInclL v)) ha hb hab
    simpa [map_add, map_smul] using h1
  have hφ_cont : Continuous
      (fun v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ ↦
        convIntegralFunctional μ Set.univ p (semiInclL v)) :=
    (continuous_convIntegralFunctional μ hp_meas hp_cont' hp_conv' hp_int').comp
      semiInclL.continuous
  have hres := nonempty_and_isCompact_semiperm_weakSol (M := semiTraceL) σ S₂
    (zero_mem_unilateralBoundaryConstraintSet S₃ hk₂_nonneg)
    (isClosed_unilateralBoundaryConstraintSet S₃ k₂)
    (convex_unilateralBoundaryConstraintSet S₃ k₂)
    (semiEllipticOp_isPseudomonotoneDualOp a ha_meas ha_cont hm_a ha_growth hα_a ha_mono)
    hα_a (semiEllipticOp_isStronglyMonotoneDualOp a ha_meas ha_cont hm_a ha_growth ha_mono)
    isCompactOperator_semiTraceL hφ_conv hφ_cont hh₂_meas hh₂_lip hc₀ hc₁ hh₂_growth
    he_mem he_int hr_pos_hom hr_subadd hr_lsc hm_cont hρ hm_ge hr0 (semiSourceFunctional g₁)
    hsmall
  have hset :
      {u | u ∈ semipermConstraintSet (unilateralBoundaryConstraintSet S₃ k₂) r semiTraceL m u ∧
        ∀ z ∈ semipermConstraintSet (unilateralBoundaryConstraintSet S₃ k₂) r semiTraceL m u,
          0 ≤ semiEllipticOp a ha_meas ha_cont hm_a ha_growth u (z - u) +
            (convIntegralFunctional μ Set.univ p (semiInclL z) -
              convIntegralFunctional μ Set.univ p (semiInclL u)) +
            (∫ x, TauCeti.clarkeDirDeriv (h₂ x) (semiTraceL u x)
              (semiTraceL z x - semiTraceL u x) ∂(σ.restrict S₂)) -
            semiSourceFunctional g₁ (z - u)} =
      {u | IsBoundaryInteriorSemipermWeakSol a ha_meas ha_cont hm_a ha_growth S₂ S₃ k₂ h₂ p
        r m g₁ u} := by
    ext u
    dsimp only [IsBoundaryInteriorSemipermWeakSol, mem_ofPred_eq]
    exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ by
      constructor <;> intro h <;> linarith
  dsimp only at hres
  rwa [hset] at hres

end SemipermeabilityApplications

end Papers.arxiv_2309_04609
