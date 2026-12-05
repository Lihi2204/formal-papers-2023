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

public import Papers.arxiv_2309_04609.Preliminaries

import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Elliptic Quasi-Variational-Hemivariational Inequalities: Existence and Compactness

Formalization under standard Lean axioms of Sections 1 and 4 (`\label{AAA}`, and
`\label{Theorem2}`) of
*A Class of Elliptic Quasi--Variational--Hemivariational Inequalities with Applications*
(`main.tex`, `arXiv:2309.04609v1`):

1. **Quasi-variational-hemivariational inequality (`IsQVHVISol`) and Section 1 reductions**:
   defines `IsQVHVISol` (`\label{AAA}` / `\label{mainproblem1}`) and establishes the five
   special-case reductions `(i)`–`(v)` of Section 1 (first-kind VI, second-kind VI,
   quasi-variational inequality, classical VI, and hemivariational inequality).
2. **Adjoint subgradient formulation (`IsAdjointQVHVISol`)**: proves
   equivalence `isQVHVISol_iff_isAdjointQVHVISol` via geometric Hahn–Banach separation and weak-star
   compactness of `TauCeti.clarkeSubdiff`.
3. **Existence (`exists_isQVHVISol`) and solution-set compactness
   (`nonempty_and_isCompact_isQVHVISol`)**: establishes a priori bounds,
   truncated subgradient correspondence `Λ`, sequential weak closedness of `Gr(Λ)`, Kakutani–Ky
   Fan–Glicksberg fixed-point existence, and norm compactness of the solution set in `V`, together
   with corollaries for compact `closure Q` (including singleton `Q = {z₀}`).

## Main declarations

* `Papers.arxiv_2309_04609.IsQVHVISol`, `Papers.arxiv_2309_04609.isQVHVISol_def`,
  `Papers.arxiv_2309_04609.isQVHVISol_iff`, `Papers.arxiv_2309_04609.IsAdjointQVHVISol`,
  `Papers.arxiv_2309_04609.isAdjointQVHVISol_def`,
  `Papers.arxiv_2309_04609.isAdjointQVHVISol_iff`.
* `Papers.arxiv_2309_04609.isQVHVISol_zero_j_const_K_iff`,
  `Papers.arxiv_2309_04609.isQVHVISol_zero_j_univ_iff`,
  `Papers.arxiv_2309_04609.isQVHVISol_zero_j_iff`,
  `Papers.arxiv_2309_04609.isQVHVISol_zero_j_const_K_zero_phi_iff`,
  `Papers.arxiv_2309_04609.isQVHVISol_zero_phi_univ_iff`.
* `Papers.arxiv_2309_04609.isQVHVISol_iff_isAdjointQVHVISol`,
  `Papers.arxiv_2309_04609.exists_isQVHVISol`,
  `Papers.arxiv_2309_04609.exists_isQVHVISol_of_isCompact_closure`,
  `Papers.arxiv_2309_04609.nonempty_and_isCompact_isQVHVISol`,
  `Papers.arxiv_2309_04609.nonempty_and_isCompact_isQVHVISol_of_isCompact_closure`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 1 (`\label{AAA}`,
  special cases `(i)`–`(v)`, lines 156–235) and Section 4 (`\label{mainproblem1}`, lines 769–1294).

## Formalization Notes

* In `arXiv:2309.04609v1` (`main.tex`, Section 4, `Theorem 1`
  `\label{Theorem1}` and `Theorem 2` `\label{Theorem2}`, lines 817–832, 956–967, 1196–1198),
  Step 2 bounds `|\varphi(z_0)|` uniformly over `z_0 \in K(u) \cap Q` using only that `Q` is
  bounded in `V` and `\varphi : V \to \mathbb{R}` is convex and lower semicontinuous. In
  infinite-dimensional reflexive Banach spaces (such as `\ell^2(\mathbb{N})`), a continuous convex
  functional need not be bounded above on a general bounded set `Q`, and `Theorem 1` fails without
  `BddAbove (\varphi '' Q)` (proved in `not_exists_isQVHVISol_lp_two_counterexample`). Adding
  `BddAbove (\varphi '' Q)` (which holds automatically when `closure Q` is compact, e.g.,
  `Q = \{0\}` as in Section 5) restores `Theorem 1` and `Theorem 2`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2309_04609

/-! ### Problem definitions and Section 1 special-case reductions -/

section DefsAndSpecialCases

variable {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Solution predicate for the elliptic quasi-variational-hemivariational inequality
(`\label{AAA}` / `\label{mainproblem1}`): `u ∈ C`, `u ∈ K u`, and
`0 ≤ (A u - f) (z - u) + φ z - φ u + j⁰(M u; M z - M u)` for all `z ∈ K u`. -/
def IsQVHVISol (C : Set V) (A : V → StrongDual ℝ V) (M : V →L[ℝ] X) (φ : V → ℝ) (j : X → ℝ)
    (K : V → Set V) (f : StrongDual ℝ V) (u : V) : Prop :=
  u ∈ C ∧ u ∈ K u ∧
    ∀ z ∈ K u, 0 ≤ (A u - f) (z - u) + φ z - φ u + TauCeti.clarkeDirDeriv j (M u) (M z - M u)

theorem isQVHVISol_def (C : Set V) (A : V → StrongDual ℝ V) (M : V →L[ℝ] X) (φ : V → ℝ)
    (j : X → ℝ) (K : V → Set V) (f : StrongDual ℝ V) (u : V) :
    IsQVHVISol C A M φ j K f u ↔ u ∈ C ∧ u ∈ K u ∧
      ∀ z ∈ K u, 0 ≤ (A u - f) (z - u) + φ z - φ u +
        TauCeti.clarkeDirDeriv j (M u) (M z - M u) := Iff.rfl

@[simp, grind =]
theorem isQVHVISol_iff {C : Set V} {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {φ : V → ℝ}
    {j : X → ℝ} {K : V → Set V} {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol C A M φ j K f u ↔ u ∈ C ∧ u ∈ K u ∧
      ∀ z ∈ K u, 0 ≤ (A u - f) (z - u) + φ z - φ u +
        TauCeti.clarkeDirDeriv j (M u) (M z - M u) := Iff.rfl

/-- Adjoint subgradient formulation: `u ∈ C`, `u ∈ K u`, and there exists
`w ∈ ∂j(M u)` such that `0 ≤ (A u - f) (z - u) + φ z - φ u + (M^* w) (z - u)` for all `z ∈ K u`.
-/
def IsAdjointQVHVISol (C : Set V) (A : V → StrongDual ℝ V) (M : V →L[ℝ] X) (φ : V → ℝ)
    (j : X → ℝ) (K : V → Set V) (f : StrongDual ℝ V) (u : V) : Prop :=
  u ∈ C ∧ u ∈ K u ∧
    ∃ w ∈ TauCeti.clarkeSubdiff j (M u),
      ∀ z ∈ K u, 0 ≤ (A u - f) (z - u) + φ z - φ u + (M.precomp ℝ w) (z - u)

theorem isAdjointQVHVISol_def (C : Set V) (A : V → StrongDual ℝ V) (M : V →L[ℝ] X) (φ : V → ℝ)
    (j : X → ℝ) (K : V → Set V) (f : StrongDual ℝ V) (u : V) :
    IsAdjointQVHVISol C A M φ j K f u ↔ u ∈ C ∧ u ∈ K u ∧
      ∃ w ∈ TauCeti.clarkeSubdiff j (M u),
        ∀ z ∈ K u, 0 ≤ (A u - f) (z - u) + φ z - φ u + (M.precomp ℝ w) (z - u) := Iff.rfl

@[simp, grind =]
theorem isAdjointQVHVISol_iff {C : Set V} {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {φ : V → ℝ}
    {j : X → ℝ} {K : V → Set V} {f : StrongDual ℝ V} {u : V} :
    IsAdjointQVHVISol C A M φ j K f u ↔ u ∈ C ∧ u ∈ K u ∧
      ∃ w ∈ TauCeti.clarkeSubdiff j (M u),
        ∀ z ∈ K u, 0 ≤ (A u - f) (z - u) + φ z - φ u + (M.precomp ℝ w) (z - u) := Iff.rfl

/-- Section 1 special case `(i)`: for `j = 0`, `C = Set.univ`, and constant `K _ = K₀`,
`IsQVHVISol` reduces to an elliptic variational inequality of the first kind. -/
theorem isQVHVISol_zero_j_const_K_iff {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {φ : V → ℝ}
    {K₀ : Set V} {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol Set.univ A M φ (0 : X → ℝ) (fun _ ↦ K₀) f u ↔
      Variational.IsFirstKindVISol K₀ A φ f u := by
  simp only [isQVHVISol_iff, mem_univ, true_and, TauCeti.clarkeDirDeriv_zero_left, add_zero,
    Variational.isFirstKindVISol_iff, sub_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Section 1 special case `(ii)`: for `j = 0`, `C = Set.univ`, and `K _ = Set.univ`, `IsQVHVISol`
reduces to an elliptic variational inequality of the second kind. -/
theorem isQVHVISol_zero_j_univ_iff {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {φ : V → ℝ}
    {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol Set.univ A M φ (0 : X → ℝ) (fun _ ↦ Set.univ) f u ↔
      ∀ v : V, f (v - u) ≤ (A u) (v - u) + φ v - φ u := by
  simp only [isQVHVISol_iff, mem_univ, true_and, TauCeti.clarkeDirDeriv_zero_left, add_zero,
    sub_apply]
  refine forall_congr' fun v ↦ ?_
  constructor <;> intro h
  · have hv := h trivial; linarith
  · intro _; linarith

/-- Section 1 special case `(iii)`: for `j = 0`, `IsQVHVISol` reduces to an elliptic
quasi-variational inequality. -/
theorem isQVHVISol_zero_j_iff {C : Set V} {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {φ : V → ℝ}
    {K : V → Set V} {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol C A M φ (0 : X → ℝ) K f u ↔
      u ∈ C ∧ Variational.IsFirstKindVISol (K u) A φ f u := by
  simp only [isQVHVISol_iff, TauCeti.clarkeDirDeriv_zero_left, add_zero,
    Variational.isFirstKindVISol_iff, sub_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Section 1 special case `(iv)`: for `j = 0`, `φ = 0`, `C = Set.univ`, and `K _ = K₀`,
`IsQVHVISol` reduces to a classical elliptic variational inequality. -/
theorem isQVHVISol_zero_j_const_K_zero_phi_iff {A : V → StrongDual ℝ V} {M : V →L[ℝ] X}
    {K₀ : Set V} {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol Set.univ A M (0 : V → ℝ) (0 : X → ℝ) (fun _ ↦ K₀) f u ↔
      u ∈ K₀ ∧ ∀ v ∈ K₀, f (v - u) ≤ (A u) (v - u) := by
  simp only [isQVHVISol_iff, mem_univ, true_and, Pi.zero_apply, sub_zero, add_zero,
    TauCeti.clarkeDirDeriv_zero_left, sub_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Section 1 special case `(v)`: for `φ = 0`, `C = Set.univ`, and `K _ = Set.univ`, `IsQVHVISol`
reduces to an elliptic hemivariational inequality. -/
theorem isQVHVISol_zero_phi_univ_iff {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {j : X → ℝ}
    {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol Set.univ A M (0 : V → ℝ) j (fun _ ↦ Set.univ) f u ↔
      ∀ v : V, f v ≤ (A u) v + TauCeti.clarkeDirDeriv j (M u) (M v) := by
  simp only [isQVHVISol_iff, mem_univ, true_and, Pi.zero_apply, sub_zero, add_zero, sub_apply]
  refine ⟨fun h v ↦ ?_, fun h z _ ↦ ?_⟩
  · have hv := h (u + v) trivial
    rw [add_sub_cancel_left, map_add, add_sub_cancel_left] at hv
    linarith
  · have hz := h (z - u)
    simp only [map_sub] at hz ⊢
    linarith

end DefsAndSpecialCases

/-! ### Step 1: Equivalence of Problem 1 and Problem 2 -/

section MinimaxStep1

private lemma exists_mem_clarkeSubdiff_forall_nonneg
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : V → StrongDual ℝ V} {M : V →L[ℝ] X} {φ : V → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    {j : X → ℝ} (hj : LocallyLipschitz j) {K₀ : Set V} (hK₀_conv : Convex ℝ K₀)
    {f : StrongDual ℝ V} {u : V}
    (hdir : ∀ z ∈ K₀,
      0 ≤ (A u - f) (z - u) + φ z - φ u + TauCeti.clarkeDirDeriv j (M u) (M z - M u)) :
    ∃ w ∈ TauCeti.clarkeSubdiff j (M u),
      ∀ z ∈ K₀, 0 ≤ (A u - f) (z - u) + φ z - φ u + (M.precomp ℝ w) (z - u) := by
  let S : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' TauCeti.clarkeSubdiff j (M u)
  have hS_ne : S.Nonempty := by
    obtain ⟨ζ, hζ⟩ :=
      TauCeti.nonempty_clarkeSubdiff isOpen_univ hj.locallyLipschitzOn (mem_univ (M u))
    exact ⟨(WeakDual.toStrongDual).symm ζ, by simpa [S] using hζ⟩
  have hS_cpt : IsCompact S := isCompact_toWeakDual_clarkeSubdiff hj (M u)
  let Ψ : V → StrongDual ℝ X → ℝ := fun z ζ ↦
    (A u - f) (z - u) + φ z - φ u + (M.precomp ℝ ζ) (z - u)
  let F : K₀ → Set (WeakDual ℝ X) := fun z ↦
    {ψ : WeakDual ℝ X | 0 ≤ Ψ z.1 (WeakDual.toStrongDual ψ)}
  have hF_closed : ∀ z : K₀, IsClosed (F z) := fun z ↦ by
    have hcont : Continuous (fun ψ : WeakDual ℝ X ↦ Ψ z.1 (WeakDual.toStrongDual ψ)) :=
      continuous_const.add (WeakDual.eval_continuous (M (z.1 - u)))
    exact isClosed_le continuous_const hcont
  have hfin : ∀ t : Finset K₀, (S ∩ ⋂ z ∈ t, F z).Nonempty := fun t ↦ by
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · simpa using hS_ne
    · let m : ℕ := Fintype.card t
      let e : Fin m ≃ t := (Fintype.equivFin t).symm
      let E := EuclideanSpace ℝ (Fin m)
      let Φ : WeakDual ℝ X → E := fun ψ ↦
        WithLp.toLp 2 (fun i : Fin m ↦ Ψ (e i).1.1 (WeakDual.toStrongDual ψ))
      have hΦ_apply : ∀ (ψ : WeakDual ℝ X) (i : Fin m),
          (Φ ψ).ofLp i = Ψ (e i).1.1 (WeakDual.toStrongDual ψ) := fun _ _ ↦ rfl
      have hΦ_cont : Continuous Φ := by
        rw [continuous_iff_continuousAt]; intro ψ₀
        change Tendsto Φ (𝓝 ψ₀) (𝓝 (Φ ψ₀))
        rw [Metric.tendsto_nhds]; intro ε hε
        have hcoord : ∀ i : Fin m, ContinuousAt
            (fun ψ : WeakDual ℝ X ↦ Ψ (e i).1.1 (WeakDual.toStrongDual ψ)) ψ₀ := fun i ↦
          (continuous_const.add (WeakDual.eval_continuous (M ((e i).1.1 - u)))).continuousAt
        have hall : ∀ᶠ ψ in 𝓝 ψ₀, ∀ i : Fin m,
            |Ψ (e i).1.1 (WeakDual.toStrongDual ψ) -
              Ψ (e i).1.1 (WeakDual.toStrongDual ψ₀)| < ε / (m + 1) :=
          eventually_all.2 fun i ↦ Metric.tendsto_nhds.1 (hcoord i) (ε / (m + 1)) (by positivity)
        refine hall.mono fun ψ hψ ↦ ?_
        have hsq : ‖Φ ψ - Φ ψ₀‖ ^ 2 ≤ (m : ℝ) * (ε / (m + 1)) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ i : Fin m, ‖(Φ ψ - Φ ψ₀).ofLp i‖ ^ 2
              ≤ ∑ _i : Fin m, (ε / (m + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [PiLp.sub_apply, Real.norm_eq_abs, hΦ_apply, hΦ_apply]
                exact sq_le_sq' (by linarith [abs_nonneg (Ψ (e i).1.1
                  (WeakDual.toStrongDual ψ) - Ψ (e i).1.1 (WeakDual.toStrongDual ψ₀)), (hψ i).le])
                  (hψ i).le
            _ = (m : ℝ) * (ε / (m + 1)) ^ 2 := by simp
        have hsq2 : ((m : ℝ) * (ε / (m + 1)) ^ 2) < ε ^ 2 := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hlt : (m : ℝ) / ((m : ℝ) + 1) ^ 2 < 1 := by
            rw [div_lt_one (by positivity)]; nlinarith
          calc (m : ℝ) * (ε / (m + 1)) ^ 2 = ((m : ℝ) / ((m : ℝ) + 1) ^ 2) * ε ^ 2 := by
                rw [div_pow]; ring
            _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hε)
            _ = ε ^ 2 := one_mul _
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (Φ ψ - Φ ψ₀), hsq.trans_lt hsq2]
      let M_img : Set E := Φ '' S
      have hM_cpt : IsCompact M_img := hS_cpt.image hΦ_cont
      have hM_conv : Convex ℝ M_img := by
        rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
        refine ⟨a • ψ₁ + b • ψ₂, ?_, ?_⟩
        · intro v; exact (TauCeti.convex_clarkeSubdiff j (M u)) hψ₁ hψ₂ ha hb hab v
        · apply PiLp.ext; intro i
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            hΦ_apply, hΦ_apply, hΦ_apply]
          simp only [Ψ, map_add, map_smul, ContinuousLinearMap.precomp_apply,
            ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
          have h1 : (A u - f) ((e i).1.1 - u) + φ (e i).1.1 - φ u =
              (a + b) * ((A u - f) ((e i).1.1 - u) + φ (e i).1.1 - φ u) := by rw [hab, one_mul]
          linarith
      let P : Set E := {y : E | ∀ i : Fin m, 0 ≤ y i}
      have hP_closed : IsClosed P := by
        have heq : P = ⋂ i : Fin m, {y : E | 0 ≤ y i} := by ext y; simp [P]
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
      have hP_conv : Convex ℝ P := fun y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦ by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hy₁ i)) (mul_nonneg hb (hy₂ i))
      by_cases hdisj : Disjoint M_img P
      · obtain ⟨L, α, β, hL_lt, hαβ, hL_gt⟩ :=
          geometric_hahn_banach_compact_closed hM_conv hM_cpt hP_conv hP_closed hdisj
        have hβ_neg : β < 0 := by simpa using hL_gt 0 (fun _ ↦ le_rfl)
        have hα_neg : α < 0 := hαβ.trans hβ_neg
        let c : Fin m → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
        have hc_nonneg : ∀ i : Fin m, 0 ≤ c i := fun i ↦ by
          by_contra hlt; push Not at hlt
          let r : ℝ := (|β| + 1) / (-c i)
          have hr_nonneg : 0 ≤ r := div_nonneg (by positivity) (by linarith)
          have hmemP : r • EuclideanSpace.single i (1 : ℝ) ∈ P := fun k ↦ by
            rw [PiLp.smul_apply, smul_eq_mul]
            dsimp [EuclideanSpace.single]
            rw [Pi.single_apply]
            split_ifs <;> positivity
          have hgt := hL_gt _ hmemP
          rw [map_smul, smul_eq_mul] at hgt
          have heq_mul : r * c i = -(|β| + 1) := by
            dsimp [r, c]
            rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ (show c i ≠ 0 by linarith)]
          linarith [neg_abs_le β]
        have hL_eq : ∀ y : E, L y = ∑ i : Fin m, c i * y i := fun y ↦ by
          have hy : y = ∑ i : Fin m, y i • EuclideanSpace.single i (1 : ℝ) := by
            apply PiLp.ext; intro k
            simp [EuclideanSpace.single, Pi.single_apply]
          conv_lhs => rw [hy, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        obtain ⟨ψ₀, hψ₀S⟩ := hS_ne
        have hsum_pos : 0 < ∑ i : Fin m, c i := by
          rcases (Finset.sum_nonneg fun i _ ↦ hc_nonneg i).eq_or_lt with h0 | hpos
          · have hc0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), c i = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hc_nonneg i).1 h0.symm
            have hlt0 := hL_lt (Φ ψ₀) (mem_image_of_mem Φ hψ₀S)
            rw [hL_eq] at hlt0
            simp only [hc0 _ (Finset.mem_univ _), zero_mul, Finset.sum_const_zero] at hlt0
            linarith
          · exact hpos
        let Csum : ℝ := ∑ i : Fin m, c i
        let w : Fin m → ℝ := fun i ↦ c i / Csum
        have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i := fun i _ ↦
          div_nonneg (hc_nonneg i) hsum_pos.le
        have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), w i = 1 := by
          simp only [w, ← Finset.sum_div, Csum, div_self hsum_pos.ne']
        let z_bar : V := ∑ i ∈ (Finset.univ : Finset (Fin m)), w i • (e i).1.1
        have hz_bar_mem : z_bar ∈ K₀ := hK₀_conv.sum_mem hw_nonneg hw_sum fun i _ ↦ (e i).1.2
        obtain ⟨ζ_bar, hζ_bar_mem, hζ_bar_eq⟩ :=
          TauCeti.exists_mem_clarkeSubdiff_apply_eq isOpen_univ hj.locallyLipschitzOn
            (mem_univ (M u)) (M z_bar - M u)
        let ψ_bar : WeakDual ℝ X := (WeakDual.toStrongDual).symm ζ_bar
        have hψ_bar_S : ψ_bar ∈ S := by simpa [S, ψ_bar] using hζ_bar_mem
        have hL_bar : L (Φ ψ_bar) < α := hL_lt (Φ ψ_bar) (mem_image_of_mem Φ hψ_bar_S)
        rw [hL_eq] at hL_bar
        have hdiv_bar : ∑ i : Fin m, w i * Ψ (e i).1.1 ζ_bar < α / Csum := by
          have heq_w : ∑ i : Fin m, w i * Ψ (e i).1.1 ζ_bar =
              (∑ i : Fin m, c i * (Φ ψ_bar) i) / Csum := by
            simp only [w, hΦ_apply, ψ_bar, WeakDual.toStrongDual.apply_symm_apply,
              div_mul_eq_mul_div, Finset.sum_div]
          rw [heq_w]; exact (div_lt_div_iff_of_pos_right hsum_pos).2 hL_bar
        have hφ_jensen : φ z_bar ≤ ∑ i : Fin m, w i * φ (e i).1.1 := by
          simpa [z_bar, smul_eq_mul] using
            ConvexOn.map_sum_le hφ_conv hw_nonneg hw_sum fun _ _ ↦ mem_univ _
        have hlin_sum : (A u - f) (z_bar - u) + (M.precomp ℝ ζ_bar) (z_bar - u) =
            ∑ i : Fin m, w i *
              ((A u - f) ((e i).1.1 - u) + (M.precomp ℝ ζ_bar) ((e i).1.1 - u)) := by
          have hz_sub : z_bar - u = ∑ i : Fin m, w i • ((e i).1.1 - u) := by
            simp only [z_bar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
              one_smul]
          rw [hz_sub, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_smul, smul_eq_mul]; ring
        have hΨ_le : Ψ z_bar ζ_bar ≤ ∑ i : Fin m, w i * Ψ (e i).1.1 ζ_bar := by
          have hconst_u : φ u = ∑ i : Fin m, w i * φ u := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
          have hsum_split : ∑ i : Fin m, w i * Ψ (e i).1.1 ζ_bar =
              (∑ i : Fin m, w i *
                ((A u - f) ((e i).1.1 - u) + (M.precomp ℝ ζ_bar) ((e i).1.1 - u))) +
                (∑ i : Fin m, w i * φ (e i).1.1) - (∑ i : Fin m, w i * φ u) := by
            simp only [Ψ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          dsimp only [Ψ]; linarith
        have hdir_bar := hdir z_bar hz_bar_mem
        have hΨ_bar_eq : Ψ z_bar ζ_bar =
            (A u - f) (z_bar - u) + φ z_bar - φ u +
              TauCeti.clarkeDirDeriv j (M u) (M z_bar - M u) := by
          dsimp only [Ψ]
          rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp,
            Function.comp_apply, map_sub M, hζ_bar_eq]
        have hα_div_neg : α / Csum < 0 := div_neg_of_neg_of_pos hα_neg hsum_pos
        linarith
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨y, ⟨ψ, hψS, rfl⟩, hyP⟩ := hdisj
        refine ⟨ψ, hψS, Set.mem_iInter₂.2 fun z hzt ↦ ?_⟩
        have h0 := hyP (e.symm ⟨⟨z, z.2⟩, hzt⟩)
        rw [hΦ_apply, e.apply_symm_apply] at h0
        exact h0
  have hinter : (S ∩ ⋂ z : K₀, F z).Nonempty := by
    by_contra hempty
    push Not at hempty
    obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subfamily_closed F hF_closed
      (Set.disjoint_iff_inter_eq_empty.2 hempty)
    exact (hfin t).ne_empty (Set.disjoint_iff_inter_eq_empty.1 ht)
  obtain ⟨ψ_star, hψ_star_S, hψ_star_all⟩ := hinter
  refine ⟨WeakDual.toStrongDual ψ_star, hψ_star_S, fun z hz ↦ ?_⟩
  exact Set.mem_iInter.1 hψ_star_all ⟨z, hz⟩

/-- Equivalence of `Problem 1` (`IsQVHVISol`) and `Problem 2` (`IsAdjointQVHVISol`)
(`\label{mainproblem1}` ↔ `\label{mainproblem2}`, Step 1 of `Theorem 1`). -/
theorem isQVHVISol_iff_isAdjointQVHVISol
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set V} {A : V → StrongDual ℝ V} {M : V →L[ℝ] X}
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    {j : X → ℝ} (hj : LocallyLipschitz j)
    {K : V → Set V} (hK_conv : ∀ u ∈ C, Convex ℝ (K u))
    {f : StrongDual ℝ V} {u : V} :
    IsQVHVISol C A M φ j K f u ↔ IsAdjointQVHVISol C A M φ j K f u := by
  refine ⟨fun ⟨huC, huK, hdir⟩ ↦ ⟨huC, huK,
      exists_mem_clarkeSubdiff_forall_nonneg hφ_conv hj (hK_conv u huC) hdir⟩,
    fun ⟨huC, huK, w, hw, hadj⟩ ↦ ⟨huC, huK, fun z hz ↦ ?_⟩⟩
  have hle : (M.precomp ℝ w) (z - u) ≤ TauCeti.clarkeDirDeriv j (M u) (M z - M u) := by
    rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ← map_sub]
    exact hw (M (z - u))
  linarith [hadj z hz]

end MinimaxStep1

/-! ### Steps 2–6: Existence (`Theorem 1`) and solution-set compactness (`Theorem 2`) -/

section ExistenceAndCompactness

/-- Uniform a priori norm bound for variational inequality solutions `u ∈ K v`
with `‖w‖ ≤ α + β * ‖M‖ * max R₁ ‖u‖` (covering both `P(v, w)` on `D` and `Problem 2`). -/
private lemma norm_le_of_aux_vi_bound
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : V → StrongDual ℝ V} {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A)
    {M : V →L[ℝ] X} {φ : V → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hminor : ∀ y : V, -c₁ * ‖y‖ - c₂ ≤ φ y)
    {f : StrongDual ℝ V} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hH0 : β * ‖M‖ ^ 2 < m)
    {BQ BA Cφ : ℝ} (hBQ : 0 ≤ BQ) (hBA : 0 ≤ BA)
    {w : StrongDual ℝ X} {z₀ u : V} (hz₀_norm : ‖z₀‖ ≤ BQ) (hAz₀_norm : ‖A z₀‖ ≤ BA)
    (hφz₀_le : φ z₀ ≤ Cφ)
    (hvi : 0 ≤ (A u - f) (z₀ - u) + φ z₀ - φ u + (M.precomp ℝ w) (z₀ - u))
    {R₁ : ℝ}
    (hR₁_gt : BQ + max 1 (((BA + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ) +
      max 0 (Cφ + c₁ * BQ + c₂)) / (m - β * ‖M‖ ^ 2)) < R₁)
    (hw_norm : ‖w‖ ≤ α + β * ‖M‖ * max R₁ ‖u‖) :
    ‖u‖ ≤ R₁ := by
  have hgap_pos : 0 < m - β * ‖M‖ ^ 2 := sub_pos.2 hH0
  have hm_pos : 0 < m := lt_of_le_of_lt (mul_nonneg hβ (sq_nonneg ‖M‖)) hH0
  let B₁ : ℝ := BA + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ
  let B₂ : ℝ := Cφ + c₁ * BQ + c₂
  let R₀ : ℝ := BQ + max 1 ((max B₁ 0 + max B₂ 0) / (m - β * ‖M‖ ^ 2))
  have hB₁_nonneg : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hR₀_lt : R₀ < R₁ := by
    dsimp [R₀]; rw [max_eq_left hB₁_nonneg, max_comm B₂ 0]; exact hR₁_gt
  by_contra hnot
  push Not at hnot
  have htri_u : ‖u‖ ≤ ‖u - z₀‖ + ‖z₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (u - z₀) z₀
  have hmax_u : max R₁ ‖u‖ = ‖u‖ := max_eq_right hnot.le
  have hsm_u : m * ‖u - z₀‖ ^ 2 ≤ (A u - A z₀) (u - z₀) :=
    Variational.isStronglyMonotoneDualOp_iff.1 hsm u z₀
  have hvi_neg : (A u - f) (u - z₀) + (M.precomp ℝ w) (u - z₀) ≤ φ z₀ - φ u := by
    rw [show z₀ - u = -(u - z₀) from (neg_sub u z₀).symm, map_neg, map_neg] at hvi
    linarith
  have hsplit_A : (A u - A z₀) (u - z₀) =
      (A u - f) (u - z₀) + (M.precomp ℝ w) (u - z₀) + (f - A z₀ - M.precomp ℝ w) (u - z₀) := by
    simp only [sub_apply]; ring
  have hdual_le : (f - A z₀ - M.precomp ℝ w) (u - z₀) ≤
      ‖f - A z₀ - M.precomp ℝ w‖ * ‖u - z₀‖ :=
    (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using (f - A z₀ - M.precomp ℝ w).le_opNorm (u - z₀))
  have hop_w : ‖M.precomp ℝ w‖ ≤ ‖w‖ * ‖M‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg w) (norm_nonneg M))
      fun v ↦ ?_
    rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    exact (w.le_opNorm (M v)).trans
      ((mul_le_mul_of_nonneg_left (M.le_opNorm v) (norm_nonneg w)).trans_eq (by ring))
  have hw_norm' : ‖w‖ ≤ α + β * ‖M‖ * (‖u - z₀‖ + BQ) := by
    rw [hmax_u] at hw_norm
    exact hw_norm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hβ (norm_nonneg M))))
  have hop_le : ‖f - A z₀ - M.precomp ℝ w‖ ≤
      BA + ‖f‖ + (α + β * ‖M‖ * (‖u - z₀‖ + BQ)) * ‖M‖ := by
    calc ‖f - A z₀ - M.precomp ℝ w‖
        ≤ ‖f - A z₀‖ + ‖M.precomp ℝ w‖ := norm_sub_le _ _
      _ ≤ (‖f‖ + ‖A z₀‖) + ‖w‖ * ‖M‖ := add_le_add (norm_sub_le _ _) hop_w
      _ ≤ (‖f‖ + BA) + (α + β * ‖M‖ * (‖u - z₀‖ + BQ)) * ‖M‖ :=
          add_le_add (add_le_add le_rfl hAz₀_norm)
            (mul_le_mul_of_nonneg_right hw_norm' (norm_nonneg M))
      _ = BA + ‖f‖ + (α + β * ‖M‖ * (‖u - z₀‖ + BQ)) * ‖M‖ := by ring
  have hminor_u : -φ u ≤ c₁ * (‖u - z₀‖ + BQ) + c₂ := by
    have hm1 := hminor u
    have hc1_norm : c₁ * ‖u‖ ≤ c₁ * (‖u - z₀‖ + BQ) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₁
    linarith
  have hquad : (m - β * ‖M‖ ^ 2) * ‖u - z₀‖ ^ 2 ≤ B₁ * ‖u - z₀‖ + B₂ := by
    have h1 : m * ‖u - z₀‖ ^ 2 ≤
        (BA + ‖f‖ + (α + β * ‖M‖ * (‖u - z₀‖ + BQ)) * ‖M‖) * ‖u - z₀‖ +
          Cφ + (c₁ * (‖u - z₀‖ + BQ) + c₂) := by
      have hmul_op : ‖f - A z₀ - M.precomp ℝ w‖ * ‖u - z₀‖ ≤
          (BA + ‖f‖ + (α + β * ‖M‖ * (‖u - z₀‖ + BQ)) * ‖M‖) * ‖u - z₀‖ :=
        mul_le_mul_of_nonneg_right hop_le (norm_nonneg _)
      linarith
    have h2 : (α + β * ‖M‖ * (‖u - z₀‖ + BQ)) * ‖M‖ * ‖u - z₀‖ =
        α * ‖M‖ * ‖u - z₀‖ + (β * ‖M‖ ^ 2 * ‖u - z₀‖) * ‖u - z₀‖ +
          β * ‖M‖ ^ 2 * BQ * ‖u - z₀‖ := by ring
    have h4 : (m - β * ‖M‖ ^ 2) * ‖u - z₀‖ ^ 2 =
        m * ‖u - z₀‖ ^ 2 - (β * ‖M‖ ^ 2 * ‖u - z₀‖) * ‖u - z₀‖ := by ring
    dsimp only [B₁, B₂]
    linarith
  have hdiff_le := quadratic_bound_le_of_pos hgap_pos (norm_nonneg _) hquad
  have hu_le_R₀ : ‖u‖ ≤ R₀ := by
    have hsum := htri_u.trans (add_le_add hdiff_le hz₀_norm)
    dsimp only [R₀]; linarith
  linarith

private lemma isClosed_and_convex_prod_ball
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : Set V} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (R₁ R : ℝ) :
    IsClosed {p : V × W | p.1 ∈ C ∧ ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R} ∧
      Convex ℝ {p : V × W | p.1 ∈ C ∧ ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R} := by
  refine ⟨?_, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ⟨hC_conv hp₁.1 hp₂.1 ha hb hab, ?_, ?_⟩⟩
  · have heq : {p : V × W | p.1 ∈ C ∧ ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R} =
        (Prod.fst ⁻¹' C) ∩ ((Prod.fst ⁻¹' closedBall 0 R₁) ∩ (Prod.snd ⁻¹' closedBall 0 R)) := by
      ext p; simp
    rw [heq]; exact (hC_closed.preimage continuous_fst).inter
      ((isClosed_closedBall.preimage continuous_fst).inter
        (isClosed_closedBall.preimage continuous_snd))
  · calc ‖(a • p₁ + b • p₂).1‖ ≤ ‖a • p₁.1‖ + ‖b • p₂.1‖ := norm_add_le _ _
      _ = a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R₁ + b * R₁ := add_le_add (mul_le_mul_of_nonneg_left hp₁.2.1 ha)
          (mul_le_mul_of_nonneg_left hp₂.2.1 hb)
      _ = R₁ := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • p₁ + b • p₂).2‖ ≤ ‖a • p₁.2‖ + ‖b • p₂.2‖ := norm_add_le _ _
      _ = a * ‖p₁.2‖ + b * ‖p₂.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hp₁.2.2 ha)
          (mul_le_mul_of_nonneg_left hp₂.2.2 hb)
      _ = R := by rw [← add_mul, hab, one_mul]

/-- **Existence theorem (`Theorem \label{Theorem1}`)** for the elliptic
quasi-variational-hemivariational inequality: under hypotheses `H(A)`,
`H(C)`, `H(j)`, `H(K)`, `H(M)`, `H(\varphi)`, `H(f)`, `(H_0)`, and boundedness of `φ` from above
on the witness set `Q` (`hφQ`), `Problem 1` admits a solution `u ∈ C`. -/
theorem exists_isQVHVISol
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {C : Set V} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : V → StrongDual ℝ V} (hA : Variational.IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A)
    {M : V →L[ℝ] X} (hM : IsCompactOperator M)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {j : X → ℝ} (hj_lip : LocallyLipschitz j)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hj_growth : ∀ x : X, ∀ ζ ∈ TauCeti.clarkeSubdiff j x, ‖ζ‖ ≤ α + β * ‖x‖)
    {K : V → Set V} (hK_sub : ∀ u ∈ C, K u ⊆ C)
    (hK_ne : ∀ u ∈ C, (K u).Nonempty) (hK_closed : ∀ u ∈ C, IsClosed (K u))
    (hK_conv : ∀ u ∈ C, Convex ℝ (K u))
    (hK_mosco : ∀ {v : ℕ → V} {v₀ : V}, (∀ n, v n ∈ C) → v₀ ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ V (v n)) atTop (𝓝 (toWeakSpace ℝ V v₀)) →
        Variational.SetTendstoMosco (fun n ↦ K (v n)) (K v₀))
    {Q : Set V} (hQ_bdd : IsBounded Q) (hKQ : ∀ u ∈ C, (K u ∩ Q).Nonempty)
    (hφQ : BddAbove (φ '' Q))
    (f : StrongDual ℝ V) (hH0 : β * ‖M‖ ^ 2 < m) :
    ∃ u : V, IsQVHVISol C A M φ j K f u := by
  classical
  have hm_pos : 0 < m := lt_of_le_of_lt (mul_nonneg hβ (sq_nonneg ‖M‖)) hH0
  obtain ⟨BQ, hBQ_mem⟩ := isBounded_iff_forall_norm_le.1 hQ_bdd
  obtain ⟨BA, hBA_mem⟩ := isBounded_iff_forall_norm_le.1
    (Variational.isBoundedDualOp_iff.1 hA.isBoundedDualOp hQ_bdd)
  obtain ⟨Cφ, hCφ_mem⟩ := hφQ
  obtain ⟨c₁, c₂, hc₁, hminor⟩ :=
    Variational.exists_linear_lower_bound_of_convexOn_univ hφ_conv hφ_lsc
  set BQ' : ℝ := max BQ 0
  set BA' : ℝ := max BA 0
  let R₁ : ℝ := BQ' + max 1 (((BA' + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ') +
    max 0 (Cφ + c₁ * BQ' + c₂)) / (m - β * ‖M‖ ^ 2)) + 1
  have hR₁_pos : 0 < R₁ := by
    have : 0 ≤ BQ' := le_max_right BQ 0
    have : (1 : ℝ) ≤ max 1 (((BA' + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ') +
      max 0 (Cφ + c₁ * BQ' + c₂)) / (m - β * ‖M‖ ^ 2)) := le_max_left _ _
    dsimp [R₁]; linarith
  let R₂ : ℝ := ‖M‖ * R₁
  have hR₂_nonneg : 0 ≤ R₂ := mul_nonneg (norm_nonneg M) hR₁_pos.le
  let R : ℝ := α + β * R₂
  have hR_nonneg : 0 ≤ R := add_nonneg hα (mul_nonneg hβ hR₂_nonneg)
  let F : X → Set (StrongDual ℝ X) := fun z ↦ TauCeti.clarkeSubdiff j (radialRetract R₂ z)
  have hF_ne : ∀ z : X, (F z).Nonempty := fun z ↦
    TauCeti.nonempty_clarkeSubdiff isOpen_univ hj_lip.locallyLipschitzOn (mem_univ _)
  have hF_closed : ∀ z : X, IsClosed (F z) := fun z ↦ TauCeti.isClosed_clarkeSubdiff j _
  have hF_conv : ∀ z : X, Convex ℝ (F z) := fun z ↦ TauCeti.convex_clarkeSubdiff j _
  have hF_bound : ∀ z : X, ∀ w ∈ F z, ‖w‖ ≤ R := fun z w hw ↦ by
    calc ‖w‖ ≤ α + β * ‖radialRetract R₂ z‖ := hj_growth _ w hw
      _ ≤ α + β * R₂ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (norm_radialRetract_le hR₂_nonneg z) hβ)
      _ = R := rfl
  let D : Set (V × StrongDual ℝ X) :=
    {p : V × StrongDual ℝ X | p.1 ∈ C ∧ ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R}
  have hD_ne : D.Nonempty := by
    obtain ⟨u₀, hu₀C⟩ := hC_ne
    obtain ⟨z₀, hz₀K, hz₀Q⟩ := hKQ u₀ hu₀C
    have hz₀_norm : ‖z₀‖ ≤ R₁ := by
      have : ‖z₀‖ ≤ BQ' := (hBQ_mem z₀ hz₀Q).trans (le_max_left BQ 0)
      have : (1 : ℝ) ≤ max 1 (((BA' + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ') +
        max 0 (Cφ + c₁ * BQ' + c₂)) / (m - β * ‖M‖ ^ 2)) := le_max_left _ _
      dsimp [R₁]; linarith
    exact ⟨(z₀, 0), hK_sub u₀ hu₀C hz₀K, hz₀_norm, by simpa using hR_nonneg⟩
  have hD_bdd : IsBounded D := by
    refine isBounded_iff_forall_norm_le.2 ⟨max R₁ R, fun p hp ↦ ?_⟩
    rw [Prod.norm_def]
    exact max_le (hp.2.1.trans (le_max_left R₁ R)) (hp.2.2.trans (le_max_right R₁ R))
  obtain ⟨hD_closed, hD_conv⟩ :=
    isClosed_and_convex_prod_ball (W := StrongDual ℝ X) hC_closed hC_conv R₁ R
  have hp_ex : ∀ q : V × StrongDual ℝ X, q.1 ∈ C →
      ∃! u : V, Variational.IsFirstKindVISol (K q.1) A φ (f - M.precomp ℝ q.2) u := fun q hqC ↦
    Variational.existsUnique_isFirstKindVISol hV (hK_ne q.1 hqC) (hK_closed q.1 hqC)
      (hK_conv q.1 hqC) hA hsm hm_pos hφ_conv hφ_lsc (f - M.precomp ℝ q.2)
  let p : V × StrongDual ℝ X → V := fun q ↦
    if hqC : q.1 ∈ C then (hp_ex q hqC).choose else 0
  have hp_spec : ∀ {q : V × StrongDual ℝ X}, q.1 ∈ C →
      Variational.IsFirstKindVISol (K q.1) A φ (f - M.precomp ℝ q.2) (p q) := fun {q} hqC ↦ by
    dsimp only [p]; rw [dite_eq_left hqC]; exact (hp_ex q hqC).choose_spec.1
  have hp_norm_le : ∀ {q : V × StrongDual ℝ X}, q ∈ D → ‖p q‖ ≤ R₁ := fun {q} hqD ↦ by
    obtain ⟨_, hvi_p⟩ := Variational.isFirstKindVISol_iff.1 (hp_spec hqD.1)
    obtain ⟨z₀, hz₀K, hz₀Q⟩ := hKQ q.1 hqD.1
    have hvi0 :
        0 ≤ (A (p q) - f) (z₀ - p q) + φ z₀ - φ (p q) + (M.precomp ℝ q.2) (z₀ - p q) := by
      have h := hvi_p z₀ hz₀K
      simp only [sub_apply] at h ⊢; linarith
    have hw_le : ‖q.2‖ ≤ α + β * ‖M‖ * max R₁ ‖p q‖ := by
      refine hqD.2.2.trans ?_
      dsimp only [R, R₂]
      rw [← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left R₁ _)
        (mul_nonneg hβ (norm_nonneg M)))
    exact norm_le_of_aux_vi_bound hsm hc₁ hminor hα hβ hH0 (le_max_right BQ 0) (le_max_right BA 0)
      ((hBQ_mem z₀ hz₀Q).trans (le_max_left BQ 0))
      ((hBA_mem (A z₀) (mem_image_of_mem A hz₀Q)).trans (le_max_left BA 0))
      (hCφ_mem (mem_image_of_mem φ hz₀Q)) hvi0 (by dsimp [R₁]; linarith) hw_le
  have hp_seq_cont : ∀ {q : ℕ → V × StrongDual ℝ X} {q₀ : V × StrongDual ℝ X},
      (∀ n, q n ∈ D) → q₀ ∈ D →
      Tendsto (fun n ↦ toWeakSpace ℝ (V × StrongDual ℝ X) (q n)) atTop
        (𝓝 (toWeakSpace ℝ (V × StrongDual ℝ X) q₀)) →
      Tendsto (fun n ↦ p (q n)) atTop (𝓝 (p q₀)) := fun {q} {q₀} hqD hq₀D hq_weak ↦ by
    have hprod := Variational.tendsto_toWeakSpace_prod_iff.1 hq_weak
    have hMosco : Variational.SetTendstoMosco (fun n ↦ K (q n).1) (K q₀.1) :=
      hK_mosco (fun n ↦ (hqD n).1) hq₀D.1 hprod.1
    have hg_lim : Tendsto (fun n ↦ f - M.precomp ℝ (q n).2) atTop
        (𝓝 (f - M.precomp ℝ q₀.2)) :=
      tendsto_const_nhds.sub
        (tendsto_precomp_of_isCompactOperator_of_tendsto_toWeakSpace hM hprod.2)
    exact Variational.tendsto_of_isFirstKindVISol_of_setTendstoMosco hV hMosco hA hsm hm_pos
      hφ_conv hφ_lsc hg_lim (fun n ↦ hp_spec (hqD n).1) (hp_spec hq₀D.1)
  let Λ : V × StrongDual ℝ X → Set (V × StrongDual ℝ X) := fun q ↦
    {r : V × StrongDual ℝ X | r.1 = p q ∧ r.2 ∈ F (M (p q))}
  have hΛ_ne : ∀ q ∈ D, (Λ q).Nonempty := fun q _ ↦
    let ⟨w, hw⟩ := hF_ne (M (p q)); ⟨(p q, w), rfl, hw⟩
  have hΛ_sub : ∀ q ∈ D, Λ q ⊆ D := fun q hqD r hr ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [hr.1]; exact hK_sub q.1 hqD.1 (Variational.isFirstKindVISol_iff.1 (hp_spec hqD.1)).1
    · rw [hr.1]; exact hp_norm_le hqD
    · exact hF_bound (M (p q)) r.2 hr.2
  have hΛ_closed : ∀ q ∈ D, IsClosed (Λ q) := fun q _ ↦ by
    have heq : Λ q = (Prod.fst ⁻¹' {p q}) ∩ (Prod.snd ⁻¹' F (M (p q))) := by
      ext r; simp [Λ]
    rw [heq]
    exact (isClosed_singleton.preimage continuous_fst).inter
      ((hF_closed (M (p q))).preimage continuous_snd)
  have hΛ_conv : ∀ q ∈ D, Convex ℝ (Λ q) := fun q _ r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ by
    refine ⟨?_, hF_conv (M (p q)) hr₁.2 hr₂.2 ha hb hab⟩
    change a • r₁.1 + b • r₂.1 = p q
    rw [hr₁.1, hr₂.1, ← add_smul, hab, one_smul]
  have hG_wseq : TauCeti.IsWeakSeqClosed
      {pair : (V × StrongDual ℝ X) × (V × StrongDual ℝ X) | pair.1 ∈ D ∧ pair.2 ∈ Λ pair.1} := by
    rw [Variational.isWeakSeqClosed_prod_iff]
    intro q r q₀ r₀ hmem hq_weak hr_weak
    have hq₀D : q₀ ∈ D :=
      (TauCeti.isWeakSeqClosed_iff.1 (hD_closed.isWeakSeqClosed_of_convex hD_conv))
        (fun n ↦ (hmem n).1) hq_weak
    have hp_lim : Tendsto (fun n ↦ p (q n)) atTop (𝓝 (p q₀)) :=
      hp_seq_cont (fun n ↦ (hmem n).1) hq₀D hq_weak
    have hr₁_eq : ∀ n, (r n).1 = p (q n) := fun n ↦ (hmem n).2.1
    have hr₁_lim : Tendsto (fun n ↦ (r n).1) atTop (𝓝 (p q₀)) := by
      simpa only [hr₁_eq] using hp_lim
    have hr_prod := Variational.tendsto_toWeakSpace_prod_iff.1 hr_weak
    have hr₀₁_eq : r₀.1 = p q₀ := (toWeakSpace ℝ V).injective <|
      tendsto_nhds_unique hr_prod.1 (((toWeakSpaceCLM ℝ V).continuous.tendsto (p q₀)).comp hr₁_lim)
    have hret_lim : Tendsto (fun n ↦ radialRetract R₂ (M (p (q n)))) atTop
        (𝓝 (radialRetract R₂ (M (p q₀)))) :=
      ((continuous_radialRetract hR₂_nonneg).tendsto _).comp ((M.continuous.tendsto _).comp hp_lim)
    have hr₀₂_mem : r₀.2 ∈ F (M (p q₀)) :=
      mem_clarkeSubdiff_of_tendsto_norm_of_tendsto_toWeakSpace hj_lip hret_lim
        (fun n ↦ (hmem n).2.2) hr_prod.2
    exact ⟨hq₀D, hr₀₁_eq, hr₀₂_mem⟩
  have hVX_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (V × StrongDual ℝ X)) :=
    Prod.surjective_inclusionInDoubleDual hV
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hX)
  obtain ⟨⟨u_star, w_star⟩, hstar_D, hstar_fix⟩ :=
    Variational.exists_fixedPt_of_isWeakSeqClosed_graph hVX_refl hD_ne hD_bdd hD_closed hD_conv
      hΛ_ne hΛ_closed hΛ_conv hΛ_sub hG_wseq
  have hu_eq : u_star = p (u_star, w_star) := hstar_fix.1
  have hw_F : w_star ∈ F (M (p (u_star, w_star))) := hstar_fix.2
  have hu_norm : ‖u_star‖ ≤ R₁ := hstar_D.2.1
  have hMu_norm : ‖M u_star‖ ≤ R₂ := by
    calc ‖M u_star‖ ≤ ‖M‖ * ‖u_star‖ := M.le_opNorm u_star
      _ ≤ ‖M‖ * R₁ := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg M)
      _ = R₂ := rfl
  have hw_sub : w_star ∈ TauCeti.clarkeSubdiff j (M u_star) := by
    have hw_F' : w_star ∈ TauCeti.clarkeSubdiff j (radialRetract R₂ (M u_star)) := by
      simpa only [F, ← hu_eq] using hw_F
    rwa [radialRetract_of_norm_le hMu_norm] at hw_F'
  obtain ⟨hstar_K, hstar_vi⟩ := Variational.isFirstKindVISol_iff.1 (hp_spec hstar_D.1)
  rw [← hu_eq] at hstar_K hstar_vi
  refine ⟨u_star, (isQVHVISol_iff_isAdjointQVHVISol hφ_conv hj_lip hK_conv).2
    ⟨hstar_D.1, hstar_K, w_star, hw_sub, fun z hz ↦ ?_⟩⟩
  have h := hstar_vi z hz
  simp only [sub_apply] at h ⊢; linarith

/-- Corollary of `exists_isQVHVISol` when `closure Q` is compact (for example `Q = {z₀}`). -/
theorem exists_isQVHVISol_of_isCompact_closure
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {C : Set V} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : V → StrongDual ℝ V} (hA : Variational.IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A)
    {M : V →L[ℝ] X} (hM : IsCompactOperator M)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {j : X → ℝ} (hj_lip : LocallyLipschitz j)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hj_growth : ∀ x : X, ∀ ζ ∈ TauCeti.clarkeSubdiff j x, ‖ζ‖ ≤ α + β * ‖x‖)
    {K : V → Set V} (hK_sub : ∀ u ∈ C, K u ⊆ C)
    (hK_ne : ∀ u ∈ C, (K u).Nonempty) (hK_closed : ∀ u ∈ C, IsClosed (K u))
    (hK_conv : ∀ u ∈ C, Convex ℝ (K u))
    (hK_mosco : ∀ {v : ℕ → V} {v₀ : V}, (∀ n, v n ∈ C) → v₀ ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ V (v n)) atTop (𝓝 (toWeakSpace ℝ V v₀)) →
        Variational.SetTendstoMosco (fun n ↦ K (v n)) (K v₀))
    {Q : Set V} (hQ_cpt : IsCompact (closure Q)) (hKQ : ∀ u ∈ C, (K u ∩ Q).Nonempty)
    (f : StrongDual ℝ V) (hH0 : β * ‖M‖ ^ 2 < m) :
    ∃ u : V, IsQVHVISol C A M φ j K f u := by
  have : CompleteSpace V := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hV
  have hφ_cont : Continuous φ :=
    Variational.continuous_of_convexOn_univ_of_lowerSemicontinuous hφ_conv hφ_lsc
  exact exists_isQVHVISol hV hX hC_ne hC_closed hC_conv hA hsm hM hφ_conv hφ_lsc hj_lip hα hβ
    hj_growth hK_sub hK_ne hK_closed hK_conv hK_mosco (hQ_cpt.isBounded.subset subset_closure) hKQ
    ((hQ_cpt.image hφ_cont).bddAbove.mono (image_mono subset_closure)) f hH0

/-- **Solution-set nonemptiness and compactness (`Theorem \label{Theorem2}`)** for the elliptic
quasi-variational-hemivariational inequality: under the hypotheses of
`Theorem 1`, `{u : V | IsQVHVISol C A M φ j K f u}` is a nonempty and norm-compact subset of `V`.
-/
theorem nonempty_and_isCompact_isQVHVISol
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {C : Set V} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : V → StrongDual ℝ V} (hA : Variational.IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A)
    {M : V →L[ℝ] X} (hM : IsCompactOperator M)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {j : X → ℝ} (hj_lip : LocallyLipschitz j)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hj_growth : ∀ x : X, ∀ ζ ∈ TauCeti.clarkeSubdiff j x, ‖ζ‖ ≤ α + β * ‖x‖)
    {K : V → Set V} (hK_sub : ∀ u ∈ C, K u ⊆ C)
    (hK_ne : ∀ u ∈ C, (K u).Nonempty) (hK_closed : ∀ u ∈ C, IsClosed (K u))
    (hK_conv : ∀ u ∈ C, Convex ℝ (K u))
    (hK_mosco : ∀ {v : ℕ → V} {v₀ : V}, (∀ n, v n ∈ C) → v₀ ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ V (v n)) atTop (𝓝 (toWeakSpace ℝ V v₀)) →
        Variational.SetTendstoMosco (fun n ↦ K (v n)) (K v₀))
    {Q : Set V} (hQ_bdd : IsBounded Q) (hKQ : ∀ u ∈ C, (K u ∩ Q).Nonempty)
    (hφQ : BddAbove (φ '' Q))
    (f : StrongDual ℝ V) (hH0 : β * ‖M‖ ^ 2 < m) :
    let S : Set V := {u : V | IsQVHVISol C A M φ j K f u}
    S.Nonempty ∧ IsCompact S := by
  classical
  intro S
  have : CompleteSpace V := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hV
  have hφ_cont : Continuous φ :=
    Variational.continuous_of_convexOn_univ_of_lowerSemicontinuous hφ_conv hφ_lsc
  have hS_ne : S.Nonempty := exists_isQVHVISol hV hX hC_ne hC_closed hC_conv hA hsm hM hφ_conv
    hφ_lsc hj_lip hα hβ hj_growth hK_sub hK_ne hK_closed hK_conv hK_mosco hQ_bdd hKQ hφQ f hH0
  have hm_pos : 0 < m := lt_of_le_of_lt (mul_nonneg hβ (sq_nonneg ‖M‖)) hH0
  obtain ⟨BQ, hBQ_mem⟩ := isBounded_iff_forall_norm_le.1 hQ_bdd
  obtain ⟨BA, hBA_mem⟩ := isBounded_iff_forall_norm_le.1
    (Variational.isBoundedDualOp_iff.1 hA.isBoundedDualOp hQ_bdd)
  obtain ⟨Cφ, hCφ_mem⟩ := hφQ
  obtain ⟨c₁, c₂, hc₁, hminor⟩ :=
    Variational.exists_linear_lower_bound_of_convexOn_univ hφ_conv hφ_lsc
  set BQ' : ℝ := max BQ 0
  set BA' : ℝ := max BA 0
  let R₁ : ℝ := BQ' + max 1 (((BA' + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ') +
    max 0 (Cφ + c₁ * BQ' + c₂)) / (m - β * ‖M‖ ^ 2)) + 1
  have hR₁_pos : 0 < R₁ := by
    have : 0 ≤ BQ' := le_max_right BQ 0
    have : (1 : ℝ) ≤ max 1 (((BA' + ‖f‖ + α * ‖M‖ + c₁ + β * ‖M‖ ^ 2 * BQ') +
      max 0 (Cφ + c₁ * BQ' + c₂)) / (m - β * ‖M‖ ^ 2)) := le_max_left _ _
    dsimp [R₁]; linarith
  let R : ℝ := α + β * (‖M‖ * R₁)
  let D : Set (V × StrongDual ℝ X) :=
    {q : V × StrongDual ℝ X | q.1 ∈ C ∧ ‖q.1‖ ≤ R₁ ∧ ‖q.2‖ ≤ R}
  have hD_bdd : IsBounded D := by
    refine isBounded_iff_forall_norm_le.2 ⟨max R₁ R, fun q hq ↦ ?_⟩
    rw [Prod.norm_def]
    exact max_le (hq.2.1.trans (le_max_left R₁ R)) (hq.2.2.trans (le_max_right R₁ R))
  obtain ⟨hD_closed, hD_conv⟩ :=
    isClosed_and_convex_prod_ball (W := StrongDual ℝ X) hC_closed hC_conv R₁ R
  have hp_ex : ∀ q : V × StrongDual ℝ X, q.1 ∈ C →
      ∃! u : V, Variational.IsFirstKindVISol (K q.1) A φ (f - M.precomp ℝ q.2) u := fun q hqC ↦
    Variational.existsUnique_isFirstKindVISol hV (hK_ne q.1 hqC) (hK_closed q.1 hqC)
      (hK_conv q.1 hqC) hA hsm hm_pos hφ_conv hφ_lsc (f - M.precomp ℝ q.2)
  let p : V × StrongDual ℝ X → V := fun q ↦
    if hqC : q.1 ∈ C then (hp_ex q hqC).choose else 0
  have hp_spec : ∀ {q : V × StrongDual ℝ X}, q.1 ∈ C →
      Variational.IsFirstKindVISol (K q.1) A φ (f - M.precomp ℝ q.2) (p q) := fun {q} hqC ↦ by
    dsimp only [p]; rw [dite_eq_left hqC]; exact (hp_ex q hqC).choose_spec.1
  have hp_eq_of_sol : ∀ {q : V × StrongDual ℝ X} {u : V}, q.1 ∈ C →
      Variational.IsFirstKindVISol (K q.1) A φ (f - M.precomp ℝ q.2) u → p q = u :=
    fun {q} {u} hqC hu ↦ by
      dsimp only [p]
      rw [dite_eq_left hqC]
      exact ((hp_ex q hqC).choose_spec.2 u hu).symm
  have hS_sub_pD : S ⊆ p '' D := fun u huS ↦ by
    obtain ⟨huC, huK, w, hw_sub, hadj⟩ :=
      (isQVHVISol_iff_isAdjointQVHVISol hφ_conv hj_lip hK_conv).1 huS
    obtain ⟨z₀, hz₀K, hz₀Q⟩ := hKQ u huC
    have hw_growth : ‖w‖ ≤ α + β * ‖M‖ * ‖u‖ := by
      calc ‖w‖ ≤ α + β * ‖M u‖ := hj_growth (M u) w hw_sub
        _ ≤ α + β * (‖M‖ * ‖u‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (M.le_opNorm u) hβ)
        _ = α + β * ‖M‖ * ‖u‖ := by ring
    have hw_max : ‖w‖ ≤ α + β * ‖M‖ * max R₁ ‖u‖ :=
      hw_growth.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right R₁ ‖u‖)
        (mul_nonneg hβ (norm_nonneg M))))
    have hu_norm : ‖u‖ ≤ R₁ := norm_le_of_aux_vi_bound hsm hc₁ hminor hα hβ hH0
      (le_max_right BQ 0) (le_max_right BA 0) ((hBQ_mem z₀ hz₀Q).trans (le_max_left BQ 0))
      ((hBA_mem (A z₀) (mem_image_of_mem A hz₀Q)).trans (le_max_left BA 0))
      (hCφ_mem (mem_image_of_mem φ hz₀Q)) (hadj z₀ hz₀K) (by dsimp [R₁]; linarith) hw_max
    have hw_R : ‖w‖ ≤ R := by
      calc ‖w‖ ≤ α + β * ‖M‖ * ‖u‖ := hw_growth
        _ ≤ α + β * ‖M‖ * R₁ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_norm (mul_nonneg hβ (norm_nonneg M)))
        _ = R := by dsimp [R]; ring
    refine ⟨(u, w), ⟨huC, hu_norm, hw_R⟩, ?_⟩
    refine @hp_eq_of_sol (u, w) u huC (Variational.isFirstKindVISol_iff.2 ⟨huK, fun z hz ↦ ?_⟩)
    have h := hadj z hz; simp only [sub_apply] at h ⊢; linarith
  have hVX_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (V × StrongDual ℝ X)) :=
    Prod.surjective_inclusionInDoubleDual hV
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hX)
  have hpD_cpt : IsCompact (p '' D) := by
    rw [isCompact_iff_isSeqCompact]
    intro u hu
    choose q hqD hqu using fun n ↦ hu n
    have hD_wseq : IsSeqCompact
        (toWeakSpace ℝ (V × StrongDual ℝ X) '' D) :=
      (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact (𝕜 := ℝ)).1
        (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hVX_refl
          hD_closed hD_conv hD_bdd)
    obtain ⟨wq₀, ⟨q₀, hq₀D, rfl⟩, φs, hφs, hq_weak⟩ :=
      hD_wseq fun n ↦ mem_image_of_mem _ (hqD n)
    have hprod := Variational.tendsto_toWeakSpace_prod_iff.1 hq_weak
    have hMosco : Variational.SetTendstoMosco (fun k ↦ K (q (φs k)).1) (K q₀.1) :=
      hK_mosco (fun k ↦ (hqD (φs k)).1) hq₀D.1 hprod.1
    have hg_lim : Tendsto (fun k ↦ f - M.precomp ℝ (q (φs k)).2) atTop
        (𝓝 (f - M.precomp ℝ q₀.2)) :=
      tendsto_const_nhds.sub
        (tendsto_precomp_of_isCompactOperator_of_tendsto_toWeakSpace hM hprod.2)
    have hp_lim : Tendsto (fun k ↦ p (q (φs k))) atTop (𝓝 (p q₀)) :=
      Variational.tendsto_of_isFirstKindVISol_of_setTendstoMosco hV hMosco hA hsm hm_pos
        hφ_conv hφ_lsc hg_lim (fun k ↦ hp_spec (hqD (φs k)).1) (hp_spec hq₀D.1)
    exact ⟨p q₀, mem_image_of_mem p hq₀D, φs, hφs,
      by simpa only [Function.comp_def, hqu] using hp_lim⟩
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed fun u u₀ huS hu_lim ↦ ?_
    have hu₀C : u₀ ∈ C := hC_closed.isSeqClosed (fun n ↦ (huS n).1) hu_lim
    have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) :=
      ((toWeakSpaceCLM ℝ V).continuous.tendsto u₀).comp hu_lim
    have hMosco : Variational.SetTendstoMosco (fun n ↦ K (u n)) (K u₀) :=
      hK_mosco (fun n ↦ (huS n).1) hu₀C hu_weak
    have hu_bdd : IsBounded (range u) := hu_lim.cauchySeq.isBounded_range
    have hAu_bdd : IsBounded (range fun n ↦ A (u n)) :=
      (Variational.isBoundedDualOp_iff.1
        (Variational.isPseudomonotoneDualOp_iff.1 hA).1 hu_bdd).subset
        (by rintro _ ⟨n, rfl⟩; exact mem_image_of_mem A (mem_range_self n))
    obtain ⟨MA, hMA⟩ := isBounded_iff_forall_norm_le.1 hAu_bdd
    have h0 : Tendsto (fun n ↦ (A (u n)) (u n - u₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ((A (u n)).le_opNorm (u n - u₀)).trans
        (mul_le_mul_of_nonneg_right ((hMA _ (mem_range_self n)).trans (le_max_left MA 0))
          (norm_nonneg _))) ?_
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1
        (by simpa only [sub_self] using hu_lim.sub_const u₀)).const_mul (max MA 0)
    have hls_A : limsup (fun n ↦ (((A (u n)) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 :=
      (EReal.tendsto_coe.2 h0).limsup_eq.le
    refine ⟨hu₀C, hMosco.mem_of_tendsto_toWeakSpace strictMono_id (fun n ↦ (huS n).2.1) hu_weak,
      fun z hz ↦ ?_⟩
    obtain ⟨w, hwK, hw_lim⟩ := hMosco.exists_tendsto hz
    have hAw_zero : Tendsto (fun n ↦ (A (u n)) (w n - z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ((A (u n)).le_opNorm (w n - z)).trans
        (mul_le_mul_of_nonneg_right ((hMA _ (mem_range_self n)).trans (le_max_left MA 0))
          (norm_nonneg _))) ?_
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1
        (by simpa only [sub_self] using hw_lim.sub_const z)).const_mul (max MA 0)
    have hpseudo := (Variational.isPseudomonotoneDualOp_iff.1 hA).2 hu_weak hls_A z
    have h1 : u₀ - z = -(z - u₀) := (neg_sub z u₀).symm
    rw [h1, map_neg, EReal.coe_neg] at hpseudo
    have hA_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (A (u n)) (w n - u n) ≤ (A u₀) (z - u₀) + ε := fun ε hε ↦ by
      have hlt : (((-(A u₀) (z - u₀) - ε / 2 : ℝ) : EReal)) <
          liminf (fun n ↦ (((A (u n)) (u n - z) : ℝ) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.2 (sub_lt_self _ (half_pos hε))).trans_le hpseudo
      have hev1 := eventually_lt_of_lt_liminf hlt
      have hev2 := hAw_zero.eventually (Ioo_mem_nhds (neg_lt_zero.2 (by positivity : 0 < ε / 2))
        (by positivity : 0 < ε / 2))
      refine (hev1.and hev2).mono fun n ⟨hn1, hn2⟩ ↦ ?_
      have hn1' := EReal.coe_lt_coe_iff.1 hn1
      have hsplit : (A (u n)) (u n - z) = -(A (u n)) (w n - u n) + (A (u n)) (w n - z) := by
        have hv : u n - z = -(w n - u n) + (w n - z) := by abel
        rw [hv, map_add, map_neg]
      linarith [hn2.2]
    have hf_lim : Tendsto (fun n ↦ f (w n - u n)) atTop (𝓝 (f (z - u₀))) :=
      (f.continuous.tendsto (z - u₀)).comp (hw_lim.sub hu_lim)
    have hφ_lim : Tendsto (fun n ↦ φ (w n) - φ (u n)) atTop (𝓝 (φ z - φ u₀)) :=
      ((hφ_cont.tendsto z).comp hw_lim).sub ((hφ_cont.tendsto u₀).comp hu_lim)
    have hUSC := TauCeti.upperSemicontinuousOn_clarkeDirDeriv isOpen_univ hj_lip.locallyLipschitzOn
      (M u₀, M z - M u₀) ⟨mem_univ _, mem_univ _⟩
    simp only [SemicontinuousWithinAt, univ_prod_univ, nhdsWithin_univ] at hUSC
    have hMu : Tendsto (fun n ↦ M (u n)) atTop (𝓝 (M u₀)) :=
      (M.continuous.tendsto u₀).comp hu_lim
    have hMw : Tendsto (fun n ↦ M (w n)) atTop (𝓝 (M z)) :=
      (M.continuous.tendsto z).comp hw_lim
    have hM_pair : Tendsto (fun n ↦ (M (u n), M (w n) - M (u n))) atTop
        (𝓝 (M u₀, M z - M u₀)) :=
      hMu.prodMk_nhds (hMw.sub hMu)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hevA := hA_bound (ε / 4) (by positivity)
    have hevf := hf_lim.eventually (Ioo_mem_nhds (sub_lt_self _ (by positivity : 0 < ε / 4))
      (lt_add_of_pos_right _ (by positivity : 0 < ε / 4)))
    have hevφ := hφ_lim.eventually (Ioo_mem_nhds (sub_lt_self _ (by positivity : 0 < ε / 4))
      (lt_add_of_pos_right _ (by positivity : 0 < ε / 4)))
    have hevj := hM_pair.eventually
      (hUSC _ (lt_add_of_pos_right _ (by positivity : 0 < ε / 4)))
    obtain ⟨n, hnA, hnf, hnφ, hnj⟩ := (hevA.and (hevf.and (hevφ.and hevj))).exists
    have hsol_n := (huS n).2.2 (w n) (hwK n)
    simp only [sub_apply] at hsol_n ⊢
    dsimp only at hnj
    linarith [hnA, hnf.1, hnφ.2, hnj, hsol_n]
  exact ⟨hS_ne, hpD_cpt.of_isClosed_subset hS_closed hS_sub_pD⟩

/-- Corollary of `nonempty_and_isCompact_isQVHVISol` when `closure Q` is compact. -/
theorem nonempty_and_isCompact_isQVHVISol_of_isCompact_closure
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {C : Set V} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : V → StrongDual ℝ V} (hA : Variational.IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A)
    {M : V →L[ℝ] X} (hM : IsCompactOperator M)
    {φ : V → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {j : X → ℝ} (hj_lip : LocallyLipschitz j)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hj_growth : ∀ x : X, ∀ ζ ∈ TauCeti.clarkeSubdiff j x, ‖ζ‖ ≤ α + β * ‖x‖)
    {K : V → Set V} (hK_sub : ∀ u ∈ C, K u ⊆ C)
    (hK_ne : ∀ u ∈ C, (K u).Nonempty) (hK_closed : ∀ u ∈ C, IsClosed (K u))
    (hK_conv : ∀ u ∈ C, Convex ℝ (K u))
    (hK_mosco : ∀ {v : ℕ → V} {v₀ : V}, (∀ n, v n ∈ C) → v₀ ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ V (v n)) atTop (𝓝 (toWeakSpace ℝ V v₀)) →
        Variational.SetTendstoMosco (fun n ↦ K (v n)) (K v₀))
    {Q : Set V} (hQ_cpt : IsCompact (closure Q)) (hKQ : ∀ u ∈ C, (K u ∩ Q).Nonempty)
    (f : StrongDual ℝ V) (hH0 : β * ‖M‖ ^ 2 < m) :
    let S : Set V := {u : V | IsQVHVISol C A M φ j K f u}
    S.Nonempty ∧ IsCompact S := by
  have : CompleteSpace V := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hV
  have hφ_cont : Continuous φ :=
    Variational.continuous_of_convexOn_univ_of_lowerSemicontinuous hφ_conv hφ_lsc
  exact nonempty_and_isCompact_isQVHVISol hV hX hC_ne hC_closed hC_conv hA hsm hM hφ_conv hφ_lsc
    hj_lip hα hβ hj_growth hK_sub hK_ne hK_closed hK_conv hK_mosco
    (hQ_cpt.isBounded.subset subset_closure) hKQ
    ((hQ_cpt.image hφ_cont).bddAbove.mono (image_mono subset_closure)) f hH0

end ExistenceAndCompactness

end Papers.arxiv_2309_04609
