/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v2,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08306.DiscreteSemigroup.Classification

/-!
# Arbitrary Automorphism Semigroups and Non-Degenerate Beurling Counterexample

This module formalizes Remark 2.10 of Y. Liang and J. R. Partington,
*Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 242–246), together with the concrete
non-degenerate Beurling-branch counterexample for Theorems 2.8–2.9 and Remark 2.10, under
standard Lean axioms.

## Main declarations

- **Arbitrary-sequence semigroup classification (Remark 2.10)**:
  - `Papers.arxiv_2309_08306.isNearlyInvariant_list_prod_iff`:
    near invariance under all finite operator words $\prod_i T_{\psi_{k_i}}^{m_i}$ of an indexed
    sequence of disc automorphisms $\{\psi_k\}_{k \in \mathbb{N}}$ is equivalent to simultaneous
    near $T_{\psi_k}^{-1}$-invariance for every $k \in \mathbb{N}$.
  - `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_list_prod_iff`:
    complete two-branch Hitt/Beurling classification via nonvanishing at $0$ and at
    $\psi_0(a_k)$ for all $k \in \mathbb{N}$.
  - `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_list_prod_modelSpace_branch_iff`:
    sharp single-branch characterization when $M$ is not a nonzero $T_{\psi_0}$-invariant
    subspace.
- **Concrete Beurling-branch counterexamples**:
  - `Papers.arxiv_2309_08306.beurling_counterexample_not_modelSpace_hitt_branch`:
    for $\psi_1 = \psi_{1, 0}$, $\psi_2 = \psi_{1, 1/3}$ ($a_1 = 0 \neq 1/3 = a_2$), and
    $b = \psi_{1, 1/2}$, the subspace $M = \mathrm{ran}\,T_{b \circ \psi_1}$ is closed, nontrivial
    ($M \neq \bot$ and $M \neq \top$), and nearly $T_{\psi_1^m \psi_2^n}^{-1}$-invariant for all
    $m, n \in \mathbb{N}$, yet admits no representation $M = C_{\psi_1}(\mathrm{ran}\,\Phi)$ with
    $\Phi : K_\theta \to_{\mathrm{l}} H^2(\mathbb{D})$ given by multiplication on a proper model
    space $K_\theta$ ($\theta$ inner).
  - `Papers.arxiv_2309_08306.beurlingSeqCenters` and
    `Papers.arxiv_2309_08306.beurling_counterexample_list_prod_not_modelSpace_hitt_branch`:
    extends the Beurling-branch counterexample to an injective infinite sequence of distinct
    automorphisms $\{\psi_k = \psi_{1, a_k}\}_{k \in \mathbb{N}}$ ($a_0 = 0$, $a_{k+1} = 1/(k+3)$)
    and its finitely supported operator-word semigroup (Remark 2.10).

## Source correspondence

- `main.tex`, Subsection 2.1 (lines 242–246):
  - Remark 2.10 (line 242):
    `Papers.arxiv_2309_08306.isNearlyInvariant_list_prod_iff`,
    `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_list_prod_iff`,
    `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_list_prod_modelSpace_branch_iff`.

## Formalization notes

1. In Theorems 2.8 and 2.9 and Remark 2.10 (`main.tex`, lines 221–244), Hitt's decomposition
   includes the $K = H^2(\mathbb{D})$ forward-invariant Beurling branch alongside proper model
   spaces $K_\theta$ ($\theta$ inner);
   `Papers.arxiv_2309_08306.beurling_counterexample_not_modelSpace_hitt_branch` exhibits an
   explicit closed nontrivial subspace $M = \mathrm{ran}\,T_{b \circ \psi_1}$ ($a_1 = 0 \neq 1/3 =
   a_2$) for Theorems 2.8–2.9, and
   `Papers.arxiv_2309_08306.beurling_counterexample_list_prod_not_modelSpace_hitt_branch` exhibits
   the same subspace $M$ for the injective infinite-sequence semigroup
   $\{\psi_{1, a_k}\}_{k \in \mathbb{N}}$ of Remark 2.10.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open Hardy OperatorTheory TauCeti

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self]

private lemma mul_diskFunction_cancel_left {u x y : HardySpace} (hu : u ≠ 0)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      u.diskFunction z * x.diskFunction z = u.diskFunction z * y.diskFunction z) : x = y := by
  rw [← sub_eq_zero]
  refine (HardySpace.eqOn_diskFunction_zero_iff (x - y)).mp ?_
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rcases (u.analyticOnNhd_diskFunction 0 h0).eventually_eq_zero_or_eventually_ne_zero with
    hu_zero | hu_ne
  · exact absurd ((HardySpace.eqOn_diskFunction_zero_iff u).mp
      (u.analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected h0 hu_zero)) hu
  · have hxy_nhdsne : (x - y).diskFunction =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [hu_ne, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)]
        with z huz hz
      rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]
      exact sub_eq_zero.mpr (mul_left_cancel₀ huz (h z hz))
    rcases ((x - y).analyticOnNhd_diskFunction 0 h0).eventually_eq_zero_or_eventually_ne_zero
      with hxy_zero | hxy_ne
    · exact (x - y).analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected h0 hxy_zero
    · exfalso
      obtain ⟨z, hz1, hz2⟩ := (hxy_nhdsne.and hxy_ne).exists
      exact hz2 hz1

/-! ### Arbitrary-sequence semigroup classification (Remark 2.10) -/

/-- Near invariance under all finite operator products $\prod_{(k, m) \in l} T_{\psi_k}^m$ of an
indexed sequence of disc automorphisms $\{\psi_k = \psi_{u_k, a_k}\}_{k \in \mathbb{N}}$ is
equivalent to simultaneous near $T_{\psi_k}^{-1}$-invariance for every $k \in \mathbb{N}$. -/
theorem isNearlyInvariant_list_prod_iff
    (u : ℕ → Circle) (a : ℕ → Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace) :
    (∀ l : List (ℕ × ℕ),
        IsNearlyInvariant
          ((l.map fun p ↦
            (toeplitz (diskAutomorphismMultiplier (u p.1) (a p.1))) ^ p.2).prod) M) ↔
      ∀ k : ℕ, IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier (u k) (a k))) M := by
  constructor
  · intro hall k
    have hk := hall [(k, 1)]
    simpa using hk
  · intro hall l
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, isNearlyInvariant_iff]
      intro g hg
      simpa using hg
    | cons p tl ih =>
      rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
      exact isNearlyInvariant_comp (isNearlyInvariant_pow (hall p.1) p.2) ih

/-- Complete two-branch classification for an arbitrary sequence of disc automorphisms
$\{\psi_k = \psi_{u_k, a_k}\}_{k \in \mathbb{N}}$: a subspace $M \subseteq H^2(\mathbb{D})$ is
closed and nearly invariant under the generated semigroup if and only if either $M$ lies in Hitt's
model-space branch with $u_0(0) \neq 0$ and $\forall k,\, u_0(\psi_0(a_k)) \neq 0$, or $M$ lies in
the Beurling branch $\mathrm{ran}\,T_{\varphi \circ \psi_0}$ with $\varphi(0) \neq 0$ and
$\forall k,\, \varphi(\psi_0(a_k)) \neq 0$. -/
theorem isClosed_and_isNearlyInvariant_list_prod_iff
    (u : ℕ → Circle) (a : ℕ → Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace) :
    IsClosed (M : Set HardySpace) ∧
        (∀ l : List (ℕ × ℕ),
          IsNearlyInvariant
            ((l.map fun p ↦ (toeplitz (diskAutomorphismMultiplier (u p.1) (a p.1))) ^ p.2).prod)
            M) ↔
      (∃ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
          (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace),
        IsInnerMultiplier θ ∧
        u₀.diskFunction 0 ≠ 0 ∧
        (∀ k : ℕ, u₀.diskFunction (diskAutomorphism (u 0) (a 0) (a k).1) ≠ 0) ∧
        (∀ (x : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ x).diskFunction z = u₀.diskFunction z * (x : HardySpace).diskFunction z) ∧
        M = (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap) ∨
      (∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier φ ∧
        (toeplitz φ (hardyBasis 0)).diskFunction 0 ≠ 0 ∧
        (∀ k : ℕ, (toeplitz φ (hardyBasis 0)).diskFunction
          (diskAutomorphism (u 0) (a 0) (a k).1) ≠ 0) ∧
        M = (toeplitz (compDiskAutomorphismLinf (u 0) (a 0) φ)).range) := by
  rw [isNearlyInvariant_list_prod_iff]
  constructor
  · rintro ⟨hM_closed, hall⟩
    rcases (isClosed_and_isNearlyInvariant_single_iff (u 0) (a 0) M).mp ⟨hM_closed, hall 0⟩ with
      ⟨θ, u₀, Φ, hθ, hu₀_0, hΦ_disk, rfl⟩ | ⟨φ, hφ, hφ0, rfl⟩
    · by_cases hM_bot :
          ((LinearMap.range Φ.toLinearMap).map
            (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap) = ⊥
      · left
        let Φ0 : modelSpace (1 : LinfT) →ₗᵢ[ℂ] HardySpace :=
          (modelSpace (1 : LinfT)).subtypeₗᵢ
        refine ⟨1, hardyBasis 0, Φ0, isInnerMultiplier_one, ?_, ?_, ?_, ?_⟩
        · rw [HardySpace.diskFunction_hardyBasis, pow_zero]; exact one_ne_zero
        · intro _; rw [HardySpace.diskFunction_hardyBasis, pow_zero]; exact one_ne_zero
        · intro x z _; rw [HardySpace.diskFunction_hardyBasis, pow_zero, one_mul]; rfl
        · rw [hM_bot]
          have hran0 : LinearMap.range Φ0.toLinearMap = ⊥ := by
            rw [eq_bot_iff]
            rintro _ ⟨x, rfl⟩
            exact Submodule.mem_bot ℂ |>.mpr (Submodule.mem_bot ℂ |>.mp (modelSpace_one ▸ x.2))
          rw [hran0, Submodule.map_bot]
      · left
        refine ⟨θ, u₀, Φ, hθ, hu₀_0, fun k hw0 ↦ ?_, hΦ_disk, rfl⟩
        exact not_isNearlyInvariant_second_of_hitt_zero
          (isNearlyInvariant_toeplitz_modelSpace
            (isInnerMultiplier_diskAutomorphismMultiplier 1 _) θ)
          hu₀_0 hw0 Φ hΦ_disk hM_bot (hall k)
    · right
      let Φφ : (⊤ : Submodule ℂ HardySpace) →ₗᵢ[ℂ] HardySpace :=
        { toLinearMap := (toeplitz φ).toLinearMap.domRestrict ⊤
          norm_map' := fun x ↦ norm_toeplitz_apply_eq_of_isInnerMultiplier hφ x.1 }
      have hΦφ_disk : ∀ (x : (⊤ : Submodule ℂ HardySpace)) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φφ x).diskFunction z =
            (toeplitz φ (hardyBasis 0)).diskFunction z * (x : HardySpace).diskFunction z :=
        fun x z hz ↦ diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra x.1
          (mem_ball_zero_iff.mp hz)
      have hran_eq : (LinearMap.range Φφ.toLinearMap).map
          (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap =
          (toeplitz (compDiskAutomorphismLinf (u 0) (a 0) φ)).range := by
        rw [← range_toeplitz_map_diskAutomorphismCompositionEquiv (u 0) (a 0) hφ]
        congr 1; ext x; simp [Φφ]
      have hM_ne : ((LinearMap.range Φφ.toLinearMap).map
          (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap) ≠ ⊥ := by
        rw [hran_eq]
        intro hbot
        have he0 : toeplitz (compDiskAutomorphismLinf (u 0) (a 0) φ) (hardyBasis 0) ∈
            (⊥ : Submodule ℂ HardySpace) := hbot ▸ ⟨hardyBasis 0, rfl⟩
        have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier
          (isInnerMultiplier_compDiskAutomorphismLinf (u 0) (a 0) hφ) (hardyBasis 0)
        rw [Submodule.mem_bot ℂ |>.mp he0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
        exact zero_ne_one hnorm
      refine ⟨φ, hφ, hφ0, fun k hw0 ↦ ?_, rfl⟩
      exact not_isNearlyInvariant_second_of_hitt_zero
        (by rw [isNearlyInvariant_iff]; intro _ _; exact Submodule.mem_top)
        hφ0 hw0 Φφ hΦφ_disk hM_ne (hran_eq.symm ▸ hall k)
  · rintro (⟨θ, u₀, Φ, hθ, hu₀_0, hu₀_all, hΦ_disk, rfl⟩ | ⟨φ, hφ, hφ0, hφ_all, rfl⟩)
    · have h0 := (isClosed_and_isNearlyInvariant_single_iff (u 0) (a 0) _).mpr
        (Or.inl ⟨θ, u₀, Φ, hθ, hu₀_0, hΦ_disk, rfl⟩)
      exact ⟨h0.1, fun k ↦ isNearlyInvariant_second_of_hitt
        (fun w ↦ isNearlyInvariant_toeplitz_modelSpace
          (isInnerMultiplier_diskAutomorphismMultiplier 1 w) θ) (hu₀_all k) Φ hΦ_disk⟩
    · have h0 := (isClosed_and_isNearlyInvariant_single_iff (u 0) (a 0) _).mpr
        (Or.inr ⟨φ, hφ, hφ0, rfl⟩)
      let Φφ : (⊤ : Submodule ℂ HardySpace) →ₗᵢ[ℂ] HardySpace :=
        { toLinearMap := (toeplitz φ).toLinearMap.domRestrict ⊤
          norm_map' := fun x ↦ norm_toeplitz_apply_eq_of_isInnerMultiplier hφ x.1 }
      have hΦφ_disk : ∀ (x : (⊤ : Submodule ℂ HardySpace)) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φφ x).diskFunction z =
            (toeplitz φ (hardyBasis 0)).diskFunction z * (x : HardySpace).diskFunction z :=
        fun x z hz ↦ diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra x.1
          (mem_ball_zero_iff.mp hz)
      have hran_eq : (LinearMap.range Φφ.toLinearMap).map
          (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap =
          (toeplitz (compDiskAutomorphismLinf (u 0) (a 0) φ)).range := by
        rw [← range_toeplitz_map_diskAutomorphismCompositionEquiv (u 0) (a 0) hφ]
        congr 1; ext x; simp [Φφ]
      refine ⟨h0.1, fun k ↦ ?_⟩
      rw [← hran_eq]
      exact isNearlyInvariant_second_of_hitt
        (fun _ ↦ by rw [isNearlyInvariant_iff]; intro _ _; exact Submodule.mem_top)
        (hφ_all k) Φφ hΦφ_disk

/-- Sharp single-branch characterization for an arbitrary sequence of disc automorphisms when $M$
is not a nonzero $T_{\psi_0}$-invariant subspace. -/
theorem isClosed_and_isNearlyInvariant_list_prod_modelSpace_branch_iff
    (u : ℕ → Circle) (a : ℕ → Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace)
    (hnot_inv : M = ⊥ ∨ ¬ ∀ f ∈ M, toeplitz (diskAutomorphismMultiplier (u 0) (a 0)) f ∈ M) :
    IsClosed (M : Set HardySpace) ∧
        (∀ l : List (ℕ × ℕ),
          IsNearlyInvariant
            ((l.map fun p ↦ (toeplitz (diskAutomorphismMultiplier (u p.1) (a p.1))) ^ p.2).prod)
            M) ↔
      ∃ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
        (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace),
        IsInnerMultiplier θ ∧
        u₀.diskFunction 0 ≠ 0 ∧
        (∀ k : ℕ, u₀.diskFunction (diskAutomorphism (u 0) (a 0) (a k).1) ≠ 0) ∧
        (∀ (x : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ x).diskFunction z = u₀.diskFunction z * (x : HardySpace).diskFunction z) ∧
        M = (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap := by
  rw [isClosed_and_isNearlyInvariant_list_prod_iff]
  refine ⟨fun h ↦ h.resolve_right ?_, fun h ↦ Or.inl h⟩
  rintro ⟨φ, hφ, _, _, rfl⟩
  have hϑ := isInnerMultiplier_compDiskAutomorphismLinf (u 0) (a 0) hφ
  rcases hnot_inv with hbot | hnot
  · have he0 : toeplitz (compDiskAutomorphismLinf (u 0) (a 0) φ) (hardyBasis 0) ∈
        (⊥ : Submodule ℂ HardySpace) := hbot ▸ ⟨hardyBasis 0, rfl⟩
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ (hardyBasis 0)
    rw [Submodule.mem_bot ℂ |>.mp he0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  · apply hnot
    rintro _ ⟨g, rfl⟩
    refine ⟨toeplitz (diskAutomorphismMultiplier (u 0) (a 0)) g, ?_⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      toeplitz_comp_of_analytic _ _
        ((mem_hardyMultiplierAlgebra_iff _).mp
          (isInnerMultiplier_diskAutomorphismMultiplier (u 0) (a 0)).mem_hardyMultiplierAlgebra),
      toeplitz_comp_of_analytic _ _
        ((mem_hardyMultiplierAlgebra_iff _).mp hϑ.mem_hardyMultiplierAlgebra),
      mul_comm]

/-! ### Non-degenerate Beurling-branch counterexample -/

/-- Concrete counterexample showing that the forward-invariant Beurling branch for discrete
automorphism semigroups is genuinely disjoint from Hitt's proper model-space branch: for
$\psi_1 = \psi_{1, 0}$ ($\psi_1(z) = -z$, $a_1 = 0$), $\psi_2 = \psi_{1, 1/3}$ ($a_2 = 1/3 \neq
a_1$), and $b = \psi_{1, 1/2}$, the subspace $M = \mathrm{ran}\,T_{b \circ \psi_1}$ is closed,
satisfies $M \neq \bot$ and $M \neq \top$, and is nearly $T_{\psi_1^m \psi_2^n}^{-1}$-invariant
for all $m, n \in \mathbb{N}$, yet for every inner multiplier $\theta$, every $u_0 \in
H^2(\mathbb{D})$, and every linear map $\Phi : K_\theta \to_{\mathrm{l}} H^2(\mathbb{D})$
realizing multiplication by $u_0$ on $B(0, 1)$, $M \neq C_{\psi_1}(\mathrm{ran}\,\Phi)$. -/
theorem beurling_counterexample_not_modelSpace_hitt_branch :
    let a₁ : Metric.ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    let a₂ : Metric.ball (0 : ℂ) 1 := ⟨1 / 3, by rw [mem_ball_zero_iff]; norm_num⟩
    let c : Metric.ball (0 : ℂ) 1 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num⟩
    let b := diskAutomorphismMultiplier 1 c
    let M : Submodule ℂ HardySpace := (toeplitz (compDiskAutomorphismLinf 1 a₁ b)).range
    a₁ ≠ a₂ ∧
    IsClosed (M : Set HardySpace) ∧
    M ≠ ⊥ ∧
    M ≠ ⊤ ∧
    (∀ m n : ℕ, IsNearlyInvariant
      (((toeplitz (diskAutomorphismMultiplier 1 a₁)) ^ m).comp
        ((toeplitz (diskAutomorphismMultiplier 1 a₂)) ^ n)) M) ∧
    (∀ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
        (Φ : modelSpace θ →ₗ[ℂ] HardySpace),
      IsInnerMultiplier θ →
      (∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) →
      M ≠ (LinearMap.range Φ).map (diskAutomorphismCompositionEquiv 1 a₁).toLinearMap) := by
  dsimp only
  let a₁ : Metric.ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let a₂ : Metric.ball (0 : ℂ) 1 := ⟨1 / 3, by rw [mem_ball_zero_iff]; norm_num⟩
  let c : Metric.ball (0 : ℂ) 1 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num⟩
  let b := diskAutomorphismMultiplier 1 c
  have hb : IsInnerMultiplier b := isInnerMultiplier_diskAutomorphismMultiplier 1 c
  have hb0 : (toeplitz b (hardyBasis 0)).diskFunction 0 ≠ 0 := by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 c (mem_ball_self zero_lt_one),
      diskAutomorphism_apply_zero, Circle.coe_one, one_mul]
    norm_num [c]
  have hbw : (toeplitz b (hardyBasis 0)).diskFunction (diskAutomorphism 1 a₁ a₂.1) ≠ 0 := by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 c
        (mapsTo_ball_diskAutomorphism 1 a₁ a₂.2),
      diskAutomorphism_def 1 a₁ a₂.1, diskAutomorphism_def 1 c _]
    simp only [a₁, a₂, c, Circle.coe_one, one_mul, map_zero, zero_mul, sub_zero, div_one,
      zero_sub, map_div₀, map_one, map_ofNat]
    norm_num
  have hcls_inv := (isClosed_and_isNearlyInvariant_semigroup_two_iff 1 1 a₁ a₂
    (toeplitz (compDiskAutomorphismLinf 1 a₁ b)).range).mpr (Or.inr ⟨b, hb, hb0, hbw, rfl⟩)
  have hϑ : IsInnerMultiplier (compDiskAutomorphismLinf 1 a₁ b) :=
    isInnerMultiplier_compDiskAutomorphismLinf 1 a₁ hb
  refine ⟨?_, hcls_inv.1, ?_, ?_, hcls_inv.2, ?_⟩
  · intro heq
    have hval : (0 : ℂ) = 1 / 3 := congrArg Subtype.val heq
    norm_num at hval
  · intro hbot
    have he0 : toeplitz (compDiskAutomorphismLinf 1 a₁ b) (hardyBasis 0) ∈
        (⊥ : Submodule ℂ HardySpace) := hbot ▸ ⟨hardyBasis 0, rfl⟩
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ (hardyBasis 0)
    rw [Submodule.mem_bot ℂ |>.mp he0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  · intro htop
    have he0 : hardyBasis 0 ∈ (toeplitz (compDiskAutomorphismLinf 1 a₁ b)).range :=
      htop ▸ Submodule.mem_top
    obtain ⟨g, hg⟩ := he0
    let w : ℂ := -(1 / 2 : ℂ)
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num [w]
    have hev := congrArg (fun f : HardySpace ↦ f.diskFunction w) hg
    simp only [ContinuousLinearMap.coe_coe] at hev
    rw [diskFunction_toeplitz_apply hϑ.mem_hardyMultiplierAlgebra g (mem_ball_zero_iff.mp hw),
      diskFunction_toeplitz_compDiskAutomorphismLinf 1 a₁ hb.mem_hardyMultiplierAlgebra hw,
      diskFunction_toeplitz_diskAutomorphismMultiplier 1 c (mapsTo_ball_diskAutomorphism 1 a₁ hw),
      HardySpace.diskFunction_hardyBasis, pow_zero] at hev
    have hψw : diskAutomorphism 1 a₁ w = c.1 := by
      rw [diskAutomorphism_def]
      simp only [a₁, c, w, Circle.coe_one, one_mul, map_zero, zero_mul, sub_zero, div_one,
        zero_sub, neg_neg]
    rw [hψw, diskAutomorphism_apply_center, zero_mul] at hev
    exact zero_ne_one hev
  · intro θ u₀ Φ hθ hΦ heq
    have hpull : (toeplitz b).range = LinearMap.range Φ := by
      have hmap : ((toeplitz b).range).map (diskAutomorphismCompositionEquiv 1 a₁).toLinearMap =
          (LinearMap.range Φ).map (diskAutomorphismCompositionEquiv 1 a₁).toLinearMap := by
        rw [range_toeplitz_map_diskAutomorphismCompositionEquiv 1 a₁ hb, heq]
      ext x
      constructor
      · intro hx
        have hmx : diskAutomorphismCompositionEquiv 1 a₁ x ∈
            (LinearMap.range Φ).map (diskAutomorphismCompositionEquiv 1 a₁).toLinearMap :=
          hmap ▸ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hmx
        exact (diskAutomorphismCompositionEquiv 1 a₁).injective hyx ▸ hy
      · intro hx
        have hmx : diskAutomorphismCompositionEquiv 1 a₁ x ∈
            ((toeplitz b).range).map (diskAutomorphismCompositionEquiv 1 a₁).toLinearMap :=
          hmap.symm ▸ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hmx
        exact (diskAutomorphismCompositionEquiv 1 a₁).injective hyx ▸ hy
    have hb_mem : toeplitz b (hardyBasis 0) ∈ LinearMap.range Φ :=
      hpull ▸ ⟨hardyBasis 0, rfl⟩
    obtain ⟨k₀, hk₀⟩ := hb_mem
    have hbe0_ne : toeplitz b (hardyBasis 0) ≠ 0 := by
      intro h0
      have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hb (hardyBasis 0)
      rw [h0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
      exact zero_ne_one hnorm
    have hu₀_ne : u₀ ≠ 0 := by
      intro hu0
      apply hbe0_ne
      rw [← hk₀]
      refine ext_diskFunction fun z hz ↦ ?_
      rw [hΦ k₀ z hz, hu0, HardySpace.diskFunction_zero, zero_mul]
    have hk₀_ne : (k₀ : HardySpace) ≠ 0 := by
      intro hk0
      apply hbe0_ne
      rw [← hk₀]
      refine ext_diskFunction fun z hz ↦ ?_
      rw [hΦ k₀ z hz, hk0, HardySpace.diskFunction_zero, mul_zero]
    let S₀ : Submodule ℂ HardySpace :=
      Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) k₀.1)
    let N : Submodule ℂ HardySpace := S₀.topologicalClosure
    have hS₀_le : S₀ ≤ modelSpace θ := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      have hbn_mem : toeplitz b ((hardyShift ^ n) (hardyBasis 0)) ∈ LinearMap.range Φ :=
        hpull ▸ ⟨(hardyShift ^ n) (hardyBasis 0), rfl⟩
      obtain ⟨kn, hkn⟩ := hbn_mem
      have hkn_eq : (hardyShift ^ n) (k₀ : HardySpace) = (kn : HardySpace) := by
        refine mul_diskFunction_cancel_left hu₀_ne fun z hz ↦ ?_
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hknz := congrArg (fun f : HardySpace ↦ f.diskFunction z) hkn
        have hk0z := congrArg (fun f : HardySpace ↦ f.diskFunction z) hk₀
        rw [hΦ kn z hz, diskFunction_toeplitz_apply hb.mem_hardyMultiplierAlgebra _ hz1,
          diskFunction_hardyShift_pow n _ hz1, HardySpace.diskFunction_hardyBasis, pow_zero,
          mul_one] at hknz
        rw [hΦ k₀ z hz, diskFunction_toeplitz_apply hb.mem_hardyMultiplierAlgebra _ hz1,
          HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at hk0z
        rw [diskFunction_hardyShift_pow n _ hz1, hknz, ← hk0z]
        ring
      dsimp only
      rw [hkn_eq]
      exact kn.2
    have hN_le : N ≤ modelSpace θ := by
      change (N : Set HardySpace) ⊆ (modelSpace θ : Set HardySpace)
      rw [Submodule.topologicalClosure_coe]
      exact (isClosed_modelSpace θ).closure_subset_iff.mpr hS₀_le
    have hN_ne : N ≠ ⊥ := by
      intro hbot
      have hk0_in_N : (k₀ : HardySpace) ∈ N :=
        Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨0, by simp⟩)
      exact hk₀_ne (Submodule.mem_bot ℂ |>.mp (hbot ▸ hk0_in_N))
    have hN_inv : ∀ f ∈ N, hardyShift f ∈ N := by
      have hspan_inv : ∀ f ∈ S₀, hardyShift f ∈ N := by
        intro f hf
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨n, rfl⟩
          refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n + 1, ?_⟩)
          dsimp only
          rw [pow_succ', mul_apply_eq_comp]
        · rw [map_zero]; exact N.zero_mem
        · intro x y _ _ hx hy; rw [map_add]; exact N.add_mem hx hy
        · intro r x _ hx; rw [map_smul]; exact N.smul_mem r hx
      intro f hf
      have hclosed_pre : IsClosed ((hardyShift ⁻¹' (N : Set HardySpace)) : Set HardySpace) :=
        S₀.isClosed_topologicalClosure.preimage hardyShift.continuous
      have hf_cl : f ∈ closure (S₀ : Set HardySpace) := by
        rwa [← Submodule.topologicalClosure_coe]
      exact hclosed_pre.closure_subset_iff.mpr hspan_inv hf_cl
    obtain ⟨ψ, hψ, hψ_ran⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant
      N hN_ne S₀.isClosed_topologicalClosure hN_inv
    have hψθ_in_K : toeplitz (ψ * θ) (hardyBasis 0) ∈ modelSpace θ := by
      apply hN_le
      rw [← hψ_ran]
      refine ⟨toeplitz θ (hardyBasis 0), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      rw [← ContinuousLinearMap.comp_apply,
        toeplitz_comp_of_analytic ψ θ ((mem_hardyMultiplierAlgebra_iff _).mp
          hθ.mem_hardyMultiplierAlgebra)]
    have hψθ_in_ran : toeplitz (ψ * θ) (hardyBasis 0) ∈ (toeplitz θ).range := by
      refine ⟨toeplitz ψ (hardyBasis 0), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      rw [← ContinuousLinearMap.comp_apply,
        toeplitz_comp_of_analytic θ ψ ((mem_hardyMultiplierAlgebra_iff _).mp
          hψ.mem_hardyMultiplierAlgebra),
        mul_comm]
    obtain ⟨h, hh⟩ := hψθ_in_ran
    simp only [ContinuousLinearMap.coe_coe] at hh
    have horth := (mem_modelSpace_iff θ _).mp hψθ_in_K h
    rw [hh, inner_self_eq_zero] at horth
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier (hψ.mul hθ) (hardyBasis 0)
    rw [horth, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm

/-- Explicit injective sequence of disc centers $a_0 = 0$, $a_{k+1} = 1 / (k + 3)$ in
$\mathbb{D}$ for the Remark 2.10 Beurling-branch counterexample. -/
def beurlingSeqCenters : ℕ → Metric.ball (0 : ℂ) 1
  | 0 => ⟨0, mem_ball_self zero_lt_one⟩
  | n + 1 => ⟨1 / ((n : ℂ) + 3), by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hnorm : ‖(n : ℂ) + 3‖ = (n : ℝ) + 3 := by
        have hcast : ((n : ℂ) + 3) = (((n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [hnorm, div_lt_one hpos]
      linarith⟩

/-- The sequence `beurlingSeqCenters` is injective, so the automorphisms
$\psi_k = \psi_{1, a_k}$ are pairwise distinct. -/
theorem injective_beurlingSeqCenters : Function.Injective beurlingSeqCenters := by
  intro i j hij
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ n =>
          have hval : (0 : ℂ) = 1 / ((n : ℂ) + 3) := congrArg Subtype.val hij
          have hne : (1 / ((n : ℂ) + 3) : ℂ) ≠ 0 := by
            refine div_ne_zero one_ne_zero ?_
            intro h0
            have hcast : ((n : ℂ) + 3) = (((n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
            rw [hcast, Complex.ofReal_eq_zero] at h0
            linarith
          exact absurd hval.symm hne
  | succ m =>
      cases j with
      | zero =>
          have hval : (1 / ((m : ℂ) + 3) : ℂ) = 0 := congrArg Subtype.val hij
          have hne : (1 / ((m : ℂ) + 3) : ℂ) ≠ 0 := by
            refine div_ne_zero one_ne_zero ?_
            intro h0
            have hcast : ((m : ℂ) + 3) = (((m : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
            rw [hcast, Complex.ofReal_eq_zero] at h0
            linarith
          exact absurd hval hne
      | succ n =>
          have hval : (1 / ((m : ℂ) + 3) : ℂ) = 1 / ((n : ℂ) + 3) := congrArg Subtype.val hij
          have hinv := congrArg Inv.inv hval
          simp only [one_div, inv_inv] at hinv
          have hcast : (((m : ℝ) + 3 : ℝ) : ℂ) = (((n : ℝ) + 3 : ℝ) : ℂ) := by
            push_cast; exact hinv
          have hmn : (m : ℝ) = n := by linarith [Complex.ofReal_injective hcast]
          exact congrArg Nat.succ (Nat.cast_injective hmn)

/-- Concrete counterexample for Remark 2.10: for the injective infinite sequence of disc
automorphisms $\psi_k = \psi_{1, a_k}$ ($a_0 = 0$, $a_{k+1} = 1/(k+3)$) and
$b = \psi_{1, 1/2}$, the subspace $M = \mathrm{ran}\,T_{b \circ \psi_0}$ is closed, nontrivial
($M \neq \bot$ and $M \neq \top$), and nearly invariant under every finite operator word
$\prod_i T_{\psi_{k_i}}^{m_i}$, yet admits no representation $M = C_{\psi_0}(\mathrm{ran}\,\Phi)$
with $\Phi : K_\theta \to_{\mathrm{l}} H^2(\mathbb{D})$ given by multiplication on a proper model
space $K_\theta$ ($\theta$ inner). -/
theorem beurling_counterexample_list_prod_not_modelSpace_hitt_branch :
    ∃ (u : ℕ → Circle) (a : ℕ → Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace),
      Function.Injective a ∧
      IsClosed (M : Set HardySpace) ∧
      M ≠ ⊥ ∧
      M ≠ ⊤ ∧
      (∀ l : List (ℕ × ℕ), IsNearlyInvariant
        ((l.map fun p ↦ (toeplitz (diskAutomorphismMultiplier (u p.1) (a p.1))) ^ p.2).prod)
        M) ∧
      (∀ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
          (Φ : modelSpace θ →ₗ[ℂ] HardySpace),
        IsInnerMultiplier θ →
        (∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) →
        M ≠ (LinearMap.range Φ).map
          (diskAutomorphismCompositionEquiv (u 0) (a 0)).toLinearMap) := by
  let u : ℕ → Circle := fun _ ↦ 1
  let a : ℕ → Metric.ball (0 : ℂ) 1 := beurlingSeqCenters
  let c : Metric.ball (0 : ℂ) 1 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num⟩
  let b := diskAutomorphismMultiplier 1 c
  let M : Submodule ℂ HardySpace := (toeplitz (compDiskAutomorphismLinf 1 (a 0) b)).range
  have hb : IsInnerMultiplier b := isInnerMultiplier_diskAutomorphismMultiplier 1 c
  have hb0 : (toeplitz b (hardyBasis 0)).diskFunction 0 ≠ 0 := by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 c (mem_ball_self zero_lt_one),
      diskAutomorphism_apply_zero, Circle.coe_one, one_mul]
    norm_num [c]
  have hbw : ∀ k : ℕ, (toeplitz b (hardyBasis 0)).diskFunction
      (diskAutomorphism (u 0) (a 0) (a k).1) ≠ 0 := fun k ↦ by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 c
        (mapsTo_ball_diskAutomorphism (u 0) (a 0) (a k).2),
      diskAutomorphism_def (u 0) (a 0) (a k).1, diskAutomorphism_def 1 c _]
    cases k with
    | zero =>
        simp only [u, a, beurlingSeqCenters, c, Circle.coe_one, one_mul, map_zero, zero_mul,
          sub_zero, div_one]
        norm_num
    | succ n =>
        simp only [u, a, beurlingSeqCenters, c, Circle.coe_one, one_mul, map_zero, zero_mul,
          sub_zero, div_one, zero_sub]
        have hstar : starRingEnd ℂ (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by
          rw [map_div₀, map_one, map_ofNat]; norm_num
        have hnum_eq : (1 / 2 : ℂ) - -(1 / ((n : ℂ) + 3)) =
            (((1 / 2 + 1 / ((n : ℝ) + 3) : ℝ) : ℂ)) := by push_cast; ring
        have hden_eq : 1 - starRingEnd ℂ (1 / 2 : ℂ) * -(1 / ((n : ℂ) + 3)) =
            (((1 + (1 / 2) * (1 / ((n : ℝ) + 3)) : ℝ) : ℂ)) := by rw [hstar]; push_cast; ring
        rw [hnum_eq, hden_eq, ← Complex.ofReal_div, ne_eq, Complex.ofReal_eq_zero]
        exact ne_of_gt (by positivity)
  have hcls_inv := (isClosed_and_isNearlyInvariant_list_prod_iff u a M).mpr
    (Or.inr ⟨b, hb, hb0, hbw, rfl⟩)
  rcases beurling_counterexample_not_modelSpace_hitt_branch with
    ⟨_, _, hbot, htop, _, hne_hitt⟩
  exact ⟨u, a, M, injective_beurlingSeqCenters, hcls_inv.1, hbot, htop, hcls_inv.2, hne_hitt⟩

end Papers.arxiv_2309_08306
