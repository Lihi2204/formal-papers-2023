module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.SubsystemSpace
public import Papers.arxiv_2312_13934.Defs

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity

/-!
# Linear Dynamics Bridges and Subdigraph Dynamical Inheritance

This module provides linear-dynamics bridges connecting topological mixing, weak mixing,
hypercyclicity, and semiconjugacies, and proves the subdigraph inheritance principle on weighted
$\ell^p(V, \mu)$ and $c_0(V, \mu)$ spaces (`arXiv:2312.13934v2`,
Sections 1 and 5).

## Main declarations

- **Linear dynamics bridges**: `Papers.arxiv_2312_13934.isHypercyclic_of_prodMap`,
  `Papers.arxiv_2312_13934.isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing`,
  `Papers.arxiv_2312_13934.isHypercyclic_prodMap_of_isTopologicallyMixing`,
  `Papers.arxiv_2312_13934.isHypercyclic_prodMap_of_dense_tendsto_zero`,
  `Papers.arxiv_2312_13934.exists_large_iterate_mem_of_isHypercyclic`,
  `Papers.arxiv_2312_13934.isTopologicallyMixing_of_semiconj_surjective`,
  `Papers.arxiv_2312_13934.isHypercyclic_of_semiconj_surjective`,
  `Papers.arxiv_2312_13934.isHypercyclic_prodMap_of_semiconj_surjective`.
- **Subdigraph inheritance**: `Papers.arxiv_2312_13934.subdigraph_chi_finite`,
  `Papers.arxiv_2312_13934.subdigraph_backwardShiftFun_eq`, `Papers.arxiv_2312_13934.extendFun`,
  `Papers.arxiv_2312_13934.restrictLp`, `Papers.arxiv_2312_13934.extendByZeroLp`,
  `Papers.arxiv_2312_13934.subdigraphBackwardShiftLp`,
  `Papers.arxiv_2312_13934.subdigraph_backwardShift_inheritance_lp`,
  `Papers.arxiv_2312_13934.restrictC0`, `Papers.arxiv_2312_13934.extendByZeroC0`,
  `Papers.arxiv_2312_13934.subdigraphBackwardShiftC0`,
  `Papers.arxiv_2312_13934.subdigraph_backwardShift_inheritance_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`):

- Section 1 (linear dynamics equivalences and transitivity): `isHypercyclic_of_prodMap`,
  `isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing`,
  `exists_large_iterate_mem_of_isHypercyclic`.
- Section 5 (`\label{subg}`, Proposition on subdigraph inheritance):
  `subdigraph_backwardShift_inheritance_lp`, `subdigraph_backwardShift_inheritance_c0`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Linear dynamics bridges and quasi-conjugacy -/

section LinearDynamicsBridges

private lemma prodMap_pow_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (n : ℕ) (p : X × X) :
    ((T.prodMap T) ^ n) p = ((T ^ n) p.1, (T ^ n) p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply,
      ← Dynamics.clm_pow_apply_eq_iterate, ih]
    simp [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply]

/-- If `T.prodMap T` is hypercyclic on `X × X`, then `T` is hypercyclic on `X`. -/
theorem isHypercyclic_of_prodMap {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} (hT : Dynamics.IsHypercyclic (T.prodMap T)) :
    Dynamics.IsHypercyclic T := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Dynamics.isHypercyclic_iff.mp hT
  refine Dynamics.isHypercyclic_iff.mpr ⟨x, dense_iff_inter_open.mpr fun U hU hUne ↦ ?_⟩
  obtain ⟨⟨z, w⟩, ⟨hzU, _⟩, ⟨n, hn⟩⟩ :=
    (Dynamics.isHypercyclicVector_iff.mp hxy).inter_open_nonempty (U ×ˢ Set.univ)
      (hU.prod isOpen_univ) (hUne.prod ⟨y, trivial⟩)
  dsimp only at hn; rw [prodMap_pow_apply, Prod.mk.injEq] at hn
  exact ⟨(T ^ n) x, hn.1 ▸ hzU, ⟨n, rfl⟩⟩

/-- On a separable Banach space over a nontrivially normed field, hypercyclicity of
`T.prodMap T` is equivalent to topological weak mixing of `T`. -/
theorem isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (T : X →L[𝕜] X) :
    Dynamics.IsHypercyclic (T.prodMap T) ↔ Dynamics.IsTopologicallyWeaklyMixing (⇑T) := by
  have h1 := Dynamics.isHypercyclic_iff_isTopologicallyTransitive (T.prodMap T)
  rwa [ContinuousLinearMap.coe_prodMap', ← Dynamics.isTopologicallyWeaklyMixing_iff] at h1

/-- On a separable Banach space over a nontrivially normed field, topological mixing of `T`
implies hypercyclicity of `T.prodMap T`. -/
theorem isHypercyclic_prodMap_of_isTopologicallyMixing {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] {T : X →L[𝕜] X}
    (hT : Dynamics.IsTopologicallyMixing (⇑T)) : Dynamics.IsHypercyclic (T.prodMap T) :=
  (isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing T).mpr hT.isTopologicallyWeaklyMixing

/-- Hypercyclicity Criterion on a separable Banach space: if `T ^ (n k) x → 0` on a dense set
`D₁`, while `S k y → 0` and `T ^ (n k) (S k y) → y` on a dense set `D₂`, then `T.prodMap T` is
hypercyclic. -/
theorem isHypercyclic_prodMap_of_dense_tendsto_zero {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] {T : X →L[𝕜] X} {D₁ D₂ : Set X}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) {n : ℕ → ℕ} {S : ℕ → X → X}
    (hT0 : ∀ x ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (S k y)) Filter.atTop (nhds y)) :
    Dynamics.IsHypercyclic (T.prodMap T) := by
  refine Dynamics.isHypercyclic_of_dense_tendsto_zero (T := T.prodMap T)
    (D₁ := D₁ ×ˢ D₁) (D₂ := D₂ ×ˢ D₂) (hD₁.prod hD₁) (hD₂.prod hD₂)
    (n := n) (S := fun k p ↦ (S k p.1, S k p.2)) ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    exact ((hT0 x₁ hx₁).prodMk_nhds (hT0 x₂ hx₂)).congr
      fun k ↦ (prodMap_pow_apply T (n k) (x₁, x₂)).symm
  · rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩; exact (hS0 y₁ hy₁).prodMk_nhds (hS0 y₂ hy₂)
  · rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    exact ((hTS y₁ hy₁).prodMk_nhds (hTS y₂ hy₂)).congr
      fun k ↦ (prodMap_pow_apply T (n k) (S k y₁, S k y₂)).symm

private lemma nonempty_sdiff_finset_perfect {X : Type*} [TopologicalSpace X]
    [T1Space X] [PerfectSpace X] (s : Finset X) {W : Set X} (hW : IsOpen W)
    (hWne : W.Nonempty) : (W \ (s : Set X)).Nonempty := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using hWne
  | cons a s _ ih =>
    obtain ⟨w, hwW, hws⟩ := ih
    by_cases hwa : w = a
    · subst hwa
      obtain ⟨z, ⟨⟨hzW, hzs⟩, _⟩, hzw⟩ := preperfect_iff_nhds.mp hW.preperfect w hwW _
        ((hW.sdiff s.finite_toSet.isClosed).mem_nhds ⟨hwW, hws⟩)
      exact ⟨z, hzW, by simp [hzw, hzs]⟩
    · exact ⟨w, hwW, by simp [hwa, hws]⟩

/-- For any hypercyclic operator `T` on a nontrivial $T_1$ topological vector space over a
nontrivially normed field, any nonempty open sets `U, V` and any `N : ℕ` admit `n > N` and
`x ∈ U` with `(T ^ n) x ∈ V`. -/
theorem exists_large_iterate_mem_of_isHypercyclic {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] [Nontrivial X]
    {T : X →L[𝕜] X} (hT : Dynamics.IsHypercyclic T)
    {U V : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty)
    (N : ℕ) : ∃ n > N, ∃ x ∈ U, (T ^ n) x ∈ V := by
  classical
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  obtain ⟨x₀, hx₀⟩ := Dynamics.isHypercyclic_iff.mp hT
  have hx₀' := Dynamics.isHypercyclicVector_iff.mp hx₀
  obtain ⟨_, huU, ⟨n₁, rfl⟩⟩ := hx₀'.inter_open_nonempty U hU hUne
  let s : Finset X := (Finset.range (n₁ + N + 1)).image fun j : ℕ ↦ (T ^ j) x₀
  obtain ⟨_, ⟨hvV, hvs⟩, ⟨n₂, rfl⟩⟩ := hx₀'.inter_open_nonempty (V \ (s : Set X))
    (hV.sdiff s.finite_toSet.isClosed) (nonempty_sdiff_finset_perfect s hV hVne)
  have hgt : n₁ + N < n₂ := by
    by_contra hle
    exact hvs (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n₂, Finset.mem_range.mpr (by omega), rfl⟩))
  refine ⟨n₂ - n₁, by omega, (T ^ n₁) x₀, huU, ?_⟩
  rw [Dynamics.clm_pow_apply_eq_iterate, Dynamics.clm_pow_apply_eq_iterate,
    ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega),
    ← Dynamics.clm_pow_apply_eq_iterate]
  exact hvV

private lemma semiconj_clm_pow {𝕜 Xtilde X : Type*} [Semiring 𝕜]
    [AddCommMonoid Xtilde] [Module 𝕜 Xtilde] [TopologicalSpace Xtilde]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {Ttilde : Xtilde →L[𝕜] Xtilde} {T : X →L[𝕜] X} {R : Xtilde →L[𝕜] X}
    (hsemi : R.comp Ttilde = T.comp R) (n : ℕ) (x : Xtilde) :
    R ((Ttilde ^ n) x) = (T ^ n) (R x) := by
  have hsem : Function.Semiconj R Ttilde T := fun y ↦ congrArg (fun f : Xtilde →L[𝕜] X ↦ f y) hsemi
  rw [Dynamics.clm_pow_apply_eq_iterate, Dynamics.clm_pow_apply_eq_iterate]
  exact (hsem.iterate_right n).eq x

/-- Topological mixing is inherited along a continuous surjective linear semiconjugacy. -/
theorem isTopologicallyMixing_of_semiconj_surjective {𝕜 Xtilde X : Type*} [Semiring 𝕜]
    [AddCommMonoid Xtilde] [Module 𝕜 Xtilde] [TopologicalSpace Xtilde]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {Ttilde : Xtilde →L[𝕜] Xtilde} {T : X →L[𝕜] X} {R : Xtilde →L[𝕜] X}
    (hT : Dynamics.IsTopologicallyMixing (⇑Ttilde))
    (hsurj : Function.Surjective R) (hsemi : R.comp Ttilde = T.comp R) :
    Dynamics.IsTopologicallyMixing (⇑T) := by
  rw [Dynamics.isTopologicallyMixing_clm_iff] at hT ⊢
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨u', rfl⟩ := hsurj u; obtain ⟨v', rfl⟩ := hsurj v
  obtain ⟨N, hN⟩ := hT (R ⁻¹' U) (R ⁻¹' V) (hU.preimage R.continuous) ⟨u', hu⟩
    (hV.preimage R.continuous) ⟨v', hv⟩
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hN n hn
  exact ⟨(T ^ n) (R x), ⟨R x, hxU, rfl⟩, by rw [← semiconj_clm_pow hsemi n x]; exact hxV⟩

/-- Hypercyclicity is inherited along a continuous surjective linear semiconjugacy. -/
theorem isHypercyclic_of_semiconj_surjective {𝕜 Xtilde X : Type*} [Semiring 𝕜]
    [AddCommMonoid Xtilde] [Module 𝕜 Xtilde] [TopologicalSpace Xtilde]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {Ttilde : Xtilde →L[𝕜] Xtilde} {T : X →L[𝕜] X} {R : Xtilde →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic Ttilde)
    (hsurj : Function.Surjective R) (hsemi : R.comp Ttilde = T.comp R) :
    Dynamics.IsHypercyclic T := by
  obtain ⟨x₀, hx₀⟩ := Dynamics.isHypercyclic_iff.mp hT
  refine Dynamics.isHypercyclic_iff.mpr ⟨R x₀, dense_iff_inter_open.mpr fun U hU ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨u', rfl⟩ := hsurj u
  obtain ⟨_, hyU, ⟨n, rfl⟩⟩ := (Dynamics.isHypercyclicVector_iff.mp hx₀).inter_open_nonempty
    (R ⁻¹' U) (hU.preimage R.continuous) ⟨u', hu⟩
  exact ⟨(T ^ n) (R x₀), by rw [← semiconj_clm_pow hsemi n x₀]; exact hyU, ⟨n, rfl⟩⟩

/-- Hypercyclicity of `T.prodMap T` is inherited along a continuous surjective linear
semiconjugacy. -/
theorem isHypercyclic_prodMap_of_semiconj_surjective {𝕜 Xtilde X : Type*} [Semiring 𝕜]
    [AddCommMonoid Xtilde] [Module 𝕜 Xtilde] [TopologicalSpace Xtilde]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {Ttilde : Xtilde →L[𝕜] Xtilde} {T : X →L[𝕜] X} {R : Xtilde →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic (Ttilde.prodMap Ttilde))
    (hsurj : Function.Surjective R) (hsemi : R.comp Ttilde = T.comp R) :
    Dynamics.IsHypercyclic (T.prodMap T) := by
  have hcomp : (R.prodMap R).comp (Ttilde.prodMap Ttilde) = (T.prodMap T).comp (R.prodMap R) :=
    ContinuousLinearMap.ext fun p ↦ Prod.ext
      (congrArg (fun f : Xtilde →L[𝕜] X ↦ f p.1) hsemi)
      (congrArg (fun f : Xtilde →L[𝕜] X ↦ f p.2) hsemi)
  exact isHypercyclic_of_semiconj_surjective hT (hsurj.prodMap hsurj) hcomp

end LinearDynamicsBridges

/-! ### 2. Subdigraph inheritance -/

section SubdigraphCommon

/-- A subgraph `G` of `Gtilde` on `S : Set Vtilde` inherits finite out-neighborhoods. -/
theorem subdigraph_chi_finite {Vtilde : Type*} {Gtilde : Digraph Vtilde} {S : Set Vtilde}
    {G : Digraph S} (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite) (v : S) : (chi G v).Finite := by
  refine ((htilde_fin v).subset fun u hu ↦ ?_).of_finite_image Subtype.val_injective.injOn
  obtain ⟨w, hw, rfl⟩ := hu; exact mem_chi_iff.mpr (hsub v w (mem_chi_iff.mp hw))

/-- Under `hsub` and `hout`, the backward shift on `Gtilde` restricts to that on `G`. -/
theorem subdigraph_backwardShiftFun_eq {Vtilde : Type*} {Gtilde : Digraph Vtilde}
    {S : Set Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (hfin : ∀ v : S, (chi G v).Finite) (f : Vtilde → ℂ) (v : S) :
    backwardShiftFun Gtilde htilde_fin f v = backwardShiftFun G hfin (f ∘ Subtype.val) v := by
  classical
  have himage : (htilde_fin v).toFinset = (hfin v).toFinset.image Subtype.val := by
    ext u; simp only [Set.Finite.mem_toFinset, mem_chi_iff, Finset.mem_image]
    exact ⟨fun hadj ↦ let ⟨w, hw, hgw⟩ := hout v u hadj; ⟨w, hgw, hw⟩,
      fun ⟨w, hgw, hw⟩ ↦ hw ▸ hsub v w hgw⟩
  rw [backwardShiftFun_def, himage, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
    backwardShiftFun_def]
  rfl

/-- Extends a function `g : S → ℂ` by zero outside `S : Set Vtilde`. -/
noncomputable def extendFun {Vtilde : Type*} (S : Set Vtilde) (g : S → ℂ) (u : Vtilde) : ℂ := by
  classical exact if hu : u ∈ S then g ⟨u, hu⟩ else 0

lemma extendFun_def {Vtilde : Type*} (S : Set Vtilde) (g : S → ℂ) (u : Vtilde) :
    extendFun S g u = by classical exact if hu : u ∈ S then g ⟨u, hu⟩ else 0 := by
  rfl

@[simp] lemma extendFun_coe {Vtilde : Type*} {S : Set Vtilde} (g : S → ℂ) (v : S) :
    extendFun S g v = g v := by classical simp [extendFun, v.2]

lemma extendFun_of_notMem {Vtilde : Type*} {S : Set Vtilde} (g : S → ℂ) {u : Vtilde}
    (hu : u ∉ S) : extendFun S g u = 0 := by classical simp [extendFun, hu]

private lemma extendFun_add {Vtilde : Type*} (S : Set Vtilde) (g₁ g₂ : S → ℂ) (u : Vtilde) :
    extendFun S (g₁ + g₂) u = extendFun S g₁ u + extendFun S g₂ u := by
  classical by_cases hu : u ∈ S <;> simp [extendFun, hu]

private lemma extendFun_smul {Vtilde : Type*} (S : Set Vtilde) (c : ℂ) (g : S → ℂ) (u : Vtilde) :
    extendFun S (c • g) u = c * extendFun S g u := by
  classical by_cases hu : u ∈ S <;> simp [extendFun, hu]

end SubdigraphCommon

section SubdigraphLp

private lemma sum_extendFun_rpow_eq {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (p : ℝ≥0∞) {hp : 0 < p.toReal} (g : S → ℂ) (s : Finset Vtilde) :
    ∑ u ∈ s, ‖μ u * extendFun S g u‖ ^ p.toReal =
      ∑ v ∈ s.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h), ‖μ v * g v‖ ^ p.toReal := by
  have h1 : ∀ u ∈ s, u ∉ Set.range (Subtype.val : S → Vtilde) →
      ‖μ u * extendFun S g u‖ ^ p.toReal = 0 := fun u _ hu ↦ by
    have huS : u ∉ S := fun h ↦ hu ⟨⟨u, h⟩, rfl⟩
    rw [extendFun_of_notMem g huS, mul_zero, norm_zero, Real.zero_rpow hp.ne']
  rw [← Finset.sum_preimage Subtype.val s (fun _ _ _ _ h ↦ Subtype.ext h) _ h1]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [extendFun_coe]

/-- Restriction of a weighted $\ell^p$ sequence to a subset `S : Set Vtilde`. -/
lemma memℓp_restrict {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) {f : WeightedLp μ hμ p} :
    Memℓp (fun v : S ↦ μ v * f v) p := by
  have hf := weightedLp_memℓp_mul f
  rcases p.trichotomy with rfl | rfl | hp
  · exact memℓp_zero_iff.mpr <|
      (hf.finite_dsupport.preimage Subtype.val_injective.injOn).subset fun _ h ↦ h
  · obtain ⟨C, hC⟩ := hf.bddAbove
    exact memℓp_infty_iff.mpr ⟨C, fun _ ⟨v, hv⟩ ↦ hv ▸ hC ⟨v.1, rfl⟩⟩
  · exact (memℓp_gen_iff hp).mpr ((hf.summable hp).comp_injective Subtype.val_injective)

/-- Zero-extension of a weighted $\ell^p$ sequence from `S : Set Vtilde` to `Vtilde`. -/
lemma memℓp_extendByZero {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) (g : WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p) :
    Memℓp (fun u : Vtilde ↦ μ u * extendFun S g u) p := by
  have hg := weightedLp_memℓp_mul g
  rcases p.trichotomy with rfl | rfl | hp
  · refine memℓp_zero_iff.mpr <|
      (hg.finite_dsupport.image Subtype.val).subset fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq] at hu; by_cases huS : u ∈ S
    · exact ⟨⟨u, huS⟩, by simpa [extendFun_coe g ⟨u, huS⟩] using hu, rfl⟩
    · rw [extendFun_of_notMem g huS, mul_zero] at hu; exact (hu rfl).elim
  · obtain ⟨C, hC⟩ := hg.bddAbove
    refine memℓp_infty_iff.mpr ⟨max C 0, ?_⟩; rintro _ ⟨u, rfl⟩; dsimp only
    by_cases huS : u ∈ S
    · have heq : extendFun S g u = g ⟨u, huS⟩ := extendFun_coe g ⟨u, huS⟩
      rw [heq]; exact (hC ⟨⟨u, huS⟩, rfl⟩).trans (le_max_left C 0)
    · rw [extendFun_of_notMem g huS, mul_zero, norm_zero]; exact le_max_right C 0
  · refine memℓp_gen' (C := ∑' v : S, ‖μ v * g v‖ ^ p.toReal) fun s ↦ ?_
    rw [sum_extendFun_rpow_eq S μ p (hp := hp) g s]
    exact (hg.summable hp).sum_le_tsum _ fun _ _ ↦ by positivity

private lemma norm_restrictLp_raw_le {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) :
    ‖mkWeightedLp (μ := fun v : S ↦ μ v) (hμ := fun v ↦ hμ v) (f ∘ Subtype.val)
      (memℓp_restrict S μ hμ p)‖ ≤ ‖f‖ := by
  classical
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [← norm_toUnweightedLp]
    refine lp.norm_le_of_forall_le (norm_nonneg f) fun v ↦ ?_
    simpa only [toUnweightedLp_apply, mkWeightedLp_apply, Function.comp_apply] using
      weightedLp_norm_mul_apply_le_norm f v.1
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    refine norm_le_of_forall_sum_le_weightedLp hp_pos (norm_nonneg f) fun s ↦ ?_
    have himg : ∑ v ∈ s, ‖μ v * f v‖ ^ p.toReal =
        ∑ u ∈ s.image Subtype.val, ‖μ u * f u‖ ^ p.toReal :=
      (Finset.sum_image (f := fun u : Vtilde ↦ ‖μ u * f u‖ ^ p.toReal)
        fun _ _ _ _ h ↦ Subtype.ext h).symm
    change ∑ v ∈ s, ‖μ v * (mkWeightedLp (μ := fun v : S ↦ μ v) (hμ := fun v ↦ hμ v)
      (f ∘ Subtype.val) (memℓp_restrict S μ hμ p)) v‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal
    simp only [mkWeightedLp_apply, Function.comp_apply]
    rw [himg, ← norm_toUnweightedLp f]
    simpa only [toUnweightedLp_apply] using
      lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp f) (s.image Subtype.val)

/-- Continuous linear restriction `f ↦ f ∘ Subtype.val` on `WeightedLp`. -/
noncomputable def restrictLp {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WeightedLp μ hμ p →L[ℂ] WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkWeightedLp (μ := fun v : S ↦ μ v) (hμ := fun v ↦ hμ v)
        (f ∘ Subtype.val) (memℓp_restrict S μ hμ p)
      map_add' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp }
    1 fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        norm_restrictLp_raw_le S μ hμ p f

@[simp, grind =] lemma restrictLp_apply {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) (v : S) :
    restrictLp S μ hμ p f v = f v := by
  simp [restrictLp]

/-- `restrictLp` is a contraction. -/
theorem norm_restrictLp_le {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) :
    ‖restrictLp S μ hμ p f‖ ≤ ‖f‖ := norm_restrictLp_raw_le S μ hμ p f

/-- Continuous linear zero-extension outside `S` on `WeightedLp`. -/
noncomputable def extendByZeroLp {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p →L[ℂ] WeightedLp μ hμ p :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ mkWeightedLp (μ := μ) (hμ := hμ) (extendFun S g)
        (memℓp_extendByZero S μ hμ p g)
      map_add' := fun g₁ g₂ ↦ SequenceSpace.WeightedLp.ext fun u ↦ by
        simp only [mkWeightedLp_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply]
        exact extendFun_add S g₁ g₂ u
      map_smul' := fun c g ↦ SequenceSpace.WeightedLp.ext fun u ↦ by
        simp only [mkWeightedLp_apply, RingHom.id_apply, SequenceSpace.WeightedLp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        exact extendFun_smul S c g u }
    1 fun g ↦ by
      rw [one_mul]; rcases eq_or_ne p ⊤ with rfl | hp_top
      · rw [← norm_toUnweightedLp]
        refine lp.norm_le_of_forall_le (norm_nonneg g) fun u ↦ ?_
        simp only [toUnweightedLp_apply, LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply]
        by_cases hu : u ∈ S
        · have heq : extendFun S g u = g ⟨u, hu⟩ := extendFun_coe g ⟨u, hu⟩
          rw [heq]; exact weightedLp_norm_mul_apply_le_norm g ⟨u, hu⟩
        · rw [extendFun_of_notMem g hu, mul_zero, norm_zero]; exact norm_nonneg g
      · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
        refine norm_le_of_forall_sum_le_weightedLp hp_pos (norm_nonneg g) fun s ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply]
        rw [sum_extendFun_rpow_eq S μ p (hp := hp_pos) g s, ← norm_toUnweightedLp g]
        simpa only [toUnweightedLp_apply] using
          lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp g) _

@[simp, grind =] lemma extendByZeroLp_apply {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p) (u : Vtilde) :
    extendByZeroLp S μ hμ p g u = extendFun S g u := by
  simp [extendByZeroLp]

@[simp] theorem restrictLp_extendByZeroLp {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p) :
    restrictLp S μ hμ p (extendByZeroLp S μ hμ p g) = g := by
  ext v; simp [extendFun_coe]

/-- `restrictLp` is surjective. -/
theorem surjective_restrictLp {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Surjective (restrictLp S μ hμ p) :=
  fun g ↦ ⟨extendByZeroLp S μ hμ p g, restrictLp_extendByZeroLp S μ hμ p g⟩

/-- The induced backward shift on the subdigraph `G` on `WeightedLp`. -/
noncomputable def subdigraphBackwardShiftLp {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p) :
    WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p →L[ℂ]
      WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p :=
  (restrictLp S μ hμ p).comp (Btilde.comp (extendByZeroLp S μ hμ p))

/-- Under the subdigraph conditions, `subdigraphBackwardShiftLp` realizes `backwardShiftFun G`. -/
theorem subdigraphBackwardShiftLp_apply {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Gtilde : Digraph Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun Gtilde htilde_fin f v)
    (g : WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p) (v : S) :
    subdigraphBackwardShiftLp S μ hμ p Btilde g v =
      backwardShiftFun G (subdigraph_chi_finite hsub htilde_fin) g v := by
  change restrictLp S μ hμ p (Btilde (extendByZeroLp S μ hμ p g)) v =
    backwardShiftFun G (subdigraph_chi_finite hsub htilde_fin) g v
  rw [restrictLp_apply, hBtilde, subdigraph_backwardShiftFun_eq hsub hout htilde_fin
    (subdigraph_chi_finite hsub htilde_fin)]
  congr 1; ext w; simp only [Function.comp_apply, extendByZeroLp_apply, extendFun_coe]

/-- Semiconjugacy `R.comp Btilde = B.comp R` on `WeightedLp`. -/
theorem restrictLp_comp_eq_subdigraphBackwardShiftLp {Vtilde : Type*} (S : Set Vtilde)
    (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Gtilde : Digraph Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun Gtilde htilde_fin f v) :
    (restrictLp S μ hμ p).comp Btilde =
      (subdigraphBackwardShiftLp S μ hμ p Btilde).comp (restrictLp S μ hμ p) := by
  ext f v; simp only [ContinuousLinearMap.comp_apply, restrictLp_apply]
  rw [hBtilde, subdigraphBackwardShiftLp_apply S μ hμ p hsub hout htilde_fin Btilde hBtilde,
    subdigraph_backwardShiftFun_eq hsub hout htilde_fin (subdigraph_chi_finite hsub htilde_fin)]
  congr 1; ext w; simp [restrictLp_apply]

/-- **Subdigraph dynamical inheritance on $\ell^p$**: if $G$ is a subgraph of $\tilde{G}$ on
$S \subseteq \tilde{V}$ containing all edges starting in $S$, and $\tilde{B}$ is bounded on
$\ell^p(\tilde{V}, \mu)$, then the backward shift $B$ on $\ell^p(S, \mu)$ is bounded and inherits
topological mixing, weak mixing, and hypercyclicity from $\tilde{B}$. -/
theorem subdigraph_backwardShift_inheritance_lp {Vtilde : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Gtilde : Digraph Vtilde} {S : Set Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun Gtilde htilde_fin f v) :
    ∃ B : WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p →L[ℂ]
        WeightedLp (fun v : S ↦ μ v) (fun v ↦ hμ v) p,
      (∀ g v, B g v = backwardShiftFun G (subdigraph_chi_finite hsub htilde_fin) g v) ∧
        (Dynamics.IsTopologicallyMixing ⇑Btilde → Dynamics.IsTopologicallyMixing ⇑B) ∧
        (Dynamics.IsHypercyclic (Btilde.prodMap Btilde) → Dynamics.IsHypercyclic (B.prodMap B)) ∧
        (Dynamics.IsHypercyclic Btilde → Dynamics.IsHypercyclic B) :=
  let R := restrictLp S μ hμ p
  let B := subdigraphBackwardShiftLp S μ hμ p Btilde
  have hsurj : Function.Surjective R := surjective_restrictLp S μ hμ p
  have hsemi : R.comp Btilde = B.comp R :=
    restrictLp_comp_eq_subdigraphBackwardShiftLp S μ hμ p hsub hout htilde_fin Btilde hBtilde
  ⟨B, subdigraphBackwardShiftLp_apply S μ hμ p hsub hout htilde_fin Btilde hBtilde,
    fun h ↦ isTopologicallyMixing_of_semiconj_surjective h hsurj hsemi,
    fun h ↦ isHypercyclic_prodMap_of_semiconj_surjective h hsurj hsemi,
    fun h ↦ isHypercyclic_of_semiconj_surjective h hsurj hsemi⟩

end SubdigraphLp

section SubdigraphC0

/-- Restriction of a weighted $c_0$ sequence to a subset `S : Set Vtilde`. -/
lemma tendsto_restrict {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0)
    {f : WeightedC0 μ hμ} :
    Filter.Tendsto (fun v : S ↦ μ v * f v) Filter.cofinite (nhds 0) :=
  f.tendsto_mul.comp Subtype.val_injective.tendsto_cofinite

/-- Zero-extension of a weighted $c_0$ sequence from `S : Set Vtilde` to `Vtilde`. -/
lemma tendsto_extendByZero {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (g : WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v)) :
    Filter.Tendsto (fun u : Vtilde ↦ μ u * extendFun S g u) Filter.cofinite (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_cofinite.mpr ?_
  have hfinS : {v : S | ¬ dist (μ v * g v) 0 < ε}.Finite :=
    Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp g.tendsto_mul ε hε)
  refine (hfinS.image Subtype.val).subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq] at hu; by_cases huS : u ∈ S
  · exact ⟨⟨u, huS⟩, by simpa [extendFun_coe g ⟨u, huS⟩] using hu, rfl⟩
  · rw [extendFun_of_notMem g huS, mul_zero, dist_self] at hu; exact (hu hε).elim

/-- Continuous linear restriction `f ↦ f ∘ Subtype.val` on `WeightedC0`. -/
noncomputable def restrictC0 {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) :
    WeightedC0 μ hμ →L[ℂ] WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f ∘ Subtype.val, tendsto_restrict S μ hμ⟩
      map_add' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]; exact WeightedC0.norm_le_of_forall_le (norm_nonneg f) fun v ↦
        WeightedC0.norm_mul_apply_le_norm f v.1

@[simp, grind =] lemma restrictC0_apply {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (f : WeightedC0 μ hμ) (v : S) : restrictC0 S μ hμ f v = f v := by
  rfl

/-- `restrictC0` is a contraction. -/
theorem norm_restrictC0_le {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (f : WeightedC0 μ hμ) : ‖restrictC0 S μ hμ f‖ ≤ ‖f‖ :=
  WeightedC0.norm_le_of_forall_le (norm_nonneg f) fun v ↦ WeightedC0.norm_mul_apply_le_norm f v.1

/-- Continuous linear zero-extension outside `S` on `WeightedC0`. -/
noncomputable def extendByZeroC0 {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) :
    WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v) →L[ℂ] WeightedC0 μ hμ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨extendFun S g, tendsto_extendByZero S μ hμ g⟩
      map_add' := fun g₁ g₂ ↦ WeightedC0.ext fun u ↦ by
        simp only [WeightedC0.coe_add, Pi.add_apply]
        exact extendFun_add S g₁ g₂ u
      map_smul' := fun c g ↦ WeightedC0.ext fun u ↦ by
        simp only [RingHom.id_apply, WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact extendFun_smul S c g u }
    1 fun g ↦ by
      rw [one_mul]; refine WeightedC0.norm_le_of_forall_le (norm_nonneg g) fun u ↦ ?_
      change ‖μ u * extendFun S g u‖ ≤ ‖g‖
      by_cases hu : u ∈ S
      · have heq : extendFun S g u = g ⟨u, hu⟩ := extendFun_coe g ⟨u, hu⟩
        rw [heq]; exact WeightedC0.norm_mul_apply_le_norm g ⟨u, hu⟩
      · rw [extendFun_of_notMem g hu, mul_zero, norm_zero]; exact norm_nonneg g

@[simp, grind =] lemma extendByZeroC0_apply {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (g : WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v)) (u : Vtilde) :
    extendByZeroC0 S μ hμ g u = extendFun S g u := by
  rfl

@[simp] theorem restrictC0_extendByZeroC0 {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (g : WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v)) :
    restrictC0 S μ hμ (extendByZeroC0 S μ hμ g) = g := by
  ext v; simp [extendFun_coe]

/-- `restrictC0` is surjective. -/
theorem surjective_restrictC0 {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) : Function.Surjective (restrictC0 S μ hμ) :=
  fun g ↦ ⟨extendByZeroC0 S μ hμ g, restrictC0_extendByZeroC0 S μ hμ g⟩

/-- The induced backward shift on the subdigraph `G` on `WeightedC0`. -/
noncomputable def subdigraphBackwardShiftC0 {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ) :
    WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v) →L[ℂ]
      WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v) :=
  (restrictC0 S μ hμ).comp (Btilde.comp (extendByZeroC0 S μ hμ))

/-- Under the subdigraph conditions, `subdigraphBackwardShiftC0` realizes `backwardShiftFun G`. -/
theorem subdigraphBackwardShiftC0_apply {Vtilde : Type*} (S : Set Vtilde) (μ : Vtilde → ℂ)
    (hμ : ∀ v, μ v ≠ 0) {Gtilde : Digraph Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun Gtilde htilde_fin f v)
    (g : WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v)) (v : S) :
    subdigraphBackwardShiftC0 S μ hμ Btilde g v =
      backwardShiftFun G (subdigraph_chi_finite hsub htilde_fin) g v := by
  change restrictC0 S μ hμ (Btilde (extendByZeroC0 S μ hμ g)) v =
    backwardShiftFun G (subdigraph_chi_finite hsub htilde_fin) g v
  rw [restrictC0_apply, hBtilde, subdigraph_backwardShiftFun_eq hsub hout htilde_fin
    (subdigraph_chi_finite hsub htilde_fin)]
  congr 1; ext w; simp only [Function.comp_apply, extendByZeroC0_apply, extendFun_coe]

/-- Semiconjugacy `R.comp Btilde = B.comp R` on `WeightedC0`. -/
theorem restrictC0_comp_eq_subdigraphBackwardShiftC0 {Vtilde : Type*} (S : Set Vtilde)
    (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0) {Gtilde : Digraph Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun Gtilde htilde_fin f v) :
    (restrictC0 S μ hμ).comp Btilde =
      (subdigraphBackwardShiftC0 S μ hμ Btilde).comp (restrictC0 S μ hμ) := by
  ext f v; simp only [ContinuousLinearMap.comp_apply, restrictC0_apply]
  rw [hBtilde, subdigraphBackwardShiftC0_apply S μ hμ hsub hout htilde_fin Btilde hBtilde,
    subdigraph_backwardShiftFun_eq hsub hout htilde_fin (subdigraph_chi_finite hsub htilde_fin)]
  rfl

/-- **Subdigraph dynamical inheritance on $c_0$**: if $G$ is a subgraph of $\tilde{G}$ on
$S \subseteq \tilde{V}$ containing all edges starting in $S$, and $\tilde{B}$ is bounded on
$c_0(\tilde{V}, \mu)$, then the backward shift $B$ on $c_0(S, \mu)$ is bounded and inherits
topological mixing, weak mixing, and hypercyclicity from $\tilde{B}$. -/
theorem subdigraph_backwardShift_inheritance_c0 {Vtilde : Type*}
    {Gtilde : Digraph Vtilde} {S : Set Vtilde} {G : Digraph S}
    (hsub : ∀ v w : S, G.Adj v w → Gtilde.Adj v w)
    (hout : ∀ v : S, ∀ u : Vtilde, Gtilde.Adj v u → ∃ w : S, (w : Vtilde) = u ∧ G.Adj v w)
    (htilde_fin : ∀ v : Vtilde, (chi Gtilde v).Finite)
    (μ : Vtilde → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun Gtilde htilde_fin f v) :
    ∃ B : WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v) →L[ℂ]
        WeightedC0 (fun v : S ↦ μ v) (fun v ↦ hμ v),
      (∀ g v, B g v = backwardShiftFun G (subdigraph_chi_finite hsub htilde_fin) g v) ∧
        (Dynamics.IsTopologicallyMixing ⇑Btilde → Dynamics.IsTopologicallyMixing ⇑B) ∧
        (Dynamics.IsHypercyclic (Btilde.prodMap Btilde) → Dynamics.IsHypercyclic (B.prodMap B)) ∧
        (Dynamics.IsHypercyclic Btilde → Dynamics.IsHypercyclic B) :=
  let R := restrictC0 S μ hμ
  let B := subdigraphBackwardShiftC0 S μ hμ Btilde
  have hsurj : Function.Surjective R := surjective_restrictC0 S μ hμ
  have hsemi : R.comp Btilde = B.comp R :=
    restrictC0_comp_eq_subdigraphBackwardShiftC0 S μ hμ hsub hout htilde_fin Btilde hBtilde
  ⟨B, subdigraphBackwardShiftC0_apply S μ hμ hsub hout htilde_fin Btilde hBtilde,
    fun h ↦ isTopologicallyMixing_of_semiconj_surjective h hsurj hsemi,
    fun h ↦ isHypercyclic_prodMap_of_semiconj_surjective h hsurj hsemi,
    fun h ↦ isHypercyclic_of_semiconj_surjective h hsurj hsemi⟩

end SubdigraphC0

end Papers.arxiv_2312_13934
