module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_15818.ClassGC

import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Central Subspaces, $\mathcal{A}$-$C$-Subspaces, and $n.X.I.P.$

This module formalizes Definitions 1.5–1.9 (`\label{D3}`, `\label{D2}`) and Remark 1.8
(`\label{R1}`) of Subsection 1.2 (`main.tex` lines 154–191) of Das and Paul (`arXiv:2311.15818v2`).

## Main declarations

* Central and $\mathcal{A}$-$C$-subspaces (Definitions 1.5–1.6): `IsCentralSubspace`,
  `IsAlmostACSubspace`, `IsACSubspace`, `HasAlmostAIP`, `HasAIP`, `hasClassGC_iff_hasFIP`,
  `isCentralSubspace_iff_isACSubspace_finite`.
* $n.X.I.P.$ and Banach ideals (Definitions 1.7, 1.9 & Remark 1.8): `HasNXIP`, `IsBanachIdeal`,
  `forall_hasNXIP_iff_isAlmostACSubspace_finite`, `IsBanachIdeal.hasNXIP`,
  `IsCentralSubspace.of_isIdempotentElem_norm_le_one`,
  `IsBanachIdeal.of_isIdempotentElem_norm_le_one`, `HasRestrictedNXIP`,
  `IsRestrictedCentralSubspace`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Subsection 1.2:
  - Definition 1.5 (`\label{D3}`, lines 154–156): `IsCentralSubspace`.
  - Definition 1.6 (`\label{D2}`, lines 160–167) & lines 169–170: `IsAlmostACSubspace`,
    `IsACSubspace`, `HasAlmostAIP`, `HasAIP`, `hasClassGC_iff_hasFIP`,
    `isCentralSubspace_iff_isACSubspace_finite`.
  - Definition 1.7 (lines 172–177) & Remark 1.8 (`\label{R1}`, lines 179–185): `HasNXIP`,
    `IsBanachIdeal`, `forall_hasNXIP_iff_isAlmostACSubspace_finite`, `IsBanachIdeal.hasNXIP`,
    `IsCentralSubspace.of_isIdempotentElem_norm_le_one`,
    `IsBanachIdeal.of_isIdempotentElem_norm_le_one`.
  - Definition 1.9 (lines 189–191): `HasRestrictedNXIP`, `IsRestrictedCentralSubspace`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Central Subspaces, $\mathcal{A}$-$C$-Subspaces, and $n.X.I.P.$ (Definitions 1.5–1.9) -/

section SubspaceIntersectionProperties

/-- Definition 1.5 (`\label{D3}`): A subspace `Y` of `X` is a *central subspace* of `X` if any
finite family of closed balls in `X` with centers in `Y` that intersect in `X` also intersect
in `Y`. -/
@[expose] def IsCentralSubspace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Y) (r : Fin n → ℝ), (∀ i, 0 < r i) →
    (⋂ i, Metric.closedBall (a i : X) (r i)).Nonempty →
    (⋂ i, Metric.closedBall (a i) (r i)).Nonempty

/-- Definitional unfolding of `IsCentralSubspace`. -/
theorem isCentralSubspace_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) :
    IsCentralSubspace X Y ↔
      ∀ (n : ℕ) (a : Fin n → Y) (r : Fin n → ℝ), (∀ i, 0 < r i) →
        (⋂ i, Metric.closedBall (a i : X) (r i)).Nonempty →
        (⋂ i, Metric.closedBall (a i) (r i)).Nonempty := Iff.rfl

/-- Definition 1.6(a) (`\label{D2}`): `Y` is an *almost $\mathcal{A}$-$C$-subspace* of `X` if
for all `x ∈ X`, `A ∈ 𝒜`, and `ε > 0`, there exists `y ∈ Y` with `‖y - a‖ ≤ ‖x - a‖ + ε` for all
`a ∈ A`. -/
@[expose] def IsAlmostACSubspace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (𝒜 : Set (Set Y)) : Prop :=
  ∀ (x : X) (A : Set Y), A ∈ 𝒜 → ∀ ε : ℝ, 0 < ε →
    ∃ y : Y, ∀ a : A, ‖(y : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖ + ε

/-- Definitional unfolding of `IsAlmostACSubspace`. -/
theorem isAlmostACSubspace_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (𝒜 : Set (Set Y)) :
    IsAlmostACSubspace X Y 𝒜 ↔
      ∀ (x : X) (A : Set Y), A ∈ 𝒜 → ∀ ε : ℝ, 0 < ε →
        ∃ y : Y, ∀ a : A, ‖(y : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖ + ε := Iff.rfl

/-- Definition 1.6(b) (`\label{D2}`): `Y` is an *$\mathcal{A}$-$C$-subspace* of `X` if for all
`x ∈ X` and `A ∈ 𝒜`, there exists `y ∈ Y` with `‖y - a‖ ≤ ‖x - a‖` for all `a ∈ A`. -/
@[expose] def IsACSubspace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (𝒜 : Set (Set Y)) : Prop :=
  ∀ (x : X) (A : Set Y), A ∈ 𝒜 →
    ∃ y : Y, ∀ a : A, ‖(y : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖

/-- Definitional unfolding of `IsACSubspace`. -/
theorem isACSubspace_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (𝒜 : Set (Set Y)) :
    IsACSubspace X Y 𝒜 ↔
      ∀ (x : X) (A : Set Y), A ∈ 𝒜 →
        ∃ y : Y, ∀ a : A, ‖(y : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖ := Iff.rfl

/-- Definition 1.6(c) (`\label{D2}`): `X` has *almost $\mathcal{A}$-IP* if `X` is an almost
$\mathcal{A}$-$C$-subspace of `X**`. -/
@[expose] def HasAlmostAIP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒜 : Set (Set X)) : Prop :=
  IsAlmostACSubspace (StrongDual ℝ (StrongDual ℝ X))
    (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)
    (Set.image (fun x : X ↦ (⟨NormedSpace.inclusionInDoubleDual ℝ X x, ⟨x, rfl⟩⟩ :
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)) '' 𝒜)

/-- Definitional unfolding of `HasAlmostAIP`. -/
theorem hasAlmostAIP_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒜 : Set (Set X)) :
    HasAlmostAIP X 𝒜 ↔
      IsAlmostACSubspace (StrongDual ℝ (StrongDual ℝ X))
        (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)
        (Set.image (fun x : X ↦ (⟨NormedSpace.inclusionInDoubleDual ℝ X x, ⟨x, rfl⟩⟩ :
          LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)) '' 𝒜) :=
  Iff.rfl

/-- Definition 1.6(c) (`\label{D2}`): `X` has *$\mathcal{A}$-IP* if `X` is an
$\mathcal{A}$-$C$-subspace of `X**`. -/
@[expose] def HasAIP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (𝒜 : Set (Set X)) :
    Prop :=
  IsACSubspace (StrongDual ℝ (StrongDual ℝ X))
    (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)
    (Set.image (fun x : X ↦ (⟨NormedSpace.inclusionInDoubleDual ℝ X x, ⟨x, rfl⟩⟩ :
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)) '' 𝒜)

/-- Definitional unfolding of `HasAIP`. -/
theorem hasAIP_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (𝒜 : Set (Set X)) :
    HasAIP X 𝒜 ↔
      IsACSubspace (StrongDual ℝ (StrongDual ℝ X))
        (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)
        (Set.image (fun x : X ↦ (⟨NormedSpace.inclusionInDoubleDual ℝ X x, ⟨x, rfl⟩⟩ :
          LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)) '' 𝒜) :=
  Iff.rfl

/-- `X ∈ (GC)` if and only if `X` has `ℱ(X)`-IP (line 169). -/
theorem hasClassGC_iff_hasFIP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasClassGC X ↔ HasAIP X (nonemptyFiniteSubsets X) := by
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  refine ⟨fun hGC ↦ ?_, fun hFIP n _ a r hr ⟨z, hz⟩ ↦ ?_⟩
  · rintro z _ ⟨A, hA, rfl⟩
    rw [mem_nonemptyFiniteSubsets_iff] at hA
    obtain ⟨hne, hfin⟩ := hA
    have hA_fin : Fintype A := hfin.fintype
    have hA_ne : Nonempty A := hne.to_subtype
    let n := Fintype.card A
    have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
    let e := Fintype.equivFin A
    let a_tup : Fin n → X := fun i ↦ (e.symm i).1
    by_cases hzero : ∃ i₀ : Fin n, z = j (a_tup i₀)
    · obtain ⟨i₀, rfl⟩ := hzero
      have hmem0 : j (a_tup i₀) ∈ LinearMap.range j.toLinearMap := ⟨a_tup i₀, rfl⟩
      refine ⟨⟨j (a_tup i₀), hmem0⟩, fun b ↦ ?_⟩
      rcases b.2 with ⟨x, _, hb_eq⟩
      rw [← hb_eq]
    · push Not at hzero
      let rad : Fin n → ℝ := fun i ↦ ‖z - j (a_tup i)‖
      have hrad_pos : ∀ i, 0 < rad i := fun i ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (hzero i))
      obtain ⟨x₀, hx₀⟩ := hGC n a_tup rad hrad_pos ⟨z, Set.mem_iInter.mpr fun i ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]⟩
      rw [Set.mem_iInter] at hx₀
      have hmemx₀ : j x₀ ∈ LinearMap.range j.toLinearMap := ⟨x₀, rfl⟩
      refine ⟨⟨j x₀, hmemx₀⟩, fun b ↦ ?_⟩
      rcases b.2 with ⟨x, hx, hb_eq⟩
      rw [← hb_eq]
      have hx_le := hx₀ (e ⟨x, hx⟩)
      simp only [a_tup, rad, Equiv.symm_apply_apply, Metric.mem_closedBall, dist_eq_norm] at hx_le
      calc ‖j x₀ - j x‖ = ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := X) (x₀ - x)‖ := by
            rw [map_sub]; rfl
        _ = ‖x₀ - x‖ := (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _
        _ ≤ ‖z - j x‖ := hx_le
  · rw [Set.mem_iInter] at hz
    let A : Set X := Set.range a
    have hA_mem : A ∈ nonemptyFiniteSubsets X :=
      mem_nonemptyFiniteSubsets_iff.mpr ⟨Set.range_nonempty a, Set.finite_range a⟩
    obtain ⟨⟨_, ⟨x₀, rfl⟩⟩, hx₀⟩ := hFIP z _ ⟨A, hA_mem, rfl⟩
    refine ⟨x₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hj_mem : j (a i) ∈ LinearMap.range j.toLinearMap := ⟨a i, rfl⟩
    have hi := hx₀ ⟨⟨j (a i), hj_mem⟩, ⟨a i, ⟨i, rfl⟩, rfl⟩⟩
    have hnorm_eq : ‖x₀ - a i‖ = ‖j x₀ - j (a i)‖ := by
      calc ‖x₀ - a i‖ = ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := X) (x₀ - a i)‖ :=
            ((NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _).symm
        _ = ‖j x₀ - j (a i)‖ := by rw [map_sub]; rfl
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_eq]
    exact hi.trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz i)

/-- A subspace `Y` is a central subspace of `X` if and only if `Y` is an `ℱ(Y)`-`C`-subspace
of `X` (line 170). -/
theorem isCentralSubspace_iff_isACSubspace_finite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    IsCentralSubspace X Y ↔ IsACSubspace X Y (nonemptyFiniteSubsets Y) := by
  refine ⟨fun hC x A hA ↦ ?_, fun hAC n a r _ ⟨x, hx⟩ ↦ ?_⟩
  · rw [mem_nonemptyFiniteSubsets_iff] at hA
    obtain ⟨hne, hfin⟩ := hA
    have hA_fin : Fintype A := hfin.fintype
    have hA_ne : Nonempty A := hne.to_subtype
    let n := Fintype.card A
    let e := Fintype.equivFin A
    let a_tup : Fin n → Y := fun i ↦ (e.symm i).1
    by_cases hzero : ∃ i₀ : Fin n, x = (a_tup i₀ : X)
    · obtain ⟨i₀, rfl⟩ := hzero
      exact ⟨a_tup i₀, fun _ ↦ le_rfl⟩
    · push Not at hzero
      let rad : Fin n → ℝ := fun i ↦ ‖x - (a_tup i : X)‖
      have hrad_pos : ∀ i, 0 < rad i := fun i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hzero i))
      obtain ⟨y₀, hy₀⟩ := hC n a_tup rad hrad_pos ⟨x, Set.mem_iInter.mpr fun i ↦ by
        simp [Metric.mem_closedBall, dist_eq_norm, rad]⟩
      rw [Set.mem_iInter] at hy₀
      refine ⟨y₀, fun b ↦ ?_⟩
      have hb := hy₀ (e b)
      simpa [a_tup, rad, Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hb
  · rw [Set.mem_iInter] at hx
    let A : Set Y := Set.range a
    rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
    · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
      exact (Set.notMem_empty (a i) (hA_emp ▸ Set.mem_range_self i)).elim
    · obtain ⟨y₀, hy₀⟩ := hAC x A
        (mem_nonemptyFiniteSubsets_iff.mpr ⟨hA_ne, Set.finite_range a⟩)
      refine ⟨y₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
      have hi := hy₀ ⟨a i, Set.mem_range_self i⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      exact hi.trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx i)

/-- Definition 1.7(a): `Y` has the *`n`-ball intersection property* (`n.X.I.P.`) in `X` if for any
`n` closed balls `{B_X(a_i, r_i)}_{i=1}^n` with centers in `Y` and nonempty intersection in `X`,
the balls `{B_Y(a_i, r_i + ε)}_{i=1}^n` intersect in `Y` for every `ε > 0`. -/
@[expose] def HasNXIP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (n : ℕ) : Prop :=
  ∀ (a : Fin n → Y) (r : Fin n → ℝ), (∀ i, 0 < r i) →
    (⋂ i, Metric.closedBall (a i : X) (r i)).Nonempty →
    ∀ ε : ℝ, 0 < ε → (⋂ i, Metric.closedBall (a i) (r i + ε)).Nonempty

/-- Definitional unfolding of `HasNXIP`. -/
theorem hasNXIP_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (n : ℕ) :
    HasNXIP X Y n ↔
      ∀ (a : Fin n → Y) (r : Fin n → ℝ), (∀ i, 0 < r i) →
        (⋂ i, Metric.closedBall (a i : X) (r i)).Nonempty →
        ∀ ε : ℝ, 0 < ε → (⋂ i, Metric.closedBall (a i) (r i + ε)).Nonempty := Iff.rfl

/-- Definition 1.7(b): A closed subspace `Y` of `X` is an *ideal* of `X` if there exists a
projection `P : X* → X*` with `‖P‖ ≤ 1` (hence `‖P‖ = 1` when `P ≠ 0`) and `ker P = Y⊥`. -/
@[expose] def IsBanachIdeal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∃ P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X,
    P.comp P = P ∧ ‖P‖ ≤ 1 ∧
      LinearMap.ker P.toLinearMap = Y.orthogonalBilin (topDualPairing ℝ X).flip

/-- Definitional unfolding of `IsBanachIdeal`. -/
theorem isBanachIdeal_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) :
    IsBanachIdeal X Y ↔
      ∃ P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X,
        P.comp P = P ∧ ‖P‖ ≤ 1 ∧
          LinearMap.ker P.toLinearMap = Y.orthogonalBilin (topDualPairing ℝ X).flip := Iff.rfl

/-- Remark 1.8(a): `Y` has `n.X.I.P.` in `X` for all `n` if and only if `Y` is an almost
`ℱ(Y)`-`C`-subspace of `X`. -/
theorem forall_hasNXIP_iff_isAlmostACSubspace_finite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    (∀ n : ℕ, HasNXIP X Y n) ↔ IsAlmostACSubspace X Y (nonemptyFiniteSubsets Y) := by
  refine ⟨fun hN x A hA ε hε ↦ ?_, fun hAlm n a r _ ⟨x, hx⟩ ε hε ↦ ?_⟩
  · rw [mem_nonemptyFiniteSubsets_iff] at hA
    obtain ⟨_, hfin⟩ := hA
    have hA_fin : Fintype A := hfin.fintype
    let n := Fintype.card A
    let e := Fintype.equivFin A
    let a_tup : Fin n → Y := fun i ↦ (e.symm i).1
    let rad : Fin n → ℝ := fun i ↦ ‖x - (a_tup i : X)‖ + ε / 2
    have hrad_pos : ∀ i, 0 < rad i := fun i ↦ by
      have : 0 ≤ ‖x - (a_tup i : X)‖ := norm_nonneg _
      dsimp only [rad]
      linarith
    obtain ⟨y₀, hy₀⟩ := hN n a_tup rad hrad_pos ⟨x, Set.mem_iInter.mpr fun i ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [rad]
      linarith⟩ (ε / 2) (half_pos hε)
    rw [Set.mem_iInter] at hy₀
    refine ⟨y₀, fun b ↦ ?_⟩
    have hb := hy₀ (e b)
    simp only [a_tup, rad, Equiv.symm_apply_apply, Metric.mem_closedBall, dist_eq_norm] at hb
    change ‖(y₀ : X) - (b.1 : X)‖ ≤ ‖x - (b.1 : X)‖ + ε / 2 + ε / 2 at hb
    linarith
  · rw [Set.mem_iInter] at hx
    let A : Set Y := Set.range a
    rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
    · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
      exact (Set.notMem_empty (a i) (hA_emp ▸ Set.mem_range_self i)).elim
    · obtain ⟨y₀, hy₀⟩ := hAlm x A
        (mem_nonemptyFiniteSubsets_iff.mpr ⟨hA_ne, Set.finite_range a⟩) ε hε
      refine ⟨y₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
      have hi := hy₀ ⟨a i, Set.mem_range_self i⟩
      have hxi : ‖x - (a i : X)‖ ≤ r i := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      linarith

/-- Remark 1.8(b) (Alfsen–Effros / Åsvald Lima Proposition 3.2): Every ideal `Y` of `X` has
`n.X.I.P.` in `X` for every `n : ℕ`. -/
theorem IsBanachIdeal.hasNXIP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hY : IsBanachIdeal X Y) (n : ℕ) :
    HasNXIP X Y n := by
  intro a r hr ⟨x, hx⟩ ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    rw [Set.mem_iInter] at hx
    obtain ⟨P, hP_idem, hP_norm, hP_ker⟩ := hY
    have hex_ext (y' : StrongDual ℝ Y) :
        ∃ g : StrongDual ℝ X, (∀ y : Y, g y = y' y) ∧ ‖g‖ = ‖y'‖ :=
      exists_extension_norm_eq Y y'
    choose ext_fn hext_agree hext_norm using hex_ext
    have hP_ann (g : StrongDual ℝ X) (hg : ∀ y : Y, g y = 0) : P g = 0 := by
      have hmem : g ∈ LinearMap.ker P.toLinearMap := by
        rw [hP_ker, Submodule.mem_orthogonalBilin]
        intro y hy
        exact hg ⟨y, hy⟩
      exact hmem
    have hP_ext_uniq (y' : StrongDual ℝ Y) (g : StrongDual ℝ X) (hg : ∀ y : Y, g y = y' y) :
        P g = P (ext_fn y') := by
      rw [← sub_eq_zero, ← map_sub]
      exact hP_ann (g - ext_fn y') fun y ↦ by simp [hg y, hext_agree y' y]
    let T_lin : StrongDual ℝ Y →ₗ[ℝ] StrongDual ℝ X :=
      { toFun := fun y' ↦ P (ext_fn y')
        map_add' := fun y₁' y₂' ↦ by
          rw [← map_add]
          exact (hP_ext_uniq (y₁' + y₂') (ext_fn y₁' + ext_fn y₂') fun y ↦ by
            simp [hext_agree]).symm
        map_smul' := fun c y' ↦ by
          rw [RingHom.id_apply, ← map_smul]
          exact (hP_ext_uniq (c • y') (c • ext_fn y') fun y ↦ by
            simp [hext_agree]).symm }
    let T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
      T_lin.mkContinuous 1 fun y' ↦ by
        simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        calc ‖P (ext_fn y')‖ ≤ ‖P‖ * ‖ext_fn y'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖y'‖ := by
              rw [hext_norm]
              exact mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
          _ = ‖y'‖ := one_mul _
    have hT_eval (y' : StrongDual ℝ Y) (y : Y) : T y' (y : X) = y' y := by
      have hker : ext_fn y' - P (ext_fn y') ∈ LinearMap.ker P.toLinearMap := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        have hcomp : P (P (ext_fn y')) = (P.comp P) (ext_fn y') := rfl
        rw [hcomp, hP_idem, sub_self]
      rw [hP_ker, Submodule.mem_orthogonalBilin] at hker
      have h0 : (ext_fn y' - P (ext_fn y')) (y : X) = 0 := hker (y : X) y.2
      rw [sub_apply] at h0
      have hTeq : T y' (y : X) = P (ext_fn y') (y : X) := rfl
      rw [hTeq]
      linarith [hext_agree y' y]
    let z : StrongDual ℝ (StrongDual ℝ Y) := (NormedSpace.inclusionInDoubleDual ℝ X x).comp T
    let jY := NormedSpace.inclusionInDoubleDual ℝ Y
    have hz_ball (i : Fin n) : ‖z - jY (a i)‖ ≤ r i := by
      refine ContinuousLinearMap.opNorm_le_bound _ (hr i).le fun y' ↦ ?_
      have heval : (z - jY (a i)) y' = T y' (x - (a i : X)) := by
        have hjY_apply : (jY (a i)) y' = y' (a i) := rfl
        have hz_apply : z y' = T y' x := rfl
        rw [sub_apply, hz_apply, hjY_apply, ← hT_eval y' (a i), ← map_sub]
      rw [heval]
      have hxi : ‖x - (a i : X)‖ ≤ r i := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
      have hT_le : ‖T y'‖ ≤ 1 * ‖y'‖ :=
        (T.le_opNorm y').trans (mul_le_mul_of_nonneg_right
          (T_lin.mkContinuous_norm_le zero_le_one _) (norm_nonneg _))
      calc ‖T y' (x - (a i : X))‖ ≤ ‖T y'‖ * ‖x - (a i : X)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 * ‖y'‖) * r i := mul_le_mul hT_le hxi (norm_nonneg _) (by positivity)
        _ = r i * ‖y'‖ := by ring
    by_contra hempty_closed
    have hempty_open : ¬ (⋂ i, Metric.ball (a i) (r i + ε)).Nonempty := by
      rintro ⟨y, hy⟩
      rw [Set.mem_iInter] at hy
      exact hempty_closed ⟨y, Set.mem_iInter.mpr fun i ↦ Metric.ball_subset_closedBall (hy i)⟩
    obtain ⟨ψ, c, hc_pos, hsum_zero, hc_lower, hc_upper⟩ :=
      hahnBanachPiBallSeparation a (fun i ↦ r i + ε) (fun i ↦ by linarith [hr i]) hempty_open
    have hz_sum : -∑ i, ψ i (a i) ≤ ∑ i, r i * ‖ψ i‖ := by
      have hz0 : z (∑ i, ψ i) = 0 := by rw [hsum_zero, map_zero]
      have hz_expand : z (∑ i, ψ i) = ∑ i, z (ψ i) := map_sum z _ _
      have hdiff_eq : -∑ i, ψ i (a i) = ∑ i, (z - jY (a i)) (ψ i) := by
        have hjY_apply (i : Fin n) : (jY (a i)) (ψ i) = ψ i (a i) := rfl
        simp only [sub_apply, hjY_apply]
        rw [Finset.sum_sub_distrib, ← hz_expand, hz0, zero_sub]
      rw [hdiff_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc (z - jY (a i)) (ψ i) ≤ ‖(z - jY (a i)) (ψ i)‖ := Real.le_norm_self _
        _ ≤ ‖z - jY (a i)‖ * ‖ψ i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ r i * ‖ψ i‖ := mul_le_mul_of_nonneg_right (hz_ball i) (norm_nonneg _)
    have hdiff_sum : (∑ i, (r i + ε) * ‖ψ i‖) = (∑ i, r i * ‖ψ i‖) + ε * ∑ i, ‖ψ i‖ := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hnorm_sum_pos : 0 < ∑ i, ‖ψ i‖ := by
      by_contra hle0
      have hsum0 : ∑ i, ‖ψ i‖ = 0 :=
        le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
      have hψ0 : ∀ i, ‖ψ i‖ = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ norm_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      have h0_le : (∑ i, (r i + ε) * ‖ψ i‖) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hψ0 i, mul_zero]
      have h0_r : (∑ i, r i * ‖ψ i‖) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hψ0 i, mul_zero]
      rw [h0_le] at hc_lower
      rw [h0_r] at hz_sum
      linarith
    have heps_pos : 0 < ε * ∑ i, ‖ψ i‖ := mul_pos hε hnorm_sum_pos
    linarith

/-- Remark 1.8(c) (first part): The range of a norm-`1` projection `P : X →L[ℝ] X` is a central
subspace of `X`. -/
theorem IsCentralSubspace.of_isIdempotentElem_norm_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1) :
    IsCentralSubspace X (LinearMap.range P.toLinearMap) := by
  intro n a r _ ⟨x, hx⟩
  rw [Set.mem_iInter] at hx
  refine ⟨⟨P x, ⟨x, rfl⟩⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
  rcases (a i).2 with ⟨xi, hxi⟩
  have hPai : P (a i : X) = (a i : X) := by
    rw [← hxi]
    exact DFunLike.congr_fun hP_idem xi
  have hnorm_le : ‖P x - (a i : X)‖ ≤ r i := by
    calc ‖P x - (a i : X)‖ = ‖P (x - (a i : X))‖ := by rw [map_sub, hPai]
      _ ≤ ‖P‖ * ‖x - (a i : X)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * r i := mul_le_mul hP_norm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx i)
          (norm_nonneg _) zero_le_one
      _ = r i := one_mul _
  simpa [Subtype.dist_eq, dist_eq_norm] using hnorm_le

/-- Remark 1.8(c) (second part): The range of a norm-`1` projection `P : X →L[ℝ] X` is an ideal
of `X`. -/
theorem IsBanachIdeal.of_isIdempotentElem_norm_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1) :
    IsBanachIdeal X (LinearMap.range P.toLinearMap) := by
  refine ⟨ContinuousLinearMap.precomp ℝ P, ?_, ?_, ?_⟩
  · ext f x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
    exact congrArg f (DFunLike.congr_fun hP_idem x)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    refine (ContinuousLinearMap.opNorm_comp_le f P).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) hP_norm
  · ext f
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.precomp_apply,
      Submodule.mem_orthogonalBilin, LinearMap.mem_range]
    refine ⟨fun hf _ ⟨x, hx⟩ ↦ hx ▸ DFunLike.congr_fun hf x, fun hf ↦ ?_⟩
    ext x
    have hmem : P x ∈ LinearMap.range P.toLinearMap := ⟨x, rfl⟩
    exact hf (P x) hmem

/-- Definition 1.9 (first part): `Y` has *restricted `n.X.I.P.`* in `X` if for any `n` closed
balls `{B_X(a_i, r)}_{i=1}^n` of equal radius `r > 0` with centers in `Y` and nonempty
intersection in `X`, the balls `{B_Y(a_i, r + ε)}_{i=1}^n` intersect in `Y` for all `ε > 0`. -/
@[expose] def HasRestrictedNXIP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (n : ℕ) : Prop :=
  ∀ (a : Fin n → Y) (r : ℝ), 0 < r →
    (⋂ i, Metric.closedBall (a i : X) r).Nonempty →
    ∀ ε : ℝ, 0 < ε → (⋂ i, Metric.closedBall (a i) (r + ε)).Nonempty

/-- Definitional unfolding of `HasRestrictedNXIP`. -/
theorem hasRestrictedNXIP_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (n : ℕ) :
    HasRestrictedNXIP X Y n ↔
      ∀ (a : Fin n → Y) (r : ℝ), 0 < r →
        (⋂ i, Metric.closedBall (a i : X) r).Nonempty →
        ∀ ε : ℝ, 0 < ε → (⋂ i, Metric.closedBall (a i) (r + ε)).Nonempty := Iff.rfl

/-- Definition 1.9 (second part): `Y` is a *restricted central subspace* of `X` if for any `n`
closed balls `{B_X(a_i, r)}_{i=1}^n` of equal radius `r > 0` with centers in `Y` and nonempty
intersection in `X`, the balls `{B_Y(a_i, r)}_{i=1}^n` intersect in `Y`. -/
@[expose] def IsRestrictedCentralSubspace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Y) (r : ℝ), 0 < r →
    (⋂ i, Metric.closedBall (a i : X) r).Nonempty →
    (⋂ i, Metric.closedBall (a i) r).Nonempty

/-- Definitional unfolding of `IsRestrictedCentralSubspace`. -/
theorem isRestrictedCentralSubspace_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) :
    IsRestrictedCentralSubspace X Y ↔
      ∀ (n : ℕ) (a : Fin n → Y) (r : ℝ), 0 < r →
        (⋂ i, Metric.closedBall (a i : X) r).Nonempty →
        (⋂ i, Metric.closedBall (a i) r).Nonempty := Iff.rfl

end SubspaceIntersectionProperties

end Papers.arxiv_2311_15818
