module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces",
arXiv:2301.11534 (v1), https://arxiv.org/abs/2301.11534v1. Original paper copyright (c) 2023
Javier Casas-de la Rosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_11534.FellPrinciples
public import Papers.arxiv_2301_11534.VietorisPrinciples

/-!
# Errata Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module compiles:
- Section 2 and Section 3 errata counterexamples on the Hausdorff, non-compact, non-paracompact,
  non-metrizable Mrówka--Isbell space `PsiSpace coveringMadFamily`
  (`not_unrestricted_kFDeltaCover_psiSpace`, `not_unrestricted_cvdeltas_iff_dense_psiSpace`,
  `not_unrestricted_kFdeltas_iff_dense_psiSpace`).
- Positive intended-domain witnesses for all eight combinatorial principles $\mathbf{SV}_M$,
  $\mathbf{SV}_R$, $\mathbf{AV}_M$, $\mathbf{AV}_R$, $\mathbf{SF}_M$, $\mathbf{SF}_R$,
  $\mathbf{AF}_M$, and $\mathbf{AF}_R$ on $\mathbb{F}(\mathbb{Q})$, and joint standing-hypothesis
  witnesses (`vietoris_equivs_compacts_psiSpace`, `fell_equivs_compacts_psiSpace`) on
  `PsiSpace coveringMadFamily`.
-/

public section

namespace Papers.arxiv_2301_11534

open Function Set Topology TopologicalSpace TopologicalSpace.NonemptyCloseds

/-! ### Section 2 & 3 errata counterexamples on `PsiSpace coveringMadFamily` -/

/-- Stronger erratum counterexample on the Hausdorff, non-compact, non-paracompact,
non-metrizable Mrówka--Isbell space `PsiSpace coveringMadFamily`: even if each open $V_i$ is
required to be nonempty, allowing $V_1 \subseteq K$ (with the isolated point
$K = V_1 = \{\mathrm{nat}\, 0\}$) still makes the unguarded $k_F(\Delta)$-cover condition
unsatisfiable for every family $\mathcal{U}$. -/
theorem not_unrestricted_kFDeltaCover_psiSpace (𝒰 : Set (Set (PsiSpace coveringMadFamily))) :
    ¬ (∀ (K : Set (PsiSpace coveringMadFamily)), IsCompact K →
        ∀ (n : ℕ) (V : Fin (n + 1) → Set (PsiSpace coveringMadFamily)),
          (∀ i, IsOpen (V i)) → (∀ i, (V i).Nonempty) → ∃ U ∈ 𝒰,
            ∃ F : Set (PsiSpace coveringMadFamily),
              F.Finite ∧ (∀ i, (F ∩ V i).Nonempty) ∧ K ⊆ U ∧ Disjoint F U) := by
  intro h
  obtain ⟨U, -, F, -, hhit, hKU, hFU⟩ :=
    h ({PsiSpace.nat 0} : Set (PsiSpace coveringMadFamily)) isCompact_singleton 0
      (fun _ ↦ {PsiSpace.nat 0})
      (fun _ ↦ (isClopen_singleton_nat 0).isOpen)
      (fun _ ↦ singleton_nonempty _)
  obtain ⟨x, hxF, hx0⟩ := hhit 0
  exact hFU.notMem_of_mem_left hxF (hKU hx0)

/-- Direct refutation of the unguarded `Lemma \ref{cvdeltas are dense sets}` on the Hausdorff,
non-compact, non-paracompact space `PsiSpace coveringMadFamily`: for $\Delta = \mathbb{K}(X)$ and
$\mathcal{U} = \Delta^c$, $\mathcal{U}^c = \Delta$ is dense in $(\Delta, \mathbf{V})$, yet
$\mathcal{U}$ fails the unguarded $c_V(\Delta)$-cover condition. -/
theorem not_unrestricted_cvdeltas_iff_dense_psiSpace :
    let X := PsiSpace coveringMadFamily
    let Δ := compacts X
    let 𝒰 := complFamily Δ
    Dense (vietorisComplSub Δ 𝒰) ∧
      ¬ (∀ v : OpenTuple X, ∃ U ∈ 𝒰, ∃ F : Set X,
          F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U) := by
  refine ⟨?_, not_unrestricted_cVDeltaCover_psiSpace _⟩
  have hsub : vietorisComplSub (compacts (PsiSpace coveringMadFamily))
      (complFamily (compacts (PsiSpace coveringMadFamily))) = Set.univ := by
    ext A
    simp only [mem_vietorisComplSub_iff, mem_univ, iff_true]
    exact compl_mem_complFamily A.property
  rw [hsub]
  exact dense_univ

/-- Direct refutation of the unguarded `Lemma \ref{kFdeltas are dense sets}` on the Hausdorff,
non-compact, non-paracompact space `PsiSpace coveringMadFamily`: for $\Delta = \mathbb{K}(X)$ and
$\mathcal{U} = \Delta^c$, $\mathcal{U}^c = \Delta$ is dense in $(\Delta, \mathbf{F})$, yet
$\mathcal{U}$ fails the unguarded $k_F(\Delta)$-cover condition (even with nonempty $V_i$). -/
theorem not_unrestricted_kFdeltas_iff_dense_psiSpace :
    let X := PsiSpace coveringMadFamily
    let Δ := compacts X
    let 𝒰 := complFamily Δ
    Dense (fellComplSub Δ 𝒰) ∧
      ¬ (∀ (K : Set X), IsCompact K → ∀ (n : ℕ) (V : Fin (n + 1) → Set X),
          (∀ i, IsOpen (V i)) → (∀ i, (V i).Nonempty) → ∃ U ∈ 𝒰, ∃ F : Set X,
            F.Finite ∧ (∀ i, (F ∩ V i).Nonempty) ∧ K ⊆ U ∧ Disjoint F U) := by
  refine ⟨?_, not_unrestricted_kFDeltaCover_psiSpace _⟩
  have hsub : fellComplSub (compacts (PsiSpace coveringMadFamily))
      (complFamily (compacts (PsiSpace coveringMadFamily))) = Set.univ := by
    ext A
    simp only [mem_fellComplSub_iff, mem_univ, iff_true]
    exact compl_mem_complFamily A.property
  rw [hsub]
  exact dense_univ

/-! ### Positive witnesses on `ℚ` for all eight combinatorial principles -/

private lemma countable_finites_rat : Countable (VietorisSubspace (finites ℚ)) := by
  classical
  have hinj : Injective
      (fun A : VietorisSubspace (finites ℚ) ↦ (mem_finites_iff.mp A.property).toFinset) := by
    intro A B hAB
    apply VietorisSubspace.ext
    apply SetLike.coe_injective
    ext x
    have hmem : x ∈ (mem_finites_iff.mp A.property).toFinset ↔
        x ∈ (mem_finites_iff.mp B.property).toFinset := by
      dsimp only at hAB
      rw [hAB]
    simpa only [Set.Finite.mem_toFinset] using hmem
  exact hinj.countable

private lemma countable_finites_fell_rat : Countable (FellSubspace (finites ℚ)) := by
  classical
  have hinj : Injective
      (fun A : FellSubspace (finites ℚ) ↦ (mem_finites_iff.mp A.property).toFinset) := by
    intro A B hAB
    apply FellSubspace.ext
    apply SetLike.coe_injective
    ext x
    have hmem : x ∈ (mem_finites_iff.mp A.property).toFinset ↔
        x ∈ (mem_finites_iff.mp B.property).toFinset := by
      dsimp only at hAB
      rw [hAB]
    simpa only [Set.Finite.mem_toFinset] using hmem
  exact hinj.countable

private lemma isSelStronglyStarRothberger_vietoris_finites_rat :
    IsSelStronglyStarRothberger (VietorisSubspace (finites ℚ)) := by
  have : Countable (VietorisSubspace (finites ℚ)) := countable_finites_rat
  have : Nonempty (VietorisSubspace (finites ℚ)) :=
    ⟨⟨singleton 0, singleton_mem_finites 0⟩⟩
  exact isSelStronglyStarRothberger_of_countable _

private lemma isSelStronglyStarRothberger_fell_finites_rat :
    IsSelStronglyStarRothberger (FellSubspace (finites ℚ)) := by
  have : Countable (FellSubspace (finites ℚ)) := countable_finites_fell_rat
  have : Nonempty (FellSubspace (finites ℚ)) :=
    ⟨⟨singleton 0, singleton_mem_finites 0⟩⟩
  exact isSelStronglyStarRothberger_of_countable _

/-- Positive witness: `SatisfiesSVR (finites ℚ)` holds unconditionally. -/
theorem satisfiesSVR_finites_rat : SatisfiesSVR (finites ℚ) :=
  (isSelStronglyStarRothberger_vietoris_finites_iff ℚ).mp
    isSelStronglyStarRothberger_vietoris_finites_rat

/-- Positive witness: `SatisfiesSVM (finites ℚ)` holds unconditionally. -/
theorem satisfiesSVM_finites_rat : SatisfiesSVM (finites ℚ) :=
  (isSelStronglyStarMenger_vietoris_finites_iff ℚ).mp
    isSelStronglyStarRothberger_vietoris_finites_rat.isSelStronglyStarMenger

/-- Positive witness: `SatisfiesAVR (finites ℚ)` holds unconditionally. -/
theorem satisfiesAVR_finites_rat : SatisfiesAVR (finites ℚ) :=
  (isAbsStronglyStarRothberger_vietoris_finites_iff ℚ).mp
    isSelStronglyStarRothberger_vietoris_finites_rat.isAbsStronglyStarRothberger

/-- Positive witness: `SatisfiesAVM (finites ℚ)` holds unconditionally. -/
theorem satisfiesAVM_finites_rat : SatisfiesAVM (finites ℚ) :=
  (isAbsStronglyStarMenger_vietoris_finites_iff ℚ).mp
    (isSelStronglyStarRothberger_vietoris_finites_rat.isAbsStronglyStarRothberger
      |>.isAbsStronglyStarMenger)

/-- Positive witness: `SatisfiesSFR (finites ℚ)` holds unconditionally. -/
theorem satisfiesSFR_finites_rat : SatisfiesSFR (finites ℚ) :=
  (isSelStronglyStarRothberger_fell_finites_iff ℚ).mp
    isSelStronglyStarRothberger_fell_finites_rat

/-- Positive witness: `SatisfiesSFM (finites ℚ)` holds unconditionally. -/
theorem satisfiesSFM_finites_rat : SatisfiesSFM (finites ℚ) :=
  (isSelStronglyStarMenger_fell_finites_iff ℚ).mp
    isSelStronglyStarRothberger_fell_finites_rat.isSelStronglyStarMenger

/-- Positive witness: `SatisfiesAFR (finites ℚ)` holds unconditionally. -/
theorem satisfiesAFR_finites_rat : SatisfiesAFR (finites ℚ) :=
  (isAbsStronglyStarRothberger_fell_finites_iff ℚ).mp
    isSelStronglyStarRothberger_fell_finites_rat.isAbsStronglyStarRothberger

/-- Positive witness: `SatisfiesAFM (finites ℚ)` holds unconditionally. -/
theorem satisfiesAFM_finites_rat : SatisfiesAFM (finites ℚ) :=
  (isAbsStronglyStarMenger_fell_finites_iff ℚ).mp
    (isSelStronglyStarRothberger_fell_finites_rat.isAbsStronglyStarRothberger
      |>.isAbsStronglyStarMenger)

/-! ### Standing-hypothesis joint witnesses on `PsiSpace coveringMadFamily` -/

/-- Intended-domain witness on a Hausdorff, non-compact, non-paracompact, non-metrizable space:
the standing hypotheses of the main Vietoris characterization theorems hold jointly on
`PsiSpace coveringMadFamily` with `Δ = compacts (PsiSpace coveringMadFamily)`. -/
theorem vietoris_equivs_compacts_psiSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ¬ CompactSpace X)
      (_ : ¬ ParacompactSpace X) (_ : ¬ MetrizableSpace X),
      (IsSelStronglyStarMenger (VietorisSubspace (compacts X)) ↔ SatisfiesSVM (compacts X)) ∧
      (IsSelStronglyStarRothberger (VietorisSubspace (compacts X)) ↔ SatisfiesSVR (compacts X)) ∧
      (IsAbsStronglyStarMenger (VietorisSubspace (compacts X)) ↔ SatisfiesAVM (compacts X)) ∧
      (IsAbsStronglyStarRothberger (VietorisSubspace (compacts X)) ↔ SatisfiesAVR (compacts X)) :=
  have : T2Space (PsiSpace coveringMadFamily) := t2Space_psiSpace_coveringMadFamily
  ⟨PsiSpace coveringMadFamily, inferInstance, this,
    not_compactSpace_psiSpace_coveringMadFamily,
    not_paracompactSpace_psiSpace_coveringMadFamily,
    not_metrizableSpace_psiSpace_coveringMadFamily,
    isSelStronglyStarMenger_vietoris_compacts_iff _,
    isSelStronglyStarRothberger_vietoris_compacts_iff _,
    isAbsStronglyStarMenger_vietoris_compacts_iff _,
    isAbsStronglyStarRothberger_vietoris_compacts_iff _⟩

/-- Intended-domain witness on a Hausdorff, non-compact, non-paracompact, non-metrizable space:
the standing hypotheses of the main Fell characterization theorems hold jointly on
`PsiSpace coveringMadFamily` with `Δ = compacts (PsiSpace coveringMadFamily)`. -/
theorem fell_equivs_compacts_psiSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ¬ CompactSpace X)
      (_ : ¬ ParacompactSpace X) (_ : ¬ MetrizableSpace X),
      (IsSelStronglyStarMenger (FellSubspace (compacts X)) ↔ SatisfiesSFM (compacts X)) ∧
      (IsSelStronglyStarRothberger (FellSubspace (compacts X)) ↔ SatisfiesSFR (compacts X)) ∧
      (IsAbsStronglyStarMenger (FellSubspace (compacts X)) ↔ SatisfiesAFM (compacts X)) ∧
      (IsAbsStronglyStarRothberger (FellSubspace (compacts X)) ↔ SatisfiesAFR (compacts X)) :=
  have : T2Space (PsiSpace coveringMadFamily) := t2Space_psiSpace_coveringMadFamily
  ⟨PsiSpace coveringMadFamily, inferInstance, this,
    not_compactSpace_psiSpace_coveringMadFamily,
    not_paracompactSpace_psiSpace_coveringMadFamily,
    not_metrizableSpace_psiSpace_coveringMadFamily,
    isSelStronglyStarMenger_fell_compacts_iff _,
    isSelStronglyStarRothberger_fell_compacts_iff _,
    isAbsStronglyStarMenger_fell_compacts_iff _,
    isAbsStronglyStarRothberger_fell_compacts_iff _⟩

end Papers.arxiv_2301_11534
