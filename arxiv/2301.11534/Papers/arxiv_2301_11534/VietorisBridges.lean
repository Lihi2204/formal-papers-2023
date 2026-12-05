module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces",
arXiv:2301.11534 (v1), https://arxiv.org/abs/2301.11534v1. Original paper copyright (c) 2023
Javier Casas-de la Rosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_11534.Defs
public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Vietoris Bridge Lemmas, Separation Example, and Section 2 Counterexamples

Complement-family lemmas, bridge lemmas characterizing $c_V(\Delta)$-covers as dense subsets and
$\pi_V(\Delta)$-networks as open covers of $(\Delta, \mathbf{V})$, the Mrówka--Isbell space
separation example, and Section 2 counterexamples from Section 2 of
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces"
(`arXiv:2301.11534v1`), proved under standard Lean axioms in `namespace Papers.arxiv_2301_11534`.
-/

public section

namespace Papers.arxiv_2301_11534

open Set Topology TopologicalSpace TopologicalSpace.NonemptyCloseds

/-! ### Complement-family lemmas and basic equivalences -/

section VietorisObjects

variable {X : Type*} [TopologicalSpace X]

/-- Every element of `complFamily Δ` is the complement of an element of `Δ`. -/
theorem compl_mem_complFamily {Δ : Set (NonemptyCloseds X)} {A : NonemptyCloseds X}
    (hA : A ∈ Δ) : (A : Set X)ᶜ ∈ complFamily Δ :=
  mem_complFamily_iff.mpr ⟨A, hA, rfl⟩

/-- `complFamily Set.univ` is the family of all proper open subsets of $X$. -/
theorem mem_complFamily_univ_iff {U : Set X} :
    U ∈ complFamily (Set.univ : Set (NonemptyCloseds X)) ↔ IsOpen U ∧ U ≠ Set.univ := by
  rw [mem_complFamily_iff]
  constructor
  · rintro ⟨A, -, rfl⟩
    exact ⟨A.isOpen_compl, A.compl_coe_ne_univ⟩
  · rintro ⟨hUo, hUne⟩
    have hne : Uᶜ.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
      hUne (by rw [← compl_compl U, h, compl_empty])
    exact ⟨⟨⟨Uᶜ, hUo.isClosed_compl⟩, hne⟩, trivial, compl_compl U⟩

/-- `vietorisSubToCompl 𝒟` is always contained in `complFamily Δ`. -/
theorem vietorisSubToCompl_subset_complFamily {Δ : Set (NonemptyCloseds X)}
    (𝒟 : Set (VietorisSubspace Δ)) :
    vietorisSubToCompl 𝒟 ⊆ complFamily Δ := by
  rintro U hU
  obtain ⟨A, -, rfl⟩ := mem_vietorisSubToCompl_iff.mp hU
  exact mem_complFamily_iff.mpr ⟨A.val, A.property, rfl⟩

/-- Applying `vietorisComplSub` to `vietorisSubToCompl 𝒟` recovers `𝒟`. -/
@[simp, grind =]
theorem vietorisComplSub_vietorisSubToCompl {Δ : Set (NonemptyCloseds X)}
    (𝒟 : Set (VietorisSubspace Δ)) :
    vietorisComplSub Δ (vietorisSubToCompl 𝒟) = 𝒟 := by
  ext A
  simp only [mem_vietorisComplSub_iff, mem_vietorisSubToCompl_iff]
  constructor
  · rintro ⟨B, hB, hEq⟩
    have hAB : B = A := VietorisSubspace.ext (SetLike.coe_injective (compl_injective hEq))
    exact hAB ▸ hB
  · intro hA
    exact ⟨A, hA, rfl⟩

/-- Applying `vietorisSubToCompl` to `vietorisComplSub Δ 𝒰` recovers `𝒰` when
`𝒰 ⊆ complFamily Δ`. -/
theorem vietorisSubToCompl_vietorisComplSub {Δ : Set (NonemptyCloseds X)} {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ⊆ complFamily Δ) :
    vietorisSubToCompl (vietorisComplSub Δ 𝒰) = 𝒰 := by
  ext U
  simp only [mem_vietorisSubToCompl_iff, mem_vietorisComplSub_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact hA
  · intro hU
    obtain ⟨A, hAΔ, rfl⟩ := mem_complFamily_iff.mp (h𝒰 hU)
    exact ⟨⟨A, hAΔ⟩, hU, rfl⟩

/-- `IsPiVNetwork Set.univ ζ` coincides with `IsPiVNetworkAll ζ`. -/
theorem isPiVNetwork_univ_iff {ζ : Set (OpenTuple X)} :
    IsPiVNetwork (Set.univ : Set (NonemptyCloseds X)) ζ ↔ IsPiVNetworkAll ζ := by
  simp only [isPiVNetwork_iff, isPiVNetworkAll_def, mem_complFamily_univ_iff, and_imp]

/-- Counterexample showing that omitting the nonemptiness requirement on $V_1, \dots, V_m$ in the
definition of $c_V(\Delta)$-cover makes the condition unsatisfiable for every family $\mathcal{U}$
on every topological space $X$ (by taking $V_1 = \emptyset$). -/
theorem not_unrestricted_cVDeltaCover_of_empty_open (𝒰 : Set (Set X)) :
    ¬ (∀ v : OpenTuple X, ∃ U ∈ 𝒰, ∃ F : Set X,
        F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U) := by
  intro h
  let v₀ : OpenTuple X := ⟨0, fun _ ↦ ∅, fun _ ↦ isOpen_empty⟩
  obtain ⟨_, _, F, _, hhit, -, -⟩ := h v₀
  obtain ⟨x, -, hx⟩ := hhit 0
  exact hx

end VietorisObjects

/-! ### Bridge lemmas between `X` and `(Δ, V)` -/

section VietorisBridges

variable {X : Type*} [TopologicalSpace X]

private lemma mem_basicOpen_iff_exists_finite {Δ : Set (NonemptyCloseds X)} {v : OpenTuple X}
    {A : VietorisSubspace Δ} :
    A ∈ VietorisSubspace.basicOpen v.sets ↔
      ∃ F : Set X, F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧
        (⋂ i, (v.sets i)ᶜ) ⊆ (A : Set X)ᶜ ∧ Disjoint F (A : Set X)ᶜ := by
  rw [VietorisSubspace.mem_basicOpen_iff]
  constructor
  · rintro ⟨hsub, hhit⟩
    choose x hxA hxV using hhit
    refine ⟨Set.range x, finite_range x, fun i ↦ ⟨x i, mem_range_self i, hxV i⟩, ?_, ?_⟩
    · rw [← compl_iUnion, compl_subset_compl]
      exact hsub
    · rw [disjoint_compl_right_iff_subset]
      rintro _ ⟨i, rfl⟩
      exact hxA i
  · rintro ⟨F, -, hhit, hsub, hdisj⟩
    rw [← compl_iUnion, compl_subset_compl] at hsub
    have hFA : F ⊆ (A : Set X) := disjoint_compl_right_iff_subset.mp hdisj
    exact ⟨hsub, fun i ↦ (hhit i).mono (inter_subset_inter_left (v.sets i) hFA)⟩

/-- For any $T_1$ space $X$, any subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing all
nonempty finite closed subsets $\mathbb{F}(X)$, and any $\mathcal{U} \subseteq \Delta^c$,
$\mathcal{U}$ is a $c_V(\Delta)$-cover of $X$ if and only if $\mathcal{U}^c$ is a dense subset of
$(\Delta, \mathbf{V})$. -/
theorem isCVDeltaCover_iff_dense [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ⊆ complFamily Δ) :
    IsCVDeltaCover Δ 𝒰 ↔ Dense (vietorisComplSub Δ 𝒰) := by
  rw [isCVDeltaCover_iff, VietorisSubspace.isTopologicalBasis_basicOpen.dense_iff]
  constructor
  · rintro ⟨-, hcov⟩ B hB hBne
    obtain ⟨n, V, hVo, rfl⟩ := VietorisSubspace.mem_basicOpenBasis_iff.mp hB
    obtain ⟨A₀, hA₀⟩ := hBne
    let v : OpenTuple X := ⟨n, V, hVo⟩
    have hvne : ∀ i, (v.sets i).Nonempty := fun i ↦
      ((VietorisSubspace.mem_basicOpen_iff.mp hA₀).2 i).mono inter_subset_right
    obtain ⟨U, hU𝒰, F, hFfin, hFhit, hFsub, hFdisj⟩ := hcov v hvne
    obtain ⟨A, hAΔ, rfl⟩ := mem_complFamily_iff.mp (h𝒰 hU𝒰)
    refine ⟨⟨A, hAΔ⟩, ?_, mem_vietorisComplSub_iff.mpr hU𝒰⟩
    exact mem_basicOpen_iff_exists_finite.mpr ⟨F, hFfin, hFhit, hFsub, hFdisj⟩
  · intro hdense
    refine ⟨h𝒰, fun v hvne ↦ ?_⟩
    choose x hx using hvne
    let A₀ : NonemptyCloseds X := ofFinite (finite_range x) ⟨x 0, mem_range_self 0⟩
    have hA₀Δ : A₀ ∈ Δ := hfin (finite_range x)
    have hBne : (VietorisSubspace.basicOpen (Δ := Δ) v.sets).Nonempty := by
      refine ⟨⟨A₀, hA₀Δ⟩, VietorisSubspace.mem_basicOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
      · rintro _ ⟨i, rfl⟩
        exact mem_iUnion.mpr ⟨i, hx i⟩
      · exact ⟨x i, mem_range_self i, hx i⟩
    have hBmem : VietorisSubspace.basicOpen (Δ := Δ) v.sets ∈ VietorisSubspace.basicOpenBasis Δ :=
      ⟨v.len, v.sets, v.isOpen, rfl⟩
    obtain ⟨A, hAv, hA𝒰⟩ := hdense _ hBmem hBne
    obtain ⟨F, hFfin, hFhit, hFsub, hFdisj⟩ := mem_basicOpen_iff_exists_finite.mp hAv
    exact ⟨(A : Set X)ᶜ, mem_vietorisComplSub_iff.mp hA𝒰, F, hFfin, hFhit, hFsub, hFdisj⟩

/-- For any topological space $X$, any subfamily $\Delta \subseteq \mathrm{CL}(X)$, and any family
$\zeta$ of open finite tuples, $\zeta$ is a $\pi_V(\Delta)$-network of $X$ if and only if
$\{\langle V_1, \dots, V_n \rangle \cap \Delta : (V_1, \dots, V_n) \in \zeta\}$ is an open cover
of $(\Delta, \mathbf{V})$. -/
theorem isPiVNetwork_iff_isOpenCover {Δ : Set (NonemptyCloseds X)} {ζ : Set (OpenTuple X)} :
    IsPiVNetwork Δ ζ ↔
      IsOpenCover ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' ζ) := by
  rw [isPiVNetwork_iff, isOpenCover_iff]
  constructor
  · intro hζ
    refine ⟨?_, eq_univ_iff_forall.mpr fun A ↦ ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact VietorisSubspace.isOpen_basicOpen v.isOpen
    · obtain ⟨v, hvζ, F, hFfin, hFhit, hFsub, hFdisj⟩ :=
        hζ (A : Set X)ᶜ (compl_mem_complFamily A.property)
      exact mem_sUnion.mpr ⟨VietorisSubspace.basicOpen v.sets, ⟨v, hvζ, rfl⟩,
        mem_basicOpen_iff_exists_finite.mpr ⟨F, hFfin, hFhit, hFsub, hFdisj⟩⟩
  · rintro ⟨-, hcov⟩ U hU
    obtain ⟨A, hAΔ, rfl⟩ := mem_complFamily_iff.mp hU
    have hmem : (⟨A, hAΔ⟩ : VietorisSubspace Δ) ∈
        ⋃₀ ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' ζ) :=
      hcov.symm ▸ mem_univ _
    obtain ⟨_, ⟨v, hvζ, rfl⟩, hAv⟩ := mem_sUnion.mp hmem
    obtain ⟨F, hFfin, hFhit, hFsub, hFdisj⟩ := mem_basicOpen_iff_exists_finite.mp hAv
    exact ⟨v, hvζ, F, hFfin, hFhit, hFsub, hFdisj⟩

end VietorisBridges

/-! ### Mrówka--Isbell example separating `π_V(𝕂(X))`-networks from `π_V`-networks -/

section MrowkaIsbellExample

/-- A maximal almost disjoint family on $\mathbb{N}$ whose union equals $\mathbb{N}$, obtained
from `continuumMadFamily` by adjoining the finite uncovered remainder to a single member. -/
noncomputable def coveringMadFamily : Set (Set ℕ) :=
  let A₀ := isMaximalAlmostDisjointFamily_continuumMadFamily.infinite.nonempty.choose
  insert (A₀ ∪ (⋃₀ continuumMadFamily)ᶜ) (continuumMadFamily \ {A₀})

/-- `coveringMadFamily` is a maximal almost disjoint family on $\mathbb{N}$. -/
theorem isMaximalAlmostDisjointFamily_coveringMadFamily :
    IsMaximalAlmostDisjointFamily coveringMadFamily := by
  classical
  let 𝒜 : Set (Set ℕ) := continuumMadFamily
  have hmad : IsMaximalAlmostDisjointFamily 𝒜 := isMaximalAlmostDisjointFamily_continuumMadFamily
  have had : IsAlmostDisjointFamily 𝒜 := hmad.isAlmostDisjointFamily
  let R : Set ℕ := (⋃₀ 𝒜)ᶜ
  have hRfin : R.Finite := by
    by_contra hRinf
    obtain ⟨A, hA, hRA⟩ := hmad.exists_infinite_inter hRinf
    obtain ⟨n, hnR, hnA⟩ := hRA.nonempty
    exact hnR ⟨A, hA, hnA⟩
  let A₀ : Set ℕ := hmad.infinite.nonempty.choose
  have hA₀𝒜 : A₀ ∈ 𝒜 := hmad.infinite.nonempty.choose_spec
  have hdef : coveringMadFamily = insert (A₀ ∪ R) (𝒜 \ {A₀}) := rfl
  rw [hdef, isMaximalAlmostDisjointFamily_iff]
  refine ⟨⟨?_, ?_⟩, (hmad.infinite.sdiff (finite_singleton A₀)).mono (subset_insert _ _), ?_⟩
  · rintro B (rfl | ⟨hB, -⟩)
    · exact (had.infinite_of_mem hA₀𝒜).mono subset_union_left
    · exact had.infinite_of_mem hB
  · rintro B (rfl | ⟨hB, hBne⟩) C (rfl | ⟨hC, hCne⟩) hne
    · exact (hne rfl).elim
    · have hAC : A₀ ≠ C := fun h ↦ hCne (mem_singleton_iff.mpr h.symm)
      rw [union_inter_distrib_right]
      exact (had.finite_inter hA₀𝒜 hC hAC).union (hRfin.subset inter_subset_left)
    · have hBA : B ≠ A₀ := fun h ↦ hBne (mem_singleton_iff.mpr h)
      rw [inter_union_distrib_left]
      exact (had.finite_inter hB hA₀𝒜 hBA).union (hRfin.subset inter_subset_right)
    · exact had.finite_inter hB hC hne
  · intro S hSinf
    obtain ⟨B, hB𝒜, hSB⟩ := hmad.exists_infinite_inter hSinf
    by_cases hBA : B = A₀
    · rw [hBA] at hSB
      exact ⟨A₀ ∪ R, mem_insert _ _, hSB.mono (inter_subset_inter_right S subset_union_left)⟩
    · exact ⟨B, mem_insert_of_mem _ ⟨hB𝒜, hBA⟩, hSB⟩

/-- Every natural number belongs to some member of `coveringMadFamily`. -/
theorem exists_mem_coveringMadFamily (n : ℕ) :
    ∃ B : coveringMadFamily, n ∈ (B : Set ℕ) := by
  let 𝒜 : Set (Set ℕ) := continuumMadFamily
  let A₀ : Set ℕ := isMaximalAlmostDisjointFamily_continuumMadFamily.infinite.nonempty.choose
  by_cases hn : n ∈ ⋃₀ 𝒜
  · obtain ⟨B, hB𝒜, hnB⟩ := mem_sUnion.mp hn
    by_cases hBA : B = A₀
    · rw [hBA] at hnB
      exact ⟨⟨A₀ ∪ (⋃₀ 𝒜)ᶜ, mem_insert _ _⟩, Or.inl hnB⟩
    · exact ⟨⟨B, mem_insert_of_mem _ ⟨hB𝒜, hBA⟩⟩, hnB⟩
  · exact ⟨⟨A₀ ∪ (⋃₀ 𝒜)ᶜ, mem_insert _ _⟩, Or.inr hn⟩

/-- The Mrówka--Isbell space `PsiSpace coveringMadFamily` is Hausdorff. -/
theorem t2Space_psiSpace_coveringMadFamily : T2Space (PsiSpace coveringMadFamily) :=
  t2Space_psiSpace isMaximalAlmostDisjointFamily_coveringMadFamily.isAlmostDisjointFamily

/-- The Mrówka--Isbell space `PsiSpace coveringMadFamily` is not compact. -/
theorem not_compactSpace_psiSpace_coveringMadFamily :
    ¬ CompactSpace (PsiSpace coveringMadFamily) := fun _ ↦
  not_countablyCompactSpace_psiSpace isMaximalAlmostDisjointFamily_coveringMadFamily.infinite
    inferInstance

/-- The Mrówka--Isbell space `PsiSpace coveringMadFamily` is not paracompact: every locally
finite open refinement of the basic open cover would have only finitely many nonempty members by
feeble compactness, forcing compactness. -/
theorem not_paracompactSpace_psiSpace_coveringMadFamily :
    ¬ ParacompactSpace (PsiSpace coveringMadFamily) := by
  classical
  intro hpara
  have hfc : FeeblyCompactSpace (PsiSpace coveringMadFamily) :=
    feeblyCompactSpace_psiSpace isMaximalAlmostDisjointFamily_coveringMadFamily
  have hcomp : CompactSpace (PsiSpace coveringMadFamily) := by
    rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
    intro ι U hUo hUcov
    have hcov_eq : (⋃ i, U i) = Set.univ := eq_univ_of_univ_subset hUcov
    obtain ⟨V, hVo, hVcov, hVlf, hVref⟩ := precise_refinement U hUo hcov_eq
    have hVfin : {i : ι | (V i).Nonempty}.Finite :=
      hfc.finite_nonempty_of_locallyFinite hVo hVlf
    refine ⟨hVfin.toFinset, fun x _ ↦ ?_⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨i, hVfin.mem_toFinset.mpr ⟨x, hxi⟩, hVref i hxi⟩
  exact not_compactSpace_psiSpace_coveringMadFamily hcomp

/-- The Mrówka--Isbell space `PsiSpace coveringMadFamily` is not metrizable (every metrizable
space is paracompact). -/
theorem not_metrizableSpace_psiSpace_coveringMadFamily :
    ¬ MetrizableSpace (PsiSpace coveringMadFamily) := by
  intro hmet
  let _ : PseudoMetricSpace (PsiSpace coveringMadFamily) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (PsiSpace coveringMadFamily)
  exact not_paracompactSpace_psiSpace_coveringMadFamily inferInstance

/-- There exists a non-metrizable, non-paracompact, non-compact Hausdorff space $X$ (namely the
Mrówka--Isbell space $\Psi(\mathcal{A})$ for a covering MAD family), a subfamily
$\Delta = \mathbb{K}(X) \subseteq \mathrm{CL}(X)$, and a family $\zeta$ of open tuples such that
$\zeta$ is a $\pi_V(\mathbb{K}(X))$-network of $X$ but is not a $\pi_V$-network of $X$. -/
theorem exists_piVNetwork_compacts_not_piVNetwork :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ¬ CompactSpace X)
      (_ : ¬ ParacompactSpace X) (_ : ¬ MetrizableSpace X)
      (Δ : Set (NonemptyCloseds X)) (ζ : Set (OpenTuple X)),
      Δ = compacts X ∧ IsPiVNetwork Δ ζ ∧ ¬ IsPiVNetworkAll ζ := by
  classical
  let 𝒜' : Set (Set ℕ) := coveringMadFamily
  have h𝒜'_inf : 𝒜'.Infinite := isMaximalAlmostDisjointFamily_coveringMadFamily.infinite
  let ζ : Set (OpenTuple (PsiSpace 𝒜')) :=
    {v | ∀ i, ∃ (A : 𝒜') (D : Set ℕ), D.Finite ∧ v.sets i = psiBasicNbhd A D}
  refine ⟨PsiSpace 𝒜', inferInstance, t2Space_psiSpace_coveringMadFamily,
    not_compactSpace_psiSpace_coveringMadFamily,
    not_paracompactSpace_psiSpace_coveringMadFamily,
    not_metrizableSpace_psiSpace_coveringMadFamily,
    compacts (PsiSpace 𝒜'), ζ, rfl, ?_, ?_⟩
  · -- Claim 1: `ζ` is a `π_V(𝕂(X))`-network of `Ψ(𝒜')`.
    rw [isPiVNetwork_iff]
    rintro U hU
    obtain ⟨K₀, hK₀comp, rfl⟩ := mem_complFamily_iff.mp hU
    let Srem : Set 𝒜' := {A : 𝒜' | PsiSpace.rem A ∈ (K₀ : Set (PsiSpace 𝒜'))}
    have hSrem_fin : Srem.Finite := by
      have hKrem : IsCompact ((K₀ : Set (PsiSpace 𝒜')) ∩ Set.range PsiSpace.rem) :=
        hK₀comp.inter_right (by simpa [image_univ] using isClosed_image_rem (𝒜 := 𝒜') Set.univ)
      have hcov : (K₀ : Set (PsiSpace 𝒜')) ∩ Set.range PsiSpace.rem ⊆
          ⋃ A : 𝒜', psiBasicNbhd A ∅ := by
        rintro _ ⟨-, A, rfl⟩
        exact mem_iUnion.mpr ⟨A, rem_mem_psiBasicNbhd A ∅⟩
      obtain ⟨t, ht⟩ := hKrem.elim_finite_subcover (fun A : 𝒜' ↦ psiBasicNbhd A ∅)
        (fun A ↦ isOpen_psiBasicNbhd A finite_empty) hcov
      refine t.finite_toSet.subset fun A hA ↦ ?_
      have hmem := ht ⟨hA, A, rfl⟩
      simp only [mem_iUnion, mem_psiBasicNbhd_rem] at hmem
      obtain ⟨B, hBt, rfl⟩ := hmem
      exact hBt
    let Snat : Set ℕ :=
      {m : ℕ | PsiSpace.nat m ∈ (K₀ : Set (PsiSpace 𝒜')) ∧ ∀ A ∈ Srem, m ∉ (A : Set ℕ)}
    have hSnat_fin : Snat.Finite := by
      let W : Set (PsiSpace 𝒜') := ⋃ A ∈ Srem, psiBasicNbhd A ∅
      have hWo : IsOpen W := isOpen_biUnion fun A _ ↦ isOpen_psiBasicNbhd A finite_empty
      have hKdiff : IsCompact ((K₀ : Set (PsiSpace 𝒜')) \ W) := hK₀comp.diff hWo
      have hcov : (K₀ : Set (PsiSpace 𝒜')) \ W ⊆
          ⋃ m : ℕ, ({PsiSpace.nat m} : Set (PsiSpace 𝒜')) := by
        rintro x ⟨hxK, hxW⟩
        rcases PsiSpace.eq_nat_or_rem x with ⟨m, rfl⟩ | ⟨A, rfl⟩
        · exact mem_iUnion.mpr ⟨m, rfl⟩
        · exfalso
          exact hxW (mem_biUnion hxK (rem_mem_psiBasicNbhd A ∅))
      obtain ⟨t, ht⟩ := hKdiff.elim_finite_subcover
        (fun m : ℕ ↦ ({PsiSpace.nat m} : Set (PsiSpace 𝒜')))
        (fun m ↦ (isClopen_singleton_nat m).isOpen) hcov
      refine t.finite_toSet.subset fun m ⟨hmK, hmNot⟩ ↦ ?_
      have hnotW : PsiSpace.nat m ∉ W := by
        intro hW
        obtain ⟨A, hAS, hAm⟩ := mem_iUnion₂.mp hW
        exact hmNot A hAS (mem_psiBasicNbhd_nat.mp hAm).1
      have hmem := ht ⟨hmK, hnotW⟩
      simp only [mem_iUnion, mem_singleton_iff, PsiSpace.nat_inj] at hmem
      obtain ⟨k, hkt, hmk⟩ := hmem
      exact hmk ▸ hkt
    choose B_of hB_of using exists_mem_coveringMadFamily
    let ℬ : Set 𝒜' := Srem ∪ B_of '' Snat
    have hℬfin : ℬ.Finite := hSrem_fin.union (hSnat_fin.image B_of)
    have hℬne : ℬ.Nonempty := by
      obtain ⟨x, hxK⟩ := K₀.nonempty
      rcases PsiSpace.eq_nat_or_rem x with ⟨m, rfl⟩ | ⟨A, rfl⟩
      · by_cases h : ∃ A ∈ Srem, m ∈ (A : Set ℕ)
        · obtain ⟨A, hAS, -⟩ := h
          exact ⟨A, Or.inl hAS⟩
        · push Not at h
          exact ⟨B_of m, Or.inr ⟨m, ⟨hxK, h⟩, rfl⟩⟩
      · exact ⟨A, Or.inl hxK⟩
    obtain ⟨k, f, -, hfrange⟩ := hℬfin.fin_param
    rcases k with _ | n
    · exfalso
      obtain ⟨A, hA⟩ := hℬne
      rw [← hfrange] at hA
      obtain ⟨i, -⟩ := hA
      exact i.elim0
    · let v : OpenTuple (PsiSpace 𝒜') :=
        ⟨n, fun i ↦ psiBasicNbhd (f i) ∅, fun i ↦ isOpen_psiBasicNbhd (f i) finite_empty⟩
      have hvζ : v ∈ ζ := fun i ↦ ⟨f i, ∅, finite_empty, rfl⟩
      let F : Set (PsiSpace 𝒜') := (PsiSpace.rem '' Srem) ∪ (PsiSpace.nat '' Snat)
      have hFfin : F.Finite := (hSrem_fin.image _).union (hSnat_fin.image _)
      have hFsub : F ⊆ (K₀ : Set (PsiSpace 𝒜')) := by
        rintro _ (⟨A, hA, rfl⟩ | ⟨m, hm, rfl⟩)
        · exact hA
        · exact hm.1
      have hKsub : (K₀ : Set (PsiSpace 𝒜')) ⊆ ⋃ i, v.sets i := by
        intro x hxK
        rcases PsiSpace.eq_nat_or_rem x with ⟨m, rfl⟩ | ⟨A, rfl⟩
        · by_cases h : ∃ A ∈ Srem, m ∈ (A : Set ℕ)
          · obtain ⟨A, hAS, hmA⟩ := h
            have hAℬ : A ∈ Set.range f := hfrange.symm ▸ Or.inl hAS
            obtain ⟨i, hi⟩ := hAℬ
            exact mem_iUnion.mpr ⟨i, by simp [v, hi, hmA]⟩
          · push Not at h
            have hBℬ : B_of m ∈ Set.range f :=
              hfrange.symm ▸ Or.inr ⟨m, ⟨hxK, h⟩, rfl⟩
            obtain ⟨i, hi⟩ := hBℬ
            exact mem_iUnion.mpr ⟨i, by simp [v, hi, hB_of m]⟩
        · have hAℬ : A ∈ Set.range f := hfrange.symm ▸ Or.inl hxK
          obtain ⟨i, hi⟩ := hAℬ
          exact mem_iUnion.mpr ⟨i, by simp [v, hi]⟩
      refine ⟨v, hvζ, F, hFfin, fun i ↦ ?_, ?_, disjoint_compl_right_iff_subset.mpr hFsub⟩
      · have hfiℬ : f i ∈ ℬ := hfrange ▸ mem_range_self i
        rcases hfiℬ with hS | ⟨m, hmSnat, hBm⟩
        · exact ⟨PsiSpace.rem (f i), Or.inl ⟨f i, hS, rfl⟩, rem_mem_psiBasicNbhd (f i) ∅⟩
        · refine ⟨PsiSpace.nat m, Or.inr ⟨m, hmSnat, rfl⟩, ?_⟩
          have hmfi : m ∈ (f i : Set ℕ) := hBm ▸ hB_of m
          exact mem_psiBasicNbhd_nat.mpr ⟨hmfi, notMem_empty m⟩
      · rw [← compl_iUnion, compl_subset_compl]
        exact hKsub
  · -- Claim 2: `ζ` is not a `π_V`-network of `Ψ(𝒜')`.
    rw [isPiVNetworkAll_def]
    intro hAll
    let U : Set (PsiSpace 𝒜') := Set.range PsiSpace.nat
    have hUo : IsOpen U := by
      rw [isOpen_psiSpace_iff]
      intro A hA
      obtain ⟨n, hn⟩ := hA
      exact (PsiSpace.nat_ne_rem n A hn).elim
    have hUne : U ≠ Set.univ := by
      obtain ⟨A, hA⟩ := h𝒜'_inf.nonempty
      intro hEq
      have hmem : PsiSpace.rem ⟨A, hA⟩ ∈ U := hEq.symm ▸ mem_univ _
      obtain ⟨n, hn⟩ := hmem
      exact PsiSpace.nat_ne_rem n ⟨A, hA⟩ hn
    obtain ⟨v, hvζ, -, -, -, hsub, -⟩ := hAll U hUo hUne
    choose A_of D_of hD_of hV_of using hvζ
    have hfinA : (Set.range (fun i ↦ (A_of i : Set ℕ))).Finite := finite_range _
    obtain ⟨B, hB𝒜', hBnot⟩ := (h𝒜'_inf.sdiff hfinA).nonempty
    let B' : 𝒜' := ⟨B, hB𝒜'⟩
    have hB_in : PsiSpace.rem B' ∈ ⋂ i, (v.sets i)ᶜ := by
      refine mem_iInter.mpr fun i hmem ↦ ?_
      rw [hV_of i, mem_psiBasicNbhd_rem] at hmem
      exact hBnot ⟨i, congr_arg Subtype.val hmem.symm⟩
    obtain ⟨n, hn⟩ := hsub hB_in
    exact PsiSpace.nat_ne_rem n B' hn

/-- Section 2 counterexample on a Hausdorff, non-compact, non-paracompact, non-metrizable space:
omitting the nonemptiness guard in the definition of $c_V(\Delta)$-cover fails on
`PsiSpace coveringMadFamily`. -/
theorem not_unrestricted_cVDeltaCover_psiSpace (𝒰 : Set (Set (PsiSpace coveringMadFamily))) :
    ¬ (∀ v : OpenTuple (PsiSpace coveringMadFamily), ∃ U ∈ 𝒰,
      ∃ F : Set (PsiSpace coveringMadFamily),
        F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U) :=
  not_unrestricted_cVDeltaCover_of_empty_open 𝒰

/-- Section 2 counterexample on a Hausdorff, non-compact, non-paracompact, non-metrizable space:
on `PsiSpace coveringMadFamily`, the convergent-sequence family $\mathbb{CS}(X)$ is not closed
under binary union, because the union of two nontrivial convergent sequences converging to
distinct remainder points has two non-isolated limit points. -/
theorem exists_convSeqs_sup_not_mem_convSeqs_psiSpace :
    ∃ A ∈ convSeqs (PsiSpace coveringMadFamily),
      ∃ B ∈ convSeqs (PsiSpace coveringMadFamily),
        A ⊔ B ∉ convSeqs (PsiSpace coveringMadFamily) := by
  classical
  let 𝒜' : Set (Set ℕ) := coveringMadFamily
  have hmad := isMaximalAlmostDisjointFamily_coveringMadFamily
  have had := hmad.isAlmostDisjointFamily
  have : T2Space (PsiSpace 𝒜') := t2Space_psiSpace_coveringMadFamily
  obtain ⟨A₁, hA₁⟩ := hmad.infinite.nonempty
  obtain ⟨A₂, hA₂, hne12⟩ := (hmad.infinite.sdiff (finite_singleton A₁)).nonempty
  have hA₁neA₂ : A₁ ≠ A₂ := fun h ↦ hne12 (mem_singleton_iff.mpr h.symm)
  let a₁ : 𝒜' := ⟨A₁, hA₁⟩
  let a₂ : 𝒜' := ⟨A₂, hA₂⟩
  have ha_ne : (PsiSpace.rem a₁ : PsiSpace 𝒜') ≠ PsiSpace.rem a₂ := fun h ↦
    hA₁neA₂ (congr_arg Subtype.val (PsiSpace.rem_inj.mp h))
  have hA₁inf : A₁.Infinite := had.infinite_of_mem hA₁
  have hA₂inf : A₂.Infinite := had.infinite_of_mem hA₂
  let e₁ : ℕ ↪ A₁ := hA₁inf.natEmbedding
  let e₂ : ℕ ↪ A₂ := hA₂inf.natEmbedding
  let x : ℕ → PsiSpace 𝒜' := fun n ↦ PsiSpace.nat (e₁ n).1
  let y : ℕ → PsiSpace 𝒜' := fun n ↦ PsiSpace.nat (e₂ n).1
  have hx_inj : Function.Injective x := fun m n hmn ↦
    e₁.injective (Subtype.ext (PsiSpace.nat_inj.mp hmn))
  have hy_inj : Function.Injective y := fun m n hmn ↦
    e₂.injective (Subtype.ext (PsiSpace.nat_inj.mp hmn))
  have htend_rem : ∀ (a : 𝒜') (e : ℕ ↪ (a : Set ℕ)),
      Filter.Tendsto (fun n ↦ PsiSpace.nat (e n).1) Filter.atTop (𝓝 (PsiSpace.rem a)) := by
    intro a e
    rw [tendsto_nhds]
    intro U hUo haU
    have hFfin : {n : ℕ | n ∈ (a : Set ℕ) ∧ PsiSpace.nat n ∉ U}.Finite :=
      isOpen_psiSpace_iff.mp hUo a haU
    have hpre_fin : {k : ℕ | (e k).1 ∈ {n : ℕ | n ∈ (a : Set ℕ) ∧ PsiSpace.nat n ∉ U}}.Finite := by
      refine hFfin.preimage ?_
      intro i _ j _ hEq
      exact e.injective (Subtype.ext hEq)
    obtain ⟨N, hN⟩ := hpre_fin.bddAbove
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
    by_contra hnot
    have hkmem : k ∈ {k : ℕ | (e k).1 ∈ {n : ℕ | n ∈ (a : Set ℕ) ∧ PsiSpace.nat n ∉ U}} :=
      ⟨(e k).2, hnot⟩
    have hle : k ≤ N := hN hkmem
    omega
  have hx : Filter.Tendsto x Filter.atTop (𝓝 (PsiSpace.rem a₁)) := htend_rem a₁ e₁
  have hy : Filter.Tendsto y Filter.atTop (𝓝 (PsiSpace.rem a₂)) := htend_rem a₂ e₂
  let K₁ : NonemptyCloseds (PsiSpace 𝒜') :=
    ⟨⟨insert (PsiSpace.rem a₁) (Set.range x), hx.isCompact_insert_range.isClosed⟩,
      ⟨PsiSpace.rem a₁, mem_insert _ _⟩⟩
  let K₂ : NonemptyCloseds (PsiSpace 𝒜') :=
    ⟨⟨insert (PsiSpace.rem a₂) (Set.range y), hy.isCompact_insert_range.isClosed⟩,
      ⟨PsiSpace.rem a₂, mem_insert _ _⟩⟩
  refine ⟨K₁, ⟨x, PsiSpace.rem a₁, hx, rfl⟩, K₂, ⟨y, PsiSpace.rem a₂, hy, rfl⟩, ?_⟩
  rintro ⟨z, c, hz, hEq⟩
  have h_either : c ≠ PsiSpace.rem a₁ ∨ c ≠ PsiSpace.rem a₂ := by
    by_cases hc : c = PsiSpace.rem a₁
    · right; exact hc ▸ ha_ne
    · left; exact hc
  have hinf_nhds : ∀ (p : PsiSpace 𝒜') (u : ℕ → PsiSpace 𝒜'),
      Filter.Tendsto u Filter.atTop (𝓝 p) → Function.Injective u →
      (∀ n, u n ∈ (K₁ ⊔ K₂ : NonemptyCloseds (PsiSpace 𝒜'))) → c ≠ p → False := by
    intro p u hu hu_inj hu_mem hcp
    obtain ⟨U, V, hUo, hVo, hcU, hpV, hUV⟩ := t2_separation hcp
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hz.eventually (hUo.mem_nhds hcU))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu.eventually (hVo.mem_nhds hpV))
    have hsub : u '' Set.Ici N ⊆ insert c (z '' Set.Iio K) := by
      rintro q ⟨n, hn, rfl⟩
      have hqmem : u n ∈ insert c (Set.range z) := by
        rw [← hEq]
        exact hu_mem n
      rcases mem_insert_iff.mp hqmem with hqc | ⟨k, hkz⟩
      · exact (hUV.notMem_of_mem_left (hqc ▸ hcU) (hN n hn)).elim
      · by_cases hk : k < K
        · exact mem_insert_of_mem _ ⟨k, hk, hkz⟩
        · exact (hUV.notMem_of_mem_left (hkz ▸ hK k (Nat.le_of_not_lt hk)) (hN n hn)).elim
    have hfin : (u '' Set.Ici N).Finite :=
      ((Set.finite_Iio K).image z).insert c |>.subset hsub
    have hIci_inf : (Set.Ici N).Infinite :=
      Set.infinite_of_injective_forall_mem (fun a b h ↦ add_left_cancel h)
        (fun k : ℕ ↦ Nat.le_add_right N k)
    exact (hIci_inf.image hu_inj.injOn) hfin
  rcases h_either with hc1 | hc2
  · exact hinf_nhds (PsiSpace.rem a₁) x hx hx_inj
      (fun n ↦ Or.inl (mem_insert_of_mem _ ⟨n, rfl⟩)) hc1
  · exact hinf_nhds (PsiSpace.rem a₂) y hy hy_inj
      (fun n ↦ Or.inr (mem_insert_of_mem _ ⟨n, rfl⟩)) hc2

end MrowkaIsbellExample

end Papers.arxiv_2301_11534
