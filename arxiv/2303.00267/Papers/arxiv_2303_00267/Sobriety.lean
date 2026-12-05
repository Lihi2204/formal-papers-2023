module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Some classes of
   subsemimodule spaces", arXiv:2303.00267, https://arxiv.org/abs/2303.00267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00267.Locus

/-!
# Generic Points, Quasi-Sobriety, Strong Disconnectedness, and Connectedness

This module characterizes generic points and quasi-sobriety, and develops strong disconnectedness
and connectedness criteria for subsemimodule spaces `SubsemimoduleSpace D`:

1. **Generic points and quasi-sobriety**:
   - `existsUnique_isGenericPoint_vLocus_iff`, `quasiSober_iff_omegaClosure_mem`,
     `existsUnique_isGenericPoint_of_quasiSober`, and `quasiSober_of_finite`.
   - `quasiSober_properSubmodules`, `quasiSober_stronglyIrreducibleSubmodules`,
     `quasiSober_primeSubmodules`, `quasiSober_minimalPrimeSubmodules_of_finite`,
     `quasiSober_prime_of_isTopSemimodule`, `quasiSober_minimalPrime_of_isTopSemimodule`, and
     `quasiSober_minimalPrime_zariski_of_isTopSemimodule`.
2. **Strong disconnectedness and connectedness**:
   - `not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`,
     `inter_mem_closedBasisOfSubbasis_subsemimodule`,
     `not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasis`,
     `not_connectedSpace_iff_stronglyDisconnectedBy_closedBasis`, and
     `stronglyDisconnectedBy_primeSubmodules_zmod_two_prod_three`.
   - `irreducibleSpace_of_bot_mem`, `connectedSpace_of_bot_mem`, and specializations to
     `properSubmodules`, `fgSubmodules`, and `cyclicSubmodules` (`connectedSpace_*` under
     `[Nontrivial M]`, `preconnectedSpace_*` unconditionally).

## Source correspondence

- `sass.tex` (arXiv:2303.00267v1):
  - Theorem `\label{sob}`, Corollary 3.11 (repaired for minimal primes under finiteness),
    Corollary 3.12, and Proposition `\label{sirrs}`: `existsUnique_isGenericPoint_vLocus_iff`,
    `quasiSober_iff_omegaClosure_mem`, `existsUnique_isGenericPoint_of_quasiSober`,
    `quasiSober_of_finite`, `quasiSober_properSubmodules`,
    `quasiSober_stronglyIrreducibleSubmodules`, `quasiSober_primeSubmodules`,
    `quasiSober_minimalPrimeSubmodules_of_finite`, `quasiSober_prime_of_isTopSemimodule`,
    `quasiSober_minimalPrime_of_isTopSemimodule`,
    `quasiSober_minimalPrime_zariski_of_isTopSemimodule`.
  - Lemma `\label{th1}`, Theorem `\label{cor1}`, Theorem `\label{conis}`, and Corollary 3.18:
    `not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`,
    `inter_mem_closedBasisOfSubbasis_subsemimodule`,
    `not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasis`,
    `not_connectedSpace_iff_stronglyDisconnectedBy_closedBasis`,
    `stronglyDisconnectedBy_primeSubmodules_zmod_two_prod_three`, `irreducibleSpace_of_bot_mem`,
    `connectedSpace_of_bot_mem`, `connectedSpace_properSubmodules`, `connectedSpace_fgSubmodules`,
    `connectedSpace_cyclicSubmodules`, `preconnectedSpace_properSubmodules`,
    `preconnectedSpace_fgSubmodules`, `preconnectedSpace_cyclicSubmodules`.
-/

public section

namespace Papers.arxiv_2303_00267

open PaperLib

namespace TopologicalSpace

/-- A family `ℬ` of subsets of `X` *strongly disconnects* `X` if `X` can be partitioned into two
nonempty disjoint members of `ℬ`. -/
def StronglyDisconnectedBy {X : Type*} (ℬ : Set (Set X)) : Prop :=
  ∃ A ∈ ℬ, ∃ B ∈ ℬ, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B

private lemma stronglyDisconnectedBy_iff {X : Type*} {ℬ : Set (Set X)} :
    StronglyDisconnectedBy ℬ ↔
      ∃ A ∈ ℬ, ∃ B ∈ ℬ, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B :=
  Iff.rfl

private lemma quasiSober_iff_of_closedSubbasis_sInter {X : Type*} [t : _root_.TopologicalSpace X]
    {𝒮 : Set (Set X)} (ht : t = PaperLib.TopologicalSpace.closedSubbasisTopology 𝒮)
    (hsInter : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → (⋂₀ ℱ).Nonempty → IsIrreducible (⋂₀ ℱ) →
      ⋂₀ ℱ ∈ 𝒮) :
    QuasiSober X ↔ ∀ S ∈ 𝒮, S.Nonempty → IsIrreducible S → ∃ x : X, IsGenericPoint x S := by
  constructor
  · intro hqs S hS _ hirr
    have hcl : IsClosed S := PaperLib.TopologicalSpace.isClosed_of_mem_closedSubbasis ht hS
    exact hqs.sober hirr hcl
  · intro h
    refine ⟨fun {C} hC_irr hC_cl ↦ ?_⟩
    have hEq : C = ⋂₀ {S ∈ 𝒮 | C ⊆ S} :=
      hC_irr.eq_sInter_of_closedSubbasis
        (ht.trans (PaperLib.TopologicalSpace.closedSubbasisTopology_def 𝒮)) hC_cl
    have hmem : ⋂₀ {S ∈ 𝒮 | C ⊆ S} ∈ 𝒮 :=
      hsInter {S ∈ 𝒮 | C ⊆ S} (fun _ hS ↦ hS.1) (hEq ▸ hC_irr.nonempty) (hEq ▸ hC_irr)
    rw [hEq]
    exact h _ hmem (hEq ▸ hC_irr.nonempty) (hEq ▸ hC_irr)

private lemma sInter_mem_of_finite_nonempty {X : Type*} {ℬ : Set (Set X)}
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ)
    {ℋ : Set (Set X)} (hℋfin : ℋ.Finite) (hℋne : ℋ.Nonempty) (hℋsub : ℋ ⊆ ℬ) :
    ⋂₀ ℋ ∈ ℬ := by
  induction ℋ, hℋfin using Set.Finite.induction_on with
  | empty => exact (hℋne.ne_empty rfl).elim
  | @insert S ℋ' hS _ ih =>
    by_cases hℋ'ne : ℋ'.Nonempty
    · rw [Set.sInter_insert]
      exact hinter S (hℋsub (Set.mem_insert S ℋ')) (⋂₀ ℋ')
        (ih hℋ'ne (fun _ h ↦ hℋsub (Set.mem_insert_of_mem S h)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hℋ'ne, Set.sInter_insert, Set.sInter_empty,
        Set.inter_univ]
      exact hℋsub (Set.mem_insert S ℋ')

private lemma not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis {X : Type*}
    [_root_.TopologicalSpace X] [Nonempty X] [CompactSpace X] {ℬ : Set (Set X)}
    (hclosed : ∀ B ∈ ℬ, IsClosed B)
    (hbasis : ∀ C : Set X, IsClosed C → C = ⋂₀ {B ∈ ℬ | C ⊆ B})
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) :
    ¬ ConnectedSpace X ↔ StronglyDisconnectedBy ℬ := by
  constructor
  · intro hnc
    have hnp : ¬ IsPreconnected (Set.univ : Set X) := fun hp ↦
      hnc { toNonempty := inferInstance, isPreconnected_univ := hp }
    simp only [IsPreconnected, Set.univ_inter, Set.subset_def, Set.mem_univ, forall_const,
      not_forall, Set.not_nonempty_iff_eq_empty] at hnp
    obtain ⟨U, V, hU, hV, hUV, hUne, hVne, hUVemp⟩ := hnp
    let F : Set X := Uᶜ
    let G : Set X := Vᶜ
    have hFcl : IsClosed F := hU.isClosed_compl
    have hGcl : IsClosed G := hV.isClosed_compl
    have hFG_univ : F ∪ G = Set.univ := by
      rw [← Set.compl_inter, hUVemp, Set.compl_empty]
    have hFG_emp : F ∩ G = ∅ := by
      rw [← Set.compl_union, Set.eq_univ_of_forall hUV, Set.compl_univ]
    have hFne : F.Nonempty := by
      obtain ⟨x, hx⟩ := hVne
      refine ⟨x, fun hxU ↦ ?_⟩
      have : x ∈ U ∩ V := ⟨hxU, hx⟩
      rw [hUVemp] at this
      exact this
    have hGne : G.Nonempty := by
      obtain ⟨x, hx⟩ := hUne
      refine ⟨x, fun hxV ↦ ?_⟩
      have : x ∈ U ∩ V := ⟨hx, hxV⟩
      rw [hUVemp] at this
      exact this
    let ℱ : Set (Set X) := {A ∈ ℬ | F ⊆ A}
    let 𝒢 : Set (Set X) := {B ∈ ℬ | G ⊆ B}
    have hF_eq : F = ⋂₀ ℱ := hbasis F hFcl
    have hG_eq : G = ⋂₀ 𝒢 := hbasis G hGcl
    have hopen : ∀ S ∈ ℱ ∪ 𝒢, IsOpen Sᶜ := fun S hS ↦ by
      rcases hS with hS | hS
      · exact (hclosed S hS.1).isOpen_compl
      · exact (hclosed S hS.1).isOpen_compl
    have hcover : Set.univ ⊆ ⋃ S ∈ ℱ ∪ 𝒢, Sᶜ := by
      intro x _
      by_contra hx
      have hxF : x ∈ F := by
        rw [hF_eq]
        intro S hS
        by_contra hxS
        exact hx (Set.mem_biUnion (Or.inl hS) hxS)
      have hxG : x ∈ G := by
        rw [hG_eq]
        intro S hS
        by_contra hxS
        exact hx (Set.mem_biUnion (Or.inr hS) hxS)
      have : x ∈ F ∩ G := ⟨hxF, hxG⟩
      rw [hFG_emp] at this
      exact this
    obtain ⟨ℋ, hℋsub, hℋfin, hℋcover⟩ :=
      isCompact_univ.elim_finite_subcover_image hopen hcover
    have hℋemp : ⋂₀ ℋ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨S, hSℋ, hxSc⟩ := Set.mem_iUnion₂.mp (hℋcover (Set.mem_univ x))
      exact hxSc (hx S hSℋ)
    let ℋ₁ : Set (Set X) := ℋ ∩ ℱ
    let ℋ₂ : Set (Set X) := ℋ ∩ 𝒢
    have hℋ₁fin : ℋ₁.Finite := hℋfin.subset Set.inter_subset_left
    have hℋ₂fin : ℋ₂.Finite := hℋfin.subset Set.inter_subset_left
    have hℋ₁ne : ℋ₁.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨x, hxG⟩ := hGne
      have hxℋ : x ∈ ⋂₀ ℋ := by
        intro S hSℋ
        rcases hℋsub hSℋ with hSℱ | hS𝒢
        · exfalso
          have : S ∈ ℋ₁ := ⟨hSℋ, hSℱ⟩
          rw [hempty] at this
          exact this
        · exact hS𝒢.2 hxG
      rw [hℋemp] at hxℋ
      exact hxℋ
    have hℋ₂ne : ℋ₂.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨x, hxF⟩ := hFne
      have hxℋ : x ∈ ⋂₀ ℋ := by
        intro S hSℋ
        rcases hℋsub hSℋ with hSℱ | hS𝒢
        · exact hSℱ.2 hxF
        · exfalso
          have : S ∈ ℋ₂ := ⟨hSℋ, hS𝒢⟩
          rw [hempty] at this
          exact this
      rw [hℋemp] at hxℋ
      exact hxℋ
    have hA_mem : ⋂₀ ℋ₁ ∈ ℬ :=
      sInter_mem_of_finite_nonempty hinter hℋ₁fin hℋ₁ne (fun _ h ↦ h.2.1)
    have hB_mem : ⋂₀ ℋ₂ ∈ ℬ :=
      sInter_mem_of_finite_nonempty hinter hℋ₂fin hℋ₂ne (fun _ h ↦ h.2.1)
    have hFA : F ⊆ ⋂₀ ℋ₁ := fun x hx S hS ↦ hS.2.2 hx
    have hGB : G ⊆ ⋂₀ ℋ₂ := fun x hx S hS ↦ hS.2.2 hx
    refine ⟨⋂₀ ℋ₁, hA_mem, ⋂₀ ℋ₂, hB_mem, hFne.mono hFA, hGne.mono hGB, ?_, ?_⟩
    · refine Set.eq_univ_of_forall fun x ↦ ?_
      have hx : x ∈ F ∪ G := hFG_univ.symm ▸ Set.mem_univ x
      rcases hx with hxF | hxG
      · exact Or.inl (hFA hxF)
      · exact Or.inr (hGB hxG)
    · refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
      have hxℋ : x ∈ ⋂₀ ℋ := by
        intro S hSℋ
        rcases hℋsub hSℋ with hSℱ | hS𝒢
        · exact hxA S ⟨hSℋ, hSℱ⟩
        · exact hxB S ⟨hSℋ, hS𝒢⟩
      rw [hℋemp] at hxℋ
      exact hxℋ
  · rintro ⟨A, hA, B, hB, hAne, hBne, hAB, hdisj⟩ hconn
    have hAcl : IsClosed A := hclosed A hA
    have hBcl : IsClosed B := hclosed B hB
    have hAc : Aᶜ = B := by
      ext x
      constructor
      · intro hxA
        have hx : x ∈ A ∪ B := hAB.symm ▸ Set.mem_univ x
        exact hx.resolve_left hxA
      · intro hxB hxA
        exact Set.disjoint_left.mp hdisj hxA hxB
    have hAop : IsOpen A := isClosed_compl_iff.mp (hAc.symm ▸ hBcl)
    rcases isClopen_iff.mp ⟨hAcl, hAop⟩ with hAemp | hAuniv
    · exact hAne.ne_empty hAemp
    · obtain ⟨x, hxB⟩ := hBne
      exact Set.disjoint_left.mp hdisj (hAuniv.symm ▸ Set.mem_univ x) hxB

private lemma not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis
    {X : Type*} [t : _root_.TopologicalSpace X] [CompactSpace X] {𝒮 : Set (Set X)}
    (ht : t = PaperLib.TopologicalSpace.closedSubbasisTopology 𝒮)
    (hinter : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮,
      S₁ ∩ S₂ ∈ PaperLib.TopologicalSpace.closedBasisOfSubbasis 𝒮) :
    ¬ PreconnectedSpace X ↔
      StronglyDisconnectedBy (PaperLib.TopologicalSpace.closedBasisOfSubbasis 𝒮) := by
  by_cases hne : Nonempty X
  · have hconn : PreconnectedSpace X ↔ ConnectedSpace X :=
      ⟨fun h ↦ { toNonempty := hne, isPreconnected_univ := h.isPreconnected_univ },
        fun h ↦ h.toPreconnectedSpace⟩
    rw [hconn]
    exact not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis
      (fun _ hW ↦ PaperLib.TopologicalSpace.isClosed_of_mem_closedBasisOfSubbasis ht hW)
      (fun _ hC ↦ PaperLib.TopologicalSpace.isClosed_eq_sInter_closedBasisOfSubbasis ht hC)
      (fun _ hA _ hB ↦ PaperLib.TopologicalSpace.inter_mem_closedBasisOfSubbasis hinter hA hB)
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    have hss : Subsingleton X := inferInstance
    have hpre : PreconnectedSpace X := inferInstance
    refine ⟨fun h ↦ (h hpre).elim, ?_⟩
    rintro ⟨_, _, _, _, ⟨x, _⟩, _, _, _⟩
    exact (hemp.false x).elim

end TopologicalSpace

/-! ### Generic points and quasi-sobriety -/

section Sobriety

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A locus `vLocus D N` has a unique generic point in `SubsemimoduleSpace D` if and only if
`omegaClosure D N ∈ D`. -/
theorem existsUnique_isGenericPoint_vLocus_iff (D : Set (Submodule R M)) (N : Submodule R M) :
    (∃! x : SubsemimoduleSpace D, IsGenericPoint x (vLocus D N)) ↔ omegaClosure D N ∈ D := by
  constructor
  · rintro ⟨x, hx, _⟩
    rw [isGenericPoint_def, closure_singleton_eq_vLocus] at hx
    have hle₁ : omegaClosure D N ≤ omegaClosure D x.toSubmodule :=
      (vLocus_subset_vLocus_iff D x.toSubmodule N).mp hx.subset
    have hle₂ : omegaClosure D x.toSubmodule ≤ omegaClosure D N :=
      (vLocus_subset_vLocus_iff D N x.toSubmodule).mp hx.symm.subset
    have hEq : omegaClosure D N = x.toSubmodule :=
      (le_antisymm hle₁ hle₂).trans (omegaClosure_eq_self x.mem)
    exact hEq ▸ x.mem
  · intro hω
    refine ⟨⟨omegaClosure D N, hω⟩, ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [isGenericPoint_def, closure_singleton_eq_vLocus, ← vLocus_omegaClosure]
    · have hgen : IsGenericPoint ⟨omegaClosure D N, hω⟩ (vLocus D N) := by
        rw [isGenericPoint_def, closure_singleton_eq_vLocus, ← vLocus_omegaClosure]
      exact hy.eq hgen

/-- A subsemimodule space `SubsemimoduleSpace D` is quasi-sober if and only if for every `N` with
nonempty irreducible locus `vLocus D N`, we have `omegaClosure D N ∈ D`. -/
theorem quasiSober_iff_omegaClosure_mem (D : Set (Submodule R M)) :
    QuasiSober (SubsemimoduleSpace D) ↔
      ∀ N : Submodule R M,
        (vLocus D N).Nonempty → IsIrreducible (vLocus D N) → omegaClosure D N ∈ D := by
  have hsInter : ∀ ℱ : Set (Set (SubsemimoduleSpace D)),
      ℱ ⊆ subsemimoduleClosedSubbasis D → (⋂₀ ℱ).Nonempty → IsIrreducible (⋂₀ ℱ) →
        ⋂₀ ℱ ∈ subsemimoduleClosedSubbasis D := by
    intro ℱ hℱsub _ _
    let I := {N : Submodule R M | vLocus D N ∈ ℱ}
    refine mem_subsemimoduleClosedSubbasis_iff.mpr ⟨⨆ N : I, N.1, ?_⟩
    rw [← iInter_vLocus_eq_vLocus_iSup]
    ext L
    simp only [Set.mem_iInter, Set.mem_sInter, Subtype.forall, I]
    exact ⟨fun h S hS ↦ by
        obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp (hℱsub hS)
        exact h N hS,
      fun h N hN ↦ h (vLocus D N) hN⟩
  rw [TopologicalSpace.quasiSober_iff_of_closedSubbasis_sInter
    (topology_eq_closedSubbasisTopology D) hsInter]
  constructor
  · intro h N hne hirr
    obtain ⟨x, hx⟩ := h (vLocus D N) (mem_subsemimoduleClosedSubbasis_iff.mpr ⟨N, rfl⟩) hne hirr
    exact (existsUnique_isGenericPoint_vLocus_iff D N).mp ⟨x, hx, fun y hy ↦ hy.eq hx⟩
  · intro h S hS hne hirr
    obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS
    obtain ⟨x, hx, _⟩ := (existsUnique_isGenericPoint_vLocus_iff D N).mpr (h N hne hirr)
    exact ⟨x, hx⟩

private lemma exists_mem_subset_closure_of_finite {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC_irr : IsIrreducible C) {F : Finset X} (hFne : F.Nonempty)
    (hCsub : C ⊆ ⋃ x ∈ F, closure ({x} : Set X)) :
    ∃ x ∈ F, C ⊆ closure ({x} : Set X) := by
  classical
  induction hFne using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, ?_⟩
    simpa only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using hCsub
  | cons a s _ _ ih =>
    have hCsub' : C ⊆ closure ({a} : Set X) ∪ ⋃ x ∈ s, closure ({x} : Set X) := by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hCsub hy)
      rcases Finset.mem_cons.mp hx with rfl | hxs
      · exact Or.inl hyx
      · exact Or.inr (Set.mem_biUnion hxs hyx)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hC_irr.isPreirreducible
        (closure ({a} : Set X)) (⋃ x ∈ s, closure ({x} : Set X)) isClosed_closure
        (s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure) hCsub' with h1 | h2
    · exact ⟨a, Finset.mem_cons_self a s, h1⟩
    · obtain ⟨x, hx, hxs⟩ := ih h2
      exact ⟨x, Finset.mem_cons_of_mem hx, hxs⟩

/-- Any finite subsemimodule space `SubsemimoduleSpace D` is quasi-sober. -/
theorem quasiSober_of_finite (D : Set (Submodule R M)) [Finite (SubsemimoduleSpace D)] :
    QuasiSober (SubsemimoduleSpace D) := by
  classical
  refine ⟨fun {C} hC_irr hC_cl ↦ ?_⟩
  let F : Finset (SubsemimoduleSpace D) := (Set.toFinite C).toFinset
  have hCsub : C ⊆ ⋃ x ∈ F, closure ({x} : Set (SubsemimoduleSpace D)) := fun x hxC ↦
    Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr hxC) (subset_closure rfl)
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hC_irr.nonempty
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
  obtain ⟨x, hxF, hxC⟩ := exists_mem_subset_closure_of_finite hC_irr hFne hCsub
  refine ⟨x, ?_⟩
  rw [isGenericPoint_def]
  exact Set.Subset.antisymm
    (hC_cl.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mp hxF)))
    hxC

/-- In any quasi-sober `T₀` space, every nonempty irreducible closed subset has a unique generic
point. -/
theorem existsUnique_isGenericPoint_of_quasiSober {X : Type*} [TopologicalSpace X]
    [QuasiSober X] [T0Space X] {C : Set X} (hC_irr : IsIrreducible C)
    (hC_cl : IsClosed C) : ∃! x : X, IsGenericPoint x C := by
  obtain ⟨x, hx⟩ := QuasiSober.sober hC_irr hC_cl
  exact ⟨x, hx, fun y hy ↦ hy.eq hx⟩

end Semiring

/-- The proper subsemimodule space `SubsemimoduleSpace (properSubmodules R M)` is quasi-sober. -/
theorem quasiSober_properSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    QuasiSober (SubsemimoduleSpace (properSubmodules R M)) := by
  rw [quasiSober_iff_omegaClosure_mem]
  intro N ⟨L, hL⟩ _
  rw [mem_properSubmodules_iff]
  intro htop
  have hle : omegaClosure (properSubmodules R M) N ≤ L.toSubmodule := by
    rw [omegaClosure_def]
    exact sInf_le ⟨L.mem, mem_vLocus_iff.mp hL⟩
  exact ne_top_of_mem_properSubmodules L.mem (top_unique (htop ▸ hle))

/-- The space of strongly irreducible subsemimodules is quasi-sober. -/
theorem quasiSober_stronglyIrreducibleSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] :
    QuasiSober (SubsemimoduleSpace (stronglyIrreducibleSubmodules R M)) := by
  let D := stronglyIrreducibleSubmodules R M
  rw [quasiSober_iff_omegaClosure_mem]
  intro N ⟨L, hL⟩ hirr
  let Q := omegaClosure D N
  have hQ_inf : InfPrime Q := by
    rw [InfPrime, not_isMax_iff_ne_top]
    refine ⟨fun htop ↦ ne_top_of_mem_stronglyIrreducibleSubmodules L.mem (top_unique ?_), ?_⟩
    · have hle : Q ≤ L.toSubmodule := by
        dsimp only [Q]
        rw [omegaClosure_def]
        exact sInf_le ⟨L.mem, mem_vLocus_iff.mp hL⟩
      exact htop ▸ hle
    · intro A B hAB
      have hUnion : vLocus D Q = vLocus D (Q ⊔ A) ∪ vLocus D (Q ⊔ B) := by
        refine Set.Subset.antisymm (fun K hK ↦ ?_) (Set.union_subset
          (vLocus_antitone le_sup_left) (vLocus_antitone le_sup_left))
        have hK_inf : InfPrime K.toSubmodule := mem_stronglyIrreducibleSubmodules_iff.mp K.mem
        have hABK : A ⊓ B ≤ K.toSubmodule := hAB.trans (mem_vLocus_iff.mp hK)
        rcases hK_inf.2 hABK with hAK | hBK
        · exact Or.inl (mem_vLocus_iff.mpr (sup_le (mem_vLocus_iff.mp hK) hAK))
        · exact Or.inr (mem_vLocus_iff.mpr (sup_le (mem_vLocus_iff.mp hK) hBK))
      rw [← vLocus_omegaClosure D N] at hUnion
      have hsub := isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible
        (vLocus D (Q ⊔ A)) (vLocus D (Q ⊔ B))
        (isClosed_vLocus D (Q ⊔ A)) (isClosed_vLocus D (Q ⊔ B)) hUnion.subset
      rcases hsub with hsubA | hsubB
      · have hleA : omegaClosure D (Q ⊔ A) ≤ Q :=
          (vLocus_subset_vLocus_iff D N (Q ⊔ A)).mp hsubA
        exact Or.inl (le_sup_right.trans ((le_omegaClosure D (Q ⊔ A)).trans hleA))
      · have hleB : omegaClosure D (Q ⊔ B) ≤ Q :=
          (vLocus_subset_vLocus_iff D N (Q ⊔ B)).mp hsubB
        exact Or.inr (le_sup_right.trans ((le_omegaClosure D (Q ⊔ B)).trans hleB))
  exact mem_stronglyIrreducibleSubmodules_iff.mpr hQ_inf

section CommSemiring

/-- Over a commutative semiring, the prime subsemimodule space `SubsemimoduleSpace
(primeSubmodules R M)` is quasi-sober. -/
theorem quasiSober_primeSubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    QuasiSober (SubsemimoduleSpace (primeSubmodules R M)) := by
  let D := primeSubmodules R M
  rw [quasiSober_iff_omegaClosure_mem]
  intro N ⟨L, hL⟩ hirr
  let Q := omegaClosure D N
  have hQ_prime : Q.IsPrime := by
    rw [Submodule.isPrime_iff]
    refine ⟨fun htop ↦ ne_top_of_mem_primeSubmodules L.mem (top_unique ?_), fun {r x} hrx ↦ ?_⟩
    · have hle : Q ≤ L.toSubmodule := by
        dsimp only [Q]
        rw [omegaClosure_def]
        exact sInf_le ⟨L.mem, mem_vLocus_iff.mp hL⟩
      exact htop ▸ hle
    · let J : Submodule R M := Ideal.span {r} • (⊤ : Submodule R M)
      have hJ_iff : ∀ K : Submodule R M, J ≤ K ↔ r ∈ K.colon Set.univ := fun K ↦ by
        rw [Submodule.smul_le]
        refine ⟨fun h ↦ Submodule.mem_colon_univ_iff.mpr fun m ↦
            h r (Ideal.subset_span (Set.mem_singleton r)) m Submodule.mem_top,
          fun hr s hs m _ ↦ ?_⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
        rw [mul_comm, mul_smul]
        exact K.smul_mem c (Submodule.mem_colon_univ_iff.mp hr m)
      have hUnion : vLocus D Q = vLocus D (Q ⊔ Submodule.span R {x}) ∪ vLocus D (Q ⊔ J) := by
        refine Set.Subset.antisymm (fun K hK ↦ ?_) (Set.union_subset
          (vLocus_antitone le_sup_left) (vLocus_antitone le_sup_left))
        have hK_prime : K.toSubmodule.IsPrime := mem_primeSubmodules_iff.mp K.mem
        have hrxK : r • x ∈ K.toSubmodule := (mem_vLocus_iff.mp hK) hrx
        rcases hK_prime.mem_or_mem hrxK with hxK | hrK
        · refine Or.inl (mem_vLocus_iff.mpr (sup_le (mem_vLocus_iff.mp hK) ?_))
          exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxK)
        · exact Or.inr
            (mem_vLocus_iff.mpr (sup_le (mem_vLocus_iff.mp hK) ((hJ_iff _).mpr hrK)))
      rw [← vLocus_omegaClosure D N] at hUnion
      have hsub := isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible
        (vLocus D (Q ⊔ Submodule.span R {x})) (vLocus D (Q ⊔ J))
        (isClosed_vLocus D (Q ⊔ Submodule.span R {x})) (isClosed_vLocus D (Q ⊔ J))
        hUnion.subset
      rcases hsub with hsubx | hsubr
      · have hle : omegaClosure D (Q ⊔ Submodule.span R {x}) ≤ Q :=
          (vLocus_subset_vLocus_iff D N (Q ⊔ Submodule.span R {x})).mp hsubx
        have hxQ : Submodule.span R {x} ≤ Q :=
          le_sup_right.trans ((le_omegaClosure D (Q ⊔ Submodule.span R {x})).trans hle)
        exact Or.inl (hxQ (Submodule.mem_span_singleton_self x))
      · have hle : omegaClosure D (Q ⊔ J) ≤ Q :=
          (vLocus_subset_vLocus_iff D N (Q ⊔ J)).mp hsubr
        have hJQ : J ≤ Q := le_sup_right.trans ((le_omegaClosure D (Q ⊔ J)).trans hle)
        exact Or.inr ((hJ_iff Q).mp hJQ)
  exact mem_primeSubmodules_iff.mpr hQ_prime

/-- When `minimalPrimeSubmodules R M` is finite, its subsemimodule space is quasi-sober. -/
theorem quasiSober_minimalPrimeSubmodules_of_finite (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M]
    [Finite (SubsemimoduleSpace (minimalPrimeSubmodules R M))] :
    QuasiSober (SubsemimoduleSpace (minimalPrimeSubmodules R M)) :=
  quasiSober_of_finite (minimalPrimeSubmodules R M)

/-- In a top semimodule over a commutative semiring, the prime subsemimodule space is
quasi-sober and its closed subsets are precisely the Zariski loci
`vLocus (primeSubmodules R M) N`. -/
theorem quasiSober_prime_of_isTopSemimodule (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module.IsTopSemimodule R M] :
    QuasiSober (SubsemimoduleSpace (primeSubmodules R M)) ∧
      ∀ C : Set (SubsemimoduleSpace (primeSubmodules R M)),
        IsClosed C ↔ ∃ N : Submodule R M, C = vLocus (primeSubmodules R M) N :=
  ⟨quasiSober_primeSubmodules R M, fun _ ↦ isClosed_iff_exists_vLocus_of_isTopSemimodule⟩

/-- In a top semimodule over a commutative semiring, the minimal prime subsemimodule space has at
most two points and is therefore quasi-sober. -/
theorem quasiSober_minimalPrime_of_isTopSemimodule (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.IsTopSemimodule R M] :
    QuasiSober (SubsemimoduleSpace (minimalPrimeSubmodules R M)) := by
  have hfin : Finite (SubsemimoduleSpace (minimalPrimeSubmodules R M)) := by
    by_cases hsub : Subsingleton (SubsemimoduleSpace (minimalPrimeSubmodules R M))
    · exact Finite.of_subsingleton
    · obtain ⟨L₁, L₂, hne⟩ := (not_subsingleton_iff_nontrivial.mp hsub).exists_pair_ne
      refine Set.finite_univ_iff.mp
        (((Set.finite_singleton L₂).insert L₁).subset fun L₃ _ ↦ ?_)
      have h₁ := mem_minimalPrimeSubmodules_iff.mp L₁.mem
      have h₂ := mem_minimalPrimeSubmodules_iff.mp L₂.mem
      have h₃ := mem_minimalPrimeSubmodules_iff.mp L₃.mem
      have htri := Module.IsTopSemimodule.atMostTwo_isAtom_isPrime
        h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2
      rcases htri with h12 | h31 | h32
      · exact False.elim (hne (SubsemimoduleSpace.ext h12))
      · exact Set.mem_insert_iff.mpr (Or.inl (SubsemimoduleSpace.ext h31))
      · exact Set.mem_insert_iff.mpr (Or.inr (SubsemimoduleSpace.ext h32))
  exact quasiSober_minimalPrimeSubmodules_of_finite R M

/-- In a top semimodule over a commutative semiring, the minimal prime subsemimodule space is
quasi-sober and its closed subsets are precisely the Zariski loci
`vLocus (minimalPrimeSubmodules R M) N`. -/
theorem quasiSober_minimalPrime_zariski_of_isTopSemimodule (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.IsTopSemimodule R M] :
    QuasiSober (SubsemimoduleSpace (minimalPrimeSubmodules R M)) ∧
      ∀ C : Set (SubsemimoduleSpace (minimalPrimeSubmodules R M)),
        IsClosed C ↔ ∃ N : Submodule R M, C = vLocus (minimalPrimeSubmodules R M) N :=
  ⟨quasiSober_minimalPrime_of_isTopSemimodule R M,
    fun _ ↦ isClosed_iff_exists_vLocus_minimalPrime_of_isTopSemimodule⟩

end CommSemiring

end Sobriety

/-! ### Strong disconnectedness and connectedness -/

section Connectedness

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- In a compact space `X`, if a closed basis `ℬ` is closed under binary intersections, then `X`
fails to be connected if and only if `ℬ` strongly disconnects `X`. -/
theorem not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis {X : Type*}
    [TopologicalSpace X] [Nonempty X] [CompactSpace X] {ℬ : Set (Set X)}
    (hclosed : ∀ B ∈ ℬ, IsClosed B)
    (hbasis : ∀ C : Set X, IsClosed C → C = ⋂₀ {B ∈ ℬ | C ⊆ B})
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) :
    ¬ ConnectedSpace X ↔ TopologicalSpace.StronglyDisconnectedBy ℬ :=
  TopologicalSpace.not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis
    hclosed hbasis hinter

/-- The generated closed basis of `subsemimoduleClosedSubbasis D` is closed under binary
intersections. -/
theorem inter_mem_closedBasisOfSubbasis_subsemimodule (D : Set (Submodule R M)) :
    ∀ A ∈ TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D),
      ∀ B ∈ TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D),
        A ∩ B ∈ TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D) := by
  intro A hA B hB
  refine TopologicalSpace.inter_mem_closedBasisOfSubbasis_of_mem_inter ?_ hA hB
  intro S₁ hS₁ S₂ hS₂
  obtain ⟨N₁, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS₁
  obtain ⟨N₂, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS₂
  exact mem_subsemimoduleClosedSubbasis_iff.mpr ⟨N₁ ⊔ N₂, vLocus_sup D N₁ N₂⟩

/-- In a compact subsemimodule space, `SubsemimoduleSpace D` fails to be preconnected if and
only if the generated closed basis strongly disconnects it. -/
theorem not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasis (D : Set (Submodule R M))
    [CompactSpace (SubsemimoduleSpace D)] :
    ¬ PreconnectedSpace (SubsemimoduleSpace D) ↔
      TopologicalSpace.StronglyDisconnectedBy
        (TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D)) := by
  refine TopologicalSpace.not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis
    (topology_eq_closedSubbasisTopology D) fun S₁ hS₁ S₂ hS₂ ↦ ?_
  obtain ⟨N₁, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS₁
  obtain ⟨N₂, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS₂
  exact TopologicalSpace.mem_closedBasisOfSubbasis_of_mem
    (mem_subsemimoduleClosedSubbasis_iff.mpr ⟨N₁ ⊔ N₂, vLocus_sup D N₁ N₂⟩)

/-- In a nonempty compact subsemimodule space, `SubsemimoduleSpace D` is disconnected if and only
if the generated closed basis strongly disconnects it. -/
theorem not_connectedSpace_iff_stronglyDisconnectedBy_closedBasis (D : Set (Submodule R M))
    [Nonempty (SubsemimoduleSpace D)] [CompactSpace (SubsemimoduleSpace D)] :
    ¬ ConnectedSpace (SubsemimoduleSpace D) ↔
      TopologicalSpace.StronglyDisconnectedBy
        (TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D)) := by
  rw [connectedSpace_iff, not_and_or,
    not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasis]
  have hne : ¬ IsEmpty (SubsemimoduleSpace D) := not_isEmpty_iff.mpr inferInstance
  simp only [not_nonempty_iff, hne, or_false]

/-- If the zero subsemimodule `⊥` belongs to `D`, then `SubsemimoduleSpace D` is an irreducible
topological space. -/
theorem irreducibleSpace_of_bot_mem {D : Set (Submodule R M)} (hbot : (⊥ : Submodule R M) ∈ D) :
    IrreducibleSpace (SubsemimoduleSpace D) :=
  { toNonempty := ⟨⟨⊥, hbot⟩⟩
    isPreirreducible_univ := by
      rw [← vLocus_bot D]
      exact (isIrreducible_vLocus_of_mem hbot).isPreirreducible }

/-- If the zero subsemimodule `⊥` belongs to `D`, then `SubsemimoduleSpace D` is connected. -/
theorem connectedSpace_of_bot_mem {D : Set (Submodule R M)} (hbot : (⊥ : Submodule R M) ∈ D) :
    ConnectedSpace (SubsemimoduleSpace D) :=
  have : IrreducibleSpace (SubsemimoduleSpace D) := irreducibleSpace_of_bot_mem hbot
  inferInstance

/-- For a nontrivial semimodule `M`, the proper subsemimodule space is connected. -/
theorem connectedSpace_properSubmodules [Nontrivial M] :
    ConnectedSpace (SubsemimoduleSpace (properSubmodules R M)) :=
  connectedSpace_of_bot_mem (mem_properSubmodules_iff.mpr bot_ne_top)

/-- For a nontrivial semimodule `M`, the finitely generated subsemimodule space is connected. -/
theorem connectedSpace_fgSubmodules [Nontrivial M] :
    ConnectedSpace (SubsemimoduleSpace (fgSubmodules R M)) :=
  connectedSpace_of_bot_mem (mem_fgSubmodules_iff.mpr ⟨bot_ne_top, Submodule.fg_bot⟩)

/-- For a nontrivial semimodule `M`, the cyclic subsemimodule space is connected. -/
theorem connectedSpace_cyclicSubmodules [Nontrivial M] :
    ConnectedSpace (SubsemimoduleSpace (cyclicSubmodules R M)) :=
  connectedSpace_of_bot_mem
    (mem_cyclicSubmodules_iff.mpr ⟨bot_ne_top, 0, Submodule.span_zero_singleton R⟩)

/-- For any semimodule `M`, the proper subsemimodule space is preconnected. -/
theorem preconnectedSpace_properSubmodules :
    PreconnectedSpace (SubsemimoduleSpace (properSubmodules R M)) := by
  by_cases hsub : Subsingleton M
  · have hemp : IsEmpty (SubsemimoduleSpace (properSubmodules R M)) :=
      ⟨fun L ↦ ne_top_of_mem_properSubmodules L.mem (Subsingleton.elim L.toSubmodule ⊤)⟩
    have hss : Subsingleton (SubsemimoduleSpace (properSubmodules R M)) := inferInstance
    exact inferInstance
  · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    exact connectedSpace_properSubmodules.toPreconnectedSpace

/-- For any semimodule `M`, the finitely generated subsemimodule space is preconnected. -/
theorem preconnectedSpace_fgSubmodules :
    PreconnectedSpace (SubsemimoduleSpace (fgSubmodules R M)) := by
  by_cases hsub : Subsingleton M
  · have hemp : IsEmpty (SubsemimoduleSpace (fgSubmodules R M)) :=
      ⟨fun L ↦ ne_top_of_mem_fgSubmodules L.mem (Subsingleton.elim L.toSubmodule ⊤)⟩
    have hss : Subsingleton (SubsemimoduleSpace (fgSubmodules R M)) := inferInstance
    exact inferInstance
  · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    exact connectedSpace_fgSubmodules.toPreconnectedSpace

/-- For any semimodule `M`, the cyclic subsemimodule space is preconnected. -/
theorem preconnectedSpace_cyclicSubmodules :
    PreconnectedSpace (SubsemimoduleSpace (cyclicSubmodules R M)) := by
  by_cases hsub : Subsingleton M
  · have hemp : IsEmpty (SubsemimoduleSpace (cyclicSubmodules R M)) :=
      ⟨fun L ↦ ne_top_of_mem_cyclicSubmodules L.mem (Subsingleton.elim L.toSubmodule ⊤)⟩
    have hss : Subsingleton (SubsemimoduleSpace (cyclicSubmodules R M)) := inferInstance
    exact inferInstance
  · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    exact connectedSpace_cyclicSubmodules.toPreconnectedSpace

/-- Concrete disconnectedness and strong-disconnectedness witness: for `M = ZMod 2 × ZMod 3` over
`ℤ` and `D = primeSubmodules ℤ (ZMod 2 × ZMod 3)`, the space `SubsemimoduleSpace D` is nonempty and
compact, fails to be connected, and is strongly disconnected by the generated closed basis. -/
theorem stronglyDisconnectedBy_primeSubmodules_zmod_two_prod_three :
    Nonempty (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 2 × ZMod 3))) ∧
      CompactSpace (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 2 × ZMod 3))) ∧
      ¬ ConnectedSpace (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 2 × ZMod 3))) ∧
      TopologicalSpace.StronglyDisconnectedBy
        (TopologicalSpace.closedBasisOfSubbasis
          (subsemimoduleClosedSubbasis (primeSubmodules ℤ (ZMod 2 × ZMod 3)))) := by
  let D := primeSubmodules ℤ (ZMod 2 × ZMod 3)
  let P₁ : Submodule ℤ (ZMod 2 × ZMod 3) := (⊥ : Submodule ℤ (ZMod 2)).prod ⊤
  let P₂ : Submodule ℤ (ZMod 2 × ZMod 3) := (⊤ : Submodule ℤ (ZMod 2)).prod ⊥
  have hP₁ : P₁ ∈ D :=
    mem_primeSubmodules_iff.mpr ((Module.zmod_two_prod_three_isPrime_iff P₁).mpr (Or.inl rfl))
  have hP₂ : P₂ ∈ D :=
    mem_primeSubmodules_iff.mpr ((Module.zmod_two_prod_three_isPrime_iff P₂).mpr (Or.inr rfl))
  let x₁ : SubsemimoduleSpace D := ⟨P₁, hP₁⟩
  let x₂ : SubsemimoduleSpace D := ⟨P₂, hP₂⟩
  have hne : Nonempty (SubsemimoduleSpace D) := ⟨x₁⟩
  let _ : Nonempty (SubsemimoduleSpace D) := hne
  let _ : Finite (SubsemimoduleSpace D) :=
    Finite.of_injective
      (fun L : SubsemimoduleSpace D ↦ (L.toSubmodule : Set (ZMod 2 × ZMod 3)))
      (SetLike.coe_injective.comp SubsemimoduleSpace.toSubmodule_injective)
  have hcomp : CompactSpace (SubsemimoduleSpace D) := inferInstance
  have h10_P₂ : ((1 : ZMod 2), (0 : ZMod 3)) ∈ P₂ :=
    ⟨trivial, (Submodule.mem_bot ℤ).mpr rfl⟩
  have h01_P₁ : ((0 : ZMod 2), (1 : ZMod 3)) ∈ P₁ :=
    ⟨(Submodule.mem_bot ℤ).mpr rfl, trivial⟩
  have hnot_le₁₂ : ¬ P₁ ≤ P₂ := fun h ↦
    (by decide : (1 : ZMod 3) ≠ 0) ((Submodule.mem_bot ℤ).mp (h h01_P₁).2)
  have hnot_le₂₁ : ¬ P₂ ≤ P₁ := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) ((Submodule.mem_bot ℤ).mp (h h10_P₂).1)
  have hsdisc : TopologicalSpace.StronglyDisconnectedBy
      (TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D)) := by
    rw [TopologicalSpace.stronglyDisconnectedBy_iff]
    refine ⟨vLocus D P₁,
      TopologicalSpace.mem_closedBasisOfSubbasis_of_mem
        (mem_subsemimoduleClosedSubbasis_iff.mpr ⟨P₁, rfl⟩),
      vLocus D P₂,
      TopologicalSpace.mem_closedBasisOfSubbasis_of_mem
        (mem_subsemimoduleClosedSubbasis_iff.mpr ⟨P₂, rfl⟩),
      ⟨x₁, mem_vLocus_iff.mpr le_rfl⟩,
      ⟨x₂, mem_vLocus_iff.mpr le_rfl⟩,
      Set.eq_univ_of_forall fun L ↦ ?_,
      Set.disjoint_left.mpr fun L hL₁ hL₂ ↦ ?_⟩
    · rcases (Module.zmod_two_prod_three_isPrime_iff L.toSubmodule).mp
        (mem_primeSubmodules_iff.mp L.mem) with h | h
      · exact Or.inl (mem_vLocus_iff.mpr h.symm.le)
      · exact Or.inr (mem_vLocus_iff.mpr h.symm.le)
    · rcases (Module.zmod_two_prod_three_isPrime_iff L.toSubmodule).mp
        (mem_primeSubmodules_iff.mp L.mem) with h | h
      · exact hnot_le₂₁ ((mem_vLocus_iff.mp hL₂).trans h.le)
      · exact hnot_le₁₂ ((mem_vLocus_iff.mp hL₁).trans h.le)
  exact ⟨hne, hcomp, (not_connectedSpace_iff_stronglyDisconnectedBy_closedBasis D).mpr hsdisc,
    hsdisc⟩

end Connectedness

end Papers.arxiv_2303_00267
