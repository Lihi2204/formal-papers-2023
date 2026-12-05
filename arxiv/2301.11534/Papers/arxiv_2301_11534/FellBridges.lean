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

/-!
# Fell Bridge Lemmas and Complement Operations

Section 3 complement lemmas, Fell bridge lemmas (`isKFDeltaCover_iff_dense` and
`isPiFNetwork_iff_isOpenCover`), and general Fell erratum counterexample
(`not_unrestricted_kFDeltaCover_of_compact_superset`) from Javier Casas-de la Rosa,
"Variations of star selection principles on Hyperspaces" (`arXiv:2301.11534v1`), in
`namespace Papers.arxiv_2301_11534`.

## Main declarations

- `Papers.arxiv_2301_11534.fellSubToCompl_subset_complFamily`
- `Papers.arxiv_2301_11534.fellComplSub_fellSubToCompl`
- `Papers.arxiv_2301_11534.fellSubToCompl_fellComplSub`
- `Papers.arxiv_2301_11534.not_unrestricted_kFDeltaCover_of_compact_superset`
- `Papers.arxiv_2301_11534.isKFDeltaCover_iff_dense`
- `Papers.arxiv_2301_11534.isPiFNetwork_iff_isOpenCover`
-/

public section

namespace Papers.arxiv_2301_11534

open Function Set Topology TopologicalSpace TopologicalSpace.NonemptyCloseds

/-! ### Complement operations and general `k_F(Δ)`-cover erratum counterexample -/

section FellComplements

variable {X : Type*} [TopologicalSpace X]

/-- `fellSubToCompl 𝒟` is always contained in `complFamily Δ`. -/
theorem fellSubToCompl_subset_complFamily {Δ : Set (NonemptyCloseds X)}
    (𝒟 : Set (FellSubspace Δ)) :
    fellSubToCompl 𝒟 ⊆ complFamily Δ := by
  intro U hU
  obtain ⟨A, -, rfl⟩ := mem_fellSubToCompl_iff.mp hU
  exact mem_complFamily_iff.mpr ⟨A.val, A.property, rfl⟩

/-- Applying `fellComplSub` to `fellSubToCompl 𝒟` recovers `𝒟`. -/
@[simp, grind =]
theorem fellComplSub_fellSubToCompl {Δ : Set (NonemptyCloseds X)} (𝒟 : Set (FellSubspace Δ)) :
    fellComplSub Δ (fellSubToCompl 𝒟) = 𝒟 := by
  ext A
  simp only [mem_fellComplSub_iff, mem_fellSubToCompl_iff]
  constructor
  · rintro ⟨B, hB, hEq⟩
    have hAB : B = A := FellSubspace.ext (SetLike.coe_injective (compl_injective hEq))
    exact hAB ▸ hB
  · intro hA
    exact ⟨A, hA, rfl⟩

/-- Applying `fellSubToCompl` to `fellComplSub Δ 𝒰` recovers `𝒰` when
`𝒰 ⊆ complFamily Δ`. -/
theorem fellSubToCompl_fellComplSub {Δ : Set (NonemptyCloseds X)} {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ⊆ complFamily Δ) :
    fellSubToCompl (fellComplSub Δ 𝒰) = 𝒰 := by
  ext U
  simp only [mem_fellSubToCompl_iff, mem_fellComplSub_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact hA
  · intro hU
    obtain ⟨A, hAΔ, rfl⟩ := mem_complFamily_iff.mp (h𝒰 hU)
    exact ⟨⟨A, hAΔ⟩, hU, rfl⟩

/-- Erratum counterexample: if the definition of $k_F(\Delta)$-cover omitted the
compatibility condition $V_i \cap K^c \neq \emptyset$, then choosing any compact $K$ and
open $V_1 \subseteq K$ (such as $K = \emptyset$, $V_1 = \emptyset$) makes the condition
unsatisfiable for every family $\mathcal{U}$ on every topological space $X$. -/
theorem not_unrestricted_kFDeltaCover_of_compact_superset (𝒰 : Set (Set X)) :
    ¬ (∀ (K : Set X), IsCompact K → ∀ (n : ℕ) (V : Fin (n + 1) → Set X),
        (∀ i, IsOpen (V i)) → ∃ U ∈ 𝒰, ∃ F : Set X,
          F.Finite ∧ (∀ i, (F ∩ V i).Nonempty) ∧ K ⊆ U ∧ Disjoint F U) := by
  intro h
  obtain ⟨U, -, F, -, hhit, -, -⟩ :=
    h ∅ isCompact_empty 0 (fun _ ↦ ∅) (fun _ ↦ isOpen_empty)
  obtain ⟨x, -, hx⟩ := hhit 0
  exact hx

end FellComplements

/-! ### Bridge lemmas between `X` and `(Δ, F)` -/

section FellBridges

variable {X : Type*} [TopologicalSpace X]

private lemma mem_fellBasicOpen_iff_exists_finite {Δ : Set (NonemptyCloseds X)}
    {t : FellTuple X} {A : FellSubspace Δ} :
    A ∈ FellSubspace.basicOpen t.compact t.sets ↔
      ∃ F : Set X, F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧
        t.compact ⊆ (A : Set X)ᶜ ∧ Disjoint F (A : Set X)ᶜ := by
  rw [FellSubspace.mem_basicOpen_iff]
  constructor
  · rintro ⟨hhit, hsub⟩
    choose x hxA hxV using hhit
    refine ⟨Set.range x, finite_range x, fun i ↦ ⟨x i, mem_range_self i, hxV i⟩,
      subset_compl_comm.mp hsub, ?_⟩
    rw [disjoint_compl_right_iff_subset]
    rintro _ ⟨i, rfl⟩
    exact hxA i
  · rintro ⟨F, -, hhit, hsub, hdisj⟩
    have hFA : F ⊆ (A : Set X) := disjoint_compl_right_iff_subset.mp hdisj
    exact ⟨fun i ↦ (hhit i).mono (inter_subset_inter_left (t.sets i) hFA),
      subset_compl_comm.mp hsub⟩

/-- For any $T_1$ space $X$, any subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, and any $\mathcal{U} \subseteq \Delta^c$, $\mathcal{U}$ is a
$k_F(\Delta)$-cover of $X$ if and only if $\mathcal{U}^c$ is a dense subset of
$(\Delta, \mathbf{F})$. -/
theorem isKFDeltaCover_iff_dense [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ⊆ complFamily Δ) :
    IsKFDeltaCover Δ 𝒰 ↔ Dense (fellComplSub Δ 𝒰) := by
  rw [isKFDeltaCover_iff, FellSubspace.isTopologicalBasis_basicOpen.dense_iff]
  constructor
  · rintro ⟨-, hcov⟩ B hB _
    obtain ⟨K, n, V, hK, hVo, hVK, rfl⟩ := FellSubspace.mem_basicOpenBasis_iff.mp hB
    let t : FellTuple X := ⟨K, hK, n, V, hVo, hVK⟩
    obtain ⟨U, hU𝒰, F, hFfin, hFhit, hFsub, hFdisj⟩ := hcov t
    obtain ⟨A, hAΔ, rfl⟩ := mem_complFamily_iff.mp (h𝒰 hU𝒰)
    refine ⟨⟨A, hAΔ⟩, ?_, mem_fellComplSub_iff.mpr hU𝒰⟩
    exact mem_fellBasicOpen_iff_exists_finite.mpr ⟨F, hFfin, hFhit, hFsub, hFdisj⟩
  · intro hdense
    refine ⟨h𝒰, fun t ↦ ?_⟩
    choose x hxV hxK using t.hit_compl_nonempty
    let A₀ : NonemptyCloseds X := ofFinite (finite_range x) ⟨x 0, mem_range_self 0⟩
    have hA₀Δ : A₀ ∈ Δ := hfin (finite_range x)
    have hBne : (FellSubspace.basicOpen (Δ := Δ) t.compact t.sets).Nonempty := by
      refine ⟨⟨A₀, hA₀Δ⟩, FellSubspace.mem_basicOpen_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
      · exact ⟨x i, mem_range_self i, hxV i⟩
      · rintro _ ⟨i, rfl⟩
        exact hxK i
    have hBmem : FellSubspace.basicOpen (Δ := Δ) t.compact t.sets ∈
        FellSubspace.basicOpenBasis Δ :=
      ⟨t.compact, t.len, t.sets, t.isCompact, t.isOpen, t.hit_compl_nonempty, rfl⟩
    obtain ⟨A, hAt, hA𝒰⟩ := hdense _ hBmem hBne
    obtain ⟨F, hFfin, hFhit, hFsub, hFdisj⟩ := mem_fellBasicOpen_iff_exists_finite.mp hAt
    exact ⟨(A : Set X)ᶜ, mem_fellComplSub_iff.mp hA𝒰, F, hFfin, hFhit, hFsub, hFdisj⟩

/-- For any topological space $X$, any subfamily $\Delta \subseteq \mathrm{CL}(X)$, and any
family $\xi$ of non-degenerate Fell tuples, $\xi$ is a $\pi_F(\Delta)$-network of $X$ if
and only if $\{\mathcal{F}(K; V_1, \dots, V_n) \cap \Delta :
(K; V_1, \dots, V_n) \in \xi\}$ is an open cover of $(\Delta, \mathbf{F})$. -/
theorem isPiFNetwork_iff_isOpenCover {Δ : Set (NonemptyCloseds X)}
    {ξ : Set (FellTuple X)} :
    IsPiFNetwork Δ ξ ↔
      IsOpenCover
        ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' ξ) := by
  rw [isPiFNetwork_iff, isOpenCover_iff]
  constructor
  · intro hξ
    refine ⟨?_, eq_univ_iff_forall.mpr fun A ↦ ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      exact FellSubspace.isOpen_basicOpen t.isCompact t.isOpen
    · obtain ⟨t, htξ, F, hFfin, hFhit, hFsub, hFdisj⟩ :=
        hξ (A : Set X)ᶜ (mem_complFamily_iff.mpr ⟨A.val, A.property, rfl⟩)
      exact mem_sUnion.mpr ⟨FellSubspace.basicOpen t.compact t.sets, ⟨t, htξ, rfl⟩,
        mem_fellBasicOpen_iff_exists_finite.mpr ⟨F, hFfin, hFhit, hFsub, hFdisj⟩⟩
  · rintro ⟨-, hcov⟩ U hU
    obtain ⟨A, hAΔ, rfl⟩ := mem_complFamily_iff.mp hU
    have hmem : (⟨A, hAΔ⟩ : FellSubspace Δ) ∈
        ⋃₀ ((fun t : FellTuple X ↦
          FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' ξ) :=
      hcov.symm ▸ mem_univ _
    obtain ⟨_, ⟨t, htξ, rfl⟩, hAt⟩ := mem_sUnion.mp hmem
    obtain ⟨F, hFfin, hFhit, hFsub, hFdisj⟩ := mem_fellBasicOpen_iff_exists_finite.mp hAt
    exact ⟨t, htξ, F, hFfin, hFhit, hFsub, hFdisj⟩

end FellBridges

end Papers.arxiv_2301_11534
