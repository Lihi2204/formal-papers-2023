module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v2), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2312_08328.Defs
public import Papers.arxiv_2312_08328.RetractClosed

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Locally Hausdorff Spaces ($\mathrm{lH}$)

This module formalizes the mathematical content on locally Hausdorff ($\mathrm{lH}$) topological
spaces from Steven Clontz, *Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v2`), proved under
standard Lean axioms:

1. Open-neighborhood and general-neighborhood characterizations of `IsLocallyHausdorff` (P84),
   together with direct proofs of $T_2 \Rightarrow \mathrm{lH} \Rightarrow T_1$.
2. Uncountable cocountable spaces (`CocountableSpace α` and `SpaceS17`): every nonempty open
   subspace is homeomorphic to the whole space and hence non-$T_2$, so `CocountableSpace α` and
   `SpaceS17` fail to be locally Hausdorff.
3. Alexandroff one-point compactifications of nowhere locally compact spaces and `SpaceS29`
   (`OnePoint ℚ`): no neighborhood of $\infty$ is Hausdorff, so `SpaceS29` is $\mathrm{KC}$,
   $\mathrm{RC}$, and $T_1$, yet neither semi-Hausdorff nor locally Hausdorff.
4. Counterexample `SpaceS185` ($\omega^2 \cup \{\infty_x, \infty_y\}$ with row/column
   neighborhoods): local metrizability via Urysohn's metrization theorem on a countable clopen
   basis of $\{\infty_x\}^c$ and $\{\infty_y\}^c$, yielding `IsLocallyHausdorff SpaceS185`.
5. Point-doubling spaces (`DoublePoint X x₀` and `SpaceS37`): doubling any point of a $T_2$ space
   produces a locally Hausdorff space covered by two open copies of $X$.
6. Sequential tail cones (`SeqCone X` and `SpaceS186`): when $X$ is non-$T_2$, no neighborhood of
   $\infty$ in `SeqCone X` is $T_2$ (so `SeqCone X` is not locally Hausdorff), whereas when $X$ is
   semi-Hausdorff (`IsSemiHausdorffSpace`), `SeqCone X` remains semi-Hausdorff via regular open
   slices and clopen tail neighborhoods.

## Main declarations

- `Papers.arxiv_2312_08328.isLocallyHausdorff_iff_open_nhds`,
  `Papers.arxiv_2312_08328.isLocallyHausdorff_iff_nhds`.
- `Papers.arxiv_2312_08328.isLocallyHausdorff_of_t2Space`,
  `Papers.arxiv_2312_08328.t1Space_of_isLocallyHausdorff`,
  `Papers.arxiv_2312_08328.t2Space_imp_isLocallyHausdorff_and_isLocallyHausdorff_imp_t1Space`.
- `Papers.arxiv_2312_08328.CocountableSpace.homeomorph_of_isOpen_nonempty`,
  `Papers.arxiv_2312_08328.CocountableSpace.not_isLocallyHausdorff`,
  `Papers.arxiv_2312_08328.SpaceS17.not_isLocallyHausdorff`.
- `Papers.arxiv_2312_08328.SpaceS29.not_t2Space_nhds_infty`,
  `Papers.arxiv_2312_08328.SpaceS29.not_isLocallyHausdorff`,
  `Papers.arxiv_2312_08328.SpaceS29.kc_rc_t1_and_not_isLocallyHausdorff`.
- `Papers.arxiv_2312_08328.SpaceS185.locally_metrizable`,
  `Papers.arxiv_2312_08328.SpaceS185.instIsLocallyHausdorff`.
- `Papers.arxiv_2312_08328.DoublePoint.instIsLocallyHausdorff`,
  `Papers.arxiv_2312_08328.SpaceS37.isLocallyHausdorff`.
- `Papers.arxiv_2312_08328.SeqCone.not_isLocallyHausdorff`,
  `Papers.arxiv_2312_08328.SeqCone.instIsSemiHausdorffSpace`,
  `Papers.arxiv_2312_08328.SpaceS186.isSemiHausdorff_and_not_isLocallyHausdorff`.

## Source correspondence

- `content.tex:808-811` (P84): `isLocallyHausdorff_iff_open_nhds`, `isLocallyHausdorff_iff_nhds`.
- `content.tex:813-822`: `isLocallyHausdorff_of_t2Space`, `t1Space_of_isLocallyHausdorff`,
  `t2Space_imp_isLocallyHausdorff_and_isLocallyHausdorff_imp_t1Space`.
- `content.tex:827-832` (S17): `CocountableSpace.homeomorph_of_isOpen_nonempty`,
  `CocountableSpace.not_t2Space_of_isOpen_nonempty`, `CocountableSpace.not_isLocallyHausdorff`,
  `SpaceS17.not_isLocallyHausdorff`, `SpaceS17.k1Hausdorff_not_rc_not_sH_not_lH`.
- `content.tex:834-838` (S29): `OnePoint.not_t2Space_nhds_infty_of_isNowhereLocallyCompactSpace`,
  `SpaceS29.not_t2Space_nhds_infty`, `SpaceS29.not_isLocallyHausdorff`,
  `SpaceS29.kc_rc_t1_and_not_isLocallyHausdorff`.
- `content.tex:840-847` (S185): `SpaceS185.locally_metrizable`,
  `SpaceS185.instIsLocallyHausdorff`.
- `content.tex:849-852` (S37): `DoublePoint.instIsLocallyHausdorff`,
  `SpaceS37.isLocallyHausdorff`.
- `content.tex:860-884` (S186): `SeqCone.not_isLocallyHausdorff`,
  `SeqCone.instIsSemiHausdorffSpace`, `SpaceS186.not_isLocallyHausdorff`,
  `SpaceS186.isSemiHausdorffSpace`, `SpaceS186.isSemiHausdorff_and_not_isLocallyHausdorff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open Cardinal Filter Set TopologicalSpace Topology
open scoped OnePoint

/-! ### 1. Locally Hausdorff Spaces and $T_2 \Rightarrow \mathrm{lH} \Rightarrow T_1$ -/

/-- Open-neighborhood characterization of locally Hausdorff spaces (`IsLocallyHausdorff`): every
point belongs to an open Hausdorff subspace. -/
theorem isLocallyHausdorff_iff_open_nhds (X : Type*) [TopologicalSpace X] :
    IsLocallyHausdorff X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ T2Space U :=
  isLocallyHausdorff_iff X

/-- General-neighborhood characterization of locally Hausdorff spaces (`IsLocallyHausdorff`):
every point has a (not necessarily open) Hausdorff neighborhood $N \in \mathcal{N}(x)$. -/
theorem isLocallyHausdorff_iff_nhds (X : Type*) [TopologicalSpace X] :
    IsLocallyHausdorff X ↔ ∀ x : X, ∃ N ∈ 𝓝 x, T2Space N := by
  rw [isLocallyHausdorff_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hUo, hxU, hT2⟩ := h x
    exact ⟨U, hUo.mem_nhds hxU, hT2⟩
  · obtain ⟨N, hN, _⟩ := h x
    obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
    exact ⟨U, hUo, hxU, (Topology.IsEmbedding.inclusion hUN).t2Space⟩

/-- Every Hausdorff ($T_2$) space is locally Hausdorff ($\mathrm{lH}$). -/
theorem isLocallyHausdorff_of_t2Space {X : Type*} [TopologicalSpace X] [T2Space X] :
    IsLocallyHausdorff X where
  exists_isOpen_t2Space _ := ⟨Set.univ, isOpen_univ, trivial, inferInstance⟩

/-- Every locally Hausdorff ($\mathrm{lH}$) space is $T_1$: given $x \neq y$ and an open $T_2$
neighborhood $U$ of $x$, either $y \notin U$ or $T_2$ separation inside $U$ yields an open subset
$V \subseteq U$ containing $x$ and missing $y$. -/
theorem t1Space_of_isLocallyHausdorff {X : Type*} [TopologicalSpace X] [IsLocallyHausdorff X] :
    T1Space X := by
  rw [t1Space_iff_exists_open]
  intro x y hxy
  obtain ⟨U, hUo, hxU, hUT2⟩ := IsLocallyHausdorff.exists_isOpen_t2Space x
  by_cases hyU : y ∈ U
  · have hne : (⟨x, hxU⟩ : U) ≠ ⟨y, hyU⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    obtain ⟨V₀, W₀, hV₀o, _, hxV₀, hyW₀, hdisj⟩ := @t2_separation U _ hUT2 _ _ hne
    refine ⟨Subtype.val '' V₀, hUo.isOpenMap_subtype_val V₀ hV₀o, ⟨⟨x, hxU⟩, hxV₀, rfl⟩, ?_⟩
    rintro ⟨u, huV₀, huy⟩
    have hueq : u = ⟨y, hyU⟩ := Subtype.ext huy
    exact Set.disjoint_left.mp hdisj huV₀ (hueq ▸ hyW₀)
  · exact ⟨U, hUo, hxU, hyU⟩

/-- Separation hierarchy $T_2 \Rightarrow \mathrm{lH} \Rightarrow T_1$. -/
theorem t2Space_imp_isLocallyHausdorff_and_isLocallyHausdorff_imp_t1Space
    (X : Type*) [TopologicalSpace X] :
    (T2Space X → IsLocallyHausdorff X) ∧ (IsLocallyHausdorff X → T1Space X) :=
  ⟨fun _ ↦ isLocallyHausdorff_of_t2Space, fun _ ↦ t1Space_of_isLocallyHausdorff⟩

/-! ### 2. Uncountable Cocountable Spaces and Counterexample S17 -/

private lemma cocountable_subspace_isOpen_iff {α : Type*} {U : Set (CocountableSpace α)}
    (hUo : IsOpen U) {W : Set U} :
    IsOpen W ↔ W = ∅ ∨ Wᶜ.Countable := by
  refine ⟨fun hWo ↦ ?_, ?_⟩
  · by_cases hemp : W = ∅
    · exact Or.inl hemp
    · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
      have hVne : V ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u₀.1, hu₀⟩
      exact Or.inr (((CocountableSpace.isOpen_iff.mp hVo).resolve_left hVne).preimage
        Subtype.val_injective)
  · rintro (rfl | hWc)
    · exact isOpen_empty
    · have hV : IsOpen (U \ (Subtype.val '' Wᶜ)) :=
        hUo.sdiff (CocountableSpace.isClosed_iff.mpr (Or.inr (hWc.image Subtype.val)))
      have hpre : Subtype.val ⁻¹' (U \ (Subtype.val '' Wᶜ)) = W := by
        ext u
        refine ⟨fun ⟨_, hnot⟩ ↦ by_contra fun hu ↦ hnot ⟨u, hu, rfl⟩,
          fun hu ↦ ⟨u.2, fun ⟨u', hu', heq⟩ ↦ hu' (Subtype.ext heq ▸ hu)⟩⟩
      exact hpre ▸ hV.preimage continuous_subtype_val

/-- Every nonempty open subset $U$ of an uncountable cocountable space `CocountableSpace α` is
homeomorphic to `CocountableSpace α`. -/
theorem CocountableSpace.homeomorph_of_isOpen_nonempty {α : Type*} [Uncountable α]
    {U : Set (CocountableSpace α)} (hUo : IsOpen U) (hUne : U.Nonempty) :
    Nonempty (U ≃ₜ CocountableSpace α) := by
  classical
  let e₀ : CocountableSpace α ≃ α := WithTopology.equiv α (cocountableTopology α)
  have : Uncountable (CocountableSpace α) := Uncountable.of_equiv α e₀.symm
  have hlt : ℵ₀ < #(CocountableSpace α) := Cardinal.aleph0_lt_mk_iff.mpr inferInstance
  have hUc : Uᶜ.Countable := (CocountableSpace.isOpen_iff.mp hUo).resolve_left hUne.ne_empty
  have hUc_card : #↥Uᶜ ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hUc.to_subtype
  have hsum : #↥U + #↥Uᶜ = #(CocountableSpace α) := Cardinal.mk_sum_compl U
  have hU_inf : ℵ₀ ≤ #↥U := by
    by_contra hfin
    have hle : #↥U + #↥Uᶜ ≤ ℵ₀ :=
      (add_le_add (le_of_not_ge hfin) hUc_card).trans
        (by rw [Cardinal.add_eq_max le_rfl, max_self])
    exact not_lt_of_ge hle (hsum ▸ hlt)
  have hcard : #↥U = #(CocountableSpace α) := by
    rw [Cardinal.add_eq_max hU_inf] at hsum
    rcases le_total #↥U #↥Uᶜ with hle | hge
    · exact False.elim (not_lt_of_ge ((max_eq_right hle ▸ hsum) ▸ hUc_card) hlt)
    · rwa [max_eq_left hge] at hsum
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · refine continuous_def.mpr fun V hVo ↦ (cocountable_subspace_isOpen_iff hUo).mpr ?_
    exact (CocountableSpace.isOpen_iff.mp hVo).imp (by rintro rfl; rfl) (·.preimage e.injective)
  · refine continuous_def.mpr fun W hWo ↦ CocountableSpace.isOpen_iff.mpr ?_
    exact ((cocountable_subspace_isOpen_iff hUo).mp hWo).imp (by rintro rfl; rfl)
      (·.preimage e.symm.injective)

/-- No nonempty open subset of an uncountable cocountable space `CocountableSpace α` is
Hausdorff. -/
theorem CocountableSpace.not_t2Space_of_isOpen_nonempty {α : Type*} [Uncountable α]
    {U : Set (CocountableSpace α)} (hUo : IsOpen U) (hUne : U.Nonempty) : ¬ T2Space U := by
  intro _
  obtain ⟨e⟩ := CocountableSpace.homeomorph_of_isOpen_nonempty hUo hUne
  exact not_t2Space_withTopology_cocountableTopology α e.symm.isEmbedding.t2Space

/-- The cocountable topology on an uncountable type $\alpha$ is not locally Hausdorff. -/
theorem CocountableSpace.not_isLocallyHausdorff (α : Type*) [Uncountable α] :
    ¬ IsLocallyHausdorff (CocountableSpace α) := by
  intro _
  obtain ⟨a₀⟩ : Nonempty α := inferInstance
  let x₀ : CocountableSpace α := (WithTopology.equiv α (cocountableTopology α)).symm a₀
  obtain ⟨U, hUo, hx₀U, hUT2⟩ := IsLocallyHausdorff.exists_isOpen_t2Space x₀
  exact CocountableSpace.not_t2Space_of_isOpen_nonempty hUo ⟨x₀, hx₀U⟩ hUT2

/-- Counterexample S17 (`CocountableSpace ℝ`) is not locally Hausdorff. -/
theorem SpaceS17.not_isLocallyHausdorff : ¬ IsLocallyHausdorff SpaceS17 :=
  CocountableSpace.not_isLocallyHausdorff ℝ

/-- Counterexample S17 (`CocountableSpace ℝ`) is $k_1$-Hausdorff, yet fails to be $\mathrm{RC}$,
semi-Hausdorff, or locally Hausdorff. -/
theorem SpaceS17.k1Hausdorff_not_rc_not_sH_not_lH :
    K1HausdorffSpace SpaceS17 ∧ ¬ IsRCSpace SpaceS17 ∧ ¬ IsSemiHausdorffSpace SpaceS17 ∧
      ¬ IsLocallyHausdorff SpaceS17 := by
  have : PreirreducibleSpace SpaceS17 :=
    (isHyperconnectedSpace_iff_preirreducibleSpace SpaceS17).mp inferInstance
  have : Nontrivial SpaceS17 := (WithTopology.equiv ℝ (cocountableTopology ℝ)).nontrivial
  exact ⟨inferInstance, SpaceS17.not_isRCSpace, PreirreducibleSpace.not_isSemiHausdorffSpace,
    SpaceS17.not_isLocallyHausdorff⟩

/-! ### 3. One-Point Compactification of the Rationals (Counterexample S29) -/

/-- In the Alexandroff one-point compactification `OnePoint X` of a nonempty nowhere locally
compact space $X$, no neighborhood of $\infty$ is Hausdorff. -/
theorem OnePoint.not_t2Space_nhds_infty_of_isNowhereLocallyCompactSpace {X : Type*}
    [TopologicalSpace X] [Nonempty X] [IsNowhereLocallyCompactSpace X]
    {N : Set (OnePoint X)} (hN : N ∈ 𝓝 (∞ : OnePoint X)) : ¬ T2Space N := by
  intro _
  obtain ⟨U, hUN, hUo, hinfU⟩ := mem_nhds_iff.mp hN
  have hUT2 : T2Space U := (Topology.IsEmbedding.inclusion hUN).t2Space
  let K : Set X := (((↑) : X → OnePoint X) ⁻¹' U)ᶜ
  have hK : IsCompact K := ((OnePoint.isOpen_iff_of_mem hinfU).mp hUo).2
  have hK_ne : K ≠ Set.univ := fun huniv ↦
    IsNowhereLocallyCompactSpace.not_compactSpace (isCompact_univ_iff.mp (huniv ▸ hK))
  obtain ⟨q, hqK⟩ := Set.nonempty_compl.mpr hK_ne
  have hqU : (q : OnePoint X) ∈ U := not_not.mp hqK
  have hne : (⟨(q : OnePoint X), hqU⟩ : U) ≠ ⟨∞, hinfU⟩ :=
    fun h ↦ OnePoint.coe_ne_infty q (congrArg Subtype.val h)
  obtain ⟨V₁₀, V₂₀, hV₁₀o, hV₂₀o, hqV₁₀, hinfV₂₀, hdisj⟩ := @t2_separation U _ hUT2 _ _ hne
  let V₁ : Set (OnePoint X) := Subtype.val '' V₁₀
  let V₂ : Set (OnePoint X) := Subtype.val '' V₂₀
  have hV₁o : IsOpen V₁ := hUo.isOpenMap_subtype_val V₁₀ hV₁₀o
  have hV₂o : IsOpen V₂ := hUo.isOpenMap_subtype_val V₂₀ hV₂₀o
  have hinfV₂ : (∞ : OnePoint X) ∈ V₂ := ⟨⟨∞, hinfU⟩, hinfV₂₀, rfl⟩
  have hK₂ : IsCompact ((((↑) : X → OnePoint X) ⁻¹' V₂)ᶜ) :=
    ((OnePoint.isOpen_iff_of_mem hinfV₂).mp hV₂o).2
  have hW₁_sub : ((↑) : X → OnePoint X) ⁻¹' V₁ ⊆ (((↑) : X → OnePoint X) ⁻¹' V₂)ᶜ := by
    rintro x ⟨u₁, hu₁, hux⟩ ⟨u₂, hu₂, hux'⟩
    have hueq : u₁ = u₂ := Subtype.ext (hux.trans hux'.symm)
    exact Set.disjoint_left.mp hdisj hu₁ (hueq ▸ hu₂)
  have hq_int : q ∈ interior ((((↑) : X → OnePoint X) ⁻¹' V₂)ᶜ) :=
    mem_interior.mpr ⟨((↑) : X → OnePoint X) ⁻¹' V₁, hW₁_sub,
      hV₁o.preimage OnePoint.continuous_coe, ⟨⟨(q : OnePoint X), hqU⟩, hqV₁₀, rfl⟩⟩
  rw [IsNowhereLocallyCompactSpace.interior_eq_empty hK₂] at hq_int
  exact hq_int

/-- In `SpaceS29` (`OnePoint ℚ`), no neighborhood of $\infty$ is Hausdorff. -/
theorem SpaceS29.not_t2Space_nhds_infty {N : Set SpaceS29} (hN : N ∈ 𝓝 (∞ : SpaceS29)) :
    ¬ T2Space N :=
  OnePoint.not_t2Space_nhds_infty_of_isNowhereLocallyCompactSpace hN

/-- Counterexample S29 (`OnePoint ℚ`) is not locally Hausdorff. -/
theorem SpaceS29.not_isLocallyHausdorff : ¬ IsLocallyHausdorff SpaceS29 := fun h ↦
  let ⟨_, hN, hT2⟩ := (isLocallyHausdorff_iff_nhds SpaceS29).mp h ∞
  SpaceS29.not_t2Space_nhds_infty hN hT2

/-- Counterexample S29 (`OnePoint ℚ`) is $\mathrm{KC}$, $\mathrm{RC}$, and $T_1$, yet neither
semi-Hausdorff nor locally Hausdorff. -/
theorem SpaceS29.kc_rc_t1_and_not_isLocallyHausdorff :
    KCSpace SpaceS29 ∧ IsRCSpace SpaceS29 ∧ T1Space SpaceS29 ∧
      ¬ IsSemiHausdorffSpace SpaceS29 ∧ ¬ IsLocallyHausdorff SpaceS29 :=
  ⟨kcSpace_onePoint_of_firstCountableTopology, isRCSpace_onePoint_rat,
    @IsRCSpace.t1Space SpaceS29 _ isRCSpace_onePoint_rat,
    not_isSemiHausdorffSpace_onePoint_rat, SpaceS29.not_isLocallyHausdorff⟩

/-! ### 4. Local Metrizability and Local Hausdorffness of Counterexample S185 -/

private def s185Uy : Set SpaceS185 := ({SpaceS185.inftyX} : Set SpaceS185)ᶜ

private lemma isOpen_s185Uy : IsOpen s185Uy := by
  rw [SpaceS185.isOpen_iff]
  refine ⟨fun hx ↦ False.elim (hx rfl), fun _ ↦ Set.finite_empty.subset ?_⟩
  rintro _ ⟨_, hmem⟩
  exact hmem fun h ↦ by cases h

private lemma isClopen_s185_singleton_grid (c r : ℕ) :
    IsClopen ({SpaceS185.grid c r} : Set SpaceS185) := by
  refine ⟨isOpen_compl_iff.mp (SpaceS185.isOpen_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩),
    SpaceS185.isOpen_singleton_grid c r⟩
  · exact (Set.finite_singleton c).subset fun c' ⟨r', h⟩ ↦ (SpaceS185.grid.inj (not_not.mp h)).1
  · exact (Set.finite_singleton r).subset fun r' ⟨c', h⟩ ↦ (SpaceS185.grid.inj (not_not.mp h)).2

private def s185TailY (N : ℕ) : Set s185Uy :=
  {z : s185Uy | z.1 = SpaceS185.inftyY ∨ ∃ c r : ℕ, N ≤ r ∧ z.1 = SpaceS185.grid c r}

private lemma isClopen_s185TailY (N : ℕ) : IsClopen (s185TailY N) := by
  let V : Set SpaceS185 :=
    {p : SpaceS185 | p = SpaceS185.inftyY ∨ ∃ c r : ℕ, N ≤ r ∧ p = SpaceS185.grid c r}
  have hVo : IsOpen V := by
    rw [SpaceS185.isOpen_iff]
    refine ⟨?_, fun _ ↦ ?_⟩
    · rintro (h | ⟨_, _, _, h⟩) <;> cases h
    · exact (Set.finite_Iio N).subset fun r ⟨c, hnot⟩ ↦
        lt_of_not_ge fun hge ↦ hnot (Or.inr ⟨c, r, hge, rfl⟩)
  refine ⟨isOpen_compl_iff.mp ?_, hVo.preimage continuous_subtype_val⟩
  have hcompl : (s185TailY N)ᶜ = ⋃ (c : ℕ) (r : ℕ) (_ : r < N),
      (Subtype.val ⁻¹' ({SpaceS185.grid c r} : Set SpaceS185) : Set s185Uy) := by
    ext ⟨p, hp⟩
    rcases p with ⟨c, r⟩ | _ | _
    · simp only [s185TailY, Set.mem_compl_iff, Set.mem_ofPred, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_singleton_iff]
      refine ⟨fun hnot ↦ ⟨c, r, lt_of_not_ge fun hge ↦ hnot (Or.inr ⟨c, r, hge, rfl⟩), rfl⟩, ?_⟩
      rintro ⟨c', r', hlt, heq⟩ (h | ⟨c'', r'', hge, heq'⟩)
      · cases h
      · obtain ⟨_, rfl⟩ := SpaceS185.grid.inj heq
        obtain ⟨_, rfl⟩ := SpaceS185.grid.inj heq'
        omega
    · exact False.elim (hp rfl)
    · simp [s185TailY]
  exact hcompl ▸ isOpen_iUnion fun c ↦ isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦
    (SpaceS185.isOpen_singleton_grid c r).preimage continuous_subtype_val

private def s185UyBasis : (ℕ × ℕ) ⊕ ℕ → Set s185Uy
  | Sum.inl (c, r) => Subtype.val ⁻¹' ({SpaceS185.grid c r} : Set SpaceS185)
  | Sum.inr N => s185TailY N

private lemma isClopen_s185UyBasis (i : (ℕ × ℕ) ⊕ ℕ) : IsClopen (s185UyBasis i) := by
  rcases i with ⟨c, r⟩ | N
  · exact (isClopen_s185_singleton_grid c r).preimage continuous_subtype_val
  · exact isClopen_s185TailY N

private lemma isTopologicalBasis_s185UyBasis :
    IsTopologicalBasis (Set.range s185UyBasis) := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨i, rfl⟩; exact (isClopen_s185UyBasis i).isOpen) ?_
  intro ⟨p, hp⟩ W hpW hWo
  obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
  rcases p with ⟨c, r⟩ | _ | _
  · refine ⟨s185UyBasis (Sum.inl (c, r)), ⟨Sum.inl (c, r), rfl⟩, rfl, ?_⟩
    rintro ⟨q, _⟩ (hqeq : q = SpaceS185.grid c r)
    change q ∈ W'
    exact hqeq ▸ hpW
  · exact False.elim (hp rfl)
  · have hfin := (SpaceS185.isOpen_iff.mp hW'o).2 hpW
    let N : ℕ := hfin.toFinset.sup (fun n ↦ n) + 1
    refine ⟨s185UyBasis (Sum.inr N), ⟨Sum.inr N, rfl⟩, Or.inl rfl, ?_⟩
    rintro ⟨q, _⟩ (hqeq | ⟨c, r, hNr, hqeq⟩)
    · have hq' : q = SpaceS185.inftyY := hqeq
      change q ∈ W'
      exact hq' ▸ hpW
    · subst hqeq
      change SpaceS185.grid c r ∈ W'
      by_contra hnot
      exact Nat.not_lt.mpr hNr (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun n ↦ n) (hfin.mem_toFinset.mpr ⟨c, hnot⟩)))

private lemma t2_and_metrizable_s185Uy : T2Space s185Uy ∧ MetrizableSpace s185Uy := by
  have hT2 : T2Space s185Uy := ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne ↦ by
    rcases p₁ with ⟨c, r⟩ | _ | _
    · have hcl := (isClopen_s185_singleton_grid c r).preimage
        (continuous_subtype_val : Continuous (Subtype.val : s185Uy → SpaceS185))
      exact ⟨_, _, hcl.isOpen, hcl.compl.isOpen, rfl, fun h ↦ hne (Subtype.ext h.symm),
        disjoint_compl_right⟩
    · exact False.elim (hp₁ rfl)
    · rcases p₂ with ⟨c, r⟩ | _ | _
      · have hcl := (isClopen_s185_singleton_grid c r).preimage
          (continuous_subtype_val : Continuous (Subtype.val : s185Uy → SpaceS185))
        exact ⟨_, _, hcl.compl.isOpen, hcl.isOpen, by simp, rfl, disjoint_compl_left⟩
      · exact False.elim (hp₂ rfl)
      · exact False.elim (hne rfl)⟩
  have : SecondCountableTopology s185Uy :=
    ⟨⟨Set.range s185UyBasis, Set.countable_range s185UyBasis,
      isTopologicalBasis_s185UyBasis.eq_generateFrom⟩⟩
  have : RegularSpace s185Uy :=
    RegularSpace.of_hasBasis (fun _ ↦ isTopologicalBasis_s185UyBasis.nhds_hasBasis)
      (by rintro _ _ ⟨⟨i, rfl⟩, _⟩; exact (isClopen_s185UyBasis i).isClosed)
  have : T3Space s185Uy := {}
  exact ⟨hT2, inferInstance⟩

private def s185SwapFun : SpaceS185 → SpaceS185
  | SpaceS185.grid c r => SpaceS185.grid r c
  | SpaceS185.inftyX => SpaceS185.inftyY
  | SpaceS185.inftyY => SpaceS185.inftyX

private lemma continuous_s185SwapFun : Continuous s185SwapFun :=
  continuous_def.mpr fun W hW ↦ by
    obtain ⟨hWx, hWy⟩ := SpaceS185.isOpen_iff.mp hW
    exact SpaceS185.isOpen_iff.mpr ⟨fun hx ↦ hWy hx, fun hy ↦ hWx hy⟩

private def s185Swap : SpaceS185 ≃ₜ SpaceS185 where
  toFun := s185SwapFun
  invFun := s185SwapFun
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl
  continuous_toFun := continuous_s185SwapFun
  continuous_invFun := continuous_s185SwapFun

/-- Counterexample `SpaceS185` is locally metrizable: every point belongs to an open subspace that
is both Hausdorff (`T2Space`) and metrizable (`MetrizableSpace`). -/
theorem SpaceS185.locally_metrizable (x : SpaceS185) :
    ∃ U : Set SpaceS185, IsOpen U ∧ x ∈ U ∧ T2Space U ∧ MetrizableSpace U := by
  obtain ⟨hUyT2, hUyMetr⟩ := t2_and_metrizable_s185Uy
  by_cases hx : x = SpaceS185.inftyX
  · subst hx
    let e : s185Uy ≃ₜ (s185Swap '' s185Uy) := s185Swap.image s185Uy
    exact ⟨s185Swap '' s185Uy, s185Swap.isOpenMap s185Uy isOpen_s185Uy,
      ⟨SpaceS185.inftyY, by simp [s185Uy], rfl⟩,
      e.symm.isEmbedding.t2Space, e.symm.isEmbedding.metrizableSpace⟩
  · exact ⟨s185Uy, isOpen_s185Uy, hx, hUyT2, hUyMetr⟩

/-- Counterexample `SpaceS185` is locally Hausdorff (`IsLocallyHausdorff`). -/
instance SpaceS185.instIsLocallyHausdorff : IsLocallyHausdorff SpaceS185 where
  exists_isOpen_t2Space x :=
    let ⟨U, hUo, hxU, hT2, _⟩ := SpaceS185.locally_metrizable x
    ⟨U, hUo, hxU, hT2⟩

/-! ### 5. Point-Doubling Spaces and Counterexample S37 -/

private lemma t2Space_range_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsOpenEmbedding f) :
    T2Space (Set.range f) where
  t2 u v huv := by
    obtain ⟨x, hx⟩ := u.2
    obtain ⟨y, hy⟩ := v.2
    have hxy : x ≠ y := fun h ↦ huv (Subtype.ext (hx ▸ hy ▸ congrArg f h))
    obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hyV₀, hdisj⟩ := t2_separation hxy
    refine ⟨Subtype.val ⁻¹' (f '' U₀), Subtype.val ⁻¹' (f '' V₀),
      (hf.isOpenMap U₀ hU₀).preimage continuous_subtype_val,
      (hf.isOpenMap V₀ hV₀).preimage continuous_subtype_val,
      ⟨x, hxU₀, hx⟩, ⟨y, hyV₀, hy⟩, Set.disjoint_left.mpr ?_⟩
    rintro w ⟨x', hx', hwx⟩ ⟨y', hy', hwy⟩
    exact Set.disjoint_left.mp hdisj hx' (hf.injective (hwx.trans hwy.symm) ▸ hy')

private lemma doublePoint_isOpenEmbedding_orig {X : Type*} [TopologicalSpace X] [T1Space X]
    (x₀ : X) : IsOpenEmbedding (DoublePoint.orig (X := X) (x₀ := x₀)) := by
  classical
  refine .of_continuous_injective_isOpenMap (continuous_def.mpr fun W hW ↦ ?_)
    DoublePoint.orig_injective
    (fun V hVo ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨V, hVo, rfl⟩))
  obtain ⟨hpunc, horig, _⟩ := DoublePoint.isOpen_iff.mp hW
  by_cases hx : x₀ ∈ DoublePoint.orig ⁻¹' W
  · obtain ⟨V, hVo, hxV, hVsub⟩ := horig hx
    have heq : DoublePoint.orig ⁻¹' W = ((DoublePoint.orig ⁻¹' W) \ {x₀}) ∪ V :=
      Set.Subset.antisymm
        (fun y hy ↦ if hyx : y = x₀ then Or.inr (hyx ▸ hxV) else Or.inl ⟨hy, hyx⟩)
        (Set.union_subset Set.sdiff_subset hVsub)
    exact heq ▸ hpunc.union hVo
  · have heq : DoublePoint.orig ⁻¹' W = (DoublePoint.orig ⁻¹' W) \ {x₀} :=
      Set.Subset.antisymm (fun y hy ↦ ⟨hy, fun h ↦ hx (h ▸ hy)⟩) Set.sdiff_subset
    exact heq ▸ hpunc

private noncomputable def doublePointAltChart {X : Type*} (x₀ : X) (x : X) : DoublePoint X x₀ := by
  classical
  exact if x = x₀ then DoublePoint.dup else DoublePoint.orig x

private lemma doublePoint_isOpenEmbedding_altChart {X : Type*} [TopologicalSpace X] [T1Space X]
    (x₀ : X) : IsOpenEmbedding (doublePointAltChart x₀) := by
  classical
  refine .of_continuous_injective_isOpenMap (continuous_def.mpr fun W hW ↦ ?_) ?_ ?_
  · obtain ⟨hpunc, _, hdup⟩ := DoublePoint.isOpen_iff.mp hW
    have hpunc' : IsOpen ((doublePointAltChart x₀ ⁻¹' W) \ {x₀}) := by
      have heq : (doublePointAltChart x₀ ⁻¹' W) \ {x₀} = (DoublePoint.orig ⁻¹' W) \ {x₀} := by
        ext y
        simp only [doublePointAltChart, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff]
        split_ifs with hy <;> simp [hy]
      exact heq ▸ hpunc
    by_cases hd : x₀ ∈ doublePointAltChart x₀ ⁻¹' W
    · have hdupW : DoublePoint.dup ∈ W := by simpa [doublePointAltChart] using hd
      obtain ⟨U, hUo, hx₀U, hUsub⟩ := hdup hdupW
      have hUsub' : U ⊆ doublePointAltChart x₀ ⁻¹' W := fun y hyU ↦ by
        simp only [doublePointAltChart, Set.mem_preimage]
        split_ifs with hyx
        · exact hdupW
        · exact hUsub ⟨hyU, hyx⟩
      have heq : doublePointAltChart x₀ ⁻¹' W = ((doublePointAltChart x₀ ⁻¹' W) \ {x₀}) ∪ U :=
        Set.Subset.antisymm
          (fun y hy ↦ if hyx : y = x₀ then Or.inr (hyx ▸ hx₀U) else Or.inl ⟨hy, hyx⟩)
          (Set.union_subset Set.sdiff_subset hUsub')
      exact heq ▸ hpunc'.union hUo
    · have heq : doublePointAltChart x₀ ⁻¹' W = (doublePointAltChart x₀ ⁻¹' W) \ {x₀} :=
        Set.Subset.antisymm (fun y hy ↦ ⟨hy, fun h ↦ hd (h ▸ hy)⟩) Set.sdiff_subset
      exact heq ▸ hpunc'
  · intro x y hxy
    simp only [doublePointAltChart] at hxy
    by_cases hx : x = x₀ <;> by_cases hy : y = x₀
    · exact hx.trans hy.symm
    · simp only [hx, hy, ↓reduceIte] at hxy; cases hxy
    · simp only [hx, hy, ↓reduceIte] at hxy; cases hxy
    · simp only [hx, hy, ↓reduceIte] at hxy; exact DoublePoint.orig_injective hxy
  · intro V hVo
    by_cases hx₀V : x₀ ∈ V
    · have heq : doublePointAltChart x₀ '' V =
          insert DoublePoint.dup (DoublePoint.orig '' (V \ {x₀})) := by
        ext z
        simp only [doublePointAltChart, Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hyV, rfl⟩
          split_ifs with hyx
          · exact Or.inl rfl
          · exact Or.inr ⟨y, ⟨hyV, hyx⟩, rfl⟩
        · rintro (rfl | ⟨y, ⟨hyV, hyx⟩, rfl⟩)
          · exact ⟨x₀, hx₀V, by simp⟩
          · exact ⟨y, hyV, by simp [hyx]⟩
      exact heq ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨V, hVo, hx₀V, rfl⟩)
    · have heq : doublePointAltChart x₀ '' V = DoublePoint.orig '' V := by
        ext z
        simp only [doublePointAltChart, Set.mem_image]
        refine exists_congr fun y ↦ and_congr_right fun hyV ↦ ?_
        have hyx : y ≠ x₀ := fun h ↦ hx₀V (h ▸ hyV)
        simp [hyx]
      exact heq ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨V, hVo, rfl⟩)

/-- Doubling any point `x₀` of a Hausdorff ($T_2$) space $X$ produces a locally Hausdorff space
`DoublePoint X x₀`. -/
instance DoublePoint.instIsLocallyHausdorff {X : Type*} [TopologicalSpace X] [T2Space X]
    (x₀ : X) : IsLocallyHausdorff (DoublePoint X x₀) where
  exists_isOpen_t2Space p := by
    rcases p with x | _
    · have hemb := doublePoint_isOpenEmbedding_orig x₀
      exact ⟨Set.range DoublePoint.orig, hemb.isOpen_range, ⟨x, rfl⟩,
        t2Space_range_of_isOpenEmbedding hemb⟩
    · have hemb := doublePoint_isOpenEmbedding_altChart x₀
      exact ⟨Set.range (doublePointAltChart x₀), hemb.isOpen_range,
        ⟨x₀, by classical simp [doublePointAltChart]⟩, t2Space_range_of_isOpenEmbedding hemb⟩

/-- Counterexample S37 (`DoublePoint OmegaOneSucc OmegaOneSucc.topPt`) is locally Hausdorff. -/
theorem SpaceS37.isLocallyHausdorff : IsLocallyHausdorff SpaceS37 :=
  inferInstance

/-! ### 6. Sequential Tail Cones (`SeqCone X`) and Counterexample S186 -/

/-- For each level $n \in \mathbb{N}$, the slice inclusion $x \mapsto (x, n)$ into `SeqCone X` is
an open embedding. -/
theorem SeqCone.isOpenEmbedding_elem {X : Type*} [TopologicalSpace X] (n : ℕ) :
    IsOpenEmbedding (fun x : X ↦ SeqCone.elem x n) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun W hW ↦ (SeqCone.isOpen_iff.mp hW).1 n)
    (fun _ _ h ↦ (SeqCone.elem.inj h).1) fun U hU ↦ SeqCone.isOpen_iff.mpr ⟨fun m ↦ ?_, ?_⟩
  · by_cases hmn : m = n
    · subst hmn
      have heq : {x : X | SeqCone.elem x m ∈ (fun z ↦ SeqCone.elem z m) '' U} = U := by
        ext x; simp
      rw [heq]
      exact hU
    · have heq : {x : X | SeqCone.elem x m ∈ (fun z ↦ SeqCone.elem z n) '' U} = ∅ := by
        ext x; simp [Ne.symm hmn]
      rw [heq]
      exact isOpen_empty
  · rintro ⟨_, _, ⟨⟩⟩

/-- When $X$ is not Hausdorff ($T_2$), no neighborhood of `SeqCone.infty` in `SeqCone X` is
Hausdorff, since every such neighborhood contains a homeomorphic copy $X \times \{N\}$ of $X$. -/
theorem SeqCone.not_t2Space_nhds_infty {X : Type*} [TopologicalSpace X] (hX : ¬ T2Space X)
    {W : Set (SeqCone X)} (hW : W ∈ 𝓝 (SeqCone.infty : SeqCone X)) : ¬ T2Space W := by
  intro _
  obtain ⟨U, hUW, hUo, hinfU⟩ := mem_nhds_iff.mp hW
  obtain ⟨N, hN⟩ := (SeqCone.isOpen_iff.mp hUo).2 hinfU
  have hemb := (SeqCone.isOpenEmbedding_elem N).isEmbedding.codRestrict W
    (fun x ↦ hUW (hN x N le_rfl))
  exact hX hemb.t2Space

/-- If $X$ is not Hausdorff ($T_2$), then `SeqCone X` is not locally Hausdorff. -/
theorem SeqCone.not_isLocallyHausdorff {X : Type*} [TopologicalSpace X] (hX : ¬ T2Space X) :
    ¬ IsLocallyHausdorff (SeqCone X) := fun h ↦
  let ⟨_, hW, hWT2⟩ := (isLocallyHausdorff_iff_nhds (SeqCone X)).mp h SeqCone.infty
  SeqCone.not_t2Space_nhds_infty hX hW hWT2

private lemma seqCone_isClopen_univ_slice {X : Type*} [TopologicalSpace X] (n : ℕ) :
    IsClopen {p : SeqCone X | ∃ x : X, p = SeqCone.elem x n} := by
  refine ⟨isOpen_compl_iff.mp (SeqCone.isOpen_iff.mpr ⟨fun m ↦ ?_,
    fun _ ↦ ⟨n + 1, fun _ m hm ⟨_, h⟩ ↦ by have := (SeqCone.elem.inj h).2; omega⟩⟩), ?_⟩
  · by_cases hmn : m = n
    · subst hmn
      convert isOpen_empty using 1
      ext x; simp
    · convert isOpen_univ using 1
      ext x; simp [hmn]
  · convert (SeqCone.isOpenEmbedding_elem n).isOpenMap Set.univ isOpen_univ using 1
    ext p; simp [eq_comm]

private lemma seqCone_isRegularOpen_slice {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsRegularOpen U) (n : ℕ) :
    IsRegularOpen {p : SeqCone X | ∃ x ∈ U, p = SeqCone.elem x n} := by
  let S : Set (SeqCone X) := {p : SeqCone X | ∃ x ∈ U, p = SeqCone.elem x n}
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · convert (SeqCone.isOpenEmbedding_elem n).isOpenMap U hU.isOpen using 1
    ext q; simp [eq_comm]
  · have hp_slice : p ∈ {q : SeqCone X | ∃ x : X, q = SeqCone.elem x n} :=
      closure_minimal (s := S) (t := {q : SeqCone X | ∃ x : X, q = SeqCone.elem x n})
        (fun _ ⟨x, _, hq⟩ ↦ ⟨x, hq⟩)
        (seqCone_isClopen_univ_slice n).isClosed (interior_subset hp)
    obtain ⟨x, rfl⟩ := hp_slice
    let g : X → SeqCone X := fun z ↦ SeqCone.elem z n
    have hg_emb : IsOpenEmbedding g := SeqCone.isOpenEmbedding_elem n
    have hV_sub : g ⁻¹' interior (closure S) ⊆ closure U := fun z hzV ↦
      mem_closure_iff.mpr fun W hWo hzW ↦ by
        obtain ⟨_, ⟨z₁, hz₁W, rfl⟩, ⟨z₂, hz₂U, hq⟩⟩ :=
          mem_closure_iff.mp (interior_subset hzV) (g '' W) (hg_emb.isOpenMap W hWo) ⟨z, hzW, rfl⟩
        exact ⟨z₁, hz₁W, (SeqCone.elem.inj hq).1 ▸ hz₂U⟩
    have hx_int : x ∈ interior (closure U) := mem_interior.mpr
      ⟨g ⁻¹' interior (closure S), hV_sub, isOpen_interior.preimage hg_emb.continuous, hp⟩
    rw [hU.interior_closure] at hx_int
    exact ⟨x, hx_int, rfl⟩

private lemma seqCone_isClopen_tail {X : Type*} [TopologicalSpace X] (k : ℕ) :
    IsClopen (insert SeqCone.infty
      {p : SeqCone X | ∃ (x : X) (m : ℕ), k ≤ m ∧ p = SeqCone.elem x m}) := by
  let T : Set (SeqCone X) :=
    insert SeqCone.infty {p : SeqCone X | ∃ (x : X) (m : ℕ), k ≤ m ∧ p = SeqCone.elem x m}
  refine ⟨isOpen_compl_iff.mp (SeqCone.isOpen_iff.mpr
    ⟨fun m ↦ ?_, fun hinf ↦ False.elim (hinf (Set.mem_insert _ _))⟩),
    SeqCone.isOpen_iff.mpr ⟨fun m ↦ ?_, fun _ ↦ ⟨k, fun x m hkm ↦ Or.inr ⟨x, m, hkm, rfl⟩⟩⟩⟩
  · by_cases hkm : k ≤ m
    · convert isOpen_empty using 1
      exact Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Or.inr ⟨x, m, hkm, rfl⟩)
    · convert isOpen_univ using 1
      refine Set.eq_univ_of_forall fun x ↦ ?_
      rintro (h | ⟨_, m', hkm', heq⟩)
      · cases h
      · exact hkm ((SeqCone.elem.inj heq).2 ▸ hkm')
  · by_cases hkm : k ≤ m
    · convert isOpen_univ using 1
      exact Set.eq_univ_of_forall fun x ↦ Or.inr ⟨x, m, hkm, rfl⟩
    · convert isOpen_empty using 1
      refine Set.eq_empty_of_forall_notMem fun x ↦ ?_
      rintro (h | ⟨_, m', hkm', heq⟩)
      · cases h
      · exact hkm ((SeqCone.elem.inj heq).2 ▸ hkm')

/-- For every semi-Hausdorff (`IsSemiHausdorffSpace`) space $X$, the sequential tail cone
`SeqCone X` ($(X \times \omega) \cup \{\infty\}$) is semi-Hausdorff. -/
instance SeqCone.instIsSemiHausdorffSpace {X : Type*} [TopologicalSpace X]
    [IsSemiHausdorffSpace X] : IsSemiHausdorffSpace (SeqCone X) := by
  rw [isSemiHausdorffSpace_iff_exists_isRegularOpen]
  intro p q hpq
  rcases p with ⟨x, n⟩ | _
  · rcases q with ⟨y, m⟩ | _
    · by_cases hmn : m = n
      · subst hmn
        obtain ⟨U, hUreg, hxU, hyU⟩ := isSemiHausdorffSpace_iff_exists_isRegularOpen.mp
          ‹IsSemiHausdorffSpace X› (fun h : x = y ↦ hpq (congrArg (SeqCone.elem · m) h))
        refine ⟨{z | ∃ w ∈ U, z = SeqCone.elem w m}, seqCone_isRegularOpen_slice hUreg m,
          ⟨x, hxU, rfl⟩, fun ⟨w, hwU, hwy⟩ ↦ hyU ((SeqCone.elem.inj hwy).1 ▸ hwU)⟩
      · exact ⟨{z | ∃ w : X, z = SeqCone.elem w n},
          (seqCone_isClopen_univ_slice n).isRegularOpen, ⟨x, rfl⟩,
          fun ⟨_, hwy⟩ ↦ hmn (SeqCone.elem.inj hwy).2⟩
    · exact ⟨{z | ∃ w : X, z = SeqCone.elem w n},
        (seqCone_isClopen_univ_slice n).isRegularOpen, ⟨x, rfl⟩, by rintro ⟨_, ⟨⟩⟩⟩
  · rcases q with ⟨x, n⟩ | _
    · refine ⟨insert SeqCone.infty
        {z : SeqCone X | ∃ (w : X) (m : ℕ), n + 1 ≤ m ∧ z = SeqCone.elem w m},
        (seqCone_isClopen_tail (n + 1)).isRegularOpen, Set.mem_insert _ _, ?_⟩
      rintro (h | ⟨_, m, hnm, heq⟩)
      · cases h
      · obtain ⟨_, rfl⟩ := SeqCone.elem.inj heq; omega
    · exact False.elim (hpq rfl)

private lemma s97_not_t2Space : ¬ T2Space SpaceS97 := fun _ ↦ by
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ :=
    t2_separation (fun h : SpaceS97.inftyX = SpaceS97.inftyY ↦ by cases h)
  have hfinY := (SpaceS97.isOpen_iff.mp hVo).2 hyV
  let r₀ : ℕ := hfinY.toFinset.sup (fun n ↦ n) + 1
  have hr₀ : ∀ c : ℕ, SpaceS97.grid c r₀ ∈ V := fun c ↦ by_contra fun hcV ↦
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun n ↦ n) (hfinY.mem_toFinset.mpr ⟨c, hcV⟩)))
  have hfinX := (SpaceS97.isOpen_iff.mp hUo).1 hxU r₀
  let c₀ : ℕ := hfinX.toFinset.sup (fun n ↦ n) + 1
  have hc₀ : SpaceS97.grid c₀ r₀ ∈ U := by_contra fun hcU ↦
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun n ↦ n) (hfinX.mem_toFinset.mpr hcU)))
  exact Set.disjoint_left.mp hdisj hc₀ (hr₀ c₀)

private lemma s97_isClopen_singleton_grid (c r : ℕ) :
    IsClopen ({SpaceS97.grid c r} : Set SpaceS97) := by
  refine ⟨isOpen_compl_iff.mp (SpaceS97.isOpen_iff.mpr ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩),
    SpaceS97.isOpen_singleton_grid c r⟩
  · exact (Set.finite_singleton c).subset fun c' h ↦ (SpaceS97.grid.inj (not_not.mp h)).1
  · exact (Set.finite_singleton r).subset fun r' ⟨_, h⟩ ↦ (SpaceS97.grid.inj (not_not.mp h)).2

private lemma s97_grid_not_mem_closure {S : Set SpaceS97} {c r : ℕ}
    (hnot : SpaceS97.grid c r ∉ S) : SpaceS97.grid c r ∉ closure S := fun hcl ↦ by
  obtain ⟨_, h1, h2⟩ := mem_closure_iff.mp hcl _ (SpaceS97.isOpen_singleton_grid c r) rfl
  exact hnot (Set.mem_singleton_iff.mp h1 ▸ h2)

private lemma s97_isSemiHausdorffSpace : IsSemiHausdorffSpace SpaceS97 := by
  rw [isSemiHausdorffSpace_iff_exists_isRegularOpen]
  intro p q hpq
  rcases p with ⟨c, r⟩ | _ | _
  · exact ⟨{SpaceS97.grid c r}, (s97_isClopen_singleton_grid c r).isRegularOpen, rfl,
      fun hq ↦ hpq hq.symm⟩
  · rcases q with ⟨c, r⟩ | _ | _
    · exact ⟨{SpaceS97.grid c r}ᶜ, (s97_isClopen_singleton_grid c r).compl.isRegularOpen,
        by simp, by simp⟩
    · exact False.elim (hpq rfl)
    · let Ux : Set SpaceS97 :=
        insert SpaceS97.inftyX {z : SpaceS97 | ∃ c r : ℕ, 1 ≤ c ∧ z = SpaceS97.grid c r}
      have hUxo : IsOpen Ux := by
        rw [SpaceS97.isOpen_iff]
        refine ⟨fun _ r ↦ (Set.finite_singleton 0).subset fun c hc ↦
          by_contra fun hc0 ↦ hc (Or.inr ⟨c, r, Nat.pos_of_ne_zero hc0, rfl⟩), ?_⟩
        rintro (h | ⟨_, _, _, h⟩) <;> cases h
      have h0not : ∀ r : ℕ, SpaceS97.grid 0 r ∉ Ux := by
        rintro r (h | ⟨c', _, hc', heq⟩)
        · cases h
        · obtain ⟨rfl, _⟩ := SpaceS97.grid.inj heq; omega
      have hUx_reg : IsRegularOpen Ux := isRegularOpen_iff_isOpen_and_interior_closure_subset.mpr
        ⟨hUxo, fun z hz ↦ by
          rcases z with ⟨c, r⟩ | _ | _
          · by_cases hc : 1 ≤ c
            · exact Or.inr ⟨c, r, hc, rfl⟩
            · obtain rfl : c = 0 := by omega
              exact False.elim (s97_grid_not_mem_closure (h0not r) (interior_subset hz))
          · exact Set.mem_insert _ _
          · exfalso
            obtain ⟨V, hVsub, hVo, hyV⟩ := mem_interior.mp hz
            have hfin := (SpaceS97.isOpen_iff.mp hVo).2 hyV
            let r₀ : ℕ := hfin.toFinset.sup (fun n ↦ n) + 1
            have h0V : SpaceS97.grid 0 r₀ ∈ V := by_contra fun hnot ↦
              Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Finset.le_sup (f := fun n ↦ n) (hfin.mem_toFinset.mpr ⟨0, hnot⟩)))
            exact s97_grid_not_mem_closure (h0not r₀) (hVsub h0V)⟩
      exact ⟨Ux, hUx_reg, Set.mem_insert _ _, by rintro (h | ⟨_, _, _, h⟩) <;> cases h⟩
  · rcases q with ⟨c, r⟩ | _ | _
    · exact ⟨{SpaceS97.grid c r}ᶜ, (s97_isClopen_singleton_grid c r).compl.isRegularOpen,
        by simp, by simp⟩
    · let Uy : Set SpaceS97 :=
        insert SpaceS97.inftyY {z : SpaceS97 | ∃ c r : ℕ, 1 ≤ r ∧ z = SpaceS97.grid c r}
      have hUyo : IsOpen Uy := by
        rw [SpaceS97.isOpen_iff]
        refine ⟨?_, fun _ ↦ (Set.finite_singleton 0).subset fun r ⟨c, hr⟩ ↦
          by_contra fun hr0 ↦ hr (Or.inr ⟨c, r, Nat.pos_of_ne_zero hr0, rfl⟩)⟩
        rintro (h | ⟨_, _, _, h⟩) <;> cases h
      have h0not : ∀ c : ℕ, SpaceS97.grid c 0 ∉ Uy := by
        rintro c (h | ⟨_, r', hr', heq⟩)
        · cases h
        · obtain ⟨_, rfl⟩ := SpaceS97.grid.inj heq; omega
      have hUy_reg : IsRegularOpen Uy := isRegularOpen_iff_isOpen_and_interior_closure_subset.mpr
        ⟨hUyo, fun z hz ↦ by
          rcases z with ⟨c, r⟩ | _ | _
          · by_cases hr : 1 ≤ r
            · exact Or.inr ⟨c, r, hr, rfl⟩
            · obtain rfl : r = 0 := by omega
              exact False.elim (s97_grid_not_mem_closure (h0not c) (interior_subset hz))
          · exfalso
            obtain ⟨V, hVsub, hVo, hxV⟩ := mem_interior.mp hz
            have hfin := (SpaceS97.isOpen_iff.mp hVo).1 hxV 0
            let c₀ : ℕ := hfin.toFinset.sup (fun n ↦ n) + 1
            have hcV : SpaceS97.grid c₀ 0 ∈ V := by_contra fun hnot ↦
              Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Finset.le_sup (f := fun n ↦ n) (hfin.mem_toFinset.mpr hnot)))
            exact s97_grid_not_mem_closure (h0not c₀) (hVsub hcV)
          · exact Set.mem_insert _ _⟩
      exact ⟨Uy, hUy_reg, Set.mem_insert _ _, by rintro (h | ⟨_, _, _, h⟩) <;> cases h⟩
    · exact False.elim (hpq rfl)

/-- Counterexample S186 (`SeqCone SpaceS97`) is not locally Hausdorff. -/
theorem SpaceS186.not_isLocallyHausdorff : ¬ IsLocallyHausdorff SpaceS186 :=
  SeqCone.not_isLocallyHausdorff s97_not_t2Space

/-- Counterexample S186 (`SeqCone SpaceS97`) is semi-Hausdorff (`IsSemiHausdorffSpace`). -/
theorem SpaceS186.isSemiHausdorffSpace : IsSemiHausdorffSpace SpaceS186 :=
  let _ : IsSemiHausdorffSpace SpaceS97 := s97_isSemiHausdorffSpace
  inferInstance

/-- Counterexample S186 (`SeqCone SpaceS97`) is semi-Hausdorff yet fails to be locally
Hausdorff. -/
theorem SpaceS186.isSemiHausdorff_and_not_isLocallyHausdorff :
    IsSemiHausdorffSpace SpaceS186 ∧ ¬ IsLocallyHausdorff SpaceS186 :=
  ⟨SpaceS186.isSemiHausdorffSpace, SpaceS186.not_isLocallyHausdorff⟩

end Papers.arxiv_2312_08328
