module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Almost
   paratopological groups", arXiv:2306.06241, https://arxiv.org/abs/2306.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Separation.HomogeneousSymmetry
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.Regular

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Inseparable

/-!
# $R_0$ Spaces and Topology-Preserving Group Homomorphisms

This module formalizes Section 3 (`rsa.tex`) of Evgenii Reznichenko, *Almost paratopological
groups* (`arXiv:2306.06241`):

- Topology-preserving maps (`IsTopologyPreserving`) and Proposition `\ref{p:rsa:1}` characterizing
  them via open-set preimage bijections and quotient maps with indiscrete fibers;
- The $T_0$ separation quotient $\pi_{T_0} : X \to X_{T_0}$ (`SeparationQuotient`), homeomorphism
  when $X$ is $T_0$, and the equivalence $R_0(X) \iff T_1(X_{T_0})$;
- Arkhangel'skiĭ's theorem (`\ref{t:rsa:mot:1}`) and Motorov's theorem (`\ref{t:rsa:mot:2}`) on
  $R_0$ symmetry of homogeneous spaces;
- Propositions `\ref{p:rsa:2}` and `\ref{p:rsa:3}` on surjective quotient homomorphisms and
  topology-preserving homomorphisms of semitopological groups;
- Theorems `\ref{t:rsa:1}` and `\ref{t:rsa:2}` on the indiscrete normal subgroup
  $H = \overline{\{1\}} \cap (\overline{\{1\}})^{-1}$ of a semitopological group and its quotient
  $G / H \simeqₜ G_{T_0}$.

## Main declarations

- `IsTopologyPreserving`, `isTopologyPreserving_iff`, `isTopologyPreserving_tfae`,
  `IsTopologyPreserving.regularSpace`, `IsTopologyPreserving.prodMap`:
  topology-preserving mappings, Proposition `\ref{p:rsa:1}`, preservation of regularity, and
  products.
- `isTopologyPreserving_separationQuotientMk`, `homeomorph_separationQuotient_of_t0Space`,
  `r0Space_iff_t1Space_separationQuotient`: properties of $X_{T_0}$ and $R_0$ spaces.
- `arkhangelskii_r0Space`, `motorov_r0Space`: Theorems `\ref{t:rsa:mot:1}` and `\ref{t:rsa:mot:2}`.
- `isOpenMap_and_separatelyContinuousMul_of_isQuotientMap_monoidHom`,
  `isTopologyPreserving_monoidHom_iff`,
  `separatelyContinuousMul_of_isTopologyPreserving_monoidHom`: Propositions `\ref{p:rsa:2}` and
  `\ref{p:rsa:3}`.
- `indiscreteKernelSubgroup`, `mem_indiscreteKernelSubgroup_iff`,
  `mem_indiscreteKernelSubgroup_iff_inseparable`, `indiscreteKernelSubgroup_normal`,
  `indiscreteTopology_indiscreteKernelSubgroup`,
  `quotientIndiscreteKernelHomeomorphSeparationQuotient`, `quotient_indiscreteKernel_properties`,
  `t1Space_quotient_indiscreteKernel_of_r0Space`: Theorem `\ref{t:rsa:1}` and its $R_0$ corollary.
- `r0Space_and_quotient_closure_one_of_isCompact`: Theorem `\ref{t:rsa:2}`.

## Source correspondence

- `rsa.tex`:
  - Lines 1--4 (`\PT`): `IsTopologyPreserving`, `isTopologyPreserving_iff`,
    `IsTopologyPreserving.regularSpace`, `IsTopologyPreserving.prodMap`.
  - Lines 8--22 (`\label{p:rsa:1}`): `isTopologyPreserving_tfae`.
  - Lines 25--35: `isTopologyPreserving_separationQuotientMk`,
    `homeomorph_separationQuotient_of_t0Space`, `r0Space_iff_t1Space_separationQuotient`.
  - Lines 43--49 (`\label{t:rsa:mot:1}`, `\label{t:rsa:mot:2}`): `arkhangelskii_r0Space`,
    `motorov_r0Space`.
  - Lines 54--72 (`\label{p:rsa:2}`):
    `isOpenMap_and_separatelyContinuousMul_of_isQuotientMap_monoidHom`.
  - Lines 76--86 (`\label{p:rsa:3}`): `isTopologyPreserving_monoidHom_iff`,
    `separatelyContinuousMul_of_isTopologyPreserving_monoidHom`.
  - Lines 90--102 (`\label{t:rsa:1}`): `indiscreteKernelSubgroup`,
    `mem_indiscreteKernelSubgroup_iff`, `mem_indiscreteKernelSubgroup_iff_inseparable`,
    `indiscreteKernelSubgroup_normal`, `indiscreteTopology_indiscreteKernelSubgroup`,
    `quotientIndiscreteKernelHomeomorphSeparationQuotient`, `quotient_indiscreteKernel_properties`,
    `t1Space_quotient_indiscreteKernel_of_r0Space`.
  - Lines 106--109 (`\label{t:rsa:2}`): `r0Space_and_quotient_closure_one_of_isCompact`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2306_06241

/-! ### Topology-preserving maps and Proposition `\ref{p:rsa:1}` -/

/-- A mapping `f : X → Y` between topological spaces *preserves the topology* (condition
$\mathrm{(\star)}$) if `f` is surjective, continuous, open, and closed, and for every `U : Set X`,
`IsOpen U ↔ U = f ⁻¹' (f '' U) ∧ IsOpen (f '' U)`. -/
def IsTopologyPreserving {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Function.Surjective f ∧ Continuous f ∧ IsOpenMap f ∧ IsClosedMap f ∧
    ∀ U : Set X, IsOpen U ↔ U = f ⁻¹' (f '' U) ∧ IsOpen (f '' U)

/-- Unfolding equivalence for `IsTopologyPreserving`. -/
@[simp, grind =]
theorem isTopologyPreserving_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsTopologyPreserving f ↔
      Function.Surjective f ∧ Continuous f ∧ IsOpenMap f ∧ IsClosedMap f ∧
        ∀ U : Set X, IsOpen U ↔ U = f ⁻¹' (f '' U) ∧ IsOpen (f '' U) :=
  Iff.rfl

/-- **Proposition `\ref{p:rsa:1}`**: for a surjective mapping `f : X → Y` between topological
spaces, the following are equivalent:
1. `f` preserves the topology;
2. the open-set preimage map `V ↦ f ⁻¹' V` is a bijection from open sets of `Y` to open sets of `X`
   (together with continuity of `f`);
3. `f` is a quotient map and every fiber `f ⁻¹' {y}` has the indiscrete topology. -/
theorem isTopologyPreserving_tfae {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hsurj : Function.Surjective f) :
    List.TFAE [
      IsTopologyPreserving f,
      ∃ (hf : Continuous f), Function.Bijective
        (fun V : {V : Set Y // IsOpen V} ↦
          (⟨f ⁻¹' V.1, V.2.preimage hf⟩ : {U : Set X // IsOpen U})),
      Topology.IsQuotientMap f ∧ ∀ y : Y, IndiscreteTopology ↥(f ⁻¹' {y})
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, hf, hopen, _, hstar⟩
    refine ⟨hf, ?_, ?_⟩
    · intro ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩ hpre
      have hpre' : f ⁻¹' V₁ = f ⁻¹' V₂ := congrArg Subtype.val hpre
      ext y
      obtain ⟨x, rfl⟩ := hsurj y
      exact Set.ext_iff.1 hpre' x
    · rintro ⟨U, hUo⟩
      obtain ⟨hUeq, hUfU⟩ := (hstar U).1 hUo
      exact ⟨⟨f '' U, hUfU⟩, Subtype.ext hUeq.symm⟩
  tfae_have 2 → 3 := by
    rintro ⟨hf, hinj, hbij⟩
    refine ⟨?_, ?_⟩
    · rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
      refine ⟨fun V ↦ ⟨fun hpre ↦ ?_, fun hV ↦ hV.preimage hf⟩, hsurj⟩
      obtain ⟨⟨W, hWo⟩, hWeq⟩ := hbij ⟨f ⁻¹' V, hpre⟩
      have hWpre : f ⁻¹' W = f ⁻¹' V := congrArg Subtype.val hWeq
      have hWV : W = V := by
        ext y
        obtain ⟨x, rfl⟩ := hsurj y
        exact Set.ext_iff.1 hWpre x
      rwa [← hWV]
    · intro y
      refine ⟨TopologicalSpace.ext (funext fun S ↦ propext ⟨fun hSo ↦ ?_, fun hTop ↦ ?_⟩)⟩
      · rw [isOpen_induced_iff] at hSo
        obtain ⟨U, hUo, rfl⟩ := hSo
        obtain ⟨⟨W, hWo⟩, hWeq⟩ := hbij ⟨U, hUo⟩
        have hUeq : f ⁻¹' W = U := congrArg Subtype.val hWeq
        rw [TopologicalSpace.isOpen_top_iff]
        by_cases hyW : y ∈ W
        · right
          ext ⟨x, hx⟩
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          rw [← hUeq, Set.mem_preimage]
          have hfx : f x = y := hx
          rwa [hfx]
        · left
          ext ⟨x, hx⟩
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rw [← hUeq, Set.mem_preimage]
          have hfx : f x = y := hx
          rwa [hfx]
      · rw [TopologicalSpace.isOpen_top_iff] at hTop
        rcases hTop with rfl | rfl
        · exact isOpen_empty
        · exact isOpen_univ
  tfae_have 3 → 1 := by
    rintro ⟨hquot, hfib⟩
    have hf : Continuous f := hquot.continuous
    have hsat : ∀ U : Set X, IsOpen U → U = f ⁻¹' (f '' U) := by
      intro U hUo
      refine Set.Subset.antisymm (Set.subset_preimage_image f U) fun x hx ↦ ?_
      obtain ⟨x₀, hx₀U, hfx₀⟩ := hx
      have hopen_fib : IsOpen (((↑) : f ⁻¹' {f x} → X) ⁻¹' U) := hUo.preimage continuous_subtype_val
      have : IndiscreteTopology ↥(f ⁻¹' {f x}) := hfib (f x)
      rcases IndiscreteTopology.isOpen_iff _ |>.1 hopen_fib with hemp | huniv
      · exfalso
        have hmem : (⟨x₀, hfx₀⟩ : f ⁻¹' {f x}) ∈ ((↑) : f ⁻¹' {f x} → X) ⁻¹' U := hx₀U
        rw [hemp] at hmem
        exact hmem
      · have hmem : (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ ((↑) : f ⁻¹' {f x} → X) ⁻¹' U := by
          rw [huniv]
          exact Set.mem_univ _
        exact hmem
    have hopen : IsOpenMap f := by
      intro U hUo
      rw [← hquot.isOpen_preimage, ← hsat U hUo]
      exact hUo
    have hclosed : IsClosedMap f := by
      intro F hFc
      rw [← isOpen_compl_iff, ← hquot.isOpen_preimage]
      have hpre_compl : f ⁻¹' (f '' F)ᶜ = Fᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
        constructor
        · intro h hxF
          exact h ⟨x, hxF, rfl⟩
        · rintro hxF ⟨x', hx'F, hfx'⟩
          have hmem_compl : x ∈ Fᶜ := hxF
          rw [hsat (Fᶜ) hFc.isOpen_compl] at hmem_compl
          obtain ⟨z, hzFc, hfz⟩ := hmem_compl
          have hz_eq : z = x' := by
            have hopen_fib : IsOpen (((↑) : f ⁻¹' {f x} → X) ⁻¹' (Fᶜ)) :=
              hFc.isOpen_compl.preimage continuous_subtype_val
            have : IndiscreteTopology ↥(f ⁻¹' {f x}) := hfib (f x)
            rcases IndiscreteTopology.isOpen_iff _ |>.1 hopen_fib with hemp | huniv
            · exfalso
              have hm : (⟨z, hfz⟩ : f ⁻¹' {f x}) ∈ ((↑) : f ⁻¹' {f x} → X) ⁻¹' (Fᶜ) := hzFc
              rw [hemp] at hm
              exact hm
            · have hm : (⟨x', hfx'⟩ : f ⁻¹' {f x}) ∈ ((↑) : f ⁻¹' {f x} → X) ⁻¹' (Fᶜ) := by
                rw [huniv]
                exact Set.mem_univ _
              exact (hm hx'F).elim
          exact hzFc (hz_eq ▸ hx'F)
      rw [hpre_compl]
      exact hFc.isOpen_compl
    refine ⟨hsurj, hf, hopen, hclosed, fun U ↦ ⟨fun hUo ↦ ⟨hsat U hUo, hopen U hUo⟩, ?_⟩⟩
    rintro ⟨hUeq, hUfU⟩
    rw [hUeq]
    exact hUfU.preimage hf
  tfae_finish

/-- If `f : X → Y` preserves the topology and `X` is a regular space, then `Y` is a regular
space. -/
theorem IsTopologyPreserving.regularSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] {f : X → Y} (hf : IsTopologyPreserving f) : RegularSpace Y := by
  obtain ⟨hsurj, hcont, hopen, hclosed, _⟩ := hf
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun y s hs ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨t, ht_nhds, ht_closed, ht_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hcont.continuousAt.preimage_mem_nhds hs)
  exact ⟨f '' t, hopen.image_mem_nhds ht_nhds, hclosed t ht_closed,
    Set.image_subset_iff.2 ht_sub⟩

/-- The product of two topology-preserving maps preserves the topology. -/
theorem IsTopologyPreserving.prodMap {X₁ Y₁ X₂ Y₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace Y₁] [TopologicalSpace X₂] [TopologicalSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsTopologyPreserving f) (hg : IsTopologyPreserving g) :
    IsTopologyPreserving (Prod.map f g) := by
  have hsurj : Function.Surjective (Prod.map f g) := hf.1.prodMap hg.1
  have h31 := (isTopologyPreserving_tfae hsurj).out 3 1
  have hf13 := (isTopologyPreserving_tfae hf.1).out 1 3
  have hg13 := (isTopologyPreserving_tfae hg.1).out 1 3
  have hf_fib : ∀ y₁ : Y₁, IndiscreteTopology ↥(f ⁻¹' {y₁}) := (hf13.1 hf).2
  have hg_fib : ∀ y₂ : Y₂, IndiscreteTopology ↥(g ⁻¹' {y₂}) := (hg13.1 hg).2
  refine h31.1 ⟨(hf.2.2.1.prodMap hg.2.2.1).isQuotientMap (hf.2.1.prodMap hg.2.1) hsurj, ?_⟩
  rintro ⟨y₁, y₂⟩
  have _ : IndiscreteTopology ↥(f ⁻¹' {y₁}) := hf_fib y₁
  have _ : IndiscreteTopology ↥(g ⁻¹' {y₂}) := hg_fib y₂
  let e : (↥(f ⁻¹' {y₁}) × ↥(g ⁻¹' {y₂})) ≃ₜ ↥((Prod.map f g) ⁻¹' {(y₁, y₂)}) :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      invFun := fun x ↦ (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact @Homeomorph.indiscreteTopology _ _ _ _ inferInstance e

/-! ### Separation quotient $X_{T_0}$ and $R_0$ spaces -/

/-- The canonical separation quotient map $\pi_{T_0} : X \to X_{T_0}$ preserves the topology. -/
theorem isTopologyPreserving_separationQuotientMk (X : Type*) [TopologicalSpace X] :
    IsTopologyPreserving (SeparationQuotient.mk : X → SeparationQuotient X) := by
  have h31 := (isTopologyPreserving_tfae (SeparationQuotient.surjective_mk (X := X))).out 3 1
  refine h31.1 ⟨SeparationQuotient.isQuotientMap_mk, fun y ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨TopologicalSpace.ext (funext fun S ↦ propext ⟨fun hSo ↦ ?_, fun hTop ↦ ?_⟩)⟩
  · rw [isOpen_induced_iff] at hSo
    obtain ⟨U, hUo, rfl⟩ := hSo
    rw [TopologicalSpace.isOpen_top_iff]
    by_cases hx₀U : x₀ ∈ U
    · right
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      have hinsep : Inseparable x x₀ := SeparationQuotient.mk_eq_mk.1 hx
      exact (hinsep.mem_open_iff hUo).2 hx₀U
    · left
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      have hinsep : Inseparable x x₀ := SeparationQuotient.mk_eq_mk.1 hx
      intro hxU
      exact hx₀U ((hinsep.mem_open_iff hUo).1 hxU)
  · rw [TopologicalSpace.isOpen_top_iff] at hTop
    rcases hTop with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ

/-- If $X$ is a $T_0$ space, then $\pi_{T_0} : X \to X_{T_0}$ is a homeomorphism. -/
noncomputable def homeomorph_separationQuotient_of_t0Space (X : Type*) [TopologicalSpace X]
    [T0Space X] : X ≃ₜ SeparationQuotient X :=
  let e : X ≃ SeparationQuotient X :=
    Equiv.ofBijective SeparationQuotient.mk
      ⟨fun _ _ hab ↦ (SeparationQuotient.mk_eq_mk.1 hab).eq, SeparationQuotient.surjective_mk⟩
  { toEquiv := e
    continuous_toFun := SeparationQuotient.continuous_mk
    continuous_invFun := SeparationQuotient.isQuotientMap_mk.continuous_iff.2 <| by
      have hcomp : (e.symm ∘ SeparationQuotient.mk) = id := funext fun x ↦ e.left_inv x
      change Continuous (e.symm ∘ SeparationQuotient.mk)
      rw [hcomp]
      exact continuous_id }

/-- A space $X$ is $R_0$ if and only if its $T_0$ quotient $X_{T_0}$ is $T_1$. -/
theorem r0Space_iff_t1Space_separationQuotient (X : Type*) [TopologicalSpace X] :
    R0Space X ↔ T1Space (SeparationQuotient X) :=
  SeparationQuotient.t1Space_iff.symm

/-- **Theorem `\ref{t:rsa:mot:1}`** (Arkhangel'skiĭ 1985, Corollary 1): every homogeneous space in
which singleton closures are compact is an $R_0$ space. -/
theorem arkhangelskii_r0Space {X : Type*} [TopologicalSpace X]
    (hHom : TopologicalSpace.IsHomogeneous X)
    (hComp : ∀ x : X, IsCompact (closure ({x} : Set X))) : R0Space X :=
  hHom.r0Space hComp

/-- **Theorem `\ref{t:rsa:mot:2}`** (Motorov): every homogeneous compact space is an $R_0$
space. -/
theorem motorov_r0Space {X : Type*} [TopologicalSpace X]
    (hHom : TopologicalSpace.IsHomogeneous X) [CompactSpace X] : R0Space X :=
  hHom.r0Space_of_compactSpace

/-! ### Topology-preserving group homomorphisms and Theorems `\ref{t:rsa:1}`, `\ref{t:rsa:2}` -/

/-- **Proposition `\ref{p:rsa:2}`**: if $G$ is a semitopological group, $H$ is a group equipped
with a topology, and $\varphi : G \to^* H$ is a surjective quotient homomorphism, then $\varphi$
is an open map and $H$ is a semitopological group. -/
theorem isOpenMap_and_separatelyContinuousMul_of_isQuotientMap_monoidHom {G H : Type*}
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [Group H] [TopologicalSpace H] {φ : G →* H}
    (hsurj : Function.Surjective φ) (hquot : Topology.IsQuotientMap φ) :
    IsOpenMap φ ∧ SeparatelyContinuousMul H := by
  refine ⟨?_, ?_⟩
  · intro U hUo
    rw [← hquot.isOpen_preimage]
    have hpre_eq : φ ⁻¹' (φ '' U) = ⋃ k : MonoidHom.ker φ, (fun x : G ↦ x * k.1) ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨u, huU, hfu⟩
        refine ⟨⟨x⁻¹ * u, ?_⟩, ?_⟩
        · simp [MonoidHom.mem_ker, map_mul, map_inv, hfu]
        · simpa [mul_inv_cancel_left] using huU
      · rintro ⟨⟨k, hk⟩, hxkU⟩
        refine ⟨x * k, hxkU, ?_⟩
        simp [map_mul, MonoidHom.mem_ker.1 hk]
    rw [hpre_eq]
    exact isOpen_iUnion fun k ↦ hUo.preimage (continuous_mul_const k.1)
  · refine ⟨?_, ?_⟩
    · intro h
      rw [hquot.continuous_iff]
      obtain ⟨g, rfl⟩ := hsurj h
      have hcomp : ((fun x : H ↦ φ g * x) ∘ φ) = φ ∘ (fun x : G ↦ g * x) := by
        ext x
        simp [map_mul]
      rw [hcomp]
      exact hquot.continuous.comp (continuous_const_mul g)
    · intro h
      rw [hquot.continuous_iff]
      obtain ⟨g, rfl⟩ := hsurj h
      have hcomp : ((fun x : H ↦ x * φ g) ∘ φ) = φ ∘ (fun x : G ↦ x * g) := by
        ext x
        simp [map_mul]
      rw [hcomp]
      exact hquot.continuous.comp (continuous_mul_const g)

/-- **Proposition `\ref{p:rsa:3}` (equivalence)**: for a surjective group homomorphism
$\varphi : G \to^* H$ from a semitopological group $G$ to a group with topology $H$,
$\varphi$ preserves the topology if and only if $\varphi$ is a quotient map and $\ker \varphi$
has the indiscrete topology. -/
theorem isTopologyPreserving_monoidHom_iff {G H : Type*}
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [Group H] [TopologicalSpace H] {φ : G →* H} (hsurj : Function.Surjective φ) :
    IsTopologyPreserving φ ↔
      Topology.IsQuotientMap φ ∧ IndiscreteTopology (MonoidHom.ker φ) := by
  have htfae := (isTopologyPreserving_tfae hsurj).out 1 3
  rw [htfae]
  refine and_congr_right fun _ ↦ ⟨fun hfib ↦ hfib 1, fun hker y ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hsurj y
  let e : MonoidHom.ker φ ≃ₜ ↥(φ ⁻¹' {φ g}) :=
    { toFun := fun k ↦ ⟨g * k.1, by simp [map_mul, MonoidHom.mem_ker.1 k.2]⟩
      invFun := fun x ↦ ⟨g⁻¹ * x.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, Set.mem_preimage.1 x.2, inv_mul_cancel]⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp
      continuous_toFun := ((continuous_const_mul g).comp continuous_subtype_val).subtype_mk
        fun k ↦ by
          dsimp only [Function.comp_apply]
          simp [map_mul, MonoidHom.mem_ker.1 k.2]
      continuous_invFun := ((continuous_const_mul g⁻¹).comp continuous_subtype_val).subtype_mk
        fun x ↦ by
          dsimp only [Function.comp_apply]
          rw [MonoidHom.mem_ker, map_mul, map_inv, Set.mem_preimage.1 x.2, inv_mul_cancel] }
  exact @Homeomorph.indiscreteTopology _ _ _ _ hker e

/-- **Proposition `\ref{p:rsa:3}` (target structure)**: if $\varphi : G \to^* H$ is a
topology-preserving homomorphism from a semitopological group $G$ to a group with topology $H$,
then $H$ is a semitopological group. -/
theorem separatelyContinuousMul_of_isTopologyPreserving_monoidHom {G H : Type*}
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [Group H] [TopologicalSpace H] {φ : G →* H} (hpres : IsTopologyPreserving φ) :
    SeparatelyContinuousMul H := by
  obtain ⟨hquot, _⟩ := (isTopologyPreserving_monoidHom_iff hpres.1).1 hpres
  exact (isOpenMap_and_separatelyContinuousMul_of_isQuotientMap_monoidHom hpres.1 hquot).2

private lemma mulLeft_mem_closure {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g a b : G) (hb : b ∈ closure ({a} : Set G)) :
    g * b ∈ closure ({g * a} : Set G) := by
  have h1 : (Homeomorph.mulLeft g) b ∈ (Homeomorph.mulLeft g) '' closure ({a} : Set G) :=
    ⟨b, hb, rfl⟩
  rwa [Homeomorph.image_closure, Set.image_singleton] at h1

/-- The indiscrete normal subgroup $H = \overline{\{1\}} \cap (\overline{\{1\}})^{-1}$ of a
semitopological group $G$, consisting of all elements topologically indistinguishable from `1`. -/
def indiscreteKernelSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] : Subgroup G where
  carrier := closure ({1} : Set G) ∩ (closure ({1} : Set G))⁻¹
  one_mem' := ⟨subset_closure (Set.mem_singleton (1 : G)), by
    simpa using subset_closure (Set.mem_singleton (1 : G))⟩
  mul_mem' {a b} ha hb := by
    have h1a : (1 : G) ∈ closure ({a} : Set G) := by
      simpa using mulLeft_mem_closure a 1 a⁻¹ ha.2
    have h1b : (1 : G) ∈ closure ({b} : Set G) := by
      simpa using mulLeft_mem_closure b 1 b⁻¹ hb.2
    have ha_insep : Inseparable a 1 := inseparable_iff_mem_closure.2 ⟨ha.1, h1a⟩
    have hb_insep : Inseparable b 1 := inseparable_iff_mem_closure.2 ⟨hb.1, h1b⟩
    have hab_insep : Inseparable (a * b) 1 :=
      (hb_insep.map (continuous_const_mul a)).trans (by simpa using ha_insep)
    obtain ⟨hab1, h1ab⟩ := inseparable_iff_mem_closure.1 hab_insep
    refine ⟨hab1, ?_⟩
    have hinv : (a * b)⁻¹ * 1 ∈ closure ({(a * b)⁻¹ * (a * b)} : Set G) :=
      mulLeft_mem_closure (a * b)⁻¹ (a * b) 1 h1ab
    simpa using hinv
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

/-- Membership characterization for `indiscreteKernelSubgroup`. -/
@[simp, grind =]
theorem mem_indiscreteKernelSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {x : G} :
    x ∈ indiscreteKernelSubgroup G ↔
      x ∈ closure ({1} : Set G) ∧ x⁻¹ ∈ closure ({1} : Set G) :=
  Iff.rfl

/-- Equivalent characterization of `indiscreteKernelSubgroup` via `Inseparable x 1`. -/
theorem mem_indiscreteKernelSubgroup_iff_inseparable {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {x : G} :
    x ∈ indiscreteKernelSubgroup G ↔ Inseparable x 1 := by
  rw [mem_indiscreteKernelSubgroup_iff, inseparable_iff_mem_closure]
  refine and_congr_right fun _ ↦ ⟨fun hxinv ↦ ?_, fun h1x ↦ ?_⟩
  · simpa using mulLeft_mem_closure x 1 x⁻¹ hxinv
  · simpa using mulLeft_mem_closure x⁻¹ x 1 h1x

/-- **Theorem `\ref{t:rsa:1}` (normality)**: $H = \overline{\{1\}} \cap (\overline{\{1\}})^{-1}$
is a normal subgroup of any semitopological group $G$. -/
instance indiscreteKernelSubgroup_normal (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] : (indiscreteKernelSubgroup G).Normal where
  conj_mem n hn g := by
    rw [mem_indiscreteKernelSubgroup_iff_inseparable] at hn ⊢
    let conjHomeo : G ≃ₜ G := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have hconj : Inseparable (conjHomeo n) (conjHomeo 1) := hn.map conjHomeo.continuous
    simpa [conjHomeo, mul_assoc] using hconj

/-- **Theorem `\ref{t:rsa:1}` (indiscreteness)**:
$H = \overline{\{1\}} \cap (\overline{\{1\}})^{-1}$ has the indiscrete subspace topology. -/
instance indiscreteTopology_indiscreteKernelSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] : IndiscreteTopology (indiscreteKernelSubgroup G) := by
  refine ⟨TopologicalSpace.ext (funext fun S ↦ propext ⟨fun hSo ↦ ?_, fun hTop ↦ ?_⟩)⟩
  · rw [isOpen_induced_iff] at hSo
    obtain ⟨U, hUo, rfl⟩ := hSo
    rw [TopologicalSpace.isOpen_top_iff]
    by_cases h1U : (1 : G) ∈ U
    · right
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      have hinsep : Inseparable x 1 := mem_indiscreteKernelSubgroup_iff_inseparable.1 hx
      exact (hinsep.mem_open_iff hUo).2 h1U
    · left
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      have hinsep : Inseparable x 1 := mem_indiscreteKernelSubgroup_iff_inseparable.1 hx
      intro hxU
      exact h1U ((hinsep.mem_open_iff hUo).1 hxU)
  · rw [TopologicalSpace.isOpen_top_iff] at hTop
    rcases hTop with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ

/-- **Theorem `\ref{t:rsa:1}` (canonical homeomorphism $G / H \simeqₜ G_{T_0}$)**: for any
semitopological group $G$, the quotient group $G / H$ coincides homeomorphically with the $T_0$
separation quotient $G_{T_0}$. -/
noncomputable def quotientIndiscreteKernelHomeomorphSeparationQuotient (G : Type*) [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] :
    (G ⧸ indiscreteKernelSubgroup G) ≃ₜ SeparationQuotient G := by
  have hrel : ∀ a b : G,
      (QuotientGroup.leftRel (indiscreteKernelSubgroup G)) a b ↔ Inseparable a b := by
    intro a b
    rw [QuotientGroup.leftRel_apply, mem_indiscreteKernelSubgroup_iff_inseparable]
    constructor
    · intro h
      have h1 : Inseparable (a * (a⁻¹ * b)) (a * 1) := h.map (Homeomorph.mulLeft a).continuous
      simpa using h1.symm
    · intro h
      have h1 : Inseparable (a⁻¹ * a) (a⁻¹ * b) := h.map (Homeomorph.mulLeft a⁻¹).continuous
      simpa using h1.symm
  let e : (G ⧸ indiscreteKernelSubgroup G) ≃ SeparationQuotient G :=
    { toFun := Quotient.lift SeparationQuotient.mk fun a b hab ↦
        SeparationQuotient.mk_eq_mk.2 ((hrel a b).1 hab)
      invFun := SeparationQuotient.lift QuotientGroup.mk fun a b hab ↦
        Quotient.sound ((hrel a b).2 hab)
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      right_inv := SeparationQuotient.surjective_mk.forall.2 fun _ ↦ rfl }
  have hquot : Topology.IsQuotientMap (QuotientGroup.mk' (indiscreteKernelSubgroup G)) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := indiscreteKernelSubgroup G)).isQuotientMap
  have hcont1 : Continuous e :=
    hquot.continuous_iff.2 SeparationQuotient.continuous_mk
  have hcont2 : Continuous e.symm :=
    SeparationQuotient.isQuotientMap_mk.continuous_iff.2 hquot.continuous
  exact ⟨e, hcont1, hcont2⟩

/-- **Theorem `\ref{t:rsa:1}` (quotient group properties)**: for any semitopological group $G$,
the quotient group $G / H$ is a $T_0$ semitopological group and the quotient homomorphism
$G \to G / H$ preserves the topology. -/
theorem quotient_indiscreteKernel_properties (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    SeparatelyContinuousMul (G ⧸ indiscreteKernelSubgroup G) ∧
    T0Space (G ⧸ indiscreteKernelSubgroup G) ∧
    IsTopologyPreserving (QuotientGroup.mk' (indiscreteKernelSubgroup G)) := by
  have hpres : IsTopologyPreserving (QuotientGroup.mk' (indiscreteKernelSubgroup G)) := by
    rw [isTopologyPreserving_monoidHom_iff (QuotientGroup.mk'_surjective _)]
    refine ⟨?_, ?_⟩
    · exact (QuotientGroup.isOpenQuotientMap_mk (N := indiscreteKernelSubgroup G)).isQuotientMap
    · have hker : MonoidHom.ker (QuotientGroup.mk' (indiscreteKernelSubgroup G)) =
          indiscreteKernelSubgroup G := QuotientGroup.ker_mk' _
      rw [hker]
      infer_instance
  refine ⟨separatelyContinuousMul_of_isTopologyPreserving_monoidHom hpres, ?_, hpres⟩
  exact (quotientIndiscreteKernelHomeomorphSeparationQuotient G).symm.t0Space

/-- If $G$ is an $R_0$ semitopological group, then the quotient group $G / H$ by its indiscrete
kernel subgroup is a $T_1$ space. -/
theorem t1Space_quotient_indiscreteKernel_of_r0Space (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [R0Space G] :
    T1Space (G ⧸ indiscreteKernelSubgroup G) := by
  have _ : T1Space (SeparationQuotient G) :=
    (r0Space_iff_t1Space_separationQuotient G).1 inferInstance
  exact (quotientIndiscreteKernelHomeomorphSeparationQuotient G).symm.t1Space

/-- **Theorem `\ref{t:rsa:2}`**: if $G$ is a semitopological group and $H = \overline{\{1\}}$ is
compact, then $G$ is an $R_0$ space, $H = \overline{\{1\}} \cap (\overline{\{1\}})^{-1}$ is a
closed normal indiscrete subgroup, $G / H$ is a $T_1$ semitopological group, and the quotient
homomorphism $G \to G / H$ preserves the topology. -/
theorem r0Space_and_quotient_closure_one_of_isCompact (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (hComp : IsCompact (closure ({1} : Set G))) :
    R0Space G ∧
    IsClosed (indiscreteKernelSubgroup G : Set G) ∧
    closure ({1} : Set G) = (indiscreteKernelSubgroup G : Set G) ∧
    SeparatelyContinuousMul (G ⧸ indiscreteKernelSubgroup G) ∧
    T1Space (G ⧸ indiscreteKernelSubgroup G) ∧
    IsTopologyPreserving (QuotientGroup.mk' (indiscreteKernelSubgroup G)) := by
  have hR0 : R0Space G := by
    refine arkhangelskii_r0Space (TopologicalSpace.IsHomogeneous.of_separatelyContinuousMul G) ?_
    intro x
    have himg : (Homeomorph.mulLeft x) '' closure ({1} : Set G) = closure ({x} : Set G) := by
      rw [Homeomorph.image_closure, Set.image_singleton]
      simp
    rw [← himg]
    exact hComp.image (Homeomorph.mulLeft x).continuous
  have hcl_eq : closure ({1} : Set G) = (indiscreteKernelSubgroup G : Set G) := by
    ext x
    simp only [SetLike.mem_coe, mem_indiscreteKernelSubgroup_iff_inseparable,
      ← specializes_iff_mem_closure]
    exact ⟨fun hx ↦ hx.inseparable.symm, fun hx ↦ hx.symm.specializes⟩
  have hclosed : IsClosed (indiscreteKernelSubgroup G : Set G) := by
    rw [← hcl_eq]
    exact isClosed_closure
  obtain ⟨hsemi, _, hpres⟩ := quotient_indiscreteKernel_properties G
  have hT1 : T1Space (G ⧸ indiscreteKernelSubgroup G) := by
    have _ : T1Space (SeparationQuotient G) :=
      (r0Space_iff_t1Space_separationQuotient G).1 hR0
    exact (quotientIndiscreteKernelHomeomorphSeparationQuotient G).symm.t1Space
  exact ⟨hR0, hclosed, hcl_eq, hsemi, hT1, hpres⟩

end Papers.arxiv_2306_06241
