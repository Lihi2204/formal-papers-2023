module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v1), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08328.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weakly Hausdorff Spaces, Products, and the Arens--Fort Compactification

This module formalizes Section 2 (*Weakly Hausdorff*, `content.tex:181-356`) of Steven Clontz,
*Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v1`), proved under standard Lean axioms.

Starting from McCord's closed-compact-image characterization of weakly Hausdorff spaces, we prove:

1. The implication chain $\mathrm{KC} \Rightarrow wH \Rightarrow \mathrm{US}$, establishing
   $wH \Rightarrow \mathrm{US}$ by contraposition via the dyadic compact Hausdorff subspace
   $\{0\} \cup \{2^{-n} : n < \omega\} \subseteq \mathbb{R}$ and the singleton subspace $\{y\}$.
2. Hausdorffness of continuous images of compact Hausdorff spaces inside weakly Hausdorff spaces
    via normal separation of closed fibers and closed images of open-neighborhood complements.
3. Closure of the weakly Hausdorff property under arbitrary indexed and binary products, together
   with failure of $\mathrm{KC}$ on squares of compact non-Hausdorff spaces and the resulting
   witness `SpaceS31` (`OnePoint ℚ × OnePoint ℚ`) for $wH \wedge \neg \mathrm{KC}$.
4. Separation, anticompactness, infinite-neighborhood, and non-local-compactness properties of the
   Arens--Fort space `ArensFort` (S23), and the witness `SpaceS165` (`OnePoint ArensFort`) for
   $\mathrm{US} \wedge \neg wH$ via its non-closed compact Hausdorff punctured subspace
   $\omega^2 \cup \{\infty\}$.

## Main declarations

- `Papers.arxiv_2312_08328.uWeakHausdorffSpace_iff_isClosed_range`,
  `Papers.arxiv_2312_08328.weakHausdorffSpace_iff_isClosed_range`.
- `Papers.arxiv_2312_08328.uWeakHausdorffSpace_of_kcSpace`,
  `Papers.arxiv_2312_08328.weakHausdorffSpace_of_kcSpace`,
  `Papers.arxiv_2312_08328.usSpace_of_uWeakHausdorffSpace`,
  `Papers.arxiv_2312_08328.usSpace_of_weakHausdorffSpace`,
  `Papers.arxiv_2312_08328.kc_imp_weakHausdorff_imp_us`.
- `Papers.arxiv_2312_08328.t2Space_range_of_uWeakHausdorffSpace`,
  `Papers.arxiv_2312_08328.t2Space_range_of_weakHausdorffSpace`,
  `Papers.arxiv_2312_08328.uWeakHausdorffSpace_pi`,
  `Papers.arxiv_2312_08328.weakHausdorffSpace_pi`,
  `Papers.arxiv_2312_08328.uWeakHausdorffSpace_prod`,
  `Papers.arxiv_2312_08328.weakHausdorffSpace_prod`.
- `Papers.arxiv_2312_08328.not_kcSpace_prod_self_of_compactSpace_not_t2Space`,
  `Papers.arxiv_2312_08328.kcSpace_spaceS29`,
  `Papers.arxiv_2312_08328.weakHausdorffSpace_spaceS31`,
  `Papers.arxiv_2312_08328.not_kcSpace_spaceS31`,
  `Papers.arxiv_2312_08328.weakHausdorffSpace_and_not_kcSpace_spaceS31`.
- `Papers.arxiv_2312_08328.ArensFort.instT2Space`,
  `Papers.arxiv_2312_08328.ArensFort.instKCSpace`,
  `Papers.arxiv_2312_08328.ArensFort.instIsAnticompactSpace`,
  `Papers.arxiv_2312_08328.ArensFort.infinite_of_mem_nhds_z`,
  `Papers.arxiv_2312_08328.ArensFort.not_weaklyLocallyCompactSpace`,
  `Papers.arxiv_2312_08328.ArensFort.not_locallyCompactSpace`.
- `Papers.arxiv_2312_08328.SpaceS165.instUSSpace`,
  `Papers.arxiv_2312_08328.compactSpace_compl_singleton_z_spaceS165`,
  `Papers.arxiv_2312_08328.t2Space_compl_singleton_z_spaceS165`,
  `Papers.arxiv_2312_08328.not_isClosed_compl_singleton_z_spaceS165`,
  `Papers.arxiv_2312_08328.not_weakHausdorffSpace_spaceS165`,
  `Papers.arxiv_2312_08328.usSpace_and_not_weakHausdorffSpace_spaceS165`.

## Source correspondence

- `content.tex:186-191` (Definition P143): `uWeakHausdorffSpace_iff_isClosed_range`,
  `weakHausdorffSpace_iff_isClosed_range`.
- `content.tex:197-235` ($\mathrm{KC} \Rightarrow wH \Rightarrow \mathrm{US}$):
  `uWeakHausdorffSpace_of_kcSpace`, `weakHausdorffSpace_of_kcSpace`,
  `usSpace_of_uWeakHausdorffSpace`, `usSpace_of_weakHausdorffSpace`,
  `kc_imp_weakHausdorff_imp_us`.
- `content.tex:244-274`: `t2Space_range_of_uWeakHausdorffSpace`,
  `t2Space_range_of_weakHausdorffSpace`.
- `content.tex:276-296` (productivity of $wH$): `uWeakHausdorffSpace_pi`,
  `weakHausdorffSpace_pi`, `uWeakHausdorffSpace_prod`, `weakHausdorffSpace_prod`.
- `content.tex:298-309`:
  `not_kcSpace_prod_self_of_compactSpace_not_t2Space`.
- `content.tex:311-322`: `kcSpace_spaceS29`, `weakHausdorffSpace_spaceS29`,
  `not_t2Space_spaceS29`, `weakHausdorffSpace_spaceS31`, `not_kcSpace_spaceS31`,
  `weakHausdorffSpace_and_not_kcSpace_spaceS31`.
- `content.tex:327-336`: `ArensFort.instT2Space`, `ArensFort.instKCSpace`,
  `ArensFort.instIsAnticompactSpace`, `ArensFort.infinite_of_mem_nhds_z`,
  `ArensFort.not_weaklyLocallyCompactSpace`, `ArensFort.not_locallyCompactSpace`.
- `content.tex:338-355` (S165): `SpaceS165.instUSSpace`,
  `compactSpace_compl_singleton_z_spaceS165`, `t2Space_compl_singleton_z_spaceS165`,
  `not_isClosed_compl_singleton_z_spaceS165`, `not_weakHausdorffSpace_spaceS165`,
  `usSpace_and_not_weakHausdorffSpace_spaceS165`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open Filter Set TopologicalSpace Topology
open scoped OnePoint

universe u v w

/-! ### 1. Weakly Hausdorff Spaces and $\mathrm{KC} \Rightarrow wH \Rightarrow \mathrm{US}$ -/

/-- Unbundled characterization of `UWeakHausdorffSpace.{u} Y`: the continuous image in $Y$ of any
compact Hausdorff space in `Type u` is closed in $Y$. -/
theorem uWeakHausdorffSpace_iff_isClosed_range (Y : Type v) [TopologicalSpace Y] :
    UWeakHausdorffSpace.{u} Y ↔
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : K → Y),
        Continuous f → IsClosed (Set.range f) :=
  ⟨fun h K _ _ _ f hf ↦ h.isClosed_range (CompHaus.of K) ⟨f, hf⟩,
   fun h ↦ ⟨fun K f ↦ h K f f.continuous⟩⟩

/-- Unbundled same-universe characterization of `WeakHausdorffSpace Y`: the continuous image in $Y$
of any compact Hausdorff space in `Type u` is closed in $Y$. -/
theorem weakHausdorffSpace_iff_isClosed_range (Y : Type u) [TopologicalSpace Y] :
    WeakHausdorffSpace Y ↔
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : K → Y),
        Continuous f → IsClosed (Set.range f) :=
  uWeakHausdorffSpace_iff_isClosed_range Y

/-- Every $\mathrm{KC}$-space is `u`-weakly Hausdorff: the continuous image of any compact space is
compact, and compact subsets of a $\mathrm{KC}$-space are closed. -/
theorem uWeakHausdorffSpace_of_kcSpace {Y : Type v} [TopologicalSpace Y] [KCSpace Y] :
    UWeakHausdorffSpace.{u} Y :=
  (uWeakHausdorffSpace_iff_isClosed_range Y).mpr fun _ _ _ _ _ hf ↦
    KCSpace.isClosed_of_isCompact (isCompact_range hf)

/-- Same-universe specialization: every $\mathrm{KC}$-space is weakly Hausdorff. -/
theorem weakHausdorffSpace_of_kcSpace {Y : Type u} [TopologicalSpace Y] [KCSpace Y] :
    WeakHausdorffSpace Y :=
  uWeakHausdorffSpace_of_kcSpace.{u}

/-- The dyadic sequence $n \mapsto 2^{-n}$ in $\mathbb{R}$. -/
private noncomputable def dyadicTerm (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ n

private theorem dyadicTerm_pos (n : ℕ) : 0 < dyadicTerm n := by
  dsimp only [dyadicTerm]
  positivity

private theorem dyadicTerm_strictAnti : StrictAnti dyadicTerm :=
  pow_right_strictAnti₀ (by norm_num) (by norm_num)

private theorem tendsto_dyadicTerm : Tendsto dyadicTerm atTop (𝓝 (0 : ℝ)) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The compact Hausdorff subspace $\{0\} \cup \{2^{-n} : n \in \mathbb{N}\}$ of $\mathbb{R}$. -/
private noncomputable def dyadicCompactSet : Set ℝ :=
  insert (0 : ℝ) (Set.range dyadicTerm)

private theorem isCompact_dyadicCompactSet : IsCompact dyadicCompactSet :=
  tendsto_dyadicTerm.isCompact_insert_range

private theorem isOpen_singleton_dyadicTerm (n : ℕ) :
    IsOpen ({⟨dyadicTerm n, Or.inr ⟨n, rfl⟩⟩} : Set dyadicCompactSet) := by
  let hi : ℝ := if n = 0 then 2 else dyadicTerm (n - 1)
  let U : Set ℝ := Set.Ioo (dyadicTerm (n + 1)) hi
  rw [isOpen_induced_iff]
  refine ⟨U, isOpen_Ioo, ?_⟩
  ext ⟨r, hr⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, U, Set.mem_Ioo]
  constructor
  · rintro ⟨hlo, hhi⟩
    rcases hr with rfl | ⟨m, rfl⟩
    · exact False.elim (lt_asymm (dyadicTerm_pos (n + 1)) hlo)
    · have hmn : m ≤ n := by
        by_contra hlt
        have hle : dyadicTerm m ≤ dyadicTerm (n + 1) :=
          dyadicTerm_strictAnti.antitone (Nat.succ_le_of_lt (not_le.mp hlt))
        exact not_le_of_gt hlo hle
      have hnm : n ≤ m := by
        by_contra hlt
        have hn_pos : 0 < n := Nat.zero_lt_of_lt (not_le.mp hlt)
        have hhi_eq : hi = dyadicTerm (n - 1) :=
          ite_eq_right_iff.mpr fun h0 ↦ False.elim (Nat.ne_of_gt hn_pos h0)
        rw [hhi_eq] at hhi
        have hm_le : m ≤ n - 1 := Nat.le_sub_one_of_lt (not_le.mp hlt)
        exact not_le_of_gt hhi (dyadicTerm_strictAnti.antitone hm_le)
      rw [le_antisymm hmn hnm]
  · rintro rfl
    refine ⟨dyadicTerm_strictAnti (Nat.lt_succ_self n), ?_⟩
    dsimp only [hi]
    split_ifs with hn
    · subst hn
      norm_num [dyadicTerm]
    · exact dyadicTerm_strictAnti (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos)

/-- If $b_n \to x$ and $b_n \to y$ in a `u`-weakly Hausdorff space $Y$ with $b_n \neq y$ for all
$n$, then $x = y$, proved via $X = \{0\} \cup \{2^{-n} : n < \omega\} \subseteq \mathbb{R}$. -/
private theorem eq_of_tendsto_of_forall_ne {Y : Type v} [TopologicalSpace Y]
    [UWeakHausdorffSpace.{u} Y] {b : ℕ → Y} {x y : Y} (hx : Tendsto b atTop (𝓝 x))
    (hy : Tendsto b atTop (𝓝 y)) (hne : ∀ n : ℕ, b n ≠ y) : x = y := by
  classical
  by_contra hxy
  have _ : CompactSpace dyadicCompactSet :=
    isCompact_iff_compactSpace.mp isCompact_dyadicCompactSet
  let idx : ℝ → ℕ := fun r ↦
    if h : ∃ n : ℕ, dyadicTerm n = r then Classical.choose h else 0
  let f₀ : dyadicCompactSet → Y := fun z ↦ if z.1 = 0 then x else b (idx z.1)
  have hf₀_zero : f₀ ⟨0, Or.inl rfl⟩ = x :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  have hf₀_term : ∀ n : ℕ, f₀ ⟨dyadicTerm n, Or.inr ⟨n, rfl⟩⟩ = b n := fun n ↦ by
    have hex : ∃ m : ℕ, dyadicTerm m = dyadicTerm n := ⟨n, rfl⟩
    have hidx : idx (dyadicTerm n) = n := by
      dsimp only [idx]
      split_ifs
      exact dyadicTerm_strictAnti.injective (Classical.choose_spec hex)
    have hite : f₀ ⟨dyadicTerm n, Or.inr ⟨n, rfl⟩⟩ = b (idx (dyadicTerm n)) :=
      ite_eq_right_iff.mpr fun h0 ↦ False.elim (ne_of_gt (dyadicTerm_pos n) h0)
    rw [hite, hidx]
  have hf₀_cont : Continuous f₀ := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases z with ⟨r, rfl | ⟨n, rfl⟩⟩
    · rw [ContinuousAt, hf₀_zero, tendsto_def]
      intro V hV
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hx hV)
      have hopen : IsOpen ((Subtype.val : dyadicCompactSet → ℝ) ⁻¹' Set.Iio (dyadicTerm N)) :=
        isOpen_Iio.preimage continuous_subtype_val
      have hmem0 : (⟨0, Or.inl rfl⟩ : dyadicCompactSet) ∈
          (Subtype.val : dyadicCompactSet → ℝ) ⁻¹' Set.Iio (dyadicTerm N) :=
        dyadicTerm_pos N
      refine Filter.mem_of_superset (hopen.mem_nhds hmem0) ?_
      rintro ⟨s, rfl | ⟨m, rfl⟩⟩ hs
      · rw [Set.mem_preimage, hf₀_zero]
        exact mem_of_mem_nhds hV
      · rw [Set.mem_preimage, hf₀_term]
        have hlt : N < m := by
          by_contra hle
          exact not_le_of_gt (Set.mem_Iio.mp hs) (dyadicTerm_strictAnti.antitone (not_lt.mp hle))
        exact hN m hlt.le
    · rw [ContinuousAt, tendsto_def]
      intro V hV
      refine Filter.mem_of_superset
        ((isOpen_singleton_dyadicTerm n).mem_nhds (Set.mem_singleton _)) ?_
      intro w hw
      rw [Set.mem_preimage, Set.mem_singleton_iff.mp hw]
      exact mem_of_mem_nhds hV
  let K : Type u := ULift.{u} dyadicCompactSet
  let f : K → Y := f₀ ∘ ULift.down
  have hcl : IsClosed (Set.range f) :=
    (uWeakHausdorffSpace_iff_isClosed_range Y).mp inferInstance K f
      (hf₀_cont.comp continuous_uliftDown)
  have hb_mem : ∀ n : ℕ, b n ∈ Set.range f := fun n ↦
    ⟨ULift.up ⟨dyadicTerm n, Or.inr ⟨n, rfl⟩⟩, hf₀_term n⟩
  have hy_mem : y ∈ Set.range f := hcl.mem_of_tendsto hy (Filter.Eventually.of_forall hb_mem)
  rcases hy_mem with ⟨⟨⟨s, rfl | ⟨n, rfl⟩⟩⟩, hfy⟩
  · change f₀ ⟨0, Or.inl rfl⟩ = y at hfy
    exact hxy (hf₀_zero ▸ hfy)
  · change f₀ ⟨dyadicTerm n, Or.inr ⟨n, rfl⟩⟩ = y at hfy
    exact hne n (hf₀_term n ▸ hfy)

/-- Every `u`-weakly Hausdorff space is a $\mathrm{US}$-space, proved by contraposition: either the
terms distinct from $y$ form an infinite subsequence (reducing to the dyadic compact space
$\{0\} \cup \{2^{-n}\}$) or $a_n = y$ cofinitely often (in which case $\{y\}$ is a non-closed
compact Hausdorff subspace with limit point $x$). -/
theorem usSpace_of_uWeakHausdorffSpace {Y : Type v} [TopologicalSpace Y]
    [UWeakHausdorffSpace.{u} Y] : USSpace Y where
  eq_of_tendsto a x y hx hy := by
    classical
    by_cases hinf : ({n : ℕ | a n ≠ y}).Infinite
    · obtain ⟨ψ, hψ_mono, hψ_ne⟩ :=
        extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr hinf)
      exact eq_of_tendsto_of_forall_ne.{u} (hx.comp hψ_mono.tendsto_atTop)
        (hy.comp hψ_mono.tendsto_atTop) hψ_ne
    · have hfin : ({n : ℕ | a n ≠ y}).Finite := Set.not_infinite.mp hinf
      have hev_eq : ∀ᶠ n in atTop, a n ∈ ({y} : Set Y) := by
        rw [eventually_atTop]
        obtain ⟨N, hN⟩ := hfin.bddAbove
        refine ⟨N + 1, fun n hn ↦ ?_⟩
        by_contra hne
        exact (Nat.lt_succ_self N).not_ge (hn.trans (hN hne))
      let g : PUnit.{u + 1} → Y := fun _ ↦ y
      have hrange : Set.range g = ({y} : Set Y) := Set.range_const
      have hy_closed : IsClosed ({y} : Set Y) :=
        hrange ▸ (uWeakHausdorffSpace_iff_isClosed_range Y).mp inferInstance PUnit.{u + 1} g
          continuous_const
      exact Set.mem_singleton_iff.mp (hy_closed.mem_of_tendsto hx hev_eq)

/-- Same-universe specialization: every weakly Hausdorff space is a $\mathrm{US}$-space. -/
theorem usSpace_of_weakHausdorffSpace {Y : Type u} [TopologicalSpace Y] [WeakHausdorffSpace Y] :
    USSpace Y :=
  usSpace_of_uWeakHausdorffSpace.{u}

/-- Combined implication chain $\mathrm{KC} \Rightarrow wH \Rightarrow \mathrm{US}$. -/
theorem kc_imp_weakHausdorff_imp_us (Y : Type u) [TopologicalSpace Y] :
    (KCSpace Y → WeakHausdorffSpace Y) ∧ (WeakHausdorffSpace Y → USSpace Y) :=
  ⟨fun _ ↦ weakHausdorffSpace_of_kcSpace, fun _ ↦ usSpace_of_weakHausdorffSpace⟩

/-! ### 2. Continuous Images of Compact Hausdorff Spaces and Products of $wH$ Spaces -/

/-- The continuous image `Set.range f` of a compact Hausdorff space `X : Type u` in a `u`-weakly
Hausdorff space `Y` is Hausdorff (`T2Space`), proved by separating closed fibers in the normal
space `X` and taking complements of closed images of `X \ U₀` and `X \ U₁`. -/
theorem t2Space_range_of_uWeakHausdorffSpace {X : Type u} {Y : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [UWeakHausdorffSpace.{u} Y] {f : X → Y}
    (hf : Continuous f) : T2Space (Set.range f) where
  t2 y₀ y₁ hne := by
    have _ : USSpace Y := usSpace_of_uWeakHausdorffSpace.{u}
    have hA₀ : IsClosed (f ⁻¹' {y₀.1}) := isClosed_singleton.preimage hf
    have hA₁ : IsClosed (f ⁻¹' {y₁.1}) := isClosed_singleton.preimage hf
    have hdisjA : Disjoint (f ⁻¹' {y₀.1}) (f ⁻¹' {y₁.1}) :=
      Set.disjoint_left.mpr fun x hx₀ hx₁ ↦
        hne (Subtype.ext ((Set.mem_singleton_iff.mp hx₀).symm.trans (Set.mem_singleton_iff.mp hx₁)))
    obtain ⟨U₀, U₁, hU₀o, hU₁o, hsub₀, hsub₁, hdisjU⟩ := normal_separation hA₀ hA₁ hdisjA
    have hcl_compl : ∀ {U : Set X}, IsOpen U → IsClosed (f '' Uᶜ) := fun {U} hUo ↦ by
      have _ : CompactSpace (Uᶜ : Set X) :=
        isCompact_iff_compactSpace.mp hUo.isClosed_compl.isCompact
      have heq : f '' Uᶜ = Set.range (f ∘ (Subtype.val : (Uᶜ : Set X) → X)) := by ext; simp
      exact heq ▸ (uWeakHausdorffSpace_iff_isClosed_range Y).mp inferInstance (Uᶜ : Set X)
        (f ∘ Subtype.val) (hf.comp continuous_subtype_val)
    refine ⟨Subtype.val ⁻¹' (f '' U₀ᶜ)ᶜ, Subtype.val ⁻¹' (f '' U₁ᶜ)ᶜ,
      (hcl_compl hU₀o).isOpen_compl.preimage continuous_subtype_val,
      (hcl_compl hU₁o).isOpen_compl.preimage continuous_subtype_val,
      fun ⟨x, hxU₀c, hfx⟩ ↦ hxU₀c (hsub₀ hfx),
      fun ⟨x, hxU₁c, hfx⟩ ↦ hxU₁c (hsub₁ hfx),
      Set.disjoint_left.mpr fun z hz₀ hz₁ ↦ ?_⟩
    obtain ⟨x, hfx⟩ := z.2
    exact Set.disjoint_left.mp hdisjU (by by_contra hx; exact hz₀ ⟨x, hx, hfx⟩)
      (by by_contra hx; exact hz₁ ⟨x, hx, hfx⟩)

/-- Same-universe specialization: the continuous image of a compact Hausdorff space in a weakly
Hausdorff space is Hausdorff (`T2Space`). -/
theorem t2Space_range_of_weakHausdorffSpace {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [WeakHausdorffSpace Y] {f : X → Y} (hf : Continuous f) :
    T2Space (Set.range f) :=
  t2Space_range_of_uWeakHausdorffSpace.{u} hf

/-- Arbitrary indexed products of `u`-weakly Hausdorff spaces are `u`-weakly Hausdorff, proved via
the closed compact Hausdorff product $Z = \prod_i \pi_i(f(X))$ containing $f(X)$. -/
theorem uWeakHausdorffSpace_pi {ι : Type w} {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)]
    [∀ i, UWeakHausdorffSpace.{u} (Y i)] : UWeakHausdorffSpace.{u} (∀ i, Y i) := by
  rw [uWeakHausdorffSpace_iff_isClosed_range]
  intro X _ _ _ f hf
  let C : ∀ i, Set (Y i) := fun i ↦ Set.range fun x ↦ f x i
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    (uWeakHausdorffSpace_iff_isClosed_range (Y i)).mp inferInstance X (fun x ↦ f x i)
      ((continuous_apply i).comp hf)
  have _ : ∀ i, T2Space (C i) := fun i ↦
    t2Space_range_of_uWeakHausdorffSpace ((continuous_apply i).comp hf)
  let Z : Set (∀ i, Y i) := Set.univ.pi C
  have hZ_closed : IsClosed Z := isClosed_set_pi fun i _ ↦ hC_closed i
  have _ : T2Space Z :=
    T2Space.of_injective_continuous
      (f := fun (z : Z) i ↦ (⟨z.1 i, z.2 i (Set.mem_univ i)⟩ : C i))
      (fun _ _ hz ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hz i)))
      (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
  let fZ : X → Z := fun x ↦ ⟨f x, fun i _ ↦ ⟨x, rfl⟩⟩
  have himg : Set.range f = Subtype.val '' Set.range fZ := by ext; simp [fZ]
  exact himg ▸ hZ_closed.isClosedEmbedding_subtypeVal.isClosedMap _
    (isCompact_range (hf.subtype_mk _)).isClosed

/-- Same-universe specialization: arbitrary products of weakly Hausdorff spaces are weakly
Hausdorff. -/
theorem weakHausdorffSpace_pi {ι : Type u} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    [∀ i, WeakHausdorffSpace (Y i)] : WeakHausdorffSpace (∀ i, Y i) :=
  uWeakHausdorffSpace_pi.{u}

/-- Binary products of `u`-weakly Hausdorff spaces are `u`-weakly Hausdorff. -/
theorem uWeakHausdorffSpace_prod {Y₁ : Type v} {Y₂ : Type w} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [UWeakHausdorffSpace.{u} Y₁] [UWeakHausdorffSpace.{u} Y₂] :
    UWeakHausdorffSpace.{u} (Y₁ × Y₂) := by
  rw [uWeakHausdorffSpace_iff_isClosed_range]
  intro X _ _ _ f hf
  let C₁ : Set Y₁ := Set.range (Prod.fst ∘ f)
  let C₂ : Set Y₂ := Set.range (Prod.snd ∘ f)
  have hC₁ : IsClosed C₁ :=
    (uWeakHausdorffSpace_iff_isClosed_range Y₁).mp inferInstance X (Prod.fst ∘ f)
      (continuous_fst.comp hf)
  have hC₂ : IsClosed C₂ :=
    (uWeakHausdorffSpace_iff_isClosed_range Y₂).mp inferInstance X (Prod.snd ∘ f)
      (continuous_snd.comp hf)
  have _ : T2Space C₁ := t2Space_range_of_uWeakHausdorffSpace (continuous_fst.comp hf)
  have _ : T2Space C₂ := t2Space_range_of_uWeakHausdorffSpace (continuous_snd.comp hf)
  have _ : T2Space (C₁ ×ˢ C₂) := (Homeomorph.Set.prod C₁ C₂).isEmbedding.t2Space
  let fZ : X → C₁ ×ˢ C₂ := fun x ↦ ⟨f x, ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩⟩
  have himg : Set.range f = Subtype.val '' Set.range fZ := by ext; simp [fZ]
  exact himg ▸ (hC₁.prod hC₂).isClosedEmbedding_subtypeVal.isClosedMap _
    (isCompact_range (hf.subtype_mk _)).isClosed

/-- Same-universe specialization: binary products of weakly Hausdorff spaces are weakly Hausdorff.
-/
theorem weakHausdorffSpace_prod {Y₁ Y₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [WeakHausdorffSpace Y₁] [WeakHausdorffSpace Y₂] : WeakHausdorffSpace (Y₁ × Y₂) :=
  uWeakHausdorffSpace_prod.{u}

/-! ### 3. Squares of Compact Non-Hausdorff Spaces and Counterexample S31 -/

/-- The square $X \times X$ of any compact non-Hausdorff space $X$ is not a $\mathrm{KC}$-space,
because `Set.diagonal X` is homeomorphic to $X$ (hence compact) yet not closed when $X$ is not
Hausdorff. -/
theorem not_kcSpace_prod_self_of_compactSpace_not_t2Space {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (hX : ¬ T2Space X) : ¬ KCSpace (X × X) := by
  intro hkc
  let diagHomeo : X ≃ₜ Set.diagonal X :=
    { toFun := fun x ↦ ⟨(x, x), Set.mem_diagonal x⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        simp only [Set.mem_diagonal_iff] at hab
        subst hab
        rfl
      continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have _ : CompactSpace (Set.diagonal X) := diagHomeo.compactSpace
  have hdiag_comp : IsCompact (Set.diagonal X) := isCompact_iff_compactSpace.mpr inferInstance
  exact hX (t2_iff_isClosed_diagonal.mpr (hkc.isClosed_of_isCompact hdiag_comp))

/-- Counterexample S29 (`OnePoint ℚ`) is a $\mathrm{KC}$-space. -/
theorem kcSpace_spaceS29 : KCSpace SpaceS29 :=
  ⟨fun _ hC ↦ OnePoint.isClosed_of_isCompact hC⟩

/-- Counterexample S29 (`OnePoint ℚ`) is weakly Hausdorff. -/
theorem weakHausdorffSpace_spaceS29 : WeakHausdorffSpace SpaceS29 := by
  have _ : KCSpace SpaceS29 := kcSpace_spaceS29
  exact weakHausdorffSpace_of_kcSpace

/-- Counterexample S29 (`OnePoint ℚ`) is not Hausdorff (`¬ T2Space`). -/
theorem not_t2Space_spaceS29 : ¬ T2Space SpaceS29 :=
  OnePoint.not_t2Space_rat

/-- Counterexample S31 (`OnePoint ℚ × OnePoint ℚ`) is weakly Hausdorff, as the square of the weakly
Hausdorff space `SpaceS29`. -/
theorem weakHausdorffSpace_spaceS31 : WeakHausdorffSpace SpaceS31 := by
  have _ : WeakHausdorffSpace SpaceS29 := weakHausdorffSpace_spaceS29
  exact weakHausdorffSpace_prod

/-- Counterexample S31 (`OnePoint ℚ × OnePoint ℚ`) is not a $\mathrm{KC}$-space, since `SpaceS29`
is compact and non-Hausdorff. -/
theorem not_kcSpace_spaceS31 : ¬ KCSpace SpaceS31 :=
  not_kcSpace_prod_self_of_compactSpace_not_t2Space not_t2Space_spaceS29

/-- Counterexample S31 (`OnePoint ℚ × OnePoint ℚ`) separates weakly Hausdorff spaces from
$\mathrm{KC}$-spaces. -/
theorem weakHausdorffSpace_and_not_kcSpace_spaceS31 :
    WeakHausdorffSpace SpaceS31 ∧ ¬ KCSpace SpaceS31 :=
  ⟨weakHausdorffSpace_spaceS31, not_kcSpace_spaceS31⟩

/-! ### 4. The Arens--Fort Space (S23) -/

private theorem ArensFort.isClosed_singleton_grid (c r : ℕ) :
    IsClosed ({ArensFort.grid c r} : Set ArensFort) := by
  rw [← isOpen_compl_iff, ArensFort.isOpen_iff]
  intro _
  let S : Set ArensFort := ({ArensFort.grid c r} : Set ArensFort)ᶜ
  have heq : {c' : ℕ | {r' : ℕ | ArensFort.grid c' r' ∉ S}.Infinite} = ∅ := by
    ext c'
    simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_not,
      Set.mem_empty_iff_false, iff_false]
    refine Set.Finite.not_infinite ((Set.finite_singleton r).subset fun r' hr' ↦ ?_)
    cases hr'
    rfl
  rw [heq]
  exact Set.finite_empty

/-- The Arens--Fort space `ArensFort` (S23) is Hausdorff (`T2Space`), since every grid singleton
`{grid c r}` is clopen. -/
instance ArensFort.instT2Space : T2Space ArensFort where
  t2 x y hne := by
    rcases x with ⟨c₁, r₁⟩ | _
    · exact ⟨{ArensFort.grid c₁ r₁}, ({ArensFort.grid c₁ r₁})ᶜ,
        ArensFort.isOpen_singleton_grid c₁ r₁,
        (ArensFort.isClosed_singleton_grid c₁ r₁).isOpen_compl,
        rfl, fun hy ↦ hne hy.symm, disjoint_compl_right⟩
    · rcases y with ⟨c₂, r₂⟩ | _
      · exact ⟨({ArensFort.grid c₂ r₂})ᶜ, {ArensFort.grid c₂ r₂},
          (ArensFort.isClosed_singleton_grid c₂ r₂).isOpen_compl,
          ArensFort.isOpen_singleton_grid c₂ r₂,
          hne, rfl, disjoint_compl_left⟩
      · exact False.elim (hne rfl)

/-- The Arens--Fort space `ArensFort` (S23) is a $\mathrm{KC}$-space. -/
instance ArensFort.instKCSpace : KCSpace ArensFort := inferInstance

private theorem ArensFort.finite_of_isCompact_of_notMem_z {D : Set ArensFort} (hD : IsCompact D)
    (hz : ArensFort.z ∉ D) : D.Finite := by
  have hopen_pt : ∀ x : D, IsOpen ({x.1} : Set ArensFort) := by
    rintro ⟨x, hxD⟩
    rcases x with ⟨c, r⟩ | _
    · exact ArensFort.isOpen_singleton_grid c r
    · exact False.elim (hz hxD)
  have hcov : D ⊆ ⋃ x : D, ({x.1} : Set ArensFort) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover (fun x : D ↦ ({x.1} : Set ArensFort)) hopen_pt hcov
  refine ((t.image Subtype.val) : Set ArensFort).toFinite.subset fun y hy ↦ ?_
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
  rw [Set.mem_singleton_iff.mp hyx]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hxt)

/-- The Arens--Fort space `ArensFort` (S23) is anticompact: every compact subset is finite. -/
instance ArensFort.instIsAnticompactSpace : IsAnticompactSpace ArensFort where
  finite_of_isCompact K hK := by
    classical
    have hcol_closed : ∀ c : ℕ, IsClosed (Set.range (ArensFort.grid c)) := fun c ↦ by
      rw [← isOpen_compl_iff, ArensFort.isOpen_iff]
      intro _
      refine (Set.finite_singleton c).subset fun c' hc' ↦ ?_
      by_contra hne
      apply hc'
      have hemp : {r : ℕ | ArensFort.grid c' r ∉ (Set.range (ArensFort.grid c))ᶜ} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_not,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨r₀, hr₀⟩
        exact hne (ArensFort.grid.inj hr₀).1.symm
      rw [hemp]
      exact Set.finite_empty
    have hcol_fin : ∀ c : ℕ, (K ∩ Set.range (ArensFort.grid c)).Finite := fun c ↦
      ArensFort.finite_of_isCompact_of_notMem_z (hK.inter_right (hcol_closed c))
        fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h
    let Cols : Set ℕ := {c : ℕ | ∃ r : ℕ, ArensFort.grid c r ∈ K}
    let D : Set ArensFort :=
      Set.range fun c : Cols ↦ ArensFort.grid c.1 (Classical.choose c.2)
    have hD_closed : IsClosed D := by
      rw [← isOpen_compl_iff, ArensFort.isOpen_iff]
      intro _
      have hemp : {c : ℕ | {r : ℕ | ArensFort.grid c r ∉ Dᶜ}.Infinite} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not,
          Set.mem_empty_iff_false, iff_false]
        by_cases hc : c ∈ Cols
        · refine Set.Finite.not_infinite
            ((Set.finite_singleton (Classical.choose hc)).subset fun r hr ↦ ?_)
          rcases hr with ⟨c', hc'⟩
          have hceq : c'.1 = c := (ArensFort.grid.inj hc').1
          have hsub : c' = ⟨c, hc⟩ := Subtype.ext hceq
          subst hsub
          exact (ArensFort.grid.inj hc').2.symm
        · refine Set.Finite.not_infinite (Set.finite_empty.subset fun r hr ↦ ?_)
          rcases hr with ⟨c', hc'⟩
          exact hc ((ArensFort.grid.inj hc').1 ▸ c'.2)
      rw [hemp]
      exact Set.finite_empty
    have hD_sub : D ⊆ K := by rintro _ ⟨c, rfl⟩; exact Classical.choose_spec c.2
    have hD_fin : D.Finite :=
      ArensFort.finite_of_isCompact_of_notMem_z (hK.of_isClosed_subset hD_closed hD_sub)
        fun ⟨_, h⟩ ↦ by cases h
    have hCols_fin : Cols.Finite := by
      have _ : Finite D := hD_fin.to_subtype
      let toD : Cols → D := fun c ↦ ⟨ArensFort.grid c.1 (Classical.choose c.2), c, rfl⟩
      have hinj : Function.Injective toD :=
        fun c₁ c₂ h ↦ Subtype.ext (ArensFort.grid.inj (congrArg Subtype.val h)).1
      have _ : Finite Cols := Finite.of_injective toD hinj
      exact Set.toFinite Cols
    have hK_sub : K ⊆ insert ArensFort.z (⋃ c ∈ Cols, (K ∩ Set.range (ArensFort.grid c))) := by
      intro x hx
      rcases x with ⟨c, r⟩ | _
      · exact Or.inr (Set.mem_biUnion ⟨r, hx⟩ ⟨hx, r, rfl⟩)
      · exact Or.inl rfl
    exact ((hCols_fin.biUnion fun c _ ↦ hcol_fin c).insert ArensFort.z).subset hK_sub

/-- Every neighborhood of the distinguished point `ArensFort.z` in `ArensFort` is infinite. -/
theorem ArensFort.infinite_of_mem_nhds_z {U : Set ArensFort} (hU : U ∈ 𝓝 ArensFort.z) :
    U.Infinite := by
  obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
  have hbad_fin : {c : ℕ | {r : ℕ | ArensFort.grid c r ∉ V}.Infinite}.Finite :=
    ArensFort.isOpen_iff.mp hVo hzV
  obtain ⟨c₀, hc₀⟩ := hbad_fin.infinite_compl.nonempty
  have hrow_fin : {r : ℕ | ArensFort.grid c₀ r ∉ V}.Finite := Set.not_infinite.mp hc₀
  have hrow_inf : {r : ℕ | ArensFort.grid c₀ r ∈ V}.Infinite := by
    have hcompl : ({r : ℕ | ArensFort.grid c₀ r ∉ V})ᶜ = {r : ℕ | ArensFort.grid c₀ r ∈ V} := by
      ext r; simp
    exact hcompl ▸ hrow_fin.infinite_compl
  have hinj : Function.Injective (ArensFort.grid c₀) :=
    fun _ _ h ↦ (ArensFort.grid.inj h).2
  exact (hrow_inf.image hinj.injOn).mono (by rintro _ ⟨r, hr, rfl⟩; exact hVU hr)

/-- The singleton `{ArensFort.z}` is not open in `ArensFort`. -/
theorem ArensFort.not_isOpen_singleton_z : ¬ IsOpen ({ArensFort.z} : Set ArensFort) := fun h ↦
  (Set.finite_singleton ArensFort.z).not_infinite
    (ArensFort.infinite_of_mem_nhds_z (h.mem_nhds rfl))

/-- `ArensFort` (S23) is not weakly locally compact: every compact subset is finite while every
neighborhood of `ArensFort.z` is infinite. -/
theorem ArensFort.not_weaklyLocallyCompactSpace : ¬ WeaklyLocallyCompactSpace ArensFort := by
  intro _
  obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds ArensFort.z
  exact (IsAnticompactSpace.finite_of_isCompact hKcomp).not_infinite
    (ArensFort.infinite_of_mem_nhds_z hKnhds)

/-- `ArensFort` (S23) is not locally compact (`¬ LocallyCompactSpace`). -/
theorem ArensFort.not_locallyCompactSpace : ¬ LocallyCompactSpace ArensFort := fun _ ↦
  ArensFort.not_weaklyLocallyCompactSpace inferInstance

/-! ### 5. Counterexample S165 (`OnePoint ArensFort`): $\mathrm{US}$ yet Not Weakly Hausdorff -/

/-- Counterexample S165 (`OnePoint ArensFort`) is a $\mathrm{US}$-space, as the Alexandroff
one-point compactification of the $\mathrm{KC}$-space `ArensFort`. -/
instance SpaceS165.instUSSpace : USSpace SpaceS165 :=
  KCSpace.onePoint_usSpace

/-- The punctured subspace $\omega^2 \cup \{\infty\} = \{z\}^c$ of `SpaceS165` is compact, since
every open neighborhood of $\infty$ in `OnePoint ArensFort` omits a compact (hence finite) subset
of `ArensFort`. -/
theorem compactSpace_compl_singleton_z_spaceS165 :
    CompactSpace ({((ArensFort.z : ArensFort) : SpaceS165)}ᶜ : Set SpaceS165) := by
  classical
  let S : Set SpaceS165 := {((ArensFort.z : ArensFort) : SpaceS165)}ᶜ
  refine isCompact_iff_compactSpace.mp (isCompact_iff_finite_subcover.mpr fun U hUo hcov ↦ ?_)
  have hinfS : (∞ : SpaceS165) ∈ S := OnePoint.infty_ne_coe ArensFort.z
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hinfS)
  have hK₀comp : IsCompact (((↑) : ArensFort → SpaceS165) ⁻¹' U i₀)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hi₀).mp (hUo i₀)).2
  have hK₀fin : (((↑) : ArensFort → SpaceS165) ⁻¹' U i₀)ᶜ.Finite :=
    IsAnticompactSpace.finite_of_isCompact hK₀comp
  have hdiff_fin : (S \ U i₀).Finite := by
    refine (hK₀fin.image ((↑) : ArensFort → SpaceS165)).subset fun w hw ↦ ?_
    rcases w with _ | x
    · exact False.elim (hw.2 hi₀)
    · exact ⟨x, hw.2, rfl⟩
  obtain ⟨t, ht⟩ := hdiff_fin.isCompact.elim_finite_subcover U hUo fun w hw ↦ hcov hw.1
  refine ⟨insert i₀ t, fun w hw ↦ ?_⟩
  by_cases hw₀ : w ∈ U i₀
  · exact Set.mem_biUnion (Finset.mem_insert_self i₀ t) hw₀
  · obtain ⟨i, hit, hwi⟩ := Set.mem_iUnion₂.mp (ht ⟨hw, hw₀⟩)
    exact Set.mem_biUnion (Finset.mem_insert_of_mem hit) hwi

/-- The punctured subspace $\omega^2 \cup \{\infty\} = \{z\}^c$ of `SpaceS165` is Hausdorff
(`T2Space`), since every grid point `(grid c r : SpaceS165)` is clopen in `SpaceS165`. -/
theorem t2Space_compl_singleton_z_spaceS165 :
    T2Space ({((ArensFort.z : ArensFort) : SpaceS165)}ᶜ : Set SpaceS165) where
  t2 a b hne := by
    have hclopen_grid : ∀ c r : ℕ,
        IsOpen ({((ArensFort.grid c r : ArensFort) : SpaceS165)} : Set SpaceS165) ∧
          IsOpen ({((ArensFort.grid c r : ArensFort) : SpaceS165)}ᶜ : Set SpaceS165) := fun c r ↦ by
      have himg : ((↑) : ArensFort → SpaceS165) '' {ArensFort.grid c r} =
          {((ArensFort.grid c r : ArensFort) : SpaceS165)} := Set.image_singleton
      refine ⟨himg ▸ OnePoint.isOpenEmbedding_coe.isOpenMap _ (ArensFort.isOpen_singleton_grid c r),
        ?_⟩
      rw [← himg]
      exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_singleton, isCompact_singleton⟩
    rcases a with ⟨_ | x, ha⟩
    · rcases b with ⟨_ | y, hb⟩
      · exact False.elim (hne rfl)
      · rcases y with ⟨c, r⟩ | _
        · obtain ⟨hgo, hgc⟩ := hclopen_grid c r
          refine ⟨Subtype.val ⁻¹' {((ArensFort.grid c r : ArensFort) : SpaceS165)}ᶜ,
            Subtype.val ⁻¹' {((ArensFort.grid c r : ArensFort) : SpaceS165)},
            hgc.preimage continuous_subtype_val, hgo.preimage continuous_subtype_val,
            OnePoint.infty_ne_coe _, rfl, disjoint_compl_left.preimage Subtype.val⟩
        · exact False.elim (hb rfl)
    · rcases x with ⟨c, r⟩ | _
      · obtain ⟨hgo, hgc⟩ := hclopen_grid c r
        refine ⟨Subtype.val ⁻¹' {((ArensFort.grid c r : ArensFort) : SpaceS165)},
          Subtype.val ⁻¹' {((ArensFort.grid c r : ArensFort) : SpaceS165)}ᶜ,
          hgo.preimage continuous_subtype_val, hgc.preimage continuous_subtype_val,
          rfl, fun h ↦ hne (Subtype.ext h.symm), disjoint_compl_right.preimage Subtype.val⟩
      · exact False.elim (ha rfl)

/-- The punctured subspace $\omega^2 \cup \{\infty\} = \{z\}^c$ is not closed in `SpaceS165`,
because `ArensFort.z` is not isolated in `ArensFort`. -/
theorem not_isClosed_compl_singleton_z_spaceS165 :
    ¬ IsClosed ({((ArensFort.z : ArensFort) : SpaceS165)}ᶜ : Set SpaceS165) := by
  intro hcl
  have hz_open : IsOpen ({((ArensFort.z : ArensFort) : SpaceS165)} : Set SpaceS165) := by
    simpa using hcl.isOpen_compl
  have hpre : ((↑) : ArensFort → SpaceS165) ⁻¹' {((ArensFort.z : ArensFort) : SpaceS165)} =
      {ArensFort.z} := by
    ext x
    simp
  exact ArensFort.not_isOpen_singleton_z (hpre ▸ hz_open.preimage OnePoint.continuous_coe)

/-- Counterexample S165 (`OnePoint ArensFort`) is not weakly Hausdorff (`¬ WeakHausdorffSpace`),
witnessed by the continuous inclusion of its non-closed compact Hausdorff subspace
$\omega^2 \cup \{\infty\}$. -/
theorem not_weakHausdorffSpace_spaceS165 : ¬ WeakHausdorffSpace SpaceS165 := by
  intro hwh
  let S : Set SpaceS165 := {((ArensFort.z : ArensFort) : SpaceS165)}ᶜ
  have _ : CompactSpace S := compactSpace_compl_singleton_z_spaceS165
  have _ : T2Space S := t2Space_compl_singleton_z_spaceS165
  have hcl : IsClosed (Set.range (Subtype.val : S → SpaceS165)) :=
    (weakHausdorffSpace_iff_isClosed_range SpaceS165).mp hwh S Subtype.val continuous_subtype_val
  rw [Subtype.range_val] at hcl
  exact not_isClosed_compl_singleton_z_spaceS165 hcl

/-- Counterexample S165 (`OnePoint ArensFort`) separates $\mathrm{US}$-spaces from weakly Hausdorff
spaces. -/
theorem usSpace_and_not_weakHausdorffSpace_spaceS165 :
    USSpace SpaceS165 ∧ ¬ WeakHausdorffSpace SpaceS165 :=
  ⟨inferInstance, not_weakHausdorffSpace_spaceS165⟩

end Papers.arxiv_2312_08328
