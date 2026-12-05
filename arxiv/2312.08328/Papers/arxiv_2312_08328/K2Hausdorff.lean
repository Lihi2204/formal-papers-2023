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
public import Papers.arxiv_2312_08328.WeakHausdorff

import Mathlib.SetTheory.Cardinal.Regular

/-!
# $k_1$-Hausdorff vs. $k_2$-Hausdorff Spaces and the Separation Hierarchy

This module formalizes Section 3 (*$k$-Hausdorff, revisited*,
`content.tex:357-470`) of Steven Clontz, *Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v1`),
proved under standard Lean axioms.

Starting from the diagonal pattern for $k_i$-Hausdorffness, we formalize:

1. Characterization of $k_1$-closed subsets and the Lawson--Madison equivalence between compact
   subspaces being Hausdorff and `Set.diagonal X` being $k_1$-closed in $X \times X$.
2. Unbundled compact-Hausdorff-probe characterization of $k_2$-closed subsets (`IsKClosed.{u}`),
   definition of $k_2$-Hausdorff spaces (`UK2HausdorffSpace.{u}`, `K2HausdorffSpace`), and Rezk's
   disjoint-open-image separation criterion.
3. The implication chain $wH \Rightarrow k_2H \Rightarrow \mathrm{US}$, proved directly via
   Hausdorffness of compact Hausdorff images in $wH$ spaces and via the compact Hausdorff probe
   $(\omega + 1) \times 2$ (`OnePoint ℕ × Bool`).
4. Counterexample `SpaceS37` (`DoublePoint OmegaOneSucc OmegaOneSucc.topPt`), proving countable
   sequences below $\omega_1$ are bounded strictly below $\omega_1$, deducing `USSpace SpaceS37`,
   and refuting `K2HausdorffSpace SpaceS37` via the continuous probe $(\omega_1 + 1) \times 2$.
5. One-point compactifications of $\mathrm{KC}$-spaces being $k_2$-Hausdorff, yielding
   `K2HausdorffSpace SpaceS165 ∧ ¬ WeakHausdorffSpace SpaceS165`.
6. The complete six-step implication chain
   $T_2 \Rightarrow k_1H \Rightarrow \mathrm{KC} \Rightarrow wH \Rightarrow k_2H \Rightarrow
   \mathrm{US} \Rightarrow T_1$ together with strict non-reversibility of all six implications.

## Main declarations

- `Papers.arxiv_2312_08328.isK1Closed_iff_compact_preimage`,
  `Papers.arxiv_2312_08328.k1HausdorffSpace_iff_isK1Closed_diag`.
- `Papers.arxiv_2312_08328.isKClosed_iff_forall_compact_t2`,
  `Papers.arxiv_2312_08328.uK2HausdorffSpace_iff_isKClosed_diag`,
  `Papers.arxiv_2312_08328.k2HausdorffSpace_iff_isKClosed_diag`,
  `Papers.arxiv_2312_08328.uK2HausdorffSpace_iff_disjoint_open_images`,
  `Papers.arxiv_2312_08328.k2HausdorffSpace_iff_disjoint_open_images`.
- `Papers.arxiv_2312_08328.uK2HausdorffSpace_of_uWeakHausdorffSpace`,
  `Papers.arxiv_2312_08328.k2HausdorffSpace_of_weakHausdorffSpace`,
  `Papers.arxiv_2312_08328.usSpace_of_uK2HausdorffSpace`,
  `Papers.arxiv_2312_08328.usSpace_of_k2HausdorffSpace`,
  `Papers.arxiv_2312_08328.weakHausdorff_imp_k2Hausdorff_imp_us`.
- `Papers.arxiv_2312_08328.OmegaOneSucc.exists_ub_lt_topPt`,
  `Papers.arxiv_2312_08328.OmegaOneSucc.not_tendsto_topPt_of_forall_lt`,
  `Papers.arxiv_2312_08328.SpaceS37.instUSSpace`,
  `Papers.arxiv_2312_08328.not_k2HausdorffSpace_spaceS37`,
  `Papers.arxiv_2312_08328.usSpace_and_not_k2HausdorffSpace_spaceS37`.
- `Papers.arxiv_2312_08328.uK2HausdorffSpace_onePoint_of_kcSpace`,
  `Papers.arxiv_2312_08328.k2HausdorffSpace_onePoint_of_kcSpace`,
  `Papers.arxiv_2312_08328.k2HausdorffSpace_spaceS165`,
  `Papers.arxiv_2312_08328.k2HausdorffSpace_and_not_weakHausdorffSpace_spaceS165`.
- `Papers.arxiv_2312_08328.separation_implication_chain`,
  `Papers.arxiv_2312_08328.t1Space_and_not_usSpace_cofiniteTopology_nat`,
  `Papers.arxiv_2312_08328.separation_implication_chain_strict`.

## Source correspondence

- `content.tex:368-385` (`\label{kiH}`, $k_1$-closed, Lawson--Madison):
  `isK1Closed_iff_compact_preimage`, `k1HausdorffSpace_iff_isK1Closed_diag`.
- `content.tex:390-411` ($k_2$-closed, Rezk): `isKClosed_iff_forall_compact_t2`,
  `uK2HausdorffSpace_iff_isKClosed_diag`, `k2HausdorffSpace_iff_isKClosed_diag`,
  `uK2HausdorffSpace_iff_disjoint_open_images`, `k2HausdorffSpace_iff_disjoint_open_images`.
- `content.tex:416-429` ($wH \Rightarrow k_2H \Rightarrow \mathrm{US}$):
  `uK2HausdorffSpace_of_uWeakHausdorffSpace`, `k2HausdorffSpace_of_weakHausdorffSpace`,
  `usSpace_of_uK2HausdorffSpace`, `usSpace_of_k2HausdorffSpace`,
  `weakHausdorff_imp_k2Hausdorff_imp_us`.
- `content.tex:433-441`: `OmegaOneSucc.exists_ub_lt_topPt`,
  `OmegaOneSucc.not_tendsto_topPt_of_forall_lt`, `SpaceS37.instUSSpace`,
  `not_k2HausdorffSpace_spaceS37`, `usSpace_and_not_k2HausdorffSpace_spaceS37`.
- `content.tex:446-461` (one-point compactification of $\mathrm{KC}$ is $k_2H$, S165):
  `uK2HausdorffSpace_onePoint_of_kcSpace`, `k2HausdorffSpace_onePoint_of_kcSpace`,
  `k2HausdorffSpace_spaceS165`, `k2HausdorffSpace_and_not_weakHausdorffSpace_spaceS165`.
- `content.tex:465-469`: `separation_implication_chain`,
  `k1HausdorffSpace_and_not_t2Space_spaceS17`, `kcSpace_and_not_k1HausdorffSpace_spaceS29`,
  `t1Space_and_not_usSpace_cofiniteTopology_nat`, `separation_implication_chain_strict`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open Filter Set TopologicalSpace Topology
open scoped OnePoint

universe u v

/-! ### 1. $k_1$-Closed Subsets and the Lawson--Madison Diagonal Characterization -/

/-- A subset $C \subseteq X$ is $k_1$-closed (`IsK1Closed C`) if and only if for every compact
subset $K \subseteq X$, the trace `(Subtype.val : K → X) ⁻¹' C` is closed in the subspace topology
on $K$. -/
theorem isK1Closed_iff_compact_preimage {X : Type*} [TopologicalSpace X] (C : Set X) :
    IsK1Closed C ↔ ∀ K : Set X, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' C) :=
  isK1Closed_iff

/-- **Lawson--Madison diagonal characterization**: a topological space $X$ is $k_1$-Hausdorff (every
compact subspace is Hausdorff) if and only if `Set.diagonal X` is $k_1$-closed in $X \times X$. -/
theorem k1HausdorffSpace_iff_isK1Closed_diag (X : Type*) [TopologicalSpace X] :
    K1HausdorffSpace X ↔ IsK1Closed (Set.diagonal X) := by
  rw [k1HausdorffSpace_iff, isK1Closed_iff_compact_preimage]
  constructor
  · intro hX M hM
    let K : Set X := (Prod.fst '' M) ∪ (Prod.snd '' M)
    have hK : IsCompact K := (hM.image continuous_fst).union (hM.image continuous_snd)
    have _ : T2Space K := hX hK
    let p₁ : M → K := fun z ↦ ⟨z.1.1, Or.inl ⟨z.1, z.2, rfl⟩⟩
    let p₂ : M → K := fun z ↦ ⟨z.1.2, Or.inr ⟨z.1, z.2, rfl⟩⟩
    have hp₁ : Continuous p₁ := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hp₂ : Continuous p₂ := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have heq : (Subtype.val : M → X × X) ⁻¹' Set.diagonal X = {z : M | p₁ z = p₂ z} := by
      ext z
      simp [p₁, p₂, Set.mem_diagonal_iff, Subtype.ext_iff]
    exact heq ▸ isClosed_eq hp₁ hp₂
  · intro hdiag K hK
    have hsub : IsClosed ((Subtype.val : (K ×ˢ K : Set (X × X)) → X × X) ⁻¹' Set.diagonal X) :=
      hdiag (K ×ˢ K) (hK.prod hK)
    let e : K × K ≃ₜ (K ×ˢ K : Set (X × X)) := (Homeomorph.Set.prod K K).symm
    have heq : Set.diagonal K =
        e ⁻¹' ((Subtype.val : (K ×ˢ K : Set (X × X)) → X × X) ⁻¹' Set.diagonal X) := by
      ext ⟨a, b⟩
      simp [e, Set.mem_diagonal_iff, Subtype.ext_iff]
    exact t2_iff_isClosed_diagonal.mpr (heq ▸ hsub.preimage e.continuous)

/-! ### 2. $k_2$-Closed Subsets, $k_2$-Hausdorff Spaces, and Rezk's Criterion -/

/-- Unbundled characterization of $k_2$-closed subsets (`IsKClosed.{u} C`): for every compact
Hausdorff space `K : Type u` and continuous map `f : K → X`, the preimage `f ⁻¹' C` is closed in
`K`. -/
theorem isKClosed_iff_forall_compact_t2 {X : Type v} [TopologicalSpace X] (C : Set X) :
    IsKClosed.{u} C ↔
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : K → X),
        Continuous f → IsClosed (f ⁻¹' C) := by
  rw [isKClosed_iff]
  exact ⟨fun h K _ _ _ f hf ↦ h (CompHaus.of K) ⟨f, hf⟩,
    fun h K f ↦ h K f f.continuous⟩

/-- A space $X$ is `u`-$k_2$-Hausdorff if and only if `Set.diagonal X` is $k_2$-closed relative to
`Type u`. -/
theorem uK2HausdorffSpace_iff_isKClosed_diag (X : Type v) [TopologicalSpace X] :
    UK2HausdorffSpace.{u} X ↔ IsKClosed.{u} (Set.diagonal X) :=
  uK2HausdorffSpace_iff

/-- Same-universe specialization: $X$ is $k_2$-Hausdorff if and only if `Set.diagonal X` is
$k_2$-closed in $X \times X$. -/
theorem k2HausdorffSpace_iff_isKClosed_diag (X : Type u) [TopologicalSpace X] :
    K2HausdorffSpace X ↔ IsKClosed.{u} (Set.diagonal X) :=
  k2HausdorffSpace_iff

/-- **Rezk's characterization of `u`-$k_2$-Hausdorff spaces**: $X$ is `u`-$k_2$-Hausdorff if and
only if for every compact Hausdorff space `K : Type u`, continuous map `f : K → X`, and points
`k₀, k₁ : K` with `f k₀ ≠ f k₁`, there exist open neighborhoods `U₀` of `k₀` and `U₁` of `k₁` in
`K` with disjoint images `f '' U₀` and `f '' U₁`. -/
theorem uK2HausdorffSpace_iff_disjoint_open_images (X : Type v) [TopologicalSpace X] :
    UK2HausdorffSpace.{u} X ↔
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : K → X),
        Continuous f → ∀ k₀ k₁ : K, f k₀ ≠ f k₁ →
          ∃ U₀ U₁ : Set K, IsOpen U₀ ∧ IsOpen U₁ ∧ k₀ ∈ U₀ ∧ k₁ ∈ U₁ ∧
            Disjoint (f '' U₀) (f '' U₁) := by
  rw [uK2HausdorffSpace_iff_isKClosed_diag, isKClosed_iff_forall_compact_t2]
  constructor
  · intro hdiag K _ _ _ f hf k₀ k₁ hne
    let φ : K × K → X × X := fun p ↦ (f p.1, f p.2)
    have hE : IsClosed (φ ⁻¹' Set.diagonal X) :=
      hdiag (K × K) φ ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
    have hk : (k₀, k₁) ∈ (φ ⁻¹' Set.diagonal X)ᶜ := by simpa [φ, Set.mem_diagonal_iff] using hne
    obtain ⟨U₀, U₁, hU₀, hU₁, hk₀, hk₁, hsub⟩ := isOpen_prod_iff.mp hE.isOpen_compl k₀ k₁ hk
    refine ⟨U₀, U₁, hU₀, hU₁, hk₀, hk₁, Set.disjoint_left.mpr fun y hy₀ hy₁ ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hy₀
    obtain ⟨b, hb, hab⟩ := hy₁
    exact hsub (Set.mk_mem_prod ha hb) (by simp [φ, Set.mem_diagonal_iff, hab])
  · intro hrezk L _ _ _ φ hφ
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    let g₀ : L → X := Prod.fst ∘ φ
    let g₁ : L → X := Prod.snd ∘ φ
    have hne : g₀ z ≠ g₁ z := by simpa [g₀, g₁, Set.mem_diagonal_iff] using hz
    let f : L ⊕ L → X := Sum.elim g₀ g₁
    have hf : Continuous f := (continuous_fst.comp hφ).sumElim (continuous_snd.comp hφ)
    obtain ⟨U₀, U₁, hU₀, hU₁, hzk₀, hzk₁, hdisj⟩ :=
      hrezk (L ⊕ L) f hf (Sum.inl z) (Sum.inr z) hne
    refine ⟨(Sum.inl ⁻¹' U₀) ∩ (Sum.inr ⁻¹' U₁), fun y hy hmem ↦ ?_,
      (hU₀.preimage continuous_inl).inter (hU₁.preimage continuous_inr), ⟨hzk₀, hzk₁⟩⟩
    have hy₀ : g₀ y ∈ f '' U₀ := ⟨Sum.inl y, hy.1, rfl⟩
    have hy₁ : g₁ y ∈ f '' U₁ := ⟨Sum.inr y, hy.2, rfl⟩
    have heq : g₀ y = g₁ y := Set.mem_diagonal_iff.mp hmem
    exact Set.disjoint_left.mp hdisj hy₀ (heq ▸ hy₁)

/-- Same-universe **Rezk characterization of $k_2$-Hausdorff spaces**. -/
theorem k2HausdorffSpace_iff_disjoint_open_images (X : Type u) [TopologicalSpace X] :
    K2HausdorffSpace X ↔
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : K → X),
        Continuous f → ∀ k₀ k₁ : K, f k₀ ≠ f k₁ →
          ∃ U₀ U₁ : Set K, IsOpen U₀ ∧ IsOpen U₁ ∧ k₀ ∈ U₀ ∧ k₁ ∈ U₁ ∧
            Disjoint (f '' U₀) (f '' U₁) :=
  uK2HausdorffSpace_iff_disjoint_open_images X

/-! ### 3. The Implication Chain $wH \Rightarrow k_2H \Rightarrow \mathrm{US}$ -/

/-- Every `u`-weakly Hausdorff space is `u`-$k_2$-Hausdorff, proved via
`t2Space_range_of_uWeakHausdorffSpace`: for continuous `f : K → X`, `Set.range f` is Hausdorff, so
separating `f k₀` and `f k₁` in `Set.range f` pulls back to neighborhoods in `K` with disjoint
images. -/
theorem uK2HausdorffSpace_of_uWeakHausdorffSpace {X : Type v} [TopologicalSpace X]
    [UWeakHausdorffSpace.{u} X] : UK2HausdorffSpace.{u} X := by
  rw [uK2HausdorffSpace_iff_disjoint_open_images]
  intro K _ _ _ f hf k₀ k₁ hne
  have _ : T2Space (Set.range f) := t2Space_range_of_uWeakHausdorffSpace.{u} hf
  let f₀ : K → Set.range f := Set.rangeFactorization f
  have hk_ne : f₀ k₀ ≠ f₀ k₁ := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨V₀, V₁, hV₀o, hV₁o, hk₀V₀, hk₁V₁, hdisjV⟩ := t2_separation hk_ne
  refine ⟨f₀ ⁻¹' V₀, f₀ ⁻¹' V₁, hV₀o.preimage hf.rangeFactorization,
    hV₁o.preimage hf.rangeFactorization, hk₀V₀, hk₁V₁, Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hx₀
  obtain ⟨b, hb, hfb⟩ := hx₁
  have haV₀ : f₀ a ∈ V₀ := ha
  have hbV₁ : f₀ a ∈ V₁ := by
    have heq : f₀ b = f₀ a := Subtype.ext hfb
    exact heq ▸ hb
  exact Set.disjoint_left.mp hdisjV haV₀ hbV₁

/-- Same-universe specialization: every weakly Hausdorff space is $k_2$-Hausdorff. -/
theorem k2HausdorffSpace_of_weakHausdorffSpace {X : Type u} [TopologicalSpace X]
    [WeakHausdorffSpace X] : K2HausdorffSpace X :=
  uK2HausdorffSpace_of_uWeakHausdorffSpace.{u}

private theorem continuous_prod_bool {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {g₀ g₁ : Y → X} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) :
    Continuous (fun q : Y × Bool ↦ if q.2 then g₁ q.1 else g₀ q.1) := by
  rw [continuous_def]
  intro U hUo
  have heq : (fun q : Y × Bool ↦ if q.2 then g₁ q.1 else g₀ q.1) ⁻¹' U =
      ((g₀ ⁻¹' U) ×ˢ ({false} : Set Bool)) ∪ ((g₁ ⁻¹' U) ×ˢ ({true} : Set Bool)) := by
    ext ⟨y, b⟩
    cases b <;> simp
  rw [heq]
  exact ((hUo.preimage hg₀).prod (isOpen_discrete {false})).union
    ((hUo.preimage hg₁).prod (isOpen_discrete {true}))

/-- Every `u`-$k_2$-Hausdorff space is a $\mathrm{US}$-space, proved via the compact Hausdorff probe
$K = (\omega + 1) \times 2$ sending $(n, i) \mapsto x_n$, $(\omega, 0) \mapsto l_0$, and
$(\omega, 1) \mapsto l_1$. -/
theorem usSpace_of_uK2HausdorffSpace {X : Type v} [TopologicalSpace X]
    [UK2HausdorffSpace.{u} X] : USSpace X where
  eq_of_tendsto xseq l₀ l₁ hl₀ hl₁ := by
    by_contra hne
    let g₀ : OnePoint ℕ → X := fun p ↦ OnePoint.elim p l₀ xseq
    let g₁ : OnePoint ℕ → X := fun p ↦ OnePoint.elim p l₁ xseq
    have hg₀ : Continuous g₀ := (OnePoint.continuous_iff_from_nat _).mpr hl₀
    have hg₁ : Continuous g₁ := (OnePoint.continuous_iff_from_nat _).mpr hl₁
    let f₀ : OnePoint ℕ × Bool → X := fun q ↦ if q.2 then g₁ q.1 else g₀ q.1
    have hf₀ : Continuous f₀ := continuous_prod_bool hg₀ hg₁
    let K : Type u := ULift.{u} (OnePoint ℕ × Bool)
    let f : K → X := f₀ ∘ ULift.down
    have hf : Continuous f := hf₀.comp continuous_uliftDown
    let k₀ : K := ULift.up (∞, false)
    let k₁ : K := ULift.up (∞, true)
    have hfk_ne : f k₀ ≠ f k₁ := hne
    obtain ⟨U₀, U₁, hU₀o, hU₁o, hk₀U₀, hk₁U₁, hdisj⟩ :=
      (uK2HausdorffSpace_iff_disjoint_open_images X).mp inferInstance K f hf k₀ k₁ hfk_ne
    have htend_nat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 (∞ : OnePoint ℕ)) :=
      (OnePoint.continuous_iff_from_nat id).mp continuous_id
    have hev₀ : ∀ᶠ n : ℕ in atTop, ULift.up ((n : OnePoint ℕ), false) ∈ U₀ := by
      have hc₀ : Continuous (fun p : OnePoint ℕ ↦ ULift.up (p, false)) :=
        continuous_uliftUp.comp (continuous_id.prodMk continuous_const)
      exact (hc₀.tendsto ∞).comp htend_nat (hU₀o.mem_nhds hk₀U₀)
    have hev₁ : ∀ᶠ n : ℕ in atTop, ULift.up ((n : OnePoint ℕ), true) ∈ U₁ := by
      have hc₁ : Continuous (fun p : OnePoint ℕ ↦ ULift.up (p, true)) :=
        continuous_uliftUp.comp (continuous_id.prodMk continuous_const)
      exact (hc₁.tendsto ∞).comp htend_nat (hU₁o.mem_nhds hk₁U₁)
    obtain ⟨n, hn₀, hn₁⟩ := (hev₀.and hev₁).exists
    have hx₀ : xseq n ∈ f '' U₀ := ⟨ULift.up ((n : OnePoint ℕ), false), hn₀, rfl⟩
    have hx₁ : xseq n ∈ f '' U₁ := ⟨ULift.up ((n : OnePoint ℕ), true), hn₁, rfl⟩
    exact Set.disjoint_left.mp hdisj hx₀ hx₁

/-- Same-universe specialization: every $k_2$-Hausdorff space is a $\mathrm{US}$-space. -/
theorem usSpace_of_k2HausdorffSpace {X : Type u} [TopologicalSpace X] [K2HausdorffSpace X] :
    USSpace X :=
  usSpace_of_uK2HausdorffSpace.{u}

/-- Combined implication chain $wH \Rightarrow k_2H \Rightarrow \mathrm{US}$. -/
theorem weakHausdorff_imp_k2Hausdorff_imp_us (X : Type u) [TopologicalSpace X] :
    (WeakHausdorffSpace X → K2HausdorffSpace X) ∧ (K2HausdorffSpace X → USSpace X) :=
  ⟨fun _ ↦ k2HausdorffSpace_of_weakHausdorffSpace, fun _ ↦ usSpace_of_k2HausdorffSpace⟩

/-! ### 4. Counterexample S37: $(\omega_1 + 1) \cup \{\omega_1'\}$ is $\mathrm{US}$ Not $k_2H$ -/

private theorem OmegaOneSucc.orderIsoIic_topPt :
    OmegaOneSucc.orderIsoIic OmegaOneSucc.topPt =
      ⟨Ordinal.omega.{0} 1, Set.mem_Iic.mpr le_rfl⟩ := by
  let w : Set.Iic (Ordinal.omega.{0} 1) := ⟨Ordinal.omega.{0} 1, Set.mem_Iic.mpr le_rfl⟩
  apply le_antisymm
  · exact Subtype.mk_le_mk.mpr (Set.mem_Iic.mp (OmegaOneSucc.orderIsoIic OmegaOneSucc.topPt).2)
  · have hle : OmegaOneSucc.orderIsoIic.symm w ≤ OmegaOneSucc.topPt :=
      OmegaOneSucc.le_topPt _
    simpa [w] using OmegaOneSucc.orderIsoIic.monotone hle

/-- Every countable sequence in `OmegaOneSucc` strictly below `OmegaOneSucc.topPt` is bounded
strictly below `OmegaOneSucc.topPt`, since the supremum of countably many countable ordinals is
strictly less than $\omega_1$. -/
theorem OmegaOneSucc.exists_ub_lt_topPt (u : ℕ → OmegaOneSucc)
    (hu : ∀ n : ℕ, u n < OmegaOneSucc.topPt) :
    ∃ β : OmegaOneSucc, β < OmegaOneSucc.topPt ∧ ∀ n : ℕ, u n ≤ β := by
  let o : ℕ → Ordinal.{0} := fun n ↦ (OmegaOneSucc.orderIsoIic (u n)).1
  have ho_lt : ∀ n : ℕ, o n < Ordinal.omega.{0} 1 := fun n ↦ by
    have hlt := OmegaOneSucc.orderIsoIic.lt_iff_lt.mpr (hu n)
    rw [OmegaOneSucc.orderIsoIic_topPt] at hlt
    exact Subtype.mk_lt_mk.mp hlt
  have hsup_lt : (⨆ n : ℕ, o n) < Ordinal.omega.{0} 1 :=
    Ordinal.iSup_lt_omega_one ho_lt
  have hbdd : BddAbove (Set.range o) :=
    ⟨Ordinal.omega.{0} 1, by rintro _ ⟨n, rfl⟩; exact (ho_lt n).le⟩
  let β : OmegaOneSucc :=
    OmegaOneSucc.orderIsoIic.symm ⟨⨆ n : ℕ, o n, Set.mem_Iic.mpr hsup_lt.le⟩
  refine ⟨β, ?_, fun n ↦ ?_⟩
  · rw [← OmegaOneSucc.orderIsoIic.lt_iff_lt, OmegaOneSucc.orderIsoIic_topPt,
      OrderIso.apply_symm_apply]
    exact Subtype.mk_lt_mk.mpr hsup_lt
  · rw [← OmegaOneSucc.orderIsoIic.le_iff_le, OrderIso.apply_symm_apply]
    exact Subtype.mk_le_mk.mpr (le_ciSup hbdd n)

/-- No sequence in `OmegaOneSucc` strictly below `OmegaOneSucc.topPt` converges to
`OmegaOneSucc.topPt`. -/
theorem OmegaOneSucc.not_tendsto_topPt_of_forall_lt (u : ℕ → OmegaOneSucc)
    (hu : ∀ n : ℕ, u n < OmegaOneSucc.topPt) :
    ¬ Tendsto u atTop (𝓝 OmegaOneSucc.topPt) := by
  intro htend
  obtain ⟨β, hβ_lt, hub⟩ := OmegaOneSucc.exists_ub_lt_topPt u hu
  have hev : ∀ᶠ n : ℕ in atTop, u n ∈ Set.Ioi β := htend (isOpen_Ioi.mem_nhds hβ_lt)
  obtain ⟨n, hn⟩ := hev.exists
  exact not_lt_of_ge (hub n) hn

private theorem OmegaOneSucc.eventually_eq_topPt_of_tendsto {u : ℕ → OmegaOneSucc}
    (htend : Tendsto u atTop (𝓝 OmegaOneSucc.topPt)) :
    ∀ᶠ n : ℕ in atTop, u n = OmegaOneSucc.topPt := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n : ℕ in atTop, u n < OmegaOneSucc.topPt :=
    hnot.mono fun n hn ↦ lt_of_le_of_ne (OmegaOneSucc.le_topPt (u n)) hn
  obtain ⟨ψ, hψ_mono, hψ_lt⟩ := extraction_of_frequently_atTop hfreq
  exact OmegaOneSucc.not_tendsto_topPt_of_forall_lt (u ∘ ψ) hψ_lt
    (htend.comp hψ_mono.tendsto_atTop)

private def DoublePoint.collapse {X : Type*} (x₀ : X) : DoublePoint X x₀ → X
  | .orig x => x
  | .dup => x₀

private theorem DoublePoint.continuous_collapse {X : Type*} [TopologicalSpace X] [T1Space X]
    {x₀ : X} : Continuous (DoublePoint.collapse x₀) := by
  rw [continuous_def]
  intro U hUo
  rw [DoublePoint.isOpen_iff]
  have hpre : DoublePoint.orig ⁻¹' (DoublePoint.collapse x₀ ⁻¹' U) = U := rfl
  rw [hpre]
  exact ⟨hUo.sdiff isClosed_singleton,
    fun hx ↦ ⟨U, hUo, hx, Set.Subset.rfl⟩,
    fun hd ↦ ⟨U, hUo, hd, Set.sdiff_subset⟩⟩

/-- Counterexample S37 (`DoublePoint OmegaOneSucc OmegaOneSucc.topPt`) is a $\mathrm{US}$-space,
since `OmegaOneSucc` is Hausdorff and every sequence converging to `OmegaOneSucc.topPt` is
eventually constant. -/
instance SpaceS37.instUSSpace : USSpace SpaceS37 where
  eq_of_tendsto w a b ha hb := by
    have hcol_eq : DoublePoint.collapse OmegaOneSucc.topPt a =
        DoublePoint.collapse OmegaOneSucc.topPt b :=
      USSpace.eq_of_tendsto
        ((DoublePoint.continuous_collapse.tendsto a).comp ha)
        ((DoublePoint.continuous_collapse.tendsto b).comp hb)
    have hnot_both : ∀ {v : ℕ → SpaceS37},
        Tendsto v atTop (𝓝 (DoublePoint.orig OmegaOneSucc.topPt)) →
          Tendsto v atTop (𝓝 DoublePoint.dup) → False := by
      intro v hv_orig hv_dup
      have hopen_no_dup : IsOpen ({DoublePoint.dup}ᶜ : Set SpaceS37) := by
        rw [DoublePoint.isOpen_iff]
        have hpre : (DoublePoint.orig ⁻¹' ({DoublePoint.dup}ᶜ : Set SpaceS37)) = Set.univ := by
          ext x; simp
        rw [hpre]
        exact ⟨isOpen_univ.sdiff isClosed_singleton,
          fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, Set.Subset.rfl⟩,
          fun hd ↦ False.elim (hd rfl)⟩
      have hopen_no_orig : IsOpen ({DoublePoint.orig OmegaOneSucc.topPt}ᶜ : Set SpaceS37) := by
        rw [DoublePoint.isOpen_iff]
        have hpre : (DoublePoint.orig ⁻¹' ({DoublePoint.orig OmegaOneSucc.topPt}ᶜ : Set SpaceS37)) =
            {OmegaOneSucc.topPt}ᶜ := by
          ext x; simp [DoublePoint.orig_injective.eq_iff]
        rw [hpre]
        refine ⟨isClosed_singleton.isOpen_compl.sdiff isClosed_singleton,
          fun hx ↦ False.elim (hx rfl),
          fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun _ hy ↦ hy.2⟩⟩
      have hev_no_dup : ∀ᶠ n : ℕ in atTop, v n ≠ DoublePoint.dup :=
        hv_orig (hopen_no_dup.mem_nhds fun h ↦ by cases h)
      have hev_no_orig : ∀ᶠ n : ℕ in atTop, v n ≠ DoublePoint.orig OmegaOneSucc.topPt :=
        hv_dup (hopen_no_orig.mem_nhds fun h ↦ by cases h)
      have hev_col : ∀ᶠ n : ℕ in atTop,
          DoublePoint.collapse OmegaOneSucc.topPt (v n) = OmegaOneSucc.topPt :=
        OmegaOneSucc.eventually_eq_topPt_of_tendsto
          ((DoublePoint.continuous_collapse.tendsto DoublePoint.dup).comp hv_dup)
      obtain ⟨n, ⟨hnd, hno⟩, hcol⟩ := ((hev_no_dup.and hev_no_orig).and hev_col).exists
      rcases hv : v n with x | _
      · rw [hv] at hcol hno
        exact hno (congrArg DoublePoint.orig hcol)
      · exact hnd hv
    rcases a with x | _ <;> rcases b with y | _
    · exact congrArg DoublePoint.orig hcol_eq
    · change x = OmegaOneSucc.topPt at hcol_eq
      subst hcol_eq
      exact False.elim (hnot_both ha hb)
    · change OmegaOneSucc.topPt = y at hcol_eq
      subst hcol_eq
      exact False.elim (hnot_both hb ha)
    · rfl

private theorem DoublePoint.continuous_orig {X : Type*} [TopologicalSpace X] [T1Space X]
    {x₀ : X} : Continuous (DoublePoint.orig (X := X) (x₀ := x₀)) := by
  classical
  rw [continuous_def]
  intro W hW
  obtain ⟨hpunc, horig, _⟩ := DoublePoint.isOpen_iff.mp hW
  let V₁ : Set X :=
    if hx : DoublePoint.orig x₀ ∈ W then Classical.choose (horig hx) else ∅
  have hV₁o : IsOpen V₁ := by
    dsimp only [V₁]
    split_ifs with hx
    · exact (Classical.choose_spec (horig hx)).1
    · exact isOpen_empty
  have heq : DoublePoint.orig ⁻¹' W = ((DoublePoint.orig ⁻¹' W) \ {x₀}) ∪ V₁ := by
    ext y
    constructor
    · intro hy
      by_cases hyx : y = x₀
      · subst hyx
        refine Or.inr ?_
        dsimp only [V₁]
        split_ifs with hx
        · exact (Classical.choose_spec (horig hx)).2.1
        · exact False.elim (hx hy)
      · exact Or.inl ⟨hy, hyx⟩
    · rintro (hy | hy)
      · exact hy.1
      · dsimp only [V₁] at hy
        split_ifs at hy with hx
        · exact (Classical.choose_spec (horig hx)).2.2 hy
        · cases hy
  exact heq ▸ hpunc.union hV₁o

private theorem DoublePoint.continuous_dupBranch {X : Type*} [TopologicalSpace X] [T1Space X]
    [DecidableEq X] {x₀ : X} :
    Continuous (fun x : X ↦
      if x = x₀ then DoublePoint.dup (X := X) (x₀ := x₀) else DoublePoint.orig x) := by
  classical
  let j : X → DoublePoint X x₀ := fun x ↦
    if x = x₀ then DoublePoint.dup else DoublePoint.orig x
  rw [continuous_def]
  intro W hW
  obtain ⟨hpunc, _, hdup⟩ := DoublePoint.isOpen_iff.mp hW
  have hpunc_eq : (j ⁻¹' W) \ {x₀} = (DoublePoint.orig ⁻¹' W) \ {x₀} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff, j]
    constructor
    · rintro ⟨hyW, hyx⟩
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hyx h)] at hyW
      exact ⟨hyW, hyx⟩
    · rintro ⟨hyW, hyx⟩
      refine ⟨?_, hyx⟩
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hyx h)]
      exact hyW
  let U₁ : Set X :=
    if hd : DoublePoint.dup ∈ W then Classical.choose (hdup hd) else ∅
  have hU₁o : IsOpen U₁ := by
    dsimp only [U₁]
    split_ifs with hd
    · exact (Classical.choose_spec (hdup hd)).1
    · exact isOpen_empty
  have heq : j ⁻¹' W = ((j ⁻¹' W) \ {x₀}) ∪ U₁ := by
    ext y
    constructor
    · intro hy
      by_cases hyx : y = x₀
      · subst hyx
        have hdW : DoublePoint.dup ∈ W := by simpa [j] using hy
        refine Or.inr ?_
        dsimp only [U₁]
        split_ifs
        exact (Classical.choose_spec (hdup hdW)).2.1
      · exact Or.inl ⟨hy, hyx⟩
    · rintro (hy | hy)
      · exact hy.1
      · dsimp only [U₁] at hy
        split_ifs at hy with hd
        · by_cases hyx : y = x₀
          · subst hyx
            simpa [j] using hd
          · have hy_orig : y ∈ DoublePoint.orig ⁻¹' W :=
              (Classical.choose_spec (hdup hd)).2.2 ⟨hy, hyx⟩
            change (if y = x₀ then DoublePoint.dup else DoublePoint.orig y) ∈ W
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hyx h)]
            exact hy_orig
        · cases hy
  rw [heq, hpunc_eq]
  exact hpunc.union hU₁o

/-- Counterexample S37 (`DoublePoint OmegaOneSucc OmegaOneSucc.topPt`) is not $k_2$-Hausdorff,
witnessed by the continuous map $(\omega_1 + 1) \times 2 \to \text{S37}$ sending
$(\alpha, i) \mapsto \alpha$ for $\alpha < \omega_1$, $(\omega_1, 0) \mapsto \omega_1$, and
$(\omega_1, 1) \mapsto \omega_1'$. -/
theorem not_k2HausdorffSpace_spaceS37 : ¬ K2HausdorffSpace SpaceS37 := by
  classical
  intro hk2
  let f : OmegaOneSucc × Bool → SpaceS37 := fun p ↦
    if p.2 then
      (if p.1 = OmegaOneSucc.topPt then DoublePoint.dup else DoublePoint.orig p.1)
    else DoublePoint.orig p.1
  have hf : Continuous f :=
    continuous_prod_bool DoublePoint.continuous_orig DoublePoint.continuous_dupBranch
  have hne : f (OmegaOneSucc.topPt, false) ≠ f (OmegaOneSucc.topPt, true) := by
    simp [f]
  obtain ⟨U₀, U₁, hU₀o, hU₁o, hk₀, hk₁, hdisj⟩ :=
    (k2HausdorffSpace_iff_disjoint_open_images SpaceS37).mp hk2 (OmegaOneSucc × Bool) f hf
      (OmegaOneSucc.topPt, false) (OmegaOneSucc.topPt, true) hne
  let A : Set OmegaOneSucc :=
    ((fun α : OmegaOneSucc ↦ (α, false)) ⁻¹' U₀) ∩ ((fun α : OmegaOneSucc ↦ (α, true)) ⁻¹' U₁)
  have hAo : IsOpen A :=
    (hU₀o.preimage (continuous_id.prodMk continuous_const)).inter
      (hU₁o.preimage (continuous_id.prodMk continuous_const))
  have htopA : OmegaOneSucc.topPt ∈ A := ⟨hk₀, hk₁⟩
  let zeroPt : OmegaOneSucc :=
    OmegaOneSucc.orderIsoIic.symm ⟨0, Set.mem_Iic.mpr zero_le⟩
  have hzero_lt : zeroPt < OmegaOneSucc.topPt := by
    rw [← OmegaOneSucc.orderIsoIic.lt_iff_lt, OmegaOneSucc.orderIsoIic_topPt,
      OrderIso.apply_symm_apply]
    exact Subtype.mk_lt_mk.mpr (lt_trans Ordinal.omega0_pos Ordinal.omega0_lt_omega_one)
  obtain ⟨l, hl_lt, hIoc⟩ :=
    exists_Ioc_subset_of_mem_nhds (hAo.mem_nhds htopA) ⟨zeroPt, hzero_lt⟩
  have hlo_lt : (OmegaOneSucc.orderIsoIic l).1 < Ordinal.omega.{0} 1 := by
    have hlt := OmegaOneSucc.orderIsoIic.lt_iff_lt.mpr hl_lt
    rw [OmegaOneSucc.orderIsoIic_topPt] at hlt
    exact Subtype.mk_lt_mk.mp hlt
  have hsucc_lt : Order.succ (OmegaOneSucc.orderIsoIic l).1 < Ordinal.omega.{0} 1 :=
    (Cardinal.isSuccLimit_omega 1).succ_lt hlo_lt
  let α : OmegaOneSucc :=
    OmegaOneSucc.orderIsoIic.symm
      ⟨Order.succ (OmegaOneSucc.orderIsoIic l).1, Set.mem_Iic.mpr hsucc_lt.le⟩
  have hl_α : l < α := by
    rw [← OmegaOneSucc.orderIsoIic.lt_iff_lt, OrderIso.apply_symm_apply]
    exact Subtype.mk_lt_mk.mpr (Order.lt_succ _)
  have hα_top : α < OmegaOneSucc.topPt := by
    rw [← OmegaOneSucc.orderIsoIic.lt_iff_lt, OmegaOneSucc.orderIsoIic_topPt,
      OrderIso.apply_symm_apply]
    exact Subtype.mk_lt_mk.mpr hsucc_lt
  have hαA : α ∈ A := hIoc ⟨hl_α, hα_top.le⟩
  have hf_false : f (α, false) = DoublePoint.orig α := rfl
  have hf_true : f (α, true) = DoublePoint.orig α := by
    change (if true = true then _ else _) = _
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (ne_of_lt hα_top h)
  exact Set.disjoint_left.mp hdisj ⟨(α, false), hαA.1, hf_false⟩ ⟨(α, true), hαA.2, hf_true⟩

/-- Counterexample S37 separates $\mathrm{US}$-spaces from $k_2$-Hausdorff spaces. -/
theorem usSpace_and_not_k2HausdorffSpace_spaceS37 :
    USSpace SpaceS37 ∧ ¬ K2HausdorffSpace SpaceS37 :=
  ⟨inferInstance, not_k2HausdorffSpace_spaceS37⟩

/-! ### 5. One-Point Compactification of a $\mathrm{KC}$-Space is $k_2$-Hausdorff (S165) -/

/-- The Alexandroff one-point compactification `OnePoint X` of any $\mathrm{KC}$-space $X$ is
`u`-$k_2$-Hausdorff: when both `f k₀` and `f k₁` lie in `X`, regularity separates `{k₀, k₁}` from
`f ⁻¹' {∞}` by a compact neighborhood `closure U` mapping into the $k_2$-Hausdorff space `X`; when
one image is `∞`, regularity around the finite-image point produces a compact closed subset of `X`
whose complement in `OnePoint X` is an open neighborhood of `∞`. -/
theorem uK2HausdorffSpace_onePoint_of_kcSpace {X : Type v} [TopologicalSpace X] [KCSpace X] :
    UK2HausdorffSpace.{u} (OnePoint X) := by
  rw [uK2HausdorffSpace_iff_disjoint_open_images]
  intro K _ _ _ f hf k₀ k₁ hne
  by_cases hk_fin : f k₀ ≠ ∞ ∧ f k₁ ≠ ∞
  · have hpair_cl : IsClosed ({k₀, k₁} : Set K) := isClosed_singleton.union isClosed_singleton
    have hinf_cl : IsClosed (f ⁻¹' ({∞} : Set (OnePoint X))) := isClosed_singleton.preimage hf
    have hdisj_inf : Disjoint ({k₀, k₁} : Set K) (f ⁻¹' ({∞} : Set (OnePoint X))) := by
      refine Set.disjoint_left.mpr fun k hk hfk ↦ ?_
      rcases hk with rfl | rfl
      · exact hk_fin.1 hfk
      · exact hk_fin.2 hfk
    obtain ⟨U, W, hUo, hWo, hpairU, hinfW, hUW⟩ := normal_separation hpair_cl hinf_cl hdisj_inf
    have hclU_sub : closure U ⊆ Wᶜ :=
      closure_minimal (Set.disjoint_left.mp hUW) hWo.isClosed_compl
    have hclU_range : ∀ z : closure U, f z.1 ∈ Set.range ((↑) : X → OnePoint X) := fun z ↦
      OnePoint.ne_infty_iff_exists.mp (fun h ↦ hclU_sub z.2 (hinfW h)) |>.imp fun x hx ↦ hx
    choose g hg using hclU_range
    have hg_cont : Continuous g := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      have hfun : (((↑) : X → OnePoint X) ∘ g) = f ∘ Subtype.val := funext hg
      rw [hfun]
      exact hf.comp continuous_subtype_val
    have _ : CompactSpace (closure U) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    have _ : UWeakHausdorffSpace.{u} X := uWeakHausdorffSpace_of_kcSpace.{u}
    have hXk2 : UK2HausdorffSpace.{u} X := uK2HausdorffSpace_of_uWeakHausdorffSpace.{u}
    let z₀ : closure U := ⟨k₀, subset_closure (hpairU (Or.inl rfl))⟩
    let z₁ : closure U := ⟨k₁, subset_closure (hpairU (Or.inr rfl))⟩
    have hg_ne : g z₀ ≠ g z₁ := fun h ↦ by
      have hfeq : f k₀ = f k₁ := by rw [← hg z₀, ← hg z₁, h]
      exact hne hfeq
    obtain ⟨V₀, V₁, hV₀o, hV₁o, hz₀, hz₁, hdisj_g⟩ :=
      (uK2HausdorffSpace_iff_disjoint_open_images X).mp hXk2 (closure U) g hg_cont z₀ z₁ hg_ne
    obtain ⟨W₀, hW₀o, rfl⟩ := isOpen_induced_iff.mp hV₀o
    obtain ⟨W₁, hW₁o, rfl⟩ := isOpen_induced_iff.mp hV₁o
    refine ⟨W₀ ∩ U, W₁ ∩ U, hW₀o.inter hUo, hW₁o.inter hUo,
      ⟨hz₀, hpairU (Or.inl rfl)⟩, ⟨hz₁, hpairU (Or.inr rfl)⟩,
      Set.disjoint_left.mpr fun y hy₀ hy₁ ↦ ?_⟩
    obtain ⟨a, ⟨haW₀, haU⟩, rfl⟩ := hy₀
    obtain ⟨b, ⟨hbW₁, hbU⟩, hfb⟩ := hy₁
    let za : closure U := ⟨a, subset_closure haU⟩
    let zb : closure U := ⟨b, subset_closure hbU⟩
    have hg_ab : g zb = g za := OnePoint.coe_injective (by rw [hg zb, hg za, hfb])
    exact Set.disjoint_left.mp hdisj_g ⟨za, haW₀, rfl⟩ ⟨zb, hbW₁, hg_ab⟩
  · have hsep_inf : ∀ (a b : K), f a = ∞ → f a ≠ f b →
        ∃ U₀ U₁ : Set K, IsOpen U₀ ∧ IsOpen U₁ ∧ a ∈ U₀ ∧ b ∈ U₁ ∧
          Disjoint (f '' U₀) (f '' U₁) := by
      intro a b ha hne_ab
      have hb_ne : f b ≠ ∞ := fun hb ↦ hne_ab (ha.trans hb.symm)
      let V₁ : Set K := (f ⁻¹' ({∞} : Set (OnePoint X)))ᶜ
      have hV₁o : IsOpen V₁ := (isClosed_singleton.preimage hf).isOpen_compl
      obtain ⟨U₁, ⟨hbU₁, hU₁o⟩, hU₁cl⟩ :=
        (hasBasis_opens_closure b).mem_iff.mp (hV₁o.mem_nhds hb_ne)
      let C : Set (OnePoint X) := f '' closure U₁
      have hCcomp : IsCompact C := isClosed_closure.isCompact.image hf
      have hCsub : C ⊆ Set.range ((↑) : X → OnePoint X) := by
        rintro _ ⟨k, hk, rfl⟩
        exact OnePoint.ne_infty_iff_exists.mp (hU₁cl hk) |>.imp fun x hx ↦ hx
      let A : Set X := ((↑) : X → OnePoint X) ⁻¹' C
      have hAcomp : IsCompact A :=
        OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hCcomp hCsub
      have hAcl : IsClosed A := KCSpace.isClosed_of_isCompact hAcomp
      have hCcl : IsClosed C := by
        rw [← Set.image_preimage_eq_of_subset hCsub]
        exact OnePoint.isClosed_image_coe.mpr ⟨hAcl, hAcomp⟩
      have ha_notC : f a ∉ C := by
        rw [ha]
        rintro ⟨k, hk, hfk⟩
        exact hU₁cl hk hfk
      refine ⟨f ⁻¹' Cᶜ, U₁, hCcl.isOpen_compl.preimage hf, hU₁o, ha_notC, hbU₁,
        Set.disjoint_left.mpr fun _ hy₀ hy₁ ↦ ?_⟩
      exact Set.image_preimage_subset f Cᶜ hy₀ (Set.image_mono subset_closure hy₁)
    by_cases hk₀ : f k₀ = ∞
    · exact hsep_inf k₀ k₁ hk₀ hne
    · have hk₁ : f k₁ = ∞ := by
        by_contra hk₁_ne
        exact hk_fin ⟨hk₀, hk₁_ne⟩
      obtain ⟨U₁, U₀, hU₁o, hU₀o, hk₁U₁, hk₀U₀, hdisj⟩ := hsep_inf k₁ k₀ hk₁ hne.symm
      exact ⟨U₀, U₁, hU₀o, hU₁o, hk₀U₀, hk₁U₁, hdisj.symm⟩

/-- Same-universe specialization: the one-point compactification `OnePoint X` of any
$\mathrm{KC}$-space $X$ is $k_2$-Hausdorff. -/
theorem k2HausdorffSpace_onePoint_of_kcSpace {X : Type u} [TopologicalSpace X] [KCSpace X] :
    K2HausdorffSpace (OnePoint X) :=
  uK2HausdorffSpace_onePoint_of_kcSpace.{u}

/-- Counterexample S165 (`OnePoint ArensFort`) is $k_2$-Hausdorff, as the one-point
compactification of the $\mathrm{KC}$-space `ArensFort`. -/
theorem k2HausdorffSpace_spaceS165 : K2HausdorffSpace SpaceS165 :=
  k2HausdorffSpace_onePoint_of_kcSpace

/-- Counterexample S165 (`OnePoint ArensFort`) separates $k_2$-Hausdorff spaces from weakly
Hausdorff spaces. -/
theorem k2HausdorffSpace_and_not_weakHausdorffSpace_spaceS165 :
    K2HausdorffSpace SpaceS165 ∧ ¬ WeakHausdorffSpace SpaceS165 :=
  ⟨k2HausdorffSpace_spaceS165, not_weakHausdorffSpace_spaceS165⟩

/-! ### 6. Full Implication Chain and Non-Reversibility of All Six Implications -/

/-- Complete six-step forward separation hierarchy:
$T_2 \Rightarrow k_1H \Rightarrow \mathrm{KC} \Rightarrow wH \Rightarrow k_2H \Rightarrow
\mathrm{US} \Rightarrow T_1$. -/
theorem separation_implication_chain (X : Type u) [TopologicalSpace X] :
    (T2Space X → K1HausdorffSpace X) ∧
      (K1HausdorffSpace X → KCSpace X) ∧
      (KCSpace X → WeakHausdorffSpace X) ∧
      (WeakHausdorffSpace X → K2HausdorffSpace X) ∧
      (K2HausdorffSpace X → USSpace X) ∧
      (USSpace X → T1Space X) :=
  ⟨fun _ ↦ inferInstance,
   fun _ ↦ inferInstance,
   fun _ ↦ weakHausdorffSpace_of_kcSpace,
   fun _ ↦ k2HausdorffSpace_of_weakHausdorffSpace,
   fun _ ↦ usSpace_of_k2HausdorffSpace,
   fun _ ↦ inferInstance⟩

/-- Counterexample S17 (`CocountableSpace ℝ`) is $k_1$-Hausdorff yet not Hausdorff (`¬ T2Space`). -/
theorem k1HausdorffSpace_and_not_t2Space_spaceS17 :
    K1HausdorffSpace SpaceS17 ∧ ¬ T2Space SpaceS17 :=
  ⟨inferInstance, not_t2Space_withTopology_cocountableTopology ℝ⟩

/-- Counterexample S29 (`OnePoint ℚ`) is a $\mathrm{KC}$-space yet not $k_1$-Hausdorff. -/
theorem kcSpace_and_not_k1HausdorffSpace_spaceS29 :
    KCSpace SpaceS29 ∧ ¬ K1HausdorffSpace SpaceS29 :=
  ⟨kcSpace_spaceS29, not_k1HausdorffSpace_onePoint_rat⟩

/-- `CofiniteTopology ℕ` is $T_1$ yet not a $\mathrm{US}$-space, since the injective enumeration
`n ↦ CofiniteTopology.of n` converges to every point of `CofiniteTopology ℕ`. -/
theorem t1Space_and_not_usSpace_cofiniteTopology_nat :
    T1Space (CofiniteTopology ℕ) ∧ ¬ USSpace (CofiniteTopology ℕ) := by
  refine ⟨inferInstance, fun hus ↦ ?_⟩
  let u : ℕ → CofiniteTopology ℕ := CofiniteTopology.of
  have htend : ∀ x : CofiniteTopology ℕ, Tendsto u atTop (𝓝 x) := fun x ↦ by
    rw [tendsto_nhds]
    intro U hUo hxU
    have hne_univ : Uᶜ ≠ Set.univ := fun h ↦ by
      have hx_compl : x ∈ Uᶜ := h ▸ Set.mem_univ x
      exact hx_compl hxU
    have hfin : Uᶜ.Finite :=
      (CofiniteTopology.isClosed_iff.mp hUo.isClosed_compl).resolve_left hne_univ
    have hpre_fin : (u ⁻¹' Uᶜ).Finite :=
      hfin.preimage CofiniteTopology.of.injective.injOn
    obtain ⟨N, hN⟩ := hpre_fin.bddAbove
    refine mem_atTop_sets.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hnU
    exact (Nat.lt_succ_self N).not_ge (hn.trans (hN hnU))
  have heq : CofiniteTopology.of (0 : ℕ) = CofiniteTopology.of (1 : ℕ) :=
    hus.eq_of_tendsto (htend (CofiniteTopology.of 0)) (htend (CofiniteTopology.of 1))
  exact Nat.zero_ne_one (CofiniteTopology.of.injective heq)

/-- None of the six implications in `separation_implication_chain` reverses:
`SpaceS17`, `SpaceS29`, `SpaceS31`, `SpaceS165`, `SpaceS37`, and `CofiniteTopology ℕ` separate
each adjacent pair in the chain. -/
theorem separation_implication_chain_strict :
    (∃ (X : Type) (t : TopologicalSpace X),
      @K1HausdorffSpace X t ∧ ¬ @T2Space X t) ∧
    (∃ (X : Type) (t : TopologicalSpace X),
      @KCSpace X t ∧ ¬ @K1HausdorffSpace X t) ∧
    (∃ (X : Type) (t : TopologicalSpace X),
      @WeakHausdorffSpace X t ∧ ¬ @KCSpace X t) ∧
    (∃ (X : Type) (t : TopologicalSpace X),
      @K2HausdorffSpace X t ∧ ¬ @WeakHausdorffSpace X t) ∧
    (∃ (X : Type) (t : TopologicalSpace X),
      @USSpace X t ∧ ¬ @K2HausdorffSpace X t) ∧
    (∃ (X : Type) (t : TopologicalSpace X),
      @T1Space X t ∧ ¬ @USSpace X t) :=
  ⟨⟨SpaceS17, inferInstance, k1HausdorffSpace_and_not_t2Space_spaceS17.1,
      k1HausdorffSpace_and_not_t2Space_spaceS17.2⟩,
   ⟨SpaceS29, inferInstance, kcSpace_and_not_k1HausdorffSpace_spaceS29.1,
      kcSpace_and_not_k1HausdorffSpace_spaceS29.2⟩,
   ⟨SpaceS31, inferInstance, weakHausdorffSpace_spaceS31, not_kcSpace_spaceS31⟩,
   ⟨SpaceS165, inferInstance, k2HausdorffSpace_spaceS165, not_weakHausdorffSpace_spaceS165⟩,
   ⟨SpaceS37, inferInstance, inferInstance, not_k2HausdorffSpace_spaceS37⟩,
   ⟨CofiniteTopology ℕ, inferInstance, t1Space_and_not_usSpace_cofiniteTopology_nat.1,
      t1Space_and_not_usSpace_cofiniteTopology_nat.2⟩⟩

end Papers.arxiv_2312_08328
