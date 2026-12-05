module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "On ideals in quantales, II", arXiv:2308.06395v1 (2023-08-11; Appl. Gen. Topol.
26(1), 2025, pp. 483-499), https://arxiv.org/abs/2308.06395. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2308_06395.Topology

/-!
# Connectedness and Continuity of Quantale Spaces

This module formalizes strong disconnectivity of closed subbases, nontrivial idempotents from
strongly disconnected quantale spaces when `jacobsonRadical Q = ⊥`, connectedness of quantale
spaces containing `⊥`, and continuity, embedding, and dense-range criteria for contraction maps
induced by integral quantale homomorphisms.

All paper-specific declarations live in `namespace Papers.arxiv_2308_06395`.

## Main declarations

- `StronglyDisconnects`, `not_connectedSpace_of_stronglyDisconnects`,
  `stronglyDisconnects_isClosed_of_not_connectedSpace`: strong disconnectivity and topological
  disconnectedness.
- `exists_nontrivial_idempotent_of_stronglyDisconnects`: nontrivial idempotent in `Q` when
  `jacobsonRadical Q = ⊥`, all maximal ideals belong to `𝒮`, and `subbasicCloseds 𝒮` strongly
  disconnects `QuantaleSpace 𝒮`.
- `connectedSpace_of_bot_mem`, `connectedSpace_univ`, `connectedSpace_fg`,
  `connectedSpace_principal`, `connectedSpace_proper`, `connectedSpace_fg_proper`,
  `connectedSpace_principal_proper`: connectedness of quantale spaces containing `⊥`.
- `ContractionMaps`, `comapSpace`, `preimage_comapSpace_upArrow_singleton`, `continuous_comapSpace`,
  `comapSpace_injective_of_surjective`, `image_comapSpace_upArrow_of_surjective`,
  `isEmbedding_comapSpace_of_surjective`, `comapSpaceRangeHomeomorph`,
  `isClosedEmbedding_comapSpace_of_surjective`, `comapSpaceUpArrowKerHomeomorph`,
  `closure_image_comapSpace_upArrow_subset`, `closure_image_comapSpace_upArrow_eq_of_mem`,
  `denseRange_comapSpace_implies`, `denseRange_comapSpace_iff_of_bot_mem`,
  `denseRange_comapSpace_proper_iff`: contraction-preserving classes, induced continuous maps,
  embeddings, and dense-range criteria.
- Concrete nontrivial positive and sharpness witnesses on `OfFrame (Bool × Bool)`, `Ideal ℤ`,
  `ChainThreeNil`, `OfFrame Bool`, and `OfFrame (Fin 4) → OfFrame (Fin 3)`.

## Source correspondence

Formalizes Section 6 of Amartya Goswami, "On ideals in quantales, II",
`arXiv:2308.06395v1`:
- Strong disconnectivity (`main.tex:438-440`): `StronglyDisconnects`,
  `not_connectedSpace_of_stronglyDisconnects`, `stronglyDisconnects_isClosed_of_not_connectedSpace`
- `\label{pr1}`: `exists_nontrivial_idempotent_of_stronglyDisconnects`
- `\label{conn}` and Corollary: `connectedSpace_of_bot_mem`, `connectedSpace_proper`,
  `connectedSpace_fg_proper`, `connectedSpace_principal_proper`
- Contraction property and `\label{conmap}`: `ContractionMaps`,
  `comapSpace`, `preimage_comapSpace_upArrow_singleton`, `continuous_comapSpace`,
  `isEmbedding_comapSpace_of_surjective`, `comapSpaceRangeHomeomorph`,
  `comapSpaceUpArrowKerHomeomorph`, `denseRange_comapSpace_implies`,
  `denseRange_comapSpace_iff_of_bot_mem`

## Formalization Notes

- Homomorphism axioms (`arXiv:2308.06395v1`, Section 6): the prose definition omits preservation
  of `⊥` and `⊤`, needed so preimages of ideals are nonempty and properness is preserved.
- Corollary to `\label{conn}` (`arXiv:2308.06395v1`, Section 6): properness of `⊥` requires
  `[Nontrivial Q]`; on a subsingleton quantale the proper ideal space is empty and disconnected.
- Statement discrepancy in `\label{conmap}(2)` (`arXiv:2308.06395v1`, Section 6): surjectivity of
  `φ` makes `comapSpace φ hφ` an injective topological embedding onto its range inside
  `upArrow 𝒮 {φ.ker}`, but `Set.range (comapSpace φ hφ)` need not equal `upArrow 𝒮 {φ.ker}` or
  be closed (so `IsClosedEmbedding` can fail even for `𝒮 = Set.univ, 𝒮' = Set.univ`), witnessed
  by `fin4ToFin3 : OfFrame (Fin 4) → OfFrame (Fin 3)`. Closed embedding and homeomorphism onto
  `upArrow 𝒮 {φ.ker}` hold under lifting (`∀ I ∈ upArrow 𝒮 {φ.ker}, ∃ I',
  φ.comap I'.val = I.val`, or ideal saturation for `𝒮 = 𝒮' = Set.univ`).
- Statement discrepancy in `\label{conmap}(3)` (`\label{den}`, `arXiv:2308.06395v1`, Section 6):
  unconditionally, `closure (comapSpace φ hφ '' upArrow 𝒮' {I'}) ⊆ upArrow 𝒮 {φ.comap I'}` and
  `DenseRange (comapSpace φ hφ) → φ.ker ≤ sInf 𝒮`; equality for `I'` holds when `I' ∈ 𝒮'` and
  the equivalence `DenseRange (comapSpace φ hφ) ↔ φ.ker ≤ sInf 𝒮` holds when `⊥ ∈ 𝒮'`, whereas
  the converse can fail when `⊥ ∉ 𝒮'` (witnessed on `OfFrame (Bool × Bool)`).
-/

@[expose] public section

open Set TopologicalSpace Topology
open scoped Topology PaperLib.Order.Ideal PaperLib.Ideal PaperLib.MultiplicativeLattice.OfFrame
open scoped PaperLib.MultiplicativeLattice.MulLatticeHom

namespace Papers.arxiv_2308_06395

open PaperLib.Quantale
open MultiplicativeLattice (OfFrame)

/-! ### Strong disconnectivity -/

section StrongDisconnectivity

/-- A family `𝒮 : Set (Set X)` of subsets *strongly disconnects* `X` if `𝒮` contains two nonempty
disjoint sets `A` and `B` with `A ∪ B = Set.univ`. -/
def StronglyDisconnects {X : Type*} (𝒮 : Set (Set X)) : Prop :=
  ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B

theorem stronglyDisconnects_def {X : Type*} (𝒮 : Set (Set X)) :
    StronglyDisconnects 𝒮 =
      (∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B) := rfl

@[simp, grind =]
theorem stronglyDisconnects_iff {X : Type*} {𝒮 : Set (Set X)} :
    StronglyDisconnects 𝒮 ↔
      ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B := Iff.rfl

/-- If a collection of closed subsets strongly disconnects a topological space `X`, then `X` is
not connected. -/
theorem not_connectedSpace_of_stronglyDisconnects {X : Type*} [TopologicalSpace X]
    {𝒮 : Set (Set X)} (hclosed : ∀ S ∈ 𝒮, IsClosed S) (hdisc : StronglyDisconnects 𝒮) :
    ¬ ConnectedSpace X := by
  intro hc
  obtain ⟨A, hA𝒮, B, hB𝒮, hAne, hBne, huniv, hdisj⟩ := hdisc
  have hAB : A = Bᶜ := Set.Subset.antisymm hdisj.subset_compl_right fun x hx ↦
    ((huniv.symm.subset (Set.mem_univ x)).elim id fun hxB ↦ absurd hxB hx)
  have hAcl : IsClopen A := ⟨hclosed A hA𝒮, hAB ▸ (hclosed B hB𝒮).isOpen_compl⟩
  rcases isClopen_iff.mp hAcl with rfl | rfl
  · exact hAne.ne_empty rfl
  · obtain ⟨x, hxB⟩ := hBne; exact hdisj.notMem_of_mem_left (Set.mem_univ x) hxB

/-- Every disconnected nonempty topological space is strongly disconnected by the family of all its
closed subsets. -/
theorem stronglyDisconnects_isClosed_of_not_connectedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] (hnot : ¬ ConnectedSpace X) :
    StronglyDisconnects {F : Set X | IsClosed F} := by
  have hnot_pre : ¬ IsPreconnected (Set.univ : Set X) :=
    fun h ↦ hnot (connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, h⟩)
  rw [isPreconnected_closed_iff] at hnot_pre; push Not at hnot_pre
  obtain ⟨F, G, hF, hG, huniv, ⟨x, _, hxF⟩, ⟨y, _, hyG⟩, hdisj⟩ := hnot_pre
  refine ⟨F, hF, G, hG, ⟨x, hxF⟩, ⟨y, hyG⟩, Set.univ_subset_iff.mp huniv, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty]; simpa using hdisj

end StrongDisconnectivity

/-! ### Disconnectedness and nontrivial idempotents -/

section IdempotentFromDisconnectivity

/-- In an integral commutative quantale `Q` with `jacobsonRadical Q = ⊥`, if a spectrum `𝒮`
containing all maximal ideals has strongly disconnected subbasic closed sets
`subbasicCloseds 𝒮`, then `Q` possesses a nontrivial idempotent element `e` (`e ≠ ⊥`, `e ≠ ⊤`,
`e * e = e`). -/
theorem exists_nontrivial_idempotent_of_stronglyDisconnects {Q : Type*} [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] [MultiplicativeLattice.IsIntegral Q]
    {𝒮 : Set (Order.Ideal Q)} (hjac : jacobsonRadical Q = ⊥)
    (hmax : ∀ M : Order.Ideal Q, M.IsMaximal → M ∈ 𝒮)
    (hdisc : StronglyDisconnects (subbasicCloseds 𝒮)) :
    ∃ e : Q, e ≠ ⊥ ∧ e ≠ ⊤ ∧ e * e = e := by
  obtain ⟨A, ⟨X, rfl⟩, B, ⟨Y, rfl⟩, hAne, hBne, huniv, hdisj⟩ := hdisc
  have hX : X.Nonempty := nonempty_of_upArrow_nonempty hAne
  have hY : Y.Nonempty := nonempty_of_upArrow_nonempty hBne
  let I : Order.Ideal Q := sInf X
  let J : Order.Ideal Q := sInf Y
  rw [upArrow_eq_upArrow_singleton_sInf hX] at hAne huniv hdisj
  rw [upArrow_eq_upArrow_singleton_sInf hY] at hBne huniv hdisj
  have hinter : upArrow 𝒮 {I ⊔ J} = ∅ := by
    rw [← upArrow_singleton_inter_singleton, hdisj.inter_eq]
  have hIJ_top : I ⊔ J = ⊤ := by
    by_contra hne
    obtain ⟨M, hle, hM⟩ := (Order.Ideal.isProper_iff_ne_top.mpr hne).exists_le_maximal
    have hmem : QuantaleSpace.mk M (hmax M hM) ∈ upArrow 𝒮 {I ⊔ J} :=
      mem_upArrow_singleton.mpr hle
    rw [hinter] at hmem; exact hmem
  have hqmul_bot : qmul I J = ⊥ := by
    refine le_antisymm ?_ bot_le; rw [← hjac, jacobsonRadical_def]
    refine le_sInf fun M hM ↦ ?_
    have hMmem : QuantaleSpace.mk M (hmax M hM) ∈ upArrow 𝒮 {I} ∪ upArrow 𝒮 {J} :=
      huniv ▸ Set.mem_univ _
    exact hMmem.elim (fun h ↦ (qmul_le_left I J).trans (mem_upArrow_singleton.mp h))
      fun h ↦ (qmul_le_right I J).trans (mem_upArrow_singleton.mp h)
  have hI_ne_top : I ≠ ⊤ := fun hItop ↦ by
    obtain ⟨K, hKA⟩ := hAne
    have hKtop : K.val = ⊤ := top_unique (hItop ▸ mem_upArrow_singleton.mp hKA)
    exact hdisj.notMem_of_mem_left hKA (mem_upArrow_singleton.mpr (hKtop ▸ le_top))
  have hJ_ne_top : J ≠ ⊤ := fun hJtop ↦ by
    obtain ⟨K, hKB⟩ := hBne
    have hKtop : K.val = ⊤ := top_unique (hJtop ▸ mem_upArrow_singleton.mp hKB)
    exact hdisj.notMem_of_mem_right hKB (mem_upArrow_singleton.mpr (hKtop ▸ le_top))
  obtain ⟨x, hxI, y, hyJ, htop_le⟩ :=
    Order.Ideal.mem_sup.mp (show (⊤ : Q) ∈ I ⊔ J from hIJ_top ▸ Set.mem_univ _)
  have hsup : x ⊔ y = ⊤ := top_unique htop_le
  have hx_ne_bot : x ≠ ⊥ := fun hxbot ↦
    hJ_ne_top (Order.Ideal.top_of_top_mem ((by simpa [hxbot] using hsup : y = ⊤) ▸ hyJ))
  have hx_ne_top : x ≠ ⊤ := fun hxtop ↦ hI_ne_top (Order.Ideal.top_of_top_mem (hxtop ▸ hxI))
  have hxy_bot : x * y = ⊥ := by
    have hmem : x * y ∈ qmul I J := mul_mem_qmul hxI hyJ
    rwa [hqmul_bot, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
  have hxx : x * x = x := by
    calc x * x = x * x ⊔ ⊥ := (sup_bot_eq _).symm
      _ = x * x ⊔ x * y := by rw [hxy_bot]
      _ = x * (x ⊔ y) := by rw [Quantale.mul_sup_distrib]
      _ = x * ⊤ := by rw [hsup]
      _ = x := MultiplicativeLattice.mul_top x
  exact ⟨x, hx_ne_bot, hx_ne_top, hxx⟩

end IdempotentFromDisconnectivity

/-! ### Connectedness of quantale spaces containing the zero ideal -/

section Connectedness

/-- If `(⊥ : Order.Ideal Q) ∈ 𝒮`, then `QuantaleSpace 𝒮` is connected. -/
theorem connectedSpace_of_bot_mem {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {𝒮 : Set (Order.Ideal Q)} (hbot : (⊥ : Order.Ideal Q) ∈ 𝒮) :
    ConnectedSpace (QuantaleSpace 𝒮) := by
  let pbot : QuantaleSpace 𝒮 := QuantaleSpace.mk ⊥ hbot
  have hirr : IsIrreducible (Set.univ : Set (QuantaleSpace 𝒮)) := by
    rw [← upArrow_singleton_bot (Q := Q) 𝒮]; exact isIrreducible_upArrow_singleton 𝒮 pbot
  exact { isPreconnected_univ := hirr.2.isPreconnected, toNonempty := ⟨pbot⟩ }

/-- The quantale space of all order ideals of `Q` is connected. -/
theorem connectedSpace_univ {Q : Type*} [SemilatticeSup Q] [OrderBot Q] :
    ConnectedSpace (QuantaleSpace (Set.univ : Set (Order.Ideal Q))) :=
  connectedSpace_of_bot_mem (Set.mem_univ _)

/-- The quantale space of all finitely generated order ideals of an integral commutative quantale
is connected. -/
theorem connectedSpace_fg {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [MultiplicativeLattice.IsIntegral Q] :
    ConnectedSpace (QuantaleSpace {I : Order.Ideal Q | IsFinitelyGenerated I}) :=
  connectedSpace_of_bot_mem ⟨{⊥}, Set.finite_singleton ⊥, Set.singleton_nonempty ⊥,
    ((qspan_singleton_eq_principal (⊥ : Q)).trans Order.Ideal.principal_bot).symm⟩

/-- The quantale space of all principal order ideals of `Q` is connected. -/
theorem connectedSpace_principal {Q : Type*} [SemilatticeSup Q] [OrderBot Q] :
    ConnectedSpace (QuantaleSpace {I : Order.Ideal Q | I.IsPrincipal}) :=
  connectedSpace_of_bot_mem ⟨⊥, Order.Ideal.principal_bot.symm⟩

private lemma isProper_bot_of_nontrivial {Q : Type*} [PartialOrder Q] [OrderBot Q] [OrderTop Q]
    [Nontrivial Q] : (⊥ : Order.Ideal Q).IsProper := by
  rw [← Order.Ideal.principal_bot, Order.Ideal.isProper_principal_iff]
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  exact fun h ↦ hab (le_antisymm ((le_top.trans_eq h.symm).trans bot_le)
    ((le_top.trans_eq h.symm).trans bot_le))

/-- In any nontrivial bounded join-semilattice `Q`, the quantale space of proper ideals is
connected. -/
theorem connectedSpace_proper {Q : Type*} [SemilatticeSup Q] [OrderBot Q] [OrderTop Q]
    [Nontrivial Q] : ConnectedSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper}) :=
  connectedSpace_of_bot_mem isProper_bot_of_nontrivial

/-- In any nontrivial integral commutative quantale `Q`, the quantale space of finitely generated
proper ideals is connected. -/
theorem connectedSpace_fg_proper {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [MultiplicativeLattice.IsIntegral Q] [Nontrivial Q] :
    ConnectedSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper ∧ IsFinitelyGenerated I}) :=
  connectedSpace_of_bot_mem ⟨Order.Ideal.isProper_principal_iff.mpr bot_ne_top,
    {⊥}, Set.finite_singleton ⊥, Set.singleton_nonempty ⊥,
    ((qspan_singleton_eq_principal (⊥ : Q)).trans Order.Ideal.principal_bot).symm⟩

/-- In any nontrivial bounded join-semilattice `Q`, the quantale space of principal proper ideals
is connected. -/
theorem connectedSpace_principal_proper {Q : Type*} [SemilatticeSup Q] [OrderBot Q] [OrderTop Q]
    [Nontrivial Q] :
    ConnectedSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper ∧ I.IsPrincipal}) :=
  connectedSpace_of_bot_mem ⟨isProper_bot_of_nontrivial, ⊥, Order.Ideal.principal_bot.symm⟩

/-- On a subsingleton bounded join-semilattice `Q`, the space of proper ideals is empty and hence
not connected. -/
theorem not_connectedSpace_proper_of_subsingleton {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    [OrderTop Q] [Subsingleton Q] :
    ¬ ConnectedSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper}) := by
  intro hc; obtain ⟨I⟩ := hc.toNonempty
  exact I.mem.top_notMem ((Subsingleton.elim (⊥ : Q) ⊤) ▸ I.val.bot_mem)

end Connectedness

/-! ### Contraction property and induced continuous maps -/

section Contraction
variable {Q Q' : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']

/-- Predicate stating that `φ : IntegralHom Q Q'` pulls every ideal in `𝒮'` back into `𝒮`. -/
def ContractionMaps (φ : IntegralHom Q Q') (𝒮 : Set (Order.Ideal Q))
    (𝒮' : Set (Order.Ideal Q')) : Prop :=
  ∀ ⦃I' : Order.Ideal Q'⦄, I' ∈ 𝒮' → φ.comap I' ∈ 𝒮

theorem contractionMaps_def (φ : IntegralHom Q Q') (𝒮 : Set (Order.Ideal Q))
    (𝒮' : Set (Order.Ideal Q')) :
    ContractionMaps φ 𝒮 𝒮' = ∀ ⦃I' : Order.Ideal Q'⦄, I' ∈ 𝒮' → φ.comap I' ∈ 𝒮 := rfl

@[simp, grind =]
theorem contractionMaps_iff {φ : IntegralHom Q Q'} {𝒮 : Set (Order.Ideal Q)}
    {𝒮' : Set (Order.Ideal Q')} :
    ContractionMaps φ 𝒮 𝒮' ↔ ∀ ⦃I' : Order.Ideal Q'⦄, I' ∈ 𝒮' → φ.comap I' ∈ 𝒮 := Iff.rfl

/-- Every `IntegralHom` pulls any ideal class back into `Set.univ`. -/
theorem contractionMaps_univ (φ : IntegralHom Q Q') (𝒮' : Set (Order.Ideal Q')) :
    ContractionMaps φ Set.univ 𝒮' := fun _ _ ↦ Set.mem_univ _

/-- Proper ideals satisfy the contraction property for every `IntegralHom`. -/
theorem contractionMaps_proper (φ : IntegralHom Q Q') :
    ContractionMaps φ {I : Order.Ideal Q | I.IsProper} {I' : Order.Ideal Q' | I'.IsProper} :=
  fun _ hI' ↦ φ.comap_isProper hI'

/-- Multiplicatively prime ideals satisfy the contraction property for every `IntegralHom`. -/
theorem contractionMaps_mulPrime (φ : IntegralHom Q Q') :
    ContractionMaps φ {P : Order.Ideal Q | IsMulPrime P}
      {P' : Order.Ideal Q' | IsMulPrime P'} := fun _ hP' ↦ φ.comap_isMulPrime hP'

end Contraction

section ContractionMonoid
variable {Q Q' : Type*} [CompleteLattice Q] [Monoid Q] [CompleteLattice Q'] [Monoid Q']

/-- Multiplicatively primary ideals satisfy the contraction property for every `IntegralHom`
between complete lattice monoids. -/
theorem contractionMaps_mulPrimary (φ : IntegralHom Q Q') :
    ContractionMaps φ {I : Order.Ideal Q | IsMulPrimary I}
      {I' : Order.Ideal Q' | IsMulPrimary I'} := fun _ hI' ↦ φ.comap_isMulPrimary hI'

/-- Multiplicatively radical ideals satisfy the contraction property for every `IntegralHom`
between complete lattice monoids. -/
theorem contractionMaps_mulRadical (φ : IntegralHom Q Q') :
    ContractionMaps φ {I : Order.Ideal Q | IsMulRadical I}
      {I' : Order.Ideal Q' | IsMulRadical I'} := fun _ hI' ↦ φ.comap_isMulRadical hI'

end ContractionMonoid

section ComapAPI
variable {Q Q' Q'' : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']
  [CompleteLattice Q''] [Mul Q'']

@[simp, grind =]
theorem comap_id (I : Order.Ideal Q) : (IntegralHom.id Q).comap I = I := by
  ext x; simp [IntegralHom.mem_comap_iff]

@[simp, grind =]
theorem comap_comp (ψ : IntegralHom Q' Q'') (φ : IntegralHom Q Q') (I'' : Order.Ideal Q'') :
    (ψ.comp φ).comap I'' = φ.comap (ψ.comap I'') := by
  ext x; simp [IntegralHom.mem_comap_iff]

/-- Contraction along an `IntegralHom` is monotone in the ideal. -/
theorem comap_mono (φ : IntegralHom Q Q') {I' J' : Order.Ideal Q'} (h : I' ≤ J') :
    φ.comap I' ≤ φ.comap J' := fun _ hx ↦ h hx

/-- For a surjective `IntegralHom`, contraction reflects as well as preserves ideal inclusion. -/
theorem comap_le_comap_iff_of_surjective (φ : IntegralHom Q Q')
    (hsurj : Function.Surjective φ) {I' J' : Order.Ideal Q'} :
    φ.comap I' ≤ φ.comap J' ↔ I' ≤ J' := by
  refine ⟨fun h y hy ↦ ?_, comap_mono φ⟩
  obtain ⟨x, rfl⟩ := hsurj y; exact h hy

end ComapAPI

/-- The identity `IntegralHom` maps any ideal class `𝒮` into itself. -/
theorem contractionMaps_id {Q : Type*} [CompleteLattice Q] [Mul Q] (𝒮 : Set (Order.Ideal Q)) :
    ContractionMaps (IntegralHom.id Q) 𝒮 𝒮 := fun I' hI' ↦ by simpa using hI'

/-- Contraction classes compose along `IntegralHom.comp`. -/
theorem ContractionMaps.comp {Q Q' Q'' : Type*} [CompleteLattice Q] [Mul Q]
    [CompleteLattice Q'] [Mul Q'] [CompleteLattice Q''] [Mul Q'']
    {ψ : IntegralHom Q' Q''} {φ : IntegralHom Q Q'}
    {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')} {𝒮'' : Set (Order.Ideal Q'')}
    (hψ : ContractionMaps ψ 𝒮' 𝒮'') (hφ : ContractionMaps φ 𝒮 𝒮') :
    ContractionMaps (ψ.comp φ) 𝒮 𝒮'' := fun I'' hI'' ↦ by simpa using hφ (hψ hI'')

section ComapSpace
variable {Q Q' : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']

/-- Induced map `QuantaleSpace 𝒮' → QuantaleSpace 𝒮` sending `I'` to `φ.comap I'.val`. -/
def comapSpace {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}
    (φ : IntegralHom Q Q') (hφ : ContractionMaps φ 𝒮 𝒮') :
    QuantaleSpace 𝒮' → QuantaleSpace 𝒮 := fun I' ↦ QuantaleSpace.mk (φ.comap I'.val) (hφ I'.mem)

theorem comapSpace_def {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}
    (φ : IntegralHom Q Q') (hφ : ContractionMaps φ 𝒮 𝒮') (I' : QuantaleSpace 𝒮') :
    comapSpace φ hφ I' = QuantaleSpace.mk (φ.comap I'.val) (hφ I'.mem) := rfl

@[simp, grind =]
theorem comapSpace_val {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}
    (φ : IntegralHom Q Q') (hφ : ContractionMaps φ 𝒮 𝒮') (I' : QuantaleSpace 𝒮') :
    (comapSpace φ hφ I').val = φ.comap I'.val := rfl

@[simp, grind =]
theorem comapSpace_id {𝒮 : Set (Order.Ideal Q)}
    (h : ContractionMaps (IntegralHom.id Q) 𝒮 𝒮) (I : QuantaleSpace 𝒮) :
    comapSpace (IntegralHom.id Q) h I = I := by ext; simp

/-- Pointfree identity law for `comapSpace`. -/
theorem comapSpace_id_eq {𝒮 : Set (Order.Ideal Q)}
    (h : ContractionMaps (IntegralHom.id Q) 𝒮 𝒮) :
    comapSpace (IntegralHom.id Q) h = id := funext (comapSpace_id h)

section Comp
variable {Q'' : Type*} [CompleteLattice Q''] [Mul Q'']

/-- Composition law for `comapSpace`. -/
theorem comapSpace_comp {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}
    {𝒮'' : Set (Order.Ideal Q'')} {ψ : IntegralHom Q' Q''} {φ : IntegralHom Q Q'}
    (hψ : ContractionMaps ψ 𝒮' 𝒮'') (hφ : ContractionMaps φ 𝒮 𝒮')
    (I'' : QuantaleSpace 𝒮'') :
    comapSpace (ψ.comp φ) (hψ.comp hφ) I'' = comapSpace φ hφ (comapSpace ψ hψ I'') := by ext; simp

/-- Pointfree composition law for `comapSpace`. -/
theorem comapSpace_comp_eq {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}
    {𝒮'' : Set (Order.Ideal Q'')} {ψ : IntegralHom Q' Q''} {φ : IntegralHom Q Q'}
    (hψ : ContractionMaps ψ 𝒮' 𝒮'') (hφ : ContractionMaps φ 𝒮 𝒮') :
    comapSpace (ψ.comp φ) (hψ.comp hφ) = comapSpace φ hφ ∘ comapSpace ψ hψ :=
  funext (comapSpace_comp hψ hφ)

end Comp

section ComapSpaceMaps
variable {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}

/-- Every contraction-respecting `IntegralHom` induces a continuous map `comapSpace φ hφ`. -/
theorem continuous_comapSpace (φ : IntegralHom Q Q') (hφ : ContractionMaps φ 𝒮 𝒮') :
    Continuous (comapSpace φ hφ) := by
  change Continuous[quantaleTopology 𝒮', quantaleTopology 𝒮] (comapSpace φ hφ)
  rw [quantaleTopology_def 𝒮, continuous_generateFrom_iff]
  rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
  rw [Set.preimage_compl, isOpen_compl_iff]
  by_cases hX : X.Nonempty
  · have hpre :
        comapSpace φ hφ ⁻¹' upArrow 𝒮 X =
          ⋂ x ∈ ((sInf X : Order.Ideal Q) : Set Q),
            upArrow 𝒮' {Order.Ideal.principal (φ x)} := by
      ext I'
      simp only [Set.mem_preimage, mem_upArrow_iff_of_nonempty hX, comapSpace_val,
        Set.mem_iInter, SetLike.mem_coe, mem_upArrow_singleton, Order.Ideal.principal_le_iff]
      exact IsConcreteLE.le_iff
    rw [hpre]; exact isClosed_biInter fun x _ ↦ isClosed_upArrow 𝒮' _
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, upArrow_empty, Set.preimage_empty]
    exact isClosed_empty

/-- If `φ` is surjective, then `comapSpace φ hφ` is injective. -/
theorem comapSpace_injective_of_surjective (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ) :
    Function.Injective (comapSpace φ hφ) := by
  intro I₁' I₂' heq; apply QuantaleSpace.ext
  refine le_antisymm ?_ ?_ <;>
    rw [← comap_le_comap_iff_of_surjective φ hsurj, ← comapSpace_val φ hφ I₁',
      ← comapSpace_val φ hφ I₂', heq]

/-- For a surjective `IntegralHom`, the image of `upArrow 𝒮' {I'}` under `comapSpace φ hφ` is
`upArrow 𝒮 {φ.comap I'} ∩ Set.range (comapSpace φ hφ)`. -/
theorem image_comapSpace_upArrow_of_surjective (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ)
    (I' : Order.Ideal Q') :
    comapSpace φ hφ '' upArrow 𝒮' {I'} =
      upArrow 𝒮 {φ.comap I'} ∩ Set.range (comapSpace φ hφ) := by
  ext J; constructor
  · rintro ⟨J', hJ', rfl⟩; refine ⟨?_, J', rfl⟩
    rw [mem_upArrow_singleton] at hJ' ⊢; exact comap_mono φ hJ'
  · rintro ⟨hJ, J', rfl⟩; refine ⟨J', ?_, rfl⟩
    rw [mem_upArrow_singleton] at hJ ⊢
    exact (comap_le_comap_iff_of_surjective φ hsurj).mp hJ

/-- The range of `comapSpace φ hφ` is always contained in `upArrow 𝒮 {φ.ker}`. -/
theorem range_comapSpace_subset_upArrow_ker (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') :
    Set.range (comapSpace φ hφ) ⊆ upArrow 𝒮 {φ.ker} := by
  rintro _ ⟨I', rfl⟩; rw [mem_upArrow_singleton, comapSpace_val, φ.ker_eq_comap_bot]
  exact comap_mono φ bot_le

/-- If `φ` is surjective, then `comapSpace φ hφ` is a topological inducing map. -/
theorem isInducing_comapSpace_of_surjective (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ) :
    Topology.IsInducing (comapSpace φ hφ) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp (continuous_comapSpace φ hφ)) ?_⟩
  change TopologicalSpace.induced (comapSpace φ hφ) (quantaleTopology 𝒮) ≤ quantaleTopology 𝒮'
  rw [quantaleTopology_def 𝒮']; refine le_generateFrom ?_
  rintro _ ⟨_, ⟨X', rfl⟩, rfl⟩; rw [isOpen_induced_iff]
  by_cases hX' : X'.Nonempty
  · refine ⟨(upArrow 𝒮 {φ.comap (sInf X')})ᶜ, (isClosed_upArrow 𝒮 _).isOpen_compl, ?_⟩
    ext J'
    simp [mem_upArrow_iff_of_nonempty hX', comap_le_comap_iff_of_surjective φ hsurj]
  · rw [Set.not_nonempty_iff_eq_empty.mp hX', upArrow_empty, Set.compl_empty]
    exact ⟨Set.univ, isOpen_univ, rfl⟩

/-- If `φ` is surjective, then `comapSpace φ hφ` is a topological embedding. -/
theorem isEmbedding_comapSpace_of_surjective (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ) :
    Topology.IsEmbedding (comapSpace φ hφ) :=
  ⟨isInducing_comapSpace_of_surjective φ hφ hsurj,
    comapSpace_injective_of_surjective φ hφ hsurj⟩

/-- If `φ` is surjective, then `comapSpace φ hφ` induces a homeomorphism onto its range. -/
noncomputable def comapSpaceRangeHomeomorph (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ) :
    QuantaleSpace 𝒮' ≃ₜ Set.range (comapSpace φ hφ) :=
  (isEmbedding_comapSpace_of_surjective φ hφ hsurj).toHomeomorph

@[simp, grind =]
theorem comapSpaceRangeHomeomorph_apply (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ)
    (I' : QuantaleSpace 𝒮') :
    (comapSpaceRangeHomeomorph φ hφ hsurj I' : QuantaleSpace 𝒮) =
      comapSpace φ hφ I' := rfl

/-- If every `I ∈ upArrow 𝒮 {φ.ker}` lifts to `QuantaleSpace 𝒮'`, then
`Set.range (comapSpace φ hφ) = upArrow 𝒮 {φ.ker}`. -/
theorem range_comapSpace_eq_upArrow_ker (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮')
    (hlift : ∀ I ∈ upArrow 𝒮 {φ.ker}, ∃ I' : QuantaleSpace 𝒮', φ.comap I'.val = I.val) :
    Set.range (comapSpace φ hφ) = upArrow 𝒮 {φ.ker} := by
  refine Set.Subset.antisymm (range_comapSpace_subset_upArrow_ker φ hφ) fun I hI ↦ ?_
  obtain ⟨I', hI'⟩ := hlift I hI; exact ⟨I', QuantaleSpace.ext hI'⟩

/-- If every `I ∈ upArrow 𝒮 {φ.ker}` lifts to `QuantaleSpace 𝒮'`, then the range of
`comapSpace φ hφ` is closed. -/
theorem isClosed_range_comapSpace (φ : IntegralHom Q Q') (hφ : ContractionMaps φ 𝒮 𝒮')
    (hlift : ∀ I ∈ upArrow 𝒮 {φ.ker}, ∃ I' : QuantaleSpace 𝒮', φ.comap I'.val = I.val) :
    IsClosed (Set.range (comapSpace φ hφ)) := by
  rw [range_comapSpace_eq_upArrow_ker φ hφ hlift]; exact isClosed_upArrow 𝒮 {φ.ker}

/-- If `φ` is surjective and `Set.range (comapSpace φ hφ)` is closed, then `comapSpace φ hφ` is a
closed topological embedding. -/
theorem isClosedEmbedding_comapSpace_of_surjective (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ)
    (hclosed : IsClosed (Set.range (comapSpace φ hφ))) :
    Topology.IsClosedEmbedding (comapSpace φ hφ) :=
  ⟨isEmbedding_comapSpace_of_surjective φ hφ hsurj, hclosed⟩

/-- If `φ` is surjective and every `I ∈ upArrow 𝒮 {φ.ker}` lifts to `QuantaleSpace 𝒮'`, then
`comapSpace φ hφ` is a closed embedding. -/
theorem isClosedEmbedding_comapSpace_of_lift (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ)
    (hlift : ∀ I ∈ upArrow 𝒮 {φ.ker}, ∃ I' : QuantaleSpace 𝒮', φ.comap I'.val = I.val) :
    Topology.IsClosedEmbedding (comapSpace φ hφ) :=
  isClosedEmbedding_comapSpace_of_surjective φ hφ hsurj (isClosed_range_comapSpace φ hφ hlift)

/-- If `φ` is surjective and every `I ∈ upArrow 𝒮 {φ.ker}` lifts to `QuantaleSpace 𝒮'`, then
`QuantaleSpace 𝒮'` is homeomorphic to `upArrow 𝒮 {φ.ker}`. -/
noncomputable def comapSpaceUpArrowKerHomeomorph (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ)
    (hlift : ∀ I ∈ upArrow 𝒮 {φ.ker}, ∃ I' : QuantaleSpace 𝒮', φ.comap I'.val = I.val) :
    QuantaleSpace 𝒮' ≃ₜ upArrow 𝒮 {φ.ker} :=
  (comapSpaceRangeHomeomorph φ hφ hsurj).trans
    (Homeomorph.setCongr (range_comapSpace_eq_upArrow_ker φ hφ hlift))

@[simp, grind =]
theorem comapSpaceUpArrowKerHomeomorph_apply (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hsurj : Function.Surjective φ)
    (hlift : ∀ I ∈ upArrow 𝒮 {φ.ker}, ∃ I' : QuantaleSpace 𝒮', φ.comap I'.val = I.val)
    (I' : QuantaleSpace 𝒮') :
    (comapSpaceUpArrowKerHomeomorph φ hφ hsurj hlift I' : QuantaleSpace 𝒮) =
      comapSpace φ hφ I' := rfl

/-- `closure (comapSpace φ hφ '' upArrow 𝒮' {I'})` is contained in `upArrow 𝒮 {φ.comap I'}`. -/
theorem closure_image_comapSpace_upArrow_subset (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (I' : Order.Ideal Q') :
    closure (comapSpace φ hφ '' upArrow 𝒮' {I'}) ⊆ upArrow 𝒮 {φ.comap I'} := by
  refine closure_minimal ?_ (isClosed_upArrow 𝒮 {φ.comap I'})
  rintro _ ⟨J', hJ', rfl⟩; rw [mem_upArrow_singleton] at hJ' ⊢; exact comap_mono φ hJ'

/-- Whenever `I' ∈ 𝒮'`, `closure (comapSpace φ hφ '' upArrow 𝒮' {I'}) = upArrow 𝒮 {φ.comap I'}`. -/
theorem closure_image_comapSpace_upArrow_eq_of_mem (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') {I' : Order.Ideal Q'} (hI' : I' ∈ 𝒮') :
    closure (comapSpace φ hφ '' upArrow 𝒮' {I'}) = upArrow 𝒮 {φ.comap I'} := by
  refine Set.Subset.antisymm (closure_image_comapSpace_upArrow_subset φ hφ I') ?_
  let p' : QuantaleSpace 𝒮' := QuantaleSpace.mk I' hI'
  have hsub : {comapSpace φ hφ p'} ⊆ comapSpace φ hφ '' upArrow 𝒮' {I'} :=
    Set.singleton_subset_iff.mpr ⟨p', by simp [p'], rfl⟩
  simpa [QuantaleSpace.closure_singleton, p'] using closure_mono hsub

/-- If `comapSpace φ hφ` has dense range, then `φ.ker ≤ sInf 𝒮`. -/
theorem denseRange_comapSpace_implies (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hdense : DenseRange (comapSpace φ hφ)) :
    φ.ker ≤ sInf 𝒮 := by
  refine le_sInf fun I hI ↦ ?_
  have hsub : closure (Set.range (comapSpace φ hφ)) ⊆ upArrow 𝒮 {φ.ker} :=
    closure_minimal (range_comapSpace_subset_upArrow_ker φ hφ) (isClosed_upArrow _ _)
  exact mem_upArrow_singleton.mp (hsub (hdense (QuantaleSpace.mk I hI)))

/-- Whenever `(⊥ : Order.Ideal Q') ∈ 𝒮'`, `DenseRange (comapSpace φ hφ) ↔ φ.ker ≤ sInf 𝒮`. -/
theorem denseRange_comapSpace_iff_of_bot_mem (φ : IntegralHom Q Q')
    (hφ : ContractionMaps φ 𝒮 𝒮') (hbot : (⊥ : Order.Ideal Q') ∈ 𝒮') :
    DenseRange (comapSpace φ hφ) ↔ φ.ker ≤ sInf 𝒮 := by
  have hcl : closure (Set.range (comapSpace φ hφ)) = upArrow 𝒮 {φ.ker} := by
    have h := closure_image_comapSpace_upArrow_eq_of_mem φ hφ hbot
    rwa [upArrow_singleton_bot, Set.image_univ, ← φ.ker_eq_comap_bot] at h
  rw [denseRange_iff_closure_range, hcl]
  refine ⟨fun huniv ↦ le_sInf fun I hI ↦ mem_upArrow_singleton.mp
    (huniv ▸ Set.mem_univ (QuantaleSpace.mk I hI)), fun hle ↦ ?_⟩
  ext I; simp only [Set.mem_univ, iff_true, mem_upArrow_singleton]
  exact hle.trans (sInf_le I.mem)

end ComapSpaceMaps

/-- For `𝒮 = Set.univ` and `𝒮' = Set.univ`, if `φ` is surjective and every ideal above `φ.ker`
is `φ`-saturated (`∀ x y, φ x = φ y → y ∈ I → x ∈ I`), then `QuantaleSpace Set.univ` of `Q'` is
homeomorphic to `upArrow Set.univ {φ.ker}`. -/
noncomputable def comapSpaceUpArrowKerUnivHomeomorph (φ : IntegralHom Q Q')
    (hsurj : Function.Surjective φ)
    (hsat : ∀ I : Order.Ideal Q, φ.ker ≤ I → ∀ x y : Q, φ x = φ y → y ∈ I → x ∈ I) :
    QuantaleSpace (Set.univ : Set (Order.Ideal Q')) ≃ₜ
      upArrow (Set.univ : Set (Order.Ideal Q)) {φ.ker} :=
  comapSpaceUpArrowKerHomeomorph φ (contractionMaps_univ φ _) hsurj fun I hI ↦ by
    have hker : φ.ker ≤ I.val := mem_upArrow_singleton.mp hI
    let I' : Order.Ideal Q' :=
      PaperLib.Order.Ideal.ofSupClosed (φ '' (I.val : Set Q)) ⟨⊥, ⊥, I.val.bot_mem, map_bot φ⟩
        (by
          rintro a b hab ⟨y, hyI, rfl⟩
          obtain ⟨x, rfl⟩ := hsurj b
          have hxy : φ (x ⊓ y) = φ x := by rw [map_inf, inf_eq_left.mpr hab]
          exact ⟨x, hsat I.val hker x (x ⊓ y) hxy.symm (I.val.lower inf_le_right hyI), rfl⟩)
        (by
          rintro _ ⟨x, hxI, rfl⟩ _ ⟨y, hyI, rfl⟩
          exact ⟨x ⊔ y, I.val.sup_mem hxI hyI, map_sup φ x y⟩)
    refine ⟨QuantaleSpace.mk I' (Set.mem_univ _), ?_⟩
    ext x; simp only [IntegralHom.mem_comap_iff, SetLike.mem_coe]
    exact ⟨fun ⟨y, hyI, hyx⟩ ↦ hsat I.val hker x y hyx.symm hyI, fun hxI ↦ ⟨x, hxI, rfl⟩⟩

/-- For any nontrivial `Q'`, `comapSpace φ` on proper ideals has dense range iff `φ.ker` is
contained in the infimum of all proper ideals of `Q`. -/
theorem denseRange_comapSpace_proper_iff [Nontrivial Q'] (φ : IntegralHom Q Q') :
    DenseRange (comapSpace φ (contractionMaps_proper φ)) ↔
      φ.ker ≤ sInf {I : Order.Ideal Q | I.IsProper} :=
  denseRange_comapSpace_iff_of_bot_mem φ (contractionMaps_proper φ)
    (Order.Ideal.isProper_principal_iff.mpr bot_ne_top)

end ComapSpace

section ComapSpacePreimage

/-- Preimage of a singleton subbasic closed set `upArrow 𝒮 {I}` under `comapSpace` equals
`upArrow 𝒮' {qspan (φ '' (I : Set Q))}`. -/
theorem preimage_comapSpace_upArrow_singleton {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [MultiplicativeLattice.IsIntegral Q']
    {𝒮 : Set (Order.Ideal Q)} {𝒮' : Set (Order.Ideal Q')}
    (φ : IntegralHom Q Q') (hφ : ContractionMaps φ 𝒮 𝒮') (I : Order.Ideal Q) :
    comapSpace φ hφ ⁻¹' upArrow 𝒮 {I} =
      upArrow 𝒮' {qspan (φ '' (I : Set Q))} := by
  ext I'
  simp only [Set.mem_preimage, mem_upArrow_singleton, comapSpace_val,
    qspan_le_iff, Set.image_subset_iff]
  rfl

end ComapSpacePreimage

/-! ### Concrete nontrivial witnesses and sharpness counterexamples -/

section ConcreteWitnesses

private lemma boolProd_proper_cases {I : Order.Ideal (OfFrame (Bool × Bool))}
    (hI : I.IsProper) :
    I = ⊥ ∨ I = Order.Ideal.principal (OfFrame.toOfFrame (true, false)) ∨
      I = Order.Ideal.principal (OfFrame.toOfFrame (false, true)) := by
  have htop_not : OfFrame.toOfFrame (true, true) ∉ I := hI.top_notMem
  by_cases htf : OfFrame.toOfFrame (true, false) ∈ I
  · have hft_not : OfFrame.toOfFrame (false, true) ∉ I := fun hft ↦
      htop_not ((by rfl :
        OfFrame.toOfFrame (true, false) ⊔ OfFrame.toOfFrame (false, true) =
          OfFrame.toOfFrame (true, true)) ▸ I.sup_mem htf hft)
    refine Or.inr (Or.inl (le_antisymm ?_ (Order.Ideal.principal_le_iff.mpr htf)))
    rintro ⟨⟨a, b⟩⟩ hx
    rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
    cases a <;> cases b <;> first | decide | exact absurd hx hft_not | exact absurd hx htop_not
  · by_cases hft : OfFrame.toOfFrame (false, true) ∈ I
    · refine Or.inr (Or.inr (le_antisymm ?_ (Order.Ideal.principal_le_iff.mpr hft)))
      rintro ⟨⟨a, b⟩⟩ hx
      rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
      cases a <;> cases b <;> first | decide | exact absurd hx htf | exact absurd hx htop_not
    · left; refine le_antisymm ?_ bot_le
      rintro ⟨⟨a, b⟩⟩ hx
      rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
        ← OfFrame.of_le_of, OfFrame.of_bot]
      cases a <;> cases b <;>
        first | decide | exact absurd hx hft | exact absurd hx htf | exact absurd hx htop_not

private lemma isMaximal_principal_boolProd_tf :
    (Order.Ideal.principal (OfFrame.toOfFrame (true, false))).IsMaximal := by
  refine Order.Ideal.isMaximal_iff_isCoatom.mpr ⟨(Order.Ideal.isProper_principal_iff.mpr fun h ↦
    absurd (congrArg OfFrame.of h) (by decide)).ne_top, fun J hlt ↦ ?_⟩
  by_contra hne
  rcases boolProd_proper_cases (Order.Ideal.isProper_of_ne_top hne) with rfl | rfl | rfl <;>
    first | exact not_lt_of_ge bot_le hlt | exact lt_irrefl _ hlt |
      exact absurd (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp
        (hlt.le Order.Ideal.mem_principal_self))) (by decide)

private lemma isMaximal_principal_boolProd_ft :
    (Order.Ideal.principal (OfFrame.toOfFrame (false, true))).IsMaximal := by
  refine Order.Ideal.isMaximal_iff_isCoatom.mpr ⟨(Order.Ideal.isProper_principal_iff.mpr fun h ↦
    absurd (congrArg OfFrame.of h) (by decide)).ne_top, fun J hlt ↦ ?_⟩
  by_contra hne
  rcases boolProd_proper_cases (Order.Ideal.isProper_of_ne_top hne) with rfl | rfl | rfl <;>
    first | exact not_lt_of_ge bot_le hlt | exact lt_irrefl _ hlt |
      exact absurd (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp
        (hlt.le Order.Ideal.mem_principal_self))) (by decide)

private lemma isMaximal_boolProd_eq {M : Order.Ideal (OfFrame (Bool × Bool))}
    (hM : M.IsMaximal) :
    M = Order.Ideal.principal (OfFrame.toOfFrame (true, false)) ∨
      M = Order.Ideal.principal (OfFrame.toOfFrame (false, true)) := by
  rcases boolProd_proper_cases hM.toIsProper with rfl | h | h
  · have hlt : (⊥ : Order.Ideal (OfFrame (Bool × Bool))) <
        Order.Ideal.principal (OfFrame.toOfFrame (true, false)) :=
      lt_of_le_of_ne bot_le fun heq ↦ by
        have hmem : OfFrame.toOfFrame (true, false) ∈
            (⊥ : Order.Ideal (OfFrame (Bool × Bool))) :=
          heq ▸ Order.Ideal.mem_principal_self
        rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
          ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
        exact absurd hmem (by decide)
    exact absurd (hM.isCoatom.2 _ hlt) isMaximal_principal_boolProd_tf.ne_top
  · exact Or.inl h
  · exact Or.inr h

/-- In `OfFrame (Bool × Bool)`, the Jacobson radical is `⊥`. -/
theorem jacobsonRadical_ofFrame_boolProd :
    jacobsonRadical (OfFrame (Bool × Bool)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro ⟨⟨a, b⟩⟩ hx; rw [mem_jacobsonRadical_iff] at hx
  have h1 := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp
    (hx _ isMaximal_principal_boolProd_tf))
  have h2 := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp
    (hx _ isMaximal_principal_boolProd_ft))
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
    ← OfFrame.of_le_of, OfFrame.of_bot]
  cases a <;> cases b <;> first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- Positive explicit witness: `(true, false)` and `(false, true)` are nontrivial idempotents in
`OfFrame (Bool × Bool)`. -/
theorem nontrivial_idempotents_ofFrame_boolProd :
    let e₁ : OfFrame (Bool × Bool) := OfFrame.toOfFrame (true, false)
    let e₂ : OfFrame (Bool × Bool) := OfFrame.toOfFrame (false, true)
    (e₁ ≠ ⊥ ∧ e₁ ≠ ⊤ ∧ e₁ * e₁ = e₁) ∧ (e₂ ≠ ⊥ ∧ e₂ ≠ ⊤ ∧ e₂ * e₂ = e₂) :=
  ⟨⟨fun h ↦ absurd (congrArg OfFrame.of h) (by decide),
      fun h ↦ absurd (congrArg OfFrame.of h) (by decide), rfl⟩,
    ⟨fun h ↦ absurd (congrArg OfFrame.of h) (by decide),
      fun h ↦ absurd (congrArg OfFrame.of h) (by decide), rfl⟩⟩

/-- Positive disconnectedness witness: on `OfFrame (Bool × Bool)`, the maximal ideal
spectrum `Max` has strongly disconnected subbasic closed sets, is not connected, and
`OfFrame (Bool × Bool)` admits a nontrivial idempotent. -/
theorem stronglyDisconnects_maximal_ofFrame_boolProd :
    let 𝒮 : Set (Order.Ideal (OfFrame (Bool × Bool))) := {M | M.IsMaximal}
    StronglyDisconnects (subbasicCloseds 𝒮) ∧ ¬ ConnectedSpace (QuantaleSpace 𝒮) ∧
      ∃ e : OfFrame (Bool × Bool), e ≠ ⊥ ∧ e ≠ ⊤ ∧ e * e = e := by
  let 𝒮 : Set (Order.Ideal (OfFrame (Bool × Bool))) := {M | M.IsMaximal}
  let M₁ := Order.Ideal.principal (OfFrame.toOfFrame (false, true))
  let M₂ := Order.Ideal.principal (OfFrame.toOfFrame (true, false))
  let p₁ : QuantaleSpace 𝒮 := QuantaleSpace.mk M₁ isMaximal_principal_boolProd_ft
  let p₂ : QuantaleSpace 𝒮 := QuantaleSpace.mk M₂ isMaximal_principal_boolProd_tf
  have hne12 : M₁ ≠ M₂ := fun h ↦ absurd (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp
    (show OfFrame.toOfFrame (false, true) ∈ M₂ from h ▸ Order.Ideal.mem_principal_self)))
    (by decide)
  have hdisc : StronglyDisconnects (subbasicCloseds 𝒮) := by
    refine ⟨upArrow 𝒮 {M₁}, ⟨{M₁}, rfl⟩, upArrow 𝒮 {M₂}, ⟨{M₂}, rfl⟩,
      ⟨p₁, mem_upArrow_singleton.mpr le_rfl⟩, ⟨p₂, mem_upArrow_singleton.mpr le_rfl⟩, ?_, ?_⟩
    · ext K; simp only [Set.mem_union, mem_upArrow_singleton, Set.mem_univ, iff_true]
      exact (isMaximal_boolProd_eq K.mem).elim (fun h ↦ Or.inr h.ge) fun h ↦ Or.inl h.ge
    · rw [Set.disjoint_iff]; rintro K ⟨hK₁, hK₂⟩; rw [mem_upArrow_singleton] at hK₁ hK₂
      have h1 : M₁ = K.val := hK₁.eq_or_lt.elim id fun hlt ↦
        absurd (isMaximal_principal_boolProd_ft.isCoatom.2 _ hlt) K.mem.ne_top
      have h2 : M₂ = K.val := hK₂.eq_or_lt.elim id fun hlt ↦
        absurd (isMaximal_principal_boolProd_tf.isCoatom.2 _ hlt) K.mem.ne_top
      exact hne12 (h1.trans h2.symm)
  exact ⟨hdisc, not_connectedSpace_of_stronglyDisconnects (fun _ hS ↦ by
      obtain ⟨X, rfl⟩ := mem_subbasicCloseds_iff.mp hS; exact isClosed_upArrow 𝒮 X) hdisc,
    exists_nontrivial_idempotent_of_stronglyDisconnects
      jacobsonRadical_ofFrame_boolProd (fun _ h ↦ h) hdisc⟩

/-- Positive connectedness witness: the quantale space of proper ideals of `Ideal ℤ` is
connected. -/
theorem connectedSpace_proper_ideal_int :
    ConnectedSpace (QuantaleSpace {I : Order.Ideal (Ideal ℤ) | I.IsProper}) :=
  connectedSpace_proper

/-- Positive connectedness witness: the quantale space of proper ideals of `ChainThreeNil` is
connected. -/
theorem connectedSpace_proper_chainThreeNil :
    ConnectedSpace (QuantaleSpace {I : Order.Ideal ChainThreeNil | I.IsProper}) :=
  connectedSpace_proper

/-- Nontrivial surjective `IntegralHom` projecting `OfFrame (Bool × Bool)` onto
`OfFrame Bool`. -/
def fstBoolProd : IntegralHom (OfFrame (Bool × Bool)) (OfFrame Bool) where
  toFun x := OfFrame.toOfFrame x.of.1
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_mul' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl

/-- `fstBoolProd` is surjective. -/
theorem fstBoolProd_surjective : Function.Surjective fstBoolProd := fun ⟨b⟩ ↦
  ⟨OfFrame.toOfFrame (b, false), rfl⟩

/-- `comapSpace fstBoolProd` on proper ideals is continuous and an embedding, maps onto
`upArrow _ {fstBoolProd.ker}`, and is not dense. -/
theorem fstBoolProd_comapSpace_witness :
    let 𝒮 : Set (Order.Ideal (OfFrame (Bool × Bool))) := {I | I.IsProper}
    let 𝒮' : Set (Order.Ideal (OfFrame Bool)) := {I' | I'.IsProper}
    let hφ := contractionMaps_proper fstBoolProd
    Continuous (comapSpace fstBoolProd hφ) ∧ Topology.IsEmbedding (comapSpace fstBoolProd hφ) ∧
      Nonempty (QuantaleSpace 𝒮' ≃ₜ upArrow 𝒮 {fstBoolProd.ker}) ∧
      ¬ DenseRange (comapSpace fstBoolProd hφ) := by
  let 𝒮 : Set (Order.Ideal (OfFrame (Bool × Bool))) := {I | I.IsProper}
  let 𝒮' : Set (Order.Ideal (OfFrame Bool)) := {I' | I'.IsProper}
  let hφ := contractionMaps_proper fstBoolProd
  have hlift : ∀ I ∈ upArrow 𝒮 {fstBoolProd.ker},
      ∃ I' : QuantaleSpace 𝒮', fstBoolProd.comap I'.val = I.val := by
    intro I hI; rw [mem_upArrow_singleton] at hI
    refine ⟨QuantaleSpace.mk ⊥ (Order.Ideal.isProper_principal_iff.mpr bot_ne_top), ?_⟩
    simp only [QuantaleSpace.val_mk, ← IntegralHom.ker_eq_comap_bot]
    refine le_antisymm hI ?_
    rintro ⟨⟨a, b⟩⟩ hxI
    have hftI : OfFrame.toOfFrame (false, true) ∈ I.val :=
      hI (by rw [IntegralHom.mem_ker_iff]; rfl)
    cases a
    · rw [IntegralHom.mem_ker_iff]; rfl
    · have hsup : OfFrame.toOfFrame (true, b) ⊔ OfFrame.toOfFrame (false, true) =
          (⊤ : OfFrame (Bool × Bool)) := by
        apply OfFrame.ext; cases b <;> rfl
      exact absurd (Order.Ideal.top_of_top_mem (hsup ▸ I.val.sup_mem hxI hftI)) I.mem.ne_top
  have hnotdense : ¬ DenseRange (comapSpace fstBoolProd hφ) := by
    rw [denseRange_comapSpace_proper_iff]; intro hle
    have hmem : OfFrame.toOfFrame (false, true) ∈ sInf 𝒮 :=
      hle (by rw [IntegralHom.mem_ker_iff]; rfl)
    rw [Order.Ideal.mem_sInf] at hmem
    have hbot_mem := hmem ⊥ (Order.Ideal.isProper_principal_iff.mpr bot_ne_top)
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hbot_mem
    exact (by decide : ¬ ((false, true) : Bool × Bool) ≤ (false, false)) hbot_mem
  exact ⟨continuous_comapSpace fstBoolProd hφ,
    isEmbedding_comapSpace_of_surjective fstBoolProd hφ fstBoolProd_surjective,
    ⟨comapSpaceUpArrowKerHomeomorph fstBoolProd hφ fstBoolProd_surjective hlift⟩, hnotdense⟩

/-- On `Set.univ`, `fstBoolProd` satisfies ideal saturation above `fstBoolProd.ker` and induces
a homeomorphism onto `upArrow Set.univ {fstBoolProd.ker}`. -/
noncomputable def fstBoolProdUpArrowKerHomeomorph :
    QuantaleSpace (Set.univ : Set (Order.Ideal (OfFrame Bool))) ≃ₜ
      upArrow (Set.univ : Set (Order.Ideal (OfFrame (Bool × Bool))))
        {fstBoolProd.ker} :=
  comapSpaceUpArrowKerUnivHomeomorph fstBoolProd fstBoolProd_surjective
    fun I hker ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩ hxy hyI ↦ by
      have hac : a = c := congrArg OfFrame.of hxy
      subst hac
      have hft : OfFrame.toOfFrame (false, true) ∈ I :=
        hker (by rw [IntegralHom.mem_ker_iff]; rfl)
      have hle : OfFrame.toOfFrame (a, b) ≤
          OfFrame.toOfFrame (a, d) ⊔ OfFrame.toOfFrame (false, true) := by
        rw [← OfFrame.of_le_of, OfFrame.of_sup]
        cases a <;> cases b <;> cases d <;> decide
      exact I.lower hle (I.sup_mem hyI hft)

/-- Surjective `IntegralHom` from `OfFrame (Fin 4)` to `OfFrame (Fin 3)` identifying
`1` and `2`. -/
def fin4ToFin3 : IntegralHom (OfFrame (Fin 4)) (OfFrame (Fin 3)) where
  toFun x := OfFrame.toOfFrame (match x.of with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2)
  map_sup' := fun ⟨a⟩ ⟨b⟩ ↦ by apply OfFrame.ext; fin_cases a <;> fin_cases b <;> rfl
  map_inf' := fun ⟨a⟩ ⟨b⟩ ↦ by apply OfFrame.ext; fin_cases a <;> fin_cases b <;> rfl
  map_mul' := fun ⟨a⟩ ⟨b⟩ ↦ by apply OfFrame.ext; fin_cases a <;> fin_cases b <;> rfl
  map_bot' := rfl
  map_top' := rfl

private lemma fin4ToFin3_toOfFrame (a : Fin 4) :
    fin4ToFin3 (OfFrame.toOfFrame a) =
      OfFrame.toOfFrame (match a with | 0 => (0 : Fin 3) | 1 => 1 | 2 => 1 | 3 => 2) := by
  fin_cases a <;> rfl

/-- `fin4ToFin3` is surjective, yet on `Set.univ` its induced `comapSpace` fails to have closed
range (hence is neither a closed embedding nor onto `upArrow Set.univ {ker}`). -/
theorem fin4ToFin3_not_isClosedEmbedding_univ :
    let 𝒮 : Set (Order.Ideal (OfFrame (Fin 4))) := Set.univ
    let 𝒮' : Set (Order.Ideal (OfFrame (Fin 3))) := Set.univ
    let hφ := contractionMaps_univ fin4ToFin3 𝒮'
    Function.Surjective fin4ToFin3 ∧
      Set.range (comapSpace fin4ToFin3 hφ) ≠ upArrow 𝒮 {fin4ToFin3.ker} ∧
      ¬ IsClosed (Set.range (comapSpace fin4ToFin3 hφ)) ∧
      ¬ Topology.IsClosedEmbedding (comapSpace fin4ToFin3 hφ) := by
  let 𝒮 : Set (Order.Ideal (OfFrame (Fin 4))) := Set.univ
  let 𝒮' : Set (Order.Ideal (OfFrame (Fin 3))) := Set.univ
  let hφ := contractionMaps_univ fin4ToFin3 𝒮'
  have hsurj : Function.Surjective fin4ToFin3 := fun ⟨b⟩ ↦ by
    fin_cases b
    · exact ⟨OfFrame.toOfFrame (0 : Fin 4), rfl⟩
    · exact ⟨OfFrame.toOfFrame (1 : Fin 4), rfl⟩
    · exact ⟨OfFrame.toOfFrame (3 : Fin 4), rfl⟩
  let p0 : QuantaleSpace 𝒮 := ⟨Order.Ideal.principal (OfFrame.toOfFrame (0 : Fin 4)), trivial⟩
  let p1 : QuantaleSpace 𝒮 := ⟨Order.Ideal.principal (OfFrame.toOfFrame (1 : Fin 4)), trivial⟩
  have hp0_mem : p0 ∈ Set.range (comapSpace fin4ToFin3 hφ) := by
    refine ⟨⟨Order.Ideal.principal (OfFrame.toOfFrame (0 : Fin 3)), trivial⟩, ?_⟩
    ext ⟨a⟩
    change fin4ToFin3 (OfFrame.toOfFrame a) ∈
        Order.Ideal.principal (OfFrame.toOfFrame (0 : Fin 3)) ↔
      OfFrame.toOfFrame a ∈ Order.Ideal.principal (OfFrame.toOfFrame (0 : Fin 4))
    rw [fin4ToFin3_toOfFrame, Order.Ideal.mem_principal, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, ← OfFrame.of_le_of]
    fin_cases a <;> decide
  have hp1_not_mem : p1 ∉ Set.range (comapSpace fin4ToFin3 hφ) := by
    rintro ⟨I', hI'⟩
    have h1 : OfFrame.toOfFrame (1 : Fin 4) ∈ fin4ToFin3.comap I'.val := by
      have hp1 : OfFrame.toOfFrame (1 : Fin 4) ∈ p1.val := Order.Ideal.mem_principal_self
      rwa [← comapSpace_val fin4ToFin3 hφ I', hI']
    have h2 : OfFrame.toOfFrame (2 : Fin 4) ∈ fin4ToFin3.comap I'.val := by
      rw [IntegralHom.mem_comap_iff, fin4ToFin3_toOfFrame] at h1 ⊢; exact h1
    rw [← comapSpace_val fin4ToFin3 hφ I', hI'] at h2
    have hle : (2 : Fin 4) ≤ 1 := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp h2)
    omega
  have hp1_cl : p1 ∈ closure (Set.range (comapSpace fin4ToFin3 hφ)) := by
    refine closure_mono (Set.singleton_subset_iff.mpr hp0_mem) ?_
    rw [QuantaleSpace.closure_singleton, mem_upArrow_singleton]
    exact Order.Ideal.principal_le_iff.mpr
      (Order.Ideal.mem_principal.mpr (OfFrame.of_le_of.mp (by decide : (0 : Fin 4) ≤ 1)))
  have hnot_cl : ¬ IsClosed (Set.range (comapSpace fin4ToFin3 hφ)) := fun hcl ↦
    hp1_not_mem (hcl.closure_eq ▸ hp1_cl)
  exact ⟨hsurj, fun heq ↦ hnot_cl (heq ▸ isClosed_upArrow 𝒮 {fin4ToFin3.ker}),
    hnot_cl, fun hce ↦ hnot_cl hce.isClosed_range⟩

/-- Sharpness witness for the dense-range criterion: without `⊥ ∈ 𝒮'`, `φ.ker ≤ sInf 𝒮` does
not imply `DenseRange (comapSpace φ hφ)` even for `φ = id` on `OfFrame (Bool × Bool)` with
`𝒮 = IsProper` and `𝒮' = IsMulPrime`. -/
theorem not_denseRange_of_bot_notMem_ofFrame_boolProd :
    let Q := OfFrame (Bool × Bool)
    let 𝒮 : Set (Order.Ideal Q) := {I | I.IsProper}
    let 𝒮' : Set (Order.Ideal Q) := {P | IsMulPrime P}
    let hφ : ContractionMaps (IntegralHom.id Q) 𝒮 𝒮' := fun _ hP ↦ hP.1
    (IntegralHom.id Q).ker ≤ sInf 𝒮 ∧ ¬ DenseRange (comapSpace (IntegralHom.id Q) hφ) := by
  let Q := OfFrame (Bool × Bool)
  let 𝒮 : Set (Order.Ideal Q) := {I | I.IsProper}
  let 𝒮' : Set (Order.Ideal Q) := {P | IsMulPrime P}
  let hφ : ContractionMaps (IntegralHom.id Q) 𝒮 𝒮' := fun _ hP ↦ hP.1
  refine ⟨fun x hx ↦ by
      rw [IntegralHom.mem_ker_iff, IntegralHom.id_apply] at hx
      subst hx
      exact Order.Ideal.bot_mem _,
    fun hd ↦ ?_⟩
  let pbot : QuantaleSpace 𝒮 := ⟨⊥, Order.Ideal.isProper_principal_iff.mpr bot_ne_top⟩
  let M₁ : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame (true, false))
  let M₂ : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame (false, true))
  let K : Set (QuantaleSpace 𝒮) := upArrow 𝒮 {M₁} ∪ upArrow 𝒮 {M₂}
  have hsub : Set.range (comapSpace (IntegralHom.id Q) hφ) ⊆ K := by
    rintro _ ⟨P, rfl⟩
    rcases boolProd_proper_cases P.mem.1 with hbot | h1 | h2
    · have hmul : OfFrame.toOfFrame (true, false) * OfFrame.toOfFrame (false, true) ∈ P.val := by
        rw [hbot, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
          ← OfFrame.of_le_of, OfFrame.of_mul, OfFrame.of_bot]
        decide
      rcases P.mem.2 hmul with h | h <;>
        [rw [hbot, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
          ← OfFrame.of_le_of, OfFrame.of_bot] at h;
         rw [hbot, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
          ← OfFrame.of_le_of, OfFrame.of_bot] at h] <;>
        exact absurd h (by decide)
    · exact Or.inl (by simp [mem_upArrow_singleton, h1, M₁])
    · exact Or.inr (by simp [mem_upArrow_singleton, h2, M₂])
  have hpbot_in : pbot ∈ K := closure_minimal hsub
    ((isClosed_upArrow 𝒮 {M₁}).union (isClosed_upArrow 𝒮 {M₂})) (hd pbot)
  rcases hpbot_in with h | h <;>
    [rw [mem_upArrow_singleton] at h; rw [mem_upArrow_singleton] at h]
  · have hmem : OfFrame.toOfFrame (true, false) ∈ (⊥ : Order.Ideal Q) :=
      h Order.Ideal.mem_principal_self
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
    exact absurd hmem (by decide)
  · have hmem : OfFrame.toOfFrame (false, true) ∈ (⊥ : Order.Ideal Q) :=
      h Order.Ideal.mem_principal_self
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
    exact absurd hmem (by decide)

end ConcreteWitnesses

end Papers.arxiv_2308_06395

end
