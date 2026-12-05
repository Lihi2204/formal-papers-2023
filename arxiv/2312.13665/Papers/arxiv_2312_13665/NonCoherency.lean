module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Brookes, Victoria Gould, Nik
   Ruskuc, "Coherency properties for monoids of transformations and partitions",
   arXiv:2312.13665, https://arxiv.org/abs/2312.13665, DOI: https://doi.org/10.1112/mtk.70005.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13665.Annihilators

/-!
# Non-Coherency of Transformation and Partition Monoids

Formalizes Section 5 and the aggregated main theorem (`theorem*` in
Section 1) of Brookes, Gould, and Ruškuc (arXiv:2312.13665):
- Pushforward semigroup embedding `PartialPerm α →ₙ* PartialPerm β` along any `ι : α ↪ β`,
  yielding `PresentedP →ₙ* PartialPerm X` for any infinite type `X` (`partialPermEmbOfEmbedding`,
  `presentedPToPartialPermMulHom`).
- Canonical monoid embedding `PartialPerm X →* PartitionDiagram X` realizing partial bijections as
  partition diagrams with trivial kernels and cokernels (`partialPermToPartitionDiagramHom`).
- Preservation of `SatisfiesNCConditions` along injective semigroup homomorphisms `S →ₙ* T`
  (`satisfiesNCConditions_mapMulHom`).
- Non-coherency of $\mathcal{I}_X$, $\mathcal{T}_X$, $\mathcal{PT}_X$, and $\mathcal{P}_X$ for
  every infinite type `X` (`transformation_and_partition_not_coherent`, `\ref{thm:coh}`).
- Combined characterization (`main_theorem`, Section 1 `theorem*`): for every infinite type `X`,
  each of $\mathcal{I}_X$, $\mathcal{T}_X$, $\mathcal{PT}_X$, and $\mathcal{P}_X$ is weakly left
  and right coherent, yet neither left nor right coherent.

## Source correspondence

- `main.tex`:
  - Theorem `\label{thm:coh}`: `partialPerm_not_isRightCoherent_and_not_isLeftCoherent`,
    `partialTransformation_not_isRightCoherent_and_not_isLeftCoherent`,
    `endOp_not_isRightCoherent_and_not_isLeftCoherent`,
    `partitionDiagram_not_isRightCoherent_and_not_isLeftCoherent`,
    `transformation_and_partition_not_coherent`
  - Unnumbered Main Theorem (`theorem*` in Section 1): `main_theorem`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13665

open InverseSemigroup Semigroup

/-! ### 1. Embeddings for `PartialPerm`, `PresentedP`, and `PartitionDiagram` -/

section Embeddings

/-- Underlying `PEquiv` pushforward of a partial bijection `f : PartialPerm α` along an
embedding `ι : α ↪ β`. -/
noncomputable def partialPermPushforwardPEquiv {α β : Type*} (ι : α ↪ β)
    (f : PartialPerm α) : PEquiv β β where
  toFun b :=
    have := Classical.decPred (· ∈ Set.range ι)
    if hb : b ∈ Set.range ι then (f.toPEquiv (Classical.choose hb)).map ι else none
  invFun b' :=
    have := Classical.decPred (· ∈ Set.range ι)
    if hb' : b' ∈ Set.range ι then (f.toPEquiv.symm (Classical.choose hb')).map ι else none
  inv x y := by
    dsimp only
    by_cases hy : y ∈ Set.range ι <;> by_cases hx : x ∈ Set.range ι <;>
      simp only [hy, hx, ↓reduceDIte, Option.map_eq_some_iff]
    · constructor
      · rintro ⟨a', ha', ha'x⟩
        have hcx : Classical.choose hx = a' :=
          ι.injective ((Classical.choose_spec hx).trans ha'x.symm)
        refine ⟨Classical.choose hy, ?_, Classical.choose_spec hy⟩
        rw [hcx]
        exact (PEquiv.mem_iff_mem f.toPEquiv).mp ha'
      · rintro ⟨a, ha, hay⟩
        have hcy : Classical.choose hy = a :=
          ι.injective ((Classical.choose_spec hy).trans hay.symm)
        refine ⟨Classical.choose hx, ?_, Classical.choose_spec hx⟩
        rw [hcy]
        exact (PEquiv.mem_iff_mem f.toPEquiv).mpr ha
    · constructor
      · rintro ⟨a', _, ha'x⟩
        exact False.elim (hx ⟨a', ha'x⟩)
      · intro h
        cases h
    · constructor
      · intro h
        cases h
      · rintro ⟨a, _, hay⟩
        exact False.elim (hy ⟨a, hay⟩)
    · exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩

lemma mem_partialPermPushforwardPEquiv_iff {α β : Type*} (ι : α ↪ β) (f : PartialPerm α)
    (x y : β) :
    y ∈ partialPermPushforwardPEquiv ι f x ↔
      ∃ a a' : α, ι a = x ∧ a' ∈ f.toPEquiv a ∧ ι a' = y := by
  unfold partialPermPushforwardPEquiv
  simp only [PEquiv.coe_mk_apply]
  split_ifs with hx
  · simp only [Option.mem_def, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a', ha', ha'y⟩
      exact ⟨Classical.choose hx, a', Classical.choose_spec hx, ha', ha'y⟩
    · rintro ⟨a, a', hax, ha', ha'y⟩
      have hcx : Classical.choose hx = a := ι.injective ((Classical.choose_spec hx).trans hax.symm)
      exact ⟨a', hcx ▸ ha', ha'y⟩
  · simp only [Option.mem_def, reduceCtorEq, false_iff]
    rintro ⟨a, _, hax, _, _⟩
    exact hx ⟨a, hax⟩

/-- Pushforward semigroup embedding `PartialPerm α →ₙ* PartialPerm β` induced by `ι : α ↪ β`. -/
noncomputable def partialPermEmbOfEmbedding {α β : Type*} (ι : α ↪ β) :
    PartialPerm α →ₙ* PartialPerm β where
  toFun f := ⟨partialPermPushforwardPEquiv ι f⟩
  map_mul' f g := PartialPerm.ext_mem_iff fun x y ↦ by
    rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, mem_partialPermPushforwardPEquiv_iff]
    simp only [mem_partialPermPushforwardPEquiv_iff, PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    constructor
    · rintro ⟨a, a', rfl, hfg, rfl⟩
      obtain ⟨c, hfc, hgc⟩ := hfg
      exact ⟨ι c, ⟨a, c, rfl, hfc, rfl⟩, ⟨c, a', rfl, hgc, rfl⟩⟩
    · rintro ⟨z, ⟨a, c, rfl, hfc, hcz⟩, ⟨c', a', hcc', hgc, rfl⟩⟩
      obtain rfl := ι.injective (hcz.trans hcc'.symm)
      exact ⟨a, a', rfl, ⟨c, hfc, hgc⟩, rfl⟩

/-- `partialPermEmbOfEmbedding ι` is injective for every `ι : α ↪ β`. -/
theorem partialPermEmbOfEmbedding_injective {α β : Type*} (ι : α ↪ β) :
    Function.Injective (partialPermEmbOfEmbedding ι) := by
  intro f g hfg
  apply PartialPerm.ext_mem_iff
  intro a a'
  have h := propext_iff.mp
    (congrArg (fun p : PartialPerm β ↦ ι a' ∈ p.toPEquiv (ι a)) hfg)
  change ι a' ∈ partialPermPushforwardPEquiv ι f (ι a) ↔
    ι a' ∈ partialPermPushforwardPEquiv ι g (ι a) at h
  simp only [mem_partialPermPushforwardPEquiv_iff] at h
  constructor
  · intro ha
    obtain ⟨b, b', hb, hgb, hb'⟩ := h.mp ⟨a, a', rfl, ha, rfl⟩
    obtain rfl := ι.injective hb
    obtain rfl := ι.injective hb'
    exact hgb
  · intro ha
    obtain ⟨b, b', hb, hfb, hb'⟩ := h.mpr ⟨a, a', rfl, ha, rfl⟩
    obtain rfl := ι.injective hb
    obtain rfl := ι.injective hb'
    exact hfb

/-- Embedding `ℤ ↪ X` into any infinite type `X`. -/
noncomputable def intEmbeddingOfInfinite (X : Type*) [Infinite X] : ℤ ↪ X :=
  Equiv.intEquivNat.toEmbedding.trans (Infinite.natEmbedding X)

/-- Injective semigroup homomorphism `PresentedP →ₙ* PartialPerm X` for any infinite type `X`. -/
noncomputable def presentedPToPartialPermMulHom (X : Type*) [Infinite X] :
    PresentedP →ₙ* PartialPerm X :=
  (partialPermEmbOfEmbedding (intEmbeddingOfInfinite X)).comp
    (pPrimeSubmonoid.subtype.comp presentedPToPPrimeHom).toMulHom

/-- `presentedPToPartialPermMulHom X` is injective for any infinite type `X`. -/
theorem presentedPToPartialPermMulHom_injective (X : Type*) [Infinite X] :
    Function.Injective (presentedPToPartialPermMulHom X) :=
  (partialPermEmbOfEmbedding_injective (intEmbeddingOfInfinite X)).comp
    ((Submonoid.subtype_injective pPrimeSubmonoid).comp presentedPToPPrimeHom_injective)

private lemma mulHom_map_pow_succ {S T : Type*} [Monoid S] [Monoid T] (φ : S →ₙ* T) (x : S) :
    ∀ n : ℕ, φ (x ^ (n + 1)) = (φ x) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by rw [pow_succ, map_mul, mulHom_map_pow_succ φ x n, ← pow_succ]

private lemma idemLE_mapMulHom_iff {S T : Type*} [Monoid S] [Monoid T] (φ : S →ₙ* T)
    (hinj : Function.Injective φ) (x y : S) : IdemLE (φ x) (φ y) ↔ IdemLE x y := by
  simp only [idemLE_iff, ← map_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hinj h1, hinj h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg φ h1, congrArg φ h2⟩⟩

/-- Injective semigroup homomorphisms preserve `SatisfiesNCConditions`. -/
theorem satisfiesNCConditions_mapMulHom {S T : Type*} [Monoid S] [Monoid T]
    {g h e : S} (hnc : SatisfiesNCConditions g h e) (φ : S →ₙ* T) (hinj : Function.Injective φ) :
    SatisfiesNCConditions (φ g) (φ h) (φ e) := by
  rcases hnc with ⟨hghg, hhgh, hcomm, hidem, hnc1, hnc2, ⟨hnc3a, hnc3b⟩, hnc4⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩,
    ⟨fun m n ↦ ⟨?_, ?_⟩, fun m n hmn ↦ ⟨?_, ?_⟩⟩, fun n ↦ ⟨fun k hkn ↦ ?_, fun k hkn ↦ ?_⟩⟩
  · simpa only [map_mul] using congrArg φ hghg
  · simpa only [map_mul] using congrArg φ hhgh
  · simpa only [map_mul] using congrArg φ hcomm
  · simpa only [IsIdempotentElem, map_mul] using congrArg φ hidem.eq
  · simpa only [map_mul] using congrArg φ hnc1.1
  · simpa only [map_mul] using congrArg φ hnc1.2
  · simpa only [map_mul, mulHom_map_pow_succ] using congrArg φ (hnc2 n).1
  · simpa only [map_mul, mulHom_map_pow_succ] using congrArg φ (hnc2 n).2
  · rw [← mulHom_map_pow_succ, ← mulHom_map_pow_succ, ← mulHom_map_pow_succ,
      ← mulHom_map_pow_succ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      idemLE_mapMulHom_iff φ hinj]
    exact (hnc3a m n).1
  · rw [← mulHom_map_pow_succ, ← mulHom_map_pow_succ, ← mulHom_map_pow_succ,
      ← mulHom_map_pow_succ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      idemLE_mapMulHom_iff φ hinj]
    exact (hnc3a m n).2
  · rw [← mulHom_map_pow_succ, ← mulHom_map_pow_succ, ← mulHom_map_pow_succ,
      ← mulHom_map_pow_succ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      idemLE_mapMulHom_iff φ hinj]
    exact (hnc3b m n hmn).1
  · rw [← mulHom_map_pow_succ, ← mulHom_map_pow_succ, ← mulHom_map_pow_succ,
      ← mulHom_map_pow_succ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      idemLE_mapMulHom_iff φ hinj]
    exact (hnc3b m n hmn).2
  · rw [← mulHom_map_pow_succ, ← mulHom_map_pow_succ, ← mulHom_map_pow_succ,
      ← mulHom_map_pow_succ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, idemLE_mapMulHom_iff φ hinj]
    exact (hnc4 n).1 k hkn
  · rw [← mulHom_map_pow_succ, ← mulHom_map_pow_succ, ← mulHom_map_pow_succ,
      ← mulHom_map_pow_succ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, idemLE_mapMulHom_iff φ hinj]
    exact (hnc4 n).2 k hkn

/-- Any monoid admitting an injective semigroup homomorphism from `PresentedP` is neither right
coherent nor left coherent (`\ref{cor:Pforbid}`). -/
theorem not_isRightCoherent_and_not_isLeftCoherent_of_mulHom_presentedP {S : Type*} [Monoid S]
    (φ : PresentedP →ₙ* S) (hinj : Function.Injective φ) :
    ¬ IsRightCoherent S ∧ ¬ IsLeftCoherent S :=
  not_isRightCoherent_and_not_isLeftCoherent_of_nc
    (satisfiesNCConditions_mapMulHom presentedP_satisfiesNCConditions φ hinj)

/-- Representative function encoding a partial bijection `f : PartialPerm X` as a partition
diagram on `X ⊕ X` with trivial kernel and cokernel. -/
def partialPermDiagramFun {X : Type*} (f : PartialPerm X) : X ⊕ X → X ⊕ X
  | Sum.inl x => Sum.inl x
  | Sum.inr y => match f.toPEquiv.symm y with
    | some x => Sum.inl x
    | none => Sum.inr y

/-- Partition diagram associated to a partial bijection `f : PartialPerm X`. -/
def ofPartialPerm {X : Type*} (f : PartialPerm X) : PartitionDiagram X :=
  ⟨Setoid.ker (partialPermDiagramFun f)⟩

private lemma ofPartialPerm_rel_inl_inl {X : Type*} (f : PartialPerm X) (x₁ x₂ : X) :
    (ofPartialPerm f).Rel (Sum.inl x₁) (Sum.inl x₂) ↔ x₁ = x₂ := by
  change partialPermDiagramFun f (Sum.inl x₁) = partialPermDiagramFun f (Sum.inl x₂) ↔ x₁ = x₂
  simp [partialPermDiagramFun]

private lemma ofPartialPerm_rel_inl_inr {X : Type*} (f : PartialPerm X) (x y : X) :
    (ofPartialPerm f).Rel (Sum.inl x) (Sum.inr y) ↔ y ∈ f.toPEquiv x := by
  change partialPermDiagramFun f (Sum.inl x) = partialPermDiagramFun f (Sum.inr y) ↔
    y ∈ f.toPEquiv x
  dsimp only [partialPermDiagramFun]
  cases h : f.toPEquiv.symm y with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hy
    have hs : f.toPEquiv.symm y = some x := (PEquiv.mem_iff_mem f.toPEquiv).mpr hy
    rw [h] at hs
    cases hs
  | some x' =>
    simp only [Sum.inl.injEq]
    constructor
    · rintro rfl
      exact (PEquiv.mem_iff_mem f.toPEquiv).mp h
    · intro hy
      have hs : f.toPEquiv.symm y = some x := (PEquiv.mem_iff_mem f.toPEquiv).mpr hy
      exact Option.some.inj (hs.symm.trans h)

private lemma ofPartialPerm_rel_inr_inr {X : Type*} (f : PartialPerm X) (y₁ y₂ : X) :
    (ofPartialPerm f).Rel (Sum.inr y₁) (Sum.inr y₂) ↔ y₁ = y₂ := by
  change partialPermDiagramFun f (Sum.inr y₁) = partialPermDiagramFun f (Sum.inr y₂) ↔ y₁ = y₂
  dsimp only [partialPermDiagramFun]
  cases h₁ : f.toPEquiv.symm y₁ with
  | none =>
    cases h₂ : f.toPEquiv.symm y₂ with
    | none => simp
    | some x₂ =>
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      rw [h₁] at h₂
      cases h₂
  | some x₁ =>
    cases h₂ : f.toPEquiv.symm y₂ with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      rw [h₁] at h₂
      cases h₂
    | some x₂ =>
      simp only [Sum.inl.injEq]
      constructor
      · rintro rfl
        exact f.toPEquiv.symm.inj h₁ h₂
      · rintro rfl
        rw [h₁] at h₂
        exact Option.some.inj h₂

lemma ofPartialPerm_one (X : Type*) : ofPartialPerm (1 : PartialPerm X) = 1 := by
  apply PartitionDiagram.ext_rel_iff.mpr
  rintro (x₁ | y₁) (x₂ | y₂)
  · simp [ofPartialPerm_rel_inl_inl]
  · simp [ofPartialPerm_rel_inl_inr]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := (ofPartialPerm_rel_inl_inr (1 : PartialPerm X) x₂ y₁).mp
        ((ofPartialPerm _).rel_symm h)
      simp only [partialPerm_one_apply, Option.mem_def, Option.some.injEq] at h'
      subst h'
      rfl
    · have hyx : y₁ = x₂ := h
      subst hyx
      exact (ofPartialPerm _).rel_symm
        ((ofPartialPerm_rel_inl_inr (1 : PartialPerm X) y₁ y₁).mpr (partialPerm_one_apply y₁))
  · simp [ofPartialPerm_rel_inr_inr]

lemma ofPartialPerm_mul {X : Type*} (f g : PartialPerm X) :
    ofPartialPerm (f * g) = ofPartialPerm f * ofPartialPerm g := by
  let P := PartitionDiagram.prodGraphSetoid (ofPartialPerm f) (ofPartialPerm g)
  let η : Fin 3 × X → X ⊕ (X ⊕ X) := fun p ↦ match p.1 with
    | 0 => Sum.inl p.2
    | 1 => match f.toPEquiv.symm p.2 with
      | some x => Sum.inl x
      | none => Sum.inr (Sum.inl p.2)
    | 2 => match (f * g).toPEquiv.symm p.2 with
      | some x => Sum.inl x
      | none => match g.toPEquiv.symm p.2 with
        | some y => Sum.inr (Sum.inl y)
        | none => Sum.inr (Sum.inr p.2)
  have hle : P ≤ Setoid.ker η := by
    dsimp only [P]
    rw [PartitionDiagram.prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (x₁ | y₁) (x₂ | y₂) h
      · obtain rfl := (ofPartialPerm_rel_inl_inl f x₁ x₂).mp h
        rfl
      · have hy₂ : f.toPEquiv.symm y₂ = some x₁ :=
          (PEquiv.mem_iff_mem f.toPEquiv).mpr ((ofPartialPerm_rel_inl_inr f x₁ y₂).mp h)
        change Sum.inl x₁ = (match f.toPEquiv.symm y₂ with | some x => Sum.inl x | none => _)
        rw [hy₂]
      · have hy₁ : f.toPEquiv.symm y₁ = some x₂ :=
          (PEquiv.mem_iff_mem f.toPEquiv).mpr ((ofPartialPerm_rel_inl_inr f x₂ y₁).mp (h.symm))
        change (match f.toPEquiv.symm y₁ with | some x => Sum.inl x | none => _) = Sum.inl x₂
        rw [hy₁]
      · obtain rfl := (ofPartialPerm_rel_inr_inr f y₁ y₂).mp h
        rfl
    · rintro (y₁ | z₁) (y₂ | z₂) h
      · obtain rfl := (ofPartialPerm_rel_inl_inl g y₁ y₂).mp h
        rfl
      · have hz₂ : z₂ ∈ g.toPEquiv y₁ := (ofPartialPerm_rel_inl_inr g y₁ z₂).mp h
        have hgsym : g.toPEquiv.symm z₂ = some y₁ := (PEquiv.mem_iff_mem g.toPEquiv).mpr hz₂
        change (match f.toPEquiv.symm y₁ with
          | some x => Sum.inl x
          | none => Sum.inr (Sum.inl y₁)) =
          (match (f * g).toPEquiv.symm z₂ with
          | some x => Sum.inl x
          | none => match g.toPEquiv.symm z₂ with
            | some y => Sum.inr (Sum.inl y)
            | none => Sum.inr (Sum.inr z₂))
        cases hf : f.toPEquiv.symm y₁ with
        | some x =>
          have hfg : (f * g).toPEquiv.symm z₂ = some x :=
            (PEquiv.mem_iff_mem (f * g).toPEquiv).mpr
              ((PEquiv.mem_trans _ _ _ _).mpr ⟨y₁, (PEquiv.mem_iff_mem f.toPEquiv).mp hf, hz₂⟩)
          rw [hfg]
        | none =>
          have hfg : (f * g).toPEquiv.symm z₂ = none := by
            cases hfg' : (f * g).toPEquiv.symm z₂ with
            | none => rfl
            | some x =>
              rcases (PEquiv.mem_trans _ _ _ _).mp
                ((PEquiv.mem_iff_mem (f * g).toPEquiv).mp hfg') with ⟨y', hfy', hgz'⟩
              have hy' : y' = y₁ := g.toPEquiv.inj hgz' hz₂
              subst y'
              have hfy₁ : f.toPEquiv.symm y₁ = some x := (PEquiv.mem_iff_mem f.toPEquiv).mpr hfy'
              rw [hf] at hfy₁
              cases hfy₁
          rw [hfg, hgsym]
      · have hz₁ : z₁ ∈ g.toPEquiv y₂ := (ofPartialPerm_rel_inl_inr g y₂ z₁).mp h.symm
        have hgsym : g.toPEquiv.symm z₁ = some y₂ := (PEquiv.mem_iff_mem g.toPEquiv).mpr hz₁
        change (match (f * g).toPEquiv.symm z₁ with
          | some x => Sum.inl x
          | none => match g.toPEquiv.symm z₁ with
            | some y => Sum.inr (Sum.inl y)
            | none => Sum.inr (Sum.inr z₁)) =
          (match f.toPEquiv.symm y₂ with | some x => Sum.inl x | none => Sum.inr (Sum.inl y₂))
        cases hf : f.toPEquiv.symm y₂ with
        | some x =>
          have hfg : (f * g).toPEquiv.symm z₁ = some x :=
            (PEquiv.mem_iff_mem (f * g).toPEquiv).mpr
              ((PEquiv.mem_trans _ _ _ _).mpr ⟨y₂, (PEquiv.mem_iff_mem f.toPEquiv).mp hf, hz₁⟩)
          rw [hfg]
        | none =>
          have hfg : (f * g).toPEquiv.symm z₁ = none := by
            cases hfg' : (f * g).toPEquiv.symm z₁ with
            | none => rfl
            | some x =>
              rcases (PEquiv.mem_trans _ _ _ _).mp
                ((PEquiv.mem_iff_mem (f * g).toPEquiv).mp hfg') with ⟨y', hfy', hgz'⟩
              have hy' : y' = y₂ := g.toPEquiv.inj hgz' hz₁
              subst y'
              have hfy₂ : f.toPEquiv.symm y₂ = some x := (PEquiv.mem_iff_mem f.toPEquiv).mpr hfy'
              rw [hf] at hfy₂
              cases hfy₂
          rw [hfg, hgsym]
      · obtain rfl := (ofPartialPerm_rel_inr_inr g z₁ z₂).mp h
        rfl
  apply PartitionDiagram.ext_rel_iff.mpr
  rintro (x₁ | z₁) (x₂ | z₂)
  · simp only [ofPartialPerm_rel_inl_inl]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      exact P.refl' _
    · exact Sum.inl.inj (hle h)
  · simp only [ofPartialPerm_rel_inl_inr, PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨y, hfy, hgz⟩
      exact P.trans' ((PartitionDiagram.le_prodUpper _ _)
          ((ofPartialPerm_rel_inl_inr f x₁ y).mpr hfy))
        ((PartitionDiagram.le_prodLower _ _) ((ofPartialPerm_rel_inl_inr g y z₂).mpr hgz))
    · have hη := hle h
      change Sum.inl x₁ = η (2, z₂) at hη
      dsimp only [η] at hη
      cases hfg : (f * g).toPEquiv.symm z₂ with
      | none =>
        rw [hfg] at hη
        cases hgs : g.toPEquiv.symm z₂ <;> rw [hgs] at hη <;> cases hη
      | some x' =>
        rw [hfg] at hη
        obtain rfl := Sum.inl.inj hη
        exact (PEquiv.mem_trans _ _ _ _).mp ((PEquiv.mem_iff_mem (f * g).toPEquiv).mp hfg)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨y, hfy, hgz⟩ := (PEquiv.mem_trans _ _ _ _).mp
        ((ofPartialPerm_rel_inl_inr (f * g) x₂ z₁).mp ((ofPartialPerm _).rel_symm h))
      exact P.trans' ((PartitionDiagram.le_prodLower _ _)
          ((ofPartialPerm _).rel_symm ((ofPartialPerm_rel_inl_inr g y z₁).mpr hgz)))
        ((PartitionDiagram.le_prodUpper _ _)
          ((ofPartialPerm _).rel_symm ((ofPartialPerm_rel_inl_inr f x₂ y).mpr hfy)))
    · have hη := hle h
      change η (2, z₁) = Sum.inl x₂ at hη
      dsimp only [η] at hη
      cases hfg : (f * g).toPEquiv.symm z₁ with
      | none =>
        rw [hfg] at hη
        cases hgs : g.toPEquiv.symm z₁ <;> rw [hgs] at hη <;> cases hη
      | some x' =>
        rw [hfg] at hη
        have hx' : x' = x₂ := Sum.inl.inj hη
        subst hx'
        exact (ofPartialPerm _).rel_symm
          ((ofPartialPerm_rel_inl_inr (f * g) x' z₁).mpr ((PEquiv.mem_iff_mem _).mp hfg))
  · simp only [ofPartialPerm_rel_inr_inr]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      exact P.refl' _
    · have hη := hle h
      change η (2, z₁) = η (2, z₂) at hη
      dsimp only [η] at hη
      cases hfg₁ : (f * g).toPEquiv.symm z₁ with
      | some x₁ =>
        rw [hfg₁] at hη
        cases hfg₂ : (f * g).toPEquiv.symm z₂ with
        | some x₂ =>
          rw [hfg₂] at hη
          obtain rfl := Sum.inl.inj hη
          exact (f * g).toPEquiv.symm.inj hfg₁ hfg₂
        | none =>
          rw [hfg₂] at hη
          cases hgs₂ : g.toPEquiv.symm z₂ <;> rw [hgs₂] at hη <;> cases hη
      | none =>
        rw [hfg₁] at hη
        cases hfg₂ : (f * g).toPEquiv.symm z₂ with
        | some x₂ =>
          rw [hfg₂] at hη
          cases hgs₁ : g.toPEquiv.symm z₁ <;> rw [hgs₁] at hη <;> cases hη
        | none =>
          rw [hfg₂] at hη
          cases hgs₁ : g.toPEquiv.symm z₁ with
          | some y₁ =>
            rw [hgs₁] at hη
            cases hgs₂ : g.toPEquiv.symm z₂ with
            | some y₂ =>
              rw [hgs₂] at hη
              obtain rfl := Sum.inl.inj (Sum.inr.inj hη)
              exact g.toPEquiv.symm.inj hgs₁ hgs₂
            | none =>
              rw [hgs₂] at hη
              cases hη
          | none =>
            rw [hgs₁] at hη
            cases hgs₂ : g.toPEquiv.symm z₂ with
            | some y₂ =>
              rw [hgs₂] at hη
              cases hη
            | none =>
              rw [hgs₂] at hη
              exact Sum.inr.inj (Sum.inr.inj hη)

/-- Canonical monoid homomorphism embedding `PartialPerm X` ($\mathcal{I}_X$) into
`PartitionDiagram X` ($\mathcal{P}_X$) as partitions with trivial kernels and cokernels. -/
def partialPermToPartitionDiagramHom (X : Type*) :
    PartialPerm X →* PartitionDiagram X where
  toFun := ofPartialPerm
  map_one' := ofPartialPerm_one X
  map_mul' f g := ofPartialPerm_mul f g

/-- `partialPermToPartitionDiagramHom X` is injective. -/
theorem partialPermToPartitionDiagramHom_injective (X : Type*) :
    Function.Injective (partialPermToPartitionDiagramHom X) := by
  intro f g hfg
  apply PartialPerm.ext_mem_iff
  intro x y
  have h := congrArg (fun d : PartitionDiagram X ↦ d.Rel (Sum.inl x) (Sum.inr y)) hfg
  change (ofPartialPerm f).Rel (Sum.inl x) (Sum.inr y) =
    (ofPartialPerm g).Rel (Sum.inl x) (Sum.inr y) at h
  rw [ofPartialPerm_rel_inl_inr, ofPartialPerm_rel_inl_inr] at h
  exact propext_iff.mp h

end Embeddings

/-! ### 2. Non-Coherency of Transformation and Partition Monoids -/

section MainResults

/-- For any infinite type `X`, the symmetric inverse monoid `InverseSemigroup.PartialPerm X`
($\mathcal{I}_X$) is neither right coherent nor left coherent (`\ref{thm:coh}`). -/
theorem partialPerm_not_isRightCoherent_and_not_isLeftCoherent (X : Type*) [Infinite X] :
    ¬ IsRightCoherent (PartialPerm X) ∧ ¬ IsLeftCoherent (PartialPerm X) :=
  not_isRightCoherent_and_not_isLeftCoherent_of_mulHom_presentedP
    (presentedPToPartialPermMulHom X) (presentedPToPartialPermMulHom_injective X)

/-- For any infinite type `X`, the partial transformation monoid `PartialTransformation X`
($\mathcal{PT}_X$) is neither right coherent nor left coherent (`\ref{thm:coh}`). -/
theorem partialTransformation_not_isRightCoherent_and_not_isLeftCoherent (X : Type*) [Infinite X] :
    ¬ IsRightCoherent (PartialTransformation X) ∧
      ¬ IsLeftCoherent (PartialTransformation X) :=
  not_isRightCoherent_and_not_isLeftCoherent_of_mulHom_presentedP
    ((partialPermToPartialTransformationHom X).toMulHom.comp
      (presentedPToPartialPermMulHom X))
    ((partialPermToPartialTransformationHom_injective X).comp
      (presentedPToPartialPermMulHom_injective X))

/-- For any infinite type `X`, the full transformation monoid `(Function.End X)ᵐᵒᵖ`
($\mathcal{T}_X$) is neither right coherent nor left coherent (`\ref{thm:coh}`). -/
theorem endOp_not_isRightCoherent_and_not_isLeftCoherent (X : Type*) [Infinite X] :
    ¬ IsRightCoherent (Function.End X)ᵐᵒᵖ ∧ ¬ IsLeftCoherent (Function.End X)ᵐᵒᵖ :=
  not_isRightCoherent_and_not_isLeftCoherent_of_mulHom_presentedP
    ((partialTransformationToEndOpHom X).toMulHom.comp
      ((partialPermToPartialTransformationHom X).toMulHom.comp
        (presentedPToPartialPermMulHom X)))
    ((partialTransformationToEndOpHom_injective X).comp
      ((partialPermToPartialTransformationHom_injective X).comp
        (presentedPToPartialPermMulHom_injective X)))

/-- For any infinite type `X`, the partition monoid `Semigroup.PartitionDiagram X`
($\mathcal{P}_X$) is neither right coherent nor left coherent (`\ref{thm:coh}`). -/
theorem partitionDiagram_not_isRightCoherent_and_not_isLeftCoherent (X : Type*) [Infinite X] :
    ¬ IsRightCoherent (PartitionDiagram X) ∧ ¬ IsLeftCoherent (PartitionDiagram X) :=
  not_isRightCoherent_and_not_isLeftCoherent_of_mulHom_presentedP
    ((partialPermToPartitionDiagramHom X).toMulHom.comp (presentedPToPartialPermMulHom X))
    ((partialPermToPartitionDiagramHom_injective X).comp
      (presentedPToPartialPermMulHom_injective X))

/-- Theorem `\ref{thm:coh}`: for any infinite type `X`, the symmetric inverse monoid
$\mathcal{I}_X$, the full transformation monoid $\mathcal{T}_X$, the partial transformation monoid
$\mathcal{PT}_X$, and the partition monoid $\mathcal{P}_X$ are neither right nor left coherent. -/
theorem transformation_and_partition_not_coherent (X : Type*) [Infinite X] :
    (¬ IsRightCoherent (PartialPerm X) ∧ ¬ IsLeftCoherent (PartialPerm X)) ∧
    (¬ IsRightCoherent (Function.End X)ᵐᵒᵖ ∧ ¬ IsLeftCoherent (Function.End X)ᵐᵒᵖ) ∧
    (¬ IsRightCoherent (PartialTransformation X) ∧
      ¬ IsLeftCoherent (PartialTransformation X)) ∧
    (¬ IsRightCoherent (PartitionDiagram X) ∧ ¬ IsLeftCoherent (PartitionDiagram X)) :=
  ⟨partialPerm_not_isRightCoherent_and_not_isLeftCoherent X,
   endOp_not_isRightCoherent_and_not_isLeftCoherent X,
   partialTransformation_not_isRightCoherent_and_not_isLeftCoherent X,
   partitionDiagram_not_isRightCoherent_and_not_isLeftCoherent X⟩

/-- Main theorem (Section 1 `theorem*`): for any infinite type `X`, the full transformation monoid
$\mathcal{T}_X$, the partial transformation monoid $\mathcal{PT}_X$, the symmetric inverse monoid
$\mathcal{I}_X$, and the partition monoid $\mathcal{P}_X$ are all weakly left and right coherent,
yet neither left nor right coherent. -/
theorem main_theorem (X : Type*) [Infinite X] :
    (IsWeaklyLeftCoherent (Function.End X)ᵐᵒᵖ ∧
      IsWeaklyRightCoherent (Function.End X)ᵐᵒᵖ ∧
      ¬ IsLeftCoherent (Function.End X)ᵐᵒᵖ ∧
      ¬ IsRightCoherent (Function.End X)ᵐᵒᵖ) ∧
    (IsWeaklyLeftCoherent (PartialTransformation X) ∧
      IsWeaklyRightCoherent (PartialTransformation X) ∧
      ¬ IsLeftCoherent (PartialTransformation X) ∧
      ¬ IsRightCoherent (PartialTransformation X)) ∧
    (IsWeaklyLeftCoherent (PartialPerm X) ∧
      IsWeaklyRightCoherent (PartialPerm X) ∧
      ¬ IsLeftCoherent (PartialPerm X) ∧
      ¬ IsRightCoherent (PartialPerm X)) ∧
    (IsWeaklyLeftCoherent (PartitionDiagram X) ∧
      IsWeaklyRightCoherent (PartitionDiagram X) ∧
      ¬ IsLeftCoherent (PartitionDiagram X) ∧
      ¬ IsRightCoherent (PartitionDiagram X)) :=
  ⟨⟨endOp_isWeaklyLeftCoherent X, endOp_isWeaklyRightCoherent X,
    (endOp_not_isRightCoherent_and_not_isLeftCoherent X).2,
    (endOp_not_isRightCoherent_and_not_isLeftCoherent X).1⟩,
   ⟨partialTransformation_isWeaklyLeftCoherent X, partialTransformation_isWeaklyRightCoherent X,
    (partialTransformation_not_isRightCoherent_and_not_isLeftCoherent X).2,
    (partialTransformation_not_isRightCoherent_and_not_isLeftCoherent X).1⟩,
   ⟨partialPerm_isWeaklyLeftCoherent X, partialPerm_isWeaklyRightCoherent X,
    (partialPerm_not_isRightCoherent_and_not_isLeftCoherent X).2,
    (partialPerm_not_isRightCoherent_and_not_isLeftCoherent X).1⟩,
   ⟨partitionDiagram_isWeaklyLeftCoherent X, partitionDiagram_isWeaklyRightCoherent X,
    (partitionDiagram_not_isRightCoherent_and_not_isLeftCoherent X).2,
    (partitionDiagram_not_isRightCoherent_and_not_isLeftCoherent X).1⟩⟩

end MainResults

end Papers.arxiv_2312_13665
