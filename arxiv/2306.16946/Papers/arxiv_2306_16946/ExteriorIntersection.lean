module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "On exterior powers of
   reflection representations", arXiv:2306.16946, https://arxiv.org/abs/2306.16946, DOI:
   https://doi.org/10.1017/S0004972723000965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2306_16946.ExteriorEigen
public import Papers.arxiv_2306_16946.Reflection
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.ExteriorPower

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Intersections of Reflection Eigenspaces and Non-Isomorphism of Exterior Powers

This module formalizes the second part of Section 3 of Hongsheng Hu,
*On exterior powers of reflection representations* (`arXiv:2306.16946`), under standard Lean
axioms:

1. `basis_exteriorPower_mem_negEigenspace_of_mem`, `negEigenspace_eq_span_exteriorPowerBasis`:
   for any basis `b` of `V` containing a reflection vector `α = b idx` of `s` at an arbitrary
   index `idx`, the eigenspace `V_{d,s}^-` is spanned by the exterior-power basis vectors
   `b.exteriorPower d S` with `idx ∈ S`.
2. `iInf_negEigenspace_eq_span`, `iInf_negEigenspace_eq_bot`, `iInf_negEigenspace_basis`,
   `finrank_iInf_negEigenspace_eq_choose`, `iInf_negEigenspace_eq_span_ιMulti`,
   `finrank_iInf_negEigenspace_eq_one`, `ιMulti_mem_iInf_negEigenspace`,
   `iInf_negEigenspace_powersetCard_eq_span`, `finrank_iInf_negEigenspace_powersetCard_eq_one`:
   intersection of the `λ_i`-eigenspaces `V_{d,s_i}^-` for reflections `s_1, ..., s_k` with
   linearly independent reflection vectors `α_1, ..., α_k` (Proposition 3.5).
3. `prop_k_eq_l`: if `W` acts on a finite-dimensional vector space `V` with at least one
   generalized reflection `s ∈ W`, then `⋀^k V ≃ ⋀^l V` as `W`-modules for `k, l ≤ dim V`
   implies `k = l` (Proposition 3.6).

## Main declarations

- `Papers.arxiv_2306_16946.basis_exteriorPower_mem_negEigenspace_of_mem`
- `Papers.arxiv_2306_16946.negEigenspace_eq_span_exteriorPowerBasis`
- `Papers.arxiv_2306_16946.iInf_negEigenspace_eq_span`
- `Papers.arxiv_2306_16946.iInf_negEigenspace_eq_bot`
- `Papers.arxiv_2306_16946.iInf_negEigenspace_basis`
- `Papers.arxiv_2306_16946.coe_iInf_negEigenspace_basis_apply`
- `Papers.arxiv_2306_16946.finrank_iInf_negEigenspace_eq_choose`
- `Papers.arxiv_2306_16946.iInf_negEigenspace_eq_span_ιMulti`
- `Papers.arxiv_2306_16946.ιMulti_mem_iInf_negEigenspace`
- `Papers.arxiv_2306_16946.finrank_iInf_negEigenspace_eq_one`
- `Papers.arxiv_2306_16946.iInf_negEigenspace_powersetCard_eq_span`
- `Papers.arxiv_2306_16946.finrank_iInf_negEigenspace_powersetCard_eq_one`
- `Papers.arxiv_2306_16946.prop_k_eq_l`

## Source correspondence

- `exterior-powers.tex`:
  - `\label{prop-key}` (part 1): `iInf_negEigenspace_eq_bot`
  - `\label{prop-key}`, `\label{prop-key-2}` (part 2): `iInf_negEigenspace_eq_span`,
    `iInf_negEigenspace_basis`, `coe_iInf_negEigenspace_basis_apply`,
    `finrank_iInf_negEigenspace_eq_choose`, `iInf_negEigenspace_eq_span_ιMulti`,
    `ιMulti_mem_iInf_negEigenspace`, `finrank_iInf_negEigenspace_eq_one`,
    `iInf_negEigenspace_powersetCard_eq_span`, `finrank_iInf_negEigenspace_powersetCard_eq_one`
  - `\label{prop-k=l}`: `prop_k_eq_l`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16946

section GeneralIndexNegEigenspace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- For any basis `b : Module.Basis ι F V` with `b idx = α`, where `α` is a reflection vector of
`s` with eigenvalue `lam`, every basis vector `b.exteriorPower d S` with `idx ∈ S` belongs to
`negEigenspace s lam d`. -/
theorem basis_exteriorPower_mem_negEigenspace_of_mem [FiniteDimensional F V]
    {ι : Type*} [LinearOrder ι] (b : Module.Basis ι F V) {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    {lam : F} (hlam : s α = lam • α) {idx : ι} (hb : b idx = α) (d : ℕ)
    (S : Set.powersetCard ι d) (hidx : idx ∈ S.val) :
    b.exteriorPower d S ∈ negEigenspace s lam d := by
  obtain ⟨f, -, hf⟩ := lem_refl hs hα
  rw [mem_negEigenspace_iff, _root_.exteriorPower.basis_apply,
    _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.map_apply_ιMulti]
  set emb := Set.powersetCard.ofFinEmbEquiv.symm S
  obtain ⟨j₀, hj₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S idx).mpr hidx
  have hbemb : b (emb j₀) = α := by rw [hj₀, hb]
  let x' : Fin d → V := Function.update (s ∘ (b ∘ emb)) j₀ α
  have hcomp : s ∘ (b ∘ emb) = Function.update x' j₀ (lam • α) := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp [hbemb, hlam]
    · simp [x', hj]
  rw [hcomp, (_root_.exteriorPower.ιMulti F d).map_update_smul x' j₀ lam α]
  have hupd : Function.update x' j₀ α = x' := by simp [x']
  rw [hupd]
  congr 1
  refine (Submodule.ιMulti_eq_of_sub_mem (F ∙ α) {j₀} ?_ ?_ ?_ ?_).symm
  · rw [finrank_span_singleton hα.2, Finset.card_singleton]
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp [hbemb, Submodule.mem_span_singleton_self]
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp [x', hbemb]
  · intro i hi
    have hi0 : i ≠ j₀ := Finset.notMem_singleton.mp hi
    have hsub : b (emb i) - x' i = (-f (b (emb i))) • α := by
      simp only [x', Function.update_of_ne hi0, Function.comp_apply, hf]
      module
    dsimp only [Function.comp_apply]
    rw [hsub]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)

/-- The number of `d`-element subsets of `Fin n` containing a given element `idx` is `0` for
`d = 0` and `(n - 1).choose (d - 1)` for `d ≥ 1`. -/
private theorem card_powersetCard_mem (n d : ℕ) (idx : Fin n) :
    Fintype.card {S : Set.powersetCard (Fin n) d // idx ∈ S.val} =
      if d = 0 then 0 else Nat.choose (n - 1) (d - 1) := by
  cases d with
  | zero =>
    simp only [↓reduceIte, Fintype.card_eq_zero_iff]
    refine ⟨fun S ↦ ?_⟩
    have hemp : S.1.val = ∅ := Finset.card_eq_zero.mp S.1.property
    simpa [hemp] using S.2
  | succ d' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    let e : {S : Set.powersetCard (Fin n) (d' + 1) // idx ∈ S.val} ≃
        Finset.powersetCard d' (Finset.univ.erase idx) :=
      { toFun := fun S ↦
          ⟨S.1.val.erase idx, Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase idx (Finset.subset_univ _), by
              rw [Finset.card_erase_of_mem S.2, S.1.property]; rfl⟩⟩
        invFun := fun T ↦
          have hnot : idx ∉ T.1 := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp T.2).1 h)).1 rfl
          ⟨⟨insert idx T.1, by
            change (insert idx T.1).card = d' + 1
            rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp T.2).2]⟩,
            Finset.mem_insert_self idx T.1⟩
        left_inv := fun S ↦ by
          apply Subtype.ext
          apply Subtype.ext
          exact Finset.insert_erase S.2
        right_inv := fun T ↦ by
          have hnot : idx ∉ T.1 := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp T.2).1 h)).1 rfl
          apply Subtype.ext
          exact Finset.erase_insert hnot }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_fin]

/-- For any basis `b : Module.Basis (Fin n) F V` with `b idx = α`, where `α` is a reflection vector
of `s` with eigenvalue `lam`, `negEigenspace s lam d` is spanned by the exterior-power basis
vectors `b.exteriorPower d S` with `idx ∈ S`. -/
theorem negEigenspace_eq_span_exteriorPowerBasis [FiniteDimensional F V] {n : ℕ}
    (b : Module.Basis (Fin n) F V) {s : Module.End F V} (hs : IsGeneralizedReflection s)
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α)
    {idx : Fin n} (hb : b idx = α) (d : ℕ) :
    negEigenspace s lam d =
      Submodule.span F
        ((b.exteriorPower d) '' {S : Set.powersetCard (Fin n) d | idx ∈ S.val}) := by
  let A : Set (Set.powersetCard (Fin n) d) := {S | idx ∈ S.val}
  have hle : Submodule.span F ((b.exteriorPower d) '' A) ≤ negEigenspace s lam d := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hS, rfl⟩
    exact basis_exteriorPower_mem_negEigenspace_of_mem b hs hα hlam hb d S hS
  have hli : LinearIndependent F (fun S : A ↦ b.exteriorPower d S.1) :=
    (b.exteriorPower d).linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun S : A ↦ b.exteriorPower d S.1) = (b.exteriorPower d) '' A := by
    ext x
    simp
  have hdimV : Module.finrank F V = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hfin : Module.finrank F (Submodule.span F ((b.exteriorPower d) '' A)) =
      Module.finrank F (negEigenspace s lam d) := by
    rw [← hrange, finrank_span_eq_card hli, finrank_negEigenspace hs hα hlam d, hdimV]
    exact card_powersetCard_mem n d idx
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

end GeneralIndexNegEigenspace

section EigenspaceIntersection

variable {F W V : Type*} [Field F] [Monoid W] [AddCommGroup V] [Module F V]

/-- Extend any linearly independent tuple `α : Fin k → V` in a finite-dimensional space `V` to a
basis `b : Module.Basis (Fin n) F V` with `k ≤ n` and `b (Fin.castLE hkn i) = α i`. -/
private theorem exists_basis_extending_fin [FiniteDimensional F V] {k : ℕ}
    {α : Fin k → V} (hli : LinearIndependent F α) :
    ∃ (n : ℕ) (hkn : k ≤ n) (b : Module.Basis (Fin n) F V),
      ∀ i : Fin k, b (Fin.castLE hkn i) = α i := by
  let S : Submodule F V := Submodule.span F (Set.range α)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let bS : Module.Basis (Fin k) F S := Module.Basis.span hli
  let m : ℕ := Module.finrank F T
  let bT : Module.Basis (Fin m) F T := Module.finBasis F T
  let eCompl : (S × T) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl S T hST
  let b : Module.Basis (Fin (k + m)) F V :=
    ((bS.prod bT).map eCompl).reindex finSumFinEquiv
  refine ⟨k + m, Nat.le_add_right k m, b, fun i ↦ ?_⟩
  have hcast : Fin.castLE (Nat.le_add_right k m) i = finSumFinEquiv (Sum.inl i) := by
    ext
    simp [finSumFinEquiv_apply_left]
  rw [hcast]
  simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
    Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, eCompl,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
  exact congrArg Subtype.val (Module.Basis.span_apply hli i)

/-- The number of `d`-element subsets of `Fin n` containing `{0, ..., k - 1}` is
`(n - k).choose (d - k)` whenever `k ≤ n` and `k ≤ d`. -/
private theorem card_powersetCard_superset_init {n k d : ℕ} (hkn : k ≤ n) (hkd : k ≤ d) :
    Fintype.card {S : Set.powersetCard (Fin n) d //
        ∀ i : Fin k, Fin.castLE hkn i ∈ S.val} =
      Nat.choose (n - k) (d - k) := by
  let I₀ : Finset (Fin n) := Finset.univ.image (Fin.castLE hkn)
  have hI₀_card : I₀.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin]
  have hmem_I₀ : ∀ x : Fin n, x ∈ I₀ ↔ ∃ i : Fin k, Fin.castLE hkn i = x := by
    simp [I₀]
  have hsub_iff : ∀ S : Finset (Fin n),
      (∀ i : Fin k, Fin.castLE hkn i ∈ S) ↔ I₀ ⊆ S := by
    intro S
    constructor
    · intro h x hx
      obtain ⟨i, rfl⟩ := (hmem_I₀ x).mp hx
      exact h i
    · intro h i
      exact h ((hmem_I₀ _).mpr ⟨i, rfl⟩)
  let e : {S : Set.powersetCard (Fin n) d // ∀ i : Fin k, Fin.castLE hkn i ∈ S.val} ≃
      Finset.powersetCard (d - k) (Finset.univ \ I₀) :=
    { toFun := fun S ↦
        have hI₀S : I₀ ⊆ S.1.val := (hsub_iff S.1.val).mp S.2
        ⟨S.1.val \ I₀, Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl I₀), by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI₀S, S.1.property, hI₀_card]⟩⟩
      invFun := fun T ↦
        have hTsub : T.1 ⊆ Finset.univ \ I₀ := (Finset.mem_powersetCard.mp T.2).1
        have hdisj : Disjoint I₀ T.1 := by
          rw [Finset.disjoint_left]
          intro x hxI hxT
          exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxI
        ⟨⟨I₀ ∪ T.1, by
          change (I₀ ∪ T.1).card = d
          rw [Finset.card_union_of_disjoint hdisj, hI₀_card,
            (Finset.mem_powersetCard.mp T.2).2]
          omega⟩,
          (hsub_iff (I₀ ∪ T.1)).mpr Finset.subset_union_left⟩
      left_inv := fun S ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.union_sdiff_of_subset ((hsub_iff S.1.val).mp S.2)
      right_inv := fun T ↦ by
        have hTsub : T.1 ⊆ Finset.univ \ I₀ := (Finset.mem_powersetCard.mp T.2).1
        have hdisj : Disjoint T.1 I₀ := by
          rw [Finset.disjoint_left]
          intro x hxT hxI
          exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxI
        apply Subtype.ext
        exact Finset.union_sdiff_cancel_left hdisj.symm }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I₀), Finset.card_fin,
    hI₀_card]

/-- Given reflections `s_1, ..., s_k` whose reflection vectors `α_1, ..., α_k` (with eigenvalues
`λ_1, ..., λ_k`) form the first `k` vectors of a basis `b : Module.Basis (Fin n) F V`, the
intersection `⋂_i V_{d, s_i}^-` equals the span of the exterior-power basis vectors
`b.exteriorPower d S` indexed by `d`-element subsets `S` containing `{0, ..., k - 1}`. -/
theorem iInf_negEigenspace_eq_span [FiniteDimensional F V]
    (ρ : Representation F W V) {n k : ℕ} (hkn : k ≤ n) (b : Module.Basis (Fin n) F V)
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i)
    (hb : ∀ i : Fin k, b (Fin.castLE hkn i) = α i) (d : ℕ) :
    (⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) d) =
      Submodule.span F
        ((b.exteriorPower d) ''
          {S : Set.powersetCard (Fin n) d | ∀ i : Fin k, Fin.castLE hkn i ∈ S.val}) := by
  have heq : ∀ i : Fin k, negEigenspace (ρ (s i)) (lam i) d =
      Submodule.span F
        ((b.exteriorPower d) ''
          {S : Set.powersetCard (Fin n) d | Fin.castLE hkn i ∈ S.val}) := fun i ↦
    negEigenspace_eq_span_exteriorPowerBasis b (hs i) (hα i) (hlam i) (hb i) d
  rw [iInf_congr heq, iInf_span_image_basis_eq]
  congr 2
  ext S
  simp

/-- If `s_1, ..., s_k ∈ W` act as generalized reflections with linearly independent reflection
vectors `α_1, ..., α_k` and eigenvalues `λ_1, ..., λ_k`, then for every `d < k` the intersection
`⋂_i V_{d, s_i}^-` is zero. -/
theorem iInf_negEigenspace_eq_bot [FiniteDimensional F V]
    (ρ : Representation F W V) {k : ℕ}
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hli : LinearIndependent F α)
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i)
    {d : ℕ} (hdk : d < k) :
    (⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) d) = ⊥ := by
  obtain ⟨n, hkn, b, hb⟩ := exists_basis_extending_fin hli
  rw [iInf_negEigenspace_eq_span ρ hkn b hs hα hlam hb d]
  have hemp :
      {S : Set.powersetCard (Fin n) d | ∀ i : Fin k, Fin.castLE hkn i ∈ S.val} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hS
    have hsub : Finset.univ.image (Fin.castLE hkn) ⊆ S.val := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hS i
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin,
      S.property] at hcard
    omega
  rw [hemp, Set.image_empty, Submodule.span_empty]

/-- Explicit basis of the intersection `⋂_i V_{d, s_i}^-` consisting of the exterior-power basis
vectors `b.exteriorPower d S` indexed by `d`-element subsets `S` of `Fin n` containing
`{0, ..., k - 1}`. -/
noncomputable def iInf_negEigenspace_basis [FiniteDimensional F V]
    (ρ : Representation F W V) {n k : ℕ} (hkn : k ≤ n) (b : Module.Basis (Fin n) F V)
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i)
    (hb : ∀ i : Fin k, b (Fin.castLE hkn i) = α i) (d : ℕ) :
    Module.Basis
      {S : Set.powersetCard (Fin n) d // ∀ i : Fin k, Fin.castLE hkn i ∈ S.val}
      F ↥(⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) d) := by
  let U : Submodule F (⋀[F]^d V) := ⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) d
  let A : Set (Set.powersetCard (Fin n) d) := {S | ∀ i : Fin k, Fin.castLE hkn i ∈ S.val}
  have hU : U = Submodule.span F ((b.exteriorPower d) '' A) :=
    iInf_negEigenspace_eq_span ρ hkn b hs hα hlam hb d
  let v : A → U := fun S ↦
    ⟨b.exteriorPower d S.1, hU ▸ Submodule.subset_span ⟨S.1, S.2, rfl⟩⟩
  have hli : LinearIndependent F v :=
    ((b.exteriorPower d).linearIndependent.comp Subtype.val Subtype.val_injective).of_comp
      U.subtype
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span F ((b.exteriorPower d) '' A) := hU ▸ hx
    have hmap : Submodule.map U.subtype (Submodule.span F (Set.range v)) =
        Submodule.span F ((b.exteriorPower d) '' A) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1
      ext y
      simp [v]
    rw [← hmap] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  exact Module.Basis.mk hli hspan

/-- Coercion of a basis vector of `iInf_negEigenspace_basis` into `⋀[F]^d V`. -/
@[simp]
theorem coe_iInf_negEigenspace_basis_apply [FiniteDimensional F V]
    (ρ : Representation F W V) {n k : ℕ} (hkn : k ≤ n) (b : Module.Basis (Fin n) F V)
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i)
    (hb : ∀ i : Fin k, b (Fin.castLE hkn i) = α i) (d : ℕ)
    (S : {S : Set.powersetCard (Fin n) d // ∀ i : Fin k, Fin.castLE hkn i ∈ S.val}) :
    (iInf_negEigenspace_basis ρ hkn b hs hα hlam hb d S : ⋀[F]^d V) =
      b.exteriorPower d S.1 := by
  simp [iInf_negEigenspace_basis]

/-- Dimension of the intersection `⋂_i V_{d, s_i}^-` for `k ≤ d`: equals
`Nat.choose (n - k) (d - k)`. -/
theorem finrank_iInf_negEigenspace_eq_choose [FiniteDimensional F V]
    (ρ : Representation F W V) {n k : ℕ} (hkn : k ≤ n) (b : Module.Basis (Fin n) F V)
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i)
    (hb : ∀ i : Fin k, b (Fin.castLE hkn i) = α i) {d : ℕ} (hkd : k ≤ d) :
    Module.finrank F ↥(⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) d) =
      Nat.choose (n - k) (d - k) := by
  rw [Module.finrank_eq_card_basis (iInf_negEigenspace_basis ρ hkn b hs hα hlam hb d)]
  exact card_powersetCard_superset_init hkn hkd

/-- When `s_1, ..., s_k` have linearly independent reflection vectors `α_1, ..., α_k`, the
degree-`k` intersection `⋂_i V_{k, s_i}^-` is spanned by the single nonzero wedge product
`α_1 ∧ ... ∧ α_k`. -/
theorem iInf_negEigenspace_eq_span_ιMulti [FiniteDimensional F V]
    (ρ : Representation F W V) {k : ℕ}
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hli : LinearIndependent F α)
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i) :
    (⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) k) =
      Submodule.span F {_root_.exteriorPower.ιMulti F k α} := by
  obtain ⟨n, hkn, b, hb⟩ := exists_basis_extending_fin hli
  rw [iInf_negEigenspace_eq_span ρ hkn b hs hα hlam hb k]
  let emb₀ : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (Fin.castLE hkn) (fun _ _ h ↦ h)
  let S₀ : Set.powersetCard (Fin n) k := Set.powersetCard.ofFinEmbEquiv emb₀
  have hS₀_mem : ∀ i : Fin k, Fin.castLE hkn i ∈ S₀.val := fun i ↦
    (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range emb₀ (Fin.castLE hkn i)).mpr ⟨i, rfl⟩
  have hset :
      {S : Set.powersetCard (Fin n) k | ∀ i : Fin k, Fin.castLE hkn i ∈ S.val} = {S₀} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hS
      apply Subtype.ext
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [S₀.property, S.property])).symm
      intro x hx
      obtain ⟨i, rfl⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range emb₀ x).mp hx
      exact hS i
    · rintro rfl
      exact hS₀_mem
  have hval : b.exteriorPower k S₀ = _root_.exteriorPower.ιMulti F k α := by
    rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family]
    simp only [S₀, Equiv.symm_apply_apply]
    congr 1
    ext i
    exact hb i
  rw [hset, Set.image_singleton, hval]

/-- The wedge product `α_1 ∧ ... ∧ α_k` of linearly independent reflection vectors lies in
`⋂_i V_{k, s_i}^-`. -/
theorem ιMulti_mem_iInf_negEigenspace [FiniteDimensional F V]
    (ρ : Representation F W V) {k : ℕ}
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hli : LinearIndependent F α)
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i) :
    _root_.exteriorPower.ιMulti F k α ∈
      ⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) k := by
  rw [iInf_negEigenspace_eq_span_ιMulti ρ hs hα hli hlam]
  exact Submodule.mem_span_singleton_self _

/-- For `k` reflections with linearly independent reflection vectors, the degree-`k` intersection
`⋂_i V_{k, s_i}^-` is one-dimensional. -/
theorem finrank_iInf_negEigenspace_eq_one [FiniteDimensional F V]
    (ρ : Representation F W V) {k : ℕ}
    {s : Fin k → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hli : LinearIndependent F α)
    {lam : Fin k → F} (hlam : ∀ i, ρ (s i) (α i) = lam i • α i) :
    Module.finrank F ↥(⨅ i : Fin k, negEigenspace (ρ (s i)) (lam i) k) = 1 := by
  rw [iInf_negEigenspace_eq_span_ιMulti ρ hs hα hli hlam]
  exact finrank_span_singleton ((_root_.exteriorPower.ιMulti_ne_zero_iff α).mpr hli)

/-- For a basis `b : Module.Basis (Fin n) F V` of reflection vectors `b i` of reflections `s i`
with eigenvalues `lam i` and any `d`-element subset `S` of `Fin n`, the intersection
`⋂_{i ∈ S} V_{d, s_i}^-` is spanned by the exterior-power basis vector `b.exteriorPower d S`. -/
theorem iInf_negEigenspace_powersetCard_eq_span [FiniteDimensional F V]
    (ρ : Representation F W V) {n d : ℕ} (b : Module.Basis (Fin n) F V)
    {s : Fin n → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    (hα : ∀ i, IsReflectionVector (ρ (s i)) (b i))
    {lam : Fin n → F} (hlam : ∀ i, ρ (s i) (b i) = lam i • b i)
    (S : Set.powersetCard (Fin n) d) :
    (⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d) =
      Submodule.span F {b.exteriorPower d S} := by
  have heq : ∀ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d =
      Submodule.span F
        ((b.exteriorPower d) '' {T : Set.powersetCard (Fin n) d | i.1 ∈ T.val}) := fun i ↦
    negEigenspace_eq_span_exteriorPowerBasis b (hs i.1) (hα i.1) (hlam i.1) rfl d
  rw [iInf_congr heq, iInf_span_image_basis_eq]
  have hinter :
      (⋂ i : S.val, {T : Set.powersetCard (Fin n) d | i.1 ∈ T.val}) = {S} := by
    ext T
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Set.mem_singleton_iff]
    constructor
    · intro hsub
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])).symm
    · rintro rfl i hi
      exact hi
  rw [hinter, Set.image_singleton]

/-- Dimension-one corollary of `iInf_negEigenspace_powersetCard_eq_span`. -/
theorem finrank_iInf_negEigenspace_powersetCard_eq_one [FiniteDimensional F V]
    (ρ : Representation F W V) {n d : ℕ} (b : Module.Basis (Fin n) F V)
    {s : Fin n → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    (hα : ∀ i, IsReflectionVector (ρ (s i)) (b i))
    {lam : Fin n → F} (hlam : ∀ i, ρ (s i) (b i) = lam i • b i)
    (S : Set.powersetCard (Fin n) d) :
    Module.finrank F ↥(⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d) = 1 := by
  rw [iInf_negEigenspace_powersetCard_eq_span ρ b hs hα hlam S]
  exact finrank_span_singleton ((b.exteriorPower d).ne_zero S)

end EigenspaceIntersection

section ExteriorPowerDistinct

variable {F W V : Type*} [Field F] [Monoid W] [AddCommGroup V] [Module F V]

/-- Elementary binomial identity `(m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k`. -/
private theorem sub_mul_choose_eq (m k : ℕ) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hkm : k ≤ m
    · have h1 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) :=
        Nat.choose_succ_right_eq m k
      have h2 : (m - k) * m.choose k = (k + 1) * m.choose (k + 1) := by
        linarith
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, mul_add, h2, ← add_mul]
      have hsum : k + 1 + (m - k) = m + 1 := by omega
      rw [hsum]
    · have hsub : m + 1 - (k + 1) = 0 := by omega
      have hch : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hsub, hch]

/-- If `ρ : Representation F W V` on a finite-dimensional vector space `V` has some `s ∈ W`
acting as a generalized reflection, and `⋀^k V ≃ ⋀^l V` as `W`-modules with `k, l ≤ dim V`,
then `k = l`. -/
theorem prop_k_eq_l [FiniteDimensional F V] (ρ : Representation F W V) {s : W}
    (hs : IsGeneralizedReflection (ρ s)) {k l : ℕ}
    (hk : k ≤ Module.finrank F V) (hl : l ≤ Module.finrank F V)
    (hiso : Nonempty ((ρ.exteriorPower k).Equiv (ρ.exteriorPower l))) :
    k = l := by
  obtain ⟨e⟩ := hiso
  set n : ℕ := Module.finrank F V
  set m : ℕ := Module.finrank F (reflectionHyperplane (ρ s))
  have hnm : m + 1 = n := finrank_reflectionHyperplane_add_one hs
  have hchoose_n : n.choose k = n.choose l := by
    have hfin := e.toLinearEquiv.finrank_eq
    rwa [finrank_exteriorPower, finrank_exteriorPower] at hfin
  have hmap : Submodule.map e.toLinearEquiv.toLinearMap (posEigenspace (ρ s) k) =
      posEigenspace (ρ s) l := by
    ext w
    simp only [Submodule.mem_map, mem_posEigenspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hi := LinearMap.congr_fun (e.isIntertwining' s) v
      simp only [LinearMap.comp_apply, Representation.exteriorPower_apply] at hi
      exact hi.symm.trans (congrArg e.toLinearMap hv)
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hi := LinearMap.congr_fun (e.symm.isIntertwining' s) w
      simp only [LinearMap.comp_apply, Representation.exteriorPower_apply] at hi
      exact hi.symm.trans (congrArg e.symm.toLinearMap hw)
  have ePos : posEigenspace (ρ s) k ≃ₗ[F] posEigenspace (ρ s) l :=
    (e.toLinearEquiv.submoduleMap (posEigenspace (ρ s) k)).trans (LinearEquiv.ofEq _ _ hmap)
  have hchoose_m : m.choose k = m.choose l := by
    have hfin := ePos.finrank_eq
    rw [finrank_posEigenspace hs, finrank_posEigenspace hs] at hfin
    have hsub : n - 1 = m := by omega
    rwa [hsub] at hfin
  rw [← hnm] at hchoose_n
  have hmul : (m + 1 - k) * (m + 1).choose k = (m + 1 - l) * (m + 1).choose k := by
    calc
      (m + 1 - k) * (m + 1).choose k
        = (m + 1) * m.choose k := sub_mul_choose_eq m k
      _ = (m + 1) * m.choose l := by rw [hchoose_m]
      _ = (m + 1 - l) * (m + 1).choose l := (sub_mul_choose_eq m l).symm
      _ = (m + 1 - l) * (m + 1).choose k := by rw [hchoose_n]
  have hpos : 0 < (m + 1).choose k := Nat.choose_pos (by omega)
  have hsub_eq : m + 1 - k = m + 1 - l := Nat.eq_of_mul_eq_mul_right hpos hmul
  omega

end ExteriorPowerDistinct

end Papers.arxiv_2306_16946
