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

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple
public import Papers.arxiv_2306_16946.ExteriorEigen
public import Papers.arxiv_2306_16946.GraphMove
public import Papers.arxiv_2306_16946.Reflection
public import Papers.arxiv_2306_16946.ReflectionGraph
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2306_16946.ExteriorIntersection
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior Power Endomorphism Rigidity

This module formalizes the characteristic-free endomorphism-rigidity core of Section 5 of
Hongsheng Hu, *On exterior powers of reflection representations*
(`arXiv:2306.16946`), under standard Lean axioms (over an arbitrary field):

1. `claim_4`: for a basis `b : Module.Basis (Fin n) F V` of reflection vectors
   `b i` of reflections `s i` with eigenvalues `lam i`, and any `d`-element subset
   `S : Set.powersetCard (Fin n) d`, the eigenspace intersection
   `⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d` is one-dimensional and spanned by
   `b.exteriorPower d S`.
2. `exists_eigenvalue_intertwiningMap_exteriorPowerBasis`: every endomorphism `φ` of
   `ρ.exteriorPower d` preserves each reflection eigenspace and hence acts by a scalar `γ S` on
   each exterior basis vector `b.exteriorPower d S`.
3. `claim_5`: if `S₁` and `S₂` are related by a single graph move in the
   reflection graph on the basis indices, then `γ S₁ = γ S₂`.
4. `exists_smul_eq_of_intertwiningMap_exteriorPower` (`\eqref{eq-main}`): under the four
   reflection-generator hypotheses on an irreducible finite-dimensional representation `ρ`, every
   endomorphism of `ρ.exteriorPower d` is scalar multiplication.
5. `finrank_intertwiningMap_exteriorPower_eq_one` and
   `isIrreducible_exteriorPower_of_isSemisimple`: for `d ≤ Module.finrank F V`, the endomorphism
   space of `ρ.exteriorPower d` has dimension `1`, and semisimplicity of `ρ.exteriorPower d`
   implies irreducibility.

## Main declarations

- `Papers.arxiv_2306_16946.claim_4`
- `Papers.arxiv_2306_16946.exists_eigenvalue_intertwiningMap_exteriorPowerBasis`
- `Papers.arxiv_2306_16946.claim_5`
- `Papers.arxiv_2306_16946.exists_smul_eq_of_intertwiningMap_exteriorPower`
- `Papers.arxiv_2306_16946.finrank_intertwiningMap_exteriorPower_eq_one`
- `Papers.arxiv_2306_16946.isIrreducible_exteriorPower_of_isSemisimple`

## Source correspondence

- `exterior-powers.tex`:
  - `\label{claim-4}`: `claim_4`
  - Eigenaction on exterior basis vectors: `exists_eigenvalue_intertwiningMap_exteriorPowerBasis`
  - `\label{claim-5}`: `claim_5`
  - `\eqref{eq-main}`: `exists_smul_eq_of_intertwiningMap_exteriorPower`,
    `finrank_intertwiningMap_exteriorPower_eq_one`, `isIrreducible_exteriorPower_of_isSemisimple`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16946

section BasisRigidity

variable {F W V : Type*} [Field F] [Monoid W] [AddCommGroup V] [Module F V]

/-- For a basis `b : Module.Basis (Fin n) F V` of reflection vectors `b i` for reflections `s i`
with eigenvalues `lam i`, and any `d`-element subset `S` of `Fin n`, the intersection
`⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d` is one-dimensional and spanned by
`b.exteriorPower d S`. -/
theorem claim_4 [FiniteDimensional F V]
    (ρ : Representation F W V) {n d : ℕ} (b : Module.Basis (Fin n) F V)
    {s : Fin n → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    (hα : ∀ i, IsReflectionVector (ρ (s i)) (b i))
    {lam : Fin n → F} (hlam : ∀ i, ρ (s i) (b i) = lam i • b i)
    (S : Set.powersetCard (Fin n) d) :
    (⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d) =
      Submodule.span F {b.exteriorPower d S} ∧
    Module.finrank F ↥(⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d) = 1 :=
  ⟨iInf_negEigenspace_powersetCard_eq_span ρ b hs hα hlam S,
   finrank_iInf_negEigenspace_powersetCard_eq_one ρ b hs hα hlam S⟩

/-- Every intertwining endomorphism of `ρ.exteriorPower d` preserves each reflection eigenspace
`negEigenspace (ρ g) lam d`. -/
private theorem map_mem_negEigenspace_of_intertwiningMap
    (ρ : Representation F W V) {d : ℕ}
    (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    (g : W) (lam : F) {x : ⋀[F]^d V} (hx : x ∈ negEigenspace (ρ g) lam d) :
    φ x ∈ negEigenspace (ρ g) lam d := by
  rw [mem_negEigenspace_iff] at hx ⊢
  have hi := LinearMap.congr_fun (φ.isIntertwining' g) x
  simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.exteriorPower_apply] at hi
  rw [← hi, hx, map_smul]

/-- Every intertwining endomorphism `φ` of `ρ.exteriorPower d` acts as scalar multiplication on
each exterior basis vector `b.exteriorPower d S` built from a basis `b` of reflection vectors. -/
theorem exists_eigenvalue_intertwiningMap_exteriorPowerBasis [FiniteDimensional F V]
    (ρ : Representation F W V) {n d : ℕ} (b : Module.Basis (Fin n) F V)
    {s : Fin n → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    (hα : ∀ i, IsReflectionVector (ρ (s i)) (b i))
    (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d)) :
    ∃ γ : Set.powersetCard (Fin n) d → F,
      ∀ S : Set.powersetCard (Fin n) d, φ (b.exteriorPower d S) = γ S • b.exteriorPower d S := by
  choose lam _ _ hlam_all using fun i ↦ exists_reflectionEigenvalue (hs i)
  have hlam : ∀ i, ρ (s i) (b i) = lam i • b i := fun i ↦ hlam_all i (b i) (hα i)
  have hex : ∀ S : Set.powersetCard (Fin n) d,
      ∃ c : F, φ (b.exteriorPower d S) = c • b.exteriorPower d S := by
    intro S
    have hspan := (claim_4 ρ b hs hα hlam S).1
    have hmem : b.exteriorPower d S ∈ ⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d := by
      rw [hspan]
      exact Submodule.mem_span_singleton_self _
    have hφmem :
        φ (b.exteriorPower d S) ∈ ⨅ i : S.val, negEigenspace (ρ (s i.1)) (lam i.1) d := by
      rw [Submodule.mem_iInf] at hmem ⊢
      intro i
      exact map_mem_negEigenspace_of_intertwiningMap ρ φ (s i.1) (lam i.1) (hmem i)
    rw [hspan, Submodule.mem_span_singleton] at hφmem
    obtain ⟨c, hc⟩ := hφmem
    exact ⟨c, hc.symm⟩
  choose γ hγ using hex
  exact ⟨γ, hγ⟩

/-- Multilinear expansion of `ιMulti F d (fun j ↦ u j + c j • w)` for a single rank-one
perturbation along `w`, restricted to indices in a finset `A`. -/
private theorem ιMulti_add_smul_finset {d : ℕ} (u : Fin d → V) (c : Fin d → F) (w : V)
    (A : Finset (Fin d)) :
    _root_.exteriorPower.ιMulti F d (fun j ↦ if j ∈ A then u j + c j • w else u j) =
      _root_.exteriorPower.ιMulti F d u +
        ∑ j ∈ A, c j • _root_.exteriorPower.ιMulti F d (Function.update u j w) := by
  classical
  by_cases hw : w = 0
  · subst hw
    simp only [smul_zero, add_zero, ite_self]
    have hsum : ∑ j ∈ A, c j • _root_.exteriorPower.ιMulti F d (Function.update u j 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(_root_.exteriorPower.ιMulti F d).map_update_zero u j, smul_zero]
    rw [hsum, add_zero]
  · induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      let gA : Fin d → V := fun j ↦ if j ∈ A then u j + c j • w else u j
      have hfun : (fun j ↦ if j ∈ insert a A then u j + c j • w else u j) =
          Function.update gA a (u a + c a • w) := by
        ext j
        by_cases hja : j = a
        · subst hja
          simp
        · simp [gA, hja]
      have hupd_u : Function.update gA a (u a) = gA := by
        ext j
        by_cases hja : j = a
        · subst hja
          simp [gA, ha]
        · simp [hja]
      have hupd_w : _root_.exteriorPower.ιMulti F d (Function.update gA a w) =
          _root_.exteriorPower.ιMulti F d (Function.update u a w) := by
        refine Submodule.ιMulti_eq_of_sub_mem (F ∙ w) {a} ?_ ?_ ?_ ?_
        · rw [finrank_span_singleton hw, Finset.card_singleton]
        · intro i hi
          obtain rfl := Finset.mem_singleton.mp hi
          simp [Submodule.mem_span_singleton_self]
        · intro i hi
          obtain rfl := Finset.mem_singleton.mp hi
          simp
        · intro i hi
          have hia : i ≠ a := Finset.notMem_singleton.mp hi
          simp only [Function.update_of_ne hia, gA]
          split_ifs
          · have hsub : u i + c i • w - u i = c i • w := by abel
            rw [hsub]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
          · simp
      rw [hfun, (_root_.exteriorPower.ιMulti F d).map_update_add gA a (u a) (c a • w), hupd_u,
        (_root_.exteriorPower.ιMulti F d).map_update_smul gA a (c a) w, hupd_w, ih,
        Finset.sum_insert ha]
      abel

/-- Multilinear expansion of a rank-one shift `u j ↦ u j + c j • w` under `ιMulti F d`. -/
private theorem ιMulti_add_smul {d : ℕ} (u : Fin d → V) (c : Fin d → F) (w : V) :
    _root_.exteriorPower.ιMulti F d (fun j ↦ u j + c j • w) =
      _root_.exteriorPower.ιMulti F d u +
        ∑ j : Fin d, c j • _root_.exteriorPower.ιMulti F d (Function.update u j w) := by
  simpa using ιMulti_add_smul_finset u c w Finset.univ

/-- Replacing the `j`-th entry of the monotone enumeration of `S₁` by an outside index `t ∉ S₁`
produces a permutation of the monotone enumeration of `T = insert t (S₁.erase (emb j))`. -/
private theorem exists_perm_update_ofFinEmbEquiv {n d : ℕ}
    (S₁ : Set.powersetCard (Fin n) d) {t : Fin n} (ht : t ∉ S₁.val) (j : Fin d) :
    let emb := Set.powersetCard.ofFinEmbEquiv.symm S₁
    let T : Set.powersetCard (Fin n) d :=
      ⟨insert t (S₁.val.erase (emb j)), by
        have hj_mem : emb j ∈ S₁.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ (emb j)).mp ⟨j, rfl⟩
        have ht_erase : t ∉ S₁.val.erase (emb j) := fun h ↦ ht (Finset.mem_of_mem_erase h)
        change (insert t (S₁.val.erase (emb j))).card = d
        rw [Finset.card_insert_of_notMem ht_erase, Finset.card_erase_of_mem hj_mem, S₁.property]
        have hd_pos : 0 < d := Fin.pos j
        omega⟩
    ∃ σ : Equiv.Perm (Fin d),
      Function.update (emb : Fin d → Fin n) j t =
        (Set.powersetCard.ofFinEmbEquiv.symm T : Fin d → Fin n) ∘ σ := by
  intro emb T
  have hemb_mem : ∀ i : Fin d, emb i ∈ S₁.val := fun i ↦
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ (emb i)).mp ⟨i, rfl⟩
  let embT := Set.powersetCard.ofFinEmbEquiv.symm T
  have hf_mem : ∀ i : Fin d, Function.update (emb : Fin d → Fin n) j t i ∈ T.val := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [T]
    · simp only [Function.update_of_ne hij, T, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨fun h ↦ hij (emb.injective h), hemb_mem i⟩
  have hf_inj : Function.Injective
      (fun i : Fin d ↦ (⟨Function.update (emb : Fin d → Fin n) j t i, hf_mem i⟩ : T.val)) := by
    intro i₁ i₂ h
    have hval : Function.update (emb : Fin d → Fin n) j t i₁ =
        Function.update (emb : Fin d → Fin n) j t i₂ := congrArg Subtype.val h
    by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
    · exact h1.trans h2.symm
    · simp only [h1, Function.update_self, Function.update_of_ne h2] at hval
      exact absurd (hval ▸ hemb_mem i₂) ht
    · simp only [h2, Function.update_self, Function.update_of_ne h1] at hval
      exact absurd (hval.symm ▸ hemb_mem i₁) ht
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hval
      exact emb.injective hval
  have hg_mem : ∀ i : Fin d, embT i ∈ T.val := fun i ↦
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (embT i)).mp ⟨i, rfl⟩
  have hg_inj : Function.Injective (fun i : Fin d ↦ (⟨embT i, hg_mem i⟩ : T.val)) := by
    intro i₁ i₂ h
    exact embT.injective (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin d) = Fintype.card T.val := by
    rw [Fintype.card_fin, Fintype.card_coe, T.property]
  let ef : Fin d ≃ T.val :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj, hcard⟩)
  let eg : Fin d ≃ T.val :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg_inj, hcard⟩)
  refine ⟨ef.trans eg.symm, ?_⟩
  funext i
  change Function.update (emb : Fin d → Fin n) j t i = (eg (eg.symm (ef i))).1
  rw [Equiv.apply_symm_apply]
  rfl

end BasisRigidity

section EndomorphismRigidity

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V]

/-- If `S₁, S₂ : Set.powersetCard (Fin n) d` are related by a single graph move in the reflection
graph on the reflection-vector basis `b`, then the eigenvalues `γ S₁` and `γ S₂` of an
intertwining endomorphism `φ` on `b.exteriorPower d S₁` and `b.exteriorPower d S₂` coincide. -/
theorem claim_5 [FiniteDimensional F V]
    (ρ : Representation F W V) {n d : ℕ} (b : Module.Basis (Fin n) F V)
    {s : Fin n → W} (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    (hα : ∀ i, IsReflectionVector (ρ (s i)) (b i))
    (h4 : ∀ i j : Fin n, ρ (s i) (b j) ≠ b j ↔ ρ (s j) (b i) ≠ b i)
    (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {γ : Set.powersetCard (Fin n) d → F}
    (hγ : ∀ S : Set.powersetCard (Fin n) d, φ (b.exteriorPower d S) = γ S • b.exteriorPower d S)
    {S₁ S₂ : Set.powersetCard (Fin n) d}
    (hmove : IsGraphMove (reflectionGraph ρ s b h4) S₁.val S₂.val) :
    γ S₁ = γ S₂ := by
  obtain ⟨r, hr, t, ht, hadj, hS₂⟩ := hmove
  obtain ⟨f, -, hf⟩ := lem_refl (hs t) (hα t)
  have htr : ρ (s t) (b r) ≠ b r :=
    (h4 r t).mp ((reflectionGraph_adj_iff ρ s b h4 r t).mp hadj).2
  have hfr : f (b r) ≠ 0 := by
    intro h0
    apply htr
    rw [hf (b r), h0, zero_smul, add_zero]
  set emb := Set.powersetCard.ofFinEmbEquiv.symm S₁
  obtain ⟨j₀, hj₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ r).mpr hr
  let T : Fin d → Set.powersetCard (Fin n) d := fun j ↦
    ⟨insert t (S₁.val.erase (emb j)), by
      have hj_mem : emb j ∈ S₁.val :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ (emb j)).mp ⟨j, rfl⟩
      have ht_erase : t ∉ S₁.val.erase (emb j) := fun h ↦ ht (Finset.mem_of_mem_erase h)
      change (insert t (S₁.val.erase (emb j))).card = d
      rw [Finset.card_insert_of_notMem ht_erase, Finset.card_erase_of_mem hj_mem, S₁.property]
      have hd_pos : 0 < d := Fin.pos j
      omega⟩
  choose σ hσ using fun j : Fin d ↦ exists_perm_update_ofFinEmbEquiv S₁ ht j
  let ε : Fin d → F := fun j ↦ ((Equiv.Perm.sign (σ j) : ℤ) : F)
  have hε_ne : ∀ j : Fin d, ε j ≠ 0 := by
    intro j
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ j)) with h | h <;> simp [ε, h]
  have hupd_eq : ∀ j : Fin d,
      _root_.exteriorPower.ιMulti F d (Function.update (b ∘ emb) j (b t)) =
        ε j • b.exteriorPower d (T j) := by
    intro j
    have hcomp : Function.update (b ∘ emb) j (b t) =
        (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (T j) : Fin d → Fin n)) ∘ σ j := by
      ext i
      by_cases hij : i = j
      · subst hij
        have hi := congrFun (hσ i) i
        simp only [Function.update_self, Function.comp_apply] at hi ⊢
        rw [hi]
      · have hi := congrFun (hσ j) i
        simp only [Function.update_of_ne hij, Function.comp_apply] at hi ⊢
        rw [hi]
    rw [hcomp, (_root_.exteriorPower.ιMulti F d).map_perm, _root_.exteriorPower.basis_apply,
      _root_.exteriorPower.ιMulti_family, Units.smul_def, ← Int.cast_smul_eq_zsmul F]
  have hact : (ρ.exteriorPower d) (s t) (b.exteriorPower d S₁) =
      b.exteriorPower d S₁ +
        ∑ j : Fin d, (f (b (emb j)) * ε j) • b.exteriorPower d (T j) := by
    rw [Representation.exteriorPower_apply, _root_.exteriorPower.basis_apply,
      _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.map_apply_ιMulti]
    have hcomp : ρ (s t) ∘ (b ∘ emb) = fun j ↦ (b ∘ emb) j + f (b (emb j)) • b t := by
      ext j
      exact hf (b (emb j))
    rw [hcomp, ιMulti_add_smul (b ∘ emb) (fun j ↦ f (b (emb j))) (b t)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hupd_eq j, smul_smul]
  have hTj₀ : T j₀ = S₂ := by
    apply Subtype.ext
    change insert t (S₁.val.erase (emb j₀)) = S₂.val
    rw [hj₀, hS₂]
  have hS₁_ne : S₁ ≠ S₂ := by
    intro h
    have htS₂ : t ∈ S₂.val := by rw [hS₂]; exact Finset.mem_insert_self _ _
    exact ht (h ▸ htS₂)
  have hT_eq_iff : ∀ j : Fin d, T j = S₂ ↔ j = j₀ := by
    intro j
    constructor
    · intro hTj
      have hemb_not : emb j ∉ S₂.val := by
        rw [← hTj]
        simp only [T, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          or_false]
        intro hteq
        have hj_mem : emb j ∈ S₁.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ (emb j)).mp ⟨j, rfl⟩
        exact ht (hteq ▸ hj_mem)
      have hj_mem : emb j ∈ S₁.val :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ (emb j)).mp ⟨j, rfl⟩
      rw [hS₂, Finset.mem_insert, Finset.mem_erase] at hemb_not
      push Not at hemb_not
      have hemb_r : emb j = r := by
        by_contra hne
        exact hemb_not.2 hne hj_mem
      exact emb.injective (hemb_r.trans hj₀.symm)
    · rintro rfl
      exact hTj₀
  have hrepr_sum : ∀ g : Fin d → F,
      (b.exteriorPower d).repr
          (∑ j : Fin d, g j • b.exteriorPower d (T j)) S₂ = g j₀ := by
    intro g
    rw [← Module.Basis.coord_apply, map_sum]
    rw [Finset.sum_eq_single j₀]
    · rw [map_smul, smul_eq_mul, hTj₀, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, mul_one]
    · intro j _ hjne
      have hneT : S₂ ≠ T j := Ne.symm (by simpa [hT_eq_iff j] using hjne)
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hneT, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have hway1 : (b.exteriorPower d).repr
      (φ ((ρ.exteriorPower d) (s t) (b.exteriorPower d S₁))) S₂ =
      f (b r) * ε j₀ * γ S₂ := by
    rw [hact, map_add, hγ S₁, map_sum]
    have hsum_eq : ∑ j : Fin d, φ ((f (b (emb j)) * ε j) • b.exteriorPower d (T j)) =
        ∑ j : Fin d, (f (b (emb j)) * ε j * γ (T j)) • b.exteriorPower d (T j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hγ (T j), smul_smul]
    rw [hsum_eq, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne hS₁_ne.symm, mul_zero, zero_add,
      hrepr_sum, hj₀, hTj₀]
  have hway2 : (b.exteriorPower d).repr
      (φ ((ρ.exteriorPower d) (s t) (b.exteriorPower d S₁))) S₂ =
      f (b r) * ε j₀ * γ S₁ := by
    have hi := LinearMap.congr_fun (φ.isIntertwining' (s t)) (b.exteriorPower d S₁)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at hi
    rw [hi, hγ S₁, map_smul, hact, smul_add, Finset.smul_sum]
    have hsum_eq : ∑ j : Fin d, γ S₁ • (f (b (emb j)) * ε j) • b.exteriorPower d (T j) =
        ∑ j : Fin d, (f (b (emb j)) * ε j * γ S₁) • b.exteriorPower d (T j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm (γ S₁)]
    rw [hsum_eq, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne hS₁_ne.symm, mul_zero, zero_add,
      hrepr_sum, hj₀]
  have heq : f (b r) * ε j₀ * γ S₁ = f (b r) * ε j₀ * γ S₂ := hway2.symm.trans hway1
  exact mul_left_cancel₀ (mul_ne_zero hfr (hε_ne j₀)) heq

/-- If `Module.finrank F M ≤ 1`, then every linear endomorphism of `M` is scalar
multiplication. -/
private theorem exists_smul_eq_of_finrank_le_one {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (hdim : Module.finrank F M ≤ 1) (f : M →ₗ[F] M) :
    ∃ γ : F, ∀ x : M, f x = γ • x := by
  by_cases h0 : Module.finrank F M = 0
  · refine ⟨0, fun x ↦ ?_⟩
    have : Subsingleton M := Module.finrank_zero_iff.mp h0
    simp [Subsingleton.elim x 0]
  · have h1 : Module.finrank F M = 1 := by omega
    have hpos : 0 < Module.finrank F M := by omega
    have hnt : Nontrivial M := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hspan : Submodule.span F {v} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans h1.symm)
    have hfv : f v ∈ Submodule.span F {v} := hspan ▸ Submodule.mem_top
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp hfv
    refine ⟨γ, fun x ↦ ?_⟩
    have hx : x ∈ Submodule.span F {v} := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, ← hγ, smul_comm]

/-- Under the four reflection-generator hypotheses on an irreducible finite-dimensional
representation `ρ` (over an arbitrary field `F`), every intertwining endomorphism of
`ρ.exteriorPower d` is scalar multiplication. -/
theorem exists_smul_eq_of_intertwiningMap_exteriorPower [FiniteDimensional F V]
    (ρ : Representation F W V) [hirr : ρ.IsIrreducible] {k : ℕ} {s : Fin k → W}
    (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hgen : Subgroup.closure (Set.range s) = ⊤)
    (h4 : ∀ i j : Fin k, ρ (s i) (α j) ≠ α j ↔ ρ (s j) (α i) ≠ α i)
    (d : ℕ) (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d)) :
    ∃ γ : F, ∀ x : ⋀[F]^d V, φ x = γ • x := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have htriv : ∀ w : W, w = 1 := by
      intro w
      have hrange : Set.range s = ∅ := Set.range_eq_empty_iff.mpr inferInstance
      have hw : w ∈ (⊥ : Subgroup W) := by
        rw [← Subgroup.closure_empty, ← hrange, hgen]
        exact Subgroup.mem_top w
      exact Subgroup.mem_bot.mp hw
    have hnt : Nontrivial V := hirr.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let U : Subrepresentation ρ :=
      { toSubmodule := Submodule.span F {v}
        apply_mem_toSubmodule := fun w u hu ↦ by rw [htriv w, map_one]; simpa using hu }
    have hUtop : Submodule.span F {v} = ⊤ := by
      rcases hirr.eq_bot_or_eq_top U with hbot | htop
      · exfalso
        have hUbot : Submodule.span F {v} = ⊥ := congrArg Subrepresentation.toSubmodule hbot
        have hmem : v ∈ Submodule.span F {v} := Submodule.mem_span_singleton_self v
        rw [hUbot, Submodule.mem_bot] at hmem
        exact hv hmem
      · exact congrArg Subrepresentation.toSubmodule htop
    have hdimV : Module.finrank F V = 1 := by
      rw [← finrank_top, ← hUtop, finrank_span_singleton hv]
    have hdimExt : Module.finrank F (⋀[F]^d V) ≤ 1 := by
      rw [finrank_exteriorPower, hdimV]
      cases d with
      | zero => simp
      | succ d' =>
        cases d' with
        | zero => simp
        | succ d'' => simp [Nat.choose_eq_zero_of_lt]
    exact exists_smul_eq_of_finrank_le_one hdimExt φ.toLinearMap
  · obtain ⟨I, hli, hspan, hconn⟩ := exists_connected_basis_subset ρ hk hs hα hgen h4
    set n : ℕ := I.card
    let e : Fin n ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    let s' : Fin n → W := fun j ↦ s (e j).1
    let α' : Fin n → V := fun j ↦ α (e j).1
    have hs' : ∀ j : Fin n, IsGeneralizedReflection (ρ (s' j)) := fun j ↦ hs (e j).1
    have hli' : LinearIndependent F α' := hli.comp e e.injective
    have hrange' : Set.range α' = α '' (I : Set (Fin k)) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, α']
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨(e j).1, (e j).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨e.symm ⟨i, hi⟩, by simp⟩
    have hspan' : ⊤ ≤ Submodule.span F (Set.range α') := by
      rw [hrange', hspan]
    let b : Module.Basis (Fin n) F V := Module.Basis.mk hli' hspan'
    have hb : ∀ j : Fin n, b j = α' j := fun j ↦ Module.Basis.coe_mk hli' hspan' ▸ rfl
    have hαb : ∀ j : Fin n, IsReflectionVector (ρ (s' j)) (b j) := fun j ↦
      (hb j).symm ▸ hα (e j).1
    have h4b : ∀ i j : Fin n, ρ (s' i) (b j) ≠ b j ↔ ρ (s' j) (b i) ≠ b i := fun i j ↦ by
      rw [hb i, hb j]
      exact h4 (e i).1 (e j).1
    let G' := reflectionGraph ρ s' b h4b
    let eGraph : G' ≃g (reflectionGraph ρ s α h4).induce (I : Set (Fin k)) :=
      { toEquiv := e
        map_rel_iff' := by
          intro i j
          simp only [SimpleGraph.induce_adj, reflectionGraph_adj_iff, G', s']
          rw [hb j]
          have hinj : Function.Injective (fun x : Fin n ↦ (e x).1) :=
            Subtype.val_injective.comp e.injective
          constructor
          · rintro ⟨hne, hadj⟩
            exact ⟨fun hij ↦ hne (congrArg (fun x ↦ (e x).1) hij), hadj⟩
          · rintro ⟨hne, hadj⟩
            exact ⟨fun hval ↦ hne (hinj hval), hadj⟩ }
    have hconn' : G'.Connected := eGraph.connected_iff.mpr hconn
    obtain ⟨γ, hγ⟩ := exists_eigenvalue_intertwiningMap_exteriorPowerBasis ρ b hs' hαb φ
    by_cases hne : Nonempty (Set.powersetCard (Fin n) d)
    · obtain ⟨S₀⟩ := hne
      have hmove_eq : ∀ {A B : Finset (Fin n)},
          Relation.ReflTransGen (IsGraphMove G') A B →
          ∀ (hA : A.card = d) (hB : B.card = d), γ ⟨A, hA⟩ = γ ⟨B, hB⟩ := by
        intro A B hrel
        induction hrel with
        | refl =>
          intro hA hB
          rfl
        | @tail B C _ hBC ih =>
          intro hA hC
          have hB : B.card = d := hBC.card_eq.symm.trans hC
          exact (ih hA hB).trans (claim_5 ρ b hs' hαb h4b φ hγ hBC)
      have hγ_const : ∀ S : Set.powersetCard (Fin n) d, γ S = γ S₀ := by
        intro S
        have hrel := lem_move hconn' (S.property.trans S₀.property.symm)
        exact hmove_eq hrel S.property S₀.property
      refine ⟨γ S₀, fun x ↦ ?_⟩
      have hlin : φ.toLinearMap = γ S₀ • LinearMap.id := by
        refine (b.exteriorPower d).ext fun S ↦ ?_
        simp only [Representation.IntertwiningMap.toLinearMap_apply, LinearMap.smul_apply,
          LinearMap.id_apply, hγ S, hγ_const S]
      exact LinearMap.congr_fun hlin x
    · refine ⟨0, fun x ↦ ?_⟩
      have : IsEmpty (Set.powersetCard (Fin n) d) := not_nonempty_iff.mp hne
      have hzero : ∀ y : ⋀[F]^d V, y = 0 := by
        intro y
        rw [← (b.exteriorPower d).linearCombination_repr y,
          Subsingleton.elim ((b.exteriorPower d).repr y) 0, map_zero]
      rw [hzero (φ x), hzero x, smul_zero]

/-- Under the four reflection-generator hypotheses on an irreducible finite-dimensional
representation `ρ`, for every `d ≤ Module.finrank F V`, the endomorphism space
`(ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d)` has dimension `1`. -/
theorem finrank_intertwiningMap_exteriorPower_eq_one [FiniteDimensional F V]
    (ρ : Representation F W V) [hirr : ρ.IsIrreducible] {k : ℕ} {s : Fin k → W}
    (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hgen : Subgroup.closure (Set.range s) = ⊤)
    (h4 : ∀ i j : Fin k, ρ (s i) (α j) ≠ α j ↔ ρ (s j) (α i) ≠ α i)
    {d : ℕ} (hd : d ≤ Module.finrank F V) :
    Module.finrank F ((ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d)) = 1 := by
  let scale : F →ₗ[F] (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d) :=
    { toFun := fun γ ↦ γ • Representation.IntertwiningMap.id (ρ.exteriorPower d)
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ by simp [smul_smul] }
  have hpos : 0 < Module.finrank F (⋀[F]^d V) := by
    rw [finrank_exteriorPower]
    exact Nat.choose_pos hd
  have hnt : Nontrivial (⋀[F]^d V) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : ⋀[F]^d V)
  have hinj : Function.Injective scale := by
    intro a b hab
    have hval : a • x₀ = b • x₀ := by
      have h1 := congrArg (fun f : (ρ.exteriorPower d).IntertwiningMap _ ↦ f x₀) hab
      simpa [scale] using h1
    exact smul_left_injective F hx₀ hval
  have hsurj : Function.Surjective scale := by
    intro φ
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_intertwiningMap_exteriorPower ρ hs hα hgen h4 d φ
    refine ⟨γ, ?_⟩
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext fun x ↦ by simpa [scale] using (hγ x).symm
  let e : F ≃ₗ[F] (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d) :=
    LinearEquiv.ofBijective scale ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Under the four reflection-generator hypotheses on an irreducible finite-dimensional
representation `ρ`, if `ρ.exteriorPower d` is semisimple and `d ≤ Module.finrank F V`, then
`ρ.exteriorPower d` is irreducible. -/
theorem isIrreducible_exteriorPower_of_isSemisimple [FiniteDimensional F V]
    (ρ : Representation F W V) [hirr : ρ.IsIrreducible] {k : ℕ} {s : Fin k → W}
    (hs : ∀ i, IsGeneralizedReflection (ρ (s i)))
    {α : Fin k → V} (hα : ∀ i, IsReflectionVector (ρ (s i)) (α i))
    (hgen : Subgroup.closure (Set.range s) = ⊤)
    (h4 : ∀ i j : Fin k, ρ (s i) (α j) ≠ α j ↔ ρ (s j) (α i) ≠ α i)
    {d : ℕ} (hd : d ≤ Module.finrank F V)
    [(ρ.exteriorPower d).IsSemisimpleRepresentation] :
    (ρ.exteriorPower d).IsIrreducible :=
  Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (finrank_intertwiningMap_exteriorPower_eq_one ρ hs hα hgen h4 hd)

end EndomorphismRigidity

end Papers.arxiv_2306_16946
