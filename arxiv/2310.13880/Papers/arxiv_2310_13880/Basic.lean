module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M Krithika, P Vanchinathan, "An Elementary
   Problem in Galois Theory about the Roots of Irreducible Polynomials", arXiv:2310.13880v2,
   https://arxiv.org/abs/2310.13880v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.Index

import TauCeti.FieldTheory.GaloisGroups.Stabilizer

/-!
# Root Clusters, Perlis's Theorem, and Extension-Level Cluster Size

This module formalizes Definition 1, Section 2 invariants (`r_K(f)`, `s_K(f)`), Example 1,
Theorem 4 (Perlis, parts (i)–(iv)), Corollary 1, and Section 4's extension-level cluster size and
direct-product normalizer identities from M. Krithika and P. Vanchinathan, *An Elementary Problem
in Galois Theory about the Roots of Irreducible Polynomials* (`arXiv:2310.13880`).

## Main declarations

- `Papers.«arxiv-2310.13880».rootCluster`, `Papers.«arxiv-2310.13880».rootClusterSize`,
  `Papers.«arxiv-2310.13880».polyClusterSize`, `Papers.«arxiv-2310.13880».numDistinctRootFields`,
  `Papers.«arxiv-2310.13880».polyNumDistinctRootFields`: root clusters, root cluster size
  `r_K(f)`, and distinct root-field count `s_K(f)`.
- `Papers.«arxiv-2310.13880».rootCluster_minpoly_eq_rootSet_of_primitive`,
  `Papers.«arxiv-2310.13880».rootClusterSize_eq_natDegree_of_isGalois`,
  `Papers.«arxiv-2310.13880».polyClusterSize_minpoly_eq_natDegree_of_isGalois`: primitive elements
  of finite Galois extensions have maximal root cluster size equal to the minimal polynomial degree.
- `Papers.«arxiv-2310.13880».rootClusterSize_eq_of_mem_rootSet`,
  `Papers.«arxiv-2310.13880».rootClusterSize_eq_polyClusterSize_of_splits`,
  `Papers.«arxiv-2310.13880».numDistinctRootFields_eq_polyNumDistinctRootFields_of_splits`,
  `Papers.«arxiv-2310.13880».rootClusterSize_mul_numDistinctRootFields_of_separable`,
  `Papers.«arxiv-2310.13880».rootClusterSize_mul_numDistinctRootFields`,
  `Papers.«arxiv-2310.13880».polyClusterSize_mul_polyNumDistinctRootFields`,
  `Papers.«arxiv-2310.13880».rootClusterSize_dvd_natDegree_of_separable`,
  `Papers.«arxiv-2310.13880».rootClusterSize_dvd_natDegree`,
  `Papers.«arxiv-2310.13880».polyClusterSize_dvd_natDegree`,
  `Papers.«arxiv-2310.13880».rootClusterSize_eq_relIndex_normalizer`,
  `Papers.«arxiv-2310.13880».polyClusterSize_eq_relIndex_normalizer`,
  `Papers.«arxiv-2310.13880».polyClusterSize_eq_relIndex_normalizer_of_perfectField`:
  Perlis's theorem on root independence, the degree factorization `r_K(f) * s_K(f) = deg f`,
  divisibility `r_K(f) ∣ deg f`, and the normalizer index `[N_G(H) : H]`.
- `Papers.«arxiv-2310.13880».polyClusterSize_minpoly_eq_of_adjoin_eq`,
  `Papers.«arxiv-2310.13880».polyClusterSize_minpoly_eq_of_primitive`: equality of cluster sizes
  for minimal polynomials generating the same finite separable extension.
- `Papers.«arxiv-2310.13880».extensionClusterSize`,
  `Papers.«arxiv-2310.13880».extensionClusterSize_algEquiv`,
  `Papers.«arxiv-2310.13880».extensionClusterSize_eq_polyClusterSize_minpoly`,
  `Papers.«arxiv-2310.13880».extensionClusterSize_eq_relIndex_normalizer_of_isGalois`,
  `Papers.«arxiv-2310.13880».normalizer_prod_bot`,
  `Papers.«arxiv-2310.13880».relIndex_normalizer_prod_bot`: extension-level cluster size and
  direct-product normalizer identities.

## Source correspondence

- `main.tex`:
  - Definition 1 (`lines 78–83`): `rootCluster`, `rootClusterSize`.
  - Section 2 notation (`lines 205–207`): `polyClusterSize`, `numDistinctRootFields`,
    `polyNumDistinctRootFields`.
  - Example 1 (`lines 93–97`): `rootCluster_minpoly_eq_rootSet_of_primitive`,
    `rootClusterSize_eq_natDegree_of_isGalois`, `polyClusterSize_minpoly_eq_natDegree_of_isGalois`.
  - Theorem 4 (`lines 210–220`):
    `rootClusterSize_eq_of_mem_rootSet`, `rootClusterSize_eq_polyClusterSize_of_splits`,
    `numDistinctRootFields_eq_polyNumDistinctRootFields_of_splits`,
    `rootClusterSize_mul_numDistinctRootFields_of_separable`,
    `rootClusterSize_mul_numDistinctRootFields`, `polyClusterSize_mul_polyNumDistinctRootFields`,
    `rootClusterSize_dvd_natDegree_of_separable`, `rootClusterSize_dvd_natDegree`,
    `polyClusterSize_dvd_natDegree`, `rootClusterSize_eq_relIndex_normalizer`,
    `polyClusterSize_eq_relIndex_normalizer`,
    `polyClusterSize_eq_relIndex_normalizer_of_perfectField`.
  - Corollary 1 (`lines 223–228`): `polyClusterSize_minpoly_eq_of_adjoin_eq`,
    `polyClusterSize_minpoly_eq_of_primitive`.
  - Section 4 (`lines 496–529`): `extensionClusterSize`, `extensionClusterSize_algEquiv`,
    `extensionClusterSize_eq_polyClusterSize_minpoly`,
    `extensionClusterSize_eq_relIndex_normalizer_of_isGalois`, `normalizer_prod_bot`,
    `relIndex_normalizer_prod_bot`.
-/

public section

open Module Polynomial IntermediateField

namespace Papers.arxiv_2310_13880

noncomputable section

section Definitions

section

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- For a polynomial `f : K[X]` and an element `α : L` in a field extension `L / K`, the root
cluster of `α` is the set of roots of `f` in `L` that lie in the simple subfield `K⟮α⟯`. -/
@[nolint defsWithUnderscore]
def rootCluster (f : K[X]) (α : L) : Set L :=
  {β ∈ f.rootSet L | β ∈ K⟮α⟯}

/-- Definitional characterization of `rootCluster`. -/
theorem rootCluster_def (f : K[X]) (α : L) :
    rootCluster K f α = {β ∈ f.rootSet L | β ∈ K⟮α⟯} := by
  rw [rootCluster]

/-- Membership characterization for `rootCluster`. -/
@[simp, grind =]
theorem mem_rootCluster_iff {f : K[X]} {α β : L} :
    β ∈ rootCluster K f α ↔ β ∈ f.rootSet L ∧ β ∈ K⟮α⟯ := by
  rw [rootCluster_def]
  rfl

/-- The root cluster of a polynomial at any element is finite. -/
theorem rootCluster_finite (f : K[X]) (α : L) : (rootCluster K f α).Finite :=
  (f.rootSet_finite L).subset fun _ h ↦ h.1

/-- Any root `α` of a nonzero polynomial `f` lies in its own root cluster. -/
theorem self_mem_rootCluster {f : K[X]} (hf : f ≠ 0) {α : L} (hα : aeval α f = 0) :
    α ∈ rootCluster K f α :=
  ⟨(mem_rootSet_of_ne hf).mpr hα, mem_adjoin_simple_self K α⟩

/-- For an irreducible polynomial `f` and a root `α`, a root `β` lies in the root cluster of `α`
if and only if `K⟮β⟯ = K⟮α⟯`. -/
theorem mem_rootCluster_iff_adjoin_eq {f : K[X]} (hf : Irreducible f) {α β : L}
    (hα : α ∈ f.rootSet L) :
    β ∈ rootCluster K f α ↔ β ∈ f.rootSet L ∧ K⟮β⟯ = K⟮α⟯ := by
  refine ⟨fun h ↦ ?_, fun ⟨hβ, hadj⟩ ↦
    (mem_rootCluster_iff K).mpr ⟨hβ, hadj ▸ mem_adjoin_simple_self K β⟩⟩
  rcases (mem_rootCluster_iff K).mp h with ⟨hβ, hβmem⟩
  refine ⟨hβ, ?_⟩
  have hα_int : IsIntegral K α :=
    isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, (mem_rootSet.mp hα).2⟩
  have hβ_int : IsIntegral K β :=
    isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, (mem_rootSet.mp hβ).2⟩
  have hmp : minpoly K β = minpoly K α := by
    rw [← minpoly.eq_of_irreducible hf (mem_rootSet.mp hβ).2,
      ← minpoly.eq_of_irreducible hf (mem_rootSet.mp hα).2]
  have hle : K⟮β⟯ ≤ K⟮α⟯ := adjoin_simple_le_iff.mpr hβmem
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα_int
  refine eq_of_le_of_finrank_le hle ?_
  rw [adjoin.finrank hα_int, adjoin.finrank hβ_int, hmp]

/-- The root cluster size of `f` at `α`, defined as the cardinality of `rootCluster K f α`. -/
@[nolint defsWithUnderscore]
def rootClusterSize (f : K[X]) (α : L) : ℕ :=
  (rootCluster K f α).ncard

/-- Definitional characterization of `rootClusterSize`. -/
theorem rootClusterSize_def (f : K[X]) (α : L) :
    rootClusterSize K f α = (rootCluster K f α).ncard := by
  rw [rootClusterSize]

/-- The root cluster size at any root of a nonzero polynomial is at least `1`. -/
theorem one_le_rootClusterSize {f : K[X]} (hf : f ≠ 0) {α : L} (hα : aeval α f = 0) :
    1 ≤ rootClusterSize K f α := by
  rw [rootClusterSize_def]
  exact (Set.ncard_pos (rootCluster_finite K f α)).mpr ⟨α, self_mem_rootCluster K hf hα⟩

/-- The root cluster size of `f` at any element is at most `f.natDegree`. -/
theorem rootClusterSize_le_natDegree (f : K[X]) (α : L) :
    rootClusterSize K f α ≤ f.natDegree := by
  rw [rootClusterSize_def]
  calc (rootCluster K f α).ncard
      ≤ (f.rootSet L).ncard :=
        Set.ncard_le_ncard (fun _ h ↦ ((mem_rootCluster_iff K).mp h).1) (f.rootSet_finite L)
    _ ≤ f.natDegree := Polynomial.ncard_rootSet_le f L

/-- Any `K`-algebra homomorphism maps the root cluster of `α` onto the root cluster of `φ α`. -/
theorem rootCluster_image_algHom {L' : Type*} [Field L'] [Algebra K L']
    (φ : L →ₐ[K] L') (f : K[X]) (α : L) :
    φ '' rootCluster K f α = rootCluster K f (φ α) := by
  have himg : (K⟮α⟯).map φ = K⟮φ α⟯ := by
    rw [adjoin_map, Set.image_singleton]
  ext β
  simp only [Set.mem_image, mem_rootCluster_iff]
  constructor
  · rintro ⟨γ, ⟨hγ1, hγ2⟩, rfl⟩
    refine ⟨rootSet_mapsTo φ hγ1, ?_⟩
    rw [← himg]
    exact ⟨γ, hγ2, rfl⟩
  · rintro ⟨hβ1, hβ2⟩
    rw [← himg] at hβ2
    obtain ⟨γ, hγ2, rfl⟩ := hβ2
    obtain ⟨hfne, hroot⟩ := mem_rootSet.mp hβ1
    refine ⟨γ, ⟨(mem_rootSet_of_ne hfne).mpr ?_, hγ2⟩, rfl⟩
    apply φ.injective
    have hφ : φ (aeval γ f) = aeval (φ γ) f := (aeval_algHom_apply φ γ f).symm
    change φ (aeval γ f) = φ 0
    rw [hφ, map_zero]
    exact hroot

/-- Any `K`-algebra homomorphism preserves `rootClusterSize`. -/
theorem rootClusterSize_algHom {L' : Type*} [Field L'] [Algebra K L']
    (φ : L →ₐ[K] L') (f : K[X]) (α : L) :
    rootClusterSize K f (φ α) = rootClusterSize K f α := by
  rw [rootClusterSize_def, rootClusterSize_def, ← rootCluster_image_algHom K φ f α]
  exact Set.ncard_image_of_injective _ φ.injective

/-- Any `K`-algebra equivalence preserves `rootClusterSize`. -/
theorem rootClusterSize_algEquiv {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') (f : K[X]) (α : L) :
    rootClusterSize K f (e α) = rootClusterSize K f α :=
  rootClusterSize_algHom K e.toAlgHom f α

end

variable (K : Type*) [Field K]

/-- The polynomial-level cluster size of `f : K[X]`, defined as the supremum of
`rootClusterSize K f α` over all roots `α` of `f` in `f.SplittingField`. -/
@[nolint defsWithUnderscore]
def polyClusterSize (f : K[X]) : ℕ :=
  sSup (rootClusterSize K f '' (f.rootSet f.SplittingField : Set f.SplittingField))

/-- Definitional characterization of `polyClusterSize`. -/
theorem polyClusterSize_def (f : K[X]) :
    polyClusterSize K f =
      sSup (rootClusterSize K f '' (f.rootSet f.SplittingField : Set f.SplittingField)) := by
  rw [polyClusterSize]

/-- The number of distinct simple extensions `K⟮α⟯` generated by roots `α` of `f` in `L`. -/
@[nolint defsWithUnderscore]
def numDistinctRootFields (L : Type*) [Field L] [Algebra K L] (f : K[X]) : ℕ :=
  (Set.range fun α : f.rootSet L ↦ K⟮(α : L)⟯).ncard

/-- Definitional characterization of `numDistinctRootFields`. -/
theorem numDistinctRootFields_def (L : Type*) [Field L] [Algebra K L] (f : K[X]) :
    numDistinctRootFields K L f = (Set.range fun α : f.rootSet L ↦ K⟮(α : L)⟯).ncard := by
  rw [numDistinctRootFields]

/-- The polynomial-level count of distinct root fields `s_K(f)`, evaluated in `f.SplittingField`. -/
@[nolint defsWithUnderscore]
def polyNumDistinctRootFields (f : K[X]) : ℕ :=
  numDistinctRootFields K f.SplittingField f

/-- Definitional characterization of `polyNumDistinctRootFields`. -/
theorem polyNumDistinctRootFields_def (f : K[X]) :
    polyNumDistinctRootFields K f = numDistinctRootFields K f.SplittingField f := by
  rw [polyNumDistinctRootFields]

end Definitions

section ExampleOne

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For a primitive element `α` of an extension `L / K` (`K⟮α⟯ = ⊤`), the root cluster of
`minpoly K α` at `α` is the entire root set of `minpoly K α` in `L`. -/
theorem rootCluster_minpoly_eq_rootSet_of_primitive
    {α : L} (hprim : K⟮α⟯ = ⊤) :
    rootCluster K (minpoly K α) α = (minpoly K α).rootSet L := by
  ext β
  simp [hprim]

/-- For a primitive element `α` of a finite Galois extension `L / K`, the root cluster size of
`minpoly K α` at `α` equals `(minpoly K α).natDegree`. -/
theorem rootClusterSize_eq_natDegree_of_isGalois [IsGalois K L]
    {α : L} (hprim : K⟮α⟯ = ⊤) :
    rootClusterSize K (minpoly K α) α = (minpoly K α).natDegree := by
  have hsep : (minpoly K α).Separable := Algebra.IsSeparable.isSeparable K α
  have hspl : ((minpoly K α).map (algebraMap K L)).Splits := IsGalois.splits K α
  rw [rootClusterSize_def, rootCluster_minpoly_eq_rootSet_of_primitive hprim,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree hsep hspl]

end ExampleOne

section PerlisTheorem

variable {K : Type*} [Field K]

private theorem rootClusterSize_eq_of_mem_rootSet_of_normal {M : Type*} [Field M] [Algebra K M]
    [Normal K M] {f : K[X]} (hf : Irreducible f) {α α' : M}
    (hα : α ∈ f.rootSet M) (hα' : α' ∈ f.rootSet M) :
    rootClusterSize K f α = rootClusterSize K f α' := by
  have horb := TauCeti.coe_rootSet_eq_orbit_of_irreducible hf hα
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp ((Set.ext_iff.mp horb α').mp hα')
  rw [← hσ]
  exact (rootClusterSize_algEquiv K σ f α).symm

/-- Root cluster size of an irreducible polynomial splitting in `L` is independent of the choice
of root in `L`. -/
theorem rootClusterSize_eq_of_mem_rootSet {L : Type*} [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) (hspl : (f.map (algebraMap K L)).Splits)
    {α α' : L} (hα : α ∈ f.rootSet L) (hα' : α' ∈ f.rootSet L) :
    rootClusterSize K f α = rootClusterSize K f α' := by
  let Kf := IntermediateField.adjoin K (f.rootSet L)
  have : IsSplittingField K Kf f := IntermediateField.adjoin_rootSet_isSplittingField hspl
  let e : Kf ≃ₐ[K] f.SplittingField := IsSplittingField.algEquiv Kf f
  let α₁ : Kf := ⟨α, subset_adjoin K (f.rootSet L) hα⟩
  let α₁' : Kf := ⟨α', subset_adjoin K (f.rootSet L) hα'⟩
  have hα₁ : α₁ ∈ f.rootSet Kf := by
    rw [mem_rootSet_of_ne hf.ne_zero]
    apply Kf.val.injective
    change Kf.val (aeval α₁ f) = Kf.val 0
    rw [← aeval_algHom_apply Kf.val α₁ f, map_zero]
    exact (mem_rootSet.mp hα).2
  have hα₁' : α₁' ∈ f.rootSet Kf := by
    rw [mem_rootSet_of_ne hf.ne_zero]
    apply Kf.val.injective
    change Kf.val (aeval α₁' f) = Kf.val 0
    rw [← aeval_algHom_apply Kf.val α₁' f, map_zero]
    exact (mem_rootSet.mp hα').2
  have h1 : rootClusterSize K f α = rootClusterSize K f α₁ :=
    rootClusterSize_algHom K Kf.val f α₁
  have h2 : rootClusterSize K f α' = rootClusterSize K f α₁' :=
    rootClusterSize_algHom K Kf.val f α₁'
  rw [h1, h2, ← rootClusterSize_algEquiv K e f α₁, ← rootClusterSize_algEquiv K e f α₁']
  exact rootClusterSize_eq_of_mem_rootSet_of_normal hf
    (rootSet_mapsTo e.toAlgHom hα₁) (rootSet_mapsTo e.toAlgHom hα₁')

/-- If an irreducible polynomial `f` splits in `L` and `α` is any root of `f` in `L`, then
`rootClusterSize K f α` equals `polyClusterSize K f`. -/
theorem rootClusterSize_eq_polyClusterSize_of_splits {L : Type*} [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) (hspl : (f.map (algebraMap K L)).Splits)
    {α : L} (hα : α ∈ f.rootSet L) :
    rootClusterSize K f α = polyClusterSize K f := by
  let Kf := IntermediateField.adjoin K (f.rootSet L)
  have : IsSplittingField K Kf f := IntermediateField.adjoin_rootSet_isSplittingField hspl
  let e : Kf ≃ₐ[K] f.SplittingField := IsSplittingField.algEquiv Kf f
  let α₁ : Kf := ⟨α, subset_adjoin K (f.rootSet L) hα⟩
  have hα₁ : α₁ ∈ f.rootSet Kf := by
    rw [mem_rootSet_of_ne hf.ne_zero]
    apply Kf.val.injective
    change Kf.val (aeval α₁ f) = Kf.val 0
    rw [← aeval_algHom_apply Kf.val α₁ f, map_zero]
    exact (mem_rootSet.mp hα).2
  let β : f.SplittingField := e α₁
  have hβ : β ∈ f.rootSet f.SplittingField := rootSet_mapsTo e.toAlgHom hα₁
  have h1 : rootClusterSize K f α = rootClusterSize K f α₁ :=
    rootClusterSize_algHom K Kf.val f α₁
  have hcluster : rootClusterSize K f α = rootClusterSize K f β :=
    h1.trans (rootClusterSize_algEquiv K e f α₁).symm
  have himg : rootClusterSize K f '' (f.rootSet f.SplittingField : Set f.SplittingField) =
      {rootClusterSize K f β} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact rootClusterSize_eq_of_mem_rootSet_of_normal hf hγ hβ
    · rintro rfl
      exact ⟨β, hβ, rfl⟩
  rw [polyClusterSize_def, himg, csSup_singleton, hcluster]

/-- For a primitive element `α` of a finite Galois extension `L / K`, `polyClusterSize K
(minpoly K α)` equals `(minpoly K α).natDegree`. -/
theorem polyClusterSize_minpoly_eq_natDegree_of_isGalois {L : Type*} [Field L] [Algebra K L]
    [IsGalois K L] {α : L} (hprim : K⟮α⟯ = ⊤) :
    polyClusterSize K (minpoly K α) = (minpoly K α).natDegree := by
  have hhirr : Irreducible (minpoly K α) := minpoly.irreducible (IsGalois.integral K α)
  have hspl : ((minpoly K α).map (algebraMap K L)).Splits := IsGalois.splits K α
  have hα : α ∈ (minpoly K α).rootSet L :=
    (mem_rootSet_of_ne hhirr.ne_zero).mpr (minpoly.aeval K α)
  rw [← rootClusterSize_eq_polyClusterSize_of_splits hhirr hspl hα,
    rootClusterSize_eq_natDegree_of_isGalois hprim]

private theorem numDistinctRootFields_eq_of_algHom_of_splits {A B : Type*}
    [Field A] [Field B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) {f : K[X]} (hspl : (f.map (algebraMap K A)).Splits) :
    numDistinctRootFields K B f = numDistinctRootFields K A f := by
  have himg_roots : φ '' f.rootSet A = f.rootSet B := hspl.image_rootSet φ
  have hmap_inj : Function.Injective (IntermediateField.map φ) := by
    intro M N hMN
    ext x
    have hx : φ x ∈ M.map φ ↔ φ x ∈ N.map φ := by
      rw [hMN]
    exact ⟨fun hxM ↦ by
      have hxN : φ x ∈ N.map φ := hx.mp ⟨x, hxM, rfl⟩
      rw [IntermediateField.mem_map] at hxN
      obtain ⟨y, hyN, hy⟩ := hxN
      exact φ.injective hy ▸ hyN, fun hxN ↦ by
      have hxM : φ x ∈ M.map φ := hx.mpr ⟨x, hxN, rfl⟩
      rw [IntermediateField.mem_map] at hxM
      obtain ⟨y, hyM, hy⟩ := hxM
      exact φ.injective hy ▸ hyM⟩
  have hrange : Set.range (fun β : f.rootSet B ↦ K⟮(β : B)⟯) =
      IntermediateField.map φ '' Set.range (fun α : f.rootSet A ↦ K⟮(α : A)⟯) := by
    ext F
    simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      rw [← himg_roots] at hβ
      obtain ⟨α, hα, rfl⟩ := hβ
      refine ⟨K⟮α⟯, ⟨α, hα, rfl⟩, ?_⟩
      rw [adjoin_map, Set.image_singleton]
    · rintro ⟨M, ⟨α, hα, rfl⟩, rfl⟩
      have hφα : φ α ∈ f.rootSet B := himg_roots ▸ ⟨α, hα, rfl⟩
      refine ⟨φ α, hφα, ?_⟩
      rw [adjoin_map, Set.image_singleton]
  rw [numDistinctRootFields_def K B f, numDistinctRootFields_def K A f, hrange,
    Set.ncard_image_of_injective _ hmap_inj]

/-- If `f` splits in `L`, then `numDistinctRootFields K L f` equals
`polyNumDistinctRootFields K f`. -/
theorem numDistinctRootFields_eq_polyNumDistinctRootFields_of_splits {L : Type*}
    [Field L] [Algebra K L] {f : K[X]} (hspl : (f.map (algebraMap K L)).Splits) :
    numDistinctRootFields K L f = polyNumDistinctRootFields K f := by
  let Kf := IntermediateField.adjoin K (f.rootSet L)
  have : IsSplittingField K Kf f := IntermediateField.adjoin_rootSet_isSplittingField hspl
  let e : Kf ≃ₐ[K] f.SplittingField := IsSplittingField.algEquiv Kf f
  have hsplKf : (f.map (algebraMap K Kf)).Splits := IsSplittingField.splits Kf f
  have h1 : numDistinctRootFields K L f = numDistinctRootFields K Kf f :=
    numDistinctRootFields_eq_of_algHom_of_splits Kf.val hsplKf
  have h2 : numDistinctRootFields K f.SplittingField f = numDistinctRootFields K Kf f :=
    numDistinctRootFields_eq_of_algHom_of_splits e.toAlgHom hsplKf
  rw [polyNumDistinctRootFields_def, h2, h1]

/-- Degree factorization for an irreducible separable polynomial splitting in `L`:
`r_K(f) * s_K(f) = deg f`. -/
theorem rootClusterSize_mul_numDistinctRootFields_of_separable {L : Type*}
    [Field L] [Algebra K L] {f : K[X]} (hf : Irreducible f) (hsep : f.Separable)
    (hspl : (f.map (algebraMap K L)).Splits) {α : L} (hα : α ∈ f.rootSet L) :
    rootClusterSize K f α * numDistinctRootFields K L f = f.natDegree := by
  classical
  let R : Finset L := (f.rootSet_finite L).toFinset
  let φ : L → IntermediateField K L := fun β ↦ K⟮β⟯
  let t : Finset (IntermediateField K L) := R.image φ
  have hmaps : (R : Set L).MapsTo φ t := fun _ hx ↦ Finset.mem_image_of_mem φ hx
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ F ∈ t, (R.filter fun β ↦ φ β = F).card = rootClusterSize K f α := by
    intro F hF
    obtain ⟨β₀, hβ₀R, rfl⟩ := Finset.mem_image.mp hF
    have hβ₀ : β₀ ∈ f.rootSet L := (f.rootSet_finite L).mem_toFinset.mp hβ₀R
    have hset : ((R.filter fun β ↦ φ β = K⟮β₀⟯ : Finset L) : Set L) = rootCluster K f β₀ := by
      ext β
      rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_rootCluster_iff_adjoin_eq K hf hβ₀]
      simp [R, φ]
    rw [← Set.ncard_coe_finset, hset, ← rootClusterSize_def]
    exact rootClusterSize_eq_of_mem_rootSet hf hspl hβ₀ hα
  have hsum : ∑ F ∈ t, (R.filter fun β ↦ φ β = F).card = t.card * rootClusterSize K f α := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have ht : (t : Set (IntermediateField K L)) = Set.range fun β : f.rootSet L ↦ K⟮(β : L)⟯ := by
    ext F
    simp [t, R, φ]
  have hncard_t : numDistinctRootFields K L f = t.card := by
    rw [numDistinctRootFields_def, ← ht, Set.ncard_coe_finset]
  have hcard_R : R.card = f.natDegree := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hsep hspl]
  rw [hcard_R, hsum, mul_comm] at hpart
  rw [hncard_t]
  exact hpart.symm

/-- Over a perfect field, for any irreducible polynomial `f` splitting in `L` and root `α`,
`rootClusterSize K f α * numDistinctRootFields K L f = f.natDegree`. -/
theorem rootClusterSize_mul_numDistinctRootFields [PerfectField K] {L : Type*}
    [Field L] [Algebra K L] {f : K[X]} (hf : Irreducible f)
    (hspl : (f.map (algebraMap K L)).Splits) {α : L} (hα : α ∈ f.rootSet L) :
    rootClusterSize K f α * numDistinctRootFields K L f = f.natDegree :=
  rootClusterSize_mul_numDistinctRootFields_of_separable hf
    (PerfectField.separable_of_irreducible hf) hspl hα

/-- Polynomial-level degree factorization for an irreducible separable polynomial:
`polyClusterSize K f * polyNumDistinctRootFields K f = f.natDegree`. -/
theorem polyClusterSize_mul_polyNumDistinctRootFields_of_separable {f : K[X]}
    (hf : Irreducible f) (hsep : f.Separable) :
    polyClusterSize K f * polyNumDistinctRootFields K f = f.natDegree := by
  have hspl : (f.map (algebraMap K f.SplittingField)).Splits := SplittingField.splits f
  have hpos : 0 < Fintype.card (f.rootSet f.SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hspl]
    exact hf.natDegree_pos
  obtain ⟨⟨α, hα⟩⟩ := Fintype.card_pos_iff.mp hpos
  rw [← rootClusterSize_eq_polyClusterSize_of_splits hf hspl hα, polyNumDistinctRootFields_def]
  exact rootClusterSize_mul_numDistinctRootFields_of_separable hf hsep hspl hα

/-- Over a perfect field, for any irreducible polynomial `f`,
`polyClusterSize K f * polyNumDistinctRootFields K f = f.natDegree`. -/
theorem polyClusterSize_mul_polyNumDistinctRootFields [PerfectField K] {f : K[X]}
    (hf : Irreducible f) :
    polyClusterSize K f * polyNumDistinctRootFields K f = f.natDegree :=
  polyClusterSize_mul_polyNumDistinctRootFields_of_separable hf
    (PerfectField.separable_of_irreducible hf)

/-- For an irreducible separable polynomial splitting in `L`, the root cluster size divides
`f.natDegree`. -/
theorem rootClusterSize_dvd_natDegree_of_separable {L : Type*} [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) (hsep : f.Separable)
    (hspl : (f.map (algebraMap K L)).Splits) {α : L} (hα : α ∈ f.rootSet L) :
    rootClusterSize K f α ∣ f.natDegree :=
  ⟨numDistinctRootFields K L f,
    (rootClusterSize_mul_numDistinctRootFields_of_separable hf hsep hspl hα).symm⟩

/-- Over a perfect field, for any irreducible polynomial `f` splitting in `L` and root `α`,
`rootClusterSize K f α` divides `f.natDegree`. -/
theorem rootClusterSize_dvd_natDegree [PerfectField K] {L : Type*} [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) (hspl : (f.map (algebraMap K L)).Splits)
    {α : L} (hα : α ∈ f.rootSet L) :
    rootClusterSize K f α ∣ f.natDegree :=
  rootClusterSize_dvd_natDegree_of_separable hf (PerfectField.separable_of_irreducible hf) hspl hα

/-- Polynomial-level divisibility for an irreducible separable polynomial:
`polyClusterSize K f ∣ f.natDegree`. -/
theorem polyClusterSize_dvd_natDegree_of_separable {f : K[X]} (hf : Irreducible f)
    (hsep : f.Separable) : polyClusterSize K f ∣ f.natDegree :=
  ⟨polyNumDistinctRootFields K f,
    (polyClusterSize_mul_polyNumDistinctRootFields_of_separable hf hsep).symm⟩

/-- Over a perfect field, for any irreducible polynomial `f`, `polyClusterSize K f` divides
`f.natDegree`. -/
theorem polyClusterSize_dvd_natDegree [PerfectField K] {f : K[X]} (hf : Irreducible f) :
    polyClusterSize K f ∣ f.natDegree :=
  polyClusterSize_dvd_natDegree_of_separable hf (PerfectField.separable_of_irreducible hf)

private theorem mem_normalizer_iff_conj_inv_mem_of_finite {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (H : Set G) ↔ ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
  constructor
  · intro hg h hh
    exact (Subgroup.mem_normalizer_iff''.mp hg h).mp hh
  · intro hconj
    rw [Subgroup.mem_normalizer_iff'']
    intro h
    refine ⟨fun hh ↦ hconj h hh, fun hghg ↦ ?_⟩
    let φ : H → H := fun x ↦ ⟨g⁻¹ * x.1 * g, hconj x.1 x.2⟩
    have hinj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      have hval := congrArg Subtype.val hxy
      dsimp only [φ] at hval
      exact mul_left_cancel (mul_right_cancel hval)
    have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hinj
    obtain ⟨x, hx⟩ := hsurj ⟨g⁻¹ * h * g, hghg⟩
    have hval := congrArg Subtype.val hx
    dsimp only [φ] at hval
    have hxeq : x.1 = h := mul_left_cancel (mul_right_cancel hval)
    exact hxeq ▸ x.2

/-- In a finite Galois extension `L / K`, the root cluster size of an irreducible polynomial `f`
at a root `α ∈ L` equals the index of `H = K⟮α⟯.fixingSubgroup` in its normalizer `N_G(H)`. -/
theorem rootClusterSize_eq_relIndex_normalizer {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {f : K[X]} (hf : Irreducible f)
    {α : L} (hα : α ∈ f.rootSet L) :
    rootClusterSize K f α =
      K⟮α⟯.fixingSubgroup.relIndex (Subgroup.normalizer (K⟮α⟯.fixingSubgroup : Set Gal(L/K))) := by
  let H : Subgroup Gal(L/K) := K⟮α⟯.fixingSubgroup
  have : Finite Gal(L/K) :=
    Nat.finite_of_card_ne_zero (IsGalois.card_aut_eq_finrank K L ▸ Module.finrank_pos.ne')
  have hstab : MulAction.stabilizer Gal(L/K) α = H :=
    (IntermediateField.fixingSubgroup_adjoin_simple α).symm
  let eRoot := TauCeti.rootSetEquivQuotientStabilizer hf hα
  have hmem_iff : ∀ σ : Gal(L/K), σ α ∈ K⟮α⟯ ↔ σ ∈ Subgroup.normalizer (H : Set Gal(L/K)) := by
    intro σ
    have hfix : K⟮α⟯ = IntermediateField.fixedField H :=
      (IsGalois.fixedField_fixingSubgroup K⟮α⟯).symm
    rw [hfix, IntermediateField.mem_fixedField_iff, mem_normalizer_iff_conj_inv_mem_of_finite]
    refine forall₂_congr fun h hh ↦ ?_
    rw [← hstab, MulAction.mem_stabilizer_iff]
    change h (σ α) = σ α ↔ (σ⁻¹ * h * σ) α = α
    simp only [AlgEquiv.mul_apply]
    exact ⟨fun eq ↦ by
      have heq := congrArg (σ⁻¹ : Gal(L/K)) eq
      simpa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] using heq, fun eq ↦ by
      have heq := congrArg σ eq
      simpa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using heq⟩
  let NH := Subgroup.normalizer (H : Set Gal(L/K))
  let qMap : NH ⧸ H.subgroupOf NH → f.rootSet L :=
    Quotient.lift
      (fun g : NH ↦ eRoot.symm ((g.1 : Gal(L/K)) : Gal(L/K) ⧸ MulAction.stabilizer Gal(L/K) α))
      (fun g₁ g₂ hr ↦ by
        have hrel : (g₁⁻¹ * g₂ : NH) ∈ H.subgroupOf NH := (QuotientGroup.leftRel_apply).mp hr
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv, ← hstab] at hrel
        exact congrArg eRoot.symm (QuotientGroup.eq.mpr hrel))
  have hqMap_inj : Function.Injective qMap := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H g₁ =>
      induction y using QuotientGroup.induction_on with
      | H g₂ =>
        apply QuotientGroup.eq.mpr
        change (g₁⁻¹ * g₂ : NH).1 ∈ H
        rw [Subgroup.coe_mul, InvMemClass.coe_inv, ← hstab]
        exact QuotientGroup.eq.mp (eRoot.symm.injective hxy)
  have hqMap_range : Set.range (fun x ↦ ((qMap x : f.rootSet L) : L)) = rootCluster K f α := by
    ext β
    rw [mem_rootCluster_iff]
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with
      | H g =>
        refine ⟨(qMap (g : NH ⧸ H.subgroupOf NH)).2, ?_⟩
        change ((eRoot.symm (g.1 : Gal(L/K) ⧸ MulAction.stabilizer Gal(L/K) α) :
          f.rootSet L) : L) ∈ K⟮α⟯
        rw [TauCeti.coe_rootSetEquivQuotientStabilizer_symm_apply_mk hf hα g.1,
          AlgEquiv.smul_def]
        exact (hmem_iff g.1).mpr g.2
    · rintro ⟨hβ1, hβ2⟩
      have horb := TauCeti.coe_rootSet_eq_orbit_of_irreducible hf hα
      obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp ((Set.ext_iff.mp horb β).mp hβ1)
      have hσ_mem : σ ∈ NH := (hmem_iff σ).mp (by
        have hσα : σ α = β := hσ
        rw [hσα]
        exact hβ2)
      refine ⟨(⟨σ, hσ_mem⟩ : NH), ?_⟩
      change ((eRoot.symm (σ : Gal(L/K) ⧸ MulAction.stabilizer Gal(L/K) α) :
        f.rootSet L) : L) = β
      rw [TauCeti.coe_rootSetEquivQuotientStabilizer_symm_apply_mk hf hα σ, AlgEquiv.smul_def]
      exact hσ
  have hinj_full : Function.Injective (fun x ↦ ((qMap x : f.rootSet L) : L)) :=
    Subtype.coe_injective.comp hqMap_inj
  rw [rootClusterSize_def, ← hqMap_range, Set.ncard_range_of_injective hinj_full]
  change Nat.card (NH ⧸ H.subgroupOf NH) = Subgroup.relIndex H NH
  rw [Subgroup.relIndex, Subgroup.index_eq_card]

/-- For an irreducible separable polynomial `f` and a root `α` in `f.SplittingField`,
`polyClusterSize K f` equals the index of `K⟮α⟯.fixingSubgroup` in its normalizer. -/
theorem polyClusterSize_eq_relIndex_normalizer {f : K[X]} (hf : Irreducible f)
    (hsep : f.Separable) {α : f.SplittingField} (hα : α ∈ f.rootSet f.SplittingField) :
    polyClusterSize K f =
      K⟮α⟯.fixingSubgroup.relIndex
        (Subgroup.normalizer (K⟮α⟯.fixingSubgroup : Set Gal(f.SplittingField/K))) := by
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hsep
  rw [← rootClusterSize_eq_polyClusterSize_of_splits hf (SplittingField.splits f) hα]
  exact rootClusterSize_eq_relIndex_normalizer hf hα

/-- Over a perfect field, for any irreducible polynomial `f` and a root `α` in `f.SplittingField`,
`polyClusterSize K f` equals the index of `K⟮α⟯.fixingSubgroup` in its normalizer. -/
theorem polyClusterSize_eq_relIndex_normalizer_of_perfectField [PerfectField K]
    {f : K[X]} (hf : Irreducible f) {α : f.SplittingField} (hα : α ∈ f.rootSet f.SplittingField) :
    polyClusterSize K f =
      K⟮α⟯.fixingSubgroup.relIndex
        (Subgroup.normalizer (K⟮α⟯.fixingSubgroup : Set Gal(f.SplittingField/K))) :=
  polyClusterSize_eq_relIndex_normalizer hf (PerfectField.separable_of_irreducible hf) hα

end PerlisTheorem

section CorollaryOne

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem aeval_mem_adjoin_simple (x : L) (p : K[X]) : aeval x p ∈ K⟮x⟯ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact K⟮x⟯.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact K⟮x⟯.mul_mem (K⟮x⟯.algebraMap_mem a) (pow_mem (mem_adjoin_simple_self K x) n)

/-- Two separable elements generating the same simple intermediate field over `K` have minimal
polynomials with the same polynomial cluster size. -/
theorem polyClusterSize_minpoly_eq_of_adjoin_eq {α β : L} (hα : IsSeparable K α)
    (hβ : IsSeparable K β) (hadj : K⟮α⟯ = K⟮β⟯) :
    polyClusterSize K (minpoly K α) = polyClusterSize K (minpoly K β) := by
  let E := (minpoly K α).SplittingField
  have : IsGalois K E := IsGalois.of_separable_splitting_field hα
  have hirrα : Irreducible (minpoly K α) := minpoly.irreducible hα.isIntegral
  have hirrβ : Irreducible (minpoly K β) := minpoly.irreducible hβ.isIntegral
  have hpos : 0 < Fintype.card ((minpoly K α).rootSet E) := by
    rw [Polynomial.card_rootSet_eq_natDegree hα (SplittingField.splits (minpoly K α))]
    exact hirrα.natDegree_pos
  obtain ⟨⟨r, hr⟩⟩ := Fintype.card_pos_iff.mp hpos
  let ι₀ : AdjoinRoot (minpoly K α) →ₐ[K] E :=
    AdjoinRoot.liftAlgHom (minpoly K α) (Algebra.ofId K E) r (by
      simpa [Polynomial.aeval_def] using (mem_rootSet.mp hr).2)
  let ι : K⟮α⟯ →ₐ[K] E := ι₀.comp (adjoinRootEquivAdjoin K hα.isIntegral).symm.toAlgHom
  let α₀ : K⟮α⟯ := AdjoinSimple.gen K α
  let β₀ : K⟮α⟯ := ⟨β, hadj ▸ mem_adjoin_simple_self K β⟩
  let α' : E := ι α₀
  let β' : E := ι β₀
  have hminα : minpoly K α' = minpoly K α := by
    rw [minpoly.algHom_eq ι ι.injective α₀, minpoly_gen]
  have hminβ : minpoly K β' = minpoly K β := by
    rw [minpoly.algHom_eq ι ι.injective β₀]
    exact (minpoly.algHom_eq K⟮α⟯.val K⟮α⟯.val.injective β₀).symm
  have hβ'in : β' ∈ K⟮α'⟯ := by
    have hmem : β ∈ K⟮α⟯ := hadj ▸ mem_adjoin_simple_self K β
    obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff K β).mp hmem
    have hp1 : K⟮α⟯.val (aeval α₀ p) = aeval α p := by
      rw [← aeval_algHom_apply K⟮α⟯.val α₀ p]
      rfl
    have hq1 : K⟮α⟯.val (aeval α₀ q) = aeval α q := by
      rw [← aeval_algHom_apply K⟮α⟯.val α₀ q]
      rfl
    have hKα : β₀ = aeval α₀ p / aeval α₀ q := by
      apply K⟮α⟯.val.injective
      change β = K⟮α⟯.val (aeval α₀ p / aeval α₀ q)
      rw [map_div₀, hp1, hq1]
      exact hpq
    change ι β₀ ∈ K⟮α'⟯
    rw [hKα, map_div₀, ← aeval_algHom_apply ι α₀ p, ← aeval_algHom_apply ι α₀ q]
    exact div_mem (aeval_mem_adjoin_simple α' p) (aeval_mem_adjoin_simple α' q)
  have hα'in : α' ∈ K⟮β'⟯ := by
    have hmem : α ∈ K⟮β⟯ := hadj ▸ mem_adjoin_simple_self K α
    obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff K α).mp hmem
    have hp1 : K⟮α⟯.val (aeval β₀ p) = aeval β p := by
      rw [← aeval_algHom_apply K⟮α⟯.val β₀ p]
      rfl
    have hq1 : K⟮α⟯.val (aeval β₀ q) = aeval β q := by
      rw [← aeval_algHom_apply K⟮α⟯.val β₀ q]
      rfl
    have hKα : α₀ = aeval β₀ p / aeval β₀ q := by
      apply K⟮α⟯.val.injective
      change α = K⟮α⟯.val (aeval β₀ p / aeval β₀ q)
      rw [map_div₀, hp1, hq1]
      exact hpq
    change ι α₀ ∈ K⟮β'⟯
    rw [hKα, map_div₀, ← aeval_algHom_apply ι β₀ p, ← aeval_algHom_apply ι β₀ q]
    exact div_mem (aeval_mem_adjoin_simple β' p) (aeval_mem_adjoin_simple β' q)
  have hadj' : K⟮α'⟯ = K⟮β'⟯ :=
    le_antisymm (adjoin_simple_le_iff.mpr hα'in) (adjoin_simple_le_iff.mpr hβ'in)
  have hα'root : α' ∈ (minpoly K α).rootSet E := by
    refine (mem_rootSet_of_ne hirrα.ne_zero).mpr ?_
    simpa only [← hminα] using minpoly.aeval K α'
  have hβ'root : β' ∈ (minpoly K β).rootSet E := by
    refine (mem_rootSet_of_ne hirrβ.ne_zero).mpr ?_
    simpa only [← hminβ] using minpoly.aeval K β'
  have hsplα : ((minpoly K α).map (algebraMap K E)).Splits := by
    have h1 := IsGalois.splits K α'
    simpa only [← hminα] using h1
  have hsplβ : ((minpoly K β).map (algebraMap K E)).Splits := by
    have h1 := IsGalois.splits K β'
    simpa only [← hminβ] using h1
  rw [← rootClusterSize_eq_polyClusterSize_of_splits hirrα hsplα hα'root,
    ← rootClusterSize_eq_polyClusterSize_of_splits hirrβ hsplβ hβ'root,
    rootClusterSize_eq_relIndex_normalizer hirrα hα'root,
    rootClusterSize_eq_relIndex_normalizer hirrβ hβ'root, hadj']

/-- For any separable extension `L / K`, the minimal polynomials of any two primitive
elements have the same polynomial cluster size. -/
theorem polyClusterSize_minpoly_eq_of_primitive
    [Algebra.IsSeparable K L] {α β : L} (hα : K⟮α⟯ = ⊤) (hβ : K⟮β⟯ = ⊤) :
    polyClusterSize K (minpoly K α) = polyClusterSize K (minpoly K β) :=
  polyClusterSize_minpoly_eq_of_adjoin_eq
    (Algebra.IsSeparable.isSeparable K α) (Algebra.IsSeparable.isSeparable K β)
    (hα.trans hβ.symm)

end CorollaryOne

section SectionFour

/-- The extension-level cluster size of a field extension `L / K`, defined as the index of the
fixing subgroup `H` of `L` inside its normalizer in `Gal(N / K)` where `N` is the normal closure
of `L / K` in `AlgebraicClosure L`. -/
@[nolint defsWithUnderscore]
def extensionClusterSize (K L : Type*) [Field K] [Field L] [Algebra K L] : ℕ :=
  let H :=
    (IsScalarTower.toAlgHom K L (normalClosure K L (AlgebraicClosure L))).fieldRange.fixingSubgroup
  H.relIndex (Subgroup.normalizer (H : Set Gal(normalClosure K L (AlgebraicClosure L)/K)))

/-- Definitional characterization of `extensionClusterSize`. -/
theorem extensionClusterSize_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    extensionClusterSize K L =
      let H :=
        (IsScalarTower.toAlgHom K L
          (normalClosure K L (AlgebraicClosure L))).fieldRange.fixingSubgroup
      H.relIndex (Subgroup.normalizer (H : Set Gal(normalClosure K L (AlgebraicClosure L)/K))) := by
  rw [extensionClusterSize]

/-- `K`-isomorphic field extensions have the same `extensionClusterSize`. -/
theorem extensionClusterSize_algEquiv {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') :
    extensionClusterSize K L = extensionClusterSize K L' := by
  let A := AlgebraicClosure L
  let A' := AlgebraicClosure L'
  let Φ₀ : A ≃+* A' := IsAlgClosure.equivOfEquiv A A' e.toRingEquiv
  let Φ : A ≃ₐ[K] A' :=
    { Φ₀ with
      commutes' := fun k ↦ by
        change Φ₀ (algebraMap K A k) = algebraMap K A' k
        rw [IsScalarTower.algebraMap_apply K L A k,
          IsAlgClosure.equivOfEquiv_algebraMap A A' e.toRingEquiv]
        change (algebraMap L' A') (e (algebraMap K L k)) = algebraMap K A' k
        rw [e.commutes, ← IsScalarTower.algebraMap_apply K L' A' k] }
  let N := normalClosure K L A
  let N' := normalClosure K L' A'
  have hN_le : N.map Φ.toAlgHom ≤ N' := by
    rw [IntermediateField.map_le_iff_le_comap, normalClosure_le_iff]
    intro f x hx
    obtain ⟨y, rfl⟩ := hx
    have hf : ((Φ.toAlgHom.comp f).comp e.symm.toAlgHom).fieldRange ≤ N' :=
      AlgHom.fieldRange_le_normalClosure _
    change Φ (f y) ∈ N'
    have heq : Φ (f y) = ((Φ.toAlgHom.comp f).comp e.symm.toAlgHom) (e y) := by
      simp
    rw [heq]
    exact hf ⟨e y, rfl⟩
  have hN'_le : N'.map Φ.symm.toAlgHom ≤ N := by
    rw [IntermediateField.map_le_iff_le_comap, normalClosure_le_iff]
    intro g x hx
    obtain ⟨y, rfl⟩ := hx
    have hg : ((Φ.symm.toAlgHom.comp g).comp e.toAlgHom).fieldRange ≤ N :=
      AlgHom.fieldRange_le_normalClosure _
    change Φ.symm (g y) ∈ N
    have heq : Φ.symm (g y) = ((Φ.symm.toAlgHom.comp g).comp e.toAlgHom) (e.symm y) := by
      simp
    rw [heq]
    exact hg ⟨e.symm y, rfl⟩
  have hN_eq : N.map Φ.toAlgHom = N' := by
    refine le_antisymm hN_le ?_
    intro x hx
    exact ⟨Φ.symm x, hN'_le ⟨x, hx, rfl⟩, Φ.apply_symm_apply x⟩
  let Ψ : N ≃ₐ[K] N' :=
    AlgEquiv.ofBijective
      ((Φ.toAlgHom.comp N.val).codRestrict N'.toSubalgebra fun x ↦ hN_eq ▸ ⟨x.1, x.2, rfl⟩)
      ⟨fun x y hxy ↦ Subtype.ext (Φ.injective (congrArg Subtype.val hxy)), fun x ↦ by
        have hx' : x.1 ∈ N.map Φ.toAlgHom := by
          rw [hN_eq]
          exact x.2
        obtain ⟨y, hy, hyx⟩ := hx'
        exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩⟩
  let ι : L →ₐ[K] N := IsScalarTower.toAlgHom K L N
  let ι' : L' →ₐ[K] N' := IsScalarTower.toAlgHom K L' N'
  have hcomm : ∀ x : L, Ψ (ι x) = ι' (e x) := fun x ↦ by
    apply N'.val.injective
    exact IsAlgClosure.equivOfEquiv_algebraMap A A' e.toRingEquiv x
  let H : Subgroup Gal(N/K) := ι.fieldRange.fixingSubgroup
  let H' : Subgroup Gal(N'/K) := ι'.fieldRange.fixingSubgroup
  let G_equiv : Gal(N/K) ≃* Gal(N'/K) := Ψ.autCongr
  have hH_map : H.map G_equiv.toMonoidHom = H' := by
    ext σ'
    rw [Subgroup.mem_map_equiv]
    simp only [H, H', IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h _ hx'
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hx'
      have h1 := h (ι (e.symm x)) ⟨e.symm x, rfl⟩
      have h2 := congrArg Ψ h1
      simpa [G_equiv, AlgEquiv.autCongr_apply, hcomm] using h2
    · intro h _ hx
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hx
      have h1 := h (ι' (e x)) ⟨e x, rfl⟩
      have h2 := congrArg Ψ.symm h1
      change Ψ.symm ((σ' : N' ≃ₐ[K] N') (ι' (e x))) = Ψ.symm (ι' (e x)) at h2
      rw [← hcomm x, Ψ.symm_apply_apply] at h2
      simpa [G_equiv, AlgEquiv.autCongr_apply] using h2
  have hnorm_map :
      (Subgroup.normalizer (H : Set Gal(N/K))).map G_equiv.toMonoidHom =
        Subgroup.normalizer (H' : Set Gal(N'/K)) := by
    ext σ'
    rw [Subgroup.mem_map_equiv, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
    constructor
    · intro h τ'
      have := h (G_equiv.symm τ')
      rw [← hH_map, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
      simpa [map_mul, map_inv] using this
    · intro h τ
      have := h (G_equiv τ)
      rw [← hH_map, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv] at this
      simpa [map_mul, map_inv] using this
  rw [extensionClusterSize_def, extensionClusterSize_def]
  change H.relIndex (Subgroup.normalizer (H : Set Gal(N/K))) =
    H'.relIndex (Subgroup.normalizer (H' : Set Gal(N'/K)))
  have hcomap : H' = H.comap G_equiv.symm.toMonoidHom := by
    ext σ'
    rw [← hH_map, Subgroup.mem_map_equiv, Subgroup.mem_comap]
    rfl
  have hmap_norm :
      Subgroup.map G_equiv.symm.toMonoidHom (Subgroup.normalizer (H' : Set Gal(N'/K))) =
        Subgroup.normalizer (H : Set Gal(N/K)) := by
    rw [← hnorm_map, Subgroup.map_map]
    ext σ
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulEquiv.symm_apply_apply, exists_eq_right]
  rw [← hmap_norm]
  nth_rw 2 [hcomap]
  rw [Subgroup.relIndex_comap]

/-- For a finite separable extension `L / K` with primitive element `α`, `extensionClusterSize K L`
equals `polyClusterSize K (minpoly K α)`. -/
theorem extensionClusterSize_eq_polyClusterSize_minpoly {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] {α : L} (hα : K⟮α⟯ = ⊤) :
    extensionClusterSize K L = polyClusterSize K (minpoly K α) := by
  let N := normalClosure K L (AlgebraicClosure L)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
  have : Normal K (AlgebraicClosure L) :=
    normal_iff.mpr fun x ↦ ⟨IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x),
      IsAlgClosed.splits _⟩
  have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K L (AlgebraicClosure L)
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure L)
  let ι : L →ₐ[K] N := IsScalarTower.toAlgHom K L N
  let α' : N := ι α
  have hrange : ι.fieldRange = K⟮α'⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← hα, adjoin_map, Set.image_singleton]
  have hmin : minpoly K α' = minpoly K α := minpoly.algHom_eq ι ι.injective α
  have hirr : Irreducible (minpoly K α) := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hα'root : α' ∈ (minpoly K α).rootSet N :=
    (mem_rootSet_of_ne hirr.ne_zero).mpr (by rw [← hmin]; exact minpoly.aeval K α')
  have hspl : ((minpoly K α).map (algebraMap K N)).Splits := by
    rw [← hmin]
    exact IsGalois.splits K α'
  rw [extensionClusterSize_def]
  change ι.fieldRange.fixingSubgroup.relIndex
      (Subgroup.normalizer (ι.fieldRange.fixingSubgroup : Set Gal(N/K))) =
    polyClusterSize K (minpoly K α)
  rw [hrange, ← rootClusterSize_eq_relIndex_normalizer hirr hα'root,
    rootClusterSize_eq_polyClusterSize_of_splits hirr hspl hα'root]

/-- Inside a finite Galois extension `E / K`, the extension cluster size of any intermediate field
`L` equals the index of `L.fixingSubgroup` in its normalizer in `Gal(E / K)`. -/
theorem extensionClusterSize_eq_relIndex_normalizer_of_isGalois {K E : Type*} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] (L : IntermediateField K E) :
    extensionClusterSize K L =
      L.fixingSubgroup.relIndex (Subgroup.normalizer (L.fixingSubgroup : Set Gal(E/K))) := by
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L E
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hL : K⟮(α : E)⟯ = L := by
    have hmap : IntermediateField.map L.val K⟮α⟯ = IntermediateField.map L.val ⊤ :=
      congrArg (IntermediateField.map L.val) hα
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val L] at hmap
    exact hmap
  have hmin : minpoly K (α : E) = minpoly K α := minpoly.algHom_eq L.val L.val.injective α
  have hirr : Irreducible (minpoly K α) := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hαroot : (α : E) ∈ (minpoly K α).rootSet E :=
    (mem_rootSet_of_ne hirr.ne_zero).mpr (by rw [← hmin]; exact minpoly.aeval K (α : E))
  have hspl : ((minpoly K α).map (algebraMap K E)).Splits := by
    rw [← hmin]
    exact IsGalois.splits K (α : E)
  rw [extensionClusterSize_eq_polyClusterSize_minpoly hα,
    ← rootClusterSize_eq_polyClusterSize_of_splits hirr hspl hαroot,
    rootClusterSize_eq_relIndex_normalizer hirr hαroot, hL]

/-- For a subgroup `H ≤ G`, the normalizer of `H × {1}` in `G × Γ` equals `N_G(H) × Γ`. -/
theorem normalizer_prod_bot {G Γ : Type*} [Group G] [Group Γ] (H : Subgroup G) :
    Subgroup.normalizer ((H.prod (⊥ : Subgroup Γ) : Subgroup (G × Γ)) : Set (G × Γ)) =
      (Subgroup.normalizer (H : Set G)).prod ⊤ := by
  ext ⟨g, γ⟩
  simp only [Subgroup.mem_normalizer_iff, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top,
    and_true]
  constructor
  · intro h h'
    have h1 := h (h', 1)
    simp only [Prod.mk_mul_mk, mul_one, Prod.inv_mk, and_true] at h1
    constructor
    · exact fun hh' ↦ (h1.mp hh').1
    · exact fun hgh ↦ h1.mpr ⟨hgh, by group⟩
  · intro hg ⟨h', γ'⟩
    simp only [Prod.mk_mul_mk, Prod.inv_mk]
    constructor
    · rintro ⟨hh', rfl⟩
      exact ⟨(hg h').mp hh', by group⟩
    · rintro ⟨hh', hγ'⟩
      have h1 : γ' = 1 := by
        have h2 := congrArg (fun x ↦ γ⁻¹ * x * γ) hγ'
        simpa [mul_assoc] using h2
      subst h1
      exact ⟨(hg h').mpr hh', by group⟩

/-- The index of `H × {1}` in `N_{G × Γ}(H × {1})` equals `[N_G(H) : H] * Nat.card Γ`. -/
theorem relIndex_normalizer_prod_bot {G Γ : Type*} [Group G] [Group Γ] (H : Subgroup G) :
    (H.prod (⊥ : Subgroup Γ)).relIndex
        (Subgroup.normalizer ((H.prod (⊥ : Subgroup Γ) : Subgroup (G × Γ)) : Set (G × Γ))) =
      H.relIndex (Subgroup.normalizer (H : Set G)) * Nat.card Γ := by
  rw [normalizer_prod_bot]
  let N := Subgroup.normalizer (H : Set G)
  change ((H.prod (⊥ : Subgroup Γ)).subgroupOf (N.prod ⊤)).index =
    (H.subgroupOf N).index * Nat.card Γ
  let K : Subgroup (↥(N.prod (⊤ : Subgroup Γ))) :=
    (H.prod (⊥ : Subgroup Γ)).subgroupOf (N.prod ⊤)
  let e : (↥(N.prod (⊤ : Subgroup Γ)) ⧸ K) ≃ (↥N ⧸ H.subgroupOf N) × Γ :=
    { toFun := Quotient.lift
        (fun p : ↥(N.prod (⊤ : Subgroup Γ)) ↦
          (QuotientGroup.mk (s := H.subgroupOf N) ⟨p.1.1, p.2.1⟩, p.1.2))
        (fun a b hab ↦ by
          have hab' : a⁻¹ * b ∈ K := (QuotientGroup.leftRel_apply).mp hab
          rw [Subgroup.mem_subgroupOf] at hab'
          rcases hab' with ⟨hab1, hab2⟩
          rw [Prod.mk.injEq]
          refine ⟨QuotientGroup.eq.mpr hab1, ?_⟩
          · change a.1.2⁻¹ * b.1.2 = 1 at hab2
            exact (inv_mul_eq_one.mp hab2))
      invFun := fun p ↦ Quotient.lift
        (fun x : N ↦ QuotientGroup.mk (s := K) ⟨(x.1, p.2), ⟨x.2, trivial⟩⟩)
        (fun x y hxy ↦ by
          have hxy' : x⁻¹ * y ∈ H.subgroupOf N := (QuotientGroup.leftRel_apply).mp hxy
          rw [Subgroup.mem_subgroupOf] at hxy'
          exact QuotientGroup.eq.mpr (by
            rw [Subgroup.mem_subgroupOf]
            exact ⟨hxy', by simp⟩))
        p.1
      left_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H p => rfl
      right_inv := fun p ↦ by
        rcases p with ⟨q, γ⟩
        induction q using QuotientGroup.induction_on with
        | H x => rfl }
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_congr e, Nat.card_prod]

end SectionFour

end

end Papers.arxiv_2310_13880
