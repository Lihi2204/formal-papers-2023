module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M Krithika, P Vanchinathan, "An Elementary
   Problem in Galois Theory about the Roots of Irreducible Polynomials", arXiv:2310.13880v4,
   https://arxiv.org/abs/2310.13880v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.LinearDisjoint
public import Papers.arxiv_2310_13880.Basic

import PaperLib.FieldTheory.Galois.Compositum
import PaperLib.FieldTheory.IntermediateField.LinearDisjointTower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.GaloisGroups.Stabilizer
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Cluster Magnification, Compositum Cluster Size, and Benchmarks

This module formalizes Lemma 1 (Jacobson's tower lemma), Section 3.1 and Theorem 1 (Cluster
Magnification), Section 4's extension-level compositum cluster size theorem, and the concrete
benchmarks from the Introduction (`X ^ n - p` for odd `n` and prime `p`) and Section 5 Table
Row 2 (`X ^ 3 - 2` magnified by `X ^ 3 - 3 * X - 1`) in M. Krithika and P. Vanchinathan,
*An Elementary Problem in Galois Theory about the Roots of Irreducible Polynomials*
(`arXiv:2310.13880`).

## Main declarations

- `Papers.«arxiv-2310.13880».linearDisjoint_iff_tower`: Lemma 1 (`lines 240–266`), Jacobson's
  tower characterization of linear disjointness.
- `Papers.«arxiv-2310.13880».cluster_magnification_of_primitive_sum`,
  `Papers.«arxiv-2310.13880».exists_primitive_sum_cluster_magnification`: Section 3.1
  intermediate assertions (`(CL)`, `(LD1)`, `(LD2)`, intersection `K_f ⊓ (K⟮α⟯ ⊔ L) = K⟮α⟯`,
  primitive sum generation, exact degree `n * d`, and exact cluster size `r * d`).
- `Papers.«arxiv-2310.13880».exists_irreducible_cluster_magnification`,
  `Papers.«arxiv-2310.13880».exists_irreducible_cluster_magnification_of_splits`: Theorem 1
  (`lines 132–140`), cluster magnification over a perfect field.
- `Papers.«arxiv-2310.13880».extensionClusterSize_sup_of_linearDisjoint`: Section 4 compositum
  cluster size formula `extensionClusterSize K ↥(L ⊔ F) = extensionClusterSize K L * [F : K]`.
- `Papers.«arxiv-2310.13880».irreducible_X_pow_sub_C_prime`,
  `Papers.«arxiv-2310.13880».polyClusterSize_X_pow_sub_C_prime_of_odd`: Introduction benchmark for
  `X ^ n - p` (`n` odd, `p` prime).
- `Papers.«arxiv-2310.13880».magnifiedCubicRow2Poly`,
  `Papers.«arxiv-2310.13880».irreducible_magnifiedCubicRow2Poly`,
  `Papers.«arxiv-2310.13880».natDegree_magnifiedCubicRow2Poly`,
  `Papers.«arxiv-2310.13880».polyClusterSize_magnifiedCubicRow2Poly`: Section 5 Table Row 2
  (`X ^ 3 - 2` magnified by `X ^ 3 - 3 * X - 1`).

## Source correspondence

- `main.tex` (`lines 1–626`):
  - Introduction benchmark (`lines 69–71`): `irreducible_X_pow_sub_C_prime`,
    `polyClusterSize_X_pow_sub_C_prime_of_odd`.
  - Theorem 1 (`lines 132–140`):
    `exists_irreducible_cluster_magnification`,
    `exists_irreducible_cluster_magnification_of_splits`.
  - Lemma 1 (`lines 240–266`): `linearDisjoint_iff_tower`.
  - Section 3.1 (`lines 309–401`): `cluster_magnification_of_primitive_sum`,
    `exists_primitive_sum_cluster_magnification`.
  - Section 4 (`lines 515–529`): `extensionClusterSize_sup_of_linearDisjoint`.
  - Section 5 Table Row 2 (`lines 559–563`): `magnifiedCubicRow2Poly`,
    `irreducible_magnifiedCubicRow2Poly`, `natDegree_magnifiedCubicRow2Poly`,
    `polyClusterSize_magnifiedCubicRow2Poly`.
-/

public section

open Module Polynomial IntermediateField

namespace Papers.arxiv_2310_13880

noncomputable section

section LemmaOne

/-- Jacobson's tower characterization of linear disjointness: for intermediate fields `E₁, E₂` of
`E / F` and `K₁ ≤ E₁`, `E₁` and `E₂` are linearly disjoint over `F` if and only if `K₁` and `E₂`
are linearly disjoint over `F`, and `K₁ ⊔ E₂` and `E₁` are linearly disjoint over `K₁`. -/
theorem linearDisjoint_iff_tower {F E : Type*} [Field F] [Field E] [Algebra F E]
    {E₁ E₂ K₁ : IntermediateField F E} (hK : K₁ ≤ E₁) :
    E₁.LinearDisjoint E₂ ↔
      K₁.LinearDisjoint E₂ ∧
        (extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ E₂)).LinearDisjoint (extendScalars hK) := by
  rw [IntermediateField.linearDisjoint_iff_linearDisjoint_extendScalars hK]
  exact and_congr_right fun _ ↦ IntermediateField.linearDisjoint_comm

end LemmaOne

section ClusterMagnification

private lemma rootSet_minpoly_eq_of_irreducible {K E : Type*} [Field K] [Field E] [Algebra K E]
    {f : K[X]} (hf : Irreducible f) {α : E} (hα : aeval α f = 0) :
    (minpoly K α).rootSet E = f.rootSet E := by
  have hmp : f * C f.leadingCoeff⁻¹ = minpoly K α := minpoly.eq_of_irreducible hf hα
  have hlc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hne : minpoly K α ≠ 0 := by
    rw [← hmp]
    exact mul_ne_zero hf.ne_zero (C_ne_zero.mpr hlc)
  ext x
  rw [mem_rootSet_of_ne hne, mem_rootSet_of_ne hf.ne_zero, ← hmp, map_mul, aeval_C, mul_eq_zero]
  exact or_iff_left (mt (map_eq_zero _).mp hlc)

private lemma natDegree_minpoly_eq_of_irreducible {K E : Type*} [Field K] [Field E] [Algebra K E]
    {f : K[X]} (hf : Irreducible f) {α : E} (hα : aeval α f = 0) :
    (minpoly K α).natDegree = f.natDegree := by
  have hmp : f * C f.leadingCoeff⁻¹ = minpoly K α := minpoly.eq_of_irreducible hf hα
  have hlc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  rw [← hmp, natDegree_mul_C hlc]

private lemma rootCluster_minpoly_eq_of_irreducible {K E : Type*} [Field K] [Field E]
    [Algebra K E] {f : K[X]} (hf : Irreducible f) {α : E} (hα : aeval α f = 0) :
    rootCluster K (minpoly K α) α = rootCluster K f α := by
  ext x
  simp only [mem_rootCluster_iff, rootSet_minpoly_eq_of_irreducible hf hα]

private lemma rootClusterSize_minpoly_eq_of_irreducible {K E : Type*} [Field K] [Field E]
    [Algebra K E] {f : K[X]} (hf : Irreducible f) {α : E} (hα : aeval α f = 0) :
    rootClusterSize K (minpoly K α) α = rootClusterSize K f α := by
  rw [rootClusterSize_def, rootClusterSize_def, rootCluster_minpoly_eq_of_irreducible hf hα]

private lemma splits_minpoly_of_irreducible {K E : Type*} [Field K] [Field E] [Algebra K E]
    {f : K[X]} (hf : Irreducible f) {α : E} (hα : aeval α f = 0)
    (hspl : (f.map (algebraMap K E)).Splits) :
    ((minpoly K α).map (algebraMap K E)).Splits := by
  rw [← minpoly.eq_of_irreducible hf hα, Polynomial.map_mul, Polynomial.map_C]
  exact hspl.mul (Splits.C _)

private lemma polyClusterSize_minpoly_eq_of_irreducible {K E : Type*} [Field K] [Field E]
    [Algebra K E] {f : K[X]} (hf : Irreducible f) {α : E} (hα : aeval α f = 0)
    (hspl : (f.map (algebraMap K E)).Splits) :
    polyClusterSize K (minpoly K α) = polyClusterSize K f := by
  have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα⟩
  have hmp_irr : Irreducible (minpoly K α) := minpoly.irreducible hα_int
  have hmp_spl : ((minpoly K α).map (algebraMap K E)).Splits :=
    splits_minpoly_of_irreducible hf hα hspl
  have hα_root : α ∈ f.rootSet E := (mem_rootSet_of_ne hf.ne_zero).mpr hα
  have hα_mp : α ∈ (minpoly K α).rootSet E :=
    (rootSet_minpoly_eq_of_irreducible hf hα).symm ▸ hα_root
  rw [← rootClusterSize_eq_polyClusterSize_of_splits hmp_irr hmp_spl hα_mp,
    ← rootClusterSize_eq_polyClusterSize_of_splits hf hspl hα_root,
    rootClusterSize_minpoly_eq_of_irreducible hf hα]

private lemma algEquiv_mem_rootSet {K E : Type*} [Field K] [Field E] [Algebra K E]
    {M : IntermediateField K E} (σ : Gal(M/K)) {f : K[X]} (hf : f ≠ 0) {x : M}
    (hx : aeval (x : E) f = 0) : (σ x : E) ∈ f.rootSet E := by
  rw [mem_rootSet_of_ne hf]
  have hxM : aeval x f = 0 := by
    apply M.val.injective
    change M.val (aeval x f) = M.val 0
    rw [← aeval_algHom_apply M.val x f, map_zero]
    exact hx
  have hσx : aeval (σ x) f = 0 := by
    change aeval (σ.toAlgHom x) f = 0
    rw [aeval_algHom_apply σ.toAlgHom x f, hxM, map_zero]
  change aeval (M.val (σ x)) f = 0
  rw [aeval_algHom_apply M.val (σ x) f, hσx, map_zero]

section Section31

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- If the splitting field `K_f = K(rootSet f)` and `L` are linearly disjoint over `K`, then
`K⟮α⟯` and `L` are linearly disjoint over `K` for any root `α` of `f`. -/
theorem linearDisjoint_adjoin_simple_of_splittingField {f : K[X]} (hf : f ≠ 0) {α : E}
    (hα : aeval α f = 0) {L : IntermediateField K E}
    (hLD : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L) :
    K⟮α⟯.LinearDisjoint L :=
  hLD.of_le_left (adjoin_simple_le_iff.mpr (subset_adjoin K (f.rootSet E)
    ((mem_rootSet_of_ne hf).mpr hα)))

/-- If the splitting field `K_f = K(rootSet f)` and `L` are linearly disjoint over `K`, then `K_f`
and `K⟮α⟯ ⊔ L` are linearly disjoint over `K⟮α⟯`. -/
theorem linearDisjoint_extendScalars_of_splittingField {f : K[X]} (hf : f ≠ 0) {α : E}
    (hα : aeval α f = 0) {L : IntermediateField K E}
    (hLD : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L) :
    (extendScalars (adjoin_simple_le_iff.mpr (subset_adjoin K (f.rootSet E)
      ((mem_rootSet_of_ne hf).mpr hα)))).LinearDisjoint
      (extendScalars (le_sup_left : K⟮α⟯ ≤ K⟮α⟯ ⊔ L)) :=
  (linearDisjoint_iff_tower _).mp hLD |>.2.symm

/-- If the splitting field `K_f = K(rootSet f)` and `L` are linearly disjoint over `K`, then for
any root `α` of `f` we have `K_f ⊓ (K⟮α⟯ ⊔ L) = K⟮α⟯`. -/
theorem adjoin_rootSet_inf_sup_eq_adjoin_simple {f : K[X]} (hf : f ≠ 0) {α : E}
    (hα : aeval α f = 0) {L : IntermediateField K E}
    (hLD : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L) :
    IntermediateField.adjoin K (f.rootSet E) ⊓ (K⟮α⟯ ⊔ L) = K⟮α⟯ :=
  hLD.inf_sup_eq_of_le (adjoin_simple_le_iff.mpr (subset_adjoin K (f.rootSet E)
    ((mem_rootSet_of_ne hf).mpr hα)))

/-- For an irreducible splitting polynomial `f : K[X]` over a perfect field `K`, a root `α` of
`f`, and a primitive element `β` of a finite Galois extension `L / K` linearly disjoint from the
splitting field of `f` such that `K⟮α⟯ ⊔ L = K⟮α + β⟯`, `minpoly K (α + β)` is irreducible of
degree `f.natDegree * [L : K]` with root cluster
`{α' + β' | α' ∈ rootCluster K f α, β' ∈ (minpoly K β).rootSet E}` and polynomial cluster size
`polyClusterSize K f * [L : K]`. -/
theorem cluster_magnification_of_primitive_sum [PerfectField K]
    {f : K[X]} (hf : Irreducible f) (hspl : (f.map (algebraMap K E)).Splits)
    {α : E} (hα : aeval α f = 0)
    {L : IntermediateField K E} [FiniteDimensional K L] [IsGalois K L]
    (hLD : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L)
    {β : E} (hL : K⟮β⟯ = L) (hprim : K⟮α⟯ ⊔ L = K⟮α + β⟯) :
    let g := minpoly K (α + β)
    Irreducible g ∧
      g.natDegree = f.natDegree * Module.finrank K L ∧
      rootCluster K g (α + β) =
        {γ | ∃ α' ∈ rootCluster K f α, ∃ β' ∈ (minpoly K β).rootSet E, α' + β' = γ} ∧
      rootClusterSize K g (α + β) = rootClusterSize K f α * Module.finrank K L ∧
      polyClusterSize K g = polyClusterSize K f * Module.finrank K L := by
  classical
  have hsep_f : f.Separable := PerfectField.separable_of_irreducible hf
  have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα⟩
  have hβ_mem : β ∈ L := hL ▸ mem_adjoin_simple_self K β
  have hβ_int : IsIntegral K β := (IsGalois.integral K (⟨β, hβ_mem⟩ : L)).map L.val
  have hsum_int : IsIntegral K (α + β) := hα_int.add hβ_int
  let g := minpoly K (α + β)
  have hg_irr : Irreducible g := minpoly.irreducible hsum_int
  have hLD1 : K⟮α⟯.LinearDisjoint L :=
    linearDisjoint_adjoin_simple_of_splittingField hf.ne_zero hα hLD
  have hfin_α : Module.finrank K K⟮α⟯ = f.natDegree := by
    rw [adjoin.finrank hα_int, natDegree_minpoly_eq_of_irreducible hf hα]
  have hfin_sup : Module.finrank K ↥(K⟮α⟯ ⊔ L) = f.natDegree * Module.finrank K L := by
    rw [hLD1.finrank_sup, hfin_α]
  have hg_deg : g.natDegree = f.natDegree * Module.finrank K L := by
    rw [← adjoin.finrank hsum_int, ← hprim, hfin_sup]
  let Kf := IntermediateField.adjoin K (f.rootSet E)
  have : IsSplittingField K Kf f := IntermediateField.adjoin_rootSet_isSplittingField hspl
  have : Normal K Kf := Normal.of_isSplittingField f
  have : FiniteDimensional K Kf := Polynomial.IsSplittingField.finiteDimensional Kf f
  have : Algebra.IsSeparable K Kf := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois K Kf := { }
  let M := Kf ⊔ L
  have : Normal K M := IntermediateField.normal_sup K E Kf L
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_sup Kf L
  have : Algebra.IsSeparable K M := IntermediateField.isSeparable_sup K E Kf L
  have : IsGalois K M := { }
  have hα_Kf : α ∈ Kf := subset_adjoin K (f.rootSet E) ((mem_rootSet_of_ne hf.ne_zero).mpr hα)
  have hα_M : α ∈ M := (le_sup_left : Kf ≤ M) hα_Kf
  have hβ_M : β ∈ M := (le_sup_right : L ≤ M) hβ_mem
  have hsum_M : α + β ∈ M := M.add_mem hα_M hβ_M
  let γ₀ : M := ⟨α + β, hsum_M⟩
  have hmin_γ₀ : minpoly K γ₀ = g := (minpoly.algHom_eq M.val M.val.injective γ₀).symm
  have hg_spl_M : (g.map (algebraMap K M)).Splits := by
    rw [← hmin_γ₀]
    exact IsGalois.splits K γ₀
  have hg_spl_E : (g.map (algebraMap K E)).Splits := by
    simpa [Polynomial.map_map] using hg_spl_M.map M.val.toRingHom
  have hmin_β₀ : minpoly K (⟨β, hβ_mem⟩ : L) = minpoly K β :=
    (minpoly.algHom_eq L.val L.val.injective ⟨β, hβ_mem⟩).symm
  have hβ_spl_L : ((minpoly K β).map (algebraMap K L)).Splits := by
    rw [← hmin_β₀]
    exact IsGalois.splits K (⟨β, hβ_mem⟩ : L)
  have hβ_spl_E : ((minpoly K β).map (algebraMap K E)).Splits := by
    simpa [Polynomial.map_map] using hβ_spl_L.map L.val.toRingHom
  have hβ_irr : Irreducible (minpoly K β) := minpoly.irreducible hβ_int
  have hβ_sep : (minpoly K β).Separable := PerfectField.separable_of_irreducible hβ_irr
  have hg_sep : g.Separable := PerfectField.separable_of_irreducible hg_irr
  have hβ_deg : (minpoly K β).natDegree = Module.finrank K L := by
    rw [← adjoin.finrank hβ_int, hL]
  have hroots_β_L : L.val '' (minpoly K β).rootSet L = (minpoly K β).rootSet E :=
    hβ_spl_L.image_rootSet L.val
  have hroots_β_mem : ∀ β' ∈ (minpoly K β).rootSet E, β' ∈ L := by
    intro β' hβ'
    rw [← hroots_β_L] at hβ'
    obtain ⟨b, _, rfl⟩ := hβ'
    exact b.2
  have hroots_g_M : M.val '' g.rootSet M = g.rootSet E := hg_spl_M.image_rootSet M.val
  have h_inf_bot : Kf ⊓ L = ⊥ := hLD.inf_eq_bot
  have h_top : galSupInfSubgroup Kf L = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨σ₁, σ₂⟩ _
    rw [mem_galSupInfSubgroup_iff]
    rintro ⟨x, hx⟩
    have hx_bot : x ∈ (⊥ : IntermediateField K E) := h_inf_bot ▸ hx
    obtain ⟨c, rfl⟩ := mem_bot.mp hx_bot
    have h1 : (σ₁ ⟨algebraMap K E c, hx.1⟩ : E) = algebraMap K E c :=
      congrArg Subtype.val (σ₁.commutes c)
    have h2 : (σ₂ ⟨algebraMap K E c, hx.2⟩ : E) = algebraMap K E c :=
      congrArg Subtype.val (σ₂.commutes c)
    exact h1.trans h2.symm
  let eGal : Gal(M/K) ≃* Gal(Kf/K) × Gal(L/K) :=
    (galSupRestrictInfEquiv Kf L).trans
      ((MulEquiv.subgroupCongr h_top).trans Subgroup.topEquiv)
  let S : Set (E × E) := (f.rootSet E) ×ˢ ((minpoly K β).rootSet E)
  let addFn : E × E → E := fun p ↦ p.1 + p.2
  have hroots_g_eq : g.rootSet E = addFn '' S := by
    ext γ
    constructor
    · intro hγ
      rw [← hroots_g_M] at hγ
      obtain ⟨γM, hγM, rfl⟩ := hγ
      have hγ₀_root : γ₀ ∈ g.rootSet M := by
        rw [mem_rootSet_of_ne hg_irr.ne_zero, ← hmin_γ₀]
        exact minpoly.aeval K γ₀
      have horb := TauCeti.coe_rootSet_eq_orbit_of_irreducible hg_irr hγ₀_root
      obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp ((Set.ext_iff.mp horb γM).mp hγM)
      have hσα_root : (σ ⟨α, hα_M⟩ : E) ∈ f.rootSet E :=
        algEquiv_mem_rootSet σ hf.ne_zero hα
      have hσβ_root : (σ ⟨β, hβ_M⟩ : E) ∈ (minpoly K β).rootSet E :=
        algEquiv_mem_rootSet σ hβ_irr.ne_zero (minpoly.aeval K β)
      refine ⟨((σ ⟨α, hα_M⟩ : E), (σ ⟨β, hβ_M⟩ : E)), ⟨hσα_root, hσβ_root⟩, ?_⟩
      change (σ ⟨α, hα_M⟩ : E) + (σ ⟨β, hβ_M⟩ : E) = (γM : E)
      rw [← hσ]
      change (σ ⟨α, hα_M⟩ : E) + (σ ⟨β, hβ_M⟩ : E) = ((σ (⟨α, hα_M⟩ + ⟨β, hβ_M⟩) : M) : E)
      rw [map_add]
      rfl
    · rintro ⟨⟨α', β'⟩, ⟨hα', hβ'⟩, rfl⟩
      have hα'_Kf : α' ∈ Kf := subset_adjoin K (f.rootSet E) hα'
      have hβ'_L : β' ∈ L := hroots_β_mem β' hβ'
      have hα_in_Kf : (⟨α, hα_Kf⟩ : Kf) ∈ f.rootSet Kf := by
        rw [mem_rootSet_of_ne hf.ne_zero]
        apply Kf.val.injective
        change Kf.val (aeval (⟨α, hα_Kf⟩ : Kf) f) = Kf.val 0
        rw [← aeval_algHom_apply Kf.val ⟨α, hα_Kf⟩ f, map_zero]
        exact hα
      have horb_α := TauCeti.coe_rootSet_eq_orbit_of_irreducible hf hα_in_Kf
      have hα'_in_Kf : (⟨α', hα'_Kf⟩ : Kf) ∈ f.rootSet Kf := by
        rw [mem_rootSet_of_ne hf.ne_zero]
        apply Kf.val.injective
        change Kf.val (aeval (⟨α', hα'_Kf⟩ : Kf) f) = Kf.val 0
        rw [← aeval_algHom_apply Kf.val ⟨α', hα'_Kf⟩ f, map_zero]
        exact (mem_rootSet.mp hα').2
      obtain ⟨σ₁, hσ₁⟩ :=
        MulAction.mem_orbit_iff.mp ((Set.ext_iff.mp horb_α ⟨α', hα'_Kf⟩).mp hα'_in_Kf)
      have hβ_in_L : (⟨β, hβ_mem⟩ : L) ∈ (minpoly K β).rootSet L := by
        rw [mem_rootSet_of_ne hβ_irr.ne_zero]
        apply L.val.injective
        change L.val (aeval (⟨β, hβ_mem⟩ : L) (minpoly K β)) = L.val 0
        rw [← aeval_algHom_apply L.val ⟨β, hβ_mem⟩ (minpoly K β), map_zero]
        exact minpoly.aeval K β
      have horb_β := TauCeti.coe_rootSet_eq_orbit_of_irreducible hβ_irr hβ_in_L
      have hβ'_in_L : (⟨β', hβ'_L⟩ : L) ∈ (minpoly K β).rootSet L := by
        rw [mem_rootSet_of_ne hβ_irr.ne_zero]
        apply L.val.injective
        change L.val (aeval (⟨β', hβ'_L⟩ : L) (minpoly K β)) = L.val 0
        rw [← aeval_algHom_apply L.val ⟨β', hβ'_L⟩ (minpoly K β), map_zero]
        exact (mem_rootSet.mp hβ').2
      obtain ⟨σ₂, hσ₂⟩ :=
        MulAction.mem_orbit_iff.mp ((Set.ext_iff.mp horb_β ⟨β', hβ'_L⟩).mp hβ'_in_L)
      let σ : Gal(M/K) := eGal.symm (σ₁, σ₂)
      have hσ_eq : σ =
          (galSupRestrictInfEquiv Kf L).symm ⟨(σ₁, σ₂), h_top ▸ Subgroup.mem_top _⟩ := rfl
      have hσα' : (σ ⟨α, hα_M⟩ : E) = α' := by
        have hs1 := galSupRestrictInfEquiv_symm_apply_left Kf L
          ⟨(σ₁, σ₂), h_top ▸ Subgroup.mem_top _⟩ ⟨α, hα_Kf⟩
        rw [← hσ_eq] at hs1
        exact hs1.trans (congrArg Subtype.val hσ₁)
      have hσβ' : (σ ⟨β, hβ_M⟩ : E) = β' := by
        have hs1 := galSupRestrictInfEquiv_symm_apply_right Kf L
          ⟨(σ₁, σ₂), h_top ▸ Subgroup.mem_top _⟩ ⟨β, hβ_mem⟩
        rw [← hσ_eq] at hs1
        exact hs1.trans (congrArg Subtype.val hσ₂)
      have hσ_sum : (σ γ₀ : E) = α' + β' := by
        have hγ0 : γ₀ = ⟨α, hα_M⟩ + ⟨β, hβ_M⟩ := rfl
        rw [hγ0, map_add]
        change (σ ⟨α, hα_M⟩ : E) + (σ ⟨β, hβ_M⟩ : E) = α' + β'
        rw [hσα', hσβ']
      change α' + β' ∈ g.rootSet E
      rw [← hσ_sum]
      exact algEquiv_mem_rootSet σ hg_irr.ne_zero (minpoly.aeval K (α + β))
  have hS_fin : S.Finite := (f.rootSet_finite E).prod ((minpoly K β).rootSet_finite E)
  have hS_card : S.ncard = f.natDegree * Module.finrank K L := by
    rw [Set.ncard_prod, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep_f hspl,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hβ_sep hβ_spl_E, hβ_deg]
  have hg_card : (g.rootSet E).ncard = f.natDegree * Module.finrank K L := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hg_sep hg_spl_E, hg_deg]
  have hadd_inj : S.InjOn addFn := by
    let Sft := hS_fin.toFinset
    let Rft := (g.rootSet_finite E).toFinset
    have hmaps : Set.MapsTo addFn (Sft : Set (E × E)) (Rft : Set E) := by
      intro p hp
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hp ⊢
      rw [hroots_g_eq]
      exact ⟨p, hp, rfl⟩
    have hsurj : Set.SurjOn addFn (Sft : Set (E × E)) (Rft : Set E) := by
      intro x hx
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, hroots_g_eq] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, (Set.Finite.mem_toFinset hS_fin).mpr hp, rfl⟩
    have hcard_le : Sft.card ≤ Rft.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
      have hScoe : (Sft : Set (E × E)) = S := Set.Finite.coe_toFinset hS_fin
      have hRcoe : (Rft : Set E) = g.rootSet E := Set.Finite.coe_toFinset (g.rootSet_finite E)
      rw [hScoe, hRcoe, hS_card, hg_card]
    have hinj_ft : Set.InjOn addFn (Sft : Set (E × E)) :=
      Finset.injOn_of_surjOn_of_card_le addFn hmaps hsurj hcard_le
    simpa [Sft] using hinj_ft
  let S₀ : Set (E × E) := (rootCluster K f α) ×ˢ ((minpoly K β).rootSet E)
  have hS₀_sub : S₀ ⊆ S := Set.prod_mono (fun _ hx ↦ ((mem_rootCluster_iff K).mp hx).1) subset_rfl
  have h_cl_eq : rootCluster K g (α + β) = addFn '' S₀ := by
    ext γ
    rw [mem_rootCluster_iff]
    constructor
    · rintro ⟨hγ_root, hγ_mem⟩
      rw [hroots_g_eq] at hγ_root
      obtain ⟨⟨α', β'⟩, ⟨hα'_root, hβ'_root⟩, rfl⟩ := hγ_root
      have hβ'_L : β' ∈ L := hroots_β_mem β' hβ'_root
      have hβ'_in : β' ∈ K⟮α + β⟯ := by
        rw [← hprim]
        exact (le_sup_right : L ≤ K⟮α⟯ ⊔ L) hβ'_L
      have hα'_in_sup : α' ∈ K⟮α⟯ ⊔ L := by
        rw [hprim]
        have hsub := K⟮α + β⟯.sub_mem hγ_mem hβ'_in
        rwa [add_sub_cancel_right] at hsub
      have hα'_Kf : α' ∈ Kf := subset_adjoin K (f.rootSet E) hα'_root
      have hα'_Kα : α' ∈ K⟮α⟯ := by
        have hinf := adjoin_rootSet_inf_sup_eq_adjoin_simple hf.ne_zero hα hLD
        rw [← hinf]
        exact ⟨hα'_Kf, hα'_in_sup⟩
      exact ⟨(α', β'), ⟨(mem_rootCluster_iff K).mpr ⟨hα'_root, hα'_Kα⟩, hβ'_root⟩, rfl⟩
    · rintro ⟨⟨α', β'⟩, ⟨hα'_cl, hβ'_root⟩, rfl⟩
      have hα'_root : α' ∈ f.rootSet E := ((mem_rootCluster_iff K).mp hα'_cl).1
      have hα'_Kα : α' ∈ K⟮α⟯ := ((mem_rootCluster_iff K).mp hα'_cl).2
      have hβ'_L : β' ∈ L := hroots_β_mem β' hβ'_root
      have hsum_root : α' + β' ∈ g.rootSet E := by
        rw [hroots_g_eq]
        exact ⟨(α', β'), ⟨hα'_root, hβ'_root⟩, rfl⟩
      have hsum_mem : α' + β' ∈ K⟮α + β⟯ := by
        rw [← hprim]
        exact (K⟮α⟯ ⊔ L).add_mem ((le_sup_left : K⟮α⟯ ≤ K⟮α⟯ ⊔ L) hα'_Kα)
          ((le_sup_right : L ≤ K⟮α⟯ ⊔ L) hβ'_L)
      exact ⟨hsum_root, hsum_mem⟩
  have hcl_ncard : rootClusterSize K g (α + β) = rootClusterSize K f α * Module.finrank K L := by
    rw [rootClusterSize_def, h_cl_eq, (hadd_inj.mono hS₀_sub).ncard_image,
      Set.ncard_prod, ← rootClusterSize_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hβ_sep hβ_spl_E, hβ_deg]
  have hpoly_eq : polyClusterSize K g = polyClusterSize K f * Module.finrank K L := by
    have hα_root : α ∈ f.rootSet E := (mem_rootSet_of_ne hf.ne_zero).mpr hα
    have hsum_root : α + β ∈ g.rootSet E :=
      (mem_rootSet_of_ne hg_irr.ne_zero).mpr (minpoly.aeval K (α + β))
    rw [← rootClusterSize_eq_polyClusterSize_of_splits hg_irr hg_spl_E hsum_root,
      ← rootClusterSize_eq_polyClusterSize_of_splits hf hspl hα_root, hcl_ncard]
  refine ⟨hg_irr, hg_deg, ?_, hcl_ncard, hpoly_eq⟩
  ext γ
  change γ ∈ rootCluster K g (α + β) ↔
    ∃ α' ∈ rootCluster K f α, ∃ β' ∈ (minpoly K β).rootSet E, α' + β' = γ
  rw [h_cl_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ⟨ha, hb⟩, hab⟩

/-- Given an irreducible splitting polynomial `f : K[X]` over an infinite perfect field `K`, a root
`α` of `f`, and a finite Galois extension `L / K` linearly disjoint from the splitting field of
`f`, constructs a primitive element `β` of `L` such that `K⟮α⟯ ⊔ L = K⟮α + β⟯`, `minpoly K (α + β)`
has degree `f.natDegree * [L : K]`, and
`polyClusterSize K (minpoly K (α + β)) = polyClusterSize K f * [L : K]`. -/
theorem exists_primitive_sum_cluster_magnification [PerfectField K] [Infinite K]
    {f : K[X]} (hf : Irreducible f) (hspl : (f.map (algebraMap K E)).Splits)
    {α : E} (hα : aeval α f = 0)
    {L : IntermediateField K E} [FiniteDimensional K L] [IsGalois K L]
    (hLD : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L) :
    ∃ β ∈ L, K⟮β⟯ = L ∧ K⟮α⟯ ⊔ L = K⟮α + β⟯ ∧
      (minpoly K (α + β)).natDegree = f.natDegree * Module.finrank K L ∧
      polyClusterSize K (minpoly K (α + β)) = polyClusterSize K f * Module.finrank K L := by
  obtain ⟨β₀, hβ₀_prim⟩ := Field.exists_primitive_element K L
  have hβ₀_adj : K⟮(β₀ : E)⟯ = L := by
    have hmap := congrArg (IntermediateField.map L.val) hβ₀_prim
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val] at hmap
    exact hmap
  have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα⟩
  have hα_sep : IsSeparable K α :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hα_int)
  have hβ₀_sep : IsSeparable K (β₀ : E) := (IsGalois.separable K β₀).map L.val L.val.injective
  obtain ⟨c, hc0, hc_sup⟩ := exists_ne_zero_add_smul_adjoin_eq_sup hα_sep hβ₀_sep
  let β := c • (β₀ : E)
  have hβ_mem : β ∈ L := L.smul_mem β₀.2
  have hβ_adj : K⟮β⟯ = L := (adjoin_simple_smul_eq hc0 (β₀ : E)).trans hβ₀_adj
  have hprim : K⟮α⟯ ⊔ L = K⟮α + β⟯ := by
    rw [← hβ₀_adj]
    exact hc_sup
  obtain ⟨_, hdeg, _, _, hpoly⟩ :=
    cluster_magnification_of_primitive_sum hf hspl hα hLD hβ_adj hprim
  exact ⟨β, hβ_mem, hβ_adj, hprim, hdeg, hpoly⟩

end Section31

end ClusterMagnification

section SectionFour

private lemma relIndex_normalizer_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    H.relIndex (Subgroup.normalizer (H : Set G₁)) =
      (H.map e.toMonoidHom).relIndex
        (Subgroup.normalizer ((H.map e.toMonoidHom : Subgroup G₂) : Set G₂)) := by
  let H' : Subgroup G₂ := H.map e.toMonoidHom
  have hnorm_map :
      (Subgroup.normalizer (H : Set G₁)).map e.toMonoidHom =
        Subgroup.normalizer (H' : Set G₂) := by
    ext σ'
    rw [Subgroup.mem_map_equiv, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
    constructor
    · intro h τ'
      have := h (e.symm τ')
      rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
      simpa [H', map_mul, map_inv] using this
    · intro h τ
      have := h (e τ)
      rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv] at this
      simpa [H', map_mul, map_inv] using this
  have hcomap : H = H'.comap e.toMonoidHom := by
    ext σ
    rw [Subgroup.mem_comap, Subgroup.mem_map_equiv]
    simp
  rw [← hnorm_map]
  nth_rw 1 [hcomap]
  exact Subgroup.relIndex_comap H' e.toMonoidHom (Subgroup.normalizer (H : Set G₁))

/-- If the normal closure of `L / K` in `E` is linearly disjoint from `F`, then
`[L ⊔ F : K] = [L : K] * [F : K]`. -/
theorem finrank_sup_eq_mul_of_normalClosure_linearDisjoint {K E : Type*} [Field K] [Field E]
    [Algebra K E] (L F : IntermediateField K E)
    (hLD : (normalClosure K L E).LinearDisjoint F) :
    Module.finrank K ↥(L ⊔ F) = Module.finrank K L * Module.finrank K F :=
  (hLD.of_le_left (IntermediateField.le_normalClosure L)).finrank_sup

private def equivComap {K E : Type*} [Field K] [Field E] [Algebra K E]
    {L M : IntermediateField K E} (hLM : L ≤ M) : L ≃ₐ[K] L.comap M.val where
  toFun x := ⟨⟨x.1, hLM x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- If `L / K` is a finite separable extension inside a normal extension `E / K` and `F / K` is a
finite Galois extension linearly disjoint from the normal closure `normalClosure K L E`, then
`extensionClusterSize K ↥(L ⊔ F) = extensionClusterSize K L * [F : K]`. -/
theorem extensionClusterSize_sup_of_linearDisjoint {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Normal K E] (L F : IntermediateField K E)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional K F] [IsGalois K F]
    (hLD : (normalClosure K L E).LinearDisjoint F) :
    extensionClusterSize K ↥(L ⊔ F) = extensionClusterSize K L * Module.finrank K F := by
  let N := normalClosure K L E
  have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K L E
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K L E
  let M := N ⊔ F
  have : Normal K M := IntermediateField.normal_sup K E N F
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_sup N F
  have : Algebra.IsSeparable K M := IntermediateField.isSeparable_sup K E N F
  have : IsGalois K M := { }
  have hLN_le : L ≤ N := IntermediateField.le_normalClosure L
  have hLFM_le : L ⊔ F ≤ M := sup_le (hLN_le.trans le_sup_left) le_sup_right
  let LN : IntermediateField K N := L.comap N.val
  let LFM : IntermediateField K M := (L ⊔ F).comap M.val
  let eL : L ≃ₐ[K] LN := equivComap hLN_le
  let eLF : ↥(L ⊔ F) ≃ₐ[K] LFM := equivComap hLFM_le
  have h_inf_bot : N ⊓ F = ⊥ := hLD.inf_eq_bot
  have h_top : galSupInfSubgroup N F = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨σ₁, σ₂⟩ _
    rw [mem_galSupInfSubgroup_iff]
    rintro ⟨x, hx⟩
    have hx_bot : x ∈ (⊥ : IntermediateField K E) := h_inf_bot ▸ hx
    obtain ⟨c, rfl⟩ := mem_bot.mp hx_bot
    have h1 : (σ₁ ⟨algebraMap K E c, hx.1⟩ : E) = algebraMap K E c :=
      congrArg Subtype.val (σ₁.commutes c)
    have h2 : (σ₂ ⟨algebraMap K E c, hx.2⟩ : E) = algebraMap K E c :=
      congrArg Subtype.val (σ₂.commutes c)
    exact h1.trans h2.symm
  let eGal : Gal(M/K) ≃* Gal(N/K) × Gal(F/K) :=
    (galSupRestrictInfEquiv N F).trans
      ((MulEquiv.subgroupCongr h_top).trans Subgroup.topEquiv)
  have hH_map :
      LFM.fixingSubgroup.map eGal.toMonoidHom = LN.fixingSubgroup.prod (⊥ : Subgroup Gal(F/K)) := by
    ext ⟨σ₁, σ₂⟩
    rw [Subgroup.mem_map_equiv, Subgroup.mem_prod, Subgroup.mem_bot]
    let σ : Gal(M/K) := eGal.symm (σ₁, σ₂)
    change σ ∈ LFM.fixingSubgroup ↔ σ₁ ∈ LN.fixingSubgroup ∧ σ₂ = 1
    have hσ_eq : σ =
        (galSupRestrictInfEquiv N F).symm ⟨(σ₁, σ₂), h_top ▸ Subgroup.mem_top _⟩ := rfl
    constructor
    · intro hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_,
        AlgEquiv.ext fun y ↦ ?_⟩
      · have hmemM : (x : E) ∈ M := (le_sup_left : N ≤ M) x.2
        have hmemLF : (x : E) ∈ L ⊔ F := (le_sup_left : L ≤ L ⊔ F) hx
        have hfix := hσ ⟨(x : E), hmemM⟩ hmemLF
        have hval := congrArg (fun z : M ↦ (z : E)) hfix
        have hleft := galSupRestrictInfEquiv_symm_apply_left N F
          ⟨(σ₁, σ₂), h_top ▸ Subgroup.mem_top _⟩ x
        rw [← hσ_eq] at hleft
        exact Subtype.ext (hleft.symm.trans hval)
      · have hmemM : (y : E) ∈ M := (le_sup_right : F ≤ M) y.2
        have hmemLF : (y : E) ∈ L ⊔ F := (le_sup_right : F ≤ L ⊔ F) y.2
        have hfix := hσ ⟨(y : E), hmemM⟩ hmemLF
        have hval := congrArg (fun z : M ↦ (z : E)) hfix
        have hright := galSupRestrictInfEquiv_symm_apply_right N F
          ⟨(σ₁, σ₂), h_top ▸ Subgroup.mem_top _⟩ y
        rw [← hσ_eq] at hright
        exact Subtype.ext (hright.symm.trans hval)
    · rintro ⟨hσ₁, rfl⟩
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ₁ ⊢
      let Fixσ : IntermediateField K E :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).map M.val
      have hL_Fix : L ≤ Fixσ := by
        intro z hzL
        have hzN : z ∈ N := hLN_le hzL
        have hzM : z ∈ M := (le_sup_left : N ≤ M) hzN
        have hfix_z : σ ⟨z, hzM⟩ = ⟨z, hzM⟩ := by
          apply M.val.injective
          have hleft := galSupRestrictInfEquiv_symm_apply_left N F
            ⟨(σ₁, 1), h_top ▸ Subgroup.mem_top _⟩ ⟨z, hzN⟩
          rw [← hσ_eq] at hleft
          exact hleft.trans (congrArg Subtype.val (hσ₁ ⟨z, hzN⟩ hzL))
        refine ⟨⟨z, hzM⟩, (IntermediateField.mem_fixedField_iff _ _).mpr ?_, rfl⟩
        intro g hg
        have hstab : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(M/K) (⟨z, hzM⟩ : M) :=
          Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hfix_z)
        exact MulAction.mem_stabilizer_iff.mp (hstab hg)
      have hF_Fix : F ≤ Fixσ := by
        intro z hzF
        have hzM : z ∈ M := (le_sup_right : F ≤ M) hzF
        have hfix_z : σ ⟨z, hzM⟩ = ⟨z, hzM⟩ := by
          apply M.val.injective
          have hright := galSupRestrictInfEquiv_symm_apply_right N F
            ⟨(σ₁, 1), h_top ▸ Subgroup.mem_top _⟩ ⟨z, hzF⟩
          rw [← hσ_eq] at hright
          exact hright
        refine ⟨⟨z, hzM⟩, (IntermediateField.mem_fixedField_iff _ _).mpr ?_, rfl⟩
        intro g hg
        have hstab : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(M/K) (⟨z, hzM⟩ : M) :=
          Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hfix_z)
        exact MulAction.mem_stabilizer_iff.mp (hstab hg)
      have hsup_Fix : L ⊔ F ≤ Fixσ := sup_le hL_Fix hF_Fix
      intro x hxLFM
      obtain ⟨y, hyFix, hyx⟩ := hsup_Fix hxLFM
      have hxy : x = y := M.val.injective hyx.symm
      rw [hxy]
      exact (IntermediateField.mem_fixedField_iff _ _).mp hyFix σ (Subgroup.mem_zpowers σ)
  rw [extensionClusterSize_algEquiv eLF,
    extensionClusterSize_eq_relIndex_normalizer_of_isGalois LFM,
    relIndex_normalizer_map_mulEquiv eGal LFM.fixingSubgroup, hH_map, relIndex_normalizer_prod_bot,
    extensionClusterSize_algEquiv eL, extensionClusterSize_eq_relIndex_normalizer_of_isGalois LN,
    IsGalois.card_aut_eq_finrank K F]

end SectionFour

section TheoremOne

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Given an irreducible polynomial `f : K[X]` splitting in `E / K` over a perfect field `K` and
a finite Galois extension `L / K` inside `E` linearly disjoint from `K_f = K(rootSet f)`, there
exists an irreducible `g : K[X]` of degree `f.natDegree * [L : K]` and polynomial cluster size
`polyClusterSize K f * [L : K]`. -/
theorem exists_irreducible_cluster_magnification_of_splits [PerfectField K]
    {f : K[X]} (hf : Irreducible f)
    (hspl : (f.map (algebraMap K E)).Splits)
    {L : IntermediateField K E} [FiniteDimensional K L] [IsGalois K L]
    (hLD : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L) :
    ∃ g : K[X], Irreducible g ∧ g.natDegree = f.natDegree * Module.finrank K L ∧
      polyClusterSize K g = polyClusterSize K f * Module.finrank K L := by
  classical
  have hsep_f : f.Separable := PerfectField.separable_of_irreducible hf
  have hpos : 0 < Fintype.card (f.rootSet E) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep_f hspl]
    exact hf.natDegree_pos
  obtain ⟨⟨α, hα_root⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hα : aeval α f = 0 := (mem_rootSet.mp hα_root).2
  have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα⟩
  let Kf : IntermediateField K E := IntermediateField.adjoin K (f.rootSet E)
  have : IsSplittingField K Kf f := IntermediateField.adjoin_rootSet_isSplittingField hspl
  have : Normal K Kf := Normal.of_isSplittingField f
  have : FiniteDimensional K Kf := Polynomial.IsSplittingField.finiteDimensional Kf f
  have : Algebra.IsSeparable K Kf := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois K Kf := { }
  let M : IntermediateField K E := Kf ⊔ L
  have : Normal K M := IntermediateField.normal_sup K E Kf L
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_sup Kf L
  have : Algebra.IsSeparable K M := IntermediateField.isSeparable_sup K E Kf L
  have : IsGalois K M := { }
  have hα_Kf : α ∈ Kf := subset_adjoin K (f.rootSet E) hα_root
  let Kα : IntermediateField K E := K⟮α⟯
  have hKα_Kf : Kα ≤ Kf := adjoin_simple_le_iff.mpr hα_Kf
  have hKαM_le : Kα ≤ M := hKα_Kf.trans le_sup_left
  let KαM : IntermediateField K M := Kα.comap M.val
  let KfM : IntermediateField K M := Kf.comap M.val
  let LM : IntermediateField K M := L.comap M.val
  let eKα : Kα ≃ₐ[K] KαM := equivComap hKαM_le
  let eKf : Kf ≃ₐ[K] KfM := equivComap (le_sup_left : Kf ≤ M)
  let eL : L ≃ₐ[K] LM := equivComap (le_sup_right : L ≤ M)
  have hNorm : Normal K KfM := Normal.of_algEquiv eKf
  have : FiniteDimensional K Kα := adjoin.finiteDimensional hα_int
  have : FiniteDimensional K KαM := eKα.toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable K KαM := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : FiniteDimensional K LM := eL.toLinearEquiv.finiteDimensional
  have : IsGalois K LM := IsGalois.of_algEquiv eL
  have hnorm_le : normalClosure K KαM M ≤ KfM := by
    rw [normalClosure_def, iSup_le_iff]
    rintro σ _ ⟨x, rfl⟩
    have hxKf : (x : M) ∈ KfM := hKα_Kf x.2
    let xKf : KfM := ⟨x.1, hxKf⟩
    have hspl_KfM : ((minpoly K xKf).map (algebraMap K KfM)).Splits := hNorm.splits xKf
    have hroot_M : σ x ∈ (minpoly K xKf).rootSet M := by
      have hx_aeval : aeval x (minpoly K xKf) = 0 := by
        apply KαM.val.injective
        change KαM.val (aeval x (minpoly K xKf)) = KαM.val 0
        rw [← aeval_algHom_apply KαM.val x, map_zero]
        change aeval (KfM.val xKf) (minpoly K xKf) = 0
        rw [aeval_algHom_apply KfM.val xKf, minpoly.aeval K xKf, map_zero]
      rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral xKf)),
        aeval_algHom_apply σ x, hx_aeval, map_zero]
    rw [← hspl_KfM.image_rootSet KfM.val] at hroot_M
    obtain ⟨y, _, hy⟩ := hroot_M
    exact hy ▸ y.2
  have hLD_M : KfM.LinearDisjoint LM := by
    let b := Basis.ofVectorSpace K LM
    refine IntermediateField.LinearDisjoint.of_basis_right b ?_
    have h_li_L : LinearIndependent K (eL.symm ∘ b) :=
      (b.map eL.symm.toLinearEquiv).linearIndependent
    have h_li_E := hLD.linearIndependent_right h_li_L
    rw [linearIndependent_iff'] at h_li_E ⊢
    intro s c hc i hi
    have hc_E : ∑ j ∈ s, eKf.symm (c j) • ((L.val ∘ (eL.symm ∘ b)) j) = 0 := by
      have hval := congrArg M.val hc
      rw [map_sum, map_zero] at hval
      simpa [Algebra.smul_def, eKf, eL, equivComap] using hval
    have hzero := h_li_E s (fun j ↦ eKf.symm (c j)) hc_E i hi
    exact eKf.symm.injective (hzero.trans (map_zero eKf.symm).symm)
  have hLD_norm : (normalClosure K KαM M).LinearDisjoint LM := hLD_M.of_le_left hnorm_le
  have : FiniteDimensional K ↥(KαM ⊔ LM) := IntermediateField.finiteDimensional_sup KαM LM
  have : Algebra.IsSeparable K ↥(KαM ⊔ LM) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element K ↥(KαM ⊔ LM)
  let g : K[X] := minpoly K γ
  have hg_irr : Irreducible g := minpoly.irreducible (Algebra.IsIntegral.isIntegral γ)
  have hfin_α : Module.finrank K Kα = f.natDegree := by
    rw [adjoin.finrank hα_int, natDegree_minpoly_eq_of_irreducible hf hα]
  have hg_deg : g.natDegree = f.natDegree * Module.finrank K L := by
    rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral γ), hγ,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      finrank_sup_eq_mul_of_normalClosure_linearDisjoint KαM LM hLD_norm,
      ← eKα.toLinearEquiv.finrank_eq, hfin_α, ← eL.toLinearEquiv.finrank_eq]
  have hα_Kα_prim : K⟮(⟨α, mem_adjoin_simple_self K α⟩ : Kα)⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : (x : E) ∈ K⟮α⟯ := x.2
    have hmap : (K⟮(⟨α, mem_adjoin_simple_self K α⟩ : Kα)⟯).map Kα.val = K⟮α⟯ := by
      rw [adjoin_map, Set.image_singleton]
      rfl
    have hx_in : (x : E) ∈ (K⟮(⟨α, mem_adjoin_simple_self K α⟩ : Kα)⟯).map Kα.val :=
      hmap ▸ hx_mem
    obtain ⟨y, hy, hyx⟩ := hx_in
    exact Kα.val.injective hyx ▸ hy
  have hmin_α : minpoly K (⟨α, mem_adjoin_simple_self K α⟩ : Kα) = minpoly K α :=
    (minpoly.algHom_eq Kα.val Kα.val.injective ⟨α, mem_adjoin_simple_self K α⟩).symm
  have hcs_Kα : extensionClusterSize K Kα = polyClusterSize K f := by
    rw [extensionClusterSize_eq_polyClusterSize_minpoly hα_Kα_prim, hmin_α,
      polyClusterSize_minpoly_eq_of_irreducible hf hα hspl]
  have hg_pcs : polyClusterSize K g = polyClusterSize K f * Module.finrank K L := by
    rw [← extensionClusterSize_eq_polyClusterSize_minpoly hγ,
      extensionClusterSize_sup_of_linearDisjoint KαM LM hLD_norm,
      ← extensionClusterSize_algEquiv eKα, hcs_Kα, ← eL.toLinearEquiv.finrank_eq]
  exact ⟨g, hg_irr, hg_deg, hg_pcs⟩

/-- Given an irreducible polynomial `f : K[X]` over a perfect field `K`, its splitting field
`K_f ≤ E`, and a finite Galois extension `L / K` inside `E` linearly disjoint from `K_f`, there
exists an irreducible `g : K[X]` of degree `f.natDegree * [L : K]` and polynomial cluster size
`polyClusterSize K f * [L : K]`. -/
theorem exists_irreducible_cluster_magnification [PerfectField K]
    {f : K[X]} (hf : Irreducible f)
    {Kf L : IntermediateField K E} [IsSplittingField K Kf f]
    [FiniteDimensional K L] [IsGalois K L] (hLD : Kf.LinearDisjoint L) :
    ∃ g : K[X], Irreducible g ∧ g.natDegree = f.natDegree * Module.finrank K L ∧
      polyClusterSize K g = polyClusterSize K f * Module.finrank K L := by
  obtain ⟨hspl_Kf, hKf_eq⟩ := (IntermediateField.isSplittingField_iff (p := f) (K := K) (F := Kf)
    (L := E)).mp inferInstance
  have hspl_E : (f.map (algebraMap K E)).Splits := by
    simpa [Polynomial.map_map] using hspl_Kf.map Kf.val.toRingHom
  have hLD' : (IntermediateField.adjoin K (f.rootSet E)).LinearDisjoint L := hKf_eq ▸ hLD
  exact exists_irreducible_cluster_magnification_of_splits hf hspl_E hLD'

end TheoremOne

section Benchmarks

open scoped Pointwise

/-- For any `n ≥ 1` and prime `p`, `X ^ n - C (p : ℚ) : ℚ[X]` is irreducible over `ℚ` by
Eisenstein's criterion at `p`. -/
theorem irreducible_X_pow_sub_C_prime {n p : ℕ} (hn : 1 ≤ n) [hp : Fact p.Prime] :
    Irreducible (X ^ n - C (p : ℚ) : ℚ[X]) := by
  have hn0 : n ≠ 0 := by omega
  let fZ : ℤ[X] := X ^ n - C (p : ℤ)
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_mem : (p : ℤ) ∈ P := Ideal.subset_span rfl
  have hp_notMem : (p : ℤ) ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨k, hk⟩
    have hdvd : (p ^ 2 : ℕ) ∣ p := by
      refine ⟨k.natAbs, ?_⟩
      have h := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul, pow_two] using h
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos hdvd
    have := hp.out.two_le
    nlinarith
  have hei : fZ.IsEisensteinAt P := TauCeti.isEisensteinAt_X_pow_sub_C hp_mem hp_notMem hn
  have hprime : P.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out))
  have hprim : fZ.IsPrimitive := (monic_X_pow_sub_C (p : ℤ) hn0).isPrimitive
  have hdeg0 : 0 < fZ.natDegree := by
    rw [natDegree_X_pow_sub_C]
    exact hn
  have hirrZ : Irreducible fZ := hei.irreducible hprime hprim hdeg0
  have hirrQ : Irreducible (fZ.map (algebraMap ℤ ℚ)) :=
    ((monic_X_pow_sub_C (p : ℤ) hn0).irreducible_iff_irreducible_map_fraction_map).mp hirrZ
  simpa [fZ] using hirrQ

/-- For any odd `n` and prime `p`, the irreducible polynomial `X ^ n - C (p : ℚ) : ℚ[X]` has
polynomial cluster size `1` (the field generated by any root embeds into `ℝ` and hence contains
only that root). -/
theorem polyClusterSize_X_pow_sub_C_prime_of_odd {n p : ℕ} (hn : Odd n) [hp : Fact p.Prime] :
    polyClusterSize ℚ (X ^ n - C (p : ℚ) : ℚ[X]) = 1 := by
  let f : ℚ[X] := X ^ n - C (p : ℚ)
  have hf : Irreducible f := irreducible_X_pow_sub_C_prime hn.pos
  have hsep : f.Separable := PerfectField.separable_of_irreducible hf
  have hspl : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
  have hpos : 0 < Fintype.card (f.rootSet f.SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hspl]
    exact hf.natDegree_pos
  obtain ⟨⟨α, hα_root⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hα_aev : aeval α f = 0 := (mem_rootSet.mp hα_root).2
  have hα_int : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα_aev⟩
  have hmin : minpoly ℚ α = f :=
    (minpoly.eq_of_irreducible_of_monic hf hα_aev (monic_X_pow_sub_C (p : ℚ) hn.pos.ne')).symm
  let r : ℝ := (p : ℝ) ^ ((1 : ℝ) / n)
  have hr_pow : r ^ n = (p : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.pos.ne'), Real.rpow_one]
  have hr_aev : aeval r (minpoly ℚ α) = 0 := by
    rw [hmin]
    simp [f, hr_pow]
  let φ₀ : AdjoinRoot (minpoly ℚ α) →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ ℝ) r (by
      simpa [aeval_def] using hr_aev)
  let φ : ℚ⟮α⟯ →ₐ[ℚ] ℝ := φ₀.comp (adjoinRootEquivAdjoin ℚ hα_int).symm.toAlgHom
  have hφα : φ ⟨α, mem_adjoin_simple_self ℚ α⟩ = r := by
    change φ₀ ((adjoinRootEquivAdjoin ℚ hα_int).symm (AdjoinSimple.gen ℚ α)) = r
    rw [← adjoinRootEquivAdjoin_apply_root ℚ hα_int, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hcl_eq : rootCluster ℚ f α = {α} := by
    ext β
    rw [mem_rootCluster_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hβ_root, hβ_mem⟩
      have hβ_aev : aeval β f = 0 := (mem_rootSet.mp hβ_root).2
      have hβ_pow : (⟨β, hβ_mem⟩ : ℚ⟮α⟯) ^ n = algebraMap ℚ ℚ⟮α⟯ (p : ℚ) := by
        apply ℚ⟮α⟯.val.injective
        change β ^ n = (p : f.SplittingField)
        simpa [f, sub_eq_zero] using hβ_aev
      have hφβ_pow : (φ ⟨β, hβ_mem⟩) ^ n = r ^ n := by
        rw [← map_pow, hβ_pow, AlgHom.commutes, hr_pow]
        simp
      have hpow_eq : (φ ⟨β, hβ_mem⟩) ^ n = (φ ⟨α, mem_adjoin_simple_self ℚ α⟩) ^ n := by
        rw [hφβ_pow, hφα]
      have hφβ_eq : φ ⟨β, hβ_mem⟩ = φ ⟨α, mem_adjoin_simple_self ℚ α⟩ :=
        (hn.strictMono_pow (R := ℝ)).injective hpow_eq
      exact congrArg Subtype.val (φ.injective hφβ_eq)
    · intro hβα
      rw [hβα]
      exact ⟨hα_root, mem_adjoin_simple_self ℚ α⟩
  rw [← rootClusterSize_eq_polyClusterSize_of_splits hf hspl hα_root, rootClusterSize_def, hcl_eq,
    Set.ncard_singleton]

/-- Explicit degree-9 polynomial `X ^ 9 - 9 * X ^ 7 - 9 * X ^ 6 + 27 * X ^ 5 - 54 * X ^ 3 -
81 * X ^ 2 + 81 * X + 27 : ℚ[X]`, obtained by magnifying `X ^ 3 - 2` by `X ^ 3 - 3 * X - 1`. -/
@[nolint defsWithUnderscore]
def magnifiedCubicRow2Poly : ℚ[X] :=
  X ^ 9 - 9 * X ^ 7 - 9 * X ^ 6 + 27 * X ^ 5 - 54 * X ^ 3 - 81 * X ^ 2 + 81 * X + 27

/-- Definitional characterization of `magnifiedCubicRow2Poly`. -/
theorem magnifiedCubicRow2Poly_def :
    magnifiedCubicRow2Poly =
      X ^ 9 - 9 * X ^ 7 - 9 * X ^ 6 + 27 * X ^ 5 - 54 * X ^ 3 - 81 * X ^ 2 + 81 * X + 27 := by
  rw [magnifiedCubicRow2Poly]

private lemma monic_magnifiedCubicRow2Poly : magnifiedCubicRow2Poly.Monic := by
  rw [magnifiedCubicRow2Poly_def]
  monicity!

/-- `magnifiedCubicRow2Poly` has degree `9`. -/
theorem natDegree_magnifiedCubicRow2Poly : magnifiedCubicRow2Poly.natDegree = 9 := by
  rw [magnifiedCubicRow2Poly_def]
  compute_degree!

private lemma eval_magnifiedCubicRow2Poly_add {E : Type*} [Field E] [Algebra ℚ E] {α β : E}
    (hα : α ^ 3 = 2) (hβ : β ^ 3 = 3 * β + 1) :
    aeval (α + β) magnifiedCubicRow2Poly = 0 := by
  have hα3 : α ^ 3 = 2 := hα
  have hα4 : α ^ 4 = 2 * α := by rw [pow_succ, hα3]
  have hα5 : α ^ 5 = 2 * α ^ 2 := by rw [pow_succ, hα4]; ring
  have hα6 : α ^ 6 = 4 := by rw [pow_succ, hα5]; ring_nf; rw [hα3]; ring
  have hα7 : α ^ 7 = 4 * α := by rw [pow_succ, hα6]
  have hα8 : α ^ 8 = 4 * α ^ 2 := by rw [pow_succ, hα7]; ring
  have hα9 : α ^ 9 = 8 := by rw [pow_succ, hα8]; ring_nf; rw [hα3]; ring
  have hβ3 : β ^ 3 = 3 * β + 1 := hβ
  have hβ4 : β ^ 4 = 3 * β ^ 2 + β := by rw [pow_succ, hβ3]; ring
  have hβ5 : β ^ 5 = β ^ 2 + 9 * β + 3 := by rw [pow_succ, hβ4]; ring_nf; rw [hβ3]; ring
  have hβ6 : β ^ 6 = 9 * β ^ 2 + 6 * β + 1 := by rw [pow_succ, hβ5]; ring_nf; rw [hβ3]; ring
  have hβ7 : β ^ 7 = 6 * β ^ 2 + 28 * β + 9 := by rw [pow_succ, hβ6]; ring_nf; rw [hβ3]; ring
  have hβ8 : β ^ 8 = 28 * β ^ 2 + 27 * β + 6 := by rw [pow_succ, hβ7]; ring_nf; rw [hβ3]; ring
  have hβ9 : β ^ 9 = 27 * β ^ 2 + 90 * β + 28 := by rw [pow_succ, hβ8]; ring_nf; rw [hβ3]; ring
  rw [magnifiedCubicRow2Poly_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
  ring_nf
  rw [hα9, hα8, hα7, hα6, hα5, hα4, hα3, hβ9, hβ8, hβ7, hβ6, hβ5, hβ4, hβ3]
  ring

private lemma linearDisjoint_cubic_row2 :
    (IntermediateField.adjoin ℚ ((X ^ 3 - 2 : ℚ[X]).rootSet (AlgebraicClosure ℚ))).LinearDisjoint
      (IntermediateField.adjoin ℚ
        ((X ^ 3 - 3 * X - 1 : ℚ[X]).rootSet (AlgebraicClosure ℚ))) := by
  let E := AlgebraicClosure ℚ
  let f : ℚ[X] := X ^ 3 - 2
  let h : ℚ[X] := X ^ 3 - 3 * X - 1
  have hf_irr : Irreducible f := TauCeti.irreducible_X_pow_three_sub_two
  have hh_irr : Irreducible h := TauCeti.irreducible_X_pow_three_sub_three_mul_X_sub_one
  have hf_sep : f.Separable := PerfectField.separable_of_irreducible hf_irr
  have hh_sep : h.Separable := PerfectField.separable_of_irreducible hh_irr
  have hf_spl : (f.map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  have hh_spl : (h.map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  let Kf := IntermediateField.adjoin ℚ (f.rootSet E)
  let L := IntermediateField.adjoin ℚ (h.rootSet E)
  have : IsSplittingField ℚ Kf f := IntermediateField.adjoin_rootSet_isSplittingField hf_spl
  have : IsSplittingField ℚ L h := IntermediateField.adjoin_rootSet_isSplittingField hh_spl
  have : Normal ℚ Kf := Normal.of_isSplittingField f
  have : Normal ℚ L := Normal.of_isSplittingField h
  have : FiniteDimensional ℚ Kf := Polynomial.IsSplittingField.finiteDimensional Kf f
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L h
  have : Algebra.IsSeparable ℚ Kf := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable ℚ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ Kf := { }
  have : IsGalois ℚ L := { }
  have hfin_Kf : Module.finrank ℚ Kf = 6 := by
    let e : Kf ≃ₐ[ℚ] f.SplittingField := IsSplittingField.algEquiv Kf f
    rw [e.toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable hf_sep]
    exact TauCeti.natCard_gal_X_pow_three_sub_two
  have hfin_L : Module.finrank ℚ L = 3 := by
    let e : L ≃ₐ[ℚ] h.SplittingField := IsSplittingField.algEquiv L h
    rw [e.toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable hh_sep]
    exact TauCeti.natCard_gal_X_pow_three_sub_three_mul_X_sub_one
  rw [IntermediateField.linearDisjoint_comm]
  refine IntermediateField.LinearDisjoint.of_inf_eq_bot ?_
  have hdvd : Module.finrank ℚ ↥(L ⊓ Kf) ∣ 3 := by
    rw [← hfin_L]
    exact ⟨Module.finrank ↥(L ⊓ Kf) ↥(extendScalars (inf_le_left : L ⊓ Kf ≤ L)),
      (Module.finrank_mul_finrank ℚ ↥(L ⊓ Kf)
        ↥(extendScalars (inf_le_left : L ⊓ Kf ≤ L))).symm⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact IntermediateField.finrank_eq_one_iff.mp h1
  · exfalso
    have hL_le : L ≤ Kf := by
      have hinf_eq : L ⊓ Kf = L :=
        IntermediateField.eq_of_le_of_finrank_le inf_le_left (by rw [h3, hfin_L])
      exact hinf_eq ▸ inf_le_right
    let L' : IntermediateField ℚ Kf := L.comap Kf.val
    let eL : L ≃ₐ[ℚ] L' := equivComap hL_le
    have : IsGalois ℚ L' := (AlgEquiv.transfer_galois eL).mp inferInstance
    have hfin_L' : Module.finrank ℚ L' = 3 := by
      rw [← eL.toLinearEquiv.finrank_eq, hfin_L]
    let H : Subgroup Gal(Kf/ℚ) := L'.fixingSubgroup
    have hH_norm : H.Normal := @IsGalois.fixingSubgroup_normal_of_isGalois ℚ Kf _ _ _ L' _ _
    have hG_card : Nat.card Gal(Kf/ℚ) = 6 := by
      rw [IsGalois.card_aut_eq_finrank, hfin_Kf]
    have hH_idx : H.index = 3 := by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hfin_L']
    have hH_card : Nat.card H = 2 := by
      have hm := H.card_mul_index
      rw [hH_idx, hG_card] at hm
      omega
    have : Finite Gal(Kf/ℚ) := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨g, hg⟩ :=
      exists_prime_orderOf_dvd_card' (G := Gal(Kf/ℚ)) 3 (by rw [hG_card]; decide)
    let N : Subgroup Gal(Kf/ℚ) := Subgroup.zpowers g
    have hN_card : Nat.card N = 3 := by
      rw [Nat.card_zpowers, hg]
    have hN_idx : N.index = 2 := by
      have hm := N.card_mul_index
      rw [hN_card, hG_card] at hm
      omega
    have hN_norm : N.Normal := Subgroup.normal_of_index_eq_two hN_idx
    have hHN_bot : H ⊓ N = ⊥ :=
      Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_coprimes (by decide)
        (hH_card ▸ Subgroup.card_dvd_of_le inf_le_left)
        (hN_card ▸ Subgroup.card_dvd_of_le inf_le_right))
    have hHN_top : H ⊔ N = ⊤ := by
      have hdvd2 : 2 ∣ Nat.card ↥(H ⊔ N) := by
        rw [← hH_card]
        exact Subgroup.card_dvd_of_le le_sup_left
      have hdvd3 : 3 ∣ Nat.card ↥(H ⊔ N) := by
        rw [← hN_card]
        exact Subgroup.card_dvd_of_le le_sup_right
      have hdvd6 : 6 ∣ Nat.card ↥(H ⊔ N) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd2 hdvd3
      have hle6 : Nat.card ↥(H ⊔ N) ≤ 6 := by
        rw [← hG_card]
        exact Subgroup.card_le_card_group (H ⊔ N)
      have heq6 : Nat.card ↥(H ⊔ N) = 6 :=
        Nat.le_antisymm hle6 (Nat.le_of_dvd Nat.card_pos hdvd6)
      have hidx1 : (H ⊔ N).index = 1 := by
        have hm := (H ⊔ N).card_mul_index
        rw [heq6, hG_card] at hm
        omega
      exact Subgroup.index_eq_one.mp hidx1
    have hcomm_HN : ∀ a ∈ H, ∀ b ∈ N, a * b = b * a := by
      intro a ha b hb
      have hcomm : a * b * a⁻¹ * b⁻¹ ∈ H ⊓ N := by
        refine ⟨?_, ?_⟩
        · have h1 : (a * (b * a⁻¹ * b⁻¹)) ∈ H :=
            H.mul_mem ha (hH_norm.conj_mem _ (H.inv_mem ha) b)
          simpa [mul_assoc] using h1
        · exact N.mul_mem (hN_norm.conj_mem _ hb a) (N.inv_mem hb)
      rw [hHN_bot, Subgroup.mem_bot] at hcomm
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = 1 * (b * a) := by rw [hcomm]
        _ = b * a := one_mul _
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hH_cyc : IsCyclic H := isCyclic_of_prime_card hH_card
    have hH_comm : ∀ a₁ ∈ H, ∀ a₂ ∈ H, a₁ * a₂ = a₂ * a₁ := by
      intro a₁ ha₁ a₂ ha₂
      have hc := (IsCyclic.commGroup (α := H)).mul_comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      exact congrArg Subtype.val hc
    have hN_comm : ∀ b₁ ∈ N, ∀ b₂ ∈ N, b₁ * b₂ = b₂ * b₁ := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rw [← zpow_add, add_comm, zpow_add]
    have hG_comm : ∀ σ τ : Gal(Kf/ℚ), σ * τ = τ * σ := by
      have hmul : (H : Set Gal(Kf/ℚ)) * (N : Set Gal(Kf/ℚ)) = Set.univ := by
        rw [← Subgroup.mul_normal H N, hHN_top, Subgroup.coe_top]
      intro σ τ
      have hσ : σ ∈ (H : Set Gal(Kf/ℚ)) * (N : Set Gal(Kf/ℚ)) := hmul ▸ Set.mem_univ σ
      have hτ : τ ∈ (H : Set Gal(Kf/ℚ)) * (N : Set Gal(Kf/ℚ)) := hmul ▸ Set.mem_univ τ
      rcases hσ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases hτ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      calc (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
        _ = a₁ * (a₂ * b₁) * b₂ := by rw [hcomm_HN a₂ ha₂ b₁ hb₁]
        _ = (a₁ * a₂) * (b₁ * b₂) := by group
        _ = (a₂ * a₁) * (b₂ * b₁) := by rw [hH_comm a₁ ha₁ a₂ ha₂, hN_comm b₁ hb₁ b₂ hb₂]
        _ = a₂ * (a₁ * b₂) * b₁ := by group
        _ = a₂ * (b₂ * a₁) * b₁ := by rw [hcomm_HN a₁ ha₁ b₂ hb₂]
        _ = (a₂ * b₂) * (a₁ * b₁) := by group
    have hpos_f : 0 < Fintype.card (f.rootSet Kf) := by
      rw [Polynomial.card_rootSet_eq_natDegree hf_sep (IsSplittingField.splits Kf f)]
      exact hf_irr.natDegree_pos
    obtain ⟨⟨α₀, hα₀⟩⟩ := Fintype.card_pos_iff.mp hpos_f
    have hα₀_aev : aeval α₀ f = 0 := (mem_rootSet.mp hα₀).2
    have hα₀_int : IsIntegral ℚ α₀ := IsGalois.integral ℚ α₀
    have hmin_α₀ : minpoly ℚ α₀ = f :=
      (minpoly.eq_of_irreducible_of_monic hf_irr hα₀_aev
        (monic_X_pow_sub_C (2 : ℚ) (by decide))).symm
    have hKα_norm : ℚ⟮α₀⟯.fixingSubgroup.Normal :=
      ⟨fun n hn g ↦ by rw [hG_comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
    have : IsGalois ℚ ℚ⟮α₀⟯ := by
      rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮α₀⟯]
      exact IsGalois.of_fixedField_normal_subgroup ℚ⟮α₀⟯.fixingSubgroup
    have hpoly_eq3 : polyClusterSize ℚ f = 3 := by
      have hgen_top : (ℚ⟮AdjoinSimple.gen ℚ α₀⟯ : IntermediateField ℚ ↥ℚ⟮α₀⟯) = ⊤ := by
        refine eq_of_le_of_finrank_le le_top ?_
        rw [(IntermediateField.topEquiv :
          (⊤ : IntermediateField ℚ ↥ℚ⟮α₀⟯) ≃ₐ[ℚ] ↥ℚ⟮α₀⟯).toLinearEquiv.finrank_eq,
          adjoin.finrank (IsGalois.integral ℚ (AdjoinSimple.gen ℚ α₀)), minpoly_gen,
          adjoin.finrank hα₀_int]
      have hpcs := polyClusterSize_minpoly_eq_natDegree_of_isGalois (K := ℚ) (L := ℚ⟮α₀⟯)
        (α := AdjoinSimple.gen ℚ α₀) hgen_top
      have hmin_gen : minpoly ℚ (AdjoinSimple.gen ℚ α₀) = f := by
        rw [minpoly_gen, hmin_α₀]
      rw [hmin_gen] at hpcs
      rw [hpcs]
      dsimp only [f]
      compute_degree!
    have hpoly_eq1 : polyClusterSize ℚ f = 1 := by
      have h2 : (f : ℚ[X]) = X ^ 3 - C ((2 : ℕ) : ℚ) := by
        dsimp only [f]
        rw [Nat.cast_ofNat, Polynomial.C_ofNat]
      rw [h2]
      exact polyClusterSize_X_pow_sub_C_prime_of_odd (n := 3) (p := 2) (by decide)
    omega

private lemma exists_roots_row2_primitive :
    ∃ (α β : AlgebraicClosure ℚ),
      aeval α (X ^ 3 - 2 : ℚ[X]) = 0 ∧
      aeval β (X ^ 3 - 3 * X - 1 : ℚ[X]) = 0 ∧
      minpoly ℚ (α + β) = magnifiedCubicRow2Poly ∧
      polyClusterSize ℚ (minpoly ℚ (α + β)) = 3 := by
  let E := AlgebraicClosure ℚ
  let f : ℚ[X] := X ^ 3 - 2
  let h : ℚ[X] := X ^ 3 - 3 * X - 1
  have hf_irr : Irreducible f := TauCeti.irreducible_X_pow_three_sub_two
  have hh_irr : Irreducible h := TauCeti.irreducible_X_pow_three_sub_three_mul_X_sub_one
  have hf_sep : f.Separable := PerfectField.separable_of_irreducible hf_irr
  have hh_sep : h.Separable := PerfectField.separable_of_irreducible hh_irr
  have hf_spl : (f.map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  have hh_spl : (h.map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  let Kf := IntermediateField.adjoin ℚ (f.rootSet E)
  let L := IntermediateField.adjoin ℚ (h.rootSet E)
  have : IsSplittingField ℚ Kf f := IntermediateField.adjoin_rootSet_isSplittingField hf_spl
  have : IsSplittingField ℚ L h := IntermediateField.adjoin_rootSet_isSplittingField hh_spl
  have : Normal ℚ Kf := Normal.of_isSplittingField f
  have : Normal ℚ L := Normal.of_isSplittingField h
  have : FiniteDimensional ℚ Kf := Polynomial.IsSplittingField.finiteDimensional Kf f
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L h
  have : Algebra.IsSeparable ℚ Kf := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable ℚ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ Kf := { }
  have : IsGalois ℚ L := { }
  have hLD : Kf.LinearDisjoint L := linearDisjoint_cubic_row2
  have hpos_f : 0 < Fintype.card (f.rootSet E) := by
    rw [Polynomial.card_rootSet_eq_natDegree hf_sep hf_spl]
    exact hf_irr.natDegree_pos
  have hpos_h : 0 < Fintype.card (h.rootSet E) := by
    rw [Polynomial.card_rootSet_eq_natDegree hh_sep hh_spl]
    exact hh_irr.natDegree_pos
  obtain ⟨⟨α, hα_root⟩⟩ := Fintype.card_pos_iff.mp hpos_f
  obtain ⟨⟨β, hβ_root⟩⟩ := Fintype.card_pos_iff.mp hpos_h
  have hα_aev : aeval α f = 0 := (mem_rootSet.mp hα_root).2
  have hβ_aev : aeval β h = 0 := (mem_rootSet.mp hβ_root).2
  have hα_int : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp ⟨f, hf_irr.ne_zero, hα_aev⟩
  have hβ_int : IsIntegral ℚ β := isAlgebraic_iff_isIntegral.mp ⟨h, hh_irr.ne_zero, hβ_aev⟩
  have hmin_α : minpoly ℚ α = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr hα_aev
      (monic_X_pow_sub_C (2 : ℚ) (by decide))).symm
  have hmin_β : minpoly ℚ β = h :=
    (minpoly.eq_of_irreducible_of_monic hh_irr hβ_aev (by dsimp only [h]; monicity!)).symm
  have hfin_L : Module.finrank ℚ L = 3 := by
    let e : L ≃ₐ[ℚ] h.SplittingField := IsSplittingField.algEquiv L h
    rw [e.toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable hh_sep]
    exact TauCeti.natCard_gal_X_pow_three_sub_three_mul_X_sub_one
  have hL_eq : ℚ⟮β⟯ = L := by
    have hle : ℚ⟮β⟯ ≤ L := adjoin_simple_le_iff.mpr (subset_adjoin ℚ (h.rootSet E) hβ_root)
    have hh_deg : h.natDegree = 3 := by
      dsimp only [h]
      compute_degree!
    refine eq_of_le_of_finrank_le hle ?_
    rw [adjoin.finrank hβ_int, hmin_β, hfin_L, hh_deg]
  let M := Kf ⊔ L
  have : Normal ℚ M := IntermediateField.normal_sup ℚ E Kf L
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup Kf L
  have : Algebra.IsSeparable ℚ M := IntermediateField.isSeparable_sup ℚ E Kf L
  have : IsGalois ℚ M := { }
  have hα_Kf : α ∈ Kf := subset_adjoin ℚ (f.rootSet E) hα_root
  have hβ_L : β ∈ L := subset_adjoin ℚ (h.rootSet E) hβ_root
  have hα_M : α ∈ M := (le_sup_left : Kf ≤ M) hα_Kf
  have hβ_M : β ∈ M := (le_sup_right : L ≤ M) hβ_L
  have hα3 : α ^ 3 = 2 := by
    rw [show f = X ^ 3 - 2 from rfl, map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero] at hα_aev
    exact hα_aev
  have hβ3 : β ^ 3 = 3 * β + 1 := by
    rw [show h = X ^ 3 - 3 * X - 1 from rfl, map_sub, map_sub, map_pow, map_mul, map_ofNat,
      aeval_X, map_one, sub_eq_zero] at hβ_aev
    linear_combination hβ_aev
  have hprim : ℚ⟮α⟯ ⊔ L = ℚ⟮α + β⟯ := by
    apply le_antisymm
    · let Ksup : IntermediateField ℚ M := (ℚ⟮α⟯ ⊔ L).comap M.val
      let Ksum : IntermediateField ℚ M := ℚ⟮α + β⟯.comap M.val
      have hsub_fix : Ksum.fixingSubgroup ≤ Ksup.fixingSubgroup := by
        intro σ hσ
        rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
        have hfix_sum : (σ ⟨α + β, M.add_mem hα_M hβ_M⟩ : E) = α + β := by
          have := hσ ⟨α + β, M.add_mem hα_M hβ_M⟩ (mem_adjoin_simple_self ℚ (α + β))
          exact congrArg Subtype.val this
        let α₁ : E := (σ ⟨α, hα_M⟩ : E)
        let β₁ : E := (σ ⟨β, hβ_M⟩ : E)
        have hsum_eq : α₁ + β₁ = α + β := by
          calc α₁ + β₁ = ((σ ⟨α, hα_M⟩ + σ ⟨β, hβ_M⟩ : M) : E) := rfl
            _ = (σ ⟨α + β, M.add_mem hα_M hβ_M⟩ : E) := by rw [← map_add]; rfl
            _ = α + β := hfix_sum
        have hα₁_root : α₁ ∈ f.rootSet E := algEquiv_mem_rootSet σ hf_irr.ne_zero hα_aev
        have hβ₁_root : β₁ ∈ h.rootSet E := algEquiv_mem_rootSet σ hh_irr.ne_zero hβ_aev
        have hdiff_mem : α₁ - α ∈ Kf ⊓ L := by
          refine ⟨Kf.sub_mem (subset_adjoin ℚ (f.rootSet E) hα₁_root) hα_Kf, ?_⟩
          have heq : α₁ - α = β - β₁ := by linear_combination hsum_eq
          rw [heq]
          exact L.sub_mem hβ_L (subset_adjoin ℚ (h.rootSet E) hβ₁_root)
        have hdiff_bot : α₁ - α ∈ (⊥ : IntermediateField ℚ E) := hLD.inf_eq_bot ▸ hdiff_mem
        obtain ⟨q, hq⟩ := mem_bot.mp hdiff_bot
        have hα₁_eq : α₁ = α + algebraMap ℚ E q := by linear_combination -hq
        have hα₁3 : α₁ ^ 3 = 2 := by
          have ha := (mem_rootSet.mp hα₁_root).2
          rw [show f = X ^ 3 - 2 from rfl, map_sub, map_pow, aeval_X, map_ofNat,
            sub_eq_zero] at ha
          exact ha
        have hq_eq0 : q = 0 := by
          by_contra hq0
          have hmul : algebraMap ℚ E q * (3 * α ^ 2 + 3 * algebraMap ℚ E q * α +
              (algebraMap ℚ E q) ^ 2) = 0 := by
            linear_combination hα₁3 - hα3 - congrArg (· ^ 3) hα₁_eq
          have hqE0 : algebraMap ℚ E q ≠ 0 := (map_ne_zero (algebraMap ℚ E)).mpr hq0
          have hquad : aeval α (3 * X ^ 2 + C (3 * q) * X + C (q ^ 2)) = 0 := by
            simpa [map_add, map_mul, map_pow, map_ofNat] using
              (mul_eq_zero.mp hmul).resolve_left hqE0
          let pQ : ℚ[X] := 3 * X ^ 2 + C (3 * q) * X + C (q ^ 2)
          have hpQ0 : pQ ≠ 0 := by
            intro hp0
            have h0 : eval 0 pQ = q ^ 2 := by simp [pQ]
            have h0' : eval 0 pQ = 0 := by rw [hp0, eval_zero]
            exact hq0 (sq_eq_zero_iff.mp (h0.symm.trans h0'))
          have hdvd : minpoly ℚ α ∣ pQ := minpoly.dvd ℚ α hquad
          have hdeg_le : (minpoly ℚ α).natDegree ≤ pQ.natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hpQ0
          have hpQ_deg : pQ.natDegree ≤ 2 := by
            dsimp only [pQ]
            compute_degree!
          rw [hmin_α] at hdeg_le
          have hf_deg : f.natDegree = 3 := by
            dsimp only [f]
            compute_degree!
          omega
        have hα₁_fix : α₁ = α := by rw [hα₁_eq, hq_eq0, map_zero, add_zero]
        have hβ₁_fix : β₁ = β := by linear_combination hsum_eq - hα₁_fix
        let Fixσ : IntermediateField ℚ E :=
          (IntermediateField.fixedField (Subgroup.zpowers σ)).map M.val
        have hKα_le : ℚ⟮α⟯ ≤ Fixσ := by
          rw [adjoin_simple_le_iff]
          refine ⟨⟨α, hα_M⟩, (IntermediateField.mem_fixedField_iff _ _).mpr ?_, rfl⟩
          intro g hg
          have hstab : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(M/ℚ) (⟨α, hα_M⟩ : M) :=
            Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr (M.val.injective hα₁_fix))
          exact MulAction.mem_stabilizer_iff.mp (hstab hg)
        have hL_le : L ≤ Fixσ := by
          rw [← hL_eq, adjoin_simple_le_iff]
          refine ⟨⟨β, hβ_M⟩, (IntermediateField.mem_fixedField_iff _ _).mpr ?_, rfl⟩
          intro g hg
          have hstab : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(M/ℚ) (⟨β, hβ_M⟩ : M) :=
            Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr (M.val.injective hβ₁_fix))
          exact MulAction.mem_stabilizer_iff.mp (hstab hg)
        have hsup_le : ℚ⟮α⟯ ⊔ L ≤ Fixσ := sup_le hKα_le hL_le
        intro x hxKsup
        obtain ⟨y, hyFix, hyx⟩ := hsup_le hxKsup
        have hxy : x = y := M.val.injective hyx.symm
        rw [hxy]
        exact (IntermediateField.mem_fixedField_iff _ _).mp hyFix σ (Subgroup.mem_zpowers σ)
      have hle_M : Ksup ≤ Ksum := by
        rw [← IsGalois.fixedField_fixingSubgroup Ksup, ← IsGalois.fixedField_fixingSubgroup Ksum]
        exact IntermediateField.fixedField_le hsub_fix
      intro x hx
      have hxM : x ∈ M :=
        (sup_le ((adjoin_simple_le_iff.mpr hα_Kf).trans le_sup_left) le_sup_right) hx
      exact hle_M (show (⟨x, hxM⟩ : M) ∈ Ksup from hx)
    · rw [adjoin_simple_le_iff]
      exact (ℚ⟮α⟯ ⊔ L).add_mem
        ((le_sup_left : ℚ⟮α⟯ ≤ ℚ⟮α⟯ ⊔ L) (mem_adjoin_simple_self ℚ α))
        ((le_sup_right : L ≤ ℚ⟮α⟯ ⊔ L) hβ_L)
  obtain ⟨_, hdeg, _, _, hpoly⟩ :=
    cluster_magnification_of_primitive_sum hf_irr hf_spl hα_aev hLD hL_eq hprim
  have haev_g : aeval (α + β) magnifiedCubicRow2Poly = 0 :=
    eval_magnifiedCubicRow2Poly_add hα3 hβ3
  have hdvd : minpoly ℚ (α + β) ∣ magnifiedCubicRow2Poly := minpoly.dvd ℚ (α + β) haev_g
  have hmin_eq : minpoly ℚ (α + β) = magnifiedCubicRow2Poly := by
    have hf_deg : f.natDegree = 3 := by
      dsimp only [f]
      compute_degree!
    have hdeg_g : magnifiedCubicRow2Poly.natDegree ≤ (minpoly ℚ (α + β)).natDegree := by
      rw [natDegree_magnifiedCubicRow2Poly, hdeg, hf_deg, hfin_L]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (hα_int.add hβ_int)) monic_magnifiedCubicRow2Poly hdvd hdeg_g).symm
  have hpoly_f : polyClusterSize ℚ f = 1 := by
    have h2 : (f : ℚ[X]) = X ^ 3 - C ((2 : ℕ) : ℚ) := by
      dsimp only [f]
      rw [Nat.cast_ofNat, Polynomial.C_ofNat]
    rw [h2]
    exact polyClusterSize_X_pow_sub_C_prime_of_odd (n := 3) (p := 2) (by decide)
  rw [hpoly_f, hfin_L, one_mul] at hpoly
  exact ⟨α, β, hα_aev, hβ_aev, hmin_eq, hpoly⟩

/-- `magnifiedCubicRow2Poly` is irreducible over `ℚ`. -/
theorem irreducible_magnifiedCubicRow2Poly : Irreducible magnifiedCubicRow2Poly := by
  obtain ⟨α, β, hα, hβ, hmin, _⟩ := exists_roots_row2_primitive
  rw [← hmin]
  have hα_int : IsIntegral ℚ α :=
    isAlgebraic_iff_isIntegral.mp ⟨X ^ 3 - 2, TauCeti.irreducible_X_pow_three_sub_two.ne_zero, hα⟩
  have hβ_int : IsIntegral ℚ β :=
    isAlgebraic_iff_isIntegral.mp
      ⟨X ^ 3 - 3 * X - 1, TauCeti.irreducible_X_pow_three_sub_three_mul_X_sub_one.ne_zero, hβ⟩
  exact minpoly.irreducible (hα_int.add hβ_int)

/-- `magnifiedCubicRow2Poly` has polynomial cluster size `3` over `ℚ` (magnifying `X ^ 3 - 2` of
cluster size `1` by `X ^ 3 - 3 * X - 1` of degree `3`). -/
theorem polyClusterSize_magnifiedCubicRow2Poly :
    polyClusterSize ℚ magnifiedCubicRow2Poly = 3 := by
  obtain ⟨_, _, _, _, hmin, hpoly⟩ := exists_roots_row2_primitive
  rw [← hmin, hpoly]

end Benchmarks

end

end Papers.arxiv_2310_13880
