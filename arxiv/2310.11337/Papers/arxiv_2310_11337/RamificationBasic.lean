module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Widmer, "On the Northcott property
   for infinite extensions", arXiv:2310.11337, https://arxiv.org/abs/2310.11337, DOI:
   https://doi.org/10.2140/ent.2023.2.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.NorthcottProperty
public import Papers.arxiv_2310_11337.BoundedAbelianCompositum
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import PaperLib.NumberTheory.NumberField.NormValuation
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup

/-!
# Bombieri–Zannier's Basic Ramification Lemma and the Galois Cubic Set $K^{(3)}_G$

This module formalizes Section 3's foundational ramification results and the Galois cubic question
from Martin Widmer's *"On the Northcott property for infinite extensions"* (`arXiv:2310.11337`):

1. `largestRamifiedPrime` ($p_M$), the largest rational prime ramifying in a number field $M$.
2. Bombieri and Zannier's basic ramification lemma (`\label{lem: basic}`, L640–660):
   * Part 1 (`tendsto_largestRamifiedPrime_cofinite_atTop`): $p_M \to \infty$ as $M$ runs over
     finite subextensions $K \subseteq M \subseteq K^{(d)}_{ab}$, proved via bounded-exponent cyclic
     decomposition into extensions of degree $\le d!$ and Hermite's theorem.
   * Part 2 (`lem_basic_part_two`) and its Galois-closure extension to $K^{(d)}/K$
     (`ramificationIdx_dvd_factorial_of_le_boundedDegreeCompositum`, L795): for any prime $p > d$
     and prime ideal $\mathfrak{B}$ of $\mathcal{O}_M$ above $p$, tame inertia is cyclic and
     $e(\mathfrak{B} / \mathfrak{B} \cap \mathcal{O}_K) \mid d!$.
3. The Galois cubic set $K^{(3)}_G = \{ \alpha \in K^{(3)} \mid K(\alpha)/K \text{ is Galois} \}$
   (`galoisCubicElements`, L800–803), the inclusion $K^{(3)}_{ab} \subseteq K^{(3)}_G$, and the
   hereditary implication for Property (N).

## Main declarations

* `Papers.«arxiv-2310.11337».largestRamifiedPrime`,
  `Papers.«arxiv-2310.11337».largestRamifiedPrime_def`,
  `Papers.«arxiv-2310.11337».le_largestRamifiedPrime`.
* `Papers.«arxiv-2310.11337».tendsto_largestRamifiedPrime_cofinite_atTop`,
  `Papers.«arxiv-2310.11337».ramificationIdx_dvd_factorial_of_le_boundedDegreeCompositum`,
  `Papers.«arxiv-2310.11337».lem_basic_part_two`.
* `Papers.«arxiv-2310.11337».galoisCubicElements`,
  `Papers.«arxiv-2310.11337».galoisCubicElements_def`,
  `Papers.«arxiv-2310.11337».mem_galoisCubicElements_iff`,
  `Papers.«arxiv-2310.11337».boundedAbelianCompositum_three_subset_galoisCubicElements`,
  `Papers.«arxiv-2310.11337».hasPropertyN_boundedAbelianCompositum_three_of_galoisCubic`.

## Source correspondence

* `NforAb_rev.tex`:
  * Section 3 (`\label{lem: basic}`, L640–660; concluding remarks on $K^{(d)}$ and $K^{(3)}_G$,
    L795–803).
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField
open scoped AdicCompletionExtension NumberField Pointwise ValuativeRel

namespace Papers.arxiv_2310_11337

/-! ### Largest Ramified Prime, Bombieri–Zannier's Basic Lemma, and $K^{(3)}_G$ -/

section RamificationLemma

/-- The largest rational prime `p_M` that ramifies in a number field `M` (returning `0` when
`M = ℚ` has no ramified primes). -/
noncomputable def largestRamifiedPrime (M : Type*) [Field M] [NumberField M] : ℕ :=
  ((NumberField.finite_ramifiedPrimes (K := M)).toFinset).sup id

/-- Unfolding lemma for `largestRamifiedPrime`. -/
theorem largestRamifiedPrime_def (M : Type*) [Field M] [NumberField M] :
    largestRamifiedPrime M = ((NumberField.finite_ramifiedPrimes (K := M)).toFinset).sup id := by
  rw [largestRamifiedPrime]

/-- Any prime ramifying in `M` is at most `largestRamifiedPrime M`. -/
theorem le_largestRamifiedPrime {M : Type*} [Field M] [NumberField M] {p : ℕ}
    (hp : p ∈ NumberField.ramifiedPrimes M) : p ≤ largestRamifiedPrime M :=
  Finset.le_sup (f := id) ((NumberField.finite_ramifiedPrimes (K := M)).mem_toFinset.mpr hp)

private lemma exists_prime_liesOver_of_heightOne {K : Type*} [Field K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hne_bot : v.asIdeal.under ℤ ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact Ideal.under_ne_bot_of_algebraic_mem ha_ne ha_mem
      (Algebra.IsIntegral.isIntegral a).isAlgebraic
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
  have hz' : v.asIdeal.under ℤ = Ideal.span {z} := hz
  have hz_ne : z ≠ 0 := fun h0 ↦ hne_bot (by rw [hz', h0, Ideal.span_singleton_zero])
  have hpr : (Ideal.span {z}).IsPrime := by
    rw [← hz']
    exact v.isPrime.comap (algebraMap ℤ (𝓞 K))
  have hz_prime : Prime z := (Ideal.span_singleton_prime hz_ne).mp hpr
  refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.mp hz_prime, ⟨?_⟩⟩
  change Ideal.span {(z.natAbs : ℤ)} = v.asIdeal.under ℤ
  rw [hz', Ideal.span_singleton_eq_span_singleton]
  exact (Int.associated_natAbs z).symm

private lemma liesOver_prime_ramifiedPrimes_of_mem_ramifiedSupport
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ TauCeti.NumberField.ramifiedSupport K M) :
    ∃ p : ℕ, p.Prime ∧ v ∈ primesOverNat K p ∧ p ∈ NumberField.ramifiedPrimes M := by
  obtain ⟨p, hp, hplies⟩ := exists_prime_liesOver_of_heightOne v
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, mem_primesOverNat_iff.mpr hplies, ?_⟩
  rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp]
  rw [TauCeti.NumberField.mem_ramifiedSupport] at hv
  have hv_abs : p ∣ Ideal.absNorm v.asIdeal := by
    rw [absNorm_eq_pow_inertiaDegNat (mem_primesOverNat_iff.mpr hplies)]
    exact dvd_pow_self p (inertiaDegNat_pos (mem_primesOverNat_iff.mpr hplies)).ne'
  have hrel_abs : p ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) :=
    hv_abs.trans (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv))
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 K) (C := 𝓞 M)
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers M, Ideal.relNorm_int] at htower
  have hdvd_ideal : Ideal.span {(Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) : ℤ)} ∣
      Ideal.span {NumberField.discr M} := by
    rw [htower]
    exact dvd_mul_left _ _
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvd_ideal
  exact (Int.natCast_dvd_natCast.mpr hrel_abs).trans hdvd_ideal

/-- **Bombieri–Zannier basic lemma, Part 1** (`\label{lem: basic}`): as `M` runs over finite
subextensions of `boundedAbelianCompositum K Ω d` over `K`, `largestRamifiedPrime M` tends to
`∞` along `Filter.cofinite`. -/
theorem tendsto_largestRamifiedPrime_cofinite_atTop
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (d : ℕ) :
    Tendsto
      (fun M : {M : IntermediateField K Ω //
          FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} ↦
        have : NumberField M.1 := have := M.2.1; NumberField.of_module_finite K M.1
        largestRamifiedPrime M.1)
      Filter.cofinite Filter.atTop := by
  classical
  rw [tendsto_atTop]
  intro B
  rw [Filter.eventually_cofinite]
  let S_B : Finset (HeightOneSpectrum (𝓞 K)) :=
    ((Finset.range (B + 1)).filter Nat.Prime).biUnion (primesOverNat K)
  let FinExt : Set {F : IntermediateField K Ω // FiniteDimensional K F} :=
    {F : {F : IntermediateField K Ω // FiniteDimensional K F} |
      have : NumberField F.1 := have := F.2; NumberField.of_module_finite K F.1
      Module.finrank K F.1 ≤ d.factorial ∧ TauCeti.NumberField.ramifiedSupport K F.1 ⊆ S_B}
  have hFinExt : FinExt.Finite :=
    TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset Ω d.factorial S_B
  let _ : Fintype FinExt := hFinExt.fintype
  let GoodSub : Set {M : IntermediateField K Ω //
      FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} :=
    {M | ¬ B ≤ (have : NumberField M.1 := have := M.2.1; NumberField.of_module_finite K M.1
      largestRamifiedPrime M.1)}
  let mkField : Finset FinExt → IntermediateField K Ω := fun T ↦ ⨆ F ∈ T, F.1.1
  have hsub : GoodSub ⊆
      (fun M : {M : IntermediateField K Ω //
          FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} ↦ M.1) ⁻¹'
        Set.range mkField := by
    intro M hM
    rw [Set.mem_preimage, Set.mem_range]
    have : FiniteDimensional K M.1 := M.2.1
    have : IsAbelianGalois K M.1 :=
      isAbelianGalois_of_le_boundedAbelianCompositum M.2.2
    have hexp : Monoid.HasBoundedExponent Gal(M.1/K) d.factorial :=
      hasBoundedExponent_galoisGroup_of_le_boundedAbelianCompositum M.2.2
    obtain ⟨ι, _, H, _, _, hH_idx, hH_inf⟩ :=
      Group.exists_cyclic_iInf_eq_bot_of_isMulCommutative_of_hasBoundedExponent hexp
    have hfix : (⨆ i : ι, fixedField (H i)).fixingSubgroup = ⊥ := by
      rw [← le_bot_iff, ← hH_inf]
      exact le_iInf fun i ↦ by
        simpa [fixingSubgroup_fixedField] using
          fixingSubgroup_le (le_iSup (fun j ↦ fixedField (H j)) i)
    have htop : (⨆ i : ι, fixedField (H i)) = (⊤ : IntermediateField K M.1) := by
      rw [← IsGalois.fixedField_fixingSubgroup (⨆ i : ι, fixedField (H i)), hfix, fixedField_bot]
    let E : ι → {F : IntermediateField K Ω // FiniteDimensional K F} := fun i ↦
      let E_i := (fixedField (H i)).map M.1.val
      let eqv := (fixedField (H i)).equivMap M.1.val
      ⟨E_i, eqv.toLinearEquiv.finiteDimensional⟩
    have hE_in : ∀ i : ι, E i ∈ FinExt := fun i ↦ by
      let _ : FiniteDimensional K (E i).1 := (E i).2
      let _ : NumberField (E i).1 := NumberField.of_module_finite K (E i).1
      let _ : NumberField M.1 := NumberField.of_module_finite K M.1
      let eqv := (fixedField (H i)).equivMap M.1.val
      refine ⟨?_, ?_⟩
      · rw [← eqv.toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index,
          fixingSubgroup_fixedField]
        exact hH_idx i
      · have hE_le : (E i).1 ≤ M.1 := by
          rintro _ ⟨y, -, rfl⟩; exact y.2
        let _ : Algebra (E i).1 M.1 := (IntermediateField.inclusion hE_le).toRingHom.toAlgebra
        have : IsScalarTower K (E i).1 M.1 :=
          IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
        have hmono : TauCeti.NumberField.ramifiedSupport K (E i).1 ⊆
            TauCeti.NumberField.ramifiedSupport K M.1 :=
          TauCeti.NumberField.ramifiedSupport_mono K
        intro v hv
        obtain ⟨p, hp, hvp, hpM⟩ :=
          liesOver_prime_ramifiedPrimes_of_mem_ramifiedSupport (hmono hv)
        have hp_le : p ≤ largestRamifiedPrime M.1 := le_largestRamifiedPrime hpM
        have hp_lt : p < B + 1 := by
          change ¬ B ≤ largestRamifiedPrime M.1 at hM
          omega
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩,
          hvp⟩
    let T : Finset FinExt := Finset.univ.image (fun i : ι ↦ ⟨E i, hE_in i⟩)
    refine ⟨T, ?_⟩
    change (⨆ F ∈ T, F.1.1) = M.1
    refine le_antisymm (iSup₂_le fun F hF ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
      rintro y ⟨w, -, rfl⟩
      exact w.2
    · have htop_map : (⨆ i : ι, (E i).1) = M.1 := by
        refine le_antisymm (iSup_le fun i ↦ ?_) ?_
        · rintro y ⟨w, -, rfl⟩
          exact w.2
        · rintro y hy
          have hy_top : (⟨y, hy⟩ : M.1) ∈ (⨆ i : ι, fixedField (H i)) := by
            rw [htop]; trivial
          have hmem_map : y ∈ ((⨆ i : ι, fixedField (H i)).map M.1.val) :=
            ⟨⟨y, hy⟩, hy_top, rfl⟩
          rw [IntermediateField.map_iSup] at hmem_map
          exact hmem_map
      have hx' : x ∈ ⨆ i : ι, (E i).1 := htop_map.symm ▸ hx
      have hsup_eq : (⨆ i : ι, (E i).1) = ⨆ F ∈ T, F.1.1 := by
        refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun F hF ↦ ?_)
        · exact le_biSup (fun F : FinExt ↦ F.1.1)
            (show (⟨E i, hE_in i⟩ : FinExt) ∈ T from
              Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
          exact le_iSup (fun j : ι ↦ (E j).1) i
      rw [← hsup_eq]
      exact hx'
  have hinj_sub : Function.Injective (fun M : {M : IntermediateField K Ω //
      FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} ↦ M.1) :=
    fun _ _ h ↦ Subtype.ext h
  exact ((Set.finite_range mkField).preimage hinj_sub.injOn).subset hsub

/-- **Cyclicity of tame inertia (`NforAb_rev.tex`, L658–659)**: if `N / K` is a Galois extension
of number fields and `p` does not divide `|Gal(N/K)|`, then for any prime ideal `B` of `𝓞 N` lying
over `(p)`, the inertia subgroup `B.asIdeal.inertia Gal(N/K)` is cyclic. -/
theorem inertia_isCyclic_of_not_dvd_card
    {K N : Type*} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N]
    [IsGalois K N] {p : ℕ} (hndvd : ¬ p ∣ Nat.card Gal(N/K))
    (B : HeightOneSpectrum (𝓞 N)) (hBp : B.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    IsCyclic (B.asIdeal.inertia Gal(N/K)) := by
  classical
  let v := B.under (𝓞 K)
  have hvp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    change Ideal.span {(p : ℤ)} = v.asIdeal.under ℤ
    have hcomp : v.asIdeal.under ℤ = B.asIdeal.under ℤ := by
      simp only [Ideal.under_def, v, HeightOneSpectrum.under_asIdeal, Ideal.comap_comap,
        ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) (𝓞 N)]
    rw [hcomp, hBp.over]
  have hcard_inertia : Nat.card (B.asIdeal.inertia Gal(N/K)) = B.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(N/K) B.asIdeal
  have hdvd_gal : B.asIdeal.ramificationIdx (𝓞 K) ∣ Nat.card Gal(N/K) := by
    rw [← hcard_inertia]
    exact Subgroup.card_subgroup_dvd_card _
  have hndvd_ram : ¬ p ∣ B.asIdeal.ramificationIdx (𝓞 K) :=
    fun h ↦ hndvd (h.trans hdvd_gal)
  have hne_zero : ((B.asIdeal.ramificationIdx (𝓞 K) : ℕ) : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by
    intro h0
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h0
    have h_under : ((B.asIdeal.ramificationIdx (𝓞 K) : ℤ) : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      rw [hvp.over, Ideal.under_def, Ideal.mem_comap]
      simpa using h0
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp h_under
    exact hndvd_ram (Int.natCast_dvd_natCast.mp ⟨m, hm⟩)
  have hram1 : B.asIdeal.ramificationGroup Gal(N/K) 1 = ⊥ :=
    (HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_natCast_ramificationIdx_ne_zero v B).mpr
      hne_zero
  have htame : TauCeti.IsTamelyRamified (v.adicCompletion K) (B.adicCompletion N) :=
    (HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_isTamelyRamified v B).mp hram1
  have hloc1 : TauCeti.LocalFieldsRamification.lowerRamificationGroup
      (v.adicCompletion K) (B.adicCompletion N) 1 = ⊥ :=
    (TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified
      (v.adicCompletion K) (B.adicCompletion N)).mpr htame
  let G_loc := B.adicCompletion N ≃ₐ[v.adicCompletion K] B.adicCompletion N
  let L_loc := B.adicCompletion N
  let e_grad : TauCeti.LocalFieldsRamification.lowerRamificationGroup
      (v.adicCompletion K) (B.adicCompletion N) 0 ≃*
      TauCeti.IsLocalRing.RamificationGroupGraded G_loc 𝒪[L_loc] (0 : ℤ) := by
    have h1 : TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[L_loc] (0 + 1 : ℤ) = ⊥ := by
      simpa [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def] using hloc1
    have hsub_bot : (TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[L_loc] (0 + 1 : ℤ)).subgroupOf
        (TauCeti.IsLocalRing.ramificationGroup G_loc 𝒪[L_loc] (0 : ℤ)) = ⊥ := by
      rw [h1, Subgroup.bot_subgroupOf]
    exact (MulEquiv.subgroupCongr
      (TauCeti.LocalFieldsRamification.lowerRamificationGroup_def (v.adicCompletion K) L_loc
        0)).trans (QuotientGroup.quotientBot.symm.trans
          (QuotientGroup.quotientMulEquivOfEq hsub_bot.symm))
  have hcyc_loc : IsCyclic (TauCeti.LocalFieldsRamification.lowerRamificationGroup
      (v.adicCompletion K) (B.adicCompletion N) 0) :=
    e_grad.isCyclic.mpr (TauCeti.isCyclic_ramificationGroupGraded_zero L_loc G_loc)
  let D := MulAction.stabilizer Gal(N/K) B.asIdeal
  have hinj_decomp : Function.Injective (HeightOneSpectrum.decompositionHom v B) :=
    HeightOneSpectrum.decompositionHom_injective v B
  have hmap0 := HeightOneSpectrum.map_ramificationGroup_decompositionHom v B 0
  let e_loc : B.asIdeal.ramificationGroup D 0 ≃*
      TauCeti.LocalFieldsRamification.lowerRamificationGroup
        (v.adicCompletion K) (B.adicCompletion N) 0 :=
    (Subgroup.equivMapOfInjective _ _ hinj_decomp).trans (MulEquiv.subgroupCongr hmap0)
  have heq_glob : B.asIdeal.ramificationGroup Gal(N/K) 0 = B.asIdeal.inertia Gal(N/K) :=
    Ideal.ramificationGroup_zero _
  let e_glob : B.asIdeal.inertia Gal(N/K) ≃* B.asIdeal.ramificationGroup D 0 :=
    (MulEquiv.subgroupCongr heq_glob.symm).trans
      ((Subgroup.subgroupOfEquivOfLe (B.asIdeal.ramificationGroup_le_stabilizer 0)).symm.trans
        (MulEquiv.subgroupCongr (Ideal.ramificationGroup_subgroupOf _ 0 D)))
  exact (e_glob.trans e_loc).isCyclic.mpr hcyc_loc

/-- **Remark extending Lemma `lem: basic` Part 2 to `K^{(d)} / K`** (`NforAb_rev.tex` L795):
for any finite extension `M / K` inside `boundedDegreeCompositum K Ω d`, prime `p > d`, and prime
ideal `B` of `𝓞 M` lying above `p`, the ramification index `e(B / B ∩ 𝓞 K)` divides `d!`. -/
theorem ramificationIdx_dvd_factorial_of_le_boundedDegreeCompositum
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} {M : IntermediateField K Ω} [FiniteDimensional K M]
    (hM : M ≤ boundedDegreeCompositum K Ω d)
    {p : ℕ} (hp : p.Prime) (hpd : d < p)
    (B : HeightOneSpectrum (𝓞 M)) (hBp : B.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    let _ : NumberField M := NumberField.of_module_finite K M
    B.asIdeal.ramificationIdx (𝓞 K) ∣ d.factorial := by
  have : NumberField M := NumberField.of_module_finite K M
  let N := IntermediateField.normalClosure K M Ω
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K M Ω
  have : Normal K N := normalClosure.normal K M Ω
  have : IsGalois K N := ⟨⟩
  have : NumberField N := NumberField.of_module_finite K N
  have hN_le : N ≤ boundedDegreeCompositum K Ω d := by
    have : Normal K (boundedDegreeCompositum K Ω d) := normal_boundedDegreeCompositum d
    exact IntermediateField.normalClosure_le_iff_of_normal.mpr hM
  let _ : Algebra M N :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure M)).toRingHom.toAlgebra
  have : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨BN, hBN⟩ := HeightOneSpectrum.under_surjective (𝓞 M) (𝓞 N) B
  have hBN_lies : BN.asIdeal.LiesOver B.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hBN.symm⟩
  have hBN_p : BN.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans BN.asIdeal B.asIdeal (Ideal.span {(p : ℤ)})
  have hndvd : ¬ p ∣ Nat.card Gal(N/K) :=
    not_prime_dvd_card_galoisGroup_of_le_boundedDegreeCompositum hN_le hp hpd
  have hcyc : IsCyclic (BN.asIdeal.inertia Gal(N/K)) :=
    inertia_isCyclic_of_not_dvd_card hndvd BN hBN_p
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsCyclic.exists_generator (α := BN.asIdeal.inertia Gal(N/K))
  have hexp := exponent_galoisGroup_dvd_factorial_of_le_boundedDegreeCompositum hN_le
  have hg_pow : g ^ d.factorial = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g
  have hord_dvd : orderOf (⟨g, hg⟩ : BN.asIdeal.inertia Gal(N/K)) ∣ d.factorial :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext hg_pow)
  have hcard_eq : Nat.card (BN.asIdeal.inertia Gal(N/K)) = BN.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(N/K) BN.asIdeal
  have hord_eq_card : orderOf (⟨g, hg⟩ : BN.asIdeal.inertia Gal(N/K)) =
      Nat.card (BN.asIdeal.inertia Gal(N/K)) := by
    rw [← Nat.card_zpowers (⟨g, hg⟩ : BN.asIdeal.inertia Gal(N/K)),
      show Subgroup.zpowers (⟨g, hg⟩ : BN.asIdeal.inertia Gal(N/K)) = ⊤ from
        eq_top_iff.mpr fun x _ ↦ hgen x,
      Subgroup.card_top]
  have hBN_dvd : BN.asIdeal.ramificationIdx (𝓞 K) ∣ d.factorial := by
    rwa [← hcard_eq, ← hord_eq_card]
  have htower : BN.asIdeal.ramificationIdx (𝓞 K) =
      B.asIdeal.ramificationIdx (𝓞 K) * BN.asIdeal.ramificationIdx (𝓞 M) :=
    Ideal.ramificationIdx_tower B.asIdeal BN.asIdeal
  exact (dvd_mul_right (B.asIdeal.ramificationIdx (𝓞 K))
    (BN.asIdeal.ramificationIdx (𝓞 M))).trans (htower ▸ hBN_dvd)

/-- **Bombieri–Zannier basic lemma, Part 2** (`\label{lem: basic}`): if `M` is a number field
with `K ⊆ M ⊆ K^{(d)}_{ab}`, `p > d` is prime, and `B` is a prime ideal of `𝓞 M` over `p`, then
the ramification index `e(B / B ∩ 𝓞 K)` divides `d!`. -/
theorem lem_basic_part_two
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} {M : IntermediateField K Ω} [FiniteDimensional K M]
    (hM : M ≤ boundedAbelianCompositum K Ω d)
    {p : ℕ} (hp : p.Prime) (hpd : d < p)
    (B : HeightOneSpectrum (𝓞 M)) (hBp : B.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    let _ : NumberField M := NumberField.of_module_finite K M
    B.asIdeal.ramificationIdx (𝓞 K) ∣ d.factorial :=
  ramificationIdx_dvd_factorial_of_le_boundedDegreeCompositum
    (hM.trans (boundedAbelianCompositum_le_boundedDegreeCompositum d)) hp hpd B hBp

/-- The Galois cubic set $K^{(3)}_G = \{ \alpha \in K^{(3)} \mid K(\alpha)/K \text{ is Galois} \}$
(`NforAb_rev.tex`, Section 3, L801). -/
def galoisCubicElements (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] : Set Ω :=
  {α : Ω | α ∈ boundedDegreeCompositum K Ω 3 ∧ IsGalois K K⟮α⟯}

/-- Unfolding lemma for `galoisCubicElements`. -/
theorem galoisCubicElements_def (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] :
    galoisCubicElements K Ω = {α : Ω | α ∈ boundedDegreeCompositum K Ω 3 ∧ IsGalois K K⟮α⟯} := by
  rw [galoisCubicElements]

/-- Membership characterization for `galoisCubicElements`. -/
@[simp, grind =]
theorem mem_galoisCubicElements_iff {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {α : Ω} :
    α ∈ galoisCubicElements K Ω ↔ α ∈ boundedDegreeCompositum K Ω 3 ∧ IsGalois K K⟮α⟯ := by
  rw [galoisCubicElements_def]
  rfl

/-- Inside any extension `Ω / K`, every element of `K^{(3)}_{ab}` generates a Galois subextension
of `K` and therefore lies in `galoisCubicElements K Ω`. -/
theorem boundedAbelianCompositum_three_subset_galoisCubicElements
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] :
    (boundedAbelianCompositum K Ω 3 : Set Ω) ⊆ galoisCubicElements K Ω := by
  intro α hα
  have hle : K⟮α⟯ ≤ boundedAbelianCompositum K Ω 3 :=
    IntermediateField.adjoin_simple_le_iff.mpr hα
  have hab : IsAbelianGalois K K⟮α⟯ := isAbelianGalois_of_le_boundedAbelianCompositum hle
  exact ⟨boundedAbelianCompositum_le_boundedDegreeCompositum 3 hα, hab.toIsGalois⟩

/-- If `K^{(3)}_G` (`galoisCubicElements K Ω`) satisfies Property (N), then `K^{(3)}_{ab}`
satisfies Property (N) (`NforAb_rev.tex`, L802–803). -/
theorem hasPropertyN_boundedAbelianCompositum_three_of_galoisCubic
    {K Ω : Type*} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (h : Field.HasPropertyN (galoisCubicElements K Ω)) :
    Field.HasPropertyN (boundedAbelianCompositum K Ω 3 : Set Ω) :=
  h.subset (boundedAbelianCompositum_three_subset_galoisCubicElements K Ω)

end RamificationLemma

end Papers.arxiv_2310_11337
