module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Yang, Pengfei He, Juntao Wang, "On
   profiniteness and Hausdorffness of topological residuated lattices", arXiv:2302.11333,
   https://arxiv.org/abs/2302.11333. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2302_11333.LinearTopology

/-!
# Compactness, Krull Dimension, and Existence of Hausdorff Residuated Lattices

This module formalizes the second half of Section 5 (*The existence of Hausdorff topological
residuated lattices*, `main.tex:802-903`) of Jiang Yang, Pengfei He, and Juntao Wang, *On
profiniteness and Hausdorffness of topological residuated lattices* (`arXiv:2302.11333v1`).

## Main declarations

- `lem_5_10_filter_open_closed_coset_iff`,
  `thm_5_11_compact_isOpen_filter_iff_isClosed_finiteIndex`,
  `prop_5_12_finitelyApproximable_of_compact_t2_global`, `prop_5_12_hypotheses_nonvacuous`:
  openness/closedness of filter cosets, the compact clopen/finite-index filter
  characterization, finite approximability from compact Hausdorff global filter
  topologies, and an infinite witness (`Godel (WithTop ℕ)`) satisfying all
  hypotheses of Proposition `\label{7.21}`.
- `thm_5_13_subdirectlyIrreducible_iff_greatest_nonDiscrete_zltrl`: characterization of subdirect
  irreducibility under `DCC` via existence of a greatest non-discrete zero-dimensional linear
  topological residuated lattice.
- `rlDimension`, `def_5_14_rlDimension_nonneg`,
  `prop_5_15_no_nonDiscrete_t2_zltrl_of_subdirectlyIrreducible`: Krull dimension of prime filters
  and non-existence of non-discrete Hausdorff zero-dimensional linear topologies on subdirectly
  irreducible residuated lattices.
- `BoolProdGodelOmegaPlusTwo`, `not_thm_5_16_exists_nonDiscrete_t2_topRL`,
  `not_thm_5_16_nontrivial_exists_nonDiscrete_t2_topRL`, `thm_5_16_hypotheses_nonvacuous`,
  `thm_5_16_of_prime_filterSystem_sInf_eq_bot`, `thm_5_16_of_strictAnti_prime_sInf_eq_bot`:
  disproofs of unconditional Hausdorff-existence from infinite Krull dimension on
  `Bool × Godel (WithTop (WithTop ℕ))` (with and without `[Nontrivial L]`), paired
  with the positive prime-filter-system and descending-prime-chain existence theorems.
- `godelUpperOpenFilter`, `unitIntervalFilterSystem`, `ex_5_8_unitInterval_filterSystem`,
  `godelUpperOpenFilter_coset_eq`, `not_godelUpperOpenFilter_coset_eq_Ioc`,
  `upperHalfOpenUnitTopology`, `upperHalfOpenUnitTopology_eq_induced_sorgenfrey`,
  `ex_5_17_unitInterval_sorgenfrey`: Gödel `[0, 1]` filter system
  `\mathcal{F} = {(a, 1] | a ∈ [0, 1)}` and identification of its
  upper-limit topology with the Sorgenfrey subspace topology.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.11333v1`, `main.tex:802-903`):
- `\label{4.5}` (`main.tex:802-815`): `godelUpperOpenFilter`, `unitIntervalFilterSystem`,
  `ex_5_8_unitInterval_filterSystem`.
- `\label{7.19}` (`main.tex:832-839`): `lem_5_10_filter_open_closed_coset_iff`.
- `\label{7.20}` (`main.tex:844-853`): `isOpen_filter_iff_isClosed_finiteIndex_of_compact`,
  `thm_5_11_compact_isOpen_filter_iff_isClosed_finiteIndex`.
- `\label{7.21}` (`main.tex:855-861`): `prop_5_12_finitelyApproximable_of_compact_t2_global`,
  `prop_5_12_hypotheses_nonvacuous`.
- `\label{7.22}` (`main.tex:863-869`):
  `thm_5_13_subdirectlyIrreducible_iff_greatest_nonDiscrete_zltrl`.
- `\label{7.23}` (`main.tex:872-875`): `rlDimension`, `def_5_14_rlDimension_nonneg`.
- `\label{7.24}` (`main.tex:877-883`):
  `prop_5_15_no_nonDiscrete_t2_zltrl_of_subdirectlyIrreducible`.
- `\label{7.25}` (`main.tex:885-895`): `not_thm_5_16_exists_nonDiscrete_t2_topRL`,
  `not_thm_5_16_nontrivial_exists_nonDiscrete_t2_topRL`, `thm_5_16_hypotheses_nonvacuous`,
  `thm_5_16_of_prime_filterSystem_sInf_eq_bot`, `thm_5_16_of_strictAnti_prime_sInf_eq_bot`.
- `\label{7.26}` (`main.tex:897-903`): `godelUpperOpenFilter_coset_eq`,
  `not_godelUpperOpenFilter_coset_eq_Ioc`, `upperHalfOpenUnitTopology`,
  `upperHalfOpenUnitTopology_eq_induced_sorgenfrey`, `ex_5_17_unitInterval_sorgenfrey`.

## Formalization Notes

1. Proposition `\label{7.24}` (`main.tex:877-883`) cites Corollary `\label{7.15}` in its proof, but
   holds unconditionally for all Hausdorff linear topological residuated lattices via
   `hasBasis_nhds_one_openFilterSet`
   (`prop_5_15_no_nonDiscrete_t2_zltrl_of_subdirectlyIrreducible`).
2. In Theorem `\label{7.25}` (`main.tex:885-895`), non-subdirect-irreducibility and infinite Krull
   dimension do not suffice to construct a non-discrete Hausdorff topological residuated lattice: on
   `Bool × Godel (WithTop (WithTop ℕ))`, every Hausdorff topological residuated-lattice topology is
   discrete because `{1}` is cut out as the intersection of preimages under two 2-valued continuous
   join translations (`not_thm_5_16_exists_nonDiscrete_t2_topRL`). Existence holds whenever `L`
   admits a filter system (for example a strictly decreasing chain) of non-`⊥` prime filters whose
   infimum is `⊥` (`thm_5_16_of_prime_filterSystem_sInf_eq_bot`).
3. In Example `\label{7.26}` (`main.tex:901`), for `x > a` in Gödel `[0, 1]`, the congruence class
   `x / (a, 1]` equals the entire upper interval `(a, 1]` (matching the basis description in the
   second half of `main.tex:901`), rather than `(a, x]` when `x < 1`
   (`godelUpperOpenFilter_coset_eq`, `not_godelUpperOpenFilter_coset_eq_Ioc`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11333

open ResiduatedLattice Set Topology
open scoped Topology

universe u

section CompactnessAndFiniteApproximability

/-- Lemma `\label{7.19}` (`main.tex:832-834`): in any topological residuated lattice `(L, τ)`, a
filter `F` is open (respectively, closed) if and only if every coset `a / F` is open (respectively,
closed). -/
theorem lem_5_10_filter_open_closed_coset_iff {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] [TopologicalSpace L] (hL : IsTopologicalRL L) (F : RLFilter L) :
    (IsOpen (F : Set L) ↔ ∀ a : L, IsOpen (F.coset a)) ∧
    (IsClosed (F : Set L) ↔ ∀ a : L, IsClosed (F.coset a)) :=
  ⟨hL.isOpen_filter_iff_forall_coset F, hL.isClosed_filter_iff_forall_coset F⟩

private lemma quotientRL_mk_eq_iff_mem_coset {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] (G : RLFilter L) (x y : L) :
    QuotientRL.mk G.toCon y = QuotientRL.mk G.toCon x ↔ y ∈ G.coset x := by
  rw [QuotientRL.mk_eq_mk_iff, RLFilter.mem_coset_iff_mem_cTheta, RLFilter.toCon_def]
  exact ⟨G.toCon.isLatticeCongruence.symm, G.toCon.isLatticeCongruence.symm⟩

/-- General form of Theorem `\label{7.20}`: in any compact topological residuated lattice `(L, τ)`,
a filter `G` is open if and only if `G` is closed and `QuotientRL G.toCon` is finite. -/
theorem isOpen_filter_iff_isClosed_finiteIndex_of_compact {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] [TopologicalSpace L] [CompactSpace L]
    (hL : IsTopologicalRL L) (G : RLFilter L) :
    IsOpen (G : Set L) ↔ IsClosed (G : Set L) ∧ Finite (QuotientRL G.toCon) := by
  constructor
  · intro hG_open
    have hcl : IsClosed (G : Set L) := (hL.isClopen_of_isOpen_filter hG_open).1
    have hopen_cos : ∀ x : L, IsOpen (G.coset x) :=
      (hL.isOpen_filter_iff_forall_coset G).mp hG_open
    have hcov : (Set.univ : Set L) ⊆ ⋃ x : L, G.coset x :=
      fun y _ ↦ Set.mem_iUnion.mpr ⟨y, G.self_mem_coset y⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : L ↦ G.coset x) hopen_cos hcov
    refine ⟨hcl, Finite.of_surjective (fun x : t ↦ QuotientRL.mk G.toCon x.1) fun q ↦ ?_⟩
    induction q using Quotient.ind with | _ y =>
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
      exact ⟨⟨x, hxt⟩, ((quotientRL_mk_eq_iff_mem_coset G x y).mpr hyx).symm⟩
  · rintro ⟨hG_closed, hFin⟩
    let _ : Fintype (QuotientRL G.toCon) := Fintype.ofFinite (QuotientRL G.toCon)
    classical
    choose rep hrep using QuotientRL.mkRLHom_surjective G.toCon
    rw [← isClosed_compl_iff]
    have hcompl : (G : Set L)ᶜ =
        ⋃ q ∈ Finset.univ.filter (· ≠ QuotientRL.mk G.toCon 1), G.coset (rep q) := by
      ext y
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop]
      refine ⟨fun hyG ↦ ?_, fun ⟨q, hq_ne, hyq⟩ hyG ↦ ?_⟩
      · refine ⟨QuotientRL.mk G.toCon y, fun h1 ↦ hyG ?_, ?_⟩
        · change y ∈ (G : Set L)
          rw [← G.one_coset]
          exact (quotientRL_mk_eq_iff_mem_coset G 1 y).mp h1
        · exact (quotientRL_mk_eq_iff_mem_coset G (rep (QuotientRL.mk G.toCon y)) y).mp
            (hrep (QuotientRL.mk G.toCon y)).symm
      · have hy1 : QuotientRL.mk G.toCon y = QuotientRL.mk G.toCon 1 :=
          (quotientRL_mk_eq_iff_mem_coset G 1 y).mpr (G.one_coset.symm ▸ hyG)
        have hyq' : QuotientRL.mk G.toCon y = q :=
          ((quotientRL_mk_eq_iff_mem_coset G (rep q) y).mpr hyq).trans (hrep q)
        exact hq_ne (hyq'.symm.trans hy1)
    rw [hcompl]
    exact (Finset.univ.filter (· ≠ QuotientRL.mk G.toCon 1)).finite_toSet.isClosed_biUnion
      fun q _ ↦ (hL.isClosed_filter_iff_forall_coset G).mp hG_closed (rep q)

/-- Theorem `\label{7.20}` (`main.tex:844-846`): in a compact zero-dimensional linear topological
residuated lattice `(L, τ)`, a filter `G` is open if and only if `G` is closed of finite index. -/
theorem thm_5_11_compact_isOpen_filter_iff_isClosed_finiteIndex {L : Type*}
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L] [TopologicalSpace L]
    [CompactSpace L] (hzd : IsZeroDimLinearTopologicalRL L) (G : RLFilter L) :
    IsOpen (G : Set L) ↔ IsClosed (G : Set L) ∧ Finite (QuotientRL G.toCon) :=
  isOpen_filter_iff_isClosed_finiteIndex_of_compact hzd.1.1 G

/-- Proposition `\label{7.21}` (`main.tex:855-857`): if `ℱ(L) \ {{1}}` is a global system of filters
and `(L, 𝒯_{ℱ(L) \ {{1}}})` is compact and Hausdorff, then `L` is finitely approximable. -/
theorem prop_5_12_finitelyApproximable_of_compact_t2_global {L : Type u}
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
    (hglob : IsGlobalFilterSystem L)
    (hcomp : @CompactSpace L (filterSystemTopology hglob))
    (ht2 : @T2Space L (filterSystemTopology hglob)) :
    IsFinitelyApproximableRL L := by
  let _ : TopologicalSpace L := filterSystemTopology hglob
  have hzd : IsZeroDimLinearTopologicalRL L :=
    isZeroDimLinearTopologicalRL_filterSystemTopology hglob
  have hsub : globalNonTrivialFilters L ⊆ finiteIndexFilters L := fun F hF ↦ by
    have hopen : IsOpen (F : Set L) := by
      rw [← F.one_coset]
      exact (isClopen_coset_filterSystemTopology hglob hF 1).2
    exact ((thm_5_11_compact_isOpen_filter_iff_isClosed_finiteIndex hzd F).mp hopen).2
  have hsInf_glob : sInf (globalNonTrivialFilters L) = ⊥ :=
    (t2Space_filterSystemTopology_iff_sInf_eq_bot hglob).mp ht2
  have hsInf_fin : sInf (finiteIndexFilters L) = ⊥ :=
    le_bot_iff.mp ((sInf_le_sInf hsub).trans_eq hsInf_glob)
  exact ((thm_5_2_finitelyApproximable_iff_finiteIndexTopology_t2 L).1.trans
    (thm_5_2_finitelyApproximable_iff_finiteIndexTopology_t2 L).2).mpr hsInf_fin

/-- Infinite non-vacuity witness for Proposition `\label{7.21}`: `Godel (WithTop ℕ)` is infinite,
`ℱ(L) \ {{1}}` is a global system of filters, and `(Godel (WithTop ℕ), 𝒯_{ℱ(L) \ {{1}}})` is
simultaneously compact and Hausdorff (realizing the one-point compactification of `ℕ`). -/
theorem prop_5_12_hypotheses_nonvacuous :
    ∃ hglob : IsGlobalFilterSystem (Godel (WithTop ℕ)),
      Infinite (Godel (WithTop ℕ)) ∧
      @CompactSpace (Godel (WithTop ℕ)) (filterSystemTopology hglob) ∧
      @T2Space (Godel (WithTop ℕ)) (filterSystemTopology hglob) := by
  let G := Godel (WithTop ℕ)
  have hglob : IsGlobalFilterSystem G := isGlobalFilterSystem_godelWithTopNat
  have ht2 : @T2Space G (filterSystemTopology hglob) := by
    rw [t2Space_filterSystemTopology_iff_sInf_eq_bot hglob]
    refine le_bot_iff.mp fun ⟨x⟩ hx ↦ ?_
    have hx' : (⟨x⟩ : G) ∈ sInf (globalNonTrivialFilters G) := hx
    change (⟨x⟩ : G) ∈ (⊥ : RLFilter G)
    rw [RLFilter.mem_bot_iff_eq_one]
    by_cases hx_top : x = ⊤
    · exact Godel.ext hx_top
    · obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hx_top
      let Fk := godelUpperFilter ((k + 1 : ℕ) : WithTop ℕ)
      have hFk_ne : Fk ≠ ⊥ := fun hb ↦ by
        have hm : (⟨((k + 1 : ℕ) : WithTop ℕ)⟩ : G) ∈ (⊥ : RLFilter G) :=
          hb ▸ mem_godelUpperFilter_iff.mpr le_rfl
        exact WithTop.coe_ne_top (congrArg Godel.val (RLFilter.mem_bot_iff_eq_one.mp hm))
      have hmem := mem_godelUpperFilter_iff.mp (RLFilter.mem_sInf_iff.mp hx' Fk hFk_ne)
      exact absurd (Nat.cast_le.mp hmem) (by omega)
  have hcomp : @CompactSpace G (filterSystemTopology hglob) := by
    let _ : TopologicalSpace G := filterSystemTopology hglob
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hopen hcov ↦ ?_⟩
    classical
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (1 : G)))
    obtain ⟨F, hF_ne, hF_sub⟩ := (isOpen_filterSystemTopology_iff hglob).mp (hopen i₀) 1 hi₀
    rw [F.one_coset] at hF_sub
    obtain ⟨N, rfl⟩ := (eq_bot_or_exists_nat_godelUpperFilter F).resolve_left hF_ne
    choose idx hidx using fun j : Fin N ↦
      Set.mem_iUnion.mp (hcov (Set.mem_univ (⟨(j.1 : WithTop ℕ)⟩ : G)))
    refine ⟨insert i₀ (Finset.univ.image idx), fun ⟨x⟩ _ ↦ ?_⟩
    simp only [Set.mem_iUnion, exists_prop]
    by_cases hx_top : x = ⊤
    · subst hx_top
      exact ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
    · obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hx_top
      by_cases hk : k < N
      · let jk : Fin N := ⟨k, hk⟩
        exact ⟨idx jk, Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx
          (Finset.mem_univ jk)), hidx jk⟩
      · refine ⟨i₀, Finset.mem_insert_self _ _, hF_sub ?_⟩
        change (⟨(k : WithTop ℕ)⟩ : G) ∈ godelUpperFilter (N : WithTop ℕ)
        rw [mem_godelUpperFilter_iff]
        exact WithTop.coe_le_coe.mpr (not_lt.mp hk)
  exact ⟨hglob, Godel.infinite_withTop_nat, hcomp, ht2⟩

end CompactnessAndFiniteApproximability

section SubdirectIrreducibilityAndKrullDimension

/-- A simple filter topology `simpleFilterTopology F` is discrete if and only if `F = ⊥`. -/
@[simp]
theorem discreteTopology_simpleFilterTopology_iff {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {F : RLFilter L} :
    @DiscreteTopology L (simpleFilterTopology F) ↔ F = ⊥ := by
  rw [simpleFilterTopology_def, discreteTopology_filterSystemTopology_iff, Set.mem_singleton_iff,
    eq_comm]

/-- Theorem `\label{7.22}` (`main.tex:863-865`): for any nontrivial residuated lattice `L`
satisfying the descending chain condition, `L` is subdirectly irreducible if and only if `L` admits
a largest non-discrete zero-dimensional linear topological residuated lattice in `ZLTRL L`. -/
theorem thm_5_13_subdirectlyIrreducible_iff_greatest_nonDiscrete_zltrl {L : Type*}
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L] [Nontrivial L]
    (hdcc : SatisfiesFilterDCC L) :
    IsSubdirectlyIrreducible L ↔
      ∃ τ : ZLTRL L, IsGreatest {z : ZLTRL L | ¬ @DiscreteTopology L z.1} τ := by
  have hsurj : Function.Surjective (simpleZLTRLMap L) :=
    (thm_5_9_dcc_iff_surjective_simpleZLTRLMap L).mpr hdcc
  rw [isSubdirectlyIrreducible_iff_filters, and_iff_right ‹Nontrivial L›]
  constructor
  · intro hmin_ne
    let M : RLFilter L := sInf {F : RLFilter L | F ≠ ⊥}
    refine ⟨simpleZLTRLMap L M, ?_, fun z hz ↦ ?_⟩
    · change ¬ @DiscreteTopology L (simpleFilterTopology M)
      rwa [discreteTopology_simpleFilterTopology_iff]
    · obtain ⟨F, rfl⟩ := hsurj z
      have hF_ne : F ≠ ⊥ := by
        rwa [Set.mem_ofPred_eq, simpleZLTRLMap_val, discreteTopology_simpleFilterTopology_iff] at hz
      exact simpleZLTRLMap_le_iff.mpr (sInf_le hF_ne)
  · rintro ⟨τ, hτ_ndisc, hτ_max⟩
    obtain ⟨M, rfl⟩ := hsurj τ
    have hM_ne : M ≠ ⊥ := by
      rwa [Set.mem_ofPred_eq, simpleZLTRLMap_val,
        discreteTopology_simpleFilterTopology_iff] at hτ_ndisc
    have hM_le : M ≤ sInf {F : RLFilter L | F ≠ ⊥} := le_sInf fun F hF ↦ by
      have hz : simpleZLTRLMap L F ∈ {z : ZLTRL L | ¬ @DiscreteTopology L z.1} := by
        rwa [Set.mem_ofPred_eq, simpleZLTRLMap_val, discreteTopology_simpleFilterTopology_iff]
      exact simpleZLTRLMap_le_iff.mp (hτ_max hz)
    exact fun hbot ↦ hM_ne (le_bot_iff.mp (hM_le.trans_eq hbot))

/-- Definition `\label{7.23}` (`main.tex:872-874`): Krull dimension of a bounded commutative
integral residuated lattice `L`, defined as the supremum of lengths of strictly increasing chains of
prime filters in `RLPrimeSpec L`. -/
noncomputable def rlDimension (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : WithBot ℕ∞ :=
  ResiduatedLattice.rlKrullDim L

lemma rlDimension_def (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : rlDimension L = Order.krullDim (RLPrimeSpec L) := rfl

/-- On any nontrivial residuated lattice `L`, `0 ≤ rlDimension L`. -/
theorem def_5_14_rlDimension_nonneg (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] [Nontrivial L] : 0 ≤ rlDimension L :=
  Order.krullDim_nonneg

/-- General form of Proposition `\label{7.24}`: on a subdirectly irreducible residuated lattice,
every `T₁` (in particular Hausdorff) linear topological residuated-lattice topology is discrete
(proved directly via `hasBasis_nhds_one_openFilterSet`, without invoking `\label{7.15}`). -/
theorem discreteTopology_of_subdirectlyIrreducible_t1_linear {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] [τ : TopologicalSpace L] [T1Space L]
    (hsi : IsSubdirectlyIrreducible L) (hlin : IsLinearTopologicalRL L) :
    DiscreteTopology L := by
  obtain ⟨_, hmin_ne⟩ := isSubdirectlyIrreducible_iff_filters.mp hsi
  have hex : ∃ a : L, a ∈ sInf {F : RLFilter L | F ≠ ⊥} ∧ a ≠ 1 := by
    by_contra! hall
    apply hmin_ne
    exact le_bot_iff.mp fun x hx ↦ RLFilter.mem_bot_iff_eq_one.mpr (hall x hx)
  obtain ⟨a, ha_mem, ha_ne⟩ := hex
  have h1_nhds : ({a} : Set L)ᶜ ∈ 𝓝 (1 : L) :=
    isClosed_singleton.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.mpr ha_ne.symm)
  obtain ⟨F, hF_open, hF_sub⟩ :=
    (hasBasis_nhds_one_openFilterSet hlin.2).mem_iff.mp h1_nhds
  have hF_bot : F = ⊥ := by
    by_contra hF_ne
    exact Set.mem_compl_singleton_iff.mp
      (hF_sub (RLFilter.mem_sInf_iff.mp ha_mem F hF_ne)) rfl
  have hbot_open : IsOpen ((⊥ : RLFilter L) : Set L) := hF_bot ▸ hF_open
  rw [discreteTopology_iff_forall_isOpen]
  intro U
  have hU_eq : U = ⋃ x ∈ U, (⊥ : RLFilter L).coset x := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hy ↦ ⟨y, hy, (⊥ : RLFilter L).self_mem_coset y⟩, fun ⟨x, hxU, hyx⟩ ↦ ?_⟩
    rw [RLFilter.mem_coset_iff, RLFilter.mem_bot_iff_eq_one] at hyx
    have h₁ := CommResiduatedLattice.himp_eq_one_iff.mp
      (CommResiduatedLattice.mul_eq_one_iff.mp hyx).1
    have h₂ := CommResiduatedLattice.himp_eq_one_iff.mp
      (CommResiduatedLattice.mul_eq_one_iff.mp hyx).2
    rwa [le_antisymm h₂ h₁]
  rw [hU_eq]
  exact isOpen_biUnion fun x _ ↦ (hlin.1.isOpen_filter_iff_forall_coset ⊥).mp hbot_open x

/-- Proposition `\label{7.24}` (`main.tex:877-879`): if a residuated lattice `L` is subdirectly
irreducible, then it admits no non-discrete Hausdorff zero-dimensional linear topological
residuated lattice. -/
theorem prop_5_15_no_nonDiscrete_t2_zltrl_of_subdirectlyIrreducible {L : Type*}
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
    (hsi : IsSubdirectlyIrreducible L) :
    ¬ ∃ τ : ZLTRL L, @T2Space L τ.1 ∧ ¬ @DiscreteTopology L τ.1 := by
  rintro ⟨⟨τ, hzd⟩, ht2, hndisc⟩
  let _ : TopologicalSpace L := τ
  exact hndisc (discreteTopology_of_subdirectlyIrreducible_t1_linear hsi hzd.1)

end SubdirectIrreducibilityAndKrullDimension

section HausdorffExistenceAndCounterexample

/-- Product algebra `Bool × Godel (WithTop (WithTop ℕ))` (`2 × G(ω + 2)`), serving as a
non-subdirectly-irreducible residuated lattice of infinite Krull dimension whose every Hausdorff
topological residuated-lattice topology is discrete. -/
abbrev BoolProdGodelOmegaPlusTwo : Type :=
  Bool × Godel (WithTop (WithTop ℕ))

/-- `BoolProdGodelOmegaPlusTwo` is not subdirectly irreducible (it splits nontrivially as a direct
product via `(true, ⊥)` and `(false, ⊤)`). -/
theorem not_isSubdirectlyIrreducible_boolProdGodel :
    ¬ IsSubdirectlyIrreducible BoolProdGodelOmegaPlusTwo := by
  intro hsi
  have hdi := IsSubdirectlyIrreducible.isDirectlyIndecomposable hsi
  rw [isDirectlyIndecomposable_iff] at hdi
  let e : BoolProdGodelOmegaPlusTwo := (true, ⊥)
  let f : BoolProdGodelOmegaPlusTwo := (false, 1)
  have hcomp : IsComplementedIdempotent e := by
    refine ⟨f, Prod.ext rfl ?_, Prod.ext rfl ?_⟩
    · exact bot_sup_eq (1 : Godel (WithTop (WithTop ℕ)))
    · exact CommResiduatedLattice.mul_bot (1 : Godel (WithTop (WithTop ℕ)))
  rcases hdi.2 e hcomp with hbot | htop
  · exact Bool.false_ne_true (congrArg Prod.fst hbot).symm
  · have h2 : (⊥ : WithTop (WithTop ℕ)) = ⊤ :=
      congrArg (Godel.val ∘ Prod.snd) htop
    exact bot_ne_top h2

/-- `BoolProdGodelOmegaPlusTwo` has infinite Krull dimension (`rlDimension = ⊤`). -/
theorem rlDimension_boolProdGodel_eq_top :
    rlDimension BoolProdGodelOmegaPlusTwo = ⊤ := by
  let proj₂ : RLHom BoolProdGodelOmegaPlusTwo (Godel (WithTop (WithTop ℕ))) :=
    ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
  let level : ℕ → WithTop (WithTop ℕ) := fun n ↦ (((n + 1 : ℕ) : WithTop ℕ) : WithTop (WithTop ℕ))
  have hbot_lt : ∀ n : ℕ, (⊥ : WithTop (WithTop ℕ)) < level n := fun n ↦ by
    change (((0 : ℕ) : WithTop ℕ) : WithTop (WithTop ℕ)) <
      (((n + 1 : ℕ) : WithTop ℕ) : WithTop (WithTop ℕ))
    exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (Nat.zero_lt_succ n))
  let emb : ℕᵒᵈ ↪o RLPrimeSpec BoolProdGodelOmegaPlusTwo :=
    OrderEmbedding.ofMapLEIff
      (fun n ↦ RLPrimeSpec.comap proj₂
        ⟨godelUpperFilter (level (OrderDual.ofDual n)),
          isPrime_godelUpperFilter (hbot_lt (OrderDual.ofDual n))⟩)
      fun {n₁ n₂} ↦ by
        refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
        · have hm₁ : ((true, ⟨level (OrderDual.ofDual n₁)⟩) : BoolProdGodelOmegaPlusTwo) ∈
              RLPrimeSpec.comap proj₂
                ⟨godelUpperFilter (level (OrderDual.ofDual n₁)),
                  isPrime_godelUpperFilter (hbot_lt (OrderDual.ofDual n₁))⟩ := by
            change level (OrderDual.ofDual n₁) ≤ level (OrderDual.ofDual n₁)
            exact le_rfl
          have hm := h hm₁
          have hle : level (OrderDual.ofDual n₂) ≤ level (OrderDual.ofDual n₁) := hm
          exact Nat.succ_le_succ_iff.mp
            (WithTop.coe_le_coe.mp (WithTop.coe_le_coe.mp hle))
        · change level (OrderDual.ofDual n₂) ≤ x.2.val
          change level (OrderDual.ofDual n₁) ≤ x.2.val at hx
          have hmn : level (OrderDual.ofDual n₂) ≤ level (OrderDual.ofDual n₁) :=
            WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.succ_le_succ h))
          exact hmn.trans hx
  refine top_unique ?_
  have hle := Order.krullDim_le_of_orderEmbedding emb
  rw [Order.krullDim_orderDual, Order.krullDim_nat] at hle
  exact hle

/-- Every `T₁` (in particular Hausdorff) topological residuated-lattice topology on
`BoolProdGodelOmegaPlusTwo` is discrete. -/
theorem discreteTopology_of_t1_topRL_boolProdGodel
    (τ : TopologicalSpace BoolProdGodelOmegaPlusTwo)
    (_ : @T1Space BoolProdGodelOmegaPlusTwo τ)
    (hL : @IsTopologicalRL BoolProdGodelOmegaPlusTwo _ τ) :
    @DiscreteTopology BoolProdGodelOmegaPlusTwo τ := by
  let _ : TopologicalSpace BoolProdGodelOmegaPlusTwo := τ
  let d : BoolProdGodelOmegaPlusTwo := (false, 1)
  let c : BoolProdGodelOmegaPlusTwo := (true, ⟨((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))⟩)
  have hcont_d : Continuous (fun x : BoolProdGodelOmegaPlusTwo ↦ x ⊔ d) :=
    hL.continuous_sup.comp (continuous_id.prodMk continuous_const)
  have hcont_c : Continuous (fun x : BoolProdGodelOmegaPlusTwo ↦ x ⊔ c) :=
    hL.continuous_sup.comp (continuous_id.prodMk continuous_const)
  have hd_open : IsOpen ((fun x : BoolProdGodelOmegaPlusTwo ↦ x ⊔ d) ⁻¹' ({d} : Set _)ᶜ) :=
    isClosed_singleton.isOpen_compl.preimage hcont_d
  have hc_open : IsOpen ((fun x : BoolProdGodelOmegaPlusTwo ↦ x ⊔ c) ⁻¹' ({c} : Set _)ᶜ) :=
    isClosed_singleton.isOpen_compl.preimage hcont_c
  have hinter_eq :
      ((fun x : BoolProdGodelOmegaPlusTwo ↦ x ⊔ d) ⁻¹' ({d} : Set _)ᶜ) ∩
        ((fun x : BoolProdGodelOmegaPlusTwo ↦ x ⊔ c) ⁻¹' ({c} : Set _)ᶜ) =
      ((⊥ : RLFilter BoolProdGodelOmegaPlusTwo) : Set BoolProdGodelOmegaPlusTwo) := by
    ext ⟨b, ⟨v⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      SetLike.mem_coe, RLFilter.mem_bot_iff_eq_one]
    constructor
    · rintro ⟨hnd, hnc⟩
      have hb : b = true := by
        cases b with
        | true => rfl
        | false =>
          apply False.elim (hnd _)
          exact Prod.ext rfl (sup_eq_right.mpr le_top)
      have hv : v = ⊤ := by
        by_cases hv_top : v = ⊤
        · exact hv_top
        · obtain ⟨w, rfl⟩ := WithTop.ne_top_iff_exists.mp hv_top
          apply False.elim (hnc _)
          refine Prod.ext (by simp [c]) (Godel.ext ?_)
          have hsup_le : (⟨(w : WithTop (WithTop ℕ))⟩ : Godel (WithTop (WithTop ℕ))) ≤
              ⟨((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))⟩ :=
            WithTop.coe_le_coe.mpr le_top
          exact congrArg Godel.val (sup_eq_right.mpr hsup_le)
      subst hb hv
      rfl
    · intro h1
      obtain ⟨rfl, hv1⟩ := Prod.mk.inj h1
      have hv_top : v = ⊤ := congrArg Godel.val hv1
      subst hv_top
      refine ⟨fun hd ↦ Bool.false_ne_true (congrArg Prod.fst hd).symm, fun hc ↦ ?_⟩
      have htop_eq : (⊤ : WithTop (WithTop ℕ)) = ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) :=
        congrArg (Godel.val ∘ Prod.snd) hc
      exact WithTop.coe_ne_top htop_eq.symm
  have hbot_open : IsOpen ((⊥ : RLFilter BoolProdGodelOmegaPlusTwo) :
      Set BoolProdGodelOmegaPlusTwo) :=
    hinter_eq ▸ hd_open.inter hc_open
  rw [discreteTopology_iff_forall_isOpen]
  intro U
  have hU_eq : U = ⋃ x ∈ U, (⊥ : RLFilter BoolProdGodelOmegaPlusTwo).coset x := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hy ↦ ⟨y, hy, (⊥ : RLFilter BoolProdGodelOmegaPlusTwo).self_mem_coset y⟩,
      fun ⟨x, hxU, hyx⟩ ↦ ?_⟩
    rw [RLFilter.mem_coset_iff, RLFilter.mem_bot_iff_eq_one] at hyx
    have h₁ := CommResiduatedLattice.himp_eq_one_iff.mp
      (CommResiduatedLattice.mul_eq_one_iff.mp hyx).1
    have h₂ := CommResiduatedLattice.himp_eq_one_iff.mp
      (CommResiduatedLattice.mul_eq_one_iff.mp hyx).2
    rwa [le_antisymm h₂ h₁]
  rw [hU_eq]
  exact isOpen_biUnion fun x _ ↦ (hL.isOpen_filter_iff_forall_coset ⊥).mp hbot_open x

/-- Non-vacuity of the hypotheses of Theorem `\label{7.25}` (`main.tex:885-887`):
`BoolProdGodelOmegaPlusTwo` is not subdirectly irreducible and has infinite Krull dimension. -/
theorem thm_5_16_hypotheses_nonvacuous :
    ¬ IsSubdirectlyIrreducible BoolProdGodelOmegaPlusTwo ∧
    rlDimension BoolProdGodelOmegaPlusTwo = ⊤ :=
  ⟨not_isSubdirectlyIrreducible_boolProdGodel, rlDimension_boolProdGodel_eq_top⟩

/-- Disproof of Theorem `\label{7.25}` (`main.tex:885-887`, `arXiv:2302.11333v1`): a residuated
lattice that is not subdirectly irreducible and has infinite Krull dimension (`rlDimension L = ⊤`)
need not admit any non-discrete Hausdorff topological residuated-lattice topology. -/
theorem not_thm_5_16_exists_nonDiscrete_t2_topRL :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L],
        ¬ IsSubdirectlyIrreducible L →
        rlDimension L = ⊤ →
        ∃ τ : TopologicalSpace L,
          @IsTopologicalRL L _ τ ∧ @T2Space L τ ∧ ¬ @DiscreteTopology L τ) := by
  intro hall
  obtain ⟨τ, htopRL, ht2, hndisc⟩ := hall BoolProdGodelOmegaPlusTwo
    not_isSubdirectlyIrreducible_boolProdGodel rlDimension_boolProdGodel_eq_top
  let _ : TopologicalSpace BoolProdGodelOmegaPlusTwo := τ
  exact hndisc (discreteTopology_of_t1_topRL_boolProdGodel τ inferInstance htopRL)

/-- Disproof of Theorem `\label{7.25}` (`main.tex:885-887`, `arXiv:2302.11333v1`) with explicit
`[Nontrivial L]` assumption: `BoolProdGodelOmegaPlusTwo` is nontrivial, not subdirectly
irreducible, and has infinite Krull dimension, yet every Hausdorff topological residuated-lattice
topology on it is discrete. -/
theorem not_thm_5_16_nontrivial_exists_nonDiscrete_t2_topRL :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
        [Nontrivial L],
        ¬ IsSubdirectlyIrreducible L →
        rlDimension L = ⊤ →
        ∃ τ : TopologicalSpace L,
          @IsTopologicalRL L _ τ ∧ @T2Space L τ ∧ ¬ @DiscreteTopology L τ) := by
  intro hall
  have : Nontrivial BoolProdGodelOmegaPlusTwo :=
    ⟨⊥, ⊤, fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)⟩
  obtain ⟨τ, htopRL, ht2, hndisc⟩ := hall BoolProdGodelOmegaPlusTwo
    not_isSubdirectlyIrreducible_boolProdGodel rlDimension_boolProdGodel_eq_top
  let _ : TopologicalSpace BoolProdGodelOmegaPlusTwo := τ
  exact hndisc (discreteTopology_of_t1_topRL_boolProdGodel τ inferInstance htopRL)

/-- Positive existence theorem underlying the proof of Theorem `\label{7.25}` (`main.tex:892-894`):
if `L` admits a system of filters `Psys` consisting of non-`⊥` prime filters with `sInf Psys = ⊥`,
then `(L, filterSystemTopology hPsys)` is a non-discrete Hausdorff zero-dimensional linear
topological residuated lattice. -/
theorem thm_5_16_of_prime_filterSystem_sInf_eq_bot {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {Psys : Set (RLFilter L)}
    (hPsys : IsFilterSystem Psys) (hprime : ∀ P ∈ Psys, P.IsPrime ∧ P ≠ ⊥) (hsInf : sInf Psys = ⊥) :
    @IsZeroDimLinearTopologicalRL L _ (filterSystemTopology hPsys) ∧
    @T2Space L (filterSystemTopology hPsys) ∧
    ¬ @DiscreteTopology L (filterSystemTopology hPsys) := by
  refine ⟨isZeroDimLinearTopologicalRL_filterSystemTopology hPsys,
    (t2Space_filterSystemTopology_iff_sInf_eq_bot hPsys).mpr hsInf, ?_⟩
  rw [discreteTopology_filterSystemTopology_iff hPsys]
  exact fun hbot ↦ (hprime ⊥ hbot).2 rfl

/-- Sequence specialization of `thm_5_16_of_prime_filterSystem_sInf_eq_bot`: any strictly
decreasing sequence `P : ℕ → RLFilter L` of prime filters with `⨅ n, P n = ⊥` induces a
non-discrete Hausdorff zero-dimensional linear topological residuated lattice. -/
theorem thm_5_16_of_strictAnti_prime_sInf_eq_bot {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] (P : ℕ → RLFilter L)
    (hanti : StrictAnti P) (hprime : ∀ n, (P n).IsPrime) (hiInf : (⨅ n, P n) = ⊥) :
    ∃ hPsys : IsFilterSystem (Set.range P),
      @IsZeroDimLinearTopologicalRL L _ (filterSystemTopology hPsys) ∧
      @T2Space L (filterSystemTopology hPsys) ∧
      ¬ @DiscreteTopology L (filterSystemTopology hPsys) := by
  have hPsys : IsFilterSystem (Set.range P) :=
    ⟨⟨P 0, 0, rfl⟩, by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨P (max m n), ⟨max m n, rfl⟩, hanti.antitone (le_max_left m n),
        hanti.antitone (le_max_right m n)⟩⟩
  refine ⟨hPsys, thm_5_16_of_prime_filterSystem_sInf_eq_bot hPsys ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨hprime n, fun hbot ↦ ?_⟩
    have hlt : P (n + 1) < ⊥ := hbot ▸ hanti (Nat.lt_succ_self n)
    exact not_lt_bot hlt
  · rwa [sInf_range]

end HausdorffExistenceAndCounterexample

section UnitIntervalGodelExamples

private lemma unitInterval_val_bot : (⊥ : unitInterval).1 = 0 :=
  le_antisymm
    (Subtype.coe_le_coe.mpr (bot_le : (⊥ : unitInterval) ≤ ⟨0, le_rfl, zero_le_one⟩))
    (⊥ : unitInterval).2.1

private lemma unitInterval_val_top : (⊤ : unitInterval).1 = 1 :=
  le_antisymm (⊤ : unitInterval).2.2
    (Subtype.coe_le_coe.mpr (le_top : (⟨1, zero_le_one, le_rfl⟩ : unitInterval) ≤ ⊤))

/-- Half-open filter `(a, 1] = {x : Godel unitInterval | a < x.val}` for `a < ⊤` (`\label{4.5}`,
`main.tex:810`). -/
noncomputable def godelUpperOpenFilter (a : unitInterval) (ha : a < ⊤) :
    RLFilter (Godel unitInterval) where
  val := {x : Godel unitInterval | a < x.val}
  property := ⟨ha, fun _ _ hx hxy ↦ lt_of_lt_of_le hx hxy,
    fun x y hx hy ↦ by
      change (⟨a⟩ : Godel unitInterval) < x ⊓ y
      exact lt_inf_iff.mpr ⟨hx, hy⟩,
    fun x y hx hy ↦ by
      change a < (x * y).val
      rw [Godel.val_mul]
      exact lt_min hx hy⟩

@[simp]
lemma mem_godelUpperOpenFilter_iff {a : unitInterval} {ha : a < ⊤} {x : Godel unitInterval} :
    x ∈ godelUpperOpenFilter a ha ↔ a < x.val := Iff.rfl

/-- Filter system `ℱ = {(a, 1] | a ∈ [0, 1)}` on `Godel unitInterval` (`\label{4.5}`,
`main.tex:810`). -/
noncomputable def unitIntervalFilterSystem : Set (RLFilter (Godel unitInterval)) :=
  {F | ∃ (a : unitInterval) (ha : a < ⊤), F = godelUpperOpenFilter a ha}

/-- `unitIntervalFilterSystem` is a downward-directed system of filters closed under binary (hence
nonempty finite) intersections. -/
theorem isFilterSystem_unitInterval : IsFilterSystem unitIntervalFilterSystem := by
  have hbot_lt_top : (⊥ : unitInterval) < ⊤ := by
    rw [← Subtype.coe_lt_coe, unitInterval_val_bot, unitInterval_val_top]
    exact zero_lt_one
  refine ⟨⟨godelUpperOpenFilter ⊥ hbot_lt_top, ⊥, hbot_lt_top, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hmax : max a b < ⊤ := max_lt ha hb
  exact ⟨godelUpperOpenFilter (max a b) hmax, ⟨max a b, hmax, rfl⟩,
    fun x hx ↦ lt_of_le_of_lt (le_max_left a b) hx,
    fun x hx ↦ lt_of_le_of_lt (le_max_right a b) hx⟩

/-- Midpoint in `unitInterval` strictly between `a < ⊤` and `⊤`. -/
private noncomputable def unitIntervalMidpointTop (a : unitInterval) : unitInterval :=
  ⟨(a.1 + 1) / 2, by linarith [a.2.1], by linarith [a.2.2]⟩

private lemma lt_unitIntervalMidpointTop {a : unitInterval} (ha : a < ⊤) :
    a < unitIntervalMidpointTop a ∧ unitIntervalMidpointTop a < ⊤ := by
  have ha1 : a.1 < 1 := by
    rw [← unitInterval_val_top]
    exact Subtype.coe_lt_coe.mpr ha
  refine ⟨Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩
  · change a.1 < (a.1 + 1) / 2; linarith
  · rw [unitInterval_val_top]; change (a.1 + 1) / 2 < 1; linarith

/-- Example `\label{4.5}` (`main.tex:802-815`): on `Godel unitInterval`, `unitIntervalFilterSystem`
is closed under binary intersections, `Godel unitInterval` fails `DCC`, `sInf ℱ = ⊥` (so arbitrary
intersections generate the discrete topology), and `𝒯_ℱ` itself is non-discrete. -/
theorem ex_5_8_unitInterval_filterSystem :
    IsFilterSystem unitIntervalFilterSystem ∧
    (∀ F ∈ unitIntervalFilterSystem, ∀ G ∈ unitIntervalFilterSystem,
      F ⊓ G ∈ unitIntervalFilterSystem) ∧
    ¬ SatisfiesFilterDCC (Godel unitInterval) ∧
    sInf unitIntervalFilterSystem = ⊥ ∧
    ¬ @DiscreteTopology (Godel unitInterval)
      (filterSystemTopology isFilterSystem_unitInterval) := by
  refine ⟨isFilterSystem_unitInterval, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨max a b, max_lt ha hb, ?_⟩
    ext x
    simp [RLFilter.mem_inf_iff, max_lt_iff]
  · rw [satisfiesFilterDCC_iff]
    push Not
    let pt : ℕ → unitInterval := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2),
        by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          linarith [div_le_one_of_le₀ hle hpos.le],
        by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          linarith [div_pos zero_lt_one hpos]⟩
    have hpt_lt_top : ∀ n : ℕ, pt n < ⊤ := fun n ↦ by
      rw [← Subtype.coe_lt_coe, unitInterval_val_top]
      change 1 - 1 / ((n : ℝ) + 2) < 1
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      linarith [div_pos zero_lt_one hpos]
    have hpt_strictMono : ∀ n : ℕ, pt n < pt (n + 1) := fun n ↦ by
      rw [← Subtype.coe_lt_coe]
      change 1 - 1 / ((n : ℝ) + 2) < 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2)
      push_cast
      have h₁ : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h₂ : (n : ℝ) + 2 < (n : ℝ) + 1 + 2 := by linarith
      linarith [one_div_lt_one_div_of_lt h₁ h₂]
    refine ⟨fun n ↦ godelUpperOpenFilter (pt n) (hpt_lt_top n), fun n ↦ lt_of_le_of_ne ?_ ?_⟩
    · exact fun x hx ↦ lt_trans (hpt_strictMono n) hx
    · intro heq
      dsimp only at heq
      have hm : (⟨pt (n + 1)⟩ : Godel unitInterval) ∈
          godelUpperOpenFilter (pt (n + 1)) (hpt_lt_top (n + 1)) := by
        rw [heq, mem_godelUpperOpenFilter_iff]
        exact hpt_strictMono n
      exact lt_irrefl _ (mem_godelUpperOpenFilter_iff.mp hm)
  · refine le_bot_iff.mp fun ⟨x⟩ hx ↦ ?_
    change (⟨x⟩ : Godel unitInterval) ∈ (⊥ : RLFilter (Godel unitInterval))
    rw [RLFilter.mem_bot_iff_eq_one]
    apply Godel.ext
    change x = ⊤
    by_contra hne
    have hx_lt : x < ⊤ := lt_top_iff_ne_top.mpr hne
    have hmem : (⟨x⟩ : Godel unitInterval) ∈ godelUpperOpenFilter x hx_lt :=
      RLFilter.mem_sInf_iff.mp hx _ ⟨x, hx_lt, rfl⟩
    exact lt_irrefl x (mem_godelUpperOpenFilter_iff.mp hmem)
  · rw [discreteTopology_filterSystemTopology_iff]
    rintro ⟨a, ha, hbot_eq⟩
    obtain ⟨ha_mid, hmid_top⟩ := lt_unitIntervalMidpointTop ha
    have hmem : (⟨unitIntervalMidpointTop a⟩ : Godel unitInterval) ∈ (⊥ : RLFilter _) := by
      rw [hbot_eq, mem_godelUpperOpenFilter_iff]
      exact ha_mid
    have heq : unitIntervalMidpointTop a = ⊤ :=
      congrArg Godel.val (RLFilter.mem_bot_iff_eq_one.mp hmem)
    exact ne_of_lt hmid_top heq

/-- Exact coset formula for `godelUpperOpenFilter a ha` (`\label{7.26}`, `main.tex:901`):
`x / (a, 1] = {x}` if `x.val ≤ a`, and `x / (a, 1] = (a, 1]` if `a < x.val`. -/
theorem godelUpperOpenFilter_coset_eq (a : unitInterval) (ha : a < ⊤)
    (x : Godel unitInterval) :
    (godelUpperOpenFilter a ha).coset x =
      if x.val ≤ a then {x} else (godelUpperOpenFilter a ha : Set (Godel unitInterval)) := by
  split_ifs with hxa
  · ext y
    rw [RLFilter.mem_coset_iff, mem_godelUpperOpenFilter_iff, Set.mem_singleton_iff]
    refine ⟨fun hgt ↦ ?_, fun hyx ↦ ?_⟩
    · by_contra hyx
      rcases lt_or_gt_of_ne hyx with hlt | hgt'
      · have hlt_val : y.val < x.val := hlt
        have hnot : ¬ x.val ≤ y.val := not_le_of_gt hlt_val
        have hle : y.val ≤ x.val := le_of_lt hlt_val
        have hval : a < y.val := by
          simpa [Godel.val_mul, Godel.val_himp, hnot, hle] using hgt
        exact not_lt_of_ge (le_trans hle hxa) hval
      · have hgt_val : x.val < y.val := hgt'
        have hnot : ¬ y.val ≤ x.val := not_le_of_gt hgt_val
        have hle : x.val ≤ y.val := le_of_lt hgt_val
        have hval : a < x.val := by
          simpa [Godel.val_mul, Godel.val_himp, hnot, hle] using hgt
        exact not_lt_of_ge hxa hval
    · subst hyx
      simpa [CommResiduatedLattice.himp_self] using ha
  · have hax : a < x.val := not_le.mp hxa
    have hx_mem : x ∈ godelUpperOpenFilter a ha := hax
    have heq : (godelUpperOpenFilter a ha).coset x = (godelUpperOpenFilter a ha).coset 1 :=
      ((godelUpperOpenFilter a ha).coset_disjoint_or_eq x 1).resolve_left <|
        Set.not_disjoint_iff.mpr ⟨x, (godelUpperOpenFilter a ha).self_mem_coset x, by
          rwa [(godelUpperOpenFilter a ha).one_coset]⟩
    rw [heq, (godelUpperOpenFilter a ha).one_coset]

/-- Disproof of the literal `(a, x]` coset formula in Example `\label{7.26}` (`main.tex:901`,
`arXiv:2302.11333v1`): for `a = 0` and `x = 1 / 2` in `Godel unitInterval`, `1 ∈ x / (0, 1]` while
`1 ∉ (0, 1 / 2]`. -/
theorem not_godelUpperOpenFilter_coset_eq_Ioc :
    ¬ (∀ (a : unitInterval) (ha : a < ⊤) (x : Godel unitInterval),
        a < x.val →
        (godelUpperOpenFilter a ha).coset x =
          {y : Godel unitInterval | a < y.val ∧ y.val ≤ x.val}) := by
  intro hall
  have hbot_lt : (⊥ : unitInterval) < ⊤ := by
    rw [← Subtype.coe_lt_coe, unitInterval_val_bot, unitInterval_val_top]; exact zero_lt_one
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0_lt_half : (⊥ : unitInterval) < half := by
    rw [← Subtype.coe_lt_coe, unitInterval_val_bot]
    change (0 : ℝ) < 1 / 2; norm_num
  have heq := hall ⊥ hbot_lt ⟨half⟩ h0_lt_half
  have h1_mem : (1 : Godel unitInterval) ∈ (godelUpperOpenFilter ⊥ hbot_lt).coset ⟨half⟩ := by
    rw [godelUpperOpenFilter_coset_eq]
    simp only [not_le_of_gt h0_lt_half, ↓reduceIte]
    exact (godelUpperOpenFilter ⊥ hbot_lt).one_mem
  rw [heq] at h1_mem
  have h1_le_half : (1 : ℝ) ≤ 1 / 2 := by
    have hle : (⊤ : unitInterval) ≤ half := h1_mem.2
    have hc := Subtype.coe_le_coe.mpr hle
    rwa [unitInterval_val_top] at hc
  norm_num at h1_le_half

/-- Upper-limit (left-open, right-closed Sorgenfrey) topology on `Godel unitInterval`, generated by
half-open intervals `(a, b]` together with `{⊥}`. -/
@[instance_reducible]
noncomputable def upperHalfOpenUnitTopology : TopologicalSpace (Godel unitInterval) :=
  TopologicalSpace.generateFrom
    ({U : Set (Godel unitInterval) |
        ∃ a b : unitInterval, U = {x : Godel unitInterval | a < x.val ∧ x.val ≤ b}} ∪
      {{(⊥ : Godel unitInterval)}})

lemma upperHalfOpenUnitTopology_def :
    upperHalfOpenUnitTopology =
      TopologicalSpace.generateFrom
        ({U : Set (Godel unitInterval) |
            ∃ a b : unitInterval, U = {x : Godel unitInterval | a < x.val ∧ x.val ≤ b}} ∪
          {{(⊥ : Godel unitInterval)}}) := rfl

/-- Identification of `upperHalfOpenUnitTopology` with the subspace topology induced by the
order-reversed embedding `x ↦ TopologicalSpace.SorgenfreyLine.ofReal (-(x.val : ℝ))` into the
canonical `TopologicalSpace.SorgenfreyLine`. -/
theorem upperHalfOpenUnitTopology_eq_induced_sorgenfrey :
    upperHalfOpenUnitTopology =
      TopologicalSpace.induced
        (fun x : Godel unitInterval ↦
          TopologicalSpace.SorgenfreyLine.ofReal (-(x.val : ℝ)))
        inferInstance := by
  let f : Godel unitInterval → TopologicalSpace.SorgenfreyLine :=
    fun x ↦ TopologicalSpace.SorgenfreyLine.ofReal (-(x.val : ℝ))
  apply le_antisymm
  · rw [← continuous_iff_le_induced, continuous_generateFrom_iff]
    intro U hU
    rw [TopologicalSpace.SorgenfreyLine.mem_sorgenfreyBasis_iff] at hU
    rcases hU with ⟨a, b, hab, rfl⟩
    let lo : ℝ := -b.toReal
    let hi : ℝ := -a.toReal
    have hlohi : lo < hi := neg_lt_neg (TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hab)
    have hpre :
        f ⁻¹' Set.Ico a b =
          {x : Godel unitInterval | lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ hi} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_ofPred_eq, f]
      have ha_eq : a = TopologicalSpace.SorgenfreyLine.ofReal a.toReal :=
        (TopologicalSpace.SorgenfreyLine.ofReal_toReal a).symm
      have hb_eq : b = TopologicalSpace.SorgenfreyLine.ofReal b.toReal :=
        (TopologicalSpace.SorgenfreyLine.ofReal_toReal b).symm
      rw [ha_eq, TopologicalSpace.SorgenfreyLine.ofReal_le_ofReal, hb_eq,
        TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal]
      dsimp only [lo, hi]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hpre]
    by_cases hhi : hi < 0
    · have hemp : {x : Godel unitInterval | lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ hi} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hx
        linarith [x.val.2.1]
      rw [hemp]
      exact @isOpen_empty _ upperHalfOpenUnitTopology
    · by_cases hlo1 : 1 ≤ lo
      · have hemp : {x : Godel unitInterval | lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ hi} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx _
          linarith [x.val.2.2]
        rw [hemp]
        exact @isOpen_empty _ upperHalfOpenUnitTopology
      · by_cases hlo : lo < 0
        · let b' : unitInterval :=
            ⟨min hi 1, le_min (not_lt.mp hhi) zero_le_one, min_le_right hi 1⟩
          have hset :
              {x : Godel unitInterval | lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ hi} =
                {(⊥ : Godel unitInterval)} ∪
                  {x : Godel unitInterval | (⊥ : unitInterval) < x.val ∧ x.val ≤ b'} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨_, hxhi⟩
              by_cases hxbot : x.val = ⊥
              · exact Or.inl (Godel.ext hxbot)
              · refine Or.inr ⟨bot_lt_iff_ne_bot.mpr hxbot, Subtype.coe_le_coe.mp ?_⟩
                exact le_min hxhi x.val.2.2
            · rintro (rfl | ⟨_, hxb'⟩)
              · change lo < ((⊥ : unitInterval) : ℝ) ∧ ((⊥ : unitInterval) : ℝ) ≤ hi
                rw [unitInterval_val_bot]
                exact ⟨hlo, not_lt.mp hhi⟩
              · refine ⟨by linarith [x.val.2.1], ?_⟩
                exact le_trans (Subtype.coe_le_coe.mpr hxb') (min_le_left hi 1)
          rw [hset]
          let _ : TopologicalSpace (Godel unitInterval) := upperHalfOpenUnitTopology
          exact IsOpen.union (TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr rfl))
            (TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨⊥, b', rfl⟩))
        · let a' : unitInterval := ⟨lo, not_lt.mp hlo, le_of_lt (not_le.mp hlo1)⟩
          let b' : unitInterval :=
            ⟨min hi 1, le_min (le_trans (not_lt.mp hlo) (le_of_lt hlohi)) zero_le_one,
              min_le_right hi 1⟩
          have hset :
              {x : Godel unitInterval | lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ hi} =
                {x : Godel unitInterval | a' < x.val ∧ x.val ≤ b'} := by
            ext x
            simp only [Set.mem_ofPred_eq, ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe]
            change lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ hi ↔
              lo < (x.val : ℝ) ∧ (x.val : ℝ) ≤ min hi 1
            refine and_congr_right fun _ ↦ ⟨fun h ↦ le_min h x.val.2.2, fun h ↦ ?_⟩
            exact le_trans h (min_le_left hi 1)
          rw [hset]
          exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a', b', rfl⟩)
  · rw [upperHalfOpenUnitTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    intro U hU
    change IsOpen[TopologicalSpace.induced f inferInstance] U
    rw [isOpen_induced_iff]
    rcases hU with ⟨a, b, rfl⟩ | hbot_set
    · refine ⟨Set.Ico (TopologicalSpace.SorgenfreyLine.ofReal (-(b : ℝ)))
          (TopologicalSpace.SorgenfreyLine.ofReal (-(a : ℝ))),
        TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_ofPred_eq, f,
        TopologicalSpace.SorgenfreyLine.ofReal_le_ofReal,
        TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal, ← Subtype.coe_lt_coe,
        ← Subtype.coe_le_coe]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rw [Set.mem_singleton_iff.mp hbot_set]
      refine ⟨Set.Ico (TopologicalSpace.SorgenfreyLine.ofReal 0)
          (TopologicalSpace.SorgenfreyLine.ofReal 1),
        TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_singleton_iff, f,
        TopologicalSpace.SorgenfreyLine.ofReal_le_ofReal,
        TopologicalSpace.SorgenfreyLine.ofReal_lt_ofReal]
      constructor
      · rintro ⟨h1, _⟩
        have hx0 : (x.val : ℝ) = 0 := by linarith [x.val.2.1]
        apply Godel.ext
        apply Subtype.ext
        change (x.val : ℝ) = ((⊥ : unitInterval) : ℝ)
        rw [unitInterval_val_bot]
        exact hx0
      · rintro rfl
        change (0 : ℝ) ≤ -((⊥ : unitInterval) : ℝ) ∧ -((⊥ : unitInterval) : ℝ) < 1
        rw [unitInterval_val_bot]
        norm_num

/-- Example `\label{7.26}` (`main.tex:897-903`): every filter in `unitIntervalFilterSystem` is a
non-`⊥` prime filter, `Godel unitInterval` has infinite Krull dimension and is not subdirectly
irreducible, `(Godel unitInterval, 𝒯_ℱ)` is a non-discrete Hausdorff zero-dimensional linear
topological residuated lattice, and `upperHalfOpenUnitTopology` is coarser than `𝒯_ℱ`. -/
theorem ex_5_17_unitInterval_sorgenfrey :
    (∀ F ∈ unitIntervalFilterSystem, F.IsPrime ∧ F ≠ ⊥) ∧
    rlDimension (Godel unitInterval) = ⊤ ∧
    ¬ IsSubdirectlyIrreducible (Godel unitInterval) ∧
    @IsZeroDimLinearTopologicalRL (Godel unitInterval) _
      (filterSystemTopology isFilterSystem_unitInterval) ∧
    @T2Space (Godel unitInterval) (filterSystemTopology isFilterSystem_unitInterval) ∧
    ¬ @DiscreteTopology (Godel unitInterval)
      (filterSystemTopology isFilterSystem_unitInterval) ∧
    filterSystemTopology isFilterSystem_unitInterval ≤ upperHalfOpenUnitTopology := by
  have hprime : ∀ F ∈ unitIntervalFilterSystem, F.IsPrime ∧ F ≠ ⊥ := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨RLFilter.isProper_iff_bot_notMem.mpr fun hbot ↦ not_lt_of_ge bot_le
      (mem_godelUpperOpenFilter_iff.mp hbot), fun x y hxy ↦ ?_⟩, fun hbot_eq ↦ ?_⟩
    · change (⟨a⟩ : Godel unitInterval) < x ⊔ y at hxy
      exact lt_sup_iff.mp hxy
    · obtain ⟨ha_mid, hmid_top⟩ := lt_unitIntervalMidpointTop ha
      have hm : (⟨unitIntervalMidpointTop a⟩ : Godel unitInterval) ∈ (⊥ : RLFilter _) := by
        rw [← hbot_eq, mem_godelUpperOpenFilter_iff]; exact ha_mid
      exact ne_of_lt hmid_top (congrArg Godel.val (RLFilter.mem_bot_iff_eq_one.mp hm))
  have hdim : rlDimension (Godel unitInterval) = ⊤ := by
    let invPt : ℕ → unitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 2), by positivity, by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact div_le_one_of_le₀ hle hpos.le⟩
    have hinv_lt_top : ∀ n : ℕ, invPt n < ⊤ := fun n ↦ by
      rw [← Subtype.coe_lt_coe, unitInterval_val_top]
      change 1 / ((n : ℝ) + 2) < 1
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact (div_lt_one hpos).mpr hgt
    let emb : ℕ ↪o RLPrimeSpec (Godel unitInterval) :=
      OrderEmbedding.ofMapLEIff
        (fun n ↦ ⟨godelUpperOpenFilter (invPt n) (hinv_lt_top n),
          (hprime _ ⟨invPt n, hinv_lt_top n, rfl⟩).1⟩)
        fun {n₁ n₂} ↦ by
          refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
          · by_contra hnot
            have hlt_nat : n₂ < n₁ := not_le.mp hnot
            let mid : unitInterval :=
              ⟨(1 / ((n₁ : ℝ) + 2) + 1 / ((n₂ : ℝ) + 2)) / 2, by positivity, by
                have hp₁ : (0 : ℝ) < (n₁ : ℝ) + 2 := by positivity
                have hp₂ : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
                have hl₁ : 1 / ((n₁ : ℝ) + 2) ≤ 1 :=
                  div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]) hp₁.le
                have hl₂ : 1 / ((n₂ : ℝ) + 2) ≤ 1 :=
                  div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂)]) hp₂.le
                linarith⟩
            have hlt_frac : 1 / ((n₁ : ℝ) + 2) < 1 / ((n₂ : ℝ) + 2) := by
              have hp₂ : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
              have hcast : (n₂ : ℝ) + 2 < (n₁ : ℝ) + 2 := by
                exact_mod_cast Nat.add_lt_add_right hlt_nat 2
              exact one_div_lt_one_div_of_lt hp₂ hcast
            have hmid_in₁ : (⟨mid⟩ : Godel unitInterval) ∈
                godelUpperOpenFilter (invPt n₁) (hinv_lt_top n₁) := by
              rw [mem_godelUpperOpenFilter_iff, ← Subtype.coe_lt_coe]
              change 1 / ((n₁ : ℝ) + 2) < (1 / ((n₁ : ℝ) + 2) + 1 / ((n₂ : ℝ) + 2)) / 2
              linarith
            have hmid_in₂ : invPt n₂ < mid := h hmid_in₁
            have hbad : 1 / ((n₂ : ℝ) + 2) < (1 / ((n₁ : ℝ) + 2) + 1 / ((n₂ : ℝ) + 2)) / 2 :=
              Subtype.coe_lt_coe.mpr hmid_in₂
            linarith
          · change invPt n₁ < x.val at hx
            change invPt n₂ < x.val
            have hle_pt : invPt n₂ ≤ invPt n₁ := by
              rw [← Subtype.coe_le_coe]
              change 1 / ((n₂ : ℝ) + 2) ≤ 1 / ((n₁ : ℝ) + 2)
              have hp₁ : (0 : ℝ) < (n₁ : ℝ) + 2 := by positivity
              have hcast : (n₁ : ℝ) + 2 ≤ (n₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right h 2
              exact one_div_le_one_div_of_le hp₁ hcast
            exact lt_of_le_of_lt hle_pt hx
    refine top_unique ?_
    have hle := Order.krullDim_le_of_orderEmbedding emb
    rwa [Order.krullDim_nat] at hle
  have hnot_si : ¬ IsSubdirectlyIrreducible (Godel unitInterval) := by
    rw [isSubdirectlyIrreducible_iff_filters]
    rintro ⟨_, hne_bot⟩
    apply hne_bot
    have hsub : unitIntervalFilterSystem ⊆ {F : RLFilter (Godel unitInterval) | F ≠ ⊥} :=
      fun F hF ↦ (hprime F hF).2
    exact le_bot_iff.mp ((sInf_le_sInf hsub).trans_eq ex_5_8_unitInterval_filterSystem.2.2.2.1)
  obtain ⟨hzd, ht2, hndisc⟩ := thm_5_16_of_prime_filterSystem_sInf_eq_bot
    isFilterSystem_unitInterval hprime ex_5_8_unitInterval_filterSystem.2.2.2.1
  refine ⟨hprime, hdim, hnot_si, hzd, ht2, hndisc, ?_⟩
  rw [upperHalfOpenUnitTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  intro U hU
  change IsOpen[filterSystemTopology isFilterSystem_unitInterval] U
  rw [isOpen_filterSystemTopology_iff]
  intro x hxU
  by_cases hx_top : x.val = ⊤
  · rcases hU with ⟨a, b, rfl⟩ | hbot_set
    · have ha_lt_top : a < ⊤ := hx_top ▸ hxU.1
      have hb_top : b = ⊤ := top_unique (hx_top ▸ hxU.2)
      subst hb_top
      refine ⟨godelUpperOpenFilter a ha_lt_top, ⟨a, ha_lt_top, rfl⟩, ?_⟩
      have hx1 : x = 1 := Godel.ext hx_top
      rw [hx1, (godelUpperOpenFilter a ha_lt_top).one_coset]
      exact fun y hy ↦ ⟨hy, le_top⟩
    · have hx_bot : x = ⊥ := Set.mem_singleton_iff.mp (Set.mem_singleton_iff.mp hbot_set ▸ hxU)
      have hbt : (⊥ : unitInterval) = ⊤ := (congrArg Godel.val hx_bot).symm.trans hx_top
      have h01 : (0 : ℝ) = 1 := by
        rw [← unitInterval_val_bot, hbt, unitInterval_val_top]
      norm_num at h01
  · have hx_lt : x.val < ⊤ := lt_top_iff_ne_top.mpr hx_top
    refine ⟨godelUpperOpenFilter x.val hx_lt, ⟨x.val, hx_lt, rfl⟩, ?_⟩
    rw [godelUpperOpenFilter_coset_eq]
    simp only [le_rfl, ↓reduceIte]
    exact Set.singleton_subset_iff.mpr hxU

end UnitIntervalGodelExamples

end Papers.arxiv_2302_11333
