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

public import PaperLib.Order.Lattice.ResiduatedSpectrum.UniqueDecomposition
public import Papers.arxiv_2302_11333.Profinite

/-!
# Finiteness Conditions, Prime Spectra, Global Filter Systems, and Irredundant Decompositions

This module formalizes Section 4 (*Finiteness conditions in residuated lattices*,
`main.tex:552-717`) of Jiang Yang, Pengfei He, and Juntao Wang, *On profiniteness and Hausdorffness
of topological residuated lattices* (`arXiv:2302.11333v1`).

## Main declarations

- `SatisfiesFilterDCC`, `SatisfiesFilterMinimalCondition`,
  `satisfiesFilterDCC_iff_antitone_stabilizes`, `prop_4_3_dcc_tfae`: descending chain condition on
  filters, sequence stabilization, minimal condition, and minimum-filter characterization on
  systems of filters.
- `thm_4_4_filter_topology_t2_tfae`, `t2Space_filterSystemTopology_iff_sInf_eq_bot`,
  `discreteTopology_filterSystemTopology_iff`, `indiscrete_filterSystemTopology_iff`:
  five-way Hausdorff / separation / subdirect characterization and discrete / indiscrete criteria
  for filter-system topologies.
- `thm_4_5_exists_prime_filter_notMem`, `cor_4_6_proper_filter_eq_sInf_prime`,
  `cor_4_7_sInf_prime_eq_bot`: Krull prime-filter separation and intersection theorems.
- `globalNonTrivialFilters`, `IsGlobalFilterSystem`, `HasNoNonTrivialFactorCongruence`,
  `isGlobalFilterSystem_iff_finite_inf_ne_bot`,
  `hasNoNonTrivialFactorCongruence_iff_isDirectlyIndecomposable`,
  `isDirectlyIndecomposable_iff_not_nonempty_iso_prod`,
  `IsGlobalFilterSystem.isDirectlyIndecomposable`, `FiveElemDiamondRL`,
  `not_prop_4_8_directlyIndecomposable_implies_globalFilterSystem`,
  `prop_4_8_hypotheses_nonvacuous`: global systems of filters (finite subdirect irreducibility),
  direct indecomposability, and the 5-element Heyting algebra counterexample showing `(4) ⇏ (1)`.
- `lem_4_9_subdirectlyIrreducible_nonDiscrete`, `globalGeneratedTopology`,
  `thm_4_10_subdirectlyIrreducible_iff_nonDiscrete_of_global`,
  `thm_4_10_subdirectlyIrreducible_iff_nonDiscrete`,
  `thm_4_10_of_directlyIndecomposable`: topological characterizations of subdirect
  irreducibility under the descending chain condition.
- `prop_4_11_unique_irredundant_joinIrred_decomp`, `lem_4_12_joinIrred_cofinal`,
  `thm_4_13_finite_profiniteCompletion_iso`: Birkhoff unique irredundant join-irreducible filter
  decomposition, cofinality of `𝒥ℱ(L) ∪ {⊥}`, and profinite completion of finite residuated
  lattices.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2302.11333v1`):
- `\label{4.2}`–`\label{4.4}` (`main.tex:562-587`): `SatisfiesFilterDCC`,
  `satisfiesFilterDCC_iff_antitone_stabilizes`, `SatisfiesFilterMinimalCondition`,
  `prop_4_3_dcc_tfae`.
- `\label{4.7}` (`main.tex:601-614`): `thm_4_4_filter_topology_t2_tfae`,
  `t2Space_filterSystemTopology_iff_sInf_eq_bot`, `exists_subdirectProduct_not_iInf_eq_bot`.
- `\label{4.8}`–`\label{4.10}` (`main.tex:618-629`): `thm_4_5_exists_prime_filter_notMem`,
  `cor_4_6_proper_filter_eq_sInf_prime`, `cor_4_7_sInf_prime_eq_bot`.
- Unlabelled assertions (`main.tex:631-635`): `discreteTopology_filterSystemTopology_iff`,
  `indiscrete_filterSystemTopology_iff`.
- `\label{4.11}` (`main.tex:644-657`): `isGlobalFilterSystem_iff_finite_inf_ne_bot`,
  `hasNoNonTrivialFactorCongruence_iff_isDirectlyIndecomposable`,
  `isDirectlyIndecomposable_iff_not_nonempty_iso_prod`,
  `IsGlobalFilterSystem.isDirectlyIndecomposable`,
  `not_prop_4_8_directlyIndecomposable_implies_globalFilterSystem`,
  `prop_4_8_hypotheses_nonvacuous`.
- `\label{4.12}`–`\label{4.13}` (`main.tex:663-675`): `lem_4_9_subdirectlyIrreducible_nonDiscrete`,
  `thm_4_10_subdirectlyIrreducible_iff_nonDiscrete_of_global`,
  `thm_4_10_subdirectlyIrreducible_iff_nonDiscrete`, `thm_4_10_of_directlyIndecomposable`.
- `\label{5.6}`, `\label{5.11}` (`main.tex:685-716`):
  `prop_4_11_unique_irredundant_joinIrred_decomp`, `lem_4_12_joinIrred_cofinal`,
  `thm_4_13_finite_profiniteCompletion_iso`.

## Formalization Notes

In Proposition `\label{4.11}` (`main.tex:644-653`), conditions (1)–(2) characterize finite subdirect
irreducibility (`⊥` meet-irreducible in `RLFilter L`), while conditions (3)–(4) characterize direct
indecomposability (`IsDirectlyIndecomposable L`). While `(1) ↔ (2)`, `(3) ↔ (4)`, and `(1) → (4)`
hold, the converse `(4) → (1)` fails on the 5-element Heyting algebra
`FiveElemDiamondRL = 0 ⊕ (2 × 2)`
(`not_prop_4_8_directlyIndecomposable_implies_globalFilterSystem`), which has prime cardinality `5`
(hence is directly indecomposable) yet possesses two nontrivial filters intersecting in `{1}`.
Theorem `\label{4.13}` (`main.tex:670-671`) holds both when assuming `IsGlobalFilterSystem L`
directly and for all directly indecomposable DCC algebras via `globalGeneratedTopology L`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11333

open ResiduatedLattice Set Topology
open scoped Topology

universe u

section ChainConditions

/-- A residuated lattice `L` satisfies the *descending chain condition* (`DCC`) if
its filter lattice `RLFilter L` has no infinite strictly descending sequence. -/
def SatisfiesFilterDCC (L : Type*) [CommResiduatedLattice L] : Prop :=
  Order.HasNoInfiniteDescendingChain (RLFilter L)

lemma satisfiesFilterDCC_def (L : Type*) [CommResiduatedLattice L] :
    SatisfiesFilterDCC L = Order.HasNoInfiniteDescendingChain (RLFilter L) := rfl

@[simp]
lemma satisfiesFilterDCC_iff (L : Type*) [CommResiduatedLattice L] :
    SatisfiesFilterDCC L ↔ ¬ ∃ F : ℕ → RLFilter L, ∀ n, F (n + 1) < F n := Iff.rfl

/-- Equivalence between `SatisfiesFilterDCC L` and `WellFoundedLT (RLFilter L)`. -/
theorem satisfiesFilterDCC_iff_wellFoundedLT (L : Type*) [CommResiduatedLattice L] :
    SatisfiesFilterDCC L ↔ WellFoundedLT (RLFilter L) :=
  Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT (RLFilter L)

/-- Equivalence between the two formulations of `DCC` in Definition `\label{4.2}`
(`main.tex:562-570`): every strictly descending chain of filters is finite iff every antitone
sequence `F₁ ⊇ F₂ ⊇ ⋯` eventually stabilizes (`∃ n, ∀ i ≥ n, F i = F n`). -/
theorem satisfiesFilterDCC_iff_antitone_stabilizes (L : Type*) [CommResiduatedLattice L] :
    SatisfiesFilterDCC L ↔
      ∀ F : ℕ → RLFilter L, Antitone F → ∃ n : ℕ, ∀ i : ℕ, n ≤ i → F i = F n := by
  rw [satisfiesFilterDCC_iff_wellFoundedLT]
  constructor
  · intro hwf F hanti
    have hne : (Set.range F).Nonempty := ⟨F 0, 0, rfl⟩
    obtain ⟨M, ⟨n, rfl⟩, hmin⟩ :=
      (Order.wellFoundedLT_iff_hasMinimalCondition (RLFilter L)).mp hwf (Set.range F) hne
    refine ⟨n, fun i hni ↦ le_antisymm (hanti hni) ?_⟩
    exact hmin ⟨i, rfl⟩ (hanti hni)
  · intro hstab
    rw [← Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT,
      Order.hasNoInfiniteDescendingChain_iff]
    rintro ⟨F, hF⟩
    have hanti : Antitone F := (strictAnti_nat_of_succ_lt hF).antitone
    obtain ⟨n, hn⟩ := hstab F hanti
    exact (ne_of_lt (hF n)) (hn (n + 1) (Nat.le_succ n))

/-- Every finite residuated lattice satisfies the descending chain condition on filters. -/
theorem satisfiesFilterDCC_of_finite (L : Type*) [CommResiduatedLattice L] [Finite L] :
    SatisfiesFilterDCC L := by
  have hFinSet : Finite (RLFilter L) :=
    Finite.of_injective (fun F : RLFilter L ↦ (F : Set L)) SetLike.coe_injective
  exact (satisfiesFilterDCC_iff_wellFoundedLT L).mpr Finite.to_wellFoundedLT

/-- A residuated lattice `L` satisfies the *minimal condition* on filters if every
nonempty collection of filters contains a minimal element. -/
def SatisfiesFilterMinimalCondition (L : Type*) [CommResiduatedLattice L] : Prop :=
  Order.HasMinimalCondition (RLFilter L)

lemma satisfiesFilterMinimalCondition_def (L : Type*) [CommResiduatedLattice L] :
    SatisfiesFilterMinimalCondition L = Order.HasMinimalCondition (RLFilter L) := rfl

@[simp]
lemma satisfiesFilterMinimalCondition_iff (L : Type*) [CommResiduatedLattice L] :
    SatisfiesFilterMinimalCondition L ↔
      ∀ 𝒞 : Set (RLFilter L), 𝒞.Nonempty → ∃ M : RLFilter L, Minimal (· ∈ 𝒞) M := Iff.rfl

/-- Three-way characterization of the descending chain condition: `DCC` iff minimal
condition iff every system of filters has a minimum element. -/
theorem prop_4_3_dcc_tfae (L : Type*) [CommResiduatedLattice L] :
    List.TFAE [
      SatisfiesFilterDCC L,
      SatisfiesFilterMinimalCondition L,
      ∀ ℱ : Set (RLFilter L), IsFilterSystem ℱ → ∃ M : RLFilter L, IsLeast ℱ M] := by
  have ht := Order.tfae_dcc_meetSemilattice (RLFilter L)
  tfae_have 1 ↔ 2 := ht.out 1 2
  tfae_have 1 ↔ 3 := by
    refine (ht.out 1 4).trans ⟨fun h ℱ ⟨hne, hdir⟩ ↦ h ℱ hne hdir,
      fun h D hne hdir ↦ h D ⟨hne, hdir⟩⟩
  tfae_finish

end ChainConditions

section SeparationAndPrimeFilters

/-- Unindexed Hausdorff characterization for filter-system topologies: `(L, 𝒯_ℱ)` is `T2Space` iff
`sInf ℱ = ⊥`. -/
theorem t2Space_filterSystemTopology_iff_sInf_eq_bot {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {ℱ : Set (RLFilter L)} (hℱ : IsFilterSystem ℱ) :
    @T2Space L (filterSystemTopology hℱ) ↔ sInf ℱ = ⊥ := by
  rw [filterSystemTopology_def,
    t2Space_congruenceSystemTopology_iff_sInf_eq_bot (isCommutingCongruences_filterSystem hℱ)]
  refine ⟨fun hs ↦ le_bot_iff.mp fun x hx ↦ ?_, fun hbot ↦ eq_bot_iff.mpr fun x y hxy ↦ ?_⟩
  · change x ∈ (⊥ : RLFilter L)
    rw [RLFilter.mem_bot_iff_eq_one]
    have hx' : x ∈ sInf ℱ := hx
    have hrel : sInf (filterSystemSetoidFamily ℱ) 1 x := by
      rw [Setoid.sInf_iff]
      rintro _ ⟨F, hF, rfl⟩
      change (1, x) ∈ F.toCon
      rw [RLFilter.mem_toCon_iff, CommResiduatedLattice.one_himp, CommResiduatedLattice.himp_one]
      exact ⟨RLFilter.mem_sInf_iff.mp hx' F hF, F.one_mem⟩
    rw [hs] at hrel
    exact hrel.symm
  · have hmem : (x ⇨ y) * (y ⇨ x) ∈ sInf ℱ := by
      rw [RLFilter.mem_sInf_iff]
      intro F hF
      have hxyF : (x, y) ∈ F.toCon :=
        Setoid.sInf_iff.mp hxy F.toCon.isLatticeCongruence.toSetoid ⟨F, hF, rfl⟩
      rw [RLFilter.mem_toCon_iff] at hxyF
      exact F.mul_mem hxyF.1 hxyF.2
    rw [hbot, RLFilter.mem_bot_iff_eq_one] at hmem
    have h₁ := (CommResiduatedLattice.mul_eq_one_iff.mp hmem).1
    have h₂ := (CommResiduatedLattice.mul_eq_one_iff.mp hmem).2
    exact le_antisymm (CommResiduatedLattice.himp_eq_one_iff.mp h₁)
      (CommResiduatedLattice.himp_eq_one_iff.mp h₂)

/-- Five-way equivalence characterizing separation of a filter-system topology `(L, 𝒯_ℱ)`:
Hausdorff iff `T₁` iff `T₀` iff `⨅ i, F i = ⊥` iff the canonical quotient pairing
`x ↦ (x / F_i)_{i ∈ I}` is a subdirect embedding. -/
theorem thm_4_4_filter_topology_t2_tfae {L : Type*} {I : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] (F : I → RLFilter L)
    (hℱ : IsFilterSystem (Set.range F)) :
    List.TFAE [
      @T2Space L (filterSystemTopology hℱ),
      @T1Space L (filterSystemTopology hℱ),
      @T0Space L (filterSystemTopology hℱ),
      (⨅ i, F i) = ⊥,
      IsRLSubdirectEmbedding (RLHom.pi fun i ↦ QuotientRL.mkRLHom (F i).toCon)] := by
  let _ : UniformSpace L := congruenceSystemUniformSpace (isCommutingCongruences_filterSystem hℱ)
  tfae_have 1 → 2 := fun h ↦ @T2Space.t1Space L (filterSystemTopology hℱ) h
  tfae_have 2 → 3 := fun h ↦ @T1Space.t0Space L (filterSystemTopology hℱ) h
  tfae_have 3 → 1 := fun h ↦ R1Space.t2Space_iff_t0Space.mpr h
  tfae_have 1 ↔ 4 := by
    rw [t2Space_filterSystemTopology_iff_sInf_eq_bot hℱ, iInf, sInf_range]
  tfae_have 4 ↔ 5 := by
    rw [isRLSubdirectEmbedding_iff]
    have hsurj : ∀ i : I, Function.Surjective
        ((RLHom.proj (fun j ↦ QuotientRL (F j).toCon) i).comp
          (RLHom.pi fun j ↦ QuotientRL.mkRLHom (F j).toCon)) := fun i ↦ by
      rw [RLHom.proj_comp_pi]
      exact QuotientRL.mkRLHom_surjective (F i).toCon
    rw [and_iff_left hsurj, RLHom.injective_iff_ker_eq_bot]
    have hker : (RLHom.pi fun i ↦ QuotientRL.mkRLHom (F i).toCon).ker = ⨅ i, F i := by
      ext x
      rw [RLHom.mem_ker_iff, iInf, RLFilter.mem_sInf_iff]
      refine ⟨?_, ?_⟩
      · rintro hx _ ⟨i, rfl⟩
        have hi : QuotientRL.mk (F i).toCon x = 1 := congrFun hx i
        have hm := (QuotientRL.mk_eq_one_iff (F i).toCon).mp hi
        rwa [RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.mem_toNormalRLFilter] at hm
      · intro hx; ext i
        change QuotientRL.mk (F i).toCon x = 1
        rw [QuotientRL.mk_eq_one_iff, RLFilter.toCon_def, upOneOfRLCon_cTheta,
          RLFilter.mem_toNormalRLFilter]
        exact hx (F i) ⟨i, rfl⟩
    rw [hker]
  tfae_finish

/-- Corollary of `\label{4.7}`: if `(L, 𝒯_ℱ)` is Hausdorff, then `L` is a subdirect product of
`(L / F_i)_{i ∈ I}`. -/
theorem isRLSubdirectProduct_of_t2Space_filterSystemTopology {L : Type*} {I : Type*}
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L] (F : I → RLFilter L)
    (hℱ : IsFilterSystem (Set.range F)) (hT2 : @T2Space L (filterSystemTopology hℱ)) :
    IsRLSubdirectProduct L (fun i ↦ QuotientRL (F i).toCon) := by
  have h15 := (thm_4_4_filter_topology_t2_tfae F hℱ).out 1 5
  exact ⟨_, h15.mp hT2⟩

/-- Sharpness witness for `\label{4.7}`(v): on `L = ℕ → Bool`, the shifted finite-prefix filters
`G n = {x | ∀ k ∈ [1, n + 1], x k = true}` form a filter system whose quotients `L / G n` admit a
*non-canonical* subdirect embedding `L → ∀ n, L / G n` (shifting coordinates by `1` to include
coordinate `0`), whereas `⨅ n, G n ≠ ⊥` (coordinate `0` is unconstrained in every `G n`). -/
theorem exists_subdirectProduct_not_iInf_eq_bot :
    ∃ (G : ℕ → RLFilter (ℕ → Bool)),
      IsFilterSystem (Set.range G) ∧
      IsRLSubdirectProduct (ℕ → Bool) (fun n ↦ QuotientRL (G n).toCon) ∧
      (⨅ n, G n) ≠ ⊥ := by
  let projFin : ∀ n : ℕ, RLHom (ℕ → Bool) (Fin (n + 1) → Bool) := fun n ↦
    ⟨fun x k ↦ x (k.val + 1), fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, rfl, rfl⟩
  let shiftFin : ∀ n : ℕ, RLHom (ℕ → Bool) (Fin (n + 1) → Bool) := fun n ↦
    ⟨fun x k ↦ x k.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, rfl, rfl⟩
  let G : ℕ → RLFilter (ℕ → Bool) := fun n ↦ (projFin n).ker
  have hanti : Antitone G := fun m n hmn x hx ↦ by
    have hx' : projFin n x = 1 := hx
    change projFin m x = 1
    ext k
    exact congrFun hx' ⟨k.val, by omega⟩
  have hsys : IsFilterSystem (Set.range G) :=
    ⟨⟨G 0, 0, rfl⟩, by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨G (max m n), ⟨max m n, rfl⟩, hanti (le_max_left m n), hanti (le_max_right m n)⟩⟩
  have hproj_surj : ∀ n : ℕ, Function.Surjective (projFin n) := fun n y ↦ by
    refine ⟨fun j ↦ if h : 1 ≤ j ∧ j ≤ n + 1 then y ⟨j - 1, by omega⟩ else true, ?_⟩
    ext k
    dsimp [projFin]
    have hk : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ n + 1 := ⟨by omega, by omega⟩
    simp [hk]
  have hshift_surj : ∀ n : ℕ, Function.Surjective (shiftFin n) := fun n y ↦ by
    refine ⟨fun j ↦ if h : j < n + 1 then y ⟨j, h⟩ else true, ?_⟩
    ext k
    dsimp [shiftFin]
    simp [k.isLt]
  have hiso : ∀ n : ℕ, Nonempty (RLIso (QuotientRL (G n).toCon) (Fin (n + 1) → Bool)) := fun n ↦ by
    refine ⟨(projFin n).quotientKerIsoRange.trans ?_⟩
    exact
      { toEquiv := ⟨RLHom.range.val, fun y ↦ ⟨y, hproj_surj n y⟩,
          fun _ ↦ RLHom.range.ext rfl, fun _ ↦ rfl⟩
        map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_himp' := fun _ _ ↦ rfl
        map_bot' := rfl, map_top' := rfl }
  have hsub_fin : IsRLSubdirectProduct (ℕ → Bool) (fun n : ℕ ↦ Fin (n + 1) → Bool) := by
    refine ⟨RLHom.pi shiftFin, fun x y hxy ↦ funext fun k ↦ ?_, fun n ↦ ?_⟩
    · exact congrFun (congrFun hxy k) ⟨k, Nat.lt_succ_self k⟩
    · rw [RLHom.proj_comp_pi]; exact hshift_surj n
  have hsub_quot : IsRLSubdirectProduct (ℕ → Bool) (fun n ↦ QuotientRL (G n).toCon) := by
    let eIso : ∀ n : ℕ, RLIso (QuotientRL (G n).toCon) (Fin (n + 1) → Bool) :=
      fun n ↦ Classical.choice (hiso n)
    obtain ⟨emb, hemb_inj, hemb_surj⟩ := hsub_fin
    refine ⟨RLHom.pi fun n ↦ (RLIso.symm (eIso n)).toRLHom.comp
      ((RLHom.proj _ n).comp emb), ?_, fun n ↦ ?_⟩
    · intro x y hxy
      apply hemb_inj; ext n k
      have hn := (EquivLike.injective (RLIso.symm (eIso n))) (congrFun hxy n)
      exact congrFun hn k
    · rw [RLHom.proj_comp_pi]
      exact (EquivLike.surjective (RLIso.symm (eIso n))).comp (hemb_surj n)
  have hne_bot : (⨅ n, G n) ≠ ⊥ := by
    intro hbot
    let z : ℕ → Bool := fun j ↦ if j = 0 then false else true
    have hz_mem : z ∈ ⨅ n, G n := by
      rw [iInf, RLFilter.mem_sInf_iff]
      rintro _ ⟨n, rfl⟩
      rw [RLHom.mem_ker_iff]; ext k
      change z (k.val + 1) = true
      simp [z]
    rw [hbot, RLFilter.mem_bot_iff_eq_one] at hz_mem
    have h0 : z 0 = true := congrFun hz_mem 0
    exact absurd h0 (by decide)
  exact ⟨G, hsys, hsub_quot, hne_bot⟩

/-- Krull prime-filter separation: for every `a ≠ 1` in `L`, there exists a prime
filter `P` of `L` with `a ∉ P`. -/
theorem thm_4_5_exists_prime_filter_notMem {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {a : L} (ha : a ≠ 1) :
    ∃ P : RLFilter L, P.IsPrime ∧ a ∉ P := by
  have ha_bot : a ∉ (⊥ : RLFilter L) := by rwa [RLFilter.mem_bot_iff_eq_one]
  obtain ⟨P, hP, -, haP⟩ := RLFilter.exists_isPrime_notMem ha_bot
  exact ⟨P, hP, haP⟩

/-- Every proper filter of a residuated lattice is the intersection of the nonempty family of prime
filters containing it. -/
theorem cor_4_6_proper_filter_eq_sInf_prime {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] {F : RLFilter L} (hF : F.IsProper) :
    {P : RLFilter L | P.IsPrime ∧ F ≤ P}.Nonempty ∧
    F = sInf {P : RLFilter L | P.IsPrime ∧ F ≤ P} ∧
    (F : Set L) = ⋂ (P : RLFilter L) (_ : P.IsPrime ∧ F ≤ P), (P : Set L) := by
  obtain ⟨P₀, hP₀, hFP₀⟩ := hF.exists_isPrime_ge
  refine ⟨⟨P₀, hP₀, hFP₀⟩, RLFilter.eq_sInf_isPrime_ge F, ?_⟩
  ext x
  conv_lhs => rw [RLFilter.eq_sInf_isPrime_ge F]
  change x ∈ sInf {P : RLFilter L | P.IsPrime ∧ F ≤ P} ↔ _
  rw [RLFilter.mem_sInf_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, SetLike.mem_coe]

/-- In any commutative integral residuated lattice `L`, the intersection of all prime filters is
`{1}`. -/
theorem cor_4_7_sInf_prime_eq_bot (L : Type*) [CommResiduatedLattice L]
    [IsIntegralResiduated L] :
    sInf {P : RLFilter L | P.IsPrime} = (⊥ : RLFilter L) ∧
    (⋂ (P : RLFilter L) (_ : P.IsPrime), (P : Set L)) = {(1 : L)} := by
  refine ⟨RLFilter.sInf_isPrime_eq_bot, ?_⟩
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h1 P _ ↦ h1 ▸ P.one_mem⟩
  by_contra hne
  obtain ⟨P, hP, hxP⟩ := thm_4_5_exists_prime_filter_notMem hne
  exact hxP (hx P hP)

/-- `(L, 𝒯_ℱ)` is discrete if and only if `{1} = ⊥ ∈ ℱ` (`main.tex:633`). -/
theorem discreteTopology_filterSystemTopology_iff {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {ℱ : Set (RLFilter L)} (hℱ : IsFilterSystem ℱ) :
    @DiscreteTopology L (filterSystemTopology hℱ) ↔ (⊥ : RLFilter L) ∈ ℱ := by
  let _ : TopologicalSpace L := filterSystemTopology hℱ
  constructor
  · intro hdisc
    have hopen : IsOpen ({(1 : L)} : Set L) := isOpen_discrete {(1 : L)}
    obtain ⟨F, hF, hsub⟩ := (isOpen_filterSystemTopology_iff hℱ).mp hopen 1 rfl
    rw [F.one_coset] at hsub
    have hFbot : F = ⊥ := le_bot_iff.mp fun x hx ↦
      RLFilter.mem_bot_iff_eq_one.mpr (Set.mem_singleton_iff.mp (hsub hx))
    rwa [← hFbot]
  · intro hbot
    rw [discreteTopology_iff_forall_isOpen]
    intro U
    rw [isOpen_filterSystemTopology_iff hℱ]
    intro x hxU
    refine ⟨⊥, hbot, fun y hy ↦ ?_⟩
    rw [RLFilter.mem_coset_iff, RLFilter.mem_bot_iff_eq_one] at hy
    have h₁ := CommResiduatedLattice.himp_eq_one_iff.mp
      (CommResiduatedLattice.mul_eq_one_iff.mp hy).1
    have h₂ := CommResiduatedLattice.himp_eq_one_iff.mp
      (CommResiduatedLattice.mul_eq_one_iff.mp hy).2
    rwa [le_antisymm h₂ h₁]

/-- `(L, 𝒯_ℱ)` is indiscrete (anti-discrete) if and only if `ℱ = {⊤}` (`main.tex:634`). -/
theorem indiscrete_filterSystemTopology_iff {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {ℱ : Set (RLFilter L)} (hℱ : IsFilterSystem ℱ) :
    (∀ U : Set L, IsOpen[filterSystemTopology hℱ] U → U = ∅ ∨ U = Set.univ) ↔
      ℱ = {(⊤ : RLFilter L)} := by
  constructor
  · intro hind
    obtain ⟨F₀, hF₀⟩ := hℱ.1
    ext F
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hF ↦ ?_, fun htop ↦ ?_⟩
    · have hopen : IsOpen[filterSystemTopology hℱ] (F : Set L) := by
        rw [← F.one_coset]
        exact (isClopen_coset_filterSystemTopology hℱ hF 1).2
      rcases hind (F : Set L) hopen with hemp | huniv
      · exact (Set.notMem_empty (1 : L) (hemp ▸ F.one_mem)).elim
      · exact RLFilter.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
          change x ∈ (F : Set L); rw [huniv]; trivial⟩
    · subst htop
      have hopen₀ : IsOpen[filterSystemTopology hℱ] (F₀ : Set L) := by
        rw [← F₀.one_coset]
        exact (isClopen_coset_filterSystemTopology hℱ hF₀ 1).2
      rcases hind (F₀ : Set L) hopen₀ with hemp | huniv
      · exact (Set.notMem_empty (1 : L) (hemp ▸ F₀.one_mem)).elim
      · have hF₀_top : F₀ = ⊤ := RLFilter.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
          change x ∈ (F₀ : Set L); rw [huniv]; trivial⟩
        rwa [← hF₀_top]
  · intro htop U hU
    rw [isOpen_filterSystemTopology_iff hℱ, htop] at hU
    by_cases hne : U.Nonempty
    · obtain ⟨x, hxU⟩ := hne
      obtain ⟨F, rfl, hsub⟩ := hU x hxU
      refine Or.inr (Set.eq_univ_of_forall fun y ↦ hsub ?_)
      rw [RLFilter.mem_coset_iff]
      exact trivial
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end SeparationAndPrimeFilters

section GlobalSystemAndIndecomposability

/-- The collection `ℱ(L) \ {{1}}` of all nontrivial filters of `L` (`main.tex:643`). -/
def globalNonTrivialFilters (L : Type*) [CommResiduatedLattice L] : Set (RLFilter L) :=
  {F : RLFilter L | F ≠ ⊥}

lemma globalNonTrivialFilters_def (L : Type*) [CommResiduatedLattice L] :
    globalNonTrivialFilters L = {F : RLFilter L | F ≠ ⊥} := rfl

@[simp]
lemma mem_globalNonTrivialFilters_iff {L : Type*} [CommResiduatedLattice L] {F : RLFilter L} :
    F ∈ globalNonTrivialFilters L ↔ F ≠ ⊥ := Iff.rfl

/-- `ℱ(L) \ {{1}}` is a *global system of filters* (`main.tex:643`) if it is a system of filters.
-/
def IsGlobalFilterSystem (L : Type*) [CommResiduatedLattice L] : Prop :=
  IsFilterSystem (globalNonTrivialFilters L)

lemma isGlobalFilterSystem_def (L : Type*) [CommResiduatedLattice L] :
    IsGlobalFilterSystem L = IsFilterSystem (globalNonTrivialFilters L) := rfl

/-- Predicate stating that `L` is nontrivial and has no nontrivial factor congruence (`\label{4.11}`
item (3)). -/
def HasNoNonTrivialFactorCongruence (L : Type*) [CommResiduatedLattice L] : Prop :=
  Nontrivial L ∧ ∀ θ θ' : RLCon L, RLCon.IsFactorPair θ θ' → θ = ⊥ ∨ θ = ⊤

/-- Equivalence of conditions (1) and (2) of Proposition `\label{4.11}` (`main.tex:647-648`):
`ℱ(L) \ {{1}}` is a global system of filters iff every finite intersection (including the empty
intersection `⊤`) of members of `ℱ(L) \ {{1}}` is distinct from `⊥ = {1}` (equivalently
`Nontrivial L` and binary intersections of non-`⊥` filters are non-`⊥`). -/
theorem isGlobalFilterSystem_iff_finite_inf_ne_bot (L : Type*) [CommResiduatedLattice L] :
    IsGlobalFilterSystem L ↔
      ∀ S : Finset (RLFilter L), (∀ F ∈ S, F ∈ globalNonTrivialFilters L) → S.inf id ≠ ⊥ := by
  constructor
  · rintro ⟨⟨F₀, hF₀⟩, hdir⟩ S hS
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.inf_empty]
      intro htop
      exact hF₀ (le_bot_iff.mp (htop ▸ le_top))
    | cons F T hFT ih =>
      rw [Finset.inf_cons, id]
      have hF : F ∈ globalNonTrivialFilters L := hS F (Finset.mem_cons_self F T)
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · simpa using hF
      · have hT_mem : T.inf id ∈ globalNonTrivialFilters L :=
          ih fun G hG ↦ hS G (Finset.mem_cons_of_mem hG)
        obtain ⟨H, hH, hHF, hHT⟩ := hdir F hF (T.inf id) hT_mem
        intro hbot
        exact hH (le_bot_iff.mp ((le_inf hHF hHT).trans_eq hbot))
  · intro hfin
    have htop_ne : (⊤ : RLFilter L) ≠ ⊥ := by
      simpa using hfin ∅ (by simp)
    refine ⟨⟨⊤, htop_ne⟩, fun F hF G hG ↦ ?_⟩
    classical
    refine ⟨F ⊓ G, ?_, inf_le_left, inf_le_right⟩
    have hpair := hfin {F, G} (by
      intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hG'
      · exact hF
      · obtain rfl := Finset.mem_singleton.mp hG'; exact hG)
    simpa using hpair

/-- Equivalence of conditions (3) and (4) of Proposition `\label{4.11}` (`main.tex:649-650`). -/
theorem hasNoNonTrivialFactorCongruence_iff_isDirectlyIndecomposable (L : Type*)
    [CommResiduatedLattice L] :
    HasNoNonTrivialFactorCongruence L ↔ IsDirectlyIndecomposable L := by
  refine and_congr_right fun _ ↦ forall₂_congr fun θ₁ θ₂ ↦ forall_congr' fun hfac ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h₁ ↦ Or.inl h₁.1) (fun h₂ ↦ Or.inr h₂.1)⟩
  rcases h with rfl | rfl
  · refine Or.inl ⟨rfl, RLCon.ext fun ⟨x, y⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩
    obtain ⟨z, hxz, hzy⟩ := RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hfac.2 (x, y))
    rwa [RLCon.mem_bot_iff.mp hxz]
  · refine Or.inr ⟨rfl, le_bot_iff.mp (by simpa using hfac.1.le)⟩

/-- Characterization of direct indecomposability (`main.tex:643`): `L` is directly
indecomposable iff `L` is nontrivial and not isomorphic (`RLIso`) to a direct product of two
nontrivial bounded commutative integral residuated lattices. -/
theorem isDirectlyIndecomposable_iff_not_nonempty_iso_prod (L : Type u)
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L] :
    IsDirectlyIndecomposable L ↔
      Nontrivial L ∧
        ¬ ∃ (L₁ L₂ : Type u) (_ : CommResiduatedLattice L₁) (_ : BoundedOrder L₁)
          (_ : IsIntegralResiduated L₁) (_ : CommResiduatedLattice L₂) (_ : BoundedOrder L₂)
          (_ : IsIntegralResiduated L₂),
          Nontrivial L₁ ∧ Nontrivial L₂ ∧ Nonempty (RLIso L (L₁ × L₂)) := by
  rw [isDirectlyIndecomposable_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨L₁, L₂, _, _, _, _, _, _, hnt₁, hnt₂, ⟨e⟩⟩ ↦ ?_,
    fun hnot e ⟨f, hef⟩ ↦ ?_⟩
  · let u : L := RLIso.symm e ((1 : L₁), (⊥ : L₂))
    let v : L := RLIso.symm e ((⊥ : L₁), (1 : L₂))
    have huv : IsBooleanComplementPair u v := by
      refine ⟨?_, ?_⟩
      · apply (EquivLike.injective e)
        rw [e.map_sup, e.apply_symm_apply, e.apply_symm_apply, e.map_one]
        ext <;> simp [IsIntegralResiduated.one_eq_top]
      · apply (EquivLike.injective e)
        rw [e.map_mul, e.apply_symm_apply, e.apply_symm_apply, e.map_bot]
        ext <;> simp [CommResiduatedLattice.mul_bot]
    rcases h u ⟨v, huv⟩ with hu_bot | hu_top
    · have h1 : (1 : L₁) = ⊥ := by
        have heu := congrArg Prod.fst (e.apply_symm_apply ((1 : L₁), (⊥ : L₂)))
        simpa [u, hu_bot, e.map_bot] using heu.symm
      obtain ⟨x, y, hxy⟩ := hnt₁
      have hx : x = ⊥ := le_bot_iff.mp ((IsIntegralResiduated.le_one x).trans_eq h1)
      have hy : y = ⊥ := le_bot_iff.mp ((IsIntegralResiduated.le_one y).trans_eq h1)
      exact hxy (hx.trans hy.symm)
    · have h2 : (⊥ : L₂) = ⊤ := by
        have heu := congrArg Prod.snd (e.apply_symm_apply ((1 : L₁), (⊥ : L₂)))
        simpa [u, hu_top, e.map_top] using heu.symm
      exact bot_ne_top h2
  · by_contra! hne
    refine hnot ⟨QuotientRL (RLFilter.principal e).toCon,
      QuotientRL (RLFilter.principal f).toCon,
      inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_, ?_, ⟨RLCon.productIsoOfCompl hef⟩⟩
    · refine ⟨⟨QuotientRL.mk _ ⊥, QuotientRL.mk _ 1, fun hmk ↦ hne.1 ?_⟩⟩
      have hmem : (⊥ : L) ∈ RLFilter.principal e := by
        have h1 := (QuotientRL.mk_eq_one_iff (RLFilter.principal e).toCon).mp hmk
        rwa [RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.mem_toNormalRLFilter] at h1
      exact le_bot_iff.mp (hef.mem_principal_iff.mp hmem)
    · refine ⟨⟨QuotientRL.mk _ ⊥, QuotientRL.mk _ 1, fun hmk ↦ hne.2 ?_⟩⟩
      have hmem : (⊥ : L) ∈ RLFilter.principal f := by
        have h1 := (QuotientRL.mk_eq_one_iff (RLFilter.principal f).toCon).mp hmk
        rwa [RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.mem_toNormalRLFilter] at h1
      have hf_bot : f = ⊥ := le_bot_iff.mp (hef.symm.mem_principal_iff.mp hmem)
      have h1e : (1 : L) = e := by simpa [hf_bot] using hef.1.symm
      exact h1e.symm.trans IsIntegralResiduated.one_eq_top

/-- Valid forward implication `(1) → (4)` in Proposition `\label{4.11}`: if `ℱ(L) \ {{1}}` is a
global system of filters (i.e. `L` is finitely subdirectly irreducible), then `L` is directly
indecomposable. -/
theorem IsGlobalFilterSystem.isDirectlyIndecomposable {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] (h : IsGlobalFilterSystem L) :
    IsDirectlyIndecomposable L := by
  obtain ⟨⟨F₀, hF₀⟩, hdir⟩ := h
  have hnt : Nontrivial L := by
    by_contra! hsub
    apply hF₀
    ext x
    exact ⟨fun _ ↦ RLFilter.mem_bot_iff_eq_one.mpr (hsub.elim x 1),
      fun _ ↦ hsub.elim 1 x ▸ F₀.one_mem⟩
  rw [← hasNoNonTrivialFactorCongruence_iff_isDirectlyIndecomposable]
  refine ⟨hnt, fun θ₁ θ₂ ⟨hinf, hcomp⟩ ↦ ?_⟩
  by_contra! hboth
  have hθ₂_ne : θ₂ ≠ ⊥ := by
    intro hb₂
    apply hboth.2
    ext ⟨x, y⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨z, hxz, hzy⟩ := RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hcomp (x, y))
    have hzy_eq : z = y := RLCon.mem_bot_iff.mp (hb₂ ▸ hzy)
    rwa [← hzy_eq]
  let e := RLFilter.rlFilterOrderIsoRLCon (L := L)
  have hF₁ : e.symm θ₁ ≠ ⊥ := fun hb ↦ hboth.1 (e.symm.injective (hb.trans (map_bot e.symm).symm))
  have hF₂ : e.symm θ₂ ≠ ⊥ := fun hb ↦ hθ₂_ne (e.symm.injective (hb.trans (map_bot e.symm).symm))
  obtain ⟨H, hH, hH₁, hH₂⟩ := hdir _ hF₁ _ hF₂
  have hcap : e.symm θ₁ ⊓ e.symm θ₂ = ⊥ := by
    rw [← map_inf e.symm, hinf, map_bot]
  exact hH (le_bot_iff.mp ((le_inf hH₁ hH₂).trans_eq hcap))

/-- Five-element Heyting algebra `0 ⊕ (2 × 2)` (`bot < mid < left, right < top` with `left ⊓ right =
mid` and `left ⊔ right = top`), serving as a finite directly indecomposable residuated lattice whose
nontrivial filters `{left, top}` and `{right, top}` intersect in `{top} = ⊥`. -/
inductive FiveElemDiamondRL : Type
  | bot : FiveElemDiamondRL
  | mid : FiveElemDiamondRL
  | left : FiveElemDiamondRL
  | right : FiveElemDiamondRL
  | top : FiveElemDiamondRL
  deriving DecidableEq, Repr

namespace FiveElemDiamondRL

/-- Explicit enumeration of `FiveElemDiamondRL` (`card = 5`). -/
instance instFintype : Fintype FiveElemDiamondRL where
  elems := {.bot, .mid, .left, .right, .top}
  complete x := by cases x <;> decide

/-- Lattice join on `FiveElemDiamondRL`. -/
def supOp : FiveElemDiamondRL → FiveElemDiamondRL → FiveElemDiamondRL
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .mid, y => y
  | x, .mid => x
  | .left, .left => .left
  | .right, .right => .right
  | .left, .right => .top
  | .right, .left => .top

/-- Lattice meet on `FiveElemDiamondRL`. -/
def infOp : FiveElemDiamondRL → FiveElemDiamondRL → FiveElemDiamondRL
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid, _ => .mid
  | _, .mid => .mid
  | .left, .left => .left
  | .right, .right => .right
  | .left, .right => .mid
  | .right, .left => .mid

/-- Partial-order boolean test `infOp x y = x` on `FiveElemDiamondRL`. -/
def leBool (x y : FiveElemDiamondRL) : Bool :=
  decide (infOp x y = x)

/-- Heyting residuum `x ⇨ y = sup {z | x ⊓ z ≤ y}` on `FiveElemDiamondRL`. -/
def himpOp (x y : FiveElemDiamondRL) : FiveElemDiamondRL :=
  List.foldr (fun z acc ↦ if leBool (infOp x z) y then supOp z acc else acc) .bot
    [.bot, .mid, .left, .right, .top]

/-- Bounded lattice structure on `FiveElemDiamondRL`. -/
instance instLattice : Lattice FiveElemDiamondRL where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable partial order on `FiveElemDiamondRL`. -/
instance instDecidableLE :
    DecidableRel (· ≤ · : FiveElemDiamondRL → FiveElemDiamondRL → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded-order structure on `FiveElemDiamondRL`. -/
instance instBoundedOrder : BoundedOrder FiveElemDiamondRL where
  bot := .bot
  bot_le x := by cases x <;> decide
  top := .top
  le_top x := by cases x <;> decide

/-- Commutative residuated-lattice structure on `FiveElemDiamondRL` with `* = ⊓` and `1 = top`. -/
instance instCommResiduatedLattice : CommResiduatedLattice FiveElemDiamondRL where
  mul := infOp
  one := .top
  himp := himpOp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide
  mul_le_iff_le_himp {x y z} := by
    change leBool (infOp x y) z = true ↔ leBool y (himpOp x z) = true
    cases x <;> cases y <;> cases z <;> decide

/-- Integrality of `FiveElemDiamondRL`. -/
instance instIsIntegralResiduated : IsIntegralResiduated FiveElemDiamondRL where
  le_one x := by cases x <;> decide

/-- `FiveElemDiamondRL` is directly indecomposable. -/
theorem isDirectlyIndecomposable : IsDirectlyIndecomposable FiveElemDiamondRL := by
  rw [isDirectlyIndecomposable_iff]
  refine ⟨⟨.bot, .top, by decide⟩, fun e ⟨f, hef⟩ ↦ ?_⟩
  rcases hef with ⟨hsup, hmul⟩
  cases e <;> cases f <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact absurd hsup (by decide)
    | exact absurd hmul (by decide)

/-- `FiveElemDiamondRL` fails `IsGlobalFilterSystem` because `{left, top} ⊓ {right, top} = {top}`.
-/
theorem not_isGlobalFilterSystem : ¬ IsGlobalFilterSystem FiveElemDiamondRL := by
  rw [isGlobalFilterSystem_iff_finite_inf_ne_bot]
  push Not
  let F_left : RLFilter FiveElemDiamondRL := RLFilter.principal .left
  let F_right : RLFilter FiveElemDiamondRL := RLFilter.principal .right
  have hFL_ne : F_left ≠ ⊥ := fun h ↦ by
    have hm : FiveElemDiamondRL.left ∈ (⊥ : RLFilter FiveElemDiamondRL) :=
      h ▸ RLFilter.self_mem_principal FiveElemDiamondRL.left
    exact absurd (RLFilter.mem_bot_iff_eq_one.mp hm) (by decide)
  have hFR_ne : F_right ≠ ⊥ := fun h ↦ by
    have hm : FiveElemDiamondRL.right ∈ (⊥ : RLFilter FiveElemDiamondRL) :=
      h ▸ RLFilter.self_mem_principal FiveElemDiamondRL.right
    exact absurd (RLFilter.mem_bot_iff_eq_one.mp hm) (by decide)
  classical
  refine ⟨{F_left, F_right}, ?_, ?_⟩
  · intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hR
    · exact hFL_ne
    · obtain rfl := Finset.mem_singleton.mp hR; exact hFR_ne
  · ext x
    simp only [Finset.inf_insert, Finset.inf_singleton, id_eq, RLFilter.mem_inf_iff,
      F_left, F_right, RLFilter.mem_principal_iff, RLFilter.mem_bot_iff_eq_one]
    have hpow_left : ∀ n : ℕ, (.left : FiveElemDiamondRL) ^ n = if n = 0 then .top else .left := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => cases k <;> simp [pow_succ, ih]; rfl
    have hpow_right :
        ∀ n : ℕ, (.right : FiveElemDiamondRL) ^ n = if n = 0 then .top else .right := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => cases k <;> simp [pow_succ, ih]; rfl
    cases x with
    | top =>
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩⟩⟩
    | bot =>
      refine ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rw [hpow_left] at hm
      split_ifs at hm <;> exact absurd hm (by decide)
    | mid =>
      refine ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rw [hpow_left] at hm
      split_ifs at hm <;> exact absurd hm (by decide)
    | left =>
      refine ⟨fun ⟨_, ⟨n, hn⟩⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rw [hpow_right] at hn
      split_ifs at hn <;> exact absurd hn (by decide)
    | right =>
      refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rw [hpow_left] at hm
      split_ifs at hm <;> exact absurd hm (by decide)

end FiveElemDiamondRL

/-- Non-vacuity of Proposition `\label{4.11}` hypotheses: `FiveElemDiamondRL` is a finite bounded
commutative integral residuated lattice that is directly indecomposable. -/
theorem prop_4_8_hypotheses_nonvacuous :
    Finite FiveElemDiamondRL ∧ IsDirectlyIndecomposable FiveElemDiamondRL :=
  ⟨inferInstance, FiveElemDiamondRL.isDirectlyIndecomposable⟩

/-- Disproof of the `(4) → (1)` equivalence direction of Proposition `\label{4.11}`
(`main.tex:644-653`, `arXiv:2302.11333v1`): direct indecomposability does not imply that
`ℱ(L) \ {{1}}` is a global system of filters. -/
theorem not_prop_4_8_directlyIndecomposable_implies_globalFilterSystem :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L],
        IsDirectlyIndecomposable L → IsGlobalFilterSystem L) :=
  fun hall ↦ FiveElemDiamondRL.not_isGlobalFilterSystem
    (hall FiveElemDiamondRL FiveElemDiamondRL.isDirectlyIndecomposable)

end GlobalSystemAndIndecomposability

section SubdirectIrreducibilityAndGlobalTopology

/-- Every subdirectly irreducible residuated lattice has a minimum nontrivial filter `sInf (ℱ(L) \
{{1}}) ≠ ⊥`, so `ℱ(L) \ {{1}}` is a global system of filters. -/
theorem isGlobalFilterSystem_of_isSubdirectlyIrreducible {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] (h : IsSubdirectlyIrreducible L) :
    IsGlobalFilterSystem L := by
  obtain ⟨_, hmin_ne⟩ := isSubdirectlyIrreducible_iff_filters.mp h
  let M : RLFilter L := sInf (globalNonTrivialFilters L)
  exact ⟨⟨M, hmin_ne⟩, fun F hF G hG ↦ ⟨M, hmin_ne, sInf_le hF, sInf_le hG⟩⟩

/-- Lemma `\label{4.12}` (`main.tex:663-665`): if `L` is subdirectly irreducible (hence directly
indecomposable with global filter system `ℱ(L) \ {{1}}`), then `(L, 𝒯_{ℱ(L) \ {{1}}})` is
non-discrete. -/
theorem lem_4_9_subdirectlyIrreducible_nonDiscrete {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] (h : IsSubdirectlyIrreducible L) :
    ¬ @DiscreteTopology L
      (filterSystemTopology (isGlobalFilterSystem_of_isSubdirectlyIrreducible h)) := by
  rw [discreteTopology_filterSystemTopology_iff
    (isGlobalFilterSystem_of_isSubdirectlyIrreducible h)]
  exact fun hbot ↦ hbot rfl

/-- Topology `⨅ F ∈ ℱ(L) \ {{1}}, τ_F` (the supremum of all non-discrete simple filter topologies
on `L`), coinciding with `filterSystemTopology` whenever `IsGlobalFilterSystem L` holds. -/
@[instance_reducible]
def globalGeneratedTopology (L : Type*) [CommResiduatedLattice L] : TopologicalSpace L :=
  ⨅ F : globalNonTrivialFilters L, F.1.toCon.isLatticeCongruence.toSetoid.quotientTopology

/-- Agreement between `globalGeneratedTopology L` and `filterSystemTopology h` whenever `h :
IsGlobalFilterSystem L`. -/
theorem globalGeneratedTopology_eq_filterSystemTopology {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] (h : IsGlobalFilterSystem L) :
    globalGeneratedTopology L = filterSystemTopology h := by
  have hsys : IsFilterSystem (globalNonTrivialFilters L) := h
  change globalGeneratedTopology L = filterSystemTopology hsys
  rw [filterSystemTopology_def, congruenceSystemTopology_eq_iInf]
  refine le_antisymm (le_iInf fun θ ↦ ?_) (le_iInf fun F ↦ ?_)
  · rcases θ.2 with ⟨F, hF, hθ⟩
    rw [← hθ]
    exact iInf_le (fun G : globalNonTrivialFilters L ↦
      G.1.toCon.isLatticeCongruence.toSetoid.quotientTopology) ⟨F, hF⟩
  · exact iInf_le (fun θ : filterSystemSetoidFamily (globalNonTrivialFilters L) ↦
      θ.1.quotientTopology) ⟨F.1.toCon.isLatticeCongruence.toSetoid, F.1, F.2, rfl⟩

/-- Theorem `\label{4.13}` (`main.tex:670-671`, global-system form): if `ℱ(L) \ {{1}}` is a global
system of filters and `L` satisfies `DCC`, then `L` is subdirectly irreducible (with non-discrete
`𝒯_{ℱ(L) \ {{1}}}`). -/
theorem thm_4_10_subdirectlyIrreducible_iff_nonDiscrete_of_global {L : Type*}
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
    (hglob : IsGlobalFilterSystem L) (hdcc : SatisfiesFilterDCC L) :
    IsSubdirectlyIrreducible L ↔ ¬ @DiscreteTopology L (filterSystemTopology hglob) := by
  refine ⟨fun hsi ↦ lem_4_9_subdirectlyIrreducible_nonDiscrete hsi, fun _ ↦ ?_⟩
  have h13 := (prop_4_3_dcc_tfae L).out 1 3
  obtain ⟨M, hM_mem, hM_le⟩ := h13.mp hdcc _ hglob
  have hnt : Nontrivial L := (hglob.isDirectlyIndecomposable).1
  refine isSubdirectlyIrreducible_iff_filters.mpr ⟨hnt, ?_⟩
  have hsInf : sInf {F : RLFilter L | F ≠ ⊥} = M :=
    le_antisymm (sInf_le hM_mem) (le_sInf fun F hF ↦ hM_le hF)
  rw [hsInf]
  exact hM_mem

/-- Theorem `\label{4.13}` (`main.tex:670-671`, general form): for any residuated lattice `L`
satisfying `DCC`, `L` is subdirectly irreducible if and only if `globalGeneratedTopology L` is
non-discrete. -/
theorem thm_4_10_subdirectlyIrreducible_iff_nonDiscrete {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] (hdcc : SatisfiesFilterDCC L) :
    IsSubdirectlyIrreducible L ↔ ¬ @DiscreteTopology L (globalGeneratedTopology L) := by
  constructor
  · intro hsi
    rw [globalGeneratedTopology_eq_filterSystemTopology
      (isGlobalFilterSystem_of_isSubdirectlyIrreducible hsi)]
    exact lem_4_9_subdirectlyIrreducible_nonDiscrete hsi
  · intro hndisc
    have hglob : IsGlobalFilterSystem L := by
      rw [isGlobalFilterSystem_iff_finite_inf_ne_bot]
      intro S hS hinf_bot
      apply hndisc
      let _ : TopologicalSpace L := globalGeneratedTopology L
      rw [discreteTopology_iff_forall_isOpen]
      have hone_open : IsOpen[globalGeneratedTopology L] ({(1 : L)} : Set L) := by
        have h1_eq : ({(1 : L)} : Set L) = ⋂ F ∈ S, (F : Set L) := by
          ext x
          simp only [Set.mem_singleton_iff, Set.mem_iInter, SetLike.mem_coe]
          rw [← RLFilter.mem_bot_iff_eq_one, ← hinf_bot]
          have hmem_inf : ∀ (T : Finset (RLFilter L)) (z : L),
              z ∈ T.inf id ↔ ∀ G ∈ T, z ∈ G := by
            intro T
            induction T using Finset.cons_induction with
            | empty => simp
            | cons G R _ ih =>
              intro z
              simp [Finset.inf_cons, RLFilter.mem_inf_iff, ih z]
          exact hmem_inf S x
        rw [h1_eq]
        refine isOpen_biInter_finset fun F hFS ↦ ?_
        have hF_ne : F ≠ ⊥ := hS F hFS
        have hle : globalGeneratedTopology L ≤
            F.toCon.isLatticeCongruence.toSetoid.quotientTopology :=
          iInf_le (fun G : globalNonTrivialFilters L ↦
            G.1.toCon.isLatticeCongruence.toSetoid.quotientTopology) ⟨F, hF_ne⟩
        apply hle
        rw [Setoid.isOpen_quotientTopology_iff]
        intro a b ha hab
        have hcos : b ∈ F.coset a := by
          rwa [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def]
        exact F.mem_of_le (F.mul_mem ha (RLFilter.mem_coset_iff.mp hcos)) <| by
          calc a * ((a ⇨ b) * (b ⇨ a))
              ≤ a * (a ⇨ b) := CommResiduatedLattice.mul_le_mul le_rfl
                (CommResiduatedLattice.mul_le_left _ _)
            _ ≤ b := CommResiduatedLattice.mul_himp_le a b
      have htopRL : @IsTopologicalRL L _ (globalGeneratedTopology L) := by
        let Y : Set (RLFilter L) :=
          {G : RLFilter L | ∃ T : Finset (RLFilter L),
            (∀ F ∈ T, F ∈ globalNonTrivialFilters L) ∧ G = T.inf id}
        have hY : IsFilterSystem Y := by
          refine ⟨⟨⊤, ∅, by simp, by simp⟩, ?_⟩
          rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
          classical
          refine ⟨(T₁ ∪ T₂).inf id, ⟨T₁ ∪ T₂, fun F hF ↦ ?_, rfl⟩, ?_, ?_⟩
          · exact (Finset.mem_union.mp hF).elim (hT₁ F) (hT₂ F)
          · exact Finset.inf_mono Finset.subset_union_left
          · exact Finset.inf_mono Finset.subset_union_right
        have heq_Y : globalGeneratedTopology L = filterSystemTopology hY := by
          have hmem_finset : ∀ (W : Finset (RLFilter L)) (x y : L),
              (x, y) ∈ (W.inf id).toCon ↔ ∀ F ∈ W, (x, y) ∈ F.toCon := by
            intro W x y
            rw [← RLFilter.rlFilterOrderIsoRLCon_apply, map_finset_inf]
            induction W using Finset.cons_induction with
            | empty => simp [RLCon.mem_top_iff]
            | cons F R _ ih =>
              rw [Finset.inf_cons, RLCon.mem_inf_iff, Function.comp_apply, id,
                RLFilter.rlFilterOrderIsoRLCon_apply, ih]
              simp
          rw [filterSystemTopology_def, congruenceSystemTopology_eq_iInf]
          refine le_antisymm (le_iInf fun θ ↦ ?_) ?_
          · rcases θ.2 with ⟨_, ⟨T, hT, rfl⟩, hθ⟩
            rw [← hθ]
            intro U hU
            rw [Setoid.isOpen_quotientTopology_iff] at hU
            have hopen_eq : U = ⋃ x ∈ U, ⋂ F ∈ T, F.coset x := by
              ext z
              simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop]
              refine ⟨fun hz ↦ ⟨z, hz, fun F _ ↦ F.self_mem_coset z⟩,
                fun ⟨x, hxU, hzT⟩ ↦ hU hxU ?_⟩
              exact (hmem_finset T x z).mpr fun F hFT ↦ by
                have hzc := hzT F hFT
                rwa [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def] at hzc
            rw [hopen_eq]
            refine @isOpen_biUnion L L (globalGeneratedTopology L) U _ fun x _ ↦
              @isOpen_biInter_finset L _ (globalGeneratedTopology L) T _ fun F hFT ↦ ?_
            have hle : globalGeneratedTopology L ≤
                F.toCon.isLatticeCongruence.toSetoid.quotientTopology :=
              iInf_le (fun H : globalNonTrivialFilters L ↦
                H.1.toCon.isLatticeCongruence.toSetoid.quotientTopology) ⟨F, hT F hFT⟩
            apply hle
            have heq_cls : F.coset x = {y : L | F.toCon.isLatticeCongruence.toSetoid x y} := by
              ext y; rw [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def]; rfl
            rw [heq_cls]
            exact F.toCon.isLatticeCongruence.toSetoid.isOpen_class_quotientTopology x
          · refine le_iInf fun F ↦ iInf_le
              (fun θ : filterSystemSetoidFamily Y ↦ θ.1.quotientTopology)
              ⟨F.1.toCon.isLatticeCongruence.toSetoid, F.1,
                ⟨{F.1}, fun G hG ↦ Finset.mem_singleton.mp hG ▸ F.2, by simp⟩, rfl⟩
        rw [heq_Y]
        exact isTopologicalRL_filterSystemTopology hY
      intro U
      have hU_eq : U = ⋃ x ∈ U, ({x} : Set L) := by ext z; simp
      rw [hU_eq]
      refine isOpen_biUnion fun x _ ↦ ?_
      have hx_coset : ({x} : Set L) = (⊥ : RLFilter L).coset x := by
        ext y
        simp only [Set.mem_singleton_iff, RLFilter.mem_coset_iff, RLFilter.mem_bot_iff_eq_one,
          CommResiduatedLattice.mul_eq_one_iff, CommResiduatedLattice.himp_eq_one_iff]
        exact ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁⟩
      rw [hx_coset]
      have hbot_set : ((⊥ : RLFilter L) : Set L) = {(1 : L)} := by
        ext y; exact RLFilter.mem_bot_iff_eq_one
      exact (htopRL.isOpen_filter_iff_forall_coset ⊥).mp (hbot_set ▸ hone_open) x
    rw [globalGeneratedTopology_eq_filterSystemTopology hglob] at hndisc
    exact (thm_4_10_subdirectlyIrreducible_iff_nonDiscrete_of_global hglob hdcc).mpr hndisc

/-- Theorem `\label{4.13}` (`main.tex:670-671`, directly-indecomposable hypothesis form): if
`L` is directly indecomposable and satisfies `DCC`, then `L` is subdirectly irreducible if and
only if `globalGeneratedTopology L` is non-discrete. -/
theorem thm_4_10_of_directlyIndecomposable {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] (hdi : IsDirectlyIndecomposable L)
    (hdcc : SatisfiesFilterDCC L) :
    IsSubdirectlyIrreducible L ↔ ¬ @DiscreteTopology L (globalGeneratedTopology L) :=
  have _ := hdi.1
  thm_4_10_subdirectlyIrreducible_iff_nonDiscrete hdcc

end SubdirectIrreducibilityAndGlobalTopology

section IrredundantJoinIrreducibleDecompositions

/-- Proposition `\label{5.6}` (`main.tex:685-686`): if `L` satisfies `DCC`, every nontrivial filter
`F ∈ ℱ(L) \ {{1}}` admits a unique finite irredundant decomposition into join-irreducible filters
(which is moreover nonempty). -/
theorem prop_4_11_unique_irredundant_joinIrred_decomp {L : Type*} [CommResiduatedLattice L]
    (hdcc : SatisfiesFilterDCC L) {F : RLFilter L} (hF : F ≠ ⊥) :
    (∃! S : Finset (RLFilter L), Order.IsIrredundantSupIrredDecomp F S) ∧
    ∀ S : Finset (RLFilter L), Order.IsIrredundantSupIrredDecomp F S → S.Nonempty := by
  have hwf : WellFoundedLT (RLFilter L) := (satisfiesFilterDCC_iff_wellFoundedLT L).mp hdcc
  have hex : ∃! S : Finset (RLFilter L), Order.IsIrredundantSupIrredDecomp F S := by
    classical
    have hred : ∀ S : Finset (RLFilter L), (∀ j ∈ S, SupIrred j) →
        ∃ S' ⊆ S, S'.sup id = S.sup id ∧ ∀ j ∈ S', ¬ j ≤ (S'.erase j).sup id := by
      intro S hS
      induction hcard : S.card generalizing S with
      | zero =>
        obtain rfl := Finset.card_eq_zero.mp hcard
        exact ⟨∅, Finset.Subset.refl _, rfl, by simp⟩
      | succ n ih =>
        by_cases hirr : ∀ j ∈ S, ¬ j ≤ (S.erase j).sup id
        · exact ⟨S, Finset.Subset.refl _, rfl, hirr⟩
        · push Not at hirr
          obtain ⟨j, hj, hjle⟩ := hirr
          have hsup_eq : (S.erase j).sup id = S.sup id := by
            refine le_antisymm (Finset.sup_mono (Finset.erase_subset j S)) ?_
            calc S.sup id = (insert j (S.erase j)).sup id := by rw [Finset.insert_erase hj]
              _ = id j ⊔ (S.erase j).sup id := Finset.sup_insert
              _ ≤ (S.erase j).sup id := sup_le hjle le_rfl
          obtain ⟨S', hS'sub, hS'sup, hS'irr⟩ := ih (S.erase j)
            (fun k hk ↦ hS k (Finset.erase_subset j S hk))
            (by rw [Finset.card_erase_of_mem hj, hcard]; rfl)
          exact ⟨S', hS'sub.trans (Finset.erase_subset j S), hS'sup.trans hsup_eq, hS'irr⟩
    obtain ⟨S₀, hsup₀, hirr₀⟩ := exists_supIrred_decomposition F
    obtain ⟨S, hsub, hsup, hirr⟩ := hred S₀ hirr₀
    have hS : Order.IsIrredundantSupIrredDecomp F S :=
      Order.isIrredundantSupIrredDecomp_iff_erase.mpr
        ⟨fun j hj ↦ hirr₀ (hsub hj), hsup.trans hsup₀, hirr⟩
    exact ⟨S, hS, fun T hT ↦ Order.irredundantSupIrredDecomp_unique hT hS⟩
  refine ⟨hex, fun S hS ↦ ?_⟩
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact hF hS.2.1.symm

/-- The augmented join-irreducible filter set `𝒥ℱ(L) ∪ {⊥}` (`main.tex:694-696`). -/
def joinIrredOrBotFilters (L : Type*) [CommResiduatedLattice L] : Set (RLFilter L) :=
  {F : RLFilter L | SupIrred F ∨ F = ⊥}

/-- Lemma `\label{5.10}` (`main.tex:695-697`): if `L` satisfies `DCC`, then `(𝒥ℱ(L) ∪ {⊥}, ⊇)` is
directed and cofinal in `(ℱ(L), ⊇)` (moreover every `F ≠ ⊥` contains a join-irreducible filter
`J ≤ F`). -/
theorem lem_4_12_joinIrred_cofinal {L : Type*} [CommResiduatedLattice L]
    (hdcc : SatisfiesFilterDCC L) :
    IsFilterSystem (joinIrredOrBotFilters L) ∧
    (∀ F : RLFilter L, ∃ J ∈ joinIrredOrBotFilters L, J ≤ F) ∧
    (∀ F : RLFilter L, F ≠ ⊥ → ∃ J : RLFilter L, SupIrred J ∧ J ≤ F) := by
  have hsub_irred : ∀ F : RLFilter L, F ≠ ⊥ → ∃ J : RLFilter L, SupIrred J ∧ J ≤ F := by
    intro F hF
    obtain ⟨⟨S, hS, -⟩, hne⟩ := prop_4_11_unique_irredundant_joinIrred_decomp hdcc hF
    obtain ⟨J, hJ⟩ := hne S hS
    refine ⟨J, hS.1 J hJ, ?_⟩
    rw [← hS.2.1]
    exact Finset.le_sup (f := id) hJ
  refine ⟨⟨⟨⊥, Or.inr rfl⟩, fun F _ G _ ↦ ?_⟩, fun F ↦ ?_, hsub_irred⟩
  · by_cases hcap : F ⊓ G = ⊥
    · exact ⟨⊥, Or.inr rfl, bot_le, bot_le⟩
    · obtain ⟨J, hJ, hJle⟩ := hsub_irred (F ⊓ G) hcap
      exact ⟨J, Or.inl hJ, hJle.trans inf_le_left, hJle.trans inf_le_right⟩
  · by_cases hF : F = ⊥
    · subst hF; exact ⟨⊥, Or.inr rfl, le_rfl⟩
    · obtain ⟨J, hJ, hJF⟩ := hsub_irred F hF
      exact ⟨J, Or.inl hJ, hJF⟩

/-- Subset of `(FiniteIndexFilter L)ᵒᵈ` consisting of join-irreducible finite-index filters together
with `⊥`. -/
def joinIrredProfiniteSet (L : Type*) [CommResiduatedLattice L] :
    Set (FiniteIndexFilter L)ᵒᵈ :=
  {i : (FiniteIndexFilter L)ᵒᵈ | (OrderDual.ofDual i).1 ∈ joinIrredOrBotFilters L}

/-- Restricted `RLInverseSystem` witness over `joinIrredProfiniteSet L`. -/
local instance instFactRLInverseSystemJoinIrred (L : Type*) [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] :
    Fact (RLInverseSystem
      (P := fun j : joinIrredProfiniteSet L ↦ QuotientRL (OrderDual.ofDual j.1).1.toCon)
      (fun _ _ h ↦ profiniteCompletionBond L h)) :=
  DirectedInverseLimit.instFactRLInverseSystemRestrict
    (P := fun i : (FiniteIndexFilter L)ᵒᵈ ↦ QuotientRL (OrderDual.ofDual i).1.toCon)
    (f := profiniteCompletionBond L) (joinIrredProfiniteSet L)

/-- Theorem `\label{5.11}` (`main.tex:710-712`): for any finite residuated lattice `L`, its
profinite completion `ProfiniteCompletion L` is isomorphic to the inverse limit over
`𝒥ℱ(L) ∪ {⊥}`. -/
noncomputable def thm_4_13_finite_profiniteCompletion_iso (L : Type*) [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] [Finite L] :
    RLIso (ProfiniteCompletion L)
      (DirectedInverseLimit
        (fun j : joinIrredProfiniteSet L ↦ QuotientRL (OrderDual.ofDual j.1).1.toCon)
        (fun _ _ h ↦ profiniteCompletionBond L h)) := by
  have hdcc : SatisfiesFilterDCC L := satisfiesFilterDCC_of_finite L
  have hcof : ∀ i : (FiniteIndexFilter L)ᵒᵈ, ∃ j ∈ joinIrredProfiniteSet L, i ≤ j := by
    intro i
    obtain ⟨J, hJ_mem, hJi⟩ := (lem_4_12_joinIrred_cofinal hdcc).2.1 (OrderDual.ofDual i).1
    have hJ_fin : Finite (QuotientRL J.toCon) :=
      Finite.of_surjective _ (QuotientRL.mkRLHom_surjective J.toCon)
    exact ⟨OrderDual.toDual ⟨J, hJ_fin⟩, hJ_mem, show J ≤ (OrderDual.ofDual i).1 from hJi⟩
  exact prop_3_3_cofinal_inverse_limit_iso hcof

end IrredundantJoinIrreducibleDecompositions

end Papers.arxiv_2302_11333
