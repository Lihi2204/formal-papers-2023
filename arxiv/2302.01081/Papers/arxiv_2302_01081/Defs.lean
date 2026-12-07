module

/- Source paper attribution (adapted work):
   Author: Amartya Goswami.
   Title: "$k$-spaces of non-domain-valued geometric points", arXiv:2302.01081 (v2),
   https://arxiv.org/abs/2302.01081v2 (Applied General Topology 25(2) (2024), 375-383).
   Copyright © 2023 Amartya Goswami. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5, Disclaimer of Warranties).
   Adaptation: this Lean 4 module is an AI-generated formalization adapted and modified from
   the source paper; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Topology.Order.LowerSpectral
public import PaperLib.Topology.TopologicalSpace.Bases.ClosedSubbasis.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Proper Ideal Spectra, Zero Loci, Vanishing Ideals, and the $k$-Topology

This module formalizes the foundational algebraic and topological constructions of
Amartya Goswami, *"$k$-spaces of non-domain-valued geometric points"*, arXiv:2302.01081v2
(Section 1, Section 2 up to Remark 2.3, and the opening definition and Zariski comparison of
Section 2.1).

Given a commutative semiring `A`, the *proper ideal spectrum* `ProperSpectrum A`
($\mathrm{Spi}\,A$) consists of all proper ideals `I ≠ ⊤` of `A`. The operators
`ProperSpectrum.zeroLocus` ($\mathcal{V}$) and `ProperSpectrum.vanishingIdeal` ($\mathcal{I}$)
form an antitone Galois connection between subsets (or ideals) of `A` and subsets of
`ProperSpectrum A`. Unlike on `PrimeSpectrum A`, the family `ProperSpectrum.closedSubbasis A`
($\mathcal{C}_{\mathcal{V}} = \{\mathcal{V}(\mathfrak{a}) \mid \mathfrak{a} \in \mathrm{Idl}\,A\}$)
need not be closed under finite unions, so it serves as a closed subbasis generating the
*$k$-topology* on `ProperSpectrum A`. This topology embeds openly into the lower topology
`Topology.WithLower (Ideal A)` on the lattice of all ideals and induces the Zariski topology on
`PrimeSpectrum A`.

## Main declarations

- `ProperSpectrum`, `ProperSpectrum.equivSubtype`, `ProperSpectrum.bot`,
  `ProperSpectrum.nonempty_properSpectrum_zmod_four_witness`, `PrimeSpectrum.toProperSpectrum`,
  `PrimeSpectrum.range_toProperSpectrum`, `PrimeSpectrum.not_surjective_toProperSpectrum_zmod_four`:
  the proper ideal spectrum $\mathrm{Spi}\,A$, its partial order, least element, non-vacuity, and
  strict inclusion from `PrimeSpectrum A`.
- `ProperSpectrum.zeroLocus`, `ProperSpectrum.vanishingIdeal`, `ProperSpectrum.gc`,
  `ProperSpectrum.gcIdeal`: $\mathcal{V}$, $\mathcal{I}$, and their antitone Galois connections.
- `ProperSpectrum.zeroLocus_span`, `ProperSpectrum.surjective_zeroLocus_iff`,
  `ProperSpectrum.not_surjective_zeroLocus_zmod_four`,
  `ProperSpectrum.zeroLocus_radical_subset`, `ProperSpectrum.zeroLocus_radical_ssubset_iff`,
  `ProperSpectrum.zmod_four_bot_nonRadical_counterexample`,
  `ProperSpectrum.int_span_four_nonRadical_domain_counterexample`,
  `ProperSpectrum.zeroLocus_union_subset_zeroLocus_inf`,
  `ProperSpectrum.zeroLocus_inf_subset_zeroLocus_mul`,
  `ProperSpectrum.zeroLocus_union_ssubset_zeroLocus_inf_zmod_six`,
  `ProperSpectrum.zeroLocus_inf_ssubset_zeroLocus_mul_zmod_four`,
  `ProperSpectrum.iInter_zeroLocus`, `ProperSpectrum.zeroLocus_eq_univ_iff`,
  `ProperSpectrum.zeroLocus_eq_empty_iff`, `ProperSpectrum.vanishingIdeal_zeroLocus`,
  `ProperSpectrum.surjective_vanishingIdeal`, `ProperSpectrum.vanishingIdeal_iUnion`,
  `ProperSpectrum.closedSubbasis`, `ProperSpectrum.zeroLocus_vanishingIdeal_eq_self_iff`,
  `ProperSpectrum.zeroLocus_vanishingIdeal_singleton_bot_zmod_four_ne`,
  `ProperSpectrum.not_mem_closedSubbasis_zeroLocus_union_zmod_six`,
  `ProperSpectrum.closedSubbasisVI`, `ProperSpectrum.closedSubbasis_eq_closedSubbasisVI`:
  algebraic laws, counterexamples, and sharp characterizations of $\mathcal{V}$ and $\mathcal{I}$.
- `ProperSpectrum.primeSpectrum_zariski_identities`: Zariski comparison on `PrimeSpectrum A`.
- `ProperSpectrum.instTopologicalSpace`, `ProperSpectrum.topology_eq_closedSubbasisTopology`,
  `ProperSpectrum.topology_eq_closedSubbasisTopologyVI`, `ProperSpectrum.toWithLower`,
  `ProperSpectrum.isOpenEmbedding_toWithLower`, `ProperSpectrum.specializes_iff_le`,
  `ProperSpectrum.closure_singleton`, `PrimeSpectrum.isEmbedding_toProperSpectrum`: the
  $k$-topology, its open embedding into `Topology.WithLower (Ideal A)`, specialization order,
  singleton closures, and restriction to the Zariski topology on `PrimeSpectrum A`.

## Source correspondence

- Section 1, p. 2 (line 103): `ProperSpectrum`, `ProperSpectrum.equivSubtype`,
  `ProperSpectrum.nonempty_properSpectrum_zmod_four_witness`, `PrimeSpectrum.toProperSpectrum`,
  `PrimeSpectrum.range_toProperSpectrum`, `PrimeSpectrum.not_surjective_toProperSpectrum_zmod_four`.
- Proposition 2.2 (`\label{kalg}`, lines 155–189):
  - Preamble ($\mathcal{V}$, $\mathcal{I}$): `ProperSpectrum.zeroLocus`,
    `ProperSpectrum.vanishingIdeal`, `ProperSpectrum.gc`, `ProperSpectrum.gcIdeal`.
  - Item 1 (line 166): `ProperSpectrum.zeroLocus_span`.
  - Item 2 (line 169): `ProperSpectrum.antitone_zeroLocus`,
    `ProperSpectrum.antitone_zeroLocus_ideal`, `ProperSpectrum.surjective_zeroLocus_iff`,
    `ProperSpectrum.not_surjective_zeroLocus_zmod_four`.
  - Item 3 (`\label{vavra}`, line 171): `ProperSpectrum.zeroLocus_radical_subset`,
    `ProperSpectrum.not_zeroLocus_ssubset_zeroLocus_radical`,
    `ProperSpectrum.zmod_four_bot_nonRadical_counterexample`,
    `ProperSpectrum.zeroLocus_radical_ssubset_iff`,
    `ProperSpectrum.int_span_four_nonRadical_domain_counterexample`,
    `ProperSpectrum.zeroLocus_nilradical_ssubset_univ_iff`.
  - Item 4 (`\label{ncl}`, line 173) & Section 2.1 / Section 3(1) (lines 197, 328):
    `ProperSpectrum.zeroLocus_union_subset_zeroLocus_inf`,
    `ProperSpectrum.zeroLocus_inf_subset_zeroLocus_mul`,
    `ProperSpectrum.zeroLocus_union_ssubset_zeroLocus_inf_zmod_six`,
    `ProperSpectrum.not_mem_closedSubbasis_zeroLocus_union_zmod_six`,
    `ProperSpectrum.zeroLocus_inf_ssubset_zeroLocus_mul_zmod_four`.
  - Item 5 (line 175): `ProperSpectrum.iInter_zeroLocus`, `ProperSpectrum.sInter_zeroLocus`.
  - Item 6 (`\label{vaa0}`, line 177): `ProperSpectrum.zeroLocus_bot`,
    `ProperSpectrum.zeroLocus_empty`, `ProperSpectrum.zeroLocus_top`,
    `ProperSpectrum.zeroLocus_univ`, `ProperSpectrum.zeroLocus_eq_univ_iff`,
    `ProperSpectrum.eq_top_of_zeroLocus_eq_empty`, `ProperSpectrum.zeroLocus_eq_empty_iff`,
    `ProperSpectrum.zeroLocus_nonempty_iff`.
  - Item 7 (line 179): `ProperSpectrum.zeroLocus_radical_subset_of_le_radical`.
  - Item 8 (line 181): `ProperSpectrum.antitone_vanishingIdeal`,
    `ProperSpectrum.vanishingIdeal_zeroLocus`, `ProperSpectrum.vanishingIdeal_zeroLocus_set`,
    `ProperSpectrum.zeroLocus_ideal_injective`, `ProperSpectrum.surjective_vanishingIdeal`,
    `ProperSpectrum.not_surjective_coe_vanishingIdeal`.
  - Item 9 (line 183): `ProperSpectrum.vanishingIdeal_empty`,
    `ProperSpectrum.vanishingIdeal_univ`, `ProperSpectrum.vanishingIdeal_iUnion`,
    `ProperSpectrum.vanishingIdeal_union`.
  - Item 10 (`\label{ivvi}`, line 185): `ProperSpectrum.le_vanishingIdeal_zeroLocus`,
    `ProperSpectrum.subset_vanishingIdeal_zeroLocus`,
    `ProperSpectrum.subset_zeroLocus_vanishingIdeal`, `ProperSpectrum.closedSubbasis`,
    `ProperSpectrum.zeroLocus_vanishingIdeal_eq_self_iff`,
    `ProperSpectrum.zeroLocus_vanishingIdeal_singleton_bot_zmod_four_ne`.
  - Item 11 (`\label{chchk}`, line 187): `ProperSpectrum.closedSubbasisVI`,
    `ProperSpectrum.closedSubbasis_eq_closedSubbasisVI`.
- Remark 2.3 (lines 192–194): `ProperSpectrum.primeSpectrum_zariski_identities`.
- Section 2.1 (lines 196–200, 285): `ProperSpectrum.instTopologicalSpace`,
  `ProperSpectrum.topology_eq_generateFrom_closedSubbasis`,
  `ProperSpectrum.topology_eq_generateFrom_closedSubbasisVI`,
  `ProperSpectrum.topology_eq_closedSubbasisTopology`,
  `ProperSpectrum.topology_eq_closedSubbasisTopologyVI`, `ProperSpectrum.isClosed_zeroLocus`,
  `ProperSpectrum.isClosed_zeroLocus_set`,
  `ProperSpectrum.not_surjective_zeroLocus_onto_isClosed_zmod_six`, `ProperSpectrum.toWithLower`,
  `ProperSpectrum.isInducing_toWithLower`, `ProperSpectrum.isEmbedding_toWithLower`,
  `ProperSpectrum.isOpenEmbedding_toWithLower`, `ProperSpectrum.specializes_iff_le`,
  `ProperSpectrum.closure_singleton`, `ProperSpectrum.isGenericPoint_zeroLocus`,
  `ProperSpectrum.isUpperSet_of_isClosed`, `ProperSpectrum.isLowerSet_of_isOpen`,
  `PrimeSpectrum.preimage_toProperSpectrum_zeroLocus`,
  `PrimeSpectrum.isInducing_toProperSpectrum`, `PrimeSpectrum.isEmbedding_toProperSpectrum`.

## Formalization Notes

Several items in Proposition 2.2 of arXiv:2302.01081v2 require statement adjustments (unused in
Section 2.1): (1) the diagram and Item 8 conflate $\mathrm{Spi}\,A$ with
$\mathfrak{P}(\mathrm{Spi}\,A)$ and `Ideal A` with `Set A`
(`ProperSpectrum.surjective_vanishingIdeal`, `ProperSpectrum.not_surjective_coe_vanishingIdeal`);
(2) in Item 2, $\mathcal{V}$ is surjective iff every proper ideal is `⊥`
(`ProperSpectrum.surjective_zeroLocus_iff`, `ProperSpectrum.not_surjective_zeroLocus_zmod_four`,
`ProperSpectrum.not_surjective_zeroLocus_onto_isClosed_zmod_six`);
(3) in Item 3, $\mathcal{V}(\sqrt{\mathfrak{a}}) \subseteq \mathcal{V}(\mathfrak{a})$ always holds,
while $\mathcal{V}(\sqrt{\mathfrak{a}}) \subsetneq \mathcal{V}(\mathfrak{a})$ holds iff
$\mathfrak{a}$ is non-radical (`ProperSpectrum.zeroLocus_radical_ssubset_iff`,
`ProperSpectrum.zmod_four_bot_nonRadical_counterexample`,
`ProperSpectrum.int_span_four_nonRadical_domain_counterexample`); and (4) in Item 10,
$\mathcal{V}(\mathcal{I}(T)) = T$ holds iff $T \in \mathcal{C}_{\mathcal{V}}$
(`ProperSpectrum.zeroLocus_vanishingIdeal_eq_self_iff`,
`ProperSpectrum.zeroLocus_vanishingIdeal_singleton_bot_zmod_four_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01081

open Set TopologicalSpace Topology

/-- For any `n ≥ 2`, `ZMod n` is nontrivial. -/
local instance instNontrivialZModOfAtLeastTwo {n : ℕ} [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  @ZMod.nontrivial n ⟨Nat.AtLeastTwo.one_lt⟩

/-! ### The Proper Ideal Spectrum `ProperSpectrum A` -/

/-- The proper ideal spectrum $\mathrm{Spi}\,A$ of a commutative semiring `A`, consisting of all
proper ideals (`I ≠ ⊤`) of `A`. -/
@[ext]
structure ProperSpectrum (A : Type*) [CommSemiring A] where
  /-- The underlying proper ideal of `A`. -/
  asIdeal : Ideal A
  /-- Proof that `asIdeal` is a proper ideal (`asIdeal ≠ ⊤`). -/
  ne_top : asIdeal ≠ ⊤

namespace ProperSpectrum

section Basic
variable {A : Type*} [CommSemiring A]

/-- Coercion from a point of `ProperSpectrum A` to its underlying ideal in `Ideal A`. -/
instance instCoeIdeal : Coe (ProperSpectrum A) (Ideal A) := ⟨ProperSpectrum.asIdeal⟩

/-- `ProperSpectrum A` carries the inclusion partial order induced from `Ideal A`. -/
instance instPartialOrder : PartialOrder (ProperSpectrum A) :=
  PartialOrder.lift asIdeal (@ProperSpectrum.ext _ _)

@[simp, grind =]
theorem asIdeal_le_asIdeal {I J : ProperSpectrum A} : I.asIdeal ≤ J.asIdeal ↔ I ≤ J := Iff.rfl

@[simp, grind =]
theorem asIdeal_lt_asIdeal {I J : ProperSpectrum A} : I.asIdeal < J.asIdeal ↔ I < J := Iff.rfl

@[simp]
theorem mk_le_mk {I J : Ideal A} {hI : I ≠ ⊤} {hJ : J ≠ ⊤} :
    (⟨I, hI⟩ : ProperSpectrum A) ≤ ⟨J, hJ⟩ ↔ I ≤ J := Iff.rfl

@[simp]
theorem mk_lt_mk {I J : Ideal A} {hI : I ≠ ⊤} {hJ : J ≠ ⊤} :
    (⟨I, hI⟩ : ProperSpectrum A) < ⟨J, hJ⟩ ↔ I < J := Iff.rfl

/-- The projection `ProperSpectrum.asIdeal` is injective. -/
theorem asIdeal_injective : Function.Injective (asIdeal (A := A)) := fun _ _ ↦ ProperSpectrum.ext

/-- The range of `ProperSpectrum.asIdeal` is the set of proper ideals of `A`. -/
theorem range_asIdeal : range (asIdeal (A := A)) = {I : Ideal A | I ≠ ⊤} := by
  ext I; exact ⟨fun ⟨P, hP⟩ ↦ hP ▸ P.ne_top, fun hI ↦ ⟨⟨I, hI⟩, rfl⟩⟩

variable (A) in
/-- Order isomorphism between `ProperSpectrum A` and `{I : Ideal A // I ≠ ⊤}`. -/
def equivSubtype : ProperSpectrum A ≃o {I : Ideal A // I ≠ ⊤} where
  toFun I := ⟨I.asIdeal, I.ne_top⟩
  invFun I := ⟨I.1, I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem equivSubtype_apply (I : ProperSpectrum A) :
    equivSubtype A I = ⟨I.asIdeal, I.ne_top⟩ := rfl

@[simp]
theorem equivSubtype_symm_apply (I : {I : Ideal A // I ≠ ⊤}) :
    (equivSubtype A).symm I = ⟨I.1, I.2⟩ := rfl

variable (A) in
/-- The zero ideal `(⊥ : Ideal A)` viewed as the least element of `ProperSpectrum A` for a
nontrivial commutative semiring `A`. -/
def bot [Nontrivial A] : ProperSpectrum A := ⟨⊥, bot_ne_top⟩

variable (A) in
/-- Unfolding equation for `ProperSpectrum.bot`. -/
theorem bot_def [Nontrivial A] : bot A = ⟨⊥, bot_ne_top⟩ := rfl

@[simp]
theorem asIdeal_bot [Nontrivial A] : (bot A).asIdeal = ⊥ := rfl

@[simp]
theorem bot_le [Nontrivial A] (I : ProperSpectrum A) : bot A ≤ I :=
  @OrderBot.bot_le (Ideal A) _ _ I.asIdeal

/-- `ProperSpectrum A` is nonempty if and only if `A` is nontrivial. -/
theorem nonempty_iff_nontrivial : Nonempty (ProperSpectrum A) ↔ Nontrivial A :=
  ⟨fun ⟨P⟩ ↦ ⟨⟨0, 1, fun h01 ↦ P.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr
      (h01 ▸ P.asIdeal.zero_mem))⟩⟩,
    fun _ ↦ ⟨bot A⟩⟩

/-- `ProperSpectrum A` is empty if and only if `A` is a subsingleton. -/
theorem isEmpty_iff_subsingleton : IsEmpty (ProperSpectrum A) ↔ Subsingleton A := by
  rw [← not_nonempty_iff, nonempty_iff_nontrivial, not_nontrivial_iff_subsingleton]

/-- For nontrivial `A`, `ProperSpectrum A` is inhabited by `ProperSpectrum.bot A`. -/
instance instInhabited [Nontrivial A] : Inhabited (ProperSpectrum A) :=
  ⟨bot A⟩

/-- For a subsingleton semiring `A`, `ProperSpectrum A` is empty. -/
instance instIsEmpty [Subsingleton A] : IsEmpty (ProperSpectrum A) :=
  isEmpty_iff_subsingleton.mpr ‹Subsingleton A›

/-- Over a field `K`, every proper ideal point equals `ProperSpectrum.bot K`. -/
theorem eq_bot_of_field {K : Type*} [Field K] (I : ProperSpectrum K) : I = bot K :=
  ProperSpectrum.ext ((Ideal.eq_bot_or_top I.asIdeal).resolve_right I.ne_top)

/-- Over a field `K`, `ProperSpectrum K` has `ProperSpectrum.bot K` as its unique element. -/
instance instUnique {K : Type*} [Field K] : Unique (ProperSpectrum K) where
  default := bot K
  uniq := eq_bot_of_field

/-- Non-vacuity witness on `ZMod 4`: `ProperSpectrum (ZMod 4)` contains strictly ordered proper
ideals `bot (ZMod 4) < ⟨Ideal.span {2}, _⟩`. -/
theorem nonempty_properSpectrum_zmod_four_witness :
    ∃ P Q : ProperSpectrum (ZMod 4), P < Q := by
  have h2_ne_top : Ideal.span {(2 : ZMod 4)} ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    revert c hc
    decide
  refine ⟨bot (ZMod 4), ⟨Ideal.span {(2 : ZMod 4)}, h2_ne_top⟩, ?_⟩
  rw [← asIdeal_lt_asIdeal, asIdeal_bot, bot_lt_iff_ne_bot]
  intro hbot
  have h20 : (2 : ZMod 4) = 0 :=
    Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 4))
  revert h20
  decide

end Basic

end ProperSpectrum

namespace PrimeSpectrum

section Inclusion
variable {A : Type*} [CommSemiring A]

/-- Canonical inclusion of `PrimeSpectrum A` into `ProperSpectrum A`. -/
def toProperSpectrum (p : _root_.PrimeSpectrum A) : ProperSpectrum A :=
  ⟨p.asIdeal, p.isPrime.ne_top⟩

/-- Unfolding equation for `PrimeSpectrum.toProperSpectrum`. -/
theorem toProperSpectrum_def (p : _root_.PrimeSpectrum A) :
    toProperSpectrum p = ⟨p.asIdeal, p.isPrime.ne_top⟩ := rfl

@[simp]
theorem asIdeal_toProperSpectrum (p : _root_.PrimeSpectrum A) :
    (toProperSpectrum p).asIdeal = p.asIdeal := rfl

/-- `PrimeSpectrum.toProperSpectrum` is injective. -/
theorem toProperSpectrum_injective : Function.Injective (toProperSpectrum (A := A)) :=
  fun _ _ h ↦ _root_.PrimeSpectrum.ext (congrArg ProperSpectrum.asIdeal h)

@[simp]
theorem toProperSpectrum_inj {p q : _root_.PrimeSpectrum A} :
    toProperSpectrum p = toProperSpectrum q ↔ p = q := toProperSpectrum_injective.eq_iff

@[simp]
theorem toProperSpectrum_le_toProperSpectrum {p q : _root_.PrimeSpectrum A} :
    toProperSpectrum p ≤ toProperSpectrum q ↔ p ≤ q := Iff.rfl

/-- The image of `PrimeSpectrum A` under `toProperSpectrum` consists precisely of the prime
proper ideals of `A`. -/
theorem range_toProperSpectrum :
    Set.range (toProperSpectrum (A := A)) = {P : ProperSpectrum A | P.asIdeal.IsPrime} := by
  ext P
  refine ⟨?_, fun hP ↦ ⟨⟨P.asIdeal, hP⟩, ProperSpectrum.ext rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact p.isPrime

/-- On `ZMod 4`, `PrimeSpectrum.toProperSpectrum` is not surjective because `ProperSpectrum.bot`
is a proper ideal that is not prime (`2 * 2 = 0` with `2 ≠ 0`), witnessing that `Spi A` strictly
generalizes `Spec A`. -/
theorem not_surjective_toProperSpectrum_zmod_four :
    ¬ Function.Surjective (toProperSpectrum (A := ZMod 4)) := by
  intro hsurj
  obtain ⟨p, hp⟩ := hsurj (ProperSpectrum.bot (ZMod 4))
  have hbot : p.asIdeal = ⊥ :=
    (asIdeal_toProperSpectrum p).symm.trans
      ((congrArg ProperSpectrum.asIdeal hp).trans ProperSpectrum.asIdeal_bot)
  have hmem : (2 : ZMod 4) * 2 ∈ p.asIdeal := by
    rw [hbot, Ideal.mem_bot]
    decide
  rcases p.isPrime.mem_or_mem hmem with h2 | h2 <;>
    · have h20 : (2 : ZMod 4) = 0 := Ideal.mem_bot.mp (hbot ▸ h2)
      revert h20
      decide

end Inclusion

end PrimeSpectrum

/-! ### Zero-Locus and Vanishing-Ideal Operators and Galois Connections -/

namespace ProperSpectrum

section GaloisConnection
variable {A : Type*} [CommSemiring A]

/-- The zero locus $\mathcal{V}(s)$ of a subset `s : Set A` in `ProperSpectrum A`, consisting of
all proper ideals of `A` that contain `s`. -/
def zeroLocus (s : Set A) : Set (ProperSpectrum A) :=
  {I | s ⊆ I.asIdeal}

/-- Unfolding equation for `ProperSpectrum.zeroLocus`. -/
theorem zeroLocus_def (s : Set A) :
    zeroLocus s = {I : ProperSpectrum A | s ⊆ I.asIdeal} :=
  rfl

@[simp, grind =]
theorem mem_zeroLocus_iff {s : Set A} {P : ProperSpectrum A} :
    P ∈ zeroLocus s ↔ s ⊆ P.asIdeal :=
  Iff.rfl

/-- On a singleton `{x}`, `ProperSpectrum.zeroLocus` consists of proper ideals containing `x`. -/
theorem zeroLocus_singleton (x : A) :
    zeroLocus ({x} : Set A) = {I : ProperSpectrum A | x ∈ I.asIdeal} := by
  ext I
  simp

/-- A point `P : ProperSpectrum A` belongs to `zeroLocus (I : Set A)` iff `I ≤ P.asIdeal`. -/
theorem mem_zeroLocus_ideal_iff {I : Ideal A} {P : ProperSpectrum A} :
    P ∈ zeroLocus (I : Set A) ↔ I ≤ P.asIdeal :=
  SetLike.coe_subset_coe

/-- The vanishing ideal $\mathcal{I}(T)$ of a subset `T : Set (ProperSpectrum A)`, defined as the
infimum (intersection) of the underlying ideals of all points in `T`. -/
def vanishingIdeal (T : Set (ProperSpectrum A)) : Ideal A :=
  ⨅ P ∈ T, P.asIdeal

/-- Unfolding equation for `ProperSpectrum.vanishingIdeal`. -/
theorem vanishingIdeal_def (T : Set (ProperSpectrum A)) :
    vanishingIdeal T = ⨅ P ∈ T, P.asIdeal :=
  rfl

/-- `ProperSpectrum.vanishingIdeal T` equals the infimum of `asIdeal '' T` in `Ideal A`. -/
theorem vanishingIdeal_eq_sInf_image (T : Set (ProperSpectrum A)) :
    vanishingIdeal T = sInf (asIdeal '' T) := by
  rw [sInf_image, vanishingIdeal_def]

@[simp, grind =]
theorem mem_vanishingIdeal_iff {T : Set (ProperSpectrum A)} {x : A} :
    x ∈ vanishingIdeal T ↔ ∀ P ∈ T, x ∈ P.asIdeal := by
  simp [vanishingIdeal_def, Submodule.mem_iInf]

@[simp]
theorem vanishingIdeal_singleton (P : ProperSpectrum A) :
    vanishingIdeal ({P} : Set (ProperSpectrum A)) = P.asIdeal := by
  simp [vanishingIdeal_def]

@[simp, grind =]
theorem le_vanishingIdeal_iff {I : Ideal A} {T : Set (ProperSpectrum A)} :
    I ≤ vanishingIdeal T ↔ T ⊆ zeroLocus (I : Set A) :=
  ⟨fun h _ hP ↦ mem_zeroLocus_ideal_iff.mpr (h.trans (biInf_le _ hP)),
    fun h ↦ le_iInf₂ fun _ hP ↦ mem_zeroLocus_ideal_iff.mp (h hP)⟩

/-- Adjunction equivalence `s ⊆ vanishingIdeal T ↔ T ⊆ zeroLocus s` for arbitrary subsets. -/
theorem subset_vanishingIdeal_iff {s : Set A} {T : Set (ProperSpectrum A)} :
    s ⊆ (vanishingIdeal T : Set A) ↔ T ⊆ zeroLocus s :=
  ⟨fun h _ hP _ hx ↦ mem_vanishingIdeal_iff.mp (h hx) _ hP,
    fun h _ hx ↦ mem_vanishingIdeal_iff.mpr fun _ hP ↦ h hP hx⟩

variable (A) in
/-- Antitone Galois connection between `Set A` and `(Set (ProperSpectrum A))ᵒᵈ` given by
`ProperSpectrum.zeroLocus` and `ProperSpectrum.vanishingIdeal`. -/
theorem gc :
    GaloisConnection (fun s : Set A ↦ OrderDual.toDual (zeroLocus s))
      (fun T : (Set (ProperSpectrum A))ᵒᵈ ↦ (vanishingIdeal (OrderDual.ofDual T) : Set A)) :=
  fun _ _ ↦ subset_vanishingIdeal_iff.symm

variable (A) in
/-- Antitone Galois connection between `Ideal A` and `(Set (ProperSpectrum A))ᵒᵈ` given by
`ProperSpectrum.zeroLocus` and `ProperSpectrum.vanishingIdeal`. -/
theorem gcIdeal :
    GaloisConnection (fun I : Ideal A ↦ OrderDual.toDual (zeroLocus (I : Set A)))
      (fun T : (Set (ProperSpectrum A))ᵒᵈ ↦ vanishingIdeal (OrderDual.ofDual T)) :=
  fun _ _ ↦ le_vanishingIdeal_iff.symm

end GaloisConnection

/-! ### Algebraic Properties of $\mathcal{V}$ and $\mathcal{I}$, Counterexamples, and Repairs -/

section AlgebraicProperties
variable {A : Type*} [CommSemiring A]

/-- The zero locus of the ideal spanned by `s` coincides with the zero locus of `s`. -/
@[simp]
theorem zeroLocus_span (s : Set A) : zeroLocus (Ideal.span s : Set A) = zeroLocus s := by
  ext P
  simp only [mem_zeroLocus_iff, SetLike.coe_subset_coe, Ideal.span_le]

/-- `ProperSpectrum.zeroLocus` is antitone with respect to subset inclusion on `Set A`. -/
theorem antitone_zeroLocus : Antitone (zeroLocus (A := A)) :=
  fun _ _ h _ hP ↦ Subset.trans h hP

/-- `ProperSpectrum.zeroLocus` is antitone on `Ideal A`. -/
theorem antitone_zeroLocus_ideal : Antitone (fun I : Ideal A ↦ zeroLocus (I : Set A)) :=
  fun _ _ h ↦ antitone_zeroLocus h

/-- `ProperSpectrum.zeroLocus` is surjective onto `Set (ProperSpectrum A)` if and only if every
proper ideal of `A` is the zero ideal `⊥`. -/
theorem surjective_zeroLocus_iff :
    Function.Surjective (zeroLocus (A := A)) ↔ ∀ I : Ideal A, I ≠ ⊤ → I = ⊥ := by
  refine ⟨fun hsurj I hI ↦ ?_, fun h T ↦ ?_⟩
  · have hnontriv : Nontrivial A :=
      ⟨⟨0, 1, fun h01 ↦ hI ((Ideal.eq_top_iff_one I).mpr (h01 ▸ I.zero_mem))⟩⟩
    obtain ⟨s, hs⟩ := hsurj {bot A}
    have hs_bot : s ⊆ ((bot A).asIdeal : Set A) :=
      mem_zeroLocus_iff.mp (hs.symm ▸ mem_singleton (bot A))
    have hmem : (⟨I, hI⟩ : ProperSpectrum A) ∈ ({bot A} : Set (ProperSpectrum A)) :=
      hs ▸ mem_zeroLocus_iff.mpr (hs_bot.trans (SetLike.coe_mono _root_.bot_le))
    exact congrArg asIdeal (mem_singleton_iff.mp hmem)
  · rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · refine ⟨univ, eq_empty_iff_forall_notMem.mpr fun P hP ↦ P.ne_top ?_⟩
      exact (Ideal.eq_top_iff_one P.asIdeal).mpr (mem_zeroLocus_iff.mp hP (mem_univ 1))
    · refine ⟨∅, Subset.antisymm (fun P _ ↦ ?_) fun _ _ _ hmem ↦ False.elim hmem⟩
      have hP : P = P₀ := ProperSpectrum.ext ((h P.asIdeal P.ne_top).trans
        (h P₀.asIdeal P₀.ne_top).symm)
      exact hP ▸ hP₀

/-- On `ZMod 4`, `ProperSpectrum.zeroLocus` is not surjective because `Ideal.span {2}` is a nonzero
proper ideal, so `{bot (ZMod 4)}` is not of the form `zeroLocus s`. -/
theorem not_surjective_zeroLocus_zmod_four :
    ¬ Function.Surjective (zeroLocus (A := ZMod 4)) := by
  rw [surjective_zeroLocus_iff]
  push Not
  refine ⟨Ideal.span {(2 : ZMod 4)}, ?_, ?_⟩
  · intro htop
    have h1 : (1 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    revert c hc
    decide
  · intro hbot
    have h2 : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) :=
      hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 4)
    have h20 : (2 : ZMod 4) = 0 := Ideal.mem_bot.mp h2
    revert h20
    decide

/-- Because `I ≤ I.radical`, the zero locus of `I.radical` is always contained in the zero locus of
`I`. -/
theorem zeroLocus_radical_subset (I : Ideal A) :
    zeroLocus (I.radical : Set A) ⊆ zeroLocus (I : Set A) :=
  antitone_zeroLocus_ideal I.le_radical

/-- The strict inclusion `zeroLocus (I : Set A) ⊂ zeroLocus (I.radical : Set A)` never holds for
any ideal `I` of any commutative semiring `A`. -/
theorem not_zeroLocus_ssubset_zeroLocus_radical (I : Ideal A) :
    ¬ (zeroLocus (I : Set A) ⊂ zeroLocus (I.radical : Set A)) :=
  fun h ↦ h.not_ge (zeroLocus_radical_subset I)

/-- Counterexample on `ZMod 4`: the zero ideal `(⊥ : Ideal (ZMod 4))` is non-radical and `ZMod 4`
has nonzero zero divisors (`2 ≠ 0` and `2 * 2 = 0`), yet
`zeroLocus ⊥ ⊂ zeroLocus (⊥ : Ideal (ZMod 4)).radical` does not hold. -/
theorem zmod_four_bot_nonRadical_counterexample :
    ¬ (⊥ : Ideal (ZMod 4)).IsRadical ∧
      ((2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0) ∧
      ¬ (zeroLocus ((⊥ : Ideal (ZMod 4)) : Set (ZMod 4)) ⊂
          zeroLocus ((⊥ : Ideal (ZMod 4)).radical : Set (ZMod 4))) := by
  refine ⟨fun hrad ↦ ?_, by decide, not_zeroLocus_ssubset_zeroLocus_radical ⊥⟩
  have h2sq : (2 : ZMod 4) ^ 2 ∈ (⊥ : Ideal (ZMod 4)) := by
    rw [Ideal.mem_bot]
    decide
  have h20 : (2 : ZMod 4) = 0 := Ideal.mem_bot.mp (hrad ⟨2, h2sq⟩)
  revert h20
  decide

/-- For any ideal `I` of a commutative semiring `A`, the strict inclusion
`zeroLocus (I.radical : Set A) ⊂ zeroLocus (I : Set A)` holds if and only if `I` is non-radical. -/
theorem zeroLocus_radical_ssubset_iff {I : Ideal A} :
    zeroLocus (I.radical : Set A) ⊂ zeroLocus (I : Set A) ↔ ¬ I.IsRadical := by
  refine ⟨fun h hrad ↦ h.ne (by rw [hrad.radical]), fun hnot ↦ ?_⟩
  have hne_top : I ≠ ⊤ := by
    rintro rfl
    exact hnot fun _ _ ↦ Submodule.mem_top
  refine ssubset_of_subset_not_subset (zeroLocus_radical_subset I) fun hsub ↦ hnot fun x hx ↦ ?_
  have hmem : (⟨I, hne_top⟩ : ProperSpectrum A) ∈ zeroLocus (I.radical : Set A) :=
    hsub (mem_zeroLocus_ideal_iff.mpr le_rfl)
  exact mem_zeroLocus_ideal_iff.mp hmem hx

/-- Counterexample on the integral domain `ℤ`: the ideal `Ideal.span {(4 : ℤ)}` is non-radical and
satisfies `zeroLocus (I.radical : Set ℤ) ⊂ zeroLocus (I : Set ℤ)`, even though `ℤ` has no nonzero
zero divisors. -/
theorem int_span_four_nonRadical_domain_counterexample :
    let I : Ideal ℤ := Ideal.span {(4 : ℤ)}
    ¬ I.IsRadical ∧
      zeroLocus (I.radical : Set ℤ) ⊂ zeroLocus (I : Set ℤ) ∧
      ∀ x y : ℤ, x * y = 0 → x = 0 ∨ y = 0 := by
  intro I
  have hnot_rad : ¬ I.IsRadical := fun hrad ↦ by
    have h4 : (2 : ℤ) ^ 2 ∈ I := by
      norm_num
      exact Ideal.mem_span_singleton_self 4
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hrad ⟨2, h4⟩)
    omega
  exact ⟨hnot_rad, zeroLocus_radical_ssubset_iff.mpr hnot_rad, fun _ _ ↦ mul_eq_zero.mp⟩

/-- The zero locus of the nilradical `nilradical A` is strictly contained in `Set.univ` if and only
if `A` is not reduced (`¬ IsReduced A`). -/
theorem zeroLocus_nilradical_ssubset_univ_iff :
    zeroLocus (nilradical A : Set A) ⊂ univ ↔ ¬ IsReduced A := by
  have hbot : zeroLocus ((⊥ : Ideal A) : Set A) = univ :=
    eq_univ_of_forall fun P ↦ mem_zeroLocus_ideal_iff.mpr _root_.bot_le
  rw [← hbot, nilradical, Ideal.zero_eq_bot, zeroLocus_radical_ssubset_iff, Ideal.isRadical_bot_iff]

/-- For any ideals `I, J : Ideal A`, `zeroLocus I ∪ zeroLocus J` is contained in
`zeroLocus (I ⊓ J)`. -/
theorem zeroLocus_union_subset_zeroLocus_inf (I J : Ideal A) :
    zeroLocus (I : Set A) ∪ zeroLocus (J : Set A) ⊆ zeroLocus ((I ⊓ J : Ideal A) : Set A) :=
  union_subset (antitone_zeroLocus_ideal inf_le_left) (antitone_zeroLocus_ideal inf_le_right)

/-- For any ideals `I, J : Ideal A`, `zeroLocus (I ⊓ J)` is contained in `zeroLocus (I * J)`. -/
theorem zeroLocus_inf_subset_zeroLocus_mul (I J : Ideal A) :
    zeroLocus ((I ⊓ J : Ideal A) : Set A) ⊆ zeroLocus ((I * J : Ideal A) : Set A) :=
  antitone_zeroLocus_ideal Ideal.mul_le_inf

/-- Strictness witness on `ZMod 6`: for `I = Ideal.span {2}` and `J = Ideal.span {3}`,
`zeroLocus I ∪ zeroLocus J` is strictly contained in `zeroLocus (I ⊓ J)` because `bot (ZMod 6)`
lies in `zeroLocus (I ⊓ J)` (`I ⊓ J = ⊥`) but in neither `zeroLocus I` nor `zeroLocus J`. -/
theorem zeroLocus_union_ssubset_zeroLocus_inf_zmod_six :
    let I : Ideal (ZMod 6) := Ideal.span {2}
    let J : Ideal (ZMod 6) := Ideal.span {3}
    zeroLocus (I : Set (ZMod 6)) ∪ zeroLocus (J : Set (ZMod 6)) ⊂
      zeroLocus ((I ⊓ J : Ideal (ZMod 6)) : Set (ZMod 6)) := by
  intro I J
  refine ssubset_of_subset_not_subset (zeroLocus_union_subset_zeroLocus_inf I J) fun hsub ↦ ?_
  have hbot_mem : bot (ZMod 6) ∈ zeroLocus ((I ⊓ J : Ideal (ZMod 6)) : Set (ZMod 6)) := by
    rw [mem_zeroLocus_ideal_iff, asIdeal_bot, le_bot_iff]
    ext x
    simp only [Submodule.mem_inf, I, J, Ideal.mem_span_singleton, dvd_def, Ideal.mem_bot]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    revert x a b ha hb
    decide
  rcases hsub hbot_mem with hI | hJ
  · have h20 : (2 : ZMod 6) = 0 :=
      Ideal.mem_bot.mp (mem_zeroLocus_ideal_iff.mp hI (Ideal.mem_span_singleton_self 2))
    revert h20
    decide
  · have h30 : (3 : ZMod 6) = 0 :=
      Ideal.mem_bot.mp (mem_zeroLocus_ideal_iff.mp hJ (Ideal.mem_span_singleton_self 3))
    revert h30
    decide

/-- Strictness witness on `ZMod 4`: for `I = Ideal.span {2}`, `zeroLocus (I ⊓ I)` is strictly
contained in `zeroLocus (I * I)` because `I * I = ⊥` while `2 ∈ I ⊓ I` is nonzero. -/
theorem zeroLocus_inf_ssubset_zeroLocus_mul_zmod_four :
    let I : Ideal (ZMod 4) := Ideal.span {2}
    zeroLocus ((I ⊓ I : Ideal (ZMod 4)) : Set (ZMod 4)) ⊂
      zeroLocus ((I * I : Ideal (ZMod 4)) : Set (ZMod 4)) := by
  intro I
  refine ssubset_of_subset_not_subset (zeroLocus_inf_subset_zeroLocus_mul I I) fun hsub ↦ ?_
  have hmul_bot : I * I = ⊥ := by
    dsimp only [I]
    rw [Ideal.span_singleton_mul_span_singleton]
    have h22 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h22, Ideal.span_singleton_eq_bot]
  have hbot_mem : bot (ZMod 4) ∈ zeroLocus ((I ⊓ I : Ideal (ZMod 4)) : Set (ZMod 4)) :=
    hsub (hmul_bot ▸ mem_zeroLocus_ideal_iff.mpr _root_.bot_le)
  have h20 : (2 : ZMod 4) = 0 := by
    rw [inf_idem] at hbot_mem
    exact Ideal.mem_bot.mp (mem_zeroLocus_ideal_iff.mp hbot_mem
      (Ideal.mem_span_singleton_self 2))
  revert h20
  decide

/-- The intersection of `zeroLocus (I i)` over an indexed family of ideals equals the zero locus of
their supremum (sum) `⨆ i, I i`. -/
theorem iInter_zeroLocus {ι : Sort*} (I : ι → Ideal A) :
    (⋂ i, zeroLocus (I i : Set A)) = zeroLocus ((⨆ i, I i : Ideal A) : Set A) := by
  ext P
  simp only [mem_iInter, mem_zeroLocus_iff, SetLike.coe_subset_coe, iSup_le_iff]

/-- For a set `S` of ideals of `A`, the intersection of `{zeroLocus I | I ∈ S}` equals
`zeroLocus (sSup S)`. -/
theorem sInter_zeroLocus (S : Set (Ideal A)) :
    ⋂₀ ((fun I : Ideal A ↦ zeroLocus (I : Set A)) '' S) =
      zeroLocus ((sSup S : Ideal A) : Set A) := by
  ext P
  simp only [sInter_image, mem_iInter, mem_zeroLocus_iff, SetLike.coe_subset_coe, sSup_le_iff]

/-- The zero locus of `I ⊔ J` is the intersection `zeroLocus I ∩ zeroLocus J`. -/
theorem zeroLocus_sup (I J : Ideal A) :
    zeroLocus ((I ⊔ J : Ideal A) : Set A) = zeroLocus (I : Set A) ∩ zeroLocus (J : Set A) :=
  (gcIdeal A).l_sup

/-- The zero locus of an indexed union of subsets equals the intersection of their zero loci. -/
theorem zeroLocus_iUnion {ι : Sort*} (s : ι → Set A) :
    zeroLocus (⋃ i, s i) = ⋂ i, zeroLocus (s i) :=
  (gc A).l_iSup

/-- The zero locus of the zero ideal `⊥` is the whole space `Set.univ`. -/
theorem zeroLocus_bot : zeroLocus ((⊥ : Ideal A) : Set A) = univ :=
  eq_univ_of_forall fun _ ↦ mem_zeroLocus_ideal_iff.mpr _root_.bot_le

@[simp]
theorem zeroLocus_singleton_zero : zeroLocus ({0} : Set A) = univ := by
  rw [← Submodule.bot_coe (R := A), zeroLocus_bot]

/-- The zero locus of the empty set is `Set.univ`. -/
@[simp]
theorem zeroLocus_empty : zeroLocus (∅ : Set A) = univ :=
  eq_univ_of_forall fun _ _ h ↦ False.elim h

/-- The zero locus of the unit ideal `⊤` is empty. -/
theorem zeroLocus_top : zeroLocus ((⊤ : Ideal A) : Set A) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun P hP ↦ P.ne_top (top_le_iff.mp (mem_zeroLocus_ideal_iff.mp hP))

/-- The zero locus of `{1}` is empty. -/
@[simp]
theorem zeroLocus_singleton_one : zeroLocus ({1} : Set A) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun P hP ↦
    P.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr (mem_zeroLocus_iff.mp hP (mem_singleton 1)))

/-- The zero locus of `Set.univ` is empty. -/
@[simp]
theorem zeroLocus_univ : zeroLocus (univ : Set A) = ∅ := by
  rw [← Submodule.top_coe (R := A), zeroLocus_top]

/-- For any ideal `I : Ideal A`, `zeroLocus (I : Set A) = Set.univ` if and only if `I = ⊥`. -/
@[simp, grind =]
theorem zeroLocus_eq_univ_iff {I : Ideal A} : zeroLocus (I : Set A) = univ ↔ I = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zeroLocus_bot⟩
  rcases subsingleton_or_nontrivial A with hsub | hnontriv
  · exact Subsingleton.elim I ⊥
  · exact le_bot_iff.mp (mem_zeroLocus_ideal_iff.mp (h ▸ mem_univ (bot A)))

/-- If `zeroLocus (I : Set A) = ∅`, then `I = ⊤`. -/
theorem eq_top_of_zeroLocus_eq_empty {I : Ideal A} (h : zeroLocus (I : Set A) = ∅) : I = ⊤ := by
  by_contra hI
  have hmem : (⟨I, hI⟩ : ProperSpectrum A) ∈ zeroLocus (I : Set A) :=
    mem_zeroLocus_ideal_iff.mpr le_rfl
  rw [h] at hmem
  exact notMem_empty _ hmem

/-- For any ideal `I : Ideal A`, `zeroLocus (I : Set A) = ∅` if and only if `I = ⊤`. -/
@[simp, grind =]
theorem zeroLocus_eq_empty_iff {I : Ideal A} : zeroLocus (I : Set A) = ∅ ↔ I = ⊤ :=
  ⟨eq_top_of_zeroLocus_eq_empty, fun h ↦ h ▸ zeroLocus_top⟩

/-- `zeroLocus (I : Set A)` is nonempty if and only if `I` is a proper ideal (`I ≠ ⊤`). -/
theorem zeroLocus_nonempty_iff {I : Ideal A} : (zeroLocus (I : Set A)).Nonempty ↔ I ≠ ⊤ :=
  nonempty_iff_ne_empty.trans zeroLocus_eq_empty_iff.not

/-- If `J ≤ I.radical`, then `zeroLocus (I.radical : Set A) ⊆ zeroLocus (J : Set A)`. -/
theorem zeroLocus_radical_subset_of_le_radical {I J : Ideal A} (h : J ≤ I.radical) :
    zeroLocus (I.radical : Set A) ⊆ zeroLocus (J : Set A) :=
  antitone_zeroLocus_ideal h

/-- `ProperSpectrum.vanishingIdeal` is antitone with respect to subset inclusion. -/
theorem antitone_vanishingIdeal : Antitone (vanishingIdeal (A := A)) :=
  fun _ _ h ↦ biInf_mono h

/-- On `ProperSpectrum A`, the vanishing ideal of `zeroLocus (I : Set A)` recovers `I` exactly (not
merely `I.radical`). -/
theorem vanishingIdeal_zeroLocus (I : Ideal A) :
    vanishingIdeal (zeroLocus (I : Set A)) = I := by
  refine le_antisymm ?_ (le_vanishingIdeal_iff.mpr Subset.rfl)
  by_cases hI : I = ⊤
  · exact hI ▸ le_top
  · exact biInf_le _ (show (⟨I, hI⟩ : ProperSpectrum A) ∈ zeroLocus (I : Set A) from
      mem_zeroLocus_ideal_iff.mpr le_rfl)

/-- For any subset `s : Set A`, `vanishingIdeal (zeroLocus s) = Ideal.span s`. -/
@[simp]
theorem vanishingIdeal_zeroLocus_set (s : Set A) :
    vanishingIdeal (zeroLocus s) = Ideal.span s := by
  rw [← zeroLocus_span, vanishingIdeal_zeroLocus]

/-- Distinct ideals of `A` have distinct zero loci in `ProperSpectrum A`
(`Geo_k-spaces.tex`, line 212). -/
theorem zeroLocus_ideal_injective :
    Function.Injective (fun I : Ideal A ↦ zeroLocus (I : Set A)) := by
  intro I J h
  have h' := congrArg vanishingIdeal h
  rwa [vanishingIdeal_zeroLocus, vanishingIdeal_zeroLocus] at h'

/-- `ProperSpectrum.vanishingIdeal` is surjective onto `Ideal A`. -/
theorem surjective_vanishingIdeal : Function.Surjective (vanishingIdeal (A := A)) :=
  fun I ↦ ⟨zeroLocus (I : Set A), vanishingIdeal_zeroLocus I⟩

/-- Viewed as a map into the full power set `Set A`, `T ↦ (vanishingIdeal T : Set A)` is never
surjective because `(0 : A)` belongs to every ideal, so `∅` is not in the range. -/
theorem not_surjective_coe_vanishingIdeal :
    ¬ Function.Surjective (fun T : Set (ProperSpectrum A) ↦ (vanishingIdeal T : Set A)) := by
  intro hsurj
  obtain ⟨T, hT⟩ := hsurj ∅
  dsimp only at hT
  have h0 : (0 : A) ∈ (vanishingIdeal T : Set A) := (vanishingIdeal T).zero_mem
  rw [hT] at h0
  exact notMem_empty _ h0

/-- The vanishing ideal of the empty subset of `ProperSpectrum A` is `⊤`. -/
@[simp]
theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set (ProperSpectrum A)) = ⊤ := by
  simp [vanishingIdeal_def]

/-- The vanishing ideal of `Set.univ : Set (ProperSpectrum A)` is `⊥`. -/
@[simp]
theorem vanishingIdeal_univ : vanishingIdeal (univ : Set (ProperSpectrum A)) = ⊥ := by
  rw [← zeroLocus_bot, vanishingIdeal_zeroLocus]

/-- The vanishing ideal of an indexed union equals the infimum of the vanishing ideals. -/
theorem vanishingIdeal_iUnion {ι : Sort*} (T : ι → Set (ProperSpectrum A)) :
    vanishingIdeal (⋃ i, T i) = ⨅ i, vanishingIdeal (T i) :=
  (gcIdeal A).u_iInf

/-- The vanishing ideal of a binary union equals the infimum of the two vanishing ideals. -/
theorem vanishingIdeal_union (S T : Set (ProperSpectrum A)) :
    vanishingIdeal (S ∪ T) = vanishingIdeal S ⊓ vanishingIdeal T :=
  (gcIdeal A).u_inf

/-- Every ideal `I` is contained in `vanishingIdeal (zeroLocus (I : Set A))`. -/
theorem le_vanishingIdeal_zeroLocus (I : Ideal A) :
    I ≤ vanishingIdeal (zeroLocus (I : Set A)) :=
  (vanishingIdeal_zeroLocus I).ge

/-- Every subset `s : Set A` is contained in `vanishingIdeal (zeroLocus s)`. -/
theorem subset_vanishingIdeal_zeroLocus (s : Set A) :
    s ⊆ vanishingIdeal (zeroLocus s) :=
  subset_vanishingIdeal_iff.mpr Subset.rfl

/-- Every subset `T : Set (ProperSpectrum A)` is contained in `zeroLocus (vanishingIdeal T)`. -/
theorem subset_zeroLocus_vanishingIdeal (T : Set (ProperSpectrum A)) :
    T ⊆ zeroLocus (vanishingIdeal T : Set A) :=
  le_vanishingIdeal_iff.mp le_rfl

variable (A) in
/-- The subbasic closed family $\mathcal{C}_{\mathcal{V}} = \{\mathcal{V}(\mathfrak{a}) \mid
\mathfrak{a} \in \mathrm{Idl}\,A\}$ on `ProperSpectrum A`. -/
def closedSubbasis : Set (Set (ProperSpectrum A)) :=
  {C | ∃ I : Ideal A, zeroLocus (I : Set A) = C}

variable (A) in
/-- Unfolding equation for `ProperSpectrum.closedSubbasis`. -/
theorem closedSubbasis_def :
    closedSubbasis A = {C | ∃ I : Ideal A, zeroLocus (I : Set A) = C} :=
  rfl

@[simp, grind =]
theorem mem_closedSubbasis_iff {C : Set (ProperSpectrum A)} :
    C ∈ closedSubbasis A ↔ ∃ I : Ideal A, zeroLocus (I : Set A) = C :=
  Iff.rfl

/-- For every ideal `I : Ideal A`, `zeroLocus (I : Set A)` belongs to `closedSubbasis A`. -/
theorem zeroLocus_mem_closedSubbasis (I : Ideal A) :
    zeroLocus (I : Set A) ∈ closedSubbasis A :=
  ⟨I, rfl⟩

/-- For every subset `s : Set A`, `zeroLocus s` belongs to `closedSubbasis A`. -/
theorem zeroLocus_set_mem_closedSubbasis (s : Set A) :
    zeroLocus s ∈ closedSubbasis A :=
  ⟨Ideal.span s, zeroLocus_span s⟩

/-- Sharp characterization of $\mathcal{V}(\mathcal{I}(T)) = T$: equality holds if and only if `T`
belongs to the subbasic family `closedSubbasis A`. -/
theorem zeroLocus_vanishingIdeal_eq_self_iff {T : Set (ProperSpectrum A)} :
    zeroLocus (vanishingIdeal T : Set A) = T ↔ T ∈ closedSubbasis A :=
  ⟨fun h ↦ ⟨vanishingIdeal T, h⟩, by rintro ⟨I, rfl⟩; rw [vanishingIdeal_zeroLocus]⟩

/-- Counterexample on `ZMod 4`: for `T = {bot (ZMod 4)}`, `zeroLocus (vanishingIdeal T)` equals
`Set.univ` rather than `T`. -/
theorem zeroLocus_vanishingIdeal_singleton_bot_zmod_four_ne :
    zeroLocus (vanishingIdeal ({bot (ZMod 4)} : Set (ProperSpectrum (ZMod 4))) : Set (ZMod 4)) ≠
      {bot (ZMod 4)} := by
  rw [vanishingIdeal_singleton, asIdeal_bot, zeroLocus_bot]
  intro huniv
  have h2_ne_top : Ideal.span {(2 : ZMod 4)} ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    revert c hc
    decide
  have hmem : (⟨Ideal.span {(2 : ZMod 4)}, h2_ne_top⟩ : ProperSpectrum (ZMod 4)) ∈
      ({bot (ZMod 4)} : Set (ProperSpectrum (ZMod 4))) :=
    huniv ▸ mem_univ _
  have h20 : (2 : ZMod 4) = 0 := by
    have hEq : Ideal.span {(2 : ZMod 4)} = ⊥ := congrArg asIdeal (mem_singleton_iff.mp hmem)
    exact Ideal.mem_bot.mp (hEq ▸ Ideal.mem_span_singleton_self (2 : ZMod 4))
  revert h20
  decide

/-- On `ZMod 6`, `zeroLocus (Ideal.span {2}) ∪ zeroLocus (Ideal.span {3})` does not belong to
`closedSubbasis (ZMod 6)`, directly witnessing that `closedSubbasis` is not closed under finite
unions (Section 2.1 / Section 3(1)). -/
theorem not_mem_closedSubbasis_zeroLocus_union_zmod_six :
    let I : Ideal (ZMod 6) := Ideal.span {2}
    let J : Ideal (ZMod 6) := Ideal.span {3}
    zeroLocus (I : Set (ZMod 6)) ∪ zeroLocus (J : Set (ZMod 6)) ∉ closedSubbasis (ZMod 6) := by
  intro I J hmem
  have hEq : zeroLocus (I : Set (ZMod 6)) ∪ zeroLocus (J : Set (ZMod 6)) =
      zeroLocus ((I ⊓ J : Ideal (ZMod 6)) : Set (ZMod 6)) := by
    rw [← zeroLocus_vanishingIdeal_eq_self_iff.mpr hmem, vanishingIdeal_union,
      vanishingIdeal_zeroLocus, vanishingIdeal_zeroLocus]
  exact zeroLocus_union_ssubset_zeroLocus_inf_zmod_six.ne hEq

variable (A) in
/-- The family $\mathcal{C}_{\mathcal{VI}} = \{\mathcal{V}(\mathcal{I}(S)) \mid
S \subseteq \mathrm{Spi}\,A\}$ on `ProperSpectrum A`. -/
def closedSubbasisVI : Set (Set (ProperSpectrum A)) :=
  {C | ∃ S : Set (ProperSpectrum A), zeroLocus (vanishingIdeal S : Set A) = C}

variable (A) in
/-- Unfolding equation for `ProperSpectrum.closedSubbasisVI`. -/
theorem closedSubbasisVI_def :
    closedSubbasisVI A =
      {C | ∃ S : Set (ProperSpectrum A), zeroLocus (vanishingIdeal S : Set A) = C} :=
  rfl

@[simp, grind =]
theorem mem_closedSubbasisVI_iff {C : Set (ProperSpectrum A)} :
    C ∈ closedSubbasisVI A ↔
      ∃ S : Set (ProperSpectrum A), zeroLocus (vanishingIdeal S : Set A) = C :=
  Iff.rfl

/-- The families `closedSubbasis A` ($\mathcal{C}_{\mathcal{V}}$) and `closedSubbasisVI A`
($\mathcal{C}_{\mathcal{VI}}$) coincide. -/
theorem closedSubbasis_eq_closedSubbasisVI : closedSubbasis A = closedSubbasisVI A := by
  ext C
  simp only [mem_closedSubbasis_iff, mem_closedSubbasisVI_iff]
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨zeroLocus (I : Set A), by rwa [vanishingIdeal_zeroLocus]⟩,
    fun ⟨S, hS⟩ ↦ ⟨vanishingIdeal S, hS⟩⟩

/-- Comparison with the Zariski spectrum `PrimeSpectrum A`: on `PrimeSpectrum A`, zero loci are
invariant under passing to the radical, turn binary intersections and products into unions, and
satisfy `PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus I) = I.radical`. -/
theorem primeSpectrum_zariski_identities (I J : Ideal A) :
    PrimeSpectrum.zeroLocus (I : Set A) = PrimeSpectrum.zeroLocus (I.radical : Set A) ∧
      PrimeSpectrum.zeroLocus (I : Set A) ∪ PrimeSpectrum.zeroLocus (J : Set A) =
        PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal A) : Set A) ∧
      PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal A) : Set A) =
        PrimeSpectrum.zeroLocus ((I * J : Ideal A) : Set A) ∧
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus (I : Set A)) = I.radical :=
  ⟨(PrimeSpectrum.zeroLocus_radical I).symm,
    (PrimeSpectrum.zeroLocus_inf I J).symm,
    (PrimeSpectrum.zeroLocus_inf I J).trans (PrimeSpectrum.zeroLocus_mul I J).symm,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I⟩

end AlgebraicProperties

/-! ### The $k$-Topology on `ProperSpectrum A` and Subspace Bridges -/

section KTopology

/-- The $k$-topology on `ProperSpectrum A`, generated by the open complements of the closed
subbasis `closedSubbasis A`. -/
instance instTopologicalSpace (A : Type*) [CommSemiring A] :
    TopologicalSpace (ProperSpectrum A) :=
  TopologicalSpace.generateFrom {U : Set (ProperSpectrum A) | ∃ C ∈ closedSubbasis A, Cᶜ = U}

variable {A : Type*} [CommSemiring A]

variable (A) in
/-- Explicit characterization of the $k$-topology on `ProperSpectrum A` via `closedSubbasis A`. -/
theorem topology_eq_generateFrom_closedSubbasis :
    instTopologicalSpace A =
      TopologicalSpace.generateFrom
        {U : Set (ProperSpectrum A) | ∃ C ∈ closedSubbasis A, Cᶜ = U} :=
  rfl

variable (A) in
/-- Explicit characterization of the $k$-topology on `ProperSpectrum A` via
`closedSubbasisVI A`. -/
theorem topology_eq_generateFrom_closedSubbasisVI :
    instTopologicalSpace A =
      TopologicalSpace.generateFrom
        {U : Set (ProperSpectrum A) | ∃ C ∈ closedSubbasisVI A, Cᶜ = U} := by
  rw [topology_eq_generateFrom_closedSubbasis, closedSubbasis_eq_closedSubbasisVI]

section
open PaperLib

variable (A) in
/-- The $k$-topology on `ProperSpectrum A` equals
`TopologicalSpace.closedSubbasisTopology (closedSubbasis A)`. -/
theorem topology_eq_closedSubbasisTopology :
    instTopologicalSpace A = TopologicalSpace.closedSubbasisTopology (closedSubbasis A) := by
  rw [TopologicalSpace.closedSubbasisTopology_def]
  rfl

variable (A) in
/-- The $k$-topology on `ProperSpectrum A` equals
`TopologicalSpace.closedSubbasisTopology (closedSubbasisVI A)`. -/
theorem topology_eq_closedSubbasisTopologyVI :
    instTopologicalSpace A = TopologicalSpace.closedSubbasisTopology (closedSubbasisVI A) := by
  rw [topology_eq_closedSubbasisTopology, closedSubbasis_eq_closedSubbasisVI]

end

/-- Every `zeroLocus (I : Set A)` for an ideal `I : Ideal A` is closed in the $k$-topology. -/
theorem isClosed_zeroLocus (I : Ideal A) : IsClosed (zeroLocus (I : Set A)) :=
  isOpen_compl_iff.mp (GenerateOpen.basic _ ⟨zeroLocus (I : Set A), zeroLocus_mem_closedSubbasis I,
    rfl⟩)

/-- Every `zeroLocus s` for a subset `s : Set A` is closed in the $k$-topology. -/
theorem isClosed_zeroLocus_set (s : Set A) : IsClosed (zeroLocus s) :=
  zeroLocus_span s ▸ isClosed_zeroLocus (Ideal.span s)

/-- Over `ZMod 6`, `zeroLocus` is not surjective even onto the closed subsets of
`ProperSpectrum (ZMod 6)`: `zeroLocus (Ideal.span {2}) ∪ zeroLocus (Ideal.span {3})` is closed in
the $k$-topology, yet does not equal `zeroLocus s` for any `s : Set (ZMod 6)`. -/
theorem not_surjective_zeroLocus_onto_isClosed_zmod_six :
    ∃ C : Set (ProperSpectrum (ZMod 6)), IsClosed C ∧ ∀ s : Set (ZMod 6), zeroLocus s ≠ C := by
  let I : Ideal (ZMod 6) := Ideal.span {2}
  let J : Ideal (ZMod 6) := Ideal.span {3}
  refine ⟨zeroLocus (I : Set (ZMod 6)) ∪ zeroLocus (J : Set (ZMod 6)),
    (isClosed_zeroLocus I).union (isClosed_zeroLocus J), fun s hs ↦ ?_⟩
  have hmem : zeroLocus (I : Set (ZMod 6)) ∪ zeroLocus (J : Set (ZMod 6)) ∈
      closedSubbasis (ZMod 6) := by
    rw [← hs]
    exact zeroLocus_set_mem_closedSubbasis s
  exact not_mem_closedSubbasis_zeroLocus_union_zmod_six hmem

/-- Inclusion of `ProperSpectrum A` into the lattice `Ideal A` equipped with the lower topology
`Topology.WithLower (Ideal A)`. -/
def toWithLower (P : ProperSpectrum A) : WithLower (Ideal A) := WithLower.toLower P.asIdeal

/-- Unfolding equation for `ProperSpectrum.toWithLower`. -/
theorem toWithLower_def (P : ProperSpectrum A) :
    P.toWithLower = WithLower.toLower P.asIdeal := rfl

@[simp]
theorem ofLower_toWithLower (P : ProperSpectrum A) :
    WithLower.ofLower P.toWithLower = P.asIdeal := rfl

@[simp]
theorem toWithLower_le_toWithLower {P Q : ProperSpectrum A} :
    P.toWithLower ≤ Q.toWithLower ↔ P ≤ Q := Iff.rfl

/-- `ProperSpectrum.toWithLower` is injective. -/
theorem toWithLower_injective : Function.Injective (toWithLower (A := A)) :=
  WithLower.toLower.injective.comp asIdeal_injective

@[simp]
theorem toWithLower_inj {P Q : ProperSpectrum A} :
    P.toWithLower = Q.toWithLower ↔ P = Q := toWithLower_injective.eq_iff

/-- The range of `ProperSpectrum.toWithLower` in `Topology.WithLower (Ideal A)` is the complement
`(Set.Ici (WithLower.toLower ⊤))ᶜ` of the singleton `{⊤}`. -/
theorem range_toWithLower :
    range (toWithLower (A := A)) = (Ici (WithLower.toLower (⊤ : Ideal A)))ᶜ := by
  ext x
  induction x with
  | toLower J =>
    simp only [mem_range, toWithLower_def, WithLower.toLower_inj, mem_compl_iff, mem_Ici,
      WithLower.toLower_le_toLower, top_le_iff]
    exact ⟨fun ⟨P, hP⟩ ↦ hP ▸ P.ne_top, fun hJ ↦ ⟨⟨J, hJ⟩, rfl⟩⟩

@[simp]
theorem preimage_toWithLower_Ici (I : Ideal A) :
    toWithLower ⁻¹' Ici (WithLower.toLower I) = zeroLocus (I : Set A) := rfl

variable (A) in
/-- `ProperSpectrum.toWithLower` is a topological inducing map from `ProperSpectrum A` to
`Topology.WithLower (Ideal A)`. -/
theorem isInducing_toWithLower :
    IsInducing (toWithLower (A := A)) := by
  refine ⟨?_⟩
  rw [topology_eq_generateFrom_closedSubbasis, IsLower.topology_eq (WithLower (Ideal A)),
    Topology.lower, induced_generateFrom_eq]
  congr 1
  ext U
  simp only [mem_closedSubbasis_iff, exists_exists_eq_and, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨WithLower.toLower I, ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  · rwa [preimage_compl, preimage_toWithLower_Ici]
  · induction a with
    | toLower I =>
      refine ⟨I, ?_⟩
      rwa [preimage_compl, preimage_toWithLower_Ici] at ha

variable (A) in
/-- `ProperSpectrum.toWithLower` is a topological embedding into `Topology.WithLower (Ideal A)`. -/
theorem isEmbedding_toWithLower :
    IsEmbedding (toWithLower (A := A)) :=
  ⟨isInducing_toWithLower A, toWithLower_injective⟩

variable (A) in
/-- `ProperSpectrum.toWithLower` is an open topological embedding of `ProperSpectrum A` into
`Topology.WithLower (Ideal A)`. -/
theorem isOpenEmbedding_toWithLower :
    IsOpenEmbedding (toWithLower (A := A)) :=
  ⟨isEmbedding_toWithLower A, range_toWithLower (A := A) ▸ isClosed_Ici.isOpen_compl⟩

/-- `ProperSpectrum.toWithLower` is continuous. -/
theorem continuous_toWithLower : Continuous (toWithLower (A := A)) :=
  (isInducing_toWithLower A).continuous

/-- The closure of `{P}` in `ProperSpectrum A` is `zeroLocus (P.asIdeal : Set A)`. -/
@[simp]
theorem closure_singleton (P : ProperSpectrum A) :
    closure ({P} : Set (ProperSpectrum A)) = zeroLocus (P.asIdeal : Set A) := by
  rw [(isInducing_toWithLower A).closure_eq_preimage_closure_image, image_singleton,
    IsLower.closure_singleton, toWithLower_def, preimage_toWithLower_Ici]

/-- Specialization in the $k$-topology on `ProperSpectrum A` coincides with inclusion:
`P ⤳ Q ↔ P ≤ Q`. -/
@[simp, grind =]
theorem specializes_iff_le {P Q : ProperSpectrum A} : P ⤳ Q ↔ P ≤ Q := by
  rw [specializes_iff_mem_closure, closure_singleton, mem_zeroLocus_ideal_iff, asIdeal_le_asIdeal]

/-- Every proper ideal point `P : ProperSpectrum A` is a generic point of
`zeroLocus (P.asIdeal : Set A)`. -/
theorem isGenericPoint_zeroLocus (P : ProperSpectrum A) :
    IsGenericPoint P (zeroLocus (P.asIdeal : Set A)) := by
  rw [isGenericPoint_def, closure_singleton]

/-- Every closed subset of `ProperSpectrum A` is an upper set with respect to ideal inclusion. -/
theorem isUpperSet_of_isClosed {C : Set (ProperSpectrum A)} (hC : IsClosed C) : IsUpperSet C :=
  fun _ _ hPQ hP ↦ (specializes_iff_le.mpr hPQ).mem_closed hC hP

/-- Every open subset of `ProperSpectrum A` is a lower set with respect to ideal inclusion. -/
theorem isLowerSet_of_isOpen {U : Set (ProperSpectrum A)} (hU : IsOpen U) : IsLowerSet U :=
  fun _ _ hQP hP ↦ (specializes_iff_le.mpr hQP).mem_open hU hP

end KTopology

end ProperSpectrum

namespace PrimeSpectrum

section ZariskiRestriction
variable {A : Type*} [CommSemiring A]

/-- Preimage of `ProperSpectrum.zeroLocus s` under `PrimeSpectrum.toProperSpectrum` is the Zariski
zero locus `PrimeSpectrum.zeroLocus s`. -/
@[simp]
theorem preimage_toProperSpectrum_zeroLocus (s : Set A) :
    toProperSpectrum ⁻¹' ProperSpectrum.zeroLocus s = _root_.PrimeSpectrum.zeroLocus s :=
  rfl

variable (A) in
/-- Restricting the $k$-topology on `ProperSpectrum A` along `PrimeSpectrum.toProperSpectrum`
recovers the Zariski topology on `PrimeSpectrum A`. -/
theorem isInducing_toProperSpectrum :
    IsInducing (toProperSpectrum (A := A)) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · rw [ProperSpectrum.topology_eq_generateFrom_closedSubbasis, induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨_, ⟨_, ⟨I, rfl⟩, rfl⟩, rfl⟩
    rw [preimage_compl, preimage_toProperSpectrum_zeroLocus]
    exact (_root_.PrimeSpectrum.isClosed_zeroLocus (I : Set A)).isOpen_compl
  · intro U hU
    obtain ⟨s, hs⟩ := (_root_.PrimeSpectrum.isOpen_iff U).mp hU
    have hEq : U = toProperSpectrum ⁻¹' (ProperSpectrum.zeroLocus (Ideal.span s : Set A))ᶜ := by
      rw [preimage_compl, preimage_toProperSpectrum_zeroLocus, _root_.PrimeSpectrum.zeroLocus_span,
        ← hs, compl_compl]
    rw [hEq]
    exact isOpen_induced (ProperSpectrum.isClosed_zeroLocus (Ideal.span s)).isOpen_compl

variable (A) in
/-- `PrimeSpectrum.toProperSpectrum` is a topological embedding of `PrimeSpectrum A` (with the
Zariski topology) into `ProperSpectrum A` (with the $k$-topology). -/
theorem isEmbedding_toProperSpectrum :
    IsEmbedding (toProperSpectrum (A := A)) :=
  ⟨isInducing_toProperSpectrum A, toProperSpectrum_injective⟩

/-- `PrimeSpectrum.toProperSpectrum` is continuous from the Zariski topology to the
$k$-topology. -/
theorem continuous_toProperSpectrum : Continuous (toProperSpectrum (A := A)) :=
  (isInducing_toProperSpectrum A).continuous

end ZariskiRestriction

end PrimeSpectrum

end Papers.arxiv_2302_01081
