module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "An extension of Birkhoff's
   representation theorem to infinite distributive lattices", arXiv:2303.04267 (v2),
   https://arxiv.org/abs/2303.04267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Irreducible
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Preorder.Chain

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.InitialSeg
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.TFAE

/-!
# Chain-Condition Characterizations of Locally Finite Distributive Lattices

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Theorem 3 and its proof from Dale R. Worley, *An extension of Birkhoff's representation theorem to
infinite distributive lattices* (`arXiv:2303.04267v2`, `main.tex` lines 144–212). Counterexamples
and hypothesis-sharpness witnesses for the two source discrepancies in that section live in
`Papers.arxiv_2303_04267.ErrataWitnesses`.

For a nonempty distributive lattice `L`, the descending chain condition (`WellFoundedLT L`)
together with the bounded ascending chain condition (`HasNoBddInfiniteAscChain L`) is equivalent
to `L` being locally finite (`∀ x y : L, (Set.Icc x y).Finite`, equivalently
`Nonempty (LocallyFiniteOrder L)`) and possessing a least element (`∃ bot : L, ∀ x : L, bot ≤ x`,
equivalently `Nonempty (OrderBot L)`).

## Main declarations and source correspondence (`arXiv:2303.04267v2`, `main.tex` lines 148–211)

- **Chain-condition equivalences**: `wellFoundedLT_iff_not_exists_descending_chain`,
  `wellFoundedLT_iff_not_exists_strictAnti`, `wellFoundedLT_iff_has_min`, `wellFoundedLT_tfae`,
  `HasNoBddInfiniteAscChain`, `hasNoBddInfiniteAscChain_tfae`,
  `exists_initialSeg_nat_of_infinite_chain`, `hasNoBddInfiniteAscChain_iff_no_bdd_infinite_chain`.
- **Proof steps (Theorem 3, lines 165–202)**: minimal element as bottom
  (`le_of_forall_not_lt`, `exists_bot_of_wellFoundedLT`, `orderBotOfWellFoundedLT`), infinite
  relative join-irreducibles (`infinite_supIrred_Icc_of_infinite`), infinite Ramsey dichotomy
  (`exists_infinite_chain_or_antichain`, `exists_infinite_chain_or_antichain_set`), strictly
  ascending prefix joins (`prefixSupIcc`, `strictMono_prefixSup_of_antichain_supIrred`,
  `strictMono_finset_sup_of_antichain_supIrred`), and local finiteness
  (`finite_Icc_of_chain_conditions`, `locallyFiniteOrderOfChainConditions`).
- **Converse and main equivalence (Theorem 3, lines 148–163, 204–211)**:
  `wellFoundedLT_of_locallyFinite_and_hasBot`, `hasNoBddInfiniteAscChain_of_locallyFinite`,
  `chain_conditions_iff_locallyFinite_and_hasBot`, `chain_conditions_tfae`.
-/

public section

namespace Papers.arxiv_2303_04267

/-! ### Descending and Bounded Ascending Chain Conditions -/

section ChainConditions

/-- In a preordered type `L`, existence of a strictly antitone sequence `a : ℕ → L` is equivalent
to existence of a step-by-step descending sequence satisfying `∀ n, a (n + 1) < a n`. -/
theorem exists_strictAnti_iff_exists_descending_chain (L : Type*) [Preorder L] :
    (∃ a : ℕ → L, StrictAnti a) ↔ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun n ↦ ha (Nat.lt_succ_self n)⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, strictAnti_nat_of_succ_lt ha⟩⟩

/-- In a type `L` equipped with `<`, `WellFoundedLT L` holds if and only if `L` contains no
infinite step-by-step descending chain `a₀ > a₁ > a₂ > ⋯`. -/
theorem wellFoundedLT_iff_not_exists_descending_chain (L : Type*) [LT L] :
    WellFoundedLT L ↔ ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n := by
  change WellFounded ((· < ·) : L → L → Prop) ↔ _
  rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype]
  push Not
  rfl

/-- In a preordered type `L`, `WellFoundedLT L` holds if and only if there is no strictly antitone
sequence `a : ℕ → L`. -/
theorem wellFoundedLT_iff_not_exists_strictAnti (L : Type*) [Preorder L] :
    WellFoundedLT L ↔ ¬ ∃ a : ℕ → L, StrictAnti a := by
  rw [wellFoundedLT_iff_not_exists_descending_chain,
    exists_strictAnti_iff_exists_descending_chain]

/-- In a type `L` equipped with `<`, `WellFoundedLT L` holds if and only if every nonempty subset of
`L` contains a `<`-minimal element. -/
theorem wellFoundedLT_iff_has_min (L : Type*) [LT L] :
    WellFoundedLT L ↔ ∀ S : Set L, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, ¬ x < m := by
  change WellFounded ((· < ·) : L → L → Prop) ↔ _
  rw [WellFounded.wellFounded_iff_has_min]

/-- Four-way equivalence for the descending chain condition on a preordered type `L`. -/
theorem wellFoundedLT_tfae (L : Type*) [Preorder L] :
    List.TFAE
      [WellFoundedLT L,
       ¬ ∃ a : ℕ → L, StrictAnti a,
       ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n,
       ∀ S : Set L, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, ¬ x < m] := by
  tfae_have 1 ↔ 2 := wellFoundedLT_iff_not_exists_strictAnti L
  tfae_have 1 ↔ 3 := wellFoundedLT_iff_not_exists_descending_chain L
  tfae_have 1 ↔ 4 := wellFoundedLT_iff_has_min L
  tfae_finish

/-- A type `L` equipped with `<` satisfies `HasNoBddInfiniteAscChain L` if there do not exist an
infinite step-by-step strictly ascending sequence `a : ℕ → L` and a strict upper bound `b : L`
such that `a n < a (n + 1)` and `a n < b` for every `n : ℕ`. -/
@[expose]
def HasNoBddInfiniteAscChain (L : Type*) [LT L] : Prop :=
  ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b

/-- Definitional equation for `HasNoBddInfiniteAscChain`. -/
theorem hasNoBddInfiniteAscChain_def (L : Type*) [LT L] :
    HasNoBddInfiniteAscChain L =
      ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b :=
  rfl

/-- Logical characterization of `HasNoBddInfiniteAscChain`. -/
@[simp, grind =]
theorem hasNoBddInfiniteAscChain_iff (L : Type*) [LT L] :
    HasNoBddInfiniteAscChain L ↔
      ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b :=
  Iff.rfl

/-- On a preordered type `L`, `HasNoBddInfiniteAscChain L` is equivalent to the nonexistence of a
strictly monotone sequence `a : ℕ → L` strictly bounded above by an element `b : L`. -/
theorem hasNoBddInfiniteAscChain_iff_not_exists_strictMono_lt (L : Type*) [Preorder L] :
    HasNoBddInfiniteAscChain L ↔
      ¬ ∃ (a : ℕ → L) (b : L), StrictMono a ∧ ∀ n, a n < b := by
  rw [hasNoBddInfiniteAscChain_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, b, strictMono_nat_of_lt_succ ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, b, fun n ↦ ha (Nat.lt_succ_self n), hb⟩

/-- On a preordered type `L`, `HasNoBddInfiniteAscChain L` is equivalent to the nonexistence of a
strictly monotone sequence `a : ℕ → L` whose range is bounded above (`BddAbove (Set.range a)`),
since any weak upper bound `b` of a strictly ascending sequence satisfies `a n < a (n + 1) ≤ b`. -/
theorem hasNoBddInfiniteAscChain_iff_not_exists_strictMono_bddAbove (L : Type*) [Preorder L] :
    HasNoBddInfiniteAscChain L ↔
      ¬ ∃ a : ℕ → L, StrictMono a ∧ BddAbove (Set.range a) := by
  rw [hasNoBddInfiniteAscChain_iff_not_exists_strictMono_lt]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, ha, b, by rintro _ ⟨n, rfl⟩; exact (hb n).le⟩
  · rintro ⟨a, ha, b, hb⟩
    refine ⟨a, b, ha, fun n ↦ ?_⟩
    exact lt_of_lt_of_le (ha (Nat.lt_succ_self n)) (hb ⟨n + 1, rfl⟩)

/-- On a preordered type `L`, `HasNoBddInfiniteAscChain L` holds if and only if every principal
ideal `Set.Iic b` satisfies the ascending chain condition `WellFoundedGT (Set.Iic b)`. -/
theorem hasNoBddInfiniteAscChain_iff_forall_wellFoundedGT_Iic (L : Type*) [Preorder L] :
    HasNoBddInfiniteAscChain L ↔ ∀ b : L, WellFoundedGT (Set.Iic b) := by
  rw [hasNoBddInfiniteAscChain_iff]
  constructor
  · intro h b
    have hwf : WellFoundedLT (Set.Iic b)ᵒᵈ := by
      rw [wellFoundedLT_iff_not_exists_descending_chain]
      rintro ⟨c, hc⟩
      let a : ℕ → L := fun n ↦ (OrderDual.ofDual (c n)).1
      have ha : ∀ n, a n < a (n + 1) := fun n ↦ hc n
      have hb : ∀ n, a n < b := fun n ↦
        lt_of_lt_of_le (ha n) (OrderDual.ofDual (c (n + 1))).2
      exact h ⟨a, b, ha, hb⟩
    exact hwf
  · rintro h ⟨a, b, ha, hb⟩
    have hwf : WellFoundedLT (Set.Iic b)ᵒᵈ := h b
    rw [wellFoundedLT_iff_not_exists_descending_chain] at hwf
    exact hwf ⟨fun n ↦ OrderDual.toDual ⟨a n, (hb n).le⟩, fun n ↦ ha n⟩

/-- Four-way equivalence for the bounded ascending chain condition on a preordered type `L`. -/
theorem hasNoBddInfiniteAscChain_tfae (L : Type*) [Preorder L] :
    List.TFAE
      [HasNoBddInfiniteAscChain L,
       ¬ ∃ (a : ℕ → L) (b : L), StrictMono a ∧ ∀ n, a n < b,
       ¬ ∃ a : ℕ → L, StrictMono a ∧ BddAbove (Set.range a),
       ∀ b : L, WellFoundedGT (Set.Iic b)] := by
  tfae_have 1 ↔ 2 := hasNoBddInfiniteAscChain_iff_not_exists_strictMono_lt L
  tfae_have 1 ↔ 3 := hasNoBddInfiniteAscChain_iff_not_exists_strictMono_bddAbove L
  tfae_have 1 ↔ 4 := hasNoBddInfiniteAscChain_iff_forall_wellFoundedGT_Iic L
  tfae_finish

/-- In a partial order `L` satisfying `WellFoundedLT L`, every infinite chain `C` is well-ordered
and therefore contains an initial segment order-isomorphic to `ℕ` via an order embedding
`a : ℕ ↪o L` with `Set.range a ⊆ C`, downward closed inside `C`, and strictly bounded above by
every upper bound of `C`. -/
theorem exists_initialSeg_nat_of_infinite_chain {L : Type*} [PartialOrder L] [WellFoundedLT L]
    {C : Set L} (hC : IsChain (· ≤ ·) C) (hInf : C.Infinite) :
    ∃ a : ℕ ↪o L,
      Set.range a ⊆ C ∧
      (∀ x ∈ C, ∀ n : ℕ, x ≤ a n → ∃ k ≤ n, a k = x) ∧
      ∀ b ∈ upperBounds C, ∀ n : ℕ, a n < b := by
  classical
  let _ : LinearOrder C := hC.lt_of_le.linearOrder
  have _ : Infinite C := hInf.to_subtype
  obtain ⟨f, hf | hf⟩ := Infinite.exists_strictMono_or_strictAnti C
  · let e₀ : ((· < ·) : ℕ → ℕ → Prop) ↪r ((· < ·) : C → C → Prop) :=
      (OrderEmbedding.ofStrictMono f hf).ltEmbedding
    let ι : ℕ ≤i C := RelEmbedding.collapse e₀
    let a : ℕ ↪o L := ι.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ C))
    refine ⟨a, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (ι n).2
    · intro x hx n hle
      have hle' : (⟨x, hx⟩ : C) ≤ ι n := hle
      obtain ⟨k, hkn, hk⟩ := ι.le_apply_iff.mp hle'
      exact ⟨k, hkn, congrArg Subtype.val hk⟩
    · intro b hb n
      have hlt : a n < a (n + 1) := a.strictMono (Nat.lt_succ_self n)
      exact lt_of_lt_of_le hlt (hb (ι (n + 1)).2)
  · exact (not_strictAnti_of_wellFoundedLT f hf).elim

/-- Under `WellFoundedLT L`, `HasNoBddInfiniteAscChain L` holds if and only if `L` contains no
infinite chain that is bounded above. -/
theorem hasNoBddInfiniteAscChain_iff_no_bdd_infinite_chain
    (L : Type*) [PartialOrder L] [WellFoundedLT L] :
    HasNoBddInfiniteAscChain L ↔
      ¬ ∃ C : Set L, IsChain (· ≤ ·) C ∧ C.Infinite ∧ BddAbove C := by
  rw [hasNoBddInfiniteAscChain_iff_not_exists_strictMono_lt]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨Set.range a, ?_, Set.infinite_range_of_injective ha.injective, b, ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
      rcases le_total m n with hmn | hnm
      · exact Or.inl (ha.monotone hmn)
      · exact Or.inr (ha.monotone hnm)
    · rintro _ ⟨n, rfl⟩
      exact (hb n).le
  · rintro ⟨C, hC, hInf, b, hb⟩
    obtain ⟨a, -, -, hlt⟩ := exists_initialSeg_nat_of_infinite_chain hC hInf
    exact ⟨a, b, a.strictMono, hlt b hb⟩

end ChainConditions

/-! ### Minimal Elements, Relative Join-Irreducibles, and Ramsey Dichotomy -/

section CharacterizationSteps

/-- In a meet-semilattice `L`, any `<`-minimal element is less than or equal to every element of
`L` (and is therefore the unique least element). -/
theorem le_of_forall_not_lt {L : Type*} [SemilatticeInf L] {m : L}
    (hm : ∀ x : L, ¬ x < m) (x : L) : m ≤ x := by
  have heq : x ⊓ m = m := eq_of_le_of_not_lt inf_le_right (hm (x ⊓ m))
  exact heq ▸ inf_le_left

/-- In a meet-semilattice `L`, any two `<`-minimal elements are equal. -/
theorem eq_of_forall_not_lt {L : Type*} [SemilatticeInf L] {m₁ m₂ : L}
    (hm₁ : ∀ x : L, ¬ x < m₁) (hm₂ : ∀ x : L, ¬ x < m₂) : m₁ = m₂ :=
  le_antisymm (le_of_forall_not_lt hm₁ m₂) (le_of_forall_not_lt hm₂ m₁)

/-- Every nonempty meet-semilattice satisfying `WellFoundedLT` possesses a least element. -/
theorem exists_bot_of_wellFoundedLT (L : Type*) [SemilatticeInf L] [Nonempty L]
    [WellFoundedLT L] : ∃ bot : L, ∀ x : L, bot ≤ x := by
  obtain ⟨bot, -, hmin⟩ := wellFounded_lt.has_min (Set.univ : Set L) Set.univ_nonempty
  exact ⟨bot, le_of_forall_not_lt fun x ↦ hmin x (Set.mem_univ x)⟩

/-- Noncomputable `OrderBot` structure on a nonempty meet-semilattice with `WellFoundedLT`. -/
@[instance_reducible]
noncomputable def orderBotOfWellFoundedLT (L : Type*) [SemilatticeInf L] [Nonempty L]
    [WellFoundedLT L] : OrderBot L where
  bot := Classical.choose (exists_bot_of_wellFoundedLT L)
  bot_le := Classical.choose_spec (exists_bot_of_wellFoundedLT L)

/-- Every element of `L` is at least the bottom element constructed by `orderBotOfWellFoundedLT`. -/
theorem orderBotOfWellFoundedLT_bot_le {L : Type*} [SemilatticeInf L] [Nonempty L]
    [WellFoundedLT L] (x : L) : (orderBotOfWellFoundedLT L).bot ≤ x :=
  (orderBotOfWellFoundedLT L).bot_le x

/-- In a distributive lattice `L` satisfying `WellFoundedLT`, if a closed interval `Set.Icc x y`
is infinite, then the subtype `{z : Set.Icc x y // SupIrred z}` of elements join-irreducible
within `Set.Icc x y` is also infinite. -/
theorem infinite_supIrred_Icc_of_infinite {L : Type*} [DistribLattice L] [WellFoundedLT L]
    {x y : L} (hInf : (Set.Icc x y).Infinite) :
    Infinite {z : Set.Icc x y // SupIrred z} := by
  have _ : Fact (x ≤ y) := ⟨Set.nonempty_Icc.mp hInf.nonempty⟩
  have _ : Infinite (Set.Icc x y) := hInf.to_subtype
  by_contra hNotInf
  classical
  have _ : Finite {z : Set.Icc x y // SupIrred z} := not_infinite_iff_finite.mp hNotInf
  let _ : Fintype {z : Set.Icc x y // SupIrred z} := Fintype.ofFinite _
  let _ : Fintype (Finset {z : Set.Icc x y // SupIrred z}) :=
    ⟨Finset.univ.powerset, fun F ↦ Finset.mem_powerset.mpr (Finset.subset_univ F)⟩
  let φ : Finset {z : Set.Icc x y // SupIrred z} → Set.Icc x y := fun F ↦ F.sup Subtype.val
  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition a
    refine ⟨s.attach.map ⟨fun b ↦ ⟨b.1, hs b.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩,
      ?_⟩
    simp only [φ, Finset.sup_map]
    exact le_antisymm (Finset.sup_le fun b _ ↦ Finset.le_sup (f := id) b.2)
      (Finset.sup_le fun b hb ↦
        Finset.le_sup (f := fun x : {x // x ∈ s} ↦ x.1) (Finset.mem_attach s ⟨b, hb⟩))
  have _ : Finite (Set.Icc x y) := Finite.of_surjective φ hsurj
  exact not_finite (Set.Icc x y)

/-- **Infinite Ramsey Chain-or-Antichain Dichotomy (Sequence Form)**: every infinite partial order
`P` contains either a strictly monotone or strictly antitone sequence `c : ℕ → P`, or an injective
sequence `i : ℕ → P` whose range is an antichain. -/
theorem exists_infinite_chain_or_antichain (P : Type*) [PartialOrder P] [Infinite P] :
    (∃ c : ℕ → P, StrictMono c ∨ StrictAnti c) ∨
      ∃ i : ℕ → P, Function.Injective i ∧ IsAntichain (· ≤ ·) (Set.range i) := by
  let f : ℕ ↪ P := Infinite.natEmbedding P
  obtain ⟨g₁, hlt | hnlt⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) f
  · exact Or.inl ⟨f ∘ g₁, Or.inl fun m n hmn ↦ hlt m n hmn⟩
  · obtain ⟨g₂, hgt | hngt⟩ := exists_increasing_or_nonincreasing_subseq (· > ·) (f ∘ g₁)
    · exact Or.inl ⟨f ∘ g₁ ∘ g₂, Or.inr fun m n hmn ↦ hgt m n hmn⟩
    · refine Or.inr ⟨f ∘ g₁ ∘ g₂, f.injective.comp (g₁.injective.comp g₂.injective), ?_⟩
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
      have hlt_val : (f ∘ g₁ ∘ g₂) m < (f ∘ g₁ ∘ g₂) n := lt_of_le_of_ne hle hne
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · exact hnlt (g₂ m) (g₂ n) (g₂.strictMono hmn) hlt_val
      · exact hne rfl
      · exact hngt n m hnm hlt_val

/-- **Infinite Ramsey Chain-or-Antichain Dichotomy (Set Form)**: every infinite partial order `P`
contains an infinite subset `S` that is either a chain or an antichain. -/
theorem exists_infinite_chain_or_antichain_set (P : Type*) [PartialOrder P] [Infinite P] :
    ∃ S : Set P, S.Infinite ∧ (IsChain (· ≤ ·) S ∨ IsAntichain (· ≤ ·) S) := by
  rcases exists_infinite_chain_or_antichain P with ⟨c, hc | hc⟩ | ⟨i, hi_inj, hi_anti⟩
  · refine ⟨Set.range c, Set.infinite_range_of_injective hc.injective, Or.inl ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    exact (le_total m n).imp (fun h ↦ hc.monotone h) (fun h ↦ hc.monotone h)
  · refine ⟨Set.range c, Set.infinite_range_of_injective hc.injective, Or.inl ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    exact (le_total n m).imp (fun h ↦ hc.antitone h) (fun h ↦ hc.antitone h)
  · exact ⟨Set.range i, Set.infinite_range_of_injective hi_inj, Or.inr hi_anti⟩

/-- The `n`-th nonempty prefix join $\bigvee_{k=0}^n i_k$ inside the closed interval `Set.Icc x y`
of a join-semilattice `L`, defined without requiring a bundled `[Fact (x ≤ y)]` instance. -/
@[expose]
def prefixSupIcc {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) : Set.Icc x y :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ (i k).1)

/-- Definitional equation for `prefixSupIcc`. -/
theorem prefixSupIcc_def {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    prefixSupIcc i n =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ (i k).1) :=
  rfl

/-- At index `0`, `prefixSupIcc i 0` equals `(i 0).1`. -/
@[simp, grind =]
theorem prefixSupIcc_zero {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) :
    prefixSupIcc i 0 = (i 0).1 := by
  simp [prefixSupIcc]

/-- Recursive step for `prefixSupIcc`:
`prefixSupIcc i (n + 1) = prefixSupIcc i n ⊔ (i (n + 1)).1`. -/
@[simp, grind =]
theorem prefixSupIcc_succ {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    prefixSupIcc i (n + 1) = prefixSupIcc i n ⊔ (i (n + 1)).1 := by
  simp only [prefixSupIcc, Finset.range_add_one]
  rw [Finset.sup'_insert, sup_comm]

/-- Coercing `prefixSupIcc i n` to `L` yields the nonempty finset supremum in `L`. -/
@[simp, grind =]
theorem coe_prefixSupIcc {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    (prefixSupIcc i n : L) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ ((i k).1 : L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixSupIcc_succ, Set.Icc.coe_sup, ih, sup_comm]
    conv_rhs => arg 1; rw [Finset.range_add_one]
    rw [Finset.sup'_insert]

/-- When `x ≤ y` is available as `[Fact (x ≤ y)]`, `prefixSupIcc i n` agrees with
`(Finset.range (n + 1)).sup (fun k ↦ (i k).1)` in `Set.Icc x y`. -/
theorem prefixSupIcc_eq_finset_sup {L : Type*} [SemilatticeSup L] {x y : L} [Fact (x ≤ y)]
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    prefixSupIcc i n = (Finset.range (n + 1)).sup (fun k ↦ (i k).1) := by
  rw [prefixSupIcc, Finset.sup'_eq_sup]

/-- For an injective sequence `i : ℕ → {z : Set.Icc x y // SupIrred z}` whose range is an
antichain in `Set.Icc x y` inside a distributive lattice `L`, the prefix joins `prefixSupIcc i n`
are strictly ascending and strictly bounded above by `y`. -/
theorem strictMono_prefixSup_of_antichain_supIrred {L : Type*} [DistribLattice L] {x y : L}
    {i : ℕ → {z : Set.Icc x y // SupIrred z}} (hi_inj : Function.Injective i)
    (hi_anti : IsAntichain (· ≤ ·) (Set.range i)) :
    (∀ n : ℕ, (prefixSupIcc i n).1 < (prefixSupIcc i (n + 1)).1) ∧
      ∀ n : ℕ, (prefixSupIcc i n).1 < y := by
  have _ : Fact (x ≤ y) := ⟨(i 0).1.2.1.trans (i 0).1.2.2⟩
  let _ : DistribLattice (Set.Icc x y) :=
    { Set.Icc.lattice with le_sup_inf _ _ _ := le_sup_inf }
  have hstep : ∀ n : ℕ, prefixSupIcc i n < prefixSupIcc i (n + 1) := by
    intro n
    have hle : prefixSupIcc i n ≤ prefixSupIcc i (n + 1) :=
      prefixSupIcc_succ i n ▸ le_sup_left
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hin : (i (n + 1)).1 ≤ (Finset.range (n + 1)).sup (fun k ↦ (i k).1) := by
      rw [← prefixSupIcc_eq_finset_sup, heq, prefixSupIcc_succ]
      exact le_sup_right
    obtain ⟨k, hk_mem, hk_le⟩ := (i (n + 1)).2.supPrime.le_finset_sup.mp hin
    exact hi_anti ⟨n + 1, rfl⟩ ⟨k, rfl⟩ (hi_inj.ne (Finset.mem_range.mp hk_mem).ne.symm) hk_le
  exact ⟨fun n ↦ hstep n, fun n ↦ lt_of_lt_of_le (hstep n) (prefixSupIcc i (n + 1)).2.2⟩

/-- `Finset.sup` formulation of `strictMono_prefixSup_of_antichain_supIrred` on `Set.Icc x y`
equipped with `[Fact (x ≤ y)]`. -/
theorem strictMono_finset_sup_of_antichain_supIrred {L : Type*} [DistribLattice L] {x y : L}
    [Fact (x ≤ y)] {i : ℕ → {z : Set.Icc x y // SupIrred z}}
    (hi_inj : Function.Injective i) (hi_anti : IsAntichain (· ≤ ·) (Set.range i)) :
    (∀ n : ℕ,
        ((Finset.range (n + 1)).sup (fun k ↦ (i k).1)).1 <
          ((Finset.range (n + 2)).sup (fun k ↦ (i k).1)).1) ∧
      ∀ n : ℕ, ((Finset.range (n + 1)).sup (fun k ↦ (i k).1)).1 < y := by
  have h := strictMono_prefixSup_of_antichain_supIrred hi_inj hi_anti
  simpa only [prefixSupIcc_eq_finset_sup] using h

/-- Every closed interval `Set.Icc x y` in a distributive lattice `L` satisfying `WellFoundedLT L`
and `HasNoBddInfiniteAscChain L` is finite. -/
theorem finite_Icc_of_chain_conditions (L : Type*) [DistribLattice L] [WellFoundedLT L]
    (hAsc : HasNoBddInfiniteAscChain L) (x y : L) : (Set.Icc x y).Finite := by
  by_contra hInf
  change (Set.Icc x y).Infinite at hInf
  let I := {z : Set.Icc x y // SupIrred z}
  have _ : Infinite I := infinite_supIrred_Icc_of_infinite hInf
  rcases exists_infinite_chain_or_antichain_set I with ⟨S₀, hS₀_inf, hS₀_chain | hS₀_anti⟩
  · let e : I ↪o L :=
      (OrderEmbedding.subtype (fun z : Set.Icc x y ↦ SupIrred z)).trans
        (OrderEmbedding.subtype (· ∈ Set.Icc x y))
    exact (hasNoBddInfiniteAscChain_iff_no_bdd_infinite_chain L).mp hAsc
      ⟨e '' S₀, IsChain.image_embedding_iff.mpr hS₀_chain, hS₀_inf.image e.injective.injOn,
        ⟨y, by rintro _ ⟨z, -, rfl⟩; exact z.1.2.2⟩⟩
  · have _ : Infinite S₀ := hS₀_inf.to_subtype
    let emb : ℕ ↪ S₀ := Infinite.natEmbedding S₀
    let i : ℕ → I := fun n ↦ (emb n).1
    have hi_inj : Function.Injective i := Subtype.val_injective.comp emb.injective
    have hi_anti : IsAntichain (· ≤ ·) (Set.range i) :=
      hS₀_anti.subset (by rintro _ ⟨n, rfl⟩; exact (emb n).2)
    obtain ⟨hstep, hlt_y⟩ := strictMono_prefixSup_of_antichain_supIrred hi_inj hi_anti
    exact hAsc ⟨fun n ↦ (prefixSupIcc i n).1, y, hstep, hlt_y⟩

/-- Noncomputable `LocallyFiniteOrder` structure on a distributive lattice satisfying the
descending and bounded ascending chain conditions. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderOfChainConditions (L : Type*) [DistribLattice L]
    [WellFoundedLT L] (hAsc : HasNoBddInfiniteAscChain L) : LocallyFiniteOrder L :=
  LocallyFiniteOrder.ofFiniteIcc (finite_Icc_of_chain_conditions L hAsc)

end CharacterizationSteps

/-! ### Converse Direction and Main Equivalence Theorems -/

section MainEquivalence

/-- If every closed interval `Set.Icc x y` in a preordered type `L` is finite and `L` possesses a
least element, then `L` satisfies `WellFoundedLT L`, since any descending chain `a₀ > a₁ > ⋯` lies
inside the finite interval `Set.Icc bot a₀`. -/
theorem wellFoundedLT_of_locallyFinite_and_hasBot {L : Type*} [Preorder L]
    (hFin : ∀ x y : L, (Set.Icc x y).Finite) (hBot : ∃ bot : L, ∀ x : L, bot ≤ x) :
    WellFoundedLT L := by
  rw [wellFoundedLT_iff_not_exists_descending_chain]
  rcases hBot with ⟨bot, hbot⟩
  rintro ⟨a, ha⟩
  have hAnti : StrictAnti a := strictAnti_nat_of_succ_lt ha
  have hSub : Set.range a ⊆ Set.Icc bot (a 0) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨hbot (a n), hAnti.antitone (Nat.zero_le n)⟩
  exact (Set.infinite_range_of_injective hAnti.injective) ((hFin bot (a 0)).subset hSub)

/-- Typeclass specialization of `wellFoundedLT_of_locallyFinite_and_hasBot`. -/
theorem wellFoundedLT_of_locallyFiniteOrder_of_orderBot (L : Type*) [Preorder L]
    [LocallyFiniteOrder L] [OrderBot L] : WellFoundedLT L :=
  wellFoundedLT_of_locallyFinite_and_hasBot Set.finite_Icc ⟨⊥, fun _ ↦ bot_le⟩

/-- If every closed interval `Set.Icc x y` in a preordered type `L` is finite, then `L` satisfies
`HasNoBddInfiniteAscChain L`, since any bounded ascending chain `a₀ < a₁ < ⋯ < b` lies inside the
finite interval `Set.Icc a₀ b`. -/
theorem hasNoBddInfiniteAscChain_of_locallyFinite {L : Type*} [Preorder L]
    (hFin : ∀ x y : L, (Set.Icc x y).Finite) : HasNoBddInfiniteAscChain L := by
  rintro ⟨a, b, ha, hb⟩
  have hMono : StrictMono a := strictMono_nat_of_lt_succ ha
  have hSub : Set.range a ⊆ Set.Icc (a 0) b := by
    rintro _ ⟨n, rfl⟩
    exact ⟨hMono.monotone (Nat.zero_le n), (hb n).le⟩
  exact (Set.infinite_range_of_injective hMono.injective) ((hFin (a 0) b).subset hSub)

/-- Typeclass specialization of `hasNoBddInfiniteAscChain_of_locallyFinite`. -/
theorem hasNoBddInfiniteAscChain_of_locallyFiniteOrder (L : Type*) [Preorder L]
    [LocallyFiniteOrder L] : HasNoBddInfiniteAscChain L :=
  hasNoBddInfiniteAscChain_of_locallyFinite Set.finite_Icc

/-- **Chain-Condition Characterization of Locally Finite Distributive Lattices**: for any nonempty
distributive lattice `L`, the absence of infinite descending chains together with the absence of
bounded infinite ascending chains is equivalent to every closed interval `[x, y]` being finite and
`L` having a least element. -/
theorem chain_conditions_iff_locallyFinite_and_hasBot
    (L : Type*) [DistribLattice L] [Nonempty L] :
    ((¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n) ∧
      ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b) ↔
      (∀ x y : L, (Set.Icc x y).Finite) ∧ ∃ bot : L, ∀ x : L, bot ≤ x := by
  constructor
  · rintro ⟨hDesc, hAsc⟩
    have _ : WellFoundedLT L :=
      (wellFoundedLT_iff_not_exists_descending_chain L).mpr hDesc
    exact ⟨finite_Icc_of_chain_conditions L hAsc, exists_bot_of_wellFoundedLT L⟩
  · rintro ⟨hFin, hBot⟩
    exact ⟨(wellFoundedLT_iff_not_exists_descending_chain L).mp
        (wellFoundedLT_of_locallyFinite_and_hasBot hFin hBot),
      hasNoBddInfiniteAscChain_of_locallyFinite hFin⟩

/-- Multi-way `List.TFAE` equivalence between sequence chain conditions, well-foundedness of `<`
and co-well-foundedness of principal ideals, set-level local finiteness plus existence of a least
element, and nonemptiness of `LocallyFiniteOrder L` and `OrderBot L`. -/
theorem chain_conditions_tfae (L : Type*) [DistribLattice L] [Nonempty L] :
    List.TFAE
      [(¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n) ∧ HasNoBddInfiniteAscChain L,
       WellFoundedLT L ∧ ∀ b : L, WellFoundedGT (Set.Iic b),
       (∀ x y : L, (Set.Icc x y).Finite) ∧ ∃ bot : L, ∀ x : L, bot ≤ x,
       Nonempty (LocallyFiniteOrder L) ∧ Nonempty (OrderBot L)] := by
  tfae_have 1 ↔ 2 :=
    and_congr (wellFoundedLT_iff_not_exists_descending_chain L).symm
      (hasNoBddInfiniteAscChain_iff_forall_wellFoundedGT_Iic L)
  tfae_have 1 ↔ 3 := chain_conditions_iff_locallyFinite_and_hasBot L
  tfae_have 3 ↔ 4 := by
    refine and_congr ?_ ?_
    · exact ⟨fun h ↦ ⟨LocallyFiniteOrder.ofFiniteIcc h⟩,
        fun ⟨_⟩ x y ↦ Set.finite_Icc x y⟩
    · exact ⟨fun ⟨bot, hbot⟩ ↦ ⟨{ bot := bot, bot_le := hbot }⟩,
        fun ⟨_⟩ ↦ ⟨⊥, fun _ ↦ bot_le⟩⟩
  tfae_finish

end MainEquivalence

end Papers.arxiv_2303_04267

