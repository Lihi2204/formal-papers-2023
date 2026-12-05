module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.DistribJoinSemilattice
public import Papers.arxiv_2308_04910.FiniteLatticeHomGame
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Homomorphism Games on Infinite Lattice Semirings

Formalization of the prime-ideal and infinitary-lattice part of Section 5.2 of Brinke, Grädel,
and Mrkonjić (`arXiv:2308.04910v1`), including: prime ideals `I_p(S)`, Stone's Lemma
(`lem-stone`), `prop-sepHomInfLat`, `HG_m^∞` (`Theorem L1737`, finitary case and finite
`1`-idempotent infinitary lattice semirings), the verified infinite-universe counterexample on
`[0, 1]`, and Example L1746 (`S_4` majority), proved under standard Lean axioms.

## Source correspondence

* Section 5.2 (`BrinkeGraedelMrkonjic.tex` L1699–1800): prime ideals `I_p(S)`, Stone's Lemma
  (`lem-stone`), `prop-sepHomInfLat`, prime-ideal homomorphism game `HG_m^∞`, characteristic
  formulas `χ^{m,P}`, `Theorem L1737`, and Example L1746 (`S_4` majority).

## Formalization Notes

* `BrinkeGraedelMrkonjic.tex` L1737–1744 states `HG_m^∞` characterizes `≡_m` on every lattice
  semiring without restricting to finite universes (or infinitary homomorphisms); we prove the
  verified infinite-universe counterexample on `[0, 1]` (`infLatCounter_elemEquiv`,
  `not_hgiWin_one_infLatCounter`) and establish the infinitary equivalence for finite
  `1`-idempotent infinitary lattice semirings (`hgfWin_iff_rankEquiv`, `hgiWin_iff_rankEquiv`).
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
universe u v w w' s

/-! ### Prime ideals, Stone's Lemma (`lem-stone`), and `prop-sepHomInfLat` -/

section PrimeIdeals

/-- A prime ideal `P` in a lattice semiring `S` (`BrinkeGraedelMrkonjic.tex` L1701–1709). -/
def IsPrimeIdeal (S : Type s) [Add S] [Mul S] (P : Set S) : Prop :=
  P.Nonempty ∧ P ≠ Set.univ ∧ (∀ s t, s ∈ P → t ∈ P → s + t ∈ P) ∧
    (∀ s t, s ∈ P → s * t ∈ P) ∧ (∀ s t, s * t ∈ P → s ∈ P ∨ t ∈ P)

theorem isPrimeIdeal_def (S : Type s) [Add S] [Mul S] (P : Set S) :
    IsPrimeIdeal S P = (P.Nonempty ∧ P ≠ Set.univ ∧ (∀ s t, s ∈ P → t ∈ P → s + t ∈ P) ∧
      (∀ s t, s ∈ P → s * t ∈ P) ∧ (∀ s t, s * t ∈ P → s ∈ P ∨ t ∈ P)) := by rfl

@[simp] theorem isPrimeIdeal_iff {S : Type s} [Add S] [Mul S] {P : Set S} :
    IsPrimeIdeal S P ↔ P.Nonempty ∧ P ≠ Set.univ ∧ (∀ s t, s ∈ P → t ∈ P → s + t ∈ P) ∧
      (∀ s t, s ∈ P → s * t ∈ P) ∧ (∀ s t, s * t ∈ P → s ∈ P ∨ t ∈ P) := by rfl

/-- Set `I_p(S)` of all prime ideals of `S`. -/
def primeIdeals (S : Type s) [Add S] [Mul S] : Set (Set S) := {P | IsPrimeIdeal S P}

theorem primeIdeals_def (S : Type s) [Add S] [Mul S] :
    primeIdeals S = {P | IsPrimeIdeal S P} := by rfl

@[simp] theorem mem_primeIdeals_iff {S : Type s} [Add S] [Mul S] {P : Set S} :
    P ∈ primeIdeals S ↔ IsPrimeIdeal S P := by rfl

private lemma zero_mem_of_isPrimeIdeal {S : Type s} [CommSemiring S] {P : Set S}
    (hP : IsPrimeIdeal S P) : (0 : S) ∈ P :=
  let ⟨p, hp⟩ := hP.1; by simpa using hP.2.2.2.1 p 0 hp

private lemma one_notMem_of_isPrimeIdeal {S : Type s} [CommSemiring S] {P : Set S}
    (hP : IsPrimeIdeal S P) : (1 : S) ∉ P := fun h1 ↦
  hP.2.1 (Set.eq_univ_of_forall fun s ↦ by simpa using hP.2.2.2.1 1 s h1)

private lemma add_mem_iff_of_isPrimeIdeal {S : Type s} [CommSemiring S]
    (hlat : IsLatticeSemiring S) {P : Set S} (hP : IsPrimeIdeal S P) {a b : S} :
    a + b ∈ P ↔ a ∈ P ∧ b ∈ P := by
  have hmul := isMulIdempotent_iff.mp
    (isFullyIdempotent_iff.mp (isLatticeSemiring_iff.mp hlat).1).2
  have habs := isAbsorptive_iff.mp (isLatticeSemiring_iff.mp hlat).2
  refine ⟨fun hab ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ hP.2.2.1 a b ha hb⟩
  · have ha' : (a + b) * a = a := by rw [add_mul, hmul a, mul_comm b a]; exact habs a b
    exact ha' ▸ hP.2.2.2.1 (a + b) a hab
  · have hb' : (a + b) * b = b := by rw [add_mul, hmul b, add_comm, mul_comm a b]; exact habs b a
    exact hb' ▸ hP.2.2.2.1 (a + b) b hab

/-- Bijection between `primeIdeals S` and `{I : Order.Ideal S // I.IsPrime}` induced by the
lattice structure of a lattice semiring. -/
noncomputable def primeIdealEquivOrderIdeal {S : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) :
    {P : Set S // IsPrimeIdeal S P} ≃ {I : Order.Ideal S // I.IsPrime} where
  toFun P := by
    let _ : DistribLattice S := hlat.toDistribLattice
    let I := Order.Ideal.ofSupIff P.1 P.2.1 fun {_ _} ↦ add_mem_iff_of_isPrimeIdeal hlat P.2
    have hprop : I.IsProper := ⟨P.2.2.1⟩
    exact ⟨I, @Order.Ideal.IsPrime.of_mem_or_mem S _ I hprop fun {x y} hxy ↦ P.2.2.2.2.2 x y hxy⟩
  invFun I := by
    let _ : DistribLattice S := hlat.toDistribLattice
    refine ⟨(I.1 : Set S), I.1.nonempty, I.2.toIsProper.ne_univ,
      fun s t hs ht ↦ I.1.sup_mem hs ht,
      fun s t hs ↦ I.1.lower (inf_le_left : s ⊓ t ≤ s) hs,
      fun s t hst ↦ @Order.Ideal.IsPrime.mem_or_mem S _ I.1 I.2 s t hst⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (SetLike.coe_injective rfl)

/-- The Stone representation map `s ↦ {P ∈ I_p(S) | s ∉ P}` (`BrinkeGraedelMrkonjic.tex` L1714).
-/
def stoneMap {S : Type s} [Add S] [Mul S] (s : S) : Set {P : Set S // IsPrimeIdeal S P} :=
  {P | s ∉ P.1}

theorem stoneMap_def {S : Type s} [Add S] [Mul S] (s : S) :
    stoneMap s = {P : {P : Set S // IsPrimeIdeal S P} | s ∉ P.1} := by rfl

@[simp] theorem mem_stoneMap_iff {S : Type s} [Add S] [Mul S] {s : S}
    {P : {P : Set S // IsPrimeIdeal S P}} : P ∈ stoneMap s ↔ s ∉ P.1 := by rfl

/-- **Stone's Lemma** (`lem-stone`, `BrinkeGraedelMrkonjic.tex` L1713–1719): `stoneMap` is
injective and turns `+` into `∪` and `*` into `∩`. -/
theorem lem_stone {S : Type s} [CommSemiring S] [PartialOrder S] [CanonicallyOrderedAdd S]
    (hlat : IsLatticeSemiring S) :
    Function.Injective (stoneMap (S := S)) ∧
      (∀ s t : S, stoneMap (s + t) = stoneMap s ∪ stoneMap t) ∧
      (∀ s t : S, stoneMap (s * t) = stoneMap s ∩ stoneMap t) := by
  refine ⟨fun s t hst ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · let _ : DistribLattice S := hlat.toDistribLattice
    let _ : BoundedOrder S := hlat.toBoundedOrder
    let _ : IsDistribJoinSemilattice S := IsDistribJoinSemilattice.instOfDistribLattice
    have hle (x y : S) (hxy : stoneMap x = stoneMap y) : x ≤ y := by
      by_contra hnot
      have hdisj : Disjoint (Order.Ideal.principal y : Set S) (Order.PFilter.principal x) :=
        Set.disjoint_left.mpr fun z hzy hxz ↦ hnot (hxz.trans hzy)
      obtain ⟨Q, hQ, hyQ, hQF⟩ := IsDistribJoinSemilattice.exists_prime_ideal_disjoint hdisj
      let P := (primeIdealEquivOrderIdeal hlat).symm ⟨Q, hQ⟩
      have hxP : P ∈ stoneMap y := by
        rw [← hxy]; exact Set.disjoint_right.mp hQF (Order.PFilter.mem_principal.mpr le_rfl)
      exact hxP (hyQ (Order.Ideal.mem_principal.mpr le_rfl))
    exact le_antisymm (hle s t hst) (hle t s hst.symm)
  · ext P
    simp only [mem_stoneMap_iff, Set.mem_union, add_mem_iff_of_isPrimeIdeal hlat P.2, not_and_or]
  · ext P; simp only [mem_stoneMap_iff, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun hs ↦ h (P.2.2.2.2.1 s t hs),
        fun ht ↦ h (mul_comm t s ▸ P.2.2.2.2.1 t s ht)⟩,
      fun ⟨hs, ht⟩ hst ↦ (P.2.2.2.2.2 s t hst).elim hs ht⟩

/-- Semiring homomorphism `h_P : S →+* BoolSemiring` induced by a prime ideal `P ∈ I_p(S)`,
sending `s` to `0` iff `s ∈ P` (`BrinkeGraedelMrkonjic.tex` L1721–1723). -/
noncomputable def primeIdealHom {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (P : Set S) (hP : IsPrimeIdeal S P) : S →+* BoolSemiring where
  toFun s := @ite _ (s ∈ P) (Classical.propDecidable _) 0 1
  map_zero' := by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd (zero_mem_of_isPrimeIdeal hP) h
  map_one' := by
    classical exact ite_eq_right_iff.mpr fun h ↦ absurd h (one_notMem_of_isPrimeIdeal hP)
  map_add' r t := by
    classical
    have hiff := add_mem_iff_of_isPrimeIdeal hlat hP (a := r) (b := t)
    by_cases hr : r ∈ P <;> by_cases ht : t ∈ P <;>
      simp only [hiff, hr, ht, ↓reduceIte, and_true, and_false] <;> decide
  map_mul' r t := by
    classical
    have hiff : r * t ∈ P ↔ r ∈ P ∨ t ∈ P :=
      ⟨hP.2.2.2.2 r t, fun h ↦ h.elim (hP.2.2.2.1 r t) fun ht ↦ mul_comm t r ▸ hP.2.2.2.1 t r ht⟩
    by_cases hr : r ∈ P <;> by_cases ht : t ∈ P <;>
      simp only [hiff, hr, ht, ↓reduceIte, or_true, or_false] <;> decide

@[simp] theorem primeIdealHom_apply {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (P : Set S) (hP : IsPrimeIdeal S P) (s : S) :
    primeIdealHom hlat P hP s = @ite _ (s ∈ P) (Classical.propDecidable _) 0 1 := by rfl

theorem primeIdealHom_eq_zero_iff {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (P : Set S) (hP : IsPrimeIdeal S P) (s : S) :
    primeIdealHom hlat P hP s = 0 ↔ s ∈ P := by classical simp [primeIdealHom_apply]

theorem primeIdealHom_eq_one_iff {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (P : Set S) (hP : IsPrimeIdeal S P) (s : S) :
    primeIdealHom hlat P hP s = 1 ↔ s ∉ P := by classical simp [primeIdealHom_apply]

/-- Set `H_p = {h_P | P ∈ I_p(S)}` of prime-ideal homomorphisms into `BoolSemiring`. -/
noncomputable def primeIdealHomSet {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S) :
    Set (S →+* BoolSemiring) :=
  {h | ∃ (P : Set S) (hP : IsPrimeIdeal S P), h = primeIdealHom hlat P hP}

theorem primeIdealHomSet_def {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S) :
    primeIdealHomSet hlat =
      {h | ∃ (P : Set S) (hP : IsPrimeIdeal S P), h = primeIdealHom hlat P hP} := by rfl

@[simp] theorem mem_primeIdealHomSet_iff {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    {h : S →+* BoolSemiring} :
    h ∈ primeIdealHomSet hlat ↔
      ∃ (P : Set S) (hP : IsPrimeIdeal S P), h = primeIdealHom hlat P hP := by rfl

/-- **`prop-sepHomInfLat`** (`BrinkeGraedelMrkonjic.tex` L1721–1723): in any lattice semiring
(finite or infinite), `H_p = {h_P | P ∈ I_p(S)}` is a separating set of homomorphisms into
`BoolSemiring`. -/
theorem prop_sepHomInfLat {S : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) :
    IsSeparatingHomSet (primeIdealHomSet hlat) := by
  rw [isSeparatingHomSet_iff]; intro x y hxy
  have hne : stoneMap x ≠ stoneMap y := fun h ↦ hxy ((lem_stone hlat).1 h)
  have hex : ∃ P : {P : Set S // IsPrimeIdeal S P},
      (x ∉ P.1 ∧ y ∈ P.1) ∨ (y ∉ P.1 ∧ x ∈ P.1) := by
    by_contra hno; push Not at hno
    exact hne (Set.ext fun P ↦ ⟨fun hx ↦ (hno P).1 hx, fun hy ↦ (hno P).2 hy⟩)
  have hsep {a b : S} {P : {P : Set S // IsPrimeIdeal S P}} (ha : a ∉ P.1) (hb : b ∈ P.1) :
      ∃ h ∈ primeIdealHomSet hlat, h a ≠ h b := by
    refine ⟨primeIdealHom hlat P.1 P.2, ⟨P.1, P.2, rfl⟩, ?_⟩
    rw [(primeIdealHom_eq_one_iff hlat P.1 P.2 a).mpr ha,
      (primeIdealHom_eq_zero_iff hlat P.1 P.2 b).mpr hb]; exact one_ne_zero
  obtain ⟨P, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := hex
  · exact hsep hx hy
  · obtain ⟨h, hh, hne'⟩ := hsep hy hx; exact ⟨h, hh, hne'.symm⟩

end PrimeIdeals

/-! ### Infinitary lattice homomorphism game `HG_m^∞` and infinite-universe erratum -/

section HGIGame

section Core
variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}

private def HGILocal (P : Set S) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : Prop :=
  (∀ i j : Fin k, a i = a j ↔ b i = b j) ∧
    ∀ l : InstLiteral L (Fin k), πB (l.map b) ∈ P → πA (l.map a) ∈ P

/-- One-sided `m`-turn subgame for `HG_m^∞` fixed at a prime ideal `P ∈ I_p(S)`. -/
def HGIOneSidedWin (P : Set S) :
    ℕ → {k : ℕ} → Interp L A S → (Fin k → A) → Interp L B S → (Fin k → B) → Prop
  | 0, _, πA, a, πB, b => HGILocal P πA a πB b
  | m + 1, _, πA, a, πB, b => HGILocal P πA a πB b ∧
      (∀ x : A, ∃ y : B, HGIOneSidedWin P m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, HGIOneSidedWin P m πA (Fin.snoc a x) πB (Fin.snoc b y))

@[simp] theorem hgiOneSidedWin_zero (P : Set S) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : HGIOneSidedWin P 0 πA a πB b ↔
      (∀ i j : Fin k, a i = a j ↔ b i = b j) ∧
        ∀ l : InstLiteral L (Fin k), πB (l.map b) ∈ P → πA (l.map a) ∈ P := by rfl

@[simp] theorem hgiOneSidedWin_succ (P : Set S) (m : ℕ) {k : ℕ} (πA : Interp L A S)
    (a : Fin k → A) (πB : Interp L B S) (b : Fin k → B) : HGIOneSidedWin P (m + 1) πA a πB b ↔
      HGIOneSidedWin P 0 πA a πB b ∧
        (∀ x : A, ∃ y : B, HGIOneSidedWin P m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
        (∀ y : B, ∃ x : A, HGIOneSidedWin P m πA (Fin.snoc a x) πB (Fin.snoc b y)) := by rfl

/-- Duplicator winning predicate for the prime-ideal homomorphism game `HG_m^∞(π_A, π_B)`
(`BrinkeGraedelMrkonjic.tex` L1727–1729). -/
def HGIWin [Add S] [Mul S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ P : Set S, IsPrimeIdeal S P → HGIOneSidedWin P m πA a πB b ∧ HGIOneSidedWin P m πB b πA a

theorem hgiWin_def [Add S] [Mul S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : HGIWin m πA a πB b = ∀ P : Set S, IsPrimeIdeal S P →
      HGIOneSidedWin P m πA a πB b ∧ HGIOneSidedWin P m πB b πA a := by rfl

@[simp] theorem hgiWin_iff [Add S] [Mul S] {m n : ℕ} {πA : Interp L A S} {a : Fin n → A}
    {πB : Interp L B S} {b : Fin n → B} : HGIWin m πA a πB b ↔ ∀ P : Set S, IsPrimeIdeal S P →
      HGIOneSidedWin P m πA a πB b ∧ HGIOneSidedWin P m πB b πA a := by rfl

private lemma hgiOneSidedWin_iff_oneSidedEFWin [CommSemiring S] (hlat : IsLatticeSemiring S)
    (P : Set S) (hP : IsPrimeIdeal S P) :
    ∀ (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A) (πB : Interp L B S) (b : Fin k → B),
      HGIOneSidedWin P m πA a πB b ↔
        OneSidedEFWin m (πA.mapVal (primeIdealHom hlat P hP)) a
          (πB.mapVal (primeIdealHom hlat P hP)) b
  | 0, _, πA, a, πB, b => by
    simp only [hgiOneSidedWin_zero, oneSidedEFWin_zero, Interp.localLE_iff, Interp.mapVal_apply,
      BoolSemiring.le_iff, primeIdealHom_eq_one_iff]
    exact and_congr Iff.rfl (forall_congr' fun _ ↦ not_imp_not.symm)
  | m + 1, _, πA, a, πB, b => by
    have h0 := hgiOneSidedWin_iff_oneSidedEFWin hlat P hP 0 πA a πB b
    simp only [hgiOneSidedWin_succ, oneSidedEFWin_succ, h0, oneSidedEFWin_zero,
      hgiOneSidedWin_iff_oneSidedEFWin hlat P hP m]

/-- Equivalence between `HG_m^∞` and `HG_m(H_p)`. -/
theorem hgiWin_iff_hgWin [CommSemiring S] (hlat : IsLatticeSemiring S) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    HGIWin m πA a πB b ↔ HGWin (DFunLike.coe '' primeIdealHomSet hlat) m πA a πB b := by
  simp only [hgiWin_iff, hgWin_iff, Set.mem_image, mem_primeIdealHomSet_iff]
  refine ⟨?_, fun h P hP ↦ ?_⟩
  · rintro h _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨(hgiOneSidedWin_iff_oneSidedEFWin hlat P hP m πA a πB b).mp (h P hP).1,
      (hgiOneSidedWin_iff_oneSidedEFWin hlat P hP m πB b πA a).mp (h P hP).2⟩
  · have h' := h (primeIdealHom hlat P hP) ⟨primeIdealHom hlat P hP, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨(hgiOneSidedWin_iff_oneSidedEFWin hlat P hP m πA a πB b).mpr h'.1,
      (hgiOneSidedWin_iff_oneSidedEFWin hlat P hP m πB b πA a).mpr h'.2⟩

/-- Characteristic formula `χ^{m,P}_{π_A, ā}` for prime-ideal homomorphism games
(`BrinkeGraedelMrkonjic.tex` L1731–1734). -/
noncomputable def charFormulaInfLat [Fintype A] [Finite (Σ k, L.Relations k)]
    (πA : Interp L A S) (P : Set S) : ℕ → {n : ℕ} → (Fin n → A) → NNFFormula L n
  | 0, _, a =>
      (eqTypeFormula a).conj (foldNNF .conj .verum (filterLitList fun l ↦ πA (l.map a) ∉ P))
  | m + 1, _, a => let xs := (Finset.univ : Finset A).toList
    (charFormulaInfLat πA P 0 a).conj
      ((foldNNF .conj .verum (xs.map fun x ↦ .ex (charFormulaInfLat πA P m (Fin.snoc a x)))).conj
        (.all (foldNNF .disj .falsum (xs.map fun x ↦ charFormulaInfLat πA P m (Fin.snoc a x)))))

/-- Quantifier rank of `charFormulaInfLat πA P m a` is at most `m`. -/
theorem qr_charFormulaInfLat_le [Fintype A] [Finite (Σ k, L.Relations k)]
    (πA : Interp L A S) (P : Set S) :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A), (charFormulaInfLat πA P m a).qr ≤ m
  | 0, _, a => by
    simp only [charFormulaInfLat, NNFFormula.qr_conj, max_le_iff]
    exact ⟨qr_eqTypeFormula a, qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦
      let ⟨_, _, e⟩ := (mem_filterLitList_iff _ φ).mp hφ; e ▸ by simp⟩
  | m + 1, _, a => by
    simp only [charFormulaInfLat, NNFFormula.qr_conj, NNFFormula.qr_all, max_le_iff]
    refine ⟨⟨(qr_eqTypeFormula a).trans (Nat.zero_le _),
        qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦
          let ⟨_, _, e⟩ := (mem_filterLitList_iff _ φ).mp hφ; e ▸ by simp⟩,
      qr_fold_le (by simp) (fun _ _ ↦ by simp) fun _ hφ ↦
        let ⟨_, _, e⟩ := List.mem_map.mp hφ; e ▸ by simpa using qr_charFormulaInfLat_le πA P m _,
      Nat.add_le_add_right (qr_fold_le (by simp) (fun _ _ ↦ by simp) fun _ hφ ↦
        let ⟨_, _, e⟩ := List.mem_map.mp hφ; e ▸ qr_charFormulaInfLat_le πA P m _) 1⟩

private lemma hgiOneSidedWin_iff_evalFin_charFormulaInfLat [Finite (Σ k, L.Relations k)]
    [Fintype A] [Fintype B] [CommSemiring S] (hlat : IsLatticeSemiring S) (πA : Interp L A S)
    (πB : Interp L B S) (P : Set S) (hP : IsPrimeIdeal S P) :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      HGIOneSidedWin P m πA a πB b ↔ πB.evalFin (charFormulaInfLat πA P m a) b ∉ P
  | 0, _, a, b => by
    rw [← primeIdealHom_eq_one_iff hlat P hP, Interp.evalFin_comp, charFormulaInfLat,
      Interp.evalFin_conj, BoolSemiring.mul_eq_one_iff, evalFin_eqTypeFormula_eq_one_iff,
      (evalFin_fold_eq_one_iff _ _ _).1, hgiOneSidedWin_zero]
    refine (and_congr Iff.rfl ⟨fun h l hb ↦ Classical.byContradiction fun ha ↦ ?_,
      fun h φ hφ ↦ ?_⟩).symm
    · have hl := h (.lit l) ((mem_filterLitList_iff _ (.lit l)).mpr ⟨l, ha, rfl⟩)
      rw [Interp.evalFin_lit, Interp.mapVal_apply, primeIdealHom_eq_one_iff] at hl
      exact hl hb
    · obtain ⟨l, ha, rfl⟩ := (mem_filterLitList_iff _ φ).mp hφ
      rw [Interp.evalFin_lit, Interp.mapVal_apply, primeIdealHom_eq_one_iff]
      exact fun hb ↦ ha (h l hb)
  | m + 1, _, a, b => by
    have ih0 := hgiOneSidedWin_iff_evalFin_charFormulaInfLat hlat πA πB P hP 0 a b
    have ih x y := hgiOneSidedWin_iff_evalFin_charFormulaInfLat hlat πA πB P hP m
      (Fin.snoc a x) (Fin.snoc b y)
    simp only [← primeIdealHom_eq_one_iff hlat P hP, Interp.evalFin_comp] at ih0 ih ⊢
    rw [hgiOneSidedWin_succ, charFormulaInfLat.eq_2, Interp.evalFin_conj,
      BoolSemiring.mul_eq_one_iff, ih0]
    simp only [Interp.evalFin_conj, BoolSemiring.mul_eq_one_iff, Interp.evalFin_all,
      BoolSemiring.finset_prod_eq_one_iff, (evalFin_fold_eq_one_iff _ _ _).1,
      (evalFin_fold_eq_one_iff _ _ _).2, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and,
      Interp.evalFin_ex, BoolSemiring.finset_sum_eq_one_iff, ih]

/-- Three-way TFAE characterization of `HG_m^∞` on finite interpretations over any lattice
semiring (`BrinkeGraedelMrkonjic.tex`, Theorem L1737–1744, finitary case). -/
theorem hgiWin_tfae_fin [Finite (Σ k, L.Relations k)] [Fintype A] [Fintype B] [CommSemiring S]
    [PartialOrder S] [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    [HGIWin m πA a πB b,
     ∀ P : Set S, IsPrimeIdeal S P →
       πB.evalFin (charFormulaInfLat πA P m a) b ∉ P ∧
       πA.evalFin (charFormulaInfLat πB P m b) a ∉ P,
     Interp.RankEquivFin m πA a πB b].TFAE := by
  tfae_have 1 ↔ 2 := by
    simp only [hgiWin_iff]
    exact forall₂_congr fun P hP ↦ and_congr
      (hgiOneSidedWin_iff_evalFin_charFormulaInfLat hlat πA πB P hP m a b)
      (hgiOneSidedWin_iff_evalFin_charFormulaInfLat hlat πB πA P hP m b a)
  tfae_have 1 ↔ 3 := (hgiWin_iff_hgWin hlat m πA a πB b).trans
    ((hgWin_tfae_fin (prop_sepHomInfLat hlat) m πA a πB b).out 1 3)
  tfae_finish

/-- Equivalence between `HG_m^∞` and `≡_m` on finite interpretations over any lattice semiring.
-/
theorem hgiWin_iff_rankEquivFin [Finite (Σ k, L.Relations k)] [Fintype A] [Fintype B]
    [CommSemiring S] [PartialOrder S] [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S)
    (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S)
    (b : Fin n → B) : HGIWin m πA a πB b ↔ Interp.RankEquivFin m πA a πB b :=
  (hgiWin_tfae_fin hlat m πA a πB b).out 1 3

private lemma min_fiberMult_one_range_map {α β γ : Type*} (h : β → γ) (f : α → β) (c : γ) :
    min (fiberMult (fun i ↦ h (f i)) c) 1 =
      min (fiberMult (fun x : {b : β // ∃ i : α, f i = b} ↦ h x.1) c) 1 := by
  classical simp only [fiberMult_def]
  by_cases hc : ∃ i : α, h (f i) = c
  · obtain ⟨i, hi⟩ := hc
    rw [min_eq_right (Order.one_le_iff_ne_zero.mpr fun h0 ↦
        ((ENat.card_eq_zero_iff_empty _).mp h0).false ⟨i, hi⟩),
      min_eq_right (Order.one_le_iff_ne_zero.mpr fun h0 ↦
        ((ENat.card_eq_zero_iff_empty _).mp h0).false ⟨⟨f i, ⟨i, rfl⟩⟩, hi⟩)]
  · simp [(ENat.card_eq_zero_iff_empty {i : α // h (f i) = c}).mpr ⟨fun ⟨i, hi⟩ ↦ hc ⟨i, hi⟩⟩,
      (ENat.card_eq_zero_iff_empty {x : {b : β // ∃ i : α, f i = b} // h x.1 = c}).mpr
        ⟨fun ⟨⟨_, i, rfl⟩, hx⟩ ↦ hc ⟨i, hx⟩⟩]

private lemma ringHomToInfinitaryHom_sum {S : Type s} [Finite S] [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (h : S →+* BoolSemiring) {ι : Type s} (f : ι → S) :
    h (isum f) = isum (h ∘ f) := by
  classical
  let _ := Fintype.ofFinite {a : S // ∃ i : ι, f i = a}
  rw [hidem.isum_eq_of_min_fiberMult_eq f _ (min_fiberMult_one_range_map id f), isum_fintype,
    map_sum, isInfNIdempotent_one_latticeSemiring.isum_eq_of_min_fiberMult_eq (h ∘ f) _
      (min_fiberMult_one_range_map h f), isum_fintype]; rfl

private lemma ringHomToInfinitaryHom_prod {S : Type s} [Finite S] [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (h : S →+* BoolSemiring) {ι : Type s} (f : ι → S) :
    h (iprod f) = iprod (h ∘ f) := by
  classical
  let _ := Fintype.ofFinite {a : S // ∃ i : ι, f i = a}
  rw [hidem.iprod_eq_of_min_fiberMult_eq f _ (min_fiberMult_one_range_map id f), iprod_fintype,
    map_prod, isInfNIdempotent_one_latticeSemiring.iprod_eq_of_min_fiberMult_eq (h ∘ f) _
      (min_fiberMult_one_range_map h f), iprod_fintype]; rfl

private noncomputable def ringHomToInfinitaryHom {S : Type s} [Finite S] [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (h : S →+* BoolSemiring) : InfinitaryHom S BoolSemiring :=
  InfinitaryHom.ofMap h (ringHomToInfinitaryHom_sum hidem h)
    (ringHomToInfinitaryHom_prod hidem h)

private lemma ringHomToInfinitaryHom_apply {S : Type s} [Finite S] [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (h : S →+* BoolSemiring) (x : S) :
    ringHomToInfinitaryHom hidem h x = h x :=
  InfinitaryHom.ofMap_apply h (ringHomToInfinitaryHom_sum hidem h)
    (ringHomToInfinitaryHom_prod hidem h) x

private lemma hgWin_iff_rankEquiv_of_finite [Finite (Σ k, L.Relations k)] [Finite S]
    [InfinitarySemiring S] (hidem : IsInfNIdempotent S 1) {H : Set (S →+* BoolSemiring)}
    (hH : IsSeparatingHomSet H) (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) :
    HGWin (DFunLike.coe '' H) m πA a πB b ↔ Interp.RankEquiv m πA a πB b := by
  let Hinf : Set (InfinitaryHom S BoolSemiring) := ringHomToInfinitaryHom hidem '' H
  have hcoe (h : S →+* BoolSemiring) : (ringHomToInfinitaryHom hidem h : S → BoolSemiring) = h :=
    funext (ringHomToInfinitaryHom_apply hidem h)
  have hHinf : IsSeparatingInfHomSet Hinf := by
    rw [isSeparatingInfHomSet_iff]; rw [isSeparatingHomSet_iff] at hH
    intro x y hxy; obtain ⟨h, hh, hne⟩ := hH x y hxy
    exact ⟨ringHomToInfinitaryHom hidem h, ⟨h, hh, rfl⟩, by simpa [hcoe h] using hne⟩
  have himg : (DFunLike.coe '' Hinf : Set (S → BoolSemiring)) = DFunLike.coe '' H := by
    ext f; simp only [Set.mem_image, Hinf]
    exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hf⟩ ↦ ⟨h, hh, by rwa [← hcoe h]⟩,
      fun ⟨h, hh, hf⟩ ↦ ⟨ringHomToInfinitaryHom hidem h, ⟨h, hh, rfl⟩, by rwa [hcoe h]⟩⟩
  rw [← himg]; exact hgWin_iff_rankEquiv hHinf m πA a πB b

/-- Infinitary equivalence `HG_m^f ↔ ≡_m` for arbitrary universes over a finite `1`-idempotent
infinitary lattice semiring. -/
theorem hgfWin_iff_rankEquiv [Finite (Σ k, L.Relations k)] [Finite S] [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (hlat : IsLatticeSemiring S) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    HGFWin m πA a πB b ↔ Interp.RankEquiv m πA a πB b :=
  (hgfWin_iff_hgWin hlat m πA a πB b).trans
    (hgWin_iff_rankEquiv_of_finite hidem (isSeparatingHomSet_idc hlat) m πA a πB b)

/-- Infinitary equivalence `HG_m^∞ ↔ ≡_m` for arbitrary universes over a finite `1`-idempotent
infinitary lattice semiring. -/
theorem hgiWin_iff_rankEquiv [Finite (Σ k, L.Relations k)] [Finite S] [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (hlat : IsLatticeSemiring S) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    HGIWin m πA a πB b ↔ Interp.RankEquiv m πA a πB b :=
  (hgiWin_iff_hgWin hlat m πA a πB b).trans
    (hgWin_iff_rankEquiv_of_finite hidem (prop_sepHomInfLat hlat) m πA a πB b)

end Core

/-! #### Verified Infinite-Universe Erratum for `HG_m^∞` (`BrinkeGraedelMrkonjic.tex` L1737–1744) -/

section InfiniteUniverseErratum

/-- Closed unit interval `[0, 1] ⊆ ℝ` wrapped as a dedicated type so `MinMaxSemiring` acquires
`InfinitarySemiring` without orphan global instances on `Set.Icc`. -/
@[ext] structure IccUnitInterval where
  /-- Underlying point in `Set.Icc (0 : ℝ) 1`. -/
  val : Set.Icc (0 : ℝ) 1

namespace IccUnitInterval

instance instNontrivial : Nontrivial IccUnitInterval :=
  ⟨⟨⟨⟨0, le_rfl, zero_le_one⟩⟩, ⟨⟨1, zero_le_one, le_rfl⟩⟩,
    fun h ↦ zero_ne_one (congrArg (fun x : IccUnitInterval ↦ x.val.1) h)⟩⟩

noncomputable instance instCompleteLinearOrder : CompleteLinearOrder IccUnitInterval :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let lo : LinearOrder IccUnitInterval :=
    LinearOrder.lift' IccUnitInterval.val fun _ _ ↦ IccUnitInterval.ext
  let cl : CompleteLattice IccUnitInterval :=
    { __ := lo.toLattice
      top := ⟨⟨1, zero_le_one, le_rfl⟩⟩, bot := ⟨⟨0, le_rfl, zero_le_one⟩⟩
      le_top a := a.val.2.2, bot_le a := a.val.2.1
      sSup S := ⟨sSup (IccUnitInterval.val '' S)⟩
      sInf S := ⟨sInf (IccUnitInterval.val '' S)⟩
      isLUB_sSup S := let h := isLUB_sSup (IccUnitInterval.val '' S)
        ⟨fun _ hx ↦ h.1 ⟨_, hx, rfl⟩, fun _ hx ↦ h.2 fun _ ⟨_, hy, e⟩ ↦ e ▸ hx hy⟩
      isGLB_sInf S := let h := isGLB_sInf (IccUnitInterval.val '' S)
        ⟨fun _ hx ↦ h.1 ⟨_, hx, rfl⟩, fun _ hx ↦ h.2 fun _ ⟨_, hy, e⟩ ↦ e ▸ hx hy⟩ }
  let _ := lo; let _ := cl.toBoundedOrder
  { cl, lo, LinearOrder.toBiheytingAlgebra IccUnitInterval with }

end IccUnitInterval

private lemma iccUnitInterval_val_iSup {ι : Type*} [Nonempty ι] (f : ι → IccUnitInterval) :
    (⨆ i, f i).val.1 = ⨆ i, (f i).val.1 := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  have h : (⨆ i, f i).val = ⨆ i, (f i).val := by
    change sSup (IccUnitInterval.val '' Set.range f) = sSup (Set.range fun i ↦ (f i).val)
    rw [← Set.range_comp]; rfl
  rw [h]; exact Set.Icc.coe_iSup zero_le_one

private lemma iccUnitInterval_val_iInf {ι : Type*} [Nonempty ι] (f : ι → IccUnitInterval) :
    (⨅ i, f i).val.1 = ⨅ i, (f i).val.1 := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  have h : (⨅ i, f i).val = ⨅ i, (f i).val := by
    change sInf (IccUnitInterval.val '' Set.range f) = sInf (Set.range fun i ↦ (f i).val)
    rw [← Set.range_comp]; rfl
  rw [h]; exact Set.Icc.coe_iInf zero_le_one

/-- First `[0, 1]`-interpretation over `ℕ` (`R n = 1/2 + 1/(n+2)`, `¬R n = 0`) witnessing the
infinite-universe counterexample to Theorem L1737. -/
noncomputable def infLatCounterA : Interp monadicLang ℕ (MinMaxSemiring IccUnitInterval) where
  val l := match l.arity, l.rel, l.args with
    | 1, (), args => if l.pos then ⟨⟨⟨1 / 2 + 1 / ((args 0 : ℝ) + 2), by positivity, by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
          (by linarith : (2 : ℝ) ≤ args 0 + 2)
        linarith⟩⟩⟩ else 0

/-- Second `[0, 1]`-interpretation over `Option ℕ` (`R (some n) = 1/2 + 1/(n+2)`,
`R none = 1/2`, `¬R _ = 0`) witnessing the infinite-universe counterexample to Theorem L1737. -/
noncomputable def infLatCounterB :
    Interp monadicLang (Option ℕ) (MinMaxSemiring IccUnitInterval) where
  val l := match l.arity, l.rel, l.args with
    | 1, (), args => if l.pos then match args 0 with
        | none => ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩⟩⟩
        | some n => ⟨⟨⟨1 / 2 + 1 / ((n : ℝ) + 2), by positivity, by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
              (by linarith : (2 : ℝ) ≤ n + 2)
            linarith⟩⟩⟩
      else 0

@[simp] theorem infLatCounterA_false (args : Fin 1 → ℕ) :
    infLatCounterA ⟨1, (), false, args⟩ = 0 := by rfl

theorem infLatCounterA_true_val (args : Fin 1 → ℕ) :
    (infLatCounterA ⟨1, (), true, args⟩).val.val.1 = 1 / 2 + 1 / ((args 0 : ℝ) + 2) := by rfl

@[simp] theorem infLatCounterB_false (args : Fin 1 → Option ℕ) :
    infLatCounterB ⟨1, (), false, args⟩ = 0 := by rfl

theorem infLatCounterB_true_val (args : Fin 1 → Option ℕ) :
    (infLatCounterB ⟨1, (), true, args⟩).val.val.1 = match args 0 with
      | none => 1 / 2 | some n => 1 / 2 + 1 / ((n : ℝ) + 2) := by
  dsimp [infLatCounterB]; cases h0 : args 0 <;> simp [h0]

/-- `infLatCounterA` is model-defining. -/
theorem isModelDefining_infLatCounterA : infLatCounterA.IsModelDefining := by
  refine Interp.isModelDefining_iff.mpr fun ⟨arity, r, p, args⟩ ↦ ?_
  match arity, r with
  | 1, () =>
    have hneg : (⟨1, (), p, args⟩ : InstLiteral monadicLang ℕ).neg = ⟨1, (), !p, args⟩ := rfl
    have hpos : infLatCounterA ⟨1, (), true, args⟩ ≠ 0 := fun h ↦ by
      have hv := congrArg (fun x : MinMaxSemiring IccUnitInterval ↦ x.val.val.1) h
      rw [infLatCounterA_true_val] at hv
      have : 0 < (1 : ℝ) / ((args 0 : ℝ) + 2) := by positivity
      change _ = (0 : ℝ) at hv; linarith
    rw [hneg]; cases p <;> simp [hpos]

/-- `infLatCounterB` is model-defining. -/
theorem isModelDefining_infLatCounterB : infLatCounterB.IsModelDefining := by
  refine Interp.isModelDefining_iff.mpr fun ⟨arity, r, p, args⟩ ↦ ?_
  match arity, r with
  | 1, () =>
    have hneg : (⟨1, (), p, args⟩ : InstLiteral monadicLang (Option ℕ)).neg =
        ⟨1, (), !p, args⟩ := rfl
    have hpos : infLatCounterB ⟨1, (), true, args⟩ ≠ 0 := fun h ↦ by
      have hv := congrArg (fun z : MinMaxSemiring IccUnitInterval ↦ z.val.val.1) h
      rw [infLatCounterB_true_val] at hv; change _ = (0 : ℝ) at hv
      cases h0 : args 0 with
      | none => rw [h0] at hv; norm_num at hv
      | some n =>
        rw [h0] at hv; exact absurd hv (by positivity : (0 : ℝ) < 1 / 2 + 1 / ((n : ℝ) + 2)).ne'
    rw [hneg]; cases p <;> simp [hpos]

private def approxBijection (K : ℕ) : ℕ ≃ Option ℕ where
  toFun n := if n < K then some n else if n = K then none else some (n - 1)
  invFun | none => K | some m => if m < K then m else m + 1
  left_inv n := by
    dsimp only; by_cases h1 : n < K
    · simp [h1]
    · by_cases h2 : n = K
      · simp [h2]
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
  right_inv x := by
    cases x with
    | none => simp
    | some m =>
      dsimp only; by_cases hm : m < K
      · simp [hm]
      · simp only [hm, ↓reduceIte]; split_ifs <;> first | omega | rfl

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  have ha := abs_le.mp (le_max_left |a - c| |b - d|)
  have hb := abs_le.mp (le_max_right |a - c| |b - d|)
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, abs_le] <;> constructor <;> linarith

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  have ha := abs_le.mp (le_max_left |a - c| |b - d|)
  have hb := abs_le.mp (le_max_right |a - c| |b - d|)
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2, abs_le] <;> constructor <;> linarith

private lemma abs_iSup_sub_iSup_le {ι : Type*} [Nonempty ι] (f g : ι → IccUnitInterval)
    {ε : ℝ} (hfg : ∀ i, |(f i).val.1 - (g i).val.1| ≤ ε) :
    |(⨆ i, (f i).val.1) - (⨆ i, (g i).val.1)| ≤ ε := by
  have bF : BddAbove (Set.range fun i ↦ (f i).val.1) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (f i).val.2.2⟩
  have bG : BddAbove (Set.range fun i ↦ (g i).val.1) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (g i).val.2.2⟩
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (ciSup_le fun i ↦ by linarith [(abs_le.mp (hfg i)).2, le_ciSup bG i]),
     sub_le_iff_le_add.mpr (ciSup_le fun i ↦ by linarith [(abs_le.mp (hfg i)).1, le_ciSup bF i])⟩

private lemma abs_iInf_sub_iInf_le {ι : Type*} [Nonempty ι] (f g : ι → IccUnitInterval)
    {ε : ℝ} (hfg : ∀ i, |(f i).val.1 - (g i).val.1| ≤ ε) :
    |(⨅ i, (f i).val.1) - (⨅ i, (g i).val.1)| ≤ ε := by
  have bF : BddBelow (Set.range fun i ↦ (f i).val.1) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact (f i).val.2.1⟩
  have bG : BddBelow (Set.range fun i ↦ (g i).val.1) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact (g i).val.2.1⟩
  have h1 : (⨅ i, (f i).val.1) - ε ≤ ⨅ i, (g i).val.1 :=
    le_ciInf fun i ↦ by linarith [(abs_le.mp (hfg i)).2, ciInf_le bF i]
  have h2 : (⨅ i, (g i).val.1) - ε ≤ ⨅ i, (f i).val.1 :=
    le_ciInf fun i ↦ by linarith [(abs_le.mp (hfg i)).1, ciInf_le bG i]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma infLatCounter_lit_approx_bound (K : ℕ) (a : Fin 1 → ℕ) :
    |(infLatCounterA ⟨1, (), true, a⟩).val.val.1 -
      (infLatCounterB ⟨1, (), true, approxBijection K ∘ a⟩).val.val.1| ≤ 1 / ((K : ℝ) + 2) := by
  rw [infLatCounterA_true_val, infLatCounterB_true_val]
  dsimp only [Function.comp_def, approxBijection, Equiv.coe_fn_mk]
  generalize a 0 = n
  split_ifs with h1 h2
  · rw [sub_self, abs_zero]; positivity
  · subst h2
    have hv : (1 / 2 + 1 / ((n : ℝ) + 2)) - 1 / 2 = 1 / ((n : ℝ) + 2) := by ring
    rw [hv, abs_of_nonneg (by positivity)]
  · have hgt : K + 1 ≤ n := by omega
    have h1n : 1 ≤ n := by omega
    have hn1 : (((n - 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 1 := by rw [Nat.cast_sub h1n]; push_cast; ring
    have hv : (1 / 2 + 1 / ((n : ℝ) + 2)) - (1 / 2 + 1 / (((n - 1 : ℕ) : ℝ) + 2)) =
        1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1) := by rw [hn1]; ring
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hv, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : K + 2 ≤ n + 1))
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) from by positivity]

private lemma infLatCounter_eval_approx (K : ℕ) :
    ∀ {m : ℕ} (φ : NNFFormula monadicLang m) (a : Fin m → ℕ),
      |(infLatCounterA.eval φ a).val.val.1 -
        (infLatCounterB.eval φ (approxBijection K ∘ a)).val.val.1| ≤ 1 / ((K : ℝ) + 2)
  | _, .verum, _ | _, .falsum, _ => by
    simp only [Interp.eval_verum, Interp.eval_falsum, sub_self, abs_zero]; positivity
  | _, .eq i j, a => by
    classical by_cases h : a i = a j <;>
      simp only [Interp.eval_eq, Function.comp_apply, (approxBijection K).injective.eq_iff,
        h, ↓reduceIte, sub_self, abs_zero] <;> positivity
  | _, .ne i j, a => by
    classical by_cases h : a i = a j <;>
      simp only [Interp.eval_ne, Function.comp_apply, Ne, (approxBijection K).injective.eq_iff,
        h, sub_self, abs_zero] <;> positivity
  | _, .lit ⟨1, (), p, args⟩, a => by
    rw [Interp.eval_lit, Interp.eval_lit]
    change |(infLatCounterA ⟨1, (), p, a ∘ args⟩).val.val.1 -
      (infLatCounterB ⟨1, (), p, approxBijection K ∘ a ∘ args⟩).val.val.1| ≤ _
    cases p
    · simp only [infLatCounterA_false, infLatCounterB_false, sub_self, abs_zero]; positivity
    · exact infLatCounter_lit_approx_bound K (a ∘ args)
  | _, .disj φ ψ, a => by
    simp only [Interp.eval_disj, LatticeSemiring.add_val]
    have hm : Monotone (fun z : IccUnitInterval ↦ z.val.1) := fun _ _ h ↦ h
    change |((infLatCounterA.eval φ a).val ⊔ (infLatCounterA.eval ψ a).val).val.1 -
        ((infLatCounterB.eval φ (approxBijection K ∘ a)).val ⊔
          (infLatCounterB.eval ψ (approxBijection K ∘ a)).val).val.1| ≤ _
    rw [hm.map_max, hm.map_max]
    exact (abs_max_sub_max_le _ _ _ _).trans (max_le
      (infLatCounter_eval_approx K φ a) (infLatCounter_eval_approx K ψ a))
  | _, .conj φ ψ, a => by
    simp only [Interp.eval_conj, LatticeSemiring.mul_val]
    have hm : Monotone (fun z : IccUnitInterval ↦ z.val.1) := fun _ _ h ↦ h
    change |((infLatCounterA.eval φ a).val ⊓ (infLatCounterA.eval ψ a).val).val.1 -
        ((infLatCounterB.eval φ (approxBijection K ∘ a)).val ⊓
          (infLatCounterB.eval ψ (approxBijection K ∘ a)).val).val.1| ≤ _
    rw [hm.map_min, hm.map_min]
    exact (abs_min_sub_min_le _ _ _ _).trans (max_le
      (infLatCounter_eval_approx K φ a) (infLatCounter_eval_approx K ψ a))
  | _, .ex φ, a => by
    simp only [Interp.eval_ex]; rw [← isum_comp_equiv (approxBijection K)]
    simp only [isum_latticeSemiring, iccUnitInterval_val_iSup]
    refine abs_iSup_sub_iSup_le (fun x ↦ (infLatCounterA.eval φ (Fin.snoc a x)).val)
      (fun x ↦ (infLatCounterB.eval φ
        (Fin.snoc (approxBijection K ∘ a) (approxBijection K x))).val) fun x ↦ ?_
    rw [show Fin.snoc (approxBijection K ∘ a) (approxBijection K x) =
      approxBijection K ∘ Fin.snoc a x by ext i; cases i using Fin.lastCases <;> simp]
    exact infLatCounter_eval_approx K φ (Fin.snoc a x)
  | _, .all φ, a => by
    simp only [Interp.eval_all]; rw [← iprod_comp_equiv (approxBijection K)]
    simp only [iprod_latticeSemiring, iccUnitInterval_val_iInf]
    refine abs_iInf_sub_iInf_le (fun x ↦ (infLatCounterA.eval φ (Fin.snoc a x)).val)
      (fun x ↦ (infLatCounterB.eval φ
        (Fin.snoc (approxBijection K ∘ a) (approxBijection K x))).val) fun x ↦ ?_
    rw [show Fin.snoc (approxBijection K ∘ a) (approxBijection K x) =
      approxBijection K ∘ Fin.snoc a x by ext i; cases i using Fin.lastCases <;> simp]
    exact infLatCounter_eval_approx K φ (Fin.snoc a x)

/-- Verified infinite-universe erratum (part 1): `infLatCounterA` and `infLatCounterB` are
elementarily equivalent (`π_A ≡ π_B`), hence `m`-equivalent for all `m`. -/
theorem infLatCounter_elemEquiv :
    Interp.ElemEquiv infLatCounterA Fin.elim0 infLatCounterB Fin.elim0 := by
  rw [Interp.elemEquiv_def]; intro φ
  have hcomp (K : ℕ) : (approxBijection K ∘ (Fin.elim0 : Fin 0 → ℕ)) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have hbound (K : ℕ) : |(infLatCounterA.eval φ Fin.elim0).val.val.1 -
      (infLatCounterB.eval φ Fin.elim0).val.val.1| ≤ 1 / ((K : ℝ) + 2) := by
    simpa [hcomp K] using infLatCounter_eval_approx K φ Fin.elim0
  have hreal : (infLatCounterA.eval φ Fin.elim0).val.val.1 =
      (infLatCounterB.eval φ Fin.elim0).val.val.1 := by
    by_contra hne
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (abs_sub_pos.mpr hne)
    have hK2 : 1 / ((K : ℝ) + 2) < 1 / ((K : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [hbound K]
  exact LatticeSemiring.ext (IccUnitInterval.ext (Subtype.ext hreal))

/-- Verified infinite-universe erratum (part 2): `infLatCounterA` and `infLatCounterB` are
`m`-equivalent for every `m`. -/
theorem infLatCounter_rankEquiv (m : ℕ) :
    Interp.RankEquiv m infLatCounterA Fin.elim0 infLatCounterB Fin.elim0 :=
  Interp.elemEquiv_iff_forall_rankEquiv.mp infLatCounter_elemEquiv m

/-- Verified infinite-universe erratum (part 3): Spoiler wins `HG_1^∞(infLatCounterA,
infLatCounterB)` via the prime ideal `P = {x ∈ [0, 1] | x ≤ 1/2}` by picking `none : Option ℕ`,
demonstrating that Theorem L1737 requires finite universes (or infinitary homomorphisms). -/
theorem not_hgiWin_one_infLatCounter :
    ¬ HGIWin 1 infLatCounterA Fin.elim0 infLatCounterB Fin.elim0 := by
  intro hwin
  let P : Set (MinMaxSemiring IccUnitInterval) := {x | x.val.val.1 ≤ 1 / 2}
  have hm : Monotone (fun z : IccUnitInterval ↦ z.val.1) := fun _ _ h ↦ h
  have hP : IsPrimeIdeal (MinMaxSemiring IccUnitInterval) P := by
    refine ⟨⟨0, show (0 : ℝ) ≤ 1 / 2 by norm_num⟩, fun huniv ↦ ?_,
      fun s t hs ht ↦ ?_, fun s t hs ↦ ?_, fun s t hst ↦ ?_⟩
    · have h1 : (1 : MinMaxSemiring IccUnitInterval) ∈ P := huniv ▸ Set.mem_univ _
      change (1 : ℝ) ≤ 1 / 2 at h1; norm_num at h1
    · change (max s.val t.val).val.1 ≤ 1 / 2; rw [hm.map_max]; exact max_le hs ht
    · change (min s.val t.val).val.1 ≤ 1 / 2; rw [hm.map_min]; exact le_trans (min_le_left _ _) hs
    · change (min s.val t.val).val.1 ≤ 1 / 2 at hst; rw [hm.map_min] at hst
      exact min_le_iff.mp hst
  obtain ⟨x, hx⟩ := (hwin P hP).1.2.2 none
  have hlit := (hgiOneSidedWin_zero P _ _ _ _).mp hx |>.2 ⟨1, (), true, fun _ ↦ 0⟩
  have hB : infLatCounterB ((⟨1, (), true, fun _ ↦ 0⟩ : InstLiteral monadicLang (Fin 1)).map
      (Fin.snoc Fin.elim0 none)) ∈ P := by
    change (infLatCounterB ⟨1, (), true, Fin.snoc Fin.elim0 none ∘ fun _ ↦ 0⟩).val.val.1 ≤ 1 / 2
    rw [infLatCounterB_true_val, Function.comp_apply, show (0 : Fin 1) = Fin.last 0 from rfl,
      Fin.snoc_last]
  have hA := hlit hB
  change (infLatCounterA ⟨1, (), true, Fin.snoc Fin.elim0 x ∘ fun _ ↦ 0⟩).val.val.1 ≤ 1 / 2 at hA
  rw [infLatCounterA_true_val] at hA
  simp only [Function.comp_def, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] at hA
  have : (0 : ℝ) < 1 / ((x : ℝ) + 2) := by positivity
  linarith

end InfiniteUniverseErratum

end HGIGame

/-! ### Example L1746: Inexpressibility of the majority property on `S_4` -/

section MajorityExample

/-- First `MinMaxSemiring (Fin 4)`-interpretation `π_A` over `Fin 3` (`false` = `Q`, `true` = `R`)
with `Q > R` on a strict majority (`2` of `3`) of elements (`BrinkeGraedelMrkonjic.tex`
L1760–1765). -/
def majInterpA : Interp pairUnaryLang (Fin 3) (MinMaxSemiring (Fin 4)) where
  val l := match l.arity, l.rel, l.args with
    | 1, false, args => if l.pos then ⟨![1, 2, 3] (args 0)⟩ else 0
    | 1, true, args => if l.pos then ⟨![3, 1, 2] (args 0)⟩ else 0

/-- Second `MinMaxSemiring (Fin 4)`-interpretation `π_B` over `Fin 3` (`false` = `Q`, `true` = `R`)
with `Q > R` on a minority (`1` of `3`) of elements (`BrinkeGraedelMrkonjic.tex` L1767–1772). -/
def majInterpB : Interp pairUnaryLang (Fin 3) (MinMaxSemiring (Fin 4)) where
  val l := match l.arity, l.rel, l.args with
    | 1, false, args => if l.pos then ⟨![3, 1, 2] (args 0)⟩ else 0
    | 1, true, args => if l.pos then ⟨![1, 2, 3] (args 0)⟩ else 0

/-- `majInterpA` is model-defining. -/
theorem isModelDefining_majInterpA : majInterpA.IsModelDefining := by
  refine Interp.isModelDefining_iff.mpr fun ⟨arity, r, p, args⟩ ↦ ?_
  match arity, r with
  | 1, r =>
    rw [show args = fun _ ↦ args 0 from funext fun i ↦ congrArg args (Fin.eq_zero i)]
    have hneg : (⟨1, r, p, fun _ ↦ args 0⟩ : InstLiteral pairUnaryLang (Fin 3)).neg =
        ⟨1, r, !p, fun _ ↦ args 0⟩ := rfl
    rw [hneg]; generalize args 0 = x
    cases r <;> fin_cases x <;> fin_cases p <;> dsimp only [majInterpA] <;> decide

/-- `majInterpB` is model-defining. -/
theorem isModelDefining_majInterpB : majInterpB.IsModelDefining := by
  refine Interp.isModelDefining_iff.mpr fun ⟨arity, r, p, args⟩ ↦ ?_
  match arity, r with
  | 1, r =>
    rw [show args = fun _ ↦ args 0 from funext fun i ↦ congrArg args (Fin.eq_zero i)]
    have hneg : (⟨1, r, p, fun _ ↦ args 0⟩ : InstLiteral pairUnaryLang (Fin 3)).neg =
        ⟨1, r, !p, fun _ ↦ args 0⟩ := rfl
    rw [hneg]; generalize args 0 = x
    cases r <;> fin_cases x <;> fin_cases p <;> dsimp only [majInterpB] <;> decide

/-- `majInterpA` satisfies `Q e > R e` on `2` elements (`2 * 2 > 3`), while `majInterpB` satisfies
it on only `1` element (`2 * 1 ≤ 3`). -/
theorem majInterp_majority_witness :
    (Finset.univ.filter fun e : Fin 3 ↦
      majInterpA ⟨1, true, true, fun _ ↦ e⟩ < majInterpA ⟨1, false, true, fun _ ↦ e⟩).card = 2 ∧
    (Finset.univ.filter fun e : Fin 3 ↦
      majInterpB ⟨1, true, true, fun _ ↦ e⟩ < majInterpB ⟨1, false, true, fun _ ↦ e⟩).card = 1 :=
  ⟨by decide, by decide⟩

private def ltIdealFin4 (i : Fin 4) : Set (MinMaxSemiring (Fin 4)) := {x | x.val < i}

private lemma isPrimeIdeal_ltIdealFin4 (i : Fin 4) (hi0 : i ≠ 0) :
    IsPrimeIdeal (MinMaxSemiring (Fin 4)) (ltIdealFin4 i) := by
  refine ⟨⟨0, Fin.pos_of_ne_zero hi0⟩, fun huniv ↦ ?_, fun s t hs ht ↦ ?_,
    fun s t hs ↦ ?_, fun s t hst ↦ ?_⟩
  · have htop : (1 : MinMaxSemiring (Fin 4)) ∈ ltIdealFin4 i := huniv ▸ Set.mem_univ _
    have : (3 : Fin 4) < i := htop; omega
  · change max s.val t.val < i; exact max_lt hs ht
  · change min s.val t.val < i; exact lt_of_le_of_lt (min_le_left s.val t.val) hs
  · change min s.val t.val < i at hst; exact inf_lt_iff.mp hst

private lemma eq_ltIdealFin4_of_isPrimeIdeal (P : Set (MinMaxSemiring (Fin 4)))
    (hP : IsPrimeIdeal (MinMaxSemiring (Fin 4)) P) :
    P = ltIdealFin4 1 ∨ P = ltIdealFin4 2 ∨ P = ltIdealFin4 3 := by
  have h0 : (⟨0⟩ : MinMaxSemiring (Fin 4)) ∈ P := zero_mem_of_isPrimeIdeal hP
  have h3 : (⟨3⟩ : MinMaxSemiring (Fin 4)) ∉ P := one_notMem_of_isPrimeIdeal hP
  by_cases h1 : (⟨1⟩ : MinMaxSemiring (Fin 4)) ∈ P
  · by_cases h2 : (⟨2⟩ : MinMaxSemiring (Fin 4)) ∈ P
    · right; right; ext x; rcases x with ⟨k⟩; fin_cases k <;> simp [ltIdealFin4, h0, h1, h2, h3]
    · right; left; ext x; rcases x with ⟨k⟩; fin_cases k <;> simp [ltIdealFin4, h0, h1, h2, h3]
  · left
    have h2 : (⟨2⟩ : MinMaxSemiring (Fin 4)) ∉ P := fun hm ↦
      h1 (show (⟨2⟩ : MinMaxSemiring (Fin 4)) * ⟨1⟩ = ⟨1⟩ by decide ▸ hP.2.2.2.1 ⟨2⟩ ⟨1⟩ hm)
    ext x; rcases x with ⟨k⟩; fin_cases k <;> simp [ltIdealFin4, h0, h1, h2, h3]

private lemma primeIdealHom_ltIdealFin4 (i : Fin 4) (hi0 : i ≠ 0) (x : MinMaxSemiring (Fin 4)) :
    primeIdealHom isLatticeSemiring_latticeSemiring (ltIdealFin4 i)
      (isPrimeIdeal_ltIdealFin4 i hi0) x = if i ≤ x.val then 1 else 0 := by
  classical
  rw [primeIdealHom_apply]
  by_cases hx : i ≤ x.val
  · simp [ltIdealFin4, hx, not_lt.mpr hx]
  · simp [ltIdealFin4, hx, lt_of_not_ge hx]

private lemma interp_iso_oneSidedEFWin {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} [Preorder S] {πA : Interp L A S} {πB : Interp L B S} (σ : Interp.Iso πA πB) :
    ∀ (m k : ℕ) (a : Fin k → A), OneSidedEFWin m πA a πB (σ.equiv ∘ a)
  | 0, _, a => (oneSidedEFWin_zero _ _ _ _).mpr <|
      Interp.localLE_iff.mpr ⟨fun i j ↦ σ.equiv.injective.eq_iff.symm, fun l ↦ by
        simpa [InstLiteral.map_comp, Function.comp_def] using (σ.map_lit' (l.map a)).le⟩
  | m + 1, _, a => (oneSidedEFWin_succ _ _ _ _ _).mpr
      ⟨Interp.localLE_iff.mpr ⟨fun i j ↦ σ.equiv.injective.eq_iff.symm, fun l ↦ by
          simpa [InstLiteral.map_comp, Function.comp_def] using (σ.map_lit' (l.map a)).le⟩,
        fun x ↦ ⟨σ.equiv x, by
          have h : σ.equiv ∘ Fin.snoc a x = Fin.snoc (σ.equiv ∘ a) (σ.equiv x) := by
            ext i; cases i using Fin.lastCases <;> simp
          simpa [h] using interp_iso_oneSidedEFWin σ m _ (Fin.snoc a x)⟩,
        fun y ↦ ⟨σ.equiv.symm y, by
          have h : σ.equiv ∘ Fin.snoc a (σ.equiv.symm y) = Fin.snoc (σ.equiv ∘ a) y := by
            ext i; cases i using Fin.lastCases <;> simp
          simpa [h] using interp_iso_oneSidedEFWin σ m _ (Fin.snoc a (σ.equiv.symm y))⟩⟩

private def interpIsoSymm {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {πA : Interp L A S} {πB : Interp L B S} (σ : Interp.Iso πA πB) : Interp.Iso πB πA where
  equiv := σ.equiv.symm
  map_lit' l := by
    have h := (σ.map_lit' (l.map σ.equiv.symm)).symm
    have hl : (l.map σ.equiv.symm).map σ.equiv = l := by
      rw [InstLiteral.map_comp,
        show (σ.equiv ∘ σ.equiv.symm : B → B) = id from funext σ.equiv.apply_symm_apply,
        InstLiteral.map_id]
    rwa [hl] at h

private noncomputable def majHomIso (i : Fin 4) (hi0 : i ≠ 0) (e : Fin 3 ≃ Fin 3)
    (he : ∀ (r : Bool) (x : Fin 3),
      (if i ≤ (majInterpA ⟨1, r, true, fun _ ↦ x⟩).val then (1 : BoolSemiring) else 0) =
      if i ≤ (majInterpB ⟨1, r, true, fun _ ↦ e x⟩).val then 1 else 0) :
    Interp.Iso
      (majInterpA.mapVal (primeIdealHom isLatticeSemiring_latticeSemiring (ltIdealFin4 i)
        (isPrimeIdeal_ltIdealFin4 i hi0)))
      (majInterpB.mapVal (primeIdealHom isLatticeSemiring_latticeSemiring (ltIdealFin4 i)
        (isPrimeIdeal_ltIdealFin4 i hi0))) where
  equiv := e
  map_lit' l := by
    rcases l with ⟨arity, r, p, args⟩
    match arity with
    | 1 =>
      rw [show args = fun _ ↦ args 0 from funext fun j ↦ congrArg args (Fin.eq_zero j)]
      simp only [Interp.mapVal_apply]
      rw [primeIdealHom_ltIdealFin4 i hi0, primeIdealHom_ltIdealFin4 i hi0]
      cases p
      · have hmap :
            (⟨1, r, false, fun _ ↦ args 0⟩ : InstLiteral pairUnaryLang (Fin 3)).map e =
              ⟨1, r, false, fun _ ↦ e (args 0)⟩ := rfl
        rw [hmap]
        cases r <;> rfl
      · exact he r (args 0)

/-- Example L1746: Duplicator wins `HG_m^∞(majInterpA, majInterpB)` for all `m` via threshold
isomorphisms (`id`, `swap 0 1`, `swap 0 2`) on the three prime ideals `{0}`, `{0,1}`, `{0,1,2}`. -/
theorem hgiWin_majInterp (m : ℕ) : HGIWin m majInterpA Fin.elim0 majInterpB Fin.elim0 := by
  rw [hgiWin_iff_hgWin isLatticeSemiring_latticeSemiring, hgWin_iff]
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  have hwin_of (i : Fin 4) (hi0 : i ≠ 0) (e : Fin 3 ≃ Fin 3)
      (he : ∀ (r : Bool) (x : Fin 3),
        (if i ≤ (majInterpA ⟨1, r, true, fun _ ↦ x⟩).val then (1 : BoolSemiring) else 0) =
        if i ≤ (majInterpB ⟨1, r, true, fun _ ↦ e x⟩).val then 1 else 0) := by
    let σ := majHomIso i hi0 e he
    have hc (f : Fin 3 ≃ Fin 3) : f ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 :=
      funext fun x ↦ x.elim0
    have h1 := interp_iso_oneSidedEFWin σ m 0 Fin.elim0
    have h2 := interp_iso_oneSidedEFWin (interpIsoSymm σ) m 0 Fin.elim0
    rw [hc] at h1 h2
    exact And.intro h1 h2
  rcases eq_ltIdealFin4_of_isPrimeIdeal P hP with rfl | rfl | rfl
  · exact hwin_of 1 (by decide) (Equiv.refl _) fun r x ↦ by fin_cases r <;> fin_cases x <;> decide
  · exact hwin_of 2 (by decide) (Equiv.swap 0 1) fun r x ↦ by fin_cases r <;> fin_cases x <;> decide
  · exact hwin_of 3 (by decide) (Equiv.swap 0 2) fun r x ↦ by fin_cases r <;> fin_cases x <;> decide

/-- Example L1746: `majInterpA` and `majInterpB` are elementarily equivalent (`π_A ≡ π_B`),
proving that strict majority of `Q > R` is undefinable in FO over min-max semirings. -/
theorem majInterp_elemEquivFin :
    Interp.ElemEquivFin majInterpA Fin.elim0 majInterpB Fin.elim0 := by
  rw [Interp.elemEquivFin_def]; intro φ
  have h := (hgiWin_iff_rankEquivFin isLatticeSemiring_latticeSemiring φ.qr
    majInterpA Fin.elim0 majInterpB Fin.elim0).mp (hgiWin_majInterp φ.qr)
  exact (Interp.rankEquivFin_def _ _ _ _ _).mp h φ le_rfl

end MajorityExample

end Papers.arxiv_2308_04910
