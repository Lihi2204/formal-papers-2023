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

public import Papers.arxiv_2308_04910.OneSidedGame
public import Papers.arxiv_2308_04910.ProvenanceSemirings
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Homomorphism Games on Finite Lattice Semirings

Formalization of the finite-lattice part of Section 5.2 of Brinke, Grädel, and Mrkonjić
(`arXiv:2308.04910v1`), including: Remark L1615 (`IsLatticeSemiring` from a separating set of
homomorphisms to `BoolSemiring`), `+`-indecomposable elements `idc(S)`, Remark L1626
(`MinMaxSemiring`, `PosBool[X]`), separating homomorphisms `h_s` and `HG_m^f` (`Theorem L1680`),
Remark L1694 (`MinMaxSemiring`), the verified `(ℤ, gcd, lcm)` erratum, and the repaired
divisibility lattice `NatDivLattice`, proved under standard Lean axioms.

## Source correspondence

* Section 5.2 (`BrinkeGraedelMrkonjic.tex` L1615–1698): Remark L1615, `+`-indecomposable
  elements `idc(S)`, Remark L1626, homomorphisms `h_s`, separating property, finite-lattice
  homomorphism game `HG_m^f`, characteristic formulas `χ^{m,s}`, `Theorem L1680`, Remark L1694,
  and the divisibility lattice example.

## Formalization Notes

* `BrinkeGraedelMrkonjic.tex` L1696–1698 claims `(ℤ, gcd, lcm, 0, 1)` (with `0 + 0 = 0`) is a
  lattice semiring, which fails because `0 + (-1) = gcd 0 (-1) = 1 ≠ -1`
  (`int_gcd_lcm_not_semiring`). We formalize the repaired divisibility lattice semiring
  `NatDivLattice` on `ℕ` and prove `idc(NatDivLattice) = ∅`.
* `BrinkeGraedelMrkonjic.tex` L1675 omits `L` in `π_A(ā) + s = π_A(L(ā))`; `charFormulaFinLat`
  uses the intended literal condition `π_A(l(ā)) + s = π_A(l(ā))`.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
universe u v w w' s

/-! ### Separating `BoolSemiring` homomorphisms, `+`-indecomposability, and `HG_m^f` -/

section FiniteLatticeSemirings

/-- Remark L1615: every semiring admitting a separating set of homomorphisms into `BoolSemiring`
is a lattice semiring (`BrinkeGraedelMrkonjic.tex` L1615). -/
theorem isLatticeSemiring_of_isSeparatingHomSet_bool {S : Type s} [Semiring S]
    {H : Set (S →+* BoolSemiring)} (hH : IsSeparatingHomSet H) : IsLatticeSemiring S := by
  have hadd := isAddIdempotent_iff.mp
    (isFullyIdempotent_iff.mp (isFullyIdempotent_latticeSemiring (α := Bool))).1
  have hmul := isMulIdempotent_iff.mp
    (isFullyIdempotent_iff.mp (isFullyIdempotent_latticeSemiring (α := Bool))).2
  have habs := isAbsorptive_iff.mp (isAbsorptive_latticeSemiring (α := Bool))
  rw [isLatticeSemiring_iff, isFullyIdempotent_iff, isAddIdempotent_iff, isMulIdempotent_iff,
    isAbsorptive_iff]
  refine ⟨⟨fun a ↦ hH.eq_of_forall fun h _ ↦ ?_, fun a ↦ hH.eq_of_forall fun h _ ↦ ?_⟩,
    fun a b ↦ hH.eq_of_forall fun h _ ↦ ?_⟩
  · rw [map_add, hadd]
  · rw [map_mul, hmul]
  · rw [map_add, map_mul, habs]

/-- An element `s` of an additive monoid with zero is `+`-indecomposable if `s ≠ 0` and `s`
cannot be written as `r + t` with `r ≠ s` and `t ≠ s` (`BrinkeGraedelMrkonjic.tex` L1622). -/
def IsPlusIndec (S : Type s) [Add S] [Zero S] (s : S) : Prop :=
  s ≠ 0 ∧ ∀ r t : S, r ≠ s → t ≠ s → r + t ≠ s

theorem isPlusIndec_def (S : Type s) [Add S] [Zero S] (s : S) :
    IsPlusIndec S s = (s ≠ 0 ∧ ∀ r t : S, r ≠ s → t ≠ s → r + t ≠ s) := by rfl

@[simp] theorem isPlusIndec_iff {S : Type s} [Add S] [Zero S] {s : S} :
    IsPlusIndec S s ↔ s ≠ 0 ∧ ∀ r t : S, r ≠ s → t ≠ s → r + t ≠ s := by rfl

/-- The set `idc(S)` of non-zero `+`-indecomposable elements of `S`. -/
def idc (S : Type s) [Add S] [Zero S] : Set S := {s | IsPlusIndec S s}

theorem idc_def (S : Type s) [Add S] [Zero S] : idc S = {s | IsPlusIndec S s} := by rfl

@[simp] theorem mem_idc_iff {S : Type s} [Add S] [Zero S] {s : S} :
    s ∈ idc S ↔ IsPlusIndec S s := by rfl

private lemma isAddIdempotent_of_isLatticeSemiring {S : Type s} [Add S] [Mul S]
    (hlat : IsLatticeSemiring S) : IsAddIdempotent S :=
  (isFullyIdempotent_iff.mp (isLatticeSemiring_iff.mp hlat).1).1
private lemma isMulIdempotent_of_isLatticeSemiring {S : Type s} [Add S] [Mul S]
    (hlat : IsLatticeSemiring S) : IsMulIdempotent S :=
  (isFullyIdempotent_iff.mp (isLatticeSemiring_iff.mp hlat).1).2
private lemma isAbsorptive_of_isLatticeSemiring {S : Type s} [Add S] [Mul S]
    (hlat : IsLatticeSemiring S) : IsAbsorptive S := (isLatticeSemiring_iff.mp hlat).2

/-- Semiring homomorphism `h_s : S →+* BoolSemiring` induced by `s ∈ idc(S)`, sending `t` to `1`
iff `t + s = t` (`BrinkeGraedelMrkonjic.tex` L1629–1650). -/
noncomputable def idcHom {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (s : S) (hs : IsPlusIndec S s) : S →+* BoolSemiring where
  toFun t := @ite _ (t + s = t) (Classical.propDecidable _) 1 0
  map_zero' := by
    classical
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ (isPlusIndec_iff.mp hs).1
    rwa [zero_add] at h
  map_one' := by
    classical
    have habs : (1 : S) + s = 1 := by
      simpa using (isAbsorptive_iff.mp (isAbsorptive_of_isLatticeSemiring hlat)) 1 s
    exact ite_eq_left_iff.mpr fun h ↦ absurd habs h
  map_add' r t := by
    classical
    have hmul := isMulIdempotent_iff.mp (isMulIdempotent_of_isLatticeSemiring hlat)
    have habs := isAbsorptive_iff.mp (isAbsorptive_of_isLatticeSemiring hlat)
    have hiff : (r + t) + s = r + t ↔ r + s = r ∨ t + s = t := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hsrt : s * r + s * t = s := by
          rw [← mul_add, ← h, add_comm (r + t) s, mul_add, hmul s]; exact habs s (r + t)
        have hdisj : s * r = s ∨ s * t = s := by
          by_contra hno; push Not at hno
          exact (isPlusIndec_iff.mp hs).2 (s * r) (s * t) hno.1 hno.2 hsrt
        rcases hdisj with hr | ht
        · exact Or.inl (by rw [← hr, mul_comm s r]; exact habs r s)
        · exact Or.inr (by rw [← ht, mul_comm s t]; exact habs t s)
      · rintro (hr | ht)
        · rw [add_right_comm r t s, hr]
        · rw [add_assoc r t s, ht]
    by_cases h2 : r + s = r <;> by_cases h3 : t + s = t <;>
      simp only [hiff, h2, h3, or_true, or_false, ↓reduceIte] <;> decide
  map_mul' r t := by
    classical
    have hmul := isMulIdempotent_iff.mp (isMulIdempotent_of_isLatticeSemiring hlat)
    have habs := isAbsorptive_iff.mp (isAbsorptive_of_isLatticeSemiring hlat)
    have hadd := isAddIdempotent_iff.mp (isAddIdempotent_of_isLatticeSemiring hlat)
    have hiff : r * t + s = r * t ↔ r + s = r ∧ t + s = t := by
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hr, ht⟩ ↦ ?_⟩
      · calc r + s = (r + r * t) + s := by rw [habs r t]
          _ = r + (r * t + s) := add_assoc _ _ _
          _ = r := by rw [h, habs r t]
      · calc t + s = (t + t * r) + s := by rw [habs t r]
          _ = t + (r * t + s) := by rw [add_assoc, mul_comm t r]
          _ = t := by rw [h, mul_comm r t, habs t r]
      · have hprod : s + r * t = r * t := by
          have h1 : s + r * t = ((s + s * t) + s * r) + r * t := by rw [habs s t, habs s r]
          rw [h1, show ((s + s * t) + s * r) + r * t = s * s + s * t + r * s + r * t by
              rw [hmul s]; ac_rfl,
            show s * s + s * t + r * s + r * t = (s + r) * (s + t) by ring,
            add_comm s r, hr, add_comm s t, ht]
        calc r * t + s = s + (s + r * t) := by rw [hprod, add_comm]
          _ = r * t := by rw [← add_assoc, hadd s, hprod]
    by_cases h2 : r + s = r <;> by_cases h3 : t + s = t <;>
      simp only [hiff, h2, h3, and_true, and_false, ↓reduceIte] <;> decide

@[simp] theorem idcHom_apply {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (s : S) (hs : IsPlusIndec S s) (t : S) :
    idcHom hlat s hs t = @ite _ (t + s = t) (Classical.propDecidable _) 1 0 := by rfl

theorem idcHom_eq_one_iff {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (s : S) (hs : IsPlusIndec S s) (t : S) :
    idcHom hlat s hs t = 1 ↔ t + s = t := by classical simp [idcHom_apply]

theorem idcHom_eq_zero_iff {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    (s : S) (hs : IsPlusIndec S s) (t : S) :
    idcHom hlat s hs t = 0 ↔ t + s ≠ t := by classical simp [idcHom_apply]

/-- Set of homomorphisms `H_idc = {h_s | s ∈ idc(S)}`. -/
noncomputable def idcHomSet {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S) :
    Set (S →+* BoolSemiring) :=
  {h | ∃ (s : S) (hs : IsPlusIndec S s), h = idcHom hlat s hs}

theorem idcHomSet_def {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S) :
    idcHomSet hlat = {h | ∃ (s : S) (hs : IsPlusIndec S s), h = idcHom hlat s hs} := by rfl

@[simp] theorem mem_idcHomSet_iff {S : Type s} [CommSemiring S] (hlat : IsLatticeSemiring S)
    {h : S →+* BoolSemiring} :
    h ∈ idcHomSet hlat ↔ ∃ (s : S) (hs : IsPlusIndec S s), h = idcHom hlat s hs := by rfl

private lemma finset_sum_le_of_forall_le {S : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hadd : IsAddIdempotent S) {ι : Type*} (A : Finset ι)
    (f : ι → S) (t : S) (h : ∀ i ∈ A, f i ≤ t) : ∑ i ∈ A, f i ≤ t := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha, le_iff_add_eq_right_of_isAddIdempotent hadd]
    have h1 := (le_iff_add_eq_right_of_isAddIdempotent hadd).mp (h a (Finset.mem_insert_self a B))
    have h2 := (le_iff_add_eq_right_of_isAddIdempotent hadd).mp
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    rw [add_assoc, h2, h1]

private lemma finset_sum_add_sum_subset {S : Type s} [AddCommMonoid S]
    (hadd : IsAddIdempotent S) {A B : Finset S} (hAB : A ⊆ B) :
    (∑ i ∈ B, i) + (∑ i ∈ A, i) = ∑ i ∈ B, i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    have haB : a ∈ B := hAB (Finset.mem_insert_self a C)
    rw [Finset.sum_insert ha, ← Finset.sum_erase_add B (fun i ↦ i) haB, add_assoc,
      ← add_assoc a a (∑ x ∈ C, x), isAddIdempotent_iff.mp hadd a, ← add_assoc,
      Finset.sum_erase_add B (fun i ↦ i) haB]
    exact ih fun i hi ↦ hAB (Finset.mem_insert_of_mem hi)

private lemma mem_idcFilter {S : Type s} [Fintype S] [Add S] [Zero S] (t : S) {s : S} :
    s ∈ @Finset.filter S (fun s ↦ IsPlusIndec S s ∧ s + t = t)
      (Classical.decPred _) Finset.univ ↔ IsPlusIndec S s ∧ s + t = t := by
  rw [@Finset.mem_filter]; simp

/-- Every element `t` of a finite lattice semiring equals the sum of all `s ∈ idc(S)` with
`s + t = t` (`BrinkeGraedelMrkonjic.tex` L1659). -/
theorem sum_idc_eq_self {S : Type s} [Fintype S] [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) (t : S) :
    t = ∑ s ∈ @Finset.filter S (fun s ↦ IsPlusIndec S s ∧ s + t = t)
      (Classical.decPred _) Finset.univ, s := by
  classical
  have hadd := isAddIdempotent_of_isLatticeSemiring hlat
  let filt (x : S) := @Finset.filter S (fun s ↦ IsPlusIndec S s ∧ s + x = x)
    (Classical.decPred _) Finset.univ
  have hmain : ∀ (n : ℕ) (t : S),
      (Finset.univ.filter fun x : S ↦ x ≤ t).card = n → t = ∑ s ∈ filt t, s := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hcard
      by_cases ht0 : t = 0
      · subst ht0
        have hf : filt 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦
          let ⟨hsi, hs0⟩ := (mem_idcFilter 0).mp hs; hsi.1 (by simpa using hs0)
        rw [hf, Finset.sum_empty]
      · by_cases hind : IsPlusIndec S t
        · have htmem : t ∈ filt t := (mem_idcFilter t).mpr ⟨hind, isAddIdempotent_iff.mp hadd t⟩
          have hle : ∑ s ∈ (filt t).erase t, s ≤ t :=
            finset_sum_le_of_forall_le hadd _ _ t fun s hs ↦
              ((mem_idcFilter t).mp (Finset.mem_of_mem_erase hs)).2 ▸ le_self_add
          rw [← Finset.sum_erase_add (filt t) (fun s ↦ s) htmem,
            (le_iff_add_eq_right_of_isAddIdempotent hadd).mp hle]
        · have hnot : ¬ ∀ r u : S, r ≠ t → u ≠ t → r + u ≠ t := fun h ↦ hind ⟨ht0, h⟩
          push Not at hnot; obtain ⟨r, u, hrt, hut, hru⟩ := hnot
          have hlt {x : S} (hxle : x ≤ t) (hxne : x ≠ t) :
              (Finset.univ.filter fun y : S ↦ y ≤ x).card < n := by
            rw [← hcard]
            refine Finset.card_lt_card ⟨fun y hy ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.trans hxle⟩, fun hsub ↦ ?_⟩
            exact hxne (le_antisymm hxle (Finset.mem_filter.mp
              (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩))).2)
          have hr_eq := ih _ (hlt (hru ▸ le_self_add) hrt) r rfl
          have hu_eq := ih _ (hlt (hru ▸ le_add_self) hut) u rfl
          have hrsub : filt r ⊆ filt t := fun s hs ↦ let ⟨hsi, hsr⟩ := (mem_idcFilter r).mp hs
            (mem_idcFilter t).mpr ⟨hsi, by rw [← hru, ← add_assoc, hsr]⟩
          have husub : filt u ⊆ filt t := fun s hs ↦ let ⟨hsi, hsu⟩ := (mem_idcFilter u).mp hs
            (mem_idcFilter t).mpr ⟨hsi, by rw [← hru, add_left_comm, hsu]⟩
          have ht1 : (∑ s ∈ filt t, s) + t = t :=
            (le_iff_add_eq_right_of_isAddIdempotent hadd).mp
              (finset_sum_le_of_forall_le hadd _ _ t fun s hs ↦
                ((mem_idcFilter t).mp hs).2 ▸ le_self_add)
          have ht2 : (∑ s ∈ filt t, s) + t = ∑ s ∈ filt t, s := by
            calc (∑ s ∈ filt t, s) + t
                = (∑ s ∈ filt t, s) + (∑ s ∈ filt r, s + ∑ s ∈ filt u, s) := by
                  rw [← hr_eq, ← hu_eq, hru]
              _ = ∑ s ∈ filt t, s := by
                  rw [← add_assoc, finset_sum_add_sum_subset hadd hrsub,
                    finset_sum_add_sum_subset hadd husub]
          exact ht1.symm.trans ht2
  exact hmain _ t rfl

/-- In any finite lattice semiring, `{h_s | s ∈ idc(S)}` is separating
(`BrinkeGraedelMrkonjic.tex` L1654–1662). -/
theorem isSeparatingHomSet_idc {S : Type s} [Finite S] [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) :
    IsSeparatingHomSet (idcHomSet hlat) := by
  classical
  let _ := Fintype.ofFinite S
  rw [isSeparatingHomSet_iff]; intro r t hrt
  let filt (x : S) := @Finset.filter S (fun s ↦ IsPlusIndec S s ∧ s + x = x)
    (Classical.decPred _) Finset.univ
  have hne : filt r ≠ filt t := fun heq ↦
    hrt ((sum_idc_eq_self hlat r).trans ((congrArg (fun A : Finset S ↦ ∑ s ∈ A, s) heq).trans
      (sum_idc_eq_self hlat t).symm))
  have hex : ∃ s : S, (s ∈ filt r ∧ s ∉ filt t) ∨ (s ∈ filt t ∧ s ∉ filt r) := by
    by_contra hno; push Not at hno
    exact hne (Finset.ext_iff.mpr fun s ↦ ⟨fun hr ↦ (hno s).1 hr, fun ht ↦ (hno s).2 ht⟩)
  have hsep {x y : S} {s : S} (hx : s ∈ filt x) (hy : s ∉ filt y) :
      ∃ h ∈ idcHomSet hlat, h x ≠ h y := by
    obtain ⟨hsi, hsx⟩ := (mem_idcFilter x).mp hx
    have hsy : s + y ≠ y := fun h ↦ hy ((mem_idcFilter y).mpr ⟨hsi, h⟩)
    refine ⟨idcHom hlat s hsi, ⟨s, hsi, rfl⟩, ?_⟩
    rw [(idcHom_eq_one_iff hlat s hsi x).mpr (add_comm x s ▸ hsx),
      (idcHom_eq_zero_iff hlat s hsi y).mpr (add_comm y s ▸ hsy)]
    exact one_ne_zero
  obtain ⟨s, ⟨hsr, hst⟩ | ⟨hst, hsr⟩⟩ := hex
  · exact hsep hsr hst
  · obtain ⟨h, hh, hne'⟩ := hsep hst hsr; exact ⟨h, hh, hne'.symm⟩

/-- Remark L1626 (part 1): in any min-max semiring, every non-zero element is `+`-indecomposable. -/
theorem idc_minMaxSemiring {α : Type*} [LinearOrder α] [BoundedOrder α] (s : MinMaxSemiring α) :
    IsPlusIndec (MinMaxSemiring α) s ↔ s ≠ 0 := by
  refine ⟨fun h ↦ h.1, fun hs0 ↦ ⟨hs0, fun r t hrs hts heq ↦ ?_⟩⟩
  rcases max_eq_iff.mp (congrArg LatticeSemiring.val heq) with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hrs (LatticeSemiring.ext h1)
  · exact hts (LatticeSemiring.ext h2)

/-- Remark L1626 (part 2): in `PosBool[X]`, `+`-indecomposable elements are exactly principal
upward closures of single monomials `A : Finset X`. -/
theorem idc_posBoolSemiring {X : Type*} (s : PosBoolSemiring X) :
    IsPlusIndec (PosBoolSemiring X) s ↔
      ∃ A : Finset X, s = ⟨{B | A ⊆ B}, fun _ _ h hAB ↦ hAB.trans h⟩ := by
  classical
  refine ⟨fun ⟨hs0, hs⟩ ↦ ?_, ?_⟩
  · have hne : s.carrier.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hs0 (PosBoolSemiring.ext h)
    obtain ⟨B₀, hB₀⟩ := hne
    have hex : ∃ k : ℕ, ∃ A ∈ s.carrier, A.card = k := ⟨B₀.card, B₀, hB₀, rfl⟩
    obtain ⟨A, hAs, hAcard⟩ := Nat.find_spec hex
    by_cases hsub : ∀ B ∈ s.carrier, A ⊆ B
    · exact ⟨A, PosBoolSemiring.ext (Set.Subset.antisymm hsub fun B hAB ↦ s.upper' hAB hAs)⟩
    · push Not at hsub; obtain ⟨C₀, hC₀s, hAC₀⟩ := hsub
      let r : PosBoolSemiring X := ⟨{B | A ⊆ B}, fun _ _ h hAB ↦ hAB.trans h⟩
      let t : PosBoolSemiring X := ⟨{B | ∃ C ∈ s.carrier, ¬ A ⊆ C ∧ C ⊆ B},
        fun _ _ h ⟨C, hCs, hAC, hCB⟩ ↦ ⟨C, hCs, hAC, hCB.trans h⟩⟩
      have hrs : r ≠ s := fun heq ↦ hAC₀ (heq.symm ▸ hC₀s : C₀ ∈ r.carrier)
      have hts : t ≠ s := fun heq ↦ by
        obtain ⟨C, hCs, hAC, hCA⟩ := (heq ▸ hAs : A ∈ t.carrier)
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hCA, fun h ↦ hAC (h ▸ Finset.Subset.rfl)⟩)
        exact Nat.find_min hex (hAcard ▸ hlt) ⟨C, hCs, rfl⟩
      have hrt : r + t = s := by
        ext B; simp only [PosBoolSemiring.mem_add]
        refine ⟨?_, fun hBs ↦ by
            by_cases hAB : A ⊆ B
            · exact Or.inl hAB
            · exact Or.inr ⟨B, hBs, hAB, Finset.Subset.rfl⟩⟩
        rintro (hAB | ⟨C, hCs, _, hCB⟩)
        · exact s.upper' hAB hAs
        · exact s.upper' hCB hCs
      exact False.elim (hs r t hrs hts hrt)
  · rintro ⟨A, rfl⟩
    refine ⟨fun h0 ↦ PosBoolSemiring.notMem_zero A (by rw [← h0]; exact Finset.Subset.rfl),
      fun r t hrs hts hrt ↦ ?_⟩
    rcases (PosBoolSemiring.mem_add r t A).mp (by rw [hrt]; exact Finset.Subset.rfl) with hAr | hAt
    · exact hrs (PosBoolSemiring.ext (Set.Subset.antisymm
        (fun B hBr ↦ by rw [← hrt]; exact (PosBoolSemiring.mem_add r t B).mpr (Or.inl hBr))
        fun B hAB ↦ r.upper' hAB hAr))
    · exact hts (PosBoolSemiring.ext (Set.Subset.antisymm
        (fun B hBt ↦ by rw [← hrt]; exact (PosBoolSemiring.mem_add r t B).mpr (Or.inr hBt))
        fun B hAB ↦ t.upper' hAB hAt))

section HGFGame
variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}

private def HGFLocal [Add S] (s : S) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : Prop :=
  (∀ i j : Fin k, a i = a j ↔ b i = b j) ∧
    ∀ l : InstLiteral L (Fin k),
      πA (l.map a) + s = πA (l.map a) → πB (l.map b) + s = πB (l.map b)

/-- One-sided `m`-turn subgame for `HG_m^f` fixed at `s ∈ idc(S)`. -/
def HGFOneSidedWin [Add S] (s : S) :
    ℕ → {k : ℕ} → Interp L A S → (Fin k → A) → Interp L B S → (Fin k → B) → Prop
  | 0, _, πA, a, πB, b => HGFLocal s πA a πB b
  | m + 1, _, πA, a, πB, b => HGFLocal s πA a πB b ∧
      (∀ x : A, ∃ y : B, HGFOneSidedWin s m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, HGFOneSidedWin s m πA (Fin.snoc a x) πB (Fin.snoc b y))

@[simp] theorem hgfOneSidedWin_zero [Add S] (s : S) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : HGFOneSidedWin s 0 πA a πB b ↔
      (∀ i j : Fin k, a i = a j ↔ b i = b j) ∧
        ∀ l : InstLiteral L (Fin k),
          πA (l.map a) + s = πA (l.map a) → πB (l.map b) + s = πB (l.map b) := by rfl

@[simp] theorem hgfOneSidedWin_succ [Add S] (s : S) (m : ℕ) {k : ℕ} (πA : Interp L A S)
    (a : Fin k → A) (πB : Interp L B S) (b : Fin k → B) : HGFOneSidedWin s (m + 1) πA a πB b ↔
      HGFOneSidedWin s 0 πA a πB b ∧
        (∀ x : A, ∃ y : B, HGFOneSidedWin s m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
        (∀ y : B, ∃ x : A, HGFOneSidedWin s m πA (Fin.snoc a x) πB (Fin.snoc b y)) := by rfl

/-- Duplicator winning predicate for the finite-lattice homomorphism game `HG_m^f(π_A, π_B)`
(`BrinkeGraedelMrkonjic.tex` L1666–1671). -/
def HGFWin [Add S] [Zero S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop :=
  ∀ s : S, IsPlusIndec S s → HGFOneSidedWin s m πA a πB b ∧ HGFOneSidedWin s m πB b πA a

theorem hgfWin_def [Add S] [Zero S] (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : HGFWin m πA a πB b = ∀ s : S, IsPlusIndec S s →
      HGFOneSidedWin s m πA a πB b ∧ HGFOneSidedWin s m πB b πA a := by rfl

@[simp] theorem hgfWin_iff [Add S] [Zero S] {m n : ℕ} {πA : Interp L A S} {a : Fin n → A}
    {πB : Interp L B S} {b : Fin n → B} : HGFWin m πA a πB b ↔ ∀ s : S, IsPlusIndec S s →
      HGFOneSidedWin s m πA a πB b ∧ HGFOneSidedWin s m πB b πA a := by rfl

/-- Order characterization of `BoolSemiring` in terms of `1`. -/
theorem BoolSemiring.le_iff {x y : BoolSemiring} : x ≤ y ↔ (x = 1 → y = 1) := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_boolSemiring y with rfl | rfl <;> simp

private lemma hgfOneSidedWin_iff_oneSidedEFWin [CommSemiring S] (hlat : IsLatticeSemiring S)
    (s : S) (hs : IsPlusIndec S s) :
    ∀ (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A) (πB : Interp L B S) (b : Fin k → B),
      HGFOneSidedWin s m πA a πB b ↔
        OneSidedEFWin m (πA.mapVal (idcHom hlat s hs)) a (πB.mapVal (idcHom hlat s hs)) b
  | 0, _, πA, a, πB, b => by
    simp only [hgfOneSidedWin_zero, oneSidedEFWin_zero, Interp.localLE_iff, Interp.mapVal_apply,
      BoolSemiring.le_iff, idcHom_eq_one_iff]
  | m + 1, _, πA, a, πB, b => by
    have h0 := hgfOneSidedWin_iff_oneSidedEFWin hlat s hs 0 πA a πB b
    simp only [hgfOneSidedWin_succ, oneSidedEFWin_succ, h0, oneSidedEFWin_zero,
      hgfOneSidedWin_iff_oneSidedEFWin hlat s hs m]

/-- Equivalence between `HG_m^f` and `HG_m(H_idc)`. -/
theorem hgfWin_iff_hgWin [CommSemiring S] (hlat : IsLatticeSemiring S) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    HGFWin m πA a πB b ↔ HGWin (DFunLike.coe '' idcHomSet hlat) m πA a πB b := by
  simp only [hgfWin_iff, hgWin_iff, Set.mem_image, mem_idcHomSet_iff]
  refine ⟨?_, fun h s hs ↦ ?_⟩
  · rintro h _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(hgfOneSidedWin_iff_oneSidedEFWin hlat s hs m πA a πB b).mp (h s hs).1,
      (hgfOneSidedWin_iff_oneSidedEFWin hlat s hs m πB b πA a).mp (h s hs).2⟩
  · have h' := h (idcHom hlat s hs) ⟨idcHom hlat s hs, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(hgfOneSidedWin_iff_oneSidedEFWin hlat s hs m πA a πB b).mpr h'.1,
      (hgfOneSidedWin_iff_oneSidedEFWin hlat s hs m πB b πA a).mpr h'.2⟩

/-- Right fold of NNF formulas with binary connective `op` and base formula `b`. -/
def foldNNF {n : ℕ} (op : NNFFormula L n → NNFFormula L n → NNFFormula L n)
    (b : NNFFormula L n) : List (NNFFormula L n) → NNFFormula L n
  | [] => b | φ :: ψs => op φ (foldNNF op b ψs)

@[simp] theorem foldNNF_nil {n : ℕ} (op : NNFFormula L n → NNFFormula L n → NNFFormula L n)
    (b : NNFFormula L n) : foldNNF op b [] = b := by rfl

@[simp] theorem foldNNF_cons {n : ℕ} (op : NNFFormula L n → NNFFormula L n → NNFFormula L n)
    (b φ : NNFFormula L n) (ψs : List (NNFFormula L n)) :
    foldNNF op b (φ :: ψs) = op φ (foldNNF op b ψs) := by rfl

/-- Quantifier rank bound for `foldNNF`. -/
theorem qr_fold_le {n m : ℕ} {op : NNFFormula L n → NNFFormula L n → NNFFormula L n}
    {b : NNFFormula L n} (hb : b.qr ≤ m) (hop : ∀ φ ψ, (op φ ψ).qr = max φ.qr ψ.qr) :
    ∀ {ls : List (NNFFormula L n)}, (∀ φ ∈ ls, φ.qr ≤ m) → (foldNNF op b ls).qr ≤ m
  | [], _ => hb
  | φ :: _, h => by
    simpa [hop] using ⟨h φ (by simp), qr_fold_le hb hop fun ψ hψ ↦ h ψ (by simp [hψ])⟩

/-- Finitary `BoolSemiring` evaluation of conjunctive and disjunctive `foldNNF` lists. -/
theorem evalFin_fold_eq_one_iff {B : Type w'} [Fintype B] (π : Interp L B BoolSemiring)
    {n : ℕ} (ls : List (NNFFormula L n)) (b : Fin n → B) :
    (π.evalFin (foldNNF .conj .verum ls) b = 1 ↔ ∀ φ ∈ ls, π.evalFin φ b = 1) ∧
    (π.evalFin (foldNNF .disj .falsum ls) b = 1 ↔ ∃ φ ∈ ls, π.evalFin φ b = 1) := by
  induction ls <;> simp [*]

/-- List of NNF literals satisfying predicate `p`. -/
noncomputable def filterLitList [Finite (Σ k, L.Relations k)] {n : ℕ}
    (p : InstLiteral L (Fin n) → Prop) : List (NNFFormula L n) := by
  classical
  let _ := Fintype.ofFinite (InstLiteral L (Fin n))
  exact (@Finset.filter (InstLiteral L (Fin n)) p (Classical.decPred _) Finset.univ).toList.map
    NNFFormula.lit

/-- Membership characterization of `filterLitList`. -/
theorem mem_filterLitList_iff [Finite (Σ k, L.Relations k)] {n : ℕ}
    (p : InstLiteral L (Fin n) → Prop) (φ : NNFFormula L n) :
    φ ∈ filterLitList p ↔ ∃ l : InstLiteral L (Fin n), p l ∧ φ = .lit l := by
  classical
  let _ := Fintype.ofFinite (InstLiteral L (Fin n))
  simp [filterLitList, eq_comm]

/-- Characteristic formula `χ^{m,s}_{π_A, ā}` for finite lattice semirings (using corrected
literal condition `π_A(L(ā)) + s = π_A(L(ā))` for `BrinkeGraedelMrkonjic.tex` L1675). -/
noncomputable def charFormulaFinLat [Fintype A] [Finite (Σ k, L.Relations k)] [Add S]
    (πA : Interp L A S) (s : S) : ℕ → {n : ℕ} → (Fin n → A) → NNFFormula L n
  | 0, _, a => (eqTypeFormula a).conj
      (foldNNF .conj .verum (filterLitList fun l ↦ πA (l.map a) + s = πA (l.map a)))
  | m + 1, _, a => let xs := (Finset.univ : Finset A).toList
    (charFormulaFinLat πA s 0 a).conj
      ((foldNNF .conj .verum (xs.map fun x ↦ .ex (charFormulaFinLat πA s m (Fin.snoc a x)))).conj
        (.all (foldNNF .disj .falsum (xs.map fun x ↦ charFormulaFinLat πA s m (Fin.snoc a x)))))

/-- Quantifier rank of `charFormulaFinLat πA s m a` is at most `m`. -/
theorem qr_charFormulaFinLat_le [Fintype A] [Finite (Σ k, L.Relations k)] [Add S]
    (πA : Interp L A S) (s : S) :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A), (charFormulaFinLat πA s m a).qr ≤ m
  | 0, _, a => by
    simp only [charFormulaFinLat, NNFFormula.qr_conj, max_le_iff]
    exact ⟨qr_eqTypeFormula a, qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦
      let ⟨_, _, e⟩ := (mem_filterLitList_iff _ φ).mp hφ; e ▸ by simp⟩
  | m + 1, _, a => by
    simp only [charFormulaFinLat, NNFFormula.qr_conj, NNFFormula.qr_all, max_le_iff]
    refine ⟨⟨(qr_eqTypeFormula a).trans (Nat.zero_le _),
        qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦
          let ⟨_, _, e⟩ := (mem_filterLitList_iff _ φ).mp hφ; e ▸ by simp⟩,
      qr_fold_le (by simp) (fun _ _ ↦ by simp) fun _ hφ ↦
        let ⟨_, _, e⟩ := List.mem_map.mp hφ; e ▸ by simpa using qr_charFormulaFinLat_le πA s m _,
      Nat.add_le_add_right (qr_fold_le (by simp) (fun _ _ ↦ by simp) fun _ hφ ↦
        let ⟨_, _, e⟩ := List.mem_map.mp hφ; e ▸ qr_charFormulaFinLat_le πA s m _) 1⟩

/-- A finite sum in `BoolSemiring` equals `1` iff at least one summand equals `1`. -/
theorem BoolSemiring.finset_sum_eq_one_iff [Fintype A] (f : A → BoolSemiring) :
    (∑ x : A, f x) = 1 ↔ ∃ x : A, f x = 1 := by
  rw [← isum_fintype, isum_latticeSemiring, LatticeSemiring.ext_iff, LatticeSemiring.one_val]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ top_unique (by simpa [hx] using le_iSup (fun j ↦ (f j).val) x)⟩
  by_contra hno; push Not at hno
  exact bot_ne_top ((iSup_eq_bot.mpr fun i ↦ by
    rw [BoolSemiring.ne_one_iff_eq_zero.mp (hno i), LatticeSemiring.zero_val]).symm.trans h)

/-- A finite product in `BoolSemiring` equals `1` iff every factor equals `1`. -/
theorem BoolSemiring.finset_prod_eq_one_iff [Fintype A] (f : A → BoolSemiring) :
    (∏ x : A, f x) = 1 ↔ ∀ x : A, f x = 1 := by
  rw [← iprod_fintype, iprod_latticeSemiring, LatticeSemiring.ext_iff, LatticeSemiring.one_val,
    iInf_eq_top]
  exact forall_congr' fun _ ↦ by rw [LatticeSemiring.ext_iff, LatticeSemiring.one_val]

private lemma hgfOneSidedWin_iff_evalFin_charFormulaFinLat [Finite (Σ k, L.Relations k)]
    [Fintype A] [Fintype B] [CommSemiring S] (hlat : IsLatticeSemiring S) (πA : Interp L A S)
    (πB : Interp L B S) (s : S) (hs : IsPlusIndec S s) :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      HGFOneSidedWin s m πA a πB b ↔
        πB.evalFin (charFormulaFinLat πA s m a) b + s =
          πB.evalFin (charFormulaFinLat πA s m a) b
  | 0, _, a, b => by
    rw [← idcHom_eq_one_iff hlat s hs, Interp.evalFin_comp, charFormulaFinLat,
      Interp.evalFin_conj, BoolSemiring.mul_eq_one_iff,
      evalFin_eqTypeFormula_eq_one_iff, (evalFin_fold_eq_one_iff _ _ _).1, hgfOneSidedWin_zero]
    refine (and_congr Iff.rfl ⟨fun h l ha ↦ ?_, fun h φ hφ ↦ ?_⟩).symm
    · have hl := h (.lit l) ((mem_filterLitList_iff _ (.lit l)).mpr ⟨l, ha, rfl⟩)
      rwa [Interp.evalFin_lit, Interp.mapVal_apply, idcHom_eq_one_iff] at hl
    · obtain ⟨l, ha, rfl⟩ := (mem_filterLitList_iff _ φ).mp hφ
      rw [Interp.evalFin_lit, Interp.mapVal_apply, idcHom_eq_one_iff]; exact h l ha
  | m + 1, _, a, b => by
    have ih0 := hgfOneSidedWin_iff_evalFin_charFormulaFinLat hlat πA πB s hs 0 a b
    have ih x y := hgfOneSidedWin_iff_evalFin_charFormulaFinLat hlat πA πB s hs m
      (Fin.snoc a x) (Fin.snoc b y)
    simp only [← idcHom_eq_one_iff hlat s hs, Interp.evalFin_comp] at ih0 ih ⊢
    rw [hgfOneSidedWin_succ, charFormulaFinLat.eq_2, Interp.evalFin_conj,
      BoolSemiring.mul_eq_one_iff, ih0]
    simp only [Interp.evalFin_conj, BoolSemiring.mul_eq_one_iff, Interp.evalFin_all,
      BoolSemiring.finset_prod_eq_one_iff, (evalFin_fold_eq_one_iff _ _ _).1,
      (evalFin_fold_eq_one_iff _ _ _).2, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and,
      Interp.evalFin_ex, BoolSemiring.finset_sum_eq_one_iff, ih]

/-- Three-way TFAE characterization of `HG_m^f` on finite interpretations over a finite lattice
semiring (`BrinkeGraedelMrkonjic.tex`, Theorem L1680–1692). -/
theorem hgfWin_tfae [Finite (Σ k, L.Relations k)] [Fintype A] [Fintype B] [Finite S]
    [CommSemiring S] [PartialOrder S] [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S)
    (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S)
    (b : Fin n → B) :
    [HGFWin m πA a πB b,
     ∀ s : S, IsPlusIndec S s →
       πB.evalFin (charFormulaFinLat πA s m a) b + s =
         πB.evalFin (charFormulaFinLat πA s m a) b ∧
       πA.evalFin (charFormulaFinLat πB s m b) a + s =
         πA.evalFin (charFormulaFinLat πB s m b) a,
     Interp.RankEquivFin m πA a πB b].TFAE := by
  tfae_have 1 ↔ 2 := by
    simp only [hgfWin_iff]
    exact forall₂_congr fun s hs ↦ and_congr
      (hgfOneSidedWin_iff_evalFin_charFormulaFinLat hlat πA πB s hs m a b)
      (hgfOneSidedWin_iff_evalFin_charFormulaFinLat hlat πB πA s hs m b a)
  tfae_have 1 ↔ 3 := (hgfWin_iff_hgWin hlat m πA a πB b).trans
    ((hgWin_tfae_fin (isSeparatingHomSet_idc hlat) m πA a πB b).out 1 3)
  tfae_finish

/-- Equivalence between `HG_m^f` and `≡_m` on finite interpretations over finite lattice semirings.
-/
theorem hgfWin_iff_rankEquivFin [Finite (Σ k, L.Relations k)] [Fintype A] [Fintype B] [Finite S]
    [CommSemiring S] [PartialOrder S] [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S)
    (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S)
    (b : Fin n → B) : HGFWin m πA a πB b ↔ Interp.RankEquivFin m πA a πB b :=
  (hgfWin_tfae hlat m πA a πB b).out 1 3

end HGFGame

end FiniteLatticeSemirings

/-! ### Remark L1694 and `(ℤ/ℕ, gcd, lcm)` divisibility lattice + verified erratum -/

section DivisibilityLattice

/-- Remark L1694: in any (possibly infinite) min-max semiring, `H_idc` is separating. -/
theorem isSeparatingHomSet_idc_minMaxSemiring {α : Type*} [LinearOrder α] [BoundedOrder α] :
    IsSeparatingHomSet (idcHomSet (isLatticeSemiring_latticeSemiring (α := α))) := by
  have hsep (x y : MinMaxSemiring α) (hxy : x.val < y.val) :
      ∃ h ∈ idcHomSet (isLatticeSemiring_latticeSemiring (α := α)), h x ≠ h y := by
    have hy0 : y ≠ 0 := fun h ↦ by
      rw [congrArg LatticeSemiring.val h] at hxy
      exact (not_lt_of_ge (bot_le : ⊥ ≤ x.val)) hxy
    have hyi := (idc_minMaxSemiring y).mpr hy0
    refine ⟨idcHom isLatticeSemiring_latticeSemiring y hyi, ⟨y, hyi, rfl⟩, ?_⟩
    have hx_ne : x + y ≠ x := fun h ↦ hxy.ne
      ((max_eq_right hxy.le).symm.trans (congrArg LatticeSemiring.val h)).symm
    rw [(idcHom_eq_zero_iff isLatticeSemiring_latticeSemiring y hyi x).mpr hx_ne,
      (idcHom_eq_one_iff isLatticeSemiring_latticeSemiring y hyi y).mpr
        (LatticeSemiring.ext (max_self y.val))]
    exact zero_ne_one
  rw [isSeparatingHomSet_iff]; intro r t hrt
  rcases lt_or_gt_of_ne (fun h ↦ hrt (LatticeSemiring.ext h)) with hlt | hgt
  · exact hsep r t hlt
  · obtain ⟨h, hh, hne⟩ := hsep t r hgt; exact ⟨h, hh, hne.symm⟩

/-- Verified erratum (`BrinkeGraedelMrkonjic.tex` L1696–1698): `(ℤ, gcd, lcm, 0, 1)` cannot form a
`CommSemiring`, since `0 + (-1) = gcd 0 (-1) = 1 ≠ -1`. -/
theorem int_gcd_lcm_not_semiring :
    ¬ ∃ inst : CommSemiring ℤ,
      inst.add = (fun a b : ℤ ↦ (Int.gcd a b : ℤ)) ∧ inst.zero = 0 := by
  rintro ⟨inst, hadd, hzero⟩
  have h1 : inst.add inst.zero (-1) = -1 := @zero_add ℤ inst.toAddZeroClass (-1)
  have h2 : inst.add inst.zero (-1) = 1 := by rw [hadd, hzero]; decide
  omega

/-- Repaired divisibility lattice semiring on `ℕ` with `+ := Nat.gcd`, `* := Nat.lcm`, `0 := 0`,
`1 := 1`, and natural order `a ≤ b ↔ b ∣ a`. -/
@[ext] structure NatDivLattice where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace NatDivLattice

instance instZero : Zero NatDivLattice := ⟨⟨0⟩⟩
instance instOne : One NatDivLattice := ⟨⟨1⟩⟩
instance instAdd : Add NatDivLattice := ⟨fun a b ↦ ⟨Nat.gcd a.val b.val⟩⟩
instance instMul : Mul NatDivLattice := ⟨fun a b ↦ ⟨Nat.lcm a.val b.val⟩⟩
instance instPartialOrder : PartialOrder NatDivLattice where
  le a b := b.val ∣ a.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ h1 h2 := dvd_trans h2 h1
  le_antisymm _ _ h1 h2 := NatDivLattice.ext (Nat.dvd_antisymm h2 h1)

@[simp] theorem zero_val : (0 : NatDivLattice).val = 0 := by rfl
@[simp] theorem one_val : (1 : NatDivLattice).val = 1 := by rfl
@[simp] theorem add_val (a b : NatDivLattice) : (a + b).val = Nat.gcd a.val b.val := by rfl
@[simp] theorem mul_val (a b : NatDivLattice) : (a * b).val = Nat.lcm a.val b.val := by rfl
@[simp] theorem le_iff {a b : NatDivLattice} : a ≤ b ↔ b.val ∣ a.val := by rfl

private lemma nat_lcm_gcd_left (a b c : ℕ) :
    Nat.lcm a (Nat.gcd b c) = Nat.gcd (Nat.lcm a b) (Nat.lcm a c) := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  by_cases hc : c = 0; · subst hc; simp
  have hg : Nat.gcd b c ≠ 0 := mt Nat.gcd_eq_zero_iff.mp (by tauto)
  refine Nat.factorization_inj (Nat.lcm_ne_zero ha hg)
    (mt Nat.gcd_eq_zero_iff.mp (by simp [Nat.lcm_ne_zero ha hb, Nat.lcm_ne_zero ha hc])) ?_
  ext p
  simp only [Nat.factorization_lcm ha hg, Nat.factorization_gcd (Nat.lcm_ne_zero ha hb)
    (Nat.lcm_ne_zero ha hc), Nat.factorization_lcm ha hb, Nat.factorization_lcm ha hc,
    Nat.factorization_gcd hb hc, Finsupp.sup_apply, Finsupp.inf_apply, max_min_distrib_left]

instance instCommSemiring : CommSemiring NatDivLattice where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·)
  nsmul := nsmulRec; npow := npowRec
  add_assoc a b c := NatDivLattice.ext (Nat.gcd_assoc a.val b.val c.val)
  zero_add a := NatDivLattice.ext (Nat.gcd_zero_left a.val)
  add_zero a := NatDivLattice.ext (Nat.gcd_zero_right a.val)
  add_comm a b := NatDivLattice.ext (Nat.gcd_comm a.val b.val)
  mul_assoc a b c := NatDivLattice.ext (Nat.lcm_assoc a.val b.val c.val)
  one_mul a := NatDivLattice.ext (Nat.lcm_one_left a.val)
  mul_one a := NatDivLattice.ext (Nat.lcm_one_right a.val)
  mul_comm a b := NatDivLattice.ext (Nat.lcm_comm a.val b.val)
  zero_mul a := NatDivLattice.ext (Nat.lcm_zero_left a.val)
  mul_zero a := NatDivLattice.ext (Nat.lcm_zero_right a.val)
  left_distrib a b c := by exact NatDivLattice.ext (nat_lcm_gcd_left a.val b.val c.val)
  right_distrib a b c := by
    exact NatDivLattice.ext (by
      simp only [mul_val, add_val, Nat.lcm_comm _ c.val]
      exact nat_lcm_gcd_left c.val a.val b.val)

instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd NatDivLattice where
  exists_add_of_le {_a b} h := ⟨b, NatDivLattice.ext (Nat.gcd_eq_right h).symm⟩
  le_self_add a b := Nat.gcd_dvd_left a.val b.val
  le_add_self a b := Nat.gcd_dvd_right b.val a.val

instance instNontrivial : Nontrivial NatDivLattice :=
  ⟨⟨0, 1, fun h ↦ by have := congrArg val h; simp at this⟩⟩

/-- `NatDivLattice` is a lattice semiring. -/
theorem isLatticeSemiring_natDivLattice : IsLatticeSemiring NatDivLattice := by
  rw [isLatticeSemiring_iff, isFullyIdempotent_iff, isAddIdempotent_iff, isMulIdempotent_iff,
    isAbsorptive_iff]
  exact ⟨⟨fun a ↦ NatDivLattice.ext (Nat.gcd_self a.val),
      fun a ↦ NatDivLattice.ext (Nat.lcm_self a.val)⟩,
    fun a b ↦ NatDivLattice.ext (Nat.gcd_eq_left (Nat.dvd_lcm_left a.val b.val))⟩

/-- `idc(NatDivLattice) = ∅`: every nonzero element `s` satisfies `gcd (2s) (3s) = s`. -/
theorem idc_natDivLattice_eq_empty : idc NatDivLattice = ∅ := by
  ext s; simp only [mem_idc_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨hs0, h⟩
  have hsv : s.val ≠ 0 := fun h0 ↦ hs0 (NatDivLattice.ext h0)
  exact h ⟨2 * s.val⟩ ⟨3 * s.val⟩
    (fun heq ↦ by have := congrArg val heq; dsimp at this; omega)
    (fun heq ↦ by have := congrArg val heq; dsimp at this; omega)
    (NatDivLattice.ext (by
      change Nat.gcd (2 * s.val) (3 * s.val) = s.val
      rw [Nat.gcd_mul_right, show Nat.gcd 2 3 = 1 by decide, one_mul]))

/-- Since `idc(NatDivLattice) = ∅`, `H_idc` is not separating on `NatDivLattice`. -/
theorem not_isSeparatingHomSet_idc_natDivLattice :
    ¬ IsSeparatingHomSet (idcHomSet isLatticeSemiring_natDivLattice) := by
  intro hsep; rw [isSeparatingHomSet_iff] at hsep
  obtain ⟨_, ⟨s, hs, _⟩, _⟩ := hsep (0 : NatDivLattice) 1 (by decide)
  exact (idc_natDivLattice_eq_empty ▸ hs : s ∈ (∅ : Set NatDivLattice))

end NatDivLattice

end DivisibilityLattice

end Papers.arxiv_2308_04910
