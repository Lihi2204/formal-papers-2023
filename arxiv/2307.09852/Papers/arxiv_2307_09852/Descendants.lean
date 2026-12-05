module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2307_09852.Examples24And40
public import Papers.arxiv_2307_09852.Examples36

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FinCases

/-!
# Buratti's Descendant Construction and Infinite Families of PDFs

Formalization of Section 7 of Anamari Nakić, *A few more Hadamard Partitioned Difference
Families* (`arXiv:2307.09852v1`) under standard Lean axioms.

We define the finite component ring `FiniteComponentRing v` (`\mathbb{F}_v`), prove that its
cardinality is `v` for `v ≠ 0` and exhibit `\mathbb{F}_{63} \simeq+* \mathbb{F}_9 \times
\mathbb{F}_7`, constructively prove Buratti's descendant theorem (for both multiplicative and
additive finite groups, in both indexed `IsMulPDF`/`IsPDF` and `Finpartition` `IsMulPDFOfSizes`/
`IsPDFOfSizes` forms), and specialize it to obtain the three infinite descendant families from the
order-24, order-36, and cyclic order-40 HPDFs together with their smallest nontrivial instances
(`n = 18`, `24`, `29`).

## Main declarations

- **Finite component ring & component bound**: `FiniteComponentRing`, `FiniteComponentRing.proj`,
  `FiniteComponentRing.mk`, `FiniteComponentRing.equivPi`, `fintypeCard_finiteComponentRing`,
  `finiteComponentRingSixtyThreeEquiv`, `HasComponentsGt`.
- **Buratti's descendant theorem**: `buratti_isMulPDF_of_isMulHPDF`,
  `buratti_isMulPDFOfSizes_of_isMulHPDF`, `buratti_isPDF_of_isHPDF`,
  `buratti_isPDFOfSizes_of_isHPDF`.
- **Three infinite descendant families & minimal positive instances**:
  `Order24Group`, `threeOrder24HPDFs`, `order24_descendants`, `order24_min_n_thirtyFour`,
  `order24_thirtySeven_descendants`, `order24_printed_order_984_discrepancy`,
  `order36_descendants`, `order36_group9Alt_descendants`, `order36_min_n_fortyEight`,
  `order36_fortyNine_descendants`, `zmod40_descendants`, `zmod40_min_n_fiftyFour`,
  `zmod40_fiftyNine_descendants`.

## Source correspondence

- `main.tex` Section 7 (`main.tex:667-713`):
  - `main.tex:676-678`: `FiniteComponentRing`, `fintypeCard_finiteComponentRing`,
    `finiteComponentRingSixtyThreeEquiv`, `HasComponentsGt`.
  - `main.tex:680-683` (citing Buratti 2019): `buratti_isMulPDF_of_isMulHPDF`,
    `buratti_isMulPDFOfSizes_of_isMulHPDF`, `buratti_isPDF_of_isHPDF`,
    `buratti_isPDFOfSizes_of_isHPDF`.
  - `main.tex:687-695`: `order24_descendants`, `order24_min_n_thirtyFour`,
    `order24_thirtySeven_descendants`, `order24_printed_order_984_discrepancy`.
  - `main.tex:697-704`: `order36_descendants`, `order36_group9Alt_descendants`,
    `order36_min_n_fortyEight`, `order36_fortyNine_descendants`.
  - `main.tex:705-712`: `zmod40_descendants`, `zmod40_min_n_fiftyFour`,
    `zmod40_fiftyNine_descendants`.
-/

public section

namespace Papers.arxiv_2307_09852

open Finset
open scoped Papers.arxiv_2307_09852

section ComponentRingAndBound

/-- The finite component ring `\mathbb{F}_v`, defined as the direct product of the Galois fields
`GaloisField p (v.factorization p)` over all prime factors `p` of `v`. -/
@[expose] def FiniteComponentRing (v : ℕ) : Type :=
  ∀ p : v.primeFactors,
    @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1)

/-- Canonical `CommRing` instance on `FiniteComponentRing v`. -/
noncomputable instance instCommRingFiniteComponentRing (v : ℕ) :
    CommRing (FiniteComponentRing v) :=
  @Pi.commRing _ _ fun p ↦
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    inferInstance

/-- Canonical `Finite` instance on `FiniteComponentRing v`. -/
@[expose] instance instFiniteFiniteComponentRing (v : ℕ) : Finite (FiniteComponentRing v) :=
  @Pi.finite _ _ _ fun p ↦
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    inferInstance

/-- Canonical `Fintype` instance on `FiniteComponentRing v`. -/
noncomputable instance instFintypeFiniteComponentRing (v : ℕ) :
    Fintype (FiniteComponentRing v) :=
  Fintype.ofFinite _

/-- Canonical `DecidableEq` instance on `FiniteComponentRing v`. -/
noncomputable instance instDecidableEqFiniteComponentRing (v : ℕ) :
    DecidableEq (FiniteComponentRing v) :=
  Classical.decEq _

/-- Coordinate projection `FiniteComponentRing v →+* GaloisField p.1 (v.factorization p.1)`. -/
@[expose] noncomputable def FiniteComponentRing.proj {v : ℕ} (p : v.primeFactors) :
    FiniteComponentRing v →+*
      @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1) where
  toFun r := r p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Constructor for `FiniteComponentRing v` from component values in each prime-power factor. -/
@[expose] def FiniteComponentRing.mk {v : ℕ}
    (f : ∀ p : v.primeFactors,
      @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1)) :
    FiniteComponentRing v := f

/-- Extensionality for `FiniteComponentRing v` via `FiniteComponentRing.proj`. -/
@[ext] lemma FiniteComponentRing.ext {v : ℕ} {x y : FiniteComponentRing v}
    (h : ∀ p : v.primeFactors, FiniteComponentRing.proj p x = FiniteComponentRing.proj p y) :
    x = y := funext h

/-- Evaluation of `FiniteComponentRing.proj` on `FiniteComponentRing.mk`. -/
@[simp, grind =] lemma FiniteComponentRing.proj_mk {v : ℕ}
    (f : ∀ p : v.primeFactors,
      @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1))
    (p : v.primeFactors) :
    FiniteComponentRing.proj p (FiniteComponentRing.mk f) = f p := rfl

/-- Ring isomorphism between `FiniteComponentRing v` and the explicit product type of component
Galois fields. -/
@[expose] noncomputable def FiniteComponentRing.equivPi (v : ℕ) :
    FiniteComponentRing v ≃+*
      ∀ p : v.primeFactors,
        @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1) where
  toFun x := (FiniteComponentRing.proj · x)
  invFun f := FiniteComponentRing.mk f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- An element of `FiniteComponentRing v` is a unit iff every prime-power coordinate is nonzero. -/
theorem FiniteComponentRing.isUnit_iff {v : ℕ} {x : FiniteComponentRing v} :
    IsUnit x ↔ ∀ p : v.primeFactors, FiniteComponentRing.proj p x ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ p hp ↦ ?_, fun hx ↦ ?_⟩
  · have hmul := congrArg (FiniteComponentRing.proj p) u.mul_inv
    rw [hu, map_mul, map_one, hp, zero_mul] at hmul
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact zero_ne_one hmul
  · refine ⟨⟨x, FiniteComponentRing.mk fun p ↦ (FiniteComponentRing.proj p x)⁻¹, ?_, ?_⟩, rfl⟩
    · ext p
      let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      rw [map_mul, FiniteComponentRing.proj_mk, map_one]
      exact mul_inv_cancel₀ (hx p)
    · ext p
      let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      rw [map_mul, FiniteComponentRing.proj_mk, map_one]
      exact inv_mul_cancel₀ (hx p)

/-- For any positive integer `v ≠ 0`, `Fintype.card (FiniteComponentRing v) = v`. -/
theorem fintypeCard_finiteComponentRing {v : ℕ} (hv : v ≠ 0) :
    Fintype.card (FiniteComponentRing v) = v := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (∀ p : v.primeFactors,
    @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1)) = v
  rw [Nat.card_pi]
  have hprod : (∏ p : v.primeFactors,
      Nat.card (@GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1))) =
      ∏ p ∈ v.primeFactors, p ^ v.factorization p := by
    calc (∏ p : v.primeFactors, _)
        = ∏ p : v.primeFactors, p.1 ^ v.factorization p.1 := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
          have hfac : v.factorization p.1 ≠ 0 :=
            (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2) hv
              (Nat.dvd_of_mem_primeFactors p.2)).ne'
          exact GaloisField.card p.1 (v.factorization p.1) hfac
      _ = ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
          Finset.prod_coe_sort v.primeFactors (fun p ↦ p ^ v.factorization p)
  rw [hprod]
  exact (Nat.prod_primeFactors_pow_factorization hv).symm

/-- For every `n : ℕ`, `Fintype.card (FiniteComponentRing (2 * n + 1)) = 2 * n + 1`. -/
theorem fintypeCard_finiteComponentRing_two_mul_add_one (n : ℕ) :
    Fintype.card (FiniteComponentRing (2 * n + 1)) = 2 * n + 1 :=
  fintypeCard_finiteComponentRing (Nat.succ_ne_zero (2 * n))

private lemma mem_primeFactors_63_three : 3 ∈ (63 : ℕ).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨21, rfl⟩, by decide⟩

private lemma mem_primeFactors_63_seven : 7 ∈ (63 : ℕ).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨by decide, ⟨9, rfl⟩, by decide⟩

private lemma primeFactors_63_eq : (63 : ℕ).primeFactors = {3, 7} := by
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, ?_⟩
  · rw [show (63 : ℕ) = 3 ^ 2 * 7 by decide] at hdvd
    rcases hp.dvd_mul.mp hdvd with h3 | h7
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_three, ⟨21, rfl⟩, by decide⟩
    · exact ⟨by decide, ⟨9, rfl⟩, by decide⟩

private lemma factorization_63_three : (63 : ℕ).factorization 3 = 2 := by
  rw [show (63 : ℕ) = 3 ^ 2 * 7 by decide,
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three,
    (show Nat.Prime 7 by decide).factorization]
  simp

private lemma factorization_63_seven : (63 : ℕ).factorization 7 = 1 := by
  rw [show (63 : ℕ) = 3 ^ 2 * 7 by decide,
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three,
    (show Nat.Prime 7 by decide).factorization]
  simp

private noncomputable def galoisFieldCast {p : ℕ} (hp : Fact p.Prime) {a b : ℕ} (h : a = b) :
    @GaloisField p hp a ≃+* @GaloisField p hp b :=
  h ▸ RingEquiv.refl (@GaloisField p hp a)

/-- Explicit ring isomorphism `\mathbb{F}_{63} \simeq+* \mathbb{F}_9 \times \mathbb{F}_7`. -/
noncomputable def finiteComponentRingSixtyThreeEquiv :
    FiniteComponentRing 63 ≃+*
      @GaloisField 3 ⟨Nat.prime_three⟩ 2 × @GaloisField 7 ⟨by decide⟩ 1 := by
  let e3 : @GaloisField 3 ⟨Nat.prime_of_mem_primeFactors mem_primeFactors_63_three⟩
      ((63 : ℕ).factorization 3) ≃+* @GaloisField 3 ⟨Nat.prime_three⟩ 2 :=
    galoisFieldCast ⟨Nat.prime_three⟩ factorization_63_three
  let e7 : @GaloisField 7 ⟨Nat.prime_of_mem_primeFactors mem_primeFactors_63_seven⟩
      ((63 : ℕ).factorization 7) ≃+* @GaloisField 7 ⟨by decide⟩ 1 :=
    galoisFieldCast ⟨by decide⟩ factorization_63_seven
  let f : FiniteComponentRing 63 →+*
      @GaloisField 3 ⟨Nat.prime_three⟩ 2 × @GaloisField 7 ⟨by decide⟩ 1 :=
    RingHom.prod
      (e3.toRingHom.comp (FiniteComponentRing.proj ⟨3, mem_primeFactors_63_three⟩))
      (e7.toRingHom.comp (FiniteComponentRing.proj ⟨7, mem_primeFactors_63_seven⟩))
  refine RingEquiv.ofBijective f ?_
  have hinj : Function.Injective f := by
    intro a b hab
    have h3 : FiniteComponentRing.proj ⟨3, mem_primeFactors_63_three⟩ a =
        FiniteComponentRing.proj ⟨3, mem_primeFactors_63_three⟩ b :=
      e3.injective (congrArg Prod.fst hab)
    have h7 : FiniteComponentRing.proj ⟨7, mem_primeFactors_63_seven⟩ a =
        FiniteComponentRing.proj ⟨7, mem_primeFactors_63_seven⟩ b :=
      e7.injective (congrArg Prod.snd hab)
    ext p
    have hp : p.1 = 3 ∨ p.1 = 7 := by
      have hmem : p.1 ∈ ({3, 7} : Finset ℕ) := primeFactors_63_eq ▸ p.2
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hp with hp3 | hp7
    · obtain ⟨q, hq⟩ := p; dsimp at hp3; subst hp3; exact h3
    · obtain ⟨q, hq⟩ := p; dsimp at hp7; subst hp7; exact h7
  have hcard1 : Fintype.card (FiniteComponentRing 63) = 63 :=
    fintypeCard_finiteComponentRing (by decide)
  have hF : Fintype (@GaloisField 3 ⟨Nat.prime_three⟩ 2 × @GaloisField 7 ⟨by decide⟩ 1) :=
    Fintype.ofFinite _
  have hcard2 :
      Fintype.card (@GaloisField 3 ⟨Nat.prime_three⟩ 2 × @GaloisField 7 ⟨by decide⟩ 1) = 63 := by
    rw [Fintype.card_eq_nat_card, Nat.card_prod,
      @GaloisField.card 3 ⟨Nat.prime_three⟩ 2 (by decide),
      @GaloisField.card 7 ⟨by decide⟩ 1 (by decide)]
    decide
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard1.trans hcard2.symm⟩

/-- `HasComponentsGt v m` holds when `v > 0` and every prime-power component
`p ^ v.factorization p` of `v` is strictly greater than `m`. -/
@[expose] def HasComponentsGt (v m : ℕ) : Prop :=
  0 < v ∧ ∀ p ∈ v.primeFactors, m < p ^ v.factorization p

/-- Definitional unfolding of `HasComponentsGt`. -/
lemma hasComponentsGt_def (v m : ℕ) :
    HasComponentsGt v m = (0 < v ∧ ∀ p ∈ v.primeFactors, m < p ^ v.factorization p) := rfl

/-- Characterization of `HasComponentsGt`. -/
@[simp, grind =] lemma hasComponentsGt_iff {v m : ℕ} :
    HasComponentsGt v m ↔ 0 < v ∧ ∀ p ∈ v.primeFactors, m < p ^ v.factorization p := Iff.rfl

/-- `HasComponentsGt v` is antitone in the lower bound `m`. -/
theorem HasComponentsGt.mono {v m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hv : HasComponentsGt v m₂) :
    HasComponentsGt v m₁ :=
  ⟨hv.1, fun p hp ↦ lt_of_le_of_lt hm (hv.2 p hp)⟩

/-- `1` has no prime-power components, so `HasComponentsGt 1 m` holds for every `m`. -/
theorem hasComponentsGt_one (m : ℕ) : HasComponentsGt 1 m :=
  ⟨Nat.one_pos, fun p hp ↦ by simp at hp⟩

/-- For a prime power `p ^ e` (`p.Prime`, `0 < e`), `HasComponentsGt (p ^ e) m` holds whenever
`m < p ^ e`. -/
theorem hasComponentsGt_prime_pow {p e m : ℕ} (hp : p.Prime) (he : 0 < e) (h : m < p ^ e) :
    HasComponentsGt (p ^ e) m := by
  refine ⟨pow_pos hp.pos e, fun q hq ↦ ?_⟩
  rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.mem_singleton] at hq
  subst hq
  rwa [hp.factorization_pow, Finsupp.single_eq_same]

end ComponentRingAndBound

section BurattiConstruction

private lemma eq_zero_of_neg_eq_self_of_odd_card {R : Type*} [AddCommGroup R] [Fintype R]
    (hodd : Odd (Fintype.card R)) {r : R} (hr : -r = r) : r = 0 := by
  have htwo : 2 • r = 0 := by rw [two_nsmul]; nth_rw 1 [← hr]; exact neg_add_cancel r
  have hdvd2 : addOrderOf r ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero htwo
  have hdvdCard : addOrderOf r ∣ Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]; exact addOrderOf_dvd_natCard r
  have hgcd : Nat.gcd 2 (Fintype.card R) = 1 := by
    rcases hodd with ⟨m, hm⟩
    rw [hm]
    exact Nat.Coprime.gcd_eq_one (by rw [Nat.coprime_two_left]; exact ⟨m, by omega⟩)
  have h1 : addOrderOf r = 1 := Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd hdvd2 hdvdCard)
  calc
    r = 1 • r := (one_nsmul r).symm
    _ = addOrderOf r • r := by rw [h1]
    _ = 0 := addOrderOf_nsmul_eq_zero r

private lemma exists_half_finset_of_neg_closed {R : Type*} [AddCommGroup R] [Fintype R]
    [DecidableEq R] (hodd : Odd (Fintype.card R)) :
    ∀ (m : ℕ) (T : Finset R), #T = m → (0 : R) ∉ T → (∀ x ∈ T, -x ∈ T) →
      ∃ S : Finset R, S ⊆ T ∧ Disjoint S (S.image (-·)) ∧ S ∪ S.image (-·) = T := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm h0 hneg
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, subset_refl _, disjoint_empty_left _, by simp⟩
    · have hnx : -x ∈ T := hneg x hx
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      have hne : -x ≠ x := fun h ↦ hx0 (eq_zero_of_neg_eq_self_of_odd_card hodd h)
      let T' : Finset R := (T.erase x).erase (-x)
      have hnx_mem : -x ∈ T.erase x := mem_erase.mpr ⟨hne, hnx⟩
      have hcard' : #T' + 2 = #T := by
        rw [card_erase_of_mem hnx_mem, card_erase_of_mem hx]
        have hpos : 2 ≤ #T := Finset.one_lt_card.mpr ⟨x, hx, -x, hnx, hne.symm⟩
        omega
      have hT'_0 : (0 : R) ∉ T' := fun h ↦ h0 (erase_subset _ _ (erase_subset _ _ h))
      have hT'_neg : ∀ y ∈ T', -y ∈ T' := by
        intro y hy
        rw [mem_erase, mem_erase] at hy
        refine mem_erase.mpr ⟨fun h ↦ hy.2.1 (neg_inj.mp h), mem_erase.mpr
          ⟨fun h ↦ hy.1 (by rw [← h, neg_neg]), hneg y hy.2.2⟩⟩
      obtain ⟨S', hS'_sub, hS'_disj, hS'_cov⟩ := ih #T' (by omega) T' rfl hT'_0 hT'_neg
      have hx_not : x ∉ S' := fun h ↦ (mem_erase.mp (mem_erase.mp (hS'_sub h)).2).1 rfl
      have hnx_not : -x ∉ S' := fun h ↦ (mem_erase.mp (hS'_sub h)).1 rfl
      refine ⟨insert x S', insert_subset_iff.mpr ⟨hx, fun y hy ↦
          erase_subset _ _ (erase_subset _ _ (hS'_sub hy))⟩, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [mem_image] at hy2
        rcases hy2 with ⟨z, hz, rfl⟩
        rw [mem_insert] at hy1 hz
        rcases hy1 with hy1 | hy1 <;> rcases hz with hz | hz
        · exact hne ((congrArg (-·) hz.symm).trans hy1)
        · exact hnx_not (by rwa [← neg_neg z, hy1] at hz)
        · exact hnx_not (hz ▸ hy1)
        · exact Finset.disjoint_left.mp hS'_disj hy1 (mem_image_of_mem _ hz)
      · ext y
        simp only [mem_union, mem_insert, mem_image]
        constructor
        · rintro ((rfl | hy) | ⟨z, (rfl | hz), rfl⟩)
          · exact hx
          · exact erase_subset _ _ (erase_subset _ _ (hS'_sub hy))
          · exact hnx
          · have hzT' : -z ∈ T' := by
              rw [← hS'_cov]
              exact mem_union_right _ (mem_image_of_mem _ hz)
            exact erase_subset _ _ (erase_subset _ _ hzT')
        · intro hy
          by_cases hyx : y = x
          · exact Or.inl (Or.inl hyx)
          · by_cases hynx : y = -x
            · exact Or.inr ⟨x, Or.inl rfl, hynx.symm⟩
            · have hyT' : y ∈ T' := mem_erase.mpr ⟨hynx, mem_erase.mpr ⟨hyx, hy⟩⟩
              rw [← hS'_cov, mem_union, mem_image] at hyT'
              rcases hyT' with hyS' | ⟨z, hz, rfl⟩
              · exact Or.inl (Or.inr hyS')
              · exact Or.inr ⟨z, Or.inr hz, rfl⟩

private lemma exists_half_finset_of_odd_card {R : Type*} [AddCommGroup R] [Fintype R]
    [DecidableEq R] {n : ℕ} (hcard : Fintype.card R = 2 * n + 1) :
    ∃ S : Finset R, (0 : R) ∉ S ∧ Disjoint S (S.image (-·)) ∧
      S ∪ S.image (-·) = (Finset.univ : Finset R).erase 0 ∧ #S = n := by
  let T : Finset R := (Finset.univ : Finset R).erase 0
  have hodd : Odd (Fintype.card R) := ⟨n, by omega⟩
  have hT_neg : ∀ x ∈ T, -x ∈ T := fun x hx ↦
    mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hx).1 (neg_eq_zero.mp h), mem_univ _⟩
  obtain ⟨S, hS_sub, hS_disj, hS_cov⟩ :=
    exists_half_finset_of_neg_closed hodd #T T rfl (notMem_erase 0 _) hT_neg
  have h0S : (0 : R) ∉ S := fun h ↦ notMem_erase 0 _ (hS_sub h)
  have hcard_eq : #S + #(S.image (-·)) = 2 * n := by
    rw [← card_union_of_disjoint hS_disj, hS_cov, card_erase_of_mem (mem_univ (0 : R)), card_univ,
      hcard]
    omega
  rw [card_image_of_injective S neg_injective] at hcard_eq
  exact ⟨S, h0S, hS_disj, hS_cov, by omega⟩

private lemma exists_seq_avoiding_zero_neg {F : Type*} [Field F] [Fintype F] :
    ∀ k : ℕ, 2 * k < Fintype.card F →
      ∃ c : Fin k → F, (∀ a, c a ≠ 0) ∧ ∀ a b, a ≠ b → c a ≠ c b ∧ c a ≠ -c b := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | succ k ih =>
    intro hk
    obtain ⟨c₀, hc₀_nz, hc₀_sep⟩ := ih (by omega)
    let forb : Finset F :=
      insert 0 (Finset.univ.image c₀ ∪ Finset.univ.image fun a ↦ -c₀ a)
    have hforb_card : #forb ≤ 2 * k + 1 := by
      have h1 : #forb ≤ 1 + #(Finset.univ.image c₀ ∪ Finset.univ.image fun a ↦ -c₀ a) :=
        (card_insert_le _ _).trans (by omega)
      have h2 : #(Finset.univ.image c₀ ∪ Finset.univ.image fun a ↦ -c₀ a) ≤
          #(Finset.univ.image c₀) + #(Finset.univ.image fun a ↦ -c₀ a) := card_union_le _ _
      have h3 : #(Finset.univ.image c₀) ≤ k := card_image_le.trans (by simp)
      have h4 : #(Finset.univ.image fun a ↦ -c₀ a) ≤ k := card_image_le.trans (by simp)
      omega
    have hlt : #forb < #(Finset.univ : Finset F) := by rw [card_univ]; omega
    obtain ⟨x, -, hx_forb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hx0 : x ≠ 0 := fun h ↦ hx_forb (mem_insert.mpr (Or.inl h))
    have hx_ne : ∀ a : Fin k, x ≠ c₀ a := fun a h ↦
      hx_forb (mem_insert.mpr (Or.inr (mem_union_left _
        (by simp [h]))))
    have hx_neg : ∀ a : Fin k, x ≠ -c₀ a := fun a h ↦
      hx_forb (mem_insert.mpr (Or.inr (mem_union_right _
        (by simp [h]))))
    refine ⟨Fin.snoc c₀ x, ?_, ?_⟩
    · intro a
      induction a using Fin.lastCases with
      | last => simpa using hx0
      | cast a => simpa using hc₀_nz a
    · intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => exact absurd rfl hab
        | cast b =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨hx_ne b, hx_neg b⟩
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨(hx_ne a).symm, fun h ↦ hx_neg a (by rw [h, neg_neg])⟩
        | cast b =>
          simp only [Fin.snoc_castSucc]
          exact hc₀_sep a b fun h ↦ hab (congrArg Fin.castSucc h)

private lemma exists_unit_diff_sum_seq {v k : ℕ} (hv : HasComponentsGt v (2 * k)) :
    ∃ c : Fin k → FiniteComponentRing v,
      (∀ a, IsUnit (c a)) ∧ ∀ a b, a ≠ b → IsUnit (c a - c b) ∧ IsUnit (c a + c b) := by
  classical
  have hv0 : v ≠ 0 := hv.1.ne'
  have hcomp : ∀ p : v.primeFactors,
      ∃ cp : Fin k → @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1),
        (∀ a, cp a ≠ 0) ∧ ∀ a b, a ≠ b → cp a ≠ cp b ∧ cp a ≠ -cp b := by
    intro p
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let F := GaloisField p.1 (v.factorization p.1)
    let : Fintype F := Fintype.ofFinite F
    have hfac : v.factorization p.1 ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2) hv0
        (Nat.dvd_of_mem_primeFactors p.2)).ne'
    have hcardF : Fintype.card F = p.1 ^ v.factorization p.1 := by
      rw [Fintype.card_eq_nat_card]; exact GaloisField.card p.1 (v.factorization p.1) hfac
    exact exists_seq_avoiding_zero_neg k (hcardF ▸ hv.2 p.1 p.2)
  let cp : ∀ p : v.primeFactors, Fin k →
      @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1) :=
    fun p ↦ Classical.choose (hcomp p)
  have hcp : ∀ p : v.primeFactors,
      (∀ a, cp p a ≠ 0) ∧ ∀ a b, a ≠ b → cp p a ≠ cp p b ∧ cp p a ≠ -cp p b :=
    fun p ↦ Classical.choose_spec (hcomp p)
  let c : Fin k → FiniteComponentRing v := fun a ↦ FiniteComponentRing.mk fun p ↦ cp p a
  refine ⟨c, fun a ↦ FiniteComponentRing.isUnit_iff.mpr fun p ↦ ?_, fun a b hab ↦ ⟨?_, ?_⟩⟩
  · simpa [c] using (hcp p).1 a
  · rw [FiniteComponentRing.isUnit_iff]
    intro p
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    rw [map_sub]
    exact sub_ne_zero.mpr ((hcp p).2 a b hab).1
  · rw [FiniteComponentRing.isUnit_iff]
    intro p
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    rw [map_add]
    exact fun h ↦ ((hcp p).2 a b hab).2 (eq_neg_of_add_eq_zero_left h)

private lemma existsUnique_bool_mem_S_mul_eq {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {S : Finset R} (hdisj : Disjoint S (S.image (-·)))
    (hcov : S ∪ S.image (-·) = (Finset.univ : Finset R).erase 0)
    {u : R} (hu : IsUnit u) {r : R} (hr : r ≠ 0) :
    ∃! p : Bool × ↥S, (if p.1 then u * p.2.1 else -(u * p.2.1)) = r := by
  obtain ⟨u₀, rfl⟩ := hu
  let x : R := ((u₀⁻¹ : Rˣ) : R) * r
  have hx0 : x ≠ 0 := by
    intro hx
    have hmul := congrArg ((u₀ : R) * ·) hx
    dsimp only [x] at hmul
    rw [mul_zero, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hmul
    exact hr hmul
  have hx_mem : x ∈ S ∪ S.image (-·) := by rw [hcov]; exact mem_erase.mpr ⟨hx0, mem_univ x⟩
  have hux : (u₀ : R) * x = r := by
    dsimp only [x]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have huniq : ∀ p q : Bool × ↥S,
      (if p.1 then (u₀ : R) * p.2.1 else -((u₀ : R) * p.2.1)) = r →
      (if q.1 then (u₀ : R) * q.2.1 else -((u₀ : R) * q.2.1)) = r → p = q := by
    intro p q hp hq
    have hcancel : ∀ b : Bool, ∀ s : R,
        ((u₀⁻¹ : Rˣ) : R) * (if b then (u₀ : R) * s else -((u₀ : R) * s)) =
          if b then s else -s := by
      intro b s
      cases b <;> simp [← mul_assoc, ← Units.val_mul]
    have hp' := congrArg (((u₀⁻¹ : Rˣ) : R) * ·) hp
    have hq' := congrArg (((u₀⁻¹ : Rˣ) : R) * ·) hq
    rw [hcancel] at hp' hq'
    have heq : (if p.1 then p.2.1 else -p.2.1) = if q.1 then q.2.1 else -q.2.1 :=
      hp'.trans hq'.symm
    rcases p with ⟨bp, ⟨sp, hsp⟩⟩; rcases q with ⟨bq, ⟨sq, hsq⟩⟩
    cases bp <;> cases bq
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_inj] at heq; subst heq; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact False.elim (Finset.disjoint_left.mp hdisj hsq (heq ▸ mem_image_of_mem _ hsp))
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact False.elim (Finset.disjoint_left.mp hdisj hsp (heq.symm ▸ mem_image_of_mem _ hsq))
    · simp only [↓reduceIte] at heq; subst heq; rfl
  rcases mem_union.mp hx_mem with hxS | hxNS
  · refine ⟨(true, ⟨x, hxS⟩), by simpa using hux, fun q hq ↦ huniq q (true, ⟨x, hxS⟩) hq ?_⟩
    simpa using hux
  · rcases mem_image.mp hxNS with ⟨y, hyS, hyx⟩
    have hny : (u₀ : R) * (-y) = r := by simpa [hyx] using hux
    have hyr : -((u₀ : R) * y) = r := by simpa [mul_neg] using hny
    exact ⟨(false, ⟨y, hyS⟩), by simpa using hyr, fun q hq ↦
      huniq q (false, ⟨y, hyS⟩) hq (by simpa using hyr)⟩

private lemma two_isUnit_finiteComponentRing_two_mul_add_one (n : ℕ) :
    IsUnit (2 : FiniteComponentRing (2 * n + 1)) := by
  rw [FiniteComponentRing.isUnit_iff]
  intro p
  let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  rw [map_ofNat]
  intro h2
  have hdvd2 : p.1 ∣ 2 :=
    (CharP.cast_eq_zero_iff (GaloisField p.1 ((2 * n + 1).factorization p.1)) p.1 2).mp h2
  have hp2 : p.1 = 2 :=
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors p.2) Nat.prime_two).mp hdvd2
  have hdvd_odd : p.1 ∣ 2 * n + 1 := Nat.dvd_of_mem_primeFactors p.2
  rw [hp2] at hdvd_odd
  omega

private lemma ofFn_snoc_finProd_eq {t n : ℕ} (k : Fin t → ℕ) (a : ℕ) :
    (List.ofFn (Fin.snoc (fun idx : Fin (t * n) ↦ k (finProdFinEquiv.symm idx).1) a) :
        Multiset ℕ) = n • (List.ofFn k : Multiset ℕ) + {a} := by
  rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change (List.ofFn fun idx : Fin (t * n) ↦ k (finProdFinEquiv.symm idx).1 : Multiset ℕ) + {a} =
    n • (List.ofFn k : Multiset ℕ) + {a}
  congr 1
  rw [List.ofFn_eq_map, ← Multiset.map_coe, List.ofFn_eq_map, ← Multiset.map_coe]
  have hfin : ∀ N : ℕ,
      (↑(List.finRange N) : Multiset (Fin N)) = (Finset.univ : Finset (Fin N)).val :=
    fun N ↦ by ext i; simp
  rw [hfin, hfin]
  have heq : (Finset.univ : Finset (Fin (t * n))).val.map finProdFinEquiv.symm =
      (Finset.univ : Finset (Fin t × Fin n)).val := by
    change (Finset.map finProdFinEquiv.symm.toEmbedding
      (Finset.univ : Finset (Fin (t * n)))).val = _
    rw [Finset.map_univ_equiv]
  rw [show ((Finset.univ : Finset (Fin (t * n))).val.map
      (fun idx ↦ k (finProdFinEquiv.symm idx).1)) =
      ((Finset.univ : Finset (Fin (t * n))).val.map finProdFinEquiv.symm).map (fun p ↦ k p.1) by
      rw [Multiset.map_map]; rfl, heq]
  ext m
  simp only [Multiset.count_map, Multiset.count_nsmul, ← Finset.filter_val, ← Finset.card_def]
  rw [show ((Finset.univ : Finset (Fin t × Fin n)).filter fun p ↦ m = k p.1) =
      ((Finset.univ : Finset (Fin t)).filter fun i ↦ m = k i) ×ˢ (Finset.univ : Finset (Fin n))
    from by ext ⟨i, j⟩; simp,
    Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma sum_bool_prod_eq_one_of_existsUnique {α : Type*} [Fintype α]
    {P : Bool → α → Prop} [∀ b a, Decidable (P b a)]
    (h : ∃! p : Bool × α, P p.1 p.2) :
    (∑ b : Bool, ∑ a : α, if P b a then 1 else 0) = 1 := by
  classical
  rw [← Fintype.sum_prod_type (f := fun p : Bool × α ↦ if P p.1 p.2 then 1 else 0)]
  obtain ⟨p₀, hp₀, huniq⟩ := h
  rw [Fintype.sum_eq_single p₀ fun p hp ↦ ite_eq_right fun hP ↦ hp (huniq p hP)]
  exact ite_eq_left hp₀

private lemma prod_mul_inv_eq_ofAdd {G R : Type*} [Group G] [AddCommGroup R]
    (b₁ b₂ : G) (x₁ x₂ : R) :
    (b₁, Multiplicative.ofAdd x₁) * (b₂, Multiplicative.ofAdd x₂)⁻¹ =
      (b₁ * b₂⁻¹, Multiplicative.ofAdd (x₁ - x₂)) := by
  ext <;> simp [sub_eq_add_neg]

private lemma mul_eq_zero_of_isUnit_left {R : Type*} [CommRing R] {u s : R}
    (hu : IsUnit u) (h : u * s = 0) : s = 0 := by
  obtain ⟨u₀, rfl⟩ := hu
  have := congrArg (((u₀⁻¹ : Rˣ) : R) * ·) h
  simpa [← mul_assoc, ← Units.val_mul] using this

/-- **Buratti's descendant theorem (multiplicative, indexed form)**:
given a multiplicative `(G, [k₁, …, kₜ], λ)`-HPDF and `n : ℕ` such that every prime-power
component of `2 * n + 1` exceeds `2 * max kᵢ`, the direct product
`G × Multiplicative (FiniteComponentRing (2 * n + 1))` of order `2 * λ * (2 * n + 1)` admits a
`([(2 * k₁)^n, …, (2 * kₜ)^n, 2 * λ], 2 * λ)`-PDF. -/
theorem buratti_isMulPDF_of_isMulHPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) (n : ℕ)
    (hcomp : HasComponentsGt (2 * n + 1) (2 * Finset.univ.sup k)) :
    Fintype.card (G × Multiplicative (FiniteComponentRing (2 * n + 1))) = 2 * l * (2 * n + 1) ∧
      ∃ C : Fin (t * n + 1) → Finset (G × Multiplicative (FiniteComponentRing (2 * n + 1))),
        IsMulPDF
          (Fin.snoc (fun idx : Fin (t * n) ↦ 2 * k (finProdFinEquiv.symm idx).1) (2 * l))
          (2 * l) C := by
  classical
  let R := FiniteComponentRing (2 * n + 1)
  have hcardR : Fintype.card R = 2 * n + 1 := fintypeCard_finiteComponentRing_two_mul_add_one n
  have hcardProd : Fintype.card (G × Multiplicative R) = 2 * l * (2 * n + 1) := by
    rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, hB.2, hcardR]
  obtain ⟨S, h0S, hdisjS, hcovS, hcardS⟩ := exists_half_finset_of_odd_card hcardR
  have hneS : ∀ s ∈ S, s ≠ 0 := fun s hs h0 ↦ h0S (h0 ▸ hs)
  have hnegS : ∀ s ∈ S, -s ≠ s := fun s hs h ↦
    Finset.disjoint_left.mp hdisjS hs (h ▸ mem_image_of_mem _ hs)
  let eS : Fin n ≃ ↥S := (S.equivFin.trans (finCongr hcardS)).symm
  have hc_ex : ∀ i : Fin t, ∃ c : Fin (k i) → R,
      (∀ a, IsUnit (c a)) ∧ ∀ a b, a ≠ b → IsUnit (c a - c b) ∧ IsUnit (c a + c b) := fun i ↦
    exists_unit_diff_sum_seq
      (hcomp.mono (Nat.mul_le_mul_left 2 (Finset.le_sup (Finset.mem_univ i))))
  let c : ∀ i : Fin t, Fin (k i) → R := fun i ↦ Classical.choose (hc_ex i)
  have hc_unit : ∀ i a, IsUnit (c i a) := fun i ↦ (Classical.choose_spec (hc_ex i)).1
  have hc_diff : ∀ i a b, a ≠ b → IsUnit (c i a - c i b) :=
    fun i a b hab ↦ ((Classical.choose_spec (hc_ex i)).2 a b hab).1
  have hc_sum : ∀ i a b, a ≠ b → IsUnit (c i a + c i b) :=
    fun i a b hab ↦ ((Classical.choose_spec (hc_ex i)).2 a b hab).2
  have h2_unit : IsUnit (2 : R) := two_isUnit_finiteComponentRing_two_mul_add_one n
  let b : ∀ i : Fin t, Fin (k i) ≃ ↥(B i) :=
    fun i ↦ ((B i).equivFin.trans (finCongr (hB.1.1.1 i))).symm
  let σ : Bool → R → R := fun sg x ↦ if sg then x else -x
  let blockMap (i : Fin t) (s : ↥S) : Fin (k i) × Bool → G × Multiplicative R :=
    fun p ↦ ((b i p.1).1, Multiplicative.ofAdd (σ p.2 (c i p.1 * s.1)))
  have hblockInj : ∀ i s, Function.Injective (blockMap i s) := by
    intro i s ⟨a₁, sg₁⟩ ⟨a₂, sg₂⟩ h
    have ha : a₁ = a₂ := (b i).injective (Subtype.ext (congrArg Prod.fst h))
    subst ha
    have hsnd : σ sg₁ (c i a₁ * s.1) = σ sg₂ (c i a₁ * s.1) :=
      Multiplicative.ofAdd.injective (congrArg Prod.snd h)
    refine Prod.ext rfl ?_
    cases sg₁ <;> cases sg₂ <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at hsnd ⊢
    · exact False.elim <| hnegS s.1 s.2 <|
        eq_of_sub_eq_zero <| mul_eq_zero_of_isUnit_left (hc_unit i a₁) (by
          rw [mul_sub, mul_neg, sub_eq_add_neg]; linear_combination hsnd)
    · exact False.elim <| hnegS s.1 s.2 <|
        eq_of_sub_eq_zero <| mul_eq_zero_of_isUnit_left (hc_unit i a₁) (by
          rw [mul_sub, mul_neg, sub_eq_add_neg]; linear_combination -hsnd)
  let Cpair (i : Fin t) (s : ↥S) : Finset (G × Multiplicative R) :=
    Finset.univ.image (blockMap i s)
  let Cstar : Finset (G × Multiplicative R) :=
    Finset.univ.image fun g : G ↦ (g, (1 : Multiplicative R))
  let C₀ : Fin (t * n) → Finset (G × Multiplicative R) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    Cpair p.1 (eS p.2)
  let C : Fin (t * n + 1) → Finset (G × Multiplicative R) := Fin.snoc C₀ Cstar
  let k' : Fin (t * n + 1) → ℕ :=
    Fin.snoc (fun idx : Fin (t * n) ↦ 2 * k (finProdFinEquiv.symm idx).1) (2 * l)
  have hCstar_card : #Cstar = 2 * l := by
    rw [Finset.card_image_of_injective _ fun g₁ g₂ h ↦ congrArg Prod.fst h, card_univ, hB.2]
  have hCpair_card : ∀ i s, #(Cpair i s) = 2 * k i := by
    intro i s
    rw [Finset.card_image_of_injective _ (hblockInj i s), card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hmem_Cstar : ∀ g r, (g, Multiplicative.ofAdd r) ∈ Cstar ↔ r = 0 := by
    intro g r
    simp only [Cstar, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨g', -, hr⟩; exact (Multiplicative.ofAdd.injective (by simpa using hr)).symm
    · rintro rfl; exact ⟨g, rfl, rfl⟩
  have hmem_Cpair_ne : ∀ {i s g r}, (g, Multiplicative.ofAdd r) ∈ Cpair i s → g ∈ B i ∧ r ≠ 0 := by
    intro i s g r hmem
    rcases mem_image.mp hmem with ⟨⟨a, sg⟩, -, h⟩
    have hg : (b i a).1 = g := congrArg Prod.fst h
    have hr : σ sg (c i a * s.1) = r := Multiplicative.ofAdd.injective (congrArg Prod.snd h)
    refine ⟨hg ▸ (b i a).2, fun hr0 ↦ hneS s.1 s.2 ?_⟩
    rw [hr0] at hr
    exact mul_eq_zero_of_isUnit_left (hc_unit i a) (by
      cases sg <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at hr
      · simpa using neg_eq_zero.mp hr
      · exact hr)
  have hsizes : ∀ idx, #(C idx) = k' idx := by
    intro idx
    induction idx using Fin.lastCases with
    | last => simpa [C, k'] using hCstar_card
    | cast idx => simpa [C, k', C₀] using hCpair_card _ _
  have hne : ∀ idx, (C idx).Nonempty := by
    intro idx
    rw [← Finset.card_pos, hsizes idx]
    induction idx using Fin.lastCases with
    | last =>
      have : 0 < l := by have := Fintype.card_pos (α := G); rw [hB.2] at this; omega
      simp only [k', Fin.snoc_last]; omega
    | cast idx =>
      have hkpos : 0 < k (finProdFinEquiv.symm idx).1 := by
        rw [← hB.1.1.1 _, Finset.card_pos]; exact hB.1.2.1 _
      simp only [k', Fin.snoc_castSucc]; omega
  have hdisj : Pairwise fun idx₁ idx₂ ↦ Disjoint (C idx₁) (C idx₂) := by
    intro idx₁ idx₂ hne12
    rw [Finset.disjoint_left]
    rintro ⟨g, x⟩ h1 h2
    have hx_eq : Multiplicative.ofAdd (Multiplicative.toAdd x) = x := rfl
    set r := Multiplicative.toAdd x
    have h1' : (g, Multiplicative.ofAdd r) ∈ C idx₁ := hx_eq ▸ h1
    have h2' : (g, Multiplicative.ofAdd r) ∈ C idx₂ := hx_eq ▸ h2
    dsimp only [C] at h1' h2'
    induction idx₁ using Fin.lastCases with
    | last =>
      induction idx₂ using Fin.lastCases with
      | last => exact hne12 rfl
      | cast j₂ =>
        rw [Fin.snoc_last] at h1'; rw [Fin.snoc_castSucc] at h2'
        exact (hmem_Cpair_ne h2').2 ((hmem_Cstar g r).mp h1')
    | cast j₁ =>
      induction idx₂ using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc] at h1'; rw [Fin.snoc_last] at h2'
        exact (hmem_Cpair_ne h1').2 ((hmem_Cstar g r).mp h2')
      | cast j₂ =>
        rw [Fin.snoc_castSucc] at h1' h2'
        dsimp only [C₀] at h1' h2'
        have hr0 : r ≠ 0 := (hmem_Cpair_ne h1').2
        generalize hpq₁ : finProdFinEquiv.symm j₁ = pq₁ at h1'
        generalize hpq₂ : finProdFinEquiv.symm j₂ = pq₂ at h2'
        rcases pq₁ with ⟨p₁, q₁⟩
        rcases pq₂ with ⟨p₂, q₂⟩
        rcases mem_image.mp h1' with ⟨⟨a₁, sg₁⟩, -, heq1⟩
        rcases mem_image.mp h2' with ⟨⟨a₂, sg₂⟩, -, heq2⟩
        have hg1 : (b p₁ a₁).1 = g := congrArg Prod.fst heq1
        have hg2 : (b p₂ a₂).1 = g := congrArg Prod.fst heq2
        have hi_eq : p₁ = p₂ := by
          by_contra hne_i
          exact Finset.disjoint_left.mp (hB.1.2.2.1 hne_i) (hg1 ▸ (b _ a₁).2) (hg2 ▸ (b _ a₂).2)
        subst hi_eq
        have ha_eq : a₁ = a₂ := (b p₁).injective (Subtype.ext (hg1.trans hg2.symm))
        subst ha_eq
        have hr1 : σ sg₁ (c p₁ a₁ * (eS q₁).1) = r :=
          Multiplicative.ofAdd.injective (congrArg Prod.snd heq1)
        have hr2 : σ sg₂ (c p₁ a₁ * (eS q₂).1) = r :=
          Multiplicative.ofAdd.injective (congrArg Prod.snd heq2)
        have hpair : (sg₁, eS q₁) = (sg₂, eS q₂) :=
          (existsUnique_bool_mem_S_mul_eq hdisjS hcovS (hc_unit p₁ a₁) hr0).unique
            (by cases sg₁ <;> simpa [σ] using hr1)
            (by cases sg₂ <;> simpa [σ] using hr2)
        have hq_eq : q₁ = q₂ := eS.injective (congrArg Prod.snd hpair)
        subst hq_eq
        exact hne12 (congrArg Fin.castSucc (finProdFinEquiv.symm.injective (hpq₁.trans hpq₂.symm)))
  have hcov : Finset.univ.biUnion C = Finset.univ := by
    ext ⟨g, x⟩
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    set r := Multiplicative.toAdd x
    have hx_eq : (g, Multiplicative.ofAdd r) = (g, x) := rfl
    by_cases hr0 : r = 0
    · refine ⟨Fin.last (t * n), ?_⟩
      dsimp only [C]
      rw [Fin.snoc_last, ← hx_eq]
      exact (hmem_Cstar g r).mpr hr0
    · have hgU : g ∈ Finset.univ.biUnion B := by rw [hB.1.2.2.2]; exact mem_univ g
      rcases mem_biUnion.mp hgU with ⟨i, -, hgB⟩
      let a : Fin (k i) := (b i).symm ⟨g, hgB⟩
      have hba : (b i a).1 = g := by simp [a]
      obtain ⟨⟨sg, s⟩, hs_eq, -⟩ :=
        existsUnique_bool_mem_S_mul_eq hdisjS hcovS (hc_unit i a) hr0
      refine ⟨(finProdFinEquiv (i, eS.symm s)).castSucc, ?_⟩
      dsimp only [C]
      rw [Fin.snoc_castSucc]
      dsimp only [C₀]
      rw [finProdFinEquiv.symm_apply_apply, eS.apply_symm_apply]
      refine mem_image.mpr ⟨(a, sg), mem_univ _, ?_⟩
      rw [← hx_eq]
      refine Prod.ext hba (congrArg Multiplicative.ofAdd ?_)
      cases sg <;> simpa [σ] using hs_eq
  have hdiff : ∀ z : G × Multiplicative R, z ≠ 1 →
      (∑ idx, Finset.mulDiffCount (C idx) (C idx) z) = 2 * l := by
    rintro ⟨g, x⟩ hz1
    set r := Multiplicative.toAdd x
    have hzx : (g, Multiplicative.ofAdd r) = (g, x) := rfl
    rw [← hzx, Fin.sum_univ_castSucc]
    simp only [C, Fin.snoc_castSucc, Fin.snoc_last]
    have hsumC0 : (∑ idx : Fin (t * n),
        Finset.mulDiffCount (C₀ idx) (C₀ idx) (g, Multiplicative.ofAdd r)) =
        ∑ i : Fin t, ∑ s : ↥S,
          Finset.mulDiffCount (Cpair i s) (Cpair i s) (g, Multiplicative.ofAdd r) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun p : Fin t × Fin n ↦
          Finset.mulDiffCount (Cpair p.1 (eS p.2)) (Cpair p.1 (eS p.2))
            (g, Multiplicative.ofAdd r)) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Fintype.sum_equiv eS _
        (fun s : ↥S ↦ Finset.mulDiffCount (Cpair i s) (Cpair i s) (g, Multiplicative.ofAdd r))
        (fun _ ↦ rfl)
    have hCpair_count : ∀ i s,
        Finset.mulDiffCount (Cpair i s) (Cpair i s) (g, Multiplicative.ofAdd r) =
          ∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i), ∑ sg₁ : Bool, ∑ sg₂ : Bool,
            if (b i a₁).1 * (b i a₂).1⁻¹ = g ∧
                σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0 := by
      intro i s
      rw [Finset.mulDiffCount_def]
      have hcard_bij : #((Cpair i s ×ˢ Cpair i s).filter fun p ↦
            p.1 * p.2⁻¹ = (g, Multiplicative.ofAdd r)) =
          #((Finset.univ : Finset ((Fin (k i) × Bool) × (Fin (k i) × Bool))).filter fun q ↦
            (b i q.1.1).1 * (b i q.2.1).1⁻¹ = g ∧
              σ q.1.2 (c i q.1.1 * s.1) - σ q.2.2 (c i q.2.1 * s.1) = r) := by
        symm
        refine Finset.card_bij (fun q _ ↦ (blockMap i s q.1, blockMap i s q.2)) ?_ ?_ ?_
        · intro q hq
          rw [mem_filter] at hq
          refine mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_image_of_mem _ (mem_univ q.1), mem_image_of_mem _ (mem_univ q.2)⟩, ?_⟩
          dsimp only [blockMap]
          rw [prod_mul_inv_eq_ofAdd, hq.2.1, hq.2.2]
        · intro q₁ _ q₂ _ h
          injection h with h1 h2
          exact Prod.ext (hblockInj i s h1) (hblockInj i s h2)
        · rintro ⟨u₁, u₂⟩ hu
          rw [mem_filter, mem_product] at hu
          rcases mem_image.mp hu.1.1 with ⟨q₁, -, rfl⟩
          rcases mem_image.mp hu.1.2 with ⟨q₂, -, rfl⟩
          have heq : (b i q₁.1).1 * (b i q₂.1).1⁻¹ = g ∧
              σ q₁.2 (c i q₁.1 * s.1) - σ q₂.2 (c i q₂.1 * s.1) = r := by
            have hmul := hu.2
            dsimp only [blockMap] at hmul
            rw [prod_mul_inv_eq_ofAdd] at hmul
            exact ⟨congrArg Prod.fst hmul,
              Multiplicative.ofAdd.injective (congrArg Prod.snd hmul)⟩
          exact ⟨(q₁, q₂), mem_filter.mpr ⟨mem_univ _, heq⟩, rfl⟩
      rw [hcard_bij, Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    have hsum_swap : ∀ i : Fin t,
        (∑ s : ↥S, Finset.mulDiffCount (Cpair i s) (Cpair i s) (g, Multiplicative.ofAdd r)) =
          ∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
            if (b i a₁).1 * (b i a₂).1⁻¹ = g then
              ∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0
            else 0 := by
      intro i
      simp_rw [hCpair_count]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      by_cases hg : (b i a₁).1 * (b i a₂).1⁻¹ = g
      · simp [hg]
      · simp [hg]
    have hCstar_count : Finset.mulDiffCount Cstar Cstar (g, Multiplicative.ofAdd r) =
        if r = 0 then 2 * l else 0 := by
      rw [Finset.mulDiffCount_def]
      by_cases hr0 : r = 0
      · rw [ite_eq_left hr0, ← hB.2, ← Finset.card_univ]
        refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
        · exact fun p _ ↦ mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          rw [mem_filter, mem_product] at hp₁ hp₂
          have hp1_snd : p₁.1.2 = 1 := by
            rcases mem_image.mp hp₁.1.1 with ⟨a, -, ha⟩; exact (congrArg Prod.snd ha).symm
          have hp2_snd : p₂.1.2 = 1 := by
            rcases mem_image.mp hp₂.1.1 with ⟨a, -, ha⟩; exact (congrArg Prod.snd ha).symm
          have h1 : p₁.1 = p₂.1 := Prod.ext h (hp1_snd.trans hp2_snd.symm)
          have hp1_mul : p₁.1 * p₁.2⁻¹ = (g, 1) := by simpa [hr0] using hp₁.2
          have hp2_mul : p₂.1 * p₂.2⁻¹ = (g, 1) := by simpa [hr0] using hp₂.2
          have h2 : p₁.2 = p₂.2 :=
            inv_injective (mul_left_cancel ((congrArg (· * p₁.2⁻¹) h1).symm.trans
              (hp1_mul.trans hp2_mul.symm)))
          exact Prod.ext h1 h2
        · intro a _
          refine ⟨((a, 1), (g⁻¹ * a, 1)), mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_image_of_mem _ (mem_univ a), mem_image_of_mem _ (mem_univ (g⁻¹ * a))⟩, ?_⟩, rfl⟩
          ext <;> simp [hr0]
      · rw [ite_eq_right hr0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u₁, u₂⟩ hu hmul
        rw [mem_product] at hu
        rcases mem_image.mp hu.1 with ⟨a₁, -, rfl⟩
        rcases mem_image.mp hu.2 with ⟨a₂, -, rfl⟩
        have h1 : (1 : Multiplicative R) = Multiplicative.ofAdd r := by
          simpa using congrArg Prod.snd hmul
        exact hr0 (Multiplicative.ofAdd.injective (by simpa [← ofAdd_zero] using h1.symm))
    rw [hsumC0, Finset.sum_congr rfl fun i _ ↦ hsum_swap i, hCstar_count]
    by_cases hg1 : g = 1
    · subst hg1
      have hr0 : r ≠ 0 := fun hr ↦ hz1 (by rw [← hzx, hr, ofAdd_zero]; rfl)
      rw [ite_eq_right hr0, add_zero]
      have hterm : ∀ i : Fin t,
          (∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
            if (b i a₁).1 * (b i a₂).1⁻¹ = 1 then
              ∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0
            else 0) = k i := by
        intro i
        have hinner : ∀ a₁ : Fin (k i),
            (∑ a₂ : Fin (k i), if (b i a₁).1 * (b i a₂).1⁻¹ = 1 then
              ∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0
            else 0) = 1 := by
          intro a₁
          have hcond : ∀ a₂ : Fin (k i),
              ((b i a₁).1 * (b i a₂).1⁻¹ = 1) ↔ a₂ = a₁ := fun a₂ ↦ by
            rw [mul_inv_eq_one, eq_comm, Subtype.ext_iff.symm, (b i).injective.eq_iff]
          rw [Finset.sum_eq_single a₁
            (fun a₂ _ hne ↦ ite_eq_right fun h ↦ absurd ((hcond a₂).mp h) hne)
            (fun h ↦ absurd (mem_univ a₁) h), ite_eq_left (mul_inv_cancel _)]
          have hbool : ∀ s : ↥S,
              (∑ sg₁ : Bool, ∑ sg₂ : Bool,
                if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₁ * s.1) = r then 1 else 0) =
              ∑ sg : Bool, if (if sg then (2 * c i a₁) * s.1 else -((2 * c i a₁) * s.1)) = r
                then 1 else 0 := by
            intro s
            rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
            have hz1' : σ true (c i a₁ * s.1) - σ true (c i a₁ * s.1) ≠ r := by simp [σ, hr0.symm]
            have hz2' : σ false (c i a₁ * s.1) - σ false (c i a₁ * s.1) ≠ r := by
              simp [σ, hr0.symm]
            rw [ite_eq_right hz1', ite_eq_right hz2', zero_add, add_zero]
            simp only [σ, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add, neg_sub_left,
              ← two_mul, mul_assoc]
          simp_rw [hbool]
          rw [Finset.sum_comm]
          exact sum_bool_prod_eq_one_of_existsUnique
            (existsUnique_bool_mem_S_mul_eq hdisjS hcovS (h2_unit.mul (hc_unit i a₁)) hr0)
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      exact hB.1.sum_eq_card.trans hB.2
    · by_cases hr0 : r = 0
      · rw [ite_eq_left hr0]
        simp_rw [hr0]
        have hzero : ∀ i : Fin t,
            (∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
              if (b i a₁).1 * (b i a₂).1⁻¹ = g then
                ∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                  if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = 0 then 1 else 0
              else 0) = 0 := fun i ↦ by
          refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
          split_ifs with hg
          · have ha_ne : a₁ ≠ a₂ := fun h ↦ by
              subst h; rw [mul_inv_cancel] at hg; exact hg1 hg.symm
            refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun sg₁ _ ↦
              Finset.sum_eq_zero fun sg₂ _ ↦ ite_eq_right fun h0 ↦ absurd ?_ (hneS s.1 s.2)
            cases sg₁ <;> cases sg₂ <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at h0
            · exact mul_eq_zero_of_isUnit_left (hc_diff i a₁ a₂ ha_ne) (by linear_combination -h0)
            · exact mul_eq_zero_of_isUnit_left (hc_sum i a₁ a₂ ha_ne) (by linear_combination -h0)
            · exact mul_eq_zero_of_isUnit_left (hc_sum i a₁ a₂ ha_ne) (by linear_combination h0)
            · exact mul_eq_zero_of_isUnit_left (hc_diff i a₁ a₂ ha_ne) (by linear_combination h0)
          · rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hzero i, Finset.sum_const_zero, zero_add]
      · rw [ite_eq_right hr0, add_zero]
        have hterm : ∀ i : Fin t,
            (∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
              if (b i a₁).1 * (b i a₂).1⁻¹ = g then
                ∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                  if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0
              else 0) = 2 * Finset.mulDiffCount (B i) (B i) g := by
          intro i
          have hpair : ∀ a₁ a₂ : Fin (k i), a₁ ≠ a₂ →
              (∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0) = 2 := by
            intro a₁ a₂ hne_a
            have hsplit : ∀ s : ↥S,
                (∑ sg₁ : Bool, ∑ sg₂ : Bool,
                  if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0) =
                (∑ sg : Bool, if (if sg then (c i a₁ - c i a₂) * s.1
                  else -((c i a₁ - c i a₂) * s.1)) = r then 1 else 0) +
                (∑ sg : Bool, if (if sg then (c i a₁ + c i a₂) * s.1
                  else -((c i a₁ + c i a₂) * s.1)) = r then 1 else 0) := by
              intro s
              simp only [Fintype.sum_bool, σ, Bool.false_eq_true, ↓reduceIte,
                sub_neg_eq_add, neg_sub_left]
              rw [show c i a₁ * s.1 - c i a₂ * s.1 = (c i a₁ - c i a₂) * s.1 by ring,
                show c i a₁ * s.1 + c i a₂ * s.1 = (c i a₁ + c i a₂) * s.1 by ring,
                show -(c i a₂ * s.1 + c i a₁ * s.1) = -((c i a₁ + c i a₂) * s.1) by ring,
                show -(c i a₁ * s.1) + c i a₂ * s.1 = -((c i a₁ - c i a₂) * s.1) by ring]
              ring
            simp_rw [hsplit, Finset.sum_add_distrib]
            have h1 : (∑ s : ↥S, ∑ sg : Bool,
                if (if sg then (c i a₁ - c i a₂) * s.1
                  else -((c i a₁ - c i a₂) * s.1)) = r then 1 else 0) = 1 := by
              rw [Finset.sum_comm]
              exact sum_bool_prod_eq_one_of_existsUnique
                (existsUnique_bool_mem_S_mul_eq hdisjS hcovS (hc_diff i a₁ a₂ hne_a) hr0)
            have h2 : (∑ s : ↥S, ∑ sg : Bool,
                if (if sg then (c i a₁ + c i a₂) * s.1
                  else -((c i a₁ + c i a₂) * s.1)) = r then 1 else 0) = 1 := by
              rw [Finset.sum_comm]
              exact sum_bool_prod_eq_one_of_existsUnique
                (existsUnique_bool_mem_S_mul_eq hdisjS hcovS (hc_sum i a₁ a₂ hne_a) hr0)
            rw [h1, h2]
          have hcong : (∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
              if (b i a₁).1 * (b i a₂).1⁻¹ = g then
                ∑ s : ↥S, ∑ sg₁ : Bool, ∑ sg₂ : Bool,
                  if σ sg₁ (c i a₁ * s.1) - σ sg₂ (c i a₂ * s.1) = r then 1 else 0
              else 0) =
              ∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
                if (b i a₁).1 * (b i a₂).1⁻¹ = g then 2 else 0 := by
            refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
            split_ifs with hg
            · have ha_ne : a₁ ≠ a₂ := fun h ↦ by
                subst h; rw [mul_inv_cancel] at hg; exact hg1 hg.symm
              exact hpair a₁ a₂ ha_ne
            · rfl
          rw [hcong]
          have hmulDiff : Finset.mulDiffCount (B i) (B i) g =
              ∑ a₁ : Fin (k i), ∑ a₂ : Fin (k i),
                if (b i a₁).1 * (b i a₂).1⁻¹ = g then 1 else 0 := by
            rw [Finset.mulDiffCount_def]
            have hcard : #((B i ×ˢ B i).filter fun p ↦ p.1 * p.2⁻¹ = g) =
                #((Finset.univ : Finset (Fin (k i) × Fin (k i))).filter fun a ↦
                  (b i a.1).1 * (b i a.2).1⁻¹ = g) := by
              symm
              refine Finset.card_bij (fun a _ ↦ ((b i a.1).1, (b i a.2).1)) ?_ ?_ ?_
              · intro a ha
                rw [mem_filter] at ha
                exact mem_filter.mpr ⟨mem_product.mpr ⟨(b i a.1).2, (b i a.2).2⟩, ha.2⟩
              · intro a₁ _ a₂ _ h
                injection h with h1 h2
                exact Prod.ext ((b i).injective (Subtype.ext h1)) ((b i).injective (Subtype.ext h2))
              · rintro ⟨x₁, x₂⟩ hx
                rw [mem_filter, mem_product] at hx
                refine ⟨((b i).symm ⟨x₁, hx.1.1⟩, (b i).symm ⟨x₂, hx.1.2⟩),
                  mem_filter.mpr ⟨mem_univ _, by simpa using hx.2⟩, by simp⟩
            rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
          rw [hmulDiff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ ↦ by split_ifs <;> simp
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hB.1.1.2 g hg1]
  exact ⟨hcardProd, C, ⟨⟨hsizes, hdiff⟩, hne, hdisj, hcov⟩⟩

/-- **Buratti's descendant theorem (`Finpartition`, multiplicative)**:
under the hypotheses of `buratti_isMulPDF_of_isMulHPDF`, `G × Multiplicative (FiniteComponentRing
(2 * n + 1))` admits a `Finpartition` realizing a
`(2 * λ * (2 * n + 1), [(2 * k₁)^n, …, (2 * kₜ)^n, 2 * λ], 2 * λ)`-PDF. -/
theorem buratti_isMulPDFOfSizes_of_isMulHPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) (n : ℕ)
    (hcomp : HasComponentsGt (2 * n + 1) (2 * Finset.univ.sup k)) :
    Fintype.card (G × Multiplicative (FiniteComponentRing (2 * n + 1))) = 2 * l * (2 * n + 1) ∧
      ∃ P : Finpartition
          (Finset.univ : Finset (G × Multiplicative (FiniteComponentRing (2 * n + 1)))),
        IsMulPDFOfSizes
          (n • (List.ofFn (fun i ↦ 2 * k i) : Multiset ℕ) + {2 * l}) (2 * l) P := by
  obtain ⟨hcard, C, hC⟩ := buratti_isMulPDF_of_isMulHPDF hB n hcomp
  refine ⟨hcard, hC.toFinpartition, ?_⟩
  have hP := hC.isMulPDFOfSizes_toFinpartition
  rwa [ofFn_snoc_finProd_eq (fun i ↦ 2 * k i) (2 * l)] at hP

private lemma hasComponentsGt_sup {K : Multiset ℕ} {v t l : ℕ} {k : Fin t → ℕ}
    (hk : (List.ofFn k : Multiset ℕ) = K) (hsum : (∑ i, k i) = 2 * l) (hl : 0 < l)
    (hcomp : ∀ m ∈ K, HasComponentsGt v (2 * m)) :
    HasComponentsGt v (2 * Finset.univ.sup k) := by
  by_cases ht : t = 0
  · subst ht; simp at hsum; omega
  · have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero ht⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin t)) hne k
    rw [hi]
    refine hcomp (k i) ?_
    rw [← hk, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩

/-- **Buratti's descendant theorem (`Finpartition` input, multiplicative)**:
starts from `IsMulHPDFOfSizes K l P` where every component of `2 * n + 1` exceeds twice the
maximum block size in `K`. -/
theorem buratti_isMulPDFOfSizes_of_isMulHPDFOfSizes {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) (n : ℕ)
    (hcomp : ∀ m ∈ K, HasComponentsGt (2 * n + 1) (2 * m)) :
    Fintype.card (G × Multiplicative (FiniteComponentRing (2 * n + 1))) = 2 * l * (2 * n + 1) ∧
      ∃ Q : Finpartition
          (Finset.univ : Finset (G × Multiplicative (FiniteComponentRing (2 * n + 1)))),
        IsMulPDFOfSizes (n • (K.map (2 * ·)) + {2 * l}) (2 * l) Q := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isMulHPDF
  have hpos : 0 < l := by have := Fintype.card_pos (α := G); rw [hB.2] at this; omega
  have hcomp_sup := hasComponentsGt_sup hk (hB.1.sum_eq_card.trans hB.2) hpos hcomp
  obtain ⟨hcard, Q, hQ⟩ := buratti_isMulPDFOfSizes_of_isMulHPDF hB n hcomp_sup
  refine ⟨hcard, Q, ?_⟩
  rw [show (List.ofFn (fun i ↦ 2 * k i) : Multiset ℕ) = (List.ofFn k : Multiset ℕ).map (2 * ·) by
    rw [Multiset.map_coe, List.map_ofFn]; rfl, hk] at hQ
  exact hQ

private def prodAddToMulProdEquiv (G R : Type*) [AddGroup G] [AddCommGroup R] :
    Multiplicative (G × R) ≃* Multiplicative G × Multiplicative R where
  toFun p := (Multiplicative.ofAdd p.toAdd.1, Multiplicative.ofAdd p.toAdd.2)
  invFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **Buratti's descendant theorem (additive, indexed form)**:
additive counterpart of `buratti_isMulPDF_of_isMulHPDF` on `G × FiniteComponentRing (2 * n + 1)`. -/
theorem buratti_isPDF_of_isHPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) (n : ℕ)
    (hcomp : HasComponentsGt (2 * n + 1) (2 * Finset.univ.sup k)) :
    Fintype.card (G × FiniteComponentRing (2 * n + 1)) = 2 * l * (2 * n + 1) ∧
      ∃ C : Fin (t * n + 1) → Finset (G × FiniteComponentRing (2 * n + 1)),
        IsPDF
          (Fin.snoc (fun idx : Fin (t * n) ↦ 2 * k (finProdFinEquiv.symm idx).1) (2 * l))
          (2 * l) C := by
  classical
  obtain ⟨hcardM, CM, hCM⟩ :=
    buratti_isMulPDF_of_isMulHPDF (isMulHPDF_map_ofAdd_iff.mpr hB) n hcomp
  let e := prodAddToMulProdEquiv G (FiniteComponentRing (2 * n + 1))
  let CM' : Fin (t * n + 1) → Finset (Multiplicative (G × FiniteComponentRing (2 * n + 1))) :=
    fun idx ↦ (CM idx).map e.symm.toEmbedding
  have hCM' : IsMulPDF
      (Fin.snoc (fun idx : Fin (t * n) ↦ 2 * k (finProdFinEquiv.symm idx).1) (2 * l))
      (2 * l) CM' := (isMulPDF_map_mulEquiv_iff e.symm).mpr hCM
  let C : Fin (t * n + 1) → Finset (G × FiniteComponentRing (2 * n + 1)) :=
    fun idx ↦ (CM' idx).map Multiplicative.toAdd.toEmbedding
  have hC_map : (fun idx ↦ (C idx).map Multiplicative.ofAdd.toEmbedding) = CM' := by
    ext idx x; simp [C]
  refine ⟨?_, C, isMulPDF_map_ofAdd_iff.mp (hC_map ▸ hCM')⟩
  have he1 : Fintype.card (G × FiniteComponentRing (2 * n + 1)) =
      Fintype.card (Multiplicative G × Multiplicative (FiniteComponentRing (2 * n + 1))) :=
    Fintype.card_congr (Equiv.prodCongr Multiplicative.ofAdd Multiplicative.ofAdd)
  exact he1.trans hcardM

/-- **Buratti's descendant theorem (`Finpartition`, additive)**:
additive `Finpartition` counterpart of `buratti_isMulPDFOfSizes_of_isMulHPDF`. -/
theorem buratti_isPDFOfSizes_of_isHPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) (n : ℕ)
    (hcomp : HasComponentsGt (2 * n + 1) (2 * Finset.univ.sup k)) :
    Fintype.card (G × FiniteComponentRing (2 * n + 1)) = 2 * l * (2 * n + 1) ∧
      ∃ P : Finpartition (Finset.univ : Finset (G × FiniteComponentRing (2 * n + 1))),
        IsPDFOfSizes
          (n • (List.ofFn (fun i ↦ 2 * k i) : Multiset ℕ) + {2 * l}) (2 * l) P := by
  obtain ⟨hcard, C, hC⟩ := buratti_isPDF_of_isHPDF hB n hcomp
  refine ⟨hcard, hC.toFinpartition, ?_⟩
  have hP := hC.isPDFOfSizes_toFinpartition
  rwa [ofFn_snoc_finProd_eq (fun i ↦ 2 * k i) (2 * l)] at hP

/-- **Buratti's descendant theorem (`Finpartition` input, additive)**:
additive `Finpartition`-to-`Finpartition` counterpart of
`buratti_isMulPDFOfSizes_of_isMulHPDFOfSizes`. -/
theorem buratti_isPDFOfSizes_of_isHPDFOfSizes {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) (n : ℕ)
    (hcomp : ∀ m ∈ K, HasComponentsGt (2 * n + 1) (2 * m)) :
    Fintype.card (G × FiniteComponentRing (2 * n + 1)) = 2 * l * (2 * n + 1) ∧
      ∃ Q : Finpartition (Finset.univ : Finset (G × FiniteComponentRing (2 * n + 1))),
        IsPDFOfSizes (n • (K.map (2 * ·)) + {2 * l}) (2 * l) Q := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isHPDF
  have hpos : 0 < l := by have := Fintype.card_pos (α := G); rw [hB.2] at this; omega
  have hcomp_sup := hasComponentsGt_sup hk (hB.1.sum_eq_card.trans hB.2) hpos hcomp
  obtain ⟨hcard, Q, hQ⟩ := buratti_isPDFOfSizes_of_isHPDF hB n hcomp_sup
  refine ⟨hcard, Q, ?_⟩
  rw [show (List.ofFn (fun i ↦ 2 * k i) : Multiset ℕ) = (List.ofFn k : Multiset ℕ).map (2 * ·) by
    rw [Multiset.map_coe, List.map_ofFn]; rfl, hk] at hQ
  exact hQ

end BurattiConstruction

section DescendantCorollaries

private lemma not_hasComponentsGt_of_le {v m : ℕ} (hv1 : 1 < v) (hvm : v ≤ m) :
    ¬ HasComponentsGt v m := by
  intro ⟨_, h⟩
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hv1.ne'
  have hp_mem : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
  have hle : p ^ v.factorization p ≤ v := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd v p)
  have hgt := h p hp_mem
  omega

private lemma not_hasComponentsGt_mul_primes (p q : ℕ) {m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpm : p ≤ m) : ¬ HasComponentsGt (p * q) m := by
  intro ⟨_, h⟩
  have hmem : p ∈ (p * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p q, (mul_pos hp.pos hq.pos).ne'⟩
  have hfac : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hp.factorization, hq.factorization]
    simp [hpq]
  have hlt := h p hmem
  rw [hfac, pow_one] at hlt
  omega

/-- Indexed family of the three non-isomorphic order-24 groups (`C₃ ⋊ C₈`, `SL(2, 3)`, and
`Z₃ × D₈`). -/
@[expose] def Order24Group : Fin 3 → Type
  | ⟨0, _⟩ => Semidirect24
  | ⟨1, _⟩ => Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
  | ⟨2, _⟩ => Multiplicative (ZMod 3) × DihedralGroup 4

/-- Canonical `Group` instance on each `Order24Group i`. -/
instance instGroupOrder24Group (i : Fin 3) : Group (Order24Group i) := match i with
  | ⟨0, _⟩ => inferInstanceAs (Group Semidirect24)
  | ⟨1, _⟩ => inferInstanceAs (Group (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
  | ⟨2, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 3) × DihedralGroup 4))

/-- Canonical `Fintype` instance on each `Order24Group i`. -/
noncomputable instance instFintypeOrder24Group (i : Fin 3) :
    Fintype (Order24Group i) := match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype Semidirect24)
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Multiplicative (ZMod 3) × DihedralGroup 4))

/-- Canonical `DecidableEq` instance on each `Order24Group i`. -/
noncomputable instance instDecidableEqOrder24Group (i : Fin 3) :
    DecidableEq (Order24Group i) := match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq Semidirect24)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Multiplicative (ZMod 3) × DihedralGroup 4))

/-- All three order-24 groups admit `(24, [1^3, 2^2, 17], 12)`-HPDFs and are pairwise
non-isomorphic. -/
theorem threeOrder24HPDFs :
    (∀ i : Fin 3, ∃ P : Finpartition (Finset.univ : Finset (Order24Group i)),
      IsMulHPDFOfSizes {1, 1, 1, 2, 2, 17} 12 P) ∧
      (∀ i j : Fin 3, i ≠ j → IsEmpty (Order24Group i ≃* Order24Group j)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact ⟨_, isMulHPDFOfSizes_semidirect24⟩
    · exact ⟨_, isMulHPDFOfSizes_sl23⟩
    · exact ⟨_, isMulHPDFOfSizes_zmod3_dihedral4⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact splitMetacyclic24_not_mulEquiv_sl23
      | exact splitMetacyclic24_not_mulEquiv_zmod3_dihedral4
      | exact sl23_not_mulEquiv_zmod3_dihedral4
      | exact ⟨fun e ↦ splitMetacyclic24_not_mulEquiv_sl23.false e.symm⟩
      | exact ⟨fun e ↦ splitMetacyclic24_not_mulEquiv_zmod3_dihedral4.false e.symm⟩
      | exact ⟨fun e ↦ sl23_not_mulEquiv_zmod3_dihedral4.false e.symm⟩

private lemma multiset_order24_eq (n : ℕ) :
    n • (List.ofFn (fun i : Fin 6 ↦ 2 * (![1, 1, 1, 2, 2, 17] : Fin 6 → ℕ) i) : Multiset ℕ) +
        {2 * 12} =
      Multiset.replicate n 34 + Multiset.replicate (2 * n) 4 + Multiset.replicate (3 * n) 2 +
        {24} := by
  have hL : (List.ofFn (fun i : Fin 6 ↦ 2 * (![1, 1, 1, 2, 2, 17] : Fin 6 → ℕ) i) : Multiset ℕ) =
      ({34} : Multiset ℕ) + ({4, 4} : Multiset ℕ) + ({2, 2, 2} : Multiset ℕ) := by decide
  rw [hL, smul_add, smul_add,
    show ({4, 4} : Multiset ℕ) = ({4} : Multiset ℕ) + ({4} : Multiset ℕ) by rfl,
    show ({2, 2, 2} : Multiset ℕ) =
      ({2} : Multiset ℕ) + ({2} : Multiset ℕ) + ({2} : Multiset ℕ) by rfl,
    smul_add, smul_add, smul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton, ← Multiset.replicate_add, ← Multiset.replicate_add,
    ← Multiset.replicate_add, show n + n = 2 * n by ring, show 2 * n + n = 3 * n by ring,
    show (2 : ℕ) * 12 = 24 by decide]

private lemma multiset_order24_alt_eq (n : ℕ) :
    n • (List.ofFn (fun i : Fin 6 ↦ 2 * (![17, 1, 1, 1, 2, 2] : Fin 6 → ℕ) i) : Multiset ℕ) +
        {2 * 12} =
      Multiset.replicate n 34 + Multiset.replicate (2 * n) 4 + Multiset.replicate (3 * n) 2 +
        {24} := by
  have hL : (List.ofFn (fun i : Fin 6 ↦ 2 * (![17, 1, 1, 1, 2, 2] : Fin 6 → ℕ) i) : Multiset ℕ) =
      (List.ofFn (fun i : Fin 6 ↦ 2 * (![1, 1, 1, 2, 2, 17] : Fin 6 → ℕ) i) : Multiset ℕ) := by
    decide
  rw [hL]
  exact multiset_order24_eq n

/-- **Order-24 descendants**:
for every `n : ℕ` whose components in `2 * n + 1` all exceed `34` and each of the three
order-24 groups `Order24Group i`,
`Order24Group i × Multiplicative (FiniteComponentRing (2 * n + 1))`
has order `48 * n + 24` and admits a `(48 * n + 24, [34^n, 4^(2*n), 2^(3*n), 24], 24)`-PDF. -/
theorem order24_descendants (i : Fin 3) (n : ℕ) (hcomp : HasComponentsGt (2 * n + 1) 34) :
    Fintype.card (Order24Group i × Multiplicative (FiniteComponentRing (2 * n + 1))) =
        48 * n + 24 ∧
      ∃ P : Finpartition (Finset.univ : Finset
          (Order24Group i × Multiplicative (FiniteComponentRing (2 * n + 1)))),
        IsMulPDFOfSizes
          (Multiset.replicate n 34 + Multiset.replicate (2 * n) 4 +
            Multiset.replicate (3 * n) 2 + {24}) 24 P := by
  fin_cases i
  · have hsup : 2 * Finset.univ.sup (![17, 1, 1, 1, 2, 2] : Fin 6 → ℕ) = 34 := by decide
    obtain ⟨hcard, P, hP⟩ := buratti_isMulPDFOfSizes_of_isMulHPDF isMulHPDF_semidirect24 n
      (hsup ▸ hcomp)
    rw [multiset_order24_alt_eq n] at hP
    refine ⟨?_, P, hP⟩
    rw [Fintype.card_eq_nat_card] at hcard ⊢
    change Nat.card (Semidirect24 × Multiplicative (FiniteComponentRing (2 * n + 1))) = 48 * n + 24
    rw [hcard]; ring
  · have hsup : 2 * Finset.univ.sup (![1, 1, 1, 2, 2, 17] : Fin 6 → ℕ) = 34 := by decide
    obtain ⟨hcard, P, hP⟩ := buratti_isMulPDFOfSizes_of_isMulHPDF isMulHPDF_sl23 n (hsup ▸ hcomp)
    rw [multiset_order24_eq n] at hP
    refine ⟨?_, P, hP⟩
    rw [Fintype.card_eq_nat_card] at hcard ⊢
    change Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ×
      Multiplicative (FiniteComponentRing (2 * n + 1))) = 48 * n + 24
    rw [hcard]; ring
  · have hsup : 2 * Finset.univ.sup (![1, 1, 1, 2, 2, 17] : Fin 6 → ℕ) = 34 := by decide
    obtain ⟨hcard, P, hP⟩ := buratti_isMulPDFOfSizes_of_isMulHPDF isMulHPDF_zmod3_dihedral4 n
      (hsup ▸ hcomp)
    rw [multiset_order24_eq n] at hP
    refine ⟨?_, P, hP⟩
    rw [Fintype.card_eq_nat_card] at hcard ⊢
    change Nat.card ((Multiplicative (ZMod 3) × DihedralGroup 4) ×
      Multiplicative (FiniteComponentRing (2 * n + 1))) = 48 * n + 24
    rw [hcard]; ring

/-- `n = 18` (`2 * 18 + 1 = 37`) is the least positive `n` satisfying `HasComponentsGt (2 * n + 1)
34`. -/
theorem order24_min_n_thirtyFour :
    HasComponentsGt (2 * 18 + 1) 34 ∧
      ∀ n : ℕ, 0 < n → n < 18 → ¬ HasComponentsGt (2 * n + 1) 34 := by
  refine ⟨?_, fun n hn0 hn18 ↦ ?_⟩
  · have hp : Nat.Prime 37 := by decide
    simpa using hasComponentsGt_prime_pow hp Nat.one_pos (by decide : 34 < 37 ^ 1)
  · by_cases hn17 : n = 17
    · subst hn17
      simpa [show (2 * 17 + 1 : ℕ) = 5 * 7 by decide] using
        not_hasComponentsGt_mul_primes 5 7 (by decide) (by decide) (by decide) (by decide)
    · exact not_hasComponentsGt_of_le (by omega) (by omega)

/-- **Smallest nontrivial order-24 descendants (`n = 18`, `v = 37`)**:
each `Order24Group i × Multiplicative (FiniteComponentRing 37)` has order `888` and admits an
`(888, [34^{18}, 4^{36}, 2^{54}, 24], 24)`-PDF. -/
theorem order24_thirtySeven_descendants (i : Fin 3) :
    Fintype.card (Order24Group i × Multiplicative (FiniteComponentRing 37)) = 888 ∧
      ∃ P : Finpartition (Finset.univ : Finset
          (Order24Group i × Multiplicative (FiniteComponentRing 37))),
        IsMulPDFOfSizes
          (Multiset.replicate 18 34 + Multiset.replicate 36 4 +
            Multiset.replicate 54 2 + {24}) 24 P := by
  simpa using order24_descendants i 18 order24_min_n_thirtyFour.1

/-- **Order-24 descendant cardinality check at `n = 18`**:
`48 * 18 + 24 = 24 * 37 = 888 ≠ 984`, the sum of `[34^{18}, 4^{36}, 2^{54}, 24]` is `888`, and
no group of order `984` can admit a `(984, [34^{18}, 4^{36}, 2^{54}, 24], 24)`-PDF. -/
theorem order24_printed_order_984_discrepancy (i : Fin 3) :
    48 * 18 + 24 = 888 ∧ 888 ≠ 984 ∧
      (Multiset.replicate 18 34 + Multiset.replicate 36 4 +
        Multiset.replicate 54 2 + {24}).sum = 888 ∧
      Fintype.card (Order24Group i × Multiplicative (FiniteComponentRing 37)) = 888 ∧
      ∀ (H : Type*) [Group H] [Fintype H] [DecidableEq H], Fintype.card H = 984 →
        ∀ P : Finpartition (Finset.univ : Finset H),
          ¬ IsMulPDFOfSizes
            (Multiset.replicate 18 34 + Multiset.replicate 36 4 +
              Multiset.replicate 54 2 + {24}) 24 P := by
  have hsum : (Multiset.replicate 18 34 + Multiset.replicate 36 4 +
      Multiset.replicate 54 2 + ({24} : Multiset ℕ)).sum = 888 := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
  refine ⟨by decide, by decide, hsum, (order24_thirtySeven_descendants i).1,
    fun H _ _ _ hcard P hP ↦ ?_⟩
  have hs := hP.sum_eq_card
  rw [hsum, hcard] at hs
  omega

private lemma multiset_order36_eq (n : ℕ) :
    n • (List.ofFn (fun i : Fin 3 ↦ 2 * (![3, 9, 24] : Fin 3 → ℕ) i) : Multiset ℕ) + {2 * 18} =
      Multiset.replicate n 6 + Multiset.replicate n 18 + Multiset.replicate n 48 + {36} := by
  have hL : (List.ofFn (fun i : Fin 3 ↦ 2 * (![3, 9, 24] : Fin 3 → ℕ) i) : Multiset ℕ) =
      ({6} : Multiset ℕ) + ({18} : Multiset ℕ) + ({48} : Multiset ℕ) := by decide
  rw [hL, smul_add, smul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]

private lemma order36_descendants_of_hpdf {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {B : Fin 3 → Finset G} (hB : IsMulHPDF ![3, 9, 24] 18 B) (n : ℕ)
    (hcomp : HasComponentsGt (2 * n + 1) 48) :
    Fintype.card (G × Multiplicative (FiniteComponentRing (2 * n + 1))) = 72 * n + 36 ∧
      ∃ P : Finpartition (Finset.univ : Finset
          (G × Multiplicative (FiniteComponentRing (2 * n + 1)))),
        IsMulPDFOfSizes
          (Multiset.replicate n 6 + Multiset.replicate n 18 + Multiset.replicate n 48 + {36})
          36 P := by
  have hsup : 2 * Finset.univ.sup (![3, 9, 24] : Fin 3 → ℕ) = 48 := by decide
  obtain ⟨hcard, P, hP⟩ := buratti_isMulPDFOfSizes_of_isMulHPDF hB n (hsup ▸ hcomp)
  rw [multiset_order36_eq n] at hP
  exact ⟨by rw [hcard]; ring, P, hP⟩

/-- **Order-36 descendants**:
for every `n : ℕ` whose components in `2 * n + 1` all exceed `48` and each of the nine
order-36 groups `Order36Group i`,
`Order36Group i × Multiplicative (FiniteComponentRing (2 * n + 1))`
has order `72 * n + 36` and admits a `(72 * n + 36, [6^n, 18^n, 48^n, 36], 36)`-PDF. -/
theorem order36_descendants (i : Fin 9) (n : ℕ) (hcomp : HasComponentsGt (2 * n + 1) 48) :
    Fintype.card (Order36Group i × Multiplicative (FiniteComponentRing (2 * n + 1))) =
        72 * n + 36 ∧
      ∃ P : Finpartition (Finset.univ : Finset
          (Order36Group i × Multiplicative (FiniteComponentRing (2 * n + 1)))),
        IsMulPDFOfSizes
          (Multiset.replicate n 6 + Multiset.replicate n 18 + Multiset.replicate n 48 + {36})
          36 P := by
  fin_cases i <;> dsimp only
  · exact order36_descendants_of_hpdf isMulHPDF_group1 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group2 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group3 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group4 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group5 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group6 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group7 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group8 n hcomp
  · exact order36_descendants_of_hpdf isMulHPDF_group9 n hcomp

/-- Alternative presentation `Group9Alt` (`\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)`)
descendant family. -/
theorem order36_group9Alt_descendants (n : ℕ) (hcomp : HasComponentsGt (2 * n + 1) 48) :
    Fintype.card (Group9Alt × Multiplicative (FiniteComponentRing (2 * n + 1))) = 72 * n + 36 ∧
      ∃ P : Finpartition (Finset.univ : Finset
          (Group9Alt × Multiplicative (FiniteComponentRing (2 * n + 1)))),
        IsMulPDFOfSizes
          (Multiset.replicate n 6 + Multiset.replicate n 18 + Multiset.replicate n 48 + {36})
          36 P :=
  order36_descendants_of_hpdf isMulHPDF_group9Alt n hcomp

/-- `n = 24` (`2 * 24 + 1 = 49 = 7^2`) is the least positive `n` satisfying
`HasComponentsGt (2 * n + 1) 48`. -/
theorem order36_min_n_fortyEight :
    HasComponentsGt (2 * 24 + 1) 48 ∧
      ∀ n : ℕ, 0 < n → n < 24 → ¬ HasComponentsGt (2 * n + 1) 48 := by
  refine ⟨?_, fun n hn0 hn24 ↦ not_hasComponentsGt_of_le (by omega) (by omega)⟩
  have hp : Nat.Prime 7 := by decide
  simpa using hasComponentsGt_prime_pow hp (by decide : 0 < 2) (by decide : 48 < 7 ^ 2)

/-- **Smallest nontrivial order-36 descendants (`n = 24`, `v = 49`)**:
each `Order36Group i × Multiplicative (FiniteComponentRing 49)` has order `1764` and admits a
`(1764, [6^{24}, 18^{24}, 48^{24}, 36], 36)`-PDF. -/
theorem order36_fortyNine_descendants (i : Fin 9) :
    Fintype.card (Order36Group i × Multiplicative (FiniteComponentRing 49)) = 1764 ∧
      ∃ P : Finpartition (Finset.univ : Finset
          (Order36Group i × Multiplicative (FiniteComponentRing 49))),
        IsMulPDFOfSizes
          (Multiset.replicate 24 6 + Multiset.replicate 24 18 + Multiset.replicate 24 48 + {36})
          36 P := by
  simpa using order36_descendants i 24 order36_min_n_fortyEight.1

private lemma multiset_zmod40_eq (n : ℕ) :
    n • (List.ofFn (fun i : Fin 4 ↦ 2 * (![1, 3, 9, 27] : Fin 4 → ℕ) i) : Multiset ℕ) +
        {2 * 20} =
      Multiset.replicate n 2 + Multiset.replicate n 6 + Multiset.replicate n 18 +
        Multiset.replicate n 54 + {40} := by
  have hL : (List.ofFn (fun i : Fin 4 ↦ 2 * (![1, 3, 9, 27] : Fin 4 → ℕ) i) : Multiset ℕ) =
      ({2} : Multiset ℕ) + ({6} : Multiset ℕ) + ({18} : Multiset ℕ) + ({54} : Multiset ℕ) := by
    decide
  rw [hL, smul_add, smul_add, smul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- **Cyclic order-40 descendants**:
for every `n : ℕ` whose components in `2 * n + 1` all exceed `54`,
`ZMod 40 × FiniteComponentRing (2 * n + 1)` has order `80 * n + 40` and admits an
`(80 * n + 40, [2^n, 6^n, 18^n, 54^n, 40], 40)`-PDF. -/
theorem zmod40_descendants (n : ℕ) (hcomp : HasComponentsGt (2 * n + 1) 54) :
    Fintype.card (ZMod 40 × FiniteComponentRing (2 * n + 1)) = 80 * n + 40 ∧
      ∃ P : Finpartition (Finset.univ : Finset (ZMod 40 × FiniteComponentRing (2 * n + 1))),
        IsPDFOfSizes
          (Multiset.replicate n 2 + Multiset.replicate n 6 + Multiset.replicate n 18 +
            Multiset.replicate n 54 + {40}) 40 P := by
  have hsup : 2 * Finset.univ.sup (![1, 3, 9, 27] : Fin 4 → ℕ) = 54 := by decide
  obtain ⟨hcard, P, hP⟩ := buratti_isPDFOfSizes_of_isHPDF isHPDF_zmod40_thirtyFive n (hsup ▸ hcomp)
  rw [multiset_zmod40_eq n] at hP
  exact ⟨by rw [hcard]; ring, P, hP⟩

/-- `n = 29` (`2 * 29 + 1 = 59`) is the least positive `n` satisfying
`HasComponentsGt (2 * n + 1) 54`. -/
theorem zmod40_min_n_fiftyFour :
    HasComponentsGt (2 * 29 + 1) 54 ∧
      ∀ n : ℕ, 0 < n → n < 29 → ¬ HasComponentsGt (2 * n + 1) 54 := by
  refine ⟨?_, fun n hn0 hn29 ↦ ?_⟩
  · have hp : Nat.Prime 59 := by decide
    simpa using hasComponentsGt_prime_pow hp Nat.one_pos (by decide : 54 < 59 ^ 1)
  · by_cases hn27 : n = 27
    · subst hn27
      simpa [show (2 * 27 + 1 : ℕ) = 5 * 11 by decide] using
        not_hasComponentsGt_mul_primes 5 11 (by decide) (by decide) (by decide) (by decide)
    · by_cases hn28 : n = 28
      · subst hn28
        simpa [show (2 * 28 + 1 : ℕ) = 3 * 19 by decide] using
          not_hasComponentsGt_mul_primes 3 19 Nat.prime_three (by decide) (by decide) (by decide)
      · exact not_hasComponentsGt_of_le (by omega) (by omega)

/-- **Smallest nontrivial order-40 descendant (`n = 29`, `v = 59`)**:
`ZMod 40 × FiniteComponentRing 59` has order `2360` and admits a
`(2360, [2^{29}, 6^{29}, 18^{29}, 54^{29}, 40], 40)`-PDF. -/
theorem zmod40_fiftyNine_descendants :
    Fintype.card (ZMod 40 × FiniteComponentRing 59) = 2360 ∧
      ∃ P : Finpartition (Finset.univ : Finset (ZMod 40 × FiniteComponentRing 59)),
        IsPDFOfSizes
          (Multiset.replicate 29 2 + Multiset.replicate 29 6 + Multiset.replicate 29 18 +
            Multiset.replicate 29 54 + {40}) 40 P := by
  simpa using zmod40_descendants 29 zmod40_min_n_fiftyFour.1

end DescendantCorollaries

end Papers.arxiv_2307_09852
