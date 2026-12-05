module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Jacobsthal.Basic
public import Papers.arxiv_2311_06873.Defs
import PaperLib.NumberTheory.Jacobsthal.UpperBound
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06873.GeneralCounting
import Papers.arxiv_2311_06873.MainFormula

/-!
# Circle Gap-Sum Identities and Appendix Verifications in `U(P)`

Formalization of the circle gap-sum identities and appendix verifications from Steven Brown,
*Distance between consecutive elements of the multiplicative group of integers modulo $n$*
(`arXiv:2311.06873`):

* The general circle gap-sum identity `∑ x ∈ E, nextGap P E x = P` for any finite subset
  `E ⊆ ZMod P` of cardinality at least `2`, specialized to `E = unitSet P` (`3 ≤ P`) and to
  consecutive gap counts `gapCountK D (primorial p)` for primes `p ≥ 5`.
* Exact coefficient-sum verification (`∑ c = 0`) for all 23 entries (`D = 6, 8, ..., 50`) in
  Appendix A (`KDP_listings`).
* Consistency verification of the Appendix B `U(41#)` gap-count table against `primorial 41`
  and `(primorial 41).totient`, together with small `Table 1` reference checks for `p = 2, 3, 5`.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-! ### Next-element cyclic gap and general circle gap-sum identity -/

/-- The forward cyclic gap from `x` to the next element of `E` in `ZMod P`, namely the smallest
`d ∈ [1, P)` such that `x + d ∈ E`, or `0` if no such `d` exists. -/
def nextGap (P : ℕ) (E : Finset (ZMod P)) (x : ZMod P) : ℕ :=
  if h : ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E).Nonempty then
    ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E).min' h
  else 0

/-- Definitional unfolding of `nextGap`. -/
theorem nextGap_def (P : ℕ) (E : Finset (ZMod P)) (x : ZMod P) :
    nextGap P E x =
      if h : ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E).Nonempty then
        ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E).min' h
      else 0 := by
  rfl

/-- Helper: whenever `2 ≤ E.card`, some `d ∈ Finset.Ico 1 P` shifts `x` into `E`. -/
private theorem exists_gap_mem_Ico {P : ℕ} [NeZero P] {E : Finset (ZMod P)}
    (hE : 2 ≤ E.card) (x : ZMod P) :
    ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E).Nonempty := by
  have hcard : 0 < (E.erase x).card := by
    have := Finset.pred_card_le_card_erase (a := x) (s := E)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
  rcases Finset.mem_erase.mp hy with ⟨hyx, hyE⟩
  refine ⟨(y - x).val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt _⟩, ?_⟩⟩
  · have hne0 : (y - x).val ≠ 0 := fun hv ↦
      hyx (sub_eq_zero.mp (ZMod.val_injective P (by simpa using hv)))
    exact Nat.pos_of_ne_zero hne0
  · rw [ZMod.natCast_zmod_val, add_sub_cancel]
    exact hyE

/-- When `2 ≤ E.card`, `nextGap P E x` lies in `[1, P)`. -/
theorem nextGap_mem_Ico {P : ℕ} [NeZero P] {E : Finset (ZMod P)}
    (hE : 2 ≤ E.card) (x : ZMod P) :
    1 ≤ nextGap P E x ∧ nextGap P E x < P := by
  have hne := exists_gap_mem_Ico hE x
  rw [nextGap_def, dite_eq_left hne]
  have hmem := Finset.min'_mem ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E) hne
  exact Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1

/-- When `2 ≤ E.card`, adding `nextGap P E x` to `x` lands in `E`. -/
theorem add_nextGap_mem {P : ℕ} [NeZero P] {E : Finset (ZMod P)}
    (hE : 2 ≤ E.card) (x : ZMod P) :
    x + (nextGap P E x : ZMod P) ∈ E := by
  have hne := exists_gap_mem_Ico hE x
  rw [nextGap_def, dite_eq_left hne]
  have hmem := Finset.min'_mem ((Finset.Ico 1 P).filter fun d : ℕ ↦ x + (d : ZMod P) ∈ E) hne
  exact (Finset.mem_filter.mp hmem).2

/-- No intermediate positive step strictly below `nextGap P E x` lands in `E`. -/
theorem not_mem_of_lt_nextGap {P : ℕ} (E : Finset (ZMod P)) (x : ZMod P) :
    ∀ d ∈ Finset.Ioo 0 (nextGap P E x), x + (d : ZMod P) ∉ E := by
  intro d hd hmem
  rw [nextGap_def] at hd
  set S := (Finset.Ico 1 P).filter fun j : ℕ ↦ x + (j : ZMod P) ∈ E
  by_cases hne : S.Nonempty
  · rw [dite_eq_left hne] at hd
    rcases Finset.mem_Ioo.mp hd with ⟨hd0, hdlt⟩
    have hmin_lt : S.min' hne < P :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).1).2
    have hdS : d ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hd0, lt_trans hdlt hmin_lt⟩, hmem⟩
    have hle := Finset.min'_le S d hdS
    omega
  · rw [dite_eq_right hne] at hd
    simp at hd

/-- Uniqueness characterization of `nextGap P E x`. -/
theorem nextGap_unique {P : ℕ} {E : Finset (ZMod P)} {x : ZMod P} {d : ℕ}
    (hd : d ∈ Finset.Ico 1 P) (hmem : x + (d : ZMod P) ∈ E)
    (hmin : ∀ j ∈ Finset.Ioo 0 d, x + (j : ZMod P) ∉ E) :
    nextGap P E x = d := by
  set S := (Finset.Ico 1 P).filter fun j : ℕ ↦ x + (j : ZMod P) ∈ E
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, hmem⟩
  have hne : S.Nonempty := ⟨d, hdS⟩
  rw [nextGap_def, dite_eq_left hne]
  have hm_le : S.min' hne ≤ d := Finset.min'_le S d hdS
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hm0 : 0 < S.min' hne := (Finset.mem_Ico.mp hm_mem.1).1
  by_contra hne_d
  exact hmin (S.min' hne) (Finset.mem_Ioo.mpr ⟨hm0, lt_of_le_of_ne hm_le hne_d⟩) hm_mem.2

/-- General circle gap-sum identity: for any subset `E ⊆ ZMod P` of size at least `2`, the
forward cyclic gaps summed over `E` equal the modulus `P`. -/
theorem sum_nextGap_eq_modulus {P : ℕ} [NeZero P] {E : Finset (ZMod P)} (hE : 2 ≤ E.card) :
    ∑ x ∈ E, nextGap P E x = P := by
  let V : Finset ℕ := E.image ZMod.val
  have hVcard : V.card = E.card := Finset.card_image_of_injective E (ZMod.val_injective P)
  have hV2 : 2 ≤ V.card := hVcard.symm ▸ hE
  have hVpos : 0 < V.card := by omega
  let e : Fin V.card ≃o V := V.orderIsoOfFin rfl
  let u : ℕ → ℕ := fun i ↦ if hi : i < V.card then (e ⟨i, hi⟩).1 else P + (e ⟨0, hVpos⟩).1
  have hu_lt : ∀ {i : ℕ} (hi : i < V.card), u i = (e ⟨i, hi⟩).1 := fun hi ↦ by
    simp only [u, dite_eq_left hi]
  have hu_ge : ∀ {i : ℕ} (hni : ¬ i < V.card), u i = P + (e ⟨0, hVpos⟩).1 := fun hni ↦ by
    simp only [u, dite_eq_right hni]
  have hu_mem : ∀ i < V.card, u i ∈ V := fun i hi ↦ by
    rw [hu_lt hi]
    exact (e ⟨i, hi⟩).2
  have hu_ltP : ∀ i < V.card, u i < P := by
    intro i hi
    rcases Finset.mem_image.mp (hu_mem i hi) with ⟨y, _, hy⟩
    exact hy ▸ ZMod.val_lt y
  have hu_cast : ∀ i < V.card, (u i : ZMod P) ∈ E := by
    intro i hi
    rcases Finset.mem_image.mp (hu_mem i hi) with ⟨y, hyE, hy⟩
    rwa [← hy, ZMod.natCast_zmod_val]
  have hu_strict : ∀ {i j : ℕ} (hi : i < V.card) (hj : j < V.card), i < j → u i < u j := by
    intro i j hi hj hij
    rw [hu_lt hi, hu_lt hj]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have hu_inj : ∀ {i j : ℕ} (hi : i < V.card) (hj : j < V.card), u i = u j → i = j := by
    intro i j hi hj heq
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd heq (ne_of_lt (hu_strict hi hj hij))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hu_strict hj hi hij))
  have hnext : ∀ i ∈ Finset.range V.card, nextGap P E (u i : ZMod P) = u (i + 1) - u i := by
    intro i hi
    have hiV : i < V.card := Finset.mem_range.mp hi
    have hui_ltP : u i < P := hu_ltP i hiV
    by_cases hi1 : i + 1 < V.card
    · have hlt : u i < u (i + 1) := hu_strict hiV hi1 (Nat.lt_succ_self i)
      have hltP : u (i + 1) < P := hu_ltP (i + 1) hi1
      refine nextGap_unique (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ?_ ?_
      · have hsum : (u i : ZMod P) + ((u (i + 1) - u i : ℕ) : ZMod P) = (u (i + 1) : ZMod P) := by
          norm_cast
          rw [Nat.add_sub_of_le (le_of_lt hlt)]
        rw [hsum]
        exact hu_cast (i + 1) hi1
      · intro j hj hmem
        rcases Finset.mem_Ioo.mp hj with ⟨hj0, hjlt⟩
        have hsum_lt : u i + j < u (i + 1) := by omega
        have hsum_ltP : u i + j < P := lt_trans hsum_lt hltP
        have hVmem : u i + j ∈ V := by
          refine Finset.mem_image.mpr ⟨(u i : ZMod P) + (j : ZMod P), hmem, ?_⟩
          norm_cast
          exact ZMod.val_natCast_of_lt hsum_ltP
        obtain ⟨l, hl⟩ := e.surjective ⟨u i + j, hVmem⟩
        have hl_eq : u l.1 = u i + j := by
          rw [hu_lt l.isLt]
          exact congrArg Subtype.val hl
        have hil : i < l.1 := by
          by_contra hle
          rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | rfl
          · have := hu_strict l.isLt hiV hlt'
            omega
          · omega
        have hli : l.1 < i + 1 := by
          by_contra hle
          rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | heq
          · have := hu_strict hi1 l.isLt hlt'
            omega
          · rw [← heq] at hl_eq
            omega
        omega
    · have hi_last : i + 1 = V.card := by omega
      have hu_next : u (i + 1) = P + u 0 := by
        rw [hu_ge (by omega), hu_lt hVpos]
      have h0i : 0 < i := by omega
      have hu0_lt : u 0 < u i := hu_strict hVpos hiV h0i
      refine nextGap_unique (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ?_ ?_
      · have hsum : (u i : ZMod P) + ((u (i + 1) - u i : ℕ) : ZMod P) = (u 0 : ZMod P) := by
          norm_cast
          rw [Nat.add_sub_of_le (by omega), hu_next]
          push_cast
          rw [ZMod.natCast_self, zero_add]
        rw [hsum]
        exact hu_cast 0 hVpos
      · intro j hj hmem
        rcases Finset.mem_Ioo.mp hj with ⟨hj0, hjlt⟩
        have hlt_wrap : u i + j < P + u 0 := by omega
        by_cases hltP : u i + j < P
        · have hVmem : u i + j ∈ V := by
            refine Finset.mem_image.mpr ⟨(u i : ZMod P) + (j : ZMod P), hmem, ?_⟩
            norm_cast
            exact ZMod.val_natCast_of_lt hltP
          obtain ⟨l, hl⟩ := e.surjective ⟨u i + j, hVmem⟩
          have hl_eq : u l.1 = u i + j := by
            rw [hu_lt l.isLt]
            exact congrArg Subtype.val hl
          have hil : i < l.1 := by
            by_contra hle
            rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | rfl
            · have := hu_strict l.isLt hiV hlt'
              omega
            · omega
          omega
        · have hsub_lt : u i + j - P < u 0 := by omega
          have hsub_ltP : u i + j - P < P := lt_trans hsub_lt (hu_ltP 0 hVpos)
          have hcast_eq : (u i : ZMod P) + (j : ZMod P) = ((u i + j - P : ℕ) : ZMod P) := by
            have hadd : u i + j = P + (u i + j - P) := by omega
            have hcast : ((u i + j : ℕ) : ZMod P) = ((P + (u i + j - P) : ℕ) : ZMod P) :=
              congrArg Nat.cast hadd
            push_cast at hcast
            rw [ZMod.natCast_self, zero_add] at hcast
            exact hcast
          have hVmem : u i + j - P ∈ V := by
            refine Finset.mem_image.mpr ⟨(u i : ZMod P) + (j : ZMod P), hmem, ?_⟩
            rw [hcast_eq, ZMod.val_natCast_of_lt hsub_ltP]
          obtain ⟨l, hl⟩ := e.surjective ⟨u i + j - P, hVmem⟩
          have hl_eq : u l.1 = u i + j - P := by
            rw [hu_lt l.isLt]
            exact congrArg Subtype.val hl
          have h0l : 0 < l.1 ∨ l.1 = 0 := Nat.eq_zero_or_pos l.1 |>.symm.imp id id
          rcases h0l with h0l | hl0
          · have := hu_strict hVpos l.isLt h0l
            omega
          · rw [hl0] at hl_eq
            omega
  have hsum_eq :
      ∑ x ∈ E, nextGap P E x = ∑ i ∈ Finset.range V.card, nextGap P E (u i : ZMod P) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ (u i : ZMod P)) ?_ ?_ ?_ ?_
    · intro i hi
      exact hu_cast i (Finset.mem_range.mp hi)
    · intro i₁ hi₁ i₂ hi₂ hcast
      have h1 : i₁ < V.card := Finset.mem_range.mp hi₁
      have h2 : i₂ < V.card := Finset.mem_range.mp hi₂
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (hu_ltP i₁ h1), ZMod.val_natCast_of_lt (hu_ltP i₂ h2)] at hval
      exact hu_inj h1 h2 hval
    · intro x hx
      have hxV : x.val ∈ V := Finset.mem_image_of_mem ZMod.val hx
      obtain ⟨l, hl⟩ := e.surjective ⟨x.val, hxV⟩
      refine ⟨l.1, Finset.mem_range.mpr l.isLt, ?_⟩
      have hval : u l.1 = x.val := by
        rw [hu_lt l.isLt]
        exact congrArg Subtype.val hl
      rw [hval, ZMod.natCast_zmod_val]
    · intro _ _
      rfl
  rw [hsum_eq]
  apply Int.ofNat.inj
  change ((∑ i ∈ Finset.range V.card, nextGap P E (u i : ZMod P) : ℕ) : ℤ) = (P : ℤ)
  rw [Nat.cast_sum]
  have hcast_sum :
      ∑ i ∈ Finset.range V.card, (nextGap P E (u i : ZMod P) : ℤ) =
        ∑ i ∈ Finset.range V.card, ((u (i + 1) : ℤ) - (u i : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiV : i < V.card := Finset.mem_range.mp hi
    have hle : u i ≤ u (i + 1) := by
      by_cases hi1 : i + 1 < V.card
      · exact le_of_lt (hu_strict hiV hi1 (Nat.lt_succ_self i))
      · have hi_last : i + 1 = V.card := by omega
        have hu_next : u (i + 1) = P + u 0 := by
          rw [hu_ge (by omega), hu_lt hVpos]
        have := hu_ltP i hiV
        omega
    rw [hnext i hi, Nat.cast_sub hle]
  rw [hcast_sum, Finset.sum_range_sub (fun i ↦ (u i : ℤ)) V.card]
  have hu_end : (u V.card : ℤ) = (P : ℤ) + (u 0 : ℤ) := by
    rw [hu_ge (lt_irrefl V.card), hu_lt hVpos]
    push_cast
    rfl
  rw [hu_end]
  ring

/-! ### Specializations to `unitSet P` and `gapCountK` -/

/-- For `3 ≤ P`, `unitSet P` has cardinality at least `2` (containing `1 ≠ -1`). -/
theorem two_le_card_unitSet {P : ℕ} [NeZero P] (hP : 3 ≤ P) : 2 ≤ (unitSet P).card := by
  have hne : (1 : ZMod P) ≠ (-1 : ZMod P) := by
    intro h
    have h2 : ((2 : ℕ) : ZMod P) = 0 := by
      calc
        ((2 : ℕ) : ZMod P) = 1 + 1 := by norm_num
        _ = 1 - (-1) := by ring
        _ = 0 := sub_eq_zero.mpr h
    have hval := congrArg ZMod.val h2
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < P)] at hval
    omega
  have hsub : ({1, -1} : Finset (ZMod P)) ⊆ unitSet P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact one_mem_unitSet
    · exact neg_mem_unitSet_iff.mpr one_mem_unitSet
  calc
    2 = ({1, -1} : Finset (ZMod P)).card := (Finset.card_pair hne).symm
    _ ≤ (unitSet P).card := Finset.card_le_card hsub

/-- For `3 ≤ P` and `D ∈ [1, P)`, `arithGapCount D P` counts elements `x ∈ unitSet P` whose
next gap in `unitSet P` equals `D`. -/
theorem arithGapCount_eq_card_filter_nextGap {P D : ℕ} [NeZero P] (hP : 3 ≤ P)
    (hDP : D ∈ Finset.Ico 1 P) :
    arithGapCount D P = ((unitSet P).filter fun x ↦ nextGap P (unitSet P) x = D).card := by
  rw [arithGapCount_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hxU, hxDU, hmin⟩
    exact ⟨hxU, nextGap_unique hDP hxDU hmin⟩
  · rintro ⟨hxU, hgap⟩
    refine ⟨hxU, ?_, ?_⟩
    · rw [← hgap]
      exact add_nextGap_mem (two_le_card_unitSet hP) x
    · rw [← hgap]
      exact not_mem_of_lt_nextGap (unitSet P) x

/-- For `0 < D` and `2 * D < P`, `x ∈ consecCore {0, D} (unitSet P)` holds if and only if
`x` and `x + D` form a gap of length `D` in `unitSet P`. -/
theorem mem_consecCore_pair_iff_isGap {P D : ℕ} [NeZero P] (hD0 : 0 < D) (h2DP : 2 * D < P)
    (x : ZMod P) :
    x ∈ consecCore ({0, (D : ZMod P)} : Finset (ZMod P)) (unitSet P) ↔
      IsGap (unitSet P) x (x + (D : ZMod P)) D := by
  have hDP : D < P := by omega
  have hne : x ≠ x + (D : ZMod P) := by
    intro h
    have hD0' : (D : ZMod P) = 0 := by
      calc
        (D : ZMod P) = (x + (D : ZMod P)) - x := (add_sub_cancel_left x _).symm
        _ = x - x := by rw [← h]
        _ = 0 := sub_self x
    have hval := congrArg ZMod.val hD0'
    rw [ZMod.val_natCast_of_lt hDP, ZMod.val_zero] at hval
    omega
  have hlen : gapLength x (x + (D : ZMod P)) = D := by
    rw [gapLength_def, ZMod.cyclicDist_comm, ZMod.cyclicDist_add_natCast_right x hDP]
    exact min_eq_left (by omega)
  have himg :
      ({0, (D : ZMod P)} : Finset (ZMod P)).image (x + ·) = {x, x + (D : ZMod P)} := by
    ext z
    simp
  rw [mem_consecCore_iff, himg, isGap_iff, areConsecutive_iff]
  constructor
  · intro hcons
    have hsub := hcons.subset
    refine ⟨⟨hsub (Finset.mem_insert_self x _),
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hne, hcons⟩, hlen⟩
  · rintro ⟨⟨_, _, _, hcons⟩, _⟩
    exact hcons

section

/-- Decidability of `IsConsecutive E A`. -/
local instance instDecidableIsConsecutive {n : ℕ} [NeZero n] (E A : Finset (ZMod n)) :
    Decidable (IsConsecutive E A) :=
  decidable_of_iff
    (A ⊆ E ∧ ∃ x ∈ Finset.range n, ∃ l ∈ Finset.Iic n,
      A = E ∩ intIntervalMod n (x : ℤ) ((x : ℤ) + (l : ℤ)))
    (by
      rw [isConsecutive_iff_exists_nat]
      simp [Finset.mem_range, Finset.mem_Iic])

/-- Decidability of `AreConsecutive E x y`. -/
local instance instDecidableAreConsecutive {n : ℕ} [NeZero n] (E : Finset (ZMod n))
    (x y : ZMod n) : Decidable (AreConsecutive E x y) :=
  decidable_of_iff (x ∈ E ∧ y ∈ E ∧ x ≠ y ∧ IsConsecutive E {x, y}) areConsecutive_iff.symm

/-- Decidability of `IsGap E x y d`. -/
local instance instDecidableIsGap {n : ℕ} [NeZero n] (E : Finset (ZMod n))
    (x y : ZMod n) (d : ℕ) : Decidable (IsGap E x y d) :=
  decidable_of_iff (AreConsecutive E x y ∧ gapLength x y = d) isGap_iff.symm

/-- For `0 < D` and `2 * D < P`, `gapCountK D P` equals the number of unordered consecutive
unit pairs `{x, y} ⊆ unitSet P` of cyclic gap length `D`. -/
theorem gapCountK_eq_card_unordered_gaps {P D : ℕ} [NeZero P] (hD0 : 0 < D) (h2DP : 2 * D < P) :
    gapCountK D P =
      (((unitSet P).powersetCard 2).filter fun S : Finset (ZMod P) ↦
        ∃ x y : ZMod P, S = {x, y} ∧ IsGap (unitSet P) x y D).card := by
  have h2D0 : ((2 * D : ℕ) : ZMod P) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h2DP, ZMod.val_zero] at hval
    omega
  rw [gapCountK_def, kappa_def]
  refine Finset.card_bij (fun x _ ↦ ({x, x + (D : ZMod P)} : Finset (ZMod P))) ?_ ?_ ?_
  · intro x hx
    have hgap := (mem_consecCore_pair_iff_isGap hD0 h2DP x).mp hx
    rcases areConsecutive_iff.mp (isGap_iff.mp hgap).1 with ⟨hxU, hyU, hne, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
      x, x + (D : ZMod P), rfl, hgap⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxU
    · rw [Finset.mem_singleton.mp hz']
      exact hyU
  · intro x₁ _ x₂ _ heq
    have hx₁ : x₁ ∈ ({x₂, x₂ + (D : ZMod P)} : Finset (ZMod P)) := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁'
    · rfl
    · rw [Finset.mem_singleton] at hx₁'
      have hx₁D : x₁ + (D : ZMod P) ∈ ({x₂, x₂ + (D : ZMod P)} : Finset (ZMod P)) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hx₁D with h | h
      · exfalso
        apply h2D0
        calc
          ((2 * D : ℕ) : ZMod P) = (D : ZMod P) + (D : ZMod P) := by push_cast; ring
          _ = (x₂ + (D : ZMod P) + (D : ZMod P)) - x₂ := by ring
          _ = (x₁ + (D : ZMod P)) - x₂ := by rw [← hx₁']
          _ = x₂ - x₂ := by rw [h]
          _ = 0 := sub_self x₂
      · rw [Finset.mem_singleton] at h
        exact add_right_cancel h
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, x, y, rfl, hgap⟩
    have hmin : min (x - y).val (y - x).val = D := by
      rw [← gapLength_eq_min_val]
      exact (isGap_iff.mp hgap).2
    rcases min_cases (x - y).val (y - x).val with ⟨hxy, _⟩ | ⟨hyx, _⟩
    · have hsub : x - y = (D : ZMod P) := by
        rw [← ZMod.natCast_zmod_val (x - y), ← hxy, hmin]
      have hyxD : y + (D : ZMod P) = x := by
        rw [← hsub]
        ring
      refine ⟨y, (mem_consecCore_pair_iff_isGap hD0 h2DP y).mpr ?_, ?_⟩
      · simpa [hyxD] using hgap.symm
      · simp [hyxD, Finset.pair_comm]
    · have hsub : y - x = (D : ZMod P) := by
        rw [← ZMod.natCast_zmod_val (y - x), ← hyx, hmin]
      have hxyD : x + (D : ZMod P) = y := by
        rw [← hsub]
        ring
      refine ⟨x, (mem_consecCore_pair_iff_isGap hD0 h2DP x).mpr ?_, ?_⟩
      · simpa [hxyD] using hgap
      · simp [hxyD]

end

/-- For `3 ≤ P`, `0 < D`, and `D + Nat.jacobsthal P < P`, `gapCountK D P` equals the number of
units `x ∈ unitSet P` whose forward cyclic gap to the next unit equals `D`. -/
theorem gapCountK_eq_card_filter_nextGap {P D : ℕ} [NeZero P] (hP : 3 ≤ P) (hD0 : 0 < D)
    (hL : D + Nat.jacobsthal P < P) :
    gapCountK D P = ((unitSet P).filter fun x ↦ nextGap P (unitSet P) x = D).card := by
  have hDP : D < P := by omega
  set T : Finset (ZMod P) := {0, (D : ZMod P)}
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    simp [T]
  have hTlen : configLen T = D := configLen_pair_zero hDP
  rw [gapCountK_def, kappa_def, consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT
      (hTlen.symm ▸ hL),
    ← fwdKappa_def, ← arithGapCount_eq_fwdKappa hDP]
  exact arithGapCount_eq_card_filter_nextGap hP (Finset.mem_Ico.mpr ⟨hD0, hDP⟩)

/-- Sum of `arithGapCount D P` over `D ∈ [1, P)` equals `P.totient` for `3 ≤ P`. -/
theorem sum_arithGapCount_eq_totient {P : ℕ} [NeZero P] (hP : 3 ≤ P) :
    ∑ D ∈ Finset.Ico 1 P, arithGapCount D P = P.totient := by
  have hsum :
      ∑ D ∈ Finset.Ico 1 P, arithGapCount D P =
        ∑ D ∈ Finset.Ico 1 P, ((unitSet P).filter fun x ↦ nextGap P (unitSet P) x = D).card :=
    Finset.sum_congr rfl fun D hD ↦ arithGapCount_eq_card_filter_nextGap hP hD
  rw [hsum, ← Finset.card_eq_sum_card_fiberwise, card_unitSet]
  intro x _
  exact Finset.mem_Ico.mpr (nextGap_mem_Ico (two_le_card_unitSet hP) x)

/-- Weighted sum `∑ D ∈ [1, P), D * arithGapCount D P = P` for `3 ≤ P`. -/
theorem sum_mul_arithGapCount_eq_self {P : ℕ} [NeZero P] (hP : 3 ≤ P) :
    ∑ D ∈ Finset.Ico 1 P, D * arithGapCount D P = P := by
  have hsum :
      ∑ D ∈ Finset.Ico 1 P, D * arithGapCount D P =
        ∑ D ∈ Finset.Ico 1 P,
          ∑ _x ∈ (unitSet P).filter (fun x ↦ nextGap P (unitSet P) x = D), D := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [arithGapCount_eq_card_filter_nextGap hP hD, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum' :
      (∑ D ∈ Finset.Ico 1 P,
          ∑ _x ∈ (unitSet P).filter (fun x ↦ nextGap P (unitSet P) x = D), D) =
        ∑ D ∈ Finset.Ico 1 P,
          ∑ x ∈ (unitSet P).filter (fun x ↦ nextGap P (unitSet P) x = D),
            nextGap P (unitSet P) x := by
    refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    exact (Finset.mem_filter.mp hx).2.symm
  rw [hsum, hsum', Finset.sum_fiberwise_of_maps_to]
  · exact sum_nextGap_eq_modulus (two_le_card_unitSet hP)
  · intro x _
    exact Finset.mem_Ico.mpr (nextGap_mem_Ico (two_le_card_unitSet hP) x)

/-- For even `P` and odd `D`, no arithmetic gap of length `D` exists in `unitSet P`. -/
theorem arithGapCount_eq_zero_of_odd {P D : ℕ} [NeZero P] (hP2 : 2 ∣ P) (hD : Odd D) :
    arithGapCount D P = 0 := by
  rw [arithGapCount_def, Finset.card_eq_zero]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨hxU, hxDU, _⟩
  let f := ZMod.castHom hP2 (ZMod 2)
  have hx1 : IsUnit (f x) := (mem_unitSet_iff.mp hxU).map f
  have hxD1 : IsUnit (f (x + (D : ZMod P))) := (mem_unitSet_iff.mp hxDU).map f
  have hz2 : ∀ z : ZMod 2, IsUnit z → z = 1 := by
    intro z hz
    have hlt : z.val < 2 := ZMod.val_lt z
    by_cases hz0 : z.val = 0
    · have : z = 0 := ZMod.val_injective 2 (by simpa using hz0)
      exact absurd (this ▸ hz) (by decide)
    · have hz1 : z.val = 1 := by omega
      have h1 : (1 : ZMod 2).val = 1 := rfl
      exact ZMod.val_injective 2 (hz1.trans h1.symm)
  have hfD : f (D : ZMod P) = 1 := by
    rw [map_natCast]
    rcases hD with ⟨k, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  have heq : (1 : ZMod 2) = 1 + 1 := by
    calc
      (1 : ZMod 2) = f (x + (D : ZMod P)) := (hz2 _ hxD1).symm
      _ = f x + f (D : ZMod P) := map_add f _ _
      _ = 1 + 1 := by rw [hz2 _ hx1, hfD]
  exact absurd heq (by decide)

/-- Even-filtered gap-count sum equals `P.totient` when `3 ≤ P` and `2 ∣ P`. -/
theorem sum_even_arithGapCount_eq_totient {P : ℕ} [NeZero P] (hP : 3 ≤ P) (hP2 : 2 ∣ P) :
    ∑ D ∈ (Finset.Ioo 0 P).filter Even, arithGapCount D P = P.totient := by
  rw [← sum_arithGapCount_eq_totient hP]
  refine Finset.sum_subset ?_ ?_
  · intro D hD
    have hD' := (Finset.mem_filter.mp hD).1
    rcases Finset.mem_Ioo.mp hD' with ⟨h1, h2⟩
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  · intro D hD hnot
    refine arithGapCount_eq_zero_of_odd hP2 (Nat.not_even_iff_odd.mp fun hev ↦ hnot ?_)
    rcases Finset.mem_Ico.mp hD with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, hev⟩

/-- Even-filtered weighted gap-count sum equals `P` when `3 ≤ P` and `2 ∣ P`. -/
theorem sum_even_mul_arithGapCount_eq_self {P : ℕ} [NeZero P] (hP : 3 ≤ P) (hP2 : 2 ∣ P) :
    ∑ D ∈ (Finset.Ioo 0 P).filter Even, D * arithGapCount D P = P := by
  calc
    ∑ D ∈ (Finset.Ioo 0 P).filter Even, D * arithGapCount D P =
        ∑ D ∈ Finset.Ico 1 P, D * arithGapCount D P := by
      refine Finset.sum_subset ?_ ?_
      · intro D hD
        have hD' := (Finset.mem_filter.mp hD).1
        rcases Finset.mem_Ioo.mp hD' with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨h1, h2⟩
      · intro D hD hnot
        have heven_not : ¬ Even D := fun hev ↦ by
          rcases Finset.mem_Ico.mp hD with ⟨h1, h2⟩
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, hev⟩)
        rw [arithGapCount_eq_zero_of_odd hP2 (Nat.not_even_iff_odd.mp heven_not), mul_zero]
    _ = P := sum_mul_arithGapCount_eq_self hP

/-- For every `p ≥ 5`, twice the Jacobsthal function of `primorial p` is strictly less than
`primorial p`. -/
theorem two_mul_jacobsthal_primorial_lt {p : ℕ} (hp5 : 5 ≤ p) :
    2 * Nat.jacobsthal (primorial p) < primorial p := by
  have hprod_pf : ∏ q ∈ (primorial p).primeFactors, q = primorial p := by
    rw [primeFactors_primorial, ← primorial_eq_prod_primesLE]
  let B : Finset ℕ := {2, 3, 5}
  let S : Finset ℕ := (primorial p).primeFactors \ B
  have hBsub : B ⊆ (primorial p).primeFactors := by
    intro q hq
    rw [primeFactors_primorial_eq]
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), Nat.prime_two⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), by decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hp5, by decide⟩
  have hunion : B ∪ S = (primorial p).primeFactors := Finset.union_sdiff_of_subset hBsub
  have hdisj : Disjoint B S := Finset.disjoint_sdiff
  have hBcard : B.card = 3 := by decide
  have hBprod : ∏ q ∈ B, q = 30 := by decide
  have hcard_pf : (primorial p).primeFactors.card = 3 + S.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hBcard]
  have hprim_ge : 30 * 2 ^ S.card ≤ primorial p := by
    have htwo : 2 ^ S.card ≤ ∏ q ∈ S, q := by
      calc
        2 ^ S.card = ∏ _q ∈ S, (2 : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ S, q :=
          Finset.prod_le_prod fun q hq ↦
            (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).two_le
    calc
      30 * 2 ^ S.card ≤ 30 * ∏ q ∈ S, q := Nat.mul_le_mul_left 30 htwo
      _ = (∏ q ∈ B, q) * ∏ q ∈ S, q := by rw [hBprod]
      _ = ∏ q ∈ B ∪ S, q := (Finset.prod_union hdisj).symm
      _ = primorial p := by rw [hunion, hprod_pf]
  have hjac_le : Nat.jacobsthal (primorial p) ≤ 8 * 2 ^ S.card := by
    have hkan := Nat.jacobsthal_le_two_pow_cardDistinctFactors (primorial_pos p)
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hcard_pf, pow_add] at hkan
    simpa using hkan
  have hpow_pos : 0 < 2 ^ S.card := pow_pos (by decide) S.card
  omega

/-- Any nonzero arithmetic gap length in `unitSet P` is bounded above by `Nat.jacobsthal P`. -/
theorem arithGapCount_le_jacobsthal {P D : ℕ} [NeZero P] (h : arithGapCount D P ≠ 0) :
    D ≤ Nat.jacobsthal P := by
  rw [arithGapCount_def, Finset.card_ne_zero] at h
  obtain ⟨x, hx⟩ := h
  have hmin := (Finset.mem_filter.mp hx).2.2.2
  by_contra hgt
  have hlt : Nat.jacobsthal P < D := by omega
  obtain ⟨i, hi, hcop⟩ :=
    (Nat.jacobsthal_le_iff_forall_nat (NeZero.pos P)).mp le_rfl (x.val + 1)
  have hmem_Ioo : 1 + i ∈ Finset.Ioo 0 D := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hunit : x + ((1 + i : ℕ) : ZMod P) ∈ unitSet P := by
    have heq : x + ((1 + i : ℕ) : ZMod P) = ((x.val + 1 + i : ℕ) : ZMod P) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [heq, mem_unitSet_iff, ZMod.isUnit_iff_coprime]
    exact hcop
  exact hmin (1 + i) hmem_Ioo hunit

/-- For `p ≥ 5` and `P = primorial p`, `gapCountK D P = arithGapCount D P`
whenever `D ≤ P / 2`. -/
theorem gapCountK_eq_arithGapCount_of_le_half_primorial {p P D : ℕ} [NeZero P]
    (hp5 : 5 ≤ p) (hP : P = primorial p) (hD : D ≤ P / 2) :
    gapCountK D P = arithGapCount D P := by
  have hjac := two_mul_jacobsthal_primorial_lt hp5
  rw [← hP] at hjac
  have hL : D + Nat.jacobsthal P < P := by omega
  have hDP : D < P := by omega
  set T : Finset (ZMod P) := {0, (D : ZMod P)}
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    simp [T]
  have hTlen : configLen T = D := configLen_pair_zero hDP
  rw [gapCountK_def, arithGapCount_eq_fwdKappa hDP, kappa_def, fwdKappa_def,
    consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT (hTlen.symm ▸ hL)]

/-- Weighted primorial circle gap-sum identity for `[NeZero P]` with `P = primorial p`. -/
theorem sum_even_mul_gapCountK_primorial_of_eq {p P : ℕ} [NeZero P]
    (hp5 : 5 ≤ p) (hP : P = primorial p) :
    ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, D * gapCountK D P = P := by
  have h30 : 30 ∣ P := by
    rw [hP, show (30 : ℕ) = primorial 5 by decide]
    exact primorial_dvd_primorial hp5
  have hP3 : 3 ≤ P := le_trans (by decide : 3 ≤ 30) (Nat.le_of_dvd (NeZero.pos P) h30)
  have hP2 : 2 ∣ P := dvd_trans (by decide : 2 ∣ 30) h30
  have hjac := two_mul_jacobsthal_primorial_lt hp5
  rw [← hP] at hjac
  have hsub :
      (Finset.Ioc 0 (P / 2)).filter Even ⊆ (Finset.Ioo 0 P).filter Even := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hIoc, hev⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨h0, hhalf⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h0, by omega⟩, hev⟩
  have hsum_eq :
      ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, D * gapCountK D P =
        ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, D * arithGapCount D P := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hle : D ≤ P / 2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).2
    rw [gapCountK_eq_arithGapCount_of_le_half_primorial hp5 hP hle]
  calc
    ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, D * gapCountK D P =
        ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, D * arithGapCount D P := hsum_eq
    _ = ∑ D ∈ (Finset.Ioo 0 P).filter Even, D * arithGapCount D P := by
      refine Finset.sum_subset hsub ?_
      intro D hD hnot
      rcases Finset.mem_filter.mp hD with ⟨hIoo, hev⟩
      have h0 : 0 < D := (Finset.mem_Ioo.mp hIoo).1
      have hgt : P / 2 < D := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0, by omega⟩, hev⟩)
      have hzero : arithGapCount D P = 0 := by
        by_contra hne
        have hle := arithGapCount_le_jacobsthal hne
        omega
      rw [hzero, mul_zero]
    _ = P := sum_even_mul_arithGapCount_eq_self hP3 hP2

/-- Weighted primorial circle gap-sum identity for `gapCountK` when `p ≥ 5`. -/
theorem sum_even_mul_gapCountK_primorial {p : ℕ} (hp5 : 5 ≤ p) :
    ∑ D ∈ (Finset.Ioc 0 (primorial p / 2)).filter Even,
      D * gapCountK D (primorial p) = primorial p :=
  sum_even_mul_gapCountK_primorial_of_eq hp5 rfl

/-- Primorial gap-count sum identity for `[NeZero P]` with `P = primorial p`. -/
theorem sum_even_gapCountK_primorial_of_eq {p P : ℕ} [NeZero P]
    (hp5 : 5 ≤ p) (hP : P = primorial p) :
    ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, gapCountK D P = P.totient := by
  have h30 : 30 ∣ P := by
    rw [hP, show (30 : ℕ) = primorial 5 by decide]
    exact primorial_dvd_primorial hp5
  have hP3 : 3 ≤ P := le_trans (by decide : 3 ≤ 30) (Nat.le_of_dvd (NeZero.pos P) h30)
  have hP2 : 2 ∣ P := dvd_trans (by decide : 2 ∣ 30) h30
  have hjac := two_mul_jacobsthal_primorial_lt hp5
  rw [← hP] at hjac
  have hsub :
      (Finset.Ioc 0 (P / 2)).filter Even ⊆ (Finset.Ioo 0 P).filter Even := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hIoc, hev⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨h0, hhalf⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h0, by omega⟩, hev⟩
  have hsum_eq :
      ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, gapCountK D P =
        ∑ D ∈ (Finset.Ioc 0 (P / 2)).filter Even, arithGapCount D P := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hle : D ≤ P / 2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).2
    rw [gapCountK_eq_arithGapCount_of_le_half_primorial hp5 hP hle]
  rw [hsum_eq, ← sum_even_arithGapCount_eq_totient hP3 hP2]
  refine Finset.sum_subset hsub ?_
  intro D hD hnot
  rcases Finset.mem_filter.mp hD with ⟨hIoo, hev⟩
  have h0 : 0 < D := (Finset.mem_Ioo.mp hIoo).1
  have hgt : P / 2 < D := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0, by omega⟩, hev⟩)
  by_contra hne
  have hle := arithGapCount_le_jacobsthal hne
  omega

/-- Primorial gap-count sum identity for `gapCountK` when `p ≥ 5`. -/
theorem sum_even_gapCountK_primorial {p : ℕ} (hp5 : 5 ≤ p) :
    ∑ D ∈ (Finset.Ioc 0 (primorial p / 2)).filter Even,
      gapCountK D (primorial p) = (primorial p).totient :=
  sum_even_gapCountK_primorial_of_eq hp5 rfl

/-! ### Appendix A (`KDP_listings`) coefficient-sum verification -/

/-- All 23 exact `(D, p★, [(c, b), ...])` listings from Appendix A (`D = 6, 8, ..., 50`). -/
def appendixAListings : List (ℕ × ℕ × List (ℤ × ℕ)) :=
  [ (6, 5, [(2, 2), (-2, 3)]),
    (8, 5, [(1, 2), (-2, 3), (1, 4)]),
    (10, 7, [(4, 2), (-6, 3), (2, 4)]),
    (12, 7, [(6, 2), (-14, 3), (10, 4), (-2, 5)]),
    (14, 11, [(18, 2), (-40, 3), (28, 4), (-6, 5)]),
    (16, 11, [(15, 2), (-40, 3), (36, 4), (-12, 5), (1, 6)]),
    (18, 11, [(30, 2), (-92, 3), (100, 4), (-44, 5), (6, 6)]),
    (20, 11, [(20, 2), (-78, 3), (116, 4), (-80, 5), (24, 6), (-2, 7)]),
    (22, 13, [(150, 2), (-504, 3), (632, 4), (-350, 5), (72, 6)]),
    (24, 13, [(270, 2), (-1088, 3), (1738, 4), (-1376, 5), (540, 6), (-84, 7)]),
    (26, 17, [(1620, 2), (-6688, 3), (11090, 4), (-9378, 5), (4224, 6), (-952, 7), (84, 8)]),
    (28, 17, [(1782, 2), (-7400, 3), (12312, 4), (-10400, 5), (4634, 6), (-1008, 7), (80, 8)]),
    (30, 17, [(3960, 2), (-19312, 3), (38958, 4), (-41768, 5), (25376, 6), (-8570, 7),
      (1446, 8), (-90, 9)]),
    (32, 17, [(1485, 2), (-8128, 3), (18833, 4), (-23992, 5), (18255, 6), (-8428, 7),
      (2287, 8), (-332, 9), (20, 10)]),
    (34, 19, [(23760, 2), (-122400, 3), (265734, 4), (-315120, 5), (220944, 6), (-92466, 7),
      (22120, 8), (-2700, 9), (128, 10)]),
    (36, 19, [(44550, 2), (-248688, 3), (592204, 4), (-783298, 5), (627720, 6), (-311962, 7),
      (94618, 8), (-16604, 9), (1516, 10), (-56, 11)]),
    (38, 23, [(400950, 2), (-2239104, 3), (5333232, 4), (-7045200, 5), (5612012, 6),
      (-2737436, 7), (788592, 8), (-120186, 9), (7140, 10)]),
    (40, 23, [(504900, 2), (-2915840, 3), (7236810, 4), (-10062640, 5), (8559382, 6),
      (-4558512, 7), (1490236, 8), (-279200, 9), (25632, 10), (-768, 11)]),
    (42, 23, [(908820, 2), (-5777920, 3), (16006998, 4), (-25293628, 5), (25040302, 6),
      (-16042408, 7), (6621546, 8), (-1691666, 9), (243872, 10), (-16210, 11), (294, 12)]),
    (44, 23, [(420750, 2), (-2834496, 3), (8400816, 4), (-14384852, 5), (15706264, 6),
      (-11377586, 7), (5507072, 8), (-1745434, 9), (342926, 10), (-37092, 11), (1632, 12)]),
    (46, 29, [(8330850, 2), (-55372800, 3), (161805900, 4), (-272787560, 5), (292530312, 6),
      (-207276852, 7), (97483328, 8), (-29693850, 9), (5502392, 10), (-541736, 11),
      (20016, 12)]),
    (48, 29, [(15904350, 2), (-110218240, 3), (337714368, 4), (-601500212, 5), (688462352, 6),
      (-528267460, 7), (274911048, 8), (-95882496, 9), (21589178, 10), (-2909644, 11),
      (201728, 12), (-4972, 13)]),
    (50, 29, [(10602900, 2), (-78453760, 3), (259208326, 4), (-503845272, 5), (638819850, 6),
      (-553348174, 7), (333200948, 8), (-139061136, 9), (39323050, 10), (-7178822, 11),
      (771934, 12), (-40444, 13), (600, 14)]) ]

/-- `appendixAListings` contains all 23 even gap entries from `D = 6` to `D = 50`. -/
theorem appendixAListings_length : appendixAListings.length = 23 := by
  decide

/-- Definitional unfolding of `appendixAListings`. -/
theorem appendixAListings_def :
    appendixAListings =
      [ (6, 5, [(2, 2), (-2, 3)]),
        (8, 5, [(1, 2), (-2, 3), (1, 4)]),
        (10, 7, [(4, 2), (-6, 3), (2, 4)]),
        (12, 7, [(6, 2), (-14, 3), (10, 4), (-2, 5)]),
        (14, 11, [(18, 2), (-40, 3), (28, 4), (-6, 5)]),
        (16, 11, [(15, 2), (-40, 3), (36, 4), (-12, 5), (1, 6)]),
        (18, 11, [(30, 2), (-92, 3), (100, 4), (-44, 5), (6, 6)]),
        (20, 11, [(20, 2), (-78, 3), (116, 4), (-80, 5), (24, 6), (-2, 7)]),
        (22, 13, [(150, 2), (-504, 3), (632, 4), (-350, 5), (72, 6)]),
        (24, 13, [(270, 2), (-1088, 3), (1738, 4), (-1376, 5), (540, 6), (-84, 7)]),
        (26, 17, [(1620, 2), (-6688, 3), (11090, 4), (-9378, 5), (4224, 6), (-952, 7), (84, 8)]),
        (28, 17, [(1782, 2), (-7400, 3), (12312, 4), (-10400, 5), (4634, 6), (-1008, 7), (80, 8)]),
        (30, 17, [(3960, 2), (-19312, 3), (38958, 4), (-41768, 5), (25376, 6), (-8570, 7),
          (1446, 8), (-90, 9)]),
        (32, 17, [(1485, 2), (-8128, 3), (18833, 4), (-23992, 5), (18255, 6), (-8428, 7),
          (2287, 8), (-332, 9), (20, 10)]),
        (34, 19, [(23760, 2), (-122400, 3), (265734, 4), (-315120, 5), (220944, 6), (-92466, 7),
          (22120, 8), (-2700, 9), (128, 10)]),
        (36, 19, [(44550, 2), (-248688, 3), (592204, 4), (-783298, 5), (627720, 6), (-311962, 7),
          (94618, 8), (-16604, 9), (1516, 10), (-56, 11)]),
        (38, 23, [(400950, 2), (-2239104, 3), (5333232, 4), (-7045200, 5), (5612012, 6),
          (-2737436, 7), (788592, 8), (-120186, 9), (7140, 10)]),
        (40, 23, [(504900, 2), (-2915840, 3), (7236810, 4), (-10062640, 5), (8559382, 6),
          (-4558512, 7), (1490236, 8), (-279200, 9), (25632, 10), (-768, 11)]),
        (42, 23, [(908820, 2), (-5777920, 3), (16006998, 4), (-25293628, 5), (25040302, 6),
          (-16042408, 7), (6621546, 8), (-1691666, 9), (243872, 10), (-16210, 11), (294, 12)]),
        (44, 23, [(420750, 2), (-2834496, 3), (8400816, 4), (-14384852, 5), (15706264, 6),
          (-11377586, 7), (5507072, 8), (-1745434, 9), (342926, 10), (-37092, 11), (1632, 12)]),
        (46, 29, [(8330850, 2), (-55372800, 3), (161805900, 4), (-272787560, 5), (292530312, 6),
          (-207276852, 7), (97483328, 8), (-29693850, 9), (5502392, 10), (-541736, 11),
          (20016, 12)]),
        (48, 29, [(15904350, 2), (-110218240, 3), (337714368, 4), (-601500212, 5),
          (688462352, 6), (-528267460, 7), (274911048, 8), (-95882496, 9), (21589178, 10),
          (-2909644, 11), (201728, 12), (-4972, 13)]),
        (50, 29, [(10602900, 2), (-78453760, 3), (259208326, 4), (-503845272, 5), (638819850, 6),
          (-553348174, 7), (333200948, 8), (-139061136, 9), (39323050, 10), (-7178822, 11),
          (771934, 12), (-40444, 13), (600, 14)]) ] := by
  rfl

/-- Every entry in `appendixAListings` has coefficient sum `0`. -/
theorem appendixAListings_sum_zero :
    ∀ entry ∈ appendixAListings, (entry.2.2.map Prod.fst).sum = 0 := by
  decide

/-! ### Appendix B `U(41#)` consistency and small `Table 1` reference checks -/

/-- Exact 37 `[D, K(D, 41#)]` pairs reported in Appendix B for `U(41#)`. -/
def u41GapCounts : List (ℕ × ℕ) :=
  [ (2, 8499244879125), (4, 8499244879125), (6, 11604850743850), (8, 3682730287600),
    (10, 4396116829650), (12, 3474628537016), (14, 1475437583074), (16, 741616123248),
    (18, 949982718776), (20, 230780018520), (22, 252605556450), (24, 199070346484),
    (26, 47895816494), (28, 45885975600), (30, 31307108764), (32, 3887806536),
    (34, 4391607498), (36, 3247427048), (38, 606169690), (40, 756088668),
    (42, 363563276), (44, 57663276), (46, 32658714), (48, 29314704),
    (50, 11018808), (52, 1684756), (54, 3980340), (56, 537324),
    (58, 371574), (60, 127928), (62, 9262), (64, 14400),
    (66, 7680), (68, 332), (70, 360), (72, 48), (74, 2) ]

/-- Definitional unfolding of `u41GapCounts`. -/
theorem u41GapCounts_def :
    u41GapCounts =
      [ (2, 8499244879125), (4, 8499244879125), (6, 11604850743850), (8, 3682730287600),
        (10, 4396116829650), (12, 3474628537016), (14, 1475437583074), (16, 741616123248),
        (18, 949982718776), (20, 230780018520), (22, 252605556450), (24, 199070346484),
        (26, 47895816494), (28, 45885975600), (30, 31307108764), (32, 3887806536),
        (34, 4391607498), (36, 3247427048), (38, 606169690), (40, 756088668),
        (42, 363563276), (44, 57663276), (46, 32658714), (48, 29314704),
        (50, 11018808), (52, 1684756), (54, 3980340), (56, 537324),
        (58, 371574), (60, 127928), (62, 9262), (64, 14400),
        (66, 7680), (68, 332), (70, 360), (72, 48), (74, 2) ] := by
  rfl

/-- Helper: Euler's totient of a product of a finite set of primes `S` equals
`∏ p ∈ S, (p - 1)`. -/
private theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hndvd : ¬ p ∣ ∏ q ∈ S, q := by
      intro hdvd
      obtain ⟨q, hqS, hpq⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdvd
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS' q hqS)).mp hpq
      exact hpS (hpeq ▸ hqS)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hndvd), Nat.totient_prime hp, ih hS']

/-- Exact prime factorization list up to `41` for `primorial 41`. -/
private theorem primesLE_forty_one :
    (Finset.Iic 41).filter Nat.Prime =
      ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by
  decide

/-- Exact value of `primorial 41`. -/
private theorem primorial_forty_one : primorial 41 = 304250263527210 := by
  rw [primorial_eq_prod_primesLE]
  have hle : Nat.primesLE 41 = (Finset.Iic 41).filter Nat.Prime := by
    ext q
    simp [Nat.mem_primesLE]
  rw [hle, primesLE_forty_one]
  decide

/-- Exact value of `(primorial 41).totient`. -/
private theorem totient_primorial_forty_one : (primorial 41).totient = 44144787456000 := by
  have hprod :
      primorial 41 = ∏ p ∈ (Finset.Iic 41).filter Nat.Prime, p := by
    rw [← primeFactors_primorial_eq 41, primeFactors_primorial, ← primorial_eq_prod_primesLE]
  rw [hprod, totient_prod_primes _ (fun _ hp ↦ (Finset.mem_filter.mp hp).2), primesLE_forty_one]
  decide

/-- The Appendix B gap counts for `U(41#)` satisfy `∑ D * K(D, 41#) = 41#`. -/
theorem u41GapCounts_weighted_sum :
    (u41GapCounts.map fun p ↦ p.1 * p.2).sum = primorial 41 := by
  rw [primorial_forty_one]
  decide

/-- The Appendix B gap counts for `U(41#)` satisfy `∑ K(D, 41#) = φ(41#)`. -/
theorem u41GapCounts_count_sum :
    (u41GapCounts.map Prod.snd).sum = (primorial 41).totient := by
  rw [totient_primorial_forty_one]
  decide

/-- Helper: for `D ≤ 23`, `gapCountK D 30 = arithGapCount D 30`. -/
private theorem gapCountK_thirty_eq_arithGapCount {D : ℕ} (hD : D ≤ 23) :
    gapCountK D 30 = arithGapCount D 30 := by
  have hL : D + Nat.jacobsthal 30 < 30 := by
    rw [Nat.jacobsthal_thirty]
    omega
  have hD30 : D < 30 := by omega
  set T : Finset (ZMod 30) := {0, (D : ZMod 30)}
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    simp [T]
  have hTlen : configLen T = D := configLen_pair_zero hD30
  rw [gapCountK_def, arithGapCount_eq_fwdKappa hD30, kappa_def, fwdKappa_def,
    consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT (hTlen.symm ▸ hL)]

/-- Exact `Table 1` arithmetic vanishing checks for `p = 2, 3` (`D ≥ primorial p`). -/
theorem table1_small_arith_vanishing :
    arithGapCount 4 2 = 0 ∧ arithGapCount 6 6 = 0 ∧ arithGapCount 8 6 = 0 := by
  have h2 : unitSet 2 = {1} := by
    rw [unitSet_def]
    decide
  have h6 : unitSet 6 = {1, 5} := by
    rw [unitSet_def]
    decide
  rw [arithGapCount_def, arithGapCount_def, arithGapCount_def, h2, h6]
  decide

/-- Exact `Table 1` reference values for `gapCountK D (primorial p)` at `p = 2, 3, 5`. -/
theorem table1_small_gapCountK_values :
    gapCountK 2 2 = 1 ∧ gapCountK 2 6 = 1 ∧ gapCountK 4 6 = 1 ∧
      gapCountK 2 30 = 3 ∧ gapCountK 4 30 = 3 ∧ gapCountK 6 30 = 2 ∧
      gapCountK 8 30 = 0 ∧ gapCountK 10 30 = 0 ∧ gapCountK 12 30 = 0 := by
  have h22 : gapCountK 2 2 = 1 := by
    have hT : ({0, ((2 : ℕ) : ZMod 2)} : Finset (ZMod 2)) = {0} := by decide
    rw [gapCountK_def, kappa_def, hT, consecCore_singleton_zero, card_unitSet]
    decide
  have h26 : gapCountK 2 6 = 1 := by
    have hu6 : unitSet 6 = {1, 5} := by
      rw [unitSet_def]
      decide
    have hcore : configCore ({0, ((2 : ℕ) : ZMod 6)} : Finset (ZMod 6)) (unitSet 6) = {5} := by
      rw [configCore_def, hu6]
      decide
    have h5 : (5 : ZMod 6) ∈
        consecCore ({0, ((2 : ℕ) : ZMod 6)} : Finset (ZMod 6)) (unitSet 6) := by
      rw [mem_consecCore_iff]
      have himg : (({0, ((2 : ℕ) : ZMod 6)} : Finset (ZMod 6)).image (5 + ·)) = unitSet 6 := by
        rw [hu6]
        decide
      rw [himg]
      exact isConsecutive_self (unitSet 6)
    have hconsec :
        consecCore ({0, ((2 : ℕ) : ZMod 6)} : Finset (ZMod 6)) (unitSet 6) = {5} :=
      Finset.Subset.antisymm (hcore ▸ consecCore_subset_configCore _ _)
        (Finset.singleton_subset_iff.mpr h5)
    rw [gapCountK_def, kappa_def, hconsec]
    decide
  have h46 : gapCountK 4 6 = 1 := by
    have hu6 : unitSet 6 = {1, 5} := by
      rw [unitSet_def]
      decide
    have hcore : configCore ({0, ((4 : ℕ) : ZMod 6)} : Finset (ZMod 6)) (unitSet 6) = {1} := by
      rw [configCore_def, hu6]
      decide
    have h1 : (1 : ZMod 6) ∈
        consecCore ({0, ((4 : ℕ) : ZMod 6)} : Finset (ZMod 6)) (unitSet 6) := by
      rw [mem_consecCore_iff]
      have himg : (({0, ((4 : ℕ) : ZMod 6)} : Finset (ZMod 6)).image (1 + ·)) = unitSet 6 := by
        rw [hu6]
        decide
      rw [himg]
      exact isConsecutive_self (unitSet 6)
    have hconsec :
        consecCore ({0, ((4 : ℕ) : ZMod 6)} : Finset (ZMod 6)) (unitSet 6) = {1} :=
      Finset.Subset.antisymm (hcore ▸ consecCore_subset_configCore _ _)
        (Finset.singleton_subset_iff.mpr h1)
    rw [gapCountK_def, kappa_def, hconsec]
    decide
  refine ⟨h22, h26, h46, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [gapCountK_thirty_eq_arithGapCount (by omega), arithGapCount_def, unitSet_thirty]
    decide

end

end Papers.arxiv_2311_06873
