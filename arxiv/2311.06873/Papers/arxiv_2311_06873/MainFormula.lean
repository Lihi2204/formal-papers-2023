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
public import Papers.arxiv_2311_06873.GeneralCounting
public import Papers.arxiv_2311_06873.SquarefreeUnits
import PaperLib.NumberTheory.Jacobsthal.UpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Consecutive Core Formula in `U(P)` and Pair Gap Expansion

Formalization of Section 3.2 (including Sections 3.2.1 and 3.2.2) of Steven Brown, *Distance
between consecutive elements of the multiplicative group of integers modulo $n$*
(`arXiv:2311.06873`):

* The unconditional sum-product formula for `fwdKappa` in `U(P)` for squarefree `P`, the repaired
  main formula for `kappa` under the complementary-arc and Jacobsthal conditions, and a concrete
  counterexample at `P = 30` (`5#`) showing that the literal unconditional formula fails.
* The rewritten expansion in terms of `primorialGapCoeff` for even configurations of length `2a`,
  both in the `max a 2` unified form and in the standard form for `2 ≤ a`.
* The prime-factor characterization of `primorial p` and the Jacobsthal–primorial bound
  `4 * p + Nat.jacobsthal (primorial p) < primorial p` for all primes `p ≥ 5`.
* The particularization to pair configurations `T = {0, 2a}` modulo primorials `P = p#` for
  `arithGapCount` and `gapCountK` (covering all primes `p ≥ 3` with `2 ≤ a < p`), together with a
  concrete counterexample at `p = 5, a = 1` showing that `a = 1` fails in the literal pair formula.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-! ### Main consecutive core formula in `U(P)` -/

/-- Unconditional sum-product formula for the forward-arc consecutive count `fwdKappa` in
`unitSet P` for any squarefree nonzero modulus `P`. -/
theorem fwdKappa_unitSet_eq_sum_prod {P : ℕ} [NeZero P] (hP : Squarefree P)
    (T : Finset (ZMod P)) :
    (fwdKappa T (unitSet P) : ℤ) =
      ∑ X ∈ (configCompl T).powerset,
        (-1 : ℤ) ^ X.card *
          ∏ q ∈ P.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) := by
  rw [fwdKappa_eq_alternating_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [nu_unitSet_of_squarefree_int hP]

/-- Repaired main formula for `kappa` in `unitSet P` under the complementary-arc condition. -/
theorem kappa_unitSet_eq_sum_prod_of_complementary_arc {P : ℕ} [NeZero P] (hP : Squarefree P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (harc : ∀ x ∈ consecCore T (unitSet P), ∃ w ∈ unitSet P, configLen T < (w - x).val) :
    (kappa T (unitSet P) : ℤ) =
      ∑ X ∈ (configCompl T).powerset,
        (-1 : ℤ) ^ X.card *
          ∏ q ∈ P.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) := by
  rw [kappa_def, consecCore_eq_fwdConsecCore_of_complementary_arc hT harc, ← fwdKappa_def]
  exact fwdKappa_unitSet_eq_sum_prod hP T

/-- Repaired main formula for `kappa` in `unitSet P` under the Jacobsthal bound
`configLen T + Nat.jacobsthal P < P`. -/
theorem kappa_unitSet_eq_sum_prod_of_jacobsthal {P : ℕ} [NeZero P] (hP : Squarefree P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hL : configLen T + Nat.jacobsthal P < P) :
    (kappa T (unitSet P) : ℤ) =
      ∑ X ∈ (configCompl T).powerset,
        (-1 : ℤ) ^ X.card *
          ∏ q ∈ P.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) :=
  kappa_unitSet_eq_sum_prod_of_complementary_arc hP hT fun x _ ↦
    exists_unit_in_complementary_arc_of_jacobsthal hL x

/-- Counterexample to the literal unconditional main formula at `P = 30 = primorial 5` and
`T = {0, 24}`: `kappa T (unitSet 30) = 2`, whereas the alternating sum-product evaluates to `0`. -/
theorem thm_main_formula_counterexample :
    let T : Finset (ZMod 30) := {0, 24}
    2 < (30 : ℕ) ∧ Squarefree (30 : ℕ) ∧ IsConfiguration T ∧
      (kappa T (unitSet 30) : ℤ) ≠
        ∑ X ∈ (configCompl T).powerset,
          (-1 : ℤ) ^ X.card *
            ∏ q ∈ (30 : ℕ).primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) := by
  dsimp only
  set T : Finset (ZMod 30) := {0, 24}
  rcases thm_cccf_counterexample_thirty with ⟨hgt, hsq, _, hT, _, hkappa, hfwd, _⟩
  refine ⟨hgt, hsq, hT, ?_⟩
  rw [← fwdKappa_unitSet_eq_sum_prod hsq T, hkappa, hfwd]
  decide

/-- The literal unconditional main formula for `kappa T (unitSet P)` is false in general. -/
theorem thm_main_formula_unconditional_false :
    ¬ ∀ (P : ℕ) [NeZero P], 2 < P → Squarefree P →
      ∀ T : Finset (ZMod P), IsConfiguration T →
        (kappa T (unitSet P) : ℤ) =
          ∑ X ∈ (configCompl T).powerset,
            (-1 : ℤ) ^ X.card *
              ∏ q ∈ P.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) := by
  intro h
  rcases thm_main_formula_counterexample with ⟨hgt, hsq, hT, hne⟩
  exact hne (h 30 hgt hsq {0, 24} hT)

/-! ### Rewritten formula in terms of `primorialGapCoeff` -/

/-- Any subset `T ⊆ ZMod P` of even canonical representatives with `configLen T = 2 * a` has
cardinality at most `a + 1`. -/
theorem card_le_add_one_of_even_config {P a : ℕ} [NeZero P] {T : Finset (ZMod P)}
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a) :
    T.card ≤ a + 1 := by
  have hsub : T.image ZMod.val ⊆ evenSet a := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    exact mem_evenSet_iff.mpr ⟨hTeven t ht, hTlen ▸ val_le_configLen ht⟩
  calc
    T.card = (T.image ZMod.val).card :=
      (Finset.card_image_of_injective T (ZMod.val_injective P)).symm
    _ ≤ (evenSet a).card := Finset.card_le_card hsub
    _ = a + 1 := card_evenSet a

/-- If `T ⊆ ZMod P` has even canonical representatives and `configLen T = 2 * a`, then any subset
`X ⊆ configCompl T` with `a + 1 - T.card < X.card` contains an element with an odd canonical
representative. -/
theorem exists_odd_of_card_gt_even_compl {P a : ℕ} [NeZero P] {T X : Finset (ZMod P)}
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a)
    (hXsub : X ⊆ configCompl T) (hXcard : a + 1 - T.card < X.card) :
    ∃ x ∈ X, Odd x.val := by
  by_contra hno
  push Not at hno
  have hXeven : ∀ x ∈ X, Even x.val := hno
  have hsub : (T ∪ X).image ZMod.val ⊆ evenSet a := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rcases Finset.mem_union.mp ht with htT | htX
    · exact mem_evenSet_iff.mpr ⟨hTeven t htT, hTlen ▸ val_le_configLen htT⟩
    · have hlt : t.val < 2 * a := hTlen ▸ (mem_configCompl_iff.mp (hXsub htX)).2
      exact mem_evenSet_iff.mpr ⟨hXeven t htX, le_of_lt hlt⟩
  have hdisj : Disjoint T X := Disjoint.mono_right hXsub (disjoint_configCompl T)
  have hle : T.card + X.card ≤ a + 1 := by
    calc
      T.card + X.card = (T ∪ X).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = ((T ∪ X).image ZMod.val).card :=
        (Finset.card_image_of_injective (T ∪ X) (ZMod.val_injective P)).symm
      _ ≤ (evenSet a).card := Finset.card_le_card hsub
      _ = a + 1 := card_evenSet a
  omega

/-- Rewriting of the sum-product formula for `fwdKappa` splitting prime factors at any threshold
`m` satisfying `2 ≤ m` and `a ≤ m`. -/
private theorem fwdKappa_unitSet_eq_sum_primorialGapCoeff_of_ge {P a m : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P) (hm2 : 2 ≤ m) (ham : a ≤ m)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a) :
    (fwdKappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff m (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (m < ·), ((q : ℤ) - k) := by
  have h2mem : 2 ∈ P.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hP2, NeZero.ne P⟩
  have h2mem_le : 2 ∈ P.primeFactors.filter (· ≤ m) :=
    Finset.mem_filter.mpr ⟨h2mem, hm2⟩
  have hTcard : T.card ≤ a + 1 := card_le_add_one_of_even_config hTeven hTlen
  let f : Finset (ZMod P) → ℤ := fun X ↦
    (-1 : ℤ) ^ X.card *
      ∏ q ∈ P.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ))
  have hvanish : ∀ X ∈ (configCompl T).powerset,
      ¬ X.card ≤ a + 1 - T.card → f X = 0 := by
    intro X hX hgt
    have hXsub : X ⊆ configCompl T := Finset.mem_powerset.mp hX
    have hcard : a + 1 - T.card < X.card := by omega
    obtain ⟨x, hxX, hxodd⟩ := exists_odd_of_card_gt_even_compl hTeven hTlen hXsub hcard
    have hodd : ∃ t ∈ T ∪ X, Odd t.val := ⟨x, Finset.mem_union_right T hxX, hxodd⟩
    dsimp only [f]
    rw [prod_primeFactors_eq_zero_of_exists_odd h2mem hT.union_left hodd, mul_zero]
  have hfilt :
      ∑ X ∈ (configCompl T).powerset, f X =
        ∑ X ∈ (configCompl T).powerset.filter (fun X ↦ X.card ≤ a + 1 - T.card), f X := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro X hX hnot
    refine hvanish X hX ?_
    intro hle
    exact hnot (Finset.mem_filter.mpr ⟨hX, hle⟩)
  have hfiber :
      ∑ X ∈ (configCompl T).powerset.filter (fun X ↦ X.card ≤ a + 1 - T.card), f X =
        ∑ j ∈ Finset.Iic (a + 1 - T.card), ∑ X ∈ (configCompl T).powersetCard j, f X := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic (a + 1 - T.card))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ a + 1 - T.card := Finset.mem_Iic.mp hj
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext X
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, hcard⟩
        exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨hsub, hcard ▸ hjle⟩, hcard⟩
    · intro X hX
      exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hX).2
  have hterm : ∀ j : ℕ,
      ∑ X ∈ (configCompl T).powersetCard j, f X =
        primorialGapCoeff m j P T *
          ∏ q ∈ P.primeFactors.filter (m < ·), ((q : ℤ) - ((T.card + j : ℕ) : ℤ)) := by
    intro j
    rw [primorialGapCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rcases Finset.mem_powersetCard.mp hX with ⟨hXsub, hXcard⟩
    have hsplit :
        ∏ q ∈ P.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) =
          (∏ q ∈ P.primeFactors.filter (· ≤ m),
              ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ))) *
            ∏ q ∈ P.primeFactors.filter (m < ·),
              ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not P.primeFactors (· ≤ m)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext q
      simp [not_le]
    dsimp only [f]
    rw [hsplit, ← mul_assoc]
    by_cases hodd : ∃ x ∈ X, Odd x.val
    · rcases hodd with ⟨x, hxX, hxodd⟩
      have hzero :
          ∏ q ∈ P.primeFactors.filter (· ≤ m),
              ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ)) = 0 :=
        prod_primeFactors_eq_zero_of_exists_odd h2mem_le hT.union_left
          ⟨x, Finset.mem_union_right T hxX, hxodd⟩
      rw [hzero, mul_zero, zero_mul, zero_mul]
    · push Not at hodd
      have hUXeven : ∀ t ∈ T ∪ X, Even t.val := by
        intro t ht
        rcases Finset.mem_union.mp ht with htT | htX
        · exact hTeven t htT
        · exact hodd t htX
      have hUXle : ∀ t ∈ T ∪ X, t.val ≤ 2 * a := by
        intro t ht
        rcases Finset.mem_union.mp ht with htT | htX
        · exact hTlen ▸ val_le_configLen htT
        · exact le_of_lt (hTlen ▸ (mem_configCompl_iff.mp (hXsub htX)).2)
      have hdisj : Disjoint T X := Disjoint.mono_right hXsub (disjoint_configCompl T)
      have hcardUX : (T ∪ X).card = T.card + j := by
        rw [Finset.card_union_of_disjoint hdisj, hXcard]
      congr 1
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hqpf, hmq⟩
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
      have hqne2 : q ≠ 2 := by omega
      have haq : a < q := by omega
      rw [card_configModDivisor_eq_of_even hqprime hqne2 haq hUXeven hUXle, hcardUX]
  rw [fwdKappa_unitSet_eq_sum_prod hP T]
  change ∑ X ∈ (configCompl T).powerset, f X = _
  rw [hfilt, hfiber]
  refine Finset.sum_bij (fun j _ ↦ T.card + j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjle : j ≤ a + 1 - T.card := Finset.mem_Iic.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact ⟨k - T.card, Finset.mem_Iic.mpr (by omega), by omega⟩
  · intro j _
    rw [hterm j, Nat.add_sub_cancel_left]

/-- Unified rewritten formula for `fwdKappa` in `unitSet P` using threshold `max a 2`, valid for
every `a : ℕ` including `a = 1`. -/
theorem fwdKappa_unitSet_eq_sum_primorialGapCoeff_max_two {P a : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a) :
    (fwdKappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff (max a 2) (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (max a 2 < ·), ((q : ℤ) - k) :=
  fwdKappa_unitSet_eq_sum_primorialGapCoeff_of_ge hP hP2 (le_max_right a 2) (le_max_left a 2)
    hT hTeven hTlen

/-- Rewritten formula for `fwdKappa` in `unitSet P` for even configurations of length `2 * a` with
`2 ≤ a`. -/
theorem fwdKappa_unitSet_eq_sum_primorialGapCoeff {P a : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P) (ha : 2 ≤ a)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a) :
    (fwdKappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff a (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (a < ·), ((q : ℤ) - k) :=
  fwdKappa_unitSet_eq_sum_primorialGapCoeff_of_ge hP hP2 ha le_rfl hT hTeven hTlen

/-- Repaired rewritten formula for `kappa` in `unitSet P` using threshold `max a 2`, under the
complementary-arc condition. -/
theorem kappa_unitSet_eq_sum_primorialGapCoeff_max_two_of_complementary_arc {P a : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a)
    (harc : ∀ x ∈ consecCore T (unitSet P), ∃ w ∈ unitSet P, 2 * a < (w - x).val) :
    (kappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff (max a 2) (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (max a 2 < ·), ((q : ℤ) - k) := by
  rw [kappa_def, consecCore_eq_fwdConsecCore_of_complementary_arc hT (hTlen.symm ▸ harc),
    ← fwdKappa_def]
  exact fwdKappa_unitSet_eq_sum_primorialGapCoeff_max_two hP hP2 hT hTeven hTlen

/-- Repaired rewritten formula for `kappa` in `unitSet P` using threshold `max a 2`, under the
Jacobsthal bound `2 * a + Nat.jacobsthal P < P`. -/
theorem kappa_unitSet_eq_sum_primorialGapCoeff_max_two {P a : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a)
    (hL : 2 * a + Nat.jacobsthal P < P) :
    (kappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff (max a 2) (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (max a 2 < ·), ((q : ℤ) - k) :=
  kappa_unitSet_eq_sum_primorialGapCoeff_max_two_of_complementary_arc
    hP hP2 hT hTeven hTlen fun x _ ↦ exists_unit_in_complementary_arc_of_jacobsthal hL x

/-- Repaired rewritten formula for `kappa` in `unitSet P` for even configurations of length `2 * a`
with `2 ≤ a`, under the complementary-arc condition. -/
theorem kappa_unitSet_eq_sum_primorialGapCoeff_of_complementary_arc {P a : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P) (ha : 2 ≤ a)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a)
    (harc : ∀ x ∈ consecCore T (unitSet P), ∃ w ∈ unitSet P, 2 * a < (w - x).val) :
    (kappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff a (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (a < ·), ((q : ℤ) - k) := by
  rw [kappa_def, consecCore_eq_fwdConsecCore_of_complementary_arc hT (hTlen.symm ▸ harc),
    ← fwdKappa_def]
  exact fwdKappa_unitSet_eq_sum_primorialGapCoeff hP hP2 ha hT hTeven hTlen

/-- Repaired rewritten formula for `kappa` in `unitSet P` for even configurations of length `2 * a`
with `2 ≤ a`, under the Jacobsthal bound `2 * a + Nat.jacobsthal P < P`. -/
theorem kappa_unitSet_eq_sum_primorialGapCoeff {P a : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P) (ha : 2 ≤ a)
    {T : Finset (ZMod P)} (hT : IsConfiguration T)
    (hTeven : ∀ t ∈ T, Even t.val) (hTlen : configLen T = 2 * a)
    (hL : 2 * a + Nat.jacobsthal P < P) :
    (kappa T (unitSet P) : ℤ) =
      ∑ k ∈ Finset.Icc T.card (a + 1),
        primorialGapCoeff a (k - T.card) P T *
          ∏ q ∈ P.primeFactors.filter (a < ·), ((q : ℤ) - k) :=
  kappa_unitSet_eq_sum_primorialGapCoeff_of_complementary_arc
    hP hP2 ha hT hTeven hTlen fun x _ ↦ exists_unit_in_complementary_arc_of_jacobsthal hL x

/-! ### Primorial prime factors and Jacobsthal–primorial bound -/

/-- The prime factors of `primorial p` are precisely the primes at most `p`. -/
theorem primeFactors_primorial_eq (p : ℕ) :
    (primorial p).primeFactors = (Finset.Iic p).filter Nat.Prime := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Iic, primorial_ne_zero,
    ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hdvd⟩
    exact ⟨hq.dvd_primorial_iff.mp hdvd, hq⟩
  · rintro ⟨hqp, hq⟩
    exact ⟨hq, hq.dvd_primorial_iff.mpr hqp⟩

/-- Filtering the prime factors of `primorial p` strictly above `a` yields the primes in `(a, p]`.
-/
private theorem primeFactors_primorial_filter_gt (a p : ℕ) :
    (primorial p).primeFactors.filter (a < ·) = (Finset.Ioc a p).filter Nat.Prime := by
  rw [primeFactors_primorial_eq, Finset.filter_filter]
  ext q
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
  tauto

/-- For every prime `p ≥ 5`, `4 * p + Nat.jacobsthal (primorial p) < primorial p`. -/
theorem four_mul_add_jacobsthal_primorial_lt {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    4 * p + Nat.jacobsthal (primorial p) < primorial p := by
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    have hprim5 : primorial 5 = 30 := by decide
    rw [hprim5, Nat.jacobsthal_thirty]
    omega
  · have hp6 : p ≠ 6 := by
      intro h
      subst h
      exact absurd hp (by decide)
    have hp7 : 7 ≤ p := by omega
    have hprod_pf : ∏ q ∈ (primorial p).primeFactors, q = primorial p := by
      rw [primeFactors_primorial, ← primorial_eq_prod_primesLE]
    have h2mem : 2 ∈ (primorial p).primeFactors := by
      rw [primeFactors_primorial_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), Nat.prime_two⟩
    have h3mem : 3 ∈ (primorial p).primeFactors := by
      rw [primeFactors_primorial_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), by decide⟩
    have h5mem : 5 ∈ (primorial p).primeFactors := by
      rw [primeFactors_primorial_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), by decide⟩
    have hpmem : p ∈ (primorial p).primeFactors := by
      rw [primeFactors_primorial_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hp⟩
    have h30p_le : 30 * p ≤ primorial p := by
      have hsub : ({2, 3, 5, p} : Finset ℕ) ⊆ (primorial p).primeFactors := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact h2mem
        · exact h3mem
        · exact h5mem
        · exact hpmem
      have hdvd : (∏ q ∈ ({2, 3, 5, p} : Finset ℕ), q) ∣ primorial p := by
        rw [← hprod_pf]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
      have hprod4 : ∏ q ∈ ({2, 3, 5, p} : Finset ℕ), q = 30 * p := by
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton]
        ring
      rw [hprod4] at hdvd
      exact Nat.le_of_dvd (primorial_pos p) hdvd
    let B : Finset ℕ := {2, 3, 5}
    let S : Finset ℕ := (primorial p).primeFactors \ B
    have hBsub : B ⊆ (primorial p).primeFactors := by
      intro q hq
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact h2mem
      · exact h3mem
      · exact h5mem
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
          _ ≤ ∏ q ∈ S, q := by
            refine Finset.prod_le_prod fun q hq ↦ ?_
            exact (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).two_le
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
    have hjac_bound : 3 * Nat.jacobsthal (primorial p) < primorial p := by omega
    omega

/-- For every prime `p ≥ 5` and `a < p`, `2 * a + Nat.jacobsthal (primorial p) < primorial p`. -/
theorem two_mul_add_jacobsthal_primorial_lt {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hap : a < p) : 2 * a + Nat.jacobsthal (primorial p) < primorial p := by
  have h := four_mul_add_jacobsthal_primorial_lt hp hp5
  omega

/-! ### Particularization for pairs `T = {0, 2a}` modulo `P = p#` -/

/-- Rewritten formula for the arithmetic forward gap count `arithGapCount (2 * a) P` modulo a
primorial `P = primorial p` when `2 ≤ a` and `2 * a < P`. -/
theorem arithGapCount_primorial_eq_sum {p P a : ℕ} [NeZero P] (hp : p.Prime)
    (hP : P = primorial p) (ha : 2 ≤ a) (h2aP : 2 * a < P) :
    (arithGapCount (2 * a) P : ℤ) =
      ∑ k ∈ Finset.Icc 2 (a + 1),
        primorialGapCoeff a (k - 2) P ({0, ((2 * a : ℕ) : ZMod P)} : Finset (ZMod P)) *
          ∏ q ∈ (Finset.Ioc a p).filter Nat.Prime, ((q : ℤ) - k) := by
  set T : Finset (ZMod P) := {0, ((2 * a : ℕ) : ZMod P)}
  have hPsq : Squarefree P := hP ▸ squarefree_primorial p
  have hP2 : 2 ∣ P := hP ▸ Nat.prime_two.dvd_primorial_iff.mpr hp.two_le
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    simp [T]
  have hTeven : ∀ t ∈ T, Even t.val := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp
    · rw [ZMod.val_natCast_of_lt h2aP]
      exact even_two_mul a
  have hTlen : configLen T = 2 * a := configLen_pair_zero h2aP
  have hne : (0 : ZMod P) ≠ ((2 * a : ℕ) : ZMod P) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt h2aP] at hval
    omega
  have hTcard : T.card = 2 := Finset.card_pair hne
  have hpf : P.primeFactors.filter (a < ·) = (Finset.Ioc a p).filter Nat.Prime := by
    rw [hP, primeFactors_primorial_filter_gt]
  rw [arithGapCount_eq_fwdKappa h2aP,
    fwdKappa_unitSet_eq_sum_primorialGapCoeff hPsq hP2 ha hT hTeven hTlen, hTcard, hpf]

/-- At the exceptional small primorial `P = 6 = primorial 3` and `a = 2`, the consecutive gap
count `gapCountK 4 6` coincides with `arithGapCount 4 6`. -/
private theorem gapCountK_four_six : gapCountK 4 6 = arithGapCount 4 6 := by
  have hunit6 : unitSet 6 = ({1, 5} : Finset (ZMod 6)) := by
    rw [unitSet_def]
    decide
  set T : Finset (ZMod 6) := {0, 4}
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hlen4 : configLen T = 4 := by
    rw [configLen_def]
    decide
  have hcore : configCore T (unitSet 6) = {1} := by
    rw [configCore_def, hunit6]
    decide
  have hfwd : fwdConsecCore T (unitSet 6) = {1} := by
    rw [fwdConsecCore_def, hcore, configCompl_def, hlen4, hunit6]
    decide
  have hconsec : consecCore T (unitSet 6) = fwdConsecCore T (unitSet 6) :=
    Finset.Subset.antisymm
      (hfwd.symm ▸ hcore ▸ consecCore_subset_configCore T (unitSet 6))
      (fwdConsecCore_subset_consecCore hT)
  rw [gapCountK_def, arithGapCount_eq_fwdKappa (by omega : 4 < 6), kappa_def, fwdKappa_def]
  exact congrArg Finset.card hconsec

/-- Repaired pair gap formula modulo a primorial `P = primorial p`, valid for every prime `p` and
every integer `a` with `2 ≤ a < p` (including `(p, a) = (3, 2)`). -/
theorem gapCountK_primorial_eq_sum {p P a : ℕ} [NeZero P] (hp : p.Prime)
    (hP : P = primorial p) (ha : 2 ≤ a) (hap : a < p) :
    (gapCountK (2 * a) P : ℤ) =
      ∑ k ∈ Finset.Icc 2 (a + 1),
        primorialGapCoeff a (k - 2) P ({0, ((2 * a : ℕ) : ZMod P)} : Finset (ZMod P)) *
          ∏ q ∈ (Finset.Ioc a p).filter Nat.Prime, ((q : ℤ) - k) := by
  by_cases hp3 : p = 3
  · have ha2 : a = 2 := by omega
    subst hp3 ha2
    have hP6 : P = 6 := by
      rw [hP]
      decide
    subst hP6
    have h46 : 2 * 2 < 6 := by omega
    rw [show 2 * 2 = 4 from rfl, gapCountK_four_six]
    exact arithGapCount_primorial_eq_sum hp hP ha h46
  · have hp4 : p ≠ 4 := by
      intro h
      subst h
      exact absurd hp (by decide)
    have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le
      omega
    have hL : 2 * a + Nat.jacobsthal P < P := by
      rw [hP]
      exact two_mul_add_jacobsthal_primorial_lt hp hp5 hap
    have h2aP : 2 * a < P := by omega
    set T : Finset (ZMod P) := {0, ((2 * a : ℕ) : ZMod P)}
    have hT : IsConfiguration T := by
      rw [isConfiguration_iff]
      simp [T]
    have hTlen : configLen T = 2 * a := configLen_pair_zero h2aP
    have hgap : gapCountK (2 * a) P = arithGapCount (2 * a) P := by
      rw [gapCountK_def, arithGapCount_eq_fwdKappa h2aP, kappa_def, fwdKappa_def,
        consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT (hTlen.symm ▸ hL)]
    rw [hgap]
    exact arithGapCount_primorial_eq_sum hp hP ha h2aP

/-- Counterexample showing that `a = 1` fails in the literal pair formula: at `p = 5`,
`P = 30 = primorial 5`, and `a = 1`, `gapCountK 2 30 = 3`, whereas the right-hand side vanishes
because `q = 2` enters the product `∏_{a < q ≤ p} (q - 2)`. -/
theorem eq_kappa_for_pairs_counterexample_a_one :
    Nat.Prime 5 ∧ primorial 5 = 30 ∧ 0 < (1 : ℕ) ∧ (1 : ℕ) < 5 ∧
      gapCountK (2 * 1) 30 = 3 ∧
      (∑ k ∈ Finset.Icc 2 (1 + 1),
        primorialGapCoeff 1 (k - 2) 30 ({0, ((2 * 1 : ℕ) : ZMod 30)} : Finset (ZMod 30)) *
          ∏ q ∈ (Finset.Ioc 1 5).filter Nat.Prime, ((q : ℤ) - k)) = 0 ∧
      (gapCountK (2 * 1) 30 : ℤ) ≠
        ∑ k ∈ Finset.Icc 2 (1 + 1),
          primorialGapCoeff 1 (k - 2) 30 ({0, ((2 * 1 : ℕ) : ZMod 30)} : Finset (ZMod 30)) *
            ∏ q ∈ (Finset.Ioc 1 5).filter Nat.Prime, ((q : ℤ) - k) := by
  have hp5 : Nat.Prime 5 := by decide
  have hprim5 : primorial 5 = 30 := by decide
  set T : Finset (ZMod 30) := {0, ((2 * 1 : ℕ) : ZMod 30)}
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hlen2 : configLen T = 2 := by
    rw [configLen_def]
    decide
  have hL : configLen T + Nat.jacobsthal 30 < 30 := by
    rw [hlen2, Nat.jacobsthal_thirty]
    omega
  have hgap : gapCountK (2 * 1) 30 = 3 := by
    have hcore : configCore T (unitSet 30) = {11, 17, 29} := by
      rw [configCore_def, unitSet_thirty]
      decide
    rw [gapCountK_def, kappa_def, consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT hL,
      fwdConsecCore_def, hcore, configCompl_def, hlen2, unitSet_thirty]
    decide
  have hrhs :
      (∑ k ∈ Finset.Icc 2 (1 + 1),
        primorialGapCoeff 1 (k - 2) 30 T *
          ∏ q ∈ (Finset.Ioc 1 5).filter Nat.Prime, ((q : ℤ) - k)) = 0 := by
    have hIcc : Finset.Icc 2 (1 + 1) = {2} := by decide
    have h2mem : 2 ∈ (Finset.Ioc 1 5).filter Nat.Prime := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
    rw [hIcc, Finset.sum_singleton]
    have hprod0 : ∏ q ∈ (Finset.Ioc 1 5).filter Nat.Prime, ((q : ℤ) - (2 : ℕ)) = 0 :=
      Finset.prod_eq_zero h2mem (by norm_num)
    rw [hprod0, mul_zero]
  refine ⟨hp5, hprim5, by omega, by omega, hgap, hrhs, ?_⟩
  rw [hgap, hrhs]
  decide

/-- The literal unconditional pair gap formula for `gapCountK (2 * a) (primorial p)` is false
for general `0 < a`. -/
theorem eq_kappa_for_pairs_unconditional_false :
    ¬ ∀ (p a : ℕ), p.Prime → 0 < a →
      (gapCountK (2 * a) (primorial p) : ℤ) =
        ∑ k ∈ Finset.Icc 2 (a + 1),
          primorialGapCoeff a (k - 2) (primorial p)
            ({0, ((2 * a : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) *
            ∏ q ∈ (Finset.Ioc a p).filter Nat.Prime, ((q : ℤ) - k) := by
  intro h
  rcases eq_kappa_for_pairs_counterexample_a_one with ⟨hp5, hprim5, ha1, -, -, -, hne⟩
  have h51 := h 5 1 hp5 ha1
  simp only [hprim5] at h51
  exact hne h51

/-- Unconditional non-degenerate witness for the repaired main formula and pair gap formula
at `p = 7`, `P = 210 = primorial 7`, and `a = 3` (`T = {0, 6}`). -/
theorem mainFormula_and_pairFormula_witness :
    let T : Finset (ZMod 210) := {0, 6}
    Nat.Prime 7 ∧ primorial 7 = 210 ∧ Squarefree (210 : ℕ) ∧ 2 ∣ (210 : ℕ) ∧
      2 ≤ (3 : ℕ) ∧ (3 : ℕ) < 7 ∧ IsConfiguration T ∧
      2 * 3 + Nat.jacobsthal 210 < 210 ∧ gapCountK 6 210 = 14 := by
  dsimp only
  set T : Finset (ZMod 210) := {0, 6}
  have hp7 : Nat.Prime 7 := by decide
  have hprim7 : primorial 7 = 210 := by decide
  have hsq : Squarefree (210 : ℕ) := hprim7 ▸ squarefree_primorial 7
  have h2 : 2 ∣ (210 : ℕ) := by decide
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hL : 2 * 3 + Nat.jacobsthal 210 < 210 := by
    rw [Nat.jacobsthal_two_hundred_ten]
    omega
  have hgap : gapCountK 6 210 = 14 := by
    have hsum := gapCountK_primorial_eq_sum hp7 hprim7.symm (by omega : 2 ≤ 3) (by omega : 3 < 7)
    have hpf210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
      rw [← hprim7, primeFactors_primorial_eq]
      decide
    have hrhs :
        (∑ k ∈ Finset.Icc 2 (3 + 1),
          primorialGapCoeff 3 (k - 2) 210 ({0, ((2 * 3 : ℕ) : ZMod 210)} : Finset (ZMod 210)) *
            ∏ q ∈ (Finset.Ioc 3 7).filter Nat.Prime, ((q : ℤ) - k)) = 14 := by
      simp only [primorialGapCoeff_def, configCompl_def, configLen_def, configModDivisor_def,
        hpf210]
      decide
    rw [hrhs] at hsum
    exact Int.ofNat.inj hsum
  exact ⟨hp7, hprim7, hsq, h2, by omega, by omega, hT, hL, hgap⟩

end

end Papers.arxiv_2311_06873
