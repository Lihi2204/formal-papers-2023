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

public import PaperLib.NumberTheory.ArithmeticFunction.NagellTotient
public import Papers.arxiv_2311_06873.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Configuration Counts in `U(P)` for Squarefree Moduli

Formalization of Section 3.1, the generalized totient comparisons (Euler and Nagell totients),
the repaired even-set injectivity lemma (together with a concrete counterexample at `a = 1, p = 2`
showing the necessity of `p ≠ 2`), and the odd-representative vanishing criterion in `U(P)` from
Steven Brown, *Distance between consecutive elements of the multiplicative group of integers
modulo $n$* (`arXiv:2311.06873`).

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

open PaperLib

public section

/-! ### Well-definedness and basic API for modular reduction of configurations -/

/-- For any divisor `q ∣ P`, reducing `t.val + k * P` modulo `q` is independent of the integer
multiple `k`. -/
theorem configModDivisor_rep_indep {P q : ℕ} (hq : q ∣ P) (t : ZMod P) (k : ℤ) :
    (((t.val : ℤ) + k * P : ℤ) : ZMod q) = (t.val : ZMod q) := by
  rcases hq with ⟨d, rfl⟩
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- For a nonzero modulus `q`, the reduced configuration `configModDivisor q T` has cardinality at
most `q`. -/
theorem card_configModDivisor_le {P q : ℕ} [NeZero q] (T : Finset (ZMod P)) :
    (configModDivisor q T).card ≤ q := by
  simpa [ZMod.card] using Finset.card_le_univ (configModDivisor q T)

/-- Reducing a subset of `ZMod P` modulo `P` itself returns the same subset. -/
theorem configModDivisor_self {P : ℕ} [NeZero P] (T : Finset (ZMod P)) :
    configModDivisor P T = T := by
  ext y
  simp only [mem_configModDivisor_iff, ZMod.natCast_zmod_val, exists_eq_right]

/-- Modular reduction is transitive along a chain of divisors `d ∣ q ∣ P`. -/
theorem configModDivisor_comp {P q d : ℕ} [NeZero P] [NeZero q]
    (hdq : d ∣ q) (hqP : q ∣ P) (T : Finset (ZMod P)) :
    configModDivisor d (configModDivisor q T) = configModDivisor d T := by
  rw [configModDivisor_eq_image_castHom hdq, configModDivisor_eq_image_castHom hqP,
    configModDivisor_eq_image_castHom (dvd_trans hdq hqP), Finset.image_image]
  refine Finset.image_congr fun t _ ↦ ?_
  change (ZMod.castHom hdq (ZMod d)).comp (ZMod.castHom hqP (ZMod q)) t =
    ZMod.castHom (dvd_trans hdq hqP) (ZMod d) t
  rw [ZMod.castHom_comp]

/-- For `q ∣ P` with `P ≠ 0`, reducing the image of a finite set of natural numbers in `ZMod P`
modulo `q` yields its direct image in `ZMod q`. -/
theorem configModDivisor_image_natCast {P q : ℕ} [NeZero P] (hq : q ∣ P) (S : Finset ℕ) :
    configModDivisor q (S.image (Nat.cast : ℕ → ZMod P)) =
      S.image (Nat.cast : ℕ → ZMod q) := by
  rw [configModDivisor_eq_image_castHom hq, Finset.image_image]
  refine Finset.image_congr fun s _ ↦ ?_
  exact map_natCast (ZMod.castHom hq (ZMod q)) s

/-! ### Prime-modulus formula, CRT multiplicativity, and squarefree product formula -/

/-- At modulus `1`, every configuration occurs once in `unitSet 1`. -/
theorem nu_unitSet_one (T : Finset (ZMod 1)) : nu T (unitSet 1) = 1 := by
  rw [nu_def]
  have hcore : configCore T (unitSet 1) = Finset.univ := by
    ext x
    simp only [mem_configCore_iff, mem_unitSet_iff, Finset.mem_univ, iff_true]
    intro t _
    exact isUnit_of_subsingleton (x + t)
  rw [hcore, Finset.card_univ, ZMod.card]

/-- Helper characterizing units in `ZMod p` for a prime `p` as nonzero elements. -/
private theorem isUnit_zmod_prime_iff {p : ℕ} [NeZero p] (hp : p.Prime) {y : ZMod p} :
    IsUnit y ↔ y ≠ 0 := by
  rw [← mem_unitSet_iff, mem_unitSet_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  constructor
  · intro hndvd hy
    subst hy
    exact hndvd (by simp)
  · intro hy hdvd
    have hzero : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt y)
    exact hy (ZMod.val_injective p (by simpa using hzero))

/-- For a prime `p` and any `T ⊆ ZMod p`, the configuration count in `unitSet p` is
`p - T.card`. -/
theorem nu_unitSet_prime {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) :
    nu T (unitSet p) = p - T.card := by
  rw [nu_def]
  have hcore : configCore T (unitSet p) = Finset.univ \ T.image (- ·) := by
    ext x
    simp only [mem_configCore_iff, mem_unitSet_iff, isUnit_zmod_prime_iff hp, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and]
    constructor
    · intro hx t ht htx
      exact hx t ht (by rw [← htx, neg_add_cancel])
    · intro hx t ht hzero
      exact hx t ht (eq_neg_of_add_eq_zero_left hzero).symm
  rw [hcore, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
    Finset.card_image_of_injective _ neg_injective]

/-- Helper identifying the first projection of `ZMod.chineseRemainder` with reduction of the
canonical representative. -/
private theorem chineseRemainder_fst_eq_val {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : Nat.Coprime m n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder hmn x).1 = (x.val : ZMod m) := by
  have hcast :
      ZMod.chineseRemainder hmn x = ZMod.chineseRemainder hmn (x.val : ZMod (m * n)) := by
    rw [ZMod.natCast_zmod_val]
  rw [hcast, map_natCast, Prod.fst_natCast]

/-- Helper identifying the second projection of `ZMod.chineseRemainder` with reduction of the
canonical representative. -/
private theorem chineseRemainder_snd_eq_val {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : Nat.Coprime m n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder hmn x).2 = (x.val : ZMod n) := by
  have hcast :
      ZMod.chineseRemainder hmn x = ZMod.chineseRemainder hmn (x.val : ZMod (m * n)) := by
    rw [ZMod.natCast_zmod_val]
  rw [hcast, map_natCast, Prod.snd_natCast]

/-- Chinese Remainder Theorem multiplicativity for `nu` on `unitSet (m * n)` when `m` and `n` are
coprime. -/
theorem nu_unitSet_mul {m n : ℕ} [NeZero m] [NeZero n] (hmn : Nat.Coprime m n)
    (T : Finset (ZMod (m * n))) :
    nu T (unitSet (m * n)) =
      nu (configModDivisor m T) (unitSet m) * nu (configModDivisor n T) (unitSet n) := by
  let e := ZMod.chineseRemainder hmn
  have hmem : ∀ x : ZMod (m * n),
      x ∈ configCore T (unitSet (m * n)) ↔
        e x ∈ configCore (configModDivisor m T) (unitSet m) ×ˢ
          configCore (configModDivisor n T) (unitSet n) := by
    intro x
    simp only [mem_configCore_iff, mem_unitSet_iff, Finset.mem_product,
      mem_configModDivisor_iff]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        have hunit : IsUnit (e (x + t)) := (hx t ht).map e.toRingHom
        rw [map_add, Prod.isUnit_iff] at hunit
        simpa [e, chineseRemainder_fst_eq_val] using hunit.1
      · rintro _ ⟨t, ht, rfl⟩
        have hunit : IsUnit (e (x + t)) := (hx t ht).map e.toRingHom
        rw [map_add, Prod.isUnit_iff] at hunit
        simpa [e, chineseRemainder_snd_eq_val] using hunit.2
    · rintro ⟨h1, h2⟩ t ht
      have hunit : IsUnit (e (x + t)) := by
        rw [map_add, Prod.isUnit_iff]
        refine ⟨?_, ?_⟩
        · simpa [e, chineseRemainder_fst_eq_val] using h1 (t.val : ZMod m) ⟨t, ht, rfl⟩
        · simpa [e, chineseRemainder_snd_eq_val] using h2 (t.val : ZMod n) ⟨t, ht, rfl⟩
      simpa [e] using hunit.map e.symm.toRingHom
  rw [nu_def, nu_def, nu_def, ← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    exact (hmem x).mp hx
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro p hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    exact (hmem (e.symm p)).mpr (by simpa [e] using hp)

/-- Product formula for the configuration count `nu T (unitSet P)` for any squarefree nonzero
modulus `P`. -/
theorem nu_unitSet_of_squarefree {P : ℕ} [NeZero P] (hP : Squarefree P)
    (T : Finset (ZMod P)) :
    nu T (unitSet P) = ∏ p ∈ P.primeFactors, (p - (configModDivisor p T).card) := by
  suffices h : ∀ k : ℕ, ∀ (P : ℕ) [NeZero P], Squarefree P → P.primeFactors.card = k →
      ∀ T : Finset (ZMod P),
        nu T (unitSet P) = ∏ p ∈ P.primeFactors, (p - (configModDivisor p T).card) by
    exact h P.primeFactors.card P hP rfl T
  intro k
  induction k with
  | zero =>
    intro P _ _ hcard T
    have hempty : P.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hP1 : P = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, NeZero.ne P⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty p hmem
    subst hP1
    rw [nu_unitSet_one, Nat.primeFactors_one, Finset.prod_empty]
  | succ k ih =>
    intro P _ hP hcard T
    have hne : P.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ P := Nat.dvd_of_mem_primeFactors hp_mem
    rcases hpdvd with ⟨m, rfl⟩
    have hm_ne : m ≠ 0 := right_ne_zero_of_mul (NeZero.ne (p * m))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero m := ⟨hm_ne⟩
    have hm_sq : Squarefree m := hP.of_mul_right
    have hp_not_dvd : ¬ p ∣ m := by
      intro hdvd
      have hsq : p * p ∣ p * m := mul_dvd_mul_left p hdvd
      exact hp.not_isUnit (hP p hsq)
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hp_not_dvd
    have hp_not_mem : p ∉ m.primeFactors := by
      intro hmem
      exact hp_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm_ne, hp.primeFactors, Finset.singleton_union]
    have hm_card : m.primeFactors.card = k := by
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem] at hcard
      omega
    rw [nu_unitSet_mul hcop T, nu_unitSet_prime hp, ih m hm_sq hm_card (configModDivisor m T),
      hpf, Finset.prod_insert hp_not_mem]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    rw [configModDivisor_comp hqm (dvd_mul_left m p) T]

/-- Integer-valued product formula for `nu T (unitSet P)` for a squarefree nonzero modulus `P`. -/
theorem nu_unitSet_of_squarefree_int {P : ℕ} [NeZero P] (hP : Squarefree P)
    (T : Finset (ZMod P)) :
    (nu T (unitSet P) : ℤ) =
      ∏ p ∈ P.primeFactors, ((p : ℤ) - ((configModDivisor p T).card : ℤ)) := by
  rw [nu_unitSet_of_squarefree hP T, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  let _ : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  exact Nat.cast_sub (card_configModDivisor_le T)

/-- Product formula for the number of shifts `x ∈ ZMod P` sending a finite set of natural numbers
`S` into `unitSet P`, for squarefree nonzero `P`. -/
theorem card_filter_add_mem_unitSet_of_squarefree {P : ℕ} [NeZero P] (hP : Squarefree P)
    (S : Finset ℕ) :
    (Finset.univ.filter fun x : ZMod P ↦ ∀ s ∈ S, x + (s : ZMod P) ∈ unitSet P).card =
      ∏ p ∈ P.primeFactors, (p - (S.image (Nat.cast : ℕ → ZMod p)).card) := by
  have hfilt :
      (Finset.univ.filter fun x : ZMod P ↦ ∀ s ∈ S, x + (s : ZMod P) ∈ unitSet P) =
        configCore (S.image (Nat.cast : ℕ → ZMod P)) (unitSet P) := by
    ext x
    simp
  rw [hfilt, ← nu_def, nu_unitSet_of_squarefree hP]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [configModDivisor_image_natCast (Nat.dvd_of_mem_primeFactors hp) S]

/-! ### Specializations to `P`, Euler's totient, and Nagell's totient -/

/-- The empty configuration occurs `P` times in `unitSet P`. -/
theorem nu_empty_unitSet {P : ℕ} [NeZero P] :
    nu (∅ : Finset (ZMod P)) (unitSet P) = P := by
  rw [nu_def, configCore_empty, Finset.card_univ, ZMod.card]

/-- Euler's totient function equals `nu {0} (unitSet P)`. -/
theorem totient_eq_nu_singleton_zero {P : ℕ} [NeZero P] :
    P.totient = nu ({0} : Finset (ZMod P)) (unitSet P) := by
  rw [nu_def, configCore_singleton_zero, card_unitSet]

/-- Nagell's totient function equals `nu {0, (n : ZMod P)} (unitSet P)`. -/
theorem nagellTotient_eq_nu_pair (n : ℤ) {P : ℕ} [NeZero P] :
    Nat.nagellTotient n P = nu ({0, (n : ZMod P)} : Finset (ZMod P)) (unitSet P) := by
  rw [Nat.nagellTotient_eq_card_filter, nu_def]
  refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mem_unitSet_iff_coprime] at hx
    rw [mem_configCore_iff]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [add_zero, neg_mem_unitSet_iff]
      exact hx.1
    · have hsub : -x + (n : ZMod P) = (n : ZMod P) - x := by ring
      rw [hsub]
      exact hx.2
  · intro _ _ _ _ hxy
    exact neg_injective hxy
  · intro u hu
    rw [mem_configCore_iff] at hu
    have hu0 : u ∈ unitSet P := by
      simpa using hu 0 (Finset.mem_insert_self _ _)
    have hun : u + (n : ZMod P) ∈ unitSet P :=
      hu (n : ZMod P) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨-u, ?_, neg_neg u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← mem_unitSet_iff_coprime]
    refine ⟨neg_mem_unitSet_iff.mpr hu0, ?_⟩
    have hsub : (n : ZMod P) - (-u) = u + (n : ZMod P) := by ring
    rw [hsub]
    exact hun

/-! ### Even-set injectivity modulo odd primes and counterexample at `p = 2` -/

/-- Helper for injectivity of `Nat.cast : ℕ → ZMod p` on `evenSet a` in the ordered case `j ≤ i`.
-/
private theorem eq_of_two_mul_mod_eq {a p i j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : a < p)
    (hi : i ≤ a) (hji : j ≤ i) (hmod : ((2 * i : ℕ) : ZMod p) = ((2 * j : ℕ) : ZMod p)) :
    i = j := by
  have hmodeq : 2 * j ≡ 2 * i [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod.symm
  have hdvd : p ∣ 2 * i - 2 * j := (Nat.modEq_iff_dvd' (by omega)).mp hmodeq
  rw [← Nat.mul_sub] at hdvd
  have hpdvd : p ∣ i - j := by
    rcases hp.dvd_mul.mp hdvd with h2 | hij
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
    · exact hij
  have hsub : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hpdvd (by omega)
  omega

/-- Reduction modulo an odd prime `p > a` is injective on every subset of `evenSet a`. -/
theorem card_image_cast_evenSet_eq {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : a < p)
    {Y : Finset ℕ} (hY : Y ⊆ evenSet a) :
    (Y.image (Nat.cast : ℕ → ZMod p)).card = Y.card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  rcases mem_evenSet_iff.mp (hY hx) with ⟨hx_even, hx_le⟩
  rcases mem_evenSet_iff.mp (hY hy) with ⟨hy_even, hy_le⟩
  rcases even_iff_exists_two_mul.mp hx_even with ⟨i, rfl⟩
  rcases even_iff_exists_two_mul.mp hy_even with ⟨j, rfl⟩
  rcases le_total j i with hji | hij
  · exact congrArg (2 * ·) (eq_of_two_mul_mod_eq hp hp2 hpa (by omega) hji hxy)
  · exact congrArg (2 * ·) (eq_of_two_mul_mod_eq hp hp2 hpa (by omega) hij hxy.symm).symm

/-- For `2 ≤ a` and a prime `p > a` (automatically odd), reduction modulo `p` is injective on
every subset of `evenSet a`. -/
theorem card_image_cast_evenSet_eq_of_two_le {a p : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hpa : a < p)
    {Y : Finset ℕ} (hY : Y ⊆ evenSet a) :
    (Y.image (Nat.cast : ℕ → ZMod p)).card = Y.card :=
  card_image_cast_evenSet_eq hp (by omega) hpa hY

/-- For an odd prime `p > a` and a subset `T ⊆ ZMod P` whose canonical representatives are even
and at most `2 * a`, reducing `T` modulo `p` preserves cardinality. -/
theorem card_configModDivisor_eq_of_even {P a p : ℕ} [NeZero P] (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : a < p) {T : Finset (ZMod P)} (hTeven : ∀ t ∈ T, Even t.val)
    (hTle : ∀ t ∈ T, t.val ≤ 2 * a) :
    (configModDivisor p T).card = T.card := by
  have hsub : T.image ZMod.val ⊆ evenSet a := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    exact mem_evenSet_iff.mpr ⟨hTeven t ht, hTle t ht⟩
  have hred : configModDivisor p T = (T.image ZMod.val).image (Nat.cast : ℕ → ZMod p) := by
    rw [configModDivisor_def, Finset.image_image]
    rfl
  rw [hred, card_image_cast_evenSet_eq hp hp2 hpa hsub,
    Finset.card_image_of_injective T (ZMod.val_injective P)]

/-- Counterexample showing that the hypothesis `p ≠ 2` is necessary for injectivity of reduction
modulo a prime `p > a` on subsets of `evenSet a`: at `a = 1` and `p = 2`, the image of `evenSet 1`
in `ZMod 2` collapses from `2` elements to `1`. -/
theorem lemma_one_counterexample :
    0 < (1 : ℕ) ∧ Nat.Prime 2 ∧ (1 : ℕ) < 2 ∧
      ((evenSet 1).image (Nat.cast : ℕ → ZMod 2)).card ≠ (evenSet 1).card := by
  refine ⟨by omega, Nat.prime_two, by omega, ?_⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  have himg : (evenSet 1).image (Nat.cast : ℕ → ZMod 2) = {0} := by
    ext z
    simp only [Finset.mem_image, mem_evenSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨m, ⟨hm_even, _⟩, rfl⟩
      rcases even_iff_exists_two_mul.mp hm_even with ⟨k, rfl⟩
      simp [h2]
    · rintro rfl
      exact ⟨0, ⟨Even.zero, by omega⟩, by simp⟩
  rw [himg, Finset.card_singleton, card_evenSet]
  omega

/-- Disproof of the unguarded even-set reduction claim without `p ≠ 2`. -/
theorem lemma_one_unconditional_false :
    ¬ ∀ (a p : ℕ), 0 < a → p.Prime → a < p → ∀ Y ⊆ evenSet a,
      (Y.image (Nat.cast : ℕ → ZMod p)).card = Y.card := by
  intro h
  obtain ⟨hpos, hp, hlt, hne⟩ := lemma_one_counterexample
  exact hne (h 1 2 hpos hp hlt (evenSet 1) Finset.Subset.rfl)

/-- Unconditional non-degenerate witness for `card_image_cast_evenSet_eq` at `a = 2`, `p = 3`,
and `Y = evenSet 2`. -/
theorem lemma_one_witness :
    0 < (2 : ℕ) ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ (2 : ℕ) < 3 ∧
      (evenSet 2).card = 3 ∧
      ((evenSet 2).image (Nat.cast : ℕ → ZMod 3)).card = (evenSet 2).card := by
  refine ⟨by omega, Nat.prime_three, by decide, by omega, card_evenSet 2, ?_⟩
  exact card_image_cast_evenSet_eq Nat.prime_three (by decide) (by omega) Finset.Subset.rfl

/-! ### Vanishing for configurations containing an odd representative -/

/-- Helper stating that every element of `ZMod 2` equals `0` or `1`. -/
private theorem zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  by_cases h0 : z.val = 0
  · left
    simpa [h0] using (ZMod.natCast_zmod_val z).symm
  · right
    have h1 : z.val = 1 := by omega
    simpa [h1] using (ZMod.natCast_zmod_val z).symm

/-- If a configuration `T ⊆ ZMod P` contains an element with an odd canonical representative, then
its reduction modulo `2` is all of `ZMod 2`. -/
theorem configModDivisor_two_eq_univ_of_exists_odd {P : ℕ} {T : Finset (ZMod P)}
    (hT : IsConfiguration T) (hodd : ∃ t ∈ T, Odd t.val) :
    configModDivisor 2 T = Finset.univ := by
  ext z
  simp only [Finset.mem_univ, iff_true, mem_configModDivisor_iff]
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · refine ⟨0, isConfiguration_iff.mp hT, ?_⟩
    simp
  · rcases hodd with ⟨t, ht, ⟨k, hk⟩⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    refine ⟨t, ht, ?_⟩
    rw [hk]
    simp [h2]

/-- A configuration containing an element with an odd canonical representative has reduced
cardinality `2` modulo `2`. -/
theorem card_configModDivisor_two_of_exists_odd {P : ℕ} {T : Finset (ZMod P)}
    (hT : IsConfiguration T) (hodd : ∃ t ∈ T, Odd t.val) :
    (configModDivisor 2 T).card = 2 := by
  rw [configModDivisor_two_eq_univ_of_exists_odd hT hodd, Finset.card_univ, ZMod.card]

/-- Any integer product over a finite set `S` containing `2` with factors
`q - (configModDivisor q T).card` vanishes when the configuration `T` has an odd
representative. -/
theorem prod_primeFactors_eq_zero_of_exists_odd {P : ℕ} {S : Finset ℕ} (h2 : 2 ∈ S)
    {T : Finset (ZMod P)} (hT : IsConfiguration T) (hodd : ∃ t ∈ T, Odd t.val) :
    ∏ q ∈ S, ((q : ℤ) - ((configModDivisor q T).card : ℤ)) = 0 := by
  refine Finset.prod_eq_zero h2 ?_
  rw [card_configModDivisor_two_of_exists_odd hT hodd]
  omega

/-- If `2 ∣ P` and a configuration `T ⊆ ZMod P` contains an element with an odd canonical
representative, then `nu T (unitSet P) = 0`. -/
theorem nu_unitSet_eq_zero_of_exists_odd {P : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T) (hodd : ∃ t ∈ T, Odd t.val) :
    nu T (unitSet P) = 0 := by
  rw [nu_def, Finset.card_eq_zero]
  ext x
  simp only [mem_configCore_iff, mem_unitSet_iff, Finset.notMem_empty, iff_false]
  intro hx
  let f := ZMod.castHom hP2 (ZMod 2)
  have hx0 : IsUnit (f x) := by
    have h0 : IsUnit x := by simpa using hx 0 (isConfiguration_iff.mp hT)
    exact h0.map f
  rcases hodd with ⟨t, ht, ⟨k, hk⟩⟩
  have hxt : IsUnit (f x + f t) := by
    rw [← map_add]
    exact (hx t ht).map f
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hft : f t = 1 := by
    have hval : f t = (t.val : ZMod 2) := by
      calc
        f t = f (t.val : ZMod P) := by rw [ZMod.natCast_zmod_val]
        _ = (t.val : ZMod 2) := map_natCast f t.val
    rw [hval, hk]
    simp [h2]
  have hfx : f x = 1 := by
    rcases zmod_two_eq_zero_or_one (f x) with h0 | h1
    · exact absurd h0 hx0.ne_zero
    · exact h1
  rw [hfx, hft] at hxt
  have hsum : (1 : ZMod 2) + 1 = 0 := by decide
  rw [hsum] at hxt
  exact hxt.ne_zero rfl

/-- For any primorial modulus `P = primorial p` with `p` prime, a configuration `T ⊆ ZMod P`
containing an element with an odd canonical representative has `nu T (unitSet P) = 0`. -/
theorem nu_unitSet_primorial_eq_zero_of_exists_odd {p P : ℕ} [NeZero P]
    (hp : p.Prime) (hP : P = primorial p) {T : Finset (ZMod P)}
    (hT : IsConfiguration T) (hodd : ∃ t ∈ T, Odd t.val) :
    nu T (unitSet P) = 0 := by
  have hPsq : Squarefree P := hP ▸ squarefree_primorial p
  have h2dvd : 2 ∣ P := hP ▸ Nat.prime_two.dvd_primorial_iff.mpr hp.two_le
  have h2mem : 2 ∈ P.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, NeZero.ne P⟩
  rw [nu_unitSet_of_squarefree hPsq T]
  refine Finset.prod_eq_zero h2mem ?_
  rw [card_configModDivisor_two_of_exists_odd hT hodd]
  rfl

/-- If `2 ∣ P` and a configuration `T ⊆ ZMod P` has nonzero count in `unitSet P`, then every
element of `T` has an even canonical representative. -/
theorem even_val_of_nu_unitSet_ne_zero {P : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T) (hnu : nu T (unitSet P) ≠ 0) :
    ∀ t ∈ T, Even t.val := by
  intro t ht
  by_contra hne
  exact hnu (nu_unitSet_eq_zero_of_exists_odd hP2 hT ⟨t, ht, Nat.not_even_iff_odd.mp hne⟩)

/-- Unconditional non-degenerate witness for the squarefree configuration count formula and
Nagell's totient specialization at `P = 30` and `T = {0, 2, 6}`. -/
theorem nu_unitSet_of_squarefree_witness :
    let T : Finset (ZMod 30) := {0, 2, 6}
    Squarefree (30 : ℕ) ∧ 2 < (30 : ℕ) ∧ IsConfiguration T ∧ T.card = 3 ∧
      nu T (unitSet 30) = 2 ∧ Nat.nagellTotient 2 30 = 3 := by
  dsimp only
  set T : Finset (ZMod 30) := {0, 2, 6}
  have hsq : Squarefree (30 : ℕ) := by
    rw [show (30 : ℕ) = 2 * 15 by norm_num, Nat.squarefree_mul_iff]
    refine ⟨by decide, (by decide : Nat.Prime 2).squarefree, ?_⟩
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by decide, (by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hcard : T.card = 3 := by decide
  have hnu : nu T (unitSet 30) = 2 := by
    have h15 : Nat.Coprime 2 15 := by decide
    have h35 : Nat.Coprime 3 5 := by decide
    rw [nu_unitSet_mul h15 T, nu_unitSet_mul h35,
      configModDivisor_comp (by decide) (by decide) T,
      configModDivisor_comp (by decide) (by decide) T,
      nu_unitSet_prime Nat.prime_two, nu_unitSet_prime Nat.prime_three,
      nu_unitSet_prime Nat.prime_five]
    simp only [configModDivisor_def]
    decide
  have hnag : Nat.nagellTotient 2 30 = 3 := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
      Nat.nagellTotient_mul 2 (by decide : Nat.Coprime 2 (3 * 5)),
      Nat.nagellTotient_mul 2 (by decide : Nat.Coprime 3 5),
      Nat.nagellTotient_prime 2 Nat.prime_two,
      Nat.nagellTotient_prime 2 Nat.prime_three,
      Nat.nagellTotient_prime 2 Nat.prime_five]
    decide
  exact ⟨hsq, by omega, hT, hcard, hnu, hnag⟩

end

end Papers.arxiv_2311_06873
