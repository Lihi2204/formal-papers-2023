module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09081.FullRankBound
public import Papers.arxiv_2307_09081.SubRankBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sub-Rank Extremal Predicates and CRT Lower Bounds for `r(n)` and `r(n) + 1`

This module defines the exact sub-rank extremal conditions from parts `(i)` and `(ii)` of Theorem
3.8 of Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal
diameter of integral circulant graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), proves the
odd-representative injection equivalence in the `n % 4 = 2` regime, and establishes the matching
Chinese remainder lower bounds `(icgGraph n D).diam ≥ maxDiamBound n + 1` (`n % 4 = 2`) and
`(icgGraph n D).diam ≥ maxDiamBound n` (`n % 4 ≠ 2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.SubRankModFourTwoExtremalCond`: exact extremal condition for
  `(icgGraph n D).diam = maxDiamBound n + 1` when `n % 4 = 2`.
* `Papers.arxiv_2307_09081.SubRankNonModFourTwoExtremalCond`: exact extremal condition for
  `(icgGraph n D).diam = maxDiamBound n` when `n % 4 ≠ 2`.
* `Papers.arxiv_2307_09081.subRankModFourTwoExtremalCond_iff_exists_odd_injection`: equivalence
  between `SubRankModFourTwoExtremalCond` and the odd-representative private-prime injection
  condition when `n % 4 = 2`.
* `Papers.arxiv_2307_09081.diam_ge_of_subRankModFourTwoExtremalCond`,
  `Papers.arxiv_2307_09081.diam_ge_of_subRankNonModFourTwoExtremalCond`: lower-bound halves of
  Theorem 3.8 `(ii)` and `(i)`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.8
  (`\label{thm:t<k}`, parts `(i)` and `(ii)`, lines 1077–1157).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Extremal Predicates and Odd-Representative Injection Equivalence -/

/-- Exact extremal condition for `(icgGraph n D).diam = maxDiamBound n + 1` in the sub-rank
regime `D.card < n.primeFactors.card` when `n % 4 = 2`. -/
def SubRankModFourTwoExtremalCond (n : ℕ) (D : Finset ℕ) : Prop :=
  (∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) ∧
    (∀ q ∈ n.primeFactors, 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d) ∧
    (∀ d ∈ D,
      (2 ∈ privatePrimes n D d →
        (privatePrimes n D d).card = 2 ∧ ∀ q ∈ privatePrimes n D d, padicValNat q n = 1) ∧
      (2 ∉ privatePrimes n D d →
        (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤ 2))

/-- Definitional unfolding of `SubRankModFourTwoExtremalCond`. -/
theorem SubRankModFourTwoExtremalCond_def (n : ℕ) (D : Finset ℕ) :
    SubRankModFourTwoExtremalCond n D =
      ((∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) ∧
        (∀ q ∈ n.primeFactors, 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d) ∧
        (∀ d ∈ D,
          (2 ∈ privatePrimes n D d →
            (privatePrimes n D d).card = 2 ∧ ∀ q ∈ privatePrimes n D d, padicValNat q n = 1) ∧
          (2 ∉ privatePrimes n D d →
            (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤ 2))) := by rfl

/-- Characterization equivalence for `SubRankModFourTwoExtremalCond`. -/
@[simp, grind =]
theorem subRankModFourTwoExtremalCond_iff {n : ℕ} {D : Finset ℕ} :
    SubRankModFourTwoExtremalCond n D ↔
      (∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) ∧
        (∀ q ∈ n.primeFactors, 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d) ∧
        (∀ d ∈ D,
          (2 ∈ privatePrimes n D d →
            (privatePrimes n D d).card = 2 ∧ ∀ q ∈ privatePrimes n D d, padicValNat q n = 1) ∧
          (2 ∉ privatePrimes n D d →
            (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤ 2)) := by rfl

/-- Exact extremal condition for `(icgGraph n D).diam = maxDiamBound n` in the sub-rank regime
`D.card < n.primeFactors.card` when `n % 4 ≠ 2`. -/
def SubRankNonModFourTwoExtremalCond (n : ℕ) (D : Finset ℕ) : Prop :=
  (∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d) ∧
    (2 ∈ n.primeFactors → ∀ d₂ ∈ D, 2 ∈ privatePrimes n D d₂ →
      (privatePrimes n D d₂).card = 1 → ∀ d ∈ D, d ≠ d₂ → 4 ∣ d) ∧
    (∀ d ∈ D,
      (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤
        if 2 ∈ privatePrimes n D d then 3 else 2)

/-- Definitional unfolding of `SubRankNonModFourTwoExtremalCond`. -/
theorem SubRankNonModFourTwoExtremalCond_def (n : ℕ) (D : Finset ℕ) :
    SubRankNonModFourTwoExtremalCond n D =
      ((∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) ∧
        (∀ q ∈ n.primeFactors, q ≠ 2 → 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d) ∧
        (2 ∈ n.primeFactors → ∀ d₂ ∈ D, 2 ∈ privatePrimes n D d₂ →
          (privatePrimes n D d₂).card = 1 → ∀ d ∈ D, d ≠ d₂ → 4 ∣ d) ∧
        (∀ d ∈ D,
          (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤
            if 2 ∈ privatePrimes n D d then 3 else 2)) := by rfl

/-- Characterization equivalence for `SubRankNonModFourTwoExtremalCond`. -/
@[simp, grind =]
theorem subRankNonModFourTwoExtremalCond_iff {n : ℕ} {D : Finset ℕ} :
    SubRankNonModFourTwoExtremalCond n D ↔
      (∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) ∧
        (∀ q ∈ n.primeFactors, q ≠ 2 → 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d) ∧
        (2 ∈ n.primeFactors → ∀ d₂ ∈ D, 2 ∈ privatePrimes n D d₂ →
          (privatePrimes n D d₂).card = 1 → ∀ d ∈ D, d ≠ d₂ → 4 ∣ d) ∧
        (∀ d ∈ D,
          (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤
            if 2 ∈ privatePrimes n D d then 3 else 2) := by rfl

private def primeWeight (n q : ℕ) : ℕ := if padicValNat q n = 1 then 1 else 2

private lemma one_le_primeWeight (n q : ℕ) : 1 ≤ primeWeight n q := by
  dsimp only [primeWeight]; split_ifs <;> omega

private lemma padicValNat_pos_of_pf {n q : ℕ} (hq : q ∈ n.primeFactors) :
    1 ≤ padicValNat q n := by
  obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp hq
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  exact hp.factorization_pos_of_dvd hn0 hd

private lemma prime_sq_dvd_iff_one_lt_padicValNat {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0) :
    p ^ 2 ∣ d ↔ 1 < padicValNat p d := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def d hp, hp.pow_dvd_iff_le_factorization hd0]
  omega

private lemma one_lt_padicValNat_two_of_mem_of_mod_four_ne_two {n : ℕ}
    (h2 : 2 ∈ n.primeFactors) (hn4 : n % 4 ≠ 2) : 1 < padicValNat 2 n := by
  obtain ⟨_, ⟨k, rfl⟩, hn0⟩ := Nat.mem_primeFactors.mp h2
  exact (prime_sq_dvd_iff_one_lt_padicValNat Nat.prime_two hn0).mp ⟨k / 2, by omega⟩

private lemma primeWeight_two_of_ne_two {n : ℕ} (h2 : 2 ∈ n.primeFactors) (hn4 : n % 4 ≠ 2) :
    primeWeight n 2 = 2 := by
  have := one_lt_padicValNat_two_of_mem_of_mod_four_ne_two h2 hn4
  simp [primeWeight, show padicValNat 2 n ≠ 1 by omega]

private lemma eq_of_mem_privatePrimes {n : ℕ} {D : Finset ℕ} {d₁ d₂ q : ℕ}
    (hd₂ : d₂ ∈ D) (hq₁ : q ∈ privatePrimes n D d₁) (hq₂ : q ∈ privatePrimes n D d₂) :
    d₁ = d₂ :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd₂ hne) hq₁ hq₂

private lemma mem_of_image_univ {t : ℕ} {f : Fin t → ℕ} {S : Finset ℕ}
    (hf : Finset.univ.image f = S) {x : ℕ} (hx : x ∈ S) : ∃ i, f i = x :=
  let ⟨i, _, hi⟩ := Finset.mem_image.mp (hf.symm ▸ hx); ⟨i, hi⟩

private lemma image_univ_mem {t : ℕ} {f : Fin t → ℕ} {S : Finset ℕ}
    (hf : Finset.univ.image f = S) (i : Fin t) : f i ∈ S :=
  hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)

private lemma exists_fin_enum (D : Finset ℕ) :
    ∃ d : Fin D.card → ℕ, Finset.univ.image d = D ∧ Function.Injective d := by
  let e : Fin D.card ≃ D := D.equivFin.symm
  refine ⟨fun i ↦ (e i).1, ?_, Subtype.val_injective.comp e.injective⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

private lemma selector_mem_privatePrimes {n t : ℕ} {D : Finset ℕ} {d p : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (h_nd : ∀ i, ¬ p i ∣ d i) (h_dv : ∀ i j, j ≠ i → p j ∣ d i) (i : Fin t) :
    p i ∈ privatePrimes n D (d i) :=
  mem_privatePrimes_iff.mpr ⟨hp_mem i, h_nd i, fun _ hd' hne ↦
    let ⟨j, hj⟩ := mem_of_image_univ hd_img hd'
    hj ▸ h_dv j i fun h ↦ hne (hj.symm.trans (congrArg d h.symm))⟩

private lemma exists_ne_of_two_le_card {S : Finset ℕ} (h : 2 ≤ S.card) (a : ℕ) :
    ∃ b ∈ S, b ≠ a :=
  let ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  if hxa : x = a then ⟨y, hy, hxa ▸ hxy.symm⟩ else ⟨x, hx, hxa⟩

private lemma eq_pair_and_val_one_of_sum_primeWeight_le_two {n : ℕ} {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hsum : (∑ r ∈ S, primeWeight n r) ≤ 2) :
    S = {a, b} ∧ padicValNat a n = 1 ∧ padicValNat b n = 1 := by
  have hsub : ({a, b} : Finset ℕ) ⊆ S := Finset.insert_subset_iff.mpr ⟨ha, by simpa⟩
  have hsp := (Finset.sum_le_sum_of_subset (f := primeWeight n) hsub).trans hsum
  rw [Finset.sum_pair hab] at hsp
  have hval : padicValNat a n = 1 ∧ padicValNat b n = 1 := by
    dsimp only [primeWeight] at hsp; split_ifs at hsp <;> omega
  refine ⟨Finset.eq_of_subset_of_card_le (fun r hr ↦ by_contra fun hr_not ↦ ?_)
    (Finset.card_le_card hsub), hval⟩
  have h3 := (Finset.sum_le_sum_of_subset (f := primeWeight n)
    (Finset.insert_subset hr hsub)).trans hsum
  rw [Finset.sum_insert hr_not, Finset.sum_pair hab] at h3
  have := one_le_primeWeight n r; dsimp only [primeWeight] at h3; split_ifs at h3 <;> omega

/-- When `n % 4 = 2`, `SubRankModFourTwoExtremalCond n D` is equivalent to the existence of
odd private-prime representatives `p : Fin D.card → ℕ` satisfying `FullRankExtremalCondI n d p`
together with an injective assignment `f` mapping every remaining prime factor `q` of `n` to the
unique divisor `d (f q)` not divisible by `q`, with `padicValNat q n = 1` and
`padicValNat (p (f q)) n = 1`. -/
theorem subRankModFourTwoExtremalCond_iff_exists_odd_injection {n : ℕ} (_hn4 : n % 4 = 2)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) :
    SubRankModFourTwoExtremalCond n D ↔
      ∃ (d p : Fin D.card → ℕ)
        (f : ↥(n.primeFactors \ Finset.univ.image p) → Fin D.card),
        Finset.univ.image d = D ∧ (∀ i, p i ∈ n.primeFactors) ∧ Function.Injective p ∧
        (∀ i, Odd (p i)) ∧ (∀ i, ¬ p i ∣ d i) ∧ (∀ i j, j ≠ i → p j ∣ d i) ∧
        FullRankExtremalCondI n d p ∧ Function.Injective f ∧
        ∀ q : ↥(n.primeFactors \ Finset.univ.image p),
          q.1 ∈ privatePrimes n D (d (f q)) ∧
            padicValNat q.1 n = 1 ∧ padicValNat (p (f q)) n = 1 := by
  classical
  have hd0 : ∀ x ∈ D, x ≠ 0 := fun x hx ↦
    (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp (hD hx)).1 (by omega)).ne'
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    obtain ⟨d, hd_img, hd_inj⟩ := exists_fin_enum D; have hd_mem := image_univ_mem hd_img
    choose p hp_priv hp_odd using (fun i : Fin D.card ↦
      if h2 : 2 ∈ privatePrimes n D (d i) then
        let ⟨r, hr, hne⟩ := exists_ne_of_two_le_card (by rw [((hc3 _ (hd_mem i)).1 h2).1]) 2
        ⟨r, hr, (Nat.prime_of_mem_primeFactors (mem_privatePrimes_iff.mp hr).1).odd_of_ne_two hne⟩
      else let ⟨r, hr⟩ := hpriv (d i) (hd_mem i)
        ⟨r, hr, (Nat.prime_of_mem_primeFactors (mem_privatePrimes_iff.mp hr).1).odd_of_ne_two
          fun h ↦ h2 (h ▸ hr)⟩ : ∀ i, ∃ r ∈ privatePrimes n D (d i), Odd r)
    have hp_mem : ∀ i, p i ∈ n.primeFactors := fun i ↦ (mem_privatePrimes_iff.mp (hp_priv i)).1
    have h_dv : ∀ i j, j ≠ i → p j ∣ d i := fun i j hji ↦
      (mem_privatePrimes_iff.mp (hp_priv j)).2.2 (d i) (hd_mem i) (hd_inj.ne hji.symm)
    choose f hf_priv using (fun q : ↥(n.primeFactors \ Finset.univ.image p) ↦
      let ⟨_, hx, hqx⟩ := hc1 q.1 (Finset.mem_sdiff.mp q.2).1
      let ⟨i, hi⟩ := mem_of_image_univ hd_img hx; ⟨i, hi ▸ hqx⟩ :
      ∀ q : ↥(n.primeFactors \ Finset.univ.image p), ∃ i, q.1 ∈ privatePrimes n D (d i))
    have hpair : ∀ q : ↥(n.primeFactors \ Finset.univ.image p),
        privatePrimes n D (d (f q)) = {q.1, p (f q)} ∧
          padicValNat q.1 n = 1 ∧ padicValNat (p (f q)) n = 1 := fun q ↦
      eq_pair_and_val_one_of_sum_primeWeight_le_two (hf_priv q) (hp_priv (f q))
        (fun h ↦ (Finset.mem_sdiff.mp q.2).2
          (Finset.mem_image.mpr ⟨f q, Finset.mem_univ _, h.symm⟩))
        ((em (2 ∈ privatePrimes n D (d (f q)))).elim (fun h2 ↦ by
          obtain ⟨hc, hv⟩ := (hc3 _ (hd_mem (f q))).1 h2
          exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun r hr ↦ by
            simp [primeWeight, hv r hr]).trans (by simp [hc])) ((hc3 _ (hd_mem (f q))).2))
    refine ⟨d, p, f, hd_img, hp_mem, fun i j hij ↦ hd_inj (eq_of_mem_privatePrimes (hd_mem j)
      (hp_priv i) (hij ▸ hp_priv j)), hp_odd, fun i ↦ (mem_privatePrimes_iff.mp (hp_priv i)).2.1,
      h_dv, (FullRankExtremalCondI_def n d p).mpr fun j hαj i hij ↦
        (prime_sq_dvd_iff_one_lt_padicValNat (Nat.prime_of_mem_primeFactors (hp_mem j))
          (hd0 (d i) (hd_mem i))).mp (hc2 (p j) (hp_mem j) hαj (d i) (hd_mem i)
            (h_dv i j hij.symm)),
      fun q₁ q₂ hfeq ↦ (Finset.mem_insert.mp ((hpair q₁).1 ▸ hfeq ▸ hf_priv q₂)).elim
        (fun h12 ↦ Subtype.ext h12.symm) fun hp2 ↦ False.elim ((Finset.mem_sdiff.mp q₂.2).2
          (Finset.mem_image.mpr ⟨f q₁, Finset.mem_univ _, (Finset.mem_singleton.mp hp2).symm⟩)),
      fun q ↦ ⟨hf_priv q, (hpair q).2.1, (hpair q).2.2⟩⟩
  · rintro ⟨d, p, f, hd_img, hp_mem, _, hp_odd, h_nd, h_dv, hI, hf_inj, hf_prop⟩
    have hd_inj := injective_of_private_primes h_nd h_dv; have hd_mem := image_univ_mem hd_img
    have hp_priv := selector_mem_privatePrimes hd_img hp_mem h_nd h_dv
    have hsub : ∀ i r, r ∈ privatePrimes n D (d i) →
        r = p i ∨ ∃ q' : ↥(n.primeFactors \ Finset.univ.image p), f q' = i ∧ q'.1 = r :=
      fun i r hr ↦ (em (r ∈ Finset.univ.image p)).elim
        (fun hm ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hm; Or.inl (hk ▸ congrArg p
          (hd_inj (eq_of_mem_privatePrimes (hd_mem i) (hp_priv k) (hk ▸ hr)))))
        (fun hm ↦ Or.inr ⟨⟨r, Finset.mem_sdiff.mpr ⟨(mem_privatePrimes_iff.mp hr).1, hm⟩⟩,
          hd_inj (eq_of_mem_privatePrimes (hd_mem i) (hf_prop _).1 hr), rfl⟩)
    refine ⟨fun q hq ↦ (em (q ∈ Finset.univ.image p)).elim
      (fun hm ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hm; ⟨d i, hd_mem i, hi ▸ hp_priv i⟩)
      (fun hm ↦ ⟨d (f ⟨q, Finset.mem_sdiff.mpr ⟨hq, hm⟩⟩), hd_mem _, (hf_prop _).1⟩),
      fun q hq hα x hx hqx ↦ by
        have hq_im : q ∈ Finset.univ.image p := by_contra fun hnot ↦ by
          have := (hf_prop ⟨q, Finset.mem_sdiff.mpr ⟨hq, hnot⟩⟩).2.1; dsimp only at this; omega
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_im
        obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx
        exact (prime_sq_dvd_iff_one_lt_padicValNat (Nat.prime_of_mem_primeFactors (hp_mem j))
          (hd0 (d i) (hd_mem i))).mpr ((FullRankExtremalCondI_def n d p).mp hI j hα i
          fun h ↦ h_nd j (h ▸ hqx)),
      fun x hx ↦ by
        obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx
        by_cases hex : ∃ q₀ : ↥(n.primeFactors \ Finset.univ.image p), f q₀ = i
        · obtain ⟨q₀, hfq₀⟩ := hex
          have hpeq : privatePrimes n D (d i) = {p i, q₀.1} := by
            ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hr ↦ (hsub i r hr).imp id fun ⟨r', hfr', hv⟩ ↦
              hv ▸ congrArg Subtype.val (hf_inj (hfr'.trans hfq₀.symm)),
              fun h ↦ h.elim (fun h ↦ h ▸ hp_priv i) (fun h ↦ h ▸ hfq₀ ▸ (hf_prop q₀).1)⟩
          have hne : p i ≠ q₀.1 := fun h ↦
            (Finset.mem_sdiff.mp q₀.2).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
          have hv : padicValNat (p i) n = 1 := by simpa [hfq₀] using (hf_prop q₀).2.2
          rw [hpeq]; exact ⟨fun _ ↦ ⟨Finset.card_pair hne, fun r hr ↦
            (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ hv)
              (fun h ↦ (Finset.mem_singleton.mp h) ▸ (hf_prop q₀).2.1)⟩,
            fun _ ↦ by rw [Finset.sum_pair hne, hv, (hf_prop q₀).2.1]; simp⟩
        · have hpeq : privatePrimes n D (d i) = {p i} := by
            ext r; simp only [Finset.mem_singleton]
            exact ⟨fun hr ↦ (hsub i r hr).resolve_right fun ⟨r', hfr', _⟩ ↦ hex ⟨r', hfr'⟩,
              fun h ↦ h ▸ hp_priv i⟩
          have hp2 : p i ≠ 2 := fun h2 ↦ by obtain ⟨r, hr⟩ := hp_odd i; omega
          rw [hpeq]; exact ⟨fun h2 ↦ absurd (Finset.mem_singleton.mp h2).symm hp2,
            fun _ ↦ by rw [Finset.sum_singleton]; split_ifs <;> omega⟩⟩

/-! ### 2. Unified CRT Lower-Bound Construction -/

private def fiberTarget (n : ℕ) (D : Finset ℕ) (d : ℕ) : ℕ :=
  (∑ q ∈ privatePrimes n D d, primeWeight n q) +
    if n % 4 = 2 ∧ 2 ∈ privatePrimes n D d then 1 else 0

private lemma sum_fiberTarget_of_partition {n : ℕ} {D : Finset ℕ}
    (hpart : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) :
    (∑ d ∈ D, fiberTarget n D d) = maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  have hwt : (∑ d ∈ D, ∑ q ∈ privatePrimes n D d, primeWeight n q) = maxDiamBound n := by
    rw [maxDiamBound_eq_sum_primeFactors, ← show D.biUnion (privatePrimes n D) = n.primeFactors by
      ext q; simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨_, _, hq⟩ ↦ (mem_privatePrimes_iff.mp hq).1, hpart q⟩]
    exact (Finset.sum_biUnion fun _ _ _ hd₂ hne ↦ disjoint_privatePrimes_of_ne n hd₂ hne).symm
  have hbon : (∑ d ∈ D, if n % 4 = 2 ∧ 2 ∈ privatePrimes n D d then 1 else 0) =
      if n % 4 = 2 then 1 else 0 := by
    by_cases hn4 : n % 4 = 2
    · obtain ⟨d₂, hd₂, h2⟩ := hpart 2
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by omega), by omega⟩)
      rw [Finset.sum_eq_single d₂ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (eq_of_mem_privatePrimes hd₂ h.2 h2) hne) (fun h ↦ absurd hd₂ h)]
      simp [hn4, h2]
    · simp [hn4]
  change (∑ d ∈ D, ((∑ q ∈ privatePrimes n D d, primeWeight n q) + _)) = _
  rw [Finset.sum_add_distrib, hwt, hbon]

private def ValidFiberTarget (n : ℕ) (D : Finset ℕ) (d : ℕ) : Prop :=
  (2 ∈ privatePrimes n D d ∧ (∃ q₂ ∈ privatePrimes n D d, q₂ ≠ 2) ∧ fiberTarget n D d ≤ 3) ∨
    (∃ q ∈ privatePrimes n D d, 1 < padicValNat q n ∧
      (∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d') ∧ fiberTarget n D d ≤ 2) ∨
    (2 ≤ (privatePrimes n D d).card ∧ fiberTarget n D d ≤ 2) ∨
    (∃ q ∈ privatePrimes n D d, fiberTarget n D d ≤ 1)

private lemma validFiberTarget_of_not_two_mem {n : ℕ} {D : Finset ℕ}
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hsq_all : ∀ q ∈ n.primeFactors, q ≠ 2 → 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d)
    {d : ℕ} (hd : d ∈ D) (h2 : 2 ∉ privatePrimes n D d)
    (hsum_le : (∑ q ∈ privatePrimes n D d, primeWeight n q) ≤ 2) : ValidFiberTarget n D d := by
  have hft : fiberTarget n D d ≤ 2 := by
    dsimp only [fiberTarget]; simp only [h2, and_false, ↓reduceIte, add_zero]; exact hsum_le
  by_cases hcard2 : 2 ≤ (privatePrimes n D d).card
  · exact Or.inr (Or.inr (Or.inl ⟨hcard2, hft⟩))
  · obtain ⟨q, hq⟩ := hpriv d hd; have := Finset.card_pos.mpr ⟨q, hq⟩
    obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp (by omega : (privatePrimes n D d).card = 1)
    obtain rfl : q = q' := Finset.mem_singleton.mp (hq' ▸ hq)
    have hq2 : q ≠ 2 := fun h ↦ h2 (h ▸ hq)
    have := padicValNat_pos_of_pf (mem_privatePrimes_iff.mp hq).1
    by_cases hα1 : padicValNat q n = 1
    · refine Or.inr (Or.inr (Or.inr ⟨q, hq, ?_⟩))
      dsimp only [fiberTarget]; rw [hq', Finset.sum_singleton]; simp [primeWeight, hα1, hq2.symm]
    · exact Or.inr (Or.inl ⟨q, hq, by omega, fun d' hd' hne ↦ hsq_all q
        (mem_privatePrimes_iff.mp hq).1 hq2 (by omega) d' hd'
        ((mem_privatePrimes_iff.mp hq).2.2 d' hd' hne), hft⟩)

private lemma validFiberTarget_of_cond {n : ℕ} {D : Finset ℕ}
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hcond : (n % 4 = 2 ∧ SubRankModFourTwoExtremalCond n D) ∨
      (n % 4 ≠ 2 ∧ SubRankNonModFourTwoExtremalCond n D))
    {d : ℕ} (hd : d ∈ D) : ValidFiberTarget n D d := by
  rcases hcond with ⟨hn4, hmod⟩ | ⟨hn4, hnon⟩
  · obtain ⟨_, hc2, hc3⟩ := subRankModFourTwoExtremalCond_iff.mp hmod
    by_cases h2 : 2 ∈ privatePrimes n D d
    · obtain ⟨hc, hv⟩ := (hc3 d hd).1 h2
      obtain ⟨q₂, hq₂, hne⟩ := exists_ne_of_two_le_card (S := privatePrimes n D d) (by omega) 2
      have heq : privatePrimes n D d = {2, q₂} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h2 (Finset.singleton_subset_iff.mpr hq₂))
        (by rw [Finset.card_pair hne.symm]; omega)).symm
      refine Or.inl ⟨h2, ⟨q₂, hq₂, hne⟩, ?_⟩
      dsimp only [fiberTarget]; rw [heq, Finset.sum_pair hne.symm]
      simp [primeWeight, hv 2 h2, hv q₂ hq₂, hn4]
    · exact validFiberTarget_of_not_two_mem hpriv (fun q hq _ hα ↦ hc2 q hq hα) hd h2
        ((hc3 d hd).2 h2)
  · obtain ⟨_, hc2, hc3, hc4⟩ := subRankNonModFourTwoExtremalCond_iff.mp hnon
    by_cases h2 : 2 ∈ privatePrimes n D d
    · have h2pf := (mem_privatePrimes_iff.mp h2).1
      have hft : fiberTarget n D d ≤ 3 := by
        dsimp only [fiberTarget]; simp only [hn4, false_and, ↓reduceIte, add_zero]
        simpa [primeWeight, h2] using hc4 d hd
      by_cases hc1 : (privatePrimes n D d).card = 1
      · obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hc1
        obtain rfl : (2 : ℕ) = q' := Finset.mem_singleton.mp (hq' ▸ h2)
        refine Or.inr (Or.inl ⟨2, h2, one_lt_padicValNat_two_of_mem_of_mod_four_ne_two h2pf hn4,
          fun d' hd' hne ↦ by simpa using hc3 h2pf d hd h2 hc1 d' hd' hne, ?_⟩)
        dsimp only [fiberTarget]; rw [hq', Finset.sum_singleton]
        simp [primeWeight_two_of_ne_two h2pf hn4, hn4]
      · have := Finset.card_pos.mpr ⟨2, h2⟩
        exact Or.inl ⟨h2, exists_ne_of_two_le_card (S := privatePrimes n D d) (by omega) 2, hft⟩
    · exact validFiberTarget_of_not_two_mem hpriv hc2 hd h2
        (by simpa [primeWeight, h2] using hc4 d hd)

private def stepFiber {m : ℕ} (n : ℕ) (x : Fin m → ℤ) (d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun s ↦ Int.gcd (x s) n = d)

private lemma sum_card_stepFiber {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) : (∑ d ∈ D, (stepFiber n x d).card) = m := by
  classical
  rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hs₁ hs₂ ↦
    hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2),
    show D.biUnion (stepFiber n x) = Finset.univ by
      ext s; simp only [Finset.mem_biUnion, stepFiber, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; exact ⟨Int.gcd (x s) n, hgcd s, rfl⟩,
    Finset.card_fin]

private lemma zmod_sum_dvd_sub {m n : ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) : (n : ℤ) ∣ (∑ s, x s) - L := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, hsum, sub_self]

private lemma fiber_le_of_not_valid_step {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ))
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) {d a : ℕ} (ha_n : a ∣ n)
    (ha_div : ∀ d' ∈ D, d' ≠ d → a ∣ d') (h0 : (stepFiber n x d).card = 0) : (a : ℤ) ∣ L := by
  have hdvd : (a : ℤ) ∣ ∑ s : Fin m, x s := Finset.dvd_sum fun s _ ↦
    (Int.ofNat_dvd.mpr (ha_div _ (hgcd s) fun he ↦ by
      have : s ∈ stepFiber n x d := Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩
      simp [Finset.card_eq_zero.mp h0] at this)).trans (Int.gcd_dvd_left (x s) n)
  simpa using dvd_sub hdvd ((Int.ofNat_dvd.mpr ha_n).trans (zmod_sum_dvd_sub hsum))

private lemma stepFiber_card_ne_one_of_dvd {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ))
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) {d q : ℕ}
    (hq : q ∈ privatePrimes n D d) (hdvdL : (q : ℤ) ∣ L) : (stepFiber n x d).card ≠ 1 := by
  intro h1; obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp h1
  obtain ⟨hq_pf, hq_nd, hq_div⟩ := mem_privatePrimes_iff.mp hq
  have her : (q : ℤ) ∣ ∑ s ∈ Finset.univ.erase s₀, x s := Finset.dvd_sum fun s hs ↦
    (Int.ofNat_dvd.mpr (hq_div _ (hgcd s) fun he ↦ Finset.ne_of_mem_erase hs <|
      Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩))).trans
      (Int.gcd_dvd_left (x s) n)
  have htot : (q : ℤ) ∣ ∑ s, x s := by
    simpa using dvd_add ((Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hq_pf)).trans
      (zmod_sum_dvd_sub hsum)) hdvdL
  rw [← Finset.add_sum_erase _ x (Finset.mem_univ s₀)] at htot
  exact hq_nd ((Finset.mem_filter.mp (hs₀ ▸ Finset.mem_singleton_self s₀)).2 ▸ Nat.dvd_gcd
    (Int.ofNat_dvd_left.mp (by simpa using dvd_sub htot her)) (Nat.dvd_of_mem_primeFactors hq_pf))

private lemma two_le_stepFiber_of_dvd {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n))
    {d q₁ : ℕ} (hq₁ : q₁ ∈ privatePrimes n D d)
    (hL₁ : L ≡ 1 [ZMOD (q₁ ^ padicValNat q₁ n : ℤ)]) :
    1 ≤ (stepFiber n x d).card ∧
      (∀ q₀ ∈ privatePrimes n D d, L ≡ 0 [ZMOD (q₀ ^ padicValNat q₀ n : ℤ)] →
        2 ≤ (stepFiber n x d).card) := by
  have h1 : 1 ≤ (stepFiber n x d).card := by_contra fun hlt ↦ by
    obtain ⟨hq_pf, _, hq_div⟩ := mem_privatePrimes_iff.mp hq₁
    have := padicValNat_pos_of_pf hq_pf
    exact (Nat.prime_of_mem_primeFactors hq_pf).not_dvd_one (Int.ofNat_dvd.mp (by
      simpa using dvd_add (fiber_le_of_not_valid_step hgcd hsum
        (Nat.dvd_of_mem_primeFactors hq_pf) hq_div (by omega))
        (Int.modEq_iff_dvd.mp (hL₁.of_dvd (dvd_pow_self (q₁ : ℤ) (by omega))))))
  refine ⟨h1, fun q₀ hq₀ hL₀ ↦ ?_⟩
  have := padicValNat_pos_of_pf (mem_privatePrimes_iff.mp hq₀).1
  have := stepFiber_card_ne_one_of_dvd hgcd hsum hq₀ <| by
    simpa using Int.modEq_iff_dvd.mp (hL₀.symm.of_dvd (dvd_pow_self (q₀ : ℤ) (by omega)))
  omega

private lemma fiber_target_local_spec {n : ℕ} {D : Finset ℕ} {d : ℕ}
    (hv : ValidFiberTarget n D d) :
    ∃ f : ℕ → ℤ, ∀ {m : ℕ} (x : Fin m → ℤ) (L : ℤ),
      (∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) → (∑ s, (x s : ZMod n)) = (L : ZMod n) →
      (∀ q ∈ privatePrimes n D d, L ≡ f q [ZMOD (q ^ padicValNat q n : ℤ)]) →
      fiberTarget n D d ≤ (stepFiber n x d).card := by
  classical
  rcases hv with ⟨h2, ⟨q₂, hq₂, hne⟩, hft3⟩ | ⟨q, hq, hα, hsq, hft2⟩ |
      ⟨hc2, hft2⟩ | ⟨q, hq, hft1⟩
  · refine ⟨fun r ↦ if r = 2 then 1 else 0, fun {m} x L hgcd hsum hL ↦ ?_⟩
    have hL2 : L ≡ 1 [ZMOD (2 ^ padicValNat 2 n : ℤ)] := by simpa using hL 2 h2
    have h2n : (2 : ℤ) ∣ (n : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors (mem_privatePrimes_iff.mp h2).1)
    have hbi : stepFiber n x d = Finset.univ.filter (fun s : Fin m ↦ ¬ 2 ∣ Int.gcd (x s) n) := by
      ext s; simp only [stepFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hs ↦ hs ▸ (mem_privatePrimes_iff.mp h2).2.1, fun hnd ↦
        by_contra fun hne' ↦ hnd ((mem_privatePrimes_iff.mp h2).2.2 _ (hgcd s) hne')⟩
    have hL_mod : L ≡ ((stepFiber n x d).card : ℤ) [ZMOD 2] :=
      (Int.modEq_iff_dvd.mpr (h2n.trans (zmod_sum_dvd_sub hsum))).trans <| by
        rw [show ((stepFiber n x d).card : ℤ) = ∑ s : Fin m, if ¬ 2 ∣ Int.gcd (x s) n then 1
          else 0 by rw [Finset.sum_boole, hbi], Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun s _ ↦ Int.modEq_iff_dvd.mp ?_
        by_cases h2d : 2 ∣ Int.gcd (x s) n
        · simpa [h2d] using Int.modEq_zero_iff_dvd.mpr
            ((Int.ofNat_dvd.mpr h2d).trans (Int.gcd_dvd_left (x s) n))
        · have h2x : ¬ (2 : ℤ) ∣ x s :=
            fun hx ↦ h2d (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hx) (Int.ofNat_dvd.mp h2n))
          simp only [h2d, not_false_eq_true, ↓reduceIte, Int.modEq_iff_dvd,
            Int.dvd_iff_emod_eq_zero] at *; omega
    rw [Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero] at hL_mod
    have h2nL : ¬ (2 : ℤ) ∣ L := fun hd ↦ Nat.prime_two.not_dvd_one (Int.ofNat_dvd.mp (by
      have := padicValNat_pos_of_pf (mem_privatePrimes_iff.mp h2).1
      simpa using dvd_add hd
        (Int.modEq_iff_dvd.mp (hL2.of_dvd (dvd_pow_self (2 : ℤ) (by omega))))))
    have := (two_le_stepFiber_of_dvd hgcd hsum h2 hL2).2 q₂ hq₂ (by simpa [hne] using hL q₂ hq₂)
    omega
  · refine ⟨fun r ↦ (r : ℤ), fun x L hgcd hsum hL ↦ hft2.trans ?_⟩
    have hLq := hL q hq; have hpr := Nat.prime_of_mem_primeFactors (mem_privatePrimes_iff.mp hq).1
    have hq2p : (q ^ 2 : ℤ) ∣ (q ^ padicValNat q n : ℤ) := pow_dvd_pow (q : ℤ) (by omega)
    have := stepFiber_card_ne_one_of_dvd hgcd hsum hq (by
      simpa using dvd_add (dvd_refl (q : ℤ)) (Int.modEq_iff_dvd.mp (hLq.symm.of_dvd
        ((dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hq2p))))
    suffices hne0 : (stepFiber n x d).card ≠ 0 by omega
    intro h0
    have hq2n : q ^ 2 ∣ n := (Nat.pow_dvd_pow q (by omega : 2 ≤ padicValNat q n)).trans
      (by rw [Nat.padicValNat_def, ← Nat.factorization_def n hpr]; exact Nat.ordProj_dvd n q)
    have hnat : q ^ 2 ∣ q := Int.ofNat_dvd.mp (by
      simpa using dvd_add (fiber_le_of_not_valid_step hgcd hsum hq2n hsq h0)
        (Int.modEq_iff_dvd.mp (hLq.of_dvd hq2p)))
    have := Nat.le_of_dvd hpr.pos hnat
    have hlt := Nat.mul_lt_mul_of_pos_left hpr.one_lt hpr.pos; rw [← sq, mul_one] at hlt; omega
  · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hc2
    exact ⟨fun r ↦ if r = q₁ then 0 else 1, fun x L hgcd hsum hL ↦ hft2.trans
      ((two_le_stepFiber_of_dvd hgcd hsum hq₂ (by simpa [hne.symm] using hL q₂ hq₂)).2
        q₁ hq₁ (by simpa using hL q₁ hq₁))⟩
  · exact ⟨fun _ ↦ 1, fun x L hgcd hsum hL ↦
      hft1.trans (two_le_stepFiber_of_dvd hgcd hsum hq (by simpa using hL q hq)).1⟩

private lemma le_diam_of_validFiberTarget {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpart : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d)
    (hval : ∀ d ∈ D, ValidFiberTarget n D d) :
    maxDiamBound n + (if n % 4 = 2 then 1 else 0) ≤ (icgGraph n (D : Set ℕ)).diam := by
  classical
  let f : ℕ → ℕ → ℤ := fun d' ↦
    if hd' : d' ∈ D then (fiber_target_local_spec (hval d' hd')).choose else fun _ ↦ 0
  let target : ℕ → ℤ := fun q ↦ if h : ∃ d' ∈ D, q ∈ privatePrimes n D d' then f h.choose q else 1
  obtain ⟨L, hL⟩ := exists_int_modEq_primeFactors (by omega : 0 < n) target
  refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod n))
    fun m hm x hgcd hsum ↦ ?_).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
  have hsum_ge := Finset.sum_le_sum fun d' hd' ↦
    ((by simp [f, hd'] : f d' = (fiber_target_local_spec (hval d' hd')).choose) ▸
      (fiber_target_local_spec (hval d' hd')).choose_spec) x L hgcd hsum fun q hq ↦ by
      have hLq := hL q (mem_privatePrimes_iff.mp hq).1
      have htarget : target q = f d' q := by
        dsimp only [target]; split_ifs with hex'
        · rw [eq_of_mem_privatePrimes hd' hex'.choose_spec.2 hq]
        · exact absurd ⟨d', hd', hq⟩ hex'
      rwa [htarget] at hLq
  rw [sum_card_stepFiber hgcd, sum_fiberTarget_of_partition hpart] at hsum_ge; omega

/-- Lower bound for Theorem 3.8 `(ii)`: when `n % 4 = 2` and `D` admits
private primes satisfying `SubRankModFourTwoExtremalCond n D`,
`maxDiamBound n + 1 ≤ (icgGraph n D).diam`. -/
theorem diam_ge_of_subRankModFourTwoExtremalCond {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 = 2) {D : Finset ℕ} (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hcond : SubRankModFourTwoExtremalCond n D) :
    maxDiamBound n + 1 ≤ (icgGraph n (D : Set ℕ)).diam := by
  simpa [hn4] using le_diam_of_validFiberTarget hn hconn
    (subRankModFourTwoExtremalCond_iff.mp hcond).1
    fun d' hd' ↦ validFiberTarget_of_cond hpriv (Or.inl ⟨hn4, hcond⟩) hd'

/-- Lower bound for Theorem 3.8 `(i)`: when `n % 4 ≠ 2` and `D` admits
private primes satisfying `SubRankNonModFourTwoExtremalCond n D`,
`maxDiamBound n ≤ (icgGraph n D).diam`. -/
theorem diam_ge_of_subRankNonModFourTwoExtremalCond {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 ≠ 2) {D : Finset ℕ} (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hcond : SubRankNonModFourTwoExtremalCond n D) :
    maxDiamBound n ≤ (icgGraph n (D : Set ℕ)).diam := by
  simpa [hn4] using le_diam_of_validFiberTarget hn hconn
    (subRankNonModFourTwoExtremalCond_iff.mp hcond).1
    fun d' hd' ↦ validFiberTarget_of_cond hpriv (Or.inr ⟨hn4, hcond⟩) hd'

end Papers.arxiv_2307_09081
