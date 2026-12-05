module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Computability
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Primitive-Recursive Kronecker Symbol and `L(1, χ)` Lower-Bound Certificate

This file defines primitive-recursive (`Primrec₂`) computations of the Legendre symbol via
Euler's criterion, the Kronecker symbol `(4a / k)` for `k ≥ 1`, and an exact integer-scaled
certificate `kroneckerL1Cert a N` verifying `∑_{k=1}^N (4a / k) / k ≥ 4 * (4|a|) / N`.

## Main definitions

- `Papers.arxiv_2303_09204.legendreInt`
- `Papers.arxiv_2303_09204.padicMult`
- `Papers.arxiv_2303_09204.kroneckerFourMul`
- `Papers.arxiv_2303_09204.kroneckerL1Cert`

## Main results

- `Papers.arxiv_2303_09204.primrec₂_kroneckerFourMul`
- `Papers.arxiv_2303_09204.kroneckerFourMul_eq_kroneckerSym`
- `Papers.arxiv_2303_09204.primrec₂_kroneckerL1Cert`
- `Papers.arxiv_2303_09204.kroneckerL1Cert_iff`
-/

namespace Papers.arxiv_2303_09204

public section

/-- Primitive-recursive Legendre symbol computation via Euler's criterion for odd primes `p`. -/
def legendreInt (a : ℤ) (p : ℕ) : ℤ :=
  if intModNat a p = 0 then 0
  else if intModNat (a ^ ((p - 1) / 2) - 1) p = 0 then 1
  else -1

theorem primrec₂_legendreInt : Primrec₂ legendreInt := by
  change Primrec (fun x : ℤ × ℕ ↦ legendreInt x.1 x.2)
  unfold legendreInt
  refine Primrec.ite
    (Primrec.eq.comp (primrec₂_intModNat.comp Primrec.fst Primrec.snd) (Primrec.const 0))
    (Primrec.const (0 : ℤ)) ?_
  have hexp : Primrec (fun x : ℤ × ℕ ↦ (x.2 - 1) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Primrec.const 2)
  have hpow : Primrec (fun x : ℤ × ℕ ↦ x.1 ^ ((x.2 - 1) / 2) - 1) :=
    primrec₂_int_sub.comp (primrec₂_int_pow.comp Primrec.fst hexp) (Primrec.const (1 : ℤ))
  exact Primrec.ite
    (Primrec.eq.comp (primrec₂_intModNat.comp hpow Primrec.snd) (Primrec.const 0))
    (Primrec.const (1 : ℤ)) (Primrec.const (-1 : ℤ))

theorem legendreInt_eq_legendreSym (a : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreInt a p = legendreSym p a := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  unfold legendreInt
  by_cases hdvd : (p : ℤ) ∣ a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((intModNat_eq_zero_iff hp.pos).mpr hdvd) h)]
    symm
    rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  · have hmod_ne : intModNat a p ≠ 0 := fun h0 ↦ hdvd ((intModNat_eq_zero_iff hp.pos).mp h0)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_ne)]
    have ha_ne : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hhalf : (p - 1) / 2 = p / 2 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · omega
    have heuler : (legendreSym p a : ZMod p) = ((a ^ ((p - 1) / 2) : ℤ) : ZMod p) := by
      rw [hhalf, Int.cast_pow, legendreSym.eq_pow]
    have hsub_iff : intModNat (a ^ ((p - 1) / 2) - 1) p = 0 ↔
        ((a ^ ((p - 1) / 2) : ℤ) : ZMod p) = 1 := by
      rw [intModNat_eq_zero_iff hp.pos, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        Int.cast_one, sub_eq_zero]
    rcases legendreSym.eq_one_or_neg_one p ha_ne with h1 | hm1
    · rw [h1, Int.cast_one] at heuler
      have hmod0 : intModNat (a ^ ((p - 1) / 2) - 1) p = 0 := hsub_iff.mpr heuler.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod0 h), h1]
    · rw [hm1, Int.cast_neg, Int.cast_one] at heuler
      have hne1 : ((a ^ ((p - 1) / 2) : ℤ) : ZMod p) ≠ 1 := by
        rw [← heuler]
        intro h2
        have h20 : (2 : ZMod p) = 0 := by
          have : (1 : ZMod p) + 1 = 0 := by
            have := congr_arg (· + (1 : ZMod p)) h2
            simpa using this.symm
          simpa [one_add_one_eq_two] using this
        have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
        omega
      have hmod_ne0 : intModNat (a ^ ((p - 1) / 2) - 1) p ≠ 0 := fun h ↦ hne1 (hsub_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_ne0), hm1]

/-- Multiplicity of `p` in `k` (computed primitively recursively for `p ≥ 2, k ≥ 1`). -/
def padicMult (p k : ℕ) : ℕ :=
  (List.range (k + 1)).foldl
    (fun acc j ↦ if 1 ≤ j ∧ k % (p ^ j) = 0 then acc + 1 else acc) 0

theorem primrec₂_padicMult : Primrec₂ padicMult := by
  change Primrec (fun x : ℕ × ℕ ↦ padicMult x.1 x.2)
  unfold padicMult
  have hstep : Primrec₂ (fun (x : ℕ × ℕ) (accj : ℕ × ℕ) ↦
      if 1 ≤ accj.2 ∧ x.2 % (x.1 ^ accj.2) = 0 then accj.1 + 1 else accj.1) := by
    change Primrec (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦
      if 1 ≤ y.2.2 ∧ y.1.2 % (y.1.1 ^ y.2.2) = 0 then y.2.1 + 1 else y.2.1)
    have hp : Primrec (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦ y.1.1) := Primrec.fst.comp Primrec.fst
    have hk : Primrec (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦ y.1.2) := Primrec.snd.comp Primrec.fst
    have hacc : Primrec (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦ y.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦ y.2.2) := Primrec.snd.comp Primrec.snd
    have hpow : Primrec (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦ y.1.1 ^ y.2.2) := by
      have h1 := primrec_int_natAbs.comp (primrec₂_int_pow.comp (primrec_int_ofNat.comp hp) hj)
      refine h1.of_eq fun y ↦ ?_
      simp [Int.natAbs_pow]
    have hcond : PrimrecPred (fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦
        1 ≤ y.2.2 ∧ y.1.2 % (y.1.1 ^ y.2.2) = 0) :=
      (Primrec.nat_le.comp (Primrec.const 1) hj).and
        (Primrec.eq.comp (Primrec.nat_mod.comp hk hpow) (Primrec.const 0))
    exact Primrec.ite hcond (Primrec.succ.comp hacc) hacc
  exact Primrec.list_foldl
    (f := fun x : ℕ × ℕ ↦ List.range (x.2 + 1))
    (g := fun _ : ℕ × ℕ ↦ (0 : ℕ))
    (h := fun (x : ℕ × ℕ) (accj : ℕ × ℕ) ↦
      if 1 ≤ accj.2 ∧ x.2 % (x.1 ^ accj.2) = 0 then accj.1 + 1 else accj.1)
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const 0) hstep

/-- For a prime `p` and positive `k`, `padicMult p k` equals `k.factorization p`. -/
theorem padicMult_eq_factorization {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    padicMult p k = k.factorization p := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc j ↦ if 1 ≤ j ∧ k % (p ^ j) = 0 then acc + 1 else acc) init =
        init + (l.filter (fun j ↦ decide (1 ≤ j ∧ k % (p ^ j) = 0))).length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.filter_cons]
      by_cases h : 1 ≤ a ∧ k % (p ^ a) = 0
      · simp [h, ih]; omega
      · simp [h, ih]
  rw [padicMult, hfold, zero_add]
  have hlt : k.factorization p < k + 1 := by
    have hpow : p ^ (k.factorization p) ≤ k := Nat.le_of_dvd hk (Nat.ordProj_dvd k p)
    have hlt_pow : k.factorization p < p ^ (k.factorization p) := Nat.lt_pow_self hp.one_lt
    omega
  have hmem : ∀ j : ℕ, j ∈ List.range (k + 1) →
      (decide (1 ≤ j ∧ k % (p ^ j) = 0) = true ↔ 1 ≤ j ∧ j ≤ k.factorization p) := by
    intro j _
    rw [decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, hp.pow_dvd_iff_le_factorization hk.ne']
  have hnodup : (List.range (k + 1)).Nodup := List.nodup_range
  have hcard : ((List.range (k + 1)).filter
      (fun j ↦ decide (1 ≤ j ∧ k % (p ^ j) = 0))).length =
      ((Finset.range (k + 1)).filter (fun j ↦ 1 ≤ j ∧ j ≤ k.factorization p)).card := by
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1; ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, (hmem j (List.mem_range.mpr hj)).mp h⟩,
      fun ⟨hj, h⟩ ↦ ⟨hj, (hmem j (List.mem_range.mpr hj)).mpr h⟩⟩
  rw [hcard]
  have hfilt : (Finset.range (k + 1)).filter (fun j ↦ 1 ≤ j ∧ j ≤ k.factorization p) =
      Finset.Icc 1 (k.factorization p) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt, Nat.card_Icc]; omega

/-- Primitive-recursive computation of the Kronecker symbol `(4 * a / k)` for `k ≥ 1`. -/
def kroneckerFourMul (a : ℤ) (k : ℕ) : ℤ :=
  if k = 0 ∨ k % 2 = 0 then 0
  else
    (List.range (k + 1)).foldl
      (fun acc p ↦
        if p.Prime ∧ k % p = 0 then acc * legendreInt a p ^ padicMult p k else acc)
      1

theorem primrec₂_kroneckerFourMul : Primrec₂ kroneckerFourMul := by
  change Primrec (fun x : ℤ × ℕ ↦ kroneckerFourMul x.1 x.2)
  unfold kroneckerFourMul
  have hcond0 : PrimrecPred (fun x : ℤ × ℕ ↦ x.2 = 0 ∨ x.2 % 2 = 0) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
  refine Primrec.ite hcond0 (Primrec.const (0 : ℤ)) ?_
  have hstep : Primrec₂ (fun (x : ℤ × ℕ) (accp : ℤ × ℕ) ↦
      if accp.2.Prime ∧ x.2 % accp.2 = 0 then
        accp.1 * legendreInt x.1 accp.2 ^ padicMult accp.2 x.2
      else accp.1) := by
    change Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦
      if y.2.2.Prime ∧ y.1.2 % y.2.2 = 0 then
        y.2.1 * legendreInt y.1.1 y.2.2 ^ padicMult y.2.2 y.1.2
      else y.2.1)
    have ha : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.1.1) := Primrec.fst.comp Primrec.fst
    have hk : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.1.2) := Primrec.snd.comp Primrec.fst
    have hacc : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.2.1) := Primrec.fst.comp Primrec.snd
    have hp : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.2.2) := Primrec.snd.comp Primrec.snd
    have hcond : PrimrecPred (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.2.2.Prime ∧ y.1.2 % y.2.2 = 0) :=
      (primrecPred_nat_prime.comp hp).and
        (Primrec.eq.comp (Primrec.nat_mod.comp hk hp) (Primrec.const 0))
    have hmul : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦
        y.2.1 * legendreInt y.1.1 y.2.2 ^ padicMult y.2.2 y.1.2) :=
      primrec₂_int_mul.comp hacc
        (primrec₂_int_pow.comp (primrec₂_legendreInt.comp ha hp) (primrec₂_padicMult.comp hp hk))
    exact Primrec.ite hcond hmul hacc
  exact Primrec.list_foldl
    (f := fun x : ℤ × ℕ ↦ List.range (x.2 + 1))
    (g := fun _ : ℤ × ℕ ↦ (1 : ℤ))
    (h := fun (x : ℤ × ℕ) (accp : ℤ × ℕ) ↦
      if accp.2.Prime ∧ x.2 % accp.2 = 0 then
        accp.1 * legendreInt x.1 accp.2 ^ padicMult accp.2 x.2
      else accp.1)
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const (1 : ℤ)) hstep

private lemma jacobiSym_finset_prod_pow (a : ℤ) (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p ≠ 0) :
    jacobiSym a (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, (jacobiSym a p) ^ e p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | insert q t hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hq0 : q ≠ 0 := hs q (Finset.mem_insert_self q t)
    have ht0 : ∏ p ∈ t, p ^ e p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hs p (Finset.mem_insert_of_mem hp))
    rw [jacobiSym.mul_right' a (pow_ne_zero _ hq0) ht0, ih (fun p hp ↦
      hs p (Finset.mem_insert_of_mem hp))]
    congr 1; clear ih ht0
    induction e q with
    | zero => simp [jacobiSym.one_right]
    | succ m ihm =>
      rw [pow_succ, pow_succ, jacobiSym.mul_right' a (pow_ne_zero _ hq0) hq0, ihm]

theorem kroneckerFourMul_eq_kroneckerSym (a : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    kroneckerFourMul a k = TauCeti.kroneckerSym (4 * a) (k : ℤ) := by
  unfold kroneckerFourMul
  by_cases heven : k = 0 ∨ k % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
    have hk2 : 2 ∣ k := by
      rcases heven with h0 | hmod
      · omega
      · exact Nat.dvd_of_mod_eq_zero hmod
    symm
    rw [TauCeti.kroneckerSym_eq_zero_iff]
    intro hgcd
    have hd2 : (2 : ℕ) ∣ (4 * a).gcd (k : ℤ) := by
      refine Nat.dvd_gcd ?_ (by simpa using hk2)
      rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_left (by decide) _
    rw [hgcd] at hd2
    exact absurd (Nat.le_of_dvd Nat.one_pos hd2) (by decide)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heven)]
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    rw [TauCeti.kroneckerSym_eq_jacobiSym (4 * a) hk_odd, jacobiSym.mul_left,
      jacobiSym.at_four hk_odd, one_mul]
    have hfold : ∀ (l : List ℕ) (init : ℤ),
        l.foldl (fun acc p ↦
          if p.Prime ∧ k % p = 0 then acc * legendreInt a p ^ padicMult p k else acc) init =
          init * (l.map (fun p ↦
            if p.Prime ∧ k % p = 0 then legendreInt a p ^ padicMult p k else 1)).prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons b t ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        split_ifs with h
        · rw [ih, mul_assoc]
        · rw [ih, one_mul]
    rw [hfold, one_mul]
    have hprod_finset : ((List.range (k + 1)).map (fun p ↦
        if p.Prime ∧ k % p = 0 then legendreInt a p ^ padicMult p k else 1)).prod =
        ∏ p ∈ Finset.range (k + 1),
          if p.Prime ∧ k % p = 0 then legendreInt a p ^ padicMult p k else 1 := by
      have hnodup : (List.range (k + 1)).Nodup := List.nodup_range
      rw [← List.prod_toFinset _ hnodup]
      simp [List.toFinset_range]
    rw [hprod_finset, ← Finset.prod_filter]
    have hfilt : (Finset.range (k + 1)).filter (fun p ↦ p.Prime ∧ k % p = 0) = k.primeFactors := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, ne_eq]
      exact ⟨fun ⟨_, hp, hmod⟩ ↦ ⟨hp, Nat.dvd_of_mod_eq_zero hmod, by omega⟩,
        fun ⟨hp, hdvd, _⟩ ↦ ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hdvd), hp,
          Nat.mod_eq_zero_of_dvd hdvd⟩⟩
    rw [hfilt]
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    have hk_eq : k = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hk0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    conv_rhs => rw [hk_eq]
    rw [jacobiSym_finset_prod_pow a k.primeFactors (fun p ↦ k.factorization p)
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hp2 : p ≠ 2 := by
      intro h2
      have hd2 : 2 ∣ k := h2 ▸ Nat.dvd_of_mem_primeFactors hp
      exact heven (Or.inr (Nat.mod_eq_zero_of_dvd hd2))
    rw [legendreInt_eq_legendreSym a hp2, jacobiSym.legendreSym.to_jacobiSym,
      padicMult_eq_factorization hprime (by omega)]

private def natFact (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j ↦ acc * (j + 1)) 1

private theorem primrec_natFact : Primrec natFact := by
  unfold natFact
  have hstep : Primrec₂ (fun (_ : ℕ) (accj : ℕ × ℕ) ↦ accj.1 * (accj.2 + 1)) :=
    Primrec.to₂ (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl
    (f := List.range) (g := fun _ : ℕ ↦ (1 : ℕ))
    (h := fun (_ : ℕ) (accj : ℕ × ℕ) ↦ accj.1 * (accj.2 + 1))
    Primrec.list_range (Primrec.const 1) hstep

private lemma natFact_eq_factorial (n : ℕ) : natFact n = n.factorial := by
  unfold natFact
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Nat.factorial_succ, mul_comm]

/-- Exact integer-scaled `Primrec₂` certificate verifying `a ≠ 0`, `N ≥ 1`, and
`∑_{k=1}^N (4a / k) / k ≥ 4 * (4|a|) / N` (which implies `L(1, χ_{4a}) ≥ 2 * (4|a|) / N`). -/
def kroneckerL1Cert (a : ℤ) (N : ℕ) : Bool :=
  if a = 0 ∨ N = 0 then false
  else
    let fac := natFact N
    let lhs : ℤ := (List.range N).foldl
      (fun acc j ↦ acc + kroneckerFourMul a (j + 1) * ((fac / (j + 1) : ℕ) : ℤ)) 0
    let rhs : ℤ := 16 * (a.natAbs : ℤ) * ((natFact (N - 1) : ℕ) : ℤ)
    decide (rhs ≤ lhs)

theorem primrec₂_kroneckerL1Cert : Primrec₂ kroneckerL1Cert := by
  change Primrec (fun x : ℤ × ℕ ↦ kroneckerL1Cert x.1 x.2)
  unfold kroneckerL1Cert
  have hcond0 : PrimrecPred (fun x : ℤ × ℕ ↦ x.1 = 0 ∨ x.2 = 0) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℤ))).or
      (Primrec.eq.comp Primrec.snd (Primrec.const 0))
  refine Primrec.ite hcond0 (Primrec.const false) ?_
  have hstep : Primrec₂ (fun (x : ℤ × ℕ) (accj : ℤ × ℕ) ↦
      accj.1 + kroneckerFourMul x.1 (accj.2 + 1) * (((natFact x.2) / (accj.2 + 1) : ℕ) : ℤ)) := by
    change Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦
      y.2.1 + kroneckerFourMul y.1.1 (y.2.2 + 1) * (((natFact y.1.2) / (y.2.2 + 1) : ℕ) : ℤ))
    have ha : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.1.1) := Primrec.fst.comp Primrec.fst
    have hN : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.1.2) := Primrec.snd.comp Primrec.fst
    have hacc : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.2.2) := Primrec.snd.comp Primrec.snd
    have hj1 : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦ y.2.2 + 1) := Primrec.succ.comp hj
    have hterm : Primrec (fun y : (ℤ × ℕ) × (ℤ × ℕ) ↦
        kroneckerFourMul y.1.1 (y.2.2 + 1) * (((natFact y.1.2) / (y.2.2 + 1) : ℕ) : ℤ)) :=
      primrec₂_int_mul.comp (primrec₂_kroneckerFourMul.comp ha hj1)
        (primrec_int_ofNat.comp (Primrec.nat_div.comp (primrec_natFact.comp hN) hj1))
    exact primrec₂_int_add.comp hacc hterm
  have hlhs : Primrec (fun x : ℤ × ℕ ↦
      (List.range x.2).foldl
        (fun acc j ↦ acc + kroneckerFourMul x.1 (j + 1) * (((natFact x.2) / (j + 1) : ℕ) : ℤ))
        0) :=
    Primrec.list_foldl
      (f := fun x : ℤ × ℕ ↦ List.range x.2) (g := fun _ : ℤ × ℕ ↦ (0 : ℤ))
      (h := fun (x : ℤ × ℕ) (accj : ℤ × ℕ) ↦
        accj.1 + kroneckerFourMul x.1 (accj.2 + 1) * (((natFact x.2) / (accj.2 + 1) : ℕ) : ℤ))
      (Primrec.list_range.comp Primrec.snd) (Primrec.const (0 : ℤ)) hstep
  have hrhs : Primrec (fun x : ℤ × ℕ ↦
      16 * (x.1.natAbs : ℤ) * ((natFact (x.2 - 1) : ℕ) : ℤ)) :=
    primrec₂_int_mul.comp
      (primrec₂_int_mul.comp (Primrec.const (16 : ℤ))
        (primrec_int_ofNat.comp (primrec_int_natAbs.comp Primrec.fst)))
      (primrec_int_ofNat.comp
        (primrec_natFact.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))
  exact PrimrecPred.decide (primrecRel_int_le.comp hrhs hlhs)

theorem kroneckerL1Cert_iff (a : ℤ) (N : ℕ) :
    kroneckerL1Cert a N = true ↔
      a ≠ 0 ∧ 1 ≤ N ∧
        4 * (4 * (a.natAbs : ℝ)) / (N : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 N, (TauCeti.kroneckerSym (4 * a) (k : ℤ) : ℝ) / (k : ℝ) := by
  unfold kroneckerL1Cert
  by_cases h0 : a = 0 ∨ N = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    simp only [Bool.false_eq_true, false_iff, not_and]
    rcases h0 with rfl | rfl <;> intro ha hN <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    push Not at h0
    rcases h0 with ⟨ha, hN⟩
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    simp only [decide_eq_true_eq, ne_eq, ha, not_false_eq_true, hN1, true_and]
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hfold : ∀ (M : ℕ) (init : ℤ),
        (List.range M).foldl
          (fun acc j ↦ acc + kroneckerFourMul a (j + 1) * (((natFact N) / (j + 1) : ℕ) : ℤ))
          init =
          init + ∑ j ∈ Finset.range M,
            kroneckerFourMul a (j + 1) * (((natFact N) / (j + 1) : ℕ) : ℤ) := by
      intro M
      induction M with
      | zero => intro init; simp
      | succ m ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.sum_range_succ]; ring
    rw [hfold, zero_add]
    have hsum_real :
        (((∑ j ∈ Finset.range N,
            kroneckerFourMul a (j + 1) * (((natFact N) / (j + 1) : ℕ) : ℤ)) : ℤ) : ℝ) =
        (N.factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 N, (TauCeti.kroneckerSym (4 * a) (k : ℤ) : ℝ) / (k : ℝ) := by
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
      · intro j₁ _ j₂ _ h; omega
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
        have hle : j + 1 ≤ N := Finset.mem_range.mp hj
        rw [kroneckerFourMul_eq_kroneckerSym a hj1, natFact_eq_factorial]
        have hdvd : j + 1 ∣ N.factorial := Nat.dvd_factorial hj1 hle
        have hdiv : ((N.factorial / (j + 1) : ℕ) : ℝ) = (N.factorial : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff (by positivity)]
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [hdiv]; ring
    have hrhs_real :
        ((16 * (a.natAbs : ℤ) * ((natFact (N - 1) : ℕ) : ℤ) : ℤ) : ℝ) =
        (N.factorial : ℝ) * (4 * (4 * (a.natAbs : ℝ)) / (N : ℝ)) := by
      rw [natFact_eq_factorial]
      have hNf : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
        cases N with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      rw [hNf]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
      field_simp [hNpos.ne']
      ring
    constructor
    · intro hle
      have hreal : ((16 * (a.natAbs : ℤ) * ((natFact (N - 1) : ℕ) : ℤ) : ℤ) : ℝ) ≤
          (((∑ j ∈ Finset.range N,
            kroneckerFourMul a (j + 1) * (((natFact N) / (j + 1) : ℕ) : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hle
      rw [hsum_real, hrhs_real] at hreal
      exact le_of_mul_le_mul_left hreal hfac_pos
    · intro hle
      have hreal : ((16 * (a.natAbs : ℤ) * ((natFact (N - 1) : ℕ) : ℤ) : ℤ) : ℝ) ≤
          (((∑ j ∈ Finset.range N,
            kroneckerFourMul a (j + 1) * (((natFact N) / (j + 1) : ℕ) : ℤ)) : ℤ) : ℝ) := by
        rw [hsum_real, hrhs_real]
        exact mul_le_mul_of_nonneg_left hle hfac_pos.le
      exact_mod_cast hreal

end

end Papers.arxiv_2303_09204
