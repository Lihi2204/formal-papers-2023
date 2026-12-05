module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikui Shang, "Value sets of
   non-permutation polynomials over the residue class rings of integers", arXiv:2310.20226,
   https://arxiv.org/abs/2310.20226. Original paper copyright (c) 2023 Shikui Shang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2310_20226.Defs

import Papers.arxiv_2310_20226.HenselLifting
import TauCeti.Data.ZMod.Count

/-!
# Prime-Power Value-Set Bounds and Maximal Cardinality

This module establishes upper and lower bounds on `Polynomial.valueSetCard` for non-permutation
integral polynomials $f \in \mathbb{Z}[X]$ modulo prime powers $p^r$, constructs the extremal
witness $X^{2p-1} + pX$ achieving the sharp upper bound for all $r \ge 2$, and evaluates
`ZMod.maxNonPermValueSetCard (p ^ r)` for every prime $p$ and exponent $r \ge 1$.

## Main declarations

- `ZMod.criticalLiftFinset`, `ZMod.criticalLiftFinset_def`, `ZMod.mem_criticalLiftFinset_iff`,
  `ZMod.card_criticalLiftFinset`: the redundant lift subset of $\mathbb{Z}/p^r\mathbb{Z}$
  ($r \ge 2$) comprising residues reducing into $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with
  canonical representative at least $p^{r-1}$, together with its exact cardinality
  $\#S \cdot p^{r-2}(p - 1)$.
- `Polynomial.valueSetCard_prime_pow_le_of_not_isPermutation`: upper bound
  $N(f, p^r) \le p^{r-1}(p - 1)$ whenever $f \bmod p$ is not a permutation polynomial.
- `Polynomial.valueSetCard_prime_pow_le_of_deriv_dvd`: upper bound
  $N(f, p^r) \le p^{r-2}(p^2 - p + 1)$ ($r \ge 2$) whenever $p \mid f'(a)$ for some
  $a \in \mathbb{Z}$.
- `Polynomial.valueSetCard_prime_pow_eq_of_cube`: stabilization of the maximal value-set size
  $N(f, p^r) = p^{r-2}(p^2 - p + 1)$ for all $r \ge 3$ from its value at $r = 3$ when
  $p^2 \nmid f'(a)$ everywhere.
- `Polynomial.valueSetCard_X_pow_add_prime_mul_X`: exact value-set size
  $N(X^{2p-1} + pX, p^r) = p^{r-2}(p^2 - p + 1)$ for every prime $p$ and $r \ge 2$.
- `ZMod.maxNonPermValueSetCard_prime_pow`: exact formula for $M(p^r)$, equal to $p - 1$ for
  $r = 1$ and $p^{r-2}(p^2 - p + 1)$ for $r > 1$.

## Source correspondence

Formalizes Section 3 (`lines 179–288`) and `\label{thm:1.1}` (`lines 79–81`) of
`main.tex`:
- `\label{lem:3.1}` (`lines 183–194`): `Polynomial.valueSetCard_prime_pow_le_of_not_isPermutation`.
- `\label{lem:3.2}` (`lines 196–214`): `ZMod.criticalLiftFinset`, `ZMod.card_criticalLiftFinset`,
  `Polynomial.valueSetCard_prime_pow_le_of_deriv_dvd`.
- `\label{lem:3.3}` (`lines 219–244`): `Polynomial.valueSetCard_prime_pow_eq_of_cube`.
- `\label{lem:3.4}` (`lines 246–272`): `Polynomial.valueSetCard_X_pow_add_prime_mul_X`.
- `\label{thm:1.1}` (`lines 79–81`, `lines 278–287`): `ZMod.maxNonPermValueSetCard_prime_pow`.
-/

@[expose] public section

open _root_.Polynomial

namespace Papers.arxiv_2310_20226

open Papers.arxiv_2310_20226.Polynomial

namespace ZMod

section CriticalLift

/-- The subset of `ZMod (p ^ r)` consisting of residues whose reduction modulo `p` lies in `S`
and whose canonical representative in `{0, ..., p ^ r - 1}` is at least `p ^ (r - 1)`. -/
def criticalLiftFinset (p r : ℕ) [NeZero (p ^ r)] (S : Finset (ZMod p)) :
    Finset (ZMod (p ^ r)) :=
  Finset.univ.filter fun x : ZMod (p ^ r) ↦ (x.val : ZMod p) ∈ S ∧ p ^ (r - 1) ≤ x.val

/-- Definitional unfolding of `ZMod.criticalLiftFinset`. -/
theorem criticalLiftFinset_def (p r : ℕ) [NeZero (p ^ r)] (S : Finset (ZMod p)) :
    criticalLiftFinset p r S =
      Finset.univ.filter fun x : ZMod (p ^ r) ↦ (x.val : ZMod p) ∈ S ∧ p ^ (r - 1) ≤ x.val :=
  rfl

/-- Membership characterization for `ZMod.criticalLiftFinset`. -/
@[simp, grind =]
theorem mem_criticalLiftFinset_iff {p r : ℕ} [NeZero (p ^ r)] {S : Finset (ZMod p)}
    {x : ZMod (p ^ r)} :
    x ∈ criticalLiftFinset p r S ↔ (x.val : ZMod p) ∈ S ∧ p ^ (r - 1) ≤ x.val := by
  simp [criticalLiftFinset_def]

/-- For a prime `p` and `r ≥ 2`, the cardinality of `ZMod.criticalLiftFinset p r S` is
`S.card * (p ^ (r - 2) * (p - 1))`. -/
theorem card_criticalLiftFinset {p r : ℕ} [NeZero (p ^ r)] (hp : p.Prime) (hr : 2 ≤ r)
    (S : Finset (ZMod p)) :
    (criticalLiftFinset p r S).card = S.card * (p ^ (r - 2) * (p - 1)) := by
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hpr10 : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
  let A : Finset (ZMod (p ^ r)) := Finset.univ.filter fun x : ZMod (p ^ r) ↦ (x.val : ZMod p) ∈ S
  let B : Finset (ZMod (p ^ r)) :=
    Finset.univ.filter fun x : ZMod (p ^ r) ↦ (x.val : ZMod p) ∈ S ∧ x.val < p ^ (r - 1)
  let C : Finset (ZMod (p ^ (r - 1))) :=
    Finset.univ.filter fun y : ZMod (p ^ (r - 1)) ↦ (y.val : ZMod p) ∈ S
  have hfilterS : (Finset.univ.filter fun y : ZMod p ↦ y ∈ S).card = S.card := by
    congr 1
    ext y
    simp
  have hA : A.card = S.card * p ^ (r - 1) := by
    have hmul := ZMod.mul_card_filter_natCast_val (m := p) (n := p ^ r)
      (dvd_pow_self p (by omega)) (fun y : ZMod p ↦ y ∈ S)
    rw [hfilterS] at hmul
    have hpow : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
    have hmul' : p * A.card = p * (S.card * p ^ (r - 1)) := by
      calc p * A.card
          = p ^ r * S.card := hmul
        _ = p * (S.card * p ^ (r - 1)) := by rw [hpow]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul'
  have hC : C.card = S.card * p ^ (r - 2) := by
    have hmul := ZMod.mul_card_filter_natCast_val (m := p) (n := p ^ (r - 1))
      (dvd_pow_self p (by omega)) (fun y : ZMod p ↦ y ∈ S)
    rw [hfilterS] at hmul
    have hpow : p ^ (r - 1) = p * p ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = 1 + (r - 2) by omega, pow_add, pow_one]
    have hmul' : p * C.card = p * (S.card * p ^ (r - 2)) := by
      calc p * C.card
          = p ^ (r - 1) * S.card := hmul
        _ = p * (S.card * p ^ (r - 2)) := by rw [hpow]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul'
  have hB_eq_C : B.card = C.card := by
    symm
    refine Finset.card_bij (fun y _ ↦ (y.val : ZMod (p ^ r))) ?_ ?_ ?_
    · intro y hy
      have hyS : (y.val : ZMod p) ∈ S := (Finset.mem_filter.mp hy).2
      have hylt : y.val < p ^ (r - 1) := ZMod.val_lt y
      have hpr_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      have hval : ((y.val : ZMod (p ^ r))).val = y.val :=
        ZMod.val_natCast_of_lt (hylt.trans_le hpr_le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; exact hyS, by omega⟩
    · intro y₁ _ y₂ _ heq
      have hylt₁ : y₁.val < p ^ (r - 1) := ZMod.val_lt y₁
      have hylt₂ : y₂.val < p ^ (r - 1) := ZMod.val_lt y₂
      have hpr_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hylt₁.trans_le hpr_le),
        ZMod.val_natCast_of_lt (hylt₂.trans_le hpr_le)] at hval
      exact ZMod.val_injective _ hval
    · intro x hx
      obtain ⟨_, hxS, hxlt⟩ := Finset.mem_filter.mp hx
      refine ⟨(x.val : ZMod (p ^ (r - 1))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [ZMod.val_natCast_of_lt hxlt]
      · rw [ZMod.val_natCast_of_lt hxlt, ZMod.natCast_zmod_val]
  have hB : B.card = S.card * p ^ (r - 2) := hB_eq_C.trans hC
  have hsdiff : criticalLiftFinset p r S = A \ B := by
    ext x
    simp only [mem_criticalLiftFinset_iff, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt, A, B]
    exact ⟨fun ⟨hxS, hge⟩ ↦ ⟨hxS, fun _ ↦ hge⟩, fun ⟨hxS, hge⟩ ↦ ⟨hxS, hge hxS⟩⟩
  have hsub : B ⊆ A := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, hA, hB]
  have hpow : p ^ (r - 1) = p ^ (r - 2) * p := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
  rw [hpow, ← Nat.mul_sub_left_distrib]
  congr 1
  calc p ^ (r - 2) * p - p ^ (r - 2)
      = p ^ (r - 2) * p - p ^ (r - 2) * 1 := by rw [mul_one]
    _ = p ^ (r - 2) * (p - 1) := (Nat.mul_sub_left_distrib _ _ _).symm

end CriticalLift

end ZMod

namespace Polynomial

section PrimePowerHelpers

private lemma intCast_zmod_val_eq {d m : ℕ} [NeZero m] (h : d ∣ m) (z : ℤ) :
    ((z : ZMod m).val : ZMod d) = (z : ZMod d) := by
  have hmap := map_intCast (ZMod.castHom h (ZMod d)) z
  rw [ZMod.castHom_apply, ← ZMod.natCast_val] at hmap
  exact hmap

private lemma natCast_val_eval_map_zmod {d m : ℕ} [NeZero m] (h : d ∣ m) (f : ℤ[X])
    (x : ZMod m) :
    (((f.map (Int.castRingHom (ZMod m))).eval x).val : ZMod d) =
      (f.map (Int.castRingHom (ZMod d))).eval (x.val : ZMod d) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [eval_map_intCastRingHom, intCast_zmod_val_eq h (f.eval a), intCast_zmod_val_eq h a,
    eval_map_intCastRingHom]

private lemma eval_val_modEq_of_eval_eq {m : ℕ} [NeZero m] {f : ℤ[X]} {x y : ZMod m}
    (h : (f.map (Int.castRingHom (ZMod m))).eval x =
      (f.map (Int.castRingHom (ZMod m))).eval y) :
    f.eval (x.val : ℤ) ≡ f.eval (y.val : ℤ) [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff, ← eval_map_intCastRingHom, ← eval_map_intCastRingHom]
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h

private lemma eval_modEq_of_modEq_sub_one_of_deriv_dvd {p r : ℕ} (hr : 2 ≤ r) {f : ℤ[X]}
    {a b : ℤ} (hderiv : (p : ℤ) ∣ f.derivative.eval a) (hab : a ≡ b [ZMOD p ^ (r - 1)]) :
    f.eval a ≡ f.eval b [ZMOD p ^ r] := by
  rw [Int.modEq_iff_dvd] at hab ⊢
  obtain ⟨k, hk⟩ := eval_add_sub_eval_sub_deriv_dvd_sq f a (b - a)
  rw [add_sub_cancel] at hk
  have hp_sub : (p : ℤ) ^ (r - 1) ∣ b - a := by exact_mod_cast hab
  have hp_sq : (p : ℤ) ^ r ∣ (b - a) ^ 2 := by
    have hpow : (p : ℤ) ^ r ∣ (p : ℤ) ^ (2 * (r - 1)) := pow_dvd_pow (p : ℤ) (by omega)
    rw [two_mul, pow_add, ← sq] at hpow
    exact hpow.trans (pow_dvd_pow_of_dvd hp_sub 2)
  have hp_lin : (p : ℤ) ^ r ∣ f.derivative.eval a * (b - a) := by
    have hr1 : 1 + (r - 1) = r := by omega
    rw [← hr1, pow_add, pow_one]
    exact mul_dvd_mul hderiv hp_sub
  have hdvd : (p : ℤ) ^ r ∣ f.eval b - f.eval a := by
    have heq : f.eval b - f.eval a =
        (b - a) ^ 2 * k + f.derivative.eval a * (b - a) := by
      rw [← hk]
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hp_sq k) hp_lin
  exact_mod_cast hdvd

private lemma eval_reduceLow_eq {p r : ℕ} [NeZero (p ^ r)] (hp : p.Prime) (hr : 2 ≤ r)
    (f : ℤ[X]) {x : ZMod (p ^ r)} (hx : (p : ℤ) ∣ f.derivative.eval (x.val : ℤ)) :
    let y : ZMod (p ^ r) := ((x.val % p ^ (r - 1) : ℕ) : ZMod (p ^ r))
    y.val < p ^ (r - 1) ∧
      (f.map (Int.castRingHom (ZMod (p ^ r)))).eval y =
        (f.map (Int.castRingHom (ZMod (p ^ r)))).eval x := by
  intro y
  have hylt_nat : x.val % p ^ (r - 1) < p ^ (r - 1) :=
    Nat.mod_lt x.val (pow_pos hp.pos _)
  have hpr_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
  have hyval : y.val = x.val % p ^ (r - 1) :=
    ZMod.val_natCast_of_lt (hylt_nat.trans_le hpr_le)
  refine ⟨hyval ▸ hylt_nat, ?_⟩
  have hmod_nat : x.val ≡ y.val [MOD p ^ (r - 1)] := by
    rw [Nat.ModEq, hyval, Nat.mod_mod]
  have hmod_int : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD p ^ (r - 1)] := by
    exact_mod_cast hmod_nat
  have heval_mod := eval_modEq_of_modEq_sub_one_of_deriv_dvd hr hx hmod_int
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at heval_mod
  have hx_cast : ((x.val : ℤ) : ZMod (p ^ r)) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hy_cast : ((y.val : ℤ) : ZMod (p ^ r)) = y := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h1 := eval_map_intCastRingHom f (p ^ r) (x.val : ℤ)
  have h2 := eval_map_intCastRingHom f (p ^ r) (y.val : ℤ)
  rw [hx_cast] at h1
  rw [hy_cast] at h2
  rw [h1, h2, heval_mod]

private lemma card_sdiff_criticalLiftFinset {p r : ℕ} [NeZero (p ^ r)] (hp : p.Prime)
    (hr : 2 ≤ r) (S : Finset (ZMod p)) :
    (Finset.univ \ ZMod.criticalLiftFinset p r S).card =
      p ^ r - S.card * (p ^ (r - 2) * (p - 1)) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card (p ^ r),
    ZMod.card_criticalLiftFinset hp hr S]

private lemma prime_pow_sub_mul_pred (p r : ℕ) (hp : 1 ≤ p) (hr : 2 ≤ r) :
    p ^ r - p ^ (r - 2) * (p - 1) = p ^ (r - 2) * (p ^ 2 - p + 1) := by
  have hpow : p ^ r = p ^ (r - 2) * p ^ 2 := by
    conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
  have hp_le : p ≤ p ^ 2 := by nlinarith
  have hsub : p ^ 2 - (p - 1) = p ^ 2 - p + 1 := by omega
  rw [hpow, ← Nat.mul_sub_left_distrib, hsub]

private lemma valueSetMod_eq_image_sdiff_criticalLiftFinset {p r : ℕ} [NeZero p]
    [NeZero (p ^ r)] (hp : p.Prime) (hr : 2 ≤ r) (f : ℤ[X]) :
    let S := Finset.univ.filter fun a₀ : ZMod p ↦
      (f.derivative.map (Int.castRingHom (ZMod p))).eval a₀ = 0
    valueSetMod f (p ^ r) =
      (Finset.univ \ ZMod.criticalLiftFinset p r S).image
        fun x : ZMod (p ^ r) ↦ (f.map (Int.castRingHom (ZMod (p ^ r)))).eval x := by
  intro S
  ext z
  simp only [mem_valueSetMod_iff, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  rintro ⟨x, rfl⟩
  by_cases hxS : x ∈ ZMod.criticalLiftFinset p r S
  · have hx_mem : (x.val : ZMod p) ∈ S := (ZMod.mem_criticalLiftFinset_iff.mp hxS).1
    have hderiv_zmod : (f.derivative.map (Int.castRingHom (ZMod p))).eval (x.val : ZMod p) = 0 :=
      (Finset.mem_filter.mp hx_mem).2
    have hderiv_dvd : (p : ℤ) ∣ f.derivative.eval (x.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eval_map_intCastRingHom, Int.cast_natCast]
      exact hderiv_zmod
    obtain ⟨hy_lt, hy_eval⟩ := eval_reduceLow_eq hp hr f hderiv_dvd
    refine ⟨((x.val % p ^ (r - 1) : ℕ) : ZMod (p ^ r)), ?_, hy_eval⟩
    rw [ZMod.mem_criticalLiftFinset_iff]
    exact fun h ↦ absurd h.2 (not_le_of_gt hy_lt)
  · exact ⟨x, hxS, rfl⟩

private lemma valueSetCard_le_sub_card_filter_deriv {p r : ℕ} [NeZero p] (hp : p.Prime)
    (hr : 2 ≤ r) (f : ℤ[X]) :
    valueSetCard f (p ^ r) ≤
      p ^ r - (Finset.univ.filter fun a₀ : ZMod p ↦
        (f.derivative.map (Int.castRingHom (ZMod p))).eval a₀ = 0).card *
          (p ^ (r - 2) * (p - 1)) := by
  have hpr0 : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [valueSetCard_eq_card_valueSetMod, valueSetMod_eq_image_sdiff_criticalLiftFinset hp hr f]
  exact Finset.card_image_le.trans_eq (card_sdiff_criticalLiftFinset hp hr _)

private lemma le_valueSetCard_of_injOn_sdiff_criticalLiftFinset {p r : ℕ} [NeZero (p ^ r)]
    (hp : p.Prime) (hr : 2 ≤ r) (f : ℤ[X]) (a₀ : ZMod p)
    (hinj : Set.InjOn (fun x : ZMod (p ^ r) ↦ (f.map (Int.castRingHom (ZMod (p ^ r)))).eval x)
      (Finset.univ \ ZMod.criticalLiftFinset p r {a₀} : Finset (ZMod (p ^ r)))) :
    p ^ (r - 2) * (p ^ 2 - p + 1) ≤ valueSetCard f (p ^ r) := by
  rw [valueSetCard_eq_card_valueSetMod]
  have hsub :
      (Finset.univ \ ZMod.criticalLiftFinset p r {a₀}).image
          (fun x : ZMod (p ^ r) ↦ (f.map (Int.castRingHom (ZMod (p ^ r)))).eval x) ⊆
        valueSetMod f (p ^ r) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact mem_valueSetMod_iff.mpr ⟨x, rfl⟩
  have hcard :
      (Finset.univ \ ZMod.criticalLiftFinset p r {a₀}).card = p ^ (r - 2) * (p ^ 2 - p + 1) := by
    rw [card_sdiff_criticalLiftFinset hp hr {a₀}, Finset.card_singleton, one_mul,
      prime_pow_sub_mul_pred p r hp.pos hr]
  calc p ^ (r - 2) * (p ^ 2 - p + 1)
      = (Finset.univ \ ZMod.criticalLiftFinset p r {a₀}).card := hcard.symm
    _ = ((Finset.univ \ ZMod.criticalLiftFinset p r {a₀}).image
          fun x : ZMod (p ^ r) ↦ (f.map (Int.castRingHom (ZMod (p ^ r)))).eval x).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (valueSetMod f (p ^ r)).card := Finset.card_le_card hsub

private lemma eq_of_eval_val_modEq_of_emultiplicity_eq_zero {p r : ℕ} [NeZero (p ^ r)]
    (hp : p.Prime) (hr : 1 ≤ r) (f : ℤ[X]) {x y : ZMod (p ^ r)}
    (hs0 : emultiplicity (p : ℤ) (f.derivative.eval (x.val : ℤ)) = 0)
    (hxy_p : (x.val : ZMod p) = (y.val : ZMod p))
    (heval_int : f.eval (x.val : ℤ) ≡ f.eval (y.val : ℤ) [ZMOD p ^ r]) :
    x = y := by
  have hxy_mod_p : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hxy_p
  have hlifted :=
    (modEq_iff_eval_modEq_of_emultiplicity_eq_zero hp f hs0 hxy_mod_p r hr).mpr heval_int
  have hmod_nat : x.val ≡ y.val [MOD p ^ r] := by exact_mod_cast hlifted
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod_nat (ZMod.val_lt x) (ZMod.val_lt y))

private lemma val_lt_of_mem_sdiff_criticalLiftFinset {p r : ℕ} [NeZero (p ^ r)] {a₀ : ZMod p}
    {x : ZMod (p ^ r)} (hx : x ∈ (Finset.univ \ ZMod.criticalLiftFinset p r {a₀}))
    (hxa : (x.val : ZMod p) = a₀) : x.val < p ^ (r - 1) := by
  by_contra hge
  exact (Finset.mem_sdiff.mp hx).2
    (ZMod.mem_criticalLiftFinset_iff.mpr ⟨Finset.mem_singleton.mpr hxa, not_lt.mp hge⟩)

end PrimePowerHelpers

section PrimePowerBounds

/-- If `f : ℤ[X]` does not induce a permutation of `ZMod p` for a prime `p`, then for every
`r ≥ 1`, its value set modulo `p ^ r` has cardinality at most `p ^ (r - 1) * (p - 1)`. -/
theorem valueSetCard_prime_pow_le_of_not_isPermutation {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {f : ℤ[X]} (hf : ¬ (f.map (Int.castRingHom (ZMod p))).IsPermutation) :
    valueSetCard f (p ^ r) ≤ p ^ (r - 1) * (p - 1) := by
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hpr0 : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hnot_surj :
      ¬ Function.Surjective (fun x : ZMod p ↦ (f.map (Int.castRingHom (ZMod p))).eval x) :=
    mt isPermutation_iff_surjective.mpr hf
  obtain ⟨b₀, hb₀⟩ := not_forall.mp hnot_surj
  have hb₀' : ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval x ≠ b₀ := not_exists.mp hb₀
  let T : Finset (ZMod (p ^ r)) := Finset.univ.filter fun b : ZMod (p ^ r) ↦ (b.val : ZMod p) = b₀
  have hT : T.card = p ^ (r - 1) := by
    have hmul := ZMod.mul_card_filter_natCast_val (m := p) (n := p ^ r)
      (dvd_pow_self p (by omega)) (fun y : ZMod p ↦ y = b₀)
    have hsing : (Finset.univ.filter fun y : ZMod p ↦ y = b₀).card = 1 := by
      simp [Finset.filter_eq']
    rw [hsing, mul_one] at hmul
    have hpow : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
    have hmul' : p * T.card = p * p ^ (r - 1) := by
      calc p * T.card
          = p ^ r := hmul
        _ = p * p ^ (r - 1) := hpow
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul'
  have hsub : valueSetMod f (p ^ r) ⊆ Finset.univ \ T := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T, Finset.mem_filter]
    obtain ⟨x, rfl⟩ := mem_valueSetMod_iff.mp hy
    intro heq
    apply hb₀' (x.val : ZMod p)
    rw [← natCast_val_eval_map_zmod (dvd_pow_self p (by omega)) f x]
    exact heq
  rw [valueSetCard_eq_card_valueSetMod]
  calc (valueSetMod f (p ^ r)).card
      ≤ (Finset.univ \ T).card := Finset.card_le_card hsub
    _ = p ^ r - p ^ (r - 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hT]
    _ = p ^ (r - 1) * (p - 1) := by
        have hpow : p ^ r = p ^ (r - 1) * p := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        rw [hpow]
        calc p ^ (r - 1) * p - p ^ (r - 1)
            = p ^ (r - 1) * p - p ^ (r - 1) * 1 := by rw [mul_one]
          _ = p ^ (r - 1) * (p - 1) := (Nat.mul_sub_left_distrib _ _ _).symm

/-- If `p` is prime, `r ≥ 2`, and `p ∣ f'(a)` for some `a : ℤ`, then the value set of `f : ℤ[X]`
modulo `p ^ r` has cardinality at most `p ^ (r - 2) * (p ^ 2 - p + 1)`. -/
theorem valueSetCard_prime_pow_le_of_deriv_dvd {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {f : ℤ[X]}
    (hf : ∃ a : ℤ, (p : ℤ) ∣ f.derivative.eval a) :
    valueSetCard f (p ^ r) ≤ p ^ (r - 2) * (p ^ 2 - p + 1) := by
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha⟩ := hf
  let S : Finset (ZMod p) :=
    Finset.univ.filter fun a₀ : ZMod p ↦ (f.derivative.map (Int.castRingHom (ZMod p))).eval a₀ = 0
  have ha_mem : (a : ZMod p) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [eval_map_intCastRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ha
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, ha_mem⟩
  have hbound := valueSetCard_le_sub_card_filter_deriv hp hr f
  have hmul_le : p ^ (r - 2) * (p - 1) ≤ S.card * (p ^ (r - 2) * (p - 1)) :=
    Nat.le_mul_of_pos_left _ hS_pos
  calc valueSetCard f (p ^ r)
      ≤ p ^ r - S.card * (p ^ (r - 2) * (p - 1)) := hbound
    _ ≤ p ^ r - p ^ (r - 2) * (p - 1) := Nat.sub_le_sub_left hmul_le _
    _ = p ^ (r - 2) * (p ^ 2 - p + 1) := prime_pow_sub_mul_pred p r hp.pos hr

private lemma modEq_sq_iff_eval_modEq_cube_of_injOn {p : ℕ} [NeZero (p ^ 3)] (hp : p.Prime)
    {f : ℤ[X]} (hperm_p : (f.map (Int.castRingHom (ZMod p))).IsPermutation)
    (hderiv : ∀ a : ℤ, ¬ ((p : ℤ) ^ 2 ∣ f.derivative.eval a)) {a₀ : ZMod p}
    (ha₀_dvd : ∀ a : ℤ, (a : ZMod p) = a₀ ↔ (p : ℤ) ∣ f.derivative.eval a)
    (hinj3 :
      Set.InjOn (fun x : ZMod (p ^ 3) ↦ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x)
        (Finset.univ \ ZMod.criticalLiftFinset p 3 {a₀} : Finset (ZMod (p ^ 3))))
    (a b : ℤ) (ha : (a : ZMod p) = a₀) :
    a ≡ b [ZMOD p ^ (3 - 1)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ 3] := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_sq_le_cube : p ^ 2 ≤ p ^ 3 := by nlinarith [hp.two_le]
  have ha_dvd : (p : ℤ) ∣ f.derivative.eval a := (ha₀_dvd a).mp ha
  have hs1 : emultiplicity (p : ℤ) (f.derivative.eval a) = (1 : ℕ) := by
    rw [emultiplicity_eq_coe, pow_one]
    exact ⟨ha_dvd, hderiv a⟩
  refine ⟨fun hab ↦ eval_modEq_of_modEq_of_emultiplicity_eq hp f hs1 (by omega) hab,
    fun heval_3 ↦ ?_⟩
  have heval_p : f.eval a ≡ f.eval b [ZMOD p] :=
    heval_3.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : 3 ≠ 0))
  have ha_eq_b : (a : ZMod p) = (b : ZMod p) := by
    apply isPermutation_iff_injective.mp hperm_p
    change (f.map (Int.castRingHom (ZMod p))).eval (a : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).eval (b : ZMod p)
    rw [eval_map_intCastRingHom, eval_map_intCastRingHom, ZMod.intCast_eq_intCast_iff]
    exact heval_p
  have hb : (b : ZMod p) = a₀ := ha_eq_b.symm.trans ha
  let x : ZMod (p ^ 3) := (a : ZMod (p ^ 3))
  let y : ZMod (p ^ 3) := (b : ZMod (p ^ 3))
  have hx_dvd : (p : ℤ) ∣ f.derivative.eval (x.val : ℤ) := by
    rw [← ha₀_dvd]
    dsimp only [x]
    rw [Int.cast_natCast, intCast_zmod_val_eq (dvd_pow_self p (by omega)) a, ha]
  have hy_dvd : (p : ℤ) ∣ f.derivative.eval (y.val : ℤ) := by
    rw [← ha₀_dvd]
    dsimp only [y]
    rw [Int.cast_natCast, intCast_zmod_val_eq (dvd_pow_self p (by omega)) b, hb]
  obtain ⟨hx'_lt, hx'_eval⟩ := eval_reduceLow_eq hp (r := 3) (by omega) f hx_dvd
  obtain ⟨hy'_lt, hy'_eval⟩ := eval_reduceLow_eq hp (r := 3) (by omega) f hy_dvd
  let x' : ZMod (p ^ 3) := ((x.val % p ^ (3 - 1) : ℕ) : ZMod (p ^ 3))
  let y' : ZMod (p ^ 3) := ((y.val % p ^ (3 - 1) : ℕ) : ZMod (p ^ 3))
  have hx'_mem : x' ∈ (Finset.univ \ ZMod.criticalLiftFinset p 3 {a₀} : Finset (ZMod (p ^ 3))) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
      absurd (ZMod.mem_criticalLiftFinset_iff.mp h).2 (not_le_of_gt hx'_lt)⟩
  have hy'_mem : y' ∈ (Finset.univ \ ZMod.criticalLiftFinset p 3 {a₀} : Finset (ZMod (p ^ 3))) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
      absurd (ZMod.mem_criticalLiftFinset_iff.mp h).2 (not_le_of_gt hy'_lt)⟩
  have heval_x'y' :
      (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x' =
        (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval y' := by
    dsimp only [x', y']
    rw [hx'_eval, hy'_eval]
    simp only [x, y, eval_map_intCastRingHom, ZMod.intCast_eq_intCast_iff]
    exact heval_3
  have hx'y'_eq : x' = y' := hinj3 hx'_mem hy'_mem heval_x'y'
  have hx'y'_val : x.val % p ^ 2 = y.val % p ^ 2 := by
    have hmod1 : x.val % p ^ 2 < p ^ 3 :=
      (Nat.mod_lt _ (pow_pos hp.pos 2)).trans_le hp_sq_le_cube
    have hmod2 : y.val % p ^ 2 < p ^ 3 :=
      (Nat.mod_lt _ (pow_pos hp.pos 2)).trans_le hp_sq_le_cube
    have hval := congrArg ZMod.val hx'y'_eq
    simpa only [x', y', show 3 - 1 = 2 by rfl, ZMod.val_natCast_of_lt hmod1,
      ZMod.val_natCast_of_lt hmod2] using hval
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  have hcast_a : ((a : ZMod (p ^ 2))) = ((x.val % p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
    rw [← intCast_zmod_val_eq (show p ^ 2 ∣ p ^ 3 from pow_dvd_pow p (by omega)) a]
    simp [x, ZMod.natCast_mod]
  have hcast_b : ((b : ZMod (p ^ 2))) = ((y.val % p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
    rw [← intCast_zmod_val_eq (show p ^ 2 ∣ p ^ 3 from pow_dvd_pow p (by omega)) b]
    simp [y, ZMod.natCast_mod]
  rw [hcast_a, hcast_b, hx'y'_val]

/-- If `p` is prime, `p ^ 2 ∤ f'(a)` for every `a : ℤ`, and `f` achieves value-set cardinality
`p ^ 3 - p ^ 2 + p` modulo `p ^ 3`, then `f.valueSetCard (p ^ r) = p ^ (r - 2) * (p ^ 2 - p + 1)`
for all `r ≥ 3`. -/
theorem valueSetCard_prime_pow_eq_of_cube {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r) {f : ℤ[X]}
    (hderiv : ∀ a : ℤ, ¬ ((p : ℤ) ^ 2 ∣ f.derivative.eval a))
    (hcube : valueSetCard f (p ^ 3) = p ^ 3 - p ^ 2 + p) :
    valueSetCard f (p ^ r) = p ^ (r - 2) * (p ^ 2 - p + 1) := by
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hp30 : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hpr0 : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sq_le_cube : p ^ 2 ≤ p ^ 3 := by nlinarith
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hperm_p : (f.map (Int.castRingHom (ZMod p))).IsPermutation := by
    by_contra hnot
    have hle := valueSetCard_prime_pow_le_of_not_isPermutation hp (r := 3) (by omega) hnot
    have hmul_eq : p ^ (3 - 1) * (p - 1) = p ^ 3 - p ^ 2 := by
      calc p ^ (3 - 1) * (p - 1)
          = p ^ 2 * (p - 1) := rfl
        _ = p ^ 2 * p - p ^ 2 * 1 := Nat.mul_sub_left_distrib _ _ _
        _ = p ^ 3 - p ^ 2 := by rw [← pow_succ, mul_one]
    rw [hcube, hmul_eq] at hle
    omega
  let S : Finset (ZMod p) :=
    Finset.univ.filter fun a₀ : ZMod p ↦ (f.derivative.map (Int.castRingHom (ZMod p))).eval a₀ = 0
  have hS_le : S.card ≤ 1 := by
    have h3 := valueSetCard_le_sub_card_filter_deriv hp (r := 3) (by omega) f
    rw [hcube] at h3
    change p ^ 3 - p ^ 2 + p ≤ p ^ 3 - S.card * (p ^ (3 - 2) * (p - 1)) at h3
    have hmul : S.card * (p * (p - 1)) ≤ p * (p - 1) := by
      have hsub : S.card * (p ^ (3 - 2) * (p - 1)) ≤ p ^ 2 - p := by omega
      simpa only [show 3 - 2 = 1 by rfl, pow_one, Nat.mul_sub_left_distrib, mul_one,
        ← sq] using hsub
    have hpos : 0 < p * (p - 1) := Nat.mul_pos hp.pos (by omega)
    nlinarith
  have hS_ne0 : S.card ≠ 0 := by
    intro h0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp h0
    have hderiv_nz : ∀ a₀ : ZMod p, (f.derivative.map (Int.castRingHom (ZMod p))).eval a₀ ≠ 0 := by
      intro a₀ ha₀
      have hmem : a₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩
      rw [hS_empty] at hmem
      exact (Finset.notMem_empty a₀) hmem
    have hperm_p3 : (f.map (Int.castRingHom (ZMod (p ^ 3)))).IsPermutation :=
      (isPermutation_zmod_prime_pow_iff_zmod hp (by omega) f).mpr ⟨hperm_p, hderiv_nz⟩
    have hcard_p3 : valueSetCard f (p ^ 3) = p ^ 3 :=
      (isPermutation_map_zmod_iff_valueSetCard_eq f (p ^ 3)).mp hperm_p3
    have hp_lt_sq : p < p ^ 2 := by nlinarith
    omega
  have hS_eq1 : S.card = 1 := by omega
  obtain ⟨a₀, hS_eq⟩ := Finset.card_eq_one.mp hS_eq1
  have ha₀_dvd : ∀ a : ℤ, (a : ZMod p) = a₀ ↔ (p : ℤ) ∣ f.derivative.eval a := by
    intro a
    have hmem : (a : ZMod p) ∈ S ↔ (a : ZMod p) = a₀ := by rw [hS_eq, Finset.mem_singleton]
    rw [← hmem]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, eval_map_intCastRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hupper : valueSetCard f (p ^ r) ≤ p ^ (r - 2) * (p ^ 2 - p + 1) :=
    valueSetCard_prime_pow_le_of_deriv_dvd hp (by omega)
      ⟨(a₀.val : ℤ), (ha₀_dvd _).mp (by simp)⟩
  have hcube_mul : p ^ (3 - 2) * (p ^ 2 - p + 1) = p ^ 3 - p ^ 2 + p := by
    simp only [show 3 - 2 = 1 by rfl, pow_one]
    zify [hp_le_sq, hp_sq_le_cube]
    ring
  have hinj3 :
      Set.InjOn (fun x : ZMod (p ^ 3) ↦ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x)
        (Finset.univ \ ZMod.criticalLiftFinset p 3 {a₀} : Finset (ZMod (p ^ 3))) := by
    rw [← Finset.card_image_iff]
    have hcard_img :
        ((Finset.univ \ ZMod.criticalLiftFinset p 3 {a₀}).image
            fun x : ZMod (p ^ 3) ↦ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x).card =
          p ^ 3 - p ^ 2 + p := by
      rw [← hS_eq, ← valueSetMod_eq_image_sdiff_criticalLiftFinset hp (by omega) f,
        ← valueSetCard_eq_card_valueSetMod, hcube]
    have hcard_sdiff :
        (Finset.univ \ ZMod.criticalLiftFinset p 3 {a₀}).card = p ^ 3 - p ^ 2 + p := by
      rw [card_sdiff_criticalLiftFinset hp (by omega) {a₀}, Finset.card_singleton, one_mul,
        prime_pow_sub_mul_pred p 3 hp.pos (by omega), hcube_mul]
    rw [hcard_img, hcard_sdiff]
  have hbase_cube := modEq_sq_iff_eval_modEq_cube_of_injOn hp hperm_p hderiv ha₀_dvd hinj3
  have hinjr :
      Set.InjOn (fun x : ZMod (p ^ r) ↦ (f.map (Int.castRingHom (ZMod (p ^ r)))).eval x)
        (Finset.univ \ ZMod.criticalLiftFinset p r {a₀} : Finset (ZMod (p ^ r))) := by
    intro x hx y hy heval_xy
    have heval_int := eval_val_modEq_of_eval_eq heval_xy
    have heval_p : f.eval (x.val : ℤ) ≡ f.eval (y.val : ℤ) [ZMOD p] :=
      heval_int.of_dvd (by exact_mod_cast dvd_pow_self p (by omega))
    have hxy_p : (x.val : ZMod p) = (y.val : ZMod p) := by
      apply isPermutation_iff_injective.mp hperm_p
      change (f.map (Int.castRingHom (ZMod p))).eval (x.val : ZMod p) =
        (f.map (Int.castRingHom (ZMod p))).eval (y.val : ZMod p)
      simp_rw [← Int.cast_natCast (R := ZMod p), eval_map_intCastRingHom]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr heval_p
    by_cases hxa₀ : (x.val : ZMod p) = a₀
    · have hs1 : emultiplicity (p : ℤ) (f.derivative.eval (x.val : ℤ)) = (1 : ℕ) := by
        rw [emultiplicity_eq_coe, pow_one]
        exact ⟨(ha₀_dvd _).mp (by simpa using hxa₀), hderiv _⟩
      have hlifted := (modEq_iff_eval_modEq_of_base_of_emultiplicity_eq hp f hs1 (by omega)
        (hbase_cube (x.val : ℤ) (y.val : ℤ) (by simpa using hxa₀)) r hr).mpr heval_int
      have hmod_nat : x.val ≡ y.val [MOD p ^ (r - 1)] := by exact_mod_cast hlifted
      have hx_lt := val_lt_of_mem_sdiff_criticalLiftFinset hx hxa₀
      have hy_lt := val_lt_of_mem_sdiff_criticalLiftFinset hy (hxy_p.symm.trans hxa₀)
      exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod_nat hx_lt hy_lt)
    · have hndvd : ¬ (p : ℤ) ∣ f.derivative.eval (x.val : ℤ) := by
        rw [← ha₀_dvd]
        simpa using hxa₀
      have hs0 : emultiplicity (p : ℤ) (f.derivative.eval (x.val : ℤ)) = 0 := by
        rw [← ENat.natCast_zero, emultiplicity_eq_coe, pow_zero, zero_add, pow_one]
        exact ⟨one_dvd _, hndvd⟩
      exact eq_of_eval_val_modEq_of_emultiplicity_eq_zero hp (by omega) f hs0 hxy_p heval_int
  have hlower := le_valueSetCard_of_injOn_sdiff_criticalLiftFinset hp (by omega) f a₀ hinjr
  exact le_antisymm hupper hlower

private lemma eval_X_pow_add_prime_mul_X_zmod (p : ℕ) (hp : p.Prime) (x : ZMod p) :
    ((X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]).map (Int.castRingHom (ZMod p))).eval x = x := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [eval_map_intCastRingHom, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_X,
    Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero, show 2 * p - 1 = (p - 1) + p by omega, pow_add, ZMod.pow_card, ← pow_succ,
    Nat.sub_add_cancel hp1, ZMod.pow_card]

private lemma deriv_X_pow_add_prime_mul_X (p : ℕ) :
    (X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]).derivative =
      C ((2 * p - 1 : ℕ) : ℤ) * X ^ (2 * p - 2) + C (p : ℤ) := by
  rw [derivative_add, derivative_X_pow, derivative_C_mul_X]
  rfl

private lemma val_cast_eq_of_eval_X_pow_add_prime_mul_X_modEq {p r : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) {x y : ZMod (p ^ r)}
    (heval_int :
      (X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]).eval (x.val : ℤ) ≡
        (X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]).eval (y.val : ℤ) [ZMOD ↑(p ^ r)]) :
    (x.val : ZMod p) = (y.val : ZMod p) := by
  have heval_p :
      (X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]).eval (x.val : ℤ) ≡
        (X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]).eval (y.val : ℤ) [ZMOD p] :=
    heval_int.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0))
  rw [← eval_X_pow_add_prime_mul_X_zmod p hp (x.val : ZMod p),
    ← eval_X_pow_add_prime_mul_X_zmod p hp (y.val : ZMod p)]
  simp_rw [← Int.cast_natCast (R := ZMod p), eval_map_intCastRingHom]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr heval_p

/-- For every prime `p` and `r ≥ 2`, the polynomial `X ^ (2 * p - 1) + C (p : ℤ) * X` has
value-set cardinality `p ^ (r - 2) * (p ^ 2 - p + 1)` modulo `p ^ r`. -/
theorem valueSetCard_X_pow_add_prime_mul_X {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    valueSetCard (X ^ (2 * p - 1) + C (p : ℤ) * X : ℤ[X]) (p ^ r) =
      p ^ (r - 2) * (p ^ 2 - p + 1) := by
  let f : ℤ[X] := X ^ (2 * p - 1) + C (p : ℤ) * X
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hf_not_dvd : ∀ a : ℤ, (a : ZMod p) ≠ 0 → ¬ (p : ℤ) ∣ f.derivative.eval a := by
    intro a ha hdvd
    have heval : f.derivative.eval a = ((2 * p - 1 : ℕ) : ℤ) * a ^ (2 * p - 2) + (p : ℤ) := by
      dsimp only [f]
      rw [deriv_X_pow_add_prime_mul_X]
      simp
    rw [heval, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    have hpow_zmod : (a : ZMod p) ^ (2 * p - 2) = 1 := by
      rw [show 2 * p - 2 = (p - 1) * 2 by omega, pow_mul, ZMod.pow_card_sub_one_eq_one ha,
        one_pow]
    have hcoeff_zmod : ((2 * p - 1 : ℕ) : ZMod p) = -1 := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
        show 2 * p - 1 + 1 = 2 * p by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_self, add_zero, hpow_zmod, hcoeff_zmod, mul_one, neg_eq_zero] at hdvd
    exact one_ne_zero hdvd
  have hf_deriv : ∀ a : ℤ, ¬ ((p : ℤ) ^ 2 ∣ f.derivative.eval a) := by
    intro a hdvd
    by_cases ha : (p : ℤ) ∣ a
    · have heval : f.derivative.eval a = ((2 * p - 1 : ℕ) : ℤ) * a ^ (2 * p - 2) + (p : ℤ) := by
        dsimp only [f]
        rw [deriv_X_pow_add_prime_mul_X]
        simp
      rw [heval] at hdvd
      have hsq : (p : ℤ) ^ 2 ∣ a ^ (2 * p - 2) :=
        (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow a (by omega : 2 ≤ 2 * p - 2))
      have hp_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) :=
        (dvd_add_right (dvd_mul_of_dvd_right hsq _)).mp hdvd
      have hle : (p : ℤ) ^ 2 ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) hp_dvd
      have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp2
      nlinarith
    · have haz : (a : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hf_not_dvd a haz ((dvd_pow_self (p : ℤ) two_ne_zero).trans hdvd)
  have hf_deriv_zero : (p : ℤ) ∣ f.derivative.eval 0 := by
    have heval : f.derivative.eval 0 = (p : ℤ) := by
      dsimp only [f]
      rw [deriv_X_pow_add_prime_mul_X]
      simp [zero_pow (by omega : 2 * p - 2 ≠ 0)]
    rw [heval]
  have hf_emult_nz : ∀ a : ℤ, (a : ZMod p) ≠ 0 →
      emultiplicity (p : ℤ) (f.derivative.eval a) = 0 := by
    intro a ha
    rw [← ENat.natCast_zero, emultiplicity_eq_coe, pow_zero, zero_add, pow_one]
    exact ⟨one_dvd _, hf_not_dvd a ha⟩
  have hsq : valueSetCard f (p ^ 2) = p ^ 2 - p + 1 := by
    have hp20 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hupper := valueSetCard_prime_pow_le_of_deriv_dvd hp (r := 2) le_rfl ⟨0, hf_deriv_zero⟩
    have hinj2 :
        Set.InjOn (fun x : ZMod (p ^ 2) ↦ (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x)
          (Finset.univ \ ZMod.criticalLiftFinset p 2 {0} : Finset (ZMod (p ^ 2))) := by
      intro x hx y hy heval_xy
      have heval_int := eval_val_modEq_of_eval_eq heval_xy
      have hxy_p :=
        val_cast_eq_of_eval_X_pow_add_prime_mul_X_modEq hp (by omega) heval_int
      by_cases hx0 : (x.val : ZMod p) = 0
      · have hx_lt : x.val < p := by
          simpa using val_lt_of_mem_sdiff_criticalLiftFinset hx hx0
        have hy_lt : y.val < p := by
          simpa using val_lt_of_mem_sdiff_criticalLiftFinset hy (hxy_p.symm.trans hx0)
        have hval := congrArg ZMod.val hxy_p
        rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hval
        exact ZMod.val_injective _ hval
      · have hs0 := hf_emult_nz (x.val : ℤ) (by simpa using hx0)
        exact eq_of_eval_val_modEq_of_emultiplicity_eq_zero hp (by omega) f hs0 hxy_p heval_int
    have hlower := le_valueSetCard_of_injOn_sdiff_criticalLiftFinset hp (r := 2) le_rfl f 0 hinj2
    simp only [Nat.sub_self, pow_zero, one_mul] at hupper hlower
    exact le_antisymm hupper hlower
  have hcube : valueSetCard f (p ^ 3) = p ^ 3 - p ^ 2 + p := by
    have hp30 : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
    have hupper :=
      valueSetCard_prime_pow_le_of_deriv_dvd hp (r := 3) (by omega) ⟨0, hf_deriv_zero⟩
    have hinj3 :
        Set.InjOn (fun x : ZMod (p ^ 3) ↦ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x)
          (Finset.univ \ ZMod.criticalLiftFinset p 3 {0} : Finset (ZMod (p ^ 3))) := by
      intro x hx y hy heval_xy
      have heval_int := eval_val_modEq_of_eval_eq heval_xy
      have hxy_p :=
        val_cast_eq_of_eval_X_pow_add_prime_mul_X_modEq hp (by omega) heval_int
      by_cases hx0 : (x.val : ZMod p) = 0
      · have hx_lt : x.val < p ^ 2 := val_lt_of_mem_sdiff_criticalLiftFinset hx hx0
        have hy_lt : y.val < p ^ 2 :=
          val_lt_of_mem_sdiff_criticalLiftFinset hy (hxy_p.symm.trans hx0)
        have hpx : (p : ℤ) ∣ (x.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using hx0
        have hpy : (p : ℤ) ∣ (y.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using hxy_p.symm.trans hx0
        have hpow_x : (p : ℤ) ^ 3 ∣ (x.val : ℤ) ^ (2 * p - 1) :=
          (pow_dvd_pow_of_dvd hpx 3).trans (pow_dvd_pow _ (by omega))
        have hpow_y : (p : ℤ) ^ 3 ∣ (y.val : ℤ) ^ (2 * p - 1) :=
          (pow_dvd_pow_of_dvd hpy 3).trans (pow_dvd_pow _ (by omega))
        have hdiff_eval : (p : ℤ) ^ 3 ∣ f.eval (x.val : ℤ) - f.eval (y.val : ℤ) :=
          Int.modEq_iff_dvd.mp heval_int.symm
        have hdiff_eq :
            f.eval (x.val : ℤ) - f.eval (y.val : ℤ) =
              ((x.val : ℤ) ^ (2 * p - 1) - (y.val : ℤ) ^ (2 * p - 1)) +
                (p : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) := by
          simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C]
          ring
        rw [hdiff_eq] at hdiff_eval
        have hp3_mul : (p : ℤ) ^ 3 ∣ (p : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) :=
          (dvd_add_right (dvd_sub hpow_x hpow_y)).mp hdiff_eval
        have hp2_dvd : (p : ℤ) ^ 2 ∣ (x.val : ℤ) - (y.val : ℤ) := by
          rw [show (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 by ring] at hp3_mul
          exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hp3_mul
        have hmod_nat : x.val ≡ y.val [MOD p ^ 2] :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hp2_dvd).symm
        exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod_nat hx_lt hy_lt)
      · have hs0 := hf_emult_nz (x.val : ℤ) (by simpa using hx0)
        exact eq_of_eval_val_modEq_of_emultiplicity_eq_zero hp (by omega) f hs0 hxy_p heval_int
    have hlower :=
      le_valueSetCard_of_injOn_sdiff_criticalLiftFinset hp (r := 3) (by omega) f 0 hinj3
    have hle_eq : p ^ (3 - 2) * (p ^ 2 - p + 1) = p ^ 3 - p ^ 2 + p := by
      have hp_le_sq : p ≤ p ^ 2 := by nlinarith
      have hsq_le_cube : p ^ 2 ≤ p ^ 3 := by nlinarith
      simp only [show 3 - 2 = 1 by rfl, pow_one]
      zify [hp_le_sq, hsq_le_cube]
      ring
    rw [hle_eq] at hupper hlower
    exact le_antisymm hupper hlower
  rcases eq_or_lt_of_le hr with rfl | hr3
  · change valueSetCard f (p ^ 2) = p ^ (2 - 2) * (p ^ 2 - p + 1)
    simpa using hsq
  · exact valueSetCard_prime_pow_eq_of_cube hp (by omega) hf_deriv hcube

end PrimePowerBounds

end Polynomial

namespace ZMod

/-- For every prime `p` and exponent `r ≥ 1`, the maximum value-set cardinality
`ZMod.maxNonPermValueSetCard (p ^ r)` of a non-permutation integral polynomial modulo `p ^ r`
equals `p - 1` when `r = 1` and `p ^ (r - 2) * (p ^ 2 - p + 1)` when `r > 1`. -/
theorem maxNonPermValueSetCard_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    maxNonPermValueSetCard (p ^ r) =
      if r = 1 then p - 1 else p ^ (r - 2) * (p ^ 2 - p + 1) := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [↓reduceIte, pow_one]
    exact maxNonPermValueSetCard_prime hp
  · simp only [hr1, ↓reduceIte]
    have hr2 : 2 ≤ r := by omega
    have hpr0 : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have hpr2 : 2 ≤ p ^ r := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hupper : maxNonPermValueSetCard (p ^ r) ≤ p ^ (r - 2) * (p ^ 2 - p + 1) := by
      refine maxNonPermValueSetCard_le_of_forall hpr2 fun f hf ↦ ?_
      rw [isPermutation_zmod_prime_pow_iff hp hr2 f, not_and_or, not_forall] at hf
      rcases hf with hnot_p | ⟨a, ha⟩
      · refine (valueSetCard_prime_pow_le_of_not_isPermutation hp hr hnot_p).trans ?_
        have hpow : p ^ (r - 1) = p ^ (r - 2) * p := by
          conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
        rw [hpow, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
        exact Nat.le_succ _
      · exact valueSetCard_prime_pow_le_of_deriv_dvd hp hr2 ⟨a, not_not.mp ha⟩
    let f : ℤ[X] := X ^ (2 * p - 1) + C (p : ℤ) * X
    have hcard : valueSetCard f (p ^ r) = p ^ (r - 2) * (p ^ 2 - p + 1) :=
      valueSetCard_X_pow_add_prime_mul_X hp hr2
    have hf_not : ¬ (f.map (Int.castRingHom (ZMod (p ^ r)))).IsPermutation := by
      rw [isPermutation_map_zmod_iff_valueSetCard_eq f (p ^ r), hcard]
      have hpow : p ^ r = p ^ (r - 2) * p ^ 2 := by
        conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
      have hp2 : 2 ≤ p := hp.two_le
      have hp_le : p ≤ p ^ 2 := by nlinarith
      have hlt : p ^ 2 - p + 1 < p ^ 2 := by omega
      have hpos : 0 < p ^ (r - 2) := pow_pos hp.pos _
      rw [hpow]
      exact (Nat.mul_lt_mul_left hpos).mpr hlt |>.ne
    exact le_antisymm hupper (le_maxNonPermValueSetCard hf_not hcard.ge)

end ZMod

end Papers.arxiv_2310_20226
