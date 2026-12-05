module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Fang, Fang-Wei Fu, Bin Chen, Shu-Tao
   Xia, "Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes",
   arXiv:2303.06287 (v1), https://arxiv.org/abs/2303.06287. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.06287/README.md.
-/

public import Papers.arxiv_2303_06287.ConstacyclicLocality
public import Papers.arxiv_2303_06287.HammingBound
public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cyclic Perfect LRCs (`arXiv:2303.06287v1`, Section 4.1)

This module formalizes Lemma 5 and Section 4.1 of Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao
Xia, *Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes*
(`arXiv:2303.06287v1`), using only standard Lean axioms:

1. **Lemma 5 (`\label{Tr}`, lines 399–401)**: irreducibility criterion for Artin–Schreier
   trinomials $x^p - x - a$ over $\mathbb{F}_q$ via non-vanishing of the absolute Frobenius / field
   trace $\textnormal{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(a) \neq 0$
   (`Papers.arxiv_2303_06287.irreducible_artinSchreier_iff_frobeniusTrace_ne_zero` and
   `Papers.arxiv_2303_06287.irreducible_artinSchreier_iff_algebraTrace_ne_zero`).
2. **Theorem 3 (`\label{thm3}`, lines 405–412)**:
   `Papers.arxiv_2303_06287.even_q_cyclic_perfectLRC` and
   `Papers.arxiv_2303_06287.even_q_cyclic_perfectLRC_exists`: for even $q \ge 4$ with
   $3 \mid (q + 1)$ and even $m > 0$ with $\gcd(m, q - 1) = 1$, the cyclic code `section41Code` of
   length $n = \frac{q^m - 1}{q - 1}$ is a $q$-ary cyclic $(n, \frac{2}{3}n - m, 5; 2)$-perfect
   LRC.
3. **Example 4 (lines 492–494) and errata disproofs**:
   - `Papers.arxiv_2303_06287.example4_exponent_256_erratum`: the literal polynomial
     $(x^{195} - 1)(x - \alpha)(x - \alpha^8)(x - \alpha^{64})(x - \alpha^{256})$ written in the
     source has exponent $256 \neq 8^3 = 512$ and does not lie in $\mathbb{F}_8[x]$.
   - `Papers.arxiv_2303_06287.example4_primitiveElement_erratum`: even with the corrected
     Frobenius conjugate $\alpha^{512}$, taking $\alpha$ to be a primitive element of
     $\mathbb{F}_{8^4}$ (order $4095$) instead of a primitive $585$-th root of unity yields a
     polynomial not dividing $x^{585} - 1$ whose generated cyclic ideal collapses to
     $\langle x^{195} - 1 \rangle$ (dimension $390 \neq 386$, minimum distance $2 \neq 5$).
   - `Papers.arxiv_2303_06287.example4_q_eight_m_four`: repaired instantiation for $q = 8$,
     $m = 4$, $n = 585$, $k = 386$, $d = 5$, $r = 2$ with a primitive $585$-th root of unity
     $\alpha \in \mathbb{F}_{8^4}$ and explicit generator factorization
     $(x^{195} - 1)(x - \alpha)(x - \alpha^8)(x - \alpha^{64})(x - \alpha^{512})$.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

/-! ### Section 4, Lemma 5 (`\label{Tr}`): Irreducibility of Artin–Schreier Trinomials -/

section ArtinSchreierTrace

private lemma frobeniusTrace_one_eq_natCast (R : Type*) [CommRing R] (p s : ℕ) [ExpChar R p] :
    ExpChar.frobeniusTrace R p s 1 = (s : R) := by
  rw [ExpChar.frobeniusTrace_apply]; simp

/-- In a finite field `F` of characteristic `p` and cardinality `p ^ s`, the field trace
`Algebra.trace (ZMod p) F a` embeds into `F` as the `s`-step absolute Frobenius trace
`ExpChar.frobeniusTrace F p s a`. -/
theorem algebraMap_trace_eq_frobeniusTrace {F : Type*} [Field F] [Fintype F]
    (p s : ℕ) [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ s) (a : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F a) = ExpChar.frobeniusTrace F p s a := by
  have hfin : Module.finrank (ZMod p) F = s := by
    have hpow := FiniteField.pow_finrank_eq_card p F
    rw [hcard] at hpow; exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow
  rw [trace_eq_sum_automorphisms,
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).sum_comp,
    ExpChar.frobeniusTrace_apply, hfin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, pow_iterate, ZMod.card]

/-- **Lemma 5 (`\label{Tr}`, Frobenius trace form)**: for a finite field `F` of characteristic `p`
and cardinality `p ^ s`, the Artin–Schreier polynomial `X ^ p - X - C a`
(`Polynomial.artinSchreier p a`) is irreducible over `F` if and only if
`ExpChar.frobeniusTrace F p s a ≠ 0`. -/
theorem irreducible_artinSchreier_iff_frobeniusTrace_ne_zero {F : Type*} [Field F] [Fintype F]
    (p s : ℕ) [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ s) (a : F) :
    Irreducible (Polynomial.artinSchreier p a) ↔ ExpChar.frobeniusTrace F p s a ≠ 0 := by
  rw [← not_iff_not, not_not, Polynomial.irreducible_artinSchreier_iff,
    ← ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero p hcard]
  simp only [AddMonoidHom.mem_range, ExpChar.artinSchreierHom_apply]
  rw [not_forall]; simp only [not_ne_iff]

/-- **Lemma 5 (`\label{Tr}`, field trace form)**: for a finite field `F` of characteristic `p`,
`Polynomial.artinSchreier p a` is irreducible over `F` if and only if
`Algebra.trace (ZMod p) F a ≠ 0`. -/
theorem irreducible_artinSchreier_iff_algebraTrace_ne_zero {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F] (a : F) :
    Irreducible (Polynomial.artinSchreier p a) ↔ Algebra.trace (ZMod p) F a ≠ 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨s, _, hcard⟩ := FiniteField.card F p
  rw [irreducible_artinSchreier_iff_frobeniusTrace_ne_zero p s hcard,
    ← algebraMap_trace_eq_frobeniusTrace p s hcard,
    map_ne_zero_iff (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective]

private lemma odd_of_three_dvd_two_pow_add_one {s : ℕ} (h3 : 3 ∣ 2 ^ s + 1) : Odd s := by
  rw [← Nat.not_even_iff_odd]; rintro ⟨t, rfl⟩
  have hmod : (2 ^ (2 * t) + 1) % 3 = 2 := by rw [pow_mul]; norm_num [Nat.add_mod, Nat.pow_mod]
  have h0 : (2 ^ (t + t) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  rw [← two_mul] at h0; omega

end ArtinSchreierTrace

/-! ### Private Arithmetic, Polynomial, and Finite-Field Helpers -/

section CyclicHelpers

private lemma n_mul_sub_one_eq {q m n : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (hn : n = (q ^ m - 1) / (q - 1)) : n * (q - 1) = q ^ m - 1 ∧ 0 < n := by
  have hmul : n * (q - 1) = q ^ m - 1 :=
    hn ▸ Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow q 1 m)
  have hqm : 2 ≤ q ^ m := le_trans hq (Nat.le_self_pow hm.ne' q)
  exact ⟨hmul, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul; omega⟩

private lemma add_one_dvd_n_of_even {q m n : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m) (hm_even : Even m)
    (hn : n = (q ^ m - 1) / (q - 1)) : q + 1 ∣ n := by
  obtain ⟨t, rfl⟩ := hm_even; obtain ⟨hmul, _⟩ := n_mul_sub_one_eq hq hm0 hn
  have hdvd2 : q ^ 2 - 1 ∣ q ^ (t + t) - 1 := by
    rw [show q ^ (t + t) - 1 = (q ^ 2) ^ t - 1 by rw [← pow_mul]; ring_nf]
    simpa using Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 t
  rw [show q ^ 2 - 1 = (q + 1) * (q - 1) by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring, ← hmul] at hdvd2
  exact Nat.dvd_of_mul_dvd_mul_right (by omega) hdvd2

private lemma three_dvd_n_props {q n : ℕ} (h3 : 3 ∣ q + 1) (hqn : q + 1 ∣ n) (hn0 : 0 < n) :
    3 ∣ n ∧ 0 < n / 3 ∧ n = 3 * (n / 3) ∧ n - n / 3 = 2 * n / 3 ∧ 2 * (n / 3) = 2 * n / 3 := by
  obtain ⟨ℓ, rfl⟩ := dvd_trans h3 hqn
  have hdiv : 3 * ℓ / 3 = ℓ := Nat.mul_div_cancel_left ℓ (by omega)
  have hdiv2 : 2 * (3 * ℓ) / 3 = 2 * ℓ := by
    rw [show 2 * (3 * ℓ) = 3 * (2 * ℓ) by ring, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨⟨ℓ, rfl⟩, by omega, by rw [hdiv], ?_, ?_⟩ <;> omega

private lemma coprime_n_q {q m n : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (hn : n = (q ^ m - 1) / (q - 1)) : Nat.Coprime n q := by
  obtain ⟨hmul, _⟩ := n_mul_sub_one_eq hq hm hn
  refine Nat.coprime_of_dvd fun p hp hpn hpq ↦ ?_
  have hsub := Nat.dvd_sub (dvd_pow hpq hm.ne') (hmul ▸ dvd_mul_of_dvd_left hpn _)
  rw [Nat.sub_sub_self (Nat.one_le_pow m q (by omega))] at hsub; exact hp.not_dvd_one hsub

private lemma geomSum_mul_sub_one (q m : ℕ) (hq : 1 ≤ q) :
    (∑ i ∈ Finset.range m, q ^ i) * (q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.one_le_pow m q hq; have h2 := Nat.one_le_pow (m + 1) q hq
    rw [pow_succ] at h2; rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; zify [hq, h1, h2]; ring

private lemma coprime_n_sub_one {q m n : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (hcop : Nat.Coprime m (q - 1)) (hn : n = (q ^ m - 1) / (q - 1)) :
    Nat.Coprime n (q - 1) := by
  obtain ⟨hmul, _⟩ := n_mul_sub_one_eq hq hm hn
  have hsum : ∑ i ∈ Finset.range m, q ^ i = n :=
    Nat.eq_of_mul_eq_mul_right (by omega) ((geomSum_mul_sub_one q m (by omega)).trans hmul.symm)
  have hq1 : q ≡ 1 [MOD q - 1] := by
    rw [Nat.modEq_iff_dvd]; refine ⟨-1, ?_⟩; zify [show 1 ≤ q by omega]; ring
  have hmod : n ≡ m [MOD q - 1] := by
    rw [← hsum, Nat.ModEq, Finset.sum_nat_mod,
      Finset.sum_congr rfl fun i _ ↦ (by simpa [Nat.ModEq] using hq1.pow i),
      ← Finset.sum_nat_mod, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact hmod.gcd_eq.trans hcop

private lemma three_mul_even_lt_two_mul_geom {q t : ℕ} (hq : 5 ≤ q) (ht : 0 < t) :
    3 * (t + t) < 2 * ((q ^ (t + t) - 1) / (q - 1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hq2 : 25 ≤ q ^ 2 := by nlinarith
      have hdiv : 6 ≤ (q ^ 2 - 1) / (q - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; nlinarith
      simp only [Nat.zero_add, show 1 + 1 = 2 by rfl]; omega
    · have ih' := ih ht_pos
      have hstep : 9 * ((q ^ (t + t) - 1) / (q - 1)) ≤
          (q ^ (t + 1 + (t + 1)) - 1) / (q - 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hdiv_le := Nat.div_mul_le_self (q ^ (t + t) - 1) (q - 1)
        have hq2 : 25 ≤ q ^ 2 := by nlinarith
        have h1 := Nat.one_le_pow (t + t) q (by omega)
        have hmul_pos : 1 ≤ q ^ 2 * q ^ (t + t) := Nat.mul_pos (by nlinarith) h1
        rw [show q ^ (t + 1 + (t + 1)) = q ^ 2 * q ^ (t + t) by rw [← pow_add]; congr 1; ring]
        have h9 : 9 * ((q ^ (t + t) - 1) / (q - 1)) * (q - 1) ≤ 9 * (q ^ (t + t) - 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 9 hdiv_le
        have h9' : 9 * (q ^ (t + t) - 1) ≤ q ^ 2 * q ^ (t + t) - 1 := by
          zify [h1, hmul_pos]; nlinarith
        omega
      generalize (q ^ (t + t) - 1) / (q - 1) = d at ih' hstep
      generalize (q ^ (t + 1 + (t + 1)) - 1) / (q - 1) = e at hstep ⊢; omega

private lemma two_mul_div_three_gt_and_le {q m n : ℕ} (hq : 3 ≤ q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1)) :
    m < 2 * n / 3 ∧ 2 ≤ n / 3 ∧ 5 ≤ q := by
  have hq5 : 5 ≤ q := by omega
  have h3n : 3 ∣ n := dvd_trans h3 (add_one_dvd_n_of_even (by omega) hm0 hm_even hn)
  obtain ⟨t, rfl⟩ := hm_even
  have hgeom := three_mul_even_lt_two_mul_geom hq5 (by omega : 0 < t)
  rw [← hn] at hgeom; exact ⟨by omega, by omega, hq5⟩

private lemma hamming_bound_eq_section4 {q m n : ℕ} (hq : 2 ≤ q) (hmul : n * (q - 1) = q ^ m - 1)
    (h3n : 3 ∣ n) (hm_le : m ≤ 2 * n / 3) :
    q ^ (2 * n / 3 - m) * hammingLRCDistFiveSixDenom q n 2 = q ^ (2 * (n / 3)) := by
  have hdenom : hammingLRCDistFiveSixDenom q n 2 = q ^ m := by
    rw [hammingLRCDistFiveSixDenom_def, show 2 * n * (q - 1) = 2 * (n * (q - 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega), hmul]
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega); omega
  rw [hdenom, ← pow_add, Nat.sub_add_cancel hm_le]; congr 1
  obtain ⟨ℓ, rfl⟩ := h3n
  rw [show 2 * (3 * ℓ) = 3 * (2 * ℓ) by ring, Nat.mul_div_cancel_left _ (by omega),
    Nat.mul_div_cancel_left _ (by omega)]

private lemma pow_three_mul_mod_eq {K : Type*} [CommMonoid K] {n : ℕ} (hn0 : 0 < n) {α : K}
    (hα : IsPrimitiveRoot α n) (h3n : 3 ∣ n) (x : ℕ) :
    α ^ (3 * x) = α ^ (3 * (x % (n / 3))) := by
  obtain ⟨ℓ, rfl⟩ := h3n; rw [Nat.mul_div_cancel_left ℓ (by omega)]
  have hdm := Nat.div_add_mod x ℓ
  rw [show 3 * x = 3 * (x % ℓ) + 3 * ℓ * (x / ℓ) by linarith, pow_add, pow_mul α (3 * ℓ),
    hα.pow_eq_one, one_pow, mul_one]

private lemma isPrimitiveRoot_pow_of_mul {K : Type*} [CommMonoid K] {d k : ℕ} {g : K}
    (hg : IsPrimitiveRoot g (d * k)) (hk0 : 0 < k) : IsPrimitiveRoot (g ^ k) d := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← pow_mul, mul_comm k d, hg.pow_eq_one], fun l hl ↦ ?_⟩
  rw [← pow_mul] at hl
  exact Nat.dvd_of_mul_dvd_mul_left hk0 (mul_comm d k ▸ hg.dvd_of_pow_eq_one _ hl)

private lemma exists_primitiveRoot_of_dvd_card_sub_one (K : Type*) [Field K] [Fintype K]
    {d : ℕ} (hd : d ∣ Fintype.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ d := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hprim_g : IsPrimitiveRoot (g : K) (Fintype.card K - 1) := by
    rw [← hord_g, IsPrimitiveRoot.coe_units_iff]; exact IsPrimitiveRoot.orderOf g
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨(g : K) ^ k, isPrimitiveRoot_pow_of_mul (hk ▸ hprim_g)
    (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega)⟩

private lemma pow_inj_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {i j : ℕ} (hi : i < n) (hj : j < n) (h : α ^ i = α ^ j) :
    i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm (Nat.le_of_not_le hle)).symm
  have hsub : α ^ (j - i) = 1 := mul_right_cancel₀ (pow_ne_zero _ (hα.ne_zero (by omega)))
    (by rw [← pow_add, Nat.sub_add_cancel hle, h, one_mul])
  have heq0 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hsub) (by omega); omega

private lemma pow_lt_n_of_lt_m {q m n j : ℕ} (hq : 2 ≤ q) (hm2 : 2 ≤ m)
    (hmul : n * (q - 1) = q ^ m - 1) (hj : j < m) : q ^ j < n := by
  have hle : q ^ j ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ≤ q ^ (m - 1) := le_trans hq (Nat.le_self_pow (by omega) q)
  have hmul_q : q ^ (m - 1) * q = q ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hmul_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hmul_qz : (q : ℤ) ^ (m - 1) * (q : ℤ) = (q : ℤ) ^ m := by exact_mod_cast hmul_q
  have hlt : q ^ (m - 1) * (q - 1) < q ^ m - 1 := by
    zify [show 1 ≤ q by omega, hmul_pos] at *; nlinarith
  rw [← hmul] at hlt; exact lt_of_le_of_lt hle (Nat.lt_of_mul_lt_mul_right hlt)

private lemma charP_two_of_even_card (F : Type*) [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) : CharP F 2 := by
  rcases CharP.exists F with ⟨p, _⟩; obtain ⟨s, _, hcardF⟩ := FiniteField.card F p
  rw [hcardF] at heven
  have hp2 : p = 2 := by
    by_contra hpne
    exact Nat.not_even_iff_odd.mpr ((CharP.char_is_prime F p).odd_of_ne_two hpne).pow heven
  subst hp2; infer_instance

private lemma primitive_cube_root_props {K : Type*} [Field K] {n ℓ₀ : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) (h3ℓ : n = 3 * ℓ₀) (hℓ0 : 0 < ℓ₀) :
    (α ^ ℓ₀) ^ 3 = 1 ∧ α ^ ℓ₀ ≠ 1 ∧ (α ^ ℓ₀) ^ 2 + α ^ ℓ₀ + 1 = 0 := by
  have hω3 : (α ^ ℓ₀) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← h3ℓ, hα.pow_eq_one]
  have hω_ne1 : α ^ ℓ₀ ≠ 1 := fun h1 ↦ absurd
    (Nat.le_of_dvd hℓ0 (hα.dvd_of_pow_eq_one _ h1)) (not_le_of_gt (by omega))
  exact ⟨hω3, hω_ne1, (mul_eq_zero.mp (by
    rw [show (α ^ ℓ₀ - 1) * ((α ^ ℓ₀) ^ 2 + α ^ ℓ₀ + 1) = (α ^ ℓ₀) ^ 3 - 1 by ring,
      hω3, sub_self])).resolve_left (sub_ne_zero.mpr hω_ne1)⟩

private lemma pow_card_pow_add {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (x y : K) (j : ℕ) :
    (x + y) ^ (Fintype.card F ^ j) = x ^ (Fintype.card F ^ j) + y ^ (Fintype.card F ^ j) := by
  obtain ⟨p, _⟩ := CharP.exists F; obtain ⟨s, _, hcardF⟩ := FiniteField.card F p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have : ExpChar K p := ExpChar.prime (CharP.char_is_prime F p)
  have hFrob : ∀ z : K, z ^ (Fintype.card F ^ j) = iterateFrobenius K p ((s : ℕ) * j) z :=
    fun z ↦ by rw [iterateFrobenius_def, pow_mul, hcardF]
  rw [hFrob, map_add, ← hFrob, ← hFrob]

private lemma pow_card_sub {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (x y : K) : (x - y) ^ Fintype.card F = x ^ Fintype.card F - y ^ Fintype.card F := by
  obtain ⟨p, _⟩ := CharP.exists F; obtain ⟨s, _, hcardF⟩ := FiniteField.card F p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have : ExpChar K p := ExpChar.prime (CharP.char_is_prime F p)
  have hFrob : ∀ z : K, z ^ Fintype.card F = iterateFrobenius K p s z :=
    fun z ↦ by rw [iterateFrobenius_def, hcardF]
  rw [hFrob, map_sub, ← hFrob, ← hFrob]

private lemma aeval_pow_card_pow {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (poly : F[X]) (x : K) (j : ℕ) :
    aeval (x ^ (Fintype.card F ^ j)) poly = (aeval x poly) ^ (Fintype.card F ^ j) := by
  induction poly using Polynomial.induction_on' with
  | add f g ihf ihg => rw [map_add, ihf, ihg, map_add, pow_card_pow_add]
  | monomial n a =>
    simp only [aeval_monomial, mul_pow, ← map_pow, FiniteField.pow_card_pow, ← pow_mul, mul_comm n]

private lemma hammingMinDist_eq_of_le_and_exists {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} {d : ℕ} (hle : d ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hex : ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d) : (C : Set (Fin n → F)).hammingMinDist = d := by
  obtain ⟨c, hc_mem, hc_ne, hc_wt⟩ := hex
  exact le_antisymm
    (hc_wt ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem C) hc_mem hc_ne) hle

private lemma fin5_injective_of_ne {a₀ a₁ a₂ a₃ a₄ : ℕ}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    Function.Injective (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h02.symm, h03.symm, h04.symm,
    h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]

private lemma aeval_five_monomial {F K : Type*} [Field F] [Field K] [Algebra F K]
    (k₀ k₁ k₂ k₃ k₄ : ℕ) (a₀ a₁ a₂ a₃ a₄ : F) (z : K) :
    aeval z (∑ i : Fin 5,
      monomial (![k₀, k₁, k₂, k₃, k₄] i) (![a₀, a₁, a₂, a₃, a₄] i)) =
      algebraMap F K a₀ * z ^ k₀ + algebraMap F K a₁ * z ^ k₁ +
      algebraMap F K a₂ * z ^ k₂ + algebraMap F K a₃ * z ^ k₃ +
      algebraMap F K a₄ * z ^ k₄ := by
  rw [map_sum]; simp [aeval_monomial, Fin.sum_univ_five]

private lemma five_monomial_poly_props {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {k : Fin 5 → ℕ} {a : Fin 5 → F}
    (hk_inj : Function.Injective k) (hk_lt : ∀ i : Fin 5, k i < n)
    (ha_ne : ∀ i : Fin 5, a i ≠ 0) :
    let poly := ∑ i : Fin 5, monomial (k i) (a i)
    poly.degree < (n : WithBot ℕ) ∧
      polyToCodeword n poly ≠ 0 ∧ hammingNorm (polyToCodeword n poly) = 5 := by
  let p : F[X] := ∑ i : Fin 5, monomial (k i) (a i)
  have hp_coeff : ∀ m : ℕ, p.coeff m = ∑ i : Fin 5, if k i = m then a i else 0 := fun m ↦ by
    dsimp only [p]
    rw [← lcoeff_apply, map_sum]
    simp [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
  have hp_deg : p.natDegree < n := by
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hk_lt 0)
    suffices p.natDegree ≤ n - 1 by omega
    rw [natDegree_le_iff_coeff_eq_zero]; intro N hN; rw [hp_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ by have := hk_lt i; simp [show k i ≠ N by omega]
  have hsupp : p.support = Finset.univ.image k := by
    ext m; rw [mem_support_iff, Finset.mem_image]
    refine ⟨fun hm ↦ ?_, fun ⟨i, _, hki⟩ ↦ by
      subst hki; rw [hp_coeff, Finset.sum_eq_single i]
      · simp [ha_ne i]
      · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ absurd (hk_inj h) hji
      · intro hi; exact absurd (Finset.mem_univ i) hi⟩
    by_contra hnot; push Not at hnot; rw [hp_coeff] at hm
    exact hm (Finset.sum_eq_zero fun i _ ↦ by simp [hnot i (Finset.mem_univ i)])
  have hwt : hammingNorm (polyToCodeword n p) = 5 := by
    rw [hammingNorm_polyToCodeword_eq_card_support hp_deg, hsupp,
      Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fin]
  have hne0 : polyToCodeword n p ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
  have hdeg_lt : p.degree < (n : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · rw [degree_eq_natDegree hp0, Nat.cast_lt]; exact hp_deg
  exact ⟨hdeg_lt, hne0, hwt⟩

private lemma dvd_genPolyOfRoots_of_aeval_zero {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K}
    (hmaps : ∀ a ∈ S, a ^ Fintype.card F ∈ S) {poly : F[X]}
    (hroots : ∀ z ∈ S, aeval z poly = 0) : genPolyOfRoots F S ∣ poly := by
  classical
  rw [← map_dvd_map' (algebraMap F K), map_genPolyOfRoots_of_mapsTo_pow hmaps]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy ↦
    pairwise_coprime_X_sub_C Function.injective_id hxy) fun z hz ↦ ?_
  rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact hroots z hz

private lemma card_wordSupport_cyclicShiftEquiv_pow {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (t : ℕ) (v : Fin n → F) :
    (wordSupport (((cyclicShiftEquiv F n) ^ t) v)).card = (wordSupport v).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih]
    let σ : Fin n ≃ Fin n := cyclicShiftPerm n
    have hmap : wordSupport (cyclicShiftEquiv F n (((cyclicShiftEquiv F n) ^ t) v)) =
        (wordSupport (((cyclicShiftEquiv F n) ^ t) v)).map ⟨σ, σ.injective⟩ := by
      ext i; simp only [mem_wordSupport, cyclicShiftEquiv_apply, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨σ.symm i, hi, σ.apply_symm_apply i⟩,
        fun ⟨j, hj, hji⟩ ↦ by subst hji; simpa [σ] using hj⟩
    rw [hmap, Finset.card_map]

private lemma exists_galoisField_algebra {F : Type*} [Field F] [Fintype F]
    {p s q m : ℕ} [Fact p.Prime] [CharP F p] (hq : q = Fintype.card F) (hqs : q = p ^ s)
    (hm0 : 0 < m) :
    ∃ (_ : Algebra F (GaloisField p (s * m))), Nat.card (GaloisField p (s * m)) = q ^ m := by
  have h1lt := Fintype.one_lt_card (α := F)
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hqs; omega
  have hsm0 : s * m ≠ 0 := Nat.mul_ne_zero hs0.ne' hm0.ne'
  let _ : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  have hfinF : Module.finrank (ZMod p) F = s := by
    have hpow := FiniteField.pow_finrank_eq_card p F
    rw [← hq, hqs] at hpow; exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (by rw [hfinF, GaloisField.finrank p hsm0]; exact dvd_mul_right s m :
      Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) (GaloisField p (s * m)))
  exact ⟨f.toRingHom.toAlgebra, by rw [GaloisField.card p (s * m) hsm0, hqs, pow_mul]⟩

end CyclicHelpers

/-! ### Section 4.1 (`\label{cyclic-perfect}`): Cyclic Perfect LRCs -/

section Section41

/-- The cyclic root set $L = \{1, \alpha^3, \alpha^6, \dots, \alpha^{n - 3}\}$. -/
def section41RootSetL {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (α : K) : Finset K :=
  (Finset.range (n / 3)).image (fun i ↦ α ^ (3 * i))

/-- Definitional equation for `section41RootSetL`. -/
theorem section41RootSetL_def {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (α : K) :
    section41RootSetL n α = (Finset.range (n / 3)).image (fun i ↦ α ^ (3 * i)) := by
  rfl

/-- The Frobenius orbit root set $D = \{\alpha, \alpha^q, \dots, \alpha^{q^{m - 1}}\}$. -/
def section41RootSetD {K : Type*} [Field K] [DecidableEq K] (q m : ℕ) (α : K) : Finset K :=
  (Finset.range m).image (fun j ↦ α ^ (q ^ j))

/-- Definitional equation for `section41RootSetD`. -/
theorem section41RootSetD_def {K : Type*} [Field K] [DecidableEq K] (q m : ℕ) (α : K) :
    section41RootSetD q m α = (Finset.range m).image (fun j ↦ α ^ (q ^ j)) := by
  rfl

/-- The generator polynomial $g(x) = \prod_{a \in L \cup D} (x - a) \in F[X]$. -/
noncomputable def section41GenPoly (F : Type*) [Field F] [Fintype F] {K : Type*} [Field K]
    [Algebra F K] [DecidableEq K] (n m : ℕ) (α : K) : F[X] :=
  genPolyOfRoots F (section41RootSetL n α ∪ section41RootSetD (Fintype.card F) m α)

/-- Definitional equation for `section41GenPoly`. -/
theorem section41GenPoly_def (F : Type*) [Field F] [Fintype F] {K : Type*} [Field K]
    [Algebra F K] [DecidableEq K] (n m : ℕ) (α : K) :
    section41GenPoly F n m α =
      genPolyOfRoots F (section41RootSetL n α ∪ section41RootSetD (Fintype.card F) m α) := by
  rfl

/-- The cyclic code $C = \langle g(x) \rangle$ of length $n$ from Section 4.1. -/
noncomputable def section41Code (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n m : ℕ) (α : K) :
    LinearCode F (Fin n) :=
  cyclicCodeOfGenPoly n (section41GenPoly F n m α)

/-- Definitional equation for `section41Code`. -/
theorem section41Code_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n m : ℕ) (α : K) :
    section41Code F n m α = cyclicCodeOfGenPoly n (section41GenPoly F n m α) := by
  rfl

private lemma section41_rootSet_mapsTo_pow {q m n : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m)
    (h3n : 3 ∣ n) (hn : n = (q ^ m - 1) / (q - 1)) {K : Type*} [Field K] [DecidableEq K]
    {α : K} (hα : IsPrimitiveRoot α n) :
    ∀ a ∈ section41RootSetL n α ∪ section41RootSetD q m α,
      a ^ q ∈ section41RootSetL n α ∪ section41RootSetD q m α := by
  obtain ⟨hmul, hn0⟩ := n_mul_sub_one_eq hq hm0 hn
  have hℓ0 : 0 < n / 3 := by obtain ⟨ℓ, rfl⟩ := h3n; omega
  intro a ha; rcases Finset.mem_union.mp ha with haL | haD
  · refine Finset.mem_union.mpr (.inl ?_)
    rw [section41RootSetL_def] at haL ⊢
    rcases Finset.mem_image.mp haL with ⟨i, -, rfl⟩
    rw [Finset.mem_image]
    refine ⟨(i * q) % (n / 3), Finset.mem_range.mpr (Nat.mod_lt _ hℓ0), ?_⟩
    rw [← pow_mul, show 3 * i * q = 3 * (i * q) by ring]
    exact (pow_three_mul_mod_eq hn0 hα h3n (i * q)).symm
  · refine Finset.mem_union.mpr (.inr ?_)
    rw [section41RootSetD_def] at haD ⊢
    rcases Finset.mem_image.mp haD with ⟨j, hj, rfl⟩
    have hjm : j < m := Finset.mem_range.mp hj
    rw [Finset.mem_image]
    by_cases hj1 : j + 1 < m
    · exact ⟨j + 1, Finset.mem_range.mpr hj1, by rw [← pow_mul, ← pow_succ]⟩
    · refine ⟨0, Finset.mem_range.mpr hm0, ?_⟩
      have hqm1 := Nat.one_le_pow m q (by omega)
      rw [← pow_mul, ← pow_succ, show j + 1 = m by omega, pow_zero, pow_one,
        show q ^ m = 1 + n * (q - 1) by omega, pow_add, pow_one, pow_mul, hα.pow_eq_one,
        one_pow, mul_one]

private lemma section41_disjoint_and_cards {q m n : ℕ} (hq : 4 ≤ q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {K : Type*} [Field K] [DecidableEq K] {α : K} (hα : IsPrimitiveRoot α n) :
    Disjoint (section41RootSetL n α) (section41RootSetD q m α) ∧
      (section41RootSetL n α).card = n / 3 ∧
      (section41RootSetD q m α).card = m := by
  obtain ⟨hmul, hn0⟩ := n_mul_sub_one_eq (by omega) hm0 hn
  have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := hm_even; omega
  obtain ⟨h3n, hℓ0, h3ℓ, _, _⟩ :=
    three_dvd_n_props h3 (add_one_dvd_n_of_even (by omega) hm0 hm_even hn) hn0
  obtain ⟨s3, hs3⟩ := h3
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxL hxD
    rw [section41RootSetL_def] at hxL; rw [section41RootSetD_def] at hxD
    rcases Finset.mem_image.mp hxL with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxD with ⟨j, hj, hEq⟩
    have heq_exp := pow_inj_of_isPrimitiveRoot hα (by have := Finset.mem_range.mp hi; omega)
      (pow_lt_n_of_lt_m (by omega) hm2 hmul (Finset.mem_range.mp hj)) hEq.symm
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at heq_exp
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨i, heq_exp.symm⟩; omega
  · rw [section41RootSetL_def, Finset.card_image_of_injOn, Finset.card_range]
    intro i₁ hi₁ i₂ hi₂ hEq
    exact Nat.eq_of_mul_eq_mul_left (by omega) (pow_inj_of_isPrimitiveRoot hα
      (by have := Finset.mem_range.mp hi₁; omega)
      (by have := Finset.mem_range.mp hi₂; omega) hEq)
  · rw [section41RootSetD_def, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ hEq
    exact Nat.pow_right_injective (by omega) (pow_inj_of_isPrimitiveRoot hα
      (pow_lt_n_of_lt_m (by omega) hm2 hmul (Finset.mem_range.mp hj₁))
      (pow_lt_n_of_lt_m (by omega) hm2 hmul (Finset.mem_range.mp hj₂)) hEq)

private lemma section41_genPoly_props {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ} (hq : q = Fintype.card F)
    (hq4 : 4 ≤ q) (h3 : 3 ∣ q + 1) (hm0 : 0 < m) (hm_even : Even m)
    (hn : n = (q ^ m - 1) / (q - 1)) {α : K} (hα : IsPrimitiveRoot α n) :
    section41GenPoly F n m α ∣ X ^ n - 1 ∧
      IsCyclicCode (section41Code F n m α) ∧
      Module.finrank F (section41Code F n m α) = 2 * n / 3 - m ∧
      section41Code F n m α ≠ ⊥ ∧
      HasDisjointRepairGroups (section41Code F n m α) 2 := by
  subst hq
  obtain ⟨hmul, hn0⟩ := n_mul_sub_one_eq (by omega) hm0 hn
  obtain ⟨h3n, hℓ0, h3ℓ, _, _⟩ :=
    three_dvd_n_props h3 (add_one_dvd_n_of_even (by omega) hm0 hm_even hn) hn0
  obtain ⟨hgt_m, _, _⟩ := two_mul_div_three_gt_and_le (by omega) h3 hm0 hm_even hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hmaps := section41_rootSet_mapsTo_pow (by omega) hm0 h3n hn hα
  have hroots_n : ∀ a ∈ section41RootSetL n α ∪ section41RootSetD (Fintype.card F) m α,
      a ^ n = algebraMap F K 1 := by
    intro a ha; rw [map_one]; rcases Finset.mem_union.mp ha with haL | haD
    · rw [section41RootSetL_def] at haL
      rcases Finset.mem_image.mp haL with ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
    · rw [section41RootSetD_def] at haD
      rcases Finset.mem_image.mp haD with ⟨j, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  have hdvd : section41GenPoly F n m α ∣ X ^ n - 1 := by
    rw [section41GenPoly_def, ← C_1]; exact genPolyOfRoots_dvd_X_pow_sub_C hmaps hroots_n
  obtain ⟨hdisj, hcardL, hcardD⟩ := section41_disjoint_and_cards hq4 h3 hm0 hm_even hn hα
  have hdeg : (section41GenPoly F n m α).natDegree = n / 3 + m := by
    rw [section41GenPoly_def, natDegree_genPolyOfRoots hmaps,
      Finset.card_union_of_disjoint hdisj, hcardL, hcardD]
  have hfin : Module.finrank F (section41Code F n m α) = 2 * n / 3 - m := by
    rw [section41Code_def, finrank_cyclicCodeOfGenPoly hdvd, hdeg]; omega
  refine ⟨hdvd, isCyclicCode_cyclicCodeOfGenPoly hdvd, hfin,
    fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega, ?_⟩
  rw [section41Code_def]
  refine hasDisjointRepairGroups_constacyclic_of_roots (ℓ := n / 3) (r := 2) hℓ0
    (by omega) hα (ξ := 1) (μ := 1) (c := 1) (by simp) (by simp)
    (by simpa only [Units.val_one, C_1] using hdvd) fun i hi ↦ ?_
  rw [section41GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hmaps, section41RootSetL_def]
  exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
    ⟨i, Finset.mem_range.mpr hi, by simp [mul_comm]⟩))

private lemma cyclicShiftPerm_pow_apply_val (n : ℕ) [NeZero n] (t : ℕ) (k : Fin n) :
    (((cyclicShiftPerm n) ^ t) k : ℕ) = ((k : ℕ) + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt k.2]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma five_le_hammingMinDist_section41Code {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ}
    (hq : q = Fintype.card F) (hq4 : 4 ≤ q) (hq_even : Even q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hcop : Nat.Coprime m (q - 1))
    (hn : n = (q ^ m - 1) / (q - 1)) {α : K} (hα : IsPrimitiveRoot α n) :
    5 ≤ (section41Code F n m α : Set (Fin n → F)).hammingMinDist := by
  classical
  subst hq
  obtain ⟨hmul, hn0⟩ := n_mul_sub_one_eq (by omega) hm0 hn
  obtain ⟨h3n, hℓ0, h3ℓ, _, _⟩ :=
    three_dvd_n_props h3 (add_one_dvd_n_of_even (by omega) hm0 hm_even hn) hn0
  have hcop_nq := coprime_n_q (by omega) hm0 hn
  obtain ⟨_, hcyc, _, hne, _⟩ := section41_genPoly_props rfl hq4 h3 hm0 hm_even hn hα
  have hmaps := section41_rootSet_mapsTo_pow (by omega) hm0 h3n hn hα
  have : NeZero n := ⟨hn0.ne'⟩
  have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := hm_even; omega
  have hd4 : 4 ≤ (section41Code F n m α : Set (Fin n → F)).hammingMinDist := by
    rw [section41Code_def]
    refine hartmannTzeng_bound_constacyclic_nat (θ := 1) one_ne_zero hα 0 1 (Fintype.card F)
      (Nat.coprime_one_left n) hcop_nq.symm (δ := 3) (γ := 1) (by omega) ?_ hne
    intro i₁ hi₁ i₂ hi₂
    rw [one_mul, section41GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hmaps,
      section41RootSetL_def, section41RootSetD_def]
    interval_cases i₁ <;> interval_cases i₂
    · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr hℓ0, by simp⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨1, Finset.mem_range.mpr (by omega), by simp⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr hm0, by simp⟩))
    · obtain ⟨t, ht⟩ := h3
      refine Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨t % (n / 3), Finset.mem_range.mpr (Nat.mod_lt _ hℓ0), ?_⟩))
      rw [show 0 + 1 * 1 + 1 * Fintype.card F = 3 * t by omega]
      exact (pow_three_mul_mod_eq hn0 hα h3n t).symm
  by_contra! hlt5
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx, y, hy, _, hdist⟩ :=
    (section41Code F n m α : Set (Fin n → F)).exists_hammingDist_eq_hammingMinDist
      ⟨0, Submodule.zero_mem _, w₀, hw₀_mem, hw₀_ne.symm⟩
  rw [← hdist, hammingDist_eq_hammingNorm_sub] at hd4 hlt5
  let w : Fin n → F := x - y
  have hw_wt : (wordSupport w).card = 4 := by rw [card_wordSupport]; dsimp only [w]; omega
  let kmin : Fin n := (wordSupport w).min' (Finset.card_pos.mp (by omega))
  let c : Fin n → F := ((cyclicShiftEquiv F n) ^ (n - (kmin : ℕ))) w
  have hc_mem : c ∈ section41Code F n m α := by
    simpa [c, constacyclicShiftEquiv_one] using
      (isConstacyclicCode_one_iff_isCyclicCode.mpr hcyc).isQuasiTwistedCode (n - (kmin : ℕ)) w
        (Submodule.sub_mem _ hx hy)
  have hc_wt : (wordSupport c).card = 4 :=
    (card_wordSupport_cyclicShiftEquiv_pow (n - (kmin : ℕ)) w).trans hw_wt
  have h0_mem : (0 : Fin n) ∈ wordSupport c := by
    have hkmin0 : ((cyclicShiftPerm n) ^ (n - (kmin : ℕ))) kmin = 0 := Fin.ext <| by
      rw [cyclicShiftPerm_pow_apply_val, Nat.add_sub_of_le (le_of_lt kmin.2), Nat.mod_self,
        Fin.val_zero]
    have hshift := constacyclicShiftEquiv_pow_apply_shift (R := F) 1 (n - (kmin : ℕ)) w kmin
    rw [constacyclicShiftEquiv_one, hkmin0] at hshift
    simp only [one_pow, Units.val_one, mul_one] at hshift
    dsimp only [c]; rw [mem_wordSupport, hshift]; exact mem_wordSupport.mp (Finset.min'_mem _ _)
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hS'_eq⟩ :=
    Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem h0_mem, hc_wt])
  have hx1_ne0 : x₁ ≠ 0 := fun h ↦
    Finset.notMem_erase 0 (wordSupport c) (by rw [hS'_eq, ← h]; simp)
  have hx2_ne0 : x₂ ≠ 0 := fun h ↦
    Finset.notMem_erase 0 (wordSupport c) (by rw [hS'_eq, ← h]; simp)
  have hx3_ne0 : x₃ ≠ 0 := fun h ↦
    Finset.notMem_erase 0 (wordSupport c) (by rw [hS'_eq, ← h]; simp)
  have hsupp_c : wordSupport c = {0, x₁, x₂, x₃} := by rw [← Finset.insert_erase h0_mem, hS'_eq]
  let idx : Fin 4 → Fin n := ![0, x₁, x₂, x₃]
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by
      simp [idx, hx1_ne0, hx1_ne0.symm, hx2_ne0, hx2_ne0.symm, hx3_ne0, hx3_ne0.symm,
        hx12, hx12.symm, hx13, hx13.symm, hx23, hx23.symm])
  have hval_ne : ∀ j : Fin 4, c (idx j) ≠ 0 := fun j ↦ by
    rw [← mem_wordSupport, hsupp_c]; fin_cases j <;> simp [idx]
  have hc_eval : ∀ z ∈ section41RootSetL n α ∪ section41RootSetD (Fintype.card F) m α,
      ∑ j : Fin 4, algebraMap F K (c (idx j)) * z ^ (idx j : ℕ) = 0 := by
    intro z hz; rw [section41Code_def] at hc_mem
    obtain ⟨q₀, hq₀⟩ := mem_cyclicCodeOfGenPoly.mp hc_mem
    have hzero : aeval z (codewordToPoly c) = 0 := by
      rw [hq₀, map_mul, section41GenPoly_def,
        (aeval_genPolyOfRoots_eq_zero_iff hmaps z).mpr hz, zero_mul]
    rw [aeval_def, eval₂_eq_sum_range' (algebraMap F K)
      (lt_of_le_of_lt (natDegree_le_of_degree_le (le_of_lt (degree_codewordToPoly_lt c)))
        (Nat.lt_succ_self n)), Finset.sum_range_succ, coeff_codewordToPoly_of_ge c le_rfl,
      map_zero, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range] at hzero
    simp_rw [coeff_codewordToPoly] at hzero
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx)) fun i _ hi ↦ ?_,
      Finset.sum_image fun a _ b _ hab ↦ hidx_inj hab] at hzero
    · exact hzero
    · have hci0 : c i = 0 := by
        by_contra hne_i; have hmem_i := mem_wordSupport.mpr hne_i
        rw [hsupp_c] at hmem_i; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i
        apply hi; rw [Finset.mem_image]
        rcases hmem_i with rfl | rfl | rfl | rfl
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
      rw [hci0, map_zero, zero_mul]
  let ℓ₀ : ℕ := n / 3
  have : CharP F 2 := charP_two_of_even_card F hq_even
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have htwoK : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hℓ₀_odd : Odd ℓ₀ := by
    have hn_odd : Odd n := (Nat.odd_mul.mp (by
      rw [hmul]; obtain ⟨u, hu⟩ := Even.pow_of_ne_zero hq_even hm0.ne'
      by_cases hu0 : u = 0
      · subst hu0; simp at hu
      · exact ⟨u - 1, by omega⟩)).1
    exact (Nat.odd_mul.mp (h3ℓ ▸ hn_odd)).2
  let I : Finset (Fin 4) := Finset.univ.filter (fun j ↦ ℓ₀ ∣ (idx j : ℕ))
  have h0I : (0 : Fin 4) ∈ I := by simp [I, idx]
  have hI_sum : ∑ j ∈ I, c (idx j) = 0 := by
    apply (algebraMap F K).injective; rw [map_zero, map_sum]
    have hL_sum : ∑ i ∈ Finset.range ℓ₀,
        ∑ j : Fin 4, algebraMap F K (c (idx j)) * (α ^ (3 * i)) ^ (idx j : ℕ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hc_eval _ (Finset.mem_union.mpr (.inl
        (by rw [section41RootSetL_def]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
    rw [Finset.sum_comm] at hL_sum
    have hinner : ∀ j : Fin 4,
        ∑ i ∈ Finset.range ℓ₀, algebraMap F K (c (idx j)) * (α ^ (3 * i)) ^ (idx j : ℕ) =
          if j ∈ I then algebraMap F K (c (idx j)) else 0 := fun j ↦ by
      rw [← Finset.mul_sum]; split_ifs with hjI
      · obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hjI).2
        rw [Finset.sum_congr rfl fun i _ ↦ (by
          rw [← pow_mul, hd, show 3 * i * (ℓ₀ * d) = n * (i * d) by rw [h3ℓ]; ring,
            pow_mul, hα.pow_eq_one, one_pow]), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
        obtain ⟨u, hu⟩ := hℓ₀_odd
        rw [hu, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, htwoK, zero_mul, zero_add,
          Nat.cast_one, mul_one]
      · have hnot_dvd : ¬ ℓ₀ ∣ (idx j : ℕ) :=
          fun h ↦ hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        let ζ : K := α ^ (3 * (idx j : ℕ))
        have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
          obtain ⟨k, hk⟩ := hα.dvd_of_pow_eq_one (3 * (idx j : ℕ)) h1
          exact hnot_dvd ⟨k, by dsimp only [ℓ₀]; nlinarith⟩
        have hζ_pow : ζ ^ ℓ₀ = 1 := by
          have hmul_j : 3 * (idx j : ℕ) * ℓ₀ = n * (idx j : ℕ) :=
            calc 3 * (idx j : ℕ) * ℓ₀ = 3 * ℓ₀ * (idx j : ℕ) := by ring
            _ = n * (idx j : ℕ) := by rw [← h3ℓ]
          dsimp only [ζ]; rw [← pow_mul, hmul_j, pow_mul, hα.pow_eq_one, one_pow]
        have hgeom : ∑ i ∈ Finset.range ℓ₀, ζ ^ i = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne1)
          (by rw [zero_mul, geom_sum_mul, hζ_pow, sub_self])
        have hterm : ∀ i, (α ^ (3 * i)) ^ (idx j : ℕ) = ζ ^ i := fun i ↦ by
          dsimp only [ζ]; rw [← pow_mul, ← pow_mul]; congr 1; ring
        simp_rw [hterm]; rw [hgeom, mul_zero]
    simp_rw [hinner, ← Finset.sum_filter] at hL_sum; simpa [I] using hL_sum
  have hI_card_ge2 : 2 ≤ I.card := by
    have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨0, h0I⟩
    by_contra! hlt2
    have heq1 : I = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0I, fun j hj ↦ by
      by_contra hj0
      have := Finset.card_le_card (Finset.insert_subset h0I (Finset.singleton_subset_iff.mpr hj))
      rw [Finset.card_pair (Ne.symm hj0)] at this; omega⟩
    rw [heq1, Finset.sum_singleton] at hI_sum; exact hval_ne 0 hI_sum
  have hI_card_le3 : I.card ≤ 3 := by
    have hsub_img : I.image (fun j ↦ (idx j : ℕ) / ℓ₀) ⊆ {0, 1, 2} := fun q' hq' ↦ by
      rcases Finset.mem_image.mp hq' with ⟨j, _, rfl⟩
      have hlt_n : (idx j : ℕ) < ℓ₀ * 3 := by
        have := (idx j).2; change (idx j : ℕ) < n at this; dsimp only [ℓ₀]; omega
      have hlt3 : (idx j : ℕ) / ℓ₀ < 3 := (Nat.div_lt_iff_lt_mul hℓ0).mpr (by omega)
      interval_cases ((idx j : ℕ) / ℓ₀) <;> simp
    rw [← Finset.card_image_of_injOn (f := fun j : Fin 4 ↦ (idx j : ℕ) / ℓ₀) fun a ha b hb hab ↦ by
      obtain ⟨da, hda⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨db, hdb⟩ := (Finset.mem_filter.mp hb).2; dsimp only at hab
      rw [hda, Nat.mul_div_cancel_left _ hℓ0, hdb, Nat.mul_div_cancel_left _ hℓ0] at hab
      exact hidx_inj (Fin.ext (by rw [hda, hdb, hab]))]
    exact (Finset.card_le_card hsub_img).trans (by decide)
  have hsum_all : ∑ j : Fin 4, c (idx j) = 0 := by
    apply (algebraMap F K).injective; rw [map_zero, map_sum]
    simpa using hc_eval 1 (Finset.mem_union.mpr (.inl (by
      rw [section41RootSetL_def]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hℓ0, by simp⟩)))
  by_cases hI3 : I.card = 3
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
        hI3])
    have hpart := Finset.sum_sdiff (Finset.subset_univ I) (f := fun j : Fin 4 ↦ c (idx j))
    rw [hj₀, Finset.sum_singleton, hI_sum, add_zero, hsum_all] at hpart; exact hval_ne j₀ hpart
  · have hI2 : I.card = 2 := by omega
    obtain ⟨j₁, hj₁_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0I, hI2])
    have hj₁_mem : j₁ ∈ I := Finset.mem_of_mem_erase (hj₁_eq ▸ Finset.mem_singleton_self j₁)
    have hj₁_ne0 : j₁ ≠ 0 := Finset.ne_of_mem_erase (hj₁_eq ▸ Finset.mem_singleton_self j₁)
    have hI_eq : I = {0, j₁} := by rw [← Finset.insert_erase h0I, hj₁_eq]
    obtain ⟨j₂, j₃, hj₂₃, hcompl_eq⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
        hI2])
    have hj₂_notI : j₂ ∉ I :=
      (Finset.mem_sdiff.mp (hcompl_eq ▸ Finset.mem_insert_self j₂ {j₃})).2
    have hc01_0 : c 0 + c (idx j₁) = 0 := by
      have h01 : c (idx 0) + c (idx j₁) = 0 := by
        rwa [hI_eq, Finset.sum_pair hj₁_ne0.symm] at hI_sum
      simpa only [idx, Matrix.cons_val_zero] using h01
    have hc23 : c (idx j₂) + c (idx j₃) = 0 := by
      have hpart := Finset.sum_sdiff (Finset.subset_univ I) (f := fun j : Fin 4 ↦ c (idx j))
      rwa [hcompl_eq, Finset.sum_pair hj₂₃, hI_sum, add_zero, hsum_all] at hpart
    obtain ⟨d₁, hd₁⟩ := (Finset.mem_filter.mp hj₁_mem).2
    have hidx1_ne0 : (idx j₁ : ℕ) ≠ 0 := fun h ↦ hj₁_ne0 (hidx_inj (Fin.ext h))
    have hlt2_ℓ : 2 ≤ ℓ₀ := (two_mul_div_three_gt_and_le (by omega) h3 hm0 hm_even hn).2.1
    have hc3_eq : algebraMap F K (c (idx j₃)) = -algebraMap F K (c (idx j₂)) := by
      rw [← map_neg]; exact congrArg (algebraMap F K) (eq_neg_of_add_eq_zero_right hc23)
    have hpow23 : (α ^ 3) ^ (idx j₂ : ℕ) = (α ^ 3) ^ (idx j₃ : ℕ) := by
      have hev3 := hc_eval (α ^ 3) (Finset.mem_union.mpr (.inl (by
        rw [section41RootSetL_def]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hlt2_ℓ, by simp⟩)))
      have hsplit3 := Finset.sum_sdiff (Finset.subset_univ I)
        (f := fun j : Fin 4 ↦ algebraMap F K (c (idx j)) * (α ^ 3) ^ (idx j : ℕ))
      rw [hcompl_eq, hI_eq, Finset.sum_pair hj₁_ne0.symm, Finset.sum_pair hj₂₃] at hsplit3
      simp only [idx, Matrix.cons_val_zero, Fin.val_zero, pow_zero, mul_one] at hsplit3
      have hpow1 : (α ^ 3) ^ (idx j₁ : ℕ) = 1 := by
        rw [← pow_mul, hd₁, show 3 * (ℓ₀ * d₁) = n * d₁ by rw [h3ℓ]; ring,
          pow_mul, hα.pow_eq_one, one_pow]
      have hc01' : algebraMap F K (c 0) + algebraMap F K (c (idx j₁)) = 0 := by
        rw [← map_add, hc01_0, map_zero]
      rw [← hsplit3, hpow1, mul_one, hc3_eq] at hev3
      have hfac : algebraMap F K (c (idx j₂)) *
          ((α ^ 3) ^ (idx j₂ : ℕ) - (α ^ 3) ^ (idx j₃ : ℕ)) = 0 := by
        linear_combination hev3 - hc01'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        ((map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (hval_ne j₂)))
    have hprim3 : IsPrimitiveRoot (α ^ 3) ℓ₀ :=
      isPrimitiveRoot_pow_of_mul (by rw [h3ℓ, mul_comm] at hα; exact hα) (by omega)
    have hmod23 : (idx j₂ : ℕ) % ℓ₀ = (idx j₃ : ℕ) % ℓ₀ := by
      refine pow_inj_of_isPrimitiveRoot hprim3 (Nat.mod_lt _ hℓ0) (Nat.mod_lt _ hℓ0) ?_
      have hrem : ∀ k : ℕ, (α ^ 3) ^ (k % ℓ₀) = (α ^ 3) ^ k := fun k ↦ by
        conv_rhs => rw [← Nat.div_add_mod k ℓ₀, pow_add, pow_mul, hprim3.pow_eq_one, one_pow,
          one_mul]
      rw [hrem, hrem, hpow23]
    have hev1 := hc_eval α (Finset.mem_union.mpr (.inr (by
      rw [section41RootSetD_def]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm0, by simp⟩)))
    have hsplit1 := Finset.sum_sdiff (Finset.subset_univ I)
      (f := fun j : Fin 4 ↦ algebraMap F K (c (idx j)) * α ^ (idx j : ℕ))
    rw [hcompl_eq, hI_eq, Finset.sum_pair hj₁_ne0.symm, Finset.sum_pair hj₂₃] at hsplit1
    simp only [idx, Matrix.cons_val_zero, Fin.val_zero, pow_zero, mul_one] at hsplit1
    have hc1_eq : algebraMap F K (c (idx j₁)) = -algebraMap F K (c 0) := by
      rw [← map_neg]; exact congrArg (algebraMap F K) (eq_neg_of_add_eq_zero_right hc01_0)
    rw [← hsplit1, hc1_eq, hc3_eq] at hev1
    have hα0 : α ≠ 0 := hα.ne_zero hn0.ne'
    let uα : Kˣ := Units.mk0 α hα0
    have huα_n : uα ^ n = 1 := Units.ext hα.pow_eq_one
    have hq1_pow : ∀ d : ℤ, (ℓ₀ : ℤ) ∣ d → uα ^ ((Fintype.card F : ℤ) * d) = uα ^ (-d) := by
      intro d ⟨r, hr⟩; obtain ⟨s3, hs3⟩ := h3
      have hmul_z : ((Fintype.card F + 1 : ℕ) : ℤ) * d = (n : ℤ) * ((s3 : ℤ) * r) := by
        have : (n : ℤ) = 3 * (ℓ₀ : ℤ) := by exact_mod_cast h3ℓ
        have : ((Fintype.card F + 1 : ℕ) : ℤ) = 3 * (s3 : ℤ) := by exact_mod_cast hs3
        rw [‹((Fintype.card F + 1 : ℕ) : ℤ) = _›, hr, ‹(n : ℤ) = _›]; ring
      have hpow_one : uα ^ (((Fintype.card F + 1 : ℕ) : ℤ) * d) = 1 := by
        rw [hmul_z, zpow_mul, zpow_natCast, huα_n, one_zpow]
      rw [show ((Fintype.card F + 1 : ℕ) : ℤ) * d = (Fintype.card F : ℤ) * d + d by
        push_cast; ring, zpow_add] at hpow_one
      exact (mul_eq_one_iff_eq_inv.mp hpow_one).trans (zpow_neg uα d).symm
    have hd1_z : (ℓ₀ : ℤ) ∣ (idx j₁ : ℤ) := Int.ofNat_dvd.mpr ⟨d₁, hd₁⟩
    have hd23_z : (ℓ₀ : ℤ) ∣ (idx j₃ : ℤ) - (idx j₂ : ℤ) := by
      have hdm2 := Nat.div_add_mod (idx j₂ : ℕ) ℓ₀; have hdm3 := Nat.div_add_mod (idx j₃ : ℕ) ℓ₀
      refine ⟨((idx j₃ : ℕ) / ℓ₀ : ℤ) - ((idx j₂ : ℕ) / ℓ₀ : ℤ), ?_⟩
      zify at hdm2 hdm3 hmod23; linarith
    have hz1_ne : (1 : K) - α ^ (idx j₁ : ℕ) ≠ 0 := sub_ne_zero.mpr fun h1 ↦
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hidx1_ne0) (hα.dvd_of_pow_eq_one _ h1.symm))
        (not_le_of_gt (idx j₁).2)
    have hz2_ne : α ^ (idx j₂ : ℕ) - α ^ (idx j₃ : ℕ) ≠ 0 := sub_ne_zero.mpr fun h23 ↦
      hj₂₃ (hidx_inj (Fin.ext (pow_inj_of_isPrimitiveRoot hα (idx j₂).2 (idx j₃).2 h23)))
    dsimp only [idx] at hev1
    have hratio : (α ^ (idx j₂ : ℕ) - α ^ (idx j₃ : ℕ)) / ((1 : K) - α ^ (idx j₁ : ℕ)) =
        algebraMap F K (-c 0 / c (idx j₂)) := by
      rw [map_div₀, map_neg, div_eq_div_iff hz1_ne
        ((map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (hval_ne j₂))]
      dsimp only [idx]
      linear_combination -hev1 + (α ^ (idx j₂ : ℕ) * algebraMap F K (c (idx j₂)) -
        α ^ (idx j₃ : ℕ) * algebraMap F K (c (idx j₂)) -
        α ^ (idx j₁ : ℕ) * algebraMap F K (c 0) + algebraMap F K (c 0)) * htwoK
    have hratio_pow : ((α ^ (idx j₂ : ℕ) - α ^ (idx j₃ : ℕ)) / ((1 : K) - α ^ (idx j₁ : ℕ))) ^
        Fintype.card F =
        (α ^ (idx j₂ : ℕ) - α ^ (idx j₃ : ℕ)) / ((1 : K) - α ^ (idx j₁ : ℕ)) := by
      rw [hratio, ← map_pow, FiniteField.pow_card]
    rw [div_pow, pow_card_sub, pow_card_sub, one_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hratio_pow
    have hnum_q : α ^ ((idx j₂ : ℕ) * Fintype.card F) - α ^ ((idx j₃ : ℕ) * Fintype.card F) =
        ((uα ^ ((Fintype.card F : ℤ) * (idx j₂ : ℤ) - (idx j₃ : ℤ)) : Kˣ) : K) *
          (α ^ (idx j₃ : ℕ) - α ^ (idx j₂ : ℕ)) := by
      have h1 : α ^ ((idx j₂ : ℕ) * Fintype.card F) =
          ((uα ^ ((Fintype.card F : ℤ) * (idx j₂ : ℤ)) : Kˣ) : K) := by
        change ((uα ^ ((idx j₂ : ℕ) * Fintype.card F) : Kˣ) : K) = _
        rw [← zpow_natCast]; congr 2; push_cast; ring
      have h2 : α ^ ((idx j₃ : ℕ) * Fintype.card F) =
          ((uα ^ ((Fintype.card F : ℤ) * (idx j₂ : ℤ)) *
            uα ^ ((Fintype.card F : ℤ) * ((idx j₃ : ℤ) - (idx j₂ : ℤ))) : Kˣ) : K) := by
        change ((uα ^ ((idx j₃ : ℕ) * Fintype.card F) : Kˣ) : K) = _
        rw [← zpow_add, ← zpow_natCast]; congr 2; push_cast; ring
      rw [h1, h2, hq1_pow _ hd23_z, show -((idx j₃ : ℤ) - (idx j₂ : ℤ)) =
        (idx j₂ : ℤ) - (idx j₃ : ℤ) by ring, Units.val_mul, zpow_sub, Units.val_mul,
        Units.val_inv_eq_inv_val, zpow_natCast, zpow_natCast]
      simp only [uα, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [zpow_sub₀ hα0, zpow_natCast, mul_sub, div_mul_cancel₀ _ (pow_ne_zero _ hα0),
        div_eq_mul_inv]; ring
    have hden_q : (1 : K) - α ^ ((idx j₁ : ℕ) * Fintype.card F) =
        ((uα ^ (-(idx j₁ : ℤ)) : Kˣ) : K) * (α ^ (idx j₁ : ℕ) - 1) := by
      have h1 : α ^ ((idx j₁ : ℕ) * Fintype.card F) =
          ((uα ^ ((Fintype.card F : ℤ) * (idx j₁ : ℤ)) : Kˣ) : K) := by
        change ((uα ^ ((idx j₁ : ℕ) * Fintype.card F) : Kˣ) : K) = _
        rw [← zpow_natCast]; congr 2; push_cast; ring
      rw [h1, hq1_pow _ hd1_z, zpow_neg, Units.val_inv_eq_inv_val, zpow_natCast]
      change 1 - (α ^ (idx j₁ : ℕ))⁻¹ = (α ^ (idx j₁ : ℕ))⁻¹ * (α ^ (idx j₁ : ℕ) - 1)
      rw [mul_sub, inv_mul_cancel₀ (pow_ne_zero _ hα0), mul_one]
    rw [hnum_q, hden_q, div_eq_div_iff
      (mul_ne_zero (Units.ne_zero _) (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hz1_ne))))
      hz1_ne] at hratio_pow
    have hprod_ne : (α ^ (idx j₂ : ℕ) - α ^ (idx j₃ : ℕ)) * (α ^ (idx j₁ : ℕ) - 1) ≠ 0 :=
      mul_ne_zero hz2_ne (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hz1_ne)))
    have heq_unit :
        ((uα ^ ((Fintype.card F : ℤ) * (idx j₂ : ℤ) - (idx j₃ : ℤ)) : Kˣ) : K) =
          ((uα ^ (-(idx j₁ : ℤ)) : Kˣ) : K) := by
      apply mul_right_cancel₀ hprod_ne
      have hsign : (α ^ (idx j₃ : ℕ) - α ^ (idx j₂ : ℕ)) * ((1 : K) - α ^ (idx j₁ : ℕ)) =
          (α ^ (idx j₂ : ℕ) - α ^ (idx j₃ : ℕ)) * (α ^ (idx j₁ : ℕ) - 1) := by ring
      linear_combination hratio_pow +
        ((uα ^ ((Fintype.card F : ℤ) * (idx j₂ : ℤ) - (idx j₃ : ℤ)) : Kˣ) : K) * hsign
    have hu_one : uα ^ ((Fintype.card F : ℤ) * (idx j₂ : ℤ) +
        (idx j₁ : ℤ) - (idx j₃ : ℤ)) = 1 := by
      rw [show ((Fintype.card F : ℤ) * (idx j₂ : ℤ) + (idx j₁ : ℤ) - (idx j₃ : ℤ)) =
        ((Fintype.card F : ℤ) * (idx j₂ : ℤ) - (idx j₃ : ℤ)) - (-(idx j₁ : ℤ)) by ring,
        zpow_sub, Units.ext heq_unit, mul_inv_cancel]
    have hdvd_n_z : (n : ℤ) ∣ ((Fintype.card F : ℤ) * (idx j₂ : ℤ) +
        (idx j₁ : ℤ) - (idx j₃ : ℤ)) := by
      have hord : orderOf uα = n := by
        rw [orderOf_eq_iff hn0]
        exact ⟨huα_n, fun m hmn hm_pos hm1 ↦ absurd
          (hα.dvd_of_pow_eq_one m (congrArg Units.val hm1)) (Nat.not_dvd_of_pos_of_lt hm_pos hmn)⟩
      rwa [← orderOf_dvd_iff_zpow_eq_one, hord] at hu_one
    have hdvd_ℓ_z : (ℓ₀ : ℤ) ∣ ((Fintype.card F - 1 : ℕ) : ℤ) * (idx j₂ : ℤ) := by
      have hd_n : (ℓ₀ : ℤ) ∣ (n : ℤ) := ⟨3, by exact_mod_cast h3ℓ.trans (mul_comm 3 ℓ₀)⟩
      have hrem_dvd : (ℓ₀ : ℤ) ∣ (idx j₁ : ℤ) - (idx j₃ : ℤ) + (idx j₂ : ℤ) := by
        have h := Int.dvd_sub hd1_z hd23_z; ring_nf at h ⊢; exact h
      have hsub1 := Int.dvd_sub (dvd_trans hd_n hdvd_n_z) hrem_dvd
      rwa [show (Fintype.card F : ℤ) * (idx j₂ : ℤ) + (idx j₁ : ℤ) - (idx j₃ : ℤ) -
        ((idx j₁ : ℤ) - (idx j₃ : ℤ) + (idx j₂ : ℤ)) =
        ((Fintype.card F - 1 : ℕ) : ℤ) * (idx j₂ : ℤ) by
          zify [show 1 ≤ Fintype.card F by omega]; ring] at hsub1
    have hcop_ℓ : Nat.Coprime ℓ₀ (Fintype.card F - 1) :=
      (coprime_n_sub_one (by omega) hm0 hcop hn).coprime_dvd_left
        ⟨3, h3ℓ.trans (mul_comm 3 ℓ₀)⟩
    exact hj₂_notI (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j₂, hcop_ℓ.dvd_of_dvd_mul_left (by exact_mod_cast hdvd_ℓ_z)⟩)

private lemma hammingMinDist_section41Code_le_five {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ}
    (hq : q = Fintype.card F) (hq4 : 4 ≤ q) (hq_even : Even q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {α : K} (hα : IsPrimitiveRoot α n) :
    ∃ c ∈ section41Code F n m α, c ≠ 0 ∧ hammingNorm c = 5 := by
  classical
  subst hq
  obtain ⟨hmul, hn0⟩ := n_mul_sub_one_eq (by omega) hm0 hn
  have hqn := add_one_dvd_n_of_even (by omega) hm0 hm_even hn
  obtain ⟨h3n, hℓ0, h3ℓ, _, _⟩ := three_dvd_n_props h3 hqn hn0
  obtain ⟨_, hℓ2, hq5⟩ := two_mul_div_three_gt_and_le (by omega) h3 hm0 hm_even hn
  have hmaps := section41_rootSet_mapsTo_pow (by omega) hm0 h3n hn hα
  have : CharP F 2 := charP_two_of_even_card F hq_even
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have htwoF : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have htwoK : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2K : ∀ z : K, 2 * z = 0 := fun z ↦ by rw [htwoK, zero_mul]
  obtain ⟨s, _, hcardF⟩ := FiniteField.card F 2
  have hs_odd : Odd (s : ℕ) := odd_of_three_dvd_two_pow_add_one (hcardF ▸ h3)
  let ℓ₀ : ℕ := n / 3
  let r₀ : ℕ := n / (Fintype.card F + 1)
  have hr₀_mul : r₀ * (Fintype.card F + 1) = n := Nat.div_mul_cancel hqn
  have hr₀_pos : 0 < r₀ := by by_contra! h0; rw [Nat.le_zero.mp h0, zero_mul] at hr₀_mul; omega
  have hr₀_lt : r₀ < ℓ₀ := by
    have : ℓ₀ * 3 = n := by change (n / 3) * 3 = n; linarith [h3ℓ]
    have : r₀ * 3 < ℓ₀ * 3 := by
      nlinarith [Nat.mul_lt_mul_of_pos_left (show 3 < Fintype.card F + 1 by omega) hr₀_pos]
    omega
  let ω : K := α ^ ℓ₀
  let β : K := α ^ r₀
  obtain ⟨hω3, hω_ne1, hω_quad⟩ := primitive_cube_root_props hα h3ℓ hℓ0
  have hβ_pow : β ^ (Fintype.card F + 1) = 1 := by
    dsimp only [β]; rw [← pow_mul, hr₀_mul, hα.pow_eq_one]
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hβ_pow; exact zero_ne_one hβ_pow
  have hβ_ne1 : β ≠ 1 := fun h1 ↦ absurd
    (Nat.le_of_dvd hr₀_pos (hα.dvd_of_pow_eq_one _ h1)) (not_le_of_gt (by omega))
  have hβ_not_F : β ∉ (algebraMap F K).range := by
    rw [mem_range_algebraMap_iff_pow_card_eq_self]; intro hβq
    have h1 : β ^ (Fintype.card F + 1) = β ^ Fintype.card F * β := pow_succ β _
    rw [hβ_pow, hβq, ← sq] at h1
    have hsq0 : (β - 1) ^ 2 = 0 := by
      rw [show (β - 1) ^ 2 = (β ^ 2 - 1) + 2 * (1 - β) by ring, ← h1, sub_self, zero_add, h2K]
    exact hβ_ne1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0))
  have hβ_q2 : (β ^ Fintype.card F) ^ Fintype.card F = β := by
    have h1 : β ^ Fintype.card F * β = 1 := by rw [← pow_succ, hβ_pow]
    have h2 : (β ^ Fintype.card F) ^ Fintype.card F * β ^ Fintype.card F = 1 := by
      rw [← mul_pow, h1, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ hβ0) (h2.trans (h1.symm.trans (mul_comm _ _)))
  have ha_mem : β + β ^ Fintype.card F ∈ (algebraMap F K).range := by
    rw [mem_range_algebraMap_iff_pow_card_eq_self, ← pow_one (Fintype.card F),
      pow_card_pow_add, pow_one, hβ_q2, add_comm]
  let a : F := descendToBase F (β + β ^ Fintype.card F)
  have ha_spec : algebraMap F K a = β + β ^ Fintype.card F := algebraMap_descendToBase ha_mem
  have ha_ne0 : a ≠ 0 := fun ha0 ↦ by
    rw [ha0, map_zero] at ha_spec
    exact hβ_not_F ((mem_range_algebraMap_iff_pow_card_eq_self β).mpr (by
      rw [show β ^ Fintype.card F = (β + β ^ Fintype.card F) + β - 2 * β by ring, ← ha_spec,
        zero_add, h2K, sub_zero]))
  let aK : K := algebraMap F K a
  have haK_ne0 : aK ≠ 0 := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr ha_ne0
  have hβ_eq : β ^ 2 + aK * β + 1 = 0 := by
    rw [show β ^ 2 + aK * β + 1 = (β ^ (Fintype.card F + 1) + 1) + 2 * β ^ 2 by
      dsimp only [aK]; rw [ha_spec, add_mul, ← sq, ← pow_succ]; ring, hβ_pow, h2K, add_zero]
    exact CharTwo.add_self_eq_zero 1
  have htr_inv : ExpChar.frobeniusTrace F 2 s (1 / a ^ 2) = 1 := by
    apply (algebraMap F K).injective; rw [map_one]
    have hcomm : algebraMap F K (ExpChar.frobeniusTrace F 2 s (1 / a ^ 2)) =
        ExpChar.frobeniusTrace K 2 s (algebraMap F K (1 / a ^ 2)) := by
      rw [ExpChar.frobeniusTrace_apply, ExpChar.frobeniusTrace_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_pow _ _ _
    have hval : algebraMap F K (1 / a ^ 2) = ExpChar.artinSchreierHom K 2 (β / aK) := by
      rw [ExpChar.artinSchreierHom_apply, map_div₀, map_one, map_pow, div_pow,
        sub_eq_add_neg, CharTwo.neg_eq, div_add_div _ _ (pow_ne_zero 2 haK_ne0) haK_ne0,
        div_eq_div_iff (pow_ne_zero 2 haK_ne0) (mul_ne_zero (pow_ne_zero 2 haK_ne0) haK_ne0)]
      linear_combination -(aK ^ 3) * hβ_eq + (aK ^ 3) * htwoK
    have huq : (β / aK) ^ Fintype.card F = 1 - β / aK := by
      rw [div_pow, show aK ^ Fintype.card F = aK from by
        dsimp only [aK]; rw [← map_pow, FiniteField.pow_card],
        one_sub_div haK_ne0, show aK - β = β ^ Fintype.card F by
          dsimp only [aK]; rw [ha_spec]; ring]
    rw [hcomm, hval, ExpChar.frobeniusTrace_artinSchreierHom, ExpChar.iterateArtinSchreierHom_apply,
      show 2 ^ (s : ℕ) = Fintype.card F from hcardF.symm, huq]
    linear_combination -(β / aK) * htwoK
  have htr_sum : ExpChar.frobeniusTrace F 2 s (1 + 1 / a ^ 2) = 0 := by
    rw [map_add, frobeniusTrace_one_eq_natCast, htr_inv]
    obtain ⟨u, hu⟩ := hs_odd
    rw [hu, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, htwoF, zero_mul, zero_add, Nat.cast_one]
    exact CharTwo.add_self_eq_zero 1
  obtain ⟨w, hw⟩ :=
    (ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero 2 hcardF (1 + 1 / a ^ 2)).mpr
      htr_sum
  rw [ExpChar.artinSchreierHom_apply] at hw
  let c₀ : F := a * w
  have hc₀_eq : c₀ ^ 2 + a * c₀ + a ^ 2 + 1 = 0 := by
    have h0 : a ^ 2 * (w ^ 2 - w - (1 + 1 / a ^ 2)) = 0 := by linear_combination a ^ 2 * hw
    dsimp only [c₀]
    linear_combination h0 + (a ^ 2 * w + a ^ 2 + 1) * htwoF +
      mul_one_div_cancel (pow_ne_zero 2 ha_ne0)
  have ha2_ne1 : a ^ 2 ≠ 1 := by
    intro ha2_1
    have hβ_cube : β ^ 3 = aK ^ 3 := by
      have hβ_q2' : β ^ 2 + aK * β + aK ^ 2 = 0 := by
        dsimp only [aK]; rw [← map_pow, ha2_1, map_one]; exact hβ_eq
      linear_combination (β - aK) * hβ_q2'
    have hβ_ord : α ^ (r₀ * (3 * (Fintype.card F - 1))) = 1 := by
      rw [pow_mul, pow_mul, hβ_cube, ← pow_mul, mul_comm 3, pow_mul]
      dsimp only [aK]
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha_ne0, map_one, one_pow]
    have hdvd_3q1 : Fintype.card F + 1 ∣ 3 * (Fintype.card F - 1) :=
      Nat.dvd_of_mul_dvd_mul_left hr₀_pos
        (hr₀_mul ▸ hα.dvd_of_pow_eq_one (r₀ * (3 * (Fintype.card F - 1))) hβ_ord)
    have hdvd_6 : Fintype.card F + 1 ∣ 6 := by
      have h1 := Nat.dvd_sub (dvd_mul_left (Fintype.card F + 1) 3) hdvd_3q1
      rwa [show 3 * (Fintype.card F + 1) - 3 * (Fintype.card F - 1) = 6 by omega] at h1
    have hle6 := Nat.le_of_dvd (by omega) hdvd_6; obtain ⟨u, hu⟩ := hq_even; omega
  have hc₀_ne_a : c₀ ≠ a := fun hca ↦ ha2_ne1 <| by
    rw [hca, ← sq] at hc₀_eq
    linear_combination hc₀_eq - (a ^ 2 + 1) * htwoF
  have hc₀_ne0 : c₀ ≠ 0 := fun hc0 ↦ ha2_ne1 <| by
    rw [hc0, zero_pow two_ne_zero, mul_zero, zero_add, zero_add] at hc₀_eq
    linear_combination hc₀_eq - htwoF
  let c₀K : K := algebraMap F K c₀
  have hc₀K_eq : c₀K ^ 2 + aK * c₀K + aK ^ 2 + 1 = 0 := by
    have := congrArg (algebraMap F K) hc₀_eq; simpa [c₀K, aK] using this
  have hcube : (β + c₀K) ^ 3 = aK ^ 3 := by
    linear_combination (β + c₀K + aK) * (hβ_eq + hc₀K_eq) +
      ((c₀K - aK) * β ^ 2 + (c₀K ^ 2 - aK ^ 2 - aK * c₀K - 1) * β -
        aK * c₀K ^ 2 - aK ^ 2 * c₀K - aK - c₀K - aK ^ 3) * htwoK
  have hβc₀_ne0 : β + c₀K ≠ 0 := fun h0 ↦ hβ_not_F
    ⟨-c₀, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  let η : K := aK / (β + c₀K)
  have hη3 : η ^ 3 = 1 := by
    dsimp only [η]; rw [div_pow, hcube, div_self (pow_ne_zero 3 haK_ne0)]
  have hη_ne1 : η ≠ 1 := fun h1 ↦ hβ_not_F ⟨a - c₀, by
    have hmul_η := (div_eq_one_iff_eq hβc₀_ne0).mp h1
    rw [map_sub]; change aK - c₀K = β; linear_combination hmul_η⟩
  have hη_cases : η = ω ∨ η = ω ^ 2 := by
    have hfac : (η - 1) * (η - ω) * (η - ω ^ 2) = 0 := by
      linear_combination hη3 - η * (η - 1) * hω_quad + (η - 1) * hω3
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · exact .inl (sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hη_ne1)))
    · exact .inr (sub_eq_zero.mp h3')
  have hca_ne0 : c₀ + a ≠ 0 := fun h0 ↦ hc₀_ne_a <| by linear_combination h0 - a * htwoF
  have build_cw : ∀ (b₁ b₂ : F) (k₅ : ℕ),
      b₁ ≠ 0 → b₂ ≠ 0 → c₀ + b₁ + b₂ = 0 → (k₅ = r₀ + 2 * ℓ₀ ∨ k₅ = r₀ + ℓ₀) →
      c₀K + algebraMap F K b₁ * ω + algebraMap F K b₂ * ω ^ 2 + β +
        β * ω ^ (if k₅ = r₀ + 2 * ℓ₀ then 2 else 1) = 0 →
      ∃ c ∈ section41Code F n m α, c ≠ 0 ∧ hammingNorm c = 5 := by
    intro b₁ b₂ k₅ hb₁ hb₂ hb12 hk₅ hroot_α
    let k : Fin 5 → ℕ := ![0, ℓ₀, 2 * ℓ₀, r₀, k₅]
    let coeff : Fin 5 → F := ![c₀, b₁, b₂, 1, 1]
    have hk_lt : ∀ i : Fin 5, k i < n := fun i ↦ by fin_cases i <;> simp [k, ℓ₀, r₀] <;> omega
    have hk_inj : Function.Injective k := fin5_injective_of_ne
      (by change 0 ≠ n / 3; omega) (by change 0 ≠ 2 * (n / 3); omega) (by omega) (by omega)
      (by change n / 3 ≠ 2 * (n / 3); omega) (by change n / 3 ≠ r₀; omega) (by omega)
      (by change 2 * (n / 3) ≠ r₀; omega) (by omega) (by omega)
    obtain ⟨hdeg_lt, hcw_ne0, hcw_wt⟩ :=
      five_monomial_poly_props (a := coeff) hk_inj hk_lt fun i ↦ by
        fin_cases i <;> dsimp only [coeff] <;> first | exact one_ne_zero | assumption
    let poly : F[X] := ∑ i : Fin 5, monomial (k i) (coeff i)
    have haeval_α : aeval α poly = 0 := by
      rw [aeval_five_monomial]
      have hα_2ℓ : α ^ (2 * ℓ₀) = ω ^ 2 := by rw [mul_comm, pow_mul]
      have hα_k5 : α ^ k₅ = β * ω ^ (if k₅ = r₀ + 2 * ℓ₀ then 2 else 1) := by
        rcases hk₅ with h | h
        · rw [h, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, pow_add, hα_2ℓ]
        · have hne : r₀ + ℓ₀ ≠ r₀ + 2 * ℓ₀ := by dsimp only [ℓ₀]; omega
          rw [h, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, pow_add, pow_one]
      simpa only [pow_zero, mul_one, map_one, one_mul, hα_2ℓ, hα_k5] using hroot_α
    have hg_dvd : section41GenPoly F n m α ∣ poly := by
      rw [section41GenPoly_def]
      refine dvd_genPolyOfRoots_of_aeval_zero hmaps fun z hz ↦ ?_
      rcases Finset.mem_union.mp hz with hzL | hzD
      · rw [section41RootSetL_def] at hzL
        rcases Finset.mem_image.mp hzL with ⟨i, -, rfl⟩
        rw [aeval_five_monomial]
        have h1 : (α ^ (3 * i)) ^ ℓ₀ = 1 := by
          rw [← pow_mul, show 3 * i * ℓ₀ = n * i by rw [h3ℓ]; ring, pow_mul, hα.pow_eq_one,
            one_pow]
        have h2 : (α ^ (3 * i)) ^ (2 * ℓ₀) = 1 := by
          rw [← pow_mul, show 3 * i * (2 * ℓ₀) = n * (2 * i) by rw [h3ℓ]; ring, pow_mul,
            hα.pow_eq_one, one_pow]
        have h3_pow : (α ^ (3 * i)) ^ k₅ = (α ^ (3 * i)) ^ r₀ := by
          rcases hk₅ with h | h <;> rw [h, pow_add] <;> simp [h1, h2]
        simp only [pow_zero, mul_one, map_one, one_mul, h1, h2, h3_pow]
        have hb12K : algebraMap F K c₀ + algebraMap F K b₁ + algebraMap F K b₂ = 0 := by
          rw [← map_add, ← map_add, hb12, map_zero]
        linear_combination hb12K + h2K ((α ^ (3 * i)) ^ r₀)
      · rw [section41RootSetD_def] at hzD
        rcases Finset.mem_image.mp hzD with ⟨j, -, rfl⟩
        rw [aeval_pow_card_pow, haeval_α, zero_pow (pow_ne_zero j (by omega))]
    rw [section41Code_def]
    exact ⟨polyToCodeword n poly,
      polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_lt hg_dvd, hcw_ne0, hcw_wt⟩
  have hsum_c0 : c₀ + a + (c₀ + a) = 0 := by linear_combination (c₀ + a) * htwoF
  rcases hη_cases with hηω | hηω2
  · refine build_cw a (c₀ + a) (r₀ + 2 * ℓ₀) ha_ne0 hca_ne0 hsum_c0 (.inl rfl) ?_
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, map_add]
    have hmul_η := (div_eq_iff hβc₀_ne0).mp hηω
    linear_combination hmul_η + (c₀K + aK + β) * hω_quad - aK * htwoK
  · refine build_cw (c₀ + a) a (r₀ + ℓ₀) hca_ne0 ha_ne0
      (by linear_combination hsum_c0) (.inr rfl) ?_
    have hne_case : r₀ + ℓ₀ ≠ r₀ + 2 * ℓ₀ := by dsimp only [ℓ₀]; omega
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne_case, pow_one, map_add]
    have hmul_η := (div_eq_iff hβc₀_ne0).mp hηω2
    linear_combination hmul_η + (c₀K + aK + β) * hω_quad - aK * htwoK

/-- **Theorem 3 (`\label{thm3}`)**: for a finite field `F` of even cardinality $q \ge 4$ with
$3 \mid (q + 1)$, an even positive integer $m$ with $\gcd(m, q - 1) = 1$, an extension field `K`
of `F`, and a primitive $n$-th root of unity $\alpha \in K$ where $n = \frac{q^m - 1}{q - 1}$,
the code `section41Code F n m α` is a $q$-ary cyclic $(n, \frac{2}{3}n - m, 5; 2)$-perfect
LRC. -/
theorem even_q_cyclic_perfectLRC {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ}
    (hq : q = Fintype.card F) (hq4 : 4 ≤ q) (hq_even : Even q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hcop : Nat.Coprime m (q - 1))
    (hn : n = (q ^ m - 1) / (q - 1)) {α : K} (hα : IsPrimitiveRoot α n) :
    IsCyclicCode (section41Code F n m α) ∧
      IsPerfectLRCAt (section41Code F n m α) (2 * n / 3 - m) 5 2 := by
  obtain ⟨hmul, hn0⟩ := n_mul_sub_one_eq (by omega) hm0 hn
  obtain ⟨h3n, _, _, _, _⟩ :=
    three_dvd_n_props h3 (add_one_dvd_n_of_even (by omega) hm0 hm_even hn) hn0
  obtain ⟨hgt_m, _, _⟩ := two_mul_div_three_gt_and_le (by omega) h3 hm0 hm_even hn
  obtain ⟨_, hcyc, hfin, _, hloc⟩ := section41_genPoly_props hq hq4 h3 hm0 hm_even hn hα
  have hdist5 : (section41Code F n m α : Set (Fin n → F)).hammingMinDist = 5 :=
    hammingMinDist_eq_of_le_and_exists
      (five_le_hammingMinDist_section41Code hq hq4 hq_even h3 hm0 hm_even hcop hn hα)
      (hammingMinDist_section41Code_le_five hq hq4 hq_even h3 hm0 hm_even hn hα)
  refine ⟨hcyc, isPerfectLRCAt_dist_five_iff.mpr ⟨hfin, hdist5, by omega, by omega, hloc, ?_⟩⟩
  rw [← hq]; exact hamming_bound_eq_section4 (by omega) hmul h3n (by omega)

/-- Existential extension-field form of Theorem 3 (`\label{thm3}`): over `K = GaloisField 2 (s * m)`
where `Fintype.card F = 2 ^ s`, there exist an `F`-algebra structure on `K` and a primitive `n`-th
root of unity `α : K` producing a $q$-ary cyclic $(n, \frac{2}{3}n - m, 5; 2)$-perfect LRC. -/
theorem even_q_cyclic_perfectLRC_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q s m n : ℕ} (hq : q = Fintype.card F) (hq4 : 4 ≤ q) (hqs : q = 2 ^ s)
    (h3 : 3 ∣ q + 1) (hm0 : 0 < m) (hm_even : Even m) (hcop : Nat.Coprime m (q - 1))
    (hn : n = (q ^ m - 1) / (q - 1)) :
    let _ := Classical.decEq (GaloisField 2 (s * m))
    ∃ (_ : Algebra F (GaloisField 2 (s * m))) (α : GaloisField 2 (s * m)),
      IsPrimitiveRoot α n ∧
        IsCyclicCode (section41Code F n m α) ∧
        IsPerfectLRCAt (section41Code F n m α) (2 * n / 3 - m) 5 2 := by
  classical
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hqs; omega
  have hq_even : Even q := by rw [hqs]; exact Even.pow_of_ne_zero (by decide) hs0.ne'
  have : CharP F 2 := charP_two_of_even_card F (hq ▸ hq_even)
  obtain ⟨instAlg, hcardK⟩ := exists_galoisField_algebra hq hqs hm0
  let _ : Algebra F (GaloisField 2 (s * m)) := instAlg
  let _ : Fintype (GaloisField 2 (s * m)) := Fintype.ofFinite _
  have hcardK' : Fintype.card (GaloisField 2 (s * m)) = q ^ m :=
    (Fintype.card_eq_nat_card).trans hcardK
  obtain ⟨hmul, _⟩ := n_mul_sub_one_eq (by omega) hm0 hn
  obtain ⟨α, hα⟩ := exists_primitiveRoot_of_dvd_card_sub_one (GaloisField 2 (s * m))
    ⟨q - 1, by rw [hcardK', hmul]⟩
  exact ⟨instAlg, α, hα, even_q_cyclic_perfectLRC hq hq4 hq_even h3 hm0 hm_even hcop hn hα⟩

/-! ### Example 4 and Errata Disproofs -/

/-- Literal polynomial product $(x^{195} - 1)(x - \alpha)(x - \alpha^8)(x - \alpha^{64})
(x - \alpha^{256})$ written in Example 4 (with exponent $256$ instead of $8^3 = 512$). -/
noncomputable def example4LiteralPoly {K : Type*} [Field K] (α : K) : K[X] :=
  (X ^ 195 - 1) * (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 256))

/-- Definitional equation for `example4LiteralPoly`. -/
theorem example4LiteralPoly_def {K : Type*} [Field K] (α : K) :
    example4LiteralPoly α =
      (X ^ 195 - 1) * (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 256)) := by
  rfl

/-- Generator polynomial $(x^{195} - 1) \prod_{j=0}^{3} (x - \alpha^{8^j}) \in F[X]$ with the
corrected Frobenius orbit $\{\alpha, \alpha^8, \alpha^{64}, \alpha^{512}\}$, evaluated at an
arbitrary element $\alpha \in K$. -/
noncomputable def example4PrimGenPoly (F K : Type*) [Field F]
    [Field K] [Algebra F K] [DecidableEq K] (α : K) : F[X] :=
  (X ^ 195 - 1) * genPolyOfRoots F {α, α ^ 8, α ^ 64, α ^ 512}

/-- Definitional equation for `example4PrimGenPoly`. -/
theorem example4PrimGenPoly_def (F K : Type*) [Field F]
    [Field K] [Algebra F K] [DecidableEq K] (α : K) :
    example4PrimGenPoly F K α =
      (X ^ 195 - 1) * genPolyOfRoots F {α, α ^ 8, α ^ 64, α ^ 512} := by
  rfl

/-- **Example 4 erratum (exponent $256 \neq 8^3 = 512$)**: for any finite field `F` of cardinality
$8$, any `F`-algebra `K`, and any $\alpha \in K$ that is either a primitive $585$-th root of unity
or a primitive $4095$-th root of unity, the literal polynomial
`example4LiteralPoly α = (X^195 - 1)(X - α)(X - α^8)(X - α^64)(X - α^256)` does not belong to
`F[X]` (because $\alpha^{512} = (\alpha^{64})^8$ is a Frobenius conjugate of the root $\alpha^{64}$
yet is not a root of `example4LiteralPoly α`). Moreover, when `IsPrimitiveRoot α 585`,
`example4LiteralPoly α ≠ (section41GenPoly F 585 4 α).map (algebraMap F K)`. -/
theorem example4_exponent_256_erratum {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [DecidableEq K] (hcardF : Fintype.card F = 8) {α : K}
    (hα : IsPrimitiveRoot α 585 ∨ IsPrimitiveRoot α 4095) :
    example4LiteralPoly α ∉ Set.range (Polynomial.mapRingHom (algebraMap F K)) ∧
      (IsPrimitiveRoot α 585 →
        example4LiteralPoly α ≠ (section41GenPoly F 585 4 α).map (algebraMap F K)) := by
  have hnot_root : eval (α ^ 512) (example4LiteralPoly α) ≠ 0 := by
    rw [example4LiteralPoly_def]
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C]
    have hpow_ne : ∀ e ∈ ({1, 8, 64, 256} : Finset ℕ), α ^ 512 ≠ α ^ e := by
      intro e he hEq
      have he_lt : e < 585 ∧ e ≠ 512 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> omega
      rcases hα with h585 | h4095
      · exact he_lt.2 (pow_inj_of_isPrimitiveRoot h585 (by omega) he_lt.1 hEq).symm
      · exact he_lt.2 (pow_inj_of_isPrimitiveRoot h4095 (by omega) (by omega) hEq).symm
    have h195_ne : (α ^ 512) ^ 195 - 1 ≠ 0 := by
      rw [sub_ne_zero, ← pow_mul]
      intro h1
      rcases hα with h585 | h4095
      · exact absurd (h585.dvd_of_pow_eq_one _ h1) (by decide)
      · exact absurd (h4095.dvd_of_pow_eq_one _ h1) (by decide)
    have hne1 : α ^ 512 - α ≠ 0 := sub_ne_zero.mpr (by simpa using hpow_ne 1 (by simp))
    have hne8 : α ^ 512 - α ^ 8 ≠ 0 := sub_ne_zero.mpr (hpow_ne 8 (by simp))
    have hne64 : α ^ 512 - α ^ 64 ≠ 0 := sub_ne_zero.mpr (hpow_ne 64 (by simp))
    have hne256 : α ^ 512 - α ^ 256 ≠ 0 := sub_ne_zero.mpr (hpow_ne 256 (by simp))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h195_ne hne1) hne8) hne64) hne256
  have hnot_range : example4LiteralPoly α ∉ Set.range (Polynomial.mapRingHom (algebraMap F K)) := by
    rintro ⟨p, hp⟩
    have h64 : eval (α ^ 64) (example4LiteralPoly α) = 0 := by
      rw [example4LiteralPoly_def]; simp
    have h512 : eval (α ^ 512) (example4LiteralPoly α) = 0 := by
      have hp_eq : p.map (algebraMap F K) = example4LiteralPoly α := hp
      rw [← hp_eq, eval_map, ← aeval_def, show α ^ 512 = (α ^ 64) ^ Fintype.card F by
        rw [hcardF, ← pow_mul], show (α ^ 64) ^ Fintype.card F = (α ^ 64) ^ (Fintype.card F ^ 1)
          by rw [pow_one], aeval_pow_card_pow, pow_one]
      have h64' : aeval (α ^ 64) p = 0 := by
        rw [aeval_def, ← eval_map, hp_eq]; exact h64
      rw [h64', zero_pow (by omega)]
    exact hnot_root h512
  exact ⟨hnot_range, fun _ heq ↦ hnot_range ⟨section41GenPoly F 585 4 α, heq.symm⟩⟩

/-- **Example 4 erratum (primitive element vs. primitive $585$-th root of unity)**: for any finite
field `F` of cardinality $8$, any `F`-algebra `K`, and any primitive element $\alpha \in K$ of
$\mathbb{F}_{8^4}$ (`IsPrimitiveRoot α 4095`), even with the corrected Frobenius orbit
$\{\alpha, \alpha^8, \alpha^{64}, \alpha^{512}\}$, the polynomial `example4PrimGenPoly F K α`
(1) expands over `K` as $(X^{195}-1)(X-\alpha)(X-\alpha^8)(X-\alpha^{64})(X-\alpha^{512})$,
(2) does NOT divide $X^{585} - 1$ in `F[X]`,
(3) generates the same ideal in `F[X] / (X^585 - 1)` as $X^{195} - 1$, and
(4) the cyclic code `cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X])` has dimension $390 \neq 386$
    and minimum Hamming distance $2 \neq 5$. -/
theorem example4_primitiveElement_erratum {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] (hcardF : Fintype.card F = 8) {α : K}
    (hα : IsPrimitiveRoot α 4095) :
    let I : Ideal F[X] := Ideal.span ({X ^ 585 - 1} : Set F[X])
    (example4PrimGenPoly F K α).map (algebraMap F K) =
        (X ^ 195 - 1) * (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 512)) ∧
      ¬ (example4PrimGenPoly F K α ∣ X ^ 585 - 1) ∧
      Ideal.span ({Ideal.Quotient.mk I (example4PrimGenPoly F K α)} : Set (F[X] ⧸ I)) =
        Ideal.span ({Ideal.Quotient.mk I (X ^ 195 - 1)} : Set (F[X] ⧸ I)) ∧
      Module.finrank F (cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X])) = 390 ∧
      (cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X]) : Set (Fin 585 → F)).hammingMinDist = 2 := by
  let I : Ideal F[X] := Ideal.span ({X ^ 585 - 1} : Set F[X])
  let S : Finset K := {α, α ^ 8, α ^ 64, α ^ 512}
  have hmaps : ∀ z ∈ S, z ^ Fintype.card F ∈ S := by
    intro z hz; rw [hcardF]; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl (by rw [← pow_mul])))
    · exact .inr (.inr (.inr (by rw [← pow_mul])))
    · left
      rw [← pow_mul, show 512 * 8 = 4095 + 1 by decide, pow_add, hα.pow_eq_one, one_mul, pow_one]
  have hne : ∀ e₁ e₂ : ℕ, e₁ < 4095 → e₂ < 4095 → e₁ ≠ e₂ → α ^ e₁ ≠ α ^ e₂ :=
    fun e₁ e₂ h1 h2 hne hEq ↦ hne (pow_inj_of_isPrimitiveRoot hα h1 h2 hEq)
  have hprodS : ∏ a ∈ S, (X - C a) =
      (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 512)) := by
    have h1 : α ∉ ({α ^ 8, α ^ 64, α ^ 512} : Finset K) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simpa using hne 1 8 (by decide) (by decide) (by decide),
        by simpa using hne 1 64 (by decide) (by decide) (by decide),
        by simpa using hne 1 512 (by decide) (by decide) (by decide)⟩
    have h2 : α ^ 8 ∉ ({α ^ 64, α ^ 512} : Finset K) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne 8 64 (by decide) (by decide) (by decide),
        hne 8 512 (by decide) (by decide) (by decide)⟩
    have h3 : α ^ 64 ∉ ({α ^ 512} : Finset K) := by
      simp only [Finset.mem_singleton]; exact hne 64 512 (by decide) (by decide) (by decide)
    dsimp only [S]
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton]; ring
  have hmap_eq : (example4PrimGenPoly F K α).map (algebraMap F K) =
      (X ^ 195 - 1) * (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 512)) := by
    rw [example4PrimGenPoly_def, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_genPolyOfRoots_of_mapsTo_pow hmaps, hprodS]; ring
  have hα585_ne : α ^ 585 ≠ 1 := fun h1 ↦ absurd (hα.dvd_of_pow_eq_one 585 h1) (by decide)
  have hnot_dvd : ¬ (example4PrimGenPoly F K α ∣ X ^ 585 - 1) := by
    rintro ⟨q₀, hq₀⟩
    have h0 : aeval α (X ^ 585 - 1 : F[X]) = 0 := by
      rw [hq₀, map_mul, aeval_def, ← eval_map, hmap_eq]; simp
    simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h0; exact hα585_ne h0
  have hcop : IsCoprime (genPolyOfRoots F S) (X ^ 585 - 1 : F[X]) := by
    let h := genPolyOfRoots F S
    let d := EuclideanDomain.gcd h (X ^ 585 - 1 : F[X])
    have hd_h : d ∣ h := EuclideanDomain.gcd_dvd_left h _
    have hd_x : d ∣ X ^ 585 - 1 := EuclideanDomain.gcd_dvd_right h _
    have hd_ne0 : d ≠ 0 := fun hd0 ↦
      (monic_genPolyOfRoots hmaps).ne_zero (zero_dvd_iff.mp (hd0 ▸ hd_h))
    have hd_deg : d.natDegree = 0 := by
      by_contra hpos
      have hdK_dvd : d.map (algebraMap F K) ∣ ∏ a ∈ S, (X - C a) := by
        rw [← map_genPolyOfRoots_of_mapsTo_pow hmaps]
        exact Polynomial.map_dvd (algebraMap F K) hd_h
      have hdK_splits : (d.map (algebraMap F K)).Splits :=
        Splits.of_dvd (Splits.prod fun a _ ↦ Splits.X_sub_C a)
          (Finset.prod_ne_zero_iff.mpr fun a _ ↦ X_sub_C_ne_zero a) hdK_dvd
      have hdK_deg : (d.map (algebraMap F K)).natDegree ≠ 0 := by
        rwa [natDegree_map_eq_of_injective (algebraMap F K).injective]
      obtain ⟨r, hr⟩ := hdK_splits.exists_eval_eq_zero
        (by rw [degree_eq_natDegree (Polynomial.map_ne_zero hd_ne0)]; exact_mod_cast hdK_deg)
      have hrS : r ∈ S := by
        obtain ⟨q₀, hq₀⟩ := hdK_dvd
        have h0 : eval r (∏ a ∈ S, (X - C a)) = 0 := by rw [hq₀, eval_mul, hr, zero_mul]
        rw [eval_prod, Finset.prod_eq_zero_iff] at h0
        obtain ⟨a, ha, ha0⟩ := h0; simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at ha0
        rwa [ha0]
      have hr585 : r ^ 585 = 1 := by
        obtain ⟨q₀, hq₀⟩ := Polynomial.map_dvd (algebraMap F K) hd_x
        have h0 : eval r ((X ^ 585 - 1 : F[X]).map (algebraMap F K)) = 0 := by
          rw [hq₀, eval_mul, hr, zero_mul]
        simpa [sub_eq_zero] using h0
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
      rcases hrS with rfl | rfl | rfl | rfl
      · exact hα585_ne hr585
      · rw [← pow_mul] at hr585; exact absurd (hα.dvd_of_pow_eq_one _ hr585) (by decide)
      · rw [← pow_mul] at hr585; exact absurd (hα.dvd_of_pow_eq_one _ hr585) (by decide)
      · rw [← pow_mul] at hr585; exact absurd (hα.dvd_of_pow_eq_one _ hr585) (by decide)
    obtain ⟨u, hu⟩ := isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hd_ne0, hd_deg]; rfl)
    refine ⟨EuclideanDomain.gcdA h (X ^ 585 - 1) * ↑u⁻¹,
      EuclideanDomain.gcdB h (X ^ 585 - 1) * ↑u⁻¹, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab h (X ^ 585 - 1 : F[X])
    have hmul : d * (↑u⁻¹ : F[X]) = 1 := by rw [← hu, Units.mul_inv]
    linear_combination -↑u⁻¹ * hbez + hmul
  have hideal :
      Ideal.span ({Ideal.Quotient.mk I (example4PrimGenPoly F K α)} : Set (F[X] ⧸ I)) =
        Ideal.span ({Ideal.Quotient.mk I (X ^ 195 - 1)} : Set (F[X] ⧸ I)) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨Ideal.Quotient.mk I (genPolyOfRoots F S), by rw [example4PrimGenPoly_def, map_mul]⟩
    · obtain ⟨u, v, huv⟩ := hcop
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk I u, ?_⟩
      have h0 : Ideal.Quotient.mk I (X ^ 585 - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have h1 : Ideal.Quotient.mk I (genPolyOfRoots F S) * Ideal.Quotient.mk I u = 1 := by
        have := congrArg (Ideal.Quotient.mk I) huv
        rw [map_add, map_mul, map_mul, map_one, h0, mul_zero, add_zero] at this; rwa [mul_comm]
      rw [example4PrimGenPoly_def, map_mul, mul_assoc, h1, mul_one]
  have hdvd195 : (X ^ 195 - 1 : F[X]) ∣ X ^ 585 - 1 := ⟨X ^ 390 + X ^ 195 + 1, by ring⟩
  have hfin390 : Module.finrank F (cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X])) = 390 := by
    rw [finrank_cyclicCodeOfGenPoly hdvd195,
      show (X ^ 195 - 1 : F[X]).natDegree = 195 by rw [← C_1, natDegree_X_pow_sub_C]]
  have hdist2 :
      (cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X]) : Set (Fin 585 → F)).hammingMinDist = 2 := by
    have hle2 : ∃ c ∈ cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X]), c ≠ 0 ∧ hammingNorm c = 2 := by
      let p : F[X] := X ^ 195 - 1
      have hp_deg_nat : p.natDegree = 195 := by
        rw [show p = X ^ 195 - C 1 by simp [p]]; exact natDegree_X_pow_sub_C (R := F) (n := 195) 1
      have hp_ne0 : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg_nat; omega
      have hp_deg : p.degree < (585 : WithBot ℕ) := by
        rw [degree_eq_natDegree hp_ne0, hp_deg_nat]; decide
      have hp_supp : p.support = {0, 195} := by
        ext m; simp only [p, mem_support_iff, coeff_sub, coeff_X_pow, coeff_one,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : m = 0
        · subst h0; simp
        · by_cases h195 : m = 195
          · subst h195; simp
          · simp [h0, h195]
      have hwt : hammingNorm (polyToCodeword 585 p) = 2 := by
        rw [hammingNorm_polyToCodeword_eq_card_support (by omega : p.natDegree < 585), hp_supp,
          Finset.card_pair (by decide)]
      refine ⟨polyToCodeword 585 p,
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hp_deg dvd_rfl,
        fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega, hwt⟩
    refine hammingMinDist_eq_of_le_and_exists ?_ hle2
    by_contra! hlt2; obtain ⟨w₀, hw₀_mem, hw₀_ne, _⟩ := hle2
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
      (cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X]) :
        Set (Fin 585 → F)).exists_hammingDist_eq_hammingMinDist
        ⟨0, Submodule.zero_mem _, w₀, hw₀_mem, hw₀_ne.symm⟩
    rw [← hdist, hammingDist_eq_hammingNorm_sub] at hlt2
    let c : Fin 585 → F := x - y
    have hc_wt1 : (wordSupport c).card = 1 := by
      have hpos : 0 < (wordSupport c).card := Finset.card_pos.mpr (by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact sub_ne_zero.mpr hxy (funext fun i ↦ by
          by_contra hi; exact Finset.notMem_empty i (hemp ▸ mem_wordSupport.mpr hi)))
      have hlt2' : hammingNorm c < 2 := hlt2
      rw [card_wordSupport] at *; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc_wt1
    obtain ⟨q₀, hq₀⟩ := mem_cyclicCodeOfGenPoly.mp (Submodule.sub_mem _ hx hy :
      c ∈ cyclicCodeOfGenPoly 585 (X ^ 195 - 1 : F[X]))
    have hev1 : eval 1 (codewordToPoly c) = 0 := by
      rw [hq₀, eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self, zero_mul]
    rw [eval_eq_sum_range' (lt_of_le_of_lt
      (natDegree_le_of_degree_le (le_of_lt (degree_codewordToPoly_lt c))) (Nat.lt_succ_self 585)),
      Finset.sum_range_succ, coeff_codewordToPoly_of_ge c le_rfl, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range] at hev1
    simp only [coeff_codewordToPoly, one_pow, mul_one] at hev1
    have hsum1 : ∑ i : Fin 585, c i = c i₀ := Finset.sum_eq_single i₀ (fun j _ hj ↦ by
      by_contra hcj; exact hj (Finset.mem_singleton.mp (hi₀ ▸ mem_wordSupport.mpr hcj)))
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
    rw [hsum1] at hev1; exact mem_wordSupport.mp (hi₀ ▸ Finset.mem_singleton_self i₀) hev1
  exact ⟨hmap_eq, hnot_dvd, hideal, hfin390, hdist2⟩

/-- **Example 4 (repaired form)**: for $q = 8$ (`F = GaloisField 2 3`), $m = 4$, and
$n = \frac{8^4 - 1}{8 - 1} = 585$, there exist an `F`-algebra structure on `K = GaloisField 2 12`
and a primitive $585$-th root of unity $\alpha \in K$ whose generator polynomial expands over `K`
as $(X^{195} - 1)(X - \alpha)(X - \alpha^8)(X - \alpha^{64})(X - \alpha^{512})$ and whose cyclic
code `section41Code F 585 4 α` is an $8$-ary cyclic $(585, 386, 5; 2)$-perfect LRC. -/
theorem example4_q_eight_m_four :
    let _ := Fintype.ofFinite (GaloisField 2 3)
    let _ := Classical.decEq (GaloisField 2 3)
    let _ := Classical.decEq (GaloisField 2 12)
    ∃ (_ : Algebra (GaloisField 2 3) (GaloisField 2 12)) (α : GaloisField 2 12),
      IsPrimitiveRoot α 585 ∧
        (section41GenPoly (GaloisField 2 3) 585 4 α).map
            (algebraMap (GaloisField 2 3) (GaloisField 2 12)) =
          (X ^ 195 - 1) * (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 512)) ∧
        IsCyclicCode (section41Code (GaloisField 2 3) 585 4 α) ∧
        IsPerfectLRCAt (section41Code (GaloisField 2 3) 585 4 α) 386 5 2 := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hcard8 : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by decide)]; norm_num
  obtain ⟨instAlg, α, hα, hcyc, hperf⟩ :=
    even_q_cyclic_perfectLRC_exists (F := GaloisField 2 3) (q := 8) (s := 3) (m := 4) (n := 585)
      hcard8.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  let _ : Algebra (GaloisField 2 3) (GaloisField 2 12) := instAlg
  have hmaps := section41_rootSet_mapsTo_pow (q := 8) (m := 4) (n := 585)
    (by decide) (by decide) (by decide) (by decide) hα
  obtain ⟨hdisj, _, _⟩ := section41_disjoint_and_cards (q := 8) (m := 4) (n := 585)
    (by decide) (by decide) (by decide) (by decide) (by decide) hα
  have hprodL : ∏ a ∈ section41RootSetL 585 α, (X - C a) = X ^ 195 - 1 := by
    rw [section41RootSetL_def, Finset.prod_image]
    · have h := prod_X_sub_C_mul_pow_primitiveRoot (n := 585) (ℓ := 195) (r := 2)
        (by decide) (by decide) hα 1
      simpa [mul_comm] using h
    · intro i hi j hj hEq
      exact Nat.eq_of_mul_eq_mul_left (by decide) (pow_inj_of_isPrimitiveRoot hα
        (by have := Finset.mem_range.mp hi; omega)
        (by have := Finset.mem_range.mp hj; omega) hEq)
  have hprodD : ∏ a ∈ section41RootSetD 8 4 α, (X - C a) =
      (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 512)) := by
    rw [section41RootSetD_def, Finset.prod_image]
    · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one]; norm_num
    · intro j₁ hj₁ j₂ hj₂ hEq
      exact Nat.pow_right_injective (by decide) (pow_inj_of_isPrimitiveRoot hα
        (pow_lt_n_of_lt_m (q := 8) (m := 4) (n := 585) (by decide) (by decide) (by decide)
          (Finset.mem_range.mp hj₁))
        (pow_lt_n_of_lt_m (q := 8) (m := 4) (n := 585) (by decide) (by decide) (by decide)
          (Finset.mem_range.mp hj₂)) hEq)
  have hfac : (section41GenPoly (GaloisField 2 3) 585 4 α).map
      (algebraMap (GaloisField 2 3) (GaloisField 2 12)) =
      (X ^ 195 - 1) * (X - C α) * (X - C (α ^ 8)) * (X - C (α ^ 64)) * (X - C (α ^ 512)) := by
    rw [section41GenPoly_def, map_genPolyOfRoots_of_mapsTo_pow (by rwa [hcard8]),
      hcard8, Finset.prod_union hdisj, hprodL, hprodD]; ring
  exact ⟨instAlg, α, hα, hfac, hcyc,
    by simpa only [show 2 * 585 / 3 - 4 = 386 by decide] using hperf⟩

end Section41

end Papers.arxiv_2303_06287
