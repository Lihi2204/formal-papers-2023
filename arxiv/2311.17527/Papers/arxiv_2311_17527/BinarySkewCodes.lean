module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Mustapha Najmeddine, Nuh
   Aydin, "On $(n,\sigma)-$equivalence relation between skew constacyclic codes",
   arXiv:2311.17527 (v1), https://arxiv.org/abs/2311.17527. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.17527/README.md.
-/

public import Papers.arxiv_2311_17527.SkewEquivalence

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Skew Constacyclic Codes over $\mathbb{F}_{2^r}$

Classification of $(n, \sigma)$-equivalence classes and monomial equivalences of skew
$(\sigma, \lambda)$-constacyclic codes over $\mathbb{F}_{2^r}$ (`GaloisField 2 r`) with respect to
the Frobenius automorphism $\sigma(a) = a^2$, including Theorem 5 (`\label{Thh.5}`), repaired
Corollary 4 (`\label{Corr4}`), Corollary 5 over $\mathbb{F}_4$, and formal counterexamples to the
overstated uniqueness and odd-length claims in the source.

## Main declarations

* `binaryFrobenius`, `binaryFrobenius_apply`, `orderOf_binaryFrobenius`: the Frobenius automorphism
  `frobeniusEquiv (GaloisField 2 r) 2` on $\mathbb{F}_{2^r}$ and its exact order $r$.
* `gcd_qBracket_binaryFrobenius`: the arithmetic identity
  $\gcd([n]_1, 2^r - 1) = 2^{\gcd(n, r)} - 1$.
* `natCard_quotient_skewNEquivSetoid_galoisField_two`,
  `thm5_equiv_cyclicCode_of_coprime`,
  `thm5_existsUnique_pow_isSkewNEquiv`,
  `thm5_exists_monomialEquivalent_pow`: Theorem 5 (`\label{Thh.5}`) class count, cyclic reduction
  when $\gcd(n, r) = 1$, unique coset exponent $0 \le j < 2^{\gcd(n, r)} - 1$ for
  $\lambda \sim_{n, \sigma} \xi^j$ when $\xi$ generates $(\mathbb{F}_{2^r})^\times$, and the
  resulting monomial equivalence of skew constacyclic codes.
* `not_unique_monomialEquivalent_pow_gf4_fin4`: counterexample over `GaloisField 2 2` at length
  `n = 4` showing that monomial code equivalence to a skew $(\sigma, \xi^j)$-constacyclic code does
  not uniquely determine $j \in \{0, 1, 2\}$ even for proper non-trivial codes of dimension `2`
  (unlike $\lambda \sim_{n, \sigma} \xi^j$).
* `repaired_cor4_equiv_cyclicCode_of_odd_of_coprime`,
  `not_cor4_unrepaired_gf_two_fourteen`: repaired Corollary 4 (`\label{Corr4}`) over
  `GaloisField 2 (2 * k)` under `Odd n` and `Nat.Coprime n k`, paired with a dimension-5
  counterexample at odd length `n = 7` over `GaloisField 2 14` (`k = 7`).
* `cor5_equiv_cyclicCode_of_odd_gf4`: Corollary 5 over `GaloisField 2 2` ($\mathbb{F}_4$) for all
  odd lengths $n$.

## Source correspondence

* `main.tex` (`arXiv:2311.17527v1`, Section 4, `\label{S4}`,
  lines 464–507):
  * Frobenius setup and order (line 466): `binaryFrobenius`, `binaryFrobenius_apply`,
    `orderOf_binaryFrobenius`.
  * Theorem 5 (`\label{Thh.5}`, lines 468–490): `gcd_qBracket_binaryFrobenius`,
    `natCard_quotient_skewNEquivSetoid_galoisField_two`, `thm5_equiv_cyclicCode_of_coprime`,
    `thm5_existsUnique_pow_isSkewNEquiv`, `thm5_exists_monomialEquivalent_pow`,
    `not_unique_monomialEquivalent_pow_gf4_fin4`.
  * Corollary 4 (`\label{Corr4}`, lines 496–502):
    `repaired_cor4_equiv_cyclicCode_of_odd_of_coprime`, `not_cor4_unrepaired_gf_two_fourteen`.
  * Corollary 5 (unlabelled corollary, lines 503–506): `cor5_equiv_cyclicCode_of_odd_gf4`.

## Formalization notes

* **Theorem 5 (`\label{Thh.5}`), Item 2**: the proof establishes a unique $0 \le j \le 2^d - 2$
  such that $\lambda \sim_{n, \sigma} \xi^j$ (which in fact holds for every $d = \gcd(n, r) \ge 1$,
  including $d = 1$ with $j = 0$), whereas the theorem prose phrases uniqueness for monomial
  equivalence of a code $C$ to some skew $(\sigma, \xi^j)$-constacyclic code. Over $\mathbb{F}_4$
  at length $n = 4$, `not_unique_monomialEquivalent_pow_gf4_fin4` exhibits a 2-dimensional skew
  $(\sigma, 1)$-constacyclic code that is monomially equivalent to skew
  $(\sigma, \xi^j)$-constacyclic codes for all $j \in \{0, 1, 2\}$.
* **Corollary 4 (`\label{Corr4}`)**: line 501 writes $\gcd([n]_1, 2k)$ for $\gcd([n]_1, 2^{2k}-1)$
  and assumes $\gcd(n, 2k) = 1$ from $n$ odd alone, omitting $\gcd(n, k) = 1$. Repaired in
  `repaired_cor4_equiv_cyclicCode_of_odd_of_coprime` and disproved without $\gcd(n, k) = 1$ at
  $k = 7$, $n = 7$ in `not_cor4_unrepaired_gf_two_fourteen`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_17527

open TauCeti.OreExtension

/-! ### Frobenius automorphism over `GaloisField 2 r` and exact order -/

section FrobeniusSetup

/-- The Frobenius ring automorphism $\sigma(a) = a^2$ of `GaloisField 2 r`. -/
abbrev binaryFrobenius (r : ℕ) : GaloisField 2 r ≃+* GaloisField 2 r :=
  frobeniusEquiv (GaloisField 2 r) 2

/-- Evaluation of `binaryFrobenius r` as squaring `a ↦ a ^ 2`. -/
theorem binaryFrobenius_apply {r : ℕ} (a : GaloisField 2 r) :
    binaryFrobenius r a = a ^ 2 :=
  frobeniusEquiv_def (R := GaloisField 2 r) (p := 2) a

/-- Prime-power form `binaryFrobenius r a = a ^ (2 ^ 1)`. -/
theorem binaryFrobenius_apply_pow_one {r : ℕ} (a : GaloisField 2 r) :
    binaryFrobenius r a = a ^ (2 ^ 1) := by
  simpa only [pow_one] using binaryFrobenius_apply a

private lemma fintypeCard_galoisField_two {r : ℕ} [Fintype (GaloisField 2 r)] (hr : r ≠ 0) :
    Fintype.card (GaloisField 2 r) = 2 ^ r := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 r hr

/-- The Frobenius automorphism `binaryFrobenius r` on `GaloisField 2 r` (`r ≠ 0`) has exact
multiplicative order `r`. -/
theorem orderOf_binaryFrobenius {r : ℕ} (hr : r ≠ 0) :
    orderOf (binaryFrobenius r) = r := by
  let e : GaloisField 2 r ≃ₐ[ZMod 2] GaloisField 2 r :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 r)
  have he_coe : ∀ a : GaloisField 2 r, e a = binaryFrobenius r a := by
    intro a
    have h1 := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic
      (K := ZMod 2) (L := GaloisField 2 r)) a
    simpa only [ZMod.card, binaryFrobenius_apply] using h1
  have hpow_iff : ∀ k : ℕ, (e ^ k = 1 ↔ binaryFrobenius r ^ k = 1) := by
    intro k
    have hiter : ∀ a : GaloisField 2 r, (e ^ k) a = (binaryFrobenius r ^ k) a := by
      intro a
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, RingAut.mul_apply, ih, he_coe]
    constructor
    · intro hk
      ext a
      simpa only [RingAut.one_apply, AlgEquiv.one_apply, hiter a] using congrArg (fun f ↦ f a) hk
    · intro hk
      ext a
      simpa only [RingAut.one_apply, AlgEquiv.one_apply, ← hiter a] using congrArg (fun f ↦ f a) hk
  have hord_eq : orderOf (binaryFrobenius r) = orderOf e := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← hpow_iff]
      exact pow_orderOf_eq_one e
    · rw [orderOf_dvd_iff_pow_eq_one, hpow_iff]
      exact pow_orderOf_eq_one (binaryFrobenius r)
  rw [hord_eq, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank 2 hr]

/-- Mersenne greatest-common-divisor identity for `qBracket 2 1 n`:
`Nat.gcd (qBracket 2 1 n) (2 ^ r - 1) = 2 ^ Nat.gcd n r - 1`. -/
theorem gcd_qBracket_binaryFrobenius (n r : ℕ) :
    Nat.gcd (qBracket 2 1 n) (2 ^ r - 1) = 2 ^ Nat.gcd n r - 1 := by
  rw [qBracket_two_one, Nat.pow_sub_one_gcd_pow_sub_one]

end FrobeniusSetup

/-! ### Theorem 5 (`\label{Thh.5}`): skew constacyclic codes over `𝔽_{2^r}` -/

section Theorem5

/-- For `r ≠ 0`, the number of `(n, binaryFrobenius r)`-equivalence classes on
`(GaloisField 2 r)ˣ` equals `2 ^ Nat.gcd n r - 1`. -/
theorem natCard_quotient_skewNEquivSetoid_galoisField_two (n : ℕ) {r : ℕ} (hr : r ≠ 0) :
    Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius r))) = 2 ^ Nat.gcd n r - 1 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  rw [natCard_quotient_skewNEquivSetoid n binaryFrobenius_apply_pow_one,
    fintypeCard_galoisField_two hr, gcd_qBracket_binaryFrobenius]

/-- If `0 < n`, `r ≠ 0`, and `Nat.Coprime n r`, then every skew
`(binaryFrobenius r, lam)`-constacyclic code `C` of length `n` over `GaloisField 2 r` is monomially
equivalent to a cyclic code of length `n` over `GaloisField 2 r`. -/
theorem thm5_equiv_cyclicCode_of_coprime {n r : ℕ} (hn : 0 < n) (hr : r ≠ 0)
    (hcop : Nat.Coprime n r) (lam : (GaloisField 2 r)ˣ)
    {C : TauCeti.LinearCode (GaloisField 2 r) (Fin n)}
    (hC : IsSkewConstacyclicCode (binaryFrobenius r) lam C) :
    ∃ C' : TauCeti.LinearCode (GaloisField 2 r) (Fin n),
      TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have hcop_q : Nat.Coprime (qBracket 2 1 n) (Fintype.card (GaloisField 2 r) - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, fintypeCard_galoisField_two hr, gcd_qBracket_binaryFrobenius,
      hcop.gcd_eq_one]
    rfl
  obtain ⟨C', hC'_skew, hmeq⟩ :=
    cor3_equiv_skewCyclicCode_of_coprime hn binaryFrobenius_apply_pow_one hcop_q lam hC
  have hord : Nat.Coprime (orderOf (binaryFrobenius r)) n := by
    rw [orderOf_binaryFrobenius hr]
    exact hcop.symm
  have hC'_consta : TauCeti.IsConstacyclicCode (1 : (GaloisField 2 r)ˣ) C' :=
    isConstacyclicCode_of_isSkewConstacyclicCode_of_coprime
      (isSkewCyclicCode_iff.mp hC'_skew) (by simp) hord
  exact ⟨C', TauCeti.isConstacyclicCode_one_iff_isCyclicCode.mp hC'_consta, hmeq⟩

/-- A primitive element of `Fˣ` exists for every finite field `F`: an element `ξ : Fˣ` generating
the cyclic multiplicative group `Fˣ` (`Subgroup.zpowers ξ = ⊤`). -/
theorem exists_primitive_unit (F : Type*) [Field F] [Finite F] :
    ∃ ξ : Fˣ, Subgroup.zpowers ξ = ⊤ := by
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨ξ, eq_top_iff.mpr fun x _ ↦ hξ x⟩

/-- For `0 < n`, `r ≠ 0`, `d = Nat.gcd n r`, any primitive unit `ξ : (GaloisField 2 r)ˣ`
(`Subgroup.zpowers ξ = ⊤`), and any unit `lam : (GaloisField 2 r)ˣ`, there exists a unique natural
number `j < 2 ^ d - 1` such that `IsSkewNEquiv n (binaryFrobenius r) lam (ξ ^ j)`. -/
theorem thm5_existsUnique_pow_isSkewNEquiv {n r : ℕ} (hn : 0 < n) (hr : r ≠ 0)
    {ξ : (GaloisField 2 r)ˣ} (hξ : Subgroup.zpowers ξ = ⊤) (lam : (GaloisField 2 r)ˣ) :
    ∃! j : ℕ, j < 2 ^ Nat.gcd n r - 1 ∧
      IsSkewNEquiv n (binaryFrobenius r) lam (ξ ^ j) := by
  classical
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  set d := Nat.gcd n r
  set g := 2 ^ d - 1
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hn
  have hg_pos : 0 < g := by
    have h2 : 2 ≤ 2 ^ d := le_self_pow₀ (by omega) hd_pos.ne'
    omega
  have hcardF : Fintype.card (GaloisField 2 r) = 2 ^ r := fintypeCard_galoisField_two hr
  have hgcd : Nat.gcd (qBracket 2 1 n) (Fintype.card (GaloisField 2 r) - 1) = g := by
    rw [hcardF, gcd_qBracket_binaryFrobenius]
  have hg_dvd : g ∣ 2 ^ r - 1 := by
    rw [← hcardF, ← hgcd]
    exact Nat.gcd_dvd_right _ _
  have hcard_units : Nat.card (GaloisField 2 r)ˣ = 2 ^ r - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  have hord_ξ : orderOf ξ = 2 ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hξ ▸ Subgroup.mem_top x), hcard_units]
  have hsurj : ∀ u : (GaloisField 2 r)ˣ, ∃ m : ℕ, ξ ^ m = u := by
    intro u
    have hu : u ∈ Subgroup.zpowers ξ := hξ ▸ Subgroup.mem_top u
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hpos_ord : (0 : ℤ) < (orderOf ξ : ℤ) := by exact_mod_cast orderOf_pos ξ
    refine ⟨(z % (orderOf ξ : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hpos_ord)),
      zpow_mod_orderOf]
  obtain ⟨m, rfl⟩ := hsurj lam
  set q' := (2 ^ r - 1) / g
  have hmul_gq : g * q' = 2 ^ r - 1 := Nat.mul_div_cancel' hg_dvd
  have hq'_pos : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with hq0 | hpos
    · exfalso
      rw [hq0, mul_zero] at hmul_gq
      have h2r : 2 ≤ 2 ^ r := le_self_pow₀ (by omega) hr
      omega
    · exact hpos
  have hq'_int_ne : (q' : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hq'_pos
  have hpow_equiv : ∀ k₁ k₂ : ℕ,
      IsSkewNEquiv n (binaryFrobenius r) (ξ ^ k₁) (ξ ^ k₂) ↔ k₁ ≡ k₂ [MOD g] := by
    intro k₁ k₂
    rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n binaryFrobenius_apply_pow_one, hgcd, hcardF]
    have hzpow :
        (((ξ ^ k₁)⁻¹ * ξ ^ k₂) ^ q' : (GaloisField 2 r)ˣ) =
          ξ ^ (((k₂ : ℤ) - (k₁ : ℤ)) * (q' : ℤ)) := by
      rw [← zpow_natCast _ q', ← zpow_natCast ξ k₂, ← zpow_natCast ξ k₁, ← zpow_neg,
        ← zpow_add, ← zpow_mul, add_comm (-(k₁ : ℤ)) (k₂ : ℤ), ← sub_eq_add_neg]
    rw [hzpow, ← orderOf_dvd_iff_zpow_eq_one, hord_ξ, ← hmul_gq, Nat.cast_mul,
      mul_comm (g : ℤ) (q' : ℤ), mul_comm ((k₂ : ℤ) - (k₁ : ℤ)) (q' : ℤ),
      mul_dvd_mul_iff_left hq'_int_ne, ← Nat.modEq_iff_dvd]
  refine ⟨m % g,
    ⟨Nat.mod_lt m hg_pos, (hpow_equiv m (m % g)).mpr (Nat.ModEq.symm (Nat.mod_modEq m g))⟩, ?_⟩
  rintro j ⟨hj_lt, hj_eq⟩
  have hmod : j ≡ m [MOD g] := ((hpow_equiv m j).mp hj_eq).symm
  rw [Nat.ModEq, Nat.mod_eq_of_lt hj_lt] at hmod
  exact hmod

/-- For `0 < n`, `r ≠ 0`, any primitive element `ξ : (GaloisField 2 r)ˣ` (`Subgroup.zpowers ξ = ⊤`),
and any skew `(binaryFrobenius r, lam)`-constacyclic code `C` of length `n` over
`GaloisField 2 r`, there exists a unique `j < 2 ^ Nat.gcd n r - 1` with
`IsSkewNEquiv n (binaryFrobenius r) lam (ξ ^ j)`, and for this `j` the code `C` is monomially
equivalent to a skew `(binaryFrobenius r, ξ ^ j)`-constacyclic code of length `n`. -/
theorem thm5_exists_monomialEquivalent_pow {n r : ℕ} (hn : 0 < n) (hr : r ≠ 0)
    {ξ : (GaloisField 2 r)ˣ} (hξ : Subgroup.zpowers ξ = ⊤) (lam : (GaloisField 2 r)ˣ)
    {C : TauCeti.LinearCode (GaloisField 2 r) (Fin n)}
    (hC : IsSkewConstacyclicCode (binaryFrobenius r) lam C) :
    ∃ j : ℕ,
      (j < 2 ^ Nat.gcd n r - 1 ∧ IsSkewNEquiv n (binaryFrobenius r) lam (ξ ^ j)) ∧
      (∀ j' : ℕ, j' < 2 ^ Nat.gcd n r - 1 →
        IsSkewNEquiv n (binaryFrobenius r) lam (ξ ^ j') → j' = j) ∧
      ∃ C' : TauCeti.LinearCode (GaloisField 2 r) (Fin n),
        IsSkewConstacyclicCode (binaryFrobenius r) (ξ ^ j) C' ∧
        TauCeti.IsMonomialEquivalent C C' := by
  obtain ⟨j, ⟨hj_lt, hj_eq⟩, hj_uniq⟩ := thm5_existsUnique_pow_isSkewNEquiv hn hr hξ lam
  exact ⟨j, ⟨hj_lt, hj_eq⟩, fun j' hj'_lt hj'_eq ↦ hj_uniq j' ⟨hj'_lt, hj'_eq⟩,
    cor1_exists_monomialEquivalent_skewConstacyclicCode hj_eq hC⟩

/-- Over `F = GaloisField 2 2` (`r = 2`) at length `n = 4` (`Nat.gcd 4 2 = 2`,
`2 ^ Nat.gcd 4 2 - 1 = 3`), there exist a primitive unit `ξ : Fˣ` (`Subgroup.zpowers ξ = ⊤`) and a
proper non-zero `2`-dimensional skew `(binaryFrobenius 2, 1)`-constacyclic code `C` of length `4`
over `F` (`{(a, b, a, b) | a, b ∈ F}`, generated by `X ^ 2 + 1`) such that for every `j < 3`
(`j = 0, 1, 2`), `C` is monomially equivalent to a skew `(binaryFrobenius 2, ξ ^ j)`-constacyclic
code of length `4` over `F`. -/
theorem not_unique_monomialEquivalent_pow_gf4_fin4 :
    let F := GaloisField 2 2
    let σ := binaryFrobenius 2
    ∃ (ξ : Fˣ) (C : TauCeti.LinearCode F (Fin 4)),
      Subgroup.zpowers ξ = ⊤ ∧
      Nat.gcd 4 2 = 2 ∧
      C ≠ ⊥ ∧ C ≠ ⊤ ∧
      IsSkewConstacyclicCode σ 1 C ∧
      ∀ j < 2 ^ Nat.gcd 4 2 - 1,
        ∃ C' : TauCeti.LinearCode F (Fin 4),
          IsSkewConstacyclicCode σ (ξ ^ j) C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  dsimp only
  let F := GaloisField 2 2
  let σ := binaryFrobenius 2
  obtain ⟨ξ, hξ⟩ := exists_primitive_unit F
  let C : TauCeti.LinearCode F (Fin 4) :=
    { carrier := {v : Fin 4 → F | v 2 = v 0 ∧ v 3 = v 1}
      add_mem' := by
        rintro u v ⟨hu2, hu3⟩ ⟨hv2, hv3⟩
        exact ⟨by change u 2 + v 2 = u 0 + v 0; rw [hu2, hv2],
          by change u 3 + v 3 = u 1 + v 1; rw [hu3, hv3]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := by
        rintro c v ⟨hv2, hv3⟩
        exact ⟨by change c * v 2 = c * v 0; rw [hv2],
          by change c * v 3 = c * v 1; rw [hv3]⟩ }
  have hmem : ∀ {v : Fin 4 → F}, v ∈ C ↔ v 2 = v 0 ∧ v 3 = v 1 := Iff.rfl
  have hC_ne_bot : C ≠ ⊥ := by
    intro hbot
    have h1010 : (![1, 0, 1, 0] : Fin 4 → F) ∈ C := ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at h1010
    exact one_ne_zero (congrFun h1010 0)
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    have h1000 : (![1, 0, 0, 0] : Fin 4 → F) ∈ C := htop ▸ Submodule.mem_top
    rw [hmem] at h1000
    exact zero_ne_one h1000.1
  have hC_skew : IsSkewConstacyclicCode σ 1 C := by
    intro v hv
    rw [hmem] at hv ⊢
    have hs0 : skewConstacyclicShift F 4 σ 1 v 0 = σ (v 3) := by
      rw [skewConstacyclicShift_apply_zero]
      simp [Fin.last]
    have hs1 : skewConstacyclicShift F 4 σ 1 v 1 = σ (v 0) :=
      skewConstacyclicShift_apply_succ σ 1 v 0
    have hs2 : skewConstacyclicShift F 4 σ 1 v 2 = σ (v 1) :=
      skewConstacyclicShift_apply_succ σ 1 v 1
    have hs3 : skewConstacyclicShift F 4 σ 1 v 3 = σ (v 2) :=
      skewConstacyclicShift_apply_succ σ 1 v 2
    rw [hs0, hs1, hs2, hs3, hv.1, hv.2]
    exact ⟨rfl, rfl⟩
  refine ⟨ξ, C, hξ, by decide, hC_ne_bot, hC_ne_top, hC_skew, ?_⟩
  intro j _
  let μ : Fˣ := ξ ^ j
  let w : Fin 4 → Fˣ := ![1, 1, μ, μ ^ 2]
  let C' : TauCeti.LinearCode F (Fin 4) :=
    C.map (TauCeti.monomialEquiv w (Equiv.refl (Fin 4))).toLinearMap
  have hmeq : TauCeti.IsMonomialEquivalent C C' :=
    TauCeti.isMonomialEquivalent_iff.mpr ⟨w, Equiv.refl (Fin 4), rfl⟩
  refine ⟨C', ?_, hmeq⟩
  have hcard : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  let _ : Fintype F := Fintype.ofFinite F
  have hfcard : Fintype.card F = 4 := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hμ3 : (μ : F) ^ 3 = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one (μ : F) μ.ne_zero
    rwa [hfcard] at hpow
  rintro _ ⟨v, hv, rfl⟩
  change v 2 = v 0 ∧ v 3 = v 1 at hv
  let u : Fin 4 → F := TauCeti.monomialEquiv w (Equiv.refl (Fin 4)) v
  change skewConstacyclicShift F 4 σ μ u ∈ C'
  have hu0 : u 0 = v 0 := by simp [u, w, TauCeti.monomialEquiv_apply]
  have hu1 : u 1 = v 1 := by simp [u, w, TauCeti.monomialEquiv_apply]
  have hu2 : u 2 = (μ : F) * v 0 := by simp [u, w, TauCeti.monomialEquiv_apply, hv.1]
  have hu3 : u 3 = (μ : F) ^ 2 * v 1 := by simp [u, w, TauCeti.monomialEquiv_apply, hv.2]
  let v' : Fin 4 → F :=
    ![(μ : F) ^ 2 * (v 1) ^ 2, (v 0) ^ 2, (μ : F) ^ 2 * (v 1) ^ 2, (v 0) ^ 2]
  have hv'_mem : v' ∈ C := ⟨rfl, rfl⟩
  refine ⟨v', hv'_mem, ?_⟩
  ext i
  fin_cases i
  · change TauCeti.monomialEquiv w (Equiv.refl (Fin 4)) v' 0 = skewConstacyclicShift F 4 σ μ u 0
    rw [skewConstacyclicShift_apply_zero]
    have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
    rw [hlast, hu3, binaryFrobenius_apply]
    simp only [v', w, Fin.isValue, TauCeti.monomialEquiv_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.cons_val_zero, Units.val_one, one_mul]
    calc
      (μ : F) ^ 2 * v 1 ^ 2 = (μ : F) ^ 2 * 1 * v 1 ^ 2 := by ring
      _ = (μ : F) ^ 2 * (μ : F) ^ 3 * v 1 ^ 2 := by rw [hμ3]
      _ = (μ : F) * ((μ : F) ^ 2 * v 1) ^ 2 := by ring
  · change TauCeti.monomialEquiv w (Equiv.refl (Fin 4)) v' 1 = skewConstacyclicShift F 4 σ μ u 1
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, skewConstacyclicShift_apply_succ,
      Fin.castSucc_zero, hu0, binaryFrobenius_apply]
    simp [v', w, TauCeti.monomialEquiv_apply]
  · change TauCeti.monomialEquiv w (Equiv.refl (Fin 4)) v' 2 = skewConstacyclicShift F 4 σ μ u 2
    conv_rhs =>
      rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, skewConstacyclicShift_apply_succ]
    have hc1 : ((1 : Fin 3).castSucc : Fin 4) = 1 := rfl
    have hw2 : w 2 = μ := rfl
    have hv'2 : v' 2 = (μ : F) ^ 2 * v 1 ^ 2 := rfl
    rw [hc1, hu1, binaryFrobenius_apply, TauCeti.monomialEquiv_apply, Equiv.refl_symm,
      Equiv.refl_apply, hw2, hv'2]
    calc
      (μ : F) * ((μ : F) ^ 2 * v 1 ^ 2) = (μ : F) ^ 3 * v 1 ^ 2 := by ring
      _ = 1 * v 1 ^ 2 := by rw [hμ3]
      _ = v 1 ^ 2 := by ring
  · change TauCeti.monomialEquiv w (Equiv.refl (Fin 4)) v' 3 = skewConstacyclicShift F 4 σ μ u 3
    conv_rhs =>
      rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, skewConstacyclicShift_apply_succ]
    have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hw3 : w 3 = μ ^ 2 := rfl
    have hv'3 : v' 3 = v 0 ^ 2 := rfl
    rw [hc2, hu2, binaryFrobenius_apply, TauCeti.monomialEquiv_apply, Equiv.refl_symm,
      Equiv.refl_apply, hw3, hv'3, Units.val_pow_eq_pow_val]
    ring

end Theorem5

/-! ### Repaired Corollary 4 (`\label{Corr4}`), counterexample over `𝔽_{2^{14}}`, and Corollary 5 -/

section Corollaries4And5

/-- Over `GaloisField 2 (2 * k)` (`k ≠ 0`) with Frobenius `binaryFrobenius (2 * k)`, if `n` is odd
and `Nat.Coprime n k`, then every skew `(binaryFrobenius (2 * k), lam)`-constacyclic code `C` of
length `n` is monomially equivalent to a cyclic code of length `n` over `GaloisField 2 (2 * k)`. -/
theorem repaired_cor4_equiv_cyclicCode_of_odd_of_coprime {n k : ℕ} (hk : k ≠ 0) (hodd : Odd n)
    (hcop : Nat.Coprime n k) (lam : (GaloisField 2 (2 * k))ˣ)
    {C : TauCeti.LinearCode (GaloisField 2 (2 * k)) (Fin n)}
    (hC : IsSkewConstacyclicCode (binaryFrobenius (2 * k)) lam C) :
    ∃ C' : TauCeti.LinearCode (GaloisField 2 (2 * k)) (Fin n),
      TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  have hn : 0 < n := Odd.pos hodd
  have hr : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  have hcop2 : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
  exact thm5_equiv_cyclicCode_of_coprime hn hr (hcop2.mul_right hcop) lam hC

/-- Every cyclic code of positive length `n` over a field `F` has dimension `n - g.natDegree` for
some monic divisor `g : Polynomial F` of `X ^ n - 1`. -/
private lemma exists_monic_dvd_finrank_of_isCyclicCode {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    ∃ g : Polynomial F, g.Monic ∧ g ∣ Polynomial.X ^ n - 1 ∧
      Module.finrank F C = n - g.natDegree := by
  have hC_skew : IsSkewConstacyclicCode (RingEquiv.refl F) 1 C := by
    rw [isSkewConstacyclicCode_refl_iff, TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
    exact hC
  obtain ⟨g₀, ⟨hg₀_monic, ⟨q₀, hq₀⟩, rfl⟩, _⟩ :=
    existsUnique_monic_rightDvd_genPoly hn (1 : Fˣ) hC_skew
  have hdim := finrank_skewConstacyclicCodeOfGenPoly hn (1 : Fˣ) hg₀_monic ⟨q₀, hq₀⟩
  let φ : TauCeti.OreExtension (AlgHom.id ℕ F) 0 ≃ₐ[ℕ] Polynomial F :=
    TauCeti.OreExtension.polynomialAlgEquiv (k := ℕ) (R := F)
  let g₁ : TauCeti.OreExtension (AlgHom.id ℕ F) 0 := g₀
  let q₁ : TauCeti.OreExtension (AlgHom.id ℕ F) 0 := q₀
  have hq₁ : (X ^ n - C 1 : TauCeti.OreExtension (AlgHom.id ℕ F) 0) = q₁ * g₁ := hq₀
  refine ⟨φ g₁, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, leadingCoeff_polynomialAlgEquiv]
    exact monic_iff.mp hg₀_monic
  · refine ⟨φ q₁, ?_⟩
    have hmap := congrArg φ hq₁
    simp only [φ, map_mul, map_sub, map_pow,
      TauCeti.OreExtension.polynomialAlgEquiv_X,
      TauCeti.OreExtension.polynomialAlgEquiv_C, map_one] at hmap
    rw [hmap, mul_comm]
  · rw [natDegree_polynomialAlgEquiv]
    exact hdim

/-- Over `GaloisField 2 14`, the only root of `X ^ 7 - 1` is `1`, because
`Nat.gcd 7 (2 ^ 14 - 1) = 1`. -/
private lemma eq_one_of_pow_seven_eq_one_gf_two_fourteen {x : GaloisField 2 14}
    (hx7 : x ^ 7 = 1) : x = 1 := by
  classical
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hx7
    exact zero_ne_one hx7
  let u : (GaloisField 2 14)ˣ := Units.mk0 x hx_ne
  have hu7 : u ^ 7 = 1 := Units.ext hx7
  let _ : Fintype (GaloisField 2 14) := Fintype.ofFinite (GaloisField 2 14)
  have hcard : Fintype.card (GaloisField 2 14) = 2 ^ 14 :=
    fintypeCard_galoisField_two (by decide)
  have hu_card : u ^ (2 ^ 14 - 1) = 1 := by
    rw [← hcard, ← Fintype.card_units]
    exact pow_card_eq_one
  have hord7 : orderOf u ∣ 7 := orderOf_dvd_iff_pow_eq_one.mpr hu7
  have hord_c : orderOf u ∣ 2 ^ 14 - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_card
  have hord_dvd_one : orderOf u ∣ 1 := by
    have hcop : Nat.gcd 7 (2 ^ 14 - 1) = 1 := by decide
    rw [← hcop]
    exact Nat.dvd_gcd hord7 hord_c
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd_one)
  exact congrArg Units.val hu1

/-- Over `GaloisField 2 14`, no divisor of `X ^ 7 - 1` has degree `2`, so no cyclic code of odd
length `7` over `GaloisField 2 14` has dimension `5`. -/
private lemma finrank_ne_five_of_isCyclicCode_gf_two_fourteen
    {C : TauCeti.LinearCode (GaloisField 2 14) (Fin 7)} (hC : TauCeti.IsCyclicCode C) :
    Module.finrank (GaloisField 2 14) C ≠ 5 := by
  let F := GaloisField 2 14
  obtain ⟨g, hg_monic, hdvd, hdim⟩ := exists_monic_dvd_finrank_of_isCyclicCode (by omega) hC
  intro hdim5
  have hf_ne : (Polynomial.X ^ 7 - 1 : Polynomial F) ≠ 0 := by
    rw [← map_one Polynomial.C]
    exact Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  have hg_le : g.natDegree ≤ 7 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf_ne
    rwa [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C] at hle
  have hg_deg : g.natDegree = 2 := by omega
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2P : (2 : Polynomial F) = 0 := by
    rw [← Polynomial.C_ofNat, h2F, map_zero]
  have hfact :
      (Polynomial.X ^ 7 - 1 : Polynomial F) =
        (Polynomial.X - 1) * (Polynomial.X ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
    have hring :
        (Polynomial.X ^ 7 - 1 : Polynomial F) -
          (Polynomial.X - 1) * (Polynomial.X ^ 3 + Polynomial.X + 1) *
            (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) =
        (Polynomial.X ^ 3 - Polynomial.X ^ 4) * (2 : Polynomial F) := by
      ring
    rw [h2P, mul_zero, sub_eq_zero] at hring
    exact hring
  set p₁ : Polynomial F := Polynomial.X ^ 3 + Polynomial.X + 1
  set p₂ : Polynomial F := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  have hp₁_deg : p₁.natDegree = 3 := by
    dsimp only [p₁]
    compute_degree!
  have hp₂_deg : p₂.natDegree = 3 := by
    dsimp only [p₂]
    compute_degree!
  have hp₁_no_root : ∀ x : F, ¬ Polynomial.IsRoot p₁ x := by
    intro x hx
    have hx7 : x ^ 7 = 1 := by
      have hf0 : Polynomial.eval x (Polynomial.X ^ 7 - 1 : Polynomial F) = 0 := by
        rw [hfact]
        simp [Polynomial.IsRoot.def.mp hx]
      simpa [sub_eq_zero] using hf0
    have hx1 : x = 1 := eq_one_of_pow_seven_eq_one_gf_two_fourteen hx7
    subst hx1
    have hev : Polynomial.eval (1 : F) p₁ = 0 := hx
    dsimp only [p₁] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      one_pow] at hev
    have h1 : (1 : F) = 0 := by linear_combination hev - h2F
    exact one_ne_zero h1
  have hp₂_no_root : ∀ x : F, ¬ Polynomial.IsRoot p₂ x := by
    intro x hx
    have hx7 : x ^ 7 = 1 := by
      have hf0 : Polynomial.eval x (Polynomial.X ^ 7 - 1 : Polynomial F) = 0 := by
        rw [hfact]
        simp [Polynomial.IsRoot.def.mp hx]
      simpa [sub_eq_zero] using hf0
    have hx1 : x = 1 := eq_one_of_pow_seven_eq_one_gf_two_fourteen hx7
    subst hx1
    have hev : Polynomial.eval (1 : F) p₂ = 0 := hx
    dsimp only [p₂] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      one_pow] at hev
    have h1 : (1 : F) = 0 := by linear_combination hev - h2F
    exact one_ne_zero h1
  have hp₁_irr : Irreducible p₁ :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hp₁_deg]; decide) hp₁_no_root
  have hp₂_irr : Irreducible p₂ :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hp₂_deg]; decide) hp₂_no_root
  have hg_not_unit : ¬ IsUnit g := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg_monic.ne_zero]
    simp [hg_deg]
  obtain ⟨q, hq_irr, hq_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_monic.ne_zero
  have hq_dvd_f : q ∣ Polynomial.X ^ 7 - 1 := dvd_trans hq_dvd_g hdvd
  rw [hfact] at hq_dvd_f
  have hq_deg_le : q.natDegree ≤ 2 := by
    have hle := Polynomial.natDegree_le_of_dvd hq_dvd_g hg_monic.ne_zero
    omega
  rcases hq_irr.prime.dvd_mul.mp hq_dvd_f with hq_left | hq_p₂
  · rcases hq_irr.prime.dvd_mul.mp hq_left with hq_X1 | hq_p₁
    · have hX1_irr : Irreducible (Polynomial.X - 1 : Polynomial F) := by
        rw [← map_one Polynomial.C]
        exact Polynomial.irreducible_X_sub_C 1
      have hassoc : Associated q (Polynomial.X - 1) :=
        hq_irr.associated_of_dvd hX1_irr hq_X1
      have hX1_dvd_g : (Polynomial.X - 1 : Polynomial F) ∣ g := hassoc.symm.dvd.trans hq_dvd_g
      obtain ⟨r, hr_eq⟩ := hX1_dvd_g
      have hX1_ne : (Polynomial.X - 1 : Polynomial F) ≠ 0 := by
        rw [← map_one Polynomial.C]
        exact Polynomial.X_sub_C_ne_zero 1
      have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr_eq ▸ hg_monic.ne_zero)
      have hr_deg : r.natDegree = 1 := by
        have hdeg_mul := Polynomial.natDegree_mul hX1_ne hr_ne
        have hdeg_X1 : (Polynomial.X - 1 : Polynomial F).natDegree = 1 := by
          rw [← map_one Polynomial.C]
          exact Polynomial.natDegree_X_sub_C 1
        rw [← hr_eq, hg_deg, hdeg_X1] at hdeg_mul
        omega
      have hr_dvd_prod : r ∣ p₁ * p₂ := by
        obtain ⟨s, hs⟩ := hdvd
        rw [hfact, hr_eq, mul_assoc (Polynomial.X - 1) p₁ p₂, mul_assoc (Polynomial.X - 1) r s]
          at hs
        have hcancel := mul_left_cancel₀ hX1_ne hs
        exact ⟨s, hcancel⟩
      have hr_irr : Irreducible r :=
        Polynomial.irreducible_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hr_ne, hr_deg]; rfl)
      rcases hr_irr.prime.dvd_mul.mp hr_dvd_prod with hr_p₁ | hr_p₂
      · have ha := hr_irr.associated_of_dvd hp₁_irr hr_p₁
        have hd :=
          Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated ha)
        omega
      · have ha := hr_irr.associated_of_dvd hp₂_irr hr_p₂
        have hd :=
          Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated ha)
        omega
    · have ha := hq_irr.associated_of_dvd hp₁_irr hq_p₁
      have hd := Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated ha)
      omega
  · have ha := hq_irr.associated_of_dvd hp₂_irr hq_p₂
    have hd := Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated ha)
    omega

/-- Over `GaloisField 2 (2 * 7)` (`k = 7`) at odd length `n = 7` (`Nat.gcd 7 7 = 7 ≠ 1`), there
exists a `5`-dimensional skew `(binaryFrobenius 14, 1)`-constacyclic code `C` of length `7` that is
not monomially equivalent to any cyclic code of length `7` over `GaloisField 2 14`. -/
theorem not_cor4_unrepaired_gf_two_fourteen :
    let F := GaloisField 2 (2 * 7)
    let σ := binaryFrobenius (2 * 7)
    Odd 7 ∧
      ∃ C : TauCeti.LinearCode F (Fin 7),
        IsSkewConstacyclicCode σ 1 C ∧
        Module.finrank F C = 5 ∧
        ¬ ∃ C' : TauCeti.LinearCode F (Fin 7),
          TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  dsimp only
  classical
  let F := GaloisField 2 14
  let σ := binaryFrobenius 14
  refine ⟨by decide, ?_⟩
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ 14 := fintypeCard_galoisField_two (by decide)
  have hcard_units : Nat.card Fˣ = 2 ^ 14 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  obtain ⟨ξ, hξ⟩ := exists_primitive_unit F
  have hord_ξ : orderOf ξ = 2 ^ 14 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hξ ▸ Subgroup.mem_top x), hcard_units]
  let α : Fˣ := ξ ^ 129
  have hα_ne_one : (α : F) ≠ 1 := by
    intro hα1
    have hu1 : α = 1 := Units.ext hα1
    have hdvd : orderOf ξ ∣ 129 := orderOf_dvd_iff_pow_eq_one.mpr hu1
    rw [hord_ξ] at hdvd
    omega
  have hα_pow : (α : F) ^ qBracket 2 1 7 = 1 := by
    have hu_pow : α ^ 127 = 1 := by
      dsimp only [α]
      rw [← pow_mul, show 129 * 127 = 2 ^ 14 - 1 by decide, ← hord_ξ, pow_orderOf_eq_one]
    have hval := congrArg Units.val hu_pow
    rwa [Units.val_pow_eq_pow_val, Units.val_one,
      show (127 : ℕ) = qBracket 2 1 7 by rw [qBracket_two_one]; decide] at hval
  have hnorm_α : skewNorm σ (α : F) 7 = 1 := by
    rw [skewNorm_eq_pow_qBracket binaryFrobenius_apply_pow_one, hα_pow]
  have hnorm_one : skewNorm σ (1 : F) 7 = 1 := skewNorm_one_base σ 7
  let p₁ : SkewPoly F σ := X - C 1
  let p₂ : SkewPoly F σ := X - C (α : F)
  have hp₁_monic : p₁.Monic := monic_X_sub_C 1
  have hp₂_monic : p₂.Monic := monic_X_sub_C (α : F)
  have hp₁_deg : p₁.natDegree = 1 := natDegree_X_sub_C 1
  have hp₂_deg : p₂.natDegree = 1 := natDegree_X_sub_C (α : F)
  have hp₁_dvd : TauCeti.OreExtension.RightDvd p₁ (X ^ 7 - C ((1 : Fˣ) : F)) := by
    rw [rightDvd_X_sub_C_iff_rightEval, rightEval_X_pow_sub_C, Units.val_one, hnorm_one, sub_self]
  have hp₂_dvd : TauCeti.OreExtension.RightDvd p₂ (X ^ 7 - C ((1 : Fˣ) : F)) := by
    rw [rightDvd_X_sub_C_iff_rightEval, rightEval_X_pow_sub_C, Units.val_one, hnorm_α, sub_self]
  let g : SkewPoly F σ := lclm p₁ p₂
  have hg_monic : g.Monic := monic_lclm hp₁_monic.ne_zero hp₂_monic.ne_zero
  have hg_dvd : TauCeti.OreExtension.RightDvd g (X ^ 7 - C ((1 : Fˣ) : F)) :=
    (isLclm_lclm p₁ p₂).rightDvd_of_rightDvd hp₁_dvd hp₂_dvd
  have hrgcd_deg : (rgcd p₁ p₂).natDegree = 0 := by
    have hrgcd_monic : (rgcd p₁ p₂).Monic := monic_rgcd (Or.inl hp₁_monic.ne_zero)
    have hle : (rgcd p₁ p₂).natDegree ≤ 1 :=
      hp₁_deg ▸ (isRightGcd_rgcd p₁ p₂).rightDvd_left.natDegree_le hp₁_monic.ne_zero
    by_contra hne0
    have hdeg1 : (rgcd p₁ p₂).natDegree = 1 := by omega
    have hC1 : (C 1 : SkewPoly F σ) = 1 := by rw [← CRingHom_eq_C, map_one]
    have heq₁ : rgcd p₁ p₂ = p₁ := by
      obtain ⟨u, hu⟩ := (isRightGcd_rgcd p₁ p₂).rightDvd_left
      have hu_ne : u ≠ 0 := left_ne_zero_of_mul (hu ▸ hp₁_monic.ne_zero)
      have hu_deg : u.natDegree = 0 := by
        have hm := natDegree_mul σ.injective hu_ne hrgcd_monic.ne_zero
        rw [← hu, hp₁_deg, hdeg1] at hm
        omega
      have hu_eq : u = C (coeff u 0) := eq_C_coeff_zero_of_natDegree_eq_zero hu_deg
      have hlc := leadingCoeff_mul σ.injective (p := u) (q := rgcd p₁ p₂)
      rw [← hu, monic_iff.mp hp₁_monic, monic_iff.mp hrgcd_monic,
        Function.iterate_fixed (map_one _), mul_one, leadingCoeff_def, hu_deg] at hlc
      have hu1 : u = 1 := by rw [hu_eq, ← hlc, hC1]
      rw [hu1, one_mul] at hu
      exact hu.symm
    have heq₂ : rgcd p₁ p₂ = p₂ := by
      obtain ⟨u, hu⟩ := (isRightGcd_rgcd p₁ p₂).rightDvd_right
      have hu_ne : u ≠ 0 := left_ne_zero_of_mul (hu ▸ hp₂_monic.ne_zero)
      have hu_deg : u.natDegree = 0 := by
        have hm := natDegree_mul σ.injective hu_ne hrgcd_monic.ne_zero
        rw [← hu, hp₂_deg, hdeg1] at hm
        omega
      have hu_eq : u = C (coeff u 0) := eq_C_coeff_zero_of_natDegree_eq_zero hu_deg
      have hlc := leadingCoeff_mul σ.injective (p := u) (q := rgcd p₁ p₂)
      rw [← hu, monic_iff.mp hp₂_monic, monic_iff.mp hrgcd_monic,
        Function.iterate_fixed (map_one _), mul_one, leadingCoeff_def, hu_deg] at hlc
      have hu1 : u = 1 := by rw [hu_eq, ← hlc, hC1]
      rw [hu1, one_mul] at hu
      exact hu.symm
    have hp_eq : p₁ = p₂ := heq₁.symm.trans heq₂
    have hc0 := congrArg (fun q ↦ coeff q 0) hp_eq
    simp only [p₁, p₂, coeff_sub, coeff_X, coeff_C, ↓reduceIte, zero_ne_one] at hc0
    exact hα_ne_one (neg_inj.mp (by simpa using hc0.symm))
  have hg_deg : g.natDegree = 2 := by
    have hsum := natDegree_add_natDegree_eq_lclm_add_rgcd hp₁_monic.ne_zero hp₂_monic.ne_zero
      (isRightGcd_rgcd p₁ p₂) (isLclm_lclm p₁ p₂)
    rw [hp₁_deg, hp₂_deg, hrgcd_deg] at hsum
    dsimp only [g]
    omega
  have hn7 : 0 < 7 := by omega
  let C := skewConstacyclicCodeOfGenPoly hn7 (1 : Fˣ) g
  have hC_skew : IsSkewConstacyclicCode σ 1 C :=
    isSkewConstacyclicCode_skewConstacyclicCodeOfGenPoly hn7 (1 : Fˣ) g
  have hC_dim : Module.finrank F C = 5 := by
    have hfr := finrank_skewConstacyclicCodeOfGenPoly hn7 (1 : Fˣ) hg_monic hg_dvd
    rw [hg_deg] at hfr
    exact hfr
  refine ⟨C, hC_skew, hC_dim, ?_⟩
  rintro ⟨C', hC'_cyc, hmeq⟩
  have hC'_dim : Module.finrank F C' = 5 :=
    (monomialEquivalent_finrank_eq hmeq).symm.trans hC_dim
  exact finrank_ne_five_of_isCyclicCode_gf_two_fourteen hC'_cyc hC'_dim

/-- Over `GaloisField 2 2` ($\mathbb{F}_4$) with Frobenius `binaryFrobenius 2`, every skew
`(binaryFrobenius 2, lam)`-constacyclic code of odd length `n` is monomially equivalent to a cyclic
code of length `n` over `GaloisField 2 2`. -/
theorem cor5_equiv_cyclicCode_of_odd_gf4 {n : ℕ} (hodd : Odd n)
    (lam : (GaloisField 2 2)ˣ)
    {C : TauCeti.LinearCode (GaloisField 2 2) (Fin n)}
    (hC : IsSkewConstacyclicCode (binaryFrobenius 2) lam C) :
    ∃ C' : TauCeti.LinearCode (GaloisField 2 2) (Fin n),
      TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' :=
  repaired_cor4_equiv_cyclicCode_of_odd_of_coprime (k := 1) one_ne_zero hodd
    (Nat.coprime_one_right n) lam hC

end Corollaries4And5

end Papers.arxiv_2311_17527
