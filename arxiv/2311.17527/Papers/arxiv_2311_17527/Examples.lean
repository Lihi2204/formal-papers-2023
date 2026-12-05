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

public import Papers.arxiv_2311_17527.BinarySkewCodes

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Galois Automorphism Powers and Examples over $\mathbb{F}_4$ and $\mathbb{F}_8$

Cyclic generation of $\mathrm{Aut}(\mathbb{F}_{p^r})$ by the Frobenius automorphism
$\theta(a) = a^p$ (Section 2) together with complete formalizations of Example 1 over
$\mathbb{F}_4$ (`GaloisField 2 2`) and Example 2 over $\mathbb{F}_8$ (`GaloisField 2 3`) for both
$\theta$ and $\theta^2$ (Section 5, `\label{S5}`).

## Main declarations

* `galoisFrobenius`, `galoisFrobenius_apply`, `galoisFrobenius_pow_apply`,
  `galoisFrobenius_algebraMap`, `orderOf_galoisFrobenius`, `bijective_galoisFrobenius_pow`,
  `existsUnique_pow_galoisFrobenius`: the Frobenius automorphism $\theta(a) = a^p$ on
  `GaloisField p r`, invariance of the prime subfield `ZMod p`, exact order $r$, and unique
  power representation $\sigma = \theta^s$ ($0 \le s < r$, $\sigma(a) = a^{p^s}$) for every
  ring automorphism of `GaloisField p r`.
* `aut_gf4_eq_pair`, `example1_classCount_gf4`, `example1_odd_gf4`, `example1_even_gf4`,
  `example1_concrete_length3_gf4`: Example 1 over $\mathbb{F}_4$ (`GaloisField 2 2`), covering
  $\mathrm{Aut}(\mathbb{F}_4) = \{\mathrm{id}, \theta\}$, class count $\gcd(2^n - 1, 3)$, odd-length
  reduction to cyclic codes, even-length classification into the three singleton classes
  $\{1, \xi, \xi^2\}$, and an explicit non-trivial 2-dimensional skew $(\theta, \xi)$-constacyclic
  code at length $n = 3$.
* `aut_gf8_eq_triple`, `orderOf_binaryFrobenius_three_sq`,
  `binaryFrobenius_three_sq_apply_pow_two`, `example2_case1_classCount_gf8`,
  `example2_case1_coprime_gf8`, `example2_case1_mul_three_gf8`,
  `gcd_qBracket_two_two_seven`, `example2_case2_classCount_gf8`,
  `example2_case2_coprime_gf8`, `example2_case2_mul_three_gf8`: Example 2 over $\mathbb{F}_8$
  (`GaloisField 2 3`), covering $\mathrm{Aut}(\mathbb{F}_8) = \{\mathrm{id}, \theta, \theta^2\}$,
  Case 1 ($\theta$), the general identity $\gcd([n]_2, 7) = 2^{\gcd(n, 3)} - 1$ for all
  $n \in \mathbb{N}$ (resolving algebraically the Magma check up to $10^8$), and Case 2
  ($\theta^2$).

## Source correspondence

* `main.tex` (`arXiv:2311.17527v1`, Section 2, lines 143–144):
  * Frobenius generation of $\mathrm{Aut}(\mathbb{F}_q)$ and $\sigma(a) = a^{p^s}$ ($0 \le s < r$):
    `galoisFrobenius`, `galoisFrobenius_algebraMap`, `orderOf_galoisFrobenius`,
    `bijective_galoisFrobenius_pow`, `existsUnique_pow_galoisFrobenius`.
* `main.tex` (`arXiv:2311.17527v1`, Section 5, `\label{S5}`,
  lines 509–545):
  * Example 1 (lines 512–520): `aut_gf4_eq_pair`, `example1_classCount_gf4`, `example1_odd_gf4`,
    `example1_even_gf4`, `example1_concrete_length3_gf4`.
  * Example 2 (lines 522–544):
    * Automorphism group (line 523): `aut_gf8_eq_triple`, `orderOf_binaryFrobenius_three_sq`.
    * Case 1(a)–(b) (lines 526–533): `example2_case1_classCount_gf8`,
      `example2_case1_coprime_gf8`, `example2_case1_mul_three_gf8`.
    * Case 2(a)–(b) (lines 535–543): `gcd_qBracket_two_two_seven`,
      `example2_case2_classCount_gf8`, `example2_case2_coprime_gf8`,
      `example2_case2_mul_three_gf8`.
    * Note: in Example 2, Case 1(a) line 530 and Case 2(a) line 539, the prose inside the
      $\gcd(n, 3) = 1$ branch writes "of odd length"; `example2_case1_coprime_gf8` and
      `example2_case2_coprime_gf8` prove the cyclic reduction for all positive lengths $n$ with
      $\gcd(n, 3) = 1$, including even lengths such as $n = 2$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_17527

open TauCeti.OreExtension

/-! ### Section 2: Frobenius generation of `Aut(𝔽_{p^r})` -/

section GaloisAutomorphisms

/-- The Frobenius ring automorphism $\theta(a) = a^p$ of `GaloisField p r`. -/
abbrev galoisFrobenius (p r : ℕ) [Fact p.Prime] : GaloisField p r ≃+* GaloisField p r :=
  frobeniusEquiv (GaloisField p r) p

/-- Evaluation of `galoisFrobenius p r` as `a ↦ a ^ p`. -/
theorem galoisFrobenius_apply {p r : ℕ} [Fact p.Prime] (a : GaloisField p r) :
    galoisFrobenius p r a = a ^ p :=
  frobeniusEquiv_def (R := GaloisField p r) (p := p) a

/-- Every ring automorphism of a `ZMod p`-algebra (`p` prime) fixes the image of `ZMod p`. -/
private lemma ringEquiv_commutes_zmod {p : ℕ} [Fact p.Prime] {K : Type*} [Ring K]
    [Algebra (ZMod p) K] (σ : K ≃+* K) (c : ZMod p) :
    σ (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [map_natCast, map_natCast]

/-- Canonical group equivalence between ring automorphisms `GaloisField p r ≃+* GaloisField p r`
and `ZMod p`-algebra automorphisms `GaloisField p r ≃ₐ[ZMod p] GaloisField p r`. -/
private def ringAutEquivAlgAut (p r : ℕ) [Fact p.Prime] :
    (GaloisField p r ≃+* GaloisField p r) ≃* (GaloisField p r ≃ₐ[ZMod p] GaloisField p r) where
  toFun σ := { σ with commutes' := ringEquiv_commutes_zmod σ }
  invFun e := e.toRingEquiv
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The Frobenius automorphism `galoisFrobenius p r` fixes every element of the prime subfield
image `algebraMap (ZMod p) (GaloisField p r)`. -/
theorem galoisFrobenius_algebraMap {p r : ℕ} [Fact p.Prime] (c : ZMod p) :
    galoisFrobenius p r (algebraMap (ZMod p) (GaloisField p r) c) =
      algebraMap (ZMod p) (GaloisField p r) c :=
  ringEquiv_commutes_zmod (galoisFrobenius p r) c

/-- The `s`-th power of `galoisFrobenius p r` raises every element to the `(p ^ s)`-th power. -/
theorem galoisFrobenius_pow_apply {p r : ℕ} [Fact p.Prime] (s : ℕ) (a : GaloisField p r) :
    ((galoisFrobenius p r ^ s : GaloisField p r ≃+* GaloisField p r)) a = a ^ (p ^ s) := by
  induction s generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingAut.mul_apply, galoisFrobenius_apply, ih, ← pow_mul, mul_comm (p ^ k) p,
      ← pow_succ']

/-- The Frobenius automorphism `galoisFrobenius p r` on `GaloisField p r` (`r ≠ 0`) has exact
multiplicative order `r`. -/
theorem orderOf_galoisFrobenius {p r : ℕ} [Fact p.Prime] (hr : r ≠ 0) :
    orderOf (galoisFrobenius p r) = r := by
  have he : ringAutEquivAlgAut p r (galoisFrobenius p r) =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p r) := by
    ext a
    change galoisFrobenius p r a =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p r) a
    have h1 := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic
      (K := ZMod p) (L := GaloisField p r)) a
    simpa only [ZMod.card, galoisFrobenius_apply] using h1.symm
  rw [← MulEquiv.orderOf_eq (ringAutEquivAlgAut p r) (galoisFrobenius p r), he,
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank p hr]

/-- For `r ≠ 0`, the map `Fin r → (GaloisField p r ≃+* GaloisField p r)` sending `s ↦ θ ^ s` is
bijective. -/
theorem bijective_galoisFrobenius_pow {p r : ℕ} [Fact p.Prime] (hr : r ≠ 0) :
    Function.Bijective (fun s : Fin r ↦ (galoisFrobenius p r ^ (s : ℕ))) := by
  have he : ringAutEquivAlgAut p r (galoisFrobenius p r) =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p r) := by
    ext a
    change galoisFrobenius p r a =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p r) a
    have h1 := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic
      (K := ZMod p) (L := GaloisField p r)) a
    simpa only [ZMod.card, galoisFrobenius_apply] using h1.symm
  have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (K := ZMod p) (L := GaloisField p r)
  let ec : Fin r ≃ Fin (Module.finrank (ZMod p) (GaloisField p r)) :=
    finCongr (GaloisField.finrank p hr).symm
  have hcomp : (fun s : Fin r ↦ (galoisFrobenius p r ^ (s : ℕ))) =
      (ringAutEquivAlgAut p r).symm ∘
        (fun n : Fin (Module.finrank (ZMod p) (GaloisField p r)) ↦
          FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p r) ^ n.1) ∘ ec := by
    ext s a
    simp only [Function.comp_apply, ec, finCongr_apply, Fin.val_cast, ← he, ← map_pow,
      MulEquiv.symm_apply_apply]
  rw [hcomp]
  exact (ringAutEquivAlgAut p r).symm.bijective.comp (hbij.comp ec.bijective)

/-- Every ring automorphism `σ` of `GaloisField p r` (`r ≠ 0`) is uniquely of the form
`galoisFrobenius p r ^ s` for `s < r`, and hence satisfies `σ a = a ^ (p ^ s)` for all `a`. -/
theorem existsUnique_pow_galoisFrobenius {p r : ℕ} [Fact p.Prime] (hr : r ≠ 0)
    (σ : GaloisField p r ≃+* GaloisField p r) :
    ∃! s : ℕ, s < r ∧ σ = galoisFrobenius p r ^ s ∧ ∀ a : GaloisField p r, σ a = a ^ (p ^ s) := by
  have hbij := bijective_galoisFrobenius_pow (p := p) hr
  obtain ⟨⟨s, hs⟩, hseq⟩ := hbij.surjective σ
  dsimp only at hseq
  subst hseq
  refine ⟨s, ⟨hs, rfl, galoisFrobenius_pow_apply s⟩, ?_⟩
  rintro t ⟨ht, hteq, _⟩
  have hinj : (⟨t, ht⟩ : Fin r) = ⟨s, hs⟩ := hbij.injective hteq.symm
  exact congrArg Fin.val hinj

end GaloisAutomorphisms

/-! ### Example 1 (`\label{S5}`, lines 512–520): skew constacyclic codes over `𝔽_4` -/

section Example1GF4

private lemma fintypeCard_galoisField_two {r : ℕ} [Fintype (GaloisField 2 r)] (hr : r ≠ 0) :
    Fintype.card (GaloisField 2 r) = 2 ^ r := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 r hr

/-- The ring automorphism group of `GaloisField 2 2` equals `{id, θ}` where
`θ = binaryFrobenius 2` (`θ ≠ id`). -/
theorem aut_gf4_eq_pair :
    (Set.univ : Set (GaloisField 2 2 ≃+* GaloisField 2 2)) =
      {RingEquiv.refl (GaloisField 2 2), binaryFrobenius 2} ∧
      binaryFrobenius 2 ≠ RingEquiv.refl (GaloisField 2 2) := by
  constructor
  · ext σ
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    obtain ⟨s, ⟨hs, rfl, _⟩, _⟩ := existsUnique_pow_galoisFrobenius (p := 2) (r := 2)
      (by decide) σ
    interval_cases s
    · left; rfl
    · right; exact pow_one _
  · intro heq
    have hord := orderOf_binaryFrobenius (r := 2) (by decide)
    have h1 : binaryFrobenius 2 = 1 := heq
    rw [h1, orderOf_one] at hord
    omega

/-- For any length `n`, the number of `(n, binaryFrobenius 2)`-equivalence classes in
`(GaloisField 2 2)ˣ` equals `Nat.gcd (2 ^ n - 1) 3 = 2 ^ Nat.gcd n 2 - 1`. -/
theorem example1_classCount_gf4 (n : ℕ) :
    Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 2))) = Nat.gcd (2 ^ n - 1) 3 ∧
      Nat.gcd (2 ^ n - 1) 3 = 2 ^ Nat.gcd n 2 - 1 := by
  have h22 : 2 ^ 2 - 1 = 3 := by decide
  refine ⟨?_, ?_⟩
  · rw [natCard_quotient_skewNEquivSetoid_galoisField_two n (by decide),
      ← gcd_qBracket_binaryFrobenius n 2, qBracket_two_one, h22]
  · have h := gcd_qBracket_binaryFrobenius n 2
    rwa [qBracket_two_one, h22] at h

/-- When `n` is odd, `Nat.gcd (2 ^ n - 1) 3 = 1`, there is a single
`(n, binaryFrobenius 2)`-equivalence class in `(GaloisField 2 2)ˣ`, for every `lam` there exists
`α : (GaloisField 2 2)ˣ` with `(α : GaloisField 2 2) ^ qBracket 2 1 n * lam = 1`, and every skew
`(binaryFrobenius 2, lam)`-constacyclic code of length `n` over `GaloisField 2 2` is monomially
equivalent to a cyclic code of length `n`. -/
theorem example1_odd_gf4 {n : ℕ} (hodd : Odd n) (lam : (GaloisField 2 2)ˣ) :
    Nat.gcd (2 ^ n - 1) 3 = 1 ∧
      Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 2))) = 1 ∧
      (∃ α : (GaloisField 2 2)ˣ,
        (α : GaloisField 2 2) ^ qBracket 2 1 n * (lam : GaloisField 2 2) = 1) ∧
      ∀ {C : TauCeti.LinearCode (GaloisField 2 2) (Fin n)},
        IsSkewConstacyclicCode (binaryFrobenius 2) lam C →
        ∃ C' : TauCeti.LinearCode (GaloisField 2 2) (Fin n),
          TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
  have hgcd : Nat.gcd (2 ^ n - 1) 3 = 1 := by
    rw [(example1_classCount_gf4 n).2, hcop.gcd_eq_one]
    decide
  have hcard : Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 2))) = 1 := by
    rw [(example1_classCount_gf4 n).1, hgcd]
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcop_q : Nat.Coprime (qBracket 2 1 n) (Fintype.card (GaloisField 2 2) - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, fintypeCard_galoisField_two (by decide), qBracket_two_one]
    exact hgcd
  have heq : IsSkewNEquiv n (binaryFrobenius 2) lam 1 := by
    rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n binaryFrobenius_apply_pow_one lam 1,
      hcop_q.gcd_eq_one, Nat.div_one]
    classical
    rw [← Fintype.card_units]
    exact pow_card_eq_one
  obtain ⟨α, hα⟩ := heq
  rw [skewNorm_eq_pow_qBracket binaryFrobenius_apply_pow_one, Units.val_one, mul_comm] at hα
  exact ⟨hgcd, hcard, ⟨α, hα⟩, fun hC ↦ cor5_equiv_cyclicCode_of_odd_gf4 hodd lam hC⟩

/-- When `n` is positive and even, `Nat.gcd (2 ^ n - 1) 3 = 3`, there are `3`
`(n, binaryFrobenius 2)`-equivalence classes in `(GaloisField 2 2)ˣ`,
`IsSkewNEquiv n (binaryFrobenius 2) lam μ ↔ lam = μ`, and for any primitive unit
`ξ : (GaloisField 2 2)ˣ`, every `lam` is uniquely `(n, binaryFrobenius 2)`-equivalent (indeed
equal) to `1`, `ξ`, or `ξ ^ 2`, so every skew `(binaryFrobenius 2, lam)`-constacyclic code is skew
`θ`-cyclic, skew `(θ, ξ)`-constacyclic, or skew `(θ, ξ ^ 2)`-constacyclic (`θ = binaryFrobenius 2`).
-/
theorem example1_even_gf4 {n : ℕ} (hn : 0 < n) (heven : Even n)
    {ξ : (GaloisField 2 2)ˣ} (hξ : Subgroup.zpowers ξ = ⊤) :
    Nat.gcd (2 ^ n - 1) 3 = 3 ∧
      Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 2))) = 3 ∧
      (∀ lam μ : (GaloisField 2 2)ˣ,
        IsSkewNEquiv n (binaryFrobenius 2) lam μ ↔ lam = μ) ∧
      (∀ lam : (GaloisField 2 2)ˣ, ∃! j : ℕ, j < 3 ∧
        IsSkewNEquiv n (binaryFrobenius 2) lam (ξ ^ j)) ∧
      (∀ (lam : (GaloisField 2 2)ˣ) {C : TauCeti.LinearCode (GaloisField 2 2) (Fin n)},
        IsSkewConstacyclicCode (binaryFrobenius 2) lam C →
          IsSkewCyclicCode (binaryFrobenius 2) C ∨
            IsSkewConstacyclicCode (binaryFrobenius 2) ξ C ∨
            IsSkewConstacyclicCode (binaryFrobenius 2) (ξ ^ 2) C) := by
  obtain ⟨k, rfl⟩ := heven
  have hgcd_n2 : Nat.gcd (k + k) 2 = 2 := by
    rw [← two_mul]
    exact Nat.gcd_mul_right_left k 2
  have hgcd : Nat.gcd (2 ^ (k + k) - 1) 3 = 3 := by
    rw [(example1_classCount_gf4 (k + k)).2, hgcd_n2]
    decide
  have hcard : Nat.card (Quotient (skewNEquivSetoid (k + k) (binaryFrobenius 2))) = 3 := by
    rw [(example1_classCount_gf4 (k + k)).1, hgcd]
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hfcard : Fintype.card (GaloisField 2 2) = 4 := fintypeCard_galoisField_two (by decide)
  have heq_iff : ∀ lam μ : (GaloisField 2 2)ˣ,
      IsSkewNEquiv (k + k) (binaryFrobenius 2) lam μ ↔ lam = μ := by
    intro lam μ
    rw [isSkewNEquiv_iff_pow_div_gcd_eq_one (k + k) binaryFrobenius_apply_pow_one, hfcard,
      qBracket_two_one, hgcd]
    simp only [Nat.div_self (by decide : 0 < 3), pow_one, inv_mul_eq_one]
  have huniq : ∀ lam : (GaloisField 2 2)ˣ, ∃! j : ℕ, j < 3 ∧
      IsSkewNEquiv (k + k) (binaryFrobenius 2) lam (ξ ^ j) := by
    intro lam
    have h := thm5_existsUnique_pow_isSkewNEquiv hn (r := 2) (by decide) hξ lam
    rwa [hgcd_n2] at h
  refine ⟨hgcd, hcard, heq_iff, huniq, ?_⟩
  intro lam C hC
  obtain ⟨j, ⟨hj_lt, hj_eq⟩, _⟩ := huniq lam
  have hlam_eq : lam = ξ ^ j := (heq_iff lam (ξ ^ j)).mp hj_eq
  subst hlam_eq
  interval_cases j
  · left; simpa only [pow_zero, isSkewCyclicCode_iff] using hC
  · right; left; simpa only [pow_one] using hC
  · right; right; exact hC

/-- **Concrete Non-Vacuity Instantiation over `𝔽_4` at Odd Length `n = 3`**:
for any primitive unit `ξ : (GaloisField 2 2)ˣ` (`ξ ≠ 1`), the monic linear skew polynomial
`g = X - C ξ` right-divides `X ^ 3 - C ξ` in `SkewPoly (GaloisField 2 2) (binaryFrobenius 2)`
(since `N_3(ξ) = ξ ^ 7 = ξ`), generating a proper non-zero `2`-dimensional skew
`(binaryFrobenius 2, ξ)`-constacyclic code of length `3` over `GaloisField 2 2` with `ξ ≠ 1` that
is monomially equivalent to a cyclic code of length `3` over `GaloisField 2 2`. -/
theorem example1_concrete_length3_gf4 {ξ : (GaloisField 2 2)ˣ} (hξ : Subgroup.zpowers ξ = ⊤) :
    let F := GaloisField 2 2
    let σ := binaryFrobenius 2
    let g : SkewPoly F σ := X - C (ξ : F)
    ξ ≠ 1 ∧
      g.Monic ∧
      TauCeti.OreExtension.RightDvd g (X ^ 3 - C (ξ : F)) ∧
      let K := skewConstacyclicCodeOfGenPoly (by omega : 0 < 3) ξ g
      K ≠ ⊥ ∧ K ≠ ⊤ ∧
      Module.finrank F K = 2 ∧
      IsSkewConstacyclicCode σ ξ K ∧
      K.IsGeneratorMatrix (skewGeneratorMatrix σ 3 g) ∧
      ∃ C' : TauCeti.LinearCode F (Fin 3),
        TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent K C' := by
  dsimp only
  classical
  let F := GaloisField 2 2
  let σ := binaryFrobenius 2
  let g : SkewPoly F σ := X - C (ξ : F)
  let _ : Fintype F := Fintype.ofFinite F
  have hfcard : Fintype.card F = 4 := fintypeCard_galoisField_two (by decide)
  have hξ_ne_one : ξ ≠ 1 := by
    intro h1
    have hord : orderOf ξ = 3 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hξ ▸ Subgroup.mem_top x),
        Nat.card_eq_fintype_card, Fintype.card_units, hfcard]
    rw [h1, orderOf_one] at hord
    omega
  have hξ3 : (ξ : F) ^ 3 = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one (ξ : F) ξ.ne_zero
    rwa [hfcard] at hpow
  have hnorm_ξ : skewNorm σ (ξ : F) 3 = (ξ : F) := by
    rw [skewNorm_eq_pow_qBracket binaryFrobenius_apply_pow_one, qBracket_two_one]
    calc
      (ξ : F) ^ (2 ^ 3 - 1) = ((ξ : F) ^ 3) ^ 2 * (ξ : F) := by ring
      _ = 1 ^ 2 * (ξ : F) := by rw [hξ3]
      _ = (ξ : F) := by ring
  have hg_monic : g.Monic := monic_X_sub_C (ξ : F)
  have hg_deg : g.natDegree = 1 := natDegree_X_sub_C (ξ : F)
  have hg_dvd : TauCeti.OreExtension.RightDvd g (X ^ 3 - C (ξ : F)) := by
    rw [rightDvd_X_sub_C_iff_rightEval, rightEval_X_pow_sub_C, hnorm_ξ, sub_self]
  have hn3 : 0 < 3 := by omega
  let K := skewConstacyclicCodeOfGenPoly hn3 ξ g
  have hK_dim : Module.finrank F K = 2 := by
    have hfr := finrank_skewConstacyclicCodeOfGenPoly hn3 ξ hg_monic hg_dvd
    rw [hg_deg] at hfr
    exact hfr
  have hK_skew : IsSkewConstacyclicCode σ ξ K :=
    isSkewConstacyclicCode_skewConstacyclicCodeOfGenPoly hn3 ξ g
  have hK_gen : K.IsGeneratorMatrix (skewGeneratorMatrix σ 3 g) :=
    isGeneratorMatrix_skewGeneratorMatrix hn3 ξ hg_monic hg_dvd
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK_dim
    omega
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have htop_dim : Module.finrank F (⊤ : TauCeti.LinearCode F (Fin 3)) = 3 := by
      rw [finrank_top, Module.finrank_fin_fun]
    rw [htop, htop_dim] at hK_dim
    omega
  exact ⟨hξ_ne_one, hg_monic, hg_dvd, hK_ne_bot, hK_ne_top, hK_dim, hK_skew, hK_gen,
    cor5_equiv_cyclicCode_of_odd_gf4 (by decide) ξ hK_skew⟩

end Example1GF4

/-! ### Example 2 (`\label{S5}`, lines 522–544): skew constacyclic codes over `𝔽_8` -/

section Example2GF8

/-- The ring automorphism group of `GaloisField 2 3` equals `{id, θ, θ ^ 2}` where
`θ = binaryFrobenius 3` has multiplicative order `3`. -/
theorem aut_gf8_eq_triple :
    (Set.univ : Set (GaloisField 2 3 ≃+* GaloisField 2 3)) =
      {RingEquiv.refl (GaloisField 2 3), binaryFrobenius 3, binaryFrobenius 3 ^ 2} ∧
      orderOf (binaryFrobenius 3) = 3 := by
  refine ⟨?_, orderOf_binaryFrobenius (r := 3) (by decide)⟩
  ext σ
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  obtain ⟨s, ⟨hs, rfl, _⟩, _⟩ := existsUnique_pow_galoisFrobenius (p := 2) (r := 3)
    (by decide) σ
  interval_cases s
  · left; rfl
  · right; left; exact pow_one _
  · right; right; rfl

/-- The square `binaryFrobenius 3 ^ 2` of the Frobenius automorphism on `GaloisField 2 3` also has
exact multiplicative order `3`. -/
theorem orderOf_binaryFrobenius_three_sq :
    orderOf (binaryFrobenius 3 ^ 2) = 3 := by
  have : Finite (GaloisField 2 3 ≃+* GaloisField 2 3) :=
    Finite.of_injective _ DFunLike.coe_injective
  rw [orderOf_pow, orderOf_binaryFrobenius (by decide : 3 ≠ 0)]
  decide

/-- `binaryFrobenius 3 ^ 2` raises every element of `GaloisField 2 3` to the `(2 ^ 2)`-th power. -/
theorem binaryFrobenius_three_sq_apply_pow_two (a : GaloisField 2 3) :
    ((binaryFrobenius 3 ^ 2 : GaloisField 2 3 ≃+* GaloisField 2 3)) a = a ^ (2 ^ 2) :=
  galoisFrobenius_pow_apply (p := 2) (r := 3) 2 a

/-- For any length `n`, the number of `(n, binaryFrobenius 3)`-equivalence classes in
`(GaloisField 2 3)ˣ` equals `Nat.gcd (2 ^ n - 1) 7 = 2 ^ Nat.gcd n 3 - 1`. -/
theorem example2_case1_classCount_gf8 (n : ℕ) :
    Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3))) = Nat.gcd (2 ^ n - 1) 7 ∧
      Nat.gcd (2 ^ n - 1) 7 = 2 ^ Nat.gcd n 3 - 1 := by
  have h23 : 2 ^ 3 - 1 = 7 := by decide
  refine ⟨?_, ?_⟩
  · rw [natCard_quotient_skewNEquivSetoid_galoisField_two n (by decide),
      ← gcd_qBracket_binaryFrobenius n 3, qBracket_two_one, h23]
  · have h := gcd_qBracket_binaryFrobenius n 3
    rwa [qBracket_two_one, h23] at h

/-- When `0 < n` and `Nat.Coprime n 3`, `Nat.gcd (2 ^ n - 1) 7 = 1`, there is a single
`(n, binaryFrobenius 3)`-equivalence class in `(GaloisField 2 3)ˣ`, for every `lam` there exists
`α : (GaloisField 2 3)ˣ` with `(α : GaloisField 2 3) ^ qBracket 2 1 n * lam = 1`, and every skew
`(binaryFrobenius 3, lam)`-constacyclic code of length `n` over `GaloisField 2 3` is monomially
equivalent to a cyclic code of length `n`. -/
theorem example2_case1_coprime_gf8 {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n 3)
    (lam : (GaloisField 2 3)ˣ) :
    Nat.gcd (2 ^ n - 1) 7 = 1 ∧
      Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3))) = 1 ∧
      (∃ α : (GaloisField 2 3)ˣ,
        (α : GaloisField 2 3) ^ qBracket 2 1 n * (lam : GaloisField 2 3) = 1) ∧
      ∀ {C : TauCeti.LinearCode (GaloisField 2 3) (Fin n)},
        IsSkewConstacyclicCode (binaryFrobenius 3) lam C →
        ∃ C' : TauCeti.LinearCode (GaloisField 2 3) (Fin n),
          TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  have hgcd : Nat.gcd (2 ^ n - 1) 7 = 1 := by
    rw [(example2_case1_classCount_gf8 n).2, hcop.gcd_eq_one]
    decide
  have hcard : Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3))) = 1 := by
    rw [(example2_case1_classCount_gf8 n).1, hgcd]
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcop_q : Nat.Coprime (qBracket 2 1 n) (Fintype.card (GaloisField 2 3) - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, fintypeCard_galoisField_two (by decide), qBracket_two_one]
    exact hgcd
  have heq : IsSkewNEquiv n (binaryFrobenius 3) lam 1 := by
    rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n binaryFrobenius_apply_pow_one lam 1,
      hcop_q.gcd_eq_one, Nat.div_one]
    classical
    rw [← Fintype.card_units]
    exact pow_card_eq_one
  obtain ⟨α, hα⟩ := heq
  rw [skewNorm_eq_pow_qBracket binaryFrobenius_apply_pow_one, Units.val_one, mul_comm] at hα
  exact ⟨hgcd, hcard, ⟨α, hα⟩,
    fun hC ↦ thm5_equiv_cyclicCode_of_coprime hn (by decide) hcop lam hC⟩

/-- When `Nat.gcd n 3 = 3`, `Nat.gcd (2 ^ n - 1) 7 = 7`, there are `7`
`(n, binaryFrobenius 3)`-equivalence classes in `(GaloisField 2 3)ˣ`, and
`IsSkewNEquiv n (binaryFrobenius 3) lam μ ↔ lam = μ`. -/
theorem example2_case1_mul_three_gf8 {n : ℕ} (h3 : Nat.gcd n 3 = 3) :
    Nat.gcd (2 ^ n - 1) 7 = 7 ∧
      Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3))) = 7 ∧
      ∀ lam μ : (GaloisField 2 3)ˣ,
        IsSkewNEquiv n (binaryFrobenius 3) lam μ ↔ lam = μ := by
  have hgcd : Nat.gcd (2 ^ n - 1) 7 = 7 := by
    rw [(example2_case1_classCount_gf8 n).2, h3]
    decide
  have hcard : Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3))) = 7 := by
    rw [(example2_case1_classCount_gf8 n).1, hgcd]
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := fintypeCard_galoisField_two (by decide)
  refine ⟨hgcd, hcard, fun lam μ ↦ ?_⟩
  rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n binaryFrobenius_apply_pow_one, hfcard,
    qBracket_two_one, hgcd]
  simp only [Nat.div_self (by decide : 0 < 7), pow_one, inv_mul_eq_one]

/-- For every `n : ℕ`, `qBracket 2 2 n = (2 ^ (2 * n) - 1) / 3` and
`Nat.gcd (qBracket 2 2 n) 7 = 2 ^ Nat.gcd n 3 - 1`. -/
theorem gcd_qBracket_two_two_seven (n : ℕ) :
    qBracket 2 2 n = (2 ^ (2 * n) - 1) / 3 ∧
      Nat.gcd (qBracket 2 2 n) 7 = 2 ^ Nat.gcd n 3 - 1 := by
  refine ⟨qBracket_eq_div (p := 2) (s := 2) (by decide) n, ?_⟩
  have hmul : qBracket 2 2 n * 3 = 2 ^ (2 * n) - 1 :=
    qBracket_mul_pred (p := 2) (s := 2) (by decide) n
  have hcop37 : Nat.Coprime 3 7 := by decide
  have hcop23 : Nat.Coprime 2 3 := by decide
  calc
    Nat.gcd (qBracket 2 2 n) 7 = Nat.gcd (qBracket 2 2 n * 3) 7 :=
      (hcop37.gcd_mul_right_cancel (qBracket 2 2 n)).symm
    _ = Nat.gcd (2 ^ (2 * n) - 1) (2 ^ 3 - 1) := by
      rw [hmul, show (7 : ℕ) = 2 ^ 3 - 1 by decide]
    _ = 2 ^ Nat.gcd (2 * n) 3 - 1 := Nat.pow_sub_one_gcd_pow_sub_one 2 (2 * n) 3
    _ = 2 ^ Nat.gcd n 3 - 1 := by rw [hcop23.gcd_mul_left_cancel n]

/-- For any length `n`, the number of `(n, binaryFrobenius 3 ^ 2)`-equivalence classes in
`(GaloisField 2 3)ˣ` equals `Nat.gcd (qBracket 2 2 n) 7 = 2 ^ Nat.gcd n 3 - 1`. -/
theorem example2_case2_classCount_gf8 (n : ℕ) :
    Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3 ^ 2))) =
        Nat.gcd (qBracket 2 2 n) 7 ∧
      Nat.gcd (qBracket 2 2 n) 7 = 2 ^ Nat.gcd n 3 - 1 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := fintypeCard_galoisField_two (by decide)
  refine ⟨?_, (gcd_qBracket_two_two_seven n).2⟩
  rw [natCard_quotient_skewNEquivSetoid n binaryFrobenius_three_sq_apply_pow_two, hfcard]

/-- When `0 < n` and `Nat.Coprime n 3`, `Nat.gcd (qBracket 2 2 n) 7 = 1`, there is a single
`(n, binaryFrobenius 3 ^ 2)`-equivalence class in `(GaloisField 2 3)ˣ`, for every `lam` there
exists `α : (GaloisField 2 3)ˣ` with `(α : GaloisField 2 3) ^ qBracket 2 2 n * lam = 1`, and every
skew `(binaryFrobenius 3 ^ 2, lam)`-constacyclic code of length `n` over `GaloisField 2 3` is
monomially equivalent to a cyclic code of length `n`. -/
theorem example2_case2_coprime_gf8 {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n 3)
    (lam : (GaloisField 2 3)ˣ) :
    Nat.gcd (qBracket 2 2 n) 7 = 1 ∧
      Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3 ^ 2))) = 1 ∧
      (∃ α : (GaloisField 2 3)ˣ,
        (α : GaloisField 2 3) ^ qBracket 2 2 n * (lam : GaloisField 2 3) = 1) ∧
      ∀ {C : TauCeti.LinearCode (GaloisField 2 3) (Fin n)},
        IsSkewConstacyclicCode (binaryFrobenius 3 ^ 2) lam C →
        ∃ C' : TauCeti.LinearCode (GaloisField 2 3) (Fin n),
          TauCeti.IsCyclicCode C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  have hgcd : Nat.gcd (qBracket 2 2 n) 7 = 1 := by
    rw [(gcd_qBracket_two_two_seven n).2, hcop.gcd_eq_one]
    decide
  have hcard : Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3 ^ 2))) = 1 := by
    rw [(example2_case2_classCount_gf8 n).1, hgcd]
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := fintypeCard_galoisField_two (by decide)
  have hcop_q : Nat.Coprime (qBracket 2 2 n) (Fintype.card (GaloisField 2 3) - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, hfcard]
    exact hgcd
  have heq : IsSkewNEquiv n (binaryFrobenius 3 ^ 2) lam 1 := by
    rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n binaryFrobenius_three_sq_apply_pow_two lam 1,
      hcop_q.gcd_eq_one, Nat.div_one]
    classical
    rw [← Fintype.card_units]
    exact pow_card_eq_one
  obtain ⟨α, hα⟩ := heq
  rw [skewNorm_eq_pow_qBracket binaryFrobenius_three_sq_apply_pow_two, Units.val_one,
    mul_comm] at hα
  refine ⟨hgcd, hcard, ⟨α, hα⟩, fun {C} hC ↦ ?_⟩
  obtain ⟨C', hC'_skew, hmeq⟩ :=
    cor3_equiv_skewCyclicCode_of_coprime hn binaryFrobenius_three_sq_apply_pow_two hcop_q lam hC
  have hord_cop : Nat.Coprime (orderOf (binaryFrobenius 3 ^ 2)) n := by
    rw [orderOf_binaryFrobenius_three_sq]
    exact hcop.symm
  have hC'_consta : TauCeti.IsConstacyclicCode (1 : (GaloisField 2 3)ˣ) C' :=
    isConstacyclicCode_of_isSkewConstacyclicCode_of_coprime
      (isSkewCyclicCode_iff.mp hC'_skew) (by simp) hord_cop
  exact ⟨C', TauCeti.isConstacyclicCode_one_iff_isCyclicCode.mp hC'_consta, hmeq⟩

/-- When `Nat.gcd n 3 = 3`, `Nat.gcd (qBracket 2 2 n) 7 = 7`, there are `7`
`(n, binaryFrobenius 3 ^ 2)`-equivalence classes in `(GaloisField 2 3)ˣ`, and
`IsSkewNEquiv n (binaryFrobenius 3 ^ 2) lam μ ↔ lam = μ`. -/
theorem example2_case2_mul_three_gf8 {n : ℕ} (h3 : Nat.gcd n 3 = 3) :
    Nat.gcd (qBracket 2 2 n) 7 = 7 ∧
      Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3 ^ 2))) = 7 ∧
      ∀ lam μ : (GaloisField 2 3)ˣ,
        IsSkewNEquiv n (binaryFrobenius 3 ^ 2) lam μ ↔ lam = μ := by
  have hgcd : Nat.gcd (qBracket 2 2 n) 7 = 7 := by
    rw [(gcd_qBracket_two_two_seven n).2, h3]
    decide
  have hcard : Nat.card (Quotient (skewNEquivSetoid n (binaryFrobenius 3 ^ 2))) = 7 := by
    rw [(example2_case2_classCount_gf8 n).1, hgcd]
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := fintypeCard_galoisField_two (by decide)
  refine ⟨hgcd, hcard, fun lam μ ↦ ?_⟩
  rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n binaryFrobenius_three_sq_apply_pow_two, hfcard, hgcd]
  simp only [Nat.div_self (by decide : 0 < 7), pow_one, inv_mul_eq_one]

end Example2GF8

end Papers.arxiv_2311_17527
