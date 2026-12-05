module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex J. Best, Christopher Birkbeck,
   Riccardo Brasca, Eric Rodriguez Boidi, "Fermat's Last Theorem for regular primes",
   arXiv:2305.08955 (v1), https://arxiv.org/abs/2305.08955v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
public import Papers.arxiv_2305_08955.Cyclotomic

/-!
# Cyclotomic Units under Complex Conjugation and Regular Primes

This module formalizes the cyclotomic unit factorization and regular-prime definitions from
Section 3 (*About the proof of case I*) of Best, Birkbeck, Brasca, and Rodriguez Boidi,
*Fermat's Last Theorem for regular primes (short paper)* (`arXiv:2305.08955v1`).

## Main declarations

- `Papers.arxiv_2305_08955.galConj`: complex-conjugation automorphism in $\mathrm{Gal}(K /
  \mathbb{Q})$ corresponding to $-1 \in (\mathbb{Z} / n \mathbb{Z})^\times$.
- `Papers.arxiv_2305_08955.galConjRingOfIntegers`: induced ring automorphism on $\mathcal{O}_K$.
- `Papers.arxiv_2305_08955.IsGalConjReal`: predicate stating that $x \in K$ is fixed by
  `galConj K n` (equivalently, lies in `NumberField.maximalRealSubfield K`).
- `Papers.arxiv_2305_08955.primitiveRootUnit'`: a primitive $n$-th root of unity viewed as a
  unit in $(\mathcal{O}_K)^\times$.
- `Papers.arxiv_2305_08955.unit_lemma_gal_conj` / `unit_lemma_gal_conj_nat`: every unit $u \in
  (\mathcal{O}_K)^\times$ for an odd prime $p$ factors as $u = x \zeta^n$ with $x$ fixed by
  complex conjugation and $n \in \mathbb{Z}$.
- `Papers.arxiv_2305_08955.IsRegularNumber` and `Papers.arxiv_2305_08955.IsRegularPrime`:
  coprimality with $|\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_n)})|$.
- `Papers.arxiv_2305_08955.isRegularPrime_two`, `isRegularPrime_three`, and
  `isRegularPrime_five`: verification that $p = 2, 3, 5$ are regular primes.

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v1`):

- Section 3, Lemma 3 and Listing 5 (`unit_lemma_gal_conj`, lines 190–200):
  `galConj`, `IsGalConjReal`, `isGalConjReal_iff_mem_maximalRealSubfield`, `primitiveRootUnit'`,
  `unit_lemma_gal_conj_nat`, `unit_lemma_gal_conj`.
- Section 3, Listing 7 (`is_regular_number`, lines 212–219):
  `IsRegularNumber`, `IsRegularPrime`, `isRegularPrime_two`, `isRegularPrime_three`,
  `isRegularPrime_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra IsCyclotomicExtension NumberField Polynomial
open scoped NumberField

/-! ### 1. Complex Conjugation and Real Elements in Cyclotomic Fields -/

/-- The canonical complex-conjugation Galois automorphism $\tau \in \mathrm{Gal}(K / \mathbb{Q})$
of an $n$-th cyclotomic extension $K / \mathbb{Q}$, defined as the preimage of
$-1 \in (\mathbb{Z} / n \mathbb{Z})^\times$ under `IsCyclotomicExtension.Rat.galEquivZMod n K`
(sending every $n$-th root of unity $\zeta$ to $\zeta^{-1}$). -/
noncomputable def galConj (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] : Gal(K/ℚ) :=
  (IsCyclotomicExtension.Rat.galEquivZMod n K).symm (-1)

/-- Definitional unfolding lemma for `galConj`. -/
theorem galConj_def (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] :
    galConj K n = (IsCyclotomicExtension.Rat.galEquivZMod n K).symm (-1) := by
  unfold galConj
  rfl

/-- The ring automorphism of $\mathcal{O}_K$ induced by `galConj K n`. -/
noncomputable def galConjRingOfIntegers (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] : 𝓞 K ≃+* 𝓞 K :=
  MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) (galConj K n)

/-- Definitional unfolding lemma for `galConjRingOfIntegers`. -/
theorem galConjRingOfIntegers_def (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] :
    galConjRingOfIntegers K n = MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) (galConj K n) := by
  unfold galConjRingOfIntegers
  rfl

@[simp]
theorem coe_galConjRingOfIntegers_apply (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (x : 𝓞 K) :
    (galConjRingOfIntegers K n x : K) = galConj K n (x : K) := by
  unfold galConjRingOfIntegers
  rfl

/-- An element $x \in K$ of an $n$-th cyclotomic extension $K / \mathbb{Q}$ is real with respect to
complex conjugation if it is fixed by `galConj K n`. -/
def IsGalConjReal (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (x : K) : Prop :=
  galConj K n x = x

@[simp]
theorem isGalConjReal_iff (K : Type*) (n : ℕ) [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (x : K) :
    IsGalConjReal K n x ↔ galConj K n x = x :=
  Iff.rfl

/-- An element $x \in K$ satisfies `IsGalConjReal K n x` if and only if $x$ belongs to the maximal
real subfield $K^+$ (i.e., its image under every complex embedding $K \hookrightarrow \mathbb{C}$ is
real). -/
theorem isGalConjReal_iff_mem_maximalRealSubfield (K : Type*) (n : ℕ) [NeZero n]
    [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K] (x : K) :
    IsGalConjReal K n x ↔ x ∈ maximalRealSubfield K :=
  TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff n x

/-- If $x \in (\mathcal{O}_K)^\times$ is a unit fixed by `galConj K n`, then its inverse $x^{-1}$
is also fixed by `galConj K n`. -/
theorem IsGalConjReal.units_inv {K : Type*} {n : ℕ} [NeZero n] [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {x : (𝓞 K)ˣ}
    (hx : IsGalConjReal K n ((x : 𝓞 K) : K)) :
    IsGalConjReal K n (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  have hinv : (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (((x : 𝓞 K) : K))⁻¹ :=
    (coe_coe_inv (K := K) x).symm
  rw [isGalConjReal_iff, hinv, map_inv₀, (isGalConjReal_iff K n _).mp hx]

/-! ### 2. Primitive Roots of Unity as Units of $\mathcal{O}_K$ -/

/-- A primitive $n$-th root of unity $\zeta \in K$ in a field $K$, viewed as a unit in
$(\mathcal{O}_K)^\times$. -/
noncomputable def primitiveRootUnit' {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) : (𝓞 K)ˣ :=
  (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit

@[simp]
theorem coe_primitiveRootUnit' {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ((primitiveRootUnit' hζ : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger := by
  unfold primitiveRootUnit'
  rfl

/-- Coercion of `primitiveRootUnit' hζ` to the ambient field $K$ equals $\zeta$. -/
theorem coe_coe_primitiveRootUnit' {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (((primitiveRootUnit' hζ : (𝓞 K)ˣ) : 𝓞 K) : K) = ζ := by
  unfold primitiveRootUnit'
  rfl

@[simp]
theorem primitiveRootUnit'_pow {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    primitiveRootUnit' hζ ^ n = 1 := by
  apply Units.ext
  exact hζ.toInteger_isPrimitiveRoot.pow_eq_one

@[simp]
theorem galConj_zeta {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    galConj K n ζ = ζ⁻¹ := by
  have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n K
    (galConj K n) hζ.pow_eq_one
  have hgal : IsCyclotomicExtension.Rat.galEquivZMod n K (galConj K n) = -1 :=
    MulEquiv.apply_symm_apply _ _
  rw [hgal] at h1
  rw [h1]
  set k := ((-1 : (ZMod n)ˣ) : ZMod n).val
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (k + 1) n).1 (by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, Nat.cast_one,
      neg_add_cancel])
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hm, pow_mul, hζ.pow_eq_one, one_pow])

/-- Complex conjugation on $(\mathcal{O}_K)^\times$ sends `primitiveRootUnit' hζ` to its
inverse. -/
theorem galConjRingOfIntegers_primitiveRootUnit' {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Units.map (galConjRingOfIntegers K n).toRingHom.toMonoidHom (primitiveRootUnit' hζ) =
      (primitiveRootUnit' hζ)⁻¹ := by
  apply Units.ext
  apply RingOfIntegers.coe_injective
  change galConj K n ζ = (algebraMap (𝓞 K) K) ((primitiveRootUnit' hζ)⁻¹ : (𝓞 K)ˣ)
  rw [galConj_zeta hζ, ← coe_coe_inv (K := K) (primitiveRootUnit' hζ)]
  rfl

/-! ### 3. Factorization of Cyclotomic Units into Real Unit and Root of Unity -/

/-- For a prime $p$ and any integer $y \in \mathcal{O}_K$ of a $\{p\}$-cyclotomic extension
$K / \mathbb{Q}$, complex conjugation leaves $y$ invariant modulo $(\zeta - 1)$. -/
theorem galConjRingOfIntegers_sub_self_mem_span_zeta_sub_one {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (y : 𝓞 K) :
    galConjRingOfIntegers K p y - y ∈ Ideal.span {hζ.toInteger - 1} := by
  set P : Ideal (𝓞 K) := Ideal.span {hζ.toInteger - 1}
  set τO : 𝓞 K ≃+* 𝓞 K := galConjRingOfIntegers K p
  have hmem : y ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ rfl
    have hτζ : τO hζ.toInteger = hζ.toInteger ^ (p - 1) := by
      apply RingOfIntegers.coe_injective
      change galConj K p ζ = ζ ^ (p - 1)
      rw [galConj_zeta hζ]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one]
    rw [hτζ]
    have hsub : hζ.toInteger ^ (p - 1) - hζ.toInteger =
        (hζ.toInteger - 1) * (∑ i ∈ Finset.range (p - 1), hζ.toInteger ^ i - 1) := by
      have hgeom : (hζ.toInteger - 1) * ∑ i ∈ Finset.range (p - 1), hζ.toInteger ^ i =
          hζ.toInteger ^ (p - 1) - 1 := by
        rw [mul_comm]
        exact geom_sum_mul hζ.toInteger (p - 1)
      linear_combination -hgeom
    rw [hsub]
    exact Ideal.mul_mem_right _ P (Ideal.subset_span (Set.mem_singleton _))
  · intro r
    rw [eq_intCast, map_intCast, sub_self]
    exact P.zero_mem
  · intro a b _ _ ha hb
    rw [map_add, show τO a + τO b - (a + b) = (τO a - a) + (τO b - b) by ring]
    exact P.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul, show τO a * τO b - a * b = (τO a - a) * τO b + a * (τO b - b) by ring]
    exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_left _ hb)

/-- Natural-number prime binder form of the cyclotomic unit factorization: for any odd prime
$p \neq 2$, any $\{p\}$-cyclotomic extension $K / \mathbb{Q}$ with primitive $p$-th root of unity
$\zeta \in K$, and any unit $u \in (\mathcal{O}_K)^\times$, there exist a unit
$x \in (\mathcal{O}_K)^\times$ fixed by complex conjugation and $n \in \mathbb{Z}$ such that
$u = x \zeta^n$. -/
theorem unit_lemma_gal_conj_nat {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (u : (𝓞 K)ˣ) :
    ∃ (x : (𝓞 K)ˣ) (n : ℤ),
      IsGalConjReal K p ((x : 𝓞 K) : K) ∧
        (u : 𝓞 K) = x * ((primitiveRootUnit' hζ ^ n : (𝓞 K)ˣ) : 𝓞 K) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.out.two_le hp2.symm
  set τ : Gal(K/ℚ) := galConj K p
  set τO : 𝓞 K ≃+* 𝓞 K := galConjRingOfIntegers K p
  let u' : (𝓞 K)ˣ := Units.map τO.toRingHom.toMonoidHom u
  set v : (𝓞 K)ˣ := u * u'⁻¹
  -- Step 1: `v = u / τ(u)` has absolute value `1` at every infinite place, so `v ∈ torsion K`.
  have hv_tors : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion]
    intro w
    let φ := w.embedding
    rw [← NumberField.InfinitePlace.norm_embedding_eq w]
    change ‖φ ((v : 𝓞 K) : K)‖ = 1
    have hval : ((v : 𝓞 K) : K) = ((u : 𝓞 K) : K) * (τ ((u : 𝓞 K) : K))⁻¹ := by
      have hmul : ((v : 𝓞 K) : K) * τ ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) := by
        have h1 : (v : 𝓞 K) * τO (u : 𝓞 K) = (u : 𝓞 K) := by
          change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
        simpa [τO] using congrArg (algebraMap (𝓞 K) K) h1
      have hne : τ ((u : 𝓞 K) : K) ≠ 0 := by
        have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
          NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
        exact (map_ne_zero_iff τ τ.injective).mpr hu0
      exact (eq_mul_inv_iff_mul_eq₀ hne).mpr hmul
    rw [hval, map_mul, map_inv₀]
    have hconj : φ (τ ((u : 𝓞 K) : K)) = starRingEnd ℂ (φ ((u : 𝓞 K) : K)) := by
      dsimp [τ]
      rw [galConj_def]
      exact
        TauCeti.IsCyclotomicExtension.Rat.complexEmbedding_galEquivZMod_symm_neg_one_apply
          p φ ((u : 𝓞 K) : K)
    rw [hconj, norm_mul, _root_.norm_inv, Complex.norm_conj]
    have hne : ‖φ ((u : 𝓞 K) : K)‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero_iff φ φ.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))
    exact mul_inv_cancel₀ hne
  -- Step 2: `v` is a root of unity in `K`, so `v = ±ζ^r` for some `r < p`.
  have hv_fin_K : IsOfFinOrder ((v : 𝓞 K) : K) := by
    obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      ((CommGroup.mem_torsion v).mp hv_tors)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, ?_⟩
    simpa [map_pow] using congrArg (fun z : (𝓞 K)ˣ ↦ ((z : 𝓞 K) : K)) hm_pow
  obtain ⟨r, -, hr_eq⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder hp_odd hv_fin_K
  -- Step 3: Rule out `v = -ζ^r` by reducing modulo `(ζ - 1)` and using `2 ∉ (ζ - 1)`.
  set P : Ideal (𝓞 K) := Ideal.span {hζ.toInteger - 1}
  have hv_mod : (v : 𝓞 K) - 1 ∈ P := by
    have hmul : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) = (u : 𝓞 K) - τO (u : 𝓞 K) := by
      have hv' : (v : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K) := by
        change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
        rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
      have hu' : (u' : 𝓞 K) = τO (u : 𝓞 K) := rfl
      linear_combination hv' - hu'
    have hmem : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) ∈ P := by
      rw [hmul, ← neg_sub]
      exact P.neg_mem (galConjRingOfIntegers_sub_self_mem_span_zeta_sub_one hζ (u : 𝓞 K))
    have hmem' : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) * ((u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ P :=
      P.mul_mem_right _ hmem
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmem'
  have hpow_mod : hζ.toInteger ^ r - 1 ∈ P := by
    rw [Ideal.mem_span_singleton]
    simpa only [one_pow] using sub_dvd_pow_sub_pow hζ.toInteger 1 r
  have hv_eq_pow : v = primitiveRootUnit' hζ ^ r := by
    have hcoe : (algebraMap (𝓞 K) K) hζ.toInteger = ζ := rfl
    rcases hr_eq with hpos | hneg
    · apply Units.ext
      apply RingOfIntegers.ext
      simpa [hcoe] using hpos
    · exfalso
      have hv_neg : (v : 𝓞 K) = -hζ.toInteger ^ r := by
        apply RingOfIntegers.ext
        simpa [hcoe] using hneg
      have h2_mem : (2 : 𝓞 K) ∈ P := by
        have h2_eq : (2 : 𝓞 K) = -((hζ.toInteger ^ r - 1) + ((v : 𝓞 K) - 1)) := by
          rw [hv_neg]
          ring
        rw [h2_eq]
        exact P.neg_mem (P.add_mem hpow_mod hv_mod)
      exact IsCyclotomicExtension.Rat.two_notMem_span_zeta_sub_one' p hζ hp_gt2 h2_mem
  -- Step 4: Choose `b = ((p + 1) / 2) * r` so that `(ζ^b)^2 = ζ^r = v`, and set `x = u * ζ^{-b}`.
  set b : ℕ := ((p + 1) / 2) * r
  have h2b : 2 * b = p * r + r := by
    rcases hp_odd with ⟨t, ht⟩
    have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc 2 * b = (2 * ((p + 1) / 2)) * r := by ring
      _ = (p + 1) * r := by rw [hhalf]
      _ = p * r + r := by ring
  have hpow_2b : (primitiveRootUnit' hζ ^ b) ^ 2 = v := by
    rw [hv_eq_pow, ← pow_mul, mul_comm b 2, h2b, pow_add, pow_mul,
      primitiveRootUnit'_pow hζ, one_pow, one_mul]
  set x : (𝓞 K)ˣ := u * (primitiveRootUnit' hζ ^ (b : ℤ))⁻¹
  refine ⟨x, (b : ℤ), ?_, ?_⟩
  · -- Verify `IsGalConjReal K p x`, i.e. `τO x = x`.
    have hx_unit : Units.map τO.toRingHom.toMonoidHom x = x := by
      have hτ_ζb :
          Units.map τO.toRingHom.toMonoidHom (primitiveRootUnit' hζ ^ b) =
            (primitiveRootUnit' hζ ^ b)⁻¹ := by
        rw [map_pow, galConjRingOfIntegers_primitiveRootUnit', inv_pow]
      have hx_def : x = u * (primitiveRootUnit' hζ ^ b)⁻¹ := by
        simp [x, zpow_natCast]
      rw [hx_def, map_mul, map_inv, hτ_ζb, inv_inv]
      change u' * primitiveRootUnit' hζ ^ b = u * (primitiveRootUnit' hζ ^ b)⁻¹
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← sq, hpow_2b]
      change u' * (u * u'⁻¹) = u
      rw [mul_comm u', mul_assoc, inv_mul_cancel, mul_one]
    have hx_val : τO (x : 𝓞 K) = (x : 𝓞 K) := congrArg Units.val hx_unit
    exact congrArg (algebraMap (𝓞 K) K) hx_val
  · -- Verify `u = x * ζ^b`.
    have hmul : x * primitiveRootUnit' hζ ^ (b : ℤ) = u := by
      dsimp [x]
      exact inv_mul_cancel_right u (primitiveRootUnit' hζ ^ (b : ℤ))
    exact (congrArg Units.val hmul).symm

/-- For any odd prime $p \neq 2$ (viewed in $\mathbb{N}_+$) and any unit
$u \in (\mathcal{O}_K)^\times$ of a $\{p\}$-cyclotomic extension $K / \mathbb{Q}$ with primitive
$p$-th root of unity $\zeta \in K$, there exist a unit $x \in (\mathcal{O}_K)^\times$ fixed by
complex conjugation and $n \in \mathbb{Z}$ such that $u = x \zeta^n$. -/
theorem unit_lemma_gal_conj {p : ℕ+} [Fact (p : ℕ).Prime] (hp : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {(p : ℕ)} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p : ℕ)) (u : (𝓞 K)ˣ) :
    ∃ (x : (𝓞 K)ˣ) (n : ℤ),
      IsGalConjReal K (p : ℕ) ((x : 𝓞 K) : K) ∧
        (u : 𝓞 K) = x * ((primitiveRootUnit' hζ ^ n : (𝓞 K)ˣ) : 𝓞 K) := by
  have hp2 : (p : ℕ) ≠ 2 := fun h ↦ hp (PNat.eq h)
  exact unit_lemma_gal_conj_nat hp2 hζ u

/-! ### 4. Regular Numbers and Regular Primes -/

/-- A positive natural number $n$ is a *regular number* if $n$ is coprime to the class number
$|\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_n)})|$. -/
def IsRegularNumber (n : ℕ) [hn : Fact (0 < n)] : Prop :=
  n.Coprime <| Fintype.card <| ClassGroup (𝓞 <| CyclotomicField ((⟨n, hn.out⟩ : ℕ+) : ℕ) ℚ)

/-- A prime number $p$ is a *regular prime* if $p$ is coprime to the class number
$|\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_p)})|$ (equivalently,
$p \nmid h(\mathbb{Q}(\zeta_p))$). -/
def IsRegularPrime (p : ℕ) [hp : Fact p.Prime] : Prop :=
  have : Fact (0 < p) := ⟨hp.out.pos⟩
  IsRegularNumber p

theorem isRegularNumber_def (n : ℕ) [hn : Fact (0 < n)] :
    IsRegularNumber n ↔
      n.Coprime (Fintype.card (ClassGroup (𝓞 (CyclotomicField ((⟨n, hn.out⟩ : ℕ+) : ℕ) ℚ)))) :=
  Iff.rfl

theorem isRegularPrime_def (p : ℕ) [hp : Fact p.Prime] :
    IsRegularPrime p ↔ @IsRegularNumber p ⟨hp.out.pos⟩ :=
  Iff.rfl

theorem isRegularNumber_iff_coprime_classNumber (n : ℕ) [Fact (0 < n)] :
    IsRegularNumber n ↔ n.Coprime (NumberField.classNumber (CyclotomicField n ℚ)) :=
  Iff.rfl

theorem isRegularPrime_iff_coprime_classNumber (p : ℕ) [Fact p.Prime] :
    IsRegularPrime p ↔ p.Coprime (NumberField.classNumber (CyclotomicField p ℚ)) :=
  Iff.rfl

theorem isRegularPrime_iff_coprime_card_classGroup (p : ℕ) [Fact p.Prime] :
    IsRegularPrime p ↔
      p.Coprime (Fintype.card (ClassGroup (𝓞 (CyclotomicField p ℚ)))) :=
  Iff.rfl

/-- A prime $p$ is regular if and only if $p$ does not divide the class number of
$\mathbb{Q}(\zeta_p)$. -/
theorem isRegularPrime_iff_not_dvd_classNumber (p : ℕ) [hp : Fact p.Prime] :
    IsRegularPrime p ↔ ¬ p ∣ NumberField.classNumber (CyclotomicField p ℚ) := by
  rw [isRegularPrime_iff_coprime_classNumber, hp.out.coprime_iff_not_dvd]

/-- If the ring of integers $\mathcal{O}_{\mathbb{Q}(\zeta_n)}$ is a principal ideal domain, then
$n$ is a regular number (its class number is $1$). -/
theorem isRegularNumber_of_isPrincipalIdealRing (n : ℕ) [Fact (0 < n)]
    [hpid : IsPrincipalIdealRing (𝓞 (CyclotomicField n ℚ))] :
    IsRegularNumber n := by
  rw [isRegularNumber_iff_coprime_classNumber,
    (NumberField.classNumber_eq_one_iff (K := CyclotomicField n ℚ)).mpr hpid]
  exact Nat.coprime_one_right n

/-- If the ring of integers $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ is a principal ideal domain, then
$p$ is a regular prime. -/
theorem isRegularPrime_of_isPrincipalIdealRing (p : ℕ) [hp : Fact p.Prime]
    [IsPrincipalIdealRing (𝓞 (CyclotomicField p ℚ))] :
    IsRegularPrime p := by
  have : Fact (0 < p) := ⟨hp.out.pos⟩
  exact isRegularNumber_of_isPrincipalIdealRing p

/-- The prime $p = 2$ is regular (since $\mathbb{Q}(\zeta_2) = \mathbb{Q}$ has class number $1$). -/
theorem isRegularPrime_two : IsRegularPrime 2 := by
  have : IsCyclotomicExtension {2} ℚ (CyclotomicField 2 ℚ) :=
    CyclotomicField.isCyclotomicExtension 2 ℚ
  have hfin : Module.finrank ℚ (CyclotomicField 2 ℚ) = 1 := by
    rw [IsCyclotomicExtension.Rat.finrank 2 (CyclotomicField 2 ℚ), Nat.totient_two]
  have hdisc : NumberField.discr (CyclotomicField 2 ℚ) = 1 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 2 (CyclotomicField 2 ℚ)]
    norm_num
  have : IsPrincipalIdealRing (𝓞 (CyclotomicField 2 ℚ)) := by
    apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hdisc, hfin, NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hfin]
    norm_num [Nat.factorial]
  exact isRegularPrime_of_isPrincipalIdealRing 2

/-- The prime $p = 3$ is regular (since $\mathbb{Z}[\zeta_3]$ is a principal ideal domain by
Minkowski's bound). -/
theorem isRegularPrime_three : IsRegularPrime 3 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsPrincipalIdealRing (𝓞 (CyclotomicField 3 ℚ)) :=
    IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  exact isRegularPrime_of_isPrincipalIdealRing 3

/-- The prime $p = 5$ is regular (since $\mathbb{Z}[\zeta_5]$ is a principal ideal domain by
Minkowski's bound). -/
theorem isRegularPrime_five : @IsRegularPrime 5 ⟨Nat.prime_five⟩ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  have : IsPrincipalIdealRing (𝓞 (CyclotomicField 5 ℚ)) :=
    IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ)
  exact isRegularPrime_of_isPrincipalIdealRing 5

end Papers.arxiv_2305_08955
