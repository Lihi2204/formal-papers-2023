module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex J. Best, Christopher Birkbeck,
   Riccardo Brasca, Eric Rodriguez Boidi, "Fermat's Last Theorem for regular primes",
   arXiv:2305.08955 (v2), https://arxiv.org/abs/2305.08955v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Papers.arxiv_2305_08955.Units

/-!
# Ideal Factorization and Power-Basis Congruence Helpers for Case I

This module provides the Dedekind-domain ideal extraction, pairwise coprimality of cyclotomic
Fermat factors, Kummer congruence modulo $p$, and power-basis constant-coefficient lemmas used in
the proof of Case I (Section 3, Listing 6 `caseI`) of Best, Birkbeck, Brasca, and Rodriguez
Boidi, *Fermat's Last Theorem for regular primes (short paper)* (`arXiv:2305.08955v2`).

## Main declarations

- `Papers.arxiv_2305_08955.exists_ideal_eq_pow_of_mul_eq_pow_of_sup_eq_top`: coprime ideals
  with product a $k$-th power are each $k$-th powers in a Dedekind domain.
- `Papers.arxiv_2305_08955.exists_unit_mul_pow_of_prod_eq_pow_of_coprime`: extracting a unit
  times a $p$-th power from each factor of a pairwise coprime product equal to a $p$-th power
  when $p$ is coprime to the class number.
- `Papers.arxiv_2305_08955.isCoprime_add_zeta_pow_mul_of_lt` / `isCoprime_add_zeta_pow_mul`:
  pairwise coprimality of $a + \zeta^i b$ in $\mathcal{O}_K$ for $0 \le i < j < p$.
- `Papers.arxiv_2305_08955.exists_int_prime_dvd_pow_sub`: $\alpha^p \equiv m \pmod{p}$ for
  some $m \in \mathbb{Z}$ when $\alpha \in \mathbb{Z}[\zeta_p]$.
- `Papers.arxiv_2305_08955.zmodCast_eq_of_prime_dvd_sum_zeta_pow`: if
  $p \mid \sum_{i=0}^{p-1} c_i \zeta^i$ in $\mathbb{Z}[\zeta_p]$, then all $c_i$ are congruent
  modulo $p$.

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v2`):

- Section 3, supporting technical lemmas for Listing 6 (`caseI`, lines 203–209):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra IsCyclotomicExtension NumberField Polynomial
open scoped NumberField

/-! ### 1. Dedekind Domain Ideal Extraction and Pairwise Coprimality of Fermat Factors -/

private lemma isCoprime_of_span_sup_eq_top {R : Type*} [CommRing R] {x y : R}
    (h : Ideal.span {x} ⊔ Ideal.span {y} = ⊤) : IsCoprime x y := by
  have h1 : (1 : R) ∈ Ideal.span {x} ⊔ Ideal.span {y} := by
    rw [h]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  exact ⟨a, b, huv⟩

private lemma span_sup_eq_top_of_isCoprime {R : Type*} [CommRing R] {x y : R}
    (h : IsCoprime x y) : Ideal.span {x} ⊔ Ideal.span {y} = ⊤ := by
  obtain ⟨a, b, hab⟩ := h
  rw [Ideal.eq_top_iff_one, ← hab]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩)
    (Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩)

/-- In a Dedekind domain $R$, if two ideals $I, J \triangleleft R$ satisfy $I \sqcup J = \top$ and
$I \cdot J = C^k$, then $I = D^k$ for some ideal $D \triangleleft R$. -/
theorem exists_ideal_eq_pow_of_mul_eq_pow_of_sup_eq_top {R : Type*} [CommRing R]
    [IsDedekindDomain R] {I J C : Ideal R} {k : ℕ}
    (hsup : I ⊔ J = ⊤) (hmul : I * J = C ^ k) :
    ∃ D : Ideal R, I = D ^ k := by
  classical
  let _ : GCDMonoid (Ideal R) := UniqueFactorizationMonoid.toGCDMonoid (Ideal R)
  have : Subsingleton (Ideal R)ˣ :=
    ⟨fun u v ↦ Units.ext ((Ideal.isUnit_iff.mp u.isUnit).trans (Ideal.isUnit_iff.mp v.isUnit).symm)⟩
  have hgcd_unit : IsUnit (GCDMonoid.gcd I J) := by
    have htop : GCDMonoid.gcd I J = ⊤ :=
      top_unique <|
        hsup ▸
          sup_le (Ideal.dvd_iff_le.mp (gcd_dvd_left I J))
            (Ideal.dvd_iff_le.mp (gcd_dvd_right I J))
    exact Ideal.isUnit_iff.mpr htop
  exact exists_eq_pow_of_mul_eq_pow hgcd_unit hmul

private lemma ideal_span_singleton_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Ideal.span {x} : Ideal R) ^ n = Ideal.span {x ^ n} := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ m ih => rw [pow_succ, pow_succ, ih, Ideal.span_singleton_mul_span_singleton]

/-- In a Dedekind domain $R$ with finite class group, if $p$ is coprime to $|\mathrm{Cl}(R)|$,
a finite product of elements $\prod_{j \in s} f(j) = c^p$, and $f(i)$ ($i \in s$) is coprime to
$f(j)$ for all $j \in s$ with $j \neq i$, then $f(i) = u \alpha^p$ for some unit $u \in R^\times$
and $\alpha \in R$. -/
theorem exists_unit_mul_pow_of_prod_eq_pow_of_coprime {R ι : Type*} [CommRing R]
    [IsDedekindDomain R] [Fintype (ClassGroup R)] {s : Finset ι} {f : ι → R} {c : R} {p : ℕ}
    (hreg : p.Coprime (Fintype.card (ClassGroup R)))
    {i : ι} (hi : i ∈ s)
    (hcop : ∀ j ∈ s, j ≠ i → IsCoprime (f i) (f j))
    (hprod : ∏ j ∈ s, f j = c ^ p) :
    ∃ (u : Rˣ) (α : R), f i = (u : R) * α ^ p := by
  classical
  have hcop_rest : IsCoprime (f i) (∏ j ∈ s.erase i, f j) :=
    IsCoprime.prod_right fun j hj ↦
      hcop j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have hmul_el : f i * (∏ j ∈ s.erase i, f j) = c ^ p := by
    rw [Finset.mul_prod_erase s f hi, hprod]
  have hmul_id :
      (Ideal.span {f i} : Ideal R) * Ideal.span {∏ j ∈ s.erase i, f j} =
        (Ideal.span {c} : Ideal R) ^ p := by
    rw [Ideal.span_singleton_mul_span_singleton, ideal_span_singleton_pow, hmul_el]
  have hsup_id : Ideal.span {f i} ⊔ Ideal.span {∏ j ∈ s.erase i, f j} = ⊤ :=
    span_sup_eq_top_of_isCoprime hcop_rest
  obtain ⟨J, hJ⟩ := exists_ideal_eq_pow_of_mul_eq_pow_of_sup_eq_top hsup_id hmul_id
  have hJp_prin : (J ^ p).IsPrincipal := hJ ▸ ⟨⟨f i, rfl⟩⟩
  have : J.IsPrincipal :=
    Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hreg hJp_prin
  let α : R := Submodule.IsPrincipal.generator J
  have hα : Ideal.span {α} = J := Ideal.span_singleton_generator J
  have hspan_eq : Ideal.span {f i} = Ideal.span {α ^ p} := by
    rw [hJ, ← hα, ideal_span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  exact ⟨u, α, by rw [← hu, mul_comm]⟩

/-- For a prime $p$, a $\{p\}$-cyclotomic extension $K / \mathbb{Q}$, a primitive $p$-th root of
unity $\zeta \in K$, and coprime integers $a, b \in \mathbb{Z}$ with $p \nmid (a + b)$, the factors
$(a : \mathcal{O}_K) + \zeta^i (b : \mathcal{O}_K)$ and
$(a : \mathcal{O}_K) + \zeta^j (b : \mathcal{O}_K)$ are coprime in $\mathcal{O}_K$ whenever
$0 \le i < j < p$. -/
theorem isCoprime_add_zeta_pow_mul_of_lt {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : ℤ} (hab : IsCoprime a b)
    (hpab : ¬ (p : ℤ) ∣ a + b) {i j : ℕ} (hij : i < j) (hjp : j < p) :
    IsCoprime ((a : 𝓞 K) + hζ.toInteger ^ i * (b : 𝓞 K))
      ((a : 𝓞 K) + hζ.toInteger ^ j * (b : 𝓞 K)) := by
  set η : 𝓞 K := hζ.toInteger
  set ϖ : 𝓞 K := η - 1
  set I : Ideal (𝓞 K) :=
    Ideal.span {(a : 𝓞 K) + η ^ i * (b : 𝓞 K)} ⊔
      Ideal.span {(a : 𝓞 K) + η ^ j * (b : 𝓞 K)}
  refine isCoprime_of_span_sup_eq_top ?_
  change I = ⊤
  have h1_mem : (a : 𝓞 K) + η ^ i * (b : 𝓞 K) ∈ I :=
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have h2_mem : (a : 𝓞 K) + η ^ j * (b : 𝓞 K) ∈ I :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have hji_pos : 0 < j - i := by omega
  have hji_lt : j - i < p := by omega
  have hcop_ji : (j - i).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hji_pos hji_lt)).symm
  have hassoc_pow : Associated ϖ (η ^ (j - i) - 1) :=
    hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime hcop_ji
  have hpow_add : η ^ i * η ^ (j - i) = η ^ j := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hdiff_b_mul :
      η ^ i * ((η ^ (j - i) - 1) * (b : 𝓞 K)) =
        ((a : 𝓞 K) + η ^ j * (b : 𝓞 K)) - ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) := by
    calc η ^ i * ((η ^ (j - i) - 1) * (b : 𝓞 K))
        = (η ^ i * η ^ (j - i) - η ^ i) * (b : 𝓞 K) := by ring
      _ = (η ^ j - η ^ i) * (b : 𝓞 K) := by rw [hpow_add]
      _ = ((a : 𝓞 K) + η ^ j * (b : 𝓞 K)) - ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) := by ring
  have hdiff_a :
      (η ^ (j - i) - 1) * (a : 𝓞 K) =
        η ^ (j - i) * ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) -
          ((a : 𝓞 K) + η ^ j * (b : 𝓞 K)) := by
    calc (η ^ (j - i) - 1) * (a : 𝓞 K)
        = η ^ (j - i) * ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) -
            ((a : 𝓞 K) + (η ^ i * η ^ (j - i)) * (b : 𝓞 K)) := by ring
      _ = η ^ (j - i) * ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) -
            ((a : 𝓞 K) + η ^ j * (b : 𝓞 K)) := by rw [hpow_add]
  have hb_mul_mem : η ^ i * ((η ^ (j - i) - 1) * (b : 𝓞 K)) ∈ I := by
    rw [hdiff_b_mul]
    exact I.sub_mem h2_mem h1_mem
  have hb_mem : (η ^ (j - i) - 1) * (b : 𝓞 K) ∈ I := by
    have hη_unit : (primitiveRootUnit' hζ : 𝓞 K) = η := coe_primitiveRootUnit' hζ
    have hinv_mul :
        (((primitiveRootUnit' hζ ^ i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * η ^ i = 1 := by
      rw [← hη_unit, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmem := I.mul_mem_left (((primitiveRootUnit' hζ ^ i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) hb_mul_mem
    rwa [← mul_assoc, hinv_mul, one_mul] at hmem
  have ha_mem : (η ^ (j - i) - 1) * (a : 𝓞 K) ∈ I := by
    rw [hdiff_a]
    exact I.sub_mem (I.mul_mem_left _ h1_mem) h2_mem
  obtain ⟨u, v, huv⟩ := hab.intCast (R := 𝓞 K)
  have hgen_mem : η ^ (j - i) - 1 ∈ I := by
    have hcomb :
        η ^ (j - i) - 1 =
          u * ((η ^ (j - i) - 1) * (a : 𝓞 K)) +
            v * ((η ^ (j - i) - 1) * (b : 𝓞 K)) := by
      calc η ^ (j - i) - 1
          = (η ^ (j - i) - 1) * 1 := (mul_one _).symm
        _ = (η ^ (j - i) - 1) * (u * (a : 𝓞 K) + v * (b : 𝓞 K)) := by rw [huv]
        _ = u * ((η ^ (j - i) - 1) * (a : 𝓞 K)) +
              v * ((η ^ (j - i) - 1) * (b : 𝓞 K)) := by ring
    rw [hcomb]
    exact I.add_mem (I.mul_mem_left _ ha_mem) (I.mul_mem_left _ hb_mem)
  obtain ⟨w, hw⟩ := hassoc_pow.symm
  have hϖ_mem : ϖ ∈ I := by
    rw [← hw]
    exact I.mul_mem_right _ hgen_mem
  obtain ⟨q, hq⟩ : ϖ ∣ η ^ i - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow η 1 i
  have hab_mem : ((a + b : ℤ) : 𝓞 K) ∈ I := by
    have heq :
        ((a + b : ℤ) : 𝓞 K) =
          ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) - ϖ * (q * (b : 𝓞 K)) := by
      push_cast
      calc (a : 𝓞 K) + (b : 𝓞 K)
          = ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) - (η ^ i - 1) * (b : 𝓞 K) := by ring
        _ = ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) - ϖ * (q * (b : 𝓞 K)) := by
            rw [hq, mul_assoc]
    rw [heq]
    exact I.sub_mem h1_mem (I.mul_mem_right _ hϖ_mem)
  have hP_max : (Ideal.span {ϖ}).IsMaximal :=
    (IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p hζ).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hζ.zeta_sub_one_prime'.ne_zero)
  have hab_notMem : ((a + b : ℤ) : 𝓞 K) ∉ Ideal.span {ϖ} := by
    rw [Ideal.mem_span_singleton,
      IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ]
    exact hpab
  have hle : Ideal.span {ϖ} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖ_mem)
  by_contra hne_top
  have hEq : Ideal.span {ϖ} = I := hP_max.eq_of_le hne_top hle
  exact hab_notMem (hEq.symm ▸ hab_mem)

/-- Symmetric form of `isCoprime_add_zeta_pow_mul_of_lt`: for $i, j < p$ with $i \neq j$, the
factors $(a : \mathcal{O}_K) + \zeta^i (b : \mathcal{O}_K)$ and
$(a : \mathcal{O}_K) + \zeta^j (b : \mathcal{O}_K)$ are coprime in $\mathcal{O}_K$. -/
theorem isCoprime_add_zeta_pow_mul {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : ℤ} (hab : IsCoprime a b)
    (hpab : ¬ (p : ℤ) ∣ a + b) {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    IsCoprime ((a : 𝓞 K) + hζ.toInteger ^ i * (b : 𝓞 K))
      ((a : 𝓞 K) + hζ.toInteger ^ j * (b : 𝓞 K)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact isCoprime_add_zeta_pow_mul_of_lt hζ hab hpab hlt hj
  · exact (isCoprime_add_zeta_pow_mul_of_lt hζ hab hpab hgt hi).symm

/-! ### 2. Kummer Congruence Modulo $p$ and Power-Basis Constant-Coefficient Lemma -/

/-- For a prime $p$ and any cyclotomic integer $\alpha \in \mathcal{O}_K = \mathbb{Z}[\zeta_p]$ of
a $\{p\}$-cyclotomic extension $K / \mathbb{Q}$, $\alpha^p$ is congruent modulo $p$ to a rational
integer $m \in \mathbb{Z}$. -/
theorem exists_int_prime_dvd_pow_sub {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α : 𝓞 K) :
    ∃ m : ℤ, (p : 𝓞 K) ∣ α ^ p - (m : 𝓞 K) := by
  set P : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  suffices h : ∃ m : ℤ, Ideal.Quotient.mk P (α ^ p) = Ideal.Quotient.mk P (m : 𝓞 K) by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hm, sub_self]
  have hp_not_unit : ¬ IsUnit (p : 𝓞 K) := fun hu ↦
    hζ.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_unit hζ.toInteger_sub_one_dvd_prime' hu)
  have : CharP (𝓞 K ⧸ P) p := CharP.quotient (𝓞 K) p hp_not_unit
  have hmem : α ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ rfl
    refine ⟨1, ?_⟩
    rw [hζ.toInteger_isPrimitiveRoot.pow_eq_one, Int.cast_one]
  · intro r
    refine ⟨r ^ p, ?_⟩
    simp
  · intro x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩
    refine ⟨mx + my, ?_⟩
    rw [map_pow, map_add, add_pow_char, ← map_pow, ← map_pow, hmx, hmy, Int.cast_add, map_add]
  · intro x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩
    refine ⟨mx * my, ?_⟩
    rw [mul_pow, map_mul, hmx, hmy, Int.cast_mul, map_mul]

/-- **Power-basis constant-coefficient lemma**: for a prime $p$, a $\{p\}$-cyclotomic extension
$K / \mathbb{Q}$, a primitive $p$-th root of unity $\zeta \in K$, and integer coefficients
$c : \mathbb{N} \to \mathbb{Z}$, if $(p : \mathcal{O}_K)$ divides
$\sum_{i \in \mathrm{Finset.range}\ p} (c(i) : \mathcal{O}_K) \zeta^i$, then
$(c(i) : \mathrm{ZMod}\ p) = (c(j) : \mathrm{ZMod}\ p)$ for all $i < p$ and $j < p$. -/
theorem zmodCast_eq_of_prime_dvd_sum_zeta_pow {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (c : ℕ → ℤ)
    (hdvd : (p : 𝓞 K) ∣ ∑ i ∈ Finset.range p, (c i : 𝓞 K) * hζ.toInteger ^ i) :
    ∀ {i j : ℕ}, i < p → j < p → (c i : ZMod p) = (c j : ZMod p) := by
  let B := hζ.integralPowerBasis
  have hdim : B.dim = p - 1 := by
    rw [hζ.integralPowerBasis_dim, Nat.totient_prime hp.out]
  have hgeom0 : ∑ i ∈ Finset.range p, hζ.toInteger ^ i = 0 :=
    hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp.out.one_lt
  have hsum_eq :
      ∑ i ∈ Finset.range p, (c i : 𝓞 K) * hζ.toInteger ^ i =
        ∑ i ∈ Finset.range (p - 1), ((c i - c (p - 1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i := by
    have hsub0 :
        ∑ i ∈ Finset.range p, (c i : 𝓞 K) * hζ.toInteger ^ i =
          ∑ i ∈ Finset.range p, ((c i - c (p - 1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i := by
      have hmul0 : (c (p - 1) : 𝓞 K) * ∑ i ∈ Finset.range p, hζ.toInteger ^ i = 0 := by
        rw [hgeom0, mul_zero]
      rw [Finset.mul_sum] at hmul0
      calc ∑ i ∈ Finset.range p, (c i : 𝓞 K) * hζ.toInteger ^ i
          = ∑ i ∈ Finset.range p, (c i : 𝓞 K) * hζ.toInteger ^ i -
              ∑ i ∈ Finset.range p, (c (p - 1) : 𝓞 K) * hζ.toInteger ^ i := by
            rw [hmul0, sub_zero]
        _ = ∑ i ∈ Finset.range p, ((c i - c (p - 1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast
            ring
    have hrange : Finset.range p = Finset.range (p - 1 + 1) :=
      congrArg Finset.range (Nat.sub_add_cancel hp.out.pos).symm
    rw [hsub0, hrange, Finset.sum_range_succ]
    simp
  set d : Fin B.dim → ℤ := fun j ↦ c (j : ℕ) - c (p - 1)
  have hbasis_eq :
      ∑ i ∈ Finset.range (p - 1), ((c i - c (p - 1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i =
        B.basis.equivFun.symm d := by
    rw [Module.Basis.equivFun_symm_apply, ← Fin.sum_univ_eq_sum_range
      (fun i ↦ ((c i - c (p - 1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i) (p - 1)]
    let e : Fin (p - 1) ≃ Fin B.dim := finCongr hdim.symm
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [B.basis_eq_pow, hζ.integralPowerBasis_gen, zsmul_eq_mul]
    rfl
  obtain ⟨y, hy⟩ := hdvd
  rw [hsum_eq, hbasis_eq] at hy
  have h_eq_last : ∀ i < p, (c i : ZMod p) = (c (p - 1) : ZMod p) := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hilt
    · rfl
    · let j : Fin B.dim := ⟨i, hdim ▸ hilt⟩
      have hj := congrArg (fun z ↦ B.basis.equivFun z j) hy
      have hpy : (p : 𝓞 K) * y = (p : ℤ) • y := by simp
      rw [LinearEquiv.apply_symm_apply, hpy, map_smul, Pi.smul_apply, smul_eq_mul] at hj
      have hdvd_i : (p : ℤ) ∣ c i - c (p - 1) := ⟨B.basis.equivFun y j, hj⟩
      have h0 : ((c i - c (p - 1) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_i
      rw [Int.cast_sub, sub_eq_zero] at h0
      exact h0
  intro i j hi hj
  rw [h_eq_last i hi, h_eq_last j hj]

end Papers.arxiv_2305_08955
