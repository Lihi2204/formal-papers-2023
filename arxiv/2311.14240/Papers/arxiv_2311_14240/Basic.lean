module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anitha G, P Vanchinathan, "Involutary
   pemutations over finite fields given by trinomials and quadrinomials", arXiv:2311.14240v1,
   https://arxiv.org/abs/2311.14240v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Foundational Infrastructure for Involutory Permutation Polynomials over Finite Fields

This module provides shared definitions and arithmetic lemmas for the formalization of
Anitha G and P Vanchinathan, *Involutary pemutations over finite fields given by trinomials and
quadrinomials* (`arXiv:2311.14240v1`):

1. **Involutory polynomials (`IsInvolutivePoly`)**: polynomials $f \in R[X]$ whose evaluation map
   $x \mapsto f(x)$ is an involution ($f(f(x)) = x$ for all $x \in R$), inducing a permutation
   polynomial (`Polynomial.IsPermutation`) and an element of `Equiv.Perm R` of order dividing $2$,
   together with the cycle-type formula for involutions on finite types.
2. **Multiplicative generators and fourth-root-of-unity structure when $q \equiv 1 \pmod 4$**:
   characterization of generators `g : Fˣ` of `Fˣ` via `Subgroup.zpowers` and `IsPrimitiveRoot`,
   odd-characteristic properties ($2 \neq 0$, $4 \neq 0$), the key identities $g^{4d} = 1$,
   $g^{2d} = -1$, and $(g^d + 1)^2 = 2 g^d$ for $d = (q - 1) / 4$, residue-modulo-$4$ exponent
   reductions, and coset surjectivity for $g^{4k + r}$.

## Main declarations

- `IsInvolutivePoly`, `isInvolutivePoly_def`, `isInvolutivePoly_iff`,
  `IsInvolutivePoly.isPermutation`, `IsInvolutivePoly.toPerm`, `IsInvolutivePoly.toPerm_apply`,
  `IsInvolutivePoly.toPerm_mul_self`, `cycleType_of_involutive`: involutory polynomial predicate,
  induced permutation, and cycle-type identity for involutions.
- `IsGenerator`, `isGenerator_def`, `isGenerator_iff`, `isGenerator_iff_isPrimitiveRoot`,
  `ringChar_ne_two_of_card_mod_four`, `two_ne_zero_of_card_mod_four`,
  `four_ne_zero_of_card_mod_four`: generators of $F^\times$ and characteristic bounds when
  $|F| \equiv 1 \pmod 4$.
- `IsGenerator.pow_four_mul_d`, `IsGenerator.pow_two_mul_d`, `IsGenerator.pow_d_sq`,
  `IsGenerator.pow_d_add_one_sq`, `IsGenerator.pow_d_pow_four_mul`,
  `IsGenerator.exists_four_mul_add_rem`, `IsGenerator.mul_pow_ne_self`,
  `IsGenerator.injOn_four_mul_add_two`: cyclic-group identities and residue-modulo-$4$ coset
  structure for $d = (|F| - 1) / 4$.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{t1}`–`\label{t3}`, lines 55–145): definition of involutory permutation
    polynomials and standing notation $q \equiv 1 \pmod 4$, $d = (q - 1) / 4$, and generator $g$
    of $\mathbf{F}_q^\times$.
  - Section 2 (lines 166–236): representation of $\mathbf{F}_q^\times$ as $\{g^j\}$ partitioned
    by $j \bmod 4$ and identities $g^{2d} = -1$, $(g^d + 1)^2 = 2 g^d$.
  - Section 3 Remark (lines 303–305) & Section 4 Remark (lines 531–533): cycle-type formula
    $2^{(q - f)/2} + 1^f$ for an involution with $f$ fixed points.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2311_14240

section InvolutivePoly

variable {R : Type*} [Semiring R]

/-- A univariate polynomial $f \in R[X]$ is an *involutory polynomial* (or *involution*) over $R$
if its evaluation map $x \mapsto f(x)$ satisfies $f(f(x)) = x$ for all $x \in R$. -/
def IsInvolutivePoly (f : R[X]) : Prop :=
  Function.Involutive fun x : R ↦ f.eval x

/-- Definitional unfolding of `IsInvolutivePoly`. -/
theorem isInvolutivePoly_def (f : R[X]) :
    IsInvolutivePoly f = Function.Involutive (fun x : R ↦ f.eval x) :=
  rfl

/-- Equivalence characterization of `IsInvolutivePoly`. -/
@[simp, grind =]
theorem isInvolutivePoly_iff {f : R[X]} :
    IsInvolutivePoly f ↔ ∀ x : R, f.eval (f.eval x) = x :=
  Iff.rfl

/-- Every involutory polynomial is a permutation polynomial (`Polynomial.IsPermutation`). -/
theorem IsInvolutivePoly.isPermutation {f : R[X]} (hf : IsInvolutivePoly f) :
    f.IsPermutation :=
  hf.bijective

/-- The permutation `Equiv.Perm R` induced by evaluating an involutory polynomial $f \in R[X]$. -/
noncomputable def IsInvolutivePoly.toPerm {f : R[X]} (hf : IsInvolutivePoly f) : Equiv.Perm R :=
  hf.isPermutation.toEquiv

/-- Definitional unfolding of `IsInvolutivePoly.toPerm`. -/
theorem IsInvolutivePoly.toPerm_def {f : R[X]} (hf : IsInvolutivePoly f) :
    hf.toPerm = hf.isPermutation.toEquiv :=
  rfl

/-- Applying `IsInvolutivePoly.toPerm` evaluates $f$ at $x$. -/
@[simp, grind =]
theorem IsInvolutivePoly.toPerm_apply {f : R[X]} (hf : IsInvolutivePoly f) (x : R) :
    hf.toPerm x = f.eval x :=
  rfl

/-- Squaring `IsInvolutivePoly.toPerm` yields the identity permutation. -/
@[simp]
theorem IsInvolutivePoly.toPerm_mul_self {f : R[X]} (hf : IsInvolutivePoly f) :
    hf.toPerm * hf.toPerm = 1 := by
  ext x
  exact hf x

end InvolutivePoly

section CycleType

/-- Any involutive permutation $\sigma$ on a finite type $\alpha$ has cycle type consisting solely
of $2$-cycles, with multiplicity $(|\alpha| - |\mathrm{Fix}(\sigma)|) / 2$. -/
theorem cycleType_of_involutive {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (hσ : Function.Involutive σ) :
    σ.cycleType =
      Multiset.replicate ((Nat.card α - Nat.card {x : α // σ x = x}) / 2) 2 := by
  classical
  have hmem : ∀ c ∈ σ.cycleType, c = 2 := by
    intro c hc
    have hgt : 1 < c := Equiv.Perm.one_lt_of_mem_cycleType hc
    have hpow : σ ^ 2 = 1 := by
      ext x
      exact hσ x
    have hdvd : c ∣ 2 :=
      dvd_trans (Equiv.Perm.dvd_of_mem_cycleType hc) (orderOf_dvd_of_pow_eq_one hpow)
    have hle : c ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 := by
    rw [Multiset.eq_replicate]
    exact ⟨rfl, hmem⟩
  have hsum : σ.cycleType.sum = Fintype.card α - Fintype.card {x : α // σ x = x} := by
    rw [Equiv.Perm.sum_cycleType]
    have hcompl :
        Fintype.card {x : α // σ x ≠ x} = Fintype.card α - Fintype.card {x : α // σ x = x} :=
      Fintype.card_subtype_compl (fun x : α ↦ σ x = x)
    have hsupp : σ.support.card = Fintype.card {x : α // σ x ≠ x} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      simp [Equiv.Perm.mem_support]
    rw [hsupp, hcompl]
  have hsum2 : σ.cycleType.sum = 2 * Multiset.card σ.cycleType := by
    conv_lhs => rw [hrep]
    simp [mul_comm]
  have hcard_eq : Multiset.card σ.cycleType =
      (Nat.card α - Nat.card {x : α // σ x = x}) / 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  rw [hrep, hcard_eq]

end CycleType

section GeneratorDefs

variable {F : Type*} [Field F]

/-- An element $g \in F^\times$ is a *generator* of the multiplicative group $F^\times$ if every
unit of $F$ is an integer power of $g$. -/
def IsGenerator (g : Fˣ) : Prop :=
  ∀ x : Fˣ, x ∈ Subgroup.zpowers g

/-- Definitional unfolding of `IsGenerator`. -/
theorem isGenerator_def (g : Fˣ) :
    IsGenerator g = ∀ x : Fˣ, x ∈ Subgroup.zpowers g :=
  rfl

/-- Equivalence characterization of `IsGenerator`. -/
@[simp, grind =]
theorem isGenerator_iff {g : Fˣ} :
    IsGenerator g ↔ ∀ x : Fˣ, x ∈ Subgroup.zpowers g :=
  Iff.rfl

/-- Every nonzero element $x \in F$ can be written as $(g : F) ^ j$ for some $j \in \mathbb{Z}$
when $g$ generates $F^\times$. -/
theorem IsGenerator.exists_zpow {g : Fˣ} (hg : IsGenerator g) {x : F} (hx : x ≠ 0) :
    ∃ j : ℤ, (g : F) ^ j = x := by
  obtain ⟨j, hj⟩ := hg (Units.mk0 x hx)
  refine ⟨j, ?_⟩
  have hval := congrArg Units.val hj
  simpa using hval

/-- When $|F| \equiv 1 \pmod 4$, the characteristic of $F$ is not $2$. -/
theorem ringChar_ne_two_of_card_mod_four (hq : Nat.card F % 4 = 1) :
    ringChar F ≠ 2 := by
  intro hchar
  have h2 : (2 : F) = 0 := by
    have h := (ringChar.spec F 2).mpr (by rw [hchar])
    simpa using h
  have hord : addOrderOf (1 : F) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h2)
  have hne1 : addOrderOf (1 : F) ≠ 1 := by simp
  have hdvd_card : addOrderOf (1 : F) ∣ Nat.card F := addOrderOf_dvd_natCard (1 : F)
  have hord_eq : addOrderOf (1 : F) = 2 := by
    have hle := Nat.le_of_dvd (by decide) hord
    have hne0 : addOrderOf (1 : F) ≠ 0 := by
      intro h0
      rw [h0] at hord
      exact absurd hord (by decide)
    omega
  rw [hord_eq] at hdvd_card
  obtain ⟨k, hk⟩ := hdvd_card
  have hmod4 : Nat.card F % 4 = (2 * k) % 4 := congrArg (· % 4) hk
  omega

/-- When $|F| \equiv 1 \pmod 4$, $(2 : F) \neq 0$. -/
theorem two_ne_zero_of_card_mod_four (hq : Nat.card F % 4 = 1) :
    (2 : F) ≠ 0 := by
  have hchar := ringChar_ne_two_of_card_mod_four hq
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact absurd hdvd (by decide)
  have hne1 : ringChar F ≠ 1 := by
    intro h1
    have h := (ringChar.spec F 1).mpr (by rw [h1])
    simp at h
  omega

/-- When $|F| \equiv 1 \pmod 4$, $(4 : F) \neq 0$. -/
theorem four_ne_zero_of_card_mod_four (hq : Nat.card F % 4 = 1) :
    (4 : F) ≠ 0 := by
  have h2 := two_ne_zero_of_card_mod_four hq
  have h4 : (4 : F) = (2 : F) * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

end GeneratorDefs

section FiniteFieldGenerator

variable {F : Type*} [Field F] [Finite F]

/-- A unit $g \in F^\times$ generates $F^\times$ if and only if $(g : F)$ is a primitive
$(|F| - 1)$-th root of unity in $F$. -/
theorem isGenerator_iff_isPrimitiveRoot {g : Fˣ} :
    IsGenerator g ↔ IsPrimitiveRoot (g : F) (Nat.card F - 1) := by
  have hcard : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  constructor
  · intro hg
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
    have hcard_top : Nat.card (⊤ : Subgroup Fˣ) = Nat.card Fˣ :=
      Nat.card_congr (Equiv.Set.univ Fˣ)
    have hord : orderOf g = Nat.card F - 1 := by
      rw [← Nat.card_zpowers, htop, hcard_top, hcard]
    have hordF : orderOf (g : F) = Nat.card F - 1 := by
      rw [orderOf_units, hord]
    rw [← hordF]
    exact IsPrimitiveRoot.orderOf (g : F)
  · intro hprim x
    have hordF : orderOf (g : F) = Nat.card F - 1 := hprim.eq_orderOf.symm
    have hord : orderOf g = Nat.card F - 1 := by
      rw [← orderOf_units, hordF]
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord, hcard]
    rw [htop]
    trivial

/-- Every nonzero element $x \in F$ can be written as $(g : F) ^ j$ for some $j < |F| - 1$
when $g$ generates $F^\times$. -/
theorem IsGenerator.exists_pow_lt {g : Fˣ} (hg : IsGenerator g) {x : F} (hx : x ≠ 0) :
    ∃ j : ℕ, j < Nat.card F - 1 ∧ (g : F) ^ j = x := by
  obtain ⟨z, rfl⟩ := hg.exists_zpow hx
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  have hpos : 0 < Nat.card F - 1 := by
    have := Finite.one_lt_card (α := F)
    omega
  set m : ℕ := Nat.card F - 1
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hpos.ne'
  refine ⟨(z % (m : ℤ)).toNat, ?_, ?_⟩
  · have hlt := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hpos)
    have hnonneg := Int.emod_nonneg z hm
    omega
  · have hmod := Int.emod_add_mul_ediv z (m : ℤ)
    have hnonneg := Int.emod_nonneg z hm
    have hcast : (((z % (m : ℤ)).toNat : ℕ) : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hnonneg
    calc
      (g : F) ^ (z % (m : ℤ)).toNat
          = (g : F) ^ (((z % (m : ℤ)).toNat : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = (g : F) ^ (z % (m : ℤ)) := by rw [hcast]
      _ = (g : F) ^ (z % (m : ℤ)) * ((g : F) ^ (m : ℤ)) ^ (z / (m : ℤ)) := by
          rw [zpow_natCast, hprim.pow_eq_one, one_zpow, mul_one]
      _ = (g : F) ^ z := by
          rw [← zpow_mul, ← zpow_add₀ (Units.ne_zero g), hmod]

section ModFour

/-- For a generator $g \in F^\times$ over a finite field with $|F| \equiv 1 \pmod 4$ and
$d = (|F| - 1) / 4$, we have $g^{4d} = 1$. -/
theorem IsGenerator.pow_four_mul_d {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1) :
    (g : F) ^ (4 * ((Nat.card F - 1) / 4)) = 1 := by
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  have h4d : 4 * ((Nat.card F - 1) / 4) = Nat.card F - 1 := by omega
  rw [h4d]
  exact hprim.pow_eq_one

/-- For a generator $g \in F^\times$ over a finite field with $|F| \equiv 1 \pmod 4$ and
$d = (|F| - 1) / 4$, we have $g^{2d} = -1$. -/
theorem IsGenerator.pow_two_mul_d {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1) :
    (g : F) ^ (2 * ((Nat.card F - 1) / 4)) = -1 := by
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  have hd_pos : 0 < (Nat.card F - 1) / 4 := by
    have := Finite.one_lt_card (α := F)
    omega
  have hsq : ((g : F) ^ (2 * ((Nat.card F - 1) / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * ((Nat.card F - 1) / 4) * 2 = 4 * ((Nat.card F - 1) / 4) by ring]
    exact hg.pow_four_mul_d hq
  have hne : (g : F) ^ (2 * ((Nat.card F - 1) / 4)) ≠ 1 := by
    intro h1
    have hdvd := hprim.dvd_of_pow_eq_one (2 * ((Nat.card F - 1) / 4)) h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

/-- For a generator $g \in F^\times$ over a finite field with $|F| \equiv 1 \pmod 4$ and
$d = (|F| - 1) / 4$, we have $(g^d)^2 = -1$. -/
theorem IsGenerator.pow_d_sq {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1) :
    ((g : F) ^ ((Nat.card F - 1) / 4)) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm]
  exact hg.pow_two_mul_d hq

/-- Key identity $(g^d + 1)^2 = 2 g^d$ for $d = (|F| - 1) / 4$ when $|F| \equiv 1 \pmod 4$. -/
theorem IsGenerator.pow_d_add_one_sq {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1) :
    ((g : F) ^ ((Nat.card F - 1) / 4) + 1) ^ 2 = 2 * (g : F) ^ ((Nat.card F - 1) / 4) := by
  calc
    ((g : F) ^ ((Nat.card F - 1) / 4) + 1) ^ 2
        = ((g : F) ^ ((Nat.card F - 1) / 4)) ^ 2 + 2 * (g : F) ^ ((Nat.card F - 1) / 4) + 1 := by
          ring
    _ = -1 + 2 * (g : F) ^ ((Nat.card F - 1) / 4) + 1 := by rw [hg.pow_d_sq hq]
    _ = 2 * (g : F) ^ ((Nat.card F - 1) / 4) := by ring

/-- Raising $g^d$ to the power $4k$ gives $1$ when $|F| \equiv 1 \pmod 4$. -/
theorem IsGenerator.pow_d_pow_four_mul {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1)
    (k : ℕ) :
    ((g : F) ^ ((Nat.card F - 1) / 4)) ^ (4 * k) = 1 := by
  rw [← pow_mul, show ((Nat.card F - 1) / 4) * (4 * k) =
    4 * ((Nat.card F - 1) / 4) * k by ring, pow_mul, hg.pow_four_mul_d hq, one_pow]

/-- Every nonzero element of $F$ has the form $(g : F)^{4k + r}$ for some $r \in \{0, 1, 2, 3\}$
and $k \in \mathbb{N}$ when $|F| \equiv 1 \pmod 4$. -/
theorem IsGenerator.exists_four_mul_add_rem {g : Fˣ} (hg : IsGenerator g) {x : F} (hx : x ≠ 0) :
    ∃ (k r : ℕ), r < 4 ∧ (g : F) ^ (4 * k + r) = x := by
  obtain ⟨j, _, rfl⟩ := hg.exists_pow_lt hx
  refine ⟨j / 4, j % 4, Nat.mod_lt j (by decide), ?_⟩
  rw [Nat.div_add_mod j 4]

/-- For $0 < s < 4d$, $(g : F)^s \neq 1$, so multiplication by $(g : F)^s$ has no nonzero fixed
points. -/
theorem IsGenerator.mul_pow_ne_self {g : Fˣ} (hg : IsGenerator g)
    {s : ℕ} (hs0 : 0 < s) (hslt : s < 4 * ((Nat.card F - 1) / 4)) {x : F} (hx : x ≠ 0) :
    x * (g : F) ^ s ≠ x := by
  intro h
  have h1 : (g : F) ^ s = 1 := mul_left_cancel₀ hx (by simpa using h)
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  have hdvd := hprim.dvd_of_pow_eq_one s h1
  have hle := Nat.le_of_dvd hs0 hdvd
  omega

/-- Injectivity of $i \mapsto (g : F)^{4i + 2}$ on $\{0, \dots, d - 1\}$ when
$|F| \equiv 1 \pmod 4$. -/
theorem IsGenerator.injOn_four_mul_add_two {g : Fˣ} (hg : IsGenerator g)
    {i₁ i₂ : ℕ}
    (hi₁ : i₁ < (Nat.card F - 1) / 4) (hi₂ : i₂ < (Nat.card F - 1) / 4)
    (heq : (g : F) ^ (4 * i₁ + 2) = (g : F) ^ (4 * i₂ + 2)) :
    i₁ = i₂ := by
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  suffices h : ∀ a b : ℕ, a ≤ b → b < (Nat.card F - 1) / 4 →
      (g : F) ^ (4 * a + 2) = (g : F) ^ (4 * b + 2) → a = b by
    rcases le_total i₁ i₂ with hle | hle
    · exact h i₁ i₂ hle hi₂ heq
    · exact (h i₂ i₁ hle hi₁ heq.symm).symm
  intro a b hab hb heq'
  have hdecomp : 4 * b + 2 = (4 * a + 2) + 4 * (b - a) := by omega
  rw [hdecomp, pow_add] at heq'
  have hne0 : (g : F) ^ (4 * a + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  have h1 : (g : F) ^ (4 * (b - a)) = 1 :=
    mul_left_cancel₀ hne0 (by linear_combination -heq')
  have hdvd := hprim.dvd_of_pow_eq_one (4 * (b - a)) h1
  by_contra hne
  have hpos : 0 < 4 * (b - a) := by omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

end ModFour

end FiniteFieldGenerator

end Papers.arxiv_2311_14240
