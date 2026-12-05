module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v1), https://arxiv.org/abs/2301.02144v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.GolayComplementary.Basic
public import PaperLib.InformationTheory.Coding.GolayComplementary.ExtendedBoolean
public import PaperLib.InformationTheory.Coding.GolayComplementary.Radix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalised Boolean Functions, Graphs, Reed–Muller Codes, and LGP Phase Cancellation

This module formalizes Section II-B (`Generalised Boolean Function (GBF)`), Section II-C
(`Generalized Reed-Muller Codes`), and the Liu–Guan–Parampalli phase-cancellation lemma (Lemma 3)
from Section II-D of Nishant Kumar, Sudhan Majhi, and Ashish K. Upadhyay, *"A Direct and New
Construction of Near-Optimal Multiple ZCZ Sequence Sets"*, `arXiv:2301.02144v1`, built directly on
the canonical `PaperLib` carriers:

* `InformationTheory.GolayComplementary.pAryDigits` and `ofPAryDigits` (little-endian radix-$2$
  binary vector representation),
* `InformationTheory.GolayComplementary.phaseRoot` (the $q$-th root of unity character $\omega^z$),
* `InformationTheory.GolayComplementary.ebfZModSeq` and `ebfComplexSeq` (the $\mathbb{Z}_q$-valued
  evaluation sequence and the complex sequence $\Psi(f)$).

## Main declarations

* `Papers.arxiv_2301_02144.GBF`: generalised Boolean function $f : \mathbb{Z}_2^m \to
  \mathbb{Z}_q$.
* `Papers.arxiv_2301_02144.bitVecEquiv`, `Papers.arxiv_2301_02144.pAryDigits_castAdd`,
  `Papers.arxiv_2301_02144.pAryDigits_natAdd`, `Papers.arxiv_2301_02144.flipBit`,
  `Papers.arxiv_2301_02144.ofPAryDigits_flipBit_sub_ofPAryDigits_flipBit`: binary vector
  bijection, bit-splitting lemmas, and single-bit flip identities built on `pAryDigits` and
  `ofPAryDigits`.
* `Papers.arxiv_2301_02144.halfScale`, `Papers.arxiv_2301_02144.phaseRoot_halfScale`: the
  half-period embedding $b \mapsto (q / 2) b \in \mathbb{Z}_q$ and its phase $(-1)^b$.
* `Papers.arxiv_2301_02144.substVec`, `Papers.arxiv_2301_02144.restrictGBF`,
  `Papers.arxiv_2301_02144.restrictedGBFSeq`, `Papers.arxiv_2301_02144.sum_restrictedGBFSeq`:
  variable restriction $f|_{\mathbf{x}_J = \mathbf{e}}$ and masked sequence
  $\Psi(f|_{\mathbf{x}_J = \mathbf{e}})$ (Definition 5).
* `Papers.arxiv_2301_02144.gbfQuadCoeff`, `Papers.arxiv_2301_02144.gbfGraph`,
  `Papers.arxiv_2301_02144.restrictedGBFGraph`,
  `Papers.arxiv_2301_02144.restrictedGBFGraph_zero_iso`: the quadratic coefficient extractor via
  second-order discrete differences and the undirected graphs $G(f)$ and
  $G(f|_{\mathbf{x}_J = \mathbf{e}})$ of a quadratic GBF, together with their $k = 0$ isomorphism.
* `Papers.arxiv_2301_02144.monomialGBF`,
  `Papers.arxiv_2301_02144.generalizedReedMullerCode`,
  `Papers.arxiv_2301_02144.generalizedReedMullerCode_mono`: the $r$-th order generalized
  Reed–Muller code $RM_q(r; m)$ over $\mathbb{Z}_q$ (Definition 6).
* `Papers.arxiv_2301_02144.lgpBooleanFunction`,
  `Papers.arxiv_2301_02144.IsLGPBooleanFunction`, `Papers.arxiv_2301_02144.hBitAt`,
  `Papers.arxiv_2301_02144.hBitAt_add_half_period`, `Papers.arxiv_2301_02144.lgp_phase_cancel`,
  `Papers.arxiv_2301_02144.lgp_phase_cancel_mul`: Lemma 3 (`\label{l3}`, Equation (10)
  `\label{eq:18}`).

## Source correspondence

* Section II-B, complex sequence $\Psi(f)$ (`lines 184–191`) ↔ `GBF`, `bitVecEquiv`,
  `InformationTheory.GolayComplementary.phaseRoot`,
  `InformationTheory.GolayComplementary.ebfComplexSeq`.
* Section II-B, Definition 5 (`lines 192–196`) ↔ `substVec`, `restrictGBF`, `restrictedGBFSeq`,
  `sum_restrictedGBFSeq`.
* Section II-B, graph of a quadratic GBF (`lines 200–202`) ↔ `gbfQuadCoeff`, `gbfGraph`,
  `restrictedGBFGraph`, `restrictedGBFGraph_zero_iso`.
* Section II-C, Definition 6 (`lines 204–210`) ↔ `monomialGBF`, `generalizedReedMullerCode`,
  `generalizedReedMullerCode_mono`.
* Section II-D, Lemma 3 `\label{l3}`, Equations (9)–(10) `\label{eq:18}` (`lines 259–270`) ↔
  `lgpBooleanFunction`, `IsLGPBooleanFunction`, `hBitAt`, `hBitAt_add_half_period`,
  `lgp_phase_cancel`, `lgp_phase_cancel_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02144

open scoped BigOperators
open PaperLib
open InformationTheory.GolayComplementary
  (phaseRoot pAryDigits ofPAryDigits ebfZModSeq ebfComplexSeq)

/-! ### Generalised Boolean Functions and Binary Vector Representation -/

/-- A generalised Boolean function (GBF) of $m$ binary variables taking values in $\mathbb{Z}_q$. -/
abbrev GBF (m q : ℕ) : Type := (Fin m → ZMod 2) → ZMod q

/-- Canonical equivalence between `Fin (2 ^ m)` and binary vectors `Fin m → ZMod 2`, built directly
on `InformationTheory.GolayComplementary.pAryDigits` and `ofPAryDigits`. -/
@[expose] def bitVecEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun j := pAryDigits 2 m j.val
  invFun x := ⟨ofPAryDigits 2 x,
    InformationTheory.GolayComplementary.ofPAryDigits_lt_pow (by decide) x⟩
  left_inv j := by
    ext
    exact InformationTheory.GolayComplementary.ofPAryDigits_pAryDigits (by decide) j.isLt
  right_inv x :=
    InformationTheory.GolayComplementary.pAryDigits_ofPAryDigits (by decide) x

@[simp]
theorem bitVecEquiv_apply (m : ℕ) (j : Fin (2 ^ m)) :
    bitVecEquiv m j = pAryDigits 2 m j.val :=
  rfl

@[simp]
theorem bitVecEquiv_symm_val (m : ℕ) (x : Fin m → ZMod 2) :
    ((bitVecEquiv m).symm x).val = ofPAryDigits 2 x :=
  rfl

/-- The lower $m$ coordinates of the $(m + n)$-bit binary representation of $j$ agree with the
$m$-bit binary representation of $j \bmod 2^m$. -/
theorem pAryDigits_castAdd (m n : ℕ) (j : ℕ) (α : Fin m) :
    pAryDigits 2 (m + n) j (Fin.castAdd n α) = pAryDigits 2 m (j % 2 ^ m) α := by
  simp only [InformationTheory.GolayComplementary.pAryDigits_apply, Fin.val_castAdd]
  have hpow : 2 ^ m = 2 ^ α.val * (2 * 2 ^ (m - α.val - 1)) := by
    have h1 : m = α.val + (1 + (m - α.val - 1)) := by omega
    conv_lhs => rw [h1]
    rw [Nat.pow_add, Nat.pow_add, pow_one]
  have hdiv : j / 2 ^ α.val =
      (j % 2 ^ m) / 2 ^ α.val + (j / 2 ^ m) * (2 * 2 ^ (m - α.val - 1)) := by
    conv_lhs => rw [← Nat.mod_add_div j (2 ^ m)]
    rw [hpow, mul_assoc (2 ^ α.val),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos α.val), mul_comm (2 * 2 ^ (m - α.val - 1))]
  rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero,
    add_zero]

/-- The upper $n$ coordinates of the $(m + n)$-bit binary representation of $j$ agree with the
$n$-bit binary representation of $\lfloor j / 2^m \rfloor$. -/
theorem pAryDigits_natAdd (m n : ℕ) (j : ℕ) (β : Fin n) :
    pAryDigits 2 (m + n) j (Fin.natAdd m β) = pAryDigits 2 n (j / 2 ^ m) β := by
  simp only [InformationTheory.GolayComplementary.pAryDigits_apply, Fin.val_natAdd, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]

/-- Flipping coordinate $r \in \mathrm{Fin}(m)$ of a binary vector $x \in \mathbb{Z}_2^m$ by adding
$1 \in \mathbb{Z}_2$. -/
def flipBit {m : ℕ} (r : Fin m) (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  Function.update x r (x r + 1)

theorem flipBit_def {m : ℕ} (r : Fin m) (x : Fin m → ZMod 2) :
    flipBit r x = Function.update x r (x r + 1) := by
  rfl

@[simp]
theorem flipBit_apply_self {m : ℕ} (r : Fin m) (x : Fin m → ZMod 2) :
    flipBit r x r = x r + 1 := by
  simp [flipBit]

@[simp]
theorem flipBit_apply_ne {m : ℕ} (r : Fin m) (x : Fin m → ZMod 2) {α : Fin m} (h : α ≠ r) :
    flipBit r x α = x α := by
  simp [flipBit, h]

@[simp]
theorem flipBit_self {m : ℕ} (r : Fin m) (x : Fin m → ZMod 2) :
    flipBit r (flipBit r x) = x := by
  ext α
  by_cases h : α = r
  · subst h
    simp only [flipBit_apply_self, add_assoc]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, add_zero]
  · simp [h]

private lemma zmod_two_val_add_one_int (b : ZMod 2) :
    ((b + 1).val : ℤ) = (b.val : ℤ) + (1 - 2 * (b.val : ℤ)) := by
  fin_cases b <;> rfl

/-- Flipping bit $r$ shifts the integer value `ofPAryDigits 2 x` by $(1 - 2 x_r) 2^r$. -/
theorem ofPAryDigits_flipBit_val {m : ℕ} (r : Fin m) (x : Fin m → ZMod 2) :
    (ofPAryDigits 2 (flipBit r x) : ℤ) =
      (ofPAryDigits 2 x : ℤ) + (1 - 2 * ((x r).val : ℤ)) * (2 ^ r.val : ℤ) := by
  have hupd :=
    InformationTheory.GolayComplementary.ofPAryDigits_update (p := 2) (by decide) x r (x r + 1)
  have hupdZ : (ofPAryDigits 2 (flipBit r x) : ℤ) + ((x r).val : ℤ) * (2 ^ r.val : ℤ) =
      (ofPAryDigits 2 x : ℤ) + ((x r + 1).val : ℤ) * (2 ^ r.val : ℤ) := by
    exact_mod_cast hupd
  rw [zmod_two_val_add_one_int] at hupdZ
  linarith

/-- If two binary vectors $x, y \in \mathbb{Z}_2^m$ agree at coordinate $r$, flipping bit $r$ in
both preserves their integer difference `ofPAryDigits 2 y - ofPAryDigits 2 x`. -/
theorem ofPAryDigits_flipBit_sub_ofPAryDigits_flipBit {m : ℕ} (r : Fin m) {x y : Fin m → ZMod 2}
    (hxy : x r = y r) :
    (ofPAryDigits 2 (flipBit r y) : ℤ) - (ofPAryDigits 2 (flipBit r x) : ℤ) =
      (ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ) := by
  rw [ofPAryDigits_flipBit_val r y, ofPAryDigits_flipBit_val r x, hxy]
  ring

/-! ### Phase Character Properties and Half-Period Scaling -/

theorem phaseRoot_zero (q : ℕ) : phaseRoot q 0 = 1 := by
  simp [InformationTheory.GolayComplementary.phaseRoot_apply]

/-- Every phase value $\omega^a$ satisfies $\omega^a \overline{\omega^a} = 1$. -/
theorem phaseRoot_mul_star_self {q : ℕ} (a : ZMod q) :
    phaseRoot q a * star (phaseRoot q a) = 1 := by
  have hn := InformationTheory.GolayComplementary.norm_phaseRoot q a
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- The half-period embedding $\mathbb{Z}_2 \to \mathbb{Z}_q$ sending $b \in \{0, 1\}$ to
$(q / 2) b$. -/
@[expose] def halfScale (q : ℕ) (b : ZMod 2) : ZMod q :=
  (((q / 2) * b.val : ℕ) : ZMod q)

theorem halfScale_def (q : ℕ) (b : ZMod 2) :
    halfScale q b = (((q / 2) * b.val : ℕ) : ZMod q) := by
  rfl

@[simp]
theorem halfScale_zero (q : ℕ) : halfScale q 0 = 0 := by
  simp [halfScale]

@[simp]
theorem halfScale_one (q : ℕ) : halfScale q 1 = ((q / 2 : ℕ) : ZMod q) := by
  rw [halfScale, ZMod.val_one, mul_one]

/-- For even $q$, `halfScale q` is an additive homomorphism $\mathbb{Z}_2 \to \mathbb{Z}_q$. -/
theorem halfScale_add {q : ℕ} (hq : Even q) (a b : ZMod 2) :
    halfScale q (a + b) = halfScale q a + halfScale q b := by
  fin_cases a <;> fin_cases b
  · change halfScale q 0 = halfScale q 0 + halfScale q 0; simp
  · change halfScale q 1 = halfScale q 0 + halfScale q 1; simp
  · change halfScale q 1 = halfScale q 1 + halfScale q 0; simp
  · change halfScale q 0 = halfScale q 1 + halfScale q 1
    simp only [halfScale_zero, halfScale_one, ← Nat.cast_add]
    obtain ⟨k, rfl⟩ := hq
    have hk : (k + k) / 2 + (k + k) / 2 = k + k := by omega
    rw [hk, ZMod.natCast_self]

/-- For even $q$, every element in the image of `halfScale q` is $2$-torsion in $\mathbb{Z}_q$. -/
theorem halfScale_neg {q : ℕ} (hq : Even q) (b : ZMod 2) :
    -halfScale q b = halfScale q b := by
  rw [neg_eq_iff_add_eq_zero, ← halfScale_add hq]
  have hb : b + b = 0 := by fin_cases b <;> rfl
  rw [hb, halfScale_zero]

/-- For even $q \ge 2$, `halfScale q` is injective into $\mathbb{Z}_q$ (in particular
`halfScale q b = 0 ↔ b = 0`). -/
theorem halfScale_eq_zero_iff {q : ℕ} (hq : Even q) (hq2 : 2 ≤ q) (b : ZMod 2) :
    halfScale q b = 0 ↔ b = 0 := by
  fin_cases b
  · change halfScale q 0 = 0 ↔ (0 : ZMod 2) = 0
    simp
  · change halfScale q 1 = 0 ↔ (1 : ZMod 2) = 0
    simp only [halfScale_one]
    constructor
    · intro h
      have hne : ((q / 2 : ℕ) : ZMod q) ≠ 0 := by
        intro hz
        have hdvd : q ∣ q / 2 := (ZMod.natCast_eq_zero_iff (q / 2) q).mp hz
        obtain ⟨k, rfl⟩ := hq
        have hk : 0 < k := by omega
        have hle : k + k ≤ (k + k) / 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      exact absurd h hne
    · intro h; exact absurd h (by decide)

/-- For even $q \ge 2$, the phase of $(q / 2) b \in \mathbb{Z}_q$ is $(-1)^b \in \{\pm 1\}$. -/
theorem phaseRoot_halfScale {q : ℕ} (hq : Even q) (hq2 : 2 ≤ q) (b : ZMod 2) :
    phaseRoot q (halfScale q b) = (-1 : ℂ) ^ b.val := by
  have : NeZero q := ⟨by omega⟩
  fin_cases b
  · change phaseRoot q (halfScale q 0) = (-1 : ℂ) ^ (0 : ZMod 2).val
    simp
  · change phaseRoot q (halfScale q 1) = (-1 : ℂ) ^ (1 : ZMod 2).val
    simp only [halfScale_one, ZMod.val_one, pow_one,
      InformationTheory.GolayComplementary.phaseRoot_apply]
    obtain ⟨k, rfl⟩ := hq
    have hk0 : 0 < k := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, ZMod.val_natCast_of_lt (by omega)]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((k + k : ℕ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
      push_cast
      have h2k : (k : ℂ) + (k : ℂ) = 2 * (k : ℂ) := by ring
      rw [h2k]
      field_simp
    rw [harg, Complex.exp_pi_mul_I]

@[simp]
theorem halfScale_two (b : ZMod 2) : halfScale 2 b = b := by
  fin_cases b <;> rfl

theorem phaseRoot_two (b : ZMod 2) : phaseRoot 2 b = (-1 : ℂ) ^ b.val := by
  rw [← halfScale_two b, phaseRoot_halfScale even_two (le_refl 2), halfScale_two]

/-! ### Definition 5: GBF Variable Restriction and Masked Sequence -/

/-- Substituting a prescribed vector $\mathbf{e} \in \mathbb{Z}_2^k$ into the coordinates
$J = (j_0, \dots, j_{k-1})$ of a binary vector $\mathbf{x} \in \mathbb{Z}_2^m$, leaving coordinates
outside $J$ unchanged. -/
noncomputable def substVec {m k : ℕ} (J : Fin k ↪ Fin m) (e : Fin k → ZMod 2)
    (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  Function.extend J e x

theorem substVec_def {m k : ℕ} (J : Fin k ↪ Fin m) (e : Fin k → ZMod 2) (x : Fin m → ZMod 2) :
    substVec J e x = Function.extend J e x := by
  rfl

@[simp]
theorem substVec_apply_map {m k : ℕ} (J : Fin k ↪ Fin m) (e : Fin k → ZMod 2)
    (x : Fin m → ZMod 2) (β : Fin k) :
    substVec J e x (J β) = e β :=
  J.injective.extend_apply e x β

theorem substVec_apply_of_forall_ne {m k : ℕ} (J : Fin k ↪ Fin m) (e : Fin k → ZMod 2)
    (x : Fin m → ZMod 2) {i : Fin m} (hi : ∀ β : Fin k, J β ≠ i) :
    substVec J e x i = x i :=
  Function.extend_apply' e x i (by simpa using hi)

/-- If $\mathbf{x}_J = \mathbf{e}$, substituting $\mathbf{e}$ on $J$ returns $\mathbf{x}$
unchanged. -/
theorem substVec_eq_self_of_eq {m k : ℕ} (J : Fin k ↪ Fin m) {e : Fin k → ZMod 2}
    {x : Fin m → ZMod 2} (h : (fun β ↦ x (J β)) = e) :
    substVec J e x = x := by
  subst h
  ext i
  by_cases hi : ∃ β : Fin k, J β = i
  · rcases hi with ⟨β, rfl⟩
    exact substVec_apply_map J (fun β ↦ x (J β)) x β
  · push Not at hi
    exact substVec_apply_of_forall_ne J (fun β ↦ x (J β)) x hi

/-- Definition 5: the restriction $f|_{\mathbf{x}_J = \mathbf{e}}$ of a GBF
$f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ obtained by substituting $x_{j_\beta} = e_\beta$ for all
$0 \le \beta < k$. -/
noncomputable def restrictGBF {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (e : Fin k → ZMod 2) : GBF m q :=
  fun x ↦ f (substVec J e x)

theorem restrictGBF_def {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m) (e : Fin k → ZMod 2) :
    restrictGBF f J e = fun x ↦ f (substVec J e x) := by
  rfl

@[simp, grind =]
theorem restrictGBF_apply {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m) (e : Fin k → ZMod 2)
    (x : Fin m → ZMod 2) :
    restrictGBF f J e x = f (substVec J e x) := by
  rfl

/-- Definition 5: the masked complex sequence $\Psi(f|_{\mathbf{x}_J = \mathbf{e}})$ of length
$2^m$, agreeing with $\Psi(f) = \mathrm{ebfComplexSeq}\ 2\ q\ m\ 2^m\ f$ at positions $i$
satisfying $i_{j_\beta} = e_\beta$ for all $0 \le \beta < k$ and zero elsewhere. -/
noncomputable def restrictedGBFSeq {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (e : Fin k → ZMod 2) : Fin (2 ^ m) → ℂ :=
  fun i ↦ if (fun β ↦ pAryDigits 2 m i.val (J β)) = e then ebfComplexSeq 2 q m (2 ^ m) f i else 0

theorem restrictedGBFSeq_def {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (e : Fin k → ZMod 2) :
    restrictedGBFSeq f J e =
      fun i ↦
        if (fun β ↦ pAryDigits 2 m i.val (J β)) = e then
          ebfComplexSeq 2 q m (2 ^ m) f i
        else 0 := by
  rfl

@[simp, grind =]
theorem restrictedGBFSeq_apply {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (e : Fin k → ZMod 2) (i : Fin (2 ^ m)) :
    restrictedGBFSeq f J e i =
      if (fun β ↦ pAryDigits 2 m i.val (J β)) = e then
        ebfComplexSeq 2 q m (2 ^ m) f i
      else 0 := by
  rfl

/-- At any index $i$ whose bits on $J$ match $\mathbf{e}$,
$\Psi(f|_{\mathbf{x}_J = \mathbf{e}})_i = \Psi(f)_i$. -/
theorem restrictedGBFSeq_apply_of_eq {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    {e : Fin k → ZMod 2} {i : Fin (2 ^ m)} (h : (fun β ↦ pAryDigits 2 m i.val (J β)) = e) :
    restrictedGBFSeq f J e i = ebfComplexSeq 2 q m (2 ^ m) f i := by
  simp only [restrictedGBFSeq_apply, h, ↓reduceIte]

/-- At any index $i$ whose bits on $J$ match $\mathbf{e}$, the masked sequence entry agrees with
the sequence of `restrictGBF f J e`. -/
theorem restrictedGBFSeq_apply_eq_ebfComplexSeq_restrictGBF {m k q : ℕ} (f : GBF m q)
    (J : Fin k ↪ Fin m) {e : Fin k → ZMod 2} {i : Fin (2 ^ m)}
    (h : (fun β ↦ pAryDigits 2 m i.val (J β)) = e) :
    restrictedGBFSeq f J e i = ebfComplexSeq 2 q m (2 ^ m) (restrictGBF f J e) i := by
  rw [restrictedGBFSeq_apply_of_eq f J h,
    InformationTheory.GolayComplementary.ebfComplexSeq_apply,
    InformationTheory.GolayComplementary.ebfComplexSeq_apply,
    InformationTheory.GolayComplementary.ebfZModSeq_apply,
    InformationTheory.GolayComplementary.ebfZModSeq_apply,
    restrictGBF_apply, substVec_eq_self_of_eq J h]

/-- At any index $i$ where some coordinate in $J$ differs from $\mathbf{e}$,
$\Psi(f|_{\mathbf{x}_J = \mathbf{e}})_i = 0$. -/
theorem restrictedGBFSeq_apply_of_exists_ne {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    {e : Fin k → ZMod 2} {i : Fin (2 ^ m)} (h : ∃ β : Fin k, pAryDigits 2 m i.val (J β) ≠ e β) :
    restrictedGBFSeq f J e i = 0 := by
  rcases h with ⟨β, hβ⟩
  have hne : (fun β ↦ pAryDigits 2 m i.val (J β)) ≠ e := fun heq ↦ hβ (congrFun heq β)
  simp only [restrictedGBFSeq_apply, hne, ↓reduceIte]

/-- Pointwise fiber partition of $\Psi(f)$ across all restriction vectors
$\mathbf{e} \in \{0, 1\}^k$. -/
theorem sum_restrictedGBFSeq_apply {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (i : Fin (2 ^ m)) :
    ∑ e : Fin k → ZMod 2, restrictedGBFSeq f J e i = ebfComplexSeq 2 q m (2 ^ m) f i := by
  simp only [restrictedGBFSeq_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The sequence $\Psi(f)$ decomposes as the sum of its masked restriction sequences
$\Psi(f|_{\mathbf{x}_J = \mathbf{e}})$ over all $\mathbf{e} \in \{0, 1\}^k$. -/
theorem sum_restrictedGBFSeq {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m) :
    (∑ e : Fin k → ZMod 2, restrictedGBFSeq f J e) = ebfComplexSeq 2 q m (2 ^ m) f := by
  ext i
  rw [Finset.sum_apply, sum_restrictedGBFSeq_apply]

/-! ### Graph of a Quadratic Generalised Boolean Function -/

/-- The standard basis binary vector $e_u \in \mathbb{Z}_2^m$ with $1$ at coordinate $u$ and $0$
elsewhere. -/
def basisVec {m : ℕ} (u : Fin m) : Fin m → ZMod 2 :=
  fun i ↦ if i = u then 1 else 0

theorem basisVec_def {m : ℕ} (u : Fin m) :
    basisVec u = fun i ↦ if i = u then 1 else 0 := by
  rfl

@[simp, grind =]
theorem basisVec_apply {m : ℕ} (u i : Fin m) :
    basisVec u i = if i = u then 1 else 0 := by
  rfl

/-- Second-order discrete difference $f(e_u + e_v) - f(e_u) - f(e_v) + f(0) \in \mathbb{Z}_q$ of a
GBF $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$. For any quadratic GBF
$f(x) = \sum_{a < b} q_{ab} x_a x_b + \sum_a l_a x_a + c$ and distinct $u \ne v$, this recovers
the exact quadratic coefficient $q_{\min(u, v), \max(u, v)}$. -/
def gbfQuadCoeff {m q : ℕ} (f : GBF m q) (u v : Fin m) : ZMod q :=
  f (basisVec u + basisVec v) - f (basisVec u) - f (basisVec v) + f 0

theorem gbfQuadCoeff_def {m q : ℕ} (f : GBF m q) (u v : Fin m) :
    gbfQuadCoeff f u v = f (basisVec u + basisVec v) - f (basisVec u) - f (basisVec v) + f 0 := by
  rfl

/-- Symmetry of `gbfQuadCoeff` in its two coordinate arguments. -/
theorem gbfQuadCoeff_comm {m q : ℕ} (f : GBF m q) (u v : Fin m) :
    gbfQuadCoeff f u v = gbfQuadCoeff f v u := by
  rw [gbfQuadCoeff_def, gbfQuadCoeff_def, add_comm (basisVec u) (basisVec v)]
  ring

/-- Additivity of `gbfQuadCoeff` in the GBF argument. -/
theorem gbfQuadCoeff_add {m q : ℕ} (f g : GBF m q) (u v : Fin m) :
    gbfQuadCoeff (f + g) u v = gbfQuadCoeff f u v + gbfQuadCoeff g u v := by
  simp only [gbfQuadCoeff_def, Pi.add_apply]
  ring

/-- `gbfQuadCoeff` vanishes on constant GBFs. -/
@[simp]
theorem gbfQuadCoeff_const {m q : ℕ} (c : ZMod q) (u v : Fin m) :
    gbfQuadCoeff (fun _ : Fin m → ZMod 2 ↦ c) u v = 0 := by
  simp [gbfQuadCoeff_def]

/-- `gbfQuadCoeff` vanishes on every linear monomial $c \cdot x_a$ when $u \ne v$. -/
theorem gbfQuadCoeff_linear {m q : ℕ} (c : ZMod q) (a : Fin m) {u v : Fin m} (huv : u ≠ v) :
    gbfQuadCoeff (fun x : Fin m → ZMod 2 ↦ c * ((x a).val : ZMod q)) u v = 0 := by
  rw [gbfQuadCoeff_def]
  simp only [Pi.add_apply, basisVec_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
    add_zero]
  by_cases hau : a = u
  · subst hau
    have hav : a ≠ v := huv
    simp [hav]
  · by_cases hav : a = v
    · subst hav
      simp [hau]
    · simp [hau, hav]

/-- On a single quadratic monomial $c \cdot x_a x_b$ ($a \ne b$), `gbfQuadCoeff` at distinct
$u \ne v$ equals $c$ when $\{u, v\} = \{a, b\}$ and $0$ otherwise. -/
theorem gbfQuadCoeff_quad {m q : ℕ} (c : ZMod q) {a b : Fin m} (hab : a ≠ b)
    {u v : Fin m} (huv : u ≠ v) :
    gbfQuadCoeff (fun x : Fin m → ZMod 2 ↦ c * ((x a).val : ZMod q) * ((x b).val : ZMod q)) u v =
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then c else 0 := by
  rw [gbfQuadCoeff_def]
  simp only [Pi.add_apply, basisVec_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
    add_zero]
  by_cases hua : u = a
  · subst hua
    by_cases hvb : v = b
    · subst hvb
      simp [huv, huv.symm, ZMod.val_one]
    · have hba : b ≠ u := hab.symm
      have hbv : b ≠ v := fun h ↦ hvb h.symm
      simp [huv, hba, hbv, hvb, hab]
  · by_cases hub : u = b
    · subst hub
      by_cases hva : v = a
      · subst hva
        simp [huv, huv.symm, ZMod.val_one]
      · have hau : a ≠ u := hab
        have hav : a ≠ v := fun h ↦ hva h.symm
        simp [huv, hau, hav, hva, hab.symm]
    · have hau : a ≠ u := fun h ↦ hua h.symm
      have hbu : b ≠ u := fun h ↦ hub h.symm
      by_cases hva : v = a
      · subst hva
        have hbv : b ≠ v := hab.symm
        simp [hau, hbu, hbv, hua, hub]
      · have hav : a ≠ v := fun h ↦ hva h.symm
        simp [hau, hbu, hav, hua, hub]

/-- The undirected graph $G(f)$ of a GBF $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ on vertex set
$\{0, \dots, m - 1\}$, joining distinct $u \ne v$ when `gbfQuadCoeff f u v ≠ 0`. -/
def gbfGraph {m q : ℕ} (f : GBF m q) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ gbfQuadCoeff f u v ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [gbfQuadCoeff_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem gbfGraph_adj {m q : ℕ} (f : GBF m q) (u v : Fin m) :
    (gbfGraph f).Adj u v ↔ u ≠ v ∧ gbfQuadCoeff f u v ≠ 0 := by
  rfl

/-- Section II-B: the undirected graph $G(f|_{\mathbf{x}_J = \mathbf{e}})$ on the unrestricted
vertex set $V = \{0, \dots, m - 1\} \setminus \mathrm{range}(J)$, obtained as the induced subgraph
of `gbfGraph (restrictGBF f J e)` on $V$. -/
noncomputable def restrictedGBFGraph {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (e : Fin k → ZMod 2) : SimpleGraph {v : Fin m // v ∉ Set.range J} where
  Adj u v := u.1 ≠ v.1 ∧ gbfQuadCoeff (restrictGBF f J e) u.1 v.1 ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [gbfQuadCoeff_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem restrictedGBFGraph_adj {m k q : ℕ} (f : GBF m q) (J : Fin k ↪ Fin m)
    (e : Fin k → ZMod 2) (u v : {v : Fin m // v ∉ Set.range J}) :
    (restrictedGBFGraph f J e).Adj u v ↔
      u.1 ≠ v.1 ∧ gbfQuadCoeff (restrictGBF f J e) u.1 v.1 ≠ 0 := by
  rfl

/-- Section II-B (line 202): for $k = 0$ ($J = \emptyset$), the graph
$G(f|_{\mathbf{x}_J = \mathbf{e}})$ is canonically isomorphic to $G(f)$. -/
noncomputable def restrictedGBFGraph_zero_iso {m q : ℕ} (f : GBF m q) (J : Fin 0 ↪ Fin m)
    (e : Fin 0 → ZMod 2) :
    restrictedGBFGraph f J e ≃g gbfGraph f where
  toFun v := v.1
  invFun v := ⟨v, by rintro ⟨i, _⟩; exact Fin.elim0 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    have hrest : restrictGBF f J e = f := by
      ext x
      rw [restrictGBF_apply]
      congr 1
      exact substVec_eq_self_of_eq J (funext fun i ↦ Fin.elim0 i)
    simp [hrest]

/-! ### Definition 6: Generalized Reed–Muller Code $RM_q(r; m)$ -/

/-- The multilinear monomial GBF $\prod_{i \in S} x_i : \mathbb{Z}_2^m \to \mathbb{Z}_q$ of degree
$|S|$ associated with a variable subset $S \subseteq \{0, 1, \dots, m - 1\}$. -/
def monomialGBF (m q : ℕ) (S : Finset (Fin m)) : GBF m q :=
  fun x ↦ ∏ i ∈ S, ((x i).val : ZMod q)

theorem monomialGBF_def (m q : ℕ) (S : Finset (Fin m)) :
    monomialGBF m q S = fun x ↦ ∏ i ∈ S, ((x i).val : ZMod q) := by
  rfl

@[simp, grind =]
theorem monomialGBF_apply (m q : ℕ) (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    monomialGBF m q S x = ∏ i ∈ S, ((x i).val : ZMod q) := by
  rfl

/-- The empty-support monomial GBF evaluates identically to $1$. -/
theorem monomialGBF_empty (m q : ℕ) (x : Fin m → ZMod 2) :
    monomialGBF m q ∅ x = 1 := by
  simp [monomialGBF]

/-- A singleton-support monomial GBF evaluates to the coordinate $x_i$ in $\mathbb{Z}_q$. -/
theorem monomialGBF_singleton (m q : ℕ) (i : Fin m) (x : Fin m → ZMod 2) :
    monomialGBF m q {i} x = ((x i).val : ZMod q) := by
  simp [monomialGBF]

/-- A two-element-support monomial GBF evaluates to the product $x_i x_j$ in $\mathbb{Z}_q$. -/
theorem monomialGBF_pair (m q : ℕ) {i j : Fin m} (hij : i ≠ j) (x : Fin m → ZMod 2) :
    monomialGBF m q {i, j} x = ((x i).val : ZMod q) * ((x j).val : ZMod q) := by
  simp [monomialGBF, Finset.prod_pair hij]

/-- Definition 6: the $r$-th order generalized Reed–Muller code $RM_q(r; m)$ over $\mathbb{Z}_q$,
defined as the $\mathbb{Z}_q$-submodule of $\mathbb{Z}_q^{2^m}$ generated by the evaluation
sequences `ebfZModSeq 2 q m (2 ^ m)` of all multilinear monomials in $x_0, \dots, x_{m-1}$ of
degree at most $r$. -/
def generalizedReedMullerCode (q r m : ℕ) : Submodule (ZMod q) (Fin (2 ^ m) → ZMod q) :=
  Submodule.span (ZMod q)
    {v | ∃ S : Finset (Fin m), S.card ≤ r ∧ v = ebfZModSeq 2 q m (2 ^ m) (monomialGBF m q S)}

theorem generalizedReedMullerCode_def (q r m : ℕ) :
    generalizedReedMullerCode q r m =
      Submodule.span (ZMod q)
        {v | ∃ S : Finset (Fin m),
          S.card ≤ r ∧ v = ebfZModSeq 2 q m (2 ^ m) (monomialGBF m q S)} := by
  rfl

/-- The evaluation vector of any monomial of degree $|S| \le r$ belongs to $RM_q(r; m)$. -/
theorem ebfZModSeq_monomialGBF_mem_generalizedReedMullerCode {q r m : ℕ} {S : Finset (Fin m)}
    (hS : S.card ≤ r) :
    ebfZModSeq 2 q m (2 ^ m) (monomialGBF m q S) ∈ generalizedReedMullerCode q r m :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Generalized Reed–Muller codes are nested by order: $RM_q(r_1; m) \subseteq RM_q(r_2; m)$
whenever $r_1 \le r_2$. -/
theorem generalizedReedMullerCode_mono {q m r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    generalizedReedMullerCode q r₁ m ≤ generalizedReedMullerCode q r₂ m := by
  refine Submodule.span_mono ?_
  rintro v ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans hr, rfl⟩

/-- The constant-one evaluation sequence ($S = \emptyset$) belongs to $RM_q(1; m)$. -/
theorem ebfZModSeq_monomialGBF_empty_mem_generalizedReedMullerCode_one (q m : ℕ) :
    ebfZModSeq 2 q m (2 ^ m) (monomialGBF m q ∅) ∈ generalizedReedMullerCode q 1 m :=
  ebfZModSeq_monomialGBF_mem_generalizedReedMullerCode (by simp)

/-- Every linear monomial evaluation sequence ($S = \{i\}$) belongs to $RM_q(1; m)$. -/
theorem ebfZModSeq_monomialGBF_singleton_mem_generalizedReedMullerCode_one (q m : ℕ) (i : Fin m) :
    ebfZModSeq 2 q m (2 ^ m) (monomialGBF m q {i}) ∈ generalizedReedMullerCode q 1 m :=
  ebfZModSeq_monomialGBF_mem_generalizedReedMullerCode (by simp)

/-- Every quadratic monomial evaluation sequence ($S = \{i, j\}$) belongs to $RM_q(2; m)$. -/
theorem ebfZModSeq_monomialGBF_pair_mem_generalizedReedMullerCode_two (q m : ℕ) (i j : Fin m) :
    ebfZModSeq 2 q m (2 ^ m) (monomialGBF m q {i, j}) ∈ generalizedReedMullerCode q 2 m :=
  ebfZModSeq_monomialGBF_mem_generalizedReedMullerCode Finset.card_le_two

/-! ### Lemma 3: Liu–Guan–Parampalli Boolean Function and Half-Period Phase Cancellation -/

/-- The Liu–Guan–Parampalli Boolean function $h : \mathbb{Z}_2^{k+2} \to \mathbb{Z}_2$ on $k + 2$
binary variables $x_0, x_1, \dots, x_{k+1}$:
$$h(x_0, \dots, x_{k+1}) = \sum_{\beta=1}^{k+1} c_\beta x_\beta x_0
  + \sum_{1 \le \mu < \nu \le k} d_{\mu \nu} x_\mu x_\nu
  + \sum_{\alpha=0}^{k+1} e_\alpha x_\alpha + e'.$$ -/
@[expose] def lgpBooleanFunction {k : ℕ} (c : Fin (k + 1) → ZMod 2) (d : Fin k → Fin k → ZMod 2)
    (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2) : GBF (k + 2) 2 :=
  fun x ↦
    (∑ β : Fin (k + 1), c β * x ⟨β.val + 1, by omega⟩ * x ⟨0, by omega⟩) +
      (∑ μ : Fin k, ∑ ν : Fin k,
        if μ.val < ν.val then
          d μ ν * x ⟨μ.val + 1, by omega⟩ * x ⟨ν.val + 1, by omega⟩
        else 0) +
      (∑ α : Fin (k + 2), e α * x α) + e'

theorem lgpBooleanFunction_def {k : ℕ} (c : Fin (k + 1) → ZMod 2) (d : Fin k → Fin k → ZMod 2)
    (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2) :
    lgpBooleanFunction c d e e' =
      fun x ↦
        (∑ β : Fin (k + 1), c β * x ⟨β.val + 1, by omega⟩ * x ⟨0, by omega⟩) +
          (∑ μ : Fin k, ∑ ν : Fin k,
            if μ.val < ν.val then
              d μ ν * x ⟨μ.val + 1, by omega⟩ * x ⟨ν.val + 1, by omega⟩
            else 0) +
          (∑ α : Fin (k + 2), e α * x α) + e' := by
  rfl

@[simp, grind =]
theorem lgpBooleanFunction_apply {k : ℕ} (c : Fin (k + 1) → ZMod 2) (d : Fin k → Fin k → ZMod 2)
    (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2) (x : Fin (k + 2) → ZMod 2) :
    lgpBooleanFunction c d e e' x =
      (∑ β : Fin (k + 1), c β * x ⟨β.val + 1, by omega⟩ * x ⟨0, by omega⟩) +
        (∑ μ : Fin k, ∑ ν : Fin k,
          if μ.val < ν.val then
            d μ ν * x ⟨μ.val + 1, by omega⟩ * x ⟨ν.val + 1, by omega⟩
          else 0) +
        (∑ α : Fin (k + 2), e α * x α) + e' := by
  rfl

/-- Predicate characterizing a Boolean function $h : \mathbb{Z}_2^{k+2} \to \mathbb{Z}_2$ of the
Liu–Guan–Parampalli form with leading cross-term coefficient $c_{k+1} = 1$. -/
def IsLGPBooleanFunction {k : ℕ} (h : GBF (k + 2) 2) : Prop :=
  ∃ (c : Fin (k + 1) → ZMod 2) (d : Fin k → Fin k → ZMod 2)
    (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2),
    c ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ h = lgpBooleanFunction c d e e'

theorem isLGPBooleanFunction_iff {k : ℕ} (h : GBF (k + 2) 2) :
    IsLGPBooleanFunction h ↔
      ∃ (c : Fin (k + 1) → ZMod 2) (d : Fin k → Fin k → ZMod 2)
        (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2),
        c ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ h = lgpBooleanFunction c d e e' := by
  rfl

/-- Evaluation $h_\tau \in \mathbb{Z}_2$ of a Boolean function
$h : \mathbb{Z}_2^{k+2} \to \mathbb{Z}_2$ at index $\tau \bmod 2^{k+2}$. -/
@[expose] def hBitAt {k : ℕ} (h : GBF (k + 2) 2) (τ : ℕ) : ZMod 2 :=
  h (pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2)))

theorem hBitAt_def {k : ℕ} (h : GBF (k + 2) 2) (τ : ℕ) :
    hBitAt h τ = h (pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2))) := by
  rfl

@[simp]
theorem hBitAt_mod {k : ℕ} (h : GBF (k + 2) 2) (τ : ℕ) :
    hBitAt h (τ % 2 ^ (k + 2)) = hBitAt h τ := by
  simp [hBitAt]

/-- Shifting an index $\tau \in \mathbb{N}$ by the half-period $2^{k+1}$ modulo $2^{k+2}$ flips
the most significant bit $x_{k+1}$ and preserves all lower bits $x_0, \dots, x_k$. -/
theorem pAryDigits_add_half_period_mod (k τ : ℕ) :
    pAryDigits 2 (k + 2) ((τ + 2 ^ (k + 1)) % 2 ^ (k + 2)) =
      flipBit (Fin.last (k + 1)) (pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2))) := by
  have hdiv_mod : ∀ (n : ℕ) (α : Fin (k + 2)),
      pAryDigits 2 (k + 2) (n % 2 ^ (k + 2)) α = pAryDigits 2 (k + 2) n α := by
    intro n α
    simpa [Fin.castAdd_zero] using (pAryDigits_castAdd (k + 2) 0 n α).symm
  ext α
  by_cases hα : α = Fin.last (k + 1)
  · subst hα
    rw [flipBit_apply_self, hdiv_mod (τ + 2 ^ (k + 1)), hdiv_mod τ,
      InformationTheory.GolayComplementary.pAryDigits_apply,
      InformationTheory.GolayComplementary.pAryDigits_apply]
    simp only [Fin.val_last]
    rw [Nat.add_div_right _ (Nat.two_pow_pos (k + 1)), Nat.cast_add, Nat.cast_one]
  · rw [flipBit_apply_ne _ _ hα, hdiv_mod (τ + 2 ^ (k + 1)), hdiv_mod τ,
      InformationTheory.GolayComplementary.pAryDigits_apply,
      InformationTheory.GolayComplementary.pAryDigits_apply]
    have hlt : α.val < k + 1 := by
      have hne : α.val ≠ k + 1 := fun hval ↦ hα (Fin.ext hval)
      omega
    have hpow : 2 ^ (k + 1) = 2 ^ α.val * (2 * 2 ^ (k - α.val)) := by
      have h1 : k + 1 = α.val + (1 + (k - α.val)) := by omega
      conv_lhs => rw [h1]
      rw [Nat.pow_add, Nat.pow_add, pow_one]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos α.val), Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero]

/-- Flipping the highest variable $x_{k+1}$ in a Liu–Guan–Parampalli Boolean function with
$c_{k+1} = 1$ shifts its value in $\mathbb{Z}_2$ by $x_0 + e_{k+1}$. -/
theorem lgpBooleanFunction_flipBit_last {k : ℕ} (c : Fin (k + 1) → ZMod 2)
    (d : Fin k → Fin k → ZMod 2) (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2)
    (hc : c ⟨k, Nat.lt_succ_self k⟩ = 1) (x : Fin (k + 2) → ZMod 2) :
    lgpBooleanFunction c d e e' (flipBit (Fin.last (k + 1)) x) =
      lgpBooleanFunction c d e e' x + x ⟨0, by omega⟩ + e (Fin.last (k + 1)) := by
  simp only [lgpBooleanFunction_apply]
  have hx0 : flipBit (Fin.last (k + 1)) x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
    refine flipBit_apply_ne _ _ ?_
    intro h
    have hval : (0 : ℕ) = k + 1 := congrArg Fin.val h
    omega
  have hsum1 :
      (∑ β : Fin (k + 1),
        c β * flipBit (Fin.last (k + 1)) x ⟨β.val + 1, by omega⟩ *
          flipBit (Fin.last (k + 1)) x ⟨0, by omega⟩) =
        (∑ β : Fin (k + 1), c β * x ⟨β.val + 1, by omega⟩ * x ⟨0, by omega⟩) +
          x ⟨0, by omega⟩ := by
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ i : Fin k,
          c i.castSucc * flipBit (Fin.last (k + 1)) x ⟨i.castSucc.val + 1, by omega⟩ *
            flipBit (Fin.last (k + 1)) x ⟨0, by omega⟩) =
          ∑ i : Fin k,
            c i.castSucc * x ⟨i.castSucc.val + 1, by omega⟩ * x ⟨0, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (⟨i.castSucc.val + 1, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
        intro h
        have hval : i.val + 1 = k + 1 := congrArg Fin.val h
        omega
      rw [flipBit_apply_ne _ _ hi, hx0]
    have hlast_idx :
        (⟨(Fin.last k).val + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
      ext; simp
    have hck : c (Fin.last k) = 1 := hc
    rw [hinit, hlast_idx, flipBit_apply_self, hx0, hck]
    ring
  have hsum2 :
      (∑ μ : Fin k, ∑ ν : Fin k,
        if μ.val < ν.val then
          d μ ν * flipBit (Fin.last (k + 1)) x ⟨μ.val + 1, by omega⟩ *
            flipBit (Fin.last (k + 1)) x ⟨ν.val + 1, by omega⟩
        else 0) =
        ∑ μ : Fin k, ∑ ν : Fin k,
          if μ.val < ν.val then
            d μ ν * x ⟨μ.val + 1, by omega⟩ * x ⟨ν.val + 1, by omega⟩
          else 0 := by
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have hμ : (⟨μ.val + 1, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have hval : μ.val + 1 = k + 1 := congrArg Fin.val h; omega
    have hν : (⟨ν.val + 1, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have hval : ν.val + 1 = k + 1 := congrArg Fin.val h; omega
    rw [flipBit_apply_ne _ _ hμ, flipBit_apply_ne _ _ hν]
  have hsum3 :
      (∑ α : Fin (k + 2), e α * flipBit (Fin.last (k + 1)) x α) =
        (∑ α : Fin (k + 2), e α * x α) + e (Fin.last (k + 1)) := by
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ i : Fin (k + 1), e i.castSucc * flipBit (Fin.last (k + 1)) x i.castSucc) =
          ∑ i : Fin (k + 1), e i.castSucc * x i.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [flipBit_apply_ne _ _ (Fin.castSucc_ne_last i)]
    rw [hinit, flipBit_apply_self]
    ring
  rw [hsum1, hsum2, hsum3]
  ring

private lemma pAryDigits_zero_coord_mod (k τ : ℕ) :
    pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2)) ⟨0, by omega⟩ = (τ : ZMod 2) := by
  rw [InformationTheory.GolayComplementary.pAryDigits_apply]
  simp only [pow_zero, Nat.div_one]
  have hdvd : 2 ∣ 2 ^ (k + 2) := ⟨2 ^ (k + 1), by rw [Nat.pow_succ, mul_comm]⟩
  rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd τ hdvd, ZMod.natCast_mod]

/-- In $\mathbb{Z}_2$, the consecutive pair sum $h_\tau + h_{\tau+1}$ of a Liu–Guan–Parampalli
Boolean function flips by $+1$ under a half-period shift $\tau \mapsto \tau + 2^{k+1}$ modulo
$2^{k+2}$. -/
theorem hBitAt_add_half_period {k : ℕ} {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h)
    (τ : ℕ) :
    hBitAt h (τ + 2 ^ (k + 1)) + hBitAt h (τ + 1 + 2 ^ (k + 1)) =
      hBitAt h τ + hBitAt h (τ + 1) + 1 := by
  rcases hh with ⟨c, d, e, e', hc, rfl⟩
  simp only [hBitAt_def, pAryDigits_add_half_period_mod,
    lgpBooleanFunction_flipBit_last c d e e' hc, pAryDigits_zero_coord_mod, Nat.cast_add,
    Nat.cast_one]
  have htwo : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> rfl
  calc
    (lgpBooleanFunction c d e e' (pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2))) +
        (τ : ZMod 2) + e (Fin.last (k + 1))) +
      (lgpBooleanFunction c d e e' (pAryDigits 2 (k + 2) ((τ + 1) % 2 ^ (k + 2))) +
        ((τ : ZMod 2) + 1) + e (Fin.last (k + 1))) =
      lgpBooleanFunction c d e e' (pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2))) +
        lgpBooleanFunction c d e e' (pAryDigits 2 (k + 2) ((τ + 1) % 2 ^ (k + 2))) +
        1 + ((τ : ZMod 2) + (τ : ZMod 2)) + (e (Fin.last (k + 1)) + e (Fin.last (k + 1))) := by
      ring
    _ = lgpBooleanFunction c d e e' (pAryDigits 2 (k + 2) (τ % 2 ^ (k + 2))) +
        lgpBooleanFunction c d e e' (pAryDigits 2 (k + 2) ((τ + 1) % 2 ^ (k + 2))) + 1 := by
      rw [htwo (τ : ZMod 2), htwo (e (Fin.last (k + 1))), add_zero, add_zero]

private lemma neg_one_pow_val_add_neg_one_pow_add_one_val (z : ZMod 2) :
    (-1 : ℂ) ^ z.val + (-1 : ℂ) ^ (z + 1).val = 0 := by
  fin_cases z
  · change (-1 : ℂ) ^ (0 : ZMod 2).val + (-1 : ℂ) ^ (1 : ZMod 2).val = 0
    simp [ZMod.val_one]
  · change (-1 : ℂ) ^ (1 : ZMod 2).val + (-1 : ℂ) ^ (0 : ZMod 2).val = 0
    simp [ZMod.val_one]

private lemma neg_one_pow_add_val (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [← phaseRoot_two, ← phaseRoot_two, ← phaseRoot_two,
    InformationTheory.GolayComplementary.phaseRoot_add]

/-- Lemma 3 (`\label{l3}`, Equation (10) `\label{eq:18}`): for any Liu–Guan–Parampalli Boolean
function $h$ on $k + 2$ variables and any shift $\tau \in \mathbb{N}$ (in particular
$0 \le \tau \le 2^{k+1} - 1$),
$$(-1)^{h_\tau + h_{\tau + 1}} + (-1)^{h_{\tau + 2^{k+1}} + h_{\tau + 1 + 2^{k+1}}} = 0$$
with subscripts taken modulo $2^{k+2}$. -/
theorem lgp_phase_cancel {k : ℕ} {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (τ : ℕ) :
    (-1 : ℂ) ^ (hBitAt h τ + hBitAt h (τ + 1)).val +
      (-1 : ℂ) ^ (hBitAt h (τ + 2 ^ (k + 1)) + hBitAt h (τ + 1 + 2 ^ (k + 1))).val = 0 := by
  rw [hBitAt_add_half_period hh τ]
  exact neg_one_pow_val_add_neg_one_pow_add_one_val (hBitAt h τ + hBitAt h (τ + 1))

/-- Multiplicative form of Lemma 3:
$$(-1)^{h_\tau}(-1)^{h_{\tau+1}} + (-1)^{h_{\tau+2^{k+1}}}(-1)^{h_{\tau+1+2^{k+1}}} = 0.$$ -/
theorem lgp_phase_cancel_mul {k : ℕ} {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h)
    (τ : ℕ) :
    (-1 : ℂ) ^ (hBitAt h τ).val * (-1 : ℂ) ^ (hBitAt h (τ + 1)).val +
      (-1 : ℂ) ^ (hBitAt h (τ + 2 ^ (k + 1))).val *
        (-1 : ℂ) ^ (hBitAt h (τ + 1 + 2 ^ (k + 1))).val = 0 := by
  rw [← neg_one_pow_add_val, ← neg_one_pow_add_val]
  exact lgp_phase_cancel hh τ

end Papers.arxiv_2301_02144
