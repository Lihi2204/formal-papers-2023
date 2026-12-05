module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N Bhat, Cristian Cobeli,
   Alexandru Zaharescu, "On Quasi-Periodicity in Proth-Gilbreath Triangles", arXiv:2307.11776,
   https://arxiv.org/abs/2307.11776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11776.FibonacciAndIntro
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separability of Trinomials and Mersenne Power-Series Representations

This module formalizes Section 4 (`\label{SectionFP}`, lines 1154--1249) of Raghavendra N. Bhat,
Cristian Cobeli, and Alexandru Zaharescu, *On Quasi-Periodicity in Proth-Gilbreath Triangles*
(`arXiv:2307.11776v1`, `ACR_periodicity_arxiv.tex`):

1. **Separability of trinomials over $\mathbb{F}_2$**: proof that
   $f_r(X) = X^r + X + 1 \in \mathbb{F}_2[X]$ has no roots in $\mathbb{F}_2$ for $r \ge 2$, is
   separable for every $r \in \mathbb{N}$, and therefore has pairwise distinct roots in every field
   extension of $\mathbb{F}_2$ (and likewise for the reciprocal trinomial $X^r(1 + X) + 1$ when
   $r \ge 1$).
2. **Splitting-field Mersenne divisibility**: for any
   separable polynomial $p \in \mathbb{F}_2[X]$ with $p(0) = 1$, its splitting field $K$ over
   $\mathbb{F}_2$ has degree $d = [K : \mathbb{F}_2] \ge 1$ and cardinality $2^d$, every root
   $\eta \in K$ satisfies $\eta^{2^d - 1} = 1$, and $p(X)$ divides $X^{2^d - 1} - 1$ in
   $\mathbb{F}_2[X]$.
3. **Mersenne power-series theorem**:
   - **Forward implication (`theoremSeries_forward`)**: every fixed point $\balpha \in
     \mathcal{L}_2$ of $\widehat{\Psi}$ admits $d \ge 1$ and $G(X) \in \mathbb{F}_2[X]$ with
     $\phi(\balpha) = G(X) / (1 - X^{2^d - 1}) = G(X) \sum_{m \ge 0} X^{m(2^d - 1)}$.
   - **Counterexample & literal disproof (`not_theoremSeries_literal_iff`,
     `not_mersenneGeomSeries_coeff_typo`)**: the unrestricted converse stated on lines 1230 and
     1238--1246 fails (e.g. for $\balpha = (1, 1, 1, \dots)$ with $d = 1$, $G = 1$, where
     $\Psi(\balpha) = (0, 0, 0, \dots) \not\asymp \balpha$), and the displayed geometric term
     $X^{2(2^d - 2)}$ on line 1245 is a misprint for $X^{2(2^d - 1)}$; see `## Formalization Notes`
     in `Papers/arxiv_2307_11776/README.md`.
   - **Sharp repaired biconditional (`theoremSeries_repaired`)**: restoring the cofactor relation
     $G(X) = P(X) H(X)$ from `\eqref{eqfH}`--`\eqref{eqphiG1}` yields the exact `iff`
     characterization of fixed points in $\mathcal{L}_2$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `trinomialPoly`, `recipTrinomialPoly`, `trinomialPoly_eval_ne_zero`,
  `separable_trinomialPoly`, `lemmaRoots`, `separable_recipTrinomialPoly`.
- `dvd_X_pow_mersenne_sub_one_of_separable`, `trinomialPoly_dvd_X_pow_mersenne_sub_one`,
  `recipTrinomialPoly_dvd_X_pow_mersenne_sub_one`.
- `mersenneGeomSeries`, `coeff_mersenneGeomSeries`, `one_sub_X_pow_mersenne_mul_mersenneGeomSeries`,
  `theoremSeries_forward`, `allOnesSeq`, `not_isPGFixedPoint_allOnesSeq`,
  `not_theoremSeries_literal_iff`, `theoremSeries_nonvacuous`,
  `not_mersenneGeomSeries_coeff_typo`, `theoremSeries_repaired`.

## Source correspondence

- `ACR_periodicity_arxiv.tex`:
  - Section 4 (`\label{SectionFP}`, lines 1155--1173): `trinomialPoly`,
    `trinomialPoly_eval_ne_zero`.
  - `\label{LemmaRoots}` (lines 1177--1208): `separable_trinomialPoly`, `lemmaRoots`.
  - Equations `\label{eqPowerOfRoots}`, `\label{eqfH}` (lines 1170--1218):
    `dvd_X_pow_mersenne_sub_one_of_separable`, `trinomialPoly_dvd_X_pow_mersenne_sub_one`,
    `recipTrinomialPoly_dvd_X_pow_mersenne_sub_one`.
  - `\label{TheoremSeries}` (lines 1220--1248): `mersenneGeomSeries`, `theoremSeries_forward`,
    `not_theoremSeries_literal_iff`, `theoremSeries_nonvacuous`,
    `not_mersenneGeomSeries_coeff_typo`, `theoremSeries_repaired`.

## Formalization notes

In `\label{TheoremSeries}` (lines 1237--1248, following line 1230), quantifying over an arbitrary
polynomial $G(X) \in \mathbb{F}_2[X]$ without retaining the cofactor divisibility $G(X) = P(X) H(X)$
from `\eqref{eqfH}`--`\eqref{eqphiG1}` makes the reverse ("if") direction false: for $d = 1$ and
$G(X) = 1$, $\balpha = (1, 1, 1, \dots)$ satisfies $\phi(\balpha) = 1 / (1 - X^{2^1 - 1})$ yet
$\Psi(\balpha) = (0, 0, 0, \dots) \not\asymp \balpha$ (`not_theoremSeries_literal_iff`). In
addition, the third term in the displayed expansion on line 1245 writes $X^{2(2^d - 2)}$ in place
of $X^{2(2^d - 1)}$ (`not_mersenneGeomSeries_coeff_typo`). Both items are documented under
`## Formalization Notes` in `Papers/arxiv_2307_11776/README.md` and repaired in
`theoremSeries_forward` and `theoremSeries_repaired`.
-/

public section

namespace Papers.arxiv_2307_11776

open Finset PaperLib
open scoped PowerSeries

local notation "AlgebraicGeometry.IsPolySeries" =>
  PaperLib.AlgebraicGeometry.TangentPositivity.IsPolySeries

/-! ### 1. Separability of $f_r(X) = X^r + X + 1$ (`LemmaRoots`) -/

section ZMod2Helpers

private theorem zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem poly_zmod2_neg_eq' (P : Polynomial (ZMod 2)) : -P = P := by
  ext n
  simp

private theorem poly_zmod2_sub_eq_add' (P Q : Polynomial (ZMod 2)) : P - Q = P + Q := by
  rw [sub_eq_add_neg, poly_zmod2_neg_eq']

private theorem poly_zmod2_add_self' (P : Polynomial (ZMod 2)) : P + P = 0 := by
  have := poly_zmod2_sub_eq_add' P P
  rw [sub_self] at this
  exact this.symm

private theorem zmod2_eq_one_of_ne_zero' {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem ps_zmod2_sub_eq_add'' (f g : (ZMod 2)⟦X⟧) : f - g = f + g := by
  ext n
  simp [sub_eq_add_neg]

private theorem ps_zmod2_add_self'' (f : (ZMod 2)⟦X⟧) : f + f = 0 := by
  ext n
  rw [map_add, map_zero, zmod2_add_self']

end ZMod2Helpers

/-- The trinomial $f_r(X) = X^r + X + 1 \in \mathbb{F}_2[X]$ studied in Section 4 (line 1155). -/
noncomputable def trinomialPoly (r : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ r + Polynomial.X + 1

/-- The reciprocal trinomial $X^r (1 + X) + 1 \in \mathbb{F}_2[X]$ appearing in the second branch
of Theorem 2. -/
noncomputable def recipTrinomialPoly (r : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ r * (1 + Polynomial.X) + 1

/-- Definitional unfolding of `trinomialPoly`. -/
theorem trinomialPoly_def (r : ℕ) :
    trinomialPoly r = Polynomial.X ^ r + Polynomial.X + 1 := by rfl

/-- Definitional unfolding of `recipTrinomialPoly`. -/
theorem recipTrinomialPoly_def (r : ℕ) :
    recipTrinomialPoly r = Polynomial.X ^ r * (1 + Polynomial.X) + 1 := by rfl

/-- For `2 ≤ r`, `trinomialPoly r` has no roots in `ZMod 2` because `f_r(0) = f_r(1) = 1`
(line 1156). -/
theorem trinomialPoly_eval_ne_zero {r : ℕ} (hr : 2 ≤ r) (x : ZMod 2) :
    (trinomialPoly r).eval x ≠ 0 := by
  rw [trinomialPoly_def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega : r ≠ 0)]
    decide
  · rw [zmod2_eq_one_of_ne_zero' hx, one_pow]
    decide

/-- `trinomialPoly r` is separable in `(ZMod 2)[X]` for every `r : ℕ`. -/
theorem separable_trinomialPoly (r : ℕ) : (trinomialPoly r).Separable := by
  rw [Polynomial.Separable]
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · -- Even exponent `r = 2 * m`: `derivative = 1`
    have hderiv : (trinomialPoly (2 * m)).derivative = 1 := by
      cases m with
      | zero =>
        have h0 : trinomialPoly (2 * 0) = Polynomial.X := by
          rw [trinomialPoly_def, mul_zero, pow_zero]
          calc (1 + Polynomial.X + 1 : Polynomial (ZMod 2))
              = Polynomial.X + (1 + 1) := by ring
            _ = Polynomial.X := by rw [poly_zmod2_add_self', add_zero]
        rw [h0, Polynomial.derivative_X]
      | succ k =>
        rw [trinomialPoly_def, Polynomial.derivative_add, Polynomial.derivative_add,
          Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_one,
          add_zero]
        have hcast : ((2 * (k + 1) : ℕ) : Polynomial (ZMod 2)) = 0 := by
          push_cast
          have h2 : (2 : Polynomial (ZMod 2)) = 1 + 1 := by norm_num
          rw [h2, poly_zmod2_add_self', zero_mul]
        rw [Polynomial.C_eq_natCast, hcast, zero_mul, zero_add]
    rw [hderiv]
    exact ⟨0, 1, by simp⟩
  · -- Odd exponent `r = 2 * m + 1`: `derivative = X ^ (2 * m) + 1`
    have hderiv : (trinomialPoly (2 * m + 1)).derivative = Polynomial.X ^ (2 * m) + 1 := by
      rw [trinomialPoly_def, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_one,
        add_zero, Nat.add_sub_cancel]
      have hcast : ((2 * m + 1 : ℕ) : Polynomial (ZMod 2)) = 1 := by
        push_cast
        have h2 : (2 : Polynomial (ZMod 2)) = 1 + 1 := by norm_num
        rw [h2, poly_zmod2_add_self', zero_mul, zero_add]
      rw [Polynomial.C_eq_natCast, hcast, one_mul]
    rw [hderiv, trinomialPoly_def]
    refine ⟨1, Polynomial.X, ?_⟩
    calc 1 * (Polynomial.X ^ (2 * m + 1) + Polynomial.X + 1) +
          Polynomial.X * (Polynomial.X ^ (2 * m) + 1)
        = (Polynomial.X ^ (2 * m + 1) + Polynomial.X ^ (2 * m + 1)) +
            (Polynomial.X + Polynomial.X) + 1 := by ring
      _ = 1 := by rw [poly_zmod2_add_self', poly_zmod2_add_self', zero_add, zero_add]

/-- `\label{LemmaRoots}` (Lemma 2, lines 1177--1182): in any field extension `K` of `ZMod 2` (and
in particular in an algebraic closure $\overline{\mathbb{F}}_2$), the roots of
$f_r(X) = X^r + X + 1$ have multiplicity at most `1` (`Nodup`). -/
theorem lemmaRoots (K : Type*) [Field K] [Algebra (ZMod 2) K] (r : ℕ) :
    ((trinomialPoly r).map (algebraMap (ZMod 2) K)).roots.Nodup :=
  Polynomial.nodup_roots ((separable_trinomialPoly r).map)

/-- For every `r : ℕ`, `recipTrinomialPoly r = X^r * (1 + X) + 1` is separable in `(ZMod 2)[X]`. -/
theorem separable_recipTrinomialPoly (r : ℕ) :
    (recipTrinomialPoly r).Separable := by
  rw [Polynomial.Separable]
  have hexp : recipTrinomialPoly r = Polynomial.X ^ (r + 1) + Polynomial.X ^ r + 1 := by
    rw [recipTrinomialPoly_def]
    ring
  rw [hexp]
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have hderiv : (Polynomial.X ^ (2 * m + 1) + Polynomial.X ^ (2 * m) + 1 :
        Polynomial (ZMod 2)).derivative = Polynomial.X ^ (2 * m) := by
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero, Nat.add_sub_cancel]
      have hc1 : ((2 * m + 1 : ℕ) : Polynomial (ZMod 2)) = 1 := by
        push_cast
        have h2 : (2 : Polynomial (ZMod 2)) = 1 + 1 := by norm_num
        rw [h2, poly_zmod2_add_self', zero_mul, zero_add]
      have hc0 : ((2 * m : ℕ) : Polynomial (ZMod 2)) = 0 := by
        push_cast
        have h2 : (2 : Polynomial (ZMod 2)) = 1 + 1 := by norm_num
        rw [h2, poly_zmod2_add_self', zero_mul]
      rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast, hc1, hc0, one_mul, zero_mul, add_zero]
    rw [hderiv]
    refine ⟨1, Polynomial.X + 1, ?_⟩
    calc 1 * (Polynomial.X ^ (2 * m + 1) + Polynomial.X ^ (2 * m) + 1) +
          (Polynomial.X + 1) * Polynomial.X ^ (2 * m)
        = (Polynomial.X ^ (2 * m + 1) + Polynomial.X ^ (2 * m + 1)) +
            (Polynomial.X ^ (2 * m) + Polynomial.X ^ (2 * m)) + 1 := by ring
      _ = 1 := by rw [poly_zmod2_add_self', poly_zmod2_add_self', zero_add, zero_add]
  · have hderiv : (Polynomial.X ^ (2 * m + 1 + 1) + Polynomial.X ^ (2 * m + 1) + 1 :
        Polynomial (ZMod 2)).derivative = Polynomial.X ^ (2 * m) := by
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero, Nat.add_sub_cancel,
        Nat.add_sub_cancel]
      have hc0 : ((2 * m + 1 + 1 : ℕ) : Polynomial (ZMod 2)) = 0 := by
        have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [heq]
        push_cast
        have h2 : (2 : Polynomial (ZMod 2)) = 1 + 1 := by norm_num
        rw [h2, poly_zmod2_add_self', zero_mul]
      have hc1 : ((2 * m + 1 : ℕ) : Polynomial (ZMod 2)) = 1 := by
        push_cast
        have h2 : (2 : Polynomial (ZMod 2)) = 1 + 1 := by norm_num
        rw [h2, poly_zmod2_add_self', zero_mul, zero_add]
      rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast, hc0, hc1, zero_mul, one_mul, zero_add]
    rw [hderiv]
    refine ⟨1, Polynomial.X ^ 2 + Polynomial.X, ?_⟩
    calc 1 * (Polynomial.X ^ (2 * m + 1 + 1) + Polynomial.X ^ (2 * m + 1) + 1) +
          (Polynomial.X ^ 2 + Polynomial.X) * Polynomial.X ^ (2 * m)
        = (Polynomial.X ^ (2 * m + 2) + Polynomial.X ^ (2 * m + 2)) +
            (Polynomial.X ^ (2 * m + 1) + Polynomial.X ^ (2 * m + 1)) + 1 := by ring
      _ = 1 := by rw [poly_zmod2_add_self', poly_zmod2_add_self', zero_add, zero_add]

/-! ### 2. Splitting-Field Mersenne Divisibility -/

private theorem natCard_units_eq_sub_one.{u} (K : Type u) [Field K] [Finite K] :
    Nat.card Kˣ = Nat.card K - 1 := by
  classical
  let e : Option Kˣ → K := fun o ↦ Option.elim o 0 Units.val
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro (_ | u) (_ | v) huv
      · rfl
      · exact absurd huv.symm v.ne_zero
      · exact absurd huv u.ne_zero
      · exact congrArg some (Units.ext huv)
    · intro x
      by_cases hx : x = 0
      · exact ⟨none, hx.symm⟩
      · exact ⟨some (Units.mk0 x hx), rfl⟩
  have h1 : Nat.card (Option Kˣ) = Nat.card K := Nat.card_congr (Equiv.ofBijective e hbij)
  have h2 : Nat.card (Option Kˣ) = Nat.card (Kˣ ⊕ PUnit.{u + 1}) :=
    Nat.card_congr (Equiv.optionEquivSumPUnit.{u} Kˣ)
  have hunit : Nat.card PUnit.{u + 1} = 1 := Nat.card_unique
  have hpos : 0 < Nat.card K := Nat.card_pos
  rw [h2, Nat.card_sum, hunit] at h1
  omega

/-- General splitting-field Mersenne divisibility (`\label{eqPowerOfRoots}`,
lines 1162--1218): for any separable `p : Polynomial (ZMod 2)` with `p.eval 0 = 1`, let
`d = Module.finrank (ZMod 2) (Polynomial.SplittingField p)`. Then `1 ≤ d` and `p` divides
`X ^ (2 ^ d - 1) - 1` in `Polynomial (ZMod 2)`. -/
theorem dvd_X_pow_mersenne_sub_one_of_separable {p : Polynomial (ZMod 2)}
    (hsep : p.Separable) (hp0 : p.eval 0 = 1) :
    let d : ℕ := Module.finrank (ZMod 2) (Polynomial.SplittingField p)
    1 ≤ d ∧ p ∣ (Polynomial.X ^ (2 ^ d - 1) - 1 : Polynomial (ZMod 2)) := by
  classical
  let K := Polynomial.SplittingField p
  let d : ℕ := Module.finrank (ZMod 2) K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  refine ⟨hd_pos, ?_⟩
  have hp_ne : p ≠ 0 := fun hz ↦ by simp [hz] at hp0
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic]
    exact zmod2_eq_one_of_ne_zero' (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hcardK : Nat.card K = 2 ^ d := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    have hc2 : Nat.card (ZMod 2) = 2 := by simp
    rwa [hc2] at hc
  have hcardU : Nat.card Kˣ = 2 ^ d - 1 := by
    rw [natCard_units_eq_sub_one K, hcardK]
  let pK : Polynomial K := p.map (algebraMap (ZMod 2) K)
  have hpK_splits : pK.Splits := Polynomial.SplittingField.splits p
  have hpK_monic : pK.Monic := hp_monic.map (algebraMap (ZMod 2) K)
  have hpK_nodup : pK.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hpK_prod : pK = ∏ a ∈ pK.roots.toFinset, (Polynomial.X - Polynomial.C a) := by
    have hsplit_eq := hpK_splits.eq_prod_roots_of_monic hpK_monic
    have hfin_eq : (∏ a ∈ pK.roots.toFinset, (Polynomial.X - Polynomial.C a)) =
        (pK.roots.map (Polynomial.X - Polynomial.C ·)).prod := by
      change (pK.roots.toFinset.val.map (Polynomial.X - Polynomial.C ·)).prod = _
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hpK_nodup]
    exact hsplit_eq.trans hfin_eq.symm
  have hdvdK : pK ∣ (Polynomial.X ^ (2 ^ d - 1) - 1 : Polynomial K) := by
    rw [hpK_prod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
    · intro a ha_mem
      have ha_root : pK.IsRoot a :=
        (Polynomial.mem_roots hpK_monic.ne_zero).mp (Multiset.mem_toFinset.mp ha_mem)
      have ha_ne_zero : a ≠ 0 := by
        intro ha0
        have hev0 : pK.eval 0 = 1 := by
          dsimp only [pK]
          rw [← map_zero (algebraMap (ZMod 2) K), Polynomial.eval_map_apply, hp0, map_one]
        rw [Polynomial.IsRoot.def, ha0, hev0] at ha_root
        exact one_ne_zero ha_root
      have ha_pow : a ^ (2 ^ d - 1) = 1 := by
        let u : Kˣ := Units.mk0 a ha_ne_zero
        obtain ⟨m, hm⟩ := orderOf_dvd_natCard u
        have hu : u ^ (2 ^ d - 1) = 1 := by
          rw [← hcardU, hm, pow_mul, pow_orderOf_eq_one, one_pow]
        simpa [u] using congrArg Units.val hu
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [ha_pow]
  have hmap_eq : (Polynomial.X ^ (2 ^ d - 1) - 1 : Polynomial K) =
      (Polynomial.X ^ (2 ^ d - 1) - 1 : Polynomial (ZMod 2)).map (algebraMap (ZMod 2) K) := by
    simp
  rw [hmap_eq] at hdvdK
  exact (Polynomial.map_dvd_map' (algebraMap (ZMod 2) K)).mp hdvdK

/-- Equation `\label{eqfH}` (lines 1215--1218): for `1 ≤ r`, there exist `1 ≤ d` and
`H : Polynomial (ZMod 2)` such that `X ^ (2 ^ d - 1) - 1 = (X^r + X + 1) * H`. -/
theorem trinomialPoly_dvd_X_pow_mersenne_sub_one {r : ℕ} (hr : 1 ≤ r) :
    ∃ (d : ℕ) (H : Polynomial (ZMod 2)),
      1 ≤ d ∧ Polynomial.X ^ (2 ^ d - 1) - 1 = trinomialPoly r * H := by
  have hev : (trinomialPoly r).eval 0 = 1 := by
    rw [trinomialPoly_def]
    simp [zero_pow (by omega : r ≠ 0)]
  obtain ⟨hd, H, hH⟩ :=
    dvd_X_pow_mersenne_sub_one_of_separable (separable_trinomialPoly r) hev
  exact ⟨_, H, hd, hH⟩

/-- Reciprocal-trinomial counterpart of `\label{eqfH}`: for `1 ≤ r`, there exist `1 ≤ d` and
`H : Polynomial (ZMod 2)` such that `X ^ (2 ^ d - 1) - 1 = (X^r * (1 + X) + 1) * H`. -/
theorem recipTrinomialPoly_dvd_X_pow_mersenne_sub_one {r : ℕ} (hr : 1 ≤ r) :
    ∃ (d : ℕ) (H : Polynomial (ZMod 2)),
      1 ≤ d ∧ Polynomial.X ^ (2 ^ d - 1) - 1 = recipTrinomialPoly r * H := by
  have hev : (recipTrinomialPoly r).eval 0 = 1 := by
    rw [recipTrinomialPoly_def]
    simp [zero_pow (by omega : r ≠ 0)]
  obtain ⟨hd, H, hH⟩ :=
    dvd_X_pow_mersenne_sub_one_of_separable (separable_recipTrinomialPoly r) hev
  exact ⟨_, H, hd, hH⟩

/-! ### 3. Mersenne Geometric Series and Theorem 5 (`TheoremSeries`) -/

/-- The Mersenne geometric formal power series $\sum_{m \ge 0} X^{m(2^d - 1)} \in \mathbb{F}_2[[X]]$
appearing in `\label{TheoremSeries}` (lines 1244--1246). -/
noncomputable def mersenneGeomSeries (d : ℕ) : (ZMod 2)⟦X⟧ :=
  phiF2 fun k ↦ if k % (2 ^ d - 1) = 0 then 1 else 0

/-- Coefficient formula for `mersenneGeomSeries d`: coefficient `k` is `1` iff `(2 ^ d - 1) ∣ k`. -/
theorem coeff_mersenneGeomSeries (d k : ℕ) :
    PowerSeries.coeff k (mersenneGeomSeries d) =
      if (2 ^ d - 1) ∣ k then 1 else 0 := by
  by_cases hdvd : (2 ^ d - 1) ∣ k
  · have hmod : k % (2 ^ d - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [mersenneGeomSeries, hdvd, hmod]
  · have hmod : k % (2 ^ d - 1) ≠ 0 := mt Nat.dvd_of_mod_eq_zero hdvd
    simp [mersenneGeomSeries, hdvd, hmod]

/-- For `1 ≤ d`, `(1 - X^(2^d - 1)) * mersenneGeomSeries d = 1` in `(ZMod 2)⟦X⟧`. -/
theorem one_sub_X_pow_mersenne_mul_mersenneGeomSeries {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ (2 ^ d - 1)) * mersenneGeomSeries d = 1 := by
  have hpos : 1 ≤ 2 ^ d - 1 := by
    have h2 : 2 ≤ 2 ^ d := le_self_pow₀ (by omega : 1 ≤ 2) (by omega : d ≠ 0)
    omega
  rw [ps_zmod2_sub_eq_add'', mersenneGeomSeries,
    one_add_X_pow_mul_phiF2_of_periodic (p := 2 ^ d - 1) (fun k ↦ by simp)]
  have hsum : (∑ i ∈ Finset.range (2 ^ d - 1),
      Polynomial.monomial i
        ((if i % (2 ^ d - 1) = 0 then (1 : ℕ) else 0 : ℕ) : ZMod 2)) = 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ d - 1 ≠ 0) with ⟨m, hm⟩
    rw [hm]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      have hi_lt : i < m + 1 := Finset.mem_range.mp hi
      have hmod : i % (m + 1) = i := Nat.mod_eq_of_lt hi_lt
      simp [hmod, hi0]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
  rw [hsum, Polynomial.coe_one]

private theorem one_sub_X_pow_mersenne_laurent_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    (((1 - Polynomial.X ^ (2 ^ d - 1) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
      LaurentSeries (ZMod 2)) ≠ 0 := by
  have hpos : 1 ≤ 2 ^ d - 1 := by
    have h2 : 2 ≤ 2 ^ d := le_self_pow₀ (by omega : 1 ≤ 2) (by omega : d ≠ 0)
    omega
  rw [poly_zmod2_sub_eq_add']
  exact one_add_X_pow_laurent_ne_zero hpos

/-- Forward direction of `\label{TheoremSeries}` (Theorem 5, lines 1220--1247): if `u` is a binary
sequence (`IsBinary u`) and a fixed point of $\widehat{\Psi}$ (`IsPGFixedPoint u`), then there exist
`1 ≤ d` and `G : Polynomial (ZMod 2)` such that
$\phi(\balpha) = G(X) / (1 - X^{2^d - 1}) = G(X) \sum_{m \ge 0} X^{m(2^d - 1)}$. -/
theorem theoremSeries_forward {u : ℕ → ℕ} (hu : IsBinary u) (hfp : IsPGFixedPoint u) :
    ∃ (d : ℕ) (G : Polynomial (ZMod 2)),
      1 ≤ d ∧
        (phiF2 u : LaurentSeries (ZMod 2)) =
          ((G : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            (((1 - Polynomial.X ^ (2 ^ d - 1) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
              LaurentSeries (ZMod 2)) ∧
        phiF2 u = (G : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by
  have hfrom_mul : ∀ (d : ℕ) (G : Polynomial (ZMod 2)),
      1 ≤ d → (1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u = (G : (ZMod 2)⟦X⟧) →
        (phiF2 u : LaurentSeries (ZMod 2)) =
          ((G : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            (((1 - Polynomial.X ^ (2 ^ d - 1) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
              LaurentSeries (ZMod 2)) ∧
        phiF2 u = (G : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by
    intro d G hd hmul
    have hden := one_sub_X_pow_mersenne_laurent_ne_zero hd
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hden, mul_comm, ← map_mul]
      congr 1
      simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
        hmul
    · calc phiF2 u
          = ((1 - PowerSeries.X ^ (2 ^ d - 1)) * mersenneGeomSeries d) * phiF2 u := by
              rw [one_sub_X_pow_mersenne_mul_mersenneGeomSeries hd, one_mul]
        _ = ((1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u) * mersenneGeomSeries d := by ring
        _ = (G : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by rw [hmul]
  obtain ⟨r, P, h1 | h2⟩ := (theoremSeriesFP_poly hu).mp hfp
  · cases r with
    | zero =>
      have hX : PowerSeries.X * phiF2 u = (P : (ZMod 2)⟦X⟧) := by
        have hlhs : (1 + PowerSeries.X + PowerSeries.X ^ 0 : (ZMod 2)⟦X⟧) = PowerSeries.X := by
          calc (1 + PowerSeries.X + PowerSeries.X ^ 0 : (ZMod 2)⟦X⟧)
              = (1 + 1) + PowerSeries.X := by rw [pow_zero]; ring
            _ = PowerSeries.X := by rw [ps_zmod2_add_self'', zero_add]
        rwa [hlhs] at h1
      obtain ⟨R, hR⟩ :=
        isPolySeries_iff_exists_polynomial.mp
          (isPolySeries_of_X_mul (isPolySeries_iff_exists_polynomial.mpr ⟨P, hX.symm⟩))
      refine ⟨1, (1 - Polynomial.X) * R, le_rfl, hfrom_mul 1 ((1 - Polynomial.X) * R) le_rfl ?_⟩
      rw [show 2 ^ 1 - 1 = 1 by decide, pow_one, ← hR, Polynomial.coe_mul, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X]
    | succ s =>
      obtain ⟨d, H, hd, hH⟩ := trinomialPoly_dvd_X_pow_mersenne_sub_one (Nat.succ_pos s)
      refine ⟨d, P * H, hd, hfrom_mul d (P * H) hd ?_⟩
      have hH_sub : 1 - Polynomial.X ^ (2 ^ d - 1) = trinomialPoly (s + 1) * H := by
        rw [poly_zmod2_sub_eq_add', add_comm (1 : Polynomial (ZMod 2)), ← poly_zmod2_sub_eq_add',
          hH]
      have hcoe : (1 - PowerSeries.X ^ (2 ^ d - 1)) =
          ((trinomialPoly (s + 1) * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
        simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
          congrArg (fun q : Polynomial (ZMod 2) ↦ (q : (ZMod 2)⟦X⟧)) hH_sub
      rw [hcoe, Polynomial.coe_mul, trinomialPoly_def]
      calc (((Polynomial.X ^ (s + 1) + Polynomial.X + 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) *
            (H : (ZMod 2)⟦X⟧)) * phiF2 u
          = ((H : (ZMod 2)⟦X⟧)) *
              ((1 + PowerSeries.X + PowerSeries.X ^ (s + 1)) * phiF2 u) := by
              simp only [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X,
                Polynomial.coe_one]
              ring
        _ = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) := by rw [h1]
        _ = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
            rw [Polynomial.coe_mul, mul_comm]
  · cases r with
    | zero =>
      have hX : PowerSeries.X * phiF2 u = (P : (ZMod 2)⟦X⟧) := by
        have hlhs : (PowerSeries.X ^ 0 * (1 + PowerSeries.X) + 1 : (ZMod 2)⟦X⟧) =
            PowerSeries.X := by
          calc (PowerSeries.X ^ 0 * (1 + PowerSeries.X) + 1 : (ZMod 2)⟦X⟧)
              = (1 + 1) + PowerSeries.X := by rw [pow_zero]; ring
            _ = PowerSeries.X := by rw [ps_zmod2_add_self'', zero_add]
        rwa [hlhs] at h2
      obtain ⟨R, hR⟩ :=
        isPolySeries_iff_exists_polynomial.mp
          (isPolySeries_of_X_mul (isPolySeries_iff_exists_polynomial.mpr ⟨P, hX.symm⟩))
      refine ⟨1, (1 - Polynomial.X) * R, le_rfl, hfrom_mul 1 ((1 - Polynomial.X) * R) le_rfl ?_⟩
      rw [show 2 ^ 1 - 1 = 1 by decide, pow_one, ← hR, Polynomial.coe_mul, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X]
    | succ s =>
      obtain ⟨d, H, hd, hH⟩ := recipTrinomialPoly_dvd_X_pow_mersenne_sub_one (Nat.succ_pos s)
      refine ⟨d, P * H, hd, hfrom_mul d (P * H) hd ?_⟩
      have hH_sub : 1 - Polynomial.X ^ (2 ^ d - 1) = recipTrinomialPoly (s + 1) * H := by
        rw [poly_zmod2_sub_eq_add', add_comm (1 : Polynomial (ZMod 2)), ← poly_zmod2_sub_eq_add',
          hH]
      have hcoe : (1 - PowerSeries.X ^ (2 ^ d - 1)) =
          ((recipTrinomialPoly (s + 1) * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
        simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
          congrArg (fun q : Polynomial (ZMod 2) ↦ (q : (ZMod 2)⟦X⟧)) hH_sub
      rw [hcoe, Polynomial.coe_mul, recipTrinomialPoly_def]
      calc (((Polynomial.X ^ (s + 1) * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
            (ZMod 2)⟦X⟧) * (H : (ZMod 2)⟦X⟧)) * phiF2 u
          = ((H : (ZMod 2)⟦X⟧)) *
              ((PowerSeries.X ^ (s + 1) * (1 + PowerSeries.X) + 1) * phiF2 u) := by
              simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
                Polynomial.coe_X, Polynomial.coe_one]
              ring
        _ = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) := by rw [h2]
        _ = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
            rw [Polynomial.coe_mul, mul_comm]

/-- The constant all-ones binary sequence $\balpha = (1, 1, 1, \dots) \in \mathcal{L}_2$. -/
def allOnesSeq (_k : ℕ) : ℕ :=
  1

/-- `allOnesSeq` is binary (`IsBinary allOnesSeq`). -/
theorem isBinary_allOnesSeq : IsBinary allOnesSeq :=
  isBinary_iff.mpr fun _ ↦ le_rfl

/-- `allOnesSeq` is not a fixed point of $\widehat{\Psi}$ because $\Psi(1, 1, 1, \dots) =
(0, 0, 0, \dots)$. -/
theorem not_isPGFixedPoint_allOnesSeq : ¬ IsPGFixedPoint allOnesSeq := by
  rw [isPGFixedPoint_iff, piNat_shiftTailEquiv_iff_exists_add]
  rintro ⟨m, n, hmn⟩
  have h0 := hmn 0
  rw [Nat.absDiffNextRow_apply] at h0
  dsimp only [allOnesSeq] at h0
  exact absurd h0 (by decide)

/-- Public disproof of the literal unrestricted biconditional in `\label{TheoremSeries}`
(lines 1230, 1237--1248): `allOnesSeq` satisfies `IsBinary allOnesSeq` and
$\phi(1, 1, 1, \dots) = 1 / (1 - X^{2^1 - 1}) = 1 \cdot \sum_{m \ge 0} X^{m(2^1 - 1)}$ (`d = 1`,
`G = 1`), yet `¬ IsPGFixedPoint allOnesSeq`. -/
theorem not_theoremSeries_literal_iff :
    ¬ ∀ u : ℕ → ℕ, IsBinary u →
      (IsPGFixedPoint u ↔
        ∃ (d : ℕ) (G : Polynomial (ZMod 2)),
          1 ≤ d ∧
            (phiF2 u : LaurentSeries (ZMod 2)) =
              ((G : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
                (((1 - Polynomial.X ^ (2 ^ d - 1) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
                  LaurentSeries (ZMod 2)) ∧
            phiF2 u = (G : (ZMod 2)⟦X⟧) * mersenneGeomSeries d) := by
  intro hall
  have hiff := hall allOnesSeq isBinary_allOnesSeq
  have hphi_eq : phiF2 allOnesSeq = mersenneGeomSeries 1 := by
    ext k
    rw [coeff_phiF2, coeff_mersenneGeomSeries 1 k]
    have hdvd : (2 ^ 1 - 1) ∣ k := one_dvd k
    rw [ite_eq_left hdvd]
    rfl
  have hrhs : ∃ (d : ℕ) (G : Polynomial (ZMod 2)),
      1 ≤ d ∧
        (phiF2 allOnesSeq : LaurentSeries (ZMod 2)) =
          ((G : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
            (((1 - Polynomial.X ^ (2 ^ d - 1) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
              LaurentSeries (ZMod 2)) ∧
        phiF2 allOnesSeq = (G : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by
    refine ⟨1, 1, le_rfl, ?_, ?_⟩
    · have hden := one_sub_X_pow_mersenne_laurent_ne_zero (d := 1) le_rfl
      rw [eq_div_iff hden, hphi_eq, ← map_mul]
      congr 1
      have hid := one_sub_X_pow_mersenne_mul_mersenneGeomSeries (d := 1) le_rfl
      rw [mul_comm] at hid
      simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hid
    · rw [Polynomial.coe_one, one_mul, hphi_eq]
  exact not_isPGFixedPoint_allOnesSeq (hiff.mpr hrhs)

/-- Non-vacuity witness for `\label{TheoremSeries}`: the periodic Fibonacci sequence `fibMod2Seq`
is a non-polynomial binary fixed point of $\widehat{\Psi}$. -/
theorem theoremSeries_nonvacuous :
    IsBinary fibMod2Seq ∧ IsPGFixedPoint fibMod2Seq ∧
      ¬ AlgebraicGeometry.IsPolySeries (phiF2 fibMod2Seq) := by
  refine ⟨isBinary_fibMod2Seq, isPGFixedPoint_fibMod2Seq, ?_⟩
  rintro ⟨N, hN⟩
  have hc := hN (3 * N + 1) (by omega)
  rw [coeff_phiF2] at hc
  have h1 : fibMod2Seq (3 * N + 1) = 1 := by
    rw [fibMod2Seq_apply]
    have hmod : (3 * N + 1) % 3 = 1 := by omega
    rw [hmod]
    decide
  rw [h1] at hc
  exact one_ne_zero hc

/-- Concrete witness for the exponent misprint on line 1245 of `\label{TheoremSeries}`: at `d = 2`
($2^d - 1 = 3$), `mersenneGeomSeries 2` has coefficient `1` at $2(2^d - 1) = 6$, whereas its
coefficient at the printed exponent $2(2^d - 2) = 4$ is `0`. -/
theorem not_mersenneGeomSeries_coeff_typo :
    PowerSeries.coeff (2 * (2 ^ 2 - 1)) (mersenneGeomSeries 2) = 1 ∧
      PowerSeries.coeff (2 * (2 ^ 2 - 2)) (mersenneGeomSeries 2) = 0 := by
  rw [coeff_mersenneGeomSeries 2, coeff_mersenneGeomSeries 2]
  decide

/-- Sharp repaired biconditional for `\label{TheoremSeries}` (restoring the cofactor relation
$G(X) = P(X) H(X)$ from `\eqref{eqfH}`--`\eqref{eqphiG1}`, lines 1215--1228): for a binary sequence
`u`, `IsPGFixedPoint u` holds iff either `phiF2 u` is a polynomial series or there exist `1 ≤ d`,
`r : ℕ`, and `P, H : Polynomial (ZMod 2)` such that `trinomialPoly r * H = 1 - X^(2^d - 1)` (or
`recipTrinomialPoly r * H = 1 - X^(2^d - 1)`) and
`phiF2 u = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) * mersenneGeomSeries d`. -/
theorem theoremSeries_repaired {u : ℕ → ℕ} (hu : IsBinary u) :
    IsPGFixedPoint u ↔
      AlgebraicGeometry.IsPolySeries (phiF2 u) ∨
        ∃ (d r : ℕ) (P H : Polynomial (ZMod 2)),
          1 ≤ d ∧
            (trinomialPoly r * H = 1 - Polynomial.X ^ (2 ^ d - 1) ∨
              recipTrinomialPoly r * H = 1 - Polynomial.X ^ (2 ^ d - 1)) ∧
            phiF2 u = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by
  constructor
  · intro hfp
    obtain ⟨r, P, h1 | h2⟩ := (theoremSeriesFP_poly hu).mp hfp
    · cases r with
      | zero =>
        left
        apply isPolySeries_of_X_mul
        refine isPolySeries_iff_exists_polynomial.mpr ⟨P, ?_⟩
        have hlhs : (1 + PowerSeries.X + PowerSeries.X ^ 0 : (ZMod 2)⟦X⟧) = PowerSeries.X := by
          calc (1 + PowerSeries.X + PowerSeries.X ^ 0 : (ZMod 2)⟦X⟧)
              = (1 + 1) + PowerSeries.X := by rw [pow_zero]; ring
            _ = PowerSeries.X := by rw [ps_zmod2_add_self'', zero_add]
        exact (hlhs ▸ h1).symm
      | succ s =>
        right
        obtain ⟨d, H, hd, hH⟩ := trinomialPoly_dvd_X_pow_mersenne_sub_one (Nat.succ_pos s)
        have hH_sub : trinomialPoly (s + 1) * H = 1 - Polynomial.X ^ (2 ^ d - 1) := by
          rw [poly_zmod2_sub_eq_add', add_comm (1 : Polynomial (ZMod 2)),
            ← poly_zmod2_sub_eq_add', ← hH]
        refine ⟨d, s + 1, P, H, hd, Or.inl hH_sub, ?_⟩
        have hmul : (1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u =
            ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
          have hcoe : (1 - PowerSeries.X ^ (2 ^ d - 1)) =
              ((trinomialPoly (s + 1) * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
            simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
              Polynomial.coe_X] using
              congrArg (fun q : Polynomial (ZMod 2) ↦ (q : (ZMod 2)⟦X⟧)) hH_sub.symm
          rw [hcoe, Polynomial.coe_mul, trinomialPoly_def]
          calc (((Polynomial.X ^ (s + 1) + Polynomial.X + 1 : Polynomial (ZMod 2)) :
                (ZMod 2)⟦X⟧) * (H : (ZMod 2)⟦X⟧)) * phiF2 u
              = (H : (ZMod 2)⟦X⟧) *
                  ((1 + PowerSeries.X + PowerSeries.X ^ (s + 1)) * phiF2 u) := by
                  simp only [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X,
                    Polynomial.coe_one]
                  ring
            _ = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) := by rw [h1]
            _ = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
                rw [Polynomial.coe_mul, mul_comm]
        calc phiF2 u
            = ((1 - PowerSeries.X ^ (2 ^ d - 1)) * mersenneGeomSeries d) * phiF2 u := by
                rw [one_sub_X_pow_mersenne_mul_mersenneGeomSeries hd, one_mul]
          _ = ((1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u) * mersenneGeomSeries d := by ring
          _ = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by rw [hmul]
    · cases r with
      | zero =>
        left
        apply isPolySeries_of_X_mul
        refine isPolySeries_iff_exists_polynomial.mpr ⟨P, ?_⟩
        have hlhs : (PowerSeries.X ^ 0 * (1 + PowerSeries.X) + 1 : (ZMod 2)⟦X⟧) =
            PowerSeries.X := by
          calc (PowerSeries.X ^ 0 * (1 + PowerSeries.X) + 1 : (ZMod 2)⟦X⟧)
              = (1 + 1) + PowerSeries.X := by rw [pow_zero]; ring
            _ = PowerSeries.X := by rw [ps_zmod2_add_self'', zero_add]
        exact (hlhs ▸ h2).symm
      | succ s =>
        right
        obtain ⟨d, H, hd, hH⟩ := recipTrinomialPoly_dvd_X_pow_mersenne_sub_one (Nat.succ_pos s)
        have hH_sub : recipTrinomialPoly (s + 1) * H = 1 - Polynomial.X ^ (2 ^ d - 1) := by
          rw [poly_zmod2_sub_eq_add', add_comm (1 : Polynomial (ZMod 2)),
            ← poly_zmod2_sub_eq_add', ← hH]
        refine ⟨d, s + 1, P, H, hd, Or.inr hH_sub, ?_⟩
        have hmul : (1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u =
            ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
          have hcoe : (1 - PowerSeries.X ^ (2 ^ d - 1)) =
              ((recipTrinomialPoly (s + 1) * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
            simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
              Polynomial.coe_X] using
              congrArg (fun q : Polynomial (ZMod 2) ↦ (q : (ZMod 2)⟦X⟧)) hH_sub.symm
          rw [hcoe, Polynomial.coe_mul, recipTrinomialPoly_def]
          calc (((Polynomial.X ^ (s + 1) * (1 + Polynomial.X) + 1 : Polynomial (ZMod 2)) :
                (ZMod 2)⟦X⟧) * (H : (ZMod 2)⟦X⟧)) * phiF2 u
              = (H : (ZMod 2)⟦X⟧) *
                  ((PowerSeries.X ^ (s + 1) * (1 + PowerSeries.X) + 1) * phiF2 u) := by
                  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
                    Polynomial.coe_X, Polynomial.coe_one]
                  ring
            _ = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) := by rw [h2]
            _ = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
                rw [Polynomial.coe_mul, mul_comm]
        calc phiF2 u
            = ((1 - PowerSeries.X ^ (2 ^ d - 1)) * mersenneGeomSeries d) * phiF2 u := by
                rw [one_sub_X_pow_mersenne_mul_mersenneGeomSeries hd, one_mul]
          _ = ((1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u) * mersenneGeomSeries d := by ring
          _ = ((P * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) * mersenneGeomSeries d := by rw [hmul]
  · rw [theoremSeriesFP_poly hu]
    rintro (hpoly | ⟨d, r, P, H, hd, hfac | hfac, hphi⟩)
    · obtain ⟨R, hR⟩ := isPolySeries_iff_exists_polynomial.mp hpoly
      refine ⟨1, R, Or.inl ?_⟩
      have h1 : (1 + PowerSeries.X + PowerSeries.X ^ 1 : (ZMod 2)⟦X⟧) = 1 := by
        calc (1 + PowerSeries.X + PowerSeries.X ^ 1 : (ZMod 2)⟦X⟧)
            = 1 + (PowerSeries.X + PowerSeries.X) := by rw [pow_one]; ring
          _ = 1 := by rw [ps_zmod2_add_self'', add_zero]
      rw [h1, one_mul, hR]
    · have hH_ne : (H : (ZMod 2)⟦X⟧) ≠ 0 := by
        intro h0
        have hp0 := Polynomial.coe_eq_zero_iff.mp h0
        rw [hp0, mul_zero] at hfac
        have hev := congrArg (Polynomial.eval 0) hfac
        have hpos : 2 ^ d - 1 ≠ 0 := by
          have h2 : 2 ≤ 2 ^ d := le_self_pow₀ (by omega : 1 ≤ 2) (by omega : d ≠ 0)
          omega
        simp [zero_pow hpos] at hev
      refine ⟨r, P, Or.inl ?_⟩
      apply mul_left_cancel₀ hH_ne
      have hcoe : ((H : (ZMod 2)⟦X⟧)) * ((1 + PowerSeries.X + PowerSeries.X ^ r) * phiF2 u) =
          (1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u := by
        have hf : (1 - PowerSeries.X ^ (2 ^ d - 1)) =
            ((trinomialPoly r * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
          simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
            Polynomial.coe_X] using
            congrArg (fun q : Polynomial (ZMod 2) ↦ (q : (ZMod 2)⟦X⟧)) hfac.symm
        rw [hf, Polynomial.coe_mul, trinomialPoly_def]
        simp only [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one]
        ring
      rw [hcoe, hphi, Polynomial.coe_mul]
      calc (1 - PowerSeries.X ^ (2 ^ d - 1)) *
            (((P : (ZMod 2)⟦X⟧) * (H : (ZMod 2)⟦X⟧)) * mersenneGeomSeries d)
          = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) *
              ((1 - PowerSeries.X ^ (2 ^ d - 1)) * mersenneGeomSeries d) := by ring
        _ = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) := by
            rw [one_sub_X_pow_mersenne_mul_mersenneGeomSeries hd, mul_one]
    · have hH_ne : (H : (ZMod 2)⟦X⟧) ≠ 0 := by
        intro h0
        have hp0 := Polynomial.coe_eq_zero_iff.mp h0
        rw [hp0, mul_zero] at hfac
        have hev := congrArg (Polynomial.eval 0) hfac
        have hpos : 2 ^ d - 1 ≠ 0 := by
          have h2 : 2 ≤ 2 ^ d := le_self_pow₀ (by omega : 1 ≤ 2) (by omega : d ≠ 0)
          omega
        simp [zero_pow hpos] at hev
      refine ⟨r, P, Or.inr ?_⟩
      apply mul_left_cancel₀ hH_ne
      have hcoe : ((H : (ZMod 2)⟦X⟧)) *
          ((PowerSeries.X ^ r * (1 + PowerSeries.X) + 1) * phiF2 u) =
          (1 - PowerSeries.X ^ (2 ^ d - 1)) * phiF2 u := by
        have hf : (1 - PowerSeries.X ^ (2 ^ d - 1)) =
            ((recipTrinomialPoly r * H : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
          simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
            Polynomial.coe_X] using
            congrArg (fun q : Polynomial (ZMod 2) ↦ (q : (ZMod 2)⟦X⟧)) hfac.symm
        rw [hf, Polynomial.coe_mul, recipTrinomialPoly_def]
        simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
          Polynomial.coe_one]
        ring
      rw [hcoe, hphi, Polynomial.coe_mul]
      calc (1 - PowerSeries.X ^ (2 ^ d - 1)) *
            (((P : (ZMod 2)⟦X⟧) * (H : (ZMod 2)⟦X⟧)) * mersenneGeomSeries d)
          = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) *
              ((1 - PowerSeries.X ^ (2 ^ d - 1)) * mersenneGeomSeries d) := by ring
        _ = (H : (ZMod 2)⟦X⟧) * (P : (ZMod 2)⟦X⟧) := by
            rw [one_sub_X_pow_mersenne_mul_mersenneGeomSeries hd, mul_one]

end Papers.arxiv_2307_11776
