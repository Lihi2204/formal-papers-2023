module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjeev Kumar, Jitender Singh, "On a factorization result of Stefanescu--II", arXiv:2308.03046
(v1), https://arxiv.org/abs/2308.03046v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2308.03046/README.md. -/

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Newton Index, Secant Slopes, and Discrete-Valuation Bridges

Core definitions and foundational properties for the Newton index formalism in Section 1 of
S. Kumar and J. Singh, *On a factorization result of \c{S}tef\u{a}nescu--II* (`arXiv:2308.03046v1`).

For a commutative domain $R$ equipped with an integer-valued additive valuation
$v : R \to \mathbb{Z} \cup \{\infty\}$ (in particular `IsDiscreteValuationRing.dvrIntAddVal R` on a
discrete valuation ring) and a polynomial $f = \sum_{i=0}^n a_i X^i \in R[X]$ of degree $n$, we
define:

- `Polynomial.newtonSlopeAt f v i`: the secant slope
  $m_i(f) = (v(a_n) - v(a_i)) / (n - i) \in \mathbb{Q} \cup \{-\infty\}$ for $0 \le i < n$ (with
  $m_i(f) = \perp$ when $a_i = 0$ or $i \ge n$).
- `Polynomial.newtonIndex f v`: the Newton index
  $e(f) = \max_{0 \le i \le n - 1} m_i(f) \in \mathbb{Q} \cup \{-\infty\}$.
- `Polynomial.slopeGcd f v s`: $\gcd(v(a_s) - v(a_n), n - s) \in \mathbb{N}$.
- `Polynomial.newtonSlopeGap f v s`: $n(n - s)(m_s(f) - m_0(f)) \in \mathbb{Q} \cup \{-\infty\}$.

We prove the multiplicativity identity `Polynomial.newtonIndex_mul` ($e(fg) = \max(e(f), e(g))$ for
nonconstant polynomials $f, g \in R[X]$), link $e(f)$ to the finite Newton slopes
`Polynomial.newtonSlopes` of the lower convex hull $N_f$, and show that when $m_i(f) < m_0(f)$ for
all $0 < i < n$, the Newton polygon $N_f$ has the single constant slope $m_0(f)$.

## Main declarations

- `IsDiscreteValuationRing.dvrIntAddVal`, `AddValuation.toReal`,
  `IsDiscreteValuationRing.dvrRealAddVal`
- `Polynomial.newtonSlopeAt`, `Polynomial.newtonIndex`, `Polynomial.newtonIndex_mul`,
  `Polynomial.newtonIndex_dvrIntAddVal_mul`
- `Polynomial.slopeGcd`, `Polynomial.newtonSlopeGap`
- `Polynomial.forall_mem_newtonSlopes_le_of_newtonIndex_le`,
  `Polynomial.forall_mem_newtonSlopes_eq_of_newtonSlopeAt_zero_strict`

## Source correspondence

- `Article-II-SKJS-2023v1.tex`, Section 1 (lines 57–64): secant slopes $m_i(f)$, Newton index
  $e(f)$, and product identity $e(fg) = \max(e(f), e(g))$.
-/

public section

open Polynomial TauCeti

namespace Papers.arxiv_2308_03046

/-! ### 1. Integer-valued and real-valued DVR valuations -/

namespace IsDiscreteValuationRing

section DVRVal
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private def natCastAddOrderHomℤ : ℕ∞ →+o WithTop ℤ where
  toFun := ENat.map (Nat.cast : ℕ → ℤ)
  map_zero' := by simp
  map_add' a b := ENat.map_add (Nat.castAddMonoidHom ℤ) a b
  monotone' a b h := by
    induction a using ENat.recTopCoe with
    | top =>
      obtain rfl : b = ⊤ := top_le_iff.mp h
      simp
    | coe a =>
      induction b using ENat.recTopCoe with
      | top => simp
      | coe b =>
        simp only [ENat.natCast_le_natCast] at h
        simp [h]

variable (R) in
/-- Canonical `WithTop ℤ`-valued additive valuation on a discrete valuation ring `R`, induced by
`IsDiscreteValuationRing.addVal R`. -/
noncomputable def dvrIntAddVal : AddValuation R (WithTop ℤ) :=
  (IsDiscreteValuationRing.addVal R).map natCastAddOrderHomℤ rfl

/-- Evaluating `dvrIntAddVal R` casts `IsDiscreteValuationRing.addVal R` from `ℕ∞` to
`WithTop ℤ`. -/
@[simp, grind =]
theorem dvrIntAddVal_apply (x : R) :
    dvrIntAddVal R x = ENat.map (Nat.cast : ℕ → ℤ) (IsDiscreteValuationRing.addVal R x) := (rfl)

/-- In a DVR, `dvrIntAddVal R x = ⊤` iff `x = 0`. -/
@[grind =]
theorem dvrIntAddVal_eq_top_iff {x : R} : dvrIntAddVal R x = ⊤ ↔ x = 0 := by
  rw [dvrIntAddVal_apply, ENat.map_eq_top_iff, IsDiscreteValuationRing.addVal_eq_top_iff]

/-- Every element of a DVR has nonnegative `dvrIntAddVal`. -/
theorem dvrIntAddVal_nonneg (x : R) : 0 ≤ dvrIntAddVal R x := by
  rw [dvrIntAddVal_apply]
  cases IsDiscreteValuationRing.addVal R x using ENat.recTopCoe <;> simp

/-- Every uniformizer of a DVR has `dvrIntAddVal` equal to `1`. -/
@[grind =]
theorem dvrIntAddVal_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) :
    dvrIntAddVal R ϖ = 1 := by
  rw [dvrIntAddVal_apply, IsDiscreteValuationRing.addVal_uniformizer hϖ]
  rfl

/-- An element of a DVR is a unit iff its `dvrIntAddVal` is `0`. -/
@[grind =]
theorem dvrIntAddVal_eq_zero_iff {x : R} : dvrIntAddVal R x = 0 ↔ IsUnit x := by
  rw [dvrIntAddVal_apply, ← IsDiscreteValuationRing.addVal_eq_zero_iff]
  cases IsDiscreteValuationRing.addVal R x using ENat.recTopCoe <;> simp

end DVRVal

end IsDiscreteValuationRing

namespace AddValuation

section ToReal
variable {R : Type*} [Ring R] (v : AddValuation R (WithTop ℤ))

/-- Pushforward of a `WithTop ℤ`-valued additive valuation to `WithTop ℝ`. -/
noncomputable def toReal : AddValuation R (WithTop ℝ) :=
  v.map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h } rfl

/-- Definitional unfolding of `AddValuation.toReal`. -/
theorem toReal_def :
    toReal v =
      v.map
        { (Int.castAddHom ℝ).withTopMap with
          monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h } rfl := (rfl)

/-- Evaluation formula for `AddValuation.toReal`. -/
@[simp, grind =]
theorem toReal_apply (x : R) : toReal v x = (v x).map ((↑) : ℤ → ℝ) := (rfl)

/-- `v.toReal x = ⊤` iff `v x = ⊤`. -/
@[grind =]
theorem toReal_eq_top_iff {x : R} : toReal v x = ⊤ ↔ v x = ⊤ := by
  rw [toReal_apply, WithTop.map_eq_top_iff]

/-- If only `0` has valuation `⊤` under `v`, then `v.toReal` takes integer values on nonzero
elements. -/
theorem toReal_exists_int (hv : ∀ x : R, v x = ⊤ → x = 0) {x : R} (hx : x ≠ 0) :
    ∃ n : ℤ, toReal v x = ((n : ℝ) : WithTop ℝ) := by
  have hne : v x ≠ ⊤ := mt (hv x) hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  exact ⟨n, by rw [toReal_apply, ← hn, WithTop.map_coe]⟩

/-- Pushforward of a `WithTop ℤ`-valued additive valuation to `WithTop ℚ`. -/
noncomputable def toRat : AddValuation R (WithTop ℚ) :=
  v.map
    { (Int.castAddHom ℚ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h } rfl

/-- Definitional unfolding of `AddValuation.toRat`. -/
theorem toRat_def :
    toRat v =
      v.map
        { (Int.castAddHom ℚ).withTopMap with
          monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h } rfl := (rfl)

/-- Evaluation formula for `AddValuation.toRat`. -/
@[simp, grind =]
theorem toRat_apply (x : R) : toRat v x = (v x).map ((↑) : ℤ → ℚ) := (rfl)

end ToReal

end AddValuation

namespace IsDiscreteValuationRing

/-- Canonical `WithTop ℝ`-valued additive valuation on a discrete valuation ring `R`. -/
noncomputable def dvrRealAddVal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    AddValuation R (WithTop ℝ) :=
  AddValuation.toReal (dvrIntAddVal R)

/-- Definitional unfolding of `IsDiscreteValuationRing.dvrRealAddVal`. -/
theorem dvrRealAddVal_def (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    dvrRealAddVal R = AddValuation.toReal (dvrIntAddVal R) := (rfl)

/-- Evaluating `dvrRealAddVal R` casts `IsDiscreteValuationRing.addVal R` to `WithTop ℝ`. -/
@[simp, grind =]
theorem dvrRealAddVal_apply {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (x : R) :
    dvrRealAddVal R x = ENat.map (Nat.cast : ℕ → ℝ) (IsDiscreteValuationRing.addVal R x) := by
  rw [dvrRealAddVal_def, AddValuation.toReal_apply, dvrIntAddVal_apply]
  cases IsDiscreteValuationRing.addVal R x using ENat.recTopCoe <;> simp

end IsDiscreteValuationRing

/-! ### 2. Secant slopes $m_i(f)$ and Newton index $e(f)$ -/

namespace Polynomial

section SlopesAndIndex
variable {R : Type*} [Ring R]

/-- The secant slope $m_i(f) = (v(a_n) - v(a_i)) / (n - i)$ in `WithBot ℚ` for $0 \le i < n$,
where $n = \deg f$. Returns `⊥` ($-\infty$) when $i \ge n$, $v(a_i) = \top$, or $v(a_n) = \top$. -/
noncomputable def newtonSlopeAt (f : R[X]) (v : AddValuation R (WithTop ℤ)) (i : ℕ) :
    WithBot ℚ :=
  if i < f.natDegree then
    match v f.leadingCoeff, v (f.coeff i) with
    | (vn : ℤ), (vi : ℤ) => (((vn - vi : ℤ) : ℚ) / ((f.natDegree - i : ℕ) : ℚ) : ℚ)
    | _, _ => ⊥
  else ⊥

/-- Definitional unfolding of `Polynomial.newtonSlopeAt`. -/
theorem newtonSlopeAt_def (f : R[X]) (v : AddValuation R (WithTop ℤ)) (i : ℕ) :
    newtonSlopeAt f v i =
      if i < f.natDegree then
        match v f.leadingCoeff, v (f.coeff i) with
        | (vn : ℤ), (vi : ℤ) => (((vn - vi : ℤ) : ℚ) / ((f.natDegree - i : ℕ) : ℚ) : ℚ)
        | _, _ => ⊥
      else ⊥ := (rfl)

/-- For indices `i ≥ f.natDegree`, `newtonSlopeAt` is `⊥`. -/
@[simp, grind =]
theorem newtonSlopeAt_of_le (f : R[X]) (v : AddValuation R (WithTop ℤ)) {i : ℕ}
    (hi : f.natDegree ≤ i) : newtonSlopeAt f v i = ⊥ := by
  rw [newtonSlopeAt_def, ite_eq_right_iff]
  intro hlt
  exact absurd (hlt.trans_le hi) (lt_irrefl _)

/-- When `f.coeff i = 0`, `newtonSlopeAt` is `⊥`. -/
@[simp, grind =]
theorem newtonSlopeAt_of_coeff_eq_zero (f : R[X]) (v : AddValuation R (WithTop ℤ)) {i : ℕ}
    (hc : f.coeff i = 0) : newtonSlopeAt f v i = ⊥ := by
  rw [newtonSlopeAt_def]
  split_ifs with hi
  · rw [hc, v.map_zero]
    cases v f.leadingCoeff using WithTop.recTopCoe <;> rfl
  · rfl

/-- Evaluation formula for `newtonSlopeAt` when `i < f.natDegree` and both the leading and `i`-th
coefficients have finite integer valuations. -/
theorem newtonSlopeAt_of_eq_coe {f : R[X]} {v : AddValuation R (WithTop ℤ)} {i : ℕ}
    (hi : i < f.natDegree) {vn vi : ℤ} (hvn : v f.leadingCoeff = vn) (hvi : v (f.coeff i) = vi) :
    newtonSlopeAt f v i = (((vn - vi : ℤ) : ℚ) / ((f.natDegree - i : ℕ) : ℚ) : ℚ) := by
  rw [newtonSlopeAt_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h, hvn, hvi]

/-- The Newton index $e(f) = \max_{0 \le i \le n - 1} m_i(f)$ in `WithBot ℚ`. For a monomial
$a_n X^n$ or constant polynomial it takes value `⊥` ($-\infty$). -/
noncomputable def newtonIndex (f : R[X]) (v : AddValuation R (WithTop ℤ)) : WithBot ℚ :=
  (Finset.range f.natDegree).sup (newtonSlopeAt f v)

/-- Definitional unfolding of `Polynomial.newtonIndex`. -/
theorem newtonIndex_def (f : R[X]) (v : AddValuation R (WithTop ℤ)) :
    newtonIndex f v = (Finset.range f.natDegree).sup (newtonSlopeAt f v) := (rfl)

/-- The zero polynomial has Newton index `⊥`. -/
@[simp, grind =]
theorem newtonIndex_zero (v : AddValuation R (WithTop ℤ)) :
    newtonIndex (0 : R[X]) v = ⊥ := by
  simp [newtonIndex_def]

/-- Every constant polynomial has Newton index `⊥`. -/
@[simp, grind =]
theorem newtonIndex_C (v : AddValuation R (WithTop ℤ)) (c : R) :
    newtonIndex (C c) v = ⊥ := by
  simp [newtonIndex_def]

/-- Each secant slope $m_i(f)$ for $i < \deg f$ is bounded above by $e(f)$. -/
theorem newtonSlopeAt_le_newtonIndex (f : R[X]) (v : AddValuation R (WithTop ℤ)) {i : ℕ}
    (hi : i < f.natDegree) : newtonSlopeAt f v i ≤ newtonIndex f v :=
  Finset.le_sup (f := newtonSlopeAt f v) (Finset.mem_range.mpr hi)

/-- Upper bound characterization of `Polynomial.newtonIndex`. -/
theorem newtonIndex_le_iff (f : R[X]) (v : AddValuation R (WithTop ℤ)) (x : WithBot ℚ) :
    newtonIndex f v ≤ x ↔ ∀ i < f.natDegree, newtonSlopeAt f v i ≤ x := by
  simp [newtonIndex_def]

/-- If `f.newtonIndex v ≠ ⊥`, some index $i < \deg f$ attains $m_i(f) = e(f)$. -/
theorem exists_newtonSlopeAt_eq_newtonIndex {f : R[X]} {v : AddValuation R (WithTop ℤ)}
    (hne : newtonIndex f v ≠ ⊥) :
    ∃ i < f.natDegree, newtonSlopeAt f v i = newtonIndex f v := by
  classical
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [newtonIndex_def, h0, Finset.range_zero, Finset.sup_empty] at hne
    exact (hne rfl).elim
  · obtain ⟨i, hi, hisup⟩ := Finset.exists_mem_eq_sup (Finset.range f.natDegree)
      ⟨0, Finset.mem_range.mpr hpos⟩ (newtonSlopeAt f v)
    exact ⟨i, Finset.mem_range.mp hi, hisup.symm⟩

/-- If $m_s(f)$ strictly exceeds $m_i(f)$ for all $i \in \{0, \dots, n - 1\}$ with $i \ne s$, then
$e(f) = m_s(f)$. -/
theorem newtonIndex_eq_of_strict_max {f : R[X]} {v : AddValuation R (WithTop ℤ)} {s : ℕ}
    (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s → newtonSlopeAt f v i < newtonSlopeAt f v s) :
    newtonIndex f v = newtonSlopeAt f v s := by
  refine le_antisymm ((newtonIndex_le_iff f v _).mpr fun i hi ↦ ?_)
    (newtonSlopeAt_le_newtonIndex f v hs)
  rcases eq_or_ne i s with rfl | his
  · exact le_rfl
  · exact (hmax i hi his).le

/-- Exact valuation inequality equivalent to `f.newtonSlopeAt v i ≤ (q : ℚ)` for `i < f.natDegree`
when both `f.leadingCoeff` and `f.coeff i` have finite valuation. -/
theorem newtonSlopeAt_le_coe_iff {f : R[X]} {v : AddValuation R (WithTop ℤ)} {i : ℕ}
    (hi : i < f.natDegree) {vn vi : ℤ} (hvn : v f.leadingCoeff = vn) (hvi : v (f.coeff i) = vi)
    (q : ℚ) :
    newtonSlopeAt f v i ≤ (q : ℚ) ↔
      ((vn - vi : ℤ) : ℚ) ≤ ((f.natDegree - i : ℕ) : ℚ) * q := by
  rw [newtonSlopeAt_of_eq_coe hi hvn hvi, WithBot.coe_le_coe]
  have hpos : (0 : ℚ) < ((f.natDegree - i : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  rw [div_le_iff₀ hpos, mul_comm]

/-- Exact valuation equality equivalent to `f.newtonSlopeAt v i = (q : ℚ)` for `i < f.natDegree`
when both `f.leadingCoeff` and `f.coeff i` have finite valuation. -/
theorem newtonSlopeAt_eq_coe_iff {f : R[X]} {v : AddValuation R (WithTop ℤ)} {i : ℕ}
    (hi : i < f.natDegree) {vn vi : ℤ} (hvn : v f.leadingCoeff = vn) (hvi : v (f.coeff i) = vi)
    (q : ℚ) :
    newtonSlopeAt f v i = (q : ℚ) ↔
      ((vn - vi : ℤ) : ℚ) = ((f.natDegree - i : ℕ) : ℚ) * q := by
  rw [newtonSlopeAt_of_eq_coe hi hvn hvi, WithBot.coe_eq_coe]
  have hpos : (0 : ℚ) < ((f.natDegree - i : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  rw [div_eq_iff hpos.ne', mul_comm]

/-- Exact valuation strict inequality equivalent to `f.newtonSlopeAt v i < (q : ℚ)`. -/
theorem newtonSlopeAt_lt_coe_iff {f : R[X]} {v : AddValuation R (WithTop ℤ)} {i : ℕ}
    (hi : i < f.natDegree) {vn vi : ℤ} (hvn : v f.leadingCoeff = vn) (hvi : v (f.coeff i) = vi)
    (q : ℚ) :
    newtonSlopeAt f v i < (q : ℚ) ↔
      ((vn - vi : ℤ) : ℚ) < ((f.natDegree - i : ℕ) : ℚ) * q := by
  rw [newtonSlopeAt_of_eq_coe hi hvn hvi, WithBot.coe_lt_coe]
  have hpos : (0 : ℚ) < ((f.natDegree - i : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  rw [div_lt_iff₀ hpos, mul_comm]

/-- If `f.newtonSlopeAt v i ≠ ⊥`, then `i < f.natDegree` and `v (f.coeff i) ≠ ⊤`. -/
theorem lt_natDegree_and_coeff_ne_zero_of_newtonSlopeAt_ne_bot
    {f : R[X]} {v : AddValuation R (WithTop ℤ)} {i : ℕ} (hne : newtonSlopeAt f v i ≠ ⊥) :
    i < f.natDegree ∧ v (f.coeff i) ≠ ⊤ := by
  rw [newtonSlopeAt_def] at hne
  split_ifs at hne with hi
  · refine ⟨hi, fun htop ↦ ?_⟩
    rw [htop] at hne
    cases hvn : v f.leadingCoeff using WithTop.recTopCoe <;> simp [hvn] at hne
  · exact (hne rfl).elim

private lemma coeff_val_ne_top {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) {x : R} (hx : x ≠ 0) : ∃ z : ℤ, v x = z :=
  let ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (mt (hv x) hx)
  ⟨z, hz.symm⟩

private lemma coeff_lower_bound_of_newtonIndex_le {f : R[X]} {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) {μ : ℚ} (hle : newtonIndex f v ≤ μ)
    {vn : ℤ} (hvn : v f.leadingCoeff = vn) (i : ℕ) :
    (((vn : ℚ) - ((f.natDegree - i : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) ≤
      AddValuation.toRat v (f.coeff i) := by
  rcases eq_or_ne (f.coeff i) 0 with h0 | hne
  · rw [h0, (AddValuation.toRat v).map_zero]
    exact le_top
  obtain ⟨vi, hvi⟩ := coeff_val_ne_top hv hne
  have hrat : AddValuation.toRat v (f.coeff i) = (vi : ℚ) := by
    rw [AddValuation.toRat_apply, hvi, WithTop.map_coe]
  rw [hrat, WithTop.coe_le_coe]
  have hi_le : i ≤ f.natDegree := le_natDegree_of_ne_zero hne
  rcases eq_or_lt_of_le hi_le with rfl | hlt
  · rw [leadingCoeff] at hvn
    have heq : vi = vn := WithTop.coe_eq_coe.mp (hvi.symm.trans hvn)
    rw [heq, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
  · have hslope : newtonSlopeAt f v i ≤ μ :=
      (newtonSlopeAt_le_newtonIndex f v hlt).trans hle
    rw [newtonSlopeAt_le_coe_iff hlt hvn hvi μ] at hslope
    push_cast at hslope ⊢
    linarith

private lemma newtonSlopeAt_le_of_coeff_lower_bound {f : R[X]} {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) {vn : ℤ} (hvn : v f.leadingCoeff = vn) (μ : ℚ)
    (hbound : ∀ i < f.natDegree,
      (((vn : ℚ) - ((f.natDegree - i : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) ≤
        AddValuation.toRat v (f.coeff i)) :
    newtonIndex f v ≤ μ := by
  rw [newtonIndex_le_iff]
  intro i hi
  rcases eq_or_ne (f.coeff i) 0 with h0 | hne
  · rw [newtonSlopeAt_of_coeff_eq_zero f v h0]
    exact bot_le
  obtain ⟨vi, hvi⟩ := coeff_val_ne_top hv hne
  rw [newtonSlopeAt_le_coe_iff hi hvn hvi μ]
  have hb := hbound i hi
  rw [AddValuation.toRat_apply, hvi, WithTop.map_coe, WithTop.coe_le_coe] at hb
  push_cast at hb ⊢
  linarith

private lemma exists_min_contact_index {f : R[X]} {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) {μ : ℚ} (hle : newtonIndex f v ≤ μ)
    {vn : ℤ} (hvn : v f.leadingCoeff = vn) :
    ∃ i₀ ≤ f.natDegree,
      AddValuation.toRat v (f.coeff i₀) =
        (((vn : ℚ) - ((f.natDegree - i₀ : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) ∧
      (∀ i < i₀,
        (((vn : ℚ) - ((f.natDegree - i : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) <
          AddValuation.toRat v (f.coeff i)) ∧
      (i₀ < f.natDegree ↔ newtonIndex f v = μ) := by
  classical
  let P : ℕ → Prop := fun i ↦
    i ≤ f.natDegree ∧
      AddValuation.toRat v (f.coeff i) =
        (((vn : ℚ) - ((f.natDegree - i : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ)
  have hex : ∃ i, P i := by
    refine ⟨f.natDegree, le_rfl, ?_⟩
    rw [← leadingCoeff, AddValuation.toRat_apply, hvn, WithTop.map_coe, Nat.sub_self,
      Nat.cast_zero, zero_mul, sub_zero]
  set i₀ := Nat.find hex
  have hi₀ : P i₀ := Nat.find_spec hex
  have hlt_lt : ∀ i < i₀,
      (((vn : ℚ) - ((f.natDegree - i : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) <
        AddValuation.toRat v (f.coeff i) := by
    intro i hi
    have hnot := Nat.find_min hex hi
    have hle_i := coeff_lower_bound_of_newtonIndex_le hv hle hvn i
    refine lt_of_le_of_ne hle_i fun heq ↦ hnot ⟨hi.le.trans hi₀.1, heq.symm⟩
  refine ⟨i₀, hi₀.1, hi₀.2, hlt_lt, ?_⟩
  constructor
  · intro hi₀_lt
    refine le_antisymm hle ?_
    rcases eq_or_ne (f.coeff i₀) 0 with h0 | hne
    · have htop := hi₀.2
      rw [h0, (AddValuation.toRat v).map_zero] at htop
      exact (WithTop.top_ne_coe htop).elim
    obtain ⟨vi, hvi⟩ := coeff_val_ne_top hv hne
    have hEq : newtonSlopeAt f v i₀ = μ := by
      rw [newtonSlopeAt_eq_coe_iff hi₀_lt hvn hvi μ]
      have hrat := hi₀.2
      rw [AddValuation.toRat_apply, hvi, WithTop.map_coe, WithTop.coe_eq_coe] at hrat
      push_cast at hrat ⊢
      linarith
    exact hEq ▸ newtonSlopeAt_le_newtonIndex f v hi₀_lt
  · intro heq
    have hne_bot : newtonIndex f v ≠ ⊥ := by rw [heq]; exact WithBot.coe_ne_bot
    obtain ⟨i, hi, his⟩ := exists_newtonSlopeAt_eq_newtonIndex hne_bot
    have hi_ne0 : f.coeff i ≠ 0 := fun h0 ↦ by
      rw [newtonSlopeAt_of_coeff_eq_zero f v h0] at his
      exact hne_bot his.symm
    obtain ⟨vi, hvi⟩ := coeff_val_ne_top hv hi_ne0
    have his' : newtonSlopeAt f v i = μ := his.trans heq
    rw [newtonSlopeAt_eq_coe_iff hi hvn hvi μ] at his'
    have hPi : P i := by
      refine ⟨hi.le, ?_⟩
      rw [AddValuation.toRat_apply, hvi, WithTop.map_coe, WithTop.coe_eq_coe]
      push_cast at his' ⊢
      linarith
    exact (Nat.find_min' hex hPi).trans_lt hi

end SlopesAndIndex

/-! ### 3. Multiplicativity identity $e(fg) = \max(e(f), e(g))$ -/

section ProductIdentity
variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Multiplicativity of the Newton index.** For nonconstant polynomials $f, g \in R[X]$ over an
integral domain $R$ with an integer-valued valuation $v$ satisfying $v(x) = \top \implies x = 0$,
one has $e(fg) = \max(e(f), e(g))$. -/
theorem newtonIndex_mul {f g : R[X]} {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) :
    newtonIndex (f * g) v = max (newtonIndex f v) (newtonIndex g v) := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  have hg0 : g ≠ 0 := by intro h; simp [h] at hg
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := natDegree_mul hf0 hg0
  obtain ⟨vn, hvn⟩ := coeff_val_ne_top hv (leadingCoeff_ne_zero.mpr hf0)
  obtain ⟨wm, hwm⟩ := coeff_val_ne_top hv (leadingCoeff_ne_zero.mpr hg0)
  have hvw : v (f * g).leadingCoeff = (vn + wm : ℤ) := by
    rw [leadingCoeff_mul, v.map_mul, hvn, hwm, WithTop.coe_add]
  rcases eq_or_ne (max (newtonIndex f v) (newtonIndex g v)) ⊥ with hbot | hne_bot
  · have hf_bot : newtonIndex f v = ⊥ := le_bot_iff.mp (hbot ▸ le_max_left _ _)
    have hg_bot : newtonIndex g v = ⊥ := le_bot_iff.mp (hbot ▸ le_max_right _ _)
    rw [hbot, eq_bot_iff, newtonIndex_le_iff]
    intro k hk
    have hk_eq : (f * g).coeff k = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have hfi : x.1 < f.natDegree → f.coeff x.1 = 0 := fun hlt ↦ by
        by_contra hne
        obtain ⟨vi, hvi⟩ := coeff_val_ne_top hv hne
        have hs := newtonSlopeAt_le_newtonIndex f v hlt
        rw [hf_bot, le_bot_iff, newtonSlopeAt_of_eq_coe hlt hvn hvi] at hs
        exact WithBot.coe_ne_bot hs
      have hgj : x.2 < g.natDegree → g.coeff x.2 = 0 := fun hlt ↦ by
        by_contra hne
        obtain ⟨vj, hvj⟩ := coeff_val_ne_top hv hne
        have hs := newtonSlopeAt_le_newtonIndex g v hlt
        rw [hg_bot, le_bot_iff, newtonSlopeAt_of_eq_coe hlt hwm hvj] at hs
        exact WithBot.coe_ne_bot hs
      rcases lt_trichotomy x.1 f.natDegree with hx1 | hx1 | hx1
      · rw [hfi hx1, zero_mul]
      · have hx2 : x.2 < g.natDegree := by omega
        rw [hgj hx2, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
    rw [newtonSlopeAt_of_coeff_eq_zero _ v hk_eq]
  obtain ⟨μ, hμ⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  have hμ_eq : max (newtonIndex f v) (newtonIndex g v) = μ := hμ.symm
  have hfle : newtonIndex f v ≤ μ := hμ_eq ▸ le_max_left _ _
  have hgle : newtonIndex g v ≤ μ := hμ_eq ▸ le_max_right _ _
  rw [hμ_eq]
  refine le_antisymm ?_ ?_
  · refine newtonSlopeAt_le_of_coeff_lower_bound hv hvw μ fun k hk ↦ ?_
    rw [coeff_mul]
    refine AddValuation.map_le_sum (AddValuation.toRat v) fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 ≤ f.natDegree
    · by_cases hx2 : x.2 ≤ g.natDegree
      · have h1 := coeff_lower_bound_of_newtonIndex_le hv hfle hvn x.1
        have h2 := coeff_lower_bound_of_newtonIndex_le hv hgle hwm x.2
        rw [(AddValuation.toRat v).map_mul]
        refine le_trans ?_ (add_le_add h1 h2)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        have hadd_eq : ((f * g).natDegree - k : ℕ) =
            (f.natDegree - x.1) + (g.natDegree - x.2) := by omega
        push_cast [hadd_eq]
        ring_nf
        exact le_rfl
      · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hx2), mul_zero,
          (AddValuation.toRat v).map_zero]
        exact le_top
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hx1), zero_mul, (AddValuation.toRat v).map_zero]
      exact le_top
  · obtain ⟨i₀, hi₀_le, hi₀_eq, hi₀_lt, hi₀_iff⟩ :=
      exists_min_contact_index hv hfle hvn
    obtain ⟨j₀, hj₀_le, hj₀_eq, hj₀_lt, hj₀_iff⟩ :=
      exists_min_contact_index hv hgle hwm
    have hk₀_lt : i₀ + j₀ < (f * g).natDegree := by
      have hmax_case : newtonIndex f v = μ ∨ newtonIndex g v = μ := by
        rcases le_total (newtonIndex f v) (newtonIndex g v) with hle' | hle'
        · exact .inr (by rwa [max_eq_right hle'] at hμ_eq)
        · exact .inl (by rwa [max_eq_left hle'] at hμ_eq)
      rcases hmax_case with hf_eq | hg_eq
      · have := hi₀_iff.mpr hf_eq
        omega
      · have := hj₀_iff.mpr hg_eq
        omega
    have hcoeff_val : AddValuation.toRat v ((f * g).coeff (i₀ + j₀)) =
        AddValuation.toRat v (f.coeff i₀ * g.coeff j₀) := by
      have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
      rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
      refine AddValuation.map_add_eq_of_lt_left (AddValuation.toRat v) ?_
      have htarget : AddValuation.toRat v (f.coeff i₀ * g.coeff j₀) =
          ((((vn + wm : ℤ) : ℚ) -
            (((f.natDegree - i₀ : ℕ) + (g.natDegree - j₀ : ℕ) : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) := by
        rw [(AddValuation.toRat v).map_mul, hi₀_eq, hj₀_eq, ← WithTop.coe_add, WithTop.coe_eq_coe]
        push_cast
        ring
      rw [htarget]
      refine AddValuation.map_lt_sum (AddValuation.toRat v) WithTop.coe_ne_top fun x hx ↦ ?_
      obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
      have hx_sum : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hx_mem
      have h1 : x.1 ≤ f.natDegree →
          (((vn : ℚ) - ((f.natDegree - x.1 : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) ≤
            AddValuation.toRat v (f.coeff x.1) :=
        fun _ ↦ coeff_lower_bound_of_newtonIndex_le hv hfle hvn x.1
      have h2 : x.2 ≤ g.natDegree →
          (((wm : ℚ) - ((g.natDegree - x.2 : ℕ) : ℚ) * μ : ℚ) : WithTop ℚ) ≤
            AddValuation.toRat v (g.coeff x.2) :=
        fun _ ↦ coeff_lower_bound_of_newtonIndex_le hv hgle hwm x.2
      by_cases hx1 : x.1 ≤ f.natDegree
      · by_cases hx2 : x.2 ≤ g.natDegree
        · have hsub_eq : (f.natDegree - x.1) + (g.natDegree - x.2) =
              (f.natDegree - i₀) + (g.natDegree - j₀) := by omega
          have hsub_rat : ((f.natDegree - x.1 : ℕ) : ℚ) + ((g.natDegree - x.2 : ℕ) : ℚ) =
              ((f.natDegree - i₀ : ℕ) : ℚ) + ((g.natDegree - j₀ : ℕ) : ℚ) := by
            exact_mod_cast hsub_eq
          have hne_i : x.1 ≠ i₀ := fun heq ↦ hx_ne (Prod.ext heq (by omega))
          rw [(AddValuation.toRat v).map_mul]
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · have hs1 := hi₀_lt x.1 hlt
            have hs2 := h2 hx2
            have hsum := WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hs1 hs2
            refine lt_of_eq_of_lt ?_ hsum
            rw [← WithTop.coe_add, WithTop.coe_eq_coe]
            push_cast
            linear_combination μ * hsub_rat
          · have hs1 := h1 hx1
            have hs2 := hj₀_lt x.2 (by omega)
            have hsum := WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hs1 hs2
            refine lt_of_eq_of_lt ?_ hsum
            rw [← WithTop.coe_add, WithTop.coe_eq_coe]
            push_cast
            linear_combination μ * hsub_rat
        · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hx2), mul_zero,
            (AddValuation.toRat v).map_zero]
          exact WithTop.coe_lt_top _
      · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hx1), zero_mul,
          (AddValuation.toRat v).map_zero]
        exact WithTop.coe_lt_top _
    have hfg_k0_ne : (f * g).coeff (i₀ + j₀) ≠ 0 := by
      intro h0
      rw [h0, (AddValuation.toRat v).map_zero, (AddValuation.toRat v).map_mul, hi₀_eq, hj₀_eq,
        ← WithTop.coe_add] at hcoeff_val
      exact WithTop.top_ne_coe hcoeff_val
    obtain ⟨vk0, hvk0⟩ := coeff_val_ne_top hv hfg_k0_ne
    have hvk0_rat : (vk0 : ℚ) =
        ((vn + wm : ℤ) : ℚ) - (((f.natDegree - i₀) + (g.natDegree - j₀) : ℕ) : ℚ) * μ := by
      have hrat := hcoeff_val
      rw [AddValuation.toRat_apply, hvk0, WithTop.map_coe, (AddValuation.toRat v).map_mul,
        hi₀_eq, hj₀_eq, ← WithTop.coe_add, WithTop.coe_eq_coe] at hrat
      push_cast at hrat ⊢
      linarith
    have hslope_eq : newtonSlopeAt (f * g) v (i₀ + j₀) = μ := by
      rw [newtonSlopeAt_eq_coe_iff hk₀_lt hvw hvk0 μ]
      have hsub_deg : (f * g).natDegree - (i₀ + j₀) = (f.natDegree - i₀) + (g.natDegree - j₀) := by
        rw [hdeg]; omega
      push_cast
      rw [hsub_deg, hvk0_rat]
      push_cast
      ring
    exact hslope_eq ▸ newtonSlopeAt_le_newtonIndex (f * g) v hk₀_lt

end ProductIdentity

/-- Multiplicativity of the Newton index over a discrete valuation ring `R`. -/
theorem newtonIndex_dvrIntAddVal_mul {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {f g : R[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) :
    newtonIndex (f * g) (IsDiscreteValuationRing.dvrIntAddVal R) =
      max (newtonIndex f (IsDiscreteValuationRing.dvrIntAddVal R))
        (newtonIndex g (IsDiscreteValuationRing.dvrIntAddVal R)) :=
  newtonIndex_mul (fun _ hx ↦ IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx) hf hg

/-! ### 4. Bridge to Newton polygons and finite Newton slopes -/

section NewtonPolygonBridge
variable {R : Type*} [Ring R]

/-- When `f.newtonIndex v ≤ (q : ℚ)` for a nonconstant polynomial `f` whose valuation takes `⊤`
only at `0`, every finite slope of `f.newtonPolygon v.toReal` is at most `(q : ℝ)`. -/
theorem forall_mem_newtonSlopes_le_of_newtonIndex_le {f : R[X]} {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) (hf : 1 ≤ f.natDegree) {q : ℚ}
    (hle : newtonIndex f v ≤ q) :
    ∀ s ∈ f.newtonSlopes (AddValuation.toReal v), s ≤ (q : ℝ) := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  obtain ⟨vn, hvn⟩ := WithTop.ne_top_iff_exists.mp
    (mt (hv f.leadingCoeff) (leadingCoeff_ne_zero.mpr hf0))
  replace hvn : v f.leadingCoeff = vn := hvn.symm
  have hv_real : ∀ x : R, AddValuation.toReal v x = ⊤ → x = 0 := fun x hx ↦
    hv x ((AddValuation.toReal_eq_top_iff v).mp hx)
  let H : ℕ → WithTop ℝ := fun n ↦
    (((vn : ℝ) + (q : ℝ) * ((n : ℝ) - f.natDegree) : ℝ) : WithTop ℝ)
  have hH_eq : H = fun n : ℕ ↦
      ((((vn : ℝ) - (q : ℝ) * f.natDegree) + (q : ℝ) * n : ℝ) : WithTop ℝ) := by
    funext n
    simp only [H]
    ring_nf
  have hH_conv : IsConvexSeq H :=
    hH_eq ▸ isConvexSeq_affine ((vn : ℝ) - (q : ℝ) * f.natDegree) (q : ℝ)
  have hH_le : ∀ n, H n ≤ AddValuation.toReal v (f.coeff n) := by
    intro n
    rcases eq_or_ne (f.coeff n) 0 with h0 | hne
    · rw [h0, (AddValuation.toReal v).map_zero]; exact le_top
    obtain ⟨vn_n, hvn_n⟩ := WithTop.ne_top_iff_exists.mp (mt (hv (f.coeff n)) hne)
    replace hvn_n : v (f.coeff n) = vn_n := hvn_n.symm
    rw [AddValuation.toReal_apply, hvn_n, WithTop.map_coe, WithTop.coe_le_coe]
    have hn_le : n ≤ f.natDegree := le_natDegree_of_ne_zero hne
    rcases eq_or_lt_of_le hn_le with rfl | hlt
    · rw [leadingCoeff] at hvn
      have heq : vn_n = vn := WithTop.coe_eq_coe.mp (hvn_n.symm.trans hvn)
      rw [heq, sub_self, mul_zero, add_zero]
    · have hs := (newtonSlopeAt_le_newtonIndex f v hlt).trans hle
      rw [newtonSlopeAt_le_coe_iff hlt hvn hvn_n q] at hs
      have hsR : ((vn - vn_n : ℤ) : ℝ) ≤ ((f.natDegree - n : ℕ) : ℝ) * (q : ℝ) := by
        exact_mod_cast hs
      rw [Nat.cast_sub hn_le] at hsR
      push_cast at hsR
      linarith
  have hH_poly : H ≤ f.newtonPolygon (AddValuation.toReal v) := le_newtonPolygon hH_conv hH_le
  intro s hs
  obtain ⟨k, hk, rfl⟩ := (mem_newtonSlopes f (AddValuation.toReal v)).mp hs
  rw [finiteEdges_newtonPolygon f (AddValuation.toReal v) hv_real, Set.mem_Ico] at hk
  have hk_ne : f.newtonPolygon (AddValuation.toReal v) k ≠ ⊤ :=
    (newtonPolygon_ne_top_iff (AddValuation.toReal v) hv_real hf0).mpr ⟨hk.1, hk.2.le⟩
  have hunit_le_avg : (unitSlope (f.newtonPolygon (AddValuation.toReal v)) k : ℝ) *
        ((f.natDegree - k : ℕ) : ℝ) ≤
      (f.newtonPolygon (AddValuation.toReal v) f.natDegree).untop₀ -
        (f.newtonPolygon (AddValuation.toReal v) k).untop₀ := by
    have hsum_eq : (f.newtonPolygon (AddValuation.toReal v) f.natDegree).untop₀ -
        (f.newtonPolygon (AddValuation.toReal v) k).untop₀ =
        ∑ j ∈ Finset.Ico k f.natDegree, unitSlope (f.newtonPolygon (AddValuation.toReal v)) j := by
      have hfin_n : f.newtonPolygon (AddValuation.toReal v) f.natDegree ≠ ⊤ := by
        rw [newtonPolygon_natDegree, AddValuation.toReal_apply, hvn, WithTop.map_coe]
        exact WithTop.coe_ne_top
      rw [eq_coe_add_sum_unitSlope hfin_n hk.2.le, WithTop.untop₀_coe]
      ring
    rw [hsum_eq, mul_comm, ← Nat.card_Ico k f.natDegree, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact (f.isConvexSeq_newtonPolygon (AddValuation.toReal v)).monotoneOn
      ((finiteEdges_newtonPolygon f (AddValuation.toReal v) hv_real).symm ▸ Set.mem_Ico.mpr hk)
      ((finiteEdges_newtonPolygon f (AddValuation.toReal v) hv_real).symm ▸
        Set.mem_Ico.mpr ⟨hk.1.trans hj.1, hj.2⟩)
      hj.1
  have hH_k := hH_poly k
  rw [← WithTop.coe_untop₀_of_ne_top hk_ne, WithTop.coe_le_coe] at hH_k
  have hn_untop : (f.newtonPolygon (AddValuation.toReal v) f.natDegree).untop₀ = (vn : ℝ) := by
    rw [newtonPolygon_natDegree, AddValuation.toReal_apply, hvn, WithTop.map_coe,
      WithTop.untop₀_coe]
  have hdiff_le : (f.newtonPolygon (AddValuation.toReal v) f.natDegree).untop₀ -
      (f.newtonPolygon (AddValuation.toReal v) k).untop₀ ≤
        ((f.natDegree - k : ℕ) : ℝ) * (q : ℝ) := by
    rw [hn_untop, Nat.cast_sub hk.2.le]
    change ((vn : ℝ) + (q : ℝ) * ((k : ℝ) - f.natDegree)) ≤
      (f.newtonPolygon (AddValuation.toReal v) k).untop₀ at hH_k
    linarith
  have hpos_den : (0 : ℝ) < ((f.natDegree - k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk.2)
  exact le_of_mul_le_mul_right ((hunit_le_avg.trans hdiff_le).trans_eq (mul_comm _ _)) hpos_den

/-- When `s = 0`, `f.coeff 0 ≠ 0`, `1 ≤ f.natDegree`, and $m_i(f) < m_0(f)$ for all
$0 < i < \deg f$, the Newton polygon `f.newtonPolygon v.toReal` is a single straight segment
of pure slope $m_0(f)$. -/
theorem forall_mem_newtonSlopes_eq_of_newtonSlopeAt_zero_strict {f : R[X]}
    {v : AddValuation R (WithTop ℤ)} (hv : ∀ x : R, v x = ⊤ → x = 0)
    (hf0 : f.coeff 0 ≠ 0) (hfdeg : 1 ≤ f.natDegree)
    (hstrict : ∀ i < f.natDegree, i ≠ 0 → newtonSlopeAt f v i < newtonSlopeAt f v 0) :
    ∃ q : ℚ, newtonSlopeAt f v 0 = q ∧
      ∀ s ∈ f.newtonSlopes (AddValuation.toReal v), s = (q : ℝ) := by
  have hf_ne : f ≠ 0 := by intro h; simp [h] at hf0
  obtain ⟨v0, hv0⟩ := WithTop.ne_top_iff_exists.mp (mt (hv (f.coeff 0)) hf0)
  replace hv0 : v (f.coeff 0) = v0 := hv0.symm
  obtain ⟨vn, hvn⟩ := WithTop.ne_top_iff_exists.mp
    (mt (hv f.leadingCoeff) (leadingCoeff_ne_zero.mpr hf_ne))
  replace hvn : v f.leadingCoeff = vn := hvn.symm
  set q : ℚ := ((vn - v0 : ℤ) : ℚ) / (f.natDegree : ℚ)
  have hq0 : newtonSlopeAt f v 0 = q := by
    rw [newtonSlopeAt_of_eq_coe hfdeg hvn hv0]
    simp [q]
  refine ⟨q, hq0, ?_⟩
  have htr : f.trailingCoeff = f.coeff 0 := by
    rw [trailingCoeff, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0]
  have hv_tr : AddValuation.toReal v f.trailingCoeff ≠ ⊤ := by
    rw [htr, AddValuation.toReal_apply, hv0, WithTop.map_coe]
    exact WithTop.coe_ne_top
  have hv_ld : AddValuation.toReal v f.leadingCoeff ≠ ⊤ := by
    rw [AddValuation.toReal_apply, hvn, WithTop.map_coe]
    exact WithTop.coe_ne_top
  rw [forall_mem_newtonSlopes_eq_iff hv_tr hv_ld]
  have htr_deg : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0
  have htr_untop : (AddValuation.toReal v f.trailingCoeff).untop₀ = (v0 : ℝ) := by
    rw [htr, AddValuation.toReal_apply, hv0, WithTop.map_coe, WithTop.untop₀_coe]
  have hld_untop : (AddValuation.toReal v f.leadingCoeff).untop₀ = (vn : ℝ) := by
    rw [AddValuation.toReal_apply, hvn, WithTop.map_coe, WithTop.untop₀_coe]
  have hdeg_pos : (0 : ℝ) < f.natDegree := Nat.cast_pos.mpr hfdeg
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [hld_untop, htr_untop, htr_deg, Nat.cast_zero, sub_zero]
    have hq_real : (q : ℝ) = ((vn : ℝ) - (v0 : ℝ)) / (f.natDegree : ℝ) := by
      simp [q]
    rw [hq_real, div_mul_cancel₀ _ hdeg_pos.ne']
    ring
  · rcases eq_or_ne (f.coeff n) 0 with h0 | hne
    · rw [h0, (AddValuation.toReal v).map_zero]; exact le_top
    obtain ⟨v_n, hv_n⟩ := WithTop.ne_top_iff_exists.mp (mt (hv (f.coeff n)) hne)
    replace hv_n : v (f.coeff n) = v_n := hv_n.symm
    rw [htr_untop, htr_deg, Nat.cast_zero, sub_zero, AddValuation.toReal_apply, hv_n,
      WithTop.map_coe, WithTop.coe_le_coe]
    have hn_le : n ≤ f.natDegree := le_natDegree_of_ne_zero hne
    rcases eq_or_ne n 0 with rfl | h0'
    · have heq : v_n = v0 := WithTop.coe_eq_coe.mp (hv_n.symm.trans hv0)
      rw [heq, Nat.cast_zero, mul_zero, add_zero]
    · rcases eq_or_lt_of_le hn_le with rfl | hlt
      · rw [leadingCoeff] at hvn
        have heq : v_n = vn := WithTop.coe_eq_coe.mp (hv_n.symm.trans hvn)
        have hq_real : (q : ℝ) = ((vn : ℝ) - (v0 : ℝ)) / (f.natDegree : ℝ) := by simp [q]
        rw [heq, hq_real, div_mul_cancel₀ _ hdeg_pos.ne']
        linarith
      · have hs := hstrict n hlt h0'
        rw [hq0, newtonSlopeAt_lt_coe_iff hlt hvn hv_n q] at hs
        have hsR : ((vn - v_n : ℤ) : ℝ) < ((f.natDegree - n : ℕ) : ℝ) * (q : ℝ) := by
          exact_mod_cast hs
        have hq_real : (q : ℝ) = ((vn : ℝ) - (v0 : ℝ)) / (f.natDegree : ℝ) := by simp [q]
        rw [Nat.cast_sub hn_le] at hsR
        have hlin : ((v0 : ℝ) + (q : ℝ) * (n : ℝ)) < (v_n : ℝ) := by
          have hmul : (q : ℝ) * (f.natDegree : ℝ) = (vn : ℝ) - (v0 : ℝ) := by
            rw [hq_real, div_mul_cancel₀ _ hdeg_pos.ne']
          push_cast at hsR
          linarith
        exact hlin.le

end NewtonPolygonBridge

/-! ### 5. Slope GCD and slope gap invariants -/

section SlopeGcdAndGap
variable {R : Type*} [Ring R]

/-- The greatest common divisor $d = \gcd(v(a_s) - v(a_n), n - s)$ appearing in the factorization
theorems, returning `0` when either $a_s$ or $a_n$ has valuation `⊤`. -/
noncomputable def slopeGcd (f : R[X]) (v : AddValuation R (WithTop ℤ)) (s : ℕ) : ℕ :=
  match v (f.coeff s), v f.leadingCoeff with
  | (vs : ℤ), (vn : ℤ) => Int.gcd (vs - vn) (f.natDegree - s : ℤ)
  | _, _ => 0

/-- Definitional unfolding of `Polynomial.slopeGcd`. -/
theorem slopeGcd_def (f : R[X]) (v : AddValuation R (WithTop ℤ)) (s : ℕ) :
    slopeGcd f v s =
      match v (f.coeff s), v f.leadingCoeff with
      | (vs : ℤ), (vn : ℤ) => Int.gcd (vs - vn) (f.natDegree - s : ℤ)
      | _, _ => 0 := (rfl)

/-- Evaluation formula for `Polynomial.slopeGcd` when `v (f.coeff s)` and `v f.leadingCoeff` are
finite integers. -/
theorem slopeGcd_eq_of_eq_coe {f : R[X]} {v : AddValuation R (WithTop ℤ)} {s : ℕ}
    {vs vn : ℤ} (hvs : v (f.coeff s) = vs) (hvn : v f.leadingCoeff = vn) :
    slopeGcd f v s = Int.gcd (vs - vn) (f.natDegree - s : ℤ) := by
  rw [slopeGcd_def, hvs, hvn]

/-- For `s < f.natDegree` with finite valuations at `s` and `leadingCoeff`, `slopeGcd` is positive
and divides both `vn - vs` and `f.natDegree - s`, with coprime quotients. -/
theorem slopeGcd_spec {f : R[X]} {v : AddValuation R (WithTop ℤ)} {s : ℕ} (hs : s < f.natDegree)
    {vs vn : ℤ} (hvs : v (f.coeff s) = vs) (hvn : v f.leadingCoeff = vn) :
    let d := slopeGcd f v s
    0 < d ∧ (d : ℤ) ∣ vn - vs ∧ d ∣ f.natDegree - s ∧
      IsCoprime ((vn - vs) / (d : ℤ)) (((f.natDegree - s) / d : ℕ) : ℤ) := by
  rw [slopeGcd_eq_of_eq_coe hvs hvn]
  have hsub_pos : 0 < f.natDegree - s := Nat.sub_pos_of_lt hs
  have hsub_ne : (f.natDegree - s : ℤ) ≠ 0 := by omega
  have hd_pos : 0 < Int.gcd (vs - vn) (f.natDegree - s : ℤ) :=
    Int.gcd_pos_of_ne_zero_right (vs - vn) hsub_ne
  have hd_dvd_left : (Int.gcd (vs - vn) (f.natDegree - s : ℤ) : ℤ) ∣ vn - vs := by
    have h1 := Int.gcd_dvd_left (vs - vn) (f.natDegree - s : ℤ)
    simpa only [neg_sub] using dvd_neg.mpr h1
  have hd_dvd_right_int : (Int.gcd (vs - vn) (f.natDegree - s : ℤ) : ℤ) ∣ (f.natDegree - s : ℤ) :=
    Int.gcd_dvd_right (vs - vn) (f.natDegree - s : ℤ)
  have hd_dvd_right : Int.gcd (vs - vn) (f.natDegree - s : ℤ) ∣ f.natDegree - s := by
    rw [← Int.natCast_dvd_natCast]
    have hcast : ((f.natDegree - s : ℕ) : ℤ) = (f.natDegree : ℤ) - s := by omega
    rwa [hcast]
  have hcop : IsCoprime ((vn - vs) / (Int.gcd (vs - vn) (f.natDegree - s : ℤ) : ℤ))
      (((f.natDegree - s) / Int.gcd (vs - vn) (f.natDegree - s : ℤ) : ℕ) : ℤ) := by
    have hgcd_eq : Int.gcd (vn - vs) (f.natDegree - s : ℤ) =
        Int.gcd (vs - vn) (f.natDegree - s : ℤ) := by
      calc Int.gcd (vn - vs) (f.natDegree - s : ℤ)
          = Int.gcd (-(vs - vn)) (f.natDegree - s : ℤ) := by ring_nf
        _ = Int.gcd (f.natDegree - s : ℤ) (-(vs - vn)) := Int.gcd_comm _ _
        _ = Int.gcd (f.natDegree - s : ℤ) (vs - vn) := Int.gcd_neg
        _ = Int.gcd (vs - vn) (f.natDegree - s : ℤ) := Int.gcd_comm _ _
    have hnat_eq : Int.gcd (vn - vs) (f.natDegree - s : ℤ) =
        Nat.gcd (vn - vs).natAbs (f.natDegree - s) := by
      have hcast : ((f.natDegree - s : ℕ) : ℤ) = (f.natDegree : ℤ) - s := by omega
      rw [← hcast, Int.gcd_def, Int.natAbs_natCast]
    have hdiv_abs : ((vn - vs) / (Int.gcd (vs - vn) (f.natDegree - s : ℤ) : ℤ)).natAbs =
        (vn - vs).natAbs / Nat.gcd (vn - vs).natAbs (f.natDegree - s) := by
      rw [Int.natAbs_ediv, Int.natAbs_natCast,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr hd_dvd_left)) h, add_zero, ← hgcd_eq,
        hnat_eq]
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, hdiv_abs, ← hgcd_eq,
      hnat_eq]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hsub_pos)
  exact ⟨hd_pos, hd_dvd_left, hd_dvd_right, hcop⟩

/-- The scaled slope difference $u = n(n - s)(m_s(f) - m_0(f))$ in `WithBot ℚ`. Returns `⊥` if
either $m_s(f)$ or $m_0(f)$ is `⊥`. -/
noncomputable def newtonSlopeGap (f : R[X]) (v : AddValuation R (WithTop ℤ)) (s : ℕ) :
    WithBot ℚ :=
  match newtonSlopeAt f v s, newtonSlopeAt f v 0 with
  | (ms : ℚ), (m0 : ℚ) =>
    (((f.natDegree : ℚ) * ((f.natDegree - s : ℕ) : ℚ) * (ms - m0)) : ℚ)
  | _, _ => ⊥

/-- Definitional unfolding of `Polynomial.newtonSlopeGap`. -/
theorem newtonSlopeGap_def (f : R[X]) (v : AddValuation R (WithTop ℤ)) (s : ℕ) :
    newtonSlopeGap f v s =
      match newtonSlopeAt f v s, newtonSlopeAt f v 0 with
      | (ms : ℚ), (m0 : ℚ) =>
        (((f.natDegree : ℚ) * ((f.natDegree - s : ℕ) : ℚ) * (ms - m0)) : ℚ)
      | _, _ => ⊥ := (rfl)

/-- At `s = 0`, `f.newtonSlopeGap v 0` is `0` whenever `m₀(f) ≠ ⊥`. -/
@[simp, grind =]
theorem newtonSlopeGap_zero {f : R[X]} {v : AddValuation R (WithTop ℤ)}
    (h0 : newtonSlopeAt f v 0 ≠ ⊥) :
    newtonSlopeGap f v 0 = (0 : ℚ) := by
  obtain ⟨m0, hm0⟩ := WithBot.ne_bot_iff_exists.mp h0
  rw [newtonSlopeGap_def, ← hm0]
  simp

/-- Exact integer formula for `newtonSlopeGap`:
$n(n - s)(m_s(f) - m_0(f)) = n(v(a_n) - v(a_s)) - (n - s)(v(a_n) - v(a_0))$. -/
theorem newtonSlopeGap_eq_coe_int {f : R[X]} {v : AddValuation R (WithTop ℤ)} {s : ℕ}
    (hs0 : 0 < f.natDegree) (hs : s < f.natDegree) {v0 vs vn : ℤ}
    (hv0 : v (f.coeff 0) = v0) (hvs : v (f.coeff s) = vs) (hvn : v f.leadingCoeff = vn) :
    newtonSlopeGap f v s =
      (((f.natDegree : ℤ) * (vn - vs) - ((f.natDegree - s : ℕ) : ℤ) * (vn - v0) : ℤ) : ℚ) := by
  rw [newtonSlopeGap_def, newtonSlopeAt_of_eq_coe hs hvn hvs, newtonSlopeAt_of_eq_coe hs0 hvn hv0]
  have hn_pos : (f.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs0.ne'
  have hns_pos : ((f.natDegree - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hs).ne'
  rw [WithBot.coe_eq_coe]
  push_cast
  rw [Nat.sub_zero]
  field_simp

end SlopeGcdAndGap

end Polynomial

end Papers.arxiv_2308_03046
