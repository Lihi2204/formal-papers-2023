module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco Mora, "On the matrix code of
   quadratic relationships for a Goppa code", arXiv:2310.20497 (v1),
   https://arxiv.org/abs/2310.20497. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2310_20497.StructuredMatrices

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 4 Type 5 Structured Matrices, Rank-2 Counterexample, and Sharp Rank-4 Repair

This module formalizes the **Type 5** family of off-diagonal structured relationship matrices in
$\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ for binary square-free Goppa codes from
`arXiv:2310.20497v1` (Section 4, L749–803), including the index intervals $B_a$, coefficient
splittings $\gamma_{c_{(a,b)}, b}$, membership in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$, the
$\Gamma(0) = 0$ counterexample and sharp $\Gamma(0) \ne 0$ repair for the general rank lower bound
$\mathrm{rank}(\mathbf{A}) = 2\,\mathrm{rank}(\mathbf{A}_{u,l}) \ge 4$, the general sparse
two-consecutive-row rank-$4$ construction with at most $2(r+1)$ nonzero entries, and the explicit
degree-$6$ examples under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20497.type5Shift`, `Papers.arxiv_2310_20497.type5RowSet`,
  `Papers.arxiv_2310_20497.mem_type5RowSet_iff_ceil_floor`,
  `Papers.arxiv_2310_20497.type5ColIndex`, `Papers.arxiv_2310_20497.IsType5CoeffMatrix`:
  modular block shift $(u - l) \bmod m$, row index intervals $B_a$ (both as natural-number bounds
  and rational ceiling/floor intervals), column indices $c_{(a,b)}$, and valid Type 5 coefficient
  splittings of $\Gamma$.
* `Papers.arxiv_2310_20497.type5RelVec`, `Papers.arxiv_2310_20497.type5Matrix`,
  `Papers.arxiv_2310_20497.rank_type5Matrix`,
  `Papers.arxiv_2310_20497.type5Matrix_mem_quadraticRelMatrixCode`: Type 5 relationship matrices,
  block formulas, exact rank identity $\mathrm{rank}(\mathbf{A}) =
  2\,\mathrm{rank}(\mathbf{A}_{u,l})$, and membership in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$
  for binary square-free Goppa codes.
* `Papers.arxiv_2310_20497.type5CounterexamplePoly`,
  `Papers.arxiv_2310_20497.Type5CounterexampleIndex`,
  `Papers.arxiv_2310_20497.type5CounterexampleSupport`,
  `Papers.arxiv_2310_20497.type5CounterexampleCoeff`,
  `Papers.arxiv_2310_20497.type5Matrix_rank_two_counterexample_of_eval_zero`: concrete binary
  square-free Goppa code over $\mathbb{F}_{2^5}$ ($n = 30 > 27 = 3rm - 3$, $r = 2$,
  $\Gamma(z) = z^2 + z$ with $\Gamma(0) = 0$) where the unique Type 5 matrix for $u = 1, l = 0,
  s = 1$ has $\mathrm{rank}(\mathbf{A}_{1,0}) = 1$ and $\mathrm{rank}(\mathbf{A}) = 2 < 4$.
* `Papers.arxiv_2310_20497.four_le_rank_type5Matrix_of_eval_zero_ne_zero`: sharp repair proving
  $\mathrm{rank}(\mathbf{A}_{u,l}) \ge 2$ and $\mathrm{rank}(\mathbf{A}) =
  2\,\mathrm{rank}(\mathbf{A}_{u,l}) \ge 4$ for every Type 5 matrix whenever $\Gamma$ is square-free
  of degree $r$ and $\Gamma(0) \ne 0$.
* `Papers.arxiv_2310_20497.twoRowType5Coeff`,
  `Papers.arxiv_2310_20497.isType5CoeffMatrix_twoRowType5Coeff`,
  `Papers.arxiv_2310_20497.exists_two_consecutive_rows_type5Matrix`: sparse two-consecutive-row
  Type 5 construction with at most $r + 1$ nonzero entries in $\mathbf{A}_{u,l}$ (at most
  $2(r + 1)$ in $\mathbf{A}$) and exact rank $4$ when $\Gamma$ is square-free of degree $r$ with
  $\Gamma(0) \ne 0$.
* `Papers.arxiv_2310_20497.type5DegSixShiftOneCoeff`,
  `Papers.arxiv_2310_20497.type5_deg_six_shift_one_mem_and_rank_four`,
  `Papers.arxiv_2310_20497.type5DegSixShiftTwoCoeff`,
  `Papers.arxiv_2310_20497.type5_deg_six_shift_two_mem_and_rank_four`,
  `Papers.arxiv_2310_20497.type5DegSixShiftTwoTenCoeff`,
  `Papers.arxiv_2310_20497.type5_deg_six_shift_two_ten_mem_and_rank_four`: explicit $r = 6$
  constructions for $(u, l, s) = (1, 0, 1)$, $(3, 1, 8)$, and $(2, 0, 10)$, proving membership in
  $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ and unconditional exact rank $4$ for every square-free
  degree-$6$ polynomial $\Gamma$.

## Source correspondence

* `main.tex` (`arXiv:2310.20497v1`, Section 4, L749–803):
  Type 5 definition and quadratic relation (L749–780), rank lower bound and sparse
  two-consecutive-row rank-$4$ construction (L781), Example 4.5 (L782–792), and Example 4.6
  (L793–803).

## Formalization Notes

* **Section 4, Type 5 rank bound (`main.tex` L781, `arXiv:2310.20497v1`)**: Lines 749–781 allow any
  square-free Goppa polynomial $\Gamma$ of degree $r$ nonvanishing on the code support $\mathbf{x}$
  (so $0$ may be a root of $\Gamma$ whenever $0$ is omitted from $\mathbf{x}$) and state on line 781
  that since $B_a \ne \emptyset$ for all $a \in \llbracket 0, r \rrbracket$ and
  $|\llbracket 0, r \rrbracket| = r + 1 > r$, at least two rows of $\mathbf{A}_{u,l}$ are nonzero
  and linearly independent, giving $\mathrm{rank}(\mathbf{A}) = 2\,\mathrm{rank}(\mathbf{A}_{u,l})
  \ge 4$. When $\Gamma(0) = 0$ ($\gamma_0 = 0$), however, $B_0$ can be a singleton whose sole entry
  $\gamma_{c_{(0,b)}, b} = \gamma_0 = 0$ vanishes, leaving only one nonzero row in
  $\mathbf{A}_{u,l}$. The theorem `type5Matrix_rank_two_counterexample_of_eval_zero` exhibits a
  square-free binary Goppa code over $\mathbb{F}_{2^5}$ ($m = 5$, $r = 2$, $\Gamma(z) = z^2 + z$,
  injective support of size $n = 30 > 27 = 3rm - 3$ avoiding $\{0, 1\}$, $u = 1$, $l = 0$, $d = 1
  \le \lfloor \log_2 2 \rfloor$, $w = 1$, $s = 1$) satisfying every standing and local hypothesis
  of Type 5, for which $B_0 = \{0\}, B_1 = \{1\}, B_2 = \{1\}$ force a unique Type 5 matrix with
  $\mathrm{rank}(\mathbf{A}_{1,0}) = 1$ and $\mathrm{rank}(\mathbf{A}) = 2 < 4$. Adding the
  nonvanishing constant-term condition $\Gamma(0) \ne 0$ (automatic for full-support codes and
  irreducible Goppa polynomials of degree $r \ge 2$) restores the bound in full generality
  (`four_le_rank_type5Matrix_of_eval_zero_ne_zero`).
* **Formalization note on Example 4.6 (`main.tex` L794–801)**: Line 794 states $u = 2, l = 0,
  s = 10$, whereas the displayed matrix $\mathbf{A}_{3,1}$ on lines 796–801 (with squared Frobenius
  entries $\gamma_a^2$ in columns $0..3$ of row $2$ and columns $0..2$ of row $3$) corresponds to
  $u = 3, l = 1, s = 8$ ($d = 2, w = 4$). Both $\mathbf{A}_{3,1}$ (`(u, l, s) = (3, 1, 8)`) and the
  $(u, l, s) = (2, 0, 10)$ variant belong to $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ and have
  exact rank $4$ unconditionally for every square-free degree-$6$ Goppa polynomial $\Gamma$.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2310_20497

open TauCeti InformationTheory

/-! ### Type 5 shift, row intervals, coefficient splittings, and matrix construction -/

section Type5Construction

/-- Cyclic Frobenius block shift `(u - l) mod m` for `u, l : Fin m`. -/
def type5Shift (m : ℕ) (u l : Fin m) : ℕ :=
  (u.1 + m - l.1) % m

/-- Defining equation for `type5Shift`. -/
theorem type5Shift_def (m : ℕ) (u l : Fin m) :
    type5Shift m u l = (u.1 + m - l.1) % m := (rfl)

/-- `type5Shift m u l` is strictly less than `m`. -/
theorem type5Shift_lt {m : ℕ} (u l : Fin m) : type5Shift m u l < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)

/-- `1 ≤ type5Shift m u l` holds if and only if `u ≠ l`. -/
@[simp]
theorem one_le_type5Shift_iff {m : ℕ} {u l : Fin m} :
    1 ≤ type5Shift m u l ↔ u ≠ l := by
  have hu : u.1 < m := u.2
  have hl : l.1 < m := l.2
  rw [type5Shift_def]
  constructor
  · intro h heq
    subst heq
    simp at h
  · intro hne
    have hval : u.1 ≠ l.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hmod : (u.1 + m - l.1) % m = u.1 + m - l.1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hsub : u.1 + m - l.1 = (u.1 - l.1) + m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Equivalence between `2 ^ d ≤ r` and `d ≤ Nat.log 2 r` when `1 ≤ r`. -/
theorem two_pow_le_iff_le_log {d r : ℕ} (hr : 1 ≤ r) :
    2 ^ d ≤ r ↔ d ≤ Nat.log 2 r :=
  (Nat.le_log_iff_pow_le (by decide) (by omega)).symm

/-- The Type 5 row-index interval $B_a \subseteq \mathrm{Fin}\,r$ consisting of all `b : Fin r`
such that $2^d b \le a + s < 2^d b + r$. -/
def type5RowSet (r d s a : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun b : Fin r ↦ 2 ^ d * b.1 ≤ a + s ∧ a + s < 2 ^ d * b.1 + r

/-- Defining equation for `type5RowSet`. -/
theorem type5RowSet_def (r d s a : ℕ) :
    type5RowSet r d s a =
      Finset.univ.filter fun b : Fin r ↦ 2 ^ d * b.1 ≤ a + s ∧ a + s < 2 ^ d * b.1 + r := (rfl)

/-- Membership characterization for `type5RowSet`. -/
@[simp, grind =]
theorem mem_type5RowSet_iff {r d s a : ℕ} {b : Fin r} :
    b ∈ type5RowSet r d s a ↔ 2 ^ d * b.1 ≤ a + s ∧ a + s < 2 ^ d * b.1 + r := by
  simp [type5RowSet_def]

/-- Equivalence of `b ∈ type5RowSet r d s a` with the rational ceiling/floor interval
$\lceil (a + s - r + 1) / 2^d \rceil \le b \le \lfloor (a + s) / 2^d \rfloor$. -/
theorem mem_type5RowSet_iff_ceil_floor {r d s a : ℕ} {b : Fin r} :
    b ∈ type5RowSet r d s a ↔
      ⌈(((a : ℤ) + s - r + 1 : ℤ) : ℚ) / (2 ^ d : ℚ)⌉ ≤ (b.1 : ℤ) ∧
        (b.1 : ℤ) ≤ ⌊(((a : ℤ) + s : ℤ) : ℚ) / (2 ^ d : ℚ)⌋ := by
  have hpos : (0 : ℚ) < (2 ^ d : ℚ) := by positivity
  rw [mem_type5RowSet_iff, Int.ceil_le, Int.le_floor, div_le_iff₀ hpos, le_div_iff₀ hpos]
  have hp2 : ((2 ^ d : ℕ) : ℚ) = (2 ^ d : ℚ) := by push_cast; rfl
  have hcast1 :
      ((((a : ℤ) + s - r + 1 : ℤ) : ℚ) ≤ ((b.1 : ℤ) : ℚ) * (2 ^ d : ℚ)) ↔
        (a : ℤ) + s - r + 1 ≤ ((2 ^ d : ℕ) : ℤ) * (b.1 : ℤ) := by
    rw [← hp2, mul_comm ((b.1 : ℤ) : ℚ), ← Int.cast_natCast (2 ^ d), ← Int.cast_mul, Int.cast_le]
  have hcast2 :
      (((b.1 : ℤ) : ℚ) * (2 ^ d : ℚ) ≤ (((a : ℤ) + s : ℤ) : ℚ)) ↔
        ((2 ^ d : ℕ) : ℤ) * (b.1 : ℤ) ≤ (a : ℤ) + s := by
    rw [← hp2, mul_comm ((b.1 : ℤ) : ℚ), ← Int.cast_natCast (2 ^ d), ← Int.cast_mul, Int.cast_le]
  rw [hcast1, hcast2]
  omega

/-- Column index $c_{(a, b)} = a + s - 2^d b \in \mathrm{Fin}\,r$ associated with
`b ∈ type5RowSet r d s a`. -/
def type5ColIndex {r d s a : ℕ} {b : Fin r} (hb : b ∈ type5RowSet r d s a) : Fin r :=
  ⟨a + s - 2 ^ d * b.1, by
    have h := mem_type5RowSet_iff.1 hb
    omega⟩

/-- Underlying natural-number value of `type5ColIndex hb`. -/
@[simp, grind =]
theorem val_type5ColIndex {r d s a : ℕ} {b : Fin r} (hb : b ∈ type5RowSet r d s a) :
    (type5ColIndex hb).1 = a + s - 2 ^ d * b.1 := (rfl)

/-- A column index `i : Fin r` is of the form `type5ColIndex hb` for some `a ≤ r` if and only if
`s ≤ i.1 + 2 ^ d * b.1 ≤ s + r`. -/
theorem mem_type5ColIndex_range_iff {r d s : ℕ} (i b : Fin r) :
    (∃ (a : ℕ) (_ : a ≤ r) (hb : b ∈ type5RowSet r d s a), type5ColIndex hb = i) ↔
      s ≤ i.1 + 2 ^ d * b.1 ∧ i.1 + 2 ^ d * b.1 ≤ s + r := by
  constructor
  · rintro ⟨a, har, hb, rfl⟩
    have h := mem_type5RowSet_iff.1 hb
    simp only [val_type5ColIndex]
    omega
  · rintro ⟨hs1, hs2⟩
    refine ⟨i.1 + 2 ^ d * b.1 - s, by omega, ?_, ?_⟩
    · rw [mem_type5RowSet_iff]
      have : i.1 < r := i.2
      omega
    · ext
      simp only [val_type5ColIndex]
      omega

/-- Predicate expressing that `γ : Fin r → Fin r → E` is a valid **Type 5 coefficient splitting**
of a Goppa polynomial `Γ : E[X]` for parameters `(r, d, s)`: entries outside
$\{c_{(a, b)} \mid 0 \le a \le r\}$ vanish, and $\sum_{b \in B_a} \gamma_{c_{(a, b)}, b}$ equals
`Γ.coeff a` for every `0 ≤ a ≤ r`. -/
def IsType5CoeffMatrix {E : Type*} [Semiring E] (r d s : ℕ) (Γ : E[X])
    (γ : Fin r → Fin r → E) : Prop :=
  (∀ i b : Fin r, ¬ (s ≤ i.1 + 2 ^ d * b.1 ∧ i.1 + 2 ^ d * b.1 ≤ s + r) → γ i b = 0) ∧
    ∀ a ≤ r, ∑ b ∈ (type5RowSet r d s a).attach, γ (type5ColIndex b.2) b.1 = Γ.coeff a

/-- Unfolding characterization of `IsType5CoeffMatrix`. -/
@[simp, grind =]
theorem isType5CoeffMatrix_iff {E : Type*} [Semiring E] {r d s : ℕ} {Γ : E[X]}
    {γ : Fin r → Fin r → E} :
    IsType5CoeffMatrix r d s Γ γ ↔
      (∀ i b : Fin r, ¬ (s ≤ i.1 + 2 ^ d * b.1 ∧ i.1 + 2 ^ d * b.1 ≤ s + r) → γ i b = 0) ∧
        ∀ a ≤ r, ∑ b ∈ (type5RowSet r d s a).attach, γ (type5ColIndex b.2) b.1 = Γ.coeff a :=
  Iff.rfl

/-- Polynomial generating-function identity for any valid Type 5 coefficient splitting `γ`:
$\sum_{b, i < r} \gamma_{i, b} X^{i + 2^d b} = X^s \Gamma(X)$ whenever $\deg \Gamma \le r$. -/
private theorem sum_type5Coeff_X_pow_eq {E : Type*} [CommSemiring E] {r d s : ℕ} {Γ : E[X]}
    (hdeg : Γ.natDegree ≤ r) {γ : Fin r → Fin r → E} (hγ : IsType5CoeffMatrix r d s Γ γ) :
    (∑ p : Fin r × Fin r, C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1)) = X ^ s * Γ := by
  classical
  let active : Finset (Fin r × Fin r) :=
    Finset.univ.filter fun p : Fin r × Fin r ↦
      s ≤ p.2.1 + 2 ^ d * p.1.1 ∧ p.2.1 + 2 ^ d * p.1.1 ≤ s + r
  have hfilter :
      (∑ p : Fin r × Fin r, C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1)) =
        ∑ p ∈ active, C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : s ≤ p.2.1 + 2 ^ d * p.1.1 ∧ p.2.1 + 2 ^ d * p.1.1 ≤ s + r
    · simp [hp]
    · simp [hp, hγ.1 p.2 p.1 hp]
  rw [hfilter]
  have hpart :
      (∑ p ∈ active, C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1)) =
        ∑ a ∈ Finset.range (r + 1),
          ∑ p ∈ active.filter (fun p ↦ p.2.1 + 2 ^ d * p.1.1 - s = a),
            C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1) := by
    refine (Finset.sum_fiberwise_of_maps_to
      (g := fun p : Fin r × Fin r ↦ p.2.1 + 2 ^ d * p.1.1 - s) ?_ _).symm
    intro p hp
    have h := (Finset.mem_filter.1 hp).2
    rw [Finset.mem_range]
    omega
  rw [hpart]
  have hfiber : ∀ a ∈ Finset.range (r + 1),
      (∑ p ∈ active.filter (fun p ↦ p.2.1 + 2 ^ d * p.1.1 - s = a),
          C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1)) =
        C (Γ.coeff a) * X ^ (a + s) := by
    intro a ha
    have har : a ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hbij :
        (∑ p ∈ active.filter (fun p ↦ p.2.1 + 2 ^ d * p.1.1 - s = a),
            C (γ p.2 p.1) * X ^ (p.2.1 + 2 ^ d * p.1.1)) =
          ∑ b ∈ (type5RowSet r d s a).attach,
            C (γ (type5ColIndex b.2) b.1) * X ^ (a + s) := by
      refine (Finset.sum_bij
        (fun (b : {x // x ∈ type5RowSet r d s a}) _ ↦ (b.1, type5ColIndex b.2))
        (fun b _ ↦ ?_)
        (fun b₁ _ b₂ _ h ↦ Subtype.ext (Prod.mk.inj h).1)
        (fun p hp ↦ ?_)
        (fun b _ ↦ ?_)).symm
      · have hb := mem_type5RowSet_iff.1 b.2
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, val_type5ColIndex]
        omega
      · obtain ⟨hp_act, hp_eq⟩ := Finset.mem_filter.1 hp
        have hp_bds := (Finset.mem_filter.1 hp_act).2
        have hmem : p.1 ∈ type5RowSet r d s a := by
          rw [mem_type5RowSet_iff]
          have : p.2.1 < r := p.2.2
          omega
        refine ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, Prod.ext rfl ?_⟩
        ext
        simp only [val_type5ColIndex]
        omega
      · have hb := mem_type5RowSet_iff.1 b.2
        have hexp : (type5ColIndex b.2).1 + 2 ^ d * b.1.1 = a + s := by
          simp only [val_type5ColIndex]; omega
        rw [hexp]
    rw [hbij, ← Finset.sum_mul, ← map_sum, hγ.2 a har]
  rw [Finset.sum_congr rfl hfiber]
  have hΓ_sum : Γ = ∑ a ∈ Finset.range (r + 1), C (Γ.coeff a) * X ^ a :=
    Γ.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)
  conv_rhs => rw [hΓ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pow_add]
  ring

/-- Quadratic relationship vector for a **Type 5** matrix with block pair `(u, l)` and coefficient
array `γ : Fin r → Fin r → E`. -/
def type5RelVec (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (γ : Fin r → Fin r → E) : UpperTriIndex (m * r) → E :=
  ∑ p : Fin r × Fin r,
    Pi.single (upperTriPair (blockRowIndex l p.2) (blockRowIndex u p.1))
      ((γ p.2 p.1) ^ (2 ^ l.1))

/-- Defining equation for `type5RelVec`. -/
theorem type5RelVec_def (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (γ : Fin r → Fin r → E) :
    type5RelVec E u l γ =
      ∑ p : Fin r × Fin r,
        Pi.single (upperTriPair (blockRowIndex l p.2) (blockRowIndex u p.1))
          ((γ p.2 p.1) ^ (2 ^ l.1)) := (rfl)

/-- Polar-form matrix `type5Matrix E u l γ` associated with `type5RelVec E u l γ`. -/
def type5Matrix (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (γ : Fin r → Fin r → E) : Matrix (Fin (m * r)) (Fin (m * r)) E :=
  relMatrix E (type5RelVec E u l γ)

/-- Defining equation for `type5Matrix`. -/
theorem type5Matrix_def (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (γ : Fin r → Fin r → E) :
    type5Matrix E u l γ = relMatrix E (type5RelVec E u l γ) := (rfl)

/-- Every `type5Matrix` is symmetric. -/
theorem type5Matrix_isSymm (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (γ : Fin r → Fin r → E) :
    (type5Matrix E u l γ).IsSymm :=
  relMatrix_isSymm E _

/-- Entry formula for the `(u, l)` block of `type5Matrix E u l γ` when `u ≠ l`:
`matrixBlock (type5Matrix E u l γ) u l b i = (γ i b) ^ (2 ^ l.1)`. -/
theorem matrixBlock_type5Matrix_ul (E : Type*) [CommRing E] {m r : ℕ} {u l : Fin m}
    (hul : u ≠ l) (γ : Fin r → Fin r → E) (b i : Fin r) :
    matrixBlock (type5Matrix E u l γ) u l b i = (γ i b) ^ (2 ^ l.1) := by
  rw [matrixBlock_apply, type5Matrix_def, type5RelVec_def, relMatrix_sum,
    Matrix.sum_apply, Finset.sum_eq_single (b, i)]
  · have hne : blockRowIndex l i ≠ blockRowIndex u b :=
      fun h ↦ hul.symm (blockRowIndex_injective h).1
    rw [relMatrix_single_upperTriPair_apply_of_ne E hne]
    simp
  · intro p _ hp
    have hne : blockRowIndex l p.2 ≠ blockRowIndex u p.1 :=
      fun h ↦ hul.symm (blockRowIndex_injective h).1
    rw [relMatrix_single_upperTriPair_apply_of_ne E hne]
    have hnot :
        ¬ ((blockRowIndex u b = blockRowIndex l p.2 ∧
              blockRowIndex l i = blockRowIndex u p.1) ∨
            (blockRowIndex u b = blockRowIndex u p.1 ∧
              blockRowIndex l i = blockRowIndex l p.2)) := by
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact hul (blockRowIndex_injective h1).1
      · exact hp (Prod.ext (blockRowIndex_injective h1).2.symm
          (blockRowIndex_injective h2).2.symm)
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_univ (b, i)) hmem

/-- The `(l, u)` block of `type5Matrix E u l γ` is the transpose of its `(u, l)` block. -/
theorem matrixBlock_type5Matrix_lu (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (γ : Fin r → Fin r → E) :
    matrixBlock (type5Matrix E u l γ) l u = (matrixBlock (type5Matrix E u l γ) u l)ᵀ :=
  matrixBlock_symm_transpose (type5Matrix_isSymm E u l γ) u l

/-- All `r × r` blocks of `type5Matrix E u l γ` outside `{(u, l), (l, u)}` vanish when `u ≠ l`. -/
theorem matrixBlock_type5Matrix_of_ne (E : Type*) [CommRing E] {m r : ℕ} {u l : Fin m}
    (hul : u ≠ l) (γ : Fin r → Fin r → E) {u' l' : Fin m}
    (h1 : (u', l') ≠ (u, l)) (h2 : (u', l') ≠ (l, u)) :
    matrixBlock (type5Matrix E u l γ) u' l' = 0 := by
  ext b i
  rw [matrixBlock_apply, type5Matrix_def, type5RelVec_def, relMatrix_sum,
    Matrix.sum_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hne : blockRowIndex l p.2 ≠ blockRowIndex u p.1 :=
    fun h ↦ hul.symm (blockRowIndex_injective h).1
  rw [relMatrix_single_upperTriPair_apply_of_ne E hne]
  have hnot :
      ¬ ((blockRowIndex u' b = blockRowIndex l p.2 ∧
            blockRowIndex l' i = blockRowIndex u p.1) ∨
          (blockRowIndex u' b = blockRowIndex u p.1 ∧
            blockRowIndex l' i = blockRowIndex l p.2)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h2 (Prod.ext (blockRowIndex_injective ha).1 (blockRowIndex_injective hb).1)
    · exact h1 (Prod.ext (blockRowIndex_injective ha).1 (blockRowIndex_injective hb).1)
  simp [hnot]

/-- Over a field, `type5Matrix E u l γ` has rank `2 * (matrixBlock (type5Matrix E u l γ) u l).rank`
whenever `u ≠ l`. -/
theorem rank_type5Matrix (E : Type*) [Field E] {m r : ℕ} {u l : Fin m} (hul : u ≠ l)
    (γ : Fin r → Fin r → E) :
    (type5Matrix E u l γ).rank = 2 * (matrixBlock (type5Matrix E u l γ) u l).rank :=
  rank_eq_two_mul_rank_matrixBlock_of_offDiag_pair (type5Matrix_isSymm E u l γ) hul
    (fun _ _ h1 h2 ↦ matrixBlock_type5Matrix_of_ne E hul γ h1 h2)

private theorem pow_two_pow_RingHom_apply {R : Type*} [CommSemiring R] [CharP R 2]
    (k : ℕ) (z : R) : ((frobenius R 2 ^ k : R →+* R) z) = z ^ (2 ^ k) := by
  rw [RingHom.coe_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, ← pow_succ 2 k]

/-- In characteristic `2`, Frobenius-powering entries preserves the rank of the `(u, l)` block:
`(matrixBlock (type5Matrix E u l γ) u l).rank = (Matrix.of fun b i ↦ γ i b).rank`. -/
theorem rank_matrixBlock_type5Matrix_ul (E : Type*) [Field E] [CharP E 2] {m r : ℕ}
    {u l : Fin m} (hul : u ≠ l) (γ : Fin r → Fin r → E) :
    (matrixBlock (type5Matrix E u l γ) u l).rank = (Matrix.of fun b i ↦ γ i b).rank := by
  have hmap : matrixBlock (type5Matrix E u l γ) u l =
      (Matrix.of fun b i ↦ γ i b).map (frobenius E 2 ^ l.1) := by
    ext b i
    rw [matrixBlock_type5Matrix_ul E hul, Matrix.map_apply, Matrix.of_apply,
      pow_two_pow_RingHom_apply]
  rw [hmap, Matrix.rank_map]

private theorem charP_two_of_card_eq_two (F E : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) [Field E] [Algebra F E] : CharP E 2 := by
  classical
  have hcardU : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, hF]
  have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  have hneg1 : (-1 : F) = 1 := congrArg Units.val (Subsingleton.elim (-1 : Fˣ) 1)
  have h2F : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [hneg1]
      _ = 0 := add_neg_cancel 1
  have h2E : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap F E) 2, h2F, map_zero]
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2E

/-- For a binary square-free Goppa code of degree `r ≥ 1` over an extension `E / F` of degree `m`,
every Type 5 matrix `type5Matrix E u l γ` with `u ≠ l`, `d = type5Shift m u l`, `w ≤ 2 * r - 2`,
`s = 2 ^ (d - 1) * w`, and `IsType5CoeffMatrix r d s Γ γ` belongs to
$\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$. -/
theorem type5Matrix_mem_quadraticRelMatrixCode (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) {r d w s : ℕ} (hr_pos : 1 ≤ r)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hr : Γ.natDegree = r)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) {u l : Fin m} (hul : u ≠ l)
    (hd : d = type5Shift m u l) (hw : w ≤ 2 * r - 2) (hs : s = 2 ^ (d - 1) * w)
    {γ : Fin r → Fin r → E} (hγ : IsType5CoeffMatrix r d s Γ γ) :
    type5Matrix E u l γ ∈
      quadraticRelMatrixCode E (canonicalBasisWord F m r x (goppaUnit x Γ hΓ)) := by
  let _ : CharP E 2 := charP_two_of_card_eq_two F E hF
  let _ : Fintype E := Fintype.ofFinite E
  have hd_pos : 1 ≤ d := hd ▸ one_le_type5Shift_iff.2 hul
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have hsub : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 hm1
    exact hul (Subsingleton.elim u l)
  let y := goppaUnit x Γ hΓ
  let v := canonicalBasisWord F m r x y
  let e := l.1 + d + m - 2
  let wWord : ι → E := fun idx ↦ (x idx ^ w * (y idx : E) ^ 2) ^ (2 ^ e)
  have hw_lt : w < 2 * r := by omega
  have hw_mem : wWord ∈ Submodule.span E (Set.range v) :=
    goppaDual_pow_mem_span_canonicalBasisWord F hF hm x hsq hr hΓ hw_lt e
  rw [type5Matrix_def]
  refine relMatrix_mem_quadraticRelMatrixCode_of_sum_eq_sq E v (type5RelVec E u l γ) ?_ hw_mem ?_
  · intro j
    rw [type5RelVec_def, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : blockRowIndex l p.2 ≠ blockRowIndex u p.1 :=
      fun h ↦ hul.symm (blockRowIndex_injective h).1
    rw [Pi.single_eq_of_ne (upperTriPair_ne_diag_of_ne hne j)]
  · rw [type5RelVec_def, map_sum]
    simp_rw [quadraticRelEvalMap_single_upperTriPair]
    have hcardE : Fintype.card E = 2 ^ m := by
      rw [hm]
      simpa only [Nat.card_eq_fintype_card, hF] using Module.card_eq_pow_finrank (K := F) (V := E)
    have hpow_iter : ∀ (z : E) (t : ℕ), z ^ ((2 ^ m) ^ t) = z := by
      intro z t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_mul, ih, ← hcardE, FiniteField.pow_card]
    have hmod_ld : (l.1 + d) % m = u.1 := by
      rw [hd, type5Shift_def]
      have hl_lt : l.1 < m := l.2
      have hu_lt : u.1 < m := u.2
      have hadd : l.1 + (u.1 + m - l.1) = u.1 + m := by omega
      calc (l.1 + (u.1 + m - l.1) % m) % m
          = (l.1 + (u.1 + m - l.1)) % m := by simp [Nat.add_mod]
        _ = (u.1 + m) % m := by rw [hadd]
        _ = u.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
    have hpow_ld : ∀ z : E, z ^ (2 ^ u.1) = (z ^ (2 ^ d)) ^ (2 ^ l.1) := by
      intro z
      have hdiv : (2 ^ m) ^ ((l.1 + d) / m) * 2 ^ u.1 = 2 ^ (d + l.1) := by
        rw [← pow_mul, ← pow_add, ← hmod_ld, Nat.div_add_mod, add_comm l.1 d]
      calc z ^ (2 ^ u.1)
          = (z ^ ((2 ^ m) ^ ((l.1 + d) / m))) ^ (2 ^ u.1) := by rw [hpow_iter]
        _ = z ^ (2 ^ (d + l.1)) := by rw [← pow_mul, hdiv]
        _ = (z ^ (2 ^ d)) ^ (2 ^ l.1) := by rw [pow_add, pow_mul]
    have hpoly := sum_type5Coeff_X_pow_eq hr.le hγ
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, v, wWord,
      canonicalBasisWord_blockRowIndex_apply, hF]
    have heval := congrArg (Polynomial.evalRingHom (x idx)) hpoly
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X] at heval
    have hfrob_sum :
        (∑ p : Fin r × Fin r, (γ p.2 p.1) ^ (2 ^ l.1) *
            ((x idx ^ p.2.1 * (y idx : E)) ^ (2 ^ l.1) *
              (x idx ^ p.1.1 * (y idx : E)) ^ (2 ^ u.1))) =
          ((∑ p : Fin r × Fin r, γ p.2 p.1 * x idx ^ (p.2.1 + 2 ^ d * p.1.1)) ^ (2 ^ l.1)) *
            (y idx : E) ^ (2 ^ l.1) * (y idx : E) ^ (2 ^ u.1) := by
      have hmap_sum :
          ((∑ p : Fin r × Fin r, γ p.2 p.1 * x idx ^ (p.2.1 + 2 ^ d * p.1.1)) ^ (2 ^ l.1)) =
            ∑ p : Fin r × Fin r,
              (γ p.2 p.1) ^ (2 ^ l.1) * (x idx ^ (p.2.1 + 2 ^ d * p.1.1)) ^ (2 ^ l.1) := by
        rw [← pow_two_pow_RingHom_apply l.1, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_mul, pow_two_pow_RingHom_apply, pow_two_pow_RingHom_apply]
      rw [hmap_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hpow_ld (x idx ^ p.1.1 * (y idx : E)), hpow_ld (y idx : E)]
      rw [pow_add (x idx) p.2.1 (2 ^ d * p.1.1), mul_pow, mul_pow, mul_pow, mul_pow,
        pow_mul (x idx) (2 ^ d) p.1.1]
      ring
    rw [hfrob_sum, heval, mul_pow]
    have hy_cancel : (Γ.eval (x idx)) ^ (2 ^ l.1) * (y idx : E) ^ (2 ^ l.1) = 1 := by
      dsimp only [y]
      rw [coe_goppaUnit, ← mul_pow, mul_inv_cancel₀ (hΓ idx), one_pow]
    have hlhs :
        (x idx ^ s) ^ 2 ^ l.1 * (Γ.eval (x idx)) ^ 2 ^ l.1 * (y idx : E) ^ 2 ^ l.1 *
            (y idx : E) ^ 2 ^ u.1 =
          x idx ^ (2 ^ l.1 * s) * (y idx : E) ^ 2 ^ u.1 := by
      calc (x idx ^ s) ^ 2 ^ l.1 * (Γ.eval (x idx)) ^ 2 ^ l.1 * (y idx : E) ^ 2 ^ l.1 *
              (y idx : E) ^ 2 ^ u.1
          = (x idx ^ s) ^ 2 ^ l.1 * ((Γ.eval (x idx)) ^ 2 ^ l.1 * (y idx : E) ^ 2 ^ l.1) *
              (y idx : E) ^ 2 ^ u.1 := by ring
        _ = x idx ^ (2 ^ l.1 * s) * (y idx : E) ^ 2 ^ u.1 := by
            rw [hy_cancel, mul_one, ← pow_mul, mul_comm s (2 ^ l.1)]
    rw [hlhs]
    have he1 : e + 1 = m + (l.1 + (d - 1)) := by omega
    have he2 : e + 2 = m + (d + l.1) := by omega
    have hrhs_x : (x idx ^ w) ^ (2 ^ (e + 1)) = x idx ^ (2 ^ l.1 * s) := by
      have hexp : w * 2 ^ (e + 1) = 2 ^ m * (2 ^ l.1 * s) := by
        rw [he1, hs, pow_add, pow_add]
        ring
      calc (x idx ^ w) ^ (2 ^ (e + 1)) = x idx ^ (w * 2 ^ (e + 1)) := (pow_mul ..).symm
        _ = (x idx ^ (2 ^ m)) ^ (2 ^ l.1 * s) := by rw [hexp, pow_mul]
        _ = x idx ^ (2 ^ l.1 * s) := by rw [← hcardE, FiniteField.pow_card]
    have hrhs_y : ((y idx : E) ^ 2) ^ (2 ^ (e + 1)) = (y idx : E) ^ (2 ^ u.1) := by
      have hexp : 2 * 2 ^ (e + 1) = 2 ^ m * (2 ^ d * 2 ^ l.1) := by
        calc 2 * 2 ^ (e + 1) = 2 ^ (e + 2) := by rw [pow_succ' 2 (e + 1)]
          _ = 2 ^ m * (2 ^ d * 2 ^ l.1) := by rw [he2, pow_add, pow_add]
      calc ((y idx : E) ^ 2) ^ (2 ^ (e + 1))
          = (y idx : E) ^ (2 * 2 ^ (e + 1)) := (pow_mul ..).symm
        _ = ((y idx : E) ^ (2 ^ m)) ^ (2 ^ d * 2 ^ l.1) := by rw [hexp, pow_mul]
        _ = ((y idx : E) ^ (2 ^ d)) ^ (2 ^ l.1) := by
            rw [← hcardE, FiniteField.pow_card, pow_mul]
        _ = (y idx : E) ^ (2 ^ u.1) := (hpow_ld (y idx : E)).symm
    symm
    calc (x idx ^ w * (y idx : E) ^ 2) ^ 2 ^ e * (x idx ^ w * (y idx : E) ^ 2) ^ 2 ^ e
        = (x idx ^ w * (y idx : E) ^ 2) ^ 2 ^ (e + 1) := by
            rw [pow_succ 2 e, pow_mul, ← sq]
      _ = (x idx ^ w) ^ 2 ^ (e + 1) * ((y idx : E) ^ 2) ^ 2 ^ (e + 1) := mul_pow ..
      _ = x idx ^ (2 ^ l.1 * s) * (y idx : E) ^ 2 ^ u.1 := by rw [hrhs_x, hrhs_y]

end Type5Construction

/-! ### Genuine `Γ(0) = 0` rank-2 counterexample and sharp `Γ(0) ≠ 0` rank-4 repair -/

section CounterexampleAndRepair

/-- Square-free degree-`2` Goppa polynomial $\Gamma(z) = z^2 + z$ over $\mathbb{F}_{2^5}$ with
$\Gamma(0) = 0$. -/
def type5CounterexamplePoly : (GaloisField 2 5)[X] :=
  X ^ 2 + X

/-- Defining equation for `type5CounterexamplePoly`. -/
theorem type5CounterexamplePoly_def :
    type5CounterexamplePoly = (X ^ 2 + X : (GaloisField 2 5)[X]) := (rfl)

/-- Support index type `{z ∈ GF(32) // z ≠ 0 ∧ z ≠ 1}` of cardinality `30`
(`> 27 = 3 * 2 * 5 - 3`). -/
abbrev Type5CounterexampleIndex : Type :=
  {z : GaloisField 2 5 // z ≠ 0 ∧ z ≠ 1}

/-- Injective support map `Type5CounterexampleIndex → GaloisField 2 5`. -/
def type5CounterexampleSupport (i : Type5CounterexampleIndex) : GaloisField 2 5 :=
  i.1

/-- Evaluation formula for `type5CounterexampleSupport`. -/
@[simp]
theorem type5CounterexampleSupport_apply (i : Type5CounterexampleIndex) :
    type5CounterexampleSupport i = i.1 := (rfl)

/-- Coefficient array `γ` for `(r, d, s) = (2, 1, 1)` and `Γ(z) = z^2 + z`, equal to `0` on row
`0` and `1` on row `1`. -/
def type5CounterexampleCoeff : Fin 2 → Fin 2 → GaloisField 2 5 :=
  fun _ b ↦ if b = 1 then 1 else 0

/-- Evaluation formula for `type5CounterexampleCoeff`. -/
@[simp]
theorem type5CounterexampleCoeff_apply (i b : Fin 2) :
    type5CounterexampleCoeff i b = if b = 1 then 1 else 0 := (rfl)

/-- Nonvanishing of `type5CounterexamplePoly` on `type5CounterexampleSupport`. -/
theorem type5CounterexamplePoly_eval_ne_zero (i : Type5CounterexampleIndex) :
    type5CounterexamplePoly.eval (type5CounterexampleSupport i) ≠ 0 := by
  have hfac : (type5CounterexamplePoly.eval i.1) = i.1 * (i.1 + 1) := by
    simp only [type5CounterexamplePoly_def, eval_add, eval_pow, eval_X]
    ring
  rw [type5CounterexampleSupport_apply, hfac, mul_ne_zero_iff]
  refine ⟨i.2.1, fun h1 ↦ i.2.2 ?_⟩
  have h2 : (2 : GaloisField 2 5) = 0 := CharP.cast_eq_zero (GaloisField 2 5) 2
  calc i.1 = (i.1 + 1) + 1 - (1 + 1) := by ring
    _ = 1 := by rw [h1, one_add_one_eq_two, h2]; ring

/-- Counterexample when $\Gamma(0) = 0$: over $\mathbb{F}_{2^5}$ (`m = 5`) with `r = 2`,
$\Gamma(z) = z^2 + z$, injective support of size `n = 30 > 27 = 3 * 2 * 5 - 3`, `u = 1`, `l = 0`
(`d = 1 ≤ ⌊log₂ 2⌋`), `w = 1 ≤ 2r - 2`, and `s = 1`, all standing and local hypotheses of Type 5
hold jointly, `type5CounterexampleCoeff` is the unique valid Type 5 coefficient splitting, and
the resulting matrix in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ has
`rank(A_{1, 0}) = 1` and `rank(A) = 2 < 4`. -/
theorem type5Matrix_rank_two_counterexample_of_eval_zero :
    let u : Fin 5 := ⟨1, by decide⟩
    let l : Fin 5 := ⟨0, by decide⟩
    Module.finrank (ZMod 2) (GaloisField 2 5) = 5 ∧
      Squarefree type5CounterexamplePoly ∧
      type5CounterexamplePoly.natDegree = 2 ∧
      type5CounterexamplePoly.eval 0 = 0 ∧
      Function.Injective type5CounterexampleSupport ∧
      Nat.card Type5CounterexampleIndex = 30 ∧
      3 * 2 * 5 - 3 < Nat.card Type5CounterexampleIndex ∧
      type5Shift 5 u l = 1 ∧
      type5Shift 5 u l ≤ Nat.log 2 2 ∧
      (∀ a ≤ 2, (type5RowSet 2 1 1 a).Nonempty) ∧
      IsType5CoeffMatrix 2 1 1 type5CounterexamplePoly type5CounterexampleCoeff ∧
      (∀ γ', IsType5CoeffMatrix 2 1 1 type5CounterexamplePoly γ' →
        γ' = type5CounterexampleCoeff) ∧
      type5Matrix (GaloisField 2 5) u l type5CounterexampleCoeff ∈
        quadraticRelMatrixCode (GaloisField 2 5)
          (canonicalBasisWord (ZMod 2) 5 2 type5CounterexampleSupport
            (goppaUnit type5CounterexampleSupport type5CounterexamplePoly
              type5CounterexamplePoly_eval_ne_zero)) ∧
      (matrixBlock (type5Matrix (GaloisField 2 5) u l type5CounterexampleCoeff) u l).rank = 1 ∧
      (type5Matrix (GaloisField 2 5) u l type5CounterexampleCoeff).rank = 2 := by
  classical
  dsimp only
  let E := GaloisField 2 5
  let _ : Fintype E := Fintype.ofFinite E
  let u : Fin 5 := ⟨1, by decide⟩
  let l : Fin 5 := ⟨0, by decide⟩
  have hfinrank : Module.finrank (ZMod 2) E = 5 := GaloisField.finrank 2 (by decide)
  have hsq : Squarefree type5CounterexamplePoly := by
    apply Polynomial.Separable.squarefree
    change IsCoprime type5CounterexamplePoly (Polynomial.derivative type5CounterexamplePoly)
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    have hderiv : Polynomial.derivative type5CounterexamplePoly = 1 := by
      rw [type5CounterexamplePoly_def, derivative_add, derivative_X_pow, derivative_X]
      simp [h2]
    rw [hderiv]
    exact isCoprime_one_right
  have hdeg : type5CounterexamplePoly.natDegree = 2 := by
    rw [type5CounterexamplePoly_def]; compute_degree!
  have heval0 : type5CounterexamplePoly.eval 0 = 0 := by simp [type5CounterexamplePoly_def]
  have hinj : Function.Injective type5CounterexampleSupport := Subtype.val_injective
  have hcardE : Fintype.card E = 32 := by
    simpa [Nat.card_eq_fintype_card, E] using GaloisField.card 2 5 (by decide)
  have hcard : Nat.card Type5CounterexampleIndex = 30 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq_set : (Finset.univ.filter fun z : E ↦ z ≠ 0 ∧ z ≠ 1) =
        (Finset.univ.erase (0 : E)).erase (1 : E) := by ext z; simp [and_comm]
    rw [heq_set,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE]
  have hrow0 : type5RowSet 2 1 1 0 = {0} := by ext b; fin_cases b <;> simp [mem_type5RowSet_iff]
  have hrow1 : type5RowSet 2 1 1 1 = {1} := by ext b; fin_cases b <;> simp [mem_type5RowSet_iff]
  have hrow2 : type5RowSet 2 1 1 2 = {1} := by ext b; fin_cases b <;> simp [mem_type5RowSet_iff]
  have hnonempty : ∀ a ≤ 2, (type5RowSet 2 1 1 a).Nonempty := by
    intro a ha; interval_cases a <;> simp [hrow0, hrow1, hrow2]
  have hcoeff0 : type5CounterexamplePoly.coeff 0 = 0 := by simp [type5CounterexamplePoly_def]
  have hcoeff1 : type5CounterexamplePoly.coeff 1 = 1 := by simp [type5CounterexamplePoly_def]
  have hcoeff2 : type5CounterexamplePoly.coeff 2 = 1 := by
    simp [type5CounterexamplePoly_def, Polynomial.coeff_X]
  have hsum_single : ∀ {a : ℕ} {b : Fin 2} (hrow : type5RowSet 2 1 1 a = {b})
      (hb : b ∈ type5RowSet 2 1 1 a) (γ' : Fin 2 → Fin 2 → E),
      ∑ x ∈ (type5RowSet 2 1 1 a).attach, γ' (type5ColIndex x.2) x.1 =
        γ' (type5ColIndex hb) b := fun hrow hb _ ↦
    Finset.sum_eq_single ⟨_, hb⟩
      (fun x _ hx ↦ absurd (Subtype.ext (Finset.mem_singleton.1 (hrow ▸ x.2))) hx)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)
  have hb0_mem : (0 : Fin 2) ∈ type5RowSet 2 1 1 0 := hrow0 ▸ Finset.mem_singleton_self 0
  have hb1_mem : (1 : Fin 2) ∈ type5RowSet 2 1 1 1 := hrow1 ▸ Finset.mem_singleton_self 1
  have hb2_mem : (1 : Fin 2) ∈ type5RowSet 2 1 1 2 := hrow2 ▸ Finset.mem_singleton_self 1
  have hisType5 : IsType5CoeffMatrix 2 1 1 type5CounterexamplePoly type5CounterexampleCoeff := by
    refine ⟨fun i b hnot ↦ by fin_cases i <;> fin_cases b <;> simp_all, fun a ha ↦ ?_⟩
    interval_cases a
    · rw [hsum_single hrow0 hb0_mem]; simp [hcoeff0]
    · rw [hsum_single hrow1 hb1_mem]; simp [hcoeff1]
    · rw [hsum_single hrow2 hb2_mem]; simp [hcoeff2]
  have huniq : ∀ γ', IsType5CoeffMatrix 2 1 1 type5CounterexamplePoly γ' →
      γ' = type5CounterexampleCoeff := by
    intro γ' hγ'; ext i b; fin_cases i <;> fin_cases b
    · simpa using hγ'.1 0 0 (by decide)
    · have hs := hγ'.2 1 (by decide); rw [hsum_single hrow1 hb1_mem] at hs
      have hcol : type5ColIndex hb1_mem = 0 := by ext; simp
      simpa [hcol, hcoeff1] using hs
    · have hs := hγ'.2 0 (by decide); rw [hsum_single hrow0 hb0_mem] at hs
      have hcol : type5ColIndex hb0_mem = 1 := by ext; simp
      simpa [hcol, hcoeff0] using hs
    · have hs := hγ'.2 2 (by decide); rw [hsum_single hrow2 hb2_mem] at hs
      have hcol : type5ColIndex hb2_mem = 1 := by ext; simp
      simpa [hcol, hcoeff2] using hs
  have hul : u ≠ l := by decide
  have hmem : type5Matrix E u l type5CounterexampleCoeff ∈
      quadraticRelMatrixCode E
        (canonicalBasisWord (ZMod 2) 5 2 type5CounterexampleSupport
          (goppaUnit type5CounterexampleSupport type5CounterexamplePoly
            type5CounterexamplePoly_eval_ne_zero)) :=
    type5Matrix_mem_quadraticRelMatrixCode (ZMod 2) (ZMod.card 2) hfinrank.symm (by decide)
      type5CounterexampleSupport hsq hdeg type5CounterexamplePoly_eval_ne_zero hul
      (d := 1) (w := 1) (s := 1) (by decide) (by decide) (by decide) hisType5
  let blk := matrixBlock (type5Matrix E u l type5CounterexampleCoeff) u l
  have hblk_rank : blk.rank = 1 := by
    apply le_antisymm
    · refine (blk.rank_le_card_of_support_subset {1} ?_).trans (by simp)
      intro b hb; rw [Function.mem_support] at hb
      fin_cases b
      · refine absurd (funext fun j ↦ ?_) hb
        dsimp only [blk]; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]; simp [l]
      · simp
    · have hdet : (blk.submatrix ![1] ![0]).det ≠ 0 := by
        dsimp only [blk]
        rw [Matrix.det_unique, Matrix.submatrix_apply, matrixBlock_type5Matrix_ul E hul]; simp [l]
      have h1 := Matrix.rank_submatrix_le blk ![1] ![0]
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at h1; exact h1
  have htot_rank : (type5Matrix E u l type5CounterexampleCoeff).rank = 2 := by
    rw [rank_type5Matrix E hul, hblk_rank]
  exact ⟨hfinrank, hsq, hdeg, heval0, hinj, hcard, by omega, by decide, by decide,
    hnonempty, hisType5, huniq, hmem, hblk_rank, htot_rank⟩

private theorem exists_eq_X_pow_mul_eval_zero_ne_zero {E : Type*} [Field E] :
    ∀ (n : ℕ) {P : E[X]}, P.natDegree ≤ n → P ≠ 0 →
      ∃ (k : ℕ) (R : E[X]), P = X ^ k * R ∧ R ≠ 0 ∧ R.eval 0 ≠ 0
  | 0, P, hdeg, hP0 => by
      refine ⟨0, P, by simp, hP0, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
      simpa using Polynomial.C_ne_zero.1
        (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg) ▸ hP0)
  | n + 1, P, hdeg, hP0 => by
      by_cases h0 : P.eval 0 ≠ 0
      · exact ⟨0, P, by simp, hP0, h0⟩
      · push Not at h0
        obtain ⟨P₁, rfl⟩ : X ∣ P := by
          simpa using (Polynomial.dvd_iff_isRoot (p := P) (a := (0 : E))).2 h0
        have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP0
        have hdeg₁ : P₁.natDegree ≤ n := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP₁, Polynomial.natDegree_X] at hdeg
          omega
        obtain ⟨k, R, hR_eq, hR0, hReval⟩ :=
          exists_eq_X_pow_mul_eval_zero_ne_zero n hdeg₁ hP₁
        exact ⟨k + 1, R, by rw [hR_eq, pow_succ', mul_assoc], hR0, hReval⟩

/-- Sharp repair for the Type 5 rank bound: over any finite field `E` of characteristic `2`,
whenever `u ≠ l`, `d = type5Shift m u l`, `Γ` is square-free of degree `r` with **`Γ.eval 0 ≠ 0`**,
and `IsType5CoeffMatrix r d s Γ γ` holds, `matrixBlock (type5Matrix E u l γ) u l` has rank at
least `2` and `type5Matrix E u l γ` has rank
`2 * (matrixBlock (type5Matrix E u l γ) u l).rank ≥ 4`. -/
theorem four_le_rank_type5Matrix_of_eval_zero_ne_zero (E : Type*) [Field E] [Finite E]
    [CharP E 2] {m r d s : ℕ} {u l : Fin m} (hul : u ≠ l) (hd : d = type5Shift m u l)
    {Γ : E[X]} (hsq : Squarefree Γ) (hr : Γ.natDegree = r) (hΓ0 : Γ.eval 0 ≠ 0)
    {γ : Fin r → Fin r → E} (hγ : IsType5CoeffMatrix r d s Γ γ) :
    2 ≤ (matrixBlock (type5Matrix E u l γ) u l).rank ∧
      (type5Matrix E u l γ).rank = 2 * (matrixBlock (type5Matrix E u l γ) u l).rank ∧
      4 ≤ (type5Matrix E u l γ).rank := by
  have htot := rank_type5Matrix E hul γ
  suffices hblk : 2 ≤ (matrixBlock (type5Matrix E u l γ) u l).rank from ⟨hblk, htot, by omega⟩
  rw [rank_matrixBlock_type5Matrix_ul E hul]
  have hr_pos : 1 ≤ r := by
    by_contra hlt; have hr0 : r = 0 := by omega
    subst hr0
    have h0 := hγ.2 0 le_rfl
    have hempty : (type5RowSet 0 d s 0).attach = ∅ := by ext x; exact Fin.elim0 x.1
    rw [hempty, Finset.sum_empty, Polynomial.coeff_zero_eq_eval_zero] at h0
    exact hΓ0 h0.symm
  have hd_pos : 1 ≤ d := hd ▸ one_le_type5Shift_iff.2 hul
  let M₀ : Matrix (Fin r) (Fin r) E := Matrix.of fun b i ↦ γ i b
  by_contra hlt; change ¬ 2 ≤ M₀.rank at hlt
  have hle1 : M₀.rank ≤ 1 := by omega
  obtain ⟨L, R_mat, hLR⟩ := (M₀.rank_le_iff_exists_eq_mul 1).1 hle1
  let α : Fin r → E := fun b ↦ L b 0
  let β : Fin r → E := fun i ↦ R_mat 0 i
  have hγ_fac : ∀ b i : Fin r, γ i b = α b * β i := fun b i ↦ by
    simpa [M₀, α, β, Matrix.mul_apply] using congrFun (congrFun hLR b) i
  have hfrob_surj : Function.Surjective (frobenius E 2 ^ d : E →+* E) :=
    (Finite.injective_iff_bijective.1 (frobenius E 2 ^ d : E →+* E).injective).2
  choose α₀ hα₀ using fun b : Fin r ↦ hfrob_surj (α b)
  let Q : E[X] := ∑ i : Fin r, C (β i) * X ^ i.1
  let P : E[X] := ∑ b : Fin r, C (α₀ b) * X ^ b.1
  have hPd : P ^ (2 ^ d) = ∑ b : Fin r, C (α b) * X ^ (2 ^ d * b.1) := by
    rw [← pow_two_pow_RingHom_apply d P, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, pow_two_pow_RingHom_apply, pow_two_pow_RingHom_apply,
      ← C_pow, ← pow_two_pow_RingHom_apply d (α₀ b), hα₀ b, ← pow_mul, mul_comm b.1 (2 ^ d)]
  have hQP : Q * P ^ (2 ^ d) = X ^ s * Γ := by
    rw [← sum_type5Coeff_X_pow_eq hr.le hγ, hPd]; dsimp only [Q]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hγ_fac p.1 p.2, C_mul, mul_comm (C (α p.1)) (C (β p.2)), pow_add]; ring
  have hXsΓ_ne : X ^ s * Γ ≠ 0 := mul_ne_zero (pow_ne_zero s X_ne_zero) hsq.ne_zero
  have hQP_ne : Q * P ^ (2 ^ d) ≠ 0 := hQP ▸ hXsΓ_ne
  have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul hQP_ne
  have hP_ne : P ≠ 0 := fun h ↦ right_ne_zero_of_mul hQP_ne (by rw [h, zero_pow (by positivity)])
  have hQ_deg : Q.natDegree < r := by
    have hle : Q.natDegree ≤ r - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (β i) i.1).trans (by have := i.2; omega)
    omega
  obtain ⟨k, R, hP_eq, hR_ne, hR_eval⟩ :=
    exists_eq_X_pow_mul_eval_zero_ne_zero P.natDegree le_rfl hP_ne
  have hQP_R : Q * (X ^ (k * 2 ^ d) * R ^ (2 ^ d)) = X ^ s * Γ := by
    rw [pow_mul, ← mul_pow, ← hP_eq, hQP]
  by_cases hR_unit : IsUnit R
  · have hR_deg : (R ^ (2 ^ d)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (hR_unit.pow (2 ^ d))
    by_cases hks : k * 2 ^ d ≤ s
    · have hsplit : (X : E[X]) ^ s = X ^ (k * 2 ^ d) * X ^ (s - k * 2 ^ d) := by
        rw [← pow_add, Nat.add_sub_of_le hks]
      have hmul_eq : X ^ (k * 2 ^ d) * (Q * R ^ (2 ^ d)) =
          X ^ (k * 2 ^ d) * (X ^ (s - k * 2 ^ d) * Γ) := by
        calc X ^ (k * 2 ^ d) * (Q * R ^ (2 ^ d))
            = Q * (X ^ (k * 2 ^ d) * R ^ (2 ^ d)) := by ring
          _ = X ^ s * Γ := hQP_R
          _ = X ^ (k * 2 ^ d) * (X ^ (s - k * 2 ^ d) * Γ) := by rw [hsplit, mul_assoc]
      have hdeg_eq := congrArg Polynomial.natDegree
        (mul_left_cancel₀ (pow_ne_zero (k * 2 ^ d) X_ne_zero) hmul_eq)
      rw [Polynomial.natDegree_mul hQ_ne (pow_ne_zero _ hR_ne), hR_deg, add_zero,
        Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hsq.ne_zero,
        Polynomial.natDegree_X_pow, hr] at hdeg_eq
      omega
    · have hsk : s < k * 2 ^ d := not_le.1 hks
      have hsplit : (X : E[X]) ^ (k * 2 ^ d) = X ^ s * X ^ (k * 2 ^ d - s) := by
        rw [← pow_add, Nat.add_sub_of_le hsk.le]
      have hmul_eq : X ^ s * (X ^ (k * 2 ^ d - s) * (Q * R ^ (2 ^ d))) = X ^ s * Γ := by
        calc X ^ s * (X ^ (k * 2 ^ d - s) * (Q * R ^ (2 ^ d)))
            = Q * ((X ^ s * X ^ (k * 2 ^ d - s)) * R ^ (2 ^ d)) := by ring
          _ = X ^ s * Γ := by rw [← hsplit, hQP_R]
      have heval := congrArg (Polynomial.eval 0)
        (mul_left_cancel₀ (pow_ne_zero s X_ne_zero) hmul_eq)
      rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul] at heval
      exact hΓ0 heval.symm
  · have hnot_dvd : ¬ (X : E[X]) ∣ R := fun hdvd ↦
      hR_eval ((Polynomial.dvd_iff_isRoot (p := R) (a := (0 : E))).1 (by simpa using hdvd))
    have hcop_pow : IsCoprime (R ^ (2 ^ d)) (X ^ s) :=
      ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnot_dvd).symm.pow
    have hdvd_Γ : R ^ (2 ^ d) ∣ Γ :=
      hcop_pow.dvd_of_dvd_mul_left ⟨Q * X ^ (k * 2 ^ d), by linear_combination hQP_R.symm⟩
    have h2_le : 2 ≤ 2 ^ d :=
      (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hd_pos)
    have hR2_dvd : R * R ∣ Γ := sq R ▸ (pow_dvd_pow R h2_le).trans hdvd_Γ
    exact hR_unit (hsq R hR2_dvd)

end CounterexampleAndRepair

/-! ### Sparse two-consecutive-row rank-4 construction and degree-6 examples -/

section SparseTwoRowAndExamples

/-- Explicit sparse Type 5 coefficient splitting supported on at most the two consecutive rows
`b₀ = s / 2 ^ d` and `b₀ + 1`. -/
def twoRowType5Coeff {E : Type*} [Semiring E] (r d s : ℕ) (Γ : E[X]) : Fin r → Fin r → E :=
  let b₀ := s / 2 ^ d
  fun i b ↦
    if b.1 = b₀ then
      if s ≤ i.1 + 2 ^ d * b₀ then Γ.coeff (i.1 + 2 ^ d * b₀ - s) else 0
    else if b.1 = b₀ + 1 then
      if 2 ^ d * b₀ + r ≤ i.1 + 2 ^ d * (b₀ + 1) ∧ i.1 + 2 ^ d * (b₀ + 1) ≤ s + r then
        Γ.coeff (i.1 + 2 ^ d * (b₀ + 1) - s)
      else 0
    else 0

/-- Defining equation for `twoRowType5Coeff`. -/
theorem twoRowType5Coeff_def {E : Type*} [Semiring E] (r d s : ℕ) (Γ : E[X]) :
    twoRowType5Coeff r d s Γ =
      let b₀ := s / 2 ^ d
      fun i b ↦
        if b.1 = b₀ then
          if s ≤ i.1 + 2 ^ d * b₀ then Γ.coeff (i.1 + 2 ^ d * b₀ - s) else 0
        else if b.1 = b₀ + 1 then
          if 2 ^ d * b₀ + r ≤ i.1 + 2 ^ d * (b₀ + 1) ∧ i.1 + 2 ^ d * (b₀ + 1) ≤ s + r then
            Γ.coeff (i.1 + 2 ^ d * (b₀ + 1) - s)
          else 0
        else 0 := (rfl)

/-- Whenever `2 ^ d ≤ r` and `s / 2 ^ d + 1 < r`, `twoRowType5Coeff r d s Γ` is a valid Type 5
coefficient splitting of `Γ` supported on rows `s / 2 ^ d` and `s / 2 ^ d + 1`. -/
theorem isType5CoeffMatrix_twoRowType5Coeff {E : Type*} [Semiring E] {r d s : ℕ}
    (hdr : 2 ^ d ≤ r) (hb₀1_lt : s / 2 ^ d + 1 < r) (Γ : E[X]) :
    IsType5CoeffMatrix r d s Γ (twoRowType5Coeff r d s Γ) := by
  let b₀ := s / 2 ^ d
  have hp2 : 0 < 2 ^ d := by positivity
  have hmul1 : 2 ^ d * (b₀ + 1) = 2 ^ d * b₀ + 2 ^ d := by ring
  have hs_low : 2 ^ d * b₀ ≤ s := Nat.mul_div_le s (2 ^ d)
  have hs_high : s < 2 ^ d * (b₀ + 1) := by
    have hdiv := Nat.div_add_mod s (2 ^ d)
    have hmod : s % 2 ^ d < 2 ^ d := Nat.mod_lt s hp2
    dsimp only [b₀] at hmul1 ⊢; omega
  have hsupp_rows : ∀ b : Fin r, b.1 ≠ b₀ → b.1 ≠ b₀ + 1 →
      ∀ i : Fin r, twoRowType5Coeff r d s Γ i b = 0 := fun b hb0 hb1 i ↦ by
    simp [twoRowType5Coeff_def, b₀, hb0, hb1]
  refine ⟨fun i b hnot ↦ ?_, fun a har ↦ ?_⟩
  · have hi : i.1 < r := i.2
    by_cases hb0 : b.1 = b₀
    · rw [hb0] at hnot; simp only [twoRowType5Coeff_def, b₀, hb0, ↓reduceIte]
      by_cases hsi : s ≤ i.1 + 2 ^ d * b₀
      · exact absurd ⟨hsi, by omega⟩ hnot
      · dsimp only [b₀] at hsi; simp [hsi]
    · by_cases hb1 : b.1 = b₀ + 1
      · rw [hb1] at hnot; simp only [twoRowType5Coeff_def, b₀, hb1, ↓reduceIte]
        by_cases hcond :
            2 ^ d * b₀ + r ≤ i.1 + 2 ^ d * (b₀ + 1) ∧ i.1 + 2 ^ d * (b₀ + 1) ≤ s + r
        · exact absurd ⟨by omega, hcond.2⟩ hnot
        · dsimp only [b₀] at hcond; simp [hcond]
      · exact hsupp_rows b hb0 hb1 i
  · by_cases ha_case : a + s < 2 ^ d * b₀ + r
    · let bt : Fin r := ⟨b₀, by omega⟩
      have hbt : bt ∈ type5RowSet r d s a := by rw [mem_type5RowSet_iff]; dsimp only [bt]; omega
      rw [Finset.sum_eq_single ⟨bt, hbt⟩]
      · have hcol : (type5ColIndex hbt).1 + 2 ^ d * b₀ = a + s := by
          simp only [val_type5ColIndex, bt]; omega
        have hsa : s ≤ a + s := Nat.le_add_left s a
        rw [twoRowType5Coeff_def]; dsimp only [bt]; simp only [b₀, ↓reduceIte]
        dsimp only [b₀] at hcol; rw [hcol]; simp only [hsa, ↓reduceIte]; congr 1; omega
      · intro x _ hx
        have hx_ne : x.1.1 ≠ b₀ := fun h ↦ hx (Subtype.ext (Fin.ext h))
        by_cases hx1 : x.1.1 = b₀ + 1
        · have hcol : (type5ColIndex x.2).1 + 2 ^ d * (b₀ + 1) = a + s := by
            have h := mem_type5RowSet_iff.1 x.2
            simp only [val_type5ColIndex]; rw [hx1] at h ⊢; omega
          have hfalse : ¬ (2 ^ d * b₀ + r ≤ a + s ∧ a + s ≤ s + r) := by omega
          rw [twoRowType5Coeff_def]; dsimp only; simp only [b₀, hx1, ↓reduceIte]
          dsimp only [b₀] at hcol hfalse; rw [hcol]; simp [hfalse]
        · exact hsupp_rows x.1 hx_ne hx1 _
      · exact fun h ↦ absurd (Finset.mem_attach _ _) h
    · have ha_ge : 2 ^ d * b₀ + r ≤ a + s := not_lt.1 ha_case
      let bt : Fin r := ⟨b₀ + 1, hb₀1_lt⟩
      have hbt : bt ∈ type5RowSet r d s a := by rw [mem_type5RowSet_iff]; dsimp only [bt]; omega
      rw [Finset.sum_eq_single ⟨bt, hbt⟩]
      · have hne0 : (bt : Fin r).1 ≠ b₀ := by dsimp only [bt]; omega
        have hcol : (type5ColIndex hbt).1 + 2 ^ d * (b₀ + 1) = a + s := by
          simp only [val_type5ColIndex, bt]; omega
        have htrue : 2 ^ d * b₀ + r ≤ a + s ∧ a + s ≤ s + r := ⟨ha_ge, by omega⟩
        rw [twoRowType5Coeff_def]; dsimp only [bt] at hne0 ⊢; simp only [b₀, hne0, ↓reduceIte]
        dsimp only [b₀] at hcol htrue; rw [hcol]; simp only [htrue, and_self, ↓reduceIte]
        congr 1; omega
      · intro x _ hx
        have hx_mem := mem_type5RowSet_iff.1 x.2
        have hx_ne0 : x.1.1 ≠ b₀ := fun h0 ↦ by rw [h0] at hx_mem; omega
        exact hsupp_rows x.1 hx_ne0 (fun h ↦ hx (Subtype.ext (Fin.ext h))) _
      · exact fun h ↦ absurd (Finset.mem_attach _ _) h

private theorem rank_matrixBlock_type5Matrix_le_two {E : Type*} [Field E] {m r : ℕ}
    {u l : Fin m} (hul : u ≠ l) {γ : Fin r → Fin r → E} (b₀ b₁ : Fin r)
    (hsupp : ∀ b : Fin r, b ≠ b₀ → b ≠ b₁ → ∀ i : Fin r, γ i b = 0) :
    (matrixBlock (type5Matrix E u l γ) u l).rank ≤ 2 := by
  classical
  refine ((matrixBlock (type5Matrix E u l γ) u l).rank_le_card_of_support_subset {b₀, b₁}
    ?_).trans (Finset.card_insert_le _ _)
  intro b hb
  rw [Function.mem_support] at hb
  by_contra hnot
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  apply hb; ext i
  rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul, hsupp b hnot.1 hnot.2 i,
    zero_pow (by positivity : 2 ^ l.1 ≠ 0), Pi.zero_apply]

/-- Whenever `u ≠ l`, `d = type5Shift m u l`, `2 ^ d ≤ r`, and `type5RowSet r d s a` is nonempty
for every `a ≤ r`, `b₀ := s / 2 ^ d` satisfies `b₀ + 1 < r` and `twoRowType5Coeff r d s Γ` is a
valid Type 5 coefficient splitting supported in rows `{b₀, b₀ + 1}` with at most `r + 1` nonzero
entries in `A_{u, l}` (at most `2 * (r + 1)` in `A`), attaining exact rank `4` over any finite
characteristic-`2` field when `Γ` is square-free of degree `r` with `Γ.eval 0 ≠ 0`. -/
theorem exists_two_consecutive_rows_type5Matrix (E : Type*) [Field E] [Finite E] [CharP E 2]
    {m r d s : ℕ} {u l : Fin m} (hul : u ≠ l) (hd : d = type5Shift m u l)
    (hdr : 2 ^ d ≤ r) (hnonempty : ∀ a ≤ r, (type5RowSet r d s a).Nonempty) (Γ : E[X]) :
    let b₀ := s / 2 ^ d
    b₀ + 1 < r ∧
      ∃ γ : Fin r → Fin r → E,
        IsType5CoeffMatrix r d s Γ γ ∧
        (∀ b : Fin r, b.1 ≠ b₀ → b.1 ≠ b₀ + 1 → ∀ i : Fin r, γ i b = 0) ∧
        Nat.card {p : Fin r × Fin r //
            type5Matrix E u l γ (blockRowIndex u p.1) (blockRowIndex l p.2) ≠ 0} ≤ r + 1 ∧
        Nat.card {q : Fin (m * r) × Fin (m * r) //
            type5Matrix E u l γ q.1 q.2 ≠ 0} ≤ 2 * (r + 1) ∧
        (Squarefree Γ → Γ.natDegree = r → Γ.eval 0 ≠ 0 →
          (type5Matrix E u l γ).rank = 4) := by
  classical
  dsimp only
  let b₀ := s / 2 ^ d
  have hp2 : 0 < 2 ^ d := by positivity
  have hmul1 : 2 ^ d * (b₀ + 1) = 2 ^ d * b₀ + 2 ^ d := by ring
  obtain ⟨br, hbr⟩ := hnonempty r le_rfl
  have hbr_mem := mem_type5RowSet_iff.1 hbr
  have hs_lt : s < br.1 * 2 ^ d := by rw [mul_comm]; omega
  have hb₀_lt_br : b₀ < br.1 := (Nat.div_lt_iff_lt_mul hp2).2 hs_lt
  have hb₀1_lt : b₀ + 1 < r := by have := br.2; omega
  have hs_low : 2 ^ d * b₀ ≤ s := Nat.mul_div_le s (2 ^ d)
  let γ := twoRowType5Coeff r d s Γ
  have hsupp_rows : ∀ b : Fin r, b.1 ≠ b₀ → b.1 ≠ b₀ + 1 → ∀ i : Fin r, γ i b = 0 :=
    fun b hb0 hb1 i ↦ by simp [γ, twoRowType5Coeff_def, b₀, hb0, hb1]
  have hisType5 : IsType5CoeffMatrix r d s Γ γ :=
    isType5CoeffMatrix_twoRowType5Coeff hdr hb₀1_lt Γ
  have hs_high : s < 2 ^ d * (b₀ + 1) := by
    have hdiv := Nat.div_add_mod s (2 ^ d)
    have hmod : s % 2 ^ d < 2 ^ d := Nat.mod_lt s hp2
    dsimp only [b₀] at hmul1 ⊢; omega
  let posMap : Fin (r + 1) → Fin r × Fin r := fun a ↦
    if ha : a.1 + s < 2 ^ d * b₀ + r then
      (⟨b₀, by omega⟩, ⟨a.1 + s - 2 ^ d * b₀, by omega⟩)
    else
      (⟨b₀ + 1, hb₀1_lt⟩, ⟨a.1 + s - 2 ^ d * (b₀ + 1), by have := a.2; omega⟩)
  let nzBlk := Finset.univ.filter fun p : Fin r × Fin r ↦
    type5Matrix E u l γ (blockRowIndex u p.1) (blockRowIndex l p.2) ≠ 0
  have hsub_pos : nzBlk ⊆ Finset.univ.image posMap := by
    intro ⟨b, i⟩ hp
    have hne : γ i b ≠ 0 := by
      have hm_eq := matrixBlock_type5Matrix_ul E hul γ b i
      rw [matrixBlock_apply] at hm_eq
      have hp' : (γ i b) ^ (2 ^ l.1) ≠ 0 := hm_eq ▸ (Finset.mem_filter.1 hp).2
      exact fun h0 ↦ hp' (by rw [h0, zero_pow (by positivity)])
    rw [Finset.mem_image]
    by_cases hb0 : b.1 = b₀
    · dsimp only [γ] at hne; rw [twoRowType5Coeff_def] at hne
      simp only [b₀, hb0, ↓reduceIte] at hne
      have hsi : s ≤ i.1 + 2 ^ d * b₀ := by by_contra h; dsimp only [b₀] at h; simp [h] at hne
      let a : Fin (r + 1) := ⟨i.1 + 2 ^ d * b₀ - s, by have := i.2; omega⟩
      have ha_lt : a.1 + s < 2 ^ d * b₀ + r := by dsimp only [a]; have := i.2; omega
      refine ⟨a, Finset.mem_univ a, ?_⟩
      simp only [posMap, ha_lt, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff, a]; omega
    · by_cases hb1 : b.1 = b₀ + 1
      · dsimp only [γ] at hne; rw [twoRowType5Coeff_def] at hne
        simp only [b₀, hb1, ↓reduceIte] at hne
        have hcond :
            2 ^ d * b₀ + r ≤ i.1 + 2 ^ d * (b₀ + 1) ∧ i.1 + 2 ^ d * (b₀ + 1) ≤ s + r := by
          by_contra h; dsimp only [b₀] at h; simp [h] at hne
        let a : Fin (r + 1) := ⟨i.1 + 2 ^ d * (b₀ + 1) - s, by omega⟩
        have ha_eq : a.1 + s = i.1 + 2 ^ d * (b₀ + 1) := by dsimp only [a]; omega
        have ha_nlt : ¬ (a.1 + s < 2 ^ d * b₀ + r) := by omega
        refine ⟨a, Finset.mem_univ a, ?_⟩
        simp only [posMap, ha_nlt, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff, a]; omega
      · exact absurd (hsupp_rows b hb0 hb1 i) hne
  have hnz_le : nzBlk.card ≤ r + 1 :=
    (Finset.card_le_card hsub_pos).trans (Finset.card_image_le.trans (by simp))
  have hcard_blk : Nat.card {p : Fin r × Fin r //
      type5Matrix E u l γ (blockRowIndex u p.1) (blockRowIndex l p.2) ≠ 0} ≤ r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hnz_le
  have hcard_full : Nat.card {q : Fin (m * r) × Fin (m * r) //
      type5Matrix E u l γ q.1 q.2 ≠ 0} ≤ 2 * (r + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let f₁ : Fin r × Fin r → Fin (m * r) × Fin (m * r) :=
      fun p ↦ (blockRowIndex u p.1, blockRowIndex l p.2)
    let f₂ : Fin r × Fin r → Fin (m * r) × Fin (m * r) :=
      fun p ↦ (blockRowIndex l p.2, blockRowIndex u p.1)
    have hsub_full :
        (Finset.univ.filter fun q : Fin (m * r) × Fin (m * r) ↦
          type5Matrix E u l γ q.1 q.2 ≠ 0) ⊆ nzBlk.image f₁ ∪ nzBlk.image f₂ := by
      intro ⟨q₁, q₂⟩ hq
      have hne := (Finset.mem_filter.1 hq).2
      obtain ⟨⟨u', b⟩, rfl⟩ := (blockIndexEquiv m r).surjective q₁
      obtain ⟨⟨l', i⟩, rfl⟩ := (blockIndexEquiv m r).surjective q₂
      rw [blockIndexEquiv_apply, blockIndexEquiv_apply] at hne ⊢
      by_cases h_ul : (u', l') = (u, l)
      · obtain ⟨hu', hl'⟩ := Prod.mk.inj h_ul
        rw [hu', hl'] at hne ⊢
        exact Finset.mem_union_left _ (Finset.mem_image.2
          ⟨(b, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
      · by_cases h_lu : (u', l') = (l, u)
        · obtain ⟨hu', hl'⟩ := Prod.mk.inj h_lu
          rw [hu', hl'] at hne ⊢
          have hsym := congrFun (congrFun (type5Matrix_isSymm E u l γ)
            (blockRowIndex u i)) (blockRowIndex l b)
          rw [Matrix.transpose_apply] at hsym
          exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hsym ▸ hne⟩, rfl⟩)
        · have h0 := congrFun (congrFun (matrixBlock_type5Matrix_of_ne E hul γ h_ul h_lu) b) i
          simp only [matrixBlock_apply, Matrix.zero_apply] at h0
          exact absurd h0 hne
    calc (Finset.univ.filter fun q : Fin (m * r) × Fin (m * r) ↦
            type5Matrix E u l γ q.1 q.2 ≠ 0).card
        ≤ (nzBlk.image f₁ ∪ nzBlk.image f₂).card := Finset.card_le_card hsub_full
      _ ≤ (nzBlk.image f₁).card + (nzBlk.image f₂).card := Finset.card_union_le ..
      _ ≤ nzBlk.card + nzBlk.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * (r + 1) := by omega
  have hrank4 : Squarefree Γ → Γ.natDegree = r → Γ.eval 0 ≠ 0 →
      (type5Matrix E u l γ).rank = 4 := by
    intro hsq hr hΓ0
    have hlow :=
      (four_le_rank_type5Matrix_of_eval_zero_ne_zero E hul hd hsq hr hΓ0 hisType5).2.2
    have hupp_blk : (matrixBlock (type5Matrix E u l γ) u l).rank ≤ 2 :=
      rank_matrixBlock_type5Matrix_le_two hul ⟨b₀, by omega⟩ ⟨b₀ + 1, hb₀1_lt⟩
        (fun b hb0 hb1 ↦ hsupp_rows b (Fin.val_ne_of_ne hb0) (Fin.val_ne_of_ne hb1))
    have hupp : (type5Matrix E u l γ).rank ≤ 4 := by rw [rank_type5Matrix E hul]; omega
    exact le_antisymm hupp hlow
  exact ⟨hb₀1_lt, γ, hisType5, hsupp_rows, hcard_blk, hcard_full, hrank4⟩

/-- Coefficient array for the degree-`6`, shift-`1` (`u = 1, l = 0, s = 1`) Type 5 matrix,
placing `γ_0, …, γ_4` in columns `1, …, 5` of row `0` and `γ_5, γ_6` in columns `4, 5` of
row `1`. -/
def type5DegSixShiftOneCoeff {E : Type*} [Semiring E] (Γ : E[X]) : Fin 6 → Fin 6 → E :=
  twoRowType5Coeff 6 1 1 Γ

/-- Defining equation for `type5DegSixShiftOneCoeff`. -/
theorem type5DegSixShiftOneCoeff_def {E : Type*} [Semiring E] (Γ : E[X]) :
    type5DegSixShiftOneCoeff Γ = twoRowType5Coeff 6 1 1 Γ := (rfl)

/-- Explicit `6 × 6` `(u, l)` block entries for `type5DegSixShiftOneCoeff` (`l = 0`). -/
theorem matrixBlock_type5DegSixShiftOneCoeff (E : Type*) [CommRing E] {m : ℕ} (hm : 2 ≤ m)
    (Γ : E[X]) :
    let u : Fin m := ⟨1, by omega⟩
    let l : Fin m := ⟨0, by omega⟩
    (matrixBlock (type5Matrix E u l (type5DegSixShiftOneCoeff Γ)) u l).row 0 =
        ![0, Γ.coeff 0, Γ.coeff 1, Γ.coeff 2, Γ.coeff 3, Γ.coeff 4] ∧
      (matrixBlock (type5Matrix E u l (type5DegSixShiftOneCoeff Γ)) u l).row 1 =
        ![0, 0, 0, 0, Γ.coeff 5, Γ.coeff 6] ∧
      ∀ b : Fin 6, b ≠ 0 → b ≠ 1 →
        (matrixBlock (type5Matrix E u l (type5DegSixShiftOneCoeff Γ)) u l).row b = 0 := by
  dsimp only
  let u : Fin m := ⟨1, by omega⟩
  let l : Fin m := ⟨0, by omega⟩
  have hul : u ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [u, l] at this
  refine ⟨?_, ?_, fun b hb0 hb1 ↦ ?_⟩
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]
    fin_cases i <;> simp [l, type5DegSixShiftOneCoeff_def, twoRowType5Coeff_def]
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]
    fin_cases i <;> simp [l, type5DegSixShiftOneCoeff_def, twoRowType5Coeff_def]
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]
    fin_cases b <;> simp_all [l, type5DegSixShiftOneCoeff_def, twoRowType5Coeff_def]

/-- For every binary square-free degree-`6` Goppa code with extension degree `2 ≤ m`, the
`(u, l, s) = (1, 0, 1)` Type 5 matrix belongs to $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ and
has exact rank `4` unconditionally (including when $\Gamma(0) = 0$). -/
theorem type5_deg_six_shift_one_mem_and_rank_four (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) (hm2 : 2 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hr : Γ.natDegree = 6)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    let u : Fin m := ⟨1, by omega⟩
    let l : Fin m := ⟨0, by omega⟩
    type5Matrix E u l (type5DegSixShiftOneCoeff Γ) ∈
        quadraticRelMatrixCode E (canonicalBasisWord F m 6 x (goppaUnit x Γ hΓ)) ∧
      (type5Matrix E u l (type5DegSixShiftOneCoeff Γ)).rank = 4 := by
  dsimp only
  let u : Fin m := ⟨1, by omega⟩
  let l : Fin m := ⟨0, by omega⟩
  have hul : u ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [u, l] at this
  have hd : 1 = type5Shift m u l := by
    rw [type5Shift_def]
    have hadd : (1 + m - 0) % m = 1 % m := by simp
    rw [hadd, Nat.mod_eq_of_lt hm2]
  have hisType5 : IsType5CoeffMatrix 6 1 1 Γ (type5DegSixShiftOneCoeff Γ) :=
    isType5CoeffMatrix_twoRowType5Coeff (by decide) (by decide) Γ
  refine ⟨type5Matrix_mem_quadraticRelMatrixCode F hF hm (by decide) x hsq hr hΓ hul hd
    (w := 1) (by decide) (by decide) hisType5, ?_⟩
  let blk := matrixBlock (type5Matrix E u l (type5DegSixShiftOneCoeff Γ)) u l
  have hupp_blk : blk.rank ≤ 2 :=
    rank_matrixBlock_type5Matrix_le_two hul 0 1 fun b hb0 hb1 i ↦ by
      fin_cases b <;>
        first | exact absurd rfl hb0 | exact absurd rfl hb1
              | simp [type5DegSixShiftOneCoeff_def, twoRowType5Coeff_def]
  have hc6 : Γ.coeff 6 ≠ 0 := hr ▸ Polynomial.leadingCoeff_ne_zero.2 hsq.ne_zero
  have hc01 : Γ.coeff 0 ≠ 0 ∨ Γ.coeff 1 ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hdvd : (X : E[X]) ^ 2 ∣ Γ := Polynomial.X_pow_dvd_iff.2 fun k hk ↦ by
      interval_cases k <;> simp [hnot]
    rw [sq] at hdvd
    exact Polynomial.not_isUnit_X (hsq X hdvd)
  have hlow_blk : 2 ≤ blk.rank := by
    rcases hc01 with hc0 | hc1
    · have hdet : (blk.submatrix ![0, 1] ![1, 5]).det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, blk,
          matrixBlock_type5Matrix_ul E hul, l, type5DegSixShiftOneCoeff_def, twoRowType5Coeff_def]
        simpa using mul_ne_zero hc0 hc6
      have hle := Matrix.rank_submatrix_le blk ![0, 1] ![1, 5]
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle; exact hle
    · have hdet : (blk.submatrix ![0, 1] ![2, 5]).det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, blk,
          matrixBlock_type5Matrix_ul E hul, l, type5DegSixShiftOneCoeff_def, twoRowType5Coeff_def]
        simpa using mul_ne_zero hc1 hc6
      have hle := Matrix.rank_submatrix_le blk ![0, 1] ![2, 5]
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle; exact hle
  rw [rank_type5Matrix E hul, le_antisymm hupp_blk hlow_blk]

private theorem two_le_rank_deg_six_shift_two_panel {E : Type*} [Field E] [Finite E] [CharP E 2]
    {Γ : E[X]} (hsq : Squarefree Γ) (hr : Γ.natDegree = 6) :
    2 ≤ (Matrix.of ![![Γ.coeff 0, Γ.coeff 1, Γ.coeff 2, Γ.coeff 3],
      ![Γ.coeff 4, Γ.coeff 5, Γ.coeff 6, 0]]).rank := by
  let N : Matrix (Fin 2) (Fin 4) E :=
    Matrix.of ![![Γ.coeff 0, Γ.coeff 1, Γ.coeff 2, Γ.coeff 3],
      ![Γ.coeff 4, Γ.coeff 5, Γ.coeff 6, 0]]
  by_contra hlt
  have hdet0 : ∀ j k : Fin 4, (N.submatrix id ![j, k]).det = 0 := fun j k ↦ by
    by_contra hne
    have hle := Matrix.rank_submatrix_le N id ![j, k]
    rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin] at hle
    exact hlt hle
  have hc6 : Γ.coeff 6 ≠ 0 := hr ▸ Polynomial.leadingCoeff_ne_zero.2 hsq.ne_zero
  have hc3 : Γ.coeff 3 = 0 := by
    have h23 := hdet0 2 3; rw [Matrix.det_fin_two] at h23
    simp only [N, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_sub, neg_eq_zero,
      mul_eq_zero] at h23
    exact h23.resolve_right hc6
  let c : E := Γ.coeff 2 * (Γ.coeff 6)⁻¹
  have hc2 : Γ.coeff 2 = c * Γ.coeff 6 := by
    dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hc6, mul_one]
  have hc0 : Γ.coeff 0 = c * Γ.coeff 4 := by
    have h02 := hdet0 0 2; rw [Matrix.det_fin_two] at h02
    simp only [N, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hc2] at h02
    have hmul : (Γ.coeff 0 - c * Γ.coeff 4) * Γ.coeff 6 = 0 := by linear_combination h02
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hc6)
  have hc1 : Γ.coeff 1 = c * Γ.coeff 5 := by
    have h12 := hdet0 1 2; rw [Matrix.det_fin_two] at h12
    simp only [N, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hc2] at h12
    have hmul : (Γ.coeff 1 - c * Γ.coeff 5) * Γ.coeff 6 = 0 := by linear_combination h12
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hc6)
  have hfrob_surj : Function.Surjective (frobenius E 2 ^ 2 : E →+* E) :=
    (Finite.injective_iff_bijective.1 (frobenius E 2 ^ 2 : E →+* E).injective).2
  obtain ⟨c₀, hc₀⟩ := hfrob_surj c
  have hc₀_pow : c₀ ^ 4 = c := by simpa [pow_two_pow_RingHom_apply] using hc₀
  have hfac_pow : (X + C c₀) ^ 4 = X ^ 4 + C c := by
    have h := pow_two_pow_RingHom_apply (R := E[X]) 2 (X + C c₀)
    rw [map_add, pow_two_pow_RingHom_apply, pow_two_pow_RingHom_apply, ← C_pow] at h
    simpa [hc₀_pow] using h.symm
  have hΓ_sum : Γ = ∑ a ∈ Finset.range 7, C (Γ.coeff a) * X ^ a :=
    Γ.as_sum_range_C_mul_X_pow' (by omega)
  have hΓ_fac :
      Γ = (X ^ 4 + C c) * (C (Γ.coeff 4) + C (Γ.coeff 5) * X + C (Γ.coeff 6) * X ^ 2) := by
    conv_lhs => rw [hΓ_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hc0, hc1, hc2, hc3, map_zero, zero_mul, add_zero, C_mul]
    ring
  have hdvd : (X + C c₀) * (X + C c₀) ∣ Γ := by
    rw [← sq]
    exact (pow_dvd_pow (X + C c₀) (by decide : 2 ≤ 4)).trans (hfac_pow ▸ ⟨_, hΓ_fac⟩)
  exact Polynomial.not_isUnit_X_add_C c₀ (hsq (X + C c₀) hdvd)

/-- Coefficient array for the degree-`6`, shift-`2` (`u = 3, l = 1, s = 8`) Type 5 matrix,
placing `γ_0, γ_1, γ_2, γ_3` in columns `0..3` of row `2` and `γ_4, γ_5, γ_6` in columns `0..2`
of row `3`. -/
def type5DegSixShiftTwoCoeff {E : Type*} [Semiring E] (Γ : E[X]) : Fin 6 → Fin 6 → E :=
  fun i b ↦
    if b = 2 then
      if i.1 ≤ 3 then Γ.coeff i.1 else 0
    else if b = 3 then
      if i.1 ≤ 2 then Γ.coeff (i.1 + 4) else 0
    else 0

/-- Evaluation formula for `type5DegSixShiftTwoCoeff`. -/
@[simp]
theorem type5DegSixShiftTwoCoeff_apply {E : Type*} [Semiring E] (Γ : E[X]) (i b : Fin 6) :
    type5DegSixShiftTwoCoeff Γ i b =
      if b = 2 then
        if i.1 ≤ 3 then Γ.coeff i.1 else 0
      else if b = 3 then
        if i.1 ≤ 2 then Γ.coeff (i.1 + 4) else 0
      else 0 := (rfl)

/-- Explicit `6 × 6` `(u, l)` block entries for `type5DegSixShiftTwoCoeff` (`u = 3, l = 1`),
exhibiting the squared Frobenius coefficients `γ_a ^ 2`. -/
theorem matrixBlock_type5DegSixShiftTwoCoeff (E : Type*) [CommRing E] {m : ℕ} (hm : 4 ≤ m)
    (Γ : E[X]) :
    let u : Fin m := ⟨3, by omega⟩
    let l : Fin m := ⟨1, by omega⟩
    (matrixBlock (type5Matrix E u l (type5DegSixShiftTwoCoeff Γ)) u l).row 2 =
        ![Γ.coeff 0 ^ 2, Γ.coeff 1 ^ 2, Γ.coeff 2 ^ 2, Γ.coeff 3 ^ 2, 0, 0] ∧
      (matrixBlock (type5Matrix E u l (type5DegSixShiftTwoCoeff Γ)) u l).row 3 =
        ![Γ.coeff 4 ^ 2, Γ.coeff 5 ^ 2, Γ.coeff 6 ^ 2, 0, 0, 0] ∧
      ∀ b : Fin 6, b ≠ 2 → b ≠ 3 →
        (matrixBlock (type5Matrix E u l (type5DegSixShiftTwoCoeff Γ)) u l).row b = 0 := by
  dsimp only
  let u : Fin m := ⟨3, by omega⟩
  let l : Fin m := ⟨1, by omega⟩
  have hul : u ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [u, l] at this
  refine ⟨?_, ?_, fun b hb2 hb3 ↦ ?_⟩
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]; fin_cases i <;> simp [l]
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]; fin_cases i <;> simp [l]
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]; simp [l, hb2, hb3]

/-- For every binary square-free degree-`6` Goppa code with extension degree `4 ≤ m`, the
`(u, l, s) = (3, 1, 8)` Type 5 matrix belongs to $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ and
has exact rank `4` unconditionally. -/
theorem type5_deg_six_shift_two_mem_and_rank_four (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) (hm4 : 4 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hr : Γ.natDegree = 6)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    let u : Fin m := ⟨3, by omega⟩
    let l : Fin m := ⟨1, by omega⟩
    type5Matrix E u l (type5DegSixShiftTwoCoeff Γ) ∈
        quadraticRelMatrixCode E (canonicalBasisWord F m 6 x (goppaUnit x Γ hΓ)) ∧
      (type5Matrix E u l (type5DegSixShiftTwoCoeff Γ)).rank = 4 := by
  dsimp only
  let _ : CharP E 2 := charP_two_of_card_eq_two F E hF
  let u : Fin m := ⟨3, by omega⟩
  let l : Fin m := ⟨1, by omega⟩
  have hul : u ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [u, l] at this
  have hd : 2 = type5Shift m u l := by
    rw [type5Shift_def]
    have hsub : 3 + m - 1 = 2 + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hisType5 : IsType5CoeffMatrix 6 2 8 Γ (type5DegSixShiftTwoCoeff Γ) := by
    refine ⟨fun i b hnot ↦ ?_, fun a ha ↦ ?_⟩
    · fin_cases i <;> fin_cases b <;> first | exact absurd (by decide) hnot | rfl
    · by_cases ha3 : a ≤ 3
      · have h2 : (2 : Fin 6) ∈ type5RowSet 6 2 8 a := by
          rw [mem_type5RowSet_iff]; change 2 ^ 2 * 2 ≤ a + 8 ∧ a + 8 < 2 ^ 2 * 2 + 6; omega
        rw [Finset.sum_eq_single ⟨2, h2⟩]
        · have hcol : (type5ColIndex h2).1 = a := by simp only [val_type5ColIndex]; omega
          rw [type5DegSixShiftTwoCoeff_apply, hcol]; simp [ha3]
        · intro x _ hx
          have hx2 : x.1 ≠ 2 := fun h ↦ hx (Subtype.ext h)
          have hx3 : x.1 ≠ 3 := fun h ↦ by
            have := mem_type5RowSet_iff.1 x.2; rw [h] at this; omega
          simp [hx2, hx3]
        · exact fun h ↦ absurd (Finset.mem_attach _ _) h
      · have h3 : (3 : Fin 6) ∈ type5RowSet 6 2 8 a := by
          rw [mem_type5RowSet_iff]; change 2 ^ 2 * 3 ≤ a + 8 ∧ a + 8 < 2 ^ 2 * 3 + 6; omega
        rw [Finset.sum_eq_single ⟨3, h3⟩]
        · have hcol : (type5ColIndex h3).1 = a - 4 := by simp only [val_type5ColIndex]; omega
          have hle2 : a - 4 ≤ 2 := by omega
          have hadd : a - 4 + 4 = a := by omega
          rw [type5DegSixShiftTwoCoeff_apply, hcol]; simp [hle2, hadd]
        · intro x _ hx
          have hx3 : x.1 ≠ 3 := fun h ↦ hx (Subtype.ext h)
          by_cases hx2 : x.1 = 2
          · simp [hx2, ha3]
          · simp [hx2, hx3]
        · exact fun h ↦ absurd (Finset.mem_attach _ _) h
  refine ⟨type5Matrix_mem_quadraticRelMatrixCode F hF hm (by decide) x hsq hr hΓ hul hd
    (w := 4) (by decide) (by decide) hisType5, ?_⟩
  let blk := matrixBlock (type5Matrix E u l (type5DegSixShiftTwoCoeff Γ)) u l
  have hupp_blk : blk.rank ≤ 2 :=
    rank_matrixBlock_type5Matrix_le_two hul 2 3 fun b hb2 hb3 i ↦ by simp [hb2, hb3]
  have hlow_blk : 2 ≤ blk.rank := by
    rw [rank_matrixBlock_type5Matrix_ul E hul]
    let M₀ : Matrix (Fin 6) (Fin 6) E := Matrix.of fun b i ↦ type5DegSixShiftTwoCoeff Γ i b
    have hsub : M₀.submatrix ![2, 3] ![0, 1, 2, 3] =
        Matrix.of ![![Γ.coeff 0, Γ.coeff 1, Γ.coeff 2, Γ.coeff 3],
          ![Γ.coeff 4, Γ.coeff 5, Γ.coeff 6, 0]] := by
      ext r' c'; fin_cases r' <;> fin_cases c' <;> simp [M₀]
    exact (two_le_rank_deg_six_shift_two_panel hsq hr).trans
      (hsub ▸ Matrix.rank_submatrix_le M₀ ![2, 3] ![0, 1, 2, 3])
  rw [rank_type5Matrix E hul, le_antisymm hupp_blk hlow_blk]

/-- Coefficient array for the degree-`6`, shift-`2` (`u = 2, l = 0, s = 10`) Type 5 matrix,
placing `γ_0, γ_1, γ_2, γ_3` in columns `2..5` of row `2` and `γ_4, γ_5, γ_6` in columns `2..4`
of row `3`. -/
def type5DegSixShiftTwoTenCoeff {E : Type*} [Semiring E] (Γ : E[X]) : Fin 6 → Fin 6 → E :=
  twoRowType5Coeff 6 2 10 Γ

/-- Defining equation for `type5DegSixShiftTwoTenCoeff`. -/
theorem type5DegSixShiftTwoTenCoeff_def {E : Type*} [Semiring E] (Γ : E[X]) :
    type5DegSixShiftTwoTenCoeff Γ = twoRowType5Coeff 6 2 10 Γ := (rfl)

/-- Explicit `6 × 6` `(u, l)` block entries for `type5DegSixShiftTwoTenCoeff` (`u = 2, l = 0`). -/
theorem matrixBlock_type5DegSixShiftTwoTenCoeff (E : Type*) [CommRing E] {m : ℕ} (hm : 3 ≤ m)
    (Γ : E[X]) :
    let u : Fin m := ⟨2, by omega⟩
    let l : Fin m := ⟨0, by omega⟩
    (matrixBlock (type5Matrix E u l (type5DegSixShiftTwoTenCoeff Γ)) u l).row 2 =
        ![0, 0, Γ.coeff 0, Γ.coeff 1, Γ.coeff 2, Γ.coeff 3] ∧
      (matrixBlock (type5Matrix E u l (type5DegSixShiftTwoTenCoeff Γ)) u l).row 3 =
        ![0, 0, Γ.coeff 4, Γ.coeff 5, Γ.coeff 6, 0] ∧
      ∀ b : Fin 6, b ≠ 2 → b ≠ 3 →
        (matrixBlock (type5Matrix E u l (type5DegSixShiftTwoTenCoeff Γ)) u l).row b = 0 := by
  dsimp only
  let u : Fin m := ⟨2, by omega⟩
  let l : Fin m := ⟨0, by omega⟩
  have hul : u ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [u, l] at this
  refine ⟨?_, ?_, fun b hb2 hb3 ↦ ?_⟩
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]
    fin_cases i <;> simp [l, type5DegSixShiftTwoTenCoeff_def, twoRowType5Coeff_def]
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]
    fin_cases i <;> simp [l, type5DegSixShiftTwoTenCoeff_def, twoRowType5Coeff_def]
  · ext i; rw [Matrix.row_apply, matrixBlock_type5Matrix_ul E hul]
    fin_cases b <;> simp_all [l, type5DegSixShiftTwoTenCoeff_def, twoRowType5Coeff_def]

/-- For every binary square-free degree-`6` Goppa code with extension degree `3 ≤ m`, the
`(u, l, s) = (2, 0, 10)` Type 5 matrix belongs to $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ and
has exact rank `4` unconditionally. -/
theorem type5_deg_six_shift_two_ten_mem_and_rank_four (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) (hm3 : 3 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hr : Γ.natDegree = 6)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    let u : Fin m := ⟨2, by omega⟩
    let l : Fin m := ⟨0, by omega⟩
    type5Matrix E u l (type5DegSixShiftTwoTenCoeff Γ) ∈
        quadraticRelMatrixCode E (canonicalBasisWord F m 6 x (goppaUnit x Γ hΓ)) ∧
      (type5Matrix E u l (type5DegSixShiftTwoTenCoeff Γ)).rank = 4 := by
  dsimp only
  let _ : CharP E 2 := charP_two_of_card_eq_two F E hF
  let u : Fin m := ⟨2, by omega⟩
  let l : Fin m := ⟨0, by omega⟩
  have hul : u ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [u, l] at this
  have hd : 2 = type5Shift m u l := by
    rw [type5Shift_def]
    have hadd : (2 + m - 0) % m = 2 % m := by simp
    rw [hadd, Nat.mod_eq_of_lt hm3]
  have hisType5 : IsType5CoeffMatrix 6 2 10 Γ (type5DegSixShiftTwoTenCoeff Γ) :=
    isType5CoeffMatrix_twoRowType5Coeff (by decide) (by decide) Γ
  refine ⟨type5Matrix_mem_quadraticRelMatrixCode F hF hm (by decide) x hsq hr hΓ hul hd
    (w := 5) (by decide) (by decide) hisType5, ?_⟩
  let blk := matrixBlock (type5Matrix E u l (type5DegSixShiftTwoTenCoeff Γ)) u l
  have hupp_blk : blk.rank ≤ 2 :=
    rank_matrixBlock_type5Matrix_le_two hul 2 3 fun b hb2 hb3 i ↦ by
      fin_cases b <;>
        first | exact absurd rfl hb2 | exact absurd rfl hb3
              | simp [type5DegSixShiftTwoTenCoeff_def, twoRowType5Coeff_def]
  have hlow_blk : 2 ≤ blk.rank := by
    rw [rank_matrixBlock_type5Matrix_ul E hul]
    let M₀ : Matrix (Fin 6) (Fin 6) E := Matrix.of fun b i ↦ type5DegSixShiftTwoTenCoeff Γ i b
    have hsub : M₀.submatrix ![2, 3] ![2, 3, 4, 5] =
        Matrix.of ![![Γ.coeff 0, Γ.coeff 1, Γ.coeff 2, Γ.coeff 3],
          ![Γ.coeff 4, Γ.coeff 5, Γ.coeff 6, 0]] := by
      ext r' c'
      fin_cases r' <;> fin_cases c' <;>
        simp [M₀, type5DegSixShiftTwoTenCoeff_def, twoRowType5Coeff_def]
    exact (two_le_rank_deg_six_shift_two_panel hsq hr).trans
      (hsub ▸ Matrix.rank_submatrix_le M₀ ![2, 3] ![2, 3, 4, 5])
  rw [rank_type5Matrix E hul, le_antisymm hupp_blk hlow_blk]

end SparseTwoRowAndExamples

end Papers.arxiv_2310_20497

end

