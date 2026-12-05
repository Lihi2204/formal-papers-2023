module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, Nicolás Ciancaglini,
   Guido Bellomo, Santiago Figueira, Ariel Bendersky, "Towards exact algorithmic proofs of
   maximal mutually unbiased bases sets in arbitrary integer dimension", arXiv:2309.12399,
   https://arxiv.org/abs/2309.12399. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12399.Defs
public import Papers.arxiv_2309_12399.RealClosedQE
public import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.ModelTheory.Algebra.Ring.MvPolynomial

/-!
# First-Order Existential Sentence and Polynomial System for Mutually Unbiased Bases

This module formalizes Section 4 (`\label{sec:algo}`, `main.tex:170-183`) of `arXiv:2309.12399`:
decomposing `k` orthonormal bases of `ℂ^d` (or `R[i]^d` for any ordered ring `R`) into
`2 * k * d ^ 2` real variables, constructing the exact multivariate integer polynomial system
of `Nat.choose (k * d) 2 + k * d` equations (`36` for `k = 4, d = 2`), aggregating it into a
single degree-`≤ 8` sum-of-squares polynomial `mubSumSqPoly d k`, constructing the explicit
existential `L_or`-sentence `mubSentence d k` (`φ_{k,d}` in `main.tex:176`), and building the
corresponding `Cslib.Logic.RealArithmetic.Formula` for `Cslib.Complexity.ETR`.

## Main definitions

- `Papers.arxiv_2309_12399.mubVarIdx`, `Papers.arxiv_2309_12399.decodeMUBVec`,
  `Papers.arxiv_2309_12399.encodeMUBVec`: bijection between `Fin (2 * k * d ^ 2) → R` and
  `Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0`.
- `Papers.arxiv_2309_12399.mubEqPoly`, `Papers.arxiv_2309_12399.mubSystemPolys`,
  `Papers.arxiv_2309_12399.mubSumSqPoly`: exact multivariate integer polynomial equations for
  `k` MUBs in dimension `d`.
- `Papers.arxiv_2309_12399.mubSentence`: the explicit existential `L_or`-sentence `φ_{k,d}`.
- `Papers.arxiv_2309_12399.mubETRFormula`: the integer-polynomial real-arithmetic formula
  encoding `ExistsMUB d k` inside `Cslib.Complexity.ETR`.

## Main results

- `Papers.arxiv_2309_12399.card_mubSystemIdx`: the deduplicated polynomial system has exact
  cardinality `Nat.choose (k * d) 2 + k * d` (`36` for `k = 4, d = 2`).
- `Papers.arxiv_2309_12399.existsMUBOver_iff_exists_mubSumSqPoly_eq_zero`: over any ordered
  ring `R`, `ExistsMUBOver R d k` holds iff `mubSumSqPoly d k` has a zero in `R^(2 * k * d ^ 2)`.
- `Papers.arxiv_2309_12399.mubSentence_isExistential`: `mubSentence d k` is existential.
- `Papers.arxiv_2309_12399.realize_mubSentence_iff_existsMUBOver` and
  `Papers.arxiv_2309_12399.realize_mubSentence_real_iff`: semantic correctness of `φ_{k,d}` over
  every ordered ring `R` and over `ℝ`.
- `Papers.arxiv_2309_12399.encFormula_mubETRFormula_mem_ETR_iff`: exact `ETR` reduction
  correctness for `mubETRFormula d k`.
-/

public section

namespace Papers.arxiv_2309_12399

open FirstOrder FirstOrder.Language MvPolynomial Cslib.Logic.RealArithmetic Cslib.Complexity
open scoped BigOperators

section VariableIndexing

/-- Index of the real (`part = 0`) or imaginary (`part = 1`) coordinate of entry `r` of vector `i`
in basis `m`, inside `Fin (2 * k * d ^ 2)`. -/
@[expose] def mubVarIdx (d k : ℕ) (m : Fin k) (i r : Fin d) (part : Fin 2) : Fin (2 * k * d ^ 2) :=
  ⟨((m.1 * d + i.1) * d + r.1) * 2 + part.1, by
    have hm : m.1 + 1 ≤ k := m.2
    have hi : i.1 + 1 ≤ d := i.2
    have hr : r.1 + 1 ≤ d := r.2
    have hp : part.1 < 2 := part.2
    have h1 : m.1 * d + i.1 + 1 ≤ k * d := by nlinarith
    have h2 : (m.1 * d + i.1) * d + r.1 + 1 ≤ k * d * d := by nlinarith
    have hsq : 2 * k * d ^ 2 = (k * d * d) * 2 := by ring
    omega⟩

/-- Underlying natural-number coordinate of `mubVarIdx`. -/
theorem mubVarIdx_val (d k : ℕ) (m : Fin k) (i r : Fin d) (part : Fin 2) :
    (mubVarIdx d k m i r part).val = ((m.1 * d + i.1) * d + r.1) * 2 + part.1 := rfl

/-- Real-part variable index for entry `r` of vector `i` in basis `m`. -/
abbrev mubReIdx (d k : ℕ) (m : Fin k) (i r : Fin d) : Fin (2 * k * d ^ 2) :=
  mubVarIdx d k m i r 0

/-- Imaginary-part variable index for entry `r` of vector `i` in basis `m`. -/
abbrev mubImIdx (d k : ℕ) (m : Fin k) (i r : Fin d) : Fin (2 * k * d ^ 2) :=
  mubVarIdx d k m i r 1

/-- Injectivity of `mubVarIdx`. -/
theorem mubVarIdx_injective (d k : ℕ) :
    Function.Injective (fun t : Fin k × Fin d × Fin d × Fin 2 =>
      mubVarIdx d k t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  rintro ⟨m₁, i₁, r₁, p₁⟩ ⟨m₂, i₂, r₂, p₂⟩ h
  have hval := congrArg Fin.val h
  dsimp only [mubVarIdx] at hval
  have hp : p₁.1 = p₂.1 := by omega
  have h1 : (m₁.1 * d + i₁.1) * d + r₁.1 = (m₂.1 * d + i₂.1) * d + r₂.1 := by omega
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r₁)
  have hr : r₁.1 = r₂.1 := by
    have := congrArg (· % d) h1
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at this
    exact this
  have h2 : m₁.1 * d + i₁.1 = m₂.1 * d + i₂.1 := by nlinarith
  have hi : i₁.1 = i₂.1 := by
    have := congrArg (· % d) h2
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at this
    exact this
  have hm : m₁.1 = m₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hm) (Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hr) (Fin.ext hp)))

/-- Bijection between `Fin k × Fin d × Fin d × Fin 2` and `Fin (2 * k * d ^ 2)`. -/
noncomputable def mubVarEquiv (d k : ℕ) :
    (Fin k × Fin d × Fin d × Fin 2) ≃ Fin (2 * k * d ^ 2) :=
  Equiv.ofBijective
    (fun t => mubVarIdx d k t.1 t.2.1 t.2.2.1 t.2.2.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨mubVarIdx_injective d k, by
        simp only [Fintype.card_prod, Fintype.card_fin]
        ring⟩)

/-- Decode a real assignment `x : Fin (2 * k * d ^ 2) → R` into `k` tuples of `d` vectors in
`R[i]^d`. -/
def decodeMUBVec {R : Type*} [CommRing R] {d k : ℕ} (x : Fin (2 * k * d ^ 2) → R) :
    Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0 :=
  fun m i r => ⟨x (mubReIdx d k m i r), x (mubImIdx d k m i r)⟩

/-- Encode `k` tuples of `d` vectors in `R[i]^d` into a real vector `Fin (2 * k * d ^ 2) → R`. -/
noncomputable def encodeMUBVec {R : Type*} [CommRing R] {d k : ℕ}
    (ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0) :
    Fin (2 * k * d ^ 2) → R :=
  fun idx =>
    let t := (mubVarEquiv d k).symm idx
    if t.2.2.2 = 0 then (ψ t.1 t.2.1 t.2.2.1).re else (ψ t.1 t.2.1 t.2.2.1).im

/-- `decodeMUBVec` is left-inverse to `encodeMUBVec`. -/
theorem decodeMUBVec_encodeMUBVec {R : Type*} [CommRing R] {d k : ℕ}
    (ψ : Fin k → Fin d → Fin d → QuadraticAlgebra R (-1) 0) :
    decodeMUBVec (encodeMUBVec ψ) = ψ := by
  funext m i r
  have h0 : (mubVarEquiv d k).symm (mubReIdx d k m i r) = (m, i, r, 0) :=
    (mubVarEquiv d k).symm_apply_apply (m, i, r, 0)
  have h1 : (mubVarEquiv d k).symm (mubImIdx d k m i r) = (m, i, r, 1) :=
    (mubVarEquiv d k).symm_apply_apply (m, i, r, 1)
  apply QuadraticAlgebra.ext
  · simp [decodeMUBVec, encodeMUBVec, h0]
  · simp [decodeMUBVec, encodeMUBVec, h1]

end VariableIndexing

section PolynomialSystem

/-- Integer multivariate polynomial computing `Re ⟨ψ m i | ψ n j⟩`. -/
@[expose] noncomputable def innerRePoly (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    MvPolynomial (Fin (2 * k * d ^ 2)) ℤ :=
  ∑ r : Fin d,
    (X (mubReIdx d k m i r) * X (mubReIdx d k n j r) +
     X (mubImIdx d k m i r) * X (mubImIdx d k n j r))

/-- Integer multivariate polynomial computing `Im ⟨ψ m i | ψ n j⟩`. -/
@[expose] noncomputable def innerImPoly (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    MvPolynomial (Fin (2 * k * d ^ 2)) ℤ :=
  ∑ r : Fin d,
    (X (mubImIdx d k m i r) * X (mubReIdx d k n j r) -
     X (mubReIdx d k m i r) * X (mubImIdx d k n j r))

/-- Integer multivariate polynomial computing `|⟨ψ m i | ψ n j⟩|^2`. -/
@[expose] noncomputable def innerNormSqPoly (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    MvPolynomial (Fin (2 * k * d ^ 2)) ℤ :=
  innerRePoly d k m n i j ^ 2 + innerImPoly d k m n i j ^ 2

/-- Evaluating `innerRePoly` yields `(hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).re`. -/
theorem aeval_innerRePoly {R : Type*} [CommRing R] {d k : ℕ}
    (x : Fin (2 * k * d ^ 2) → R) (m n : Fin k) (i j : Fin d) :
    MvPolynomial.aeval x (innerRePoly d k m n i j) =
      (hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).re := by
  simp only [innerRePoly, map_sum, map_add, map_mul, aeval_X, re_hermInner, decodeMUBVec]

/-- Evaluating `innerImPoly` yields `(hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).im`. -/
theorem aeval_innerImPoly {R : Type*} [CommRing R] {d k : ℕ}
    (x : Fin (2 * k * d ^ 2) → R) (m n : Fin k) (i j : Fin d) :
    MvPolynomial.aeval x (innerImPoly d k m n i j) =
      (hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).im := by
  simp only [innerImPoly, map_sum, map_sub, map_mul, aeval_X, im_hermInner, decodeMUBVec]

/-- Evaluating `innerNormSqPoly` yields
`(hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).norm`. -/
theorem aeval_innerNormSqPoly {R : Type*} [CommRing R] {d k : ℕ}
    (x : Fin (2 * k * d ^ 2) → R) (m n : Fin k) (i j : Fin d) :
    MvPolynomial.aeval x (innerNormSqPoly d k m n i j) =
      (hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).norm := by
  rw [innerNormSqPoly, map_add, map_pow, map_pow, aeval_innerRePoly, aeval_innerImPoly,
    norm_eq_re_sq_add_im_sq]

/-- The single MUB equation polynomial (`eq:mubs`, `main.tex:88-93`) for pair `((m, i), (n, j))`:
- `m ≠ n`: `d * |⟨ψ m i | ψ n j⟩|^2 - 1`
- `m = n, i = j`: `|⟨ψ m i | ψ m i⟩|^2 - 1`
- `m = n, i ≠ j`: `|⟨ψ m i | ψ m j⟩|^2`. -/
@[expose] noncomputable def mubEqPoly (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    MvPolynomial (Fin (2 * k * d ^ 2)) ℤ :=
  if m ≠ n then
    MvPolynomial.C (d : ℤ) * innerNormSqPoly d k m n i j - 1
  else if i = j then
    innerNormSqPoly d k m n i j - 1
  else
    innerNormSqPoly d k m n i j

/-- Variable renaming on `innerRePoly`. -/
theorem rename_innerRePoly {τ : Type*} {d k : ℕ} (emb : Fin (2 * k * d ^ 2) → τ)
    (m n : Fin k) (i j : Fin d) :
    MvPolynomial.rename emb (innerRePoly d k m n i j) =
      ∑ r : Fin d,
        (X (emb (mubReIdx d k m i r)) * X (emb (mubReIdx d k n j r)) +
         X (emb (mubImIdx d k m i r)) * X (emb (mubImIdx d k n j r))) := by
  simp only [innerRePoly, map_sum, map_add, map_mul, rename_X]

/-- Variable renaming on `innerImPoly`. -/
theorem rename_innerImPoly {τ : Type*} {d k : ℕ} (emb : Fin (2 * k * d ^ 2) → τ)
    (m n : Fin k) (i j : Fin d) :
    MvPolynomial.rename emb (innerImPoly d k m n i j) =
      ∑ r : Fin d,
        (X (emb (mubImIdx d k m i r)) * X (emb (mubReIdx d k n j r)) -
         X (emb (mubReIdx d k m i r)) * X (emb (mubImIdx d k n j r))) := by
  simp only [innerImPoly, map_sum, map_sub, map_mul, rename_X]

/-- Variable renaming on `mubEqPoly` for distinct bases (`m ≠ n`). -/
theorem rename_mubEqPoly_of_ne {τ : Type*} {d k : ℕ} (emb : Fin (2 * k * d ^ 2) → τ)
    {m n : Fin k} (hmn : m ≠ n) (i j : Fin d) :
    MvPolynomial.rename emb (mubEqPoly d k m n i j) =
      MvPolynomial.C (d : ℤ) *
        (MvPolynomial.rename emb (innerRePoly d k m n i j) ^ 2 +
         MvPolynomial.rename emb (innerImPoly d k m n i j) ^ 2) +
      MvPolynomial.C (-1 : ℤ) := by
  rw [mubEqPoly, ite_eq_left hmn]
  simp only [innerNormSqPoly, map_sub, map_mul, map_add, map_pow, map_one, map_neg, rename_C]
  ring

/-- Variable renaming on `mubEqPoly` for the same basis and same vector (`m = n`, `i = j`). -/
theorem rename_mubEqPoly_of_eq_eq {τ : Type*} {d k : ℕ} (emb : Fin (2 * k * d ^ 2) → τ)
    {m n : Fin k} (hmn : m = n) {i j : Fin d} (hij : i = j) :
    MvPolynomial.rename emb (mubEqPoly d k m n i j) =
      (MvPolynomial.rename emb (innerRePoly d k m n i j) ^ 2 +
       MvPolynomial.rename emb (innerImPoly d k m n i j) ^ 2) +
      MvPolynomial.C (-1 : ℤ) := by
  simp only [mubEqPoly, hmn, hij, ne_eq, not_true_eq_false, ↓reduceIte, innerNormSqPoly,
    map_sub, map_add, map_pow, map_one, map_neg]
  ring

/-- Variable renaming on `mubEqPoly` for the same basis and distinct vectors (`m = n`, `i ≠ j`). -/
theorem rename_mubEqPoly_of_eq_ne {τ : Type*} {d k : ℕ} (emb : Fin (2 * k * d ^ 2) → τ)
    {m n : Fin k} (hmn : m = n) {i j : Fin d} (hij : i ≠ j) :
    MvPolynomial.rename emb (mubEqPoly d k m n i j) =
      MvPolynomial.rename emb (innerRePoly d k m n i j) ^ 2 +
      MvPolynomial.rename emb (innerImPoly d k m n i j) ^ 2 := by
  simp only [mubEqPoly, hmn, hij, ne_eq, not_true_eq_false, ↓reduceIte, innerNormSqPoly,
    map_add, map_pow]

/-- Evaluation formula for `mubEqPoly`. -/
theorem aeval_mubEqPoly {R : Type*} [CommRing R] {d k : ℕ}
    (x : Fin (2 * k * d ^ 2) → R) (m n : Fin k) (i j : Fin d) :
    MvPolynomial.aeval x (mubEqPoly d k m n i j) =
      if m ≠ n then
        (d : R) * (hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).norm - 1
      else if i = j then
        (hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).norm - 1
      else
        (hermInner (decodeMUBVec x m i) (decodeMUBVec x n j)).norm := by
  unfold mubEqPoly
  split_ifs <;> simp [aeval_innerNormSqPoly]

/-- Index type for unordered pairs `{u, v}` (with `u ≤ v`) of the `k * d` vectors across all `k`
bases (`main.tex:174`: cardinality `Nat.choose (k * d) 2 + k * d`). -/
abbrev MUBSystemIdx (d k : ℕ) : Type :=
  {p : Fin (k * d) × Fin (k * d) // p.1 ≤ p.2}

/-- Cardinality of the deduplicated MUB equation system (`main.tex:174,226`):
`Fintype.card (MUBSystemIdx d k) = Nat.choose (k * d) 2 + k * d` (which equals `36` for
`k = 4, d = 2`). -/
theorem card_mubSystemIdx (d k : ℕ) :
    Fintype.card (MUBSystemIdx d k) = (k * d).choose 2 + k * d := by
  set N := k * d
  have h1 : Fintype.card {p : Fin N × Fin N // p.1 ≤ p.2} =
      (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≤ p.2).card :=
    Fintype.card_subtype _
  rw [h1]
  have hsum : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≤ p.2).card =
      ∑ b : Fin N, (b.1 + 1) := by
    have hpart : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≤ p.2) =
        Finset.univ.biUnion fun b : Fin N =>
          (Finset.univ.filter fun a : Fin N => a ≤ b).map
            ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro hab
        exact ⟨b, a, hab, rfl⟩
      · rintro ⟨_, _, h, heq⟩
        cases heq
        exact h
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_map]
      have hcard : (Finset.univ.filter fun a : Fin N => a ≤ b).card = b.1 + 1 := by
        have hbij : Finset.univ.filter (fun a : Fin N => a ≤ b) =
            (Finset.range (b.1 + 1)).attach.map
              ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
               fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Fin.le_iff_val_le_val]
          constructor
          · intro ha
            exact ⟨⟨a.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
          · rintro ⟨⟨x, hx⟩, hax⟩
            have hxlt : x < b.1 + 1 := Finset.mem_range.mp hx
            have hax' : x = a.1 := congrArg Fin.val hax
            omega
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact hcard
    · intro b₁ _ b₂ _ hb
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
      exact hb (Prod.mk.inj heq).2.symm
  rw [hsum, Fin.sum_univ_eq_sum_range (fun b => b + 1)]
  have hchoose : ∀ n : ℕ, ∑ b ∈ Finset.range n, (b + 1) = n.choose 2 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hch : (n + 1).choose 2 = n.choose 2 + n := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
        ring
      rw [Finset.sum_range_succ, ih, hch]
  exact hchoose N

/-- Concrete equation count for `k = 4, d = 2` (`main.tex:226`): `36` equations. -/
theorem card_mubSystemIdx_two_four : Fintype.card (MUBSystemIdx 2 4) = 36 := by
  rw [card_mubSystemIdx]
  decide

/-- The deduplicated polynomial system of `(k * d).choose 2 + k * d` integer polynomial equations
representing `k` MUBs in dimension `d` (`main.tex:174`). -/
noncomputable def mubSystemPolys (d k : ℕ) (hd : 0 < d) :
    MUBSystemIdx d k → MvPolynomial (Fin (2 * k * d ^ 2)) ℤ :=
  fun idx =>
    let u := idx.1.1.1
    let v := idx.1.2.1
    let m : Fin k := ⟨u / d, Nat.div_lt_of_lt_mul (by linarith [idx.1.1.2])⟩
    let i : Fin d := ⟨u % d, Nat.mod_lt u hd⟩
    let n : Fin k := ⟨v / d, Nat.div_lt_of_lt_mul (by linarith [idx.1.2.2])⟩
    let j : Fin d := ⟨v % d, Nat.mod_lt v hd⟩
    mubEqPoly d k m n i j

/-- Single aggregated sum-of-squares integer polynomial whose zero set over any ordered ring `R`
is precisely the set of MUB families in `R[i]^d`. -/
@[expose] noncomputable def mubSumSqPoly (d k : ℕ) : MvPolynomial (Fin (2 * k * d ^ 2)) ℤ :=
  ∑ m : Fin k, ∑ n : Fin k, ∑ i : Fin d, ∑ j : Fin d, mubEqPoly d k m n i j ^ 2

/-- For `k = 0`, `mubSumSqPoly d 0` is identically zero. -/
theorem mubSumSqPoly_zero_right (d : ℕ) : mubSumSqPoly d 0 = 0 := by
  simp [mubSumSqPoly]

/-- Variable renaming distributes across the four-fold sum defining `mubSumSqPoly`. -/
theorem rename_mubSumSqPoly {τ : Type*} {d k : ℕ} (emb : Fin (2 * k * d ^ 2) → τ) :
    MvPolynomial.rename emb (mubSumSqPoly d k) =
      ∑ m : Fin k, ∑ n : Fin k, ∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.rename emb (mubEqPoly d k m n i j) ^ 2 := by
  simp only [mubSumSqPoly, map_sum, map_pow]

/-- Over any ordered ring `R`, `decodeMUBVec x` is an MUB family iff all equations `mubEqPoly`
vanish at `x`. -/
theorem isMUBFamilyOver_decodeMUBVec_iff_forall {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d k : ℕ} (x : Fin (2 * k * d ^ 2) → R) :
    IsMUBFamilyOver R (decodeMUBVec x) ↔
      ∀ m n : Fin k, ∀ i j : Fin d, MvPolynomial.aeval x (mubEqPoly d k m n i j) = 0 := by
  rw [isMUBFamilyOver_iff_norm_eq]
  constructor
  · rintro ⟨hnorm, hzero, hmub⟩ m n i j
    rw [aeval_mubEqPoly]
    by_cases hmn : m ≠ n
    · rw [ite_eq_left hmn, hmub m n hmn i j, sub_self]
    · push Not at hmn
      subst hmn
      rw [ite_eq_right (not_not.mpr rfl)]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, hnorm m i, sub_self]
      · rw [ite_eq_right hij]; exact hzero m i j hij
  · intro hall
    refine ⟨fun m i => ?_, fun m i j hij => ?_, fun m n hmn i j => ?_⟩
    · have h := hall m m i i
      rw [aeval_mubEqPoly, ite_eq_right (not_not.mpr rfl), ite_eq_left rfl, sub_eq_zero] at h
      exact h
    · have h := hall m m i j
      rw [aeval_mubEqPoly, ite_eq_right (not_not.mpr rfl), ite_eq_right hij] at h
      exact h
    · have h := hall m n i j
      rw [aeval_mubEqPoly, ite_eq_left hmn, sub_eq_zero] at h
      exact h

/-- Over any commutative ring `R`, vanishing of all `mubEqPoly` is equivalent to vanishing of the
deduplicated `Nat.choose (k * d) 2 + k * d` equations `mubSystemPolys`. -/
theorem forall_mubEqPoly_iff_mubSystemPolys {R : Type*} [CommRing R]
    {d k : ℕ} (hd : 0 < d) (x : Fin (2 * k * d ^ 2) → R) :
    (∀ m n : Fin k, ∀ i j : Fin d, MvPolynomial.aeval x (mubEqPoly d k m n i j) = 0) ↔
      ∀ idx : MUBSystemIdx d k, MvPolynomial.aeval x (mubSystemPolys d k hd idx) = 0 := by
  constructor
  · intro h idx
    exact h _ _ _ _
  · intro h m n i j
    let u : Fin (k * d) := ⟨m.1 * d + i.1, by nlinarith [m.2, i.2]⟩
    let v : Fin (k * d) := ⟨n.1 * d + j.1, by nlinarith [n.2, j.2]⟩
    have hdiv_u : u.1 / d = m.1 := by
      rw [show u.1 = i.1 + d * m.1 by dsimp [u]; ring, Nat.add_mul_div_left _ _ hd,
        Nat.div_eq_of_lt i.2, zero_add]
    have hmod_u : u.1 % d = i.1 := by
      rw [show u.1 = i.1 + d * m.1 by dsimp [u]; ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt i.2]
    have hdiv_v : v.1 / d = n.1 := by
      rw [show v.1 = j.1 + d * n.1 by dsimp [v]; ring, Nat.add_mul_div_left _ _ hd,
        Nat.div_eq_of_lt j.2, zero_add]
    have hmod_v : v.1 % d = j.1 := by
      rw [show v.1 = j.1 + d * n.1 by dsimp [v]; ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt j.2]
    rcases le_total u v with huv | hvu
    · have h0 := h ⟨(u, v), huv⟩
      dsimp only [mubSystemPolys] at h0
      have hm : (⟨u.1 / d, Nat.div_lt_of_lt_mul (by linarith [u.2])⟩ : Fin k) = m :=
        Fin.ext hdiv_u
      have hi : (⟨u.1 % d, Nat.mod_lt u.1 hd⟩ : Fin d) = i := Fin.ext hmod_u
      have hn : (⟨v.1 / d, Nat.div_lt_of_lt_mul (by linarith [v.2])⟩ : Fin k) = n :=
        Fin.ext hdiv_v
      have hj : (⟨v.1 % d, Nat.mod_lt v.1 hd⟩ : Fin d) = j := Fin.ext hmod_v
      simpa only [hm, hi, hn, hj] using h0
    · have h0 := h ⟨(v, u), hvu⟩
      dsimp only [mubSystemPolys] at h0
      have hm : (⟨u.1 / d, Nat.div_lt_of_lt_mul (by linarith [u.2])⟩ : Fin k) = m :=
        Fin.ext hdiv_u
      have hi : (⟨u.1 % d, Nat.mod_lt u.1 hd⟩ : Fin d) = i := Fin.ext hmod_u
      have hn : (⟨v.1 / d, Nat.div_lt_of_lt_mul (by linarith [v.2])⟩ : Fin k) = n :=
        Fin.ext hdiv_v
      have hj : (⟨v.1 % d, Nat.mod_lt v.1 hd⟩ : Fin d) = j := Fin.ext hmod_v
      simp only [hm, hi, hn, hj] at h0
      rw [aeval_mubEqPoly] at h0 ⊢
      rw [norm_hermInner_symm]
      by_cases hmn : m ≠ n
      · have hnm : n ≠ m := hmn.symm
        simpa [hmn, hnm] using h0
      · push Not at hmn
        subst hmn
        by_cases hij : i = j
        · subst hij; simpa using h0
        · have hji : j ≠ i := Ne.symm hij
          simpa [hij, hji] using h0

/-- Over any ordered ring `R`, `mubSumSqPoly d k` vanishes at `x` iff `decodeMUBVec x` is an MUB
family. -/
theorem aeval_mubSumSqPoly_eq_zero_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d k : ℕ} (x : Fin (2 * k * d ^ 2) → R) :
    MvPolynomial.aeval x (mubSumSqPoly d k) = 0 ↔ IsMUBFamilyOver R (decodeMUBVec x) := by
  rw [isMUBFamilyOver_decodeMUBVec_iff_forall]
  simp only [mubSumSqPoly, map_sum, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun m => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun n => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]

/-- Over any ordered ring `R`, `ExistsMUBOver R d k` holds iff `mubSumSqPoly d k` has a zero in
`R^(2 * k * d ^ 2)`. -/
theorem existsMUBOver_iff_exists_mubSumSqPoly_eq_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d k : ℕ} :
    ExistsMUBOver R d k ↔
      ∃ x : Fin (2 * k * d ^ 2) → R, MvPolynomial.aeval x (mubSumSqPoly d k) = 0 := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨encodeMUBVec ψ, (aeval_mubSumSqPoly_eq_zero_iff _).mpr ?_⟩
    rwa [decodeMUBVec_encodeMUBVec]
  · rintro ⟨x, hx⟩
    exact ⟨decodeMUBVec x, (aeval_mubSumSqPoly_eq_zero_iff x).mp hx⟩

end PolynomialSystem

section FirstOrderSentence

/-- Explicit `L_or`-term addition. -/
private def lorAdd {α : Type*} (t₁ t₂ : L_or.Term α) : L_or.Term α :=
  Term.func (Sum.inl Ring.addFunc) ![t₁, t₂]

/-- Explicit `L_or`-term multiplication. -/
private def lorMul {α : Type*} (t₁ t₂ : L_or.Term α) : L_or.Term α :=
  Term.func (Sum.inl Ring.mulFunc) ![t₁, t₂]

/-- Explicit `L_or`-term negation. -/
private def lorNeg {α : Type*} (t : L_or.Term α) : L_or.Term α :=
  Term.func (Sum.inl Ring.negFunc) ![t]

/-- Explicit `L_or`-term subtraction. -/
private def lorSub {α : Type*} (t₁ t₂ : L_or.Term α) : L_or.Term α :=
  lorAdd t₁ (lorNeg t₂)

/-- Explicit `L_or`-term `0`. -/
private def lorZero {α : Type*} : L_or.Term α :=
  Term.func (Sum.inl Ring.zeroFunc) ![]

/-- Explicit `L_or`-term `1`. -/
private def lorOne {α : Type*} : L_or.Term α :=
  Term.func (Sum.inl Ring.oneFunc) ![]

/-- Explicit `L_or`-term representing a natural number `n` (`1 + ... + 1`, `main.tex:145`). -/
private def lorNat {α : Type*} : ℕ → L_or.Term α
  | 0 => lorZero
  | n + 1 => lorAdd (lorNat n) lorOne

/-- Explicit `L_or`-term representing a finite sum over `Fin n`. -/
private def lorFinSum {α : Type*} : {n : ℕ} → (Fin n → L_or.Term α) → L_or.Term α
  | 0, _ => lorZero
  | _ + 1, f => lorAdd (lorFinSum (fun i => f i.castSucc)) (f (Fin.last _))

private theorem realize_lorAdd {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (t₁ t₂ : L_or.Term α) (v : α → R) :
    (lorAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := by
  rw [lorAdd, Term.realize_eq_aeval_toMvPolynomial, Term.toMvPolynomial_func_add, map_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    ← Term.realize_eq_aeval_toMvPolynomial, ← Term.realize_eq_aeval_toMvPolynomial]

private theorem realize_lorMul {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (t₁ t₂ : L_or.Term α) (v : α → R) :
    (lorMul t₁ t₂).realize v = t₁.realize v * t₂.realize v := by
  rw [lorMul, Term.realize_eq_aeval_toMvPolynomial, Term.toMvPolynomial_func_mul, map_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    ← Term.realize_eq_aeval_toMvPolynomial, ← Term.realize_eq_aeval_toMvPolynomial]

private theorem realize_lorSub {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (t₁ t₂ : L_or.Term α) (v : α → R) :
    (lorSub t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  rw [lorSub, realize_lorAdd, lorNeg]
  have hneg : (Term.func (L := L_or) (Sum.inl Ring.negFunc) ![t₂]).realize v = -t₂.realize v := by
    rw [Term.realize_eq_aeval_toMvPolynomial, Term.toMvPolynomial_func_neg, map_neg,
      Matrix.cons_val_zero, ← Term.realize_eq_aeval_toMvPolynomial]
  rw [hneg, sub_eq_add_neg]

private theorem realize_lorZero {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (v : α → R) :
    (lorZero : L_or.Term α).realize v = 0 := by
  simp [lorZero, Term.realize_eq_aeval_toMvPolynomial]

private theorem realize_lorOne {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (v : α → R) :
    (lorOne : L_or.Term α).realize v = 1 := by
  simp [lorOne, Term.realize_eq_aeval_toMvPolynomial]

private theorem realize_lorNat {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (n : ℕ) (v : α → R) :
    (lorNat n : L_or.Term α).realize v = (n : R) := by
  induction n with
  | zero => simp [lorNat, realize_lorZero]
  | succ n ih => simp [lorNat, realize_lorAdd, realize_lorOne, ih]

private theorem realize_lorFinSum {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] :
    ∀ {n : ℕ} (f : Fin n → L_or.Term α) (v : α → R),
      (lorFinSum f).realize v = ∑ i : Fin n, (f i).realize v
  | 0, _, _ => by simp [lorFinSum, realize_lorZero]
  | n + 1, f, v => by
    simp only [lorFinSum, realize_lorAdd, realize_lorFinSum (fun i => f i.castSucc) v,
      Fin.sum_univ_castSucc]

/-- Explicit computable `L_or`-term for `Re ⟨ψ m i | ψ n j⟩`. -/
def innerReTerm (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    L_or.Term (Empty ⊕ Fin (2 * k * d ^ 2)) :=
  lorFinSum fun r : Fin d =>
    lorAdd
      (lorMul (Term.var (Sum.inr (mubReIdx d k m i r)))
              (Term.var (Sum.inr (mubReIdx d k n j r))))
      (lorMul (Term.var (Sum.inr (mubImIdx d k m i r)))
              (Term.var (Sum.inr (mubImIdx d k n j r))))

/-- Explicit computable `L_or`-term for `Im ⟨ψ m i | ψ n j⟩`. -/
def innerImTerm (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    L_or.Term (Empty ⊕ Fin (2 * k * d ^ 2)) :=
  lorFinSum fun r : Fin d =>
    lorSub
      (lorMul (Term.var (Sum.inr (mubImIdx d k m i r)))
              (Term.var (Sum.inr (mubReIdx d k n j r))))
      (lorMul (Term.var (Sum.inr (mubReIdx d k m i r)))
              (Term.var (Sum.inr (mubImIdx d k n j r))))

/-- Explicit computable `L_or`-term for `|⟨ψ m i | ψ n j⟩|^2`. -/
def innerNormSqTerm (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    L_or.Term (Empty ⊕ Fin (2 * k * d ^ 2)) :=
  let reT := innerReTerm d k m n i j
  let imT := innerImTerm d k m n i j
  lorAdd (lorMul reT reT) (lorMul imT imT)

/-- Explicit computable `L_or`-term for the MUB equation `mubEqPoly d k m n i j`. -/
def mubEqTerm (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    L_or.Term (Empty ⊕ Fin (2 * k * d ^ 2)) :=
  if m ≠ n then
    lorSub (lorMul (lorNat d) (innerNormSqTerm d k m n i j)) lorOne
  else if i = j then
    lorSub (innerNormSqTerm d k m n i j) lorOne
  else
    innerNormSqTerm d k m n i j

/-- Explicit computable `L_or`-term for `mubSumSqPoly d k`. -/
def mubSumSqTerm (d k : ℕ) : L_or.Term (Empty ⊕ Fin (2 * k * d ^ 2)) :=
  lorFinSum fun m : Fin k =>
    lorFinSum fun n : Fin k =>
      lorFinSum fun i : Fin d =>
        lorFinSum fun j : Fin d =>
          let t := mubEqTerm d k m n i j
          lorMul t t

/-- Evaluating `mubEqTerm` agrees with `MvPolynomial.aeval` on `mubEqPoly`. -/
theorem realize_mubEqTerm (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] {d k : ℕ} (v : Empty → R) (x : Fin (2 * k * d ^ 2) → R)
    (m n : Fin k) (i j : Fin d) :
    (mubEqTerm d k m n i j).realize (Sum.elim v x) =
      MvPolynomial.aeval x (mubEqPoly d k m n i j) := by
  have hre : (innerReTerm d k m n i j).realize (Sum.elim v x) =
      MvPolynomial.aeval x (innerRePoly d k m n i j) := by
    simp [innerReTerm, innerRePoly, realize_lorFinSum, realize_lorAdd, realize_lorMul]
  have him : (innerImTerm d k m n i j).realize (Sum.elim v x) =
      MvPolynomial.aeval x (innerImPoly d k m n i j) := by
    simp [innerImTerm, innerImPoly, realize_lorFinSum, realize_lorSub, realize_lorMul]
  have hnorm : (innerNormSqTerm d k m n i j).realize (Sum.elim v x) =
      MvPolynomial.aeval x (innerNormSqPoly d k m n i j) := by
    simp only [innerNormSqTerm, innerNormSqPoly, realize_lorAdd, realize_lorMul, hre, him,
      map_add, sq, map_mul]
  unfold mubEqTerm mubEqPoly
  split_ifs <;>
    simp [realize_lorSub, realize_lorMul, realize_lorNat, realize_lorOne, hnorm]

/-- The quantifier-free body of `φ_{k,d}` asserting `mubSumSqTerm d k = 0`. -/
def mubBodyFormula (d k : ℕ) : L_or.BoundedFormula Empty (2 * k * d ^ 2) :=
  (mubSumSqTerm d k).bdEqual lorZero

/-- **The computable existential `L_or`-sentence `φ_{k,d}`** (`main.tex:176`) stating
"there exist `k` mutually unbiased bases in dimension `d`". -/
def mubSentence (d k : ℕ) : L_or.Sentence :=
  (mubBodyFormula d k).exs

/-- Helper: `BoundedFormula.exs` preserves `IsExistential`. -/
private theorem isExistential_exs {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsExistential → φ.exs.IsExistential
  | 0, _, h => h
  | n + 1, φ, h => isExistential_exs (n := n) (φ := φ.ex) h.ex

/-- `mubSentence d k` is a purely existential `L_or`-sentence (`main.tex:177,272`). -/
theorem mubSentence_isExistential (d k : ℕ) : (mubSentence d k).IsExistential :=
  isExistential_exs (BoundedFormula.IsAtomic.equal _ _).isExistential

/-- Over every ordered ring `R`, `R ⊨ mubSentence d k` holds iff `ExistsMUBOver R d k`. -/
theorem realize_mubSentence_iff_existsMUBOver (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R] (d k : ℕ) :
    (R ⊨ mubSentence d k) ↔ ExistsMUBOver R d k := by
  rw [existsMUBOver_iff_exists_mubSumSqPoly_eq_zero, Sentence.Realize, mubSentence,
    BoundedFormula.realize_exs]
  refine exists_congr fun x => ?_
  simp only [mubBodyFormula, BoundedFormula.realize_bdEqual, realize_lorZero, mubSumSqTerm,
    mubSumSqPoly, realize_lorFinSum, realize_lorMul, realize_mubEqTerm R, map_sum, sq, map_mul]

/-- Over `ℝ`, for every `d > 0`, `ℝ ⊨ mubSentence d k` holds iff `ExistsMUB d k`
(`main.tex:176-177`). -/
theorem realize_mubSentence_real_iff {d k : ℕ} (hd : 0 < d) :
    (let _ := Ring.compatibleRingOfRing ℝ
     let _ := Language.orderStructure ℝ
     ℝ ⊨ mubSentence d k) ↔ ExistsMUB d k := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [realize_mubSentence_iff_existsMUBOver ℝ, existsMUBOver_real_iff hd]

end FirstOrderSentence

section ETRFormula

/-- Finite left-nested sum of `Cslib.Logic.RealArithmetic.Term`s over `Fin n`. -/
@[expose] def raFinSum {m : ℕ} : {n : ℕ} → (Fin n → Term m) → Term m
  | 0, _ => .const 0
  | _ + 1, f => .add (raFinSum (fun i => f i.castSucc)) (f (Fin.last _))

/-- Recurrence equation for `raFinSum` at successor length. -/
theorem raFinSum_succ {m n : ℕ} (f : Fin (n + 1) → Term m) :
    raFinSum f = .add (raFinSum fun i => f i.castSucc) (f (Fin.last n)) := rfl

private theorem eval_raFinSum {m : ℕ} (x : Fin m → ℝ) :
    ∀ {n : ℕ} (f : Fin n → Term m), (raFinSum f).eval x = ∑ i : Fin n, (f i).eval x
  | 0, _ => by simp [raFinSum, Term.eval]
  | _ + 1, f => by
    simp only [raFinSum, Term.eval, eval_raFinSum x (fun i => f i.castSucc),
      Fin.sum_univ_castSucc]

/-- `Cslib.Logic.RealArithmetic.Term` representing `Re ⟨ψ m i | ψ n j⟩`. -/
@[expose] def mubInnerReTerm (d k : ℕ) (m n : Fin k) (i j : Fin d) : Term (2 * k * d ^ 2) :=
  raFinSum fun r : Fin d =>
    .add
      (.mul (.var (mubReIdx d k m i r)) (.var (mubReIdx d k n j r)))
      (.mul (.var (mubImIdx d k m i r)) (.var (mubImIdx d k n j r)))

/-- `Cslib.Logic.RealArithmetic.Term` representing `Im ⟨ψ m i | ψ n j⟩`. -/
@[expose] def mubInnerImTerm (d k : ℕ) (m n : Fin k) (i j : Fin d) : Term (2 * k * d ^ 2) :=
  raFinSum fun r : Fin d =>
    .add
      (.mul (.var (mubImIdx d k m i r)) (.var (mubReIdx d k n j r)))
      (.mul (.const (-1)) (.mul (.var (mubReIdx d k m i r)) (.var (mubImIdx d k n j r))))

/-- `Cslib.Logic.RealArithmetic.Term` representing `mubEqPoly d k m n i j`. -/
@[expose] def mubEqRATerm (d k : ℕ) (m n : Fin k) (i j : Fin d) : Term (2 * k * d ^ 2) :=
  let reT := mubInnerReTerm d k m n i j
  let imT := mubInnerImTerm d k m n i j
  let normT := Term.add (.mul reT reT) (.mul imT imT)
  if m ≠ n then
    .add (.mul (.const (d : ℤ)) normT) (.const (-1))
  else if i = j then
    .add normT (.const (-1))
  else
    normT

/-- Branch equation for `mubEqRATerm` when `m ≠ n`. -/
theorem mubEqRATerm_of_ne (d k : ℕ) {m n : Fin k} (hmn : m ≠ n) (i j : Fin d) :
    mubEqRATerm d k m n i j =
      .add (.mul (.const (d : ℤ))
        (.add (.mul (mubInnerReTerm d k m n i j) (mubInnerReTerm d k m n i j))
              (.mul (mubInnerImTerm d k m n i j) (mubInnerImTerm d k m n i j))))
        (.const (-1)) := by
  simp [mubEqRATerm, hmn]

/-- Branch equation for `mubEqRATerm` when `m = n` and `i = j`. -/
theorem mubEqRATerm_of_eq_eq (d k : ℕ) {m n : Fin k} (hmn : m = n) {i j : Fin d} (hij : i = j) :
    mubEqRATerm d k m n i j =
      .add (.add (.mul (mubInnerReTerm d k m n i j) (mubInnerReTerm d k m n i j))
                 (.mul (mubInnerImTerm d k m n i j) (mubInnerImTerm d k m n i j)))
        (.const (-1)) := by
  simp [mubEqRATerm, hmn, hij]

/-- Branch equation for `mubEqRATerm` when `m = n` and `i ≠ j`. -/
theorem mubEqRATerm_of_eq_ne (d k : ℕ) {m n : Fin k} (hmn : m = n) {i j : Fin d} (hij : i ≠ j) :
    mubEqRATerm d k m n i j =
      .add (.mul (mubInnerReTerm d k m n i j) (mubInnerReTerm d k m n i j))
           (.mul (mubInnerImTerm d k m n i j) (mubInnerImTerm d k m n i j)) := by
  simp [mubEqRATerm, hmn, hij]

/-- `Cslib.Logic.RealArithmetic.Term` representing `mubSumSqPoly d k`. -/
@[expose] def mubSumSqRATerm (d k : ℕ) : Term (2 * k * d ^ 2) :=
  raFinSum fun m : Fin k =>
    raFinSum fun n : Fin k =>
      raFinSum fun i : Fin d =>
        raFinSum fun j : Fin d =>
          let t := mubEqRATerm d k m n i j
          .mul t t

/-- The `Cslib.Logic.RealArithmetic.Formula` encoding existence of `k` MUBs in `ℂ^d` for
`Cslib.Complexity.ETR`. -/
@[expose] def mubETRFormula (d k : ℕ) : Formula (2 * k * d ^ 2) :=
  .eqZero (mubSumSqRATerm d k)

/-- `mubETRFormula d k` is the zero-equation formula for `mubSumSqRATerm d k`. -/
theorem mubETRFormula_eq_eqZero (d k : ℕ) :
    mubETRFormula d k = .eqZero (mubSumSqRATerm d k) := rfl

/-- `mubSumSqRATerm d k` evaluates identically to `mubSumSqPoly d k` on `ℝ^(2 * k * d ^ 2)`. -/
theorem eval_mubSumSqRATerm (d k : ℕ) (x : Fin (2 * k * d ^ 2) → ℝ) :
    (mubSumSqRATerm d k).eval x = MvPolynomial.aeval x (mubSumSqPoly d k) := by
  have heq : ∀ m n i j, (mubEqRATerm d k m n i j).eval x =
      MvPolynomial.aeval x (mubEqPoly d k m n i j) := by
    intro m n i j
    have hre : (mubInnerReTerm d k m n i j).eval x =
        MvPolynomial.aeval x (innerRePoly d k m n i j) := by
      simp [mubInnerReTerm, innerRePoly, eval_raFinSum, Term.eval]
    have him : (mubInnerImTerm d k m n i j).eval x =
        MvPolynomial.aeval x (innerImPoly d k m n i j) := by
      simp only [mubInnerImTerm, innerImPoly, eval_raFinSum, Term.eval, map_sum, map_sub, map_mul,
        aeval_X, Int.cast_neg, Int.cast_one]
      refine Finset.sum_congr rfl fun r _ => by ring
    unfold mubEqRATerm mubEqPoly
    split_ifs <;>
      simp only [Term.eval, innerNormSqPoly, map_sub, map_mul, map_add, map_pow, map_one,
        Int.cast_natCast, map_natCast, Int.cast_neg, Int.cast_one, hre, him] <;> ring
  simp only [mubSumSqRATerm, mubSumSqPoly, eval_raFinSum, Term.eval, map_sum, heq, sq, map_mul]

/-- Exact `ETR` correspondence (`main.tex:177,272`): for `d > 0`, the encoded formula
`mubETRFormula d k` lies in `Cslib.Complexity.ETR` iff there exist `k` MUBs in `ℂ^d`. -/
theorem encFormula_mubETRFormula_mem_ETR_iff {d k : ℕ} (hd : 0 < d) :
    encFormula (2 * k * d ^ 2) (mubETRFormula d k) ∈ ETR ↔ ExistsMUB d k := by
  rw [encFormula_mem_ETR, ← existsMUBOver_real_iff hd,
    existsMUBOver_iff_exists_mubSumSqPoly_eq_zero]
  simp only [mubETRFormula, Formula.solutionSet, Set.Nonempty, Set.mem_ofPred_eq,
    eval_mubSumSqRATerm]

end ETRFormula

end Papers.arxiv_2309_12399
