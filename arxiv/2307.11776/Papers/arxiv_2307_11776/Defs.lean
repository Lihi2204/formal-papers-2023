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

public import PaperLib.NumberTheory.Prime.ProthGilbreath.Basic
public import PaperLib.SetTheory.Descriptive.ShiftMarker
public import PaperLib.Topology.Instances.CantorSpace

import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions, Shift-Tail Equivalence, and Quotient Dynamics

This module formalizes the sequence spaces, shift-tail equivalence relation, quotient operator,
and leap fixed points from Section 3.1 and Section 5 of Raghavendra N. Bhat, Cristian Cobeli,
and Alexandru Zaharescu, *On Quasi-Periodicity in Proth-Gilbreath Triangles*
(`arXiv:2307.11776v1`, `ACR_periodicity_arxiv.tex`), building
directly on `Nat.absDiffEntry`, `Nat.absDiffNextRow`, and `PiNat.shift` / `PiNat.TailEquiv` /
`PiNat.ShiftTailEquiv`:

1. **Binary sequences (`IsBinary`)**: $\mathcal{L}_2$ closure under `Nat.absDiffNextRow`,
   iterates, and `Nat.absDiffLeftEdge`, plus `ZMod 2` uniqueness.
2. **Shift-tail equivalence (`PiNat.ShiftTailEquiv`)**: $\ba \asymp \bb$ (reused directly from
   `PaperLib.SetTheory.Descriptive.ShiftMarker`), additive-offset characterization
   `piNat_shiftTailEquiv_iff_exists_add`, and Proth--Gilbreath congruence lemmas.
3. **Quotient dynamics and leap fixed points**: `PGQuot` ($\widehat{\mathcal{L}}$),
   `pgQuotOp` ($\widehat{\Psi}$), `IsPGQuotBinary` ($\widehat{\mathcal{L}}_2$),
   `IsLeapFixedPoint`, `IsPGFixedPoint`, and `isLeapFixedPoint_gcd`.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsBinary`, `isBinary_iff`, `IsBinary.eq_zero_or_eq_one`, `IsBinary.val_cast_zmod2`,
  `IsBinary.eq_of_cast_zmod2_eq`, `IsBinary.absDiffNextRow`, `IsBinary.absDiffNextRow_iterate`,
  `IsBinary.absDiffLeftEdge`.
- `piNat_shiftTailEquiv_iff_exists_add`, `piNat_shiftTailEquiv_iff_exists_tailEquiv_shift`,
  `piNat_shiftTailEquiv_shift_left`, `piNat_shiftTailEquiv_absDiffNextRow`,
  `piNat_shiftTailEquiv_absDiffNextRow_iterate`.
- `PGQuot`, `pgQuotMk`, `pgQuotMk_eq_iff`, `pgQuotMk_surjective`, `pgQuot_ind`, `pgQuotOp`,
  `pgQuotOp_mk`, `pgQuotOp_iterate_mk`, `IsPGQuotBinary`, `isPGQuotBinary_iff`,
  `IsPGQuotBinary.map_pgQuotOp`, `IsPGQuotBinary.map_pgQuotOp_iterate`.
- `IsLeapFixedPoint`, `isLeapFixedPoint_iff`, `isLeapFixedPoint_zero`,
  `isLeapFixedPoint_iff_pgQuotOp_iterate`, `isLeapFixedPoint_add`, `isLeapFixedPoint_mul`,
  `isLeapFixedPoint_gcd`, `IsPGFixedPoint`, `isPGFixedPoint_iff`,
  `isPGFixedPoint_iff_isLeapFixedPoint_one`, `isPGFixedPoint_iff_pgQuotOp`,
  `IsPGFixedPoint.isLeapFixedPoint`.

## Source correspondence

- `ACR_periodicity_arxiv.tex`:
  - Section 3.1 (`\label{SubsectionEquivalenceClasses}`, lines 905--936): `IsBinary`,
    `PiNat.ShiftTailEquiv`, `PGQuot`, `pgQuotOp`, `IsPGQuotBinary`.
  - Section 5 (`\label{SectionLFP}`, lines 1295--1307): `IsLeapFixedPoint`,
    `IsPGFixedPoint`, `isLeapFixedPoint_zero`.
  - Section 6 (`\label{SubsectionProofTheorem12}`, lines 1371--1384):
    `IsPGFixedPoint.isLeapFixedPoint`, `isLeapFixedPoint_gcd`.

## Formalization notes

None for the definitions and results in this module.
-/

public section

namespace Papers.arxiv_2307_11776

open PaperLib

/-! ### 1. Binary Sequences, Shift-Tail Equivalence, and Quotient Dynamics -/

/-- Predicate `IsBinary u` expressing that `u : ℕ → ℕ` belongs to $\mathcal{L}_2$, taking only
values `0` and `1`. -/
def IsBinary (u : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, u n ≤ 1

/-- Characterization of `IsBinary`. -/
@[grind =]
theorem isBinary_iff {u : ℕ → ℕ} : IsBinary u ↔ ∀ n : ℕ, u n ≤ 1 := Iff.rfl

/-- Every coordinate of a binary sequence is `0` or `1`. -/
theorem IsBinary.eq_zero_or_eq_one {u : ℕ → ℕ} (hu : IsBinary u) (n : ℕ) :
    u n = 0 ∨ u n = 1 := by
  have := hu n
  omega

/-- For a binary sequence `u`, casting `u n` to `ZMod 2` and taking `.val` recovers `u n`. -/
theorem IsBinary.val_cast_zmod2 {u : ℕ → ℕ} (hu : IsBinary u) (n : ℕ) :
    ((u n : ZMod 2)).val = u n := by
  have hlt : u n < 2 := Nat.lt_succ_of_le (hu n)
  exact ZMod.val_cast_of_lt hlt

/-- Binary sequences are uniquely determined by their `ZMod 2`-valued reductions. -/
theorem IsBinary.eq_of_cast_zmod2_eq {u v : ℕ → ℕ} (hu : IsBinary u) (hv : IsBinary v)
    {m n : ℕ} (h : (u m : ZMod 2) = (v n : ZMod 2)) : u m = v n := by
  have hval := congrArg ZMod.val h
  simpa [hu.val_cast_zmod2, hv.val_cast_zmod2] using hval

/-- Binary sequences are closed under `Nat.absDiffNextRow`. -/
theorem IsBinary.absDiffNextRow {u : ℕ → ℕ} (hu : IsBinary u) :
    IsBinary (Nat.absDiffNextRow u) :=
  Nat.absDiffNextRow_le_one hu

/-- Binary sequences are closed under iterates `Nat.absDiffNextRow^[k]`. -/
theorem IsBinary.absDiffNextRow_iterate {u : ℕ → ℕ} (hu : IsBinary u) (k : ℕ) :
    IsBinary (Nat.absDiffNextRow^[k] u) := by
  intro n
  rw [Nat.absDiffNextRow_iterate]
  exact Nat.absDiffEntry_le_one hu k n

/-- Binary sequences produce binary entries along `Nat.absDiffLeftEdge`. -/
theorem IsBinary.absDiffLeftEdge {u : ℕ → ℕ} (hu : IsBinary u) (j : ℕ) :
    Nat.absDiffLeftEdge u j ≤ 1 :=
  Nat.absDiffLeftEdge_le_one hu j

/-- Additive-offset characterization of `PiNat.ShiftTailEquiv`: after dropping finite prefixes `m`
from `u` and `n` from `v`, the remaining tails coincide identically. -/
theorem piNat_shiftTailEquiv_iff_exists_add {α : Type*} {u v : ℕ → α} :
    PiNat.ShiftTailEquiv u v ↔ ∃ m n : ℕ, ∀ k : ℕ, u (m + k) = v (n + k) := by
  rw [PiNat.shiftTailEquiv_iff]
  constructor
  · rintro ⟨m, n, hmn⟩
    refine ⟨m, n, fun k ↦ ?_⟩
    simpa [PiNat.shift_iterate_apply, Nat.add_comm k] using congrFun hmn k
  · rintro ⟨m, n, hmn⟩
    refine ⟨m, n, funext fun k ↦ ?_⟩
    simpa [PiNat.shift_iterate_apply, Nat.add_comm k] using hmn k

/-- `PiNat.ShiftTailEquiv u v` holds iff some shift of `u` agrees with `v` or some shift of `v`
agrees with `u` under `PiNat.TailEquiv`. -/
theorem piNat_shiftTailEquiv_iff_exists_tailEquiv_shift {α : Type*} {u v : ℕ → α} :
    PiNat.ShiftTailEquiv u v ↔
      ∃ r : ℕ, PiNat.TailEquiv (PiNat.shift^[r] u) v ∨
        PiNat.TailEquiv u (PiNat.shift^[r] v) := by
  rw [piNat_shiftTailEquiv_iff_exists_add]
  constructor
  · rintro ⟨m, n, hmn⟩
    rcases le_total m n with hle | hle
    · refine ⟨n - m, Or.inr ⟨m, fun k hk ↦ ?_⟩⟩
      rw [PiNat.shift_iterate_apply]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := hmn t
      rw [show m + t + (n - m) = n + t by omega]
      exact h1
    · refine ⟨m - n, Or.inl ⟨n, fun k hk ↦ ?_⟩⟩
      rw [PiNat.shift_iterate_apply]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := hmn t
      rw [show n + t + (m - n) = m + t by omega]
      exact h1
  · rintro ⟨r, ⟨N, hN⟩ | ⟨N, hN⟩⟩
    · refine ⟨N + r, N, fun k ↦ ?_⟩
      have h1 := hN (N + k) (by omega)
      rw [PiNat.shift_iterate_apply, show N + k + r = N + r + k by omega] at h1
      exact h1
    · refine ⟨N, N + r, fun k ↦ ?_⟩
      have h1 := hN (N + k) (by omega)
      rw [PiNat.shift_iterate_apply, show N + k + r = N + r + k by omega] at h1
      exact h1

/-- Shifting a sequence left by `r` preserves `PiNat.ShiftTailEquiv`. -/
theorem piNat_shiftTailEquiv_shift_left {α : Type*} (u : ℕ → α) (r : ℕ) :
    PiNat.ShiftTailEquiv (PiNat.shift^[r] u) u :=
  ⟨0, r, by rw [Function.iterate_zero_apply]⟩

/-- `Nat.absDiffNextRow` respects `PiNat.ShiftTailEquiv`. -/
theorem piNat_shiftTailEquiv_absDiffNextRow {u v : ℕ → ℕ} (h : PiNat.ShiftTailEquiv u v) :
    PiNat.ShiftTailEquiv (Nat.absDiffNextRow u) (Nat.absDiffNextRow v) := by
  rw [piNat_shiftTailEquiv_iff_exists_add] at h ⊢
  obtain ⟨m, n, hmn⟩ := h
  refine ⟨m, n, fun k ↦ ?_⟩
  simp only [Nat.absDiffNextRow_apply]
  rw [show m + k + 1 = m + (k + 1) by omega, show n + k + 1 = n + (k + 1) by omega,
    hmn (k + 1), hmn k]

/-- Every iterate `Nat.absDiffNextRow^[k]` respects `PiNat.ShiftTailEquiv`. -/
theorem piNat_shiftTailEquiv_absDiffNextRow_iterate {u v : ℕ → ℕ} (k : ℕ)
    (h : PiNat.ShiftTailEquiv u v) :
    PiNat.ShiftTailEquiv (Nat.absDiffNextRow^[k] u) (Nat.absDiffNextRow^[k] v) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact piNat_shiftTailEquiv_absDiffNextRow ih

/-- The quotient $\widehat{\mathcal{L}} = \mathcal{L} / \asymp$ of sequences modulo
`PiNat.ShiftTailEquiv`. -/
def PGQuot (α : Type*) : Type _ :=
  Quotient (PiNat.shiftTailEquivSetoid α)

/-- Quotient projection $\ba \mapsto \widehat{\ba}$ into `PGQuot α`. -/
def pgQuotMk {α : Type*} (u : ℕ → α) : PGQuot α :=
  Quotient.mk (PiNat.shiftTailEquivSetoid α) u

/-- Two quotient classes `pgQuotMk u` and `pgQuotMk v` coincide iff `PiNat.ShiftTailEquiv u v`. -/
@[simp, grind =]
theorem pgQuotMk_eq_iff {α : Type*} {u v : ℕ → α} :
    pgQuotMk u = pgQuotMk v ↔ PiNat.ShiftTailEquiv u v :=
  Quotient.eq (r := PiNat.shiftTailEquivSetoid α)

/-- Surjectivity of `pgQuotMk`. -/
theorem pgQuotMk_surjective {α : Type*} : Function.Surjective (@pgQuotMk α) :=
  Quotient.mk_surjective

/-- Induction principle on `PGQuot α`. -/
theorem pgQuot_ind {α : Type*} {p : PGQuot α → Prop}
    (h : ∀ u : ℕ → α, p (pgQuotMk u)) (q : PGQuot α) : p q :=
  Quotient.ind h q

/-- The well-defined quotient operator $\widehat{\Psi} : \widehat{\mathcal{L}} \to
\widehat{\mathcal{L}}$ induced by `Nat.absDiffNextRow`. -/
def pgQuotOp : PGQuot ℕ → PGQuot ℕ :=
  Quotient.lift (fun u ↦ pgQuotMk (Nat.absDiffNextRow u)) fun _ _ h ↦
    pgQuotMk_eq_iff.mpr (piNat_shiftTailEquiv_absDiffNextRow h)

/-- Evaluating `pgQuotOp` on `pgQuotMk u`. -/
@[simp, grind =]
theorem pgQuotOp_mk (u : ℕ → ℕ) :
    pgQuotOp (pgQuotMk u) = pgQuotMk (Nat.absDiffNextRow u) := by rfl

/-- Evaluating iterates `(pgQuotOp^[l])` on `pgQuotMk u`. -/
@[simp, grind =]
theorem pgQuotOp_iterate_mk (l : ℕ) (u : ℕ → ℕ) :
    (pgQuotOp^[l]) (pgQuotMk u) = pgQuotMk (Nat.absDiffNextRow^[l] u) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, pgQuotOp_mk,
      ← Function.iterate_succ_apply' Nat.absDiffNextRow]

/-- Predicate identifying classes in $\widehat{\mathcal{L}}_2 = \mathcal{L}_2 / \asymp$ represented
by a binary sequence. -/
def IsPGQuotBinary (q : PGQuot ℕ) : Prop :=
  ∃ u : ℕ → ℕ, IsBinary u ∧ pgQuotMk u = q

/-- Characterization of `IsPGQuotBinary`. -/
@[grind =]
theorem isPGQuotBinary_iff {q : PGQuot ℕ} :
    IsPGQuotBinary q ↔ ∃ u : ℕ → ℕ, IsBinary u ∧ pgQuotMk u = q := Iff.rfl

/-- `pgQuotOp` preserves `IsPGQuotBinary`. -/
theorem IsPGQuotBinary.map_pgQuotOp {q : PGQuot ℕ} (hq : IsPGQuotBinary q) :
    IsPGQuotBinary (pgQuotOp q) := by
  obtain ⟨u, hu, rfl⟩ := hq
  exact ⟨Nat.absDiffNextRow u, hu.absDiffNextRow, pgQuotOp_mk u⟩

/-- Iterates of `pgQuotOp` preserve `IsPGQuotBinary`. -/
theorem IsPGQuotBinary.map_pgQuotOp_iterate {q : PGQuot ℕ} (hq : IsPGQuotBinary q) (l : ℕ) :
    IsPGQuotBinary ((pgQuotOp^[l]) q) := by
  induction l with
  | zero => exact hq
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map_pgQuotOp

/-- Predicate `IsLeapFixedPoint l u` expressing that `u` is an $l$-leap fixed point of the
Proth--Gilbreath operator: `PiNat.ShiftTailEquiv (Nat.absDiffNextRow^[l] u) u`. -/
def IsLeapFixedPoint (l : ℕ) (u : ℕ → ℕ) : Prop :=
  PiNat.ShiftTailEquiv (Nat.absDiffNextRow^[l] u) u

/-- Characterization of `IsLeapFixedPoint`. -/
@[simp, grind =]
theorem isLeapFixedPoint_iff {l : ℕ} {u : ℕ → ℕ} :
    IsLeapFixedPoint l u ↔ PiNat.ShiftTailEquiv (Nat.absDiffNextRow^[l] u) u := Iff.rfl

/-- Every sequence is a `0`-leap fixed point. -/
theorem isLeapFixedPoint_zero (u : ℕ → ℕ) : IsLeapFixedPoint 0 u :=
  PiNat.shiftTailEquiv_refl u

/-- Quotient characterization: `u` is an `l`-leap fixed point iff `(pgQuotOp^[l]) (pgQuotMk u) =
pgQuotMk u`. -/
theorem isLeapFixedPoint_iff_pgQuotOp_iterate {l : ℕ} {u : ℕ → ℕ} :
    IsLeapFixedPoint l u ↔ (pgQuotOp^[l]) (pgQuotMk u) = pgQuotMk u := by
  rw [isLeapFixedPoint_iff, pgQuotOp_iterate_mk, pgQuotMk_eq_iff]

/-- Adding two leap-fixed-point periods yields a leap-fixed-point period. -/
theorem isLeapFixedPoint_add {l₁ l₂ : ℕ} {u : ℕ → ℕ}
    (h₁ : IsLeapFixedPoint l₁ u) (h₂ : IsLeapFixedPoint l₂ u) :
    IsLeapFixedPoint (l₁ + l₂) u := by
  rw [isLeapFixedPoint_iff_pgQuotOp_iterate] at h₁ h₂ ⊢
  rw [Function.iterate_add_apply, h₂, h₁]

/-- Any multiple `k * l` of a leap-fixed-point period `l` is also a leap-fixed-point period. -/
theorem isLeapFixedPoint_mul (k : ℕ) {l : ℕ} {u : ℕ → ℕ} (h : IsLeapFixedPoint l u) :
    IsLeapFixedPoint (k * l) u := by
  induction k with
  | zero =>
    rw [zero_mul]
    exact isLeapFixedPoint_zero u
  | succ k ih =>
    rw [Nat.succ_mul]
    exact isLeapFixedPoint_add ih h

private theorem iterate_gcd_eq_self_aux {X : Type*} (f : X → X) {x : X} :
    ∀ a b : ℕ, (f^[a]) x = x → (f^[b]) x = x → (f^[Nat.gcd a b]) x = x := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simpa using hb
    · have hmul : ∀ q : ℕ, (f^[q * a]) x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ihq => rw [Nat.succ_mul, Function.iterate_add_apply, ha, ihq]
      have hmod : (f^[b % a]) x = x := by
        have hdiv : b = b % a + (b / a) * a := by
          have := Nat.div_add_mod' b a
          omega
        have hb' := hb
        rw [hdiv, Function.iterate_add_apply, hmul] at hb'
        exact hb'
      rw [Nat.gcd_rec]
      exact ih (b % a) (Nat.mod_lt b ha_pos) a hmod ha

/-- GCD closure of leap-fixed-point periods: if `u` is both an `l₁`-leap and `l₂`-leap fixed point
(for any `l₁, l₂ : ℕ`), then `u` is a `(Nat.gcd l₁ l₂)`-leap fixed point. -/
theorem isLeapFixedPoint_gcd {l₁ l₂ : ℕ} {u : ℕ → ℕ}
    (h₁ : IsLeapFixedPoint l₁ u) (h₂ : IsLeapFixedPoint l₂ u) :
    IsLeapFixedPoint (Nat.gcd l₁ l₂) u := by
  rw [isLeapFixedPoint_iff_pgQuotOp_iterate] at h₁ h₂ ⊢
  exact iterate_gcd_eq_self_aux pgQuotOp l₁ l₂ h₁ h₂

/-- Predicate `IsPGFixedPoint u` expressing that `u` is a fixed point of $\widehat{\Psi}$, i.e.,
`PiNat.ShiftTailEquiv (Nat.absDiffNextRow u) u`. -/
def IsPGFixedPoint (u : ℕ → ℕ) : Prop :=
  PiNat.ShiftTailEquiv (Nat.absDiffNextRow u) u

/-- Characterization of `IsPGFixedPoint`. -/
@[simp, grind =]
theorem isPGFixedPoint_iff {u : ℕ → ℕ} :
    IsPGFixedPoint u ↔ PiNat.ShiftTailEquiv (Nat.absDiffNextRow u) u := Iff.rfl

/-- `IsPGFixedPoint u` coincides with `IsLeapFixedPoint 1 u`. -/
theorem isPGFixedPoint_iff_isLeapFixedPoint_one {u : ℕ → ℕ} :
    IsPGFixedPoint u ↔ IsLeapFixedPoint 1 u := by
  rw [isPGFixedPoint_iff, isLeapFixedPoint_iff, Function.iterate_one]

/-- Quotient characterization of `IsPGFixedPoint`. -/
theorem isPGFixedPoint_iff_pgQuotOp {u : ℕ → ℕ} :
    IsPGFixedPoint u ↔ pgQuotOp (pgQuotMk u) = pgQuotMk u := by
  rw [isPGFixedPoint_iff, pgQuotOp_mk, pgQuotMk_eq_iff]

/-- Every fixed point of $\widehat{\Psi}$ is an `l`-leap fixed point for all `l : ℕ`. -/
theorem IsPGFixedPoint.isLeapFixedPoint {u : ℕ → ℕ} (hu : IsPGFixedPoint u) (l : ℕ) :
    IsLeapFixedPoint l u := by
  simpa using isLeapFixedPoint_mul l (isPGFixedPoint_iff_isLeapFixedPoint_one.mp hu)

end Papers.arxiv_2307_11776
