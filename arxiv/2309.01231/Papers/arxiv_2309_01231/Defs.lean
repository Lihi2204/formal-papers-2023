module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Jason Shi, Thotsaporn Aek
   Thanatipanonda, Andrew Tu, "Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT",
   arXiv:2309.01231v1, https://arxiv.org/abs/2309.01231. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.PNat.Basic

/-!
# Definitions and Game-Digraph Foundations for SALIQUANT and NONTOTIENT

This module defines the impartial normal-play games **SALIQUANT** and **NONTOTIENT** as
well-founded, out-locally finite directed graphs on positive integers (`Digraph ℕ+`) and natural
numbers (`Digraph ℕ`), establishes their Sprague–Grundy and class functions via `Digraph.grundy`
and `Digraph.height`, and verifies initial benchmark tables under standard Lean axioms.

1. **SALIQUANT**:
   - From a positive integer `m`, legal moves subtract a positive non-divisor `k` of `m`
     (`1 ≤ k ≤ m`, `k ∤ m`), yielding `m - k` (`1 ≤ m - k < m` since `m ∣ m`).
   - Modeled both on `ℕ+` (`saliquantDigraph`, `saliquantPGameSG`) and on `ℕ`
     (`saliquantNatDigraph`, `saliquantSG`), proven to agree on all positive integers
     (`saliquantSG_eq_pnat`), together with `mex` characterization (`saliquantSG_eq_iff`) and
     option-monotonicity lemmas (`saliquantSG_mono_options`, `saliquantSG_le_of_forall_ne`).
2. **NONTOTIENT**:
   - From `n > 1`, the unique legal move is `nontotientStep n = n - n.totient`, with `1` as the
     unique terminal position (`nontotientDigraph_isSink_iff`).
   - The class function `nontotientClass n` counts the iterations of `nontotientStep` to reach
     `1`, shown to equal `nontotientDigraph.height` (`nontotientDigraph_height_eq`) and to
     determine the Sprague–Grundy value modulo `2` (`nontotientPGameSG_eq_mod_two`,
     `nontotientSG_eq_pnat`).
3. **Initial evaluations**:
   - Exact evaluations of `saliquantSG` on `0..42` and `nontotientClass` on `1..20`, `30`, and `32`.

## Main declarations

- `saliquantDigraph`, `saliquantPGameSG`, `saliquantNatDigraph`, `saliquantSG`,
  `saliquantSG_eq_pnat`, `saliquantSG_eq_iff`, `saliquantSG_mono_options`
- `nontotientStep`, `nontotientDigraph`, `nontotientClass`, `nontotientPGameSG`, `nontotientSG`,
  `iterate_nontotientStep_eq_one_iff`, `nontotientDigraph_height_eq`,
  `nontotientPGameSG_eq_mod_two`, `nontotientSG_eq_pnat`
- `saliquantSG_table_42`, `nontotientClass_table_20`, `nontotientClass_30`, `nontotientClass_32`

## Source correspondence

- `Games_Crew.tex`:
  - Introduction (game rules for SALIQUANT and NONTOTIENT): `saliquantDigraph`,
    `saliquantPGameSG`, `saliquantNatDigraph`, `saliquantSG`, `nontotientStep`,
    `nontotientDigraph`, `nontotientDigraph_isSink_iff`, `nontotientPGameSG`, `nontotientSG`.
  - Section on SALIQUANT (initial nim-value table for even `n ≤ 42`): `saliquantSG_table_42`.
  - Section on NONTOTIENT (class function `C(n)` and initial table for `1 ≤ n ≤ 20`, plus `30`
    and `32`): `nontotientClass`, `iterate_nontotientStep_eq_one_iff`,
    `nontotientDigraph_height_eq`, `nontotientClass_table_20`, `nontotientClass_30`,
    `nontotientClass_32`.
-/

@[expose] public section

namespace Papers.arxiv_2309_01231

open Function

/-! ### 1. SALIQUANT -/

section Saliquant

/-- The game digraph of **SALIQUANT** on positive integers `ℕ+`: a move goes from `m` to `n`
when `n < m` and `m - n` does not divide `m`. -/
def saliquantDigraph : Digraph ℕ+ where
  Adj m n := (n : ℕ) < (m : ℕ) ∧ ¬ ((m : ℕ) - (n : ℕ) ∣ (m : ℕ))

/-- Definitional unfolding of `saliquantDigraph`. -/
lemma saliquantDigraph_def :
    saliquantDigraph = ⟨fun m n ↦ (n : ℕ) < (m : ℕ) ∧ ¬ ((m : ℕ) - (n : ℕ) ∣ (m : ℕ))⟩ := rfl

/-- Adjacency in `saliquantDigraph` holds if and only if `(n : ℕ) < (m : ℕ)` and
`(m : ℕ) - (n : ℕ)` does not divide `(m : ℕ)`. -/
@[simp, grind =]
theorem saliquantDigraph_adj_iff {m n : ℕ+} :
    saliquantDigraph.Adj m n ↔ (n : ℕ) < (m : ℕ) ∧ ¬ ((m : ℕ) - (n : ℕ) ∣ (m : ℕ)) := .rfl

/-- Characterization of `saliquantDigraph.Adj m n` in terms of subtracting a non-divisor `k` of
`m` with `1 ≤ k ≤ m`. -/
theorem saliquantDigraph_adj_iff_exists {m n : ℕ+} :
    saliquantDigraph.Adj m n ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ (m : ℕ) ∧ ¬ k ∣ (m : ℕ) ∧ (n : ℕ) + k = (m : ℕ) := by
  constructor
  · rintro ⟨hnm, hdvd⟩
    refine ⟨(m : ℕ) - (n : ℕ), by omega, by omega, hdvd, Nat.add_sub_of_le hnm.le⟩
  · rintro ⟨k, hk1, _, hdvd, hadd⟩
    have hn : 1 ≤ (n : ℕ) := n.pos
    refine ⟨by omega, ?_⟩
    have hk : (m : ℕ) - (n : ℕ) = k := by omega
    rwa [hk]

/-- The terminal positions of `saliquantDigraph` are precisely `1` and `2`. -/
theorem saliquantDigraph_isSink_iff {m : ℕ+} :
    saliquantDigraph.IsSink m ↔ m = 1 ∨ m = 2 := by
  constructor
  · intro hs
    by_contra hne
    push Not at hne
    have hm3 : 3 ≤ (m : ℕ) := by
      have hm1 : (m : ℕ) ≠ 1 := fun h ↦ hne.1 (PNat.coe_inj.mp h)
      have hm2 : (m : ℕ) ≠ 2 := fun h ↦ hne.2 (PNat.coe_inj.mp h)
      have := m.pos
      omega
    have hadj : saliquantDigraph.Adj m 1 := by
      simp only [saliquantDigraph_adj_iff, PNat.val_ofNat]
      refine ⟨by omega, fun hdvd ↦ ?_⟩
      have h1 : (m : ℕ) - 1 ∣ (m : ℕ) - ((m : ℕ) - 1) := Nat.dvd_sub hdvd (dvd_refl _)
      have hsub : (m : ℕ) - ((m : ℕ) - 1) = 1 := by omega
      rw [hsub] at h1
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
    exact hs 1 hadj
  · rintro (rfl | rfl) n ⟨hnm, hdvd⟩
    · simp only [PNat.val_ofNat] at hnm
      have := n.pos
      omega
    · simp only [PNat.val_ofNat] at hnm hdvd
      have hn1 : (n : ℕ) = 1 := by
        have := n.pos
        omega
      rw [hn1] at hdvd
      exact hdvd (by decide)

/-- Reverse moves in `saliquantDigraph` are well-founded since the underlying positive integer
strictly decreases. -/
theorem saliquantDigraph_wellFounded_flip : WellFounded (flip saliquantDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun n : ℕ+ ↦ (n : ℕ)) fun h ↦ h.1

/-- Every vertex in `saliquantDigraph` has finitely many options. -/
theorem saliquantDigraph_isOutLocallyFinite : saliquantDigraph.IsOutLocallyFinite := by
  intro m
  refine ((Set.finite_lt_nat (m : ℕ)).preimage PNat.coe_injective.injOn).subset ?_
  intro n hn
  exact hn.1

/-- The Sprague–Grundy value of a position `n : ℕ+` in `saliquantDigraph`. -/
noncomputable def saliquantPGameSG (n : ℕ+) : ℕ :=
  saliquantDigraph.grundy saliquantDigraph_wellFounded_flip saliquantDigraph_isOutLocallyFinite n

/-- Definitional unfolding of `saliquantPGameSG`. -/
lemma saliquantPGameSG_def (n : ℕ+) :
    saliquantPGameSG n =
      saliquantDigraph.grundy saliquantDigraph_wellFounded_flip
        saliquantDigraph_isOutLocallyFinite n := rfl

/-- The **SALIQUANT** game digraph extended to `ℕ`, with `0` as an isolated sink and identical
moves on positive integers (`1 ≤ n`, `n < m`, `m - n ∤ m`). -/
def saliquantNatDigraph : Digraph ℕ where
  Adj m n := 1 ≤ n ∧ n < m ∧ ¬ (m - n ∣ m)

/-- Definitional unfolding of `saliquantNatDigraph`. -/
lemma saliquantNatDigraph_def :
    saliquantNatDigraph = ⟨fun m n ↦ 1 ≤ n ∧ n < m ∧ ¬ (m - n ∣ m)⟩ := rfl

/-- Adjacency in `saliquantNatDigraph` holds if and only if `1 ≤ n`, `n < m`, and `m - n ∤ m`. -/
@[simp, grind =]
theorem saliquantNatDigraph_adj_iff {m n : ℕ} :
    saliquantNatDigraph.Adj m n ↔ 1 ≤ n ∧ n < m ∧ ¬ (m - n ∣ m) := .rfl

/-- Characterization of `saliquantNatDigraph.Adj m n` via subtracting a non-divisor `k` of `m`
with `1 ≤ k ≤ m`. -/
theorem saliquantNatDigraph_adj_iff_nondivisor {m n : ℕ} :
    saliquantNatDigraph.Adj m n ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ¬ k ∣ m ∧ n + k = m := by
  constructor
  · rintro ⟨_, hnm, hdvd⟩
    refine ⟨m - n, by omega, by omega, hdvd, Nat.add_sub_of_le hnm.le⟩
  · rintro ⟨k, hk1, hkm, hdvd, hadd⟩
    have hkne : k ≠ m := fun h ↦ hdvd (h ▸ dvd_refl m)
    have hkl : k < m := lt_of_le_of_ne hkm hkne
    refine ⟨by omega, by omega, ?_⟩
    have hk : m - n = k := by omega
    rwa [hk]

/-- Subtracting `k` with `1 ≤ k ≤ m` is a legal move in `saliquantNatDigraph` if and only if
`k` does not divide `m`. -/
theorem saliquantNatDigraph_adj_sub_iff {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    saliquantNatDigraph.Adj m (m - k) ↔ ¬ k ∣ m := by
  constructor
  · rintro ⟨_, _, hdvd⟩
    have hsub : m - (m - k) = k := by omega
    rwa [hsub] at hdvd
  · intro hdvd
    have hkne : k ≠ m := fun h ↦ hdvd (h ▸ dvd_refl m)
    have hkl : k < m := lt_of_le_of_ne hkm hkne
    have hsub : m - (m - k) = k := by omega
    refine ⟨by omega, by omega, ?_⟩
    rwa [hsub]

/-- The sinks of `saliquantNatDigraph` are precisely `0`, `1`, and `2`. -/
theorem saliquantNatDigraph_isSink_iff {m : ℕ} :
    saliquantNatDigraph.IsSink m ↔ m ≤ 2 := by
  constructor
  · intro hs
    by_contra hm
    have hm3 : 3 ≤ m := by omega
    have hadj : saliquantNatDigraph.Adj m 1 := by
      refine ⟨le_rfl, by omega, fun hdvd ↦ ?_⟩
      have h1 : m - 1 ∣ m - (m - 1) := Nat.dvd_sub hdvd (dvd_refl _)
      have hsub : m - (m - 1) = 1 := by omega
      rw [hsub] at h1
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
    exact hs 1 hadj
  · intro hm n ⟨hn1, hnm, hdvd⟩
    have : m = 2 ∧ n = 1 := by omega
    rcases this with ⟨rfl, rfl⟩
    exact hdvd (by decide)

/-- Reverse moves in `saliquantNatDigraph` are well-founded since vertex values strictly
decrease. -/
theorem saliquantNatDigraph_wellFounded_flip : WellFounded (flip saliquantNatDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := id) fun h ↦ h.2.1

/-- Every vertex in `saliquantNatDigraph` has finitely many options. -/
theorem saliquantNatDigraph_isOutLocallyFinite : saliquantNatDigraph.IsOutLocallyFinite :=
  fun m ↦ (Set.finite_lt_nat m).subset fun _ h ↦ h.2.1

/-- The Sprague–Grundy function `saliquantSG : ℕ → ℕ` of **SALIQUANT**, defined as
`saliquantNatDigraph.grundy`. -/
noncomputable def saliquantSG (n : ℕ) : ℕ :=
  saliquantNatDigraph.grundy
    saliquantNatDigraph_wellFounded_flip saliquantNatDigraph_isOutLocallyFinite n

/-- Definitional unfolding of `saliquantSG`. -/
lemma saliquantSG_def (n : ℕ) :
    saliquantSG n =
      saliquantNatDigraph.grundy
        saliquantNatDigraph_wellFounded_flip saliquantNatDigraph_isOutLocallyFinite n := rfl

/-- On positive integers, `saliquantSG` agrees with `saliquantPGameSG` defined on `ℕ+`. -/
theorem saliquantSG_eq_pnat (n : ℕ+) : saliquantSG n = saliquantPGameSG n := by
  induction n using saliquantDigraph_wellFounded_flip.induction with
  | h n ih =>
    rw [saliquantSG_def]
    refine Digraph.grundy_eq_iff.mpr ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨hx1, hxn, hdvd⟩ := hx
      let x' : ℕ+ := ⟨x, hx1⟩
      have h' : saliquantDigraph.Adj n x' := ⟨hxn, hdvd⟩
      change saliquantSG x ≠ saliquantPGameSG n
      rw [show x = (x' : ℕ) from rfl, ih x' h']
      exact Digraph.grundy_ne_of_adj h'
    · obtain ⟨x', hx', hbx⟩ := Digraph.exists_adj_grundy_eq hb
      refine ⟨x', ⟨x'.pos, hx'.1, hx'.2⟩, ?_⟩
      change saliquantSG x' = b
      rw [ih x' hx']
      exact hbx

/-- `saliquantSG 0 = 0`. -/
@[simp, grind =]
theorem saliquantSG_zero : saliquantSG 0 = 0 :=
  Digraph.grundy_eq_zero_of_isSink (saliquantNatDigraph_isSink_iff.mpr (by decide))

/-- `saliquantSG 1 = 0`. -/
@[simp, grind =]
theorem saliquantSG_one : saliquantSG 1 = 0 :=
  Digraph.grundy_eq_zero_of_isSink (saliquantNatDigraph_isSink_iff.mpr (by decide))

/-- `saliquantSG 2 = 0`. -/
@[simp, grind =]
theorem saliquantSG_two : saliquantSG 2 = 0 :=
  Digraph.grundy_eq_zero_of_isSink (saliquantNatDigraph_isSink_iff.mpr (by decide))

/-- No option of `n` in `saliquantNatDigraph` has the same `saliquantSG` value as `n`. -/
theorem saliquantSG_ne_of_adj {n x : ℕ} (h : saliquantNatDigraph.Adj n x) :
    saliquantSG x ≠ saliquantSG n :=
  Digraph.grundy_ne_of_adj h

/-- Every natural number strictly below `saliquantSG n` is attained at some option of `n`. -/
theorem exists_adj_saliquantSG_eq {n b : ℕ} (hb : b < saliquantSG n) :
    ∃ x, saliquantNatDigraph.Adj n x ∧ saliquantSG x = b :=
  Digraph.exists_adj_grundy_eq hb

/-- Uniqueness (`mex`) characterization of `saliquantSG`. -/
theorem saliquantSG_eq_iff {n m : ℕ} :
    saliquantSG n = m ↔
      (∀ x, saliquantNatDigraph.Adj n x → saliquantSG x ≠ m) ∧
        ∀ b < m, ∃ x, saliquantNatDigraph.Adj n x ∧ saliquantSG x = b :=
  Digraph.grundy_eq_iff

/-- Subtracting a non-divisor `k` of `n` (`1 ≤ k ≤ n`) yields a position with `saliquantSG`
value distinct from `saliquantSG n`. -/
theorem saliquantSG_ne_of_not_dvd {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hdvd : ¬ k ∣ n) :
    saliquantSG (n - k) ≠ saliquantSG n :=
  saliquantSG_ne_of_adj ((saliquantNatDigraph_adj_sub_iff hk1 hkn).mpr hdvd)

/-- If every `b < m` is attained by an option of `n`, then `m ≤ saliquantSG n`. -/
theorem le_saliquantSG_of_forall {n m : ℕ}
    (h : ∀ b < m, ∃ x, saliquantNatDigraph.Adj n x ∧ saliquantSG x = b) :
    m ≤ saliquantSG n := by
  by_contra! hlt
  obtain ⟨x, hx, hxeq⟩ := h (saliquantSG n) hlt
  exact saliquantSG_ne_of_adj hx hxeq

/-- If no option of `n` has `saliquantSG` value `m`, then `saliquantSG n ≤ m`. -/
theorem saliquantSG_le_of_forall_ne {n m : ℕ}
    (h : ∀ x, saliquantNatDigraph.Adj n x → saliquantSG x ≠ m) :
    saliquantSG n ≤ m := by
  by_contra! hlt
  obtain ⟨x, hx, hxeq⟩ := exists_adj_saliquantSG_eq hlt
  exact h x hx hxeq

/-- If every option of `n` has `saliquantSG` value strictly below `m`, then `saliquantSG n ≤ m`. -/
theorem saliquantSG_le_of_forall_lt {n m : ℕ}
    (h : ∀ x, saliquantNatDigraph.Adj n x → saliquantSG x < m) :
    saliquantSG n ≤ m :=
  saliquantSG_le_of_forall_ne fun x hx hxeq ↦ (h x hx).ne hxeq

/-- If every option of `m` is also an option of `n`, then `saliquantSG m ≤ saliquantSG n`. -/
theorem saliquantSG_mono_options {m n : ℕ}
    (h : ∀ x, saliquantNatDigraph.Adj m x → saliquantNatDigraph.Adj n x) :
    saliquantSG m ≤ saliquantSG n :=
  le_saliquantSG_of_forall fun b hb ↦ by
    obtain ⟨x, hmx, hxb⟩ := exists_adj_saliquantSG_eq hb
    exact ⟨x, h x hmx, hxb⟩

end Saliquant

/-! ### 2. NONTOTIENT -/

section Nontotient

/-- The unique move map of **NONTOTIENT**: `nontotientStep n = n - n.totient`. -/
def nontotientStep (n : ℕ) : ℕ := n - n.totient

/-- Definitional unfolding of `nontotientStep`. -/
lemma nontotientStep_def (n : ℕ) : nontotientStep n = n - n.totient := rfl

/-- `nontotientStep 0 = 0`. -/
@[simp, grind =]
theorem nontotientStep_zero : nontotientStep 0 = 0 := rfl

/-- `nontotientStep 1 = 0`. -/
@[simp, grind =]
theorem nontotientStep_one : nontotientStep 1 = 0 := rfl

/-- `nontotientStep 2 = 1`. -/
@[simp, grind =]
theorem nontotientStep_two : nontotientStep 2 = 1 := rfl

/-- For `n > 1`, `nontotientStep n ≥ 1`. -/
theorem one_le_nontotientStep {n : ℕ} (hn : 1 < n) : 1 ≤ nontotientStep n := by
  have hlt := Nat.totient_lt n hn
  rw [nontotientStep_def]
  omega

/-- For `n > 1`, `nontotientStep n < n`. -/
theorem nontotientStep_lt {n : ℕ} (hn : 1 < n) : nontotientStep n < n := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  rw [nontotientStep_def]
  omega

/-- Iterating `nontotientStep` from `0` stays at `0`. -/
@[simp]
theorem iterate_nontotientStep_zero (k : ℕ) : nontotientStep^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, nontotientStep_zero]

/-- Any positive number of iterations of `nontotientStep` from `1` yields `0`. -/
theorem iterate_nontotientStep_one {k : ℕ} (hk : 1 ≤ k) : nontotientStep^[k] 1 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply, nontotientStep_one, iterate_nontotientStep_zero]

/-- The game digraph of **NONTOTIENT** on `ℕ+`: for `m > 1`, the sole option is
`nontotientStep m`. -/
def nontotientDigraph : Digraph ℕ+ where
  Adj m n := 1 < (m : ℕ) ∧ (n : ℕ) = nontotientStep m

/-- Definitional unfolding of `nontotientDigraph`. -/
lemma nontotientDigraph_def :
    nontotientDigraph = ⟨fun m n ↦ 1 < (m : ℕ) ∧ (n : ℕ) = nontotientStep m⟩ := rfl

/-- Adjacency in `nontotientDigraph` holds if and only if `1 < (m : ℕ)` and
`(n : ℕ) = nontotientStep m`. -/
@[simp, grind =]
theorem nontotientDigraph_adj_iff {m n : ℕ+} :
    nontotientDigraph.Adj m n ↔ 1 < (m : ℕ) ∧ (n : ℕ) = nontotientStep m := .rfl

/-- `1` is the unique terminal position (sink) in `nontotientDigraph`. -/
theorem nontotientDigraph_isSink_iff {m : ℕ+} :
    nontotientDigraph.IsSink m ↔ m = 1 := by
  constructor
  · intro hs
    by_contra hne
    have hm1 : 1 < (m : ℕ) := by
      have hne' : (m : ℕ) ≠ 1 := fun h ↦ hne (PNat.coe_inj.mp h)
      have := m.pos
      omega
    let k : ℕ+ := ⟨nontotientStep m, one_le_nontotientStep hm1⟩
    exact hs k ⟨hm1, rfl⟩
  · rintro rfl n ⟨hn, _⟩
    simp only [PNat.val_ofNat] at hn
    omega

/-- Reverse moves in `nontotientDigraph` are well-founded. -/
theorem nontotientDigraph_wellFounded_flip : WellFounded (flip nontotientDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun n : ℕ+ ↦ (n : ℕ))
    fun ⟨hm, heq⟩ ↦ heq ▸ nontotientStep_lt hm

/-- Every vertex in `nontotientDigraph` has finitely many (at most one) options. -/
theorem nontotientDigraph_isOutLocallyFinite : nontotientDigraph.IsOutLocallyFinite := by
  intro m
  refine ((Set.finite_singleton (nontotientStep m)).preimage PNat.coe_injective.injOn).subset ?_
  intro n hn
  exact hn.2

/-- The **NONTOTIENT** class function `nontotientClass n`, counting the number of applications of
`nontotientStep` needed to reach `1` (for `n ≥ 1`, with `nontotientClass 0 = 0`). -/
def nontotientClass (n : ℕ) : ℕ :=
  if h : 1 < n then nontotientClass (nontotientStep n) + 1 else 0
termination_by n
decreasing_by
  exact nontotientStep_lt h

/-- Definitional recurrence of `nontotientClass`. -/
lemma nontotientClass_def (n : ℕ) :
    nontotientClass n = if 1 < n then nontotientClass (nontotientStep n) + 1 else 0 := by
  conv_lhs => rw [nontotientClass]
  simp only [dite_eq_ite]

/-- `nontotientClass 0 = 0`. -/
@[simp, grind =]
theorem nontotientClass_zero : nontotientClass 0 = 0 := by
  rw [nontotientClass_def]
  decide

/-- `nontotientClass 1 = 0`. -/
@[simp, grind =]
theorem nontotientClass_one : nontotientClass 1 = 0 := by
  rw [nontotientClass_def]
  decide

/-- `nontotientClass 2 = 1`. -/
@[simp, grind =]
theorem nontotientClass_two : nontotientClass 2 = 1 := by
  rw [nontotientClass_def]
  simp only [Nat.one_lt_ofNat, ↓reduceIte, nontotientStep_two, nontotientClass_one]

/-- Recurrence equation for `nontotientClass` at `n > 1`. -/
theorem nontotientClass_eq_succ {n : ℕ} (hn : 1 < n) :
    nontotientClass n = nontotientClass (nontotientStep n) + 1 := by
  rw [nontotientClass_def, ite_eq_left hn]

/-- For `n > 1`, `nontotientClass n > 0`. -/
theorem nontotientClass_pos {n : ℕ} (hn : 1 < n) : 0 < nontotientClass n := by
  rw [nontotientClass_eq_succ hn]
  exact Nat.succ_pos _

/-- Iterating `nontotientStep` exactly `nontotientClass n` times from `n ≥ 1` reaches `1`. -/
theorem iterate_nontotientStep_nontotientClass {n : ℕ} (hn : 1 ≤ n) :
    nontotientStep^[nontotientClass n] n = 1 := by
  refine Nat.strongRecOn n (fun k ih hk ↦ ?_) hn
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp
  · rw [nontotientClass_eq_succ hk1, Function.iterate_succ_apply]
    exact ih (nontotientStep k) (nontotientStep_lt hk1) (one_le_nontotientStep hk1)

/-- Strictly fewer than `nontotientClass n` iterations of `nontotientStep` from `n ≥ 1` never
reach `1`. -/
theorem iterate_nontotientStep_ne_one_of_lt {n i : ℕ} (hn : 1 ≤ n)
    (hi : i < nontotientClass n) : nontotientStep^[i] n ≠ 1 := by
  refine Nat.strongRecOn n (fun k ih hk i hi ↦ ?_) hn i hi
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp at hi
  · cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      omega
    | succ j =>
      rw [nontotientClass_eq_succ hk1] at hi
      rw [Function.iterate_succ_apply]
      exact ih (nontotientStep k) (nontotientStep_lt hk1) (one_le_nontotientStep hk1) j
        (Nat.lt_of_succ_lt_succ hi)

/-- If `nontotientStep^[i] n = 1` for `n ≥ 1`, then `nontotientClass n = i`. -/
theorem nontotientClass_eq_of_iterate_eq_one {n i : ℕ} (hn : 1 ≤ n)
    (hi : nontotientStep^[i] n = 1) : nontotientClass n = i := by
  rcases lt_trichotomy i (nontotientClass n) with hlt | rfl | hgt
  · exact (iterate_nontotientStep_ne_one_of_lt hn hlt hi).elim
  · rfl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    have hd' : i = d + 1 + nontotientClass n := by omega
    have hcomp : nontotientStep^[i] n =
        nontotientStep^[d + 1] (nontotientStep^[nontotientClass n] n) := by
      rw [hd', Function.iterate_add_apply]
    rw [iterate_nontotientStep_nontotientClass hn, iterate_nontotientStep_one (by omega)] at hcomp
    omega

/-- For `n ≥ 1`, `nontotientStep^[i] n = 1` holds if and only if `nontotientClass n = i`. -/
theorem iterate_nontotientStep_eq_one_iff {n i : ℕ} (hn : 1 ≤ n) :
    nontotientStep^[i] n = 1 ↔ nontotientClass n = i :=
  ⟨nontotientClass_eq_of_iterate_eq_one hn,
    fun h ↦ h ▸ iterate_nontotientStep_nontotientClass hn⟩

/-- Minimality characterization of `nontotientClass` for `n ≥ 1`. -/
theorem nontotientClass_eq_iff {n i : ℕ} (hn : 1 ≤ n) :
    nontotientClass n = i ↔
      nontotientStep^[i] n = 1 ∧ ∀ j < i, nontotientStep^[j] n ≠ 1 :=
  ⟨fun h ↦ h ▸ ⟨iterate_nontotientStep_nontotientClass hn,
      fun _ hj ↦ iterate_nontotientStep_ne_one_of_lt hn hj⟩,
    fun h ↦ nontotientClass_eq_of_iterate_eq_one hn h.1⟩

/-- For `n > 1`, one step reduces `nontotientClass` by `1`. -/
theorem nontotientClass_nontotientStep {n : ℕ} (hn : 1 < n) :
    nontotientClass (nontotientStep n) = nontotientClass n - 1 := by
  rw [nontotientClass_eq_succ hn]
  omega

/-- If `k` iterations of `nontotientStep` starting from `n` stay at least `1`, then
`nontotientClass n = k + nontotientClass (nontotientStep^[k] n)`. -/
theorem nontotientClass_eq_add_iterate {n k : ℕ} (hk : 1 ≤ nontotientStep^[k] n) :
    nontotientClass n = k + nontotientClass (nontotientStep^[k] n) := by
  have hn : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    subst hn0
    rw [iterate_nontotientStep_zero] at hk
    omega
  have hit : nontotientStep^[nontotientClass (nontotientStep^[k] n) + k] n = 1 := by
    rw [Function.iterate_add_apply, iterate_nontotientStep_nontotientClass hk]
  rw [nontotientClass_eq_of_iterate_eq_one hn hit, Nat.add_comm]

/-- The longest-path height in `nontotientDigraph` equals `nontotientClass`. -/
theorem nontotientDigraph_height_eq (n : ℕ+) :
    nontotientDigraph.height
        nontotientDigraph_wellFounded_flip nontotientDigraph_isOutLocallyFinite n =
      nontotientClass n := by
  induction n using nontotientDigraph_wellFounded_flip.induction with
  | h n ih =>
    by_cases h1 : (n : ℕ) = 1
    · have hn1 : n = 1 := PNat.coe_inj.mp h1
      subst hn1
      rw [Digraph.height_eq_zero_of_isSink (nontotientDigraph_isSink_iff.mpr rfl)]
      simp
    · have hn1 : 1 < (n : ℕ) := by
        have := n.pos
        omega
      let m : ℕ+ := ⟨nontotientStep n, one_le_nontotientStep hn1⟩
      have hadj : nontotientDigraph.Adj n m := ⟨hn1, rfl⟩
      have hnsink : ¬ nontotientDigraph.IsSink n := fun hs ↦ hs m hadj
      obtain ⟨t, hnt, hht⟩ := Digraph.exists_adj_height_add_one
        (hwf := nontotientDigraph_wellFounded_flip)
        (hfin := nontotientDigraph_isOutLocallyFinite) hnsink
      have htm : t = m := PNat.coe_inj.mp hnt.2
      subst htm
      have hmval : (m : ℕ) = nontotientStep n := rfl
      rw [← hht, ih m hadj, hmval, nontotientClass_eq_succ hn1]

/-- The Sprague–Grundy value of `n : ℕ+` in `nontotientDigraph`. -/
noncomputable def nontotientPGameSG (n : ℕ+) : ℕ :=
  nontotientDigraph.grundy
    nontotientDigraph_wellFounded_flip nontotientDigraph_isOutLocallyFinite n

/-- Definitional unfolding of `nontotientPGameSG`. -/
lemma nontotientPGameSG_def (n : ℕ+) :
    nontotientPGameSG n =
      nontotientDigraph.grundy
        nontotientDigraph_wellFounded_flip nontotientDigraph_isOutLocallyFinite n := rfl

/-- In `nontotientDigraph`, the Sprague–Grundy value of `n : ℕ+` is `nontotientClass n % 2`. -/
theorem nontotientPGameSG_eq_mod_two (n : ℕ+) :
    nontotientPGameSG n = nontotientClass n % 2 := by
  induction n using nontotientDigraph_wellFounded_flip.induction with
  | h n ih =>
    by_cases h1 : (n : ℕ) = 1
    · have hn1 : n = 1 := PNat.coe_inj.mp h1
      subst hn1
      rw [nontotientPGameSG_def,
        Digraph.grundy_eq_zero_of_isSink (nontotientDigraph_isSink_iff.mpr rfl)]
      simp
    · have hn1 : 1 < (n : ℕ) := by
        have := n.pos
        omega
      let m : ℕ+ := ⟨nontotientStep n, one_le_nontotientStep hn1⟩
      have hadj : nontotientDigraph.Adj n m := ⟨hn1, rfl⟩
      have hmval : (m : ℕ) = nontotientStep n := rfl
      have ihm : nontotientPGameSG m = nontotientClass (nontotientStep n) % 2 :=
        hmval ▸ ih m hadj
      refine Digraph.grundy_eq_iff.mpr ⟨fun t hnt ↦ ?_, fun b hb ↦ ?_⟩
      · have htm : t = m := PNat.coe_inj.mp hnt.2
        subst htm
        rw [← nontotientPGameSG_def, ihm, nontotientClass_eq_succ hn1]
        omega
      · rw [nontotientClass_eq_succ hn1] at hb
        have hmod : nontotientClass (nontotientStep n) % 2 = 0 ∧ b = 0 := by omega
        exact ⟨m, hadj, by rw [← nontotientPGameSG_def, ihm, hmod.1, hmod.2]⟩

/-- A position `n : ℕ+` has `nontotientPGameSG n = 0` if and only if `nontotientClass n` is
even. -/
theorem nontotientPGameSG_eq_zero_iff (n : ℕ+) :
    nontotientPGameSG n = 0 ↔ Even (nontotientClass n) := by
  rw [nontotientPGameSG_eq_mod_two, Nat.even_iff]

/-- The Sprague–Grundy function `nontotientSG : ℕ → ℕ` of **NONTOTIENT**, equal to
`nontotientClass n % 2`. -/
def nontotientSG (n : ℕ) : ℕ := nontotientClass n % 2

/-- Definitional unfolding of `nontotientSG`. -/
lemma nontotientSG_def (n : ℕ) : nontotientSG n = nontotientClass n % 2 := rfl

/-- On `ℕ+`, `nontotientSG` agrees with `nontotientPGameSG`. -/
theorem nontotientSG_eq_pnat (n : ℕ+) : nontotientSG n = nontotientPGameSG n :=
  (nontotientPGameSG_eq_mod_two n).symm

/-- `nontotientSG n = 0` if and only if `nontotientClass n` is even. -/
theorem nontotientSG_eq_zero_iff (n : ℕ) :
    nontotientSG n = 0 ↔ Even (nontotientClass n) := by
  rw [nontotientSG_def, Nat.even_iff]

/-- `nontotientSG n = 1` if and only if `nontotientClass n` is odd. -/
theorem nontotientSG_eq_one_iff (n : ℕ) :
    nontotientSG n = 1 ↔ Odd (nontotientClass n) := by
  rw [nontotientSG_def, Nat.odd_iff]

/-- `nontotientSG 0 = 0`. -/
@[simp, grind =]
theorem nontotientSG_zero : nontotientSG 0 = 0 := by
  simp [nontotientSG_def]

/-- `nontotientSG 1 = 0`. -/
@[simp, grind =]
theorem nontotientSG_one : nontotientSG 1 = 0 := by
  simp [nontotientSG_def]

/-- `nontotientSG 2 = 1`. -/
@[simp, grind =]
theorem nontotientSG_two : nontotientSG 2 = 1 := by
  rw [nontotientSG_def, nontotientClass_two]

/-- `nontotientSG n < 2` for all `n`. -/
theorem nontotientSG_lt_two (n : ℕ) : nontotientSG n < 2 :=
  Nat.mod_lt _ (by decide)

/-- `nontotientSG n` is either `0` or `1`. -/
theorem nontotientSG_eq_zero_or_one (n : ℕ) : nontotientSG n = 0 ∨ nontotientSG n = 1 := by
  have := nontotientSG_lt_two n
  omega

/-- For `n > 1`, `nontotientSG` flips parity along `nontotientStep`. -/
theorem nontotientSG_succ_of_one_lt {n : ℕ} (hn : 1 < n) :
    nontotientSG n = 1 - nontotientSG (nontotientStep n) := by
  rw [nontotientSG_def, nontotientSG_def, nontotientClass_eq_succ hn]
  omega

end Nontotient

/-! ### 3. Initial Benchmark Values -/

section InitialValues

private def listMexAux (xs : List ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if xs.contains n then listMexAux xs (n + 1) fuel else n

private lemma listMexAux_ge (xs : List ℕ) (n fuel : ℕ) :
    n ≤ listMexAux xs n fuel := by
  induction fuel generalizing n with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [listMexAux]
    split_ifs
    · exact le_trans (Nat.le_succ n) (ih (n + 1))
    · exact le_rfl

private lemma lt_listMexAux (xs : List ℕ) (n fuel : ℕ) (hn : ∀ b < n, b ∈ xs) :
    ∀ b < listMexAux xs n fuel, b ∈ xs := by
  induction fuel generalizing n with
  | zero => exact hn
  | succ fuel ih =>
    rw [listMexAux]
    split_ifs with hmem
    · refine ih (n + 1) fun b hb ↦ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | rfl
      · exact hn b hlt
      · exact List.contains_iff_mem.mp hmem
    · exact hn

private lemma listMexAux_notMem_or_eq (xs : List ℕ) (n fuel : ℕ) :
    listMexAux xs n fuel ∉ xs ∨ listMexAux xs n fuel = n + fuel := by
  induction fuel generalizing n with
  | zero => exact .inr (Nat.add_zero n).symm
  | succ fuel ih =>
    rw [listMexAux]
    split_ifs with hmem
    · rcases ih (n + 1) with hnot | heq
      · exact .inl hnot
      · exact .inr (by omega)
    · exact .inl fun h ↦ hmem (List.contains_iff_mem.mpr h)

private def listMex (xs : List ℕ) : ℕ := listMexAux xs 0 (xs.length + 1)

private lemma listMex_eq_mex (xs : List ℕ) : listMex xs = xs.toFinset.mex := by
  symm
  refine Finset.mex_eq_iff.mpr ⟨?_, ?_⟩
  · rw [List.mem_toFinset]
    rcases listMexAux_notMem_or_eq xs 0 (xs.length + 1) with hnot | heq
    · exact hnot
    · have hlt : ∀ b < xs.length + 1, b ∈ xs := by
        have := lt_listMexAux xs 0 (xs.length + 1) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
        change ∀ b < listMexAux xs 0 (xs.length + 1), b ∈ xs at this
        rw [heq, Nat.zero_add] at this
        exact this
      have hsub : Finset.range (xs.length + 1) ⊆ xs.toFinset := by
        intro b hb
        rw [Finset.mem_range] at hb
        exact List.mem_toFinset.mpr (hlt b hb)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      have hle := List.toFinset_card_le xs
      omega
  · intro b hb
    rw [List.mem_toFinset]
    exact lt_listMexAux xs 0 (xs.length + 1) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) b hb

private def saliquantStepList (n : ℕ) (prev : List ℕ) : List ℕ :=
  ((List.range' 1 n).zip prev).filterMap fun (k, v) ↦ if ¬ k ∣ n then some v else none

private def saliquantTable : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := saliquantTable n
    listMex (saliquantStepList n prev) :: prev

private lemma list_range_reverse_eq (n : ℕ) :
    (List.range n).reverse = (List.range' 1 n).map (n - ·) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, ih,
      List.range'_succ]
    simp only [List.map_cons]
    congr 1
    rw [show List.range' (1 + 1) n = (List.range' 1 n).map (· + 1) by
      rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
      congr 1
      ext x
      simp only [Function.comp_apply]
      omega]
    rw [List.map_map]
    congr 1
    ext x
    simp only [Function.comp_apply]
    omega

private lemma zip_map_right {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x ↦ (x, f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

private lemma saliquantTable_eq (n : ℕ) :
    saliquantTable n = (List.range n).reverse.map saliquantSG := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [saliquantTable, ih, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]
    congr 1
    rw [listMex_eq_mex]
    refine Finset.mex_eq_iff.mpr ⟨?_, ?_⟩
    · simp only [List.mem_toFinset, saliquantStepList, list_range_reverse_eq, List.map_map,
        zip_map_right, List.mem_filterMap, List.mem_map, List.mem_range', not_exists, not_and]
      rintro x ⟨k, hk, rfl⟩ hite
      obtain ⟨i, hi, rfl⟩ := hk
      simp only [Function.comp_apply] at hite
      split_ifs at hite with hdvd
      simp only [Option.some.injEq] at hite
      have hadj : saliquantNatDigraph.Adj n (n - (1 + 1 * i)) :=
        (saliquantNatDigraph_adj_sub_iff (by omega) (by omega)).mpr hdvd
      exact saliquantSG_ne_of_adj hadj hite
    · intro b hb
      obtain ⟨x, hadj, rfl⟩ := exists_adj_saliquantSG_eq hb
      obtain ⟨k, hk1, hkn, hdvd, hadd⟩ := saliquantNatDigraph_adj_iff_nondivisor.mp hadj
      have hx : x = n - k := by omega
      simp only [List.mem_toFinset, saliquantStepList, list_range_reverse_eq, List.map_map,
        zip_map_right, List.mem_filterMap, List.mem_map, List.mem_range']
      refine ⟨(k, saliquantSG (n - k)), ⟨k, ⟨k - 1, by omega, by omega⟩, rfl⟩, ?_⟩
      rw [ite_eq_left hdvd, hx]

private lemma saliquantTable_reverse_eq (N : ℕ) :
    (saliquantTable N).reverse = (List.range N).map saliquantSG := by
  rw [saliquantTable_eq, ← List.map_reverse, List.reverse_reverse]

/-- Exact values of `saliquantSG n` for `0 ≤ n ≤ 42`. -/
theorem saliquantSG_table_42 :
    (List.range 43).map saliquantSG =
      [0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10, 12, 12,
        13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] := by
  rw [← saliquantTable_reverse_eq]
  decide

/-- Lookup helper extracting `saliquantSG n = v` from `saliquantSG_table_42` for `n < 43`. -/
theorem saliquantSG_eq_of_table_42 {n v : ℕ} (hn : n < 43)
    (h : ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10,
      12, 12, 13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] :
        List ℕ)[n]? = some v) :
    saliquantSG n = v := by
  rw [← saliquantSG_table_42, List.getElem?_map, List.getElem?_range hn] at h
  simpa using h

/-- `saliquantSG 4 = 1`. -/
theorem saliquantSG_4 : saliquantSG 4 = 1 :=
  saliquantSG_eq_of_table_42 (by decide) rfl

/-- `saliquantSG 6 = 1`. -/
theorem saliquantSG_6 : saliquantSG 6 = 1 :=
  saliquantSG_eq_of_table_42 (by decide) rfl

/-- `saliquantSG 14 = 6`. -/
theorem saliquantSG_14 : saliquantSG 14 = 6 :=
  saliquantSG_eq_of_table_42 (by decide) rfl

/-- `saliquantSG 30 = 13`. -/
theorem saliquantSG_30 : saliquantSG 30 = 13 :=
  saliquantSG_eq_of_table_42 (by decide) rfl

/-- `saliquantSG 42 = 17`. -/
theorem saliquantSG_42 : saliquantSG 42 = 17 :=
  saliquantSG_eq_of_table_42 (by decide) rfl

private lemma nontotientClass_step {n : ℕ} (t : ℕ) {k : ℕ} (hn : 1 < n) (ht : n.totient = t)
    (hk : nontotientClass (n - t) = k) : nontotientClass n = k + 1 := by
  rw [nontotientClass_eq_succ hn, nontotientStep_def, ht, hk]

/-- `nontotientClass 3 = 1`. -/
theorem nontotientClass_3 : nontotientClass 3 = 1 :=
  nontotientClass_step 2 (by decide) (by decide) (by simp)

/-- `nontotientClass 4 = 2`. -/
theorem nontotientClass_4 : nontotientClass 4 = 2 :=
  nontotientClass_step 2 (by decide) (by decide) nontotientClass_two

/-- `nontotientClass 5 = 1`. -/
theorem nontotientClass_5 : nontotientClass 5 = 1 :=
  nontotientClass_step 4 (by decide) (by decide) (by simp)

/-- `nontotientClass 6 = 3`. -/
theorem nontotientClass_6 : nontotientClass 6 = 3 :=
  nontotientClass_step 2 (by decide) (by decide) nontotientClass_4

/-- `nontotientClass 7 = 1`. -/
theorem nontotientClass_7 : nontotientClass 7 = 1 :=
  nontotientClass_step 6 (by decide) (by decide) (by simp)

/-- `nontotientClass 8 = 3`. -/
theorem nontotientClass_8 : nontotientClass 8 = 3 :=
  nontotientClass_step 4 (by decide) (by decide) nontotientClass_4

/-- `nontotientClass 9 = 2`. -/
theorem nontotientClass_9 : nontotientClass 9 = 2 :=
  nontotientClass_step 6 (by decide) (by decide) nontotientClass_3

/-- `nontotientClass 10 = 4`. -/
theorem nontotientClass_10 : nontotientClass 10 = 4 :=
  nontotientClass_step 4 (by decide) (by decide) nontotientClass_6

/-- `nontotientClass 11 = 1`. -/
theorem nontotientClass_11 : nontotientClass 11 = 1 :=
  nontotientClass_step 10 (by decide) (by decide) (by simp)

/-- `nontotientClass 12 = 4`. -/
theorem nontotientClass_12 : nontotientClass 12 = 4 :=
  nontotientClass_step 4 (by decide) (by decide) nontotientClass_8

/-- `nontotientClass 13 = 1`. -/
theorem nontotientClass_13 : nontotientClass 13 = 1 :=
  nontotientClass_step 12 (by decide) (by decide) (by simp)

/-- `nontotientClass 14 = 4`. -/
theorem nontotientClass_14 : nontotientClass 14 = 4 :=
  nontotientClass_step 6 (by decide) (by decide) nontotientClass_8

/-- `nontotientClass 15 = 2`. -/
theorem nontotientClass_15 : nontotientClass 15 = 2 :=
  nontotientClass_step 8 (by decide) (by decide) nontotientClass_7

/-- `nontotientClass 16 = 4`. -/
theorem nontotientClass_16 : nontotientClass 16 = 4 :=
  nontotientClass_step 8 (by decide) (by decide) nontotientClass_8

/-- `nontotientClass 17 = 1`. -/
theorem nontotientClass_17 : nontotientClass 17 = 1 :=
  nontotientClass_step 16 (by decide) (by decide) (by simp)

/-- `nontotientClass 18 = 5`. -/
theorem nontotientClass_18 : nontotientClass 18 = 5 :=
  nontotientClass_step 6 (by decide) (by decide) nontotientClass_12

/-- `nontotientClass 19 = 1`. -/
theorem nontotientClass_19 : nontotientClass 19 = 1 :=
  nontotientClass_step 18 (by decide) (by decide) (by simp)

/-- `nontotientClass 20 = 5`. -/
theorem nontotientClass_20 : nontotientClass 20 = 5 :=
  nontotientClass_step 8 (by decide) (by decide) nontotientClass_12

/-- Exact values of `nontotientClass n` for `1 ≤ n ≤ 20`. -/
theorem nontotientClass_table_20 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20].map nontotientClass =
      [0, 1, 1, 2, 1, 3, 1, 3, 2, 4, 1, 4, 1, 4, 2, 4, 1, 5, 1, 5] := by
  simp only [List.map_cons, List.map_nil, nontotientClass_one, nontotientClass_two,
    nontotientClass_3, nontotientClass_4, nontotientClass_5, nontotientClass_6,
    nontotientClass_7, nontotientClass_8, nontotientClass_9, nontotientClass_10,
    nontotientClass_11, nontotientClass_12, nontotientClass_13, nontotientClass_14,
    nontotientClass_15, nontotientClass_16, nontotientClass_17, nontotientClass_18,
    nontotientClass_19, nontotientClass_20]

/-- `nontotientClass 22 = 5` (intermediate step `30 - φ(30) = 22`). -/
theorem nontotientClass_22 : nontotientClass 22 = 5 :=
  nontotientClass_step 10 (by decide) (by decide) nontotientClass_12

/-- `nontotientClass 30 = 6`. -/
theorem nontotientClass_30 : nontotientClass 30 = 6 :=
  nontotientClass_step 8 (by decide) (by decide) nontotientClass_22

/-- `nontotientClass 32 = 5`. -/
theorem nontotientClass_32 : nontotientClass 32 = 5 :=
  nontotientClass_step 16 (by decide) (by decide) nontotientClass_16

end InitialValues

end Papers.arxiv_2309_01231
