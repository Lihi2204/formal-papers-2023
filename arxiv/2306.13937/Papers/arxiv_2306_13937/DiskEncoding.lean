module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Order.WithBot
public import Papers.arxiv_2306_13937.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disk-Based Encoding of Timed Transitive Closures and Paged I/O Model

Formalization of Section 3.2 (`ssec:disk-datastructure`) of Brito, Albertini, and Travençolo,
*"A Dynamic Data Structure for Representing Timed Transitive Closures on Disk"*
(`arXiv:2306.13937`), including:

* the linear array mapping functions $F_{\mathrm{out}}$ and $F_{\mathrm{in}}$ (`mapOut`,
  `mapIn`), their bijectivity onto $[1, n^2 \tau]$, adjacency-row contiguity, and sequential
  access order during the update loops;
* a concrete external-memory disk-page model (`pagesSpanned`, parameterized by page size `B`)
  tracking page accesses in `Cslib.Algorithms.Lean.TimeM ℕ`;
* the disk-based TTC data structure `DiskTTC` encoding both $M_{\mathrm{out}}$ and
  successor-augmented $M_{\mathrm{in}}$, together with the four low-level disk operations
  `read_cell`, `write_cell`, `read_adjacency`, and `write_adjacency`;
* the exact representation invariant `IsValidDiskTTC` coupling `DiskTTC` to temporal
  reachability `CanReach` and non-redundant expanded R-tuple sets.

## Main definitions

* `Papers.arxiv_2306_13937.mapOut`, `Papers.arxiv_2306_13937.mapIn`: linear index mappings
  $F_{\mathrm{out}}$ and $F_{\mathrm{in}}$ (`main.tex:356`).
* `Papers.arxiv_2306_13937.pagesSpanned`: exact number of `B`-sized disk pages spanned by
  a contiguous block of `len` cells starting at `startAddr`.
* `Papers.arxiv_2306_13937.DiskTTC`: the disk-resident TTC state `(M_out, M_in)` with
  first-successor entries in `M_in`.
* `Papers.arxiv_2306_13937.IsValidDiskTTC`: exact semantic invariant linking `DiskTTC`
  to a temporal graph `G`.

## Main results

* `mapOut_injective`, `mapIn_injective`, `mapOut_step_prev_time`, `mapIn_step_next_time`:
  bijectivity and sequential disk layout of $F_{\mathrm{out}}$ and $F_{\mathrm{in}}$.
* `pagesSpanned_one`, `pagesSpanned_le`, `pagesSpanned_le_real`: exact and linear-in-`len/B`
  disk-page bounds for cell and adjacency operations.
* `isValidDiskTTC_empty`, `IsValidDiskTTC.outArr_mono`, `IsValidDiskTTC.inTime_mono`,
  `IsValidDiskTTC.outArr_eq_add_latency_iff`: fundamental TTC invariants.
-/

public section

namespace Papers.arxiv_2306_13937

open Cslib.Algorithms.Lean

/-! ### Linear Array Mapping Functions $F_{\mathrm{out}}$ and $F_{\mathrm{in}}$ -/

/-- One-dimensional disk-array mapping $F_{\mathrm{out}}(u, t^-, v) =
n (u \tau + \tau - (t^- + 1)) + v + 1$ (`main.tex:356`) for 0-based vertex indices
`u, v : Fin n` and 0-based departure timestamp index `t : Fin τ`, mapping onto
`[1, n² · τ]`. -/
@[expose] def mapOut (n τ : ℕ) (u : Fin n) (t : Fin τ) (v : Fin n) : ℕ :=
  n * (u.1 * τ + (τ - (t.1 + 1))) + v.1 + 1

/-- One-dimensional disk-array mapping $F_{\mathrm{in}}(v, t^+, u) =
n (v \tau + t^+ - \delta) + u + 1$ (`main.tex:356`) for 0-based vertex indices
`v, u : Fin n` and shifted arrival timestamp `tPlus` in `[δ, τ - 1 + δ]`, mapping onto
`[1, n² · τ]`. -/
@[expose] def mapIn (n τ δ : ℕ) (v : Fin n) (tPlus : ℕ) (u : Fin n) : ℕ :=
  n * (v.1 * τ + (tPlus - δ)) + u.1 + 1

/-- Range bounds for `mapOut`: every valid triple maps into `[1, n · τ · n]`. -/
theorem mapOut_bounds {n τ : ℕ} (u : Fin n) (t : Fin τ) (v : Fin n) :
    1 ≤ mapOut n τ u t v ∧ mapOut n τ u t v ≤ n * τ * n := by
  refine ⟨by unfold mapOut; omega, ?_⟩
  unfold mapOut
  have h1 : u.1 * τ + (τ - (t.1 + 1)) + 1 ≤ n * τ := by
    have hu : u.1 + 1 ≤ n := u.2
    have hmul : (u.1 + 1) * τ ≤ n * τ := Nat.mul_le_mul_right τ hu
    have ht : τ - (t.1 + 1) + 1 ≤ τ := by omega
    nlinarith
  have h2 : n * (u.1 * τ + (τ - (t.1 + 1))) + n ≤ n * (n * τ) := by
    have := Nat.mul_le_mul_left n h1
    linarith [show n * (u.1 * τ + (τ - (t.1 + 1)) + 1) =
      n * (u.1 * τ + (τ - (t.1 + 1))) + n by ring]
  have hv : v.1 + 1 ≤ n := v.2
  linarith [show n * (n * τ) = n * τ * n by ring]

/-- Range bounds for `mapIn`: for `δ ≤ tPlus < τ + δ`, `mapIn` maps into `[1, n · τ · n]`. -/
theorem mapIn_bounds {n τ δ : ℕ} (v : Fin n) {tPlus : ℕ} (ht₁ : δ ≤ tPlus)
    (ht₂ : tPlus < τ + δ) (u : Fin n) :
    1 ≤ mapIn n τ δ v tPlus u ∧ mapIn n τ δ v tPlus u ≤ n * τ * n := by
  refine ⟨by unfold mapIn; omega, ?_⟩
  unfold mapIn
  have h1 : v.1 * τ + (tPlus - δ) + 1 ≤ n * τ := by
    have hv : v.1 + 1 ≤ n := v.2
    have hmul : (v.1 + 1) * τ ≤ n * τ := Nat.mul_le_mul_right τ hv
    have ht : tPlus - δ + 1 ≤ τ := by omega
    nlinarith
  have h2 : n * (v.1 * τ + (tPlus - δ)) + n ≤ n * (n * τ) := by
    have := Nat.mul_le_mul_left n h1
    linarith [show n * (v.1 * τ + (tPlus - δ) + 1) =
      n * (v.1 * τ + (tPlus - δ)) + n by ring]
  have hu : u.1 + 1 ≤ n := u.2
  linarith [show n * (n * τ) = n * τ * n by ring]

/-- `mapOut` is injective on `Fin n × Fin τ × Fin n`. -/
theorem mapOut_injective (n τ : ℕ) :
    Function.Injective (fun p : Fin n × Fin τ × Fin n ↦ mapOut n τ p.1 p.2.1 p.2.2) := by
  rintro ⟨u₁, t₁, v₁⟩ ⟨u₂, t₂, v₂⟩ h
  simp only [mapOut] at h
  have hsub : n * (u₁.1 * τ + (τ - (t₁.1 + 1))) + v₁.1 =
      n * (u₂.1 * τ + (τ - (t₂.1 + 1))) + v₂.1 := by omega
  have hv_eq : v₁.1 = v₂.1 := by
    have h1 := congrArg (· % n) hsub
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt v₁.2, Nat.mod_eq_of_lt v₂.2] at h1
    exact h1
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u₁)
  have hq : u₁.1 * τ + (τ - (t₁.1 + 1)) = u₂.1 * τ + (τ - (t₂.1 + 1)) := by
    have h1 : n * (u₁.1 * τ + (τ - (t₁.1 + 1))) = n * (u₂.1 * τ + (τ - (t₂.1 + 1))) := by omega
    exact Nat.eq_of_mul_eq_mul_left hn h1
  have ht_sub₁ : τ - (t₁.1 + 1) < τ := by omega
  have ht_sub₂ : τ - (t₂.1 + 1) < τ := by omega
  have hτ : 0 < τ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 t₁)
  have ht_eq : τ - (t₁.1 + 1) = τ - (t₂.1 + 1) := by
    have h1 := congrArg (· % τ) hq
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
      Nat.add_comm (u₂.1 * τ), Nat.mul_comm u₂.1, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ht_sub₁, Nat.mod_eq_of_lt ht_sub₂] at h1
    exact h1
  have hu_eq : u₁.1 = u₂.1 := by
    have h1 : u₁.1 * τ = u₂.1 * τ := by omega
    exact Nat.eq_of_mul_eq_mul_right hτ h1
  have ht_val : t₁.1 = t₂.1 := by omega
  exact Prod.ext (Fin.ext hu_eq) (Prod.ext (Fin.ext ht_val) (Fin.ext hv_eq))

/-- `mapIn` is injective on `Fin n × Fin τ × Fin n` with arrival timestamp `tPlus = δ + i`. -/
theorem mapIn_injective (n τ δ : ℕ) :
    Function.Injective (fun p : Fin n × Fin τ × Fin n ↦ mapIn n τ δ p.1 (δ + p.2.1.1) p.2.2) := by
  rintro ⟨v₁, i₁, u₁⟩ ⟨v₂, i₂, u₂⟩ h
  simp only [mapIn, Nat.add_sub_cancel_left] at h
  have hsub : n * (v₁.1 * τ + i₁.1) + u₁.1 = n * (v₂.1 * τ + i₂.1) + u₂.1 := by omega
  have hu_eq : u₁.1 = u₂.1 := by
    have h1 := congrArg (· % n) hsub
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt u₁.2, Nat.mod_eq_of_lt u₂.2] at h1
    exact h1
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 v₁)
  have hq : v₁.1 * τ + i₁.1 = v₂.1 * τ + i₂.1 := by
    have h1 : n * (v₁.1 * τ + i₁.1) = n * (v₂.1 * τ + i₂.1) := by omega
    exact Nat.eq_of_mul_eq_mul_left hn h1
  have hτ : 0 < τ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i₁)
  have hi_eq : i₁.1 = i₂.1 := by
    have h1 := congrArg (· % τ) hq
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
      Nat.add_comm (v₂.1 * τ), Nat.mul_comm v₂.1, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at h1
    exact h1
  have hv_eq : v₁.1 = v₂.1 := by
    have h1 : v₁.1 * τ = v₂.1 * τ := by omega
    exact Nat.eq_of_mul_eq_mul_right hτ h1
  exact Prod.ext (Fin.ext hv_eq) (Prod.ext (Fin.ext hi_eq) (Fin.ext hu_eq))

/-- `mapOut` places every adjacency row `(u, t, ·)` contiguously on disk. -/
theorem mapOut_row_contiguous {n τ : ℕ} (hn : 0 < n) (u : Fin n) (t : Fin τ) (v : Fin n) :
    mapOut n τ u t v = mapOut n τ u t ⟨0, hn⟩ + v.1 := by
  simp only [mapOut]
  omega

/-- `mapIn` places every adjacency row `(v, tPlus, ·)` contiguously on disk. -/
theorem mapIn_row_contiguous {n τ δ : ℕ} (hn : 0 < n) (v : Fin n) (tPlus : ℕ) (u : Fin n) :
    mapIn n τ δ v tPlus u = mapIn n τ δ v tPlus ⟨0, hn⟩ + u.1 := by
  simp only [mapIn]
  omega

/-- Decreasing the departure timestamp by `1` advances `mapOut` forward sequentially by
exactly one row of `n` cells (`main.tex:357, 505`). -/
theorem mapOut_step_prev_time {n τ : ℕ} (u : Fin n) (t : Fin τ) (ht : 1 ≤ t.1) (v : Fin n) :
    mapOut n τ u ⟨t.1 - 1, by omega⟩ v = mapOut n τ u t v + n := by
  simp only [mapOut]
  have hsub : τ - (t.1 - 1 + 1) = τ - (t.1 + 1) + 1 := by omega
  rw [hsub]
  ring

/-- Increasing the arrival timestamp by `1` advances `mapIn` forward sequentially by
exactly one row of `n` cells (`main.tex:358, 506`). -/
theorem mapIn_step_next_time {n τ δ : ℕ} (v : Fin n) {tPlus : ℕ} (ht : δ ≤ tPlus) (u : Fin n) :
    mapIn n τ δ v (tPlus + 1) u = mapIn n τ δ v tPlus u + n := by
  simp only [mapIn]
  have hsub : tPlus + 1 - δ = (tPlus - δ) + 1 := by omega
  rw [hsub]
  ring

/-- Zero-based starting cell address of row `(u, t)` in `M_out` (for 1-based `t ∈ [1, τ]`). -/
@[expose] def rowStartOut (n τ : ℕ) (u : Fin n) (t : ℕ) : ℕ :=
  n * (u.1 * τ + (τ - t))

/-- Zero-based starting cell address of row `(v, tPlus)` in `M_in` (for 1-based arrival
`tPlus ∈ [1 + δ, τ + δ]`). -/
@[expose] def rowStartIn (n τ δ : ℕ) (v : Fin n) (tPlus : ℕ) : ℕ :=
  n * (v.1 * τ + (tPlus - (1 + δ)))

/-! ### Paged Disk Access Cost Model -/

/-- Exact number of disk pages of size `B` intersected by a contiguous block of `len` array
cells beginning at 0-based address `startAddr`. -/
@[expose] def pagesSpanned (startAddr len B : ℕ) : ℕ :=
  if len = 0 then 0 else (startAddr + len - 1) / B - startAddr / B + 1

/-- Reading zero cells accesses zero pages. -/
@[simp]
theorem pagesSpanned_zero (startAddr B : ℕ) : pagesSpanned startAddr 0 B = 0 := rfl

/-- Reading or writing a single cell accesses exactly `1` disk page (for any `B`). -/
@[simp]
theorem pagesSpanned_one (startAddr B : ℕ) : pagesSpanned startAddr 1 B = 1 := by
  simp [pagesSpanned]

/-- Any contiguous block of `len` cells spans at most `len / B + 2` disk pages when `1 ≤ B`. -/
theorem pagesSpanned_le (startAddr len B : ℕ) (hB : 1 ≤ B) :
    pagesSpanned startAddr len B ≤ len / B + 2 := by
  unfold pagesSpanned
  split_ifs with h0
  · exact Nat.zero_le _
  · have hmod : startAddr + (len - 1) =
        B * (startAddr / B + (len - 1) / B) + (startAddr % B + (len - 1) % B) := by
      have h1 := Nat.div_add_mod startAddr B
      have h2 := Nat.div_add_mod (len - 1) B
      linarith
    have hrem : startAddr % B + (len - 1) % B < 2 * B := by
      have h1 : startAddr % B < B := Nat.mod_lt startAddr hB
      have h2 : (len - 1) % B < B := Nat.mod_lt (len - 1) hB
      omega
    have hdiv : (startAddr + (len - 1)) / B ≤ startAddr / B + (len - 1) / B + 1 := by
      have hlt : startAddr + (len - 1) < (startAddr / B + (len - 1) / B + 2) * B := by
        linarith
      have hlt' : (startAddr + (len - 1)) / B < startAddr / B + (len - 1) / B + 2 :=
        (Nat.div_lt_iff_lt_mul hB).mpr hlt
      omega
    have hsub : startAddr + len - 1 = startAddr + (len - 1) := by omega
    have hmono : (len - 1) / B ≤ len / B := Nat.div_le_div_right (Nat.sub_le len 1)
    rw [hsub]
    have hsub_le : (startAddr + (len - 1)) / B - startAddr / B ≤ len / B + 1 :=
      Nat.sub_le_of_le_add (by linarith)
    linarith

/-- When `1 ≤ B ≤ len`, a contiguous block of `len` cells spans at most `3 * (len / B)` pages. -/
theorem pagesSpanned_le_real (startAddr len B : ℕ) (hB : 1 ≤ B) (hBle : B ≤ len) :
    (pagesSpanned startAddr len B : ℝ) ≤ 3 * (len : ℝ) / (B : ℝ) := by
  have h1 : (pagesSpanned startAddr len B : ℝ) ≤ ((len / B + 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (pagesSpanned_le startAddr len B hB)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdiv_le : ((len / B : ℕ) : ℝ) ≤ (len : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hBpos]
    exact_mod_cast Nat.div_mul_le_self len B
  have h1le : (1 : ℝ) ≤ (len : ℝ) / (B : ℝ) := by
    rw [one_le_div hBpos]
    exact_mod_cast hBle
  push_cast at h1
  rw [mul_div_assoc]
  linarith

/-! ### Disk-Based Timed Transitive Closure Data Structure (`DiskTTC`) -/

/-- The disk-based timed transitive closure data structure (Section 3.2, `main.tex:347-374`,
augmented with first-successor vertices in `M_in` per Section 4.3, `main.tex:520-523`).

* `outArr u t v` stores $M_{\mathrm{out}}[u, t, v] \in \mathbb{N} \cup \{\infty\}$, the
  earliest arrival time at `v` of a journey from `u` departing at $\ge t$.
* `inTime v t⁺ u` stores $M_{\mathrm{in}}[v, t^+, u].t \in \{-\infty\} \cup \mathbb{N}$, the
  latest departure time from `u` of a journey arriving at `v` at $\le t^+$.
* `inSucc v t⁺ u` stores $M_{\mathrm{in}}[v, t^+, u].\mathrm{succ}$, the first successor
  vertex of a witness journey from `u` to `v` departing at `inTime v t⁺ u` and arriving
  at $\le t^+$. -/
@[ext]
structure DiskTTC (n τ δ : ℕ) where
  /-- Outgoing earliest-arrival array $M_{\mathrm{out}}$. -/
  outArr : Fin n → ℕ → Fin n → WithTop ℕ
  /-- Incoming latest-departure array $M_{\mathrm{in}}.\mathrm{t}$. -/
  inTime : Fin n → ℕ → Fin n → WithBot ℕ
  /-- First-successor pointer array $M_{\mathrm{in}}.\mathrm{succ}$ for journey
  reconstruction (Algorithm 2). -/
  inSucc : Fin n → ℕ → Fin n → Option (Fin n)

namespace DiskTTC

/-- Initial empty disk-based TTC (`main.tex:352-353`): $M_{\mathrm{out}}$ is initialized
to $+\infty$ and $M_{\mathrm{in}}$ to $-\infty$ (with `none` successors). -/
@[expose] def empty (n τ δ : ℕ) : DiskTTC n τ δ where
  outArr := fun _ _ _ ↦ ⊤
  inTime := fun _ _ _ ↦ ⊥
  inSucc := fun _ _ _ ↦ none

/-! #### Low-Level Disk Primitives (`main.tex:366-374`) -/

/-- Low-level operation (1) on $M_{\mathrm{out}}$: `read_cell(M_out, u, t, v)` accesses
`1` disk page and returns `D.outArr u t v`. -/
@[expose] def readCellOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (v : Fin n) : TimeM ℕ (WithTop ℕ) :=
  ⟨D.outArr u t v, pagesSpanned (rowStartOut n τ u t + v.1) 1 B⟩

/-- Low-level operation (2) on $M_{\mathrm{out}}$: `write_cell(M_out, u, t, v, val)` accesses
`1` disk page and updates `D.outArr u t v`. -/
@[expose] def writeCellOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (v : Fin n) (val : WithTop ℕ) : TimeM ℕ (DiskTTC n τ δ) :=
  ⟨{ D with
      outArr := fun u' t' v' ↦
        if u' = u ∧ t' = t ∧ v' = v then val else D.outArr u' t' v' },
   pagesSpanned (rowStartOut n τ u t + v.1) 1 B⟩

/-- Low-level operation (3) on $M_{\mathrm{out}}$: `read_adjacency(M_out, u, t)` reads the
contiguous row of length `n` starting at `rowStartOut n τ u t`. -/
@[expose] def readAdjOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) : TimeM ℕ (Fin n → WithTop ℕ) :=
  ⟨D.outArr u t, pagesSpanned (rowStartOut n τ u t) n B⟩

/-- Low-level operation (4) on $M_{\mathrm{out}}$: `write_adjacency(M_out, u, t, row)` writes
the contiguous row of length `n` starting at `rowStartOut n τ u t`. -/
@[expose] def writeAdjOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (row : Fin n → WithTop ℕ) : TimeM ℕ (DiskTTC n τ δ) :=
  ⟨{ D with
      outArr := fun u' t' ↦ if u' = u ∧ t' = t then row else D.outArr u' t' },
   pagesSpanned (rowStartOut n τ u t) n B⟩

/-- Low-level operation (3) on $M_{\mathrm{in}}$: `read_adjacency(M_in, v, tPlus)` reads the
contiguous row of length `n` starting at `rowStartIn n τ δ v tPlus`. -/
@[expose] def readAdjIn {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) : TimeM ℕ (Fin n → WithBot ℕ × Option (Fin n)) :=
  ⟨fun u ↦ (D.inTime v tPlus u, D.inSucc v tPlus u),
   pagesSpanned (rowStartIn n τ δ v tPlus) n B⟩

/-- Low-level operation (4) on $M_{\mathrm{in}}$: `write_adjacency(M_in, v, tPlus, row)`
writes the contiguous row of length `n` starting at `rowStartIn n τ δ v tPlus`. -/
@[expose] def writeAdjIn {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) (row : Fin n → WithBot ℕ × Option (Fin n)) :
    TimeM ℕ (DiskTTC n τ δ) :=
  ⟨{ D with
      inTime := fun v' t' u' ↦ if v' = v ∧ t' = tPlus then (row u').1 else D.inTime v' t' u',
      inSucc := fun v' t' u' ↦ if v' = v ∧ t' = tPlus then (row u').2 else D.inSucc v' t' u' },
   pagesSpanned (rowStartIn n τ δ v tPlus) n B⟩

/-- `readCellOut` accesses exactly `1` disk page (`main.tex:374`). -/
@[simp]
theorem time_readCellOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (v : Fin n) :
    (readCellOut B D u t v).time = 1 := by
  cases D
  exact pagesSpanned_one _ B

/-- `writeCellOut` accesses exactly `1` disk page (`main.tex:374`). -/
@[simp]
theorem time_writeCellOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (v : Fin n) (val : WithTop ℕ) :
    (writeCellOut B D u t v val).time = 1 := by
  cases D
  exact pagesSpanned_one _ B

/-- `readAdjOut` accesses at most `n / B + 2` disk pages when `1 ≤ B` (`main.tex:374`). -/
theorem time_readAdjOut_le {n τ δ : ℕ} {B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) :
    (readAdjOut B D u t).time ≤ n / B + 2 := by
  cases D
  exact pagesSpanned_le _ n B hB

/-- `writeAdjOut` accesses at most `n / B + 2` disk pages when `1 ≤ B` (`main.tex:374`). -/
theorem time_writeAdjOut_le {n τ δ : ℕ} {B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (row : Fin n → WithTop ℕ) :
    (writeAdjOut B D u t row).time ≤ n / B + 2 := by
  cases D
  exact pagesSpanned_le _ n B hB

/-- `readAdjIn` accesses at most `n / B + 2` disk pages when `1 ≤ B` (`main.tex:374`). -/
theorem time_readAdjIn_le {n τ δ : ℕ} {B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) :
    (readAdjIn B D v tPlus).time ≤ n / B + 2 := by
  cases D
  exact pagesSpanned_le _ n B hB

/-- `writeAdjIn` accesses at most `n / B + 2` disk pages when `1 ≤ B` (`main.tex:374`). -/
theorem time_writeAdjIn_le {n τ δ : ℕ} {B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) (row : Fin n → WithBot ℕ × Option (Fin n)) :
    (writeAdjIn B D v tPlus row).time ≤ n / B + 2 := by
  cases D
  exact pagesSpanned_le _ n B hB

/-- Return value of `readCellOut`. -/
@[simp]
theorem ret_readCellOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (v : Fin n) :
    (D.readCellOut B u t v).ret = D.outArr u t v := rfl

/-- Return value of `readAdjOut`. -/
@[simp]
theorem ret_readAdjOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) :
    (D.readAdjOut B u t).ret = D.outArr u t := rfl

/-- Return value of `readAdjIn`. -/
@[simp]
theorem ret_readAdjIn {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) :
    (D.readAdjIn B v tPlus).ret = fun u ↦ (D.inTime v tPlus u, D.inSucc v tPlus u) := rfl

/-- `outArr` projection after `writeAdjOut`. -/
@[simp]
theorem outArr_ret_writeAdjOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (row : Fin n → WithTop ℕ) (u' : Fin n) (t' : ℕ) (v' : Fin n) :
    (D.writeAdjOut B u t row).ret.outArr u' t' v' =
      if u' = u ∧ t' = t then row v' else D.outArr u' t' v' := by
  change (if u' = u ∧ t' = t then row else D.outArr u' t') v' = _
  split_ifs <;> rfl

/-- `inTime` projection after `writeAdjOut` (unchanged). -/
@[simp]
theorem inTime_ret_writeAdjOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (row : Fin n → WithTop ℕ) :
    (D.writeAdjOut B u t row).ret.inTime = D.inTime := rfl

/-- `inSucc` projection after `writeAdjOut` (unchanged). -/
@[simp]
theorem inSucc_ret_writeAdjOut {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u : Fin n) (t : ℕ) (row : Fin n → WithTop ℕ) :
    (D.writeAdjOut B u t row).ret.inSucc = D.inSucc := rfl

/-- `outArr` projection after `writeAdjIn` (unchanged). -/
@[simp]
theorem outArr_ret_writeAdjIn {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) (row : Fin n → WithBot ℕ × Option (Fin n)) :
    (D.writeAdjIn B v tPlus row).ret.outArr = D.outArr := rfl

/-- `inTime` projection after `writeAdjIn`. -/
@[simp]
theorem inTime_ret_writeAdjIn {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) (row : Fin n → WithBot ℕ × Option (Fin n))
    (v' : Fin n) (t' : ℕ) (u' : Fin n) :
    (D.writeAdjIn B v tPlus row).ret.inTime v' t' u' =
      if v' = v ∧ t' = tPlus then (row u').1 else D.inTime v' t' u' := rfl

/-- `inSucc` projection after `writeAdjIn`. -/
@[simp]
theorem inSucc_ret_writeAdjIn {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (v : Fin n) (tPlus : ℕ) (row : Fin n → WithBot ℕ × Option (Fin n))
    (v' : Fin n) (t' : ℕ) (u' : Fin n) :
    (D.writeAdjIn B v tPlus row).ret.inSucc v' t' u' =
      if v' = v ∧ t' = tPlus then (row u').2 else D.inSucc v' t' u' := rfl

end DiskTTC

/-! ### Exact Semantic Representation Invariant (`IsValidDiskTTC`) -/

/-- Exact TTC representation invariant coupling a disk-based state `D` to a temporal graph `G`:
* `out_spec`: `D.outArr u t₁ v` is the exact earliest arrival time from `u` to `v` departing
  at `≥ t₁` (so `D.outArr u t₁ v ≤ t₂ ↔ CanReach G u v t₁ t₂`);
* `in_spec`: `D.inTime v t₂ u` is the exact latest departure time from `u` to `v` arriving
  at `≤ t₂` (so `t₁ ≤ D.inTime v t₂ u ↔ CanReach G u v t₁ t₂`);
* `succ_spec`: whenever `D.inTime v t₂ u = some t₁`, `D.inSucc v t₂ u = some w` witnesses
  the first successor `w` of a valid journey from `u` to `v` departing at `t₁` and arriving
  at `≤ t₂`. -/
structure IsValidDiskTTC {n : ℕ} (G : TemporalGraph (Fin n))
    (D : DiskTTC n G.lifetime G.latency) : Prop where
  /-- Exact earliest-arrival specification for $M_{\mathrm{out}}$ at departure times `t₁ ≥ 1`. -/
  out_spec : ∀ (u v : Fin n) {t₁ : ℕ}, 1 ≤ t₁ → ∀ (t₂ : ℕ),
    D.outArr u t₁ v ≤ (t₂ : WithTop ℕ) ↔ CanReach G u v t₁ t₂
  /-- Exact latest-departure specification for $M_{\mathrm{in}}$ at arrival times
  `t₂ ≤ G.lifetime + G.latency`. -/
  in_spec : ∀ (v : Fin n) {t₂ : ℕ}, t₂ ≤ G.lifetime + G.latency → ∀ (u : Fin n) (t₁ : ℕ),
    (t₁ : WithBot ℕ) ≤ D.inTime v t₂ u ↔ CanReach G u v t₁ t₂
  /-- Constructive first-successor invariant for $M_{\mathrm{in}}$ (Section 4.3). -/
  succ_spec : ∀ (v : Fin n) {t₂ : ℕ}, t₂ ≤ G.lifetime + G.latency → ∀ (u : Fin n) (t₁ : ℕ),
    D.inTime v t₂ u = (t₁ : WithBot ℕ) →
    ∃ w : Fin n, D.inSucc v t₂ u = some w ∧
      ∃ J, IsJourney G u v J ∧ journeyDeparture J = t₁ ∧
        journeyArrival G.latency J ≤ t₂ ∧ J.head?.map Contact.dst = some w

/-- The empty disk-based TTC faithfully represents the empty temporal graph. -/
theorem isValidDiskTTC_empty (n τ δ : ℕ) :
    IsValidDiskTTC (TemporalGraph.empty (V := Fin n) τ δ) (DiskTTC.empty n τ δ) where
  out_spec := fun u v _ _ t₂ ↦ by simp [DiskTTC.empty]
  in_spec := fun v _ _ u t₁ ↦ by simp [DiskTTC.empty]
  succ_spec := fun v _ _ u t₁ h ↦ by simp [DiskTTC.empty] at h

namespace IsValidDiskTTC

variable {n : ℕ} {G : TemporalGraph (Fin n)} {D : DiskTTC n G.lifetime G.latency}

/-- Monotonicity of $M_{\mathrm{out}}$ in departure time (`main.tex:349`): departing earlier
gives an arrival time no later than departing later. -/
theorem outArr_mono (hD : IsValidDiskTTC G D) (u v : Fin n) {t₁ t₁' : ℕ}
    (h1 : 1 ≤ t₁) (ht : t₁ ≤ t₁') :
    D.outArr u t₁ v ≤ D.outArr u t₁' v := by
  cases h : D.outArr u t₁' v with
  | top => exact le_top
  | coe t₂ =>
    have hreach : CanReach G u v t₁' t₂ :=
      (hD.out_spec u v (le_trans h1 ht) t₂).mp (h ▸ le_rfl)
    exact (hD.out_spec u v h1 t₂).mpr (hreach.mono_interval ht le_rfl)

/-- Monotonicity of $M_{\mathrm{in}}$ in arrival time (`main.tex:351`): arriving later
allows a departure time no earlier than arriving earlier. -/
theorem inTime_mono (hD : IsValidDiskTTC G D) (v u : Fin n) {t₂ t₂' : ℕ}
    (ht : t₂ ≤ t₂') (ht₂' : t₂' ≤ G.lifetime + G.latency) :
    D.inTime v t₂ u ≤ D.inTime v t₂' u := by
  cases h : D.inTime v t₂ u with
  | bot => exact bot_le
  | coe t₁ =>
    have hreach : CanReach G u v t₁ t₂ :=
      (hD.in_spec v (le_trans ht ht₂') u t₁).mp (h ▸ le_rfl)
    exact (hD.in_spec v ht₂' u t₁).mpr (hreach.mono_interval le_rfl ht)

/-- No journey can depart after `G.lifetime`, so `D.outArr u t v = ⊤` for `t > G.lifetime`. -/
theorem outArr_eq_top_of_gt_lifetime (hD : IsValidDiskTTC G D) (u v : Fin n) {t : ℕ}
    (ht : G.lifetime < t) : D.outArr u t v = ⊤ := by
  cases h : D.outArr u t v with
  | top => rfl
  | coe t₂ =>
    rcases (hD.out_spec u v (t₁ := t) (by omega) t₂).mp (h ▸ le_rfl) with ⟨J, hJ, hdep, _⟩
    have hle := hJ.departure_le_lifetime
    omega

/-- No journey can arrive before `1 + G.latency`, so `D.inTime v t₂ u = ⊥` when
`t₂ < 1 + G.latency`. -/
theorem inTime_eq_bot_of_lt (hD : IsValidDiskTTC G D) (v u : Fin n) {t₂ : ℕ}
    (ht : t₂ < 1 + G.latency) : D.inTime v t₂ u = ⊥ := by
  cases h : D.inTime v t₂ u with
  | bot => rfl
  | coe t₁ =>
    rcases (hD.in_spec v (t₂ := t₂) (by omega) u t₁).mp (h ▸ le_rfl) with ⟨J, hJ, _, harr⟩
    have h1 := hJ.one_add_latency_le_arrival
    omega

/-- Any finite arrival value in `D.outArr u t v` satisfies `t + G.latency ≤ t₂`. -/
theorem add_latency_le_of_outArr_eq (hD : IsValidDiskTTC G D) {u v : Fin n} {t t₂ : ℕ}
    (ht : 1 ≤ t) (h : D.outArr u t v = (t₂ : WithTop ℕ)) : t + G.latency ≤ t₂ := by
  rcases (hD.out_spec u v ht t₂).mp (h ▸ le_rfl) with ⟨J, hJ, hdep, harr⟩
  have h1 := hJ.departure_add_latency_le_arrival
  omega

/-- Any finite arrival value in `D.outArr u t v` satisfies `t₂ ≤ G.lifetime + G.latency`. -/
theorem le_lifetime_add_latency_of_outArr_eq (hD : IsValidDiskTTC G D) {u v : Fin n} {t t₂ : ℕ}
    (ht : 1 ≤ t) (h : D.outArr u t v = (t₂ : WithTop ℕ)) : t₂ ≤ G.lifetime + G.latency := by
  rcases (hD.out_spec u v ht t₂).mp (h ▸ le_rfl) with ⟨J, hJ, hdep, _⟩
  have hle : D.outArr u t v ≤ ((journeyArrival G.latency J : ℕ) : WithTop ℕ) :=
    (hD.out_spec u v ht (journeyArrival G.latency J)).mpr ⟨J, hJ, hdep, le_rfl⟩
  rw [h] at hle
  have h1 : t₂ ≤ journeyArrival G.latency J := WithTop.coe_le_coe.mp hle
  exact le_trans h1 hJ.arrival_le_lifetime_add_latency

/-- Any finite departure value in `D.inTime v t₂ u` lies in `[1, G.lifetime]` and satisfies
`t₁ + G.latency ≤ t₂`. -/
theorem inTime_bounds_of_eq (hD : IsValidDiskTTC G D) {v u : Fin n} {t₂ t₁ : ℕ}
    (ht₂ : t₂ ≤ G.lifetime + G.latency) (h : D.inTime v t₂ u = (t₁ : WithBot ℕ)) :
    1 ≤ t₁ ∧ t₁ ≤ G.lifetime ∧ t₁ + G.latency ≤ t₂ := by
  rcases (hD.in_spec v ht₂ u t₁).mp (h ▸ le_rfl) with ⟨J, hJ, hdep, harr⟩
  have hle : ((journeyDeparture J : ℕ) : WithBot ℕ) ≤ D.inTime v t₂ u :=
    (hD.in_spec v ht₂ u (journeyDeparture J)).mpr ⟨J, hJ, le_rfl, harr⟩
  rw [h] at hle
  have h1 : journeyDeparture J ≤ t₁ := WithBot.coe_le_coe.mp hle
  have h2 := hJ.one_le_departure
  have h3 := hJ.departure_le_lifetime
  have h4 := hJ.departure_add_latency_le_arrival
  omega

/-- Line-1 contact-presence test of Algorithm 1 (`main.tex:423`): when `1 ≤ G.latency` and
`1 ≤ t`, `D.outArr u t v = t + δ` holds iff `(u, v, t)` is already an active contact in `G`. -/
theorem outArr_eq_add_latency_iff (hD : IsValidDiskTTC G D) (hδ : 1 ≤ G.latency)
    (u v : Fin n) {t : ℕ} (ht : 1 ≤ t) :
    D.outArr u t v = ((t + G.latency : ℕ) : WithTop ℕ) ↔ G.HasContact ⟨u, v, t⟩ := by
  constructor
  · intro h
    rcases (hD.out_spec u v ht (t + G.latency)).mp (h ▸ le_rfl) with ⟨J, hJ, hdep, harr⟩
    cases hJ with
    | @single x y s hs =>
      simp only [journeyDeparture_cons] at hdep
      simp only [journeyArrival_singleton] at harr
      have hst : s = t := by omega
      exact hst ▸ hs
    | @cons x w y s J' hs hJ' hstep =>
      simp only [journeyDeparture_cons] at hdep
      rw [journeyArrival_cons_of_ne_nil G.latency _ hJ'.ne_nil] at harr
      have h1 := hJ'.departure_add_latency_le_arrival
      omega
  · intro hc
    apply le_antisymm
    · exact (hD.out_spec u v ht (t + G.latency)).mpr
        ⟨[⟨u, v, t⟩], IsJourney.single hc, le_rfl, le_rfl⟩
    · cases h : D.outArr u t v with
      | top => exact le_top
      | coe t₂ => exact WithTop.coe_le_coe.mpr (hD.add_latency_le_of_outArr_eq ht h)

/-- The set of R-tuples represented by finite entries of `D.outArr` over `t ∈ [1, τ]` is
sound, left non-redundant, covers every tuple in `leftExpandedSet (validRTuples G)`, and
equals the exact maximal left non-redundant core $\mathcal{R}^*_{\mathrm{left}}$. -/
theorem outArr_represents_leftNonRedundant (hD : IsValidDiskTTC G D) :
    let R : Set (RTuple (Fin n)) :=
      { r | 1 ≤ r.dep ∧ r.dep ≤ G.lifetime ∧ D.outArr r.src r.dep r.dst = (r.arr : WithTop ℕ) }
    let L : Set (RTuple (Fin n)) := leftExpandedSet (validRTuples G)
    R ⊆ L ∧ IsLeftNonRedundant R ∧
      (∀ r' ∈ L, ∃ r ∈ R, LeftIncluded r r') ∧
      R = { r ∈ L | ¬ IsLeftRedundant L r } := by
  intro R L
  have hsub : R ⊆ L := by
    rintro ⟨u, v, t₁, t₂⟩ ⟨h1, _, heq⟩
    rcases (hD.out_spec u v h1 t₂).mp (heq ▸ le_rfl) with ⟨J, hJ, hdep, harr⟩
    have harr_eq : journeyArrival G.latency J = t₂ := by
      apply le_antisymm harr
      have hle : D.outArr u t₁ v ≤ ((journeyArrival G.latency J : ℕ) : WithTop ℕ) :=
        (hD.out_spec u v h1 (journeyArrival G.latency J)).mpr ⟨J, hJ, hdep, le_rfl⟩
      rw [heq] at hle
      exact WithTop.coe_le_coe.mp hle
    rw [mem_leftExpandedSet_iff]
    exact ⟨⟨u, v, journeyDeparture J, t₂⟩, ⟨J, hJ, rfl, harr_eq⟩, rfl, rfl, h1, hdep, rfl⟩
  have hnr : IsLeftNonRedundant R := by
    intro r hr ⟨_, r', hr', hne, hsrc, hdst, hdep, _⟩
    have h1 := hr.2.2
    have h2 := hr'.2.2
    rw [hsrc, hdst, hdep, h1] at h2
    have harr : r'.arr = r.arr := WithTop.coe_injective h2.symm
    exact hne (RTuple.ext hsrc hdst hdep harr)
  have hcov : ∀ r' ∈ L, ∃ r ∈ R, LeftIncluded r r' := by
    intro r' hr'
    have hdep := dep_bounds_of_mem_leftExpandedSet hr'
    have hreach := canReach_of_mem_leftExpandedSet hr'
    have hle := (hD.out_spec r'.src r'.dst hdep.1 r'.arr).mpr hreach
    cases heq : D.outArr r'.src r'.dep r'.dst with
    | top =>
      rw [heq] at hle
      simp at hle
    | coe t₂ =>
      rw [heq] at hle
      have ht₂ : t₂ ≤ r'.arr := WithTop.coe_le_coe.mp hle
      exact ⟨⟨r'.src, r'.dst, r'.dep, t₂⟩, ⟨hdep.1, hdep.2, heq⟩, rfl, rfl, rfl, ht₂⟩
  refine ⟨hsub, hnr, hcov, ?_⟩
  ext r
  constructor
  · intro hr
    refine ⟨hsub hr, fun ⟨_, r', hr'L, hne, hsrc, hdst, hdep, harr⟩ ↦ ?_⟩
    have hreach := canReach_of_mem_leftExpandedSet hr'L
    rw [hsrc, hdst, hdep] at hreach
    have hle := (hD.out_spec r.src r.dst hr.1 r'.arr).mpr hreach
    rw [hr.2.2] at hle
    have harr_le : r.arr ≤ r'.arr := WithTop.coe_le_coe.mp hle
    have harr_eq : r'.arr = r.arr := le_antisymm harr harr_le
    exact hne (RTuple.ext hsrc hdst hdep harr_eq)
  · intro ⟨hrL, hnrL⟩
    rcases hcov r hrL with ⟨r', hr'R, hinc⟩
    by_cases heq : r' = r
    · exact heq ▸ hr'R
    · exact absurd ⟨hrL, r', hsub hr'R, heq, hinc⟩ hnrL

/-- The set of R-tuples represented by finite entries of `D.inTime` over `t⁺ ∈ [1 + δ, τ + δ]`
is sound, right non-redundant, covers every tuple in `rightExpandedSet τ δ (validRTuples G)`,
and equals the exact maximal right non-redundant core $\mathcal{R}^*_{\mathrm{right}}$. -/
theorem inTime_represents_rightNonRedundant (hD : IsValidDiskTTC G D) :
    let R : Set (RTuple (Fin n)) :=
      { r | 1 + G.latency ≤ r.arr ∧ r.arr ≤ G.lifetime + G.latency ∧
        D.inTime r.dst r.arr r.src = (r.dep : WithBot ℕ) }
    let Rexp : Set (RTuple (Fin n)) := rightExpandedSet G.lifetime G.latency (validRTuples G)
    R ⊆ Rexp ∧ IsRightNonRedundant R ∧
      (∀ r' ∈ Rexp, ∃ r ∈ R, RightIncluded r r') ∧
      R = { r ∈ Rexp | ¬ IsRightRedundant Rexp r } := by
  intro R Rexp
  have hsub : R ⊆ Rexp := by
    rintro ⟨u, v, t₁, t₂⟩ ⟨_, htop, heq⟩
    rcases (hD.in_spec v htop u t₁).mp (heq ▸ le_rfl) with ⟨J, hJ, hdep, harr⟩
    have hdep_eq : journeyDeparture J = t₁ := by
      apply le_antisymm _ hdep
      have hle : ((journeyDeparture J : ℕ) : WithBot ℕ) ≤ D.inTime v t₂ u :=
        (hD.in_spec v htop u (journeyDeparture J)).mpr ⟨J, hJ, le_rfl, harr⟩
      rw [heq] at hle
      exact WithBot.coe_le_coe.mp hle
    rw [mem_rightExpandedSet_iff]
    exact ⟨⟨u, v, t₁, journeyArrival G.latency J⟩, ⟨J, hJ, hdep_eq, rfl⟩, rfl, rfl, rfl, harr, htop⟩
  have hnr : IsRightNonRedundant R := by
    intro r hr ⟨_, r', hr', hne, hsrc, hdst, _, harr⟩
    have h1 := hr.2.2
    have h2 := hr'.2.2
    rw [hsrc, hdst, harr, h1] at h2
    have hdep : r'.dep = r.dep := WithBot.coe_injective h2.symm
    exact hne (RTuple.ext hsrc hdst hdep harr)
  have hcov : ∀ r' ∈ Rexp, ∃ r ∈ R, RightIncluded r r' := by
    intro r' hr'
    have harr := arr_bounds_of_mem_rightExpandedSet hr'
    have hreach := canReach_of_mem_rightExpandedSet hr'
    have hle := (hD.in_spec r'.dst harr.2 r'.src r'.dep).mpr hreach
    cases heq : D.inTime r'.dst r'.arr r'.src with
    | bot =>
      rw [heq] at hle
      simp at hle
    | coe t₁ =>
      rw [heq] at hle
      have ht₁ : r'.dep ≤ t₁ := WithBot.coe_le_coe.mp hle
      exact ⟨⟨r'.src, r'.dst, t₁, r'.arr⟩, ⟨harr.1, harr.2, heq⟩, rfl, rfl, ht₁, rfl⟩
  refine ⟨hsub, hnr, hcov, ?_⟩
  ext r
  constructor
  · intro hr
    refine ⟨hsub hr, fun ⟨_, r', hr'R, hne, hsrc, hdst, hdep, harr⟩ ↦ ?_⟩
    have hreach := canReach_of_mem_rightExpandedSet hr'R
    rw [hsrc, hdst, harr] at hreach
    have hle := (hD.in_spec r.dst hr.2.1 r.src r'.dep).mpr hreach
    rw [hr.2.2] at hle
    have hdep_le : r'.dep ≤ r.dep := WithBot.coe_le_coe.mp hle
    have hdep_eq : r'.dep = r.dep := le_antisymm hdep_le hdep
    exact hne (RTuple.ext hsrc hdst hdep_eq harr)
  · intro ⟨hrL, hnrL⟩
    rcases hcov r hrL with ⟨r', hr'R, hinc⟩
    by_cases heq : r' = r
    · exact heq ▸ hr'R
    · exact absurd ⟨hrL, r', hsub hr'R, heq, hinc⟩ hnrL

end IsValidDiskTTC

end Papers.arxiv_2306_13937
