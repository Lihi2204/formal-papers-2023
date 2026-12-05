/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_02799.Gallery
public import Papers.arxiv_2312_02799.SnarkLoop43
public import Papers.arxiv_2312_02799.SnarkReflector

import Mathlib.Tactic.FinCases

/-!
# Parametric Snark Loop (`p ≥ 43`) and Omniperiodicity of Conway's Game of Life

Formalizes the parametric four-Snark loop construction for all periods `p ≥ 44` together with
the base case `p = 43` from Section 2.5.2 of `omniperiodicity.tex`
(`arXiv:2312.02799v1`, lines 483–492), and combines it with the Gallery finite oscillators for
`1 ≤ p ≤ 42` to prove the main theorem `Dynamics.IsOmniperiodic Dynamics.conwayLife` (lines
115–117).

## Main declarations

* `Papers.arxiv_2312_02799.snarkLoopConfig`: four-Snark loop with `8` equally spaced gliders
  for period `p ≥ 44`.
* `Papers.arxiv_2312_02799.isFiniteOscillator_snarkLoop`: proof that `snarkLoopConfig p` is
  a finite oscillator of `Dynamics.conwayLife` of exact period `p` for every `p ≥ 44`.
* `Papers.arxiv_2312_02799.not_isStrictlyVolatile_snarkLoop`: proof that `snarkLoopConfig p`
  is not strictly volatile of period `p` for every `p ≥ 44`.
* `Papers.arxiv_2312_02799.exists_isFiniteOscillator_snarkLoop`: existence of a Snark-loop
  finite oscillator for every `p ≥ 43` (Theorem, lines 483–485).
* `Papers.arxiv_2312_02799.isOmniperiodic_conwayLife`: Conway's Game of Life is omniperiodic
  (Main Theorem, lines 115–117).

## Source correspondence

* Section 2.5.2, Theorem (lines 483–492): `exists_isFiniteOscillator_snarkLoop`,
  `isFiniteOscillator_snarkLoop`.
* Introduction, Main Theorem (lines 115–117): `isOmniperiodic_conwayLife`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02799

/-! ### Parametric loop dimensions and Euclidean symmetry helpers -/

/-- Horizontal spacing parameter `a = ⌊(p - 43) / 2⌋` for the period-`p` Snark loop (`p ≥ 44`). -/
def snarkA (p : ℕ) : ℕ := (p - 43) / 2

/-- Vertical spacing parameter `b = ⌈(p - 43) / 2⌉` for the period-`p` Snark loop (`p ≥ 44`). -/
def snarkB (p : ℕ) : ℕ := (p - 43) - snarkA p

/-- Local-to-global origin translation vector `v₁` for Snark `1`. -/
def snarkV1 (p : ℕ) : ℤ × ℤ := (21 + (snarkA p : ℤ), 9 - (snarkA p : ℤ))

/-- `180°`-inversion center `v₂` mapping pieces `0..3` to pieces `4..7`. -/
def snarkV2 (p : ℕ) : ℤ × ℤ :=
  (30 + (snarkA p : ℤ) - (snarkB p : ℤ), -12 - (snarkA p : ℤ) - (snarkB p : ℤ))

/-- Arrival generation `τ₁ = 13 + 3a - b` of glider `0` at Snark `1`. -/
def snarkTau1 (p : ℕ) : ℕ := 13 + 3 * snarkA p - snarkB p

/-- Parity stagger `δ = 2(b - a) ∈ {0, 2}` between Snark `1` and Snark `2`. -/
def snarkDelta (p : ℕ) : ℕ := 2 * (snarkB p - snarkA p)

/-- Arrival generation `τ₃ = p - 30` of glider `2` at Snark `3`. -/
def snarkTau3 (p : ℕ) : ℕ := p - 30

/-- Coordinate placement of Snark `1`: `90°` rotation followed by translation by `v`. -/
def snarkTransform (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  SymbolicDynamics.FullShift.shift (-v) (Dynamics.rot90Config x)

/-- `180°` point reflection of `x` across center `v` (`x (v.1 - c.1, v.2 - c.2)`). -/
def rot180Around (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  SymbolicDynamics.FullShift.shift (-v) (Dynamics.rot90Config^[2] x)

private lemma snarkParams_spec {p : ℕ} (hp : 44 ≤ p) :
    snarkA p + snarkB p = p - 43 ∧
      (snarkB p = snarkA p ∨ snarkB p = snarkA p + 1) ∧
      12 ≤ snarkTau1 p ∧
      snarkTau1 p + 30 = p - snarkDelta p ∧
      snarkTau1 p + snarkDelta p = p - 30 ∧
      14 ≤ snarkTau3 p ∧
      snarkTau3 p + 30 = p ∧
      (snarkDelta p = 0 ∨ snarkDelta p = 2) := by
  dsimp only [snarkA, snarkB, snarkTau1, snarkDelta, snarkTau3]
  omega

private lemma snarkTransform_apply (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    snarkTransform v x c = x (v.2 - c.2, c.1 - v.1) := by
  simp only [snarkTransform, SymbolicDynamics.FullShift.shift_apply, Dynamics.rot90Config_apply]
  refine congrArg x (Prod.ext ?_ ?_) <;> simp <;> omega

private lemma rot180Around_apply (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    rot180Around v x c = x (v.1 - c.1, v.2 - c.2) := by
  simp only [rot180Around, SymbolicDynamics.FullShift.shift_apply, Function.iterate_succ_apply',
    Function.iterate_zero, id_eq, Dynamics.rot90Config_apply]
  refine congrArg x (Prod.ext ?_ ?_) <;> simp <;> omega

private lemma rot180Around_involutive (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    rot180Around v (rot180Around v x) = x := by
  funext c
  rw [rot180Around_apply, rot180Around_apply]
  exact congrArg x (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma conwayLife_snarkTransform (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    Dynamics.conwayLife (snarkTransform v x) = snarkTransform v (Dynamics.conwayLife x) := by
  rw [snarkTransform, snarkTransform, Dynamics.conwayLife_shift, Dynamics.conwayLife_rot90Config]

private lemma conwayLife_rot180Around (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    Dynamics.conwayLife (rot180Around v x) = rot180Around v (Dynamics.conwayLife x) := by
  rw [rot180Around, Function.iterate_succ_apply', Function.iterate_one, Dynamics.conwayLife_shift,
    Dynamics.conwayLife_rot90Config, Dynamics.conwayLife_rot90Config]
  rfl

private lemma isFinitePattern_snarkTransform (v : ℤ × ℤ) {x : ℤ × ℤ → Bool}
    (hx : Dynamics.IsFinitePattern x) : Dynamics.IsFinitePattern (snarkTransform v x) :=
  hx.rot90Config.shift (-v)

private lemma isFinitePattern_rot180Around (v : ℤ × ℤ) {x : ℤ × ℤ → Bool}
    (hx : Dynamics.IsFinitePattern x) : Dynamics.IsFinitePattern (rot180Around v x) := by
  rw [rot180Around, Function.iterate_succ_apply', Function.iterate_one]
  exact hx.rot90Config.rot90Config.shift (-v)

private lemma isSeparated_snarkTransform (v : ℤ × ℤ) {x y : ℤ × ℤ → Bool} {d : ℕ} :
    Dynamics.IsSeparated {c | snarkTransform v x c = true}
      {c | snarkTransform v y c = true} d ↔
      Dynamics.IsSeparated {c | x c = true} {c | y c = true} d :=
  (Dynamics.isSeparated_shift (-v)).trans Dynamics.isSeparated_rot90

private lemma isSeparated_rot180Around (v : ℤ × ℤ) {x y : ℤ × ℤ → Bool} {d : ℕ} :
    Dynamics.IsSeparated {c | rot180Around v x c = true}
      {c | rot180Around v y c = true} d ↔
      Dynamics.IsSeparated {c | x c = true} {c | y c = true} d := by
  rw [rot180Around, Function.iterate_succ_apply', Function.iterate_one]
  exact (Dynamics.isSeparated_shift (-v)).trans
    (Dynamics.isSeparated_rot90.trans Dynamics.isSeparated_rot90)

private lemma snarkTransform_configUnion (v : ℤ × ℤ) (x y : ℤ × ℤ → Bool) :
    snarkTransform v (Dynamics.configUnion x y) =
      Dynamics.configUnion (snarkTransform v x) (snarkTransform v y) := by
  funext c
  simp only [snarkTransform_apply, Dynamics.configUnion_apply]

private lemma rot180Around_configUnion (v : ℤ × ℤ) (x y : ℤ × ℤ → Bool) :
    rot180Around v (Dynamics.configUnion x y) =
      Dynamics.configUnion (rot180Around v x) (rot180Around v y) := by
  funext c
  simp only [rot180Around_apply, Dynamics.configUnion_apply]

private lemma snarkTransform_snarkTransform_eq_rot180Around (p : ℕ) (x : ℤ × ℤ → Bool) :
    snarkTransform (snarkV1 p)
      (snarkTransform (21 + (snarkB p : ℤ), 9 - (snarkB p : ℤ)) x) =
      rot180Around (snarkV2 p) x := by
  funext c
  rw [snarkTransform_apply, snarkTransform_apply, rot180Around_apply]
  refine congrArg x (Prod.ext ?_ ?_)
  · dsimp [snarkV1, snarkV2]; omega
  · dsimp [snarkV1, snarkV2]; omega

private lemma snarkTransform_gInLocal {p u : ℕ} (hu : u ≤ 56 + 4 * snarkA p) :
    snarkTransform (snarkV1 p) (gInLocal u) = gOut (56 + 4 * snarkA p - u) :=
  shift_rot90_gInLocal (m := snarkA p) hu

private lemma snarkTransform_gOut_eq_rot180_gInLocal {p u : ℕ} (hu : u ≤ 56 + 4 * snarkB p) :
    snarkTransform (snarkV1 p) (gOut (56 + 4 * snarkB p - u)) =
      rot180Around (snarkV2 p) (gInLocal u) := by
  rw [← shift_rot90_gInLocal (m := snarkB p) hu]
  exact snarkTransform_snarkTransform_eq_rot180Around p (gInLocal u)

private lemma gOut_eq_snarkTransform_gInLocal {p s : ℕ} (hp : 44 ≤ p) (hs : s ≤ p) :
    gOut s = snarkTransform (snarkV1 p) (gInLocal (56 + 4 * snarkA p - s)) := by
  have hle : s ≤ 56 + 4 * snarkA p := by
    have := snarkParams_spec hp
    omega
  rw [snarkTransform_gInLocal (p := p) (u := 56 + 4 * snarkA p - s) (by omega),
    Nat.sub_sub_self hle]

private lemma snarkTransform_gOut_eq_rot180_gInLocal' {p s : ℕ}
    (hs : s ≤ 56 + 4 * snarkB p) :
    snarkTransform (snarkV1 p) (gOut s) =
      rot180Around (snarkV2 p) (gInLocal (56 + 4 * snarkB p - s)) := by
  have h1 := snarkTransform_gOut_eq_rot180_gInLocal (p := p) (u := 56 + 4 * snarkB p - s)
    (by omega)
  rwa [Nat.sub_sub_self hs] at h1

private lemma isSeparated_configUnion_left {x y z : ℤ × ℤ → Bool}
    (hx : Dynamics.IsSeparated {c | x c = true} {c | z c = true} 3)
    (hy : Dynamics.IsSeparated {c | y c = true} {c | z c = true} 3) :
    Dynamics.IsSeparated {c | Dynamics.configUnion x y c = true} {c | z c = true} 3 := by
  intro a ha b hb
  rw [Set.mem_ofPred_eq, Dynamics.configUnion_apply, Bool.or_eq_true] at ha
  rcases ha with ha | ha
  · exact hx a ha b hb
  · exact hy a ha b hb

private lemma isSeparated_configUnion_right {x y z : ℤ × ℤ → Bool}
    (hx : Dynamics.IsSeparated {c | x c = true} {c | y c = true} 3)
    (hy : Dynamics.IsSeparated {c | x c = true} {c | z c = true} 3) :
    Dynamics.IsSeparated {c | x c = true} {c | Dynamics.configUnion y z c = true} 3 :=
  Dynamics.isSeparated_symm
    (isSeparated_configUnion_left (Dynamics.isSeparated_symm hx) (Dynamics.isSeparated_symm hy))

private lemma isSeparated_of_box {A B : ℤ × ℤ → Bool}
    {ax1 ax2 ay1 ay2 bx1 bx2 by1 by2 : ℤ}
    (hA : ∀ c, A c = true → ax1 ≤ c.1 ∧ c.1 ≤ ax2 ∧ ay1 ≤ c.2 ∧ c.2 ≤ ay2)
    (hB : ∀ c, B c = true → bx1 ≤ c.1 ∧ c.1 ≤ bx2 ∧ by1 ≤ c.2 ∧ c.2 ≤ by2)
    (hsep : 3 ≤ ax1 - bx2 ∨ 3 ≤ bx1 - ax2 ∨ 3 ≤ ay1 - by2 ∨ 3 ≤ by1 - ay2) :
    Dynamics.IsSeparated {c | A c = true} {c | B c = true} 3 := by
  intro a ha b hb
  obtain ⟨hax1, hax2, hay1, hay2⟩ := hA a ha
  obtain ⟨hbx1, hbx2, hby1, hby2⟩ := hB b hb
  omega

/-! ### Eight-piece decomposition and bounding boxes -/

/-- Base pieces `0..3` of the period-`p` Snark loop at generation `r ≤ p`. -/
def snarkLoopBase (p : ℕ) (i : Fin 4) (r : ℕ) : ℤ × ℤ → Bool :=
  let v1 := snarkV1 p
  let v2 := snarkV2 p
  let τ₁ := snarkTau1 p
  let δ := snarkDelta p
  let τ₃ := snarkTau3 p
  match i with
  | ⟨0, _⟩ => gOut r
  | ⟨1, _⟩ =>
    if r < τ₁ then
      Dynamics.configUnion (snarkTransform v1 bareSnarkConfig)
        (snarkTransform v1 (gInLocal (τ₁ - r)))
    else if r ≤ p - δ then
      snarkTransform v1 (reflConfig (r - τ₁))
    else
      Dynamics.configUnion (snarkTransform v1 bareSnarkConfig)
        (snarkTransform v1 (gOut (r - (p - δ))))
  | ⟨2, _⟩ => snarkTransform v1 (gOut (δ + r))
  | ⟨3, _⟩ =>
    if r < τ₃ then
      Dynamics.configUnion (rot180Around v2 bareSnarkConfig)
        (rot180Around v2 (gInLocal (τ₃ - r)))
    else
      rot180Around v2 (reflConfig (r - τ₃))

/-- All `8` pieces `0..7` of the period-`p` Snark loop at generation `r ≤ p`, where pieces `4..7`
are the `180°` reflection of pieces `0..3` across `snarkV2 p`. -/
def snarkLoopPiece (p : ℕ) (i : Fin 8) (r : ℕ) : ℤ × ℤ → Bool :=
  if hi : i.1 < 4 then snarkLoopBase p ⟨i.1, hi⟩ r
  else rot180Around (snarkV2 p) (snarkLoopBase p ⟨i.1 - 4, by omega⟩ r)

/-- Initial configuration (`r = 0`) of the parametric period-`p` Snark loop (`p ≥ 44`). -/
def snarkLoopConfig (p : ℕ) : ℤ × ℤ → Bool :=
  Dynamics.configIUnion Finset.univ (fun i : Fin 8 ↦ snarkLoopPiece p i 0)

/-- Definitional expansion of `snarkLoopConfig`. -/
theorem snarkLoopConfig_def (p : ℕ) :
    snarkLoopConfig p =
      Dynamics.configIUnion Finset.univ (fun i : Fin 8 ↦ snarkLoopPiece p i 0) := rfl

private lemma isFinitePattern_snarkLoopBase (p : ℕ) (i : Fin 4) (r : ℕ) :
    Dynamics.IsFinitePattern (snarkLoopBase p i r) := by
  fin_cases i <;> dsimp [snarkLoopBase]
  · exact isFinitePattern_gOut r
  · split_ifs
    · exact (isFinitePattern_snarkTransform _ isFinitePattern_bareSnark).configUnion
        (isFinitePattern_snarkTransform _ (isFinitePattern_gInLocal _))
    · exact isFinitePattern_snarkTransform _ (isFinitePattern_reflConfig _)
    · exact (isFinitePattern_snarkTransform _ isFinitePattern_bareSnark).configUnion
        (isFinitePattern_snarkTransform _ (isFinitePattern_gOut _))
  · exact isFinitePattern_snarkTransform _ (isFinitePattern_gOut _)
  · split_ifs
    · exact (isFinitePattern_rot180Around _ isFinitePattern_bareSnark).configUnion
        (isFinitePattern_rot180Around _ (isFinitePattern_gInLocal _))
    · exact isFinitePattern_rot180Around _ (isFinitePattern_reflConfig _)

private lemma isFinitePattern_snarkLoopPiece (p : ℕ) (i : Fin 8) (r : ℕ) :
    Dynamics.IsFinitePattern (snarkLoopPiece p i r) := by
  by_cases hi : i.1 < 4
  · simp only [snarkLoopPiece, hi, ↓reduceDIte]
    exact isFinitePattern_snarkLoopBase p ⟨i.1, hi⟩ r
  · simp only [snarkLoopPiece, hi, ↓reduceDIte]
    exact isFinitePattern_rot180Around _ (isFinitePattern_snarkLoopBase p ⟨i.1 - 4, by omega⟩ r)

/-- For every `p`, `snarkLoopConfig p` has finite support. -/
theorem isFinitePattern_snarkLoopConfig (p : ℕ) :
    Dynamics.IsFinitePattern (snarkLoopConfig p) :=
  Dynamics.IsFinitePattern.configIUnion Finset.univ fun i _ ↦ isFinitePattern_snarkLoopPiece p i 0

private lemma snarkLoopBase_0_bounds_lt {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) {c : ℤ × ℤ}
    (hc : snarkLoopBase p 0 r c = true) :
    17 ≤ c.1 ∧ c.1 ≤ 30 + (((snarkA p + snarkB p + 2) / 4 : ℕ) : ℤ) ∧
      -1 - (((snarkA p + snarkB p + 2) / 4 : ℕ) : ℤ) ≤ c.2 ∧ c.2 ≤ 12 := by
  dsimp only [snarkLoopBase] at hc
  obtain ⟨h1, h2, h3, h4⟩ := gOut_mem_bounds hc
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have hq : r / 4 ≤ 10 + (snarkA p + snarkB p + 2) / 4 := by omega
  omega

private lemma snarkLoopBase_1_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r ≤ p) {c : ℤ × ℤ}
    (hc : snarkLoopBase p 1 r c = true) :
    25 + ((snarkA p / 2 : ℕ) : ℤ) ≤ c.1 ∧ c.1 ≤ 47 + (snarkA p : ℤ) ∧
      -11 - (snarkA p : ℤ) ≤ c.2 ∧ c.2 ≤ 7 - ((snarkA p / 2 : ℕ) : ℤ) := by
  dsimp only [snarkLoopBase] at hc
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  by_cases h1 : r < snarkTau1 p
  · simp only [h1, ↓reduceIte, Dynamics.configUnion_apply, Bool.or_eq_true,
      snarkTransform_apply] at hc
    rcases hc with hc | hc
    · obtain ⟨hx1, hx2, hy1, hy2⟩ := bareSnarkConfig_mem_bbox hc
      dsimp only [snarkV1] at hx1 hx2 hy1 hy2
      omega
    · obtain ⟨hx1, hx2, hy1, hy2⟩ := gInLocal_mem_bounds hc
      have hq : (snarkTau1 p - r + 3) / 4 ≤ 4 + snarkA p / 2 := by omega
      dsimp only [snarkV1] at hx1 hx2 hy1 hy2
      omega
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : r ≤ p - snarkDelta p
    · simp only [h2, ↓reduceIte, snarkTransform_apply] at hc
      obtain ⟨hx1, hx2, hy1, hy2⟩ := reflConfig_mem_bbox (by omega) hc
      dsimp only [snarkV1] at hx1 hx2 hy1 hy2
      omega
    · simp only [h2, ↓reduceIte, Dynamics.configUnion_apply, Bool.or_eq_true,
        snarkTransform_apply] at hc
      rcases hc with hc | hc
      · obtain ⟨hx1, hx2, hy1, hy2⟩ := bareSnarkConfig_mem_bbox hc
        dsimp only [snarkV1] at hx1 hx2 hy1 hy2
        omega
      · obtain ⟨hx1, hx2, hy1, hy2⟩ := gOut_mem_bounds hc
        have hq0 : (r - (p - snarkDelta p)) / 4 = 0 := by omega
        rw [hq0] at hx1 hx2 hy1 hy2
        dsimp only [snarkV1] at hx1 hx2 hy1 hy2
        omega

private lemma snarkLoopBase_2_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) {c : ℤ × ℤ}
    (hc : snarkLoopBase p 2 r c = true) :
    19 + (snarkA p : ℤ) - ((snarkA p / 2 : ℕ) : ℤ) ≤ c.1 ∧ c.1 ≤ 33 + (snarkA p : ℤ) ∧
      -22 - (snarkA p : ℤ) - ((snarkA p / 2 : ℕ) : ℤ) ≤ c.2 ∧ c.2 ≤ -8 - (snarkA p : ℤ) := by
  dsimp only [snarkLoopBase] at hc
  rw [snarkTransform_apply] at hc
  obtain ⟨hx1, hx2, hy1, hy2⟩ := gOut_mem_bounds hc
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have hq : (snarkDelta p + r) / 4 ≤ 11 + snarkA p / 2 := by omega
  dsimp only [snarkV1] at hx1 hx2 hy1 hy2
  omega

private lemma snarkLoopBase_3_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r ≤ p) {c : ℤ × ℤ}
    (hc : snarkLoopBase p 3 r c = true) :
    9 ≤ c.1 ∧ c.1 ≤ 28 + (((snarkA p + snarkB p) / 4 : ℕ) : ℤ) ∧
      -38 - (snarkA p : ℤ) - (snarkB p : ℤ) ≤ c.2 ∧
      c.2 ≤ -16 - (snarkA p : ℤ) - (snarkB p : ℤ) + (((snarkA p + snarkB p) / 4 : ℕ) : ℤ) := by
  dsimp only [snarkLoopBase] at hc
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  by_cases h1 : r < snarkTau3 p
  · simp only [h1, ↓reduceIte, Dynamics.configUnion_apply, Bool.or_eq_true,
      rot180Around_apply] at hc
    rcases hc with hc | hc
    · obtain ⟨hx1, hx2, hy1, hy2⟩ := bareSnarkConfig_mem_bbox hc
      dsimp only [snarkV2] at hx1 hx2 hy1 hy2
      omega
    · obtain ⟨hx1, hx2, hy1, hy2⟩ := gInLocal_mem_bounds hc
      have hq : (snarkTau3 p - r + 3) / 4 ≤ 4 + (snarkA p + snarkB p) / 4 := by omega
      dsimp only [snarkV2] at hx1 hx2 hy1 hy2
      omega
  · simp only [h1, ↓reduceIte, rot180Around_apply] at hc
    obtain ⟨hx1, hx2, hy1, hy2⟩ := reflConfig_mem_bbox (by omega) hc
    dsimp only [snarkV2] at hx1 hx2 hy1 hy2
    omega

private lemma snarkLoopPiece_4_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) {c : ℤ × ℤ}
    (hc : snarkLoopPiece p 4 r c = true) :
    ((snarkA p : ℤ) - (snarkB p : ℤ) - (((snarkA p + snarkB p + 2) / 4 : ℕ) : ℤ)) ≤ c.1 ∧
      c.1 ≤ 13 + (snarkA p : ℤ) - (snarkB p : ℤ) ∧
      -24 - (snarkA p : ℤ) - (snarkB p : ℤ) ≤ c.2 ∧
      c.2 ≤ -11 - (snarkA p : ℤ) - (snarkB p : ℤ) +
        (((snarkA p + snarkB p + 2) / 4 : ℕ) : ℤ) := by
  change rot180Around (snarkV2 p) (snarkLoopBase p 0 r) c = true at hc
  rw [rot180Around_apply] at hc
  obtain ⟨h1, h2, h3, h4⟩ := snarkLoopBase_0_bounds_lt hp hr hc
  dsimp only [snarkV2] at h1 h2 h3 h4
  omega

private lemma snarkLoopPiece_5_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r ≤ p) {c : ℤ × ℤ}
    (hc : snarkLoopPiece p 5 r c = true) :
    -17 - (snarkB p : ℤ) ≤ c.1 ∧
      c.1 ≤ 5 + (snarkA p : ℤ) - (snarkB p : ℤ) - ((snarkA p / 2 : ℕ) : ℤ) ∧
      -19 - (snarkA p : ℤ) - (snarkB p : ℤ) + ((snarkA p / 2 : ℕ) : ℤ) ≤ c.2 ∧
      c.2 ≤ -1 - (snarkB p : ℤ) := by
  change rot180Around (snarkV2 p) (snarkLoopBase p 1 r) c = true at hc
  rw [rot180Around_apply] at hc
  obtain ⟨h1, h2, h3, h4⟩ := snarkLoopBase_1_bounds hp hr hc
  dsimp only [snarkV2] at h1 h2 h3 h4
  omega

private lemma snarkLoopPiece_6_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) {c : ℤ × ℤ}
    (hc : snarkLoopPiece p 6 r c = true) :
    -3 - (snarkB p : ℤ) ≤ c.1 ∧
      c.1 ≤ 11 - (snarkB p : ℤ) + ((snarkA p / 2 : ℕ) : ℤ) ∧
      -4 - (snarkB p : ℤ) ≤ c.2 ∧
      c.2 ≤ 10 - (snarkB p : ℤ) + ((snarkA p / 2 : ℕ) : ℤ) := by
  change rot180Around (snarkV2 p) (snarkLoopBase p 2 r) c = true at hc
  rw [rot180Around_apply] at hc
  obtain ⟨h1, h2, h3, h4⟩ := snarkLoopBase_2_bounds hp hr hc
  dsimp only [snarkV2] at h1 h2 h3 h4
  omega

private lemma snarkLoopPiece_7_bounds {p r : ℕ} (hp : 44 ≤ p) (hr : r ≤ p) {c : ℤ × ℤ}
    (hc : snarkLoopPiece p 7 r c = true) :
    2 + (snarkA p : ℤ) - (snarkB p : ℤ) - (((snarkA p + snarkB p) / 4 : ℕ) : ℤ) ≤ c.1 ∧
      c.1 ≤ 21 + (snarkA p : ℤ) - (snarkB p : ℤ) ∧
      4 - (((snarkA p + snarkB p) / 4 : ℕ) : ℤ) ≤ c.2 ∧ c.2 ≤ 26 := by
  change rot180Around (snarkV2 p) (snarkLoopBase p 3 r) c = true at hc
  rw [rot180Around_apply] at hc
  obtain ⟨h1, h2, h3, h4⟩ := snarkLoopBase_3_bounds hp hr hc
  dsimp only [snarkV2] at h1 h2 h3 h4
  omega

/-! ### Pairwise 3-separation for all `r < p` -/

private lemma sep_0_1 {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) :
    Dynamics.IsSeparated {c | snarkLoopBase p 0 r c = true}
      {c | snarkLoopBase p 1 r c = true} 3 := by
  dsimp only [snarkLoopBase]
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have hτ1_le : snarkTau1 p ≤ 56 + 4 * snarkA p := by dsimp only [snarkTau1]; omega
  rw [gOut_eq_snarkTransform_gInLocal hp (Nat.le_of_lt hr)]
  set u₀ := 56 + 4 * snarkA p - r
  by_cases h1 : r < snarkTau1 p
  · simp only [h1, ↓reduceIte]
    refine isSeparated_configUnion_right ?_ ?_
    · exact (isSeparated_snarkTransform _).mpr
        (Dynamics.isSeparated_symm (isSeparated_bareSnark_gInLocal u₀))
    · exact (isSeparated_snarkTransform _).mpr
        (Dynamics.isSeparated_symm
          (isSeparated_gInLocal_of_add_le (u₁ := snarkTau1 p - r) (u₂ := u₀)
            (by dsimp only [u₀, snarkTau1] at *; omega)))
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r ≤ p - snarkDelta p
    · simp only [h2, ↓reduceIte]
      refine (isSeparated_snarkTransform _).mpr (Dynamics.isSeparated_symm ?_)
      exact isSeparated_reflConfig_gInLocal (k := r - snarkTau1 p) (u := u₀)
        (by omega) (by dsimp only [u₀, snarkTau1] at *; omega)
        (by dsimp only [u₀, snarkTau1] at *; omega)
    · simp only [h2, ↓reduceIte]
      refine isSeparated_configUnion_right ?_ ?_
      · exact (isSeparated_snarkTransform _).mpr
          (Dynamics.isSeparated_symm (isSeparated_bareSnark_gInLocal u₀))
      · exact (isSeparated_snarkTransform _).mpr
          (isSeparated_gInLocal_gOut u₀ (r - (p - snarkDelta p)))

private lemma sep_1_2 {p r : ℕ} (hp : 44 ≤ p) :
    Dynamics.IsSeparated {c | snarkLoopBase p 1 r c = true}
      {c | snarkLoopBase p 2 r c = true} 3 := by
  dsimp only [snarkLoopBase]
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  by_cases h1 : r < snarkTau1 p
  · simp only [h1, ↓reduceIte]
    refine isSeparated_configUnion_left ?_ ?_
    · exact (isSeparated_snarkTransform _).mpr (isSeparated_bareSnark_gOut _)
    · exact (isSeparated_snarkTransform _).mpr (isSeparated_gInLocal_gOut _ _)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r ≤ p - snarkDelta p
    · simp only [h2, ↓reduceIte]
      exact (isSeparated_snarkTransform _).mpr
        (isSeparated_reflConfig_gOut (k := r - snarkTau1 p) (s := snarkDelta p + r)
          (by omega) (by omega))
    · simp only [h2, ↓reduceIte]
      refine isSeparated_configUnion_left ?_ ?_
      · exact (isSeparated_snarkTransform _).mpr (isSeparated_bareSnark_gOut _)
      · exact (isSeparated_snarkTransform _).mpr
          (isSeparated_gOut_of_add_le (by omega))

private lemma sep_2_3 {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) :
    Dynamics.IsSeparated {c | snarkLoopBase p 2 r c = true}
      {c | snarkLoopBase p 3 r c = true} 3 := by
  dsimp only [snarkLoopBase]
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have hτ3_le : snarkTau3 p ≤ 56 + 4 * snarkB p := by dsimp only [snarkTau3]; omega
  have hs_le : snarkDelta p + r ≤ 56 + 4 * snarkB p := by omega
  rw [snarkTransform_gOut_eq_rot180_gInLocal' hs_le]
  set u₂ := 56 + 4 * snarkB p - (snarkDelta p + r)
  by_cases h1 : r < snarkTau3 p
  · simp only [h1, ↓reduceIte]
    refine isSeparated_configUnion_right ?_ ?_
    · exact (isSeparated_rot180Around _).mpr
        (Dynamics.isSeparated_symm (isSeparated_bareSnark_gInLocal u₂))
    · exact (isSeparated_rot180Around _).mpr
        (Dynamics.isSeparated_symm
          (isSeparated_gInLocal_of_add_le (u₁ := snarkTau3 p - r) (u₂ := u₂)
            (by dsimp only [u₂, snarkTau3] at *; omega)))
  · simp only [h1, ↓reduceIte]
    refine (isSeparated_rot180Around _).mpr (Dynamics.isSeparated_symm ?_)
    exact isSeparated_reflConfig_gInLocal (k := r - snarkTau3 p) (u := u₂)
      (by omega) (by dsimp only [u₂, snarkTau3] at *; omega)
      (by dsimp only [u₂, snarkTau3, snarkDelta] at *; omega)

private lemma snarkLoopPiece_sep {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) {i j : Fin 8} (hij : i ≠ j) :
    Dynamics.IsSeparated {c | snarkLoopPiece p i r c = true}
      {c | snarkLoopPiece p j r c = true} 3 := by
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have hrle : r ≤ p := Nat.le_of_lt hr
  have hab : (snarkA p + snarkB p + 2) / 4 ≤ snarkA p / 2 + 1 := by omega
  have hab0 : (snarkA p + snarkB p) / 4 ≤ snarkA p / 2 + 1 := by omega
  have hlt4 : ∀ a b : Fin 4, a ≠ b →
      Dynamics.IsSeparated {c | snarkLoopBase p a r c = true}
        {c | snarkLoopBase p b r c = true} 3 := by
    intro a b hab'
    have hlt_ordered : ∀ a b : Fin 4, a < b →
        Dynamics.IsSeparated {c | snarkLoopBase p a r c = true}
          {c | snarkLoopBase p b r c = true} 3 := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      all_goals try exact absurd hxy (by decide)
      · exact sep_0_1 hp hr
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_0_bounds_lt hp hr)
          (fun _ ↦ snarkLoopBase_2_bounds hp hr) (by right; right; left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_0_bounds_lt hp hr)
          (fun _ ↦ snarkLoopBase_3_bounds hp hrle) (by right; right; left; omega)
      · exact sep_1_2 hp
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_1_bounds hp hrle)
          (fun _ ↦ snarkLoopBase_3_bounds hp hrle) (by right; right; left; omega)
      · exact sep_2_3 hp hr
    rcases lt_trichotomy a b with h | rfl | h
    · exact hlt_ordered a b h
    · exact absurd rfl hab'
    · exact Dynamics.isSeparated_symm (hlt_ordered b a h)
  have hcross : ∀ a b : Fin 4,
      Dynamics.IsSeparated {c | snarkLoopBase p a r c = true}
        {c | rot180Around (snarkV2 p) (snarkLoopBase p b r) c = true} 3 := by
    intro a b
    have hcross_le : ∀ a b : Fin 4, a ≤ b →
        Dynamics.IsSeparated {c | snarkLoopBase p a r c = true}
          {c | rot180Around (snarkV2 p) (snarkLoopBase p b r) c = true} 3 := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      all_goals try exact absurd hxy (by decide)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_0_bounds_lt hp hr)
          (fun _ ↦ snarkLoopPiece_4_bounds hp hr) (by left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_0_bounds_lt hp hr)
          (fun _ ↦ snarkLoopPiece_5_bounds hp hrle) (by left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_0_bounds_lt hp hr)
          (fun _ ↦ snarkLoopPiece_6_bounds hp hr) (by left; omega)
      · dsimp only [snarkLoopBase]
        by_cases htau : r < snarkTau3 p
        · simp only [htau, ↓reduceIte, rot180Around_configUnion, rot180Around_involutive]
          exact isSeparated_configUnion_right
            (Dynamics.isSeparated_symm (isSeparated_bareSnark_gOut r))
            (Dynamics.isSeparated_symm (isSeparated_gInLocal_gOut (snarkTau3 p - r) r))
        · simp only [htau, ↓reduceIte, rot180Around_involutive]
          exact Dynamics.isSeparated_symm
            (isSeparated_reflConfig_gOut (k := r - snarkTau3 p) (s := r) (by omega) (by omega))
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_1_bounds hp hrle)
          (fun _ ↦ snarkLoopPiece_5_bounds hp hrle) (by left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_1_bounds hp hrle)
          (fun _ ↦ snarkLoopPiece_6_bounds hp hr) (by left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_1_bounds hp hrle)
          (fun _ ↦ snarkLoopPiece_7_bounds hp hrle) (by left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_2_bounds hp hr)
          (fun _ ↦ snarkLoopPiece_6_bounds hp hr) (by left; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_2_bounds hp hr)
          (fun _ ↦ snarkLoopPiece_7_bounds hp hrle) (by right; right; right; omega)
      · exact isSeparated_of_box (fun _ ↦ snarkLoopBase_3_bounds hp hrle)
          (fun _ ↦ snarkLoopPiece_7_bounds hp hrle) (by right; right; right; omega)
    by_cases hxy : a ≤ b
    · exact hcross_le a b hxy
    · have h1 := hcross_le b a (by omega)
      have h2 := (isSeparated_rot180Around (snarkV2 p)).mpr h1
      rw [rot180Around_involutive] at h2
      exact Dynamics.isSeparated_symm h2
  have hi_lt : i.1 < 8 := i.isLt
  have hj_lt : j.1 < 8 := j.isLt
  by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
  · simp only [snarkLoopPiece, hi, hj, ↓reduceDIte]
    exact hlt4 ⟨i.1, hi⟩ ⟨j.1, hj⟩ fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) heq))
  · simp only [snarkLoopPiece, hi, hj, ↓reduceDIte]
    exact hcross ⟨i.1, hi⟩ ⟨j.1 - 4, by omega⟩
  · simp only [snarkLoopPiece, hi, hj, ↓reduceDIte]
    exact Dynamics.isSeparated_symm (hcross ⟨j.1, hj⟩ ⟨i.1 - 4, by omega⟩)
  · simp only [snarkLoopPiece, hi, hj, ↓reduceDIte]
    exact (isSeparated_rot180Around (snarkV2 p)).mpr
      (hlt4 ⟨i.1 - 4, by omega⟩ ⟨j.1 - 4, by omega⟩ fun heq ↦ hij (Fin.ext (by
        have hval := congrArg (Fin.val : Fin 4 → ℕ) heq
        dsimp only at hval
        omega)))

/-! ### Orbit evolution, period wrap-around, and main theorems -/

private lemma conwayLife_snarkLoopBase {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) (i : Fin 4) :
    Dynamics.conwayLife (snarkLoopBase p i r) = snarkLoopBase p i (r + 1) := by
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  fin_cases i <;> dsimp only [snarkLoopBase]
  · exact conwayLife_gOut r
  · by_cases h1 : r < snarkTau1 p
    · simp only [h1, ↓reduceIte]
      have hsep : Dynamics.IsSeparated
          {c | snarkTransform (snarkV1 p) bareSnarkConfig c = true}
          {c | snarkTransform (snarkV1 p) (gInLocal (snarkTau1 p - r)) c = true} 3 :=
        (isSeparated_snarkTransform _).mpr (isSeparated_bareSnark_gInLocal _)
      rw [Dynamics.conwayLife_def,
        Dynamics.outerTotalisticCA_configUnion_of_isSeparated (by decide) hsep,
        ← Dynamics.conwayLife_def, conwayLife_snarkTransform, conwayLife_bareSnark,
        conwayLife_snarkTransform, conwayLife_gInLocal (by omega),
        ← snarkTransform_configUnion]
      by_cases h1' : r + 1 < snarkTau1 p
      · have hsub : snarkTau1 p - r - 1 = snarkTau1 p - (r + 1) := by omega
        simp only [h1', ↓reduceIte, snarkTransform_configUnion, hsub]
      · have h2' : r + 1 ≤ p - snarkDelta p := by omega
        have hsub0 : snarkTau1 p - r - 1 = 0 := by omega
        have hsub0' : r + 1 - snarkTau1 p = 0 := by omega
        simp only [h1', h2', ↓reduceIte, hsub0, hsub0', gInLocal_zero, ← reflConfig_zero]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : r ≤ p - snarkDelta p
      · simp only [h2, ↓reduceIte]
        by_cases h2' : r + 1 ≤ p - snarkDelta p
        · simp only [show ¬(r + 1 < snarkTau1 p) by omega, h2', ↓reduceIte]
          rw [conwayLife_snarkTransform, conwayLife_reflConfig (by omega)]
          exact congrArg (snarkTransform (snarkV1 p) ∘ reflConfig) (by omega)
        · have heq30 : r - snarkTau1 p = 30 := by omega
          have heq1 : r + 1 - (p - snarkDelta p) = 1 := by omega
          simp only [show ¬(r + 1 < snarkTau1 p) by omega, h2', ↓reduceIte, heq30,
            reflConfig_thirty, heq1]
          have hsep : Dynamics.IsSeparated
              {c | snarkTransform (snarkV1 p) bareSnarkConfig c = true}
              {c | snarkTransform (snarkV1 p) (gOut 0) c = true} 3 :=
            (isSeparated_snarkTransform _).mpr (isSeparated_bareSnark_gOut 0)
          rw [snarkTransform_configUnion, Dynamics.conwayLife_def,
            Dynamics.outerTotalisticCA_configUnion_of_isSeparated (by decide) hsep,
            ← Dynamics.conwayLife_def, conwayLife_snarkTransform, conwayLife_bareSnark,
            conwayLife_snarkTransform, conwayLife_gOut]
      · simp only [h2, ↓reduceIte, show ¬(r + 1 < snarkTau1 p) by omega,
          show ¬(r + 1 ≤ p - snarkDelta p) by omega]
        have hsep : Dynamics.IsSeparated
            {c | snarkTransform (snarkV1 p) bareSnarkConfig c = true}
            {c | snarkTransform (snarkV1 p) (gOut (r - (p - snarkDelta p))) c = true} 3 :=
          (isSeparated_snarkTransform _).mpr (isSeparated_bareSnark_gOut _)
        rw [Dynamics.conwayLife_def,
          Dynamics.outerTotalisticCA_configUnion_of_isSeparated (by decide) hsep,
          ← Dynamics.conwayLife_def, conwayLife_snarkTransform, conwayLife_bareSnark,
          conwayLife_snarkTransform, conwayLife_gOut,
          show r - (p - snarkDelta p) + 1 = r + 1 - (p - snarkDelta p) by omega]
  · rw [conwayLife_snarkTransform, conwayLife_gOut,
      show snarkDelta p + r + 1 = snarkDelta p + (r + 1) by omega]
  · by_cases h1 : r < snarkTau3 p
    · simp only [h1, ↓reduceIte]
      have hsep : Dynamics.IsSeparated
          {c | rot180Around (snarkV2 p) bareSnarkConfig c = true}
          {c | rot180Around (snarkV2 p) (gInLocal (snarkTau3 p - r)) c = true} 3 :=
        (isSeparated_rot180Around _).mpr (isSeparated_bareSnark_gInLocal _)
      rw [Dynamics.conwayLife_def,
        Dynamics.outerTotalisticCA_configUnion_of_isSeparated (by decide) hsep,
        ← Dynamics.conwayLife_def, conwayLife_rot180Around, conwayLife_bareSnark,
        conwayLife_rot180Around, conwayLife_gInLocal (by omega),
        ← rot180Around_configUnion]
      by_cases h1' : r + 1 < snarkTau3 p
      · simp only [h1', ↓reduceIte, rot180Around_configUnion,
          show snarkTau3 p - r - 1 = snarkTau3 p - (r + 1) by omega]
      · simp only [h1', ↓reduceIte, show snarkTau3 p - r - 1 = 0 by omega,
          show r + 1 - snarkTau3 p = 0 by omega, gInLocal_zero, ← reflConfig_zero]
    · simp only [h1, show ¬(r + 1 < snarkTau3 p) by omega, ↓reduceIte]
      rw [conwayLife_rot180Around, conwayLife_reflConfig (by omega)]
      exact congrArg (rot180Around (snarkV2 p) ∘ reflConfig) (by omega)

private lemma conwayLife_snarkLoopPiece {p r : ℕ} (hp : 44 ≤ p) (hr : r < p) (i : Fin 8) :
    Dynamics.conwayLife (snarkLoopPiece p i r) = snarkLoopPiece p i (r + 1) := by
  by_cases hi : i.1 < 4
  · simp only [snarkLoopPiece, hi, ↓reduceDIte]
    exact conwayLife_snarkLoopBase hp hr ⟨i.1, hi⟩
  · simp only [snarkLoopPiece, hi, ↓reduceDIte]
    rw [conwayLife_rot180Around, conwayLife_snarkLoopBase hp hr ⟨i.1 - 4, by omega⟩]

private lemma conwayLife_iterate_snarkLoopPiece {p r : ℕ} (hp : 44 ≤ p) (hr : r ≤ p) :
    Dynamics.conwayLife^[r] (snarkLoopConfig p) =
      Dynamics.configIUnion Finset.univ (fun i : Fin 8 ↦ snarkLoopPiece p i r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hr), Dynamics.conwayLife_def,
      Dynamics.outerTotalisticCA_configIUnion_of_isSeparated (by decide) Finset.univ
        fun i _ j _ hij ↦ snarkLoopPiece_sep hp hr hij,
      ← Dynamics.conwayLife_def]
    exact congrArg (Dynamics.configIUnion Finset.univ)
      (funext fun i ↦ conwayLife_snarkLoopPiece hp hr i)

private lemma snarkLoopBase_1_at_p {p : ℕ} (hp : 44 ≤ p) :
    snarkLoopBase p 1 p =
      Dynamics.configUnion (snarkTransform (snarkV1 p) bareSnarkConfig)
        (snarkTransform (snarkV1 p) (gOut (snarkDelta p))) := by
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  dsimp only [snarkLoopBase]
  simp only [show ¬(p < snarkTau1 p) by omega, ↓reduceIte]
  by_cases hd : snarkDelta p = 0
  · simp only [hd, tsub_zero, le_refl, ↓reduceIte, show p - snarkTau1 p = 30 by omega,
      reflConfig_thirty, snarkTransform_configUnion]
  · have hd2 : snarkDelta p = 2 := by omega
    simp only [hd2, show ¬(p ≤ p - 2) by omega, ↓reduceIte, show p - (p - 2) = 2 by omega]

private lemma snarkLoopBase_3_at_p {p : ℕ} (hp : 44 ≤ p) :
    snarkLoopBase p 3 p =
      Dynamics.configUnion (rot180Around (snarkV2 p) bareSnarkConfig)
        (rot180Around (snarkV2 p) (gOut 0)) := by
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  dsimp only [snarkLoopBase]
  simp only [show ¬(p < snarkTau3 p) by omega, ↓reduceIte, show p - snarkTau3 p = 30 by omega,
    reflConfig_thirty, rot180Around_configUnion]

private lemma snarkLoopPiece_p_eq_zero {p : ℕ} (hp : 44 ≤ p) :
    Dynamics.configIUnion Finset.univ (fun i : Fin 8 ↦ snarkLoopPiece p i p) =
      snarkLoopConfig p := by
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have h0 : snarkLoopPiece p 0 p = snarkTransform (snarkV1 p) (gInLocal (snarkTau1 p)) := by
    change gOut p = _
    rw [gOut_eq_snarkTransform_gInLocal hp (le_refl p),
      show 56 + 4 * snarkA p - p = snarkTau1 p by dsimp only [snarkTau1]; omega]
  have h2 : snarkLoopPiece p 2 p = rot180Around (snarkV2 p) (gInLocal (snarkTau3 p)) := by
    change snarkTransform (snarkV1 p) (gOut (snarkDelta p + p)) = _
    rw [snarkTransform_gOut_eq_rot180_gInLocal' (by dsimp only [snarkDelta]; omega),
      show 56 + 4 * snarkB p - (snarkDelta p + p) = snarkTau3 p by
        dsimp only [snarkDelta, snarkTau3]; omega]
  have h1 : snarkLoopPiece p 1 p =
      Dynamics.configUnion (snarkTransform (snarkV1 p) bareSnarkConfig) (snarkLoopPiece p 2 0) := by
    change snarkLoopBase p 1 p = _
    rw [snarkLoopBase_1_at_p hp]
    simp [snarkLoopPiece, snarkLoopBase]
  have h3 : snarkLoopPiece p 3 p =
      Dynamics.configUnion (rot180Around (snarkV2 p) bareSnarkConfig) (snarkLoopPiece p 4 0) := by
    change snarkLoopBase p 3 p = _
    rw [snarkLoopBase_3_at_p hp]
    rfl
  have h4 : snarkLoopPiece p 4 p =
      rot180Around (snarkV2 p) (snarkTransform (snarkV1 p) (gInLocal (snarkTau1 p))) := by
    change rot180Around (snarkV2 p) (snarkLoopPiece p 0 p) = _
    rw [h0]
  have h5 : snarkLoopPiece p 5 p =
      Dynamics.configUnion (rot180Around (snarkV2 p) (snarkTransform (snarkV1 p) bareSnarkConfig))
        (snarkLoopPiece p 6 0) := by
    change rot180Around (snarkV2 p) (snarkLoopPiece p 1 p) = _
    rw [h1, rot180Around_configUnion]
    rfl
  have h6 : snarkLoopPiece p 6 p = gInLocal (snarkTau3 p) := by
    change rot180Around (snarkV2 p) (snarkLoopPiece p 2 p) = _
    rw [h2, rot180Around_involutive]
  have h7 : snarkLoopPiece p 7 p = Dynamics.configUnion bareSnarkConfig (snarkLoopPiece p 0 0) := by
    change rot180Around (snarkV2 p) (snarkLoopPiece p 3 p) = _
    rw [h3, rot180Around_configUnion, rot180Around_involutive]
    rw [show snarkLoopPiece p 4 0 = rot180Around (snarkV2 p) (snarkLoopPiece p 0 0) by rfl,
      rot180Around_involutive]
  have hp10 : snarkLoopPiece p 1 0 =
      Dynamics.configUnion (snarkTransform (snarkV1 p) bareSnarkConfig)
        (snarkTransform (snarkV1 p) (gInLocal (snarkTau1 p))) := by
    change snarkLoopBase p 1 0 = _
    simp only [snarkLoopBase, show 0 < snarkTau1 p by omega, ↓reduceIte, tsub_zero]
  have hp30 : snarkLoopPiece p 3 0 =
      Dynamics.configUnion (rot180Around (snarkV2 p) bareSnarkConfig)
        (rot180Around (snarkV2 p) (gInLocal (snarkTau3 p))) := by
    change snarkLoopBase p 3 0 = _
    simp only [snarkLoopBase, show 0 < snarkTau3 p by omega, ↓reduceIte, tsub_zero]
  have hp50 : snarkLoopPiece p 5 0 =
      Dynamics.configUnion (rot180Around (snarkV2 p) (snarkTransform (snarkV1 p) bareSnarkConfig))
        (rot180Around (snarkV2 p) (snarkTransform (snarkV1 p) (gInLocal (snarkTau1 p)))) := by
    change rot180Around (snarkV2 p) (snarkLoopPiece p 1 0) = _
    rw [hp10, rot180Around_configUnion]
  have hp70 : snarkLoopPiece p 7 0 =
      Dynamics.configUnion bareSnarkConfig (gInLocal (snarkTau3 p)) := by
    change rot180Around (snarkV2 p) (snarkLoopPiece p 3 0) = _
    rw [hp30, rot180Around_configUnion, rot180Around_involutive, rot180Around_involutive]
  funext c
  rw [snarkLoopConfig_def]
  simp only [Dynamics.configIUnion_apply, Finset.mem_univ, true_and, decide_eq_decide]
  constructor
  · rintro ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hilt⟩, hi⟩
    · rw [show (⟨0, hilt⟩ : Fin 8) = 0 from rfl, h0] at hi
      exact ⟨1, by rw [hp10, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1, hilt⟩ : Fin 8) = 1 from rfl, h1, Dynamics.configUnion_apply,
        Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨1, by rw [hp10, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨2, hg⟩
    · rw [show (⟨0 + 1 + 1, hilt⟩ : Fin 8) = 2 from rfl, h2] at hi
      exact ⟨3, by rw [hp30, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1 + 1 + 1, hilt⟩ : Fin 8) = 3 from rfl, h3, Dynamics.configUnion_apply,
        Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨3, by rw [hp30, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨4, hg⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 4 from rfl, h4] at hi
      exact ⟨5, by rw [hp50, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 5 from rfl, h5,
        Dynamics.configUnion_apply, Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨5, by rw [hp50, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨6, hg⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 6 from rfl, h6] at hi
      exact ⟨7, by rw [hp70, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 7 from rfl, h7,
        Dynamics.configUnion_apply, Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨7, by rw [hp70, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨0, hg⟩
    · omega
  · rintro ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hilt⟩, hi⟩
    · rw [show (⟨0, hilt⟩ : Fin 8) = 0 from rfl] at hi
      exact ⟨7, by rw [h7, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1, hilt⟩ : Fin 8) = 1 from rfl, hp10, Dynamics.configUnion_apply,
        Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨1, by rw [h1, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨0, by rw [h0]; exact hg⟩
    · rw [show (⟨0 + 1 + 1, hilt⟩ : Fin 8) = 2 from rfl] at hi
      exact ⟨1, by rw [h1, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1 + 1 + 1, hilt⟩ : Fin 8) = 3 from rfl, hp30, Dynamics.configUnion_apply,
        Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨3, by rw [h3, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨2, by rw [h2]; exact hg⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 4 from rfl] at hi
      exact ⟨3, by rw [h3, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 5 from rfl, hp50,
        Dynamics.configUnion_apply, Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨5, by rw [h5, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨4, by rw [h4]; exact hg⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 6 from rfl] at hi
      exact ⟨5, by rw [h5, Dynamics.configUnion_apply, hi, Bool.or_true]⟩
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hilt⟩ : Fin 8) = 7 from rfl, hp70,
        Dynamics.configUnion_apply, Bool.or_eq_true] at hi
      rcases hi with hb | hg
      · exact ⟨7, by rw [h7, Dynamics.configUnion_apply, hb, Bool.true_or]⟩
      · exact ⟨6, by rw [h6]; exact hg⟩
    · omega

private lemma snarkLoopPiece_17_11_eq_false {p r : ℕ} (hp : 44 ≤ p) (hr1 : 1 ≤ r)
    (hr2 : r ≤ p / 2) (i : Fin 8) : snarkLoopPiece p i r (17, 11) = false := by
  obtain ⟨hAB, hBA, hτ1, hτ1_30, hτ1_δ, hτ3, hτ3_30, hδ⟩ := snarkParams_spec hp
  have hrlt : r < p := by omega
  have hrle : r ≤ p := Nat.le_of_lt hrlt
  fin_cases i
  · exact gOut_17_11_eq_false hr1
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨h1, _⟩ := snarkLoopBase_1_bounds hp hrle h
    omega
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨_, _, _, h4⟩ := snarkLoopBase_2_bounds hp hrlt h
    omega
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨_, _, _, h4⟩ := snarkLoopBase_3_bounds hp hrle h
    omega
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨_, h2, _, _⟩ := snarkLoopPiece_4_bounds hp hrlt h
    omega
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨_, h2, _, _⟩ := snarkLoopPiece_5_bounds hp hrle h
    omega
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨_, h2, _, _⟩ := snarkLoopPiece_6_bounds hp hrlt h
    omega
  · change rot180Around (snarkV2 p) (snarkLoopBase p 3 r) (17, 11) = false
    rw [rot180Around_apply]
    dsimp only [snarkLoopBase]
    have hpt : ((snarkV2 p).1 - ((snarkV2 p).1 - 17), (snarkV2 p).2 - ((snarkV2 p).2 - 11)) =
        (17, 11) := Prod.ext (by omega) (by omega)
    by_cases htau : r < snarkTau3 p
    · simp only [htau, ↓reduceIte, Dynamics.configUnion_apply, rot180Around_apply]
      have hb : bareSnarkConfig (17, 11) = false := bareSnarkConfig_17_11_eq_false
      have hg : gInLocal (snarkTau3 p - r) (17, 11) = false := by
        rw [Bool.eq_false_iff]; intro hv
        obtain ⟨_, hgx, _, _⟩ := gInLocal_mem_bounds hv
        omega
      rw [hpt, hb, hg]
      rfl
    · simp only [htau, ↓reduceIte, rot180Around_apply]
      have hk17 : r - snarkTau3 p ≤ 17 := by dsimp only [snarkTau3]; omega
      rw [hpt]
      exact reflConfig_17_11_eq_false hk17

/-- For every `p ≥ 44`, `snarkLoopConfig p` is a finite oscillator of `Dynamics.conwayLife` of
exact minimal period `p`. -/
theorem isFiniteOscillator_snarkLoop {p : ℕ} (hp : 44 ≤ p) :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife (snarkLoopConfig p) p := by
  refine ⟨isFinitePattern_snarkLoopConfig p,
    Dynamics.isOscillator_of_prime_dvd_ne ⟨(17, 11), ?_⟩ (by omega) ?_ ?_⟩
  · simp only [snarkLoopConfig_def, Dynamics.configIUnion_apply, decide_eq_true_eq]
    exact ⟨0, Finset.mem_univ _, gOut_zero_17_11⟩
  · rw [conwayLife_iterate_snarkLoopPiece hp (le_refl p), snarkLoopPiece_p_eq_zero hp]
  · intro q hq hdvd hfix
    have hdiv_pos : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq.pos
    have hdiv_le : p / q ≤ p / 2 := Nat.div_le_div_left hq.two_le (by decide)
    have hdiv_lt : p / q < p := by omega
    have hlive : (Dynamics.conwayLife^[p / q] (snarkLoopConfig p)) (17, 11) = true := by
      rw [hfix, snarkLoopConfig_def]
      simp only [Dynamics.configIUnion_apply, decide_eq_true_eq]
      exact ⟨0, Finset.mem_univ _, gOut_zero_17_11⟩
    rw [conwayLife_iterate_snarkLoopPiece hp (Nat.le_of_lt hdiv_lt)] at hlive
    simp only [Dynamics.configIUnion_apply, decide_eq_true_eq] at hlive
    rcases hlive with ⟨i, _, hi⟩
    exact Bool.false_ne_true ((snarkLoopPiece_17_11_eq_false hp hdiv_pos hdiv_le i).symm.trans hi)

/-- For every `p ≥ 44`, `snarkLoopConfig p` is not strictly volatile of period `p`, since cell
`(17, 4)` in Snark `7` remains live across the entire orbit. -/
theorem not_isStrictlyVolatile_snarkLoop {p : ℕ} (hp : 44 ≤ p) :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife (snarkLoopConfig p) p := by
  intro ⟨_, hvol⟩
  obtain ⟨_, _, _, _, _, _, hτ3_30, _⟩ := snarkParams_spec hp
  let c₀ : ℤ × ℤ := (17, 4)
  have hpiece7 : ∀ r : ℕ, r < p → snarkLoopPiece p 7 r c₀ = true := by
    intro r hr
    change rot180Around (snarkV2 p) (snarkLoopBase p 3 r) c₀ = true
    dsimp only [snarkLoopBase]
    by_cases htau : r < snarkTau3 p
    · simp only [htau, ↓reduceIte, rot180Around_configUnion, rot180Around_involutive,
        Dynamics.configUnion_apply]
      rw [bareSnarkConfig_17_4_eq_true, Bool.true_or]
    · simp only [htau, ↓reduceIte, rot180Around_involutive]
      exact reflConfig_17_4_eq_true (k := r - snarkTau3 p) (by omega)
  have hstep_true : ∀ r : ℕ, r < p →
      (Dynamics.conwayLife^[r] (snarkLoopConfig p)) c₀ = true := by
    intro r hr
    rw [conwayLife_iterate_snarkLoopPiece hp (Nat.le_of_lt hr)]
    simp only [Dynamics.configIUnion_apply, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨7, hpiece7 r hr⟩
  have hmod : ∀ t : ℕ,
      Dynamics.conwayLife^[t] (snarkLoopConfig p) =
        Dynamics.conwayLife^[t % p] (snarkLoopConfig p) := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t p, Function.iterate_add_apply]
    rw [((isFiniteOscillator_snarkLoop hp).2.periodic.mul_const (t / p)).eq]
  have hall_true : ∀ t : ℕ, (Dynamics.conwayLife^[t] (snarkLoopConfig p)) c₀ = true := by
    intro t
    rw [hmod t]
    exact hstep_true (t % p) (Nat.mod_lt t (by omega))
  have hper1 : Function.Periodic
      (fun t ↦ (Dynamics.conwayLife^[t] (snarkLoopConfig p)) c₀) 1 := by
    intro t
    dsimp only
    rw [hall_true (t + 1), hall_true t]
  have hle := (hvol c₀ ⟨0, by simpa using hall_true 0⟩).le_of_periodic (by decide : 0 < 1) hper1
  omega

/-- For every `p ≥ 43`, there exists a finite Snark-loop oscillator of `Dynamics.conwayLife` of
exact minimal period `p`. -/
theorem exists_isFiniteOscillator_snarkLoop {p : ℕ} (hp : 43 ≤ p) :
    ∃ x, Dynamics.IsFiniteOscillator Dynamics.conwayLife x p := by
  by_cases hp43 : p = 43
  · subst hp43
    exact ⟨snarkLoop43Config, isFiniteOscillator_snarkLoop43⟩
  · exact ⟨snarkLoopConfig p, isFiniteOscillator_snarkLoop (by omega)⟩

/-- Conway's Game of Life (`Dynamics.conwayLife`) is omniperiodic, realizing every finite period
`p ≥ 1` (`1 ≤ p ≤ 42` via the Gallery oscillators and `p ≥ 43` via Snark loops). -/
theorem isOmniperiodic_conwayLife : Dynamics.IsOmniperiodic Dynamics.conwayLife := by
  intro p hp
  by_cases hp42 : p ≤ 42
  · exact exists_isFiniteOscillator_gallery hp hp42
  · exact exists_isFiniteOscillator_snarkLoop (by omega)

end Papers.arxiv_2312_02799
