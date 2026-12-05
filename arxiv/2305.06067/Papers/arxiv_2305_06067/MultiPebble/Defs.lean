module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adri Bhattacharya, Barun Gorain, Partha
   Sarathi Mandal, "Pebble guided Treasure Hunt in Plane", arXiv:2305.06067,
   https://arxiv.org/abs/2305.06067. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2305_06067.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pebble Treasure Hunt: Regions, Sectors, Encodings, Oracle, and Automaton

Formalizes the definitions and algorithms of Section 3 (`main.tex:252-643`, Algorithms 1–7) of
Adri Bhattacharya, Barun Gorain, and Partha Sarathi Mandal,
*Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`).

## Main definitions

- `unitBox`, `upperStrip`: the unit square `B = P + [-1, 1]²` and upper strip `B'`.
- `sectorAngle`, `rightRayAngle`, `leftRayAngle`, `perpFoot`, `sectorIndex`: sector partition of
  each half-plane into `2^(k-8)` sectors of angle `θ' = π / 2^(k-8)` and orthogonal projections.
- `encodeNat`, `decodeNat`, `encodeBits`: fixed-width binary encoding/decoding of the flag bit and
  sector index `Δ`.
- `paperSquarePebbles`, `squarePebbles`, `encodingPebbles`, `useUpperRay`, `paperUseUpperRay`,
  `targetFoot`, `multiPebbleOracle`: the `k`-pebble oracle (plus the paper's unpatched Case-1 and
  Case-2 variants for formalization-note counterexamples).
- `AgentPhase`, `stepPhase`, `parseHist`, `phaseAngle`, `multiPebbleAlg`: the uniform,
  `k`-independent deterministic mobile-agent algorithm implementing `AgentMovement`, `FindBit`,
  `FindTreasure`, and `SectorTravel`.
-/

public section

namespace Papers.arxiv_2305_06067

/-! ### Regions `B` and `B'` -/

/-- The closed square `B` of half-side `1` centered at `P` (`main.tex:312`). -/
def unitBox (P : Plane) : Set Plane :=
  {q : Plane | |pointX (q - P)| ≤ 1 ∧ |pointY (q - P)| ≤ 1}

theorem mem_unitBox {P q : Plane} :
    q ∈ unitBox P ↔ |pointX (q - P)| ≤ 1 ∧ |pointY (q - P)| ≤ 1 := Iff.rfl

/-- The strip `B' = {(x, y) | 0 ≤ x ≤ 1 ∧ y > 1}` relative to `P` from Lemma `noconflict`
(`main.tex:648`). -/
def upperStrip (P : Plane) : Set Plane :=
  {q : Plane | 0 ≤ pointX (q - P) ∧ pointX (q - P) ≤ 1 ∧ 1 < pointY (q - P)}

theorem mem_upperStrip {P q : Plane} :
    q ∈ upperStrip P ↔ 0 ≤ pointX (q - P) ∧ pointX (q - P) ≤ 1 ∧ 1 < pointY (q - P) := Iff.rfl

/-! ### Sector Partition and Orthogonal Projection -/

/-- Angular width `θ' = π / 2^n` of each sector when `n = k - 8` (`main.tex:322`). -/
noncomputable def sectorAngle (n : ℕ) : ℝ := Real.pi / (2 : ℝ) ^ n

theorem sectorAngle_pos (n : ℕ) : 0 < sectorAngle n := by
  unfold sectorAngle
  positivity

theorem two_pow_mul_sectorAngle (n : ℕ) : (2 : ℝ) ^ n * sectorAngle n = Real.pi := by
  unfold sectorAngle
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

theorem sectorAngle_le_pi_div_two {n : ℕ} (hn : 1 ≤ n) : sectorAngle n ≤ Real.pi / 2 := by
  unfold sectorAngle
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) h2

theorem sectorAngle_le_pi_div_four {n : ℕ} (hn : 2 ≤ n) : sectorAngle n ≤ Real.pi / 4 := by
  unfold sectorAngle
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) h4

theorem sectorAngle_one : sectorAngle 1 = Real.pi / 2 := by
  unfold sectorAngle
  simp

/-- Compass angle of the `i`-th half-line `L_i` in the right half-plane, sweeping clockwise from
North (`π / 2`) to South (`-π / 2`). -/
noncomputable def rightRayAngle (n i : ℕ) : ℝ := Real.pi / 2 - (i : ℝ) * sectorAngle n

theorem rightRayAngle_eq (n i : ℕ) :
    rightRayAngle n i = Real.pi / 2 - (i : ℝ) * sectorAngle n := by rfl

theorem rightRayAngle_succ (n i : ℕ) :
    rightRayAngle n (i + 1) = rightRayAngle n i - sectorAngle n := by
  unfold rightRayAngle
  push_cast
  ring

theorem rightRayAngle_anti (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    rightRayAngle n j ≤ rightRayAngle n i := by
  unfold rightRayAngle
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hpos : 0 ≤ sectorAngle n := le_of_lt (sectorAngle_pos n)
  nlinarith

/-- Compass angle of the `i`-th half-line `L_i` in the left half-plane, sweeping counterclockwise
from North (`π / 2`) to South (`3π / 2`). -/
noncomputable def leftRayAngle (n i : ℕ) : ℝ := Real.pi / 2 + (i : ℝ) * sectorAngle n

theorem leftRayAngle_eq (n i : ℕ) :
    leftRayAngle n i = Real.pi / 2 + (i : ℝ) * sectorAngle n := by rfl

theorem leftRayAngle_succ (n i : ℕ) :
    leftRayAngle n (i + 1) = leftRayAngle n i + sectorAngle n := by
  unfold leftRayAngle
  push_cast
  ring

theorem leftRayAngle_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    leftRayAngle n i ≤ leftRayAngle n j := by
  unfold leftRayAngle
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hpos : 0 ≤ sectorAngle n := le_of_lt (sectorAngle_pos n)
  nlinarith

/-- Orthogonal projection (foot of the perpendicular) of `T` onto the line through `P` in compass
direction `θ`. -/
noncomputable def perpFoot (P T : Plane) (θ : ℝ) : Plane :=
  P + inner ℝ (T - P) (unitDir θ) • unitDir θ

theorem perpFoot_sub (P T : Plane) (θ : ℝ) :
    perpFoot P T θ - P = inner ℝ (T - P) (unitDir θ) • unitDir θ := by
  unfold perpFoot; abel

theorem sub_perpFoot (P T : Plane) (θ : ℝ) :
    T - perpFoot P T θ = (T - P) - inner ℝ (T - P) (unitDir θ) • unitDir θ := by
  unfold perpFoot; abel

theorem perpFoot_eq_add (P T : Plane) (θ : ℝ) :
    perpFoot P T θ = P + inner ℝ (T - P) (unitDir θ) • unitDir θ := by rfl

/-- Sector index `Δ ∈ {0, …, 2^n - 1}` containing `T` relative to `P`, computed via the polar
elevation `arcsin((y_T - y_P) / ‖T - P‖)`. -/
noncomputable def sectorIndex (n : ℕ) (P T : Plane) : ℕ :=
  let v := T - P
  let u := (Real.pi / 2 - Real.arcsin (pointY v / ‖v‖)) / sectorAngle n
  min (2 ^ n - 1) (Nat.floor u)

theorem sectorIndex_eq (n : ℕ) (P T : Plane) :
    sectorIndex n P T =
      min (2 ^ n - 1)
        (Nat.floor ((Real.pi / 2 - Real.arcsin (pointY (T - P) / ‖T - P‖)) / sectorAngle n)) := by
  rfl

theorem sectorIndex_translate (n : ℕ) (P T v : Plane) :
    sectorIndex n (P + v) (T + v) = sectorIndex n P T := by
  unfold sectorIndex
  simp [add_sub_add_right_eq_sub]

theorem sectorIndex_lt (n : ℕ) (P T : Plane) : sectorIndex n P T < 2 ^ n := by
  unfold sectorIndex
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hpos Nat.one_pos)

/-! ### Binary Encoding and Decoding -/

/-- Fixed-width `n`-bit big-endian binary representation of `Δ : ℕ`. -/
def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, Δ => encodeNat n (Δ / 2) ++ [decide (Δ % 2 = 1)]

/-- Decode a big-endian list of bits into a natural number. -/
def decodeNat (bits : List Bool) : ℕ :=
  bits.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

/-- Full binary string `μ = flag :: encodeNat n Δ` of length `n + 1` encoding the ray-selection
flag `μ₁` followed by the `n`-bit sector index `Δ`. -/
def encodeBits (n : ℕ) (flag : Bool) (Δ : ℕ) : List Bool :=
  flag :: encodeNat n Δ

@[simp]
theorem encodeNat_length (n Δ : ℕ) : (encodeNat n Δ).length = n := by
  induction n generalizing Δ with
  | zero => rfl
  | succ n ih => simp [encodeNat, ih]

@[simp]
theorem encodeBits_length (n : ℕ) (flag : Bool) (Δ : ℕ) : (encodeBits n flag Δ).length = n + 1 := by
  simp [encodeBits]

theorem encodeBits_headD (n : ℕ) (flag : Bool) (Δ : ℕ) :
    (encodeBits n flag Δ).headD false = flag := by rfl

@[simp]
theorem encodeBits_tail (n : ℕ) (flag : Bool) (Δ : ℕ) :
    (encodeBits n flag Δ).tail = encodeNat n Δ := by rfl

theorem decodeNat_append_singleton (bits : List Bool) (b : Bool) :
    decodeNat (bits ++ [b]) = 2 * decodeNat bits + if b then 1 else 0 := by
  simp [decodeNat]

/-- Decoding the `n`-bit binary encoding of any `Δ < 2^n` recovers `Δ` exactly. -/
theorem decodeNat_encodeNat {n Δ : ℕ} (hΔ : Δ < 2 ^ n) : decodeNat (encodeNat n Δ) = Δ := by
  induction n generalizing Δ with
  | zero =>
      simp only [pow_zero] at hΔ
      have : Δ = 0 := Nat.lt_one_iff.mp hΔ
      simp [encodeNat, decodeNat, this]
  | succ n ih =>
      rw [encodeNat, decodeNat_append_singleton]
      have hdiv : Δ / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        simpa [pow_succ, mul_comm] using hΔ
      rw [ih hdiv]
      have hmod : (if decide (Δ % 2 = 1) = true then 1 else 0) = Δ % 2 := by
        rcases Nat.mod_two_eq_zero_or_one Δ with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hmod]
      omega

/-! ### Case 2 (Inside Box `B`) Pebble Placements -/

/-- Intersection point `s = (q₁, q₂)` of the slope-`1` line through `(x, y)` and the slope-`-1/2`
line through `(2, 0)`. -/
noncomputable def boxPointS (x y : ℝ) : Plane :=
  mkPoint ((2 + 2 * x - 2 * y) / 3) ((2 - x + y) / 3)

/-- Shifted intersection point `s' = s + (1, 1)` on the slope-`1` line through `(x, y)` with
`y`-coordinate `q₂ + 1 ≥ 1`, lying on the slope-`-1/2` line through `h = (5, 0)`. -/
noncomputable def boxPointS' (x y : ℝ) : Plane :=
  mkPoint ((5 + 2 * x - 2 * y) / 3) ((5 - x + y) / 3)

@[simp]
theorem pointX_boxPointS' (x y : ℝ) : pointX (boxPointS' x y) = (5 + 2 * x - 2 * y) / 3 := by
  simp [boxPointS']

@[simp]
theorem pointY_boxPointS' (x y : ℝ) : pointY (boxPointS' x y) = (5 - x + y) / 3 := by
  simp [boxPointS']

/-- The paper's original Case-2 placement (`main.tex:339-364`) with `p₁ = P ± (1, 0)`, included
for formalizing the counterexamples to Lemma `Box-correct` and Lemma `Box-complex`. -/
noncomputable def paperSquarePebbles (P T : Plane) : Finset Plane := by
  classical
  let v := T - P
  let x := pointX v
  let y := pointY v
  exact if 0 ≤ x then
    if (2 - x + y) / 3 < 1 then
      {P + mkPoint 1 0, P + mkPoint 5 0, P + boxPointS' x y}
    else
      {P + mkPoint 1 0, P + mkPoint 2 0, P + boxPointS x y}
  else
    if (2 + x - y) / 3 < 1 then
      {P, P + mkPoint (-1) 0, P + mkPoint (-5) 0, P - boxPointS' (-x) (-y)}
    else
      {P, P + mkPoint (-1) 0, P + mkPoint (-2) 0, P - boxPointS (-x) (-y)}

theorem paperSquarePebbles_of_nonneg_lt {P T : Plane}
    (hx : 0 ≤ pointX (T - P)) (hq : (2 - pointX (T - P) + pointY (T - P)) / 3 < 1) :
    paperSquarePebbles P T = by
      classical
      exact {P + mkPoint 1 0, P + mkPoint 5 0,
        P + boxPointS' (pointX (T - P)) (pointY (T - P))} := by
  classical
  unfold paperSquarePebbles
  simp only [hx, hq, ↓reduceIte]

/-- The repaired Case-2 placement for `T ∈ unitBox P`: shifts `p₁` from `P ± (1, 0)` to
`P ± (3, 0)` (with `p₂ = P ± (5, 0)` and `p₃ = P ± s'`) so the southwest/northeast ray from `p₃`
to `T` never hits `p₁` prematurely, while keeping all pairwise pebble distances `≥ 1`. -/
noncomputable def squarePebbles (P T : Plane) : Finset Plane := by
  classical
  let v := T - P
  let x := pointX v
  let y := pointY v
  exact if 0 ≤ x then
    {P + mkPoint 3 0, P + mkPoint 5 0, P + boxPointS' x y}
  else
    {P, P + mkPoint (-3) 0, P + mkPoint (-5) 0, P - boxPointS' (-x) (-y)}

theorem squarePebbles_of_nonneg {P T : Plane} (hx : 0 ≤ pointX (T - P)) :
    squarePebbles P T = by
      classical
      exact {P + mkPoint 3 0, P + mkPoint 5 0,
        P + boxPointS' (pointX (T - P)) (pointY (T - P))} := by
  classical
  unfold squarePebbles
  simp only [hx, ↓reduceIte]

theorem squarePebbles_of_neg {P T : Plane} (hx : pointX (T - P) < 0) :
    squarePebbles P T = by
      classical
      exact {P, P + mkPoint (-3) 0, P + mkPoint (-5) 0,
        P - boxPointS' (-pointX (T - P)) (-pointY (T - P))} := by
  classical
  unfold squarePebbles
  simp only [not_le.mpr hx, ↓reduceIte]

theorem squarePebbles_image_add (P v : Plane) :
    (squarePebbles 0 v).image (· + P) = squarePebbles P (P + v) := by
  classical
  unfold squarePebbles
  simp only [sub_zero, add_sub_cancel_left]
  split_ifs
  · simp only [Finset.image_insert, Finset.image_singleton]
    congr 1 <;> abel_nf
  · simp only [Finset.image_insert, Finset.image_singleton]
    congr 1 <;> abel_nf

/-! ### Case 1 (Outside Box `B`) Encoding & Sector Pebbles -/

/-- Sign factor `(-1)` when encoding on the negative `x`-axis (`negSide = true`, `x_T ≥ 0`) and
`(+1)` when encoding on the positive `x`-axis (`negSide = false`, `x_T < 0`). -/
def sideSign (negSide : Bool) : ℝ :=
  if negSide then -1 else 1

@[simp]
theorem sideSign_true : sideSign true = -1 := by rfl

@[simp]
theorem sideSign_false : sideSign false = 1 := by rfl

theorem sideSign_mul_self (negSide : Bool) : sideSign negSide * sideSign negSide = 1 := by
  cases negSide <;> simp

theorem abs_sideSign (negSide : Bool) : |sideSign negSide| = 1 := by
  cases negSide <;> simp

/-- Scaled coordinate point `P + (sideSign negSide * x, sideSign negSide * y)` used in
`NonSquarePlacement`. -/
def sidePoint (P : Plane) (negSide : Bool) (x y : ℝ) : Plane :=
  P + mkPoint (sideSign negSide * x) (sideSign negSide * y)

@[simp]
theorem pointX_sidePoint (P : Plane) (negSide : Bool) (x y : ℝ) :
    pointX (sidePoint P negSide x y) = pointX P + sideSign negSide * x := by
  simp [sidePoint]

@[simp]
theorem pointY_sidePoint (P : Plane) (negSide : Bool) (x y : ℝ) :
    pointY (sidePoint P negSide x y) = pointY P + sideSign negSide * y := by
  simp [sidePoint]

theorem sidePoint_add (P v : Plane) (negSide : Bool) (x y : ℝ) :
    sidePoint P negSide x y + v = sidePoint (P + v) negSide x y := by
  ext <;> simp <;> ring

/-- The pebble encoding the `i`-th bit (`0`-indexed, corresponding to `ℓ = i + 1` in the paper) of
bit string `μ`. -/
def bitPebble (P : Plane) (negSide : Bool) (μ : List Bool) (i : ℕ) : Plane :=
  if μ.getD i false then
    sidePoint P negSide (2 * (i + 1 : ℝ) + 1) 0
  else
    sidePoint P negSide (2 * (i + 1 : ℝ) + 2) 0

theorem bitPebble_of_true {P : Plane} {negSide : Bool} {μ : List Bool} {i : ℕ}
    (h : μ.getD i false = true) :
    bitPebble P negSide μ i = sidePoint P negSide (2 * (i + 1 : ℝ) + 1) 0 := by
  unfold bitPebble; rw [h]; rfl

theorem bitPebble_of_false {P : Plane} {negSide : Bool} {μ : List Bool} {i : ℕ}
    (h : μ.getD i false = false) :
    bitPebble P negSide μ i = sidePoint P negSide (2 * (i + 1 : ℝ) + 2) 0 := by
  unfold bitPebble; rw [h]; rfl

/-- First termination pebble `p_{t₁}` at `±(4, 1)` (if `μ₁ = 1`) or `±(5, 1)` (if `μ₁ = 0`). -/
def termPebble1 (P : Plane) (negSide : Bool) (μ : List Bool) : Plane :=
  if μ.headD false then
    sidePoint P negSide 4 1
  else
    sidePoint P negSide 5 1

theorem termPebble1_of_true {P : Plane} {negSide : Bool} {μ : List Bool}
    (h : μ.headD false = true) : termPebble1 P negSide μ = sidePoint P negSide 4 1 := by
  unfold termPebble1; rw [h]; rfl

theorem termPebble1_of_false {P : Plane} {negSide : Bool} {μ : List Bool}
    (h : μ.headD false = false) : termPebble1 P negSide μ = sidePoint P negSide 5 1 := by
  unfold termPebble1; rw [h]; rfl

/-- Second termination pebble `p_{t₂}` at `±(2|μ| + 6, 0)` (if `μ₁ = 1`) or `±(2|μ| + 7, 0)`
(if `μ₁ = 0`). -/
def termPebble2 (P : Plane) (negSide : Bool) (μ : List Bool) : Plane :=
  if μ.headD false then
    sidePoint P negSide (2 * (μ.length : ℝ) + 6) 0
  else
    sidePoint P negSide (2 * (μ.length : ℝ) + 7) 0

theorem termPebble2_of_true {P : Plane} {negSide : Bool} {μ : List Bool}
    (h : μ.headD false = true) :
    termPebble2 P negSide μ = sidePoint P negSide (2 * (μ.length : ℝ) + 6) 0 := by
  unfold termPebble2; rw [h]; rfl

theorem termPebble2_of_false {P : Plane} {negSide : Bool} {μ : List Bool}
    (h : μ.headD false = false) :
    termPebble2 P negSide μ = sidePoint P negSide (2 * (μ.length : ℝ) + 7) 0 := by
  unfold termPebble2; rw [h]; rfl

/-- All encoding pebbles (`p₀` if `negSide`, `p₁, p₂, p₃`, `p_{b₁}..p_{b_m}`, `p_{t₁}`, `p_{t₂}`)
placed by `NonSquarePlacement` (`main.tex:326-334`, Algorithm 3). -/
noncomputable def encodingPebbles (P : Plane) (negSide : Bool) (μ : List Bool) : Finset Plane := by
  classical
  let base : Finset Plane :=
    {sidePoint P negSide 1 0, sidePoint P negSide 1 1, sidePoint P negSide 2 1,
     termPebble1 P negSide μ, termPebble2 P negSide μ}
  let bits : Finset Plane := (Finset.range μ.length).image (bitPebble P negSide μ)
  exact if negSide then insert P (base ∪ bits) else base ∪ bits

theorem mem_encodingPebbles_iff {P q : Plane} {negSide : Bool} {μ : List Bool} :
    q ∈ encodingPebbles P negSide μ ↔
      (negSide = true ∧ q = P) ∨
      q = sidePoint P negSide 1 0 ∨ q = sidePoint P negSide 1 1 ∨
      q = sidePoint P negSide 2 1 ∨ q = termPebble1 P negSide μ ∨
      q = termPebble2 P negSide μ ∨
      ∃ i < μ.length, bitPebble P negSide μ i = q := by
  classical
  unfold encodingPebbles
  cases negSide <;> simp

theorem encodingPebbles_card_le (P : Plane) (negSide : Bool) (μ : List Bool) :
    (encodingPebbles P negSide μ).card ≤ (if negSide then 1 else 0) + 5 + μ.length := by
  classical
  unfold encodingPebbles
  have hbase : ({sidePoint P negSide 1 0, sidePoint P negSide 1 1, sidePoint P negSide 2 1,
      termPebble1 P negSide μ, termPebble2 P negSide μ} : Finset Plane).card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hbits : ((Finset.range μ.length).image (bitPebble P negSide μ)).card ≤ μ.length :=
    Finset.card_image_le.trans (by simp)
  have hunion := (Finset.card_union_le _ _).trans (Nat.add_le_add hbase hbits)
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · omega

theorem encodingPebbles_image_add (P v : Plane) (negSide : Bool) (μ : List Bool) :
    (encodingPebbles P negSide μ).image (· + v) = encodingPebbles (P + v) negSide μ := by
  classical
  ext q
  simp only [Finset.mem_image, mem_encodingPebbles_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with ⟨hns, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨hns, rfl⟩
    · exact Or.inr (Or.inl (sidePoint_add P v negSide 1 0))
    · exact Or.inr (Or.inr (Or.inl (sidePoint_add P v negSide 1 1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sidePoint_add P v negSide 2 1))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      unfold termPebble1; split_ifs <;> exact sidePoint_add P v negSide _ _
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      unfold termPebble2; split_ifs <;> exact sidePoint_add P v negSide _ _
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, ?_⟩)))))
      unfold bitPebble; split_ifs <;> exact (sidePoint_add P v negSide _ _).symm
  · intro hq
    refine ⟨q - v, ?_, sub_add_cancel q v⟩
    rcases hq with ⟨hns, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨hns, add_sub_cancel_right P v⟩
    · exact Or.inr (Or.inl (by rw [← sidePoint_add, add_sub_cancel_right]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← sidePoint_add, add_sub_cancel_right])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← sidePoint_add, add_sub_cancel_right]))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      unfold termPebble1; split_ifs <;> rw [← sidePoint_add, add_sub_cancel_right]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      unfold termPebble2; split_ifs <;> rw [← sidePoint_add, add_sub_cancel_right]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, ?_⟩)))))
      unfold bitPebble; split_ifs <;> rw [← sidePoint_add, add_sub_cancel_right]

/-- The paper's original Case-1 flag rule (`main.tex:327, 389, 410`): selects `L_Δ` (`false`) only
when `|x_T| ≤ 1 ∧ y_T > 1`, and selects `L_{Δ+1}` (`true`) otherwise. -/
noncomputable def paperUseUpperRay (P T : Plane) : Bool := by
  classical
  let v := T - P
  exact !decide (|pointX v| ≤ 1 ∧ 1 < pointY v)

theorem paperUseUpperRay_eq_true_iff {P T : Plane} :
    paperUseUpperRay P T = true ↔ ¬ (|pointX (T - P)| ≤ 1 ∧ 1 < pointY (T - P)) := by
  classical
  unfold paperUseUpperRay
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]

/-- Repaired Case-1 flag rule: selects `L_Δ` (`false`, `μ₁ = 0`) when either
`(|x_T| ≤ 1 ∧ y_T > 1)` or `(|x_T| > 1 ∧ y_T ≤ 0)`, and selects `L_{Δ+1}` (`true`, `μ₁ = 1`)
otherwise. This guarantees `‖perpFoot - P‖ > 1` for every `k ≥ 9` and every `T ∉ unitBox P`. -/
noncomputable def useUpperRay (P T : Plane) : Bool := by
  classical
  let v := T - P
  exact !decide ((|pointX v| ≤ 1 ∧ 1 < pointY v) ∨ (1 < |pointX v| ∧ pointY v ≤ 0))

theorem useUpperRay_eq_false_iff {P T : Plane} :
    useUpperRay P T = false ↔
      (|pointX (T - P)| ≤ 1 ∧ 1 < pointY (T - P)) ∨
        (1 < |pointX (T - P)| ∧ pointY (T - P) ≤ 0) := by
  classical
  unfold useUpperRay
  simp only [Bool.not_eq_false', decide_eq_true_eq]

theorem useUpperRay_eq_true_iff {P T : Plane} :
    useUpperRay P T = true ↔
      ¬ ((|pointX (T - P)| ≤ 1 ∧ 1 < pointY (T - P)) ∨
        (1 < |pointX (T - P)| ∧ pointY (T - P) ≤ 0)) := by
  classical
  unfold useUpperRay
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]

/-- Target sector ray angle selected for `T` under `k` pebbles and the repaired flag rule. -/
noncomputable def targetRayAngle (k : ℕ) (P T : Plane) : ℝ :=
  let n := k - 8
  let Δ := sectorIndex n P T
  let val := if useUpperRay P T then Δ + 1 else Δ
  if 0 ≤ pointX (T - P) then rightRayAngle n val else leftRayAngle n val

theorem targetRayAngle_of_nonneg {k : ℕ} {P T : Plane} (hx : 0 ≤ pointX (T - P)) :
    targetRayAngle k P T =
      rightRayAngle (k - 8)
        (if useUpperRay P T then sectorIndex (k - 8) P T + 1 else sectorIndex (k - 8) P T) := by
  unfold targetRayAngle
  simp only [hx, ↓reduceIte]

theorem targetRayAngle_of_neg {k : ℕ} {P T : Plane} (hx : pointX (T - P) < 0) :
    targetRayAngle k P T =
      leftRayAngle (k - 8)
        (if useUpperRay P T then sectorIndex (k - 8) P T + 1 else sectorIndex (k - 8) P T) := by
  unfold targetRayAngle
  simp only [not_le.mpr hx, ↓reduceIte]

/-- Position of the sector pebble `p_T`: foot of the perpendicular from `T` to the selected ray
`L_Δ` or `L_{Δ+1}`. -/
noncomputable def targetFoot (k : ℕ) (P T : Plane) : Plane :=
  perpFoot P T (targetRayAngle k P T)

theorem targetFoot_eq (k : ℕ) (P T : Plane) :
    targetFoot k P T = perpFoot P T (targetRayAngle k P T) := by rfl

/-- Target ray angle under the paper's unpatched `paperUseUpperRay` rule (for the Case-1
separation counterexample). -/
noncomputable def paperTargetRayAngle (k : ℕ) (P T : Plane) : ℝ :=
  let n := k - 8
  let Δ := sectorIndex n P T
  let val := if paperUseUpperRay P T then Δ + 1 else Δ
  if 0 ≤ pointX (T - P) then rightRayAngle n val else leftRayAngle n val

theorem paperTargetRayAngle_of_nonneg {k : ℕ} {P T : Plane} (hx : 0 ≤ pointX (T - P)) :
    paperTargetRayAngle k P T =
      rightRayAngle (k - 8)
        (if paperUseUpperRay P T then sectorIndex (k - 8) P T + 1
          else sectorIndex (k - 8) P T) := by
  unfold paperTargetRayAngle
  simp only [hx, ↓reduceIte]

/-- Position of `p_T` under the paper's unpatched Case-1 rule. -/
noncomputable def paperTargetFoot (k : ℕ) (P T : Plane) : Plane :=
  perpFoot P T (paperTargetRayAngle k P T)

theorem paperTargetFoot_eq (k : ℕ) (P T : Plane) :
    paperTargetFoot k P T = perpFoot P T (paperTargetRayAngle k P T) := by rfl

/-- The complete `k`-pebble oracle (`main.tex:316-479`, Algorithms 1–3 with repaired Case-1 ray
selection and Case-2 `p₁` shift). -/
noncomputable def multiPebbleOracle (k : ℕ) (P T : Plane) : Finset Plane := by
  classical
  exact if T ∈ unitBox P then
    squarePebbles P T
  else
    let negSide := decide (0 ≤ pointX (T - P))
    let μ := encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T)
    insert (targetFoot k P T) (encodingPebbles P negSide μ)

theorem multiPebbleOracle_of_mem_unitBox {k : ℕ} {P T : Plane} (hB : T ∈ unitBox P) :
    multiPebbleOracle k P T = squarePebbles P T := by
  classical
  unfold multiPebbleOracle; simp [hB]

theorem multiPebbleOracle_of_notMem_unitBox {k : ℕ} {P T : Plane} (hB : T ∉ unitBox P) :
    multiPebbleOracle k P T = by
      classical
      exact insert (targetFoot k P T)
        (encodingPebbles P (decide (0 ≤ pointX (T - P)))
          (encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T))) := by
  classical
  unfold multiPebbleOracle; simp [hB]

/-! ### Uniform Deterministic Mobile-Agent Algorithm (`AgentMovement`, `FindBit`, `FindTreasure`,
`SectorTravel`) -/

/-- Internal finite-memory phase parsed deterministically from the agent's observation history. -/
inductive AgentPhase
  /-- Moving along the encoding `x`-axis from `P`, seeking the `(j + 1)`-th pebble after having
  skipped `skipped` earlier pebbles, having decoded `bits` so far. -/
  | seekBitPebble (j : ℕ) (skipped : ℕ) (bits : List Bool)
  /-- At the `(j + 1)`-th encoding pebble (or `p₂` in Case 2), about to move toward `p₂`/`p₃`/
  `p_{t₁}` (or `p₃ = s'`). -/
  | fromBitPebble (j : ℕ) (bits : List Bool)
  /-- At control pebble `p₂`/`p₃`/`p_{t₁}` (or `p₃ = s'`), about to move along `±(-1, -1)`. -/
  | fromControlPebble (j : ℕ) (bits : List Bool)
  /-- Moving back along the `x`-axis toward `P` after hitting `p₁` (`hitExtra = false`) or
  `p_{b₁}` then `p₁` (`hitExtra = true`). -/
  | returnToStart (j : ℕ) (bits : List Bool) (hitExtra : Bool)
  /-- Returned to `P` after termination detection with decoded bit string `bits`; moving along
  the chosen half-line `L_val`. -/
  | sectorRay (bits : List Bool)
  /-- Reached `p_T` on `L_val`; moving orthogonally into sector `S_Δ` to hit `T`. -/
  | sectorPerp (bits : List Bool)
  deriving DecidableEq

/-- Transition function updating `AgentPhase` upon receiving a non-treasure `Observation`. -/
def stepPhase : AgentPhase → Observation → AgentPhase
  | .seekBitPebble j skipped bits, _ =>
      if skipped < j then .seekBitPebble j (skipped + 1) bits
      else .fromBitPebble j bits
  | .fromBitPebble j bits, _ =>
      .fromControlPebble j bits
  | .fromControlPebble j bits, obs =>
      if obs.isStart then
        .seekBitPebble (j + 1) 0 (bits ++ [true])
      else
        .returnToStart j bits false
  | .returnToStart j bits hitExtra, obs =>
      if obs.isStart then
        if hitExtra then .sectorRay bits
        else .seekBitPebble (j + 1) 0 (bits ++ [false])
      else
        .returnToStart j bits true
  | .sectorRay bits, _ =>
      .sectorPerp bits
  | .sectorPerp bits, _ =>
      .sectorPerp bits

/-- Parse an observation history into the current `AgentPhase`. -/
def parseHist (hist : List Observation) : AgentPhase :=
  hist.foldl stepPhase (.seekBitPebble 1 0 [])

@[simp]
theorem parseHist_nil : parseHist [] = .seekBitPebble 1 0 [] := by rfl

theorem parseHist_append_singleton (hist : List Observation) (obs : Observation) :
    parseHist (hist ++ [obs]) = stepPhase (parseHist hist) obs := by
  simp [parseHist]

@[simp]
theorem stepPhase_seekBitPebble (j skipped : ℕ) (bits : List Bool) (obs : Observation) :
    stepPhase (.seekBitPebble j skipped bits) obs =
      if skipped < j then .seekBitPebble j (skipped + 1) bits else .fromBitPebble j bits := by
  rfl

@[simp]
theorem stepPhase_fromBitPebble (j : ℕ) (bits : List Bool) (obs : Observation) :
    stepPhase (.fromBitPebble j bits) obs = .fromControlPebble j bits := by rfl

@[simp]
theorem stepPhase_fromControlPebble (j : ℕ) (bits : List Bool) (obs : Observation) :
    stepPhase (.fromControlPebble j bits) obs =
      if obs.isStart then .seekBitPebble (j + 1) 0 (bits ++ [true])
      else .returnToStart j bits false := by rfl

@[simp]
theorem stepPhase_returnToStart (j : ℕ) (bits : List Bool) (hitExtra : Bool) (obs : Observation) :
    stepPhase (.returnToStart j bits hitExtra) obs =
      if obs.isStart then
        if hitExtra then .sectorRay bits else .seekBitPebble (j + 1) 0 (bits ++ [false])
      else .returnToStart j bits true := by rfl

@[simp]
theorem stepPhase_sectorRay (bits : List Bool) (obs : Observation) :
    stepPhase (.sectorRay bits) obs = .sectorPerp bits := by rfl

@[simp]
theorem stepPhase_sectorPerp (bits : List Bool) (obs : Observation) :
    stepPhase (.sectorPerp bits) obs = .sectorPerp bits := by rfl

/-- Compass direction output in each `AgentPhase`, depending only on `hasPebbleAtP` (initial
observation at `P`) and the phase parsed from `hist`. -/
noncomputable def phaseAngle (hasPebbleAtP : Bool) : AgentPhase → ℝ
  | .seekBitPebble _ _ _ =>
      if hasPebbleAtP then Real.pi else 0
  | .fromBitPebble j _ =>
      if hasPebbleAtP then -Real.arctan (1 / (2 * (j : ℝ)))
      else Real.pi - Real.arctan (1 / (2 * (j : ℝ)))
  | .fromControlPebble _ _ =>
      if hasPebbleAtP then Real.pi / 4 else Real.pi + Real.pi / 4
  | .returnToStart _ _ _ =>
      if hasPebbleAtP then 0 else Real.pi
  | .sectorRay bits =>
      let μ₁ := bits.headD false
      let n := bits.tail.length
      let Δ := decodeNat bits.tail
      let val := if μ₁ then Δ + 1 else Δ
      if hasPebbleAtP then rightRayAngle n val else leftRayAngle n val
  | .sectorPerp bits =>
      let μ₁ := bits.headD false
      let n := bits.tail.length
      let Δ := decodeNat bits.tail
      let val := if μ₁ then Δ + 1 else Δ
      if hasPebbleAtP then
        if μ₁ then rightRayAngle n val + Real.pi / 2
        else rightRayAngle n val - Real.pi / 2
      else
        if μ₁ then leftRayAngle n val - Real.pi / 2
        else leftRayAngle n val + Real.pi / 2

@[simp]
theorem phaseAngle_seekBitPebble (b : Bool) (j skipped : ℕ) (bits : List Bool) :
    phaseAngle b (.seekBitPebble j skipped bits) = if b then Real.pi else 0 := by rfl

@[simp]
theorem phaseAngle_fromBitPebble (b : Bool) (j : ℕ) (bits : List Bool) :
    phaseAngle b (.fromBitPebble j bits) =
      if b then -Real.arctan (1 / (2 * (j : ℝ)))
      else Real.pi - Real.arctan (1 / (2 * (j : ℝ))) := by rfl

@[simp]
theorem phaseAngle_fromControlPebble (b : Bool) (j : ℕ) (bits : List Bool) :
    phaseAngle b (.fromControlPebble j bits) =
      if b then Real.pi / 4 else Real.pi + Real.pi / 4 := by rfl

@[simp]
theorem phaseAngle_returnToStart (b : Bool) (j : ℕ) (bits : List Bool) (hitExtra : Bool) :
    phaseAngle b (.returnToStart j bits hitExtra) = if b then 0 else Real.pi := by rfl

theorem phaseAngle_sectorRay (b : Bool) (bits : List Bool) :
    phaseAngle b (.sectorRay bits) =
      let val := if bits.headD false then decodeNat bits.tail + 1 else decodeNat bits.tail
      if b then rightRayAngle bits.tail.length val else leftRayAngle bits.tail.length val := by rfl

theorem phaseAngle_sectorPerp (b : Bool) (bits : List Bool) :
    phaseAngle b (.sectorPerp bits) =
      let μ₁ := bits.headD false
      let n := bits.tail.length
      let val := if μ₁ then decodeNat bits.tail + 1 else decodeNat bits.tail
      if b then
        if μ₁ then rightRayAngle n val + Real.pi / 2 else rightRayAngle n val - Real.pi / 2
      else
        if μ₁ then leftRayAngle n val - Real.pi / 2 else leftRayAngle n val + Real.pi / 2 := by
  rfl

/-- The uniform, `k`-independent deterministic multi-pebble treasure-hunt algorithm combining
Algorithms 4–7 (`main.tex:486-623`). -/
noncomputable def multiPebbleAlg : Algorithm where
  nextAngle hasPebbleAtP hist := some (phaseAngle hasPebbleAtP (parseHist hist))

theorem multiPebbleAlg_nextAngle (b : Bool) (hist : List Observation) :
    multiPebbleAlg.nextAngle b hist = some (phaseAngle b (parseHist hist)) := by rfl

/-! ### Exact Trigonometric Direction Vectors for `FindBit` -/

theorem unitDir_pi_sub_arctan {a : ℝ} (ha : 0 < a) :
    unitDir (Real.pi - Real.arctan (1 / a)) =
      (1 / Real.sqrt (a ^ 2 + 1)) • mkPoint (-a) 1 := by
  have hpos : 0 < a ^ 2 + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt (a ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have h1 : 1 + (1 / a) ^ 2 = (a ^ 2 + 1) / a ^ 2 := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp
  have hsqrt : Real.sqrt (1 + (1 / a) ^ 2) = Real.sqrt (a ^ 2 + 1) / a := by
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt ha)]
  ext
  · simp only [pointX_unitDir, Real.cos_pi_sub, Real.cos_arctan, hsqrt, pointX_smul,
      pointX_mkPoint]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hsq0 : Real.sqrt (a ^ 2 + 1) ≠ 0 := ne_of_gt hsq_pos
    field_simp
  · simp only [pointY_unitDir, Real.sin_pi_sub, Real.sin_arctan, hsqrt, pointY_smul,
      pointY_mkPoint]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hsq0 : Real.sqrt (a ^ 2 + 1) ≠ 0 := ne_of_gt hsq_pos
    field_simp

theorem unitDir_neg_arctan {a : ℝ} (ha : 0 < a) :
    unitDir (-Real.arctan (1 / a)) =
      (1 / Real.sqrt (a ^ 2 + 1)) • mkPoint a (-1) := by
  have h := unitDir_pi_sub_arctan ha
  have hpi : -Real.arctan (1 / a) = (Real.pi - Real.arctan (1 / a)) - Real.pi := by ring
  rw [hpi, unitDir_sub_pi, h, ← smul_neg, mkPoint_neg]
  simp

theorem unitDir_pi_div_four_eq :
    unitDir (Real.pi / 4) = (1 / Real.sqrt 2) • mkPoint 1 1 := by
  have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext
  · simp only [pointX_unitDir, Real.cos_pi_div_four, pointX_smul, pointX_mkPoint]
    field_simp
    linarith [hsq2]
  · simp only [pointY_unitDir, Real.sin_pi_div_four, pointY_smul, pointY_mkPoint]
    field_simp
    linarith [hsq2]

theorem unitDir_pi_add_pi_div_four_eq :
    unitDir (Real.pi + Real.pi / 4) = (1 / Real.sqrt 2) • mkPoint (-1) (-1) := by
  rw [add_comm, unitDir_add_pi, unitDir_pi_div_four_eq, ← smul_neg, mkPoint_neg]

end Papers.arxiv_2305_06067

end
