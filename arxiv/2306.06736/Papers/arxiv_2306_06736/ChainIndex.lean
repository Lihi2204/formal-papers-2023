module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Drucker, Itamar Zimerman, "Efficient
   Skip Connections Realization for Secure Inference on Encrypted Data", arXiv:2306.06736,
   https://arxiv.org/abs/2306.06736, DOI: https://doi.org/10.1007/978-3-031-34671-2_5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2306_06736.HomomorphicEncryption
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Tactic.NormNum

/-!
# Chain Index, Bootstrapping, Observation 1 (Skip Connections in HE), and Circuit Depth

Formalizes the leveled ciphertext chain-index model from Section 2 (`main.tex:362-367`),
Observation 1 (Observation 3.1 of [e2e], `main.tex:378-385`), the fan-out
pre-bootstrapping comparison (`main.tex:365`), and the exact correspondence with multiplicative
depth on `Cslib.Circuits.Circuit (arithSignature F)`:

- `LeveledCiphertext`: ciphertext paired with its multiplication chain index `cidx : ℕ`
  (starting at `0` for fresh ciphertexts, `main.tex:363`).
- `AlignStrategy`: the two alignment options from `main.tex:365` when combining ciphertexts with
  distinct chain indices `x > y`:
  - `bootstrapHigh`: Option (a), `ReScale(Bootstrap(c₁), y)` (output `CIdx = min x y`);
  - `rescaleLow`: Option (b), `ReScale(c₂, x)` (output `CIdx = max x y`).
- `observation_3_1_part1`, `observation_3_1_part2`, and `observation_3_1`: formalization of
  Observation 1 (`\label{obs:sc}`, `main.tex:378-385`) for a skip connection `S_f(x) = x + f(x)`.
- `fanout_prebootstrap_fewer_bootstraps`: formalization of `main.tex:365` showing that
  bootstrapping a high-`CIdx` ciphertext once before adding it to `k ≥ 2` lower-`CIdx`
  ciphertexts uses strictly fewer bootstraps (`1 < k`) than deferring bootstrapping to each output.
- `cidxInterpretation`, `leveledArithInterpretation`, and `circuitMulDepth`: exact bridge between
  leveled HE evaluation and `Cslib.Circuits.Circuit` multiplicative depth.
-/

public section

namespace Papers.arxiv_2306_06736

open Cslib.Circuits

universe u v

/-- A leveled HE ciphertext carrying its underlying ciphertext element and its multiplication chain
index (`CIdx`, `main.tex:363`). -/
@[ext]
structure LeveledCiphertext (C : Type u) where
  /-- Underlying ciphertext value in the ciphertext ring. -/
  val : C
  /-- Multiplication (modulus) chain index `CIdx`, starting at `0` for fresh ciphertexts. -/
  cidx : ℕ

namespace LeveledCiphertext

/-- A fresh ciphertext enters computation with `CIdx = 0` (`main.tex:363`). -/
@[expose] def fresh {C : Type u} (c : C) : LeveledCiphertext C :=
  ⟨c, 0⟩

@[simp] theorem fresh_val {C : Type u} (c : C) : (fresh c).val = c := rfl

@[simp] theorem fresh_cidx {C : Type u} (c : C) : (fresh c).cidx = 0 := rfl

end LeveledCiphertext

/-- A packed ciphertext additionally carrying its HElayers tile-tensor shape metadata
(`main.tex:367`, `387`). -/
@[ext]
structure TiledCiphertext (C : Type u) extends LeveledCiphertext C where
  /-- Tile-tensor shape dimensions; mismatched shapes require a reshape transformation. -/
  shape : List ℕ

/-- Resource cost of a leveled HE operation counting `ReScale` and `Bootstrap` invocations. -/
@[ext]
structure OpCost where
  /-- Number of `ReScale` operations invoked. -/
  rescales : ℕ
  /-- Number of `Bootstrap` operations invoked. -/
  bootstraps : ℕ
  deriving DecidableEq

namespace OpCost

/-- Zero operation cost. -/
@[expose] def zero : OpCost := ⟨0, 0⟩

/-- Componentwise sum of operation costs. -/
@[expose] def add (a b : OpCost) : OpCost :=
  ⟨a.rescales + b.rescales, a.bootstraps + b.bootstraps⟩

@[simp] theorem zero_rescales : zero.rescales = 0 := rfl

@[simp] theorem zero_bootstraps : zero.bootstraps = 0 := rfl

@[simp] theorem add_rescales (a b : OpCost) : (add a b).rescales = a.rescales + b.rescales := rfl

@[simp] theorem add_bootstraps (a b : OpCost) :
    (add a b).bootstraps = a.bootstraps + b.bootstraps := rfl

end OpCost

/-- The two level-alignment options from Section 2 (`main.tex:365`) for combining ciphertexts
`c₁, c₂` with unequal chain indices `x > y`:
- `bootstrapHigh` (Option a): invoke `ReScale(Bootstrap(c₁), y)` to match the lower `CIdx = y`;
- `rescaleLow` (Option b): invoke `ReScale(c₂, x)` to match the higher `CIdx = x`. -/
inductive AlignStrategy where
  /-- Option (a): bootstrap the higher-`CIdx` operand and rescale to the lower `CIdx`. -/
  | bootstrapHigh
  /-- Option (b): rescale the lower-`CIdx` operand up to the higher `CIdx`. -/
  | rescaleLow
  deriving DecidableEq

/-- Output of a leveled HE operation paired with its incurred `OpCost`. -/
@[ext]
structure LeveledOpResult (C : Type u) where
  /-- Resulting leveled ciphertext. -/
  out : LeveledCiphertext C
  /-- Rescale and bootstrap counts incurred by the operation. -/
  cost : OpCost

/-- `ReScale(c, target)`: raises a ciphertext's chain index to `target ≥ c.cidx` without changing
its underlying algebraic value. Costs `1` rescale when `c.cidx < target` and `0` when equal. -/
def rescaleCiphertext {C : Type u} (c : LeveledCiphertext C) (target : ℕ) : LeveledOpResult C where
  out := ⟨c.val, max c.cidx target⟩
  cost := if c.cidx < target then ⟨1, 0⟩ else OpCost.zero

/-- `Bootstrap(c)`: resets a ciphertext's chain index back to `0` (`main.tex:363`), costing `1`
bootstrap operation. -/
def bootstrapCiphertext {C : Type u} (c : LeveledCiphertext C) : LeveledOpResult C where
  out := ⟨c.val, 0⟩
  cost := ⟨0, 1⟩

/-- Homomorphic addition of two leveled ciphertexts under alignment strategy `s` (`main.tex:365`):
- If `c₁.cidx = c₂.cidx`, no alignment is needed (`0` rescales, `0` bootstraps).
- If `c₁.cidx ≠ c₂.cidx` and `s = .bootstrapHigh`, invokes `ReScale(Bootstrap(c_hi), min)`
  (`1` rescale, `1` bootstrap, output `CIdx = min c₁.cidx c₂.cidx`).
- If `c₁.cidx ≠ c₂.cidx` and `s = .rescaleLow`, invokes `ReScale(c_lo, max)`
  (`1` rescale, `0` bootstraps, output `CIdx = max c₁.cidx c₂.cidx`). -/
def alignAndAdd {C : Type u} [Add C] (s : AlignStrategy)
    (c₁ c₂ : LeveledCiphertext C) : LeveledOpResult C :=
  if c₁.cidx = c₂.cidx then
    ⟨⟨c₁.val + c₂.val, c₁.cidx⟩, OpCost.zero⟩
  else
    match s with
    | .bootstrapHigh => ⟨⟨c₁.val + c₂.val, min c₁.cidx c₂.cidx⟩, ⟨1, 1⟩⟩
    | .rescaleLow => ⟨⟨c₁.val + c₂.val, max c₁.cidx c₂.cidx⟩, ⟨1, 0⟩⟩

/-- Homomorphic multiplication of two leveled ciphertexts under alignment strategy `s`
(`main.tex:363`, `365`): aligns operands and adds `1` to the aligned `CIdx` with the mandatory
post-multiplication `ReScale`. -/
def alignAndMul {C : Type u} [Mul C] (s : AlignStrategy)
    (c₁ c₂ : LeveledCiphertext C) : LeveledOpResult C :=
  if c₁.cidx = c₂.cidx then
    ⟨⟨c₁.val * c₂.val, c₁.cidx + 1⟩, ⟨1, 0⟩⟩
  else
    match s with
    | .bootstrapHigh => ⟨⟨c₁.val * c₂.val, min c₁.cidx c₂.cidx + 1⟩, ⟨2, 1⟩⟩
    | .rescaleLow => ⟨⟨c₁.val * c₂.val, max c₁.cidx c₂.cidx + 1⟩, ⟨2, 0⟩⟩

@[simp] theorem alignAndAdd_val {C : Type u} [Add C] (s : AlignStrategy)
    (c₁ c₂ : LeveledCiphertext C) : (alignAndAdd s c₁ c₂).out.val = c₁.val + c₂.val := by
  unfold alignAndAdd
  split_ifs
  · rfl
  · cases s <;> rfl

@[simp] theorem alignAndMul_val {C : Type u} [Mul C] (s : AlignStrategy)
    (c₁ c₂ : LeveledCiphertext C) : (alignAndMul s c₁ c₂).out.val = c₁.val * c₂.val := by
  unfold alignAndMul
  split_ifs
  · rfl
  · cases s <;> rfl

/-- Under `.rescaleLow`, `alignAndAdd` always produces `CIdx = max c₁.cidx c₂.cidx`. -/
@[simp] theorem alignAndAdd_rescaleLow_cidx {C : Type u} [Add C] (c₁ c₂ : LeveledCiphertext C) :
    (alignAndAdd .rescaleLow c₁ c₂).out.cidx = max c₁.cidx c₂.cidx := by
  unfold alignAndAdd
  split_ifs with h
  · simp [h]
  · rfl

/-- Under `.bootstrapHigh`, `alignAndAdd` always produces `CIdx = min c₁.cidx c₂.cidx`. -/
@[simp] theorem alignAndAdd_bootstrapHigh_cidx {C : Type u} [Add C] (c₁ c₂ : LeveledCiphertext C) :
    (alignAndAdd .bootstrapHigh c₁ c₂).out.cidx = min c₁.cidx c₂.cidx := by
  unfold alignAndAdd
  split_ifs with h
  · simp [h]
  · rfl

/-- Under `.rescaleLow`, `alignAndMul` always produces `CIdx = max c₁.cidx c₂.cidx + 1`
(`main.tex:363`). -/
@[simp] theorem alignAndMul_rescaleLow_cidx {C : Type u} [Mul C] (c₁ c₂ : LeveledCiphertext C) :
    (alignAndMul .rescaleLow c₁ c₂).out.cidx = max c₁.cidx c₂.cidx + 1 := by
  unfold alignAndMul
  split_ifs with h
  · simp [h]
  · rfl

/-- Under `.bootstrapHigh`, `alignAndMul` produces `CIdx = min c₁.cidx c₂.cidx + 1`. -/
@[simp] theorem alignAndMul_bootstrapHigh_cidx {C : Type u} [Mul C] (c₁ c₂ : LeveledCiphertext C) :
    (alignAndMul .bootstrapHigh c₁ c₂).out.cidx = min c₁.cidx c₂.cidx + 1 := by
  unfold alignAndMul
  split_ifs with h
  · simp [h]
  · rfl

/-- Under `.rescaleLow`, `alignAndAdd` invokes zero bootstraps. -/
@[simp] theorem alignAndAdd_rescaleLow_bootstraps {C : Type u} [Add C]
    (c₁ c₂ : LeveledCiphertext C) :
    (alignAndAdd .rescaleLow c₁ c₂).cost.bootstraps = 0 := by
  unfold alignAndAdd
  split_ifs <;> rfl

/-- Cleartext skip connection layer `S_f(x) = x + f(x)` (`main.tex:370`, `379`). -/
@[expose] def skipConnection {α : Type u} [Add α] (f : α → α) (x : α) : α :=
  x + f x

/-- Leveled HE realization of a skip connection layer `S_f(x) = x + f(x)` under alignment
strategy `s` (`main.tex:378-385`). -/
def heSkipConnection {C : Type u} [Add C] (s : AlignStrategy)
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C) :
    LeveledOpResult C :=
  alignAndAdd s x (f x)

/-- Exact decryption preservation for `heSkipConnection` under a `CircuitHEScheme`. -/
theorem heSkipConnection_decrypt {R₁ : Type u} {R₂ : Type v} [Ring R₁] [Ring R₂]
    (S : CircuitHEScheme R₁ R₂) (s : AlignStrategy)
    (f : LeveledCiphertext R₂ → LeveledCiphertext R₂) (x : LeveledCiphertext R₂) :
    S.dec (heSkipConnection s f x).out.val = S.dec x.val + S.dec (f x).val := by
  simp only [heSkipConnection, alignAndAdd_val, map_add]

/-- **Observation 1, Part 1** (Observation 3.1 of [e2e], `main.tex:378-381`):
for a skip connection layer `S_f(x) = x + f(x)` executed under HE,
`CIdx(S_f(x)) ∈ {CIdx(x), CIdx(f(x))}`. -/
theorem observation_3_1_part1 {C : Type u} [Add C] (s : AlignStrategy)
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C) :
    (heSkipConnection s f x).out.cidx ∈ ({x.cidx, (f x).cidx} : Set ℕ) := by
  cases s with
  | bootstrapHigh =>
    simp only [heSkipConnection, alignAndAdd_bootstrapHigh_cidx, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact min_choice x.cidx (f x).cidx
  | rescaleLow =>
    simp only [heSkipConnection, alignAndAdd_rescaleLow_cidx, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact max_choice x.cidx (f x).cidx

/-- **Observation 1, Part 2a** (`main.tex:383`): whenever
`CIdx(x) ≠ CIdx(f(x))`, implementing `S_f(x) = x + f(x)` under HE invokes at least one `ReScale`
or `Bootstrap` operation. -/
theorem observation_3_1_part2_alignment_cost {C : Type u} [Add C] (s : AlignStrategy)
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C)
    (hne : x.cidx ≠ (f x).cidx) :
    0 < (heSkipConnection s f x).cost.rescales ∨
      0 < (heSkipConnection s f x).cost.bootstraps := by
  unfold heSkipConnection alignAndAdd
  simp only [hne, ↓reduceIte]
  cases s with
  | bootstrapHigh => left; exact Nat.zero_lt_one
  | rescaleLow => left; exact Nat.zero_lt_one

/-- Exact cost breakdown for Observation 1, Part 2 under Option (a) (`bootstrapHigh`): invokes
both `Bootstrap` (`1`) and `ReScale` (`1`). -/
theorem observation_3_1_bootstrapHigh_cost {C : Type u} [Add C]
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C)
    (hne : x.cidx ≠ (f x).cidx) :
    (heSkipConnection .bootstrapHigh f x).cost = ⟨1, 1⟩ := by
  unfold heSkipConnection alignAndAdd
  simp only [hne, ↓reduceIte]

/-- Exact cost breakdown for Observation 1, Part 2 under Option (b) (`rescaleLow`): invokes
`ReScale` (`1`) and `0` `Bootstrap` operations. -/
theorem observation_3_1_rescaleLow_cost {C : Type u} [Add C]
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C)
    (hne : x.cidx ≠ (f x).cidx) :
    (heSkipConnection .rescaleLow f x).cost = ⟨1, 0⟩ := by
  unfold heSkipConnection alignAndAdd
  simp only [hne, ↓reduceIte]

/-- **Observation 1, Part 2b** (`main.tex:383`): under Option (b)
(`rescaleLow`), the skip connection elevates the lower-`CIdx` branch by the chain-index gap
`|CIdx(x) - CIdx(f(x))| = Nat.dist (CIdx x) (CIdx (f x))`. In particular, whenever
`CIdx(f(x)) < CIdx(x)` (for example after bootstrapping inside `f`), the skip connection increases
the post-layer chain index from `CIdx(f(x))` by `|CIdx(x) - CIdx(f(x))|`. -/
theorem observation_3_1_part2_depth_increase {C : Type u} [Add C]
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C) :
    (heSkipConnection .rescaleLow f x).out.cidx =
      min x.cidx (f x).cidx + Nat.dist x.cidx (f x).cidx := by
  rw [heSkipConnection, alignAndAdd_rescaleLow_cidx]
  unfold Nat.dist
  omega

/-- Post-layer depth increase specialization of `observation_3_1_part2_depth_increase`: when
`CIdx(f(x)) ≤ CIdx(x)`, adding the skip connection under `.rescaleLow` increases `CIdx(f(x))` by
`Nat.dist x.cidx (f x).cidx = x.cidx - (f x).cidx`. -/
theorem observation_3_1_part2_post_layer_increase {C : Type u} [Add C]
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C)
    (hle : (f x).cidx ≤ x.cidx) :
    (heSkipConnection .rescaleLow f x).out.cidx =
      (f x).cidx + Nat.dist x.cidx (f x).cidx := by
  rw [observation_3_1_part2_depth_increase, min_eq_right hle]

/-- Combined **Observation 1** (Observation 3.1 of [e2e], `main.tex:378-385`):
parts 1 and 2 together. -/
theorem observation_3_1 {C : Type u} [Add C] (s : AlignStrategy)
    (f : LeveledCiphertext C → LeveledCiphertext C) (x : LeveledCiphertext C) :
    (heSkipConnection s f x).out.cidx ∈ ({x.cidx, (f x).cidx} : Set ℕ) ∧
      (x.cidx ≠ (f x).cidx →
        (0 < (heSkipConnection s f x).cost.rescales ∨
          0 < (heSkipConnection s f x).cost.bootstraps) ∧
        (heSkipConnection .rescaleLow f x).out.cidx =
          min x.cidx (f x).cidx + Nat.dist x.cidx (f x).cidx) :=
  ⟨observation_3_1_part1 s f x, fun hne ↦
    ⟨observation_3_1_part2_alignment_cost s f x hne,
      observation_3_1_part2_depth_increase f x⟩⟩

/-- Total bootstrap count when pre-bootstrapping one high-`CIdx` ciphertext `c₁` once before adding
it to `k` lower-`CIdx` ciphertexts (`main.tex:365`): invokes exactly `1` bootstrap (if `k > 0`) or
`1` upfront bootstrap. -/
def fanoutPreBootstrapCount {C : Type u} (c₁ : LeveledCiphertext C) : ℕ :=
  (bootstrapCiphertext c₁).cost.bootstraps

/-- Total bootstrap count when deferring bootstrapping to each of `k` additions of `c₁` with
lower-`CIdx` ciphertexts `ys : Fin k → LeveledCiphertext C` (each result inherits `c₁.cidx` and
must be bootstrapped individually, `main.tex:365`). -/
def fanoutDeferredBootstrapCount {C : Type u} [Add C] {k : ℕ}
    (c₁ : LeveledCiphertext C) (ys : Fin k → LeveledCiphertext C) : ℕ :=
  ∑ i : Fin k, (bootstrapCiphertext (alignAndAdd .rescaleLow c₁ (ys i)).out).cost.bootstraps

/-- Fan-out pre-bootstrapping theorem (`main.tex:365`): when a high-`CIdx` ciphertext `c₁` is added
to `k ≥ 2` lower-`CIdx` ciphertexts `ys`, bootstrapping `c₁` once in advance (`1` bootstrap) uses
strictly fewer bootstraps than deferring bootstrapping to each of the `k` results (`k` bootstraps).
-/
theorem fanout_prebootstrap_fewer_bootstraps {C : Type u} [Add C] {k : ℕ} (hk : 2 ≤ k)
    (c₁ : LeveledCiphertext C) (ys : Fin k → LeveledCiphertext C) :
    fanoutPreBootstrapCount c₁ < fanoutDeferredBootstrapCount c₁ ys := by
  have hpre : fanoutPreBootstrapCount c₁ = 1 := rfl
  have hdef : fanoutDeferredBootstrapCount c₁ ys = k := by
    simp [fanoutDeferredBootstrapCount, bootstrapCiphertext]
  omega

/-- Tile-tensor reshape cost (`main.tex:367`, `387`): `0` when both ciphertexts have the same tile
tensor shape, and `1` otherwise. -/
def tileReshapeCost {C : Type u} (c₁ c₂ : TiledCiphertext C) : ℕ :=
  if c₁.shape = c₂.shape then 0 else 1

/-- Matching tile-tensor shapes incur zero reshape transformations (`main.tex:367`, `387`). -/
theorem tileReshapeCost_eq_zero_of_eq {C : Type u} {c₁ c₂ : TiledCiphertext C}
    (h : c₁.shape = c₂.shape) : tileReshapeCost c₁ c₂ = 0 := by
  simp [tileReshapeCost, h]

/-- Mismatched tile-tensor shapes require a reshape transformation (`main.tex:367`). -/
theorem tileReshapeCost_eq_one_of_ne {C : Type u} {c₁ c₂ : TiledCiphertext C}
    (h : c₁.shape ≠ c₂.shape) : tileReshapeCost c₁ c₂ = 1 := by
  simp [tileReshapeCost, h]

/-! ### Bridge to `Cslib.Circuits` Arithmetic Circuits and Multiplicative Depth -/

/-- Interpretation of `Cslib.Circuits.arithSignature F` tracking exact chain indices (`CIdx`,
`main.tex:363`): additions take `max`, multiplications take `max + 1`, and constants have `0`. -/
def cidxInterpretation (F : Type u) : Interpretation (arithSignature F) ℕ
  | .add, x => max (x 0) (x 1)
  | .mul, x => max (x 0) (x 1) + 1
  | .const _, _ => 0

@[simp] theorem cidxInterpretation_add (F : Type u) (x : Fin 2 → ℕ) :
    cidxInterpretation F .add x = max (x 0) (x 1) := by rfl

@[simp] theorem cidxInterpretation_mul (F : Type u) (x : Fin 2 → ℕ) :
    cidxInterpretation F .mul x = max (x 0) (x 1) + 1 := by rfl

@[simp] theorem cidxInterpretation_const (F : Type u) (c : F) (x : Fin 0 → ℕ) :
    cidxInterpretation F (.const c) x = 0 := by rfl

/-- Interpretation of `Cslib.Circuits.arithSignature R₁` on leveled ciphertexts
`LeveledCiphertext R₂` using Option (b) (`rescaleLow`) alignment (`main.tex:363`, `365`). -/
def leveledArithInterpretation {R₁ : Type u} {R₂ : Type v} [Add R₂] [Mul R₂] (enc : R₁ → R₂) :
    Interpretation (arithSignature R₁) (LeveledCiphertext R₂)
  | .add, x => (alignAndAdd .rescaleLow (x 0) (x 1)).out
  | .mul, x => (alignAndMul .rescaleLow (x 0) (x 1)).out
  | .const c, _ => LeveledCiphertext.fresh (enc c)

/-- The `cidx` projection is a `Cslib.Circuits.Homomorphism` from leveled HE evaluation to
`cidxInterpretation`. -/
def leveledCidxHom {R₁ : Type u} {R₂ : Type v} [Add R₂] [Mul R₂] (enc : R₁ → R₂) :
    Homomorphism (leveledArithInterpretation enc) (cidxInterpretation R₁) where
  map := LeveledCiphertext.cidx
  homomorphic op input := by
    cases op with
    | add => simp [leveledArithInterpretation, cidxInterpretation]
    | mul => simp [leveledArithInterpretation, cidxInterpretation]
    | const c => simp [leveledArithInterpretation, cidxInterpretation]

/-- Decryption composed with `LeveledCiphertext.val` is a `Cslib.Circuits.Homomorphism` from
leveled HE circuit evaluation to plaintext arithmetic evaluation. -/
def leveledDecryptHom {R₁ : Type u} {R₂ : Type v} [Ring R₁] [Ring R₂]
    (S : CircuitHEScheme R₁ R₂) :
    Homomorphism (leveledArithInterpretation S.enc) (arithInterpretation R₁) where
  map c := S.dec c.val
  homomorphic op input := by
    cases op with
    | add =>
      simp only [leveledArithInterpretation, alignAndAdd_val, map_add,
        arithInterpretation, arithInterpretationWith_add, Function.comp_apply]
    | mul =>
      simp only [leveledArithInterpretation, alignAndMul_val, map_mul,
        arithInterpretation, arithInterpretationWith_mul, Function.comp_apply]
    | const c =>
      simp only [leveledArithInterpretation, LeveledCiphertext.fresh_val, S.dec_enc,
        arithInterpretation, arithInterpretationWith_const, id_eq]

/-- Output chain indices of an arithmetic circuit starting from fresh inputs (`CIdx = 0`). -/
def circuitOutputMulDepths {F : Type u} {n m : ℕ} (c : Circuit (arithSignature F) n m) :
    Fin m → ℕ :=
  c.eval (cidxInterpretation F) (fun _ ↦ 0)

/-- Evaluation formula for `circuitOutputMulDepths`. -/
theorem circuitOutputMulDepths_apply {F : Type u} {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (j : Fin m) :
    circuitOutputMulDepths c j = c.eval (cidxInterpretation F) (fun _ ↦ 0) j := by rfl

/-- Multiplicative depth of an arithmetic circuit `c : Circuit (arithSignature F) n m`, defined as
the maximum output chain index when all inputs start fresh at `CIdx = 0` (`main.tex:363`). -/
def circuitMulDepth {F : Type u} {n m : ℕ} (c : Circuit (arithSignature F) n m) : ℕ :=
  Fin.foldl m (fun d j ↦ max d (circuitOutputMulDepths c j)) 0

/-- For a single-output arithmetic circuit, `circuitMulDepth` equals its unique output's depth. -/
theorem circuitMulDepth_fin1 {F : Type u} {n : ℕ} (c : Circuit (arithSignature F) n 1) :
    circuitMulDepth c = circuitOutputMulDepths c 0 := by
  simp [circuitMulDepth, Fin.foldl_succ]

/-- Evaluating any arithmetic circuit `c` on leveled ciphertexts produces outputs whose chain
indices match `c.eval (cidxInterpretation R₁)` exactly. -/
theorem eval_leveledArith_cidx {R₁ : Type u} {R₂ : Type v} [Add R₂] [Mul R₂] (enc : R₁ → R₂)
    {n m : ℕ} (c : Circuit (arithSignature R₁) n m) (xs : Fin n → LeveledCiphertext R₂)
    (j : Fin m) :
    (c.eval (leveledArithInterpretation enc) xs j).cidx =
      c.eval (cidxInterpretation R₁) (fun i ↦ (xs i).cidx) j :=
  congrFun (c.map_eval (leveledCidxHom enc) xs) j

/-- On fresh encrypted inputs (`CIdx = 0`), every output ciphertext of an arithmetic circuit `c`
decrypts to the cleartext circuit evaluation and carries chain index `circuitOutputMulDepths c j`.
-/
theorem eval_leveledArith_fresh_correct {R₁ : Type u} {R₂ : Type v} [Ring R₁] [Ring R₂]
    (S : CircuitHEScheme R₁ R₂) {n m : ℕ} (c : Circuit (arithSignature R₁) n m)
    (x : Fin n → R₁) (j : Fin m) :
    S.dec (c.eval (leveledArithInterpretation S.enc)
        (fun i ↦ LeveledCiphertext.fresh (S.enc (x i))) j).val =
      c.eval (arithInterpretation R₁) x j ∧
    (c.eval (leveledArithInterpretation S.enc)
        (fun i ↦ LeveledCiphertext.fresh (S.enc (x i))) j).cidx =
      circuitOutputMulDepths c j := by
  constructor
  · have h := congrFun (c.map_eval (leveledDecryptHom S)
      (fun i ↦ LeveledCiphertext.fresh (S.enc (x i)))) j
    have hcomp : (leveledDecryptHom S).map ∘
        (fun i ↦ LeveledCiphertext.fresh (S.enc (x i))) = x := by
      funext i
      exact S.dec_enc (x i)
    rw [hcomp] at h
    exact h
  · simpa [circuitOutputMulDepths] using
      eval_leveledArith_cidx S.enc c (fun i ↦ LeveledCiphertext.fresh (S.enc (x i))) j

private theorem fin_foldl_max_le {m : ℕ} (f : Fin m → ℕ) {acc b : ℕ}
    (hacc : acc ≤ b) (hf : ∀ j, f j ≤ b) :
    Fin.foldl m (fun d j ↦ max d (f j)) acc ≤ b := by
  induction m generalizing acc with
  | zero => simpa using hacc
  | succ m ih =>
    rw [Fin.foldl_succ]
    exact ih (fun j ↦ f j.succ) (max_le hacc (hf 0)) (fun j ↦ hf j.succ)

private theorem le_fin_foldl_max_acc {m : ℕ} (f : Fin m → ℕ) (acc : ℕ) :
    acc ≤ Fin.foldl m (fun d j ↦ max d (f j)) acc := by
  induction m generalizing acc with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Fin.foldl_succ]
    exact le_trans (le_max_left _ _) (ih (fun j ↦ f j.succ) _)

private theorem le_fin_foldl_max {m : ℕ} (f : Fin m → ℕ) (acc : ℕ) (j : Fin m) :
    f j ≤ Fin.foldl m (fun d i ↦ max d (f i)) acc := by
  induction m generalizing acc with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [Fin.foldl_succ]
    refine Fin.cases ?_ ?_ j
    · exact le_trans (le_max_right _ _) (le_fin_foldl_max_acc (fun i ↦ f i.succ) _)
    · intro k
      exact ih (fun i ↦ f i.succ) _ k

/-- Each output wire's multiplicative depth is bounded by `circuitMulDepth c`. -/
theorem circuitOutputMulDepths_le_mulDepth {F : Type u} {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (j : Fin m) :
    circuitOutputMulDepths c j ≤ circuitMulDepth c :=
  le_fin_foldl_max (circuitOutputMulDepths c) 0 j

/-- Characterization of `circuitMulDepth c ≤ d`: every output wire has multiplicative depth `≤ d`.
-/
theorem circuitMulDepth_le_iff {F : Type u} {n m : ℕ} (c : Circuit (arithSignature F) n m)
    {d : ℕ} : circuitMulDepth c ≤ d ↔ ∀ j, circuitOutputMulDepths c j ≤ d := by
  constructor
  · intro h j
    exact le_trans (circuitOutputMulDepths_le_mulDepth c j) h
  · intro h
    exact fin_foldl_max_le (circuitOutputMulDepths c) (Nat.zero_le d) h

/-- Pure wiring circuits have multiplicative depth `0`. -/
theorem circuitMulDepth_wiring {F : Type u} {n m : ℕ} (select : Fin m → Fin n) :
    circuitMulDepth (Circuit.wiring (arithSignature F) select) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [circuitMulDepth_le_iff]
  intro _
  simp [circuitOutputMulDepths, Circuit.eval_wiring]

private theorem trace_cidx_le_wireDepths {F : Type u} {n g : ℕ}
    (p : Program (arithSignature F) n g) (w : Wire n g) :
    p.trace (cidxInterpretation F) (fun _ ↦ 0) w ≤ p.wireDepths w := by
  induction w using p.wire_induction with
  | input _ =>
    simp [Program.trace_input, Program.wireDepths_input]
  | gate k ih =>
    rw [Program.trace_gate, Program.wireDepths_gateWire]
    have hline : p.depths k =
        (p.lines k).depth (Wire.elim (fun _ ↦ 0) p.depths) := by
      clear ih
      induction p with
      | empty => exact Fin.elim0 k
      | gate q line ihp =>
        refine Fin.lastCases ?_ ?_ k
        · rw [Program.depths_gate_last, Program.lines_gate_last]
          unfold Line.depth
          simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
            Program.wireDepths]
          congr 2
          funext depth idx
          congr 1
          exact (Program.wireDepths_gate_castSucc q line (line.wires idx)).symm
        · intro j
          rw [Program.depths_gate_castSucc, Program.lines_gate_castSucc]
          have h := ihp j
          rw [h]
          unfold Line.depth
          simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply]
          congr 2
          funext depth idx
          congr 1
          exact (Program.wireDepths_gate_castSucc q line ((q.lines j).wires idx)).symm
    rw [hline]
    have harg : ∀ a, p.trace (cidxInterpretation F) (fun _ ↦ 0) ((p.lines k).wires a) + 1 ≤
        (p.lines k).depth (Wire.elim (fun _ ↦ 0) p.depths) := by
      intro a
      have h1 : p.wireDepths ((p.lines k).wires a) + 1 ≤
          (p.lines k).depth (Wire.elim (fun _ ↦ 0) p.depths) := by
        unfold Line.depth
        apply Nat.succ_le_succ
        exact le_fin_foldl_max (fun i ↦ Wire.elim (fun _ ↦ 0) p.depths ((p.lines k).wires i)) 0 a
      exact le_trans (Nat.succ_le_succ (ih a)) h1
    rcases hl : p.lines k with ⟨op, wires⟩
    rw [hl] at harg
    dsimp only at harg ⊢
    cases op with
    | add =>
      simp only [cidxInterpretation_add, max_le_iff]
      have h0 := harg 0
      have h1 := harg 1
      omega
    | mul =>
      simp only [cidxInterpretation_mul]
      have h0 := harg 0
      have h1 := harg 1
      omega
    | const c =>
      simp only [cidxInterpretation_const, Nat.zero_le]

/-- Multiplicative depth of any arithmetic circuit never exceeds its standard circuit depth
`Cslib.Circuits.Circuit.depth`. -/
theorem circuitMulDepth_le_depth {F : Type u} {n m : ℕ} (c : Circuit (arithSignature F) n m) :
    circuitMulDepth c ≤ c.depth := by
  rw [circuitMulDepth_le_iff]
  intro j
  exact le_trans (trace_cidx_le_wireDepths c.program (c.outputs j))
    (c.outputDepths_le_depth j)

private theorem trace_cidx_shift_le {F : Type u} {n g : ℕ}
    (p : Program (arithSignature F) n g) (u v : Fin n → ℕ) (k : ℕ)
    (huv : ∀ i, u i ≤ v i + k) (w : Wire n g) :
    p.trace (cidxInterpretation F) u w ≤ p.trace (cidxInterpretation F) v w + k := by
  induction w using p.wire_induction with
  | input i =>
    simpa [Program.trace_input] using huv i
  | gate idx ih =>
    rw [Program.trace_gate, Program.trace_gate]
    rcases hl : p.lines idx with ⟨op, wires⟩
    rw [hl] at ih
    dsimp only at ih ⊢
    cases op with
    | add =>
      simp only [cidxInterpretation_add]
      have h0 := ih 0
      have h1 := ih 1
      omega
    | mul =>
      simp only [cidxInterpretation_mul]
      have h0 := ih 0
      have h1 := ih 1
      omega
    | const c =>
      simp only [cidxInterpretation_const, Nat.zero_le]

/-- Multiplicative depth is subadditive under `Cslib.Circuits.Circuit.comp`. -/
theorem circuitMulDepth_comp_le {F : Type u} {n m p : ℕ}
    (d : Circuit (arithSignature F) m p) (c : Circuit (arithSignature F) n m) :
    circuitMulDepth (d.comp c) ≤ circuitMulDepth c + circuitMulDepth d := by
  rw [circuitMulDepth_le_iff]
  intro j
  rw [circuitOutputMulDepths_apply, Circuit.eval_comp]
  have hshift := trace_cidx_shift_le d.program (c.eval (cidxInterpretation F) (fun _ ↦ 0))
    (fun _ ↦ 0) (circuitMulDepth c) (fun i ↦ by
      simpa [circuitOutputMulDepths_apply] using circuitOutputMulDepths_le_mulDepth c i)
    (d.outputs j)
  have hd : d.program.trace (cidxInterpretation F) (fun _ ↦ 0) (d.outputs j) ≤
      circuitMulDepth d := by
    have h0 := circuitOutputMulDepths_le_mulDepth d j
    rw [circuitOutputMulDepths_apply] at h0
    exact h0
  change d.program.trace (cidxInterpretation F)
      (c.eval (cidxInterpretation F) (fun _ ↦ 0)) (d.outputs j) ≤
    circuitMulDepth c + circuitMulDepth d
  omega

/-- Non-vacuity witness for Observation 1: on `polynomialMaskScheme ℤ`, a
residual block `f` raising `CIdx` from `1` to `4` satisfies `CIdx(x) ≠ CIdx(f x)`, triggers
strict alignment cost under both strategies, and raises the lower-`CIdx` branch by `|1 - 4| = 3`
under `.rescaleLow`. -/
theorem observation_3_1_nonvacuous :
    let x : LeveledCiphertext (Polynomial ℤ) := ⟨(polynomialMaskScheme ℤ).enc 7, 1⟩
    let f : LeveledCiphertext (Polynomial ℤ) → LeveledCiphertext (Polynomial ℤ) :=
      fun c ↦ ⟨c.val * c.val, c.cidx + 3⟩
    (heSkipConnection .rescaleLow f x).out.cidx = 4 ∧
      (heSkipConnection .bootstrapHigh f x).out.cidx = 1 ∧
      (heSkipConnection .rescaleLow f x).cost = ⟨1, 0⟩ ∧
      (heSkipConnection .bootstrapHigh f x).cost = ⟨1, 1⟩ ∧
      (polynomialMaskScheme ℤ).dec (heSkipConnection .rescaleLow f x).out.val = 56 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [heSkipConnection_decrypt, map_mul, (polynomialMaskScheme ℤ).dec_enc]
  norm_num

end Papers.arxiv_2306_06736
