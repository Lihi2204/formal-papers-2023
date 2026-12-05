module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Definitions for Trigonometric-Transformation Substitution Box Design (`arXiv:2311.16107`)

Core mathematical definitions formalizing the substitution box (S-box) cryptographic evaluation
criteria, piecewise trigonometric chaotic map, literal Algorithm 01, and concrete `8 × 8` S-box
tables from Kashif Ishaq and Awais Ahmed Qarni, *An Innovative Design of Substitution Box Using
Trigonometric Transformation* (`arXiv:2311.16107`).

All general definitions are built on canonical upstream carriers from `Cslib`, `CslibFrontier`,
and `Mathlib`:
* `Cslib.BitString` (`Fin n → Bool`) and `Cslib.BooleanFunction` (`BitString n → Bool`),
* `Cslib.BitString.equivFin` for LSB-first indexing `BitString n ≃ Fin (2 ^ n)`,
* `Cslib.BitString.fourierCoeff`, `Cslib.BitString.signVal`, and `Cslib.BitString.dotProduct`
  for Walsh–Hadamard spectral analysis, nonlinearity, and linear approximation probability,
* `Cslib.BitString.influence` and `Cslib.BitString.totalInfluence` for the Strict Avalanche
  Criterion (SAC) and Bit Independence Criterion (BIC-SAC),
* `Cslib.BitString.subsetMobius` for Algebraic Normal Form (ANF) and algebraic degree over
  `ZMod 2`.

## Main definitions

* `SBox`, `sboxCoord`, `sboxComponent`: vectorial Boolean functions (`m × n` S-boxes) and their
  coordinate / linear component Boolean functions.
* `fixedPoints`, `oppositeFixedPoints`: fixed points `S x = x` and opposite fixed points
  `S x = !x` of a square S-box.
* `walshSum`, `maxWalshAbs`, `boolNonlinearity`, `coordNonlinearity`, `avgCoordNonlinearity`,
  `vectorialNonlinearity`: Walsh–Hadamard spectrum and Boolean / vectorial nonlinearity.
* `linearBias`, `maxNontrivialWalsh`, `linearApproxProb`: Linear Approximation Probability (LAP).
* `sacCount`, `sacEntry`, `avgSac`, `bicSacEntry`, `avgBicSac`, `bicNlEntry`: Strict Avalanche
  Criterion (SAC) and Bit Independence Criterion (BIC-SAC, BIC-NL).
* `ddtEntry`, `differentialUniformity`, `differentialApproxProb`: Differential Distribution Table
  (DDT), differential uniformity, and Differential Approximation Probability (DAP).
* `anfCoeff`, `algebraicDegree`, `anfNonzeroCount`: Algebraic Normal Form over `ZMod 2`.
* `trigChaoticMap`, `algorithm01Step`, `algorithm01Output`: piecewise trigonometric chaotic map
  and literal Algorithm 01 from `paper.md`.
* `initialSBoxTable`, `initialSBoxByte`, `initialSBox`, `aesSBoxTable`, `aesSBoxByte`, `aesSBox`,
  `paperSacTable`, `paperBicSacTable`, `paperNlValues`: concrete `8 × 8` S-box and reported
  evaluation tables.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Finset

/-! ### Vectorial Boolean functions (S-boxes) -/

/-- An `m × n` substitution box (vectorial Boolean function) mapping `m`-bit inputs to `n`-bit
outputs (`paper.md`, Introduction). -/
abbrev SBox (m n : ℕ) : Type := BitString m → BitString n

/-- The `j`-th output coordinate Boolean function `x ↦ (S x) j` of an `m × n` S-box `S`. -/
@[expose] def sboxCoord {m n : ℕ} (S : SBox m n) (j : Fin n) : BooleanFunction m :=
  fun x ↦ S x j

/-- Coordinate evaluation of `sboxCoord`. -/
@[simp] theorem sboxCoord_apply {m n : ℕ} (S : SBox m n) (j : Fin n) (x : BitString m) :
    sboxCoord S j x = S x j := rfl

/-- The linear component Boolean function `x ↦ b ⬝ᵥ S x` selected by output mask `b`. -/
@[expose] def sboxComponent {m n : ℕ} (S : SBox m n) (b : BitString n) : BooleanFunction m :=
  fun x ↦ b ⬝ᵥ S x

/-- Evaluation of `sboxComponent`. -/
@[simp] theorem sboxComponent_apply {m n : ℕ} (S : SBox m n) (b : BitString n) (x : BitString m) :
    sboxComponent S b x = b ⬝ᵥ S x := rfl

/-- The `j`-th coordinate function equals the component function for the `j`-th basis mask. -/
theorem sboxComponent_single {m n : ℕ} (S : SBox m n) (j : Fin n) :
    sboxComponent S (Pi.single j true) = sboxCoord S j := by
  funext x
  simp only [sboxComponent, sboxCoord, single_dotProduct]
  cases S x j <;> rfl

/-- Convert a byte-indexed lookup function `Fin (2 ^ m) → Fin (2 ^ n)` to an `m × n` S-box via
the canonical LSB-first equivalence `Cslib.BitString.equivFin`. -/
@[expose] def sboxOfFin {m n : ℕ} (f : Fin (2 ^ m) → Fin (2 ^ n)) : SBox m n :=
  fun x ↦ (BitString.equivFin n).symm (f (BitString.equivFin m x))

/-- Pointwise evaluation of `sboxOfFin`. -/
theorem sboxOfFin_apply {m n : ℕ} (f : Fin (2 ^ m) → Fin (2 ^ n)) (x : BitString m) :
    sboxOfFin f x = (BitString.equivFin n).symm (f (BitString.equivFin m x)) := rfl

/-- Convert an `m × n` S-box to a `Fin (2 ^ m) → Fin (2 ^ n)` lookup table. -/
@[expose] def finOfSBox {m n : ℕ} (S : SBox m n) : Fin (2 ^ m) → Fin (2 ^ n) :=
  fun i ↦ BitString.equivFin n (S ((BitString.equivFin m).symm i))

/-- Converting from `Fin` to `SBox` and back recovers the lookup function. -/
@[simp] theorem finOfSBox_sboxOfFin {m n : ℕ} (f : Fin (2 ^ m) → Fin (2 ^ n)) :
    finOfSBox (sboxOfFin f) = f := by
  funext i
  simp [finOfSBox, sboxOfFin]

/-- Converting from `SBox` to `Fin` and back recovers the S-box. -/
@[simp] theorem sboxOfFin_finOfSBox {m n : ℕ} (S : SBox m n) :
    sboxOfFin (finOfSBox S) = S := by
  funext x
  simp [finOfSBox, sboxOfFin]

/-- `sboxOfFin f` is bijective if and only if `f` is bijective. -/
theorem sboxOfFin_bijective_iff {m n : ℕ} (f : Fin (2 ^ m) → Fin (2 ^ n)) :
    Function.Bijective (sboxOfFin f) ↔ Function.Bijective f := by
  change Function.Bijective
      ((BitString.equivFin n).symm ∘ (f ∘ BitString.equivFin m)) ↔ Function.Bijective f
  rw [Equiv.comp_bijective, Equiv.bijective_comp]

/-! ### Fixed points and opposite fixed points (Section c) -/

/-- The finite set of fixed points `{x | S x = x}` of a square `n × n` S-box `S`. -/
def fixedPoints {n : ℕ} (S : SBox n n) : Finset (BitString n) :=
  univ.filter fun x ↦ S x = x

/-- Membership in `fixedPoints S`. -/
@[simp] theorem mem_fixedPoints {n : ℕ} {S : SBox n n} {x : BitString n} :
    x ∈ fixedPoints S ↔ S x = x := by
  simp [fixedPoints]

/-- The finite set of opposite fixed points `{x | S x = fun i ↦ !x i}` of a square S-box `S`. -/
def oppositeFixedPoints {n : ℕ} (S : SBox n n) : Finset (BitString n) :=
  univ.filter fun x ↦ S x = fun i ↦ !x i

/-- Membership in `oppositeFixedPoints S`. -/
@[simp] theorem mem_oppositeFixedPoints {n : ℕ} {S : SBox n n} {x : BitString n} :
    x ∈ oppositeFixedPoints S ↔ S x = fun i ↦ !x i := by
  simp [oppositeFixedPoints]

/-! ### Walsh–Hadamard spectrum, nonlinearity, and LAP (Introduction, Sections b & f) -/

/-- The integer Walsh–Hadamard coefficient
`W_f(a) = ∑ x : BitString n, (-1) ^ (f x ^^ (a ⬝ᵥ x))` of a Boolean function `f` at mask `a`. -/
def walshSum {n : ℕ} (f : BooleanFunction n) (a : BitString n) : ℤ :=
  ∑ x : BitString n, if f x ^^ (a ⬝ᵥ x) then (-1 : ℤ) else 1

/-- The maximum absolute Walsh–Hadamard coefficient `max_{a} |W_f(a)|` of a Boolean function `f`. -/
def maxWalshAbs {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (univ.image fun a : BitString n ↦ (walshSum f a).natAbs).max' (univ_nonempty.image _)

/-- The Boolean nonlinearity `NL(f) = 2 ^ (n - 1) - max_{a} |W_f(a)| / 2` (for `n ≥ 1`, equal to
the minimum Hamming distance from `f` to all affine Boolean functions). -/
def boolNonlinearity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  2 ^ (n - 1) - maxWalshAbs f / 2

/-- Nonlinearity of the `j`-th output coordinate function of an `m × n` S-box. -/
def coordNonlinearity {m n : ℕ} (S : SBox m n) (j : Fin n) : ℕ :=
  boolNonlinearity (sboxCoord S j)

/-- Arithmetic mean of the `n` coordinate nonlinearities of an `m × n` S-box. -/
noncomputable def avgCoordNonlinearity {m n : ℕ} (S : SBox m n) : ℝ :=
  (∑ j : Fin n, (coordNonlinearity S j : ℝ)) / (n : ℝ)

/-- Vectorial nonlinearity of an `m × n` S-box (`n ≥ 1`): the minimum Boolean nonlinearity over
all nonzero linear component functions `x ↦ b ⬝ᵥ S x`. -/
def vectorialNonlinearity {m n : ℕ} (hn : 1 ≤ n) (S : SBox m n) : ℕ :=
  let masks : Finset (BitString n) := univ.filter (· ≠ 0)
  have hne : masks.Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ true, ?_⟩
    simp only [masks, mem_filter, mem_univ, true_and, ne_eq]
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  (masks.image fun b ↦ boolNonlinearity (sboxComponent S b)).min' (hne.image _)

/-- The linear approximation bias `|#{x | a ⬝ᵥ x = b ⬝ᵥ S x} / 2^m - 1/2|` for input mask `a`
and output mask `b`. -/
noncomputable def linearBias {m n : ℕ} (S : SBox m n) (a : BitString m) (b : BitString n) : ℝ :=
  |((#{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} : ℝ) / (2 : ℝ) ^ m) - (1 : ℝ) / 2|

/-- The maximum nontrivial Walsh–Hadamard magnitude `max_{a ≠ 0, b ≠ 0} |W_{b · S}(a)|`. -/
def maxNontrivialWalsh {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : SBox m n) : ℕ :=
  let pairs : Finset (BitString m × BitString n) :=
    (univ.filter (· ≠ 0)) ×ˢ (univ.filter (· ≠ 0))
  have hne : pairs.Nonempty := by
    refine ⟨(Pi.single ⟨0, hm⟩ true, Pi.single ⟨0, hn⟩ true), ?_⟩
    simp only [pairs, mem_product, mem_filter, mem_univ, true_and, ne_eq]
    constructor <;> intro h
    · have h0 := congrFun h ⟨0, hm⟩; simp at h0
    · have h0 := congrFun h ⟨0, hn⟩; simp at h0
  (pairs.image fun p ↦ (walshSum (sboxComponent S p.2) p.1).natAbs).max' (hne.image _)

/-- The Linear Approximation Probability (LAP) of an `m × n` S-box (`m, n ≥ 1`),
`max_{a ≠ 0, b ≠ 0} |#{x | a ⬝ᵥ x = b ⬝ᵥ S x} / 2^m - 1/2|` (Section f). -/
noncomputable def linearApproxProb {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : SBox m n) : ℝ :=
  (maxNontrivialWalsh hm hn S : ℝ) / (2 : ℝ) ^ (m + 1)

/-! ### Strict Avalanche Criterion (SAC) and Bit Independence Criterion (BIC) (Sections d & e) -/

/-- Number of `m`-bit inputs `x` where flipping input bit `i` flips output bit `j` of `S`. -/
def sacCount {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) : ℕ :=
  #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x}

/-- The `(i, j)` entry of the Strict Avalanche Criterion (SAC) dependence matrix: the probability
that flipping input bit `i` flips output bit `j`, defined directly as the Boolean coordinate
influence `Cslib.BitString.influence` of `i` on the `j`-th output bit of `S`. -/
noncomputable def sacEntry {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) : ℝ :=
  Cslib.BitString.influence i (fun x ↦ signVal (sboxCoord S j x))

/-- Average SAC value across all `m * n` input/output bit pairs. -/
noncomputable def avgSac {m n : ℕ} (S : SBox m n) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, sacEntry S i j) / ((m * n : ℕ) : ℝ)

/-- Number of pairs `(i, x)` where flipping input bit `i` changes `S(x)_j ⊕ S(x)_k`. -/
def bicSacCount {m n : ℕ} (S : SBox m n) (j k : Fin n) : ℕ :=
  if j = k then 0
  else ∑ i : Fin m,
    #{x : BitString m |
      (sboxCoord S j (Function.update x i (!x i)) ^^
        sboxCoord S k (Function.update x i (!x i))) ≠
        (sboxCoord S j x ^^ sboxCoord S k x)}

/-- The `(j, k)` entry of the BIC-SAC matrix (Section e, Fig. 7): `0` on the diagonal `j = k`,
and the average over all `m` single-bit input flips of the avalanche probability of `S_j ⊕ S_k`,
defined directly via `Cslib.BitString.totalInfluence`. -/
noncomputable def bicSacEntry {m n : ℕ} (S : SBox m n) (j k : Fin n) : ℝ :=
  if j = k then 0
  else Cslib.BitString.totalInfluence
    (fun x ↦ signVal (sboxCoord S j x ^^ sboxCoord S k x)) / (m : ℝ)

/-- Off-diagonal average of the BIC-SAC matrix (for `n ≥ 2`, dividing by `n * (n - 1)`). -/
@[irreducible] noncomputable def avgBicSac {m n : ℕ} (S : SBox m n) : ℝ :=
  (∑ j : Fin n, ∑ k : Fin n, bicSacEntry S j k) / ((n * (n - 1) : ℕ) : ℝ)

/-- The `(j, k)` entry of the BIC-NL matrix: `0` for `j = k`, else
`boolNonlinearity (S_j ⊕ S_k)`. -/
def bicNlEntry {m n : ℕ} (S : SBox m n) (j k : Fin n) : ℕ :=
  if j = k then 0 else boolNonlinearity (fun x ↦ sboxCoord S j x ^^ sboxCoord S k x)

/-! ### Differential Distribution Table (DDT) and DAP (Introduction, Section g) -/

/-- Entry `(dx, dy)` of the Differential Distribution Table (DDT): the number of inputs `x`
such that `S(x) ⊕ S(x ⊕ dx) = dy`. -/
def ddtEntry {m n : ℕ} (S : SBox m n) (dx : BitString m) (dy : BitString n) : ℕ :=
  #{x : BitString m | S x + S (x + dx) = dy}

/-- Differential uniformity `δ(S) = max_{dx ≠ 0, dy} DDT(dx, dy)` of an `m × n` S-box (`m ≥ 1`). -/
def differentialUniformity {m n : ℕ} (hm : 1 ≤ m) (S : SBox m n) : ℕ :=
  let pairs : Finset (BitString m × BitString n) := (univ.filter (· ≠ 0)) ×ˢ univ
  have hne : pairs.Nonempty := by
    refine ⟨(Pi.single ⟨0, hm⟩ true, 0), ?_⟩
    simp only [pairs, mem_product, mem_filter, mem_univ, true_and, and_true, ne_eq]
    intro h
    have h0 := congrFun h ⟨0, hm⟩
    simp at h0
  (pairs.image fun p ↦ ddtEntry S p.1 p.2).max' (hne.image _)

/-- Differential Approximation Probability `DAP(S) = δ(S) / 2^m` (Section g). -/
noncomputable def differentialApproxProb {m n : ℕ} (hm : 1 ≤ m) (S : SBox m n) : ℝ :=
  (differentialUniformity hm S : ℝ) / (2 : ℝ) ^ m

/-! ### Algebraic Normal Form (ANF) and Algebraic Degree (Introduction) -/

/-- The coefficient of the monomial `∏_{i ∈ T} x_i` in the Algebraic Normal Form (ANF) of `f`
over `ZMod 2`, defined via `Cslib.BitString.subsetMobius`. -/
def anfCoeff {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) : ZMod 2 :=
  Cslib.BitString.subsetMobius (fun U ↦ bitVal (ZMod 2) (f (fun i ↦ decide (i ∈ U)))) T

/-- Standard algebraic degree of a Boolean function `f`: the maximum cardinality `#T` over
monomials `T` with nonzero ANF coefficient `anfCoeff f T ≠ 0` (and `0` for the zero function). -/
def algebraicDegree {n : ℕ} (f : BooleanFunction n) : ℕ :=
  let supp : Finset (Finset (Fin n)) := univ.filter fun T ↦ anfCoeff f T ≠ 0
  if h : supp.Nonempty then (supp.image Finset.card).max' (h.image _) else 0

/-- Count of nonzero ANF monomial coefficients `#{T | anfCoeff f T ≠ 0}` (matching the prose
description of ANF coefficient count in the paper's Introduction). -/
def anfNonzeroCount {n : ℕ} (f : BooleanFunction n) : ℕ :=
  #{T : Finset (Fin n) | anfCoeff f T ≠ 0}

/-! ### Piecewise Trigonometric Chaotic Map and Literal Algorithm 01 -/

/-- The piecewise trigonometric chaotic map proposed in `paper.md`
(Section *Proposed Approach for S-Box Design*, lines 36–44):
`T_A(x) = 0.52 + x + sin(A * x) ^ 2` for `x < 0.5`, and `1.5 + A / 2 - tan(x)` otherwise. -/
noncomputable def trigChaoticMap (A x : ℝ) : ℝ :=
  if x < 1 / 2 then
    (52 : ℝ) / 100 + x + Real.sin (A * x) ^ 2
  else
    (3 : ℝ) / 2 + A / 2 - Real.tan x

/-- Single output byte produced by line 69 (`X ← MOD(Round(Xa * B, 0), 256)`) of literal
Algorithm 01 (`paper.md`, lines 56–73). -/
noncomputable def algorithm01Byte (xa B : ℝ) : Fin 256 :=
  ⟨(round (xa * B) % 256).toNat, by
    have h0 : (0 : ℤ) ≤ round (xa * B) % 256 := Int.emod_nonneg _ (by decide)
    have hlt : round (xa * B) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

/-- Output array `S : Fin 256 → Fin 256` produced by executing literal Algorithm 01
(`paper.md`, lines 56–73), in which `Loc` increments from `0` to
`255` while `Xa` and `B` are never updated inside the `WHILE` loop. -/
noncomputable def algorithm01Output (xa B : ℝ) : Fin 256 → Fin 256 :=
  fun _ ↦ algorithm01Byte xa B

/-! ### Concrete `Initial S-Box`, AES S-Box, and Reported Evaluation Tables -/

/-- Verbatim 256-entry `Initial S-Box` table from `paper.md`
(lines 175–195, read row by row in 16×16 order). -/
@[expose] def initialSBoxTable : List ℕ :=
  [  90, 125, 131, 229,  72, 224, 159,  94, 251,  75, 198, 134, 194,  22,   0,  96,
    123, 223, 184, 139,  79,  65, 190, 176, 221, 187, 147, 234, 255, 105,  78, 186,
    191, 231,   6,  41,  48, 197, 178, 100, 136, 200, 166,  17,  66,  93,  59, 216,
     87, 172, 133,  10,  51, 157, 246,  21, 103, 126,  67, 189, 161, 168, 237, 236,
     61,  88, 104,  54,  99,  95, 179, 114,  81, 233, 116,  39, 217,  77, 146,  69,
     16, 204, 111, 218, 177, 155, 115, 253, 112, 199, 106, 152,  30,  80, 244,  20,
    148,  37, 240,  57, 135, 108,  45,  83, 193,  49, 130, 248,  18,  91, 205, 174,
    232, 144, 128,  11, 109, 127,  31, 206, 230,  19,  44,  26,  84, 141, 165,  97,
      9, 219, 211,  55, 110,  38,  74,  28, 208,  33,  56, 150,  62, 122, 167,  42,
    215, 242, 137, 118,  92,  50, 202, 196, 183, 163, 169,  14, 188, 214, 192, 124,
    254, 250, 252,  52,  15, 132, 207,  63,  23, 173, 113, 195, 235, 247,   7, 241,
     58,  64,   4, 119, 162,   8, 154, 101,  89, 243,  27,  40,  46, 149,  71,  24,
    145, 143, 175,  60, 117,   3, 164,  32, 129, 182,   1, 203,  70, 170,  85, 120,
    220, 171,  53,  76, 209, 156,   5, 140,  43,  13, 151, 153,  29,  98, 226, 245,
    185, 121, 239,   2, 225, 102,  73, 201, 181, 212, 142,  86, 213, 238,  35,  47,
    107,  34, 158,  68,  25, 210,  12,  36, 227, 160, 138, 249, 228,  82, 222, 180 ]

/-- Explicit inverse table of `initialSBoxTable`. -/
@[expose] def initialSBoxInvTable : List ℕ :=
  [  14, 202, 227, 197, 178, 214,  34, 174, 181, 128,  51, 115, 246, 217, 155, 164,
     80,  43, 108, 121,  95,  55,  13, 168, 191, 244, 123, 186, 135, 220,  92, 118,
    199, 137, 241, 238, 247,  97, 133,  75, 187,  35, 143, 216, 122, 102, 188, 239,
     36, 105, 149,  52, 163, 210,  67, 131, 138,  99, 176,  46, 195,  64, 140, 167,
    177,  21,  44,  58, 243,  79, 204, 190,   4, 230, 134,   9, 211,  77,  30,  20,
     93,  72, 253, 103, 124, 206, 235,  48,  65, 184,   0, 109, 148,  45,   7,  69,
     15, 127, 221,  68,  39, 183, 229,  56,  66,  29,  90, 240, 101, 116, 132,  82,
     88, 170,  71,  86,  74, 196, 147, 179, 207, 225, 141,  16, 159,   1,  57, 117,
    114, 200, 106,   2, 165,  50,  11, 100,  40, 146, 250,  19, 215, 125, 234, 193,
    113, 192,  78,  26,  96, 189, 139, 218,  91, 219, 182,  85, 213,  53, 242,   6,
    249,  60, 180, 153, 198, 126,  42, 142,  61, 154, 205, 209,  49, 169, 111, 194,
     23,  84,  38,  70, 255, 232, 201, 152,  18, 224,  31,  25, 156,  59,  22,  32,
    158, 104,  12, 171, 151,  37,  10,  89,  41, 231, 150, 203,  81, 110, 119, 166,
    136, 212, 245, 130, 233, 236, 157, 144,  47,  76,  83, 129, 208,  24, 254,  17,
      5, 228, 222, 248, 252,   3, 120,  33, 112,  73,  27, 172,  63,  62, 237, 226,
     98, 175, 145, 185,  94, 223,  54, 173, 107, 251, 161,   8, 162,  87, 160,  28 ]

/-- Byte lookup function `Fin 256 → Fin 256` for `Initial S-Box`. -/
@[expose] def initialSBoxByte (x : Fin 256) : Fin 256 :=
  ⟨initialSBoxTable.getD x.val 0 % 256, Nat.mod_lt _ (by decide)⟩

/-- Byte lookup function `Fin 256 → Fin 256` for the inverse of `Initial S-Box`. -/
@[expose] def initialSBoxInvByte (y : Fin 256) : Fin 256 :=
  ⟨initialSBoxInvTable.getD y.val 0 % 256, Nat.mod_lt _ (by decide)⟩

/-- The paper's `Initial S-Box` as an `8 × 8` vectorial Boolean function `SBox 8 8`. -/
@[expose] def initialSBox : SBox 8 8 :=
  sboxOfFin initialSBoxByte

/-- Pointwise evaluation of `initialSBox` via `initialSBoxByte`. -/
theorem initialSBox_apply (x : BitString 8) :
    initialSBox x = (BitString.equivFin 8).symm (initialSBoxByte (BitString.equivFin 8 x)) := rfl

/-- Standard FIPS-197 AES S-box lookup table (used as a benchmark reference for nonlinearity
`112 > 109.5`, refuting the paper's Conclusion claim of optimality at `109.5`). -/
@[expose] def aesSBoxTable : List ℕ :=
  [  99, 124, 119, 123, 242, 107, 111, 197,  48,   1, 103,  43, 254, 215, 171, 118,
    202, 130, 201, 125, 250,  89,  71, 240, 173, 212, 162, 175, 156, 164, 114, 192,
    183, 253, 147,  38,  54,  63, 247, 204,  52, 165, 229, 241, 113, 216,  49,  21,
      4, 199,  35, 195,  24, 150,   5, 154,   7,  18, 128, 226, 235,  39, 178, 117,
      9, 131,  44,  26,  27, 110,  90, 160,  82,  59, 214, 179,  41, 227,  47, 132,
     83, 209,   0, 237,  32, 252, 177,  91, 106, 203, 190,  57,  74,  76,  88, 207,
    208, 239, 170, 251,  67,  77,  51, 133,  69, 249,   2, 127,  80,  60, 159, 168,
     81, 163,  64, 143, 146, 157,  56, 245, 188, 182, 218,  33,  16, 255, 243, 210,
    205,  12,  19, 236,  95, 151,  68,  23, 196, 167, 126,  61, 100,  93,  25, 115,
     96, 129,  79, 220,  34,  42, 144, 136,  70, 238, 184,  20, 222,  94,  11, 219,
    224,  50,  58,  10,  73,   6,  36,  92, 194, 211, 172,  98, 145, 149, 228, 121,
    231, 200,  55, 109, 141, 213,  78, 169, 108,  86, 244, 234, 101, 122, 174,   8,
    186, 120,  37,  46,  28, 166, 180, 198, 232, 221, 116,  31,  75, 189, 139, 138,
    112,  62, 181, 102,  72,   3, 246,  14,  97,  53,  87, 185, 134, 193,  29, 158,
    225, 248, 152,  17, 105, 217, 142, 148, 155,  30, 135, 233, 206,  85,  40, 223,
    140, 161, 137,  13, 191, 230,  66, 104,  65, 153,  45,  15, 176,  84, 187,  22 ]

/-- Explicit inverse table of the FIPS-197 AES S-box. -/
@[expose] def aesSBoxInvTable : List ℕ :=
  [  82,   9, 106, 213,  48,  54, 165,  56, 191,  64, 163, 158, 129, 243, 215, 251,
    124, 227,  57, 130, 155,  47, 255, 135,  52, 142,  67,  68, 196, 222, 233, 203,
     84, 123, 148,  50, 166, 194,  35,  61, 238,  76, 149,  11,  66, 250, 195,  78,
      8,  46, 161, 102,  40, 217,  36, 178, 118,  91, 162,  73, 109, 139, 209,  37,
    114, 248, 246, 100, 134, 104, 152,  22, 212, 164,  92, 204,  93, 101, 182, 146,
    108, 112,  72,  80, 253, 237, 185, 218,  94,  21,  70,  87, 167, 141, 157, 132,
    144, 216, 171,   0, 140, 188, 211,  10, 247, 228,  88,   5, 184, 179,  69,   6,
    208,  44,  30, 143, 202,  63,  15,   2, 193, 175, 189,   3,   1,  19, 138, 107,
     58, 145,  17,  65,  79, 103, 220, 234, 151, 242, 207, 206, 240, 180, 230, 115,
    150, 172, 116,  34, 231, 173,  53, 133, 226, 249,  55, 232,  28, 117, 223, 110,
     71, 241,  26, 113,  29,  41, 197, 137, 111, 183,  98,  14, 170,  24, 190,  27,
    252,  86,  62,  75, 198, 210, 121,  32, 154, 219, 192, 254, 120, 205,  90, 244,
     31, 221, 168,  51, 136,   7, 199,  49, 177,  18,  16,  89,  39, 128, 236,  95,
     96,  81, 127, 169,  25, 181,  74,  13,  45, 229, 122, 159, 147, 201, 156, 239,
    160, 224,  59,  77, 174,  42, 245, 176, 200, 235, 187,  60, 131,  83, 153,  97,
     23,  43,   4, 126, 186, 119, 214,  38, 225, 105,  20,  99,  85,  33,  12, 125 ]

/-- Byte lookup function for the FIPS-197 AES S-box. -/
@[expose] def aesSBoxByte (x : Fin 256) : Fin 256 :=
  ⟨aesSBoxTable.getD x.val 0 % 256, Nat.mod_lt _ (by decide)⟩

/-- Byte lookup function for the inverse of the FIPS-197 AES S-box. -/
@[expose] def aesSBoxInvByte (y : Fin 256) : Fin 256 :=
  ⟨aesSBoxInvTable.getD y.val 0 % 256, Nat.mod_lt _ (by decide)⟩

/-- The FIPS-197 AES S-box as an `8 × 8` vectorial Boolean function `SBox 8 8`. -/
@[expose] def aesSBox : SBox 8 8 :=
  sboxOfFin aesSBoxByte

/-- Pointwise evaluation of `aesSBox` via `aesSBoxByte`. -/
theorem aesSBox_apply (x : BitString 8) :
    aesSBox x = (BitString.equivFin 8).symm (aesSBoxByte (BitString.equivFin 8 x)) := rfl

/-- The eight coordinate nonlinearity values reported in Table 3 of the paper
(`paper.md`, line 99). -/
@[expose] def paperNlValues (j : Fin 8) : ℕ :=
  ([106, 106, 106, 106, 106, 108, 106, 108]).getD j.val 0

/-- The 8×8 SAC table reported in Section d of the paper (`paper.md`, lines 108–118), scaled
by `10000` as exact integers. -/
@[expose] def paperSacTableScaled : List (List ℕ) :=
  [ [4375, 5156, 5313, 4531, 4531, 5313, 5313, 5000],
    [5156, 4219, 5000, 4688, 4688, 4844, 5156, 5313],
    [5469, 5469, 4688, 5313, 5469, 5469, 4531, 5313],
    [5156, 5313, 5938, 4844, 5313, 5156, 5313, 4531],
    [4531, 5469, 5000, 5000, 5000, 5469, 5469, 5156],
    [4531, 5156, 5156, 5000, 5156, 5000, 5781, 5469],
    [4688, 5625, 5469, 5000, 5625, 4531, 5156, 4375],
    [4844, 4375, 4531, 4531, 5313, 5938, 4531, 5469] ]

/-- Real-valued `(r, c)` entry of the reported SAC table in Section d
(`paper.md`, lines 108–118). -/
noncomputable def paperSacTable (r c : Fin 8) : ℝ :=
  (((paperSacTableScaled.getD r.val []).getD c.val 0 : ℕ) : ℝ) / 10000

/-- The 8×8 BIC-SAC table reported in Fig. 7 of the paper (`paper.md`, lines 129–143), scaled
by `10000` as exact integers. -/
@[expose] def paperBicSacTableScaled : List (List ℕ) :=
  [ [   0, 5273, 5156, 4980, 5039, 5176, 5234, 5000],
    [5273,    0, 5000, 5137, 4727, 4980, 5215, 5020],
    [5156, 5000,    0, 4844, 5020, 4844, 5078, 4922],
    [4980, 5137, 4844,    0, 5176, 5000, 5254, 4883],
    [5039, 4727, 5020, 5176,    0, 5156, 5000, 5254],
    [5176, 4980, 4844, 5000, 5156,    0, 5156, 5117],
    [5234, 5215, 5078, 5254, 5000, 5156,    0, 5195],
    [5000, 5020, 4922, 4883, 5254, 5117, 5195,    0] ]

/-- Real-valued `(j, k)` entry of the reported BIC-SAC table in Fig. 7
(`paper.md`, lines 129–143). -/
noncomputable def paperBicSacTable (j k : Fin 8) : ℝ :=
  (((paperBicSacTableScaled.getD j.val []).getD k.val 0 : ℕ) : ℝ) / 10000

/-! ### Semantic API lemmas for core definitions -/

/-- Explicit sum expansion for `walshSum`. -/
theorem walshSum_eq_sum {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    walshSum f a = ∑ x : BitString n, if f x ^^ (a ⬝ᵥ x) then (-1 : ℤ) else 1 := by
  rfl

/-- Every Walsh–Hadamard magnitude is bounded above by `maxWalshAbs f`. -/
theorem natAbs_walshSum_le_maxWalshAbs {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    (walshSum f a).natAbs ≤ maxWalshAbs f := by
  unfold maxWalshAbs
  exact Finset.le_max' (univ.image fun x : BitString n ↦ (walshSum f x).natAbs) _
    (mem_image.mpr ⟨a, mem_univ a, rfl⟩)

/-- Some input mask attains `maxWalshAbs f`. -/
theorem exists_natAbs_walshSum_eq_maxWalshAbs {n : ℕ} (f : BooleanFunction n) :
    ∃ a : BitString n, (walshSum f a).natAbs = maxWalshAbs f := by
  unfold maxWalshAbs
  have hmem := Finset.max'_mem (univ.image fun a : BitString n ↦ (walshSum f a).natAbs)
    (univ_nonempty.image _)
  rcases mem_image.mp hmem with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Upper-bound characterization of `maxWalshAbs f`. -/
theorem maxWalshAbs_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℕ} :
    maxWalshAbs f ≤ M ↔ ∀ a : BitString n, (walshSum f a).natAbs ≤ M := by
  constructor
  · intro h a
    exact (natAbs_walshSum_le_maxWalshAbs f a).trans h
  · intro h
    obtain ⟨a, ha⟩ := exists_natAbs_walshSum_eq_maxWalshAbs f
    rw [← ha]
    exact h a

/-- Explicit subtraction formula for `boolNonlinearity`. -/
theorem boolNonlinearity_eq_sub {n : ℕ} (f : BooleanFunction n) :
    boolNonlinearity f = 2 ^ (n - 1) - maxWalshAbs f / 2 := by
  rfl

/-- `coordNonlinearity S j` equals `boolNonlinearity (sboxCoord S j)`. -/
theorem coordNonlinearity_eq {m n : ℕ} (S : SBox m n) (j : Fin n) :
    coordNonlinearity S j = boolNonlinearity (sboxCoord S j) := by
  rfl

/-- Explicit mean formula for `avgCoordNonlinearity`. -/
theorem avgCoordNonlinearity_eq {m n : ℕ} (S : SBox m n) :
    avgCoordNonlinearity S = (∑ j : Fin n, (coordNonlinearity S j : ℝ)) / (n : ℝ) := by
  rfl

/-- Every nonzero component function has nonlinearity at least `vectorialNonlinearity`. -/
theorem vectorialNonlinearity_le {m n : ℕ} (hn : 1 ≤ n) (S : SBox m n)
    {b : BitString n} (hb : b ≠ 0) :
    vectorialNonlinearity hn S ≤ boolNonlinearity (sboxComponent S b) := by
  unfold vectorialNonlinearity
  refine Finset.min'_le _ _ ?_
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, rfl⟩

/-- Some nonzero output mask attains `vectorialNonlinearity`. -/
theorem exists_vectorialNonlinearity_eq {m n : ℕ} (hn : 1 ≤ n) (S : SBox m n) :
    ∃ b : BitString n, b ≠ 0 ∧
      boolNonlinearity (sboxComponent S b) = vectorialNonlinearity hn S := by
  have hne : (univ.filter (· ≠ (0 : BitString n))).Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ true, ?_⟩
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  unfold vectorialNonlinearity
  dsimp only
  have hmem := Finset.min'_mem
    (((univ.filter (· ≠ 0) : Finset (BitString n)).image fun b ↦
      boolNonlinearity (sboxComponent S b))) (hne.image _)
  rcases mem_image.mp hmem with ⟨b, hb, hbeq⟩
  exact ⟨b, (mem_filter.mp hb).2, hbeq⟩

/-- Lower-bound characterization of `vectorialNonlinearity`. -/
theorem le_vectorialNonlinearity_iff {m n : ℕ} (hn : 1 ≤ n) {S : SBox m n} {K : ℕ} :
    K ≤ vectorialNonlinearity hn S ↔
      ∀ b : BitString n, b ≠ 0 → K ≤ boolNonlinearity (sboxComponent S b) := by
  constructor
  · intro h b hb
    exact h.trans (vectorialNonlinearity_le hn S hb)
  · intro h
    obtain ⟨b, hb, hbeq⟩ := exists_vectorialNonlinearity_eq hn S
    rw [← hbeq]
    exact h b hb

/-- Explicit formula for `linearBias`. -/
theorem linearBias_eq {m n : ℕ} (S : SBox m n) (a : BitString m) (b : BitString n) :
    linearBias S a b =
      |((#{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} : ℝ) / (2 : ℝ) ^ m) - (1 : ℝ) / 2| := by
  rfl

/-- Every nontrivial pair `(a, b)` has Walsh magnitude bounded by `maxNontrivialWalsh`. -/
theorem natAbs_walshSum_le_maxNontrivialWalsh {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : SBox m n) {a : BitString m} {b : BitString n} (ha : a ≠ 0) (hb : b ≠ 0) :
    (walshSum (sboxComponent S b) a).natAbs ≤ maxNontrivialWalsh hm hn S := by
  unfold maxNontrivialWalsh
  dsimp only
  refine Finset.le_max' _ _ ?_
  refine mem_image.mpr ⟨(a, b), ?_, rfl⟩
  simp [ha, hb]

/-- Some nontrivial pair `(a, b)` attains `maxNontrivialWalsh`. -/
theorem exists_natAbs_walshSum_eq_maxNontrivialWalsh {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : SBox m n) :
    ∃ a : BitString m, ∃ b : BitString n,
      a ≠ 0 ∧ b ≠ 0 ∧ (walshSum (sboxComponent S b) a).natAbs = maxNontrivialWalsh hm hn S := by
  have hne : ((univ.filter (· ≠ (0 : BitString m))) ×ˢ
      (univ.filter (· ≠ (0 : BitString n)))).Nonempty := by
    refine ⟨(Pi.single ⟨0, hm⟩ true, Pi.single ⟨0, hn⟩ true), ?_⟩
    simp only [mem_product, mem_filter, mem_univ, true_and, ne_eq]
    constructor <;> intro h
    · have h0 := congrFun h ⟨0, hm⟩; simp at h0
    · have h0 := congrFun h ⟨0, hn⟩; simp at h0
  unfold maxNontrivialWalsh
  dsimp only
  have hmem := Finset.max'_mem
    ((((univ.filter (· ≠ 0) : Finset (BitString m)) ×ˢ
      (univ.filter (· ≠ 0) : Finset (BitString n))).image fun p ↦
      (walshSum (sboxComponent S p.2) p.1).natAbs)) (hne.image _)
  rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
  simp only [mem_product, mem_filter, mem_univ, true_and] at hab
  exact ⟨a, b, hab.1, hab.2, heq⟩

/-- Upper-bound characterization of `maxNontrivialWalsh`. -/
theorem maxNontrivialWalsh_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {S : SBox m n} {M : ℕ} :
    maxNontrivialWalsh hm hn S ≤ M ↔
      ∀ a : BitString m, a ≠ 0 → ∀ b : BitString n, b ≠ 0 →
        (walshSum (sboxComponent S b) a).natAbs ≤ M := by
  constructor
  · intro h a ha b hb
    exact (natAbs_walshSum_le_maxNontrivialWalsh hm hn S ha hb).trans h
  · intro h
    obtain ⟨a, b, ha, hb, heq⟩ := exists_natAbs_walshSum_eq_maxNontrivialWalsh hm hn S
    rw [← heq]
    exact h a ha b hb

/-- Explicit ratio formula for `linearApproxProb`. -/
theorem linearApproxProb_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : SBox m n) :
    linearApproxProb hm hn S = (maxNontrivialWalsh hm hn S : ℝ) / (2 : ℝ) ^ (m + 1) := by
  rfl

/-- Explicit cardinality formula for `sacCount`. -/
theorem sacCount_eq {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) :
    sacCount S i j =
      #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x} := by
  rfl

/-- `sacEntry S i j` equals `Cslib.BitString.influence i (signVal ∘ sboxCoord S j)`. -/
theorem sacEntry_eq_influence {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) :
    sacEntry S i j = Cslib.BitString.influence i (fun x ↦ signVal (sboxCoord S j x)) := by
  rfl

/-- Explicit mean formula for `avgSac`. -/
theorem avgSac_eq {m n : ℕ} (S : SBox m n) :
    avgSac S = (∑ i : Fin m, ∑ j : Fin n, sacEntry S i j) / ((m * n : ℕ) : ℝ) := by
  rfl

/-- Diagonal entries of `bicSacCount` vanish. -/
@[simp] theorem bicSacCount_self {m n : ℕ} (S : SBox m n) (j : Fin n) :
    bicSacCount S j j = 0 := by
  simp [bicSacCount]

/-- Off-diagonal entries of `bicSacCount`. -/
theorem bicSacCount_of_ne {m n : ℕ} (S : SBox m n) {j k : Fin n} (hjk : j ≠ k) :
    bicSacCount S j k =
      ∑ i : Fin m, #{x : BitString m |
        (sboxCoord S j (Function.update x i (!x i)) ^^
          sboxCoord S k (Function.update x i (!x i))) ≠
          (sboxCoord S j x ^^ sboxCoord S k x)} := by
  simp [bicSacCount, hjk]

/-- Diagonal entries of `bicSacEntry` vanish. -/
@[simp] theorem bicSacEntry_self {m n : ℕ} (S : SBox m n) (j : Fin n) :
    bicSacEntry S j j = 0 := by
  simp [bicSacEntry]

/-- Off-diagonal entries of `bicSacEntry` equal normalized `Cslib.BitString.totalInfluence`. -/
theorem bicSacEntry_of_ne {m n : ℕ} (S : SBox m n) {j k : Fin n} (hjk : j ≠ k) :
    bicSacEntry S j k =
      Cslib.BitString.totalInfluence
        (fun x ↦ signVal (sboxCoord S j x ^^ sboxCoord S k x)) / (m : ℝ) := by
  simp [bicSacEntry, hjk]

/-- Explicit mean formula for `avgBicSac`. -/
theorem avgBicSac_eq {m n : ℕ} (S : SBox m n) :
    avgBicSac S =
      (∑ j : Fin n, ∑ k : Fin n, bicSacEntry S j k) / ((n * (n - 1) : ℕ) : ℝ) := by
  unfold avgBicSac
  rfl

/-- Diagonal entries of `bicNlEntry` vanish. -/
@[simp] theorem bicNlEntry_self {m n : ℕ} (S : SBox m n) (j : Fin n) :
    bicNlEntry S j j = 0 := by
  simp [bicNlEntry]

/-- Off-diagonal entries of `bicNlEntry`. -/
theorem bicNlEntry_of_ne {m n : ℕ} (S : SBox m n) {j k : Fin n} (hjk : j ≠ k) :
    bicNlEntry S j k = boolNonlinearity (fun x ↦ sboxCoord S j x ^^ sboxCoord S k x) := by
  simp [bicNlEntry, hjk]

/-- Explicit cardinality formula for `ddtEntry`. -/
theorem ddtEntry_eq {m n : ℕ} (S : SBox m n) (dx : BitString m) (dy : BitString n) :
    ddtEntry S dx dy = #{x : BitString m | S x + S (x + dx) = dy} := by
  rfl

/-- Every nontrivial DDT entry is bounded above by `differentialUniformity`. -/
theorem ddtEntry_le_differentialUniformity {m n : ℕ} (hm : 1 ≤ m) (S : SBox m n)
    {dx : BitString m} (hdx : dx ≠ 0) (dy : BitString n) :
    ddtEntry S dx dy ≤ differentialUniformity hm S := by
  unfold differentialUniformity
  dsimp only
  refine Finset.le_max' _ _ ?_
  refine mem_image.mpr ⟨(dx, dy), ?_, rfl⟩
  simp [hdx]

/-- Some nontrivial pair `(dx, dy)` attains `differentialUniformity`. -/
theorem exists_ddtEntry_eq_differentialUniformity {m n : ℕ} (hm : 1 ≤ m) (S : SBox m n) :
    ∃ dx : BitString m, ∃ dy : BitString n,
      dx ≠ 0 ∧ ddtEntry S dx dy = differentialUniformity hm S := by
  have hne : ((univ.filter (· ≠ (0 : BitString m))) ×ˢ (univ : Finset (BitString n))).Nonempty := by
    refine ⟨(Pi.single ⟨0, hm⟩ true, 0), ?_⟩
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true, ne_eq]
    intro h
    have h0 := congrFun h ⟨0, hm⟩
    simp at h0
  unfold differentialUniformity
  dsimp only
  have hmem := Finset.max'_mem
    ((((univ.filter (· ≠ 0) : Finset (BitString m)) ×ˢ (univ : Finset (BitString n))).image
      fun p ↦ ddtEntry S p.1 p.2)) (hne.image _)
  rcases mem_image.mp hmem with ⟨⟨dx, dy⟩, hdx, heq⟩
  simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hdx
  exact ⟨dx, dy, hdx, heq⟩

/-- Upper-bound characterization of `differentialUniformity`. -/
theorem differentialUniformity_le_iff {m n : ℕ} (hm : 1 ≤ m) {S : SBox m n} {D : ℕ} :
    differentialUniformity hm S ≤ D ↔
      ∀ dx : BitString m, dx ≠ 0 → ∀ dy : BitString n, ddtEntry S dx dy ≤ D := by
  constructor
  · intro h dx hdx dy
    exact (ddtEntry_le_differentialUniformity hm S hdx dy).trans h
  · intro h
    obtain ⟨dx, dy, hdx, heq⟩ := exists_ddtEntry_eq_differentialUniformity hm S
    rw [← heq]
    exact h dx hdx dy

/-- Explicit ratio formula for `differentialApproxProb`. -/
theorem differentialApproxProb_eq {m n : ℕ} (hm : 1 ≤ m) (S : SBox m n) :
    differentialApproxProb hm S = (differentialUniformity hm S : ℝ) / (2 : ℝ) ^ m := by
  rfl

/-- Explicit Möbius-transform formula for `anfCoeff`. -/
theorem anfCoeff_eq {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) :
    anfCoeff f T =
      Cslib.BitString.subsetMobius
        (fun U ↦ bitVal (ZMod 2) (f (fun i ↦ decide (i ∈ U)))) T := by
  rfl

/-- Any monomial with nonzero ANF coefficient has cardinality at most `algebraicDegree f`. -/
theorem card_le_algebraicDegree_of_anfCoeff_ne_zero {n : ℕ} {f : BooleanFunction n}
    {T : Finset (Fin n)} (hT : anfCoeff f T ≠ 0) :
    #T ≤ algebraicDegree f := by
  have hne : (univ.filter fun U : Finset (Fin n) ↦ anfCoeff f U ≠ 0).Nonempty :=
    ⟨T, mem_filter.mpr ⟨mem_univ T, hT⟩⟩
  unfold algebraicDegree
  dsimp only
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_univ T, hT⟩, rfl⟩)

/-- Upper-bound characterization of `algebraicDegree f`. -/
theorem algebraicDegree_le_of_forall {n : ℕ} {f : BooleanFunction n} {d : ℕ}
    (h : ∀ T : Finset (Fin n), anfCoeff f T ≠ 0 → #T ≤ d) :
    algebraicDegree f ≤ d := by
  unfold algebraicDegree
  dsimp only
  split_ifs with hne
  · refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    rcases mem_image.mp hk with ⟨T, hT, rfl⟩
    exact h T (mem_filter.mp hT).2
  · exact Nat.zero_le d

/-- Explicit cardinality formula for `anfNonzeroCount`. -/
theorem anfNonzeroCount_eq {n : ℕ} (f : BooleanFunction n) :
    anfNonzeroCount f = #{T : Finset (Fin n) | anfCoeff f T ≠ 0} := by
  rfl

/-- First branch of `trigChaoticMap` for `x < 1 / 2`. -/
theorem trigChaoticMap_of_lt {A x : ℝ} (hx : x < 1 / 2) :
    trigChaoticMap A x = (52 : ℝ) / 100 + x + Real.sin (A * x) ^ 2 := by
  unfold trigChaoticMap
  split_ifs with h
  · rfl
  · exact absurd hx h

/-- Second branch of `trigChaoticMap` for `1 / 2 ≤ x`. -/
theorem trigChaoticMap_of_ge {A x : ℝ} (hx : 1 / 2 ≤ x) :
    trigChaoticMap A x = (3 : ℝ) / 2 + A / 2 - Real.tan x := by
  unfold trigChaoticMap
  split_ifs with h
  · exact absurd h (not_lt.mpr hx)
  · rfl

/-- Literal Algorithm 01 writes the same byte to every index `i : Fin 256`. -/
theorem algorithm01Output_apply (xa B : ℝ) (i : Fin 256) :
    algorithm01Output xa B i = algorithm01Byte xa B := by
  rfl

/-- Explicit scaled-integer formula for `paperSacTable`. -/
theorem paperSacTable_eq (r c : Fin 8) :
    paperSacTable r c =
      (((paperSacTableScaled.getD r.val []).getD c.val 0 : ℕ) : ℝ) / 10000 := by
  rfl

/-- Explicit scaled-integer formula for `paperBicSacTable`. -/
theorem paperBicSacTable_eq (j k : Fin 8) :
    paperBicSacTable j k =
      (((paperBicSacTableScaled.getD j.val []).getD k.val 0 : ℕ) : ℝ) / 10000 := by
  rfl

end Papers.arxiv_2311_16107
