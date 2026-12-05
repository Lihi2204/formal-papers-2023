module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, "Skipping Scheme for Gate-hiding
   Garbled Circuits", arXiv:2312.02514v1, https://arxiv.org/abs/2312.02514v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.Garbling.CircuitInverters
public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
public import CslibFrontier.Crypto.Game
public import Mathlib.Data.Finset.Card

/-!
# Shared Definitions for "Skipping Scheme for Gate-hiding Garbled Circuits"

This module defines the core mathematical objects of Ke Lin's *Skipping Scheme for Gate-hiding
Garbled Circuits* (`arXiv:2312.02514`), built directly on top of the canonical Bellare--Hoang--
Rogaway garbled-circuit and cryptographic game infrastructure in `Cslib` and `CslibFrontier`.

## Main definitions

* Upstream garbled-circuit bridges (`GarblingScheme`, `CircuitTopology`, `BooleanCircuit`,
  `ValidBooleanCircuit`, `topoSideInfo`, `circSideInfo`).
* Implicants and skippable wires (`IsKImplicative`, `ForcesConstant`, `IsSkippablePair`,
  `IsSameOutputSkippablePair`, `Cube`, `IsImplicant`, `IsPrimeImplicant`) corresponding to
  Definitions `def:k-implicative`, `def:skippable` (`main.tex:329-355`) and Appendix A.1
  (`main.tex:941-976`).
* Bitstring least-significant-bit and remainder projections (`lsb`, `remainder`, `main.tex:274`).
* Symmetric encryption interface (`SymCipher`) and the Plain Skipping Scheme (`PSSGate`,
  `genPSSGate`, `evalPSSGate`, `evalPSS`, `patchedEval`, `fig:pss`,
  `fig:patched_garbling_scheme`).
* Chained Skipping Scheme (`CSSPrimitives`, `CSSGate`, `cssContextStep`, `genCSSGate`,
  `evalCSSGateLiteral`, `evalCSSGateStep`, `evalCSSChain`, `eqa:css_context`,
  `eqa:css_chain`, `fig:css`).
* Simulation-based security with an auxiliary scheme (`auxSchemeAdvantage`, `AuxSchemeSecure`,
  `def:security_auxiliary_scheme`, `main.tex:640-649`).
* Concrete non-degenerate `ValidBooleanCircuit` witnesses (`and2Circuit`, `and3Circuit`,
  `xor3Circuit`, `disjTwoPairCircuit`, `uniqueSkipLeftCircuit`, `uniqueSkipRightCircuit`).
-/

public section

namespace Papers.arxiv_2312_02514

open Cslib.Crypto Cslib.Crypto.Garbling
open scoped NNReal

/-! ## Upstream Garbling Scheme Bridges (`main.tex:281-299`) -/

/-- Conventional Boolean circuit `(n, m, q, A, B, G)` (`main.tex:281-287`). -/
abbrev BooleanCircuit := Cslib.Crypto.Garbling.ConventionalCircuit

/-- Valid conventional Boolean circuit with well-formed wiring topology. -/
abbrev ValidBooleanCircuit := Cslib.Crypto.Garbling.ValidCircuit

/-- Circuit topology `(n, m, q, A, B)` forgetting gate truth tables (`main.tex:302`). -/
abbrev CircuitTopology := Cslib.Crypto.Garbling.Topo

/-- Topology side-information function `Φ_topo` (`main.tex:302`). -/
abbrev topoSideInfo := Cslib.Crypto.Garbling.phiTopo

/-- Full-circuit side-information function `Φ_circ` (`main.tex:302`). -/
abbrev circSideInfo := Cslib.Crypto.Garbling.phiCirc

/-- Bellare--Hoang--Rogaway garbling scheme `(Gb, Enc, Eval, Dec)` (`main.tex:289-299`). -/
abbrev GarblingScheme (Fn : Type) := Cslib.Crypto.Garbling.Scheme Fn

/-! ## Bitstring Projections (`main.tex:274`) -/

/-- Least significant bit `LSB(S)` of a nonempty `(α + 1)`-bit string (`main.tex:274`). -/
@[expose] def lsb {α : ℕ} (s : BitVec (α + 1)) : Bool := s.getLsbD 0

/-- Remainder bitstring `L(S)` obtained by removing the least significant bit (`main.tex:274`). -/
@[expose] def remainder {α : ℕ} (s : BitVec (α + 1)) : BitVec α :=
  BitVec.extractLsb' 1 α s

/-! ## Implicativity and Skippable Wires (`main.tex:329-355`, `941-976`) -/

/-- Evaluation of a conventional circuit `C` on an input vector `x : Fin C.n → Bool`. -/
@[expose] def evalCircuitVec (C : BooleanCircuit) (x : Fin C.n → Bool) : List Bool :=
  C.evalCirc (List.ofFn x)

/-- A function `f : (Fin n → Bool) → β` is `k`-implicative (`k < n`) if there exists a subset
`K ⊆ Fin n` of size `k` with a fixed partial assignment forcing `f` to a constant value
(`def:k-implicative`, `main.tex:329-335`). -/
@[expose] def IsKImplicative {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β) (k : ℕ) : Prop :=
  k < n ∧ ∃ (K : Finset (Fin n)) (assign : Fin n → Bool) (c : β),
    K.card = k ∧ ∀ x : Fin n → Bool, (∀ i ∈ K, x i = assign i) → f x = c

/-- A conventional Boolean circuit `C` is `k`-implicative (`def:k-implicative`). -/
@[expose] def CircuitIsKImplicative (C : BooleanCircuit) (k : ℕ) : Prop :=
  IsKImplicative (evalCircuitVec C) k

/-- Assignment pair `v = (b₀, b₁)` on input wires `(i, j)` forces `f` to a constant value `c`. -/
@[expose] def ForcesConstantWith {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β)
    (i j : Fin n) (v : Bool × Bool) (c : β) : Prop :=
  ∀ x : Fin n → Bool, x i = v.1 → x j = v.2 → f x = c

/-- Assignment pair `v` on input wires `(i, j)` forces `f` to some constant value. -/
@[expose] def ForcesConstant {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β)
    (i j : Fin n) (v : Bool × Bool) : Prop :=
  ∃ c : β, ForcesConstantWith f i j v c

/-- Two distinct input wires `(i, j)` of `f` (with `2 < n`) are *skippable* if there exist two
distinct assignment pairs `v₀ ≠ v₁ ∈ {0, 1}²` each making `f` 2-implicative
(`def:skippable`, `main.tex:352-355`). -/
@[expose] def IsSkippablePair {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β) (i j : Fin n) : Prop :=
  2 < n ∧ i ≠ j ∧ ∃ v₀ v₁ : Bool × Bool, v₀ ≠ v₁ ∧
    ForcesConstant f i j v₀ ∧ ForcesConstant f i j v₁

/-- Two distinct input wires `(i, j)` of `f` are *same-output skippable* if two distinct assignment
pairs `v₀ ≠ v₁` force `f` to the exact same constant `c` (as used by PSS/CSS ciphertexts
encrypting a single garbled output label `R`, `main.tex:374, 394, 473`). -/
@[expose] def IsSameOutputSkippablePair {n : ℕ} {β : Type*}
    (f : (Fin n → Bool) → β) (i j : Fin n) : Prop :=
  2 < n ∧ i ≠ j ∧ ∃ (v₀ v₁ : Bool × Bool) (c : β), v₀ ≠ v₁ ∧
    ForcesConstantWith f i j v₀ c ∧ ForcesConstantWith f i j v₁ c

/-- Skippable input wire pair of a conventional Boolean circuit `C`. -/
@[expose] def CircuitIsSkippablePair (C : BooleanCircuit) (i j : Fin C.n) : Prop :=
  IsSkippablePair (evalCircuitVec C) i j

/-- A product term (cube) over `n` Boolean inputs, represented as a subset of constrained wire
indices together with their required Boolean literals (Appendix A.1, `main.tex:944-976`). -/
@[ext] structure Cube (n : ℕ) where
  /-- The set of input wires appearing in the cube. -/
  wires : Finset (Fin n)
  /-- Required Boolean value on each wire (only values on `wires` are constrained). -/
  val : Fin n → Bool

/-- Input `x` satisfies cube `P` when `x` agrees with `P.val` on every wire in `P.wires`. -/
@[expose] def Cube.Satisfies {n : ℕ} (P : Cube n) (x : Fin n → Bool) : Prop :=
  ∀ i ∈ P.wires, x i = P.val i

/-- Cube `P` is a `target`-implicant of a Boolean function `f : (Fin n → Bool) → Bool` if every
input satisfying `P` evaluates `f` to `target` (`target = true` for positive implicants `𝒫₀`,
`target = false` for negative implicants `𝒫₁`, `main.tex:952-953`). -/
@[expose] def IsImplicant {n : ℕ} (f : (Fin n → Bool) → Bool) (target : Bool) (P : Cube n) :
    Prop :=
  ∀ x : Fin n → Bool, P.Satisfies x → f x = target

/-- Cube `P` is a *prime* `target`-implicant of `f` if it is a `target`-implicant and no strictly
smaller subcube of `P` is a `target`-implicant (`main.tex:950-954`). -/
@[expose] def IsPrimeImplicant {n : ℕ} (f : (Fin n → Bool) → Bool) (target : Bool) (P : Cube n) :
    Prop :=
  IsImplicant f target P ∧
    ∀ S : Finset (Fin n), S ⊂ P.wires → ¬ IsImplicant f target ⟨S, P.val⟩

/-- Cube `P` is the *unique* `target`-prime implicant covering all `target`-inputs of `f`, i.e.,
`f x = target ↔ P.Satisfies x` (corresponding to `|𝒫_b| = 1` in `fig:skippable_wires_searching`,
`main.tex:958`). -/
@[expose] def IsUniquePrimeImplicant {n : ℕ} (f : (Fin n → Bool) → Bool) (target : Bool)
    (P : Cube n) : Prop :=
  IsPrimeImplicant f target P ∧ ∀ x : Fin n → Bool, f x = target ↔ P.Satisfies x

/-! ## Symmetric Encryption Interface (`main.tex:361`) -/

/-- A symmetric-key encryption scheme `(Enc, Dec)` over key space `Key`, message space `Msg`, and
ciphertext space `CT` satisfying exact decryption correctness (`main.tex:361`). -/
structure SymCipher (Key Msg CT : Type*) where
  /-- Encryption function `Enc_k(m)`. -/
  enc : Key → Msg → CT
  /-- Decryption function `Dec_k(c)`. -/
  dec : Key → CT → Msg
  /-- Decryption recovers the plaintext under the matching key. -/
  dec_enc : ∀ k m, dec k (enc k m) = m

/-! ## Plain Skipping Scheme (`fig:pss`, `main.tex:361-411`) -/

/-- Context of a single PSS skip gate `S_{i,j}^{PSS} = (L(t₀), L(t₁), G₀, G₁)` along with its
wire pair `(i, j)` and public salt `s` (`main.tex:377, 391-395`). -/
@[ext] structure PSSGate (n α : ℕ) (Salt CT : Type*) where
  /-- First input wire index `i`. -/
  wireI : Fin n
  /-- Second input wire index `j`. -/
  wireJ : Fin n
  /-- Public salt `s^{i,j}`. -/
  salt : Salt
  /-- Remainder of the first trigger hash `L(t₀)`. -/
  rem0 : BitVec α
  /-- Remainder of the second trigger hash `L(t₁)`. -/
  rem1 : BitVec α
  /-- Ciphertext slot 0 (`G₀`). -/
  ct0 : CT
  /-- Ciphertext slot 1 (`G₁`). -/
  ct1 : CT

/-- Salt admissibility condition for PSS (`fig:pss`, `main.tex:393`): for the four wire-label
pairs `v₀, v₁` (triggering) and `v₂, v₃` (non-triggering), the hashes `t_x = H_α(s, v_x)` satisfy
`LSB(t₀) ≠ LSB(t₁)` and all four remainders `L(t_x)` are pairwise distinct. -/
structure PSSSaltValid {α : ℕ} {Salt Label : Type*}
    (H : Salt → Label × Label → BitVec (α + 1)) (s : Salt)
    (v₀ v₁ v₂ v₃ : Label × Label) : Prop where
  /-- The two triggering hashes have distinct least significant bits. -/
  lsb_ne : lsb (H s v₀) ≠ lsb (H s v₁)
  /-- All four trigger remainders are pairwise distinct. -/
  rem_injective : Function.Injective (fun idx : Fin 4 =>
    remainder (H s (![v₀, v₁, v₂, v₃] idx)))

/-- Generate a PSS skip gate for wire pair `(i, j)` with triggering label pairs `v₀, v₁` and
precomputed garbled output labels `R₀, R₁` (`fig:pss`, `main.tex:391-395`). In the paper's
same-output case `R₀ = R₁ = R`. -/
def genPSSGate {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    PSSGate n α Salt CT :=
  let b := lsb (H s v₀)
  let c0 := cipher.enc v₀ R₀
  let c1 := cipher.enc v₁ R₁
  { wireI := i
    wireJ := j
    salt := s
    rem0 := remainder (H s v₀)
    rem1 := remainder (H s v₁)
    ct0 := if b then c1 else c0
    ct1 := if b then c0 else c1 }

/-- Evaluate a single PSS skip gate on garbled input labels `X` (`fig:pss`, `main.tex:405-407`).
Returns `some R` if triggered, and `none` otherwise. -/
def evalPSSGate {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (gate : PSSGate n α Salt CT) (X : Fin n → Label) : Option Msg :=
  let v := (X gate.wireI, X gate.wireJ)
  let t := H gate.salt v
  if remainder t = gate.rem0 ∨ remainder t = gate.rem1 then
    some (cipher.dec v (if lsb t then gate.ct1 else gate.ct0))
  else
    none

/-- Evaluate a list of PSS skip gates sequentially, returning the first triggered result
(`fig:pss`, `main.tex:398-408`). -/
def evalPSS {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (gates : List (PSSGate n α Salt CT)) (X : Fin n → Label) : Option Msg :=
  gates.findSome? fun g => evalPSSGate H cipher g X

/-- Patched garbling-scheme evaluation pipeline (`fig:patched_garbling_scheme`,
`main.tex:510-533`): run `evalSS`; if it produces `some Y'`, use `Y'`, otherwise fall back to the
underlying garbled-circuit evaluation `evalGC`. -/
def patchedEval {Msg : Type*} (evalSS : Option Msg) (evalGC : Msg) : Msg :=
  evalSS.getD evalGC

/-- Projection lemmas for `genPSSGate`. -/
@[simp] theorem genPSSGate_wireI {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireI = i := by rfl

@[simp] theorem genPSSGate_wireJ {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireJ = j := by rfl

@[simp] theorem genPSSGate_salt {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).salt = s := by rfl

@[simp] theorem genPSSGate_rem0 {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).rem0 = remainder (H s v₀) := by rfl

@[simp] theorem genPSSGate_rem1 {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).rem1 = remainder (H s v₁) := by rfl

/-- Selecting the ciphertext slot indexed by `LSB(H(s, v₀))` yields `Enc_{v₀}(R₀)`. -/
theorem genPSSGate_select_v0 {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg) :
    let g := genPSSGate H cipher i j s v₀ v₁ R₀ R₁
    (if lsb (H s v₀) then g.ct1 else g.ct0) = cipher.enc v₀ R₀ := by
  dsimp only [genPSSGate]
  cases lsb (H s v₀) <;> rfl

/-- Selecting the ciphertext slot indexed by `LSB(H(s, v₁))` yields `Enc_{v₁}(R₁)` whenever
`LSB(H(s, v₀)) ≠ LSB(H(s, v₁))`. -/
theorem genPSSGate_select_v1 {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg)
    (hlsb : lsb (H s v₀) ≠ lsb (H s v₁)) :
    let g := genPSSGate H cipher i j s v₀ v₁ R₀ R₁
    (if lsb (H s v₁) then g.ct1 else g.ct0) = cipher.enc v₁ R₁ := by
  dsimp only [genPSSGate]
  cases h0 : lsb (H s v₀) <;> cases h1 : lsb (H s v₁)
  · exact absurd (h0.trans h1.symm) hlsb
  · rfl
  · rfl
  · exact absurd (h0.trans h1.symm) hlsb

/-- Triggered evaluation of a PSS gate decrypts the slot selected by `LSB(t)`. -/
theorem evalPSSGate_of_rem {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (gate : PSSGate n α Salt CT) (X : Fin n → Label)
    (htrig : remainder (H gate.salt (X gate.wireI, X gate.wireJ)) = gate.rem0 ∨
      remainder (H gate.salt (X gate.wireI, X gate.wireJ)) = gate.rem1) :
    evalPSSGate H cipher gate X =
      some (cipher.dec (X gate.wireI, X gate.wireJ)
        (if lsb (H gate.salt (X gate.wireI, X gate.wireJ)) then gate.ct1 else gate.ct0)) := by
  simp only [evalPSSGate, htrig, ↓reduceIte]

/-- Untriggered evaluation of a PSS gate returns `none`. -/
theorem evalPSSGate_of_not_rem {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (gate : PSSGate n α Salt CT) (X : Fin n → Label)
    (h0 : remainder (H gate.salt (X gate.wireI, X gate.wireJ)) ≠ gate.rem0)
    (h1 : remainder (H gate.salt (X gate.wireI, X gate.wireJ)) ≠ gate.rem1) :
    evalPSSGate H cipher gate X = none := by
  have hnot : ¬ (remainder (H gate.salt (X gate.wireI, X gate.wireJ)) = gate.rem0 ∨
      remainder (H gate.salt (X gate.wireI, X gate.wireJ)) = gate.rem1) := by
    rintro (h | h)
    · exact h0 h
    · exact h1 h
  simp only [evalPSSGate, hnot, ↓reduceIte]

@[simp] theorem evalPSS_nil {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT) (X : Fin n → Label) :
    evalPSS H cipher ([] : List (PSSGate n α Salt CT)) X = none := by rfl

@[simp] theorem evalPSS_cons {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (g : PSSGate n α Salt CT) (gs : List (PSSGate n α Salt CT)) (X : Fin n → Label) :
    evalPSS H cipher (g :: gs) X =
      match evalPSSGate H cipher g X with
      | some y => some y
      | none => evalPSS H cipher gs X := by rfl

@[simp] theorem patchedEval_some {Msg : Type*} (y evalGC : Msg) :
    patchedEval (some y) evalGC = y := by rfl

@[simp] theorem patchedEval_none {Msg : Type*} (evalGC : Msg) :
    patchedEval none evalGC = evalGC := by rfl

/-! ## Chained Skipping Scheme (`eqa:css_context`, `eqa:css_chain`, `fig:css`,
`main.tex:413-494`) -/

/-- Cryptographic primitives for CSS (`main.tex:417-446`): hash functions `H_α`, `H_λ` taking
`(salt, prevContext, payload)` and commutative combining functions `T_α`, `T_λ` on bitvectors. -/
structure CSSPrimitives (α lam : ℕ) (Salt Label : Type*) where
  /-- Short hash `H_α` on label pairs (for trigger values and chain values). -/
  hashAlphaLabel : Salt → BitVec (α + 1) → Label × Label → BitVec (α + 1)
  /-- Short hash `H_α` on combined bitvector (for context update `c_α^k`). -/
  hashAlphaCtx : Salt → BitVec (α + 1) → BitVec (α + 1) → BitVec (α + 1)
  /-- Long hash `H_λ` on label pairs (for ciphertext chain values). -/
  hashLamLabel : Salt → BitVec lam → Label × Label → BitVec lam
  /-- Long hash `H_λ` on combined bitvector (for context update `c_λ^k`). -/
  hashLamCtx : Salt → BitVec lam → BitVec lam → BitVec lam
  /-- Commutative combining map `T_α` (`main.tex:424`). -/
  combineAlpha : BitVec (α + 1) → BitVec (α + 1) → BitVec (α + 1)
  /-- Commutativity ("abelian") of `T_α`. -/
  combineAlpha_comm : ∀ a b, combineAlpha a b = combineAlpha b a
  /-- Commutative combining map `T_λ` (`main.tex:424`). -/
  combineLam : BitVec lam → BitVec lam → BitVec lam
  /-- Commutativity ("abelian") of `T_λ`. -/
  combineLam_comm : ∀ a b, combineLam a b = combineLam b a
  /-- Symmetric cipher whose ciphertext space is `BitVec lam`. -/
  cipher : SymCipher (Label × Label) (BitVec lam) (BitVec lam)

/-- Single-step context update `(c_α^k, c_λ^k)` given salt `s`, previous contexts `(c_α, c_λ)`,
and the two non-triggering label pairs `(v₃, v₄)` (`eqa:css_context`, `main.tex:420-421`). -/
@[expose] def cssContextStep {α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (v₃ v₄ : Label × Label) : BitVec (α + 1) × BitVec lam :=
  let hA3 := P.hashAlphaLabel s cAlpha v₃
  let hA4 := P.hashAlphaLabel s cAlpha v₄
  let hL3 := P.hashLamLabel s cLam v₃
  let hL4 := P.hashLamLabel s cLam v₄
  (P.hashAlphaCtx s cAlpha (P.combineAlpha hA3 hA4),
   P.hashLamCtx s cLam (P.combineLam hL3 hL4))

/-- Context of a single CSS skip gate `S_k^{CSS} = (L(t₀), L(t₁), t_c, G₀, G₁, G_c)` together
with wire pair `(i, j)` and salt `s` (`fig:css`, `main.tex:470-475`). -/
@[ext] structure CSSGate (n α lam : ℕ) (Salt : Type*) where
  /-- First input wire index `i`. -/
  wireI : Fin n
  /-- Second input wire index `j`. -/
  wireJ : Fin n
  /-- Public salt `s^k`. -/
  salt : Salt
  /-- Remainder of the first trigger hash `L(t₀^k)`. -/
  rem0 : BitVec α
  /-- Remainder of the second trigger hash `L(t₁^k)`. -/
  rem1 : BitVec α
  /-- Trigger chain mask `t_c^k = H_α(s^k, c_α^{k-1}, v₃) ⊕ H_α(s^k, c_α^{k-1}, v₄)`. -/
  tChain : BitVec (α + 1)
  /-- Masked ciphertext slot 0 (`G₀^k`). -/
  ct0 : BitVec lam
  /-- Masked ciphertext slot 1 (`G₁^k`). -/
  ct1 : BitVec lam
  /-- Ciphertext chain mask `G_c^k = H_λ(s^k, c_λ^{k-1}, v₃) ⊕ H_λ(s^k, c_λ^{k-1}, v₄)`
  (using `c_λ^{k-1}` per `main.tex:446, 487`). -/
  gChain : BitVec lam

/-- Salt admissibility condition for a CSS gate (`fig:css`, `main.tex:472`). -/
structure CSSSaltValid {α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (s : Salt) (cAlpha : BitVec (α + 1))
    (v₀ v₁ v₃ v₄ : Label × Label) : Prop where
  /-- Triggering hashes have distinct least significant bits. -/
  lsb_ne : lsb (P.hashAlphaLabel s cAlpha v₀) ≠ lsb (P.hashAlphaLabel s cAlpha v₁)
  /-- All four trigger remainders are pairwise distinct. -/
  rem_injective : Function.Injective (fun idx : Fin 4 =>
    remainder (P.hashAlphaLabel s cAlpha (![v₀, v₁, v₃, v₄] idx)))

/-- Generate one CSS skip gate given previous context `(cAlpha, cLam)`, triggering label pairs
`(v₀, v₁)`, non-triggering label pairs `(v₃, v₄)`, and target labels `(R₀, R₁)`
(`fig:css`, `main.tex:470-475`). -/
@[expose] def genCSSGate {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    CSSGate n α lam Salt :=
  let t0 := P.hashAlphaLabel s cAlpha v₀
  let t1 := P.hashAlphaLabel s cAlpha v₁
  let b := lsb t0
  let c0 := P.cipher.enc v₀ R₀ ^^^ cLam
  let c1 := P.cipher.enc v₁ R₁ ^^^ cLam
  { wireI := i
    wireJ := j
    salt := s
    rem0 := remainder t0
    rem1 := remainder t1
    tChain := P.hashAlphaLabel s cAlpha v₃ ^^^ P.hashAlphaLabel s cAlpha v₄
    ct0 := if b then c1 else c0
    ct1 := if b then c0 else c1
    gChain := P.hashLamLabel s cLam v₃ ^^^ P.hashLamLabel s cLam v₄ }

/-- Literal `EvalCSS` decryption step as written in `fig:css` (`main.tex:489`) and `main.tex:633`,
omitting the `⊕ c_λ^{k-1}` unmasking before `Dec`. Used to exhibit the literal-specification
counterexample. -/
@[expose] def evalCSSGateLiteral {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (gate : CSSGate n α lam Salt) (cAlpha : BitVec (α + 1))
    (X : Fin n → Label) : Option (BitVec lam) :=
  let v := (X gate.wireI, X gate.wireJ)
  let t := P.hashAlphaLabel gate.salt cAlpha v
  if remainder t = gate.rem0 ∨ remainder t = gate.rem1 then
    some (P.cipher.dec v (if lsb t then gate.ct1 else gate.ct0))
  else
    none

/-- Repaired `EvalCSS` single-gate step (`fig:css`, `main.tex:485-490`): when triggered, unmask
`G_b^k ⊕ c_λ^{k-1}` before decrypting; when untriggered, recover the complementary hashes via
`tChain` and `gChain` and advance `(c_α, c_λ)`. Returns `Sum.inl R` if triggered, or
`Sum.inr (c_α', c_λ')` if untriggered. -/
@[expose] def evalCSSGateStep {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (gate : CSSGate n α lam Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (X : Fin n → Label) : BitVec lam ⊕ (BitVec (α + 1) × BitVec lam) :=
  let v := (X gate.wireI, X gate.wireJ)
  let t := P.hashAlphaLabel gate.salt cAlpha v
  if remainder t = gate.rem0 ∨ remainder t = gate.rem1 then
    let masked := if lsb t then gate.ct1 else gate.ct0
    Sum.inl (P.cipher.dec v (masked ^^^ cLam))
  else
    let hAOther := t ^^^ gate.tChain
    let hL := P.hashLamLabel gate.salt cLam v
    let hLOther := hL ^^^ gate.gChain
    Sum.inr
      (P.hashAlphaCtx gate.salt cAlpha (P.combineAlpha t hAOther),
       P.hashLamCtx gate.salt cLam (P.combineLam hL hLOther))

/-- Evaluate an ordered chain of CSS skip gates from initial context `(cAlpha, cLam)`
(`fig:css`, `main.tex:478-490`). -/
@[expose] def evalCSSChain {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) :
    List (CSSGate n α lam Salt) → BitVec (α + 1) → BitVec lam →
      (Fin n → Label) → Option (BitVec lam)
  | [], _, _, _ => none
  | gate :: rest, cAlpha, cLam, X =>
    match evalCSSGateStep P gate cAlpha cLam X with
    | Sum.inl R => some R
    | Sum.inr (cAlpha', cLam') => evalCSSChain P rest cAlpha' cLam' X

/-- First coordinate (`c_α^k`) of `cssContextStep`. -/
theorem cssContextStep_fst {α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₃ v₄ : Label × Label) :
    (cssContextStep P s cAlpha cLam v₃ v₄).1 =
      P.hashAlphaCtx s cAlpha
        (P.combineAlpha (P.hashAlphaLabel s cAlpha v₃) (P.hashAlphaLabel s cAlpha v₄)) := by
  rfl

/-- Second coordinate (`c_λ^k`) of `cssContextStep`. -/
theorem cssContextStep_snd {α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₃ v₄ : Label × Label) :
    (cssContextStep P s cAlpha cLam v₃ v₄).2 =
      P.hashLamCtx s cLam
        (P.combineLam (P.hashLamLabel s cLam v₃) (P.hashLamLabel s cLam v₄)) := by
  rfl

/-- First input wire projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_wireI {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).wireI = i := by
  rfl

/-- Second input wire projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_wireJ {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).wireJ = j := by
  rfl

/-- Salt projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_salt {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).salt = s := by
  rfl

/-- First remainder projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_rem0 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).rem0 =
      remainder (P.hashAlphaLabel s cAlpha v₀) := by
  rfl

/-- Second remainder projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_rem1 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).rem1 =
      remainder (P.hashAlphaLabel s cAlpha v₁) := by
  rfl

/-- Trigger chain mask projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_tChain {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).tChain =
      P.hashAlphaLabel s cAlpha v₃ ^^^ P.hashAlphaLabel s cAlpha v₄ := by
  rfl

/-- Ciphertext chain mask projection of `genCSSGate`. -/
@[simp] theorem genCSSGate_gChain {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁).gChain =
      P.hashLamLabel s cLam v₃ ^^^ P.hashLamLabel s cLam v₄ := by
  rfl

/-- Selecting the ciphertext slot indexed by `lsb (H_α(s, c_α, v₀))` returns
`Enc_{v₀}(R₀) ⊕ c_λ`. -/
theorem genCSSGate_select_v0 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam) :
    let g := genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁
    (if lsb (P.hashAlphaLabel s cAlpha v₀) then g.ct1 else g.ct0) =
      P.cipher.enc v₀ R₀ ^^^ cLam := by
  dsimp only [genCSSGate]
  cases lsb (P.hashAlphaLabel s cAlpha v₀) <;> rfl

/-- Selecting the ciphertext slot indexed by `lsb (H_α(s, c_α, v₁))` returns `Enc_{v₁}(R₁) ⊕ c_λ`
whenever `lsb (H_α(s, c_α, v₀)) ≠ lsb (H_α(s, c_α, v₁))`. -/
theorem genCSSGate_select_v1 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (hlsb : lsb (P.hashAlphaLabel s cAlpha v₀) ≠ lsb (P.hashAlphaLabel s cAlpha v₁)) :
    let g := genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁
    (if lsb (P.hashAlphaLabel s cAlpha v₁) then g.ct1 else g.ct0) =
      P.cipher.enc v₁ R₁ ^^^ cLam := by
  dsimp only [genCSSGate]
  cases h0 : lsb (P.hashAlphaLabel s cAlpha v₀) <;> cases h1 : lsb (P.hashAlphaLabel s cAlpha v₁)
  · exact absurd (h0.trans h1.symm) hlsb
  · rfl
  · rfl
  · exact absurd (h0.trans h1.symm) hlsb

/-- Triggering characterization of `evalCSSGateLiteral`. -/
theorem evalCSSGateLiteral_of_rem {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (gate : CSSGate n α lam Salt)
    (cAlpha : BitVec (α + 1)) (X : Fin n → Label)
    (h : remainder (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ)) = gate.rem0 ∨
      remainder (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ)) = gate.rem1) :
    evalCSSGateLiteral P gate cAlpha X =
      some (P.cipher.dec (X gate.wireI, X gate.wireJ)
        (if lsb (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ))
          then gate.ct1 else gate.ct0)) := by
  simp only [evalCSSGateLiteral, h, ↓reduceIte]

/-- Triggering characterization of `evalCSSGateStep`. -/
theorem evalCSSGateStep_of_rem {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (gate : CSSGate n α lam Salt)
    (cAlpha : BitVec (α + 1)) (cLam : BitVec lam) (X : Fin n → Label)
    (h : remainder (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ)) = gate.rem0 ∨
      remainder (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ)) = gate.rem1) :
    evalCSSGateStep P gate cAlpha cLam X =
      Sum.inl (P.cipher.dec (X gate.wireI, X gate.wireJ)
        ((if lsb (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ))
          then gate.ct1 else gate.ct0) ^^^ cLam)) := by
  simp only [evalCSSGateStep, h, ↓reduceIte]

/-- Non-triggering characterization of `evalCSSGateStep`. -/
theorem evalCSSGateStep_of_not_rem {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (gate : CSSGate n α lam Salt)
    (cAlpha : BitVec (α + 1)) (cLam : BitVec lam) (X : Fin n → Label)
    (h : ¬ (remainder (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ)) = gate.rem0 ∨
      remainder (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ)) = gate.rem1)) :
    evalCSSGateStep P gate cAlpha cLam X =
      Sum.inr
        (P.hashAlphaCtx gate.salt cAlpha
          (P.combineAlpha (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ))
            (P.hashAlphaLabel gate.salt cAlpha (X gate.wireI, X gate.wireJ) ^^^ gate.tChain)),
         P.hashLamCtx gate.salt cLam
          (P.combineLam (P.hashLamLabel gate.salt cLam (X gate.wireI, X gate.wireJ))
            (P.hashLamLabel gate.salt cLam (X gate.wireI, X gate.wireJ) ^^^ gate.gChain))) := by
  dsimp only [evalCSSGateStep]
  exact ite_eq_right fun ht => absurd ht h

/-- Empty CSS chain evaluates to `none`. -/
@[simp] theorem evalCSSChain_nil {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (X : Fin n → Label) :
    evalCSSChain P [] cAlpha cLam X = none := by
  rfl

/-- Cons step of `evalCSSChain`. -/
@[simp] theorem evalCSSChain_cons {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (gate : CSSGate n α lam Salt)
    (rest : List (CSSGate n α lam Salt)) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (X : Fin n → Label) :
    evalCSSChain P (gate :: rest) cAlpha cLam X =
      match evalCSSGateStep P gate cAlpha cLam X with
      | Sum.inl R => some R
      | Sum.inr (cAlpha', cLam') => evalCSSChain P rest cAlpha' cLam' X := by
  rfl

/-! ## Security with an Auxiliary Scheme (`def:security_auxiliary_scheme`, `main.tex:640-649`) -/

/-- Distinguishing advantage between the real compound view `(evalView, auxView)` and the
simulated compound view `(evalView, sim evalView)` (`def:security_auxiliary_scheme`,
`main.tex:642-646`). -/
@[expose] noncomputable def auxSchemeAdvantage {EvalView AuxView : Type*}
    (realCompound : PMF (EvalView × AuxView))
    (evalDist : PMF EvalView)
    (sim : EvalView → PMF AuxView)
    (adv : EvalView × AuxView → PMF Bool) : ℝ≥0 :=
  Game.advantage
    (realCompound.bind adv)
    ((evalDist.bind fun ev => (sim ev).map (ev, ·)).bind adv)

/-- Auxiliary-scheme simulation security over an indexed family of instances and an admissible class
of adversaries (`def:security_auxiliary_scheme`, `main.tex:647-649`). -/
@[expose] def AuxSchemeSecure {Idx EvalView AuxView Adv : Type*}
    (realCompound : Idx → ℕ → PMF (EvalView × AuxView))
    (evalDist : Idx → ℕ → PMF EvalView)
    (runAdv : Adv → ℕ → EvalView × AuxView → PMF Bool)
    (Admissible : Adv → Prop) : Prop :=
  ∃ sim : ℕ → EvalView → PMF AuxView,
    ∀ idx : Idx, ∀ A : Adv, Admissible A →
      Negligible fun k =>
        auxSchemeAdvantage (realCompound idx k) (evalDist idx k) (sim k) (runAdv A k)

/-! ## Concrete Non-Degenerate `ValidBooleanCircuit` Witnesses -/

/-- 2-input 1-output AND circuit `C(x₀, x₁) = x₀ ∧ x₁` (`n = 2, m = 1, q = 1`). -/
@[expose] def and2Raw : BooleanCircuit where
  n := 2
  m := 1
  q := 1
  A := fun _ => 1
  B := fun _ => 2
  G := fun _ a b => a && b

/-- `and2Raw` has a valid BHR topology. -/
theorem and2Raw_isValid : and2Raw.IsValid := by decide

/-- Validated 2-input AND circuit. -/
@[expose] def and2Circuit : ValidBooleanCircuit := ⟨and2Raw, and2Raw_isValid⟩

/-- Evaluation of `and2Circuit` on 2-bit inputs. -/
theorem evalCirc_and2Circuit (b0 b1 : Bool) :
    and2Circuit.1.evalCirc [b0, b1] = [b0 && b1] := by
  cases b0 <;> cases b1 <;> rfl

/-- 3-input 1-output AND circuit `C(x₀, x₁, x₂) = (x₀ ∧ x₁) ∧ x₂` (`n = 3, m = 1, q = 2`). -/
@[expose] def and3Raw : BooleanCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 3]
  B := ![2, 4]
  G := ![fun a b => a && b, fun a b => a && b]

/-- `and3Raw` has a valid BHR topology. -/
theorem and3Raw_isValid : and3Raw.IsValid := by decide

/-- Validated 3-input AND circuit. -/
@[expose] def and3Circuit : ValidBooleanCircuit := ⟨and3Raw, and3Raw_isValid⟩

/-- Evaluation of `and3Circuit` on 3-bit inputs. -/
theorem evalCirc_and3Circuit (b0 b1 b2 : Bool) :
    and3Circuit.1.evalCirc [b0, b1, b2] = [b2 && (b0 && b1)] := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- 3-input 1-output XOR circuit `C(x₀, x₁, x₂) = (x₀ ⊕ x₁) ⊕ x₂`, sharing the exact topology of
`and3Circuit`. -/
@[expose] def xor3Raw : BooleanCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 3]
  B := ![2, 4]
  G := ![fun a b => a ^^ b, fun a b => a ^^ b]

/-- `xor3Raw` has a valid BHR topology. -/
theorem xor3Raw_isValid : xor3Raw.IsValid := by decide

/-- Validated 3-input XOR circuit. -/
@[expose] def xor3Circuit : ValidBooleanCircuit := ⟨xor3Raw, xor3Raw_isValid⟩

/-- `and3Circuit` and `xor3Circuit` have identical topology `Φ_topo`. -/
theorem and3Circuit_topo_eq_xor3Circuit :
    phiTopo.phi and3Circuit = phiTopo.phi xor3Circuit := by
  rfl

/-- Evaluation of `xor3Circuit` on 3-bit inputs. -/
theorem evalCirc_xor3Circuit (b0 b1 b2 : Bool) :
    xor3Circuit.1.evalCirc [b0, b1, b2] = [b2 ^^ (b0 ^^ b1)] := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- 4-input 1-output circuit `C(x₀, x₁, x₂, x₃) = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` witnessing the `|P| = 2`
remark in Appendix A.1 (`main.tex:974-976`). -/
@[expose] def disjTwoPairRaw : BooleanCircuit where
  n := 4
  m := 1
  q := 3
  A := ![1, 3, 5]
  B := ![2, 4, 6]
  G := ![fun a b => a && b, fun a b => a && b, fun a b => a || b]

/-- `disjTwoPairRaw` has a valid BHR topology. -/
theorem disjTwoPairRaw_isValid : disjTwoPairRaw.IsValid := by decide

/-- Validated 4-input `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` circuit. -/
@[expose] def disjTwoPairCircuit : ValidBooleanCircuit :=
  ⟨disjTwoPairRaw, disjTwoPairRaw_isValid⟩

/-- Evaluation of `disjTwoPairCircuit` on 4-bit inputs. -/
theorem evalCirc_disjTwoPairCircuit (b0 b1 b2 b3 : Bool) :
    disjTwoPairCircuit.1.evalCirc [b0, b1, b2, b3] = [(b0 && b1) || (b2 && b3)] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- 6-input 5-gate circuit `C₁(x) = (x₀ ↔ x₁) ∨ (x₂ ⊕ x₃ ⊕ x₅)` whose unique skippable input wire
pair is `{0, 1}`. -/
@[expose] def uniqueSkipLeftRaw : BooleanCircuit where
  n := 6
  m := 1
  q := 5
  A := ![1, 3, 5, 6, 9]
  B := ![2, 4, 7, 8, 10]
  G := ![fun a b => a == b,
         fun a b => a ^^ b,
         fun _ b => b,
         fun a b => a ^^ b,
         fun a b => a || b]

/-- `uniqueSkipLeftRaw` has a valid BHR topology. -/
theorem uniqueSkipLeftRaw_isValid : uniqueSkipLeftRaw.IsValid := by decide

/-- Validated 6-input circuit with unique skippable wire pair `{0, 1}`. -/
@[expose] def uniqueSkipLeftCircuit : ValidBooleanCircuit :=
  ⟨uniqueSkipLeftRaw, uniqueSkipLeftRaw_isValid⟩

/-- Evaluation of `uniqueSkipLeftCircuit` on 6-bit inputs. -/
theorem evalCirc_uniqueSkipLeftCircuit (b0 b1 b2 b3 b4 b5 : Bool) :
    uniqueSkipLeftCircuit.1.evalCirc [b0, b1, b2, b3, b4, b5] =
      [(b0 == b1) || (b5 ^^ (b2 ^^ b3))] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-- 6-input 5-gate circuit `C₂(x) = (x₀ ⊕ x₁ ⊕ x₄) ∨ (x₂ ↔ x₃)` sharing the exact topology of
`uniqueSkipLeftCircuit`, whose unique skippable input wire pair is `{2, 3}`. -/
@[expose] def uniqueSkipRightRaw : BooleanCircuit where
  n := 6
  m := 1
  q := 5
  A := ![1, 3, 5, 6, 9]
  B := ![2, 4, 7, 8, 10]
  G := ![fun a b => a ^^ b,
         fun a b => a == b,
         fun a b => a ^^ b,
         fun _ b => b,
         fun a b => a || b]

/-- `uniqueSkipRightRaw` has a valid BHR topology. -/
theorem uniqueSkipRightRaw_isValid : uniqueSkipRightRaw.IsValid := by decide

/-- Validated 6-input circuit with unique skippable wire pair `{2, 3}`. -/
@[expose] def uniqueSkipRightCircuit : ValidBooleanCircuit :=
  ⟨uniqueSkipRightRaw, uniqueSkipRightRaw_isValid⟩

/-- `uniqueSkipLeftCircuit` and `uniqueSkipRightCircuit` share identical topology `Φ_topo`. -/
theorem uniqueSkip_topo_eq :
    phiTopo.phi uniqueSkipLeftCircuit = phiTopo.phi uniqueSkipRightCircuit := by
  rfl

/-- Evaluation of `uniqueSkipRightCircuit` on 6-bit inputs. -/
theorem evalCirc_uniqueSkipRightCircuit (b0 b1 b2 b3 b4 b5 : Bool) :
    uniqueSkipRightCircuit.1.evalCirc [b0, b1, b2, b3, b4, b5] =
      [(b4 ^^ (b0 ^^ b1)) || (b2 == b3)] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

end Papers.arxiv_2312_02514
