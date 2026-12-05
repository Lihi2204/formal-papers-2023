module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum All-Subkeys-Recovery Attacks on 6-Round Feistel-2*

Core mathematical definitions and canonical carriers for the formalization of
arXiv:2309.13548 (*Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure
Based on Multi-Equations Quantum Claw Finding*, W. Liu, M. Wang, Z. Li, 2023).

## Main definitions

* `Papers.«arxiv-2309.13548».feistel2StarRoundEquiv`, `feistel2Star6`, `feistel2StarState`:
  single-round and 6-round Feistel-2* ciphers over any additive abelian group `G`
  (Section 2.2, eq. (1)), built directly on `Cslib.Crypto.LubyRackoff.feistelRoundEquiv`.
* `Papers.«arxiv-2309.13548».equivSubkey1`, `equivSubkey2`, `attackF`, `attackG`:
  the equivalent subkeys and differential matching functions of Section 4.2.
* `Papers.«arxiv-2309.13548».IsClaw`, `IsMultiClaw`, `concatBitStringFn`,
  `combinedBitStringFn`, `leftDomain`, `rightDomain`:
  claw finding (Problem 1, `\label{pro2}`) and the multi-equation reduction of Section 3
  (eq. (3), Algorithm 3 steps 1–2).
* `Papers.«arxiv-2309.13548».WalkVertex`, `WalkMidVertex`, `walkDiff1`, `walkInsert`,
  `walkDiff2`, `walkRemove`, `walkStep`:
  Ambainis's quantum walk on `r`-subsets of a finite set `J` (Algorithm 1, `\label{algo1}`).
* `Papers.«arxiv-2309.13548».ClawState`, `clawStartState`, `clawMarkedSet`,
  `clawPhaseFlip`, `clawWalkOp`, `clawIter`, `clawSuccessProb`, `clawQueryCount`:
  two-walk quantum claw-finding state space and unitary iteration (Algorithm 2, `\label{algo2}`).
* `Papers.«arxiv-2309.13548».algo3Qubits`, `feistelAttackQubits`:
  exact register qubit counts from Algorithm 3 (line 288), Section 4.3, and Section 5.
* `Papers.«arxiv-2309.13548».simeckRoundFn`:
  the 16-bit Simeck32/64 round function (Section 4.3).
-/

public section

namespace Papers.arxiv_2309_13548

open Finset
open Cslib.BitString
open Cslib.Crypto.LubyRackoff
open Cslib.Quantum

/-! ### BitString and BitVec XOR compatibility -/

/-- `Cslib.BitString.equivBitVec` translates `BitString` addition (coordinatewise XOR) to `BitVec`
bitwise exclusive-or. -/
theorem equivBitVec_add {w : ℕ} (x y : Cslib.BitString w) :
    equivBitVec (x + y) = equivBitVec x ^^^ equivBitVec y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [getElem_equivBitVec, BitVec.getElem_xor, Pi.add_apply, Bool.add_eq_xor]

/-- `Cslib.BitString.equivBitVec.symm` translates `BitVec` bitwise exclusive-or to `BitString`
addition. -/
theorem equivBitVec_symm_xor {w : ℕ} (x y : BitVec w) :
    equivBitVec.symm (x ^^^ y) = equivBitVec.symm x + equivBitVec.symm y := by
  apply equivBitVec.injective
  rw [equivBitVec_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ### Section 2.2: Feistel-2* structure -/

section Feistel2Star

variable {G : Type*} [AddCommGroup G]

/-- One round of the Feistel-2* structure (Section 2.2, eq. (1)):
`(L, R) ↦ (R + F(L) + K, L)`, realized as `Cslib.Crypto.LubyRackoff.feistelRoundEquiv`
conjugated by swapping the left and right halves. -/
def feistel2StarRoundEquiv (F : G → G) (K : G) : G × G ≃ G × G :=
  (Equiv.prodComm G G).trans
    ((feistelRoundEquiv (fun x ↦ F x + K)).trans (Equiv.prodComm G G))

@[simp]
theorem feistel2StarRoundEquiv_apply (F : G → G) (K : G) (L R : G) :
    feistel2StarRoundEquiv F K (L, R) = (R + F L + K, L) := by
  simp [feistel2StarRoundEquiv, feistelRound, add_assoc]

@[simp]
theorem feistel2StarRoundEquiv_symm_apply (F : G → G) (K : G) (L' R' : G) :
    (feistel2StarRoundEquiv F K).symm (L', R') = (R', L' - F R' - K) := by
  simp [feistel2StarRoundEquiv, feistelInvRound, sub_add_eq_sub_sub]

/-- Over a group of exponent two (`∀ x, x + x = 0`), inverting one Feistel-2* round adds
`F R' + K` to `L'`. -/
theorem feistel2StarRoundEquiv_symm_apply_of_add_self (hchar : ∀ x : G, x + x = 0)
    (F : G → G) (K : G) (L' R' : G) :
    (feistel2StarRoundEquiv F K).symm (L', R') = (R', L' + F R' + K) := by
  have hneg : ∀ x : G, -x = x := fun x ↦ eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simp [hchar])
  have hsub : ∀ a b : G, a - b = a + b := fun a b ↦ by rw [sub_eq_add_neg, hneg]
  simp [feistel2StarRoundEquiv_symm_apply, hsub]

/-- Multi-round Feistel-2* network built from a list of `(F_i, K_i)` pairs, expressed directly via
`Cslib.Crypto.LubyRackoff.feistelNetwork`. -/
def feistel2StarNetwork (rounds : List ((G → G) × G)) : G × G ≃ G × G :=
  (Equiv.prodComm G G).trans
    ((feistelNetwork (rounds.map fun r x ↦ r.1 x + r.2)).trans (Equiv.prodComm G G))

theorem feistel2StarNetwork_nil :
    feistel2StarNetwork ([] : List ((G → G) × G)) = Equiv.refl (G × G) := by
  ext ⟨L, R⟩ <;> simp [feistel2StarNetwork]

theorem feistel2StarNetwork_cons (F : G → G) (K : G) (rest : List ((G → G) × G)) :
    feistel2StarNetwork ((F, K) :: rest) =
      (feistel2StarRoundEquiv F K).trans (feistel2StarNetwork rest) := by
  ext ⟨L, R⟩ <;> simp [feistel2StarNetwork, feistel2StarRoundEquiv]

/-- The 6-round Feistel-2* encryption permutation (Section 4.2, Figure 3) for round functions
`F : Fin 6 → G → G` and round subkeys `K : Fin 6 → G`. -/
def feistel2Star6 (F : Fin 6 → G → G) (K : Fin 6 → G) : G × G ≃ G × G :=
  feistel2StarNetwork
    [(F 0, K 0), (F 1, K 1), (F 2, K 2), (F 3, K 3), (F 4, K 4), (F 5, K 5)]

theorem feistel2Star6_eq_network (F : Fin 6 → G → G) (K : Fin 6 → G) :
    feistel2Star6 F K =
      feistel2StarNetwork
        [(F 0, K 0), (F 1, K 1), (F 2, K 2), (F 3, K 3), (F 4, K 4), (F 5, K 5)] := by
  rfl

/-- Recursive helper computing the state after `k` rounds of the 6-round Feistel-2* cipher. -/
private def feistel2StarIter (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) : ℕ → G × G
  | 0 => p
  | r + 1 =>
      if h : r < 6 then
        feistel2StarRoundEquiv (F ⟨r, h⟩) (K ⟨r, h⟩) (feistel2StarIter F K p r)
      else
        feistel2StarIter F K p r

/-- The state `(L_{r+1}, R_{r+1})` after `r` rounds (`r ≤ 6`) of the 6-round Feistel-2* cipher
on plaintext `p = (L_1, R_1)`. -/
def feistel2StarState (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) (r : Fin 7) : G × G :=
  feistel2StarIter F K p r.val

@[simp]
theorem feistel2StarState_zero (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) :
    feistel2StarState F K p 0 = p := by
  rfl

theorem feistel2StarState_succ (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G)
    (r : Fin 6) :
    feistel2StarState F K p r.succ =
      feistel2StarRoundEquiv (F r) (K r) (feistel2StarState F K p r.castSucc) := by
  simp [feistel2StarState, feistel2StarIter, r.isLt]

/-- The 6-round state `feistel2StarState F K p 6` equals `feistel2Star6 F K p`. -/
theorem feistel2StarState_last (F : Fin 6 → G → G) (K : Fin 6 → G) (p : G × G) :
    feistel2StarState F K p 6 = feistel2Star6 F K p := by
  simp [feistel2Star6, feistel2StarNetwork_cons, feistel2StarNetwork_nil,
    feistel2StarState, feistel2StarIter]

/-- Equivalent subkey `K₁' = F₂(K₁ + C)` (Section 4.2, eq. (5)). -/
def equivSubkey1 (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) : G :=
  F 1 (K 0 + C)

theorem equivSubkey1_eq (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) :
    equivSubkey1 F K C = F 1 (K 0 + C) := by
  rfl

/-- Equivalent subkey `K₂' = K₁' + K₂` (Section 4.2, eq. (6)). -/
def equivSubkey2 (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) : G :=
  equivSubkey1 F K C + K 1

theorem equivSubkey2_eq (F : Fin 6 → G → G) (K : Fin 6 → G) (C : G) :
    equivSubkey2 F K C = equivSubkey1 F K C + K 1 := by
  rfl

/-- Encryption-side differential matching function `f_k(x₁) = F₃(L₁^(1) + x₁) + F₃(L₁^(k+1) + x₁)`
(Section 4.2, eqs. (10)–(11)). -/
def attackF (F₃ : G → G) (L₁ L₁' : G) (x₁ : G) : G :=
  F₃ (L₁ + x₁) + F₃ (L₁' + x₁)

theorem attackF_eq (F₃ : G → G) (L₁ L₁' x₁ : G) :
    attackF F₃ L₁ L₁' x₁ = F₃ (L₁ + x₁) + F₃ (L₁' + x₁) := by
  rfl

/-- Decryption-side differential matching function
`g_k(x₂) = R₇^(1) + R₇^(k+1) + F₅(L₇^(1) + F₆(R₇^(1)) + x₂) + F₅(L₇^(k+1) + F₆(R₇^(k+1)) + x₂)`
(Section 4.2, eqs. (12)–(13)). -/
def attackG (F₅ F₆ : G → G) (L₇ R₇ L₇' R₇' : G) (x₂ : G) : G :=
  R₇ + R₇' + F₅ (L₇ + F₆ R₇ + x₂) + F₅ (L₇' + F₆ R₇' + x₂)

theorem attackG_eq (F₅ F₆ : G → G) (L₇ R₇ L₇' R₇' x₂ : G) :
    attackG F₅ F₆ L₇ R₇ L₇' R₇' x₂ =
      R₇ + R₇' + F₅ (L₇ + F₆ R₇ + x₂) + F₅ (L₇' + F₆ R₇' + x₂) := by
  rfl

end Feistel2Star

/-! ### Section 2.3 & Section 3: Claw finding and multi-equation reduction -/

/-- A pair `(x₁, x₂)` is a claw of `f` and `g` if `f x₁ = g x₂` (Problem 1, `\label{pro2}`). -/
def IsClaw {α β γ : Type*} (f : α → γ) (g : β → γ) (x₁ : α) (x₂ : β) : Prop :=
  f x₁ = g x₂

theorem isClaw_iff {α β γ : Type*} (f : α → γ) (g : β → γ) (x₁ : α) (x₂ : β) :
    IsClaw f g x₁ x₂ ↔ f x₁ = g x₂ :=
  Iff.rfl

/-- A pair `(x₁, x₂)` is a multi-equation claw of `f₀, ..., f_{w-1}` and `g₀, ..., g_{w-1}` if
`fᵢ x₁ = gᵢ x₂` for all `i : Fin w` (Section 3, Algorithm 3). -/
def IsMultiClaw {α β γ : Type*} {w : ℕ} (f : Fin w → α → γ) (g : Fin w → β → γ)
    (x₁ : α) (x₂ : β) : Prop :=
  ∀ i : Fin w, f i x₁ = g i x₂

theorem isMultiClaw_iff {α β γ : Type*} {w : ℕ} (f : Fin w → α → γ) (g : Fin w → β → γ)
    (x₁ : α) (x₂ : β) : IsMultiClaw f g x₁ x₂ ↔ ∀ i : Fin w, f i x₁ = g i x₂ :=
  Iff.rfl

/-- Serial concatenation of `w` functions `f : Fin w → BitString u → BitString v` into a single
function `BitString u → BitString (v * w)` (Section 3, Algorithm 3 step 1). -/
def concatBitStringFn {u v w : ℕ} (f : Fin w → Cslib.BitString u → Cslib.BitString v) :
    Cslib.BitString u → Cslib.BitString (v * w) :=
  fun x k ↦
    let p := (finProdFinEquiv (m := v) (n := w)).symm k
    f p.2 x p.1

theorem concatBitStringFn_apply {u v w : ℕ}
    (f : Fin w → Cslib.BitString u → Cslib.BitString v) (x : Cslib.BitString u) (k : Fin (v * w)) :
    concatBitStringFn f x k =
      f ((finProdFinEquiv (m := v) (n := w)).symm k).2 x
        ((finProdFinEquiv (m := v) (n := w)).symm k).1 := by
  rfl

/-- Disjoint-domain combined function `F : BitString (u + 1) → BitString (v * w)` selecting
`concatBitStringFn f` when the control bit `x (Fin.last u) = false` and `concatBitStringFn g`
when `x (Fin.last u) = true` (Section 3, eq. (3), Algorithm 3 step 2). -/
def combinedBitStringFn {u v w : ℕ} (f g : Fin w → Cslib.BitString u → Cslib.BitString v) :
    Cslib.BitString (u + 1) → Cslib.BitString (v * w) :=
  fun x ↦
    if x (Fin.last u) then concatBitStringFn g (Fin.init x)
    else concatBitStringFn f (Fin.init x)

theorem combinedBitStringFn_apply {u v w : ℕ}
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v) (x : Cslib.BitString (u + 1)) :
    combinedBitStringFn f g x =
      if x (Fin.last u) then concatBitStringFn g (Fin.init x)
      else concatBitStringFn f (Fin.init x) := by
  rfl

/-- Left disjoint index set `J₁ = {0, ..., 2^u - 1} ⊆ Fin (2^(u+1))` (Section 3, line 247). -/
def leftDomain (u : ℕ) : Finset (Fin (2 ^ (u + 1))) :=
  univ.filter fun j ↦ j.val < 2 ^ u

theorem mem_leftDomain_iff {u : ℕ} (j : Fin (2 ^ (u + 1))) :
    j ∈ leftDomain u ↔ j.val < 2 ^ u := by
  simp [leftDomain]

/-- Right disjoint index set `J₂ = {2^u, ..., 2^(u+1) - 1} ⊆ Fin (2^(u+1))`
(Section 3, line 247). -/
def rightDomain (u : ℕ) : Finset (Fin (2 ^ (u + 1))) :=
  univ.filter fun j ↦ 2 ^ u ≤ j.val

theorem mem_rightDomain_iff {u : ℕ} (j : Fin (2 ^ (u + 1))) :
    j ∈ rightDomain u ↔ 2 ^ u ≤ j.val := by
  simp [rightDomain]

theorem disjoint_leftDomain_rightDomain (u : ℕ) :
    Disjoint (leftDomain u) (rightDomain u) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [leftDomain, rightDomain, mem_filter, mem_univ, true_and] at hj1 hj2
  omega

theorem card_leftDomain (u : ℕ) : (leftDomain u).card = 2 ^ u := by
  let emb : Fin (2 ^ u) ↪ Fin (2 ^ (u + 1)) :=
    ⟨fun i ↦ ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩,
      fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ (u + 1)) → ℕ) h)⟩
  have h : leftDomain u = (univ : Finset (Fin (2 ^ u))).map emb := by
    ext j
    simp only [leftDomain, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [h, card_map, card_univ, Fintype.card_fin]

theorem card_rightDomain (u : ℕ) : (rightDomain u).card = 2 ^ u := by
  let emb : Fin (2 ^ u) ↪ Fin (2 ^ (u + 1)) :=
    ⟨fun i ↦ ⟨2 ^ u + i.val, by have := i.isLt; rw [pow_succ]; omega⟩,
      fun a b h ↦ Fin.ext (by
        have hv : 2 ^ u + a.val = 2 ^ u + b.val := congrArg Fin.val h
        omega)⟩
  have h : rightDomain u = (univ : Finset (Fin (2 ^ u))).map emb := by
    ext j
    simp only [rightDomain, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hj
      have hjlt : j.val < 2 ^ u * 2 := by simpa [pow_succ] using j.isLt
      exact ⟨⟨j.val - 2 ^ u, by omega⟩, Fin.ext (by change 2 ^ u + (j.val - 2 ^ u) = j.val; omega)⟩
    · rintro ⟨i, rfl⟩
      change 2 ^ u ≤ 2 ^ u + i.val
      omega
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- Numbered version of `combinedBitStringFn` on `Fin (2^(u+1))` via `Cslib.BitString.equivFin`. -/
def combinedFinFn {u v w : ℕ} (f g : Fin w → Cslib.BitString u → Cslib.BitString v) :
    Fin (2 ^ (u + 1)) → Cslib.BitString (v * w) :=
  fun j ↦ combinedBitStringFn f g ((Cslib.BitString.equivFin (u + 1)).symm j)

theorem combinedFinFn_apply {u v w : ℕ}
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v) (j : Fin (2 ^ (u + 1))) :
    combinedFinFn f g j = combinedBitStringFn f g ((Cslib.BitString.equivFin (u + 1)).symm j) := by
  rfl

/-! ### Section 2.3: Ambainis quantum walk (Algorithm 1) and Zhang claw finding (Algorithm 2) -/

section QuantumWalk

variable {α : Type*} [DecidableEq α]

/-- A basis vertex `(S, i)` of Ambainis's quantum walk on `r`-subsets of `J`
(Algorithm 1, `\label{algo1}`): `S ⊆ J`, `|S| = r`, and `i ∈ J \ S`. -/
@[ext]
structure WalkVertex (J : Finset α) (r : ℕ) where
  /-- The stored `r`-element subset `S ⊆ J`. -/
  subset : Finset α
  /-- The distinguished index `i ∈ J \ S`. -/
  elem : α
  /-- Subset containment `S ⊆ J`. -/
  subset_sub : subset ⊆ J
  /-- Subset cardinality `|S| = r`. -/
  card_eq : subset.card = r
  /-- Membership of the distinguished index `i ∈ J \ S`. -/
  elem_mem : elem ∈ J \ subset

instance instDecidableEqWalkVertex (J : Finset α) (r : ℕ) : DecidableEq (WalkVertex J r) :=
  fun a b ↦ decidable_of_iff (a.subset = b.subset ∧ a.elem = b.elem)
    ⟨fun ⟨h1, h2⟩ ↦ WalkVertex.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- An intermediate basis vertex `(S', i)` after Step 2 of Algorithm 1:
`S' ⊆ J`, `|S'| = r + 1`, and `i ∈ S'`. -/
@[ext]
structure WalkMidVertex (J : Finset α) (r : ℕ) where
  /-- The enlarged `(r + 1)`-element subset `S' ⊆ J`. -/
  subset : Finset α
  /-- The distinguished index `i ∈ S'`. -/
  elem : α
  /-- Subset containment `S' ⊆ J`. -/
  subset_sub : subset ⊆ J
  /-- Subset cardinality `|S'| = r + 1`. -/
  card_eq : subset.card = r + 1
  /-- Membership of the distinguished index `i ∈ S'`. -/
  elem_mem : elem ∈ subset

instance instDecidableEqWalkMidVertex (J : Finset α) (r : ℕ) : DecidableEq (WalkMidVertex J r) :=
  fun a b ↦ decidable_of_iff (a.subset = b.subset ∧ a.elem = b.elem)
    ⟨fun ⟨h1, h2⟩ ↦ WalkMidVertex.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Equivalence between `WalkVertex J r` and the dependent pair `(S ∈ powersetCard r J, i ∈ J \ S)`,
used to endow `WalkVertex J r` with a canonical `Fintype` instance and compute its cardinality. -/
def walkVertexEquivSigma (J : Finset α) (r : ℕ) :
    WalkVertex J r ≃ (S : { s // s ∈ J.powersetCard r }) × { i // i ∈ J \ S.1 } where
  toFun v := ⟨⟨v.subset, mem_powersetCard.mpr ⟨v.subset_sub, v.card_eq⟩⟩, ⟨v.elem, v.elem_mem⟩⟩
  invFun p :=
    ⟨p.1.1, p.2.1, (mem_powersetCard.mp p.1.2).1, (mem_powersetCard.mp p.1.2).2, p.2.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨⟨s, hs⟩, ⟨i, hi⟩⟩; rfl

/-- Equivalence between `WalkMidVertex J r` and `(S' ∈ powersetCard (r+1) J, i ∈ S')`. -/
def walkMidVertexEquivSigma (J : Finset α) (r : ℕ) :
    WalkMidVertex J r ≃ (S : { s // s ∈ J.powersetCard (r + 1) }) × { i // i ∈ S.1 } where
  toFun v := ⟨⟨v.subset, mem_powersetCard.mpr ⟨v.subset_sub, v.card_eq⟩⟩, ⟨v.elem, v.elem_mem⟩⟩
  invFun p :=
    ⟨p.1.1, p.2.1, (mem_powersetCard.mp p.1.2).1, (mem_powersetCard.mp p.1.2).2, p.2.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨⟨s, hs⟩, ⟨i, hi⟩⟩; rfl

instance instFintypeWalkVertex (J : Finset α) (r : ℕ) : Fintype (WalkVertex J r) :=
  Fintype.ofEquiv _ (walkVertexEquivSigma J r).symm

instance instFintypeWalkMidVertex (J : Finset α) (r : ℕ) : Fintype (WalkMidVertex J r) :=
  Fintype.ofEquiv _ (walkMidVertexEquivSigma J r).symm

/-- Exact cardinality of `WalkVertex J r`: `C(|J|, r) * (|J| - r)` (Algorithm 2 normalization). -/
theorem card_walkVertex (J : Finset α) (r : ℕ) :
    Fintype.card (WalkVertex J r) = J.card.choose r * (J.card - r) := by
  rw [Fintype.card_congr (walkVertexEquivSigma J r), Fintype.card_sigma]
  simp only [Fintype.card_coe]
  trans ∑ S ∈ (J.powersetCard r).attach, (J.card - r)
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp S.2
    rw [card_sdiff_of_subset hsub, hcard]
  · rw [sum_const, card_attach, card_powersetCard, smul_eq_mul]

omit [DecidableEq α] in
/-- Exact cardinality of `WalkMidVertex J r`: `C(|J|, r + 1) * (r + 1)`. -/
theorem card_walkMidVertex (J : Finset α) (r : ℕ) :
    Fintype.card (WalkMidVertex J r) = J.card.choose (r + 1) * (r + 1) := by
  rw [Fintype.card_congr (walkMidVertexEquivSigma J r), Fintype.card_sigma]
  simp only [Fintype.card_coe]
  trans ∑ S ∈ (J.powersetCard (r + 1)).attach, (r + 1)
  · refine Finset.sum_congr rfl fun S _ ↦ (mem_powersetCard.mp S.2).2
  · rw [sum_const, card_attach, card_powersetCard, smul_eq_mul]

/-- Steps 2 and 4 of Algorithm 1 as a bijection `(S, i) ↔ (S ∪ {i}, i)` between `WalkVertex J r`
and `WalkMidVertex J r`. -/
def walkInsertEquiv (J : Finset α) (r : ℕ) : WalkVertex J r ≃ WalkMidVertex J r where
  toFun v :=
    { subset := insert v.elem v.subset
      elem := v.elem
      subset_sub := insert_subset (mem_sdiff.mp v.elem_mem).1 v.subset_sub
      card_eq := by
        rw [card_insert_of_notMem (mem_sdiff.mp v.elem_mem).2, v.card_eq]
      elem_mem := mem_insert_self v.elem v.subset }
  invFun w :=
    { subset := w.subset.erase w.elem
      elem := w.elem
      subset_sub := (erase_subset _ _).trans w.subset_sub
      card_eq := by
        rw [card_erase_of_mem w.elem_mem, w.card_eq, Nat.add_sub_cancel]
      elem_mem := mem_sdiff.mpr ⟨w.subset_sub w.elem_mem, notMem_erase _ _⟩ }
  left_inv v := WalkVertex.ext (erase_insert (mem_sdiff.mp v.elem_mem).2) rfl
  right_inv w := WalkMidVertex.ext (insert_erase w.elem_mem) rfl

@[simp]
theorem walkInsertEquiv_subset (J : Finset α) (r : ℕ) (v : WalkVertex J r) :
    (walkInsertEquiv J r v).subset = insert v.elem v.subset := by
  rfl

@[simp]
theorem walkInsertEquiv_elem (J : Finset α) (r : ℕ) (v : WalkVertex J r) :
    (walkInsertEquiv J r v).elem = v.elem := by
  rfl

@[simp]
theorem walkInsertEquiv_symm_subset (J : Finset α) (r : ℕ) (w : WalkMidVertex J r) :
    ((walkInsertEquiv J r).symm w).subset = w.subset.erase w.elem := by
  rfl

@[simp]
theorem walkInsertEquiv_symm_elem (J : Finset α) (r : ℕ) (w : WalkMidVertex J r) :
    ((walkInsertEquiv J r).symm w).elem = w.elem := by
  rfl

/-- Step 1 diffusion operator `D₁` of Algorithm 1 (`\label{algo1}`) on
`EuclideanSpace ℂ (WalkVertex J r)`:
`(D₁ ψ)(S, i) = (2 / (|J| - r)) ∑_{j ∈ J \ S} ψ(S, j) - ψ(S, i)`. -/
noncomputable def walkDiff1Linear (J : Finset α) (r : ℕ) :
    EuclideanSpace ℂ (WalkVertex J r) →ₗ[ℂ] EuclideanSpace ℂ (WalkVertex J r) where
  toFun ψ := WithLp.toLp 2 fun v ↦
    (2 / ((J.card - r : ℕ) : ℂ)) *
      (∑ u : WalkVertex J r with u.subset = v.subset, ψ.ofLp u) - ψ.ofLp v
  map_add' ψ φ := by
    ext v
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c ψ := by
    ext v
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Each `WalkVertex.subset`-fiber has cardinality `|J| - r`. -/
theorem card_walkVertex_fiber (J : Finset α) (r : ℕ) (v : WalkVertex J r) :
    (univ.filter fun u : WalkVertex J r ↦ u.subset = v.subset).card = J.card - r := by
  let emb : { x // x ∈ J \ v.subset } ↪ WalkVertex J r :=
    ⟨fun x ↦ ⟨v.subset, x.1, v.subset_sub, v.card_eq, x.2⟩,
      fun a b hab ↦ Subtype.ext (congrArg WalkVertex.elem hab)⟩
  have h : (univ.filter fun u : WalkVertex J r ↦ u.subset = v.subset) =
      (J \ v.subset).attach.map emb := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach]
    constructor
    · intro hu
      exact ⟨⟨u.elem, hu ▸ u.elem_mem⟩, WalkVertex.ext hu.symm rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [h, card_map, card_attach, card_sdiff_of_subset v.subset_sub, v.card_eq]

private theorem walkDiff1Linear_involutive (J : Finset α) {r : ℕ} (hr : r < J.card)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) :
    walkDiff1Linear J r (walkDiff1Linear J r ψ) = ψ := by
  have hne : ((J.card - r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext v
  simp only [walkDiff1Linear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  set c : ℂ := 2 / ((J.card - r : ℕ) : ℂ)
  set F : Finset (WalkVertex J r) := univ.filter fun u ↦ u.subset = v.subset
  have hFcard : (F.card : ℂ) = ((J.card - r : ℕ) : ℂ) := by
    exact_mod_cast card_walkVertex_fiber J r v
  have hsum_eq : ∀ u ∈ F,
      (∑ w ∈ univ.filter fun w : WalkVertex J r ↦ w.subset = u.subset, ψ.ofLp w) =
        ∑ w ∈ F, ψ.ofLp w := by
    intro u hu
    have hsu : u.subset = v.subset := (mem_filter.mp hu).2
    simp only [F, hsu]
  have hinner : ∑ u ∈ F, (c * (∑ w ∈ univ.filter fun w : WalkVertex J r ↦ w.subset = u.subset,
      ψ.ofLp w) - ψ.ofLp u) = ∑ w ∈ F, ψ.ofLp w := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ u ∈ F, c * (∑ w ∈ univ.filter fun w : WalkVertex J r ↦ w.subset = u.subset,
        ψ.ofLp w) = (F.card : ℂ) * (c * ∑ w ∈ F, ψ.ofLp w) := by
      calc
        _ = ∑ _u ∈ F, c * ∑ w ∈ F, ψ.ofLp w :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hsum_eq u hu]
        _ = (F.card : ℂ) * (c * ∑ w ∈ F, ψ.ofLp w) := by rw [sum_const, nsmul_eq_mul]
    rw [h1, hFcard]
    have hmul : ((J.card - r : ℕ) : ℂ) * c = 2 := by simp [c, mul_div_cancel₀ _ hne]
    calc
      ((J.card - r : ℕ) : ℂ) * (c * ∑ w ∈ F, ψ.ofLp w) - ∑ u ∈ F, ψ.ofLp u
          = (((J.card - r : ℕ) : ℂ) * c - 1) * ∑ w ∈ F, ψ.ofLp w := by ring
      _ = ∑ w ∈ F, ψ.ofLp w := by rw [hmul]; ring
  rw [show (∑ u ∈ univ.filter fun u : WalkVertex J r ↦ u.subset = v.subset,
      (c * (∑ w ∈ univ.filter fun w : WalkVertex J r ↦ w.subset = u.subset, ψ.ofLp w) -
        ψ.ofLp u)) = ∑ w ∈ F, ψ.ofLp w from hinner]
  ring

private theorem fiber_reflection_norm_sq {ι : Type*} (F : Finset ι) (f : ι → ℂ)
    {m : ℝ} (hm : m = (F.card : ℝ)) (hm0 : m ≠ 0) :
    ∑ x ∈ F, ‖((2 / m : ℝ) : ℂ) * (∑ w ∈ F, f w) - f x‖ ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 := by
  set A : ℂ := ∑ w ∈ F, f w
  have hterm : ∀ x ∈ F,
      ‖((2 / m : ℝ) : ℂ) * A - f x‖ ^ 2 =
        (4 / m ^ 2) * ‖A‖ ^ 2 - (4 / m) * (star A * f x).re + ‖f x‖ ^ 2 := by
    intro x _
    have hnorm : ‖((2 / m : ℝ) : ℂ) * A‖ ^ 2 = (4 / m ^ 2) * ‖A‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← hm, ← Finset.mul_sum]
  have hsum_re : ∑ x ∈ F, (star A * f x).re = ‖A‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    change (star A * A).re = ‖A‖ ^ 2
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsum_re]
  have hcancel : m * (4 / m ^ 2 * ‖A‖ ^ 2) - 4 / m * ‖A‖ ^ 2 = 0 := by
    field_simp [hm0]
    ring
  linarith

private theorem walkDiff1Linear_norm_map (J : Finset α) {r : ℕ} (hr : r < J.card)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) :
    ‖walkDiff1Linear J r ψ‖ = ‖ψ‖ := by
  have hneR : ((J.card - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ‖walkDiff1Linear J r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := WalkVertex.subset)
      (t := J.powersetCard r) (fun v _ ↦ mem_powersetCard.mpr ⟨v.subset_sub, v.card_eq⟩)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := WalkVertex.subset)
      (t := J.powersetCard r) (fun v _ ↦ mem_powersetCard.mpr ⟨v.subset_sub, v.card_eq⟩)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    set F : Finset (WalkVertex J r) := univ.filter fun v ↦ v.subset = S
    by_cases hFe : F.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hFe
      have hS_eq : v₀.subset = S := (mem_filter.mp hv₀).2
      have hFcard : ((J.card - r : ℕ) : ℝ) = (F.card : ℝ) := by
        exact_mod_cast (by simpa [F, hS_eq] using card_walkVertex_fiber J r v₀ :
          F.card = J.card - r).symm
      have hrew : ∑ v ∈ F, ‖(walkDiff1Linear J r ψ).ofLp v‖ ^ 2 =
          ∑ v ∈ F, ‖((2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) * (∑ w ∈ F, ψ.ofLp w) -
            ψ.ofLp v‖ ^ 2 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvs : v.subset = S := (mem_filter.mp hv).2
        simp only [walkDiff1Linear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hvs, F]
        push_cast
        rfl
      rw [hrew]
      exact fiber_reflection_norm_sq F ψ.ofLp hFcard hneR
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]
      simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Step 1 diffusion `D₁` of Algorithm 1 as a unitary (`LinearIsometryEquiv`) on
`EuclideanSpace ℂ (WalkVertex J r)` for `r < J.card`. -/
noncomputable def walkDiff1 (J : Finset α) {r : ℕ} (hr : r < J.card) :
    EuclideanSpace ℂ (WalkVertex J r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WalkVertex J r) :=
  { toLinearEquiv :=
      { toLinearMap := walkDiff1Linear J r
        invFun := walkDiff1Linear J r
        left_inv := walkDiff1Linear_involutive J hr
        right_inv := walkDiff1Linear_involutive J hr }
    norm_map' := walkDiff1Linear_norm_map J hr }

theorem walkDiff1_apply (J : Finset α) {r : ℕ} (hr : r < J.card)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) (v : WalkVertex J r) :
    (walkDiff1 J hr ψ).ofLp v =
      (2 / ((J.card - r : ℕ) : ℂ)) *
        (∑ u : WalkVertex J r with u.subset = v.subset, ψ.ofLp u) - ψ.ofLp v := by
  rfl

/-- Step 3 diffusion operator `D₂` of Algorithm 1 (`\label{algo1}`) on
`EuclideanSpace ℂ (WalkMidVertex J r)`:
`(D₂ φ)(S', i) = (2 / (r + 1)) ∑_{j ∈ S'} φ(S', j) - φ(S', i)`. -/
noncomputable def walkDiff2Linear (J : Finset α) (r : ℕ) :
    EuclideanSpace ℂ (WalkMidVertex J r) →ₗ[ℂ] EuclideanSpace ℂ (WalkMidVertex J r) where
  toFun φ := WithLp.toLp 2 fun w ↦
    (2 / ((r + 1 : ℕ) : ℂ)) *
      (∑ u : WalkMidVertex J r with u.subset = w.subset, φ.ofLp u) - φ.ofLp w
  map_add' ψ φ := by
    ext w
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c ψ := by
    ext w
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Each `WalkMidVertex.subset`-fiber has cardinality `r + 1`. -/
theorem card_walkMidVertex_fiber (J : Finset α) (r : ℕ) (w : WalkMidVertex J r) :
    (univ.filter fun u : WalkMidVertex J r ↦ u.subset = w.subset).card = r + 1 := by
  let emb : { x // x ∈ w.subset } ↪ WalkMidVertex J r :=
    ⟨fun x ↦ ⟨w.subset, x.1, w.subset_sub, w.card_eq, x.2⟩,
      fun a b hab ↦ Subtype.ext (congrArg WalkMidVertex.elem hab)⟩
  have h : (univ.filter fun u : WalkMidVertex J r ↦ u.subset = w.subset) =
      w.subset.attach.map emb := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach]
    constructor
    · intro hu
      exact ⟨⟨u.elem, hu ▸ u.elem_mem⟩, WalkMidVertex.ext hu.symm rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [h, card_map, card_attach, w.card_eq]

private theorem walkDiff2Linear_involutive (J : Finset α) (r : ℕ)
    (φ : EuclideanSpace ℂ (WalkMidVertex J r)) :
    walkDiff2Linear J r (walkDiff2Linear J r φ) = φ := by
  have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  ext w
  simp only [walkDiff2Linear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  set c : ℂ := 2 / ((r + 1 : ℕ) : ℂ)
  set F : Finset (WalkMidVertex J r) := univ.filter fun u ↦ u.subset = w.subset
  have hFcard : (F.card : ℂ) = ((r + 1 : ℕ) : ℂ) := by
    exact_mod_cast card_walkMidVertex_fiber J r w
  have hsum_eq : ∀ u ∈ F,
      (∑ x ∈ univ.filter fun x : WalkMidVertex J r ↦ x.subset = u.subset, φ.ofLp x) =
        ∑ x ∈ F, φ.ofLp x := by
    intro u hu
    have hsu : u.subset = w.subset := (mem_filter.mp hu).2
    simp only [F, hsu]
  have hinner : ∑ u ∈ F, (c * (∑ x ∈ univ.filter fun x : WalkMidVertex J r ↦ x.subset = u.subset,
      φ.ofLp x) - φ.ofLp u) = ∑ x ∈ F, φ.ofLp x := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ u ∈ F, c * (∑ x ∈ univ.filter fun x : WalkMidVertex J r ↦ x.subset = u.subset,
        φ.ofLp x) = (F.card : ℂ) * (c * ∑ x ∈ F, φ.ofLp x) := by
      calc
        _ = ∑ _u ∈ F, c * ∑ x ∈ F, φ.ofLp x :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hsum_eq u hu]
        _ = (F.card : ℂ) * (c * ∑ x ∈ F, φ.ofLp x) := by rw [sum_const, nsmul_eq_mul]
    rw [h1, hFcard]
    have hmul : ((r + 1 : ℕ) : ℂ) * c = 2 := by
      rw [show c = 2 / ((r + 1 : ℕ) : ℂ) from rfl, mul_div_cancel₀ _ hne]
    calc
      ((r + 1 : ℕ) : ℂ) * (c * ∑ x ∈ F, φ.ofLp x) - ∑ u ∈ F, φ.ofLp u
          = (((r + 1 : ℕ) : ℂ) * c - 1) * ∑ x ∈ F, φ.ofLp x := by ring
      _ = ∑ x ∈ F, φ.ofLp x := by rw [hmul]; ring
  rw [show (∑ u ∈ univ.filter fun u : WalkMidVertex J r ↦ u.subset = w.subset,
      (c * (∑ x ∈ univ.filter fun x : WalkMidVertex J r ↦ x.subset = u.subset, φ.ofLp x) -
        φ.ofLp u)) = ∑ x ∈ F, φ.ofLp x from hinner]
  ring

private theorem walkDiff2Linear_norm_map (J : Finset α) (r : ℕ)
    (φ : EuclideanSpace ℂ (WalkMidVertex J r)) :
    ‖walkDiff2Linear J r φ‖ = ‖φ‖ := by
  have hneR : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hsq : ‖walkDiff2Linear J r φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := WalkMidVertex.subset)
      (t := J.powersetCard (r + 1)) (fun v _ ↦ mem_powersetCard.mpr ⟨v.subset_sub, v.card_eq⟩)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := WalkMidVertex.subset)
      (t := J.powersetCard (r + 1)) (fun v _ ↦ mem_powersetCard.mpr ⟨v.subset_sub, v.card_eq⟩)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    set F : Finset (WalkMidVertex J r) := univ.filter fun v ↦ v.subset = S
    by_cases hFe : F.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hFe
      have hS_eq : w₀.subset = S := (mem_filter.mp hw₀).2
      have hFcard : ((r + 1 : ℕ) : ℝ) = (F.card : ℝ) := by
        exact_mod_cast (by simpa [F, hS_eq] using card_walkMidVertex_fiber J r w₀ :
          F.card = r + 1).symm
      have hrew : ∑ w ∈ F, ‖(walkDiff2Linear J r φ).ofLp w‖ ^ 2 =
          ∑ w ∈ F, ‖((2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (∑ u ∈ F, φ.ofLp u) -
            φ.ofLp w‖ ^ 2 := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hws : w.subset = S := (mem_filter.mp hw).2
        simp only [walkDiff2Linear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hws, F]
        push_cast
        rfl
      rw [hrew]
      exact fiber_reflection_norm_sq F φ.ofLp hFcard hneR
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]
      simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Step 3 diffusion `D₂` of Algorithm 1 as a unitary (`LinearIsometryEquiv`) on
`EuclideanSpace ℂ (WalkMidVertex J r)`. -/
noncomputable def walkDiff2 (J : Finset α) (r : ℕ) :
    EuclideanSpace ℂ (WalkMidVertex J r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WalkMidVertex J r) :=
  { toLinearEquiv :=
      { toLinearMap := walkDiff2Linear J r
        invFun := walkDiff2Linear J r
        left_inv := walkDiff2Linear_involutive J r
        right_inv := walkDiff2Linear_involutive J r }
    norm_map' := walkDiff2Linear_norm_map J r }

theorem walkDiff2_apply (J : Finset α) (r : ℕ)
    (φ : EuclideanSpace ℂ (WalkMidVertex J r)) (w : WalkMidVertex J r) :
    (walkDiff2 J r φ).ofLp w =
      (2 / ((r + 1 : ℕ) : ℂ)) *
        (∑ u : WalkMidVertex J r with u.subset = w.subset, φ.ofLp u) - φ.ofLp w := by
  rfl

/-- Step 2 insertion operator of Algorithm 1 (`|S, i⟩ ↦ |S ∪ {i}, i⟩`). -/
noncomputable def walkInsert (J : Finset α) (r : ℕ) :
    EuclideanSpace ℂ (WalkVertex J r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WalkMidVertex J r) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (walkInsertEquiv J r)

/-- Step 4 deletion operator of Algorithm 1 (`|S', i⟩ ↦ |S' \ {i}, i⟩`). -/
noncomputable def walkRemove (J : Finset α) (r : ℕ) :
    EuclideanSpace ℂ (WalkMidVertex J r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WalkVertex J r) :=
  (walkInsert J r).symm

theorem walkInsert_apply (J : Finset α) (r : ℕ)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) (w : WalkMidVertex J r) :
    (walkInsert J r ψ).ofLp w = ψ.ofLp ((walkInsertEquiv J r).symm w) := by
  rfl

theorem walkRemove_apply (J : Finset α) (r : ℕ)
    (φ : EuclideanSpace ℂ (WalkMidVertex J r)) (v : WalkVertex J r) :
    (walkRemove J r φ).ofLp v = φ.ofLp (walkInsertEquiv J r v) := by
  simp [walkRemove, walkInsert]

/-- One full step of Ambainis's quantum walk (Algorithm 1, Steps 1–4):
`W = walkRemove ∘ walkDiff2 ∘ walkInsert ∘ walkDiff1`. -/
noncomputable def walkStep (J : Finset α) {r : ℕ} (hr : r < J.card) :
    EuclideanSpace ℂ (WalkVertex J r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WalkVertex J r) :=
  (walkDiff1 J hr).trans ((walkInsert J r).trans ((walkDiff2 J r).trans (walkRemove J r)))

theorem walkStep_apply (J : Finset α) {r : ℕ} (hr : r < J.card)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) :
    walkStep J hr ψ = walkRemove J r (walkDiff2 J r (walkInsert J r (walkDiff1 J hr ψ))) := by
  rfl

/-- Uniform superposition over `WalkVertex J r`. -/
noncomputable def walkUniform (J : Finset α) (r : ℕ) : EuclideanSpace ℂ (WalkVertex J r) :=
  WithLp.toLp 2 fun _ ↦ ((Real.sqrt (Fintype.card (WalkVertex J r)) : ℝ)⁻¹ : ℂ)

theorem walkUniform_apply (J : Finset α) (r : ℕ) (v : WalkVertex J r) :
    (walkUniform J r).ofLp v = ((Real.sqrt (Fintype.card (WalkVertex J r)) : ℝ)⁻¹ : ℂ) := by
  rfl

theorem norm_walkUniform (J : Finset α) {r : ℕ} (hr : r < J.card) :
    ‖walkUniform J r‖ = 1 := by
  have hcard_pos : 0 < Fintype.card (WalkVertex J r) := by
    rw [card_walkVertex]
    exact Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt hr)) (Nat.sub_pos_of_lt hr)
  have hsq : ‖walkUniform J r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [walkUniform, PiLp.toLp_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), sum_const, card_univ, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')
  nlinarith [norm_nonneg (walkUniform J r)]

/-! #### Product state space for two-walk claw finding (Algorithm 2) -/

/-- State space `ℂ^{WalkVertex J₁ r₁ × WalkVertex J₂ r₂}` of Algorithm 2 (`\label{algo2}`). -/
abbrev ClawState (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ) :=
  EuclideanSpace ℂ (WalkVertex J₁ r₁ × WalkVertex J₂ r₂)

/-- Initial uniform superposition `|ψ_start⟩` of Algorithm 2 (Step 1). -/
noncomputable def clawStartState (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ) :
    ClawState J₁ r₁ J₂ r₂ :=
  WithLp.toLp 2 fun _ ↦
    ((Real.sqrt (Fintype.card (WalkVertex J₁ r₁ × WalkVertex J₂ r₂)) : ℝ)⁻¹ : ℂ)

theorem norm_clawStartState (J₁ : Finset α) {r₁ : ℕ} (hr₁ : r₁ < J₁.card)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : r₂ < J₂.card) :
    ‖clawStartState J₁ r₁ J₂ r₂‖ = 1 := by
  have h1 : 0 < Fintype.card (WalkVertex J₁ r₁) := by
    rw [card_walkVertex]
    exact Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt hr₁)) (Nat.sub_pos_of_lt hr₁)
  have h2 : 0 < Fintype.card (WalkVertex J₂ r₂) := by
    rw [card_walkVertex]
    exact Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt hr₂)) (Nat.sub_pos_of_lt hr₂)
  have hpos : 0 < Fintype.card (WalkVertex J₁ r₁ × WalkVertex J₂ r₂) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos h1 h2
  have hsq : ‖clawStartState J₁ r₁ J₂ r₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [clawStartState, PiLp.toLp_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), sum_const, card_univ, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
  nlinarith [norm_nonneg (clawStartState J₁ r₁ J₂ r₂)]

/-- Set of basis states `(v₁, v₂)` containing a claw `(j₁, j₂) ∈ S₁ × S₂` for relation `R`. -/
def clawMarkedSet (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ)
    (R : α → α → Prop) [DecidableRel R] :
    Finset (WalkVertex J₁ r₁ × WalkVertex J₂ r₂) :=
  univ.filter fun p ↦ ∃ j₁ ∈ p.1.subset, ∃ j₂ ∈ p.2.subset, R j₁ j₂

theorem mem_clawMarkedSet_iff (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ)
    (R : α → α → Prop) [DecidableRel R] (p : WalkVertex J₁ r₁ × WalkVertex J₂ r₂) :
    p ∈ clawMarkedSet J₁ r₁ J₂ r₂ R ↔ ∃ j₁ ∈ p.1.subset, ∃ j₂ ∈ p.2.subset, R j₁ j₂ := by
  simp [clawMarkedSet]

/-- Phase-flip unitary of Algorithm 2 (Step 3), negating basis states in `clawMarkedSet`. -/
noncomputable def clawPhaseFlip (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ)
    (R : α → α → Prop) [DecidableRel R] :
    ClawState J₁ r₁ J₂ r₂ ≃ₗᵢ[ℂ] ClawState J₁ r₁ J₂ r₂ :=
  { toLinearEquiv :=
      { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦
          if p ∈ clawMarkedSet J₁ r₁ J₂ r₂ R then -ψ.ofLp p else ψ.ofLp p
        invFun := fun ψ ↦ WithLp.toLp 2 fun p ↦
          if p ∈ clawMarkedSet J₁ r₁ J₂ r₂ R then -ψ.ofLp p else ψ.ofLp p
        map_add' := fun ψ φ ↦ by
          ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun c ψ ↦ by
          ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring
        left_inv := fun ψ ↦ by ext p; simp only; split_ifs <;> simp
        right_inv := fun ψ ↦ by ext p; simp only; split_ifs <;> simp }
    norm_map' := fun ψ ↦ by
      have hsq : ‖(WithLp.toLp 2 fun p ↦
          if p ∈ clawMarkedSet J₁ r₁ J₂ r₂ R then -ψ.ofLp p else ψ.ofLp p :
          ClawState J₁ r₁ J₂ r₂)‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only
        split_ifs <;> simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

theorem clawPhaseFlip_apply (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ)
    (R : α → α → Prop) [DecidableRel R] (ψ : ClawState J₁ r₁ J₂ r₂)
    (p : WalkVertex J₁ r₁ × WalkVertex J₂ r₂) :
    (clawPhaseFlip J₁ r₁ J₂ r₂ R ψ).ofLp p =
      if p ∈ clawMarkedSet J₁ r₁ J₂ r₂ R then -ψ.ofLp p else ψ.ofLp p := by
  rfl

/-- Tensor product of two linear isometry equivalences on finite Euclidean spaces:
`(U₁ ⊗ U₂) (ψ₁ ⊗ ψ₂) = (U₁ ψ₁) ⊗ (U₂ ψ₂)`. -/
noncomputable def prodUnitary {A B : Type*} [Fintype A] [Fintype B]
    (U₁ : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (U₂ : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × B) :=
  let curryL : EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : A ↦ EuclideanSpace ℂ B) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd A B).symm).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : A ↦ fun _ : B ↦ ℂ)
  let swapAB : EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (B × A) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm A B)
  let curryR : EuclideanSpace ℂ (B × A) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : B ↦ EuclideanSpace ℂ A) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd B A).symm).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : B ↦ fun _ : A ↦ ℂ)
  let onRight : EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × B) :=
    curryL.trans ((LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ U₂).trans curryL.symm)
  let onLeft : EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × B) :=
    swapAB.trans (curryR.trans
      ((LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ U₁).trans (curryR.symm.trans swapAB.symm)))
  onRight.trans onLeft

/-- Pure tensor state `ψ₁ ⊗ ψ₂` on `EuclideanSpace ℂ (A × B)`. -/
noncomputable def prodKet {A B : Type*} (ψ₁ : EuclideanSpace ℂ A) (ψ₂ : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (A × B) :=
  WithLp.toLp 2 fun p ↦ ψ₁.ofLp p.1 * ψ₂.ofLp p.2

@[simp]
theorem prodKet_apply {A B : Type*} (ψ₁ : EuclideanSpace ℂ A) (ψ₂ : EuclideanSpace ℂ B)
    (a : A) (b : B) : (prodKet ψ₁ ψ₂).ofLp (a, b) = ψ₁.ofLp a * ψ₂.ofLp b := by
  rfl

/-- `prodUnitary U₁ U₂` acts on pure tensors as `(U₁ ψ₁) ⊗ (U₂ ψ₂)`. -/
theorem prodUnitary_prodKet {A B : Type*} [Fintype A] [Fintype B]
    (U₁ : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (U₂ : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ₁ : EuclideanSpace ℂ A) (ψ₂ : EuclideanSpace ℂ B) :
    prodUnitary U₁ U₂ (prodKet ψ₁ ψ₂) = prodKet (U₁ ψ₁) (U₂ ψ₂) := by
  ext ⟨a, b⟩
  -- Unfold `prodUnitary` step by step via fiberwise linearity.
  have hR : ∀ (φ₁ : EuclideanSpace ℂ A) (φ₂ : EuclideanSpace ℂ B) (x : A) (y : B),
      (((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd A B).symm).trans
        (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : A ↦ fun _ : B ↦ ℂ)).trans
        ((LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ U₂).trans
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd A B).symm).trans
            (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : A ↦ fun _ : B ↦ ℂ)).symm)
        (prodKet φ₁ φ₂)).ofLp (x, y) = φ₁.ofLp x * (U₂ φ₂).ofLp y := by
    intro φ₁ φ₂ x y
    change (U₂ (WithLp.toLp 2 fun y' ↦ φ₁.ofLp x * φ₂.ofLp y')).ofLp y = _
    have hsmul : (WithLp.toLp 2 fun y' ↦ φ₁.ofLp x * φ₂.ofLp y' : EuclideanSpace ℂ B) =
        φ₁.ofLp x • φ₂ := by
      ext y'; simp
    rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hmid :
      (((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd A B).symm).trans
        (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : A ↦ fun _ : B ↦ ℂ)).trans
        ((LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ U₂).trans
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd A B).symm).trans
            (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : A ↦ fun _ : B ↦ ℂ)).symm)
        (prodKet ψ₁ ψ₂)) = prodKet ψ₁ (U₂ ψ₂) := by
    ext ⟨x, y⟩
    exact hR ψ₁ ψ₂ x y
  change _ = (U₁ ψ₁).ofLp a * (U₂ ψ₂).ofLp b
  unfold prodUnitary
  rw [LinearIsometryEquiv.trans_apply, hmid]
  change (U₁ (WithLp.toLp 2 fun x' ↦ ψ₁.ofLp x' * (U₂ ψ₂).ofLp b)).ofLp a = _
  have hsmul : (WithLp.toLp 2 fun x' ↦ ψ₁.ofLp x' * (U₂ ψ₂).ofLp b : EuclideanSpace ℂ A) =
      (U₂ ψ₂).ofLp b • ψ₁ := by
    ext x'; simp [mul_comm]
  rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Inner product of pure tensors factors as the product of inner products. -/
theorem inner_prodKet {A B : Type*} [Fintype A] [Fintype B]
    (u₁ v₁ : EuclideanSpace ℂ A) (u₂ v₂ : EuclideanSpace ℂ B) :
    @inner ℂ _ _ (prodKet u₁ u₂) (prodKet v₁ v₂) =
      @inner ℂ _ _ u₁ v₁ * @inner ℂ _ _ u₂ v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, prodKet_apply, Fintype.sum_prod_type,
    map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- `clawStartState` is the pure tensor `walkUniform J₁ r₁ ⊗ walkUniform J₂ r₂`. -/
theorem clawStartState_eq_prodKet (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ) :
    clawStartState J₁ r₁ J₂ r₂ = prodKet (walkUniform J₁ r₁) (walkUniform J₂ r₂) := by
  ext ⟨v₁, v₂⟩
  simp only [clawStartState, prodKet_apply, walkUniform, PiLp.toLp_apply, Fintype.card_prod,
    Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, Complex.ofReal_mul]

/-- The `t₁`-step / `t₂`-step product walk operator `W₁^{t₁} ⊗ W₂^{t₂}` of Algorithm 2
(Steps 4–5). -/
noncomputable def clawWalkOp (J₁ : Finset α) {r₁ : ℕ} (hr₁ : r₁ < J₁.card)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : r₂ < J₂.card) (t₁ t₂ : ℕ) :
    ClawState J₁ r₁ J₂ r₂ ≃ₗᵢ[ℂ] ClawState J₁ r₁ J₂ r₂ :=
  prodUnitary ((walkStep J₁ hr₁) ^ t₁) ((walkStep J₂ hr₂) ^ t₂)

theorem clawWalkOp_prodKet (J₁ : Finset α) {r₁ : ℕ} (hr₁ : r₁ < J₁.card)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : r₂ < J₂.card) (t₁ t₂ : ℕ)
    (ψ₁ : EuclideanSpace ℂ (WalkVertex J₁ r₁)) (ψ₂ : EuclideanSpace ℂ (WalkVertex J₂ r₂)) :
    clawWalkOp J₁ hr₁ J₂ hr₂ t₁ t₂ (prodKet ψ₁ ψ₂) =
      prodKet (((walkStep J₁ hr₁) ^ t₁) ψ₁) (((walkStep J₂ hr₂) ^ t₂) ψ₂) :=
  prodUnitary_prodKet _ _ ψ₁ ψ₂

/-- One outer iteration of Algorithm 2 (`(W₁^{t₁} ⊗ W₂^{t₂}) ∘ R_claw`). -/
noncomputable def clawIter (J₁ : Finset α) {r₁ : ℕ} (hr₁ : r₁ < J₁.card)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : r₂ < J₂.card)
    (R : α → α → Prop) [DecidableRel R] (t₁ t₂ : ℕ) :
    ClawState J₁ r₁ J₂ r₂ ≃ₗᵢ[ℂ] ClawState J₁ r₁ J₂ r₂ :=
  (clawPhaseFlip J₁ r₁ J₂ r₂ R).trans (clawWalkOp J₁ hr₁ J₂ hr₂ t₁ t₂)

theorem clawIter_apply (J₁ : Finset α) {r₁ : ℕ} (hr₁ : r₁ < J₁.card)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : r₂ < J₂.card)
    (R : α → α → Prop) [DecidableRel R] (t₁ t₂ : ℕ) (ψ : ClawState J₁ r₁ J₂ r₂) :
    clawIter J₁ hr₁ J₂ hr₂ R t₁ t₂ ψ =
      clawWalkOp J₁ hr₁ J₂ hr₂ t₁ t₂ (clawPhaseFlip J₁ r₁ J₂ r₂ R ψ) := by
  rfl

/-- Measurement probability of observing a claw `(j₁, j₂) ∈ S₁ × S₂` in state `ψ`
(Algorithm 2 Step 6, using `Cslib.Quantum.measureProb`). -/
noncomputable def clawSuccessProb (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ)
    (R : α → α → Prop) [DecidableRel R] (ψ : ClawState J₁ r₁ J₂ r₂) : ℝ :=
  measureProb ψ (clawMarkedSet J₁ r₁ J₂ r₂ R)

theorem clawSuccessProb_eq (J₁ : Finset α) (r₁ : ℕ) (J₂ : Finset α) (r₂ : ℕ)
    (R : α → α → Prop) [DecidableRel R] (ψ : ClawState J₁ r₁ J₂ r₂) :
    clawSuccessProb J₁ r₁ J₂ r₂ R ψ = measureProb ψ (clawMarkedSet J₁ r₁ J₂ r₂ R) := by
  rfl

/-- Exact number of oracle queries made by Algorithm 2 with subset sizes `(r₁, r₂)`, walk lengths
`(t₁, t₂)`, and `K` outer iterations: `r₁ + r₂` setup queries plus `2 t₁ + 2 t₂` queries per
iteration (2 queries per Algorithm 1 step). -/
def clawQueryCount (r₁ r₂ t₁ t₂ K : ℕ) : ℕ :=
  r₁ + r₂ + K * (2 * t₁ + 2 * t₂)

theorem clawQueryCount_eq (r₁ r₂ t₁ t₂ K : ℕ) :
    clawQueryCount r₁ r₂ t₁ t₂ K = r₁ + r₂ + K * (2 * t₁ + 2 * t₂) := by
  rfl

end QuantumWalk

/-! ### Register qubit counts (Algorithm 3, Section 4.3, Section 5) -/

/-- Total number of qubits allocated by Algorithm 3 (line 288):
for each `b ∈ {1, 2}`, registers `s_b, f_b, t_b, a_b` hold
`r(u+1)`, `r v w`, `u+1`, and `u+1+vw` qubits respectively. -/
noncomputable def algo3Qubits (u v w : ℕ) (r : ℝ) : ℝ :=
  2 * (r * (u + 1 + v * w) + 2 * (u + 1) + v * w)

theorem algo3Qubits_eq (u v w : ℕ) (r : ℝ) :
    algo3Qubits u v w r = 2 * (r * (u + 1 + v * w) + 2 * (u + 1) + v * w) := by
  rfl

/-- Total qubits for the 6-round Feistel-2* attack with even block size `n`
(`u = v = n / 2`, `w = 2`, `r = 2^{n/3}`). -/
noncomputable def feistelAttackQubits (n : ℕ) : ℝ :=
  algo3Qubits (n / 2) (n / 2) 2 ((2 : ℝ) ^ ((n : ℝ) / 3))

theorem feistelAttackQubits_eq (n : ℕ) :
    feistelAttackQubits n = algo3Qubits (n / 2) (n / 2) 2 ((2 : ℝ) ^ ((n : ℝ) / 3)) := by
  rfl

/-! ### Section 4.3: Simeck32/64 round function -/

/-- The 16-bit Simeck32/64 round function `f(x) = (x & (x <<< 5)) ⊕ (x <<< 1)`
(Section 4.3, Figure 4). -/
@[expose] def simeckRoundFn (x : BitVec 16) : BitVec 16 :=
  (x &&& x.rotateLeft 5) ^^^ x.rotateLeft 1

end Papers.arxiv_2309_13548
