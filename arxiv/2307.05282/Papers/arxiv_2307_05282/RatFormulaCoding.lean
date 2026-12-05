module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.RatMDP

/-!
# Primitive-Recursive Formula Coding for Rational HyperPCTL and AHyperPCTL

This module constructs a `Denumerable` binary syntax tree `SymTree` and proves `Primcodable`
instances for `RatHyperPCTLFormula ℕ` and `RatAHyperPCTLFormula ℕ` (with zero orphan instances),
supporting the formal undecidability reduction in Theorem 1 (`main.tex:1009-1014`).

## Main definitions

* `SymTree`: binary syntax tree with natural-number leaves and tagged internal nodes.
* `ratHyperSchedToTree`, `ratSchedToTree`: canonical injective tree encodings.
* `treeToRatHyperSched`, `treeToRatSched`: partial decoders inverting the tree encodings.
* `checkTreeKind`: primitive-recursive well-formedness checker on `SymTree`.

## Main results

* `Primcodable (RatHyperPCTLFormula ℕ)` and `Primcodable (RatAHyperPCTLFormula ℕ)`.
* `primrec_ratAHyperPCTL_iff`: primitive recursiveness criterion via `ratSchedToTree`.
-/

public section

namespace Papers.arxiv_2307_05282

/-! ### Binary-Tree Coding and `Denumerable SymTree` -/

section SymTreeSec

/-- Binary syntax tree with natural-number leaves and tagged internal nodes, providing a
`Denumerable` / `Primcodable` carrier for all rational HyperPCTL and AHyperPCTL formulas. -/
inductive SymTree : Type where
  | leaf : ℕ → SymTree
  | node : ℕ → SymTree → SymTree → SymTree
  deriving DecidableEq

/-- Canonical bijection `SymTree → ℕ`. -/
def SymTree.toNat : SymTree → ℕ
  | .leaf n => 2 * n
  | .node tag l r => 2 * Nat.pair tag (Nat.pair l.toNat r.toNat) + 1

/-- Inverse bijection `ℕ → SymTree`. -/
def SymTree.ofNat (m : ℕ) : SymTree :=
  if h : m % 2 = 0 then
    .leaf (m / 2)
  else
    let p := (m / 2).unpair
    let q := p.2.unpair
    have hl : q.1 < m := by
      have h1 : q.1 ≤ p.2 := Nat.unpair_left_le p.2
      have h2 : p.2 ≤ m / 2 := Nat.unpair_right_le (m / 2)
      omega
    have hr : q.2 < m := by
      have h1 : q.2 ≤ p.2 := Nat.unpair_right_le p.2
      have h2 : p.2 ≤ m / 2 := Nat.unpair_right_le (m / 2)
      omega
    .node p.1 (SymTree.ofNat q.1) (SymTree.ofNat q.2)
termination_by m

theorem SymTree.ofNat_toNat (t : SymTree) : SymTree.ofNat t.toNat = t := by
  induction t with
  | leaf n =>
    rw [SymTree.toNat, SymTree.ofNat]
    simp
  | node tag l r ihl ihr =>
    rw [SymTree.toNat, SymTree.ofNat]
    have hmod : (2 * Nat.pair tag (Nat.pair l.toNat r.toNat) + 1) % 2 = 1 := by omega
    have hdiv : (2 * Nat.pair tag (Nat.pair l.toNat r.toNat) + 1) / 2 =
        Nat.pair tag (Nat.pair l.toNat r.toNat) := by omega
    simp [hmod, hdiv, ihl, ihr]

theorem SymTree.toNat_ofNat (m : ℕ) : (SymTree.ofNat m).toNat = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [SymTree.ofNat]
    split_ifs with h
    · simp only [SymTree.toNat]; omega
    · simp only [SymTree.toNat]
      set p := (m / 2).unpair
      set q := p.2.unpair
      have hl : q.1 < m := by
        have h1 : q.1 ≤ p.2 := Nat.unpair_left_le p.2
        have h2 : p.2 ≤ m / 2 := Nat.unpair_right_le (m / 2)
        omega
      have hr : q.2 < m := by
        have h1 : q.2 ≤ p.2 := Nat.unpair_right_le p.2
        have h2 : p.2 ≤ m / 2 := Nat.unpair_right_le (m / 2)
        omega
      rw [ih q.1 hl, ih q.2 hr, Nat.pair_unpair, Nat.pair_unpair]
      omega

instance : Denumerable SymTree :=
  Denumerable.mk'
    { toFun := SymTree.toNat
      invFun := SymTree.ofNat
      left_inv := SymTree.ofNat_toNat
      right_inv := SymTree.toNat_ofNat }

theorem SymTree.primrec_leaf : Primrec SymTree.leaf := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun _ => rfl

theorem SymTree.primrec_node {α : Type*} [Primcodable α]
    {ft : α → ℕ} {fl fr : α → SymTree} (hft : Primrec ft) (hfl : Primrec fl) (hfr : Primrec fr) :
    Primrec (fun a => SymTree.node (ft a) (fl a) (fr a)) := by
  rw [← Primrec.encode_iff]
  have hpair := Primrec₂.natPair.comp hft
    (Primrec₂.natPair.comp (Primrec.encode_iff.2 hfl) (Primrec.encode_iff.2 hfr))
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hpair)
    (Primrec.const 1)).of_eq fun _ => rfl

end SymTreeSec

/-! ### Formula Encoders and Decoders -/

section FormulaCoding

/-- Encode `RelOp` into `ℕ` (`0..5`). -/
def relOpToNat : RelOp → ℕ
  | .le => 0
  | .lt => 1
  | .eq => 2
  | .ne => 3
  | .gt => 4
  | .ge => 5

/-- Decode `0..5` into `RelOp`. -/
def natToRelOp : ℕ → Option RelOp
  | 0 => some .le
  | 1 => some .lt
  | 2 => some .eq
  | 3 => some .ne
  | 4 => some .gt
  | 5 => some .ge
  | _ => none

theorem natToRelOp_relOpToNat (op : RelOp) : natToRelOp (relOpToNat op) = some op := by
  cases op <;> rfl

private theorem relOpToNat_lt (op : RelOp) : relOpToNat op < 6 := by
  cases op <;> decide

private theorem relOpToNat_of_natToRelOp {k : ℕ} {op : RelOp} (h : natToRelOp k = some op) :
    relOpToNat op = k := by
  rcases k with _ | _ | _ | _ | _ | _ | k' <;>
    simp only [natToRelOp, Option.some.injEq] at h
  all_goals first | (subst h; rfl) | cases h

private theorem natToRelOp_isSome_iff (k : ℕ) : (natToRelOp k).isSome = decide (k < 6) := by
  rcases k with _ | _ | _ | _ | _ | _ | k' <;> simp [natToRelOp]

mutual
  /-- Encode `RatNQFormula ℕ l` into `SymTree`. -/
  def ratNQToTree {l : ℕ} : RatNQFormula ℕ l → SymTree
    | .tt => .leaf 0
    | .atom a i => .node 1 (.leaf a) (.leaf i.1)
    | .and φ₁ φ₂ => .node 2 (ratNQToTree φ₁) (ratNQToTree φ₂)
    | .not φ => .node 3 (ratNQToTree φ) (.leaf 0)
    | .rel op e₁ e₂ => .node (10 + relOpToNat op) (ratProbToTree e₁) (ratProbToTree e₂)

  /-- Encode `RatProbExpr ℕ l` into `SymTree`. -/
  def ratProbToTree {l : ℕ} : RatProbExpr ℕ l → SymTree
    | .prob ψ => .node 4 (ratPathToTree ψ) (.leaf 0)
    | .const q => .node 5 (.leaf (Encodable.encode (ratToRaw q))) (.leaf 0)
    | .add e₁ e₂ => .node 6 (ratProbToTree e₁) (ratProbToTree e₂)
    | .sub e₁ e₂ => .node 7 (ratProbToTree e₁) (ratProbToTree e₂)
    | .mul e₁ e₂ => .node 8 (ratProbToTree e₁) (ratProbToTree e₂)

  /-- Encode `RatPathFormula ℕ l` into `SymTree`. -/
  def ratPathToTree {l : ℕ} : RatPathFormula ℕ l → SymTree
    | .next φ => .node 9 (ratNQToTree φ) (.leaf 0)
    | .until φ₁ φ₂ => .node 20 (ratNQToTree φ₁) (ratNQToTree φ₂)
end

/-- Encode `RatHyperStateFormula ℕ nSched nState` into `SymTree`. -/
def ratHyperStateToTree : ∀ {nSched nState : ℕ}, RatHyperStateFormula ℕ nSched nState → SymTree
  | _, _, .forallState v φ => .node 30 (.leaf v.1) (ratHyperStateToTree φ)
  | _, _, .existsState v φ => .node 31 (.leaf v.1) (ratHyperStateToTree φ)
  | _, _, .ofNQ φ => .node 32 (ratNQToTree φ) (.leaf 0)

/-- Encode `RatHyperSchedFormula ℕ nSched` into `SymTree`. -/
def ratHyperSchedToTree : ∀ {nSched : ℕ}, RatHyperSchedFormula ℕ nSched → SymTree
  | _, .forallSched φ => .node 33 (ratHyperSchedToTree φ) (.leaf 0)
  | _, .existsSched φ => .node 34 (ratHyperSchedToTree φ) (.leaf 0)
  | _, .ofState φ => .node 35 (ratHyperStateToTree φ) (.leaf 0)

/-- Encode `RatStutterFormula ℕ nState nStut` into `SymTree`. -/
def ratStutToTree : ∀ {nState nStut : ℕ}, RatStutterFormula ℕ nState nStut → SymTree
  | _, _, .forallStut v φ => .node 40 (.leaf v.1) (ratStutToTree φ)
  | _, _, .existsStut v φ => .node 41 (.leaf v.1) (ratStutToTree φ)
  | _, _, .ofNQ φ => .node 42 (ratNQToTree φ) (.leaf 0)

/-- Encode `RatStateFormula ℕ nSched nState` into `SymTree`. -/
def ratStateToTree : ∀ {nSched nState : ℕ}, RatStateFormula ℕ nSched nState → SymTree
  | _, _, .forallState v φ => .node 43 (.leaf v.1) (ratStateToTree φ)
  | _, _, .existsState v φ => .node 44 (.leaf v.1) (ratStateToTree φ)
  | _, _, .ofStut φ => .node 45 (ratStutToTree φ) (.leaf 0)

/-- Encode `RatSchedFormula ℕ nSched` into `SymTree`. -/
def ratSchedToTree : ∀ {nSched : ℕ}, RatSchedFormula ℕ nSched → SymTree
  | _, .forallSched φ => .node 46 (ratSchedToTree φ) (.leaf 0)
  | _, .existsSched φ => .node 47 (ratSchedToTree φ) (.leaf 0)
  | _, .ofState φ => .node 48 (ratStateToTree φ) (.leaf 0)

@[simp] theorem ratNQToTree_tt {l : ℕ} : ratNQToTree (l := l) .tt = .leaf 0 := by
  rw [ratNQToTree]
@[simp] theorem ratNQToTree_atom {l : ℕ} (a : ℕ) (i : Fin l) :
    ratNQToTree (.atom a i) = .node 1 (.leaf a) (.leaf i.1) := by rw [ratNQToTree]
@[simp] theorem ratNQToTree_and {l : ℕ} (φ₁ φ₂ : RatNQFormula ℕ l) :
    ratNQToTree (.and φ₁ φ₂) = .node 2 (ratNQToTree φ₁) (ratNQToTree φ₂) := by
  rw [ratNQToTree]
@[simp] theorem ratNQToTree_not {l : ℕ} (φ : RatNQFormula ℕ l) :
    ratNQToTree (.not φ) = .node 3 (ratNQToTree φ) (.leaf 0) := by rw [ratNQToTree]
@[simp] theorem ratNQToTree_rel {l : ℕ} (op : RelOp) (e₁ e₂ : RatProbExpr ℕ l) :
    ratNQToTree (.rel op e₁ e₂) =
      .node (10 + relOpToNat op) (ratProbToTree e₁) (ratProbToTree e₂) := by
  rw [ratNQToTree]
@[simp] theorem ratProbToTree_prob {l : ℕ} (ψ : RatPathFormula ℕ l) :
    ratProbToTree (.prob ψ) = .node 4 (ratPathToTree ψ) (.leaf 0) := by rw [ratProbToTree]
@[simp] theorem ratProbToTree_const {l : ℕ} (q : ℚ) :
    ratProbToTree (l := l) (.const q) =
      .node 5 (.leaf (Encodable.encode (ratToRaw q))) (.leaf 0) := by
  rw [ratProbToTree]
@[simp] theorem ratProbToTree_add {l : ℕ} (e₁ e₂ : RatProbExpr ℕ l) :
    ratProbToTree (.add e₁ e₂) = .node 6 (ratProbToTree e₁) (ratProbToTree e₂) := by
  rw [ratProbToTree]
@[simp] theorem ratProbToTree_sub {l : ℕ} (e₁ e₂ : RatProbExpr ℕ l) :
    ratProbToTree (.sub e₁ e₂) = .node 7 (ratProbToTree e₁) (ratProbToTree e₂) := by
  rw [ratProbToTree]
@[simp] theorem ratProbToTree_mul {l : ℕ} (e₁ e₂ : RatProbExpr ℕ l) :
    ratProbToTree (.mul e₁ e₂) = .node 8 (ratProbToTree e₁) (ratProbToTree e₂) := by
  rw [ratProbToTree]
@[simp] theorem ratPathToTree_next {l : ℕ} (φ : RatNQFormula ℕ l) :
    ratPathToTree (.next φ) = .node 9 (ratNQToTree φ) (.leaf 0) := by rw [ratPathToTree]
@[simp] theorem ratPathToTree_until {l : ℕ} (φ₁ φ₂ : RatNQFormula ℕ l) :
    ratPathToTree (.until φ₁ φ₂) = .node 20 (ratNQToTree φ₁) (ratNQToTree φ₂) := by
  rw [ratPathToTree]
@[simp] theorem ratStutToTree_forallStut {nSt nSu : ℕ} (v : Fin nSt)
    (φ : RatStutterFormula ℕ nSt (nSu + 1)) :
    ratStutToTree (.forallStut v φ) = .node 40 (.leaf v.1) (ratStutToTree φ) := by
  rw [ratStutToTree]
@[simp] theorem ratStutToTree_existsStut {nSt nSu : ℕ} (v : Fin nSt)
    (φ : RatStutterFormula ℕ nSt (nSu + 1)) :
    ratStutToTree (.existsStut v φ) = .node 41 (.leaf v.1) (ratStutToTree φ) := by
  rw [ratStutToTree]
@[simp] theorem ratStutToTree_ofNQ {nSt nSu : ℕ} (φ : RatNQFormula ℕ nSu) :
    ratStutToTree (nState := nSt) (.ofNQ φ) = .node 42 (ratNQToTree φ) (.leaf 0) := by
  rw [ratStutToTree]
@[simp] theorem ratStateToTree_forallState {nSc nSt : ℕ} (v : Fin nSc)
    (φ : RatStateFormula ℕ nSc (nSt + 1)) :
    ratStateToTree (.forallState v φ) = .node 43 (.leaf v.1) (ratStateToTree φ) := by
  rw [ratStateToTree]
@[simp] theorem ratStateToTree_existsState {nSc nSt : ℕ} (v : Fin nSc)
    (φ : RatStateFormula ℕ nSc (nSt + 1)) :
    ratStateToTree (.existsState v φ) = .node 44 (.leaf v.1) (ratStateToTree φ) := by
  rw [ratStateToTree]
@[simp] theorem ratStateToTree_ofStut {nSc nSt : ℕ} (φ : RatStutterFormula ℕ nSt 0) :
    ratStateToTree (nSched := nSc) (.ofStut φ) = .node 45 (ratStutToTree φ) (.leaf 0) := by
  rw [ratStateToTree]
@[simp] theorem ratSchedToTree_forallSched {nSc : ℕ} (φ : RatSchedFormula ℕ (nSc + 1)) :
    ratSchedToTree (.forallSched φ) = .node 46 (ratSchedToTree φ) (.leaf 0) := by
  rw [ratSchedToTree]
@[simp] theorem ratSchedToTree_existsSched {nSc : ℕ} (φ : RatSchedFormula ℕ (nSc + 1)) :
    ratSchedToTree (.existsSched φ) = .node 47 (ratSchedToTree φ) (.leaf 0) := by
  rw [ratSchedToTree]
@[simp] theorem ratSchedToTree_ofState {nSc : ℕ} (φ : RatStateFormula ℕ nSc 0) :
    ratSchedToTree (.ofState φ) = .node 48 (ratStateToTree φ) (.leaf 0) := by
  rw [ratSchedToTree]

mutual
  /-- Decode `SymTree` to `Option (RatNQFormula ℕ l)`. -/
  def treeToRatNQ (l : ℕ) : SymTree → Option (RatNQFormula ℕ l)
    | .leaf n => if n = 0 then some .tt else none
    | .node tag t₁ t₂ =>
      if tag = 1 then
        match t₁, t₂ with
        | .leaf a, .leaf i => if h : i < l then some (.atom a ⟨i, h⟩) else none
        | _, _ => none
      else if tag = 2 then
        (treeToRatNQ l t₁).bind fun φ₁ => (treeToRatNQ l t₂).map fun φ₂ => .and φ₁ φ₂
      else if tag = 3 then
        match t₂ with
        | .leaf 0 => (treeToRatNQ l t₁).map .not
        | _ => none
      else if 10 ≤ tag ∧ tag < 16 then
        (natToRelOp (tag - 10)).bind fun op =>
          (treeToRatProb l t₁).bind fun e₁ =>
            (treeToRatProb l t₂).map fun e₂ => .rel op e₁ e₂
      else none

  /-- Decode `SymTree` to `Option (RatProbExpr ℕ l)`. -/
  def treeToRatProb (l : ℕ) : SymTree → Option (RatProbExpr ℕ l)
    | .leaf _ => none
    | .node tag t₁ t₂ =>
      if tag = 4 then
        match t₂ with
        | .leaf 0 => (treeToRatPath l t₁).map .prob
        | _ => none
      else if tag = 5 then
        match t₁, t₂ with
        | .leaf c, .leaf 0 =>
          (Encodable.decode₂ RawRat c).bind fun r =>
            if h : validRawRat r then some (.const (rawToRat r h)) else none
        | _, _ => none
      else if tag = 6 then
        (treeToRatProb l t₁).bind fun e₁ => (treeToRatProb l t₂).map fun e₂ => .add e₁ e₂
      else if tag = 7 then
        (treeToRatProb l t₁).bind fun e₁ => (treeToRatProb l t₂).map fun e₂ => .sub e₁ e₂
      else if tag = 8 then
        (treeToRatProb l t₁).bind fun e₁ => (treeToRatProb l t₂).map fun e₂ => .mul e₁ e₂
      else none

  /-- Decode `SymTree` to `Option (RatPathFormula ℕ l)`. -/
  def treeToRatPath (l : ℕ) : SymTree → Option (RatPathFormula ℕ l)
    | .leaf _ => none
    | .node tag t₁ t₂ =>
      if tag = 9 then
        match t₂ with
        | .leaf 0 => (treeToRatNQ l t₁).map .next
        | _ => none
      else if tag = 20 then
        (treeToRatNQ l t₁).bind fun φ₁ => (treeToRatNQ l t₂).map fun φ₂ => .until φ₁ φ₂
      else none
end

/-- Decode `SymTree` to `Option (RatHyperStateFormula ℕ nSched nState)`. -/
def treeToRatHyperState (nSched nState : ℕ) :
    SymTree → Option (RatHyperStateFormula ℕ nSched nState)
  | .leaf _ => none
  | .node tag t₁ t₂ =>
    if tag = 30 then
      match t₁ with
      | .leaf v =>
        if h : v < nSched then
          (treeToRatHyperState nSched (nState + 1) t₂).map (.forallState ⟨v, h⟩)
        else none
      | _ => none
    else if tag = 31 then
      match t₁ with
      | .leaf v =>
        if h : v < nSched then
          (treeToRatHyperState nSched (nState + 1) t₂).map (.existsState ⟨v, h⟩)
        else none
      | _ => none
    else if tag = 32 then
      match t₂ with
      | .leaf 0 => (treeToRatNQ nState t₁).map .ofNQ
      | _ => none
    else none

/-- Decode `SymTree` to `Option (RatHyperSchedFormula ℕ nSched)`. -/
def treeToRatHyperSched (nSched : ℕ) : SymTree → Option (RatHyperSchedFormula ℕ nSched)
  | .leaf _ => none
  | .node tag t₁ t₂ =>
    if tag = 33 then
      match t₂ with
      | .leaf 0 => (treeToRatHyperSched (nSched + 1) t₁).map .forallSched
      | _ => none
    else if tag = 34 then
      match t₂ with
      | .leaf 0 => (treeToRatHyperSched (nSched + 1) t₁).map .existsSched
      | _ => none
    else if tag = 35 then
      match t₂ with
      | .leaf 0 => (treeToRatHyperState nSched 0 t₁).map .ofState
      | _ => none
    else none

/-- Decode `SymTree` to `Option (RatStutterFormula ℕ nState nStut)`. -/
def treeToRatStut (nState nStut : ℕ) : SymTree → Option (RatStutterFormula ℕ nState nStut)
  | .leaf _ => none
  | .node tag t₁ t₂ =>
    if tag = 40 then
      match t₁ with
      | .leaf v =>
        if h : v < nState then (treeToRatStut nState (nStut + 1) t₂).map (.forallStut ⟨v, h⟩)
        else none
      | _ => none
    else if tag = 41 then
      match t₁ with
      | .leaf v =>
        if h : v < nState then (treeToRatStut nState (nStut + 1) t₂).map (.existsStut ⟨v, h⟩)
        else none
      | _ => none
    else if tag = 42 then
      match t₂ with
      | .leaf 0 => (treeToRatNQ nStut t₁).map .ofNQ
      | _ => none
    else none

/-- Decode `SymTree` to `Option (RatStateFormula ℕ nSched nState)`. -/
def treeToRatState (nSched nState : ℕ) : SymTree → Option (RatStateFormula ℕ nSched nState)
  | .leaf _ => none
  | .node tag t₁ t₂ =>
    if tag = 43 then
      match t₁ with
      | .leaf v =>
        if h : v < nSched then (treeToRatState nSched (nState + 1) t₂).map (.forallState ⟨v, h⟩)
        else none
      | _ => none
    else if tag = 44 then
      match t₁ with
      | .leaf v =>
        if h : v < nSched then (treeToRatState nSched (nState + 1) t₂).map (.existsState ⟨v, h⟩)
        else none
      | _ => none
    else if tag = 45 then
      match t₂ with
      | .leaf 0 => (treeToRatStut nState 0 t₁).map .ofStut
      | _ => none
    else none

/-- Decode `SymTree` to `Option (RatSchedFormula ℕ nSched)`. -/
def treeToRatSched (nSched : ℕ) : SymTree → Option (RatSchedFormula ℕ nSched)
  | .leaf _ => none
  | .node tag t₁ t₂ =>
    if tag = 46 then
      match t₂ with
      | .leaf 0 => (treeToRatSched (nSched + 1) t₁).map .forallSched
      | _ => none
    else if tag = 47 then
      match t₂ with
      | .leaf 0 => (treeToRatSched (nSched + 1) t₁).map .existsSched
      | _ => none
    else if tag = 48 then
      match t₂ with
      | .leaf 0 => (treeToRatState nSched 0 t₁).map .ofState
      | _ => none
    else none

private theorem treeToRatNQ_roundtrip_all {l : ℕ} :
    (∀ φ : RatNQFormula ℕ l, treeToRatNQ l (ratNQToTree φ) = some φ) ∧
    (∀ e : RatProbExpr ℕ l, treeToRatProb l (ratProbToTree e) = some e) ∧
    (∀ ψ : RatPathFormula ℕ l, treeToRatPath l (ratPathToTree ψ) = some ψ) := by
  let P_nq (φ : RatNQFormula ℕ l) : Prop := treeToRatNQ l (ratNQToTree φ) = some φ
  let P_pr (e : RatProbExpr ℕ l) : Prop := treeToRatProb l (ratProbToTree e) = some e
  let P_pa (ψ : RatPathFormula ℕ l) : Prop := treeToRatPath l (ratPathToTree ψ) = some ψ
  have hatom : ∀ (a : ℕ) (i : Fin l), P_nq (.atom a i) := fun a i => by
    simp [P_nq, treeToRatNQ, i.2]
  have hand : ∀ φ₁ φ₂, P_nq φ₁ → P_nq φ₂ → P_nq (.and φ₁ φ₂) := fun _ _ h₁ h₂ => by
    simp [P_nq, treeToRatNQ, h₁, h₂]
  have hnot : ∀ φ, P_nq φ → P_nq (.not φ) := fun _ h => by simp [P_nq, treeToRatNQ, h]
  have hrel : ∀ (op : RelOp) (e₁ e₂ : RatProbExpr ℕ l),
      P_pr e₁ → P_pr e₂ → P_nq (.rel op e₁ e₂) := by
    intro op e₁ e₂ ih₁ ih₂
    dsimp only [P_nq, P_pr] at ih₁ ih₂ ⊢
    cases op <;> simp [relOpToNat, treeToRatNQ, natToRelOp, ih₁, ih₂]
  have hconst : ∀ q : ℚ, P_pr (.const q) := fun q => by
    simp [P_pr, treeToRatProb, validRawRat_ratToRaw, rawToRat_ratToRaw]
  have hprob : ∀ ψ : RatPathFormula ℕ l, P_pa ψ → P_pr (.prob ψ) := fun _ ih => by
    dsimp only [P_pr, P_pa] at ih ⊢; simp [treeToRatProb, ih]
  have hadd : ∀ e₁ e₂, P_pr e₁ → P_pr e₂ → P_pr (.add e₁ e₂) := fun _ _ h₁ h₂ => by
    simp [P_pr, treeToRatProb, h₁, h₂]
  have hsub : ∀ e₁ e₂, P_pr e₁ → P_pr e₂ → P_pr (.sub e₁ e₂) := fun _ _ h₁ h₂ => by
    simp [P_pr, treeToRatProb, h₁, h₂]
  have hmul : ∀ e₁ e₂, P_pr e₁ → P_pr e₂ → P_pr (.mul e₁ e₂) := fun _ _ h₁ h₂ => by
    simp [P_pr, treeToRatProb, h₁, h₂]
  have hnext : ∀ φ : RatNQFormula ℕ l, P_nq φ → P_pa (.next φ) := fun _ ih => by
    dsimp only [P_pa, P_nq] at ih ⊢; simp [treeToRatPath, ih]
  have huntil : ∀ φ₁ φ₂ : RatNQFormula ℕ l, P_nq φ₁ → P_nq φ₂ → P_pa (.until φ₁ φ₂) := by
    intro _ _ ih₁ ih₂; dsimp only [P_pa, P_nq] at ih₁ ih₂ ⊢; simp [treeToRatPath, ih₁, ih₂]
  exact ⟨fun φ => @RatNQFormula.recOn ℕ l P_nq P_pr P_pa φ
      rfl hatom hand hnot hrel hprob hconst hadd hsub hmul hnext huntil,
    fun e => @RatProbExpr.recOn ℕ l P_nq P_pr P_pa e
      rfl hatom hand hnot hrel hprob hconst hadd hsub hmul hnext huntil,
    fun ψ => @RatPathFormula.recOn ℕ l P_nq P_pr P_pa ψ
      rfl hatom hand hnot hrel hprob hconst hadd hsub hmul hnext huntil⟩

theorem treeToRatHyperState_roundtrip {nSched nState : ℕ}
    (φ : RatHyperStateFormula ℕ nSched nState) :
    treeToRatHyperState nSched nState (ratHyperStateToTree φ) = some φ := by
  induction φ with
  | forallState v φ ih => simp [ratHyperStateToTree, treeToRatHyperState, v.2, ih]
  | existsState v φ ih => simp [ratHyperStateToTree, treeToRatHyperState, v.2, ih]
  | ofNQ φ => simp [ratHyperStateToTree, treeToRatHyperState, treeToRatNQ_roundtrip_all.1]

theorem treeToRatHyperSched_roundtrip {nSched : ℕ} (φ : RatHyperSchedFormula ℕ nSched) :
    treeToRatHyperSched nSched (ratHyperSchedToTree φ) = some φ := by
  induction φ with
  | forallSched φ ih => simp [ratHyperSchedToTree, treeToRatHyperSched, ih]
  | existsSched φ ih => simp [ratHyperSchedToTree, treeToRatHyperSched, ih]
  | ofState φ => simp [ratHyperSchedToTree, treeToRatHyperSched, treeToRatHyperState_roundtrip]

theorem treeToRatStut_roundtrip {nState nStut : ℕ} (φ : RatStutterFormula ℕ nState nStut) :
    treeToRatStut nState nStut (ratStutToTree φ) = some φ := by
  induction φ with
  | forallStut v φ ih => simp [treeToRatStut, v.2, ih]
  | existsStut v φ ih => simp [treeToRatStut, v.2, ih]
  | ofNQ φ => simp [treeToRatStut, treeToRatNQ_roundtrip_all.1]

theorem treeToRatState_roundtrip {nSched nState : ℕ} (φ : RatStateFormula ℕ nSched nState) :
    treeToRatState nSched nState (ratStateToTree φ) = some φ := by
  induction φ with
  | forallState v φ ih => simp [treeToRatState, v.2, ih]
  | existsState v φ ih => simp [treeToRatState, v.2, ih]
  | ofStut φ => simp [treeToRatState, treeToRatStut_roundtrip]

theorem treeToRatSched_roundtrip {nSched : ℕ} (φ : RatSchedFormula ℕ nSched) :
    treeToRatSched nSched (ratSchedToTree φ) = some φ := by
  induction φ with
  | forallSched φ ih => simp [treeToRatSched, ih]
  | existsSched φ ih => simp [treeToRatSched, ih]
  | ofState φ => simp [treeToRatSched, treeToRatState_roundtrip]

/-- Canonical well-formedness checker on `SymTree` covering all syntactic sorts
(`kind 0..7`), proved primitive recursive via `Primrec.nat_omega_rec'`. -/
def checkTreeKind (k n1 n2 : ℕ) : SymTree → Bool
  | .leaf n => decide (k = 0 ∧ n = 0)
  | .node tag t₁ t₂ =>
    if k = 0 then
      if tag = 1 then
        match t₁, t₂ with
        | .leaf _, .leaf i => decide (i < n1)
        | _, _ => false
      else if tag = 2 then checkTreeKind 0 n1 0 t₁ && checkTreeKind 0 n1 0 t₂
      else if tag = 3 then
        match t₂ with
        | .leaf 0 => checkTreeKind 0 n1 0 t₁
        | _ => false
      else if 10 ≤ tag ∧ tag < 16 then checkTreeKind 1 n1 0 t₁ && checkTreeKind 1 n1 0 t₂
      else false
    else if k = 1 then
      if tag = 4 then
        match t₂ with
        | .leaf 0 => checkTreeKind 2 n1 0 t₁
        | _ => false
      else if tag = 5 then
        match t₁, t₂ with
        | .leaf c, .leaf 0 =>
          match Encodable.decode₂ RawRat c with
          | some r => decide (validRawRat r)
          | none => false
        | _, _ => false
      else if tag = 6 then checkTreeKind 1 n1 0 t₁ && checkTreeKind 1 n1 0 t₂
      else if tag = 7 then checkTreeKind 1 n1 0 t₁ && checkTreeKind 1 n1 0 t₂
      else if tag = 8 then checkTreeKind 1 n1 0 t₁ && checkTreeKind 1 n1 0 t₂
      else false
    else if k = 2 then
      if tag = 9 then
        match t₂ with
        | .leaf 0 => checkTreeKind 0 n1 0 t₁
        | _ => false
      else if tag = 20 then checkTreeKind 0 n1 0 t₁ && checkTreeKind 0 n1 0 t₂
      else false
    else if k = 3 then
      if tag = 30 then
        match t₁ with
        | .leaf v => decide (v < n1) && checkTreeKind 3 n1 (n2 + 1) t₂
        | _ => false
      else if tag = 31 then
        match t₁ with
        | .leaf v => decide (v < n1) && checkTreeKind 3 n1 (n2 + 1) t₂
        | _ => false
      else if tag = 32 then
        match t₂ with
        | .leaf 0 => checkTreeKind 0 n2 0 t₁
        | _ => false
      else false
    else if k = 4 then
      if tag = 33 then
        match t₂ with
        | .leaf 0 => checkTreeKind 4 (n1 + 1) 0 t₁
        | _ => false
      else if tag = 34 then
        match t₂ with
        | .leaf 0 => checkTreeKind 4 (n1 + 1) 0 t₁
        | _ => false
      else if tag = 35 then
        match t₂ with
        | .leaf 0 => checkTreeKind 3 n1 0 t₁
        | _ => false
      else false
    else if k = 5 then
      if tag = 40 then
        match t₁ with
        | .leaf v => decide (v < n1) && checkTreeKind 5 n1 (n2 + 1) t₂
        | _ => false
      else if tag = 41 then
        match t₁ with
        | .leaf v => decide (v < n1) && checkTreeKind 5 n1 (n2 + 1) t₂
        | _ => false
      else if tag = 42 then
        match t₂ with
        | .leaf 0 => checkTreeKind 0 n2 0 t₁
        | _ => false
      else false
    else if k = 6 then
      if tag = 43 then
        match t₁ with
        | .leaf v => decide (v < n1) && checkTreeKind 6 n1 (n2 + 1) t₂
        | _ => false
      else if tag = 44 then
        match t₁ with
        | .leaf v => decide (v < n1) && checkTreeKind 6 n1 (n2 + 1) t₂
        | _ => false
      else if tag = 45 then
        match t₂ with
        | .leaf 0 => checkTreeKind 5 n2 0 t₁
        | _ => false
      else false
    else if k = 7 then
      if tag = 46 then
        match t₂ with
        | .leaf 0 => checkTreeKind 7 (n1 + 1) 0 t₁
        | _ => false
      else if tag = 47 then
        match t₂ with
        | .leaf 0 => checkTreeKind 7 (n1 + 1) 0 t₁
        | _ => false
      else if tag = 48 then
        match t₂ with
        | .leaf 0 => checkTreeKind 6 n1 0 t₁
        | _ => false
      else false
    else false

private theorem checkTreeKind_nq_iff (t : SymTree) :
    (∀ l, checkTreeKind 0 l 0 t = (treeToRatNQ l t).isSome) ∧
    (∀ l, checkTreeKind 1 l 0 t = (treeToRatProb l t).isSome) ∧
    (∀ l, checkTreeKind 2 l 0 t = (treeToRatPath l t).isSome) := by
  induction t with
  | leaf n =>
    refine ⟨fun _ => ?_, fun _ => rfl, fun _ => rfl⟩
    by_cases h : n = 0 <;> simp [checkTreeKind, treeToRatNQ, h]
  | node tag l r ihl ihr =>
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · simp only [checkTreeKind, treeToRatNQ, ↓reduceIte]
      split_ifs with h1 h2 h3 h10
      · cases l <;> cases r <;> simp
        split_ifs <;> simp_all
      · rw [ihl.1 k, ihr.1 k]; cases treeToRatNQ k l <;> cases treeToRatNQ k r <;> rfl
      · cases r with
        | leaf n => cases n <;> simp [ihl.1 k]
        | node _ _ _ => rfl
      · have hop : (natToRelOp (tag - 10)).isSome = true := by
          rw [natToRelOp_isSome_iff]; simp; omega
        rw [ihl.2.1 k, ihr.2.1 k]
        cases h : natToRelOp (tag - 10) with
        | none => simp [h] at hop
        | some op => cases treeToRatProb k l <;> cases treeToRatProb k r <;> rfl
      · rfl
    · simp only [checkTreeKind, treeToRatProb, one_ne_zero, ↓reduceIte]
      split_ifs with h4 h5 h6 h7 h8
      · cases r with
        | leaf n => cases n <;> simp [ihl.2.2 k]
        | node _ _ _ => rfl
      · cases l with
        | leaf c =>
          cases r with
          | leaf n =>
            cases n with
            | zero =>
              change (match Encodable.decode₂ RawRat c with
                  | some r => decide (validRawRat r)
                  | none => false) =
                ((Encodable.decode₂ RawRat c).bind fun r =>
                  if h : validRawRat r then
                    some (RatProbExpr.const (rawToRat r h))
                  else none).isSome
              cases Encodable.decode₂ RawRat c with
              | none => rfl
              | some rv => by_cases hv : validRawRat rv <;> simp [hv]
            | succ _ => rfl
          | node _ _ _ => rfl
        | node _ _ _ => rfl
      · rw [ihl.2.1 k, ihr.2.1 k]; cases treeToRatProb k l <;> cases treeToRatProb k r <;> rfl
      · rw [ihl.2.1 k, ihr.2.1 k]; cases treeToRatProb k l <;> cases treeToRatProb k r <;> rfl
      · rw [ihl.2.1 k, ihr.2.1 k]; cases treeToRatProb k l <;> cases treeToRatProb k r <;> rfl
      · rfl
    · simp only [checkTreeKind, treeToRatPath, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      split_ifs with h9 h20
      · cases r with
        | leaf n => cases n <;> simp [ihl.1 k]
        | node _ _ _ => rfl
      · rw [ihl.1 k, ihr.1 k]; cases treeToRatNQ k l <;> cases treeToRatNQ k r <;> rfl
      · rfl

private theorem checkTreeKind_hyperState_iff (t : SymTree) :
    ∀ nSc nSt, checkTreeKind 3 nSc nSt t = (treeToRatHyperState nSc nSt t).isSome := by
  induction t with
  | leaf _ => intro _ _; rfl
  | node tag l r _ ihr =>
    intro nSc nSt
    simp only [checkTreeKind, treeToRatHyperState, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with h30 h31 h32
    · cases l with
      | leaf v => simp [ihr nSc (nSt + 1)]; split_ifs <;> simp_all
      | node _ _ _ => rfl
    · cases l with
      | leaf v => simp [ihr nSc (nSt + 1)]; split_ifs <;> simp_all
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [(checkTreeKind_nq_iff l).1 nSt]
      | node _ _ _ => rfl
    · rfl

private theorem checkTreeKind_hyperSched_iff (t : SymTree) :
    ∀ nSc, checkTreeKind 4 nSc 0 t = (treeToRatHyperSched nSc t).isSome := by
  induction t with
  | leaf _ => intro _; rfl
  | node tag l r ihl _ =>
    intro nSc
    simp only [checkTreeKind, treeToRatHyperSched, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with h33 h34 h35
    · cases r with
      | leaf n => cases n <;> simp [ihl (nSc + 1)]
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [ihl (nSc + 1)]
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [checkTreeKind_hyperState_iff l nSc 0]
      | node _ _ _ => rfl
    · rfl

private theorem checkTreeKind_stut_iff (t : SymTree) :
    ∀ nSt nSu, checkTreeKind 5 nSt nSu t = (treeToRatStut nSt nSu t).isSome := by
  induction t with
  | leaf _ => intro _ _; rfl
  | node tag l r _ ihr =>
    intro nSt nSu
    simp only [checkTreeKind, treeToRatStut, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with h40 h41 h42
    · cases l with
      | leaf v => simp [ihr nSt (nSu + 1)]; split_ifs <;> simp_all
      | node _ _ _ => rfl
    · cases l with
      | leaf v => simp [ihr nSt (nSu + 1)]; split_ifs <;> simp_all
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [(checkTreeKind_nq_iff l).1 nSu]
      | node _ _ _ => rfl
    · rfl

private theorem checkTreeKind_state_iff (t : SymTree) :
    ∀ nSc nSt, checkTreeKind 6 nSc nSt t = (treeToRatState nSc nSt t).isSome := by
  induction t with
  | leaf _ => intro _ _; rfl
  | node tag l r _ ihr =>
    intro nSc nSt
    simp only [checkTreeKind, treeToRatState, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with h43 h44 h45
    · cases l with
      | leaf v => simp [ihr nSc (nSt + 1)]; split_ifs <;> simp_all
      | node _ _ _ => rfl
    · cases l with
      | leaf v => simp [ihr nSc (nSt + 1)]; split_ifs <;> simp_all
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [checkTreeKind_stut_iff l nSt 0]
      | node _ _ _ => rfl
    · rfl

private theorem checkTreeKind_sched_iff (t : SymTree) :
    ∀ nSc, checkTreeKind 7 nSc 0 t = (treeToRatSched nSc t).isSome := by
  induction t with
  | leaf _ => intro _; rfl
  | node tag l r ihl _ =>
    intro nSc
    simp only [checkTreeKind, treeToRatSched, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, ↓reduceIte]
    split_ifs with h46 h47 h48
    · cases r with
      | leaf n => cases n <;> simp [ihl (nSc + 1)]
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [ihl (nSc + 1)]
      | node _ _ _ => rfl
    · cases r with
      | leaf n => cases n <;> simp [checkTreeKind_state_iff l nSc 0]
      | node _ _ _ => rfl
    · rfl

private def checkSub (x : ℕ × ℕ × ℕ × SymTree) : List (ℕ × ℕ × ℕ × SymTree) :=
  let enc := x.2.2.2.toNat
  if enc % 2 = 0 then []
  else
    let p := (enc / 2).unpair
    let q := p.2.unpair
    let t₁ := SymTree.ofNat q.1
    let t₂ := SymTree.ofNat q.2
    let k := x.1; let n1 := x.2.1; let n2 := x.2.2.1
    if k = 0 then
      if p.1 = 2 then [(0, n1, 0, t₁), (0, n1, 0, t₂)]
      else if p.1 = 3 then [(0, n1, 0, t₁)]
      else if 10 ≤ p.1 ∧ p.1 < 16 then [(1, n1, 0, t₁), (1, n1, 0, t₂)]
      else []
    else if k = 1 then
      if p.1 = 4 then [(2, n1, 0, t₁)]
      else if p.1 = 6 ∨ p.1 = 7 ∨ p.1 = 8 then [(1, n1, 0, t₁), (1, n1, 0, t₂)]
      else []
    else if k = 2 then
      if p.1 = 9 then [(0, n1, 0, t₁)]
      else if p.1 = 20 then [(0, n1, 0, t₁), (0, n1, 0, t₂)]
      else []
    else if k = 3 then
      if p.1 = 30 ∨ p.1 = 31 then [(3, n1, n2 + 1, t₂)]
      else if p.1 = 32 then [(0, n2, 0, t₁)] else []
    else if k = 4 then
      if p.1 = 33 ∨ p.1 = 34 then [(4, n1 + 1, 0, t₁)]
      else if p.1 = 35 then [(3, n1, 0, t₁)] else []
    else if k = 5 then
      if p.1 = 40 ∨ p.1 = 41 then [(5, n1, n2 + 1, t₂)]
      else if p.1 = 42 then [(0, n2, 0, t₁)] else []
    else if k = 6 then
      if p.1 = 43 ∨ p.1 = 44 then [(6, n1, n2 + 1, t₂)]
      else if p.1 = 45 then [(5, n2, 0, t₁)] else []
    else if k = 7 then
      if p.1 = 46 ∨ p.1 = 47 then [(7, n1 + 1, 0, t₁)]
      else if p.1 = 48 then [(6, n1, 0, t₁)] else []
    else []

private def checkStep (x : ℕ × ℕ × ℕ × SymTree) (rs : List Bool) : Option Bool :=
  let enc := x.2.2.2.toNat; let k := x.1; let n1 := x.2.1
  let b0 := rs.getD 0 false; let b1 := rs.getD 1 false
  if enc % 2 = 0 then some (decide (k = 0 ∧ enc / 2 = 0))
  else
    let p := (enc / 2).unpair; let q := p.2.unpair
    let lIsLeaf := q.1 % 2 = 0; let rIsLeaf := q.2 % 2 = 0
    let lv := q.1 / 2; let rv := q.2 / 2
    some <|
      if k = 0 then
        if p.1 = 1 then decide (lIsLeaf ∧ rIsLeaf ∧ rv < n1)
        else if p.1 = 2 then b0 && b1
        else if p.1 = 3 then decide (rIsLeaf ∧ rv = 0) && b0
        else if 10 ≤ p.1 ∧ p.1 < 16 then b0 && b1 else false
      else if k = 1 then
        if p.1 = 4 then decide (rIsLeaf ∧ rv = 0) && b0
        else if p.1 = 5 then
          decide (lIsLeaf ∧ rIsLeaf ∧ rv = 0) &&
            match Encodable.decode₂ RawRat lv with
            | some r => decide (validRawRat r)
            | none => false
        else if p.1 = 6 ∨ p.1 = 7 ∨ p.1 = 8 then b0 && b1 else false
      else if k = 2 then
        if p.1 = 9 then decide (rIsLeaf ∧ rv = 0) && b0
        else if p.1 = 20 then b0 && b1 else false
      else if k = 3 then
        if p.1 = 30 ∨ p.1 = 31 then decide (lIsLeaf ∧ lv < n1) && b0
        else if p.1 = 32 then decide (rIsLeaf ∧ rv = 0) && b0 else false
      else if k = 4 then
        if p.1 = 33 ∨ p.1 = 34 ∨ p.1 = 35 then decide (rIsLeaf ∧ rv = 0) && b0 else false
      else if k = 5 then
        if p.1 = 40 ∨ p.1 = 41 then decide (lIsLeaf ∧ lv < n1) && b0
        else if p.1 = 42 then decide (rIsLeaf ∧ rv = 0) && b0 else false
      else if k = 6 then
        if p.1 = 43 ∨ p.1 = 44 then decide (lIsLeaf ∧ lv < n1) && b0
        else if p.1 = 45 then decide (rIsLeaf ∧ rv = 0) && b0 else false
      else if k = 7 then
        if p.1 = 46 ∨ p.1 = 47 ∨ p.1 = 48 then decide (rIsLeaf ∧ rv = 0) && b0 else false
      else false

private theorem primrec_checkSub : Primrec checkSub := by
  have hk : Primrec (fun x : ℕ × ℕ × ℕ × SymTree => x.1) := Primrec.fst
  have hn1 : Primrec (fun x : ℕ × ℕ × ℕ × SymTree => x.2.1) := Primrec.fst.comp Primrec.snd
  have hn2 : Primrec (fun x : ℕ × ℕ × ℕ × SymTree => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun x : ℕ × ℕ × ℕ × SymTree => x.2.2.2.toNat) :=
    (Primrec.encode (α := SymTree)).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hp := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 2))
  have htag := Primrec.fst.comp hp
  have hq := Primrec.unpair.comp (Primrec.snd.comp hp)
  have ht1 := (Primrec.ofNat SymTree).comp (Primrec.fst.comp hq)
  have ht2 := (Primrec.ofNat SymTree).comp (Primrec.snd.comp hq)
  have mk1 {fk fn1 fn2 : ℕ × ℕ × ℕ × SymTree → ℕ} {ft' : ℕ × ℕ × ℕ × SymTree → SymTree}
      (h1 : Primrec fk) (h2 : Primrec fn1) (h3 : Primrec fn2) (h4 : Primrec ft') :
      Primrec (fun x => [(fk x, fn1 x, fn2 x, ft' x)]) :=
    Primrec.list_cons.comp (Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 h4)))
      (Primrec.const [])
  have mk2 {fk fn1 fn2 : ℕ × ℕ × ℕ × SymTree → ℕ} {ft₁ ft₂ : ℕ × ℕ × ℕ × SymTree → SymTree}
      (h1 : Primrec fk) (h2 : Primrec fn1) (h3 : Primrec fn2)
      (h4 : Primrec ft₁) (h5 : Primrec ft₂) :
      Primrec (fun x => [(fk x, fn1 x, fn2 x, ft₁ x), (fk x, fn1 x, fn2 x, ft₂ x)]) :=
    Primrec.list_cons.comp (Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 h4)))
      (mk1 h1 h2 h3 h5)
  have c0 : Primrec (fun _ : ℕ × ℕ × ℕ × SymTree => (0 : ℕ)) := Primrec.const 0
  have hn1s := Primrec.nat_add.comp hn1 (Primrec.const 1)
  have hn2s := Primrec.nat_add.comp hn2 (Primrec.const 1)
  have hnil : Primrec (fun _ : ℕ × ℕ × ℕ × SymTree => ([] : List (ℕ × ℕ × ℕ × SymTree))) :=
    Primrec.const []
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hm (Primrec.const 2)) c0) hnil ?_
  refine Primrec.ite (Primrec.eq.comp hk c0)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) (mk2 c0 hn1 c0 ht1 ht2) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (mk1 c0 hn1 c0 ht1) <|
     Primrec.ite ((Primrec.nat_le.comp (Primrec.const 10) htag).and
       (Primrec.nat_lt.comp htag (Primrec.const 16)))
       (mk2 (Primrec.const 1) hn1 c0 ht1 ht2) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (mk1 (Primrec.const 2) hn1 c0 ht1) <|
     Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
       ((Primrec.eq.comp htag (Primrec.const 7)).or (Primrec.eq.comp htag (Primrec.const 8))))
       (mk2 (Primrec.const 1) hn1 c0 ht1 ht2) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 9)) (mk1 c0 hn1 c0 ht1) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 20)) (mk2 c0 hn1 c0 ht1 ht2) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 3))
    (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 30)).or
        (Primrec.eq.comp htag (Primrec.const 31)))
      (mk1 (Primrec.const 3) hn1 hn2s ht2) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 32)) (mk1 c0 hn2 c0 ht1) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 4))
    (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 33)).or
        (Primrec.eq.comp htag (Primrec.const 34)))
      (mk1 (Primrec.const 4) hn1s c0 ht1) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 35))
       (mk1 (Primrec.const 3) hn1 c0 ht1) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 5))
    (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 40)).or
        (Primrec.eq.comp htag (Primrec.const 41)))
      (mk1 (Primrec.const 5) hn1 hn2s ht2) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 42)) (mk1 c0 hn2 c0 ht1) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 6))
    (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 43)).or
        (Primrec.eq.comp htag (Primrec.const 44)))
      (mk1 (Primrec.const 6) hn1 hn2s ht2) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 45))
       (mk1 (Primrec.const 5) hn2 c0 ht1) hnil) ?_
  refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 7))
    (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 46)).or
        (Primrec.eq.comp htag (Primrec.const 47)))
      (mk1 (Primrec.const 7) hn1s c0 ht1) <|
     Primrec.ite (Primrec.eq.comp htag (Primrec.const 48))
       (mk1 (Primrec.const 6) hn1 c0 ht1) hnil) hnil

private theorem primrec_checkStep : Primrec₂ checkStep := by
  have henc' : Primrec (fun z : (ℕ × ℕ × ℕ × SymTree) × List Bool => z.1.2.2.2.toNat) :=
    (Primrec.encode (α := SymTree)).comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hk' : Primrec (fun z : (ℕ × ℕ × ℕ × SymTree) × List Bool => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hn1' : Primrec (fun z : (ℕ × ℕ × ℕ × SymTree) × List Bool => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hp' := Primrec.unpair.comp (Primrec.nat_div.comp henc' (Primrec.const 2))
  have htag' := Primrec.fst.comp hp'
  have hq' := Primrec.unpair.comp (Primrec.snd.comp hp')
  have hq1' := Primrec.fst.comp hq'
  have hq2' := Primrec.snd.comp hq'
  have hll := Primrec.eq.comp (Primrec.nat_mod.comp hq1' (Primrec.const 2)) (Primrec.const 0)
  have hrl := Primrec.eq.comp (Primrec.nat_mod.comp hq2' (Primrec.const 2)) (Primrec.const 0)
  have hlv := Primrec.nat_div.comp hq1' (Primrec.const 2)
  have hrv := Primrec.nat_div.comp hq2' (Primrec.const 2)
  have hb0 : Primrec (fun z : (ℕ × ℕ × ℕ × SymTree) × List Bool => z.2.getD 0 false) :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
  have hb1 : Primrec (fun z : (ℕ × ℕ × ℕ × SymTree) × List Bool => z.2.getD 1 false) :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 1)
  have hand := Primrec.and.comp hb0 hb1
  have hr0 := PrimrecPred.decide (hrl.and (Primrec.eq.comp hrv (Primrec.const 0)))
  have hr0b0 := Primrec.and.comp hr0 hb0
  have hl_lt_b0 :=
    Primrec.and.comp (PrimrecPred.decide (hll.and (Primrec.nat_lt.comp hlv hn1'))) hb0
  have hrat : Primrec (fun z : (ℕ × ℕ × ℕ × SymTree) × List Bool =>
      match Encodable.decode₂ RawRat ((z.1.2.2.2.toNat / 2).unpair.2.unpair.1 / 2) with
      | some r => decide (validRawRat r)
      | none => false) :=
    (Primrec.option_casesOn ((Primrec.decode₂ (α := RawRat)).comp hlv) (Primrec.const false)
      (PrimrecPred.decide (primrecPred_validRawRat.comp Primrec.snd)).to₂).of_eq fun z => by
      cases Encodable.decode₂ RawRat ((z.1.2.2.2.toNat / 2).unpair.2.unpair.1 / 2) <;> rfl
  have cfalse : Primrec (fun _ : (ℕ × ℕ × ℕ × SymTree) × List Bool => false) := Primrec.const false
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp henc' (Primrec.const 2))
      (Primrec.const 0))
    (Primrec.option_some.comp (PrimrecPred.decide
      ((Primrec.eq.comp hk' (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.nat_div.comp henc' (Primrec.const 2)) (Primrec.const 0))))) ?_
  refine Primrec.option_some.comp ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp htag' (Primrec.const 1))
      (PrimrecPred.decide (hll.and (hrl.and (Primrec.nat_lt.comp hrv hn1')))) <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 2)) hand <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 3)) hr0b0 <|
     Primrec.ite ((Primrec.nat_le.comp (Primrec.const 10) htag').and
       (Primrec.nat_lt.comp htag' (Primrec.const 16))) hand cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp htag' (Primrec.const 4)) hr0b0 <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 5))
       (Primrec.and.comp (PrimrecPred.decide (hll.and (hrl.and
         (Primrec.eq.comp hrv (Primrec.const 0))))) hrat) <|
     Primrec.ite ((Primrec.eq.comp htag' (Primrec.const 6)).or
       ((Primrec.eq.comp htag' (Primrec.const 7)).or
        (Primrec.eq.comp htag' (Primrec.const 8)))) hand cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 2))
    (Primrec.ite (Primrec.eq.comp htag' (Primrec.const 9)) hr0b0 <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 20)) hand cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 3))
    (Primrec.ite ((Primrec.eq.comp htag' (Primrec.const 30)).or
        (Primrec.eq.comp htag' (Primrec.const 31))) hl_lt_b0 <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 32)) hr0b0 cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 4))
    (Primrec.ite ((Primrec.eq.comp htag' (Primrec.const 33)).or
        ((Primrec.eq.comp htag' (Primrec.const 34)).or
         (Primrec.eq.comp htag' (Primrec.const 35)))) hr0b0 cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 5))
    (Primrec.ite ((Primrec.eq.comp htag' (Primrec.const 40)).or
        (Primrec.eq.comp htag' (Primrec.const 41))) hl_lt_b0 <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 42)) hr0b0 cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 6))
    (Primrec.ite ((Primrec.eq.comp htag' (Primrec.const 43)).or
        (Primrec.eq.comp htag' (Primrec.const 44))) hl_lt_b0 <|
     Primrec.ite (Primrec.eq.comp htag' (Primrec.const 45)) hr0b0 cfalse) ?_
  refine Primrec.ite (Primrec.eq.comp hk' (Primrec.const 7))
    (Primrec.ite ((Primrec.eq.comp htag' (Primrec.const 46)).or
        ((Primrec.eq.comp htag' (Primrec.const 47)).or
         (Primrec.eq.comp htag' (Primrec.const 48)))) hr0b0 cfalse) cfalse

private theorem checkSub_lt (x y : ℕ × ℕ × ℕ × SymTree) (hy : y ∈ checkSub x) :
    y.2.2.2.toNat < x.2.2.2.toNat := by
  rcases x with ⟨k, n1, n2, t⟩
  cases t with
  | leaf n => simp [checkSub, SymTree.toNat] at hy
  | node tag l r =>
    have hmod : (SymTree.node tag l r).toNat % 2 = 1 := by simp [SymTree.toNat]
    have hdiv : (SymTree.node tag l r).toNat / 2 =
        Nat.pair tag (Nat.pair l.toNat r.toNat) := by simp [SymTree.toNat]; omega
    have hl_lt : l.toNat < (SymTree.node tag l r).toNat := by
      have h1 := Nat.left_le_pair l.toNat r.toNat
      have h2 := Nat.right_le_pair tag (Nat.pair l.toNat r.toNat)
      simp only [SymTree.toNat]; omega
    have hr_lt : r.toNat < (SymTree.node tag l r).toNat := by
      have h1 := Nat.right_le_pair l.toNat r.toNat
      have h2 := Nat.right_le_pair tag (Nat.pair l.toNat r.toNat)
      simp only [SymTree.toNat]; omega
    suffices h : ∀ z ∈ checkSub (k, n1, n2, SymTree.node tag l r), z.2.2.2 = l ∨ z.2.2.2 = r by
      rcases h y hy with heq | heq <;> simp [heq, hl_lt, hr_lt]
    simp only [checkSub, hmod, Nat.one_ne_zero, ↓reduceIte, hdiv, Nat.unpair_pair,
      SymTree.ofNat_toNat]
    by_cases hk0 : k = 0
    · simp only [eq_true hk0, ↓reduceIte]; split_ifs <;> simp
    · by_cases hk1 : k = 1
      · simp only [eq_false hk0, eq_true hk1, ↓reduceIte]; split_ifs <;> simp
      · by_cases hk2 : k = 2
        · simp only [eq_false hk0, eq_false hk1, eq_true hk2, ↓reduceIte]; split_ifs <;> simp
        · by_cases hk3 : k = 3
          · simp only [eq_false hk0, eq_false hk1, eq_false hk2, eq_true hk3, ↓reduceIte]
            split_ifs <;> simp
          · by_cases hk4 : k = 4
            · simp only [eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3, eq_true hk4,
                ↓reduceIte]; split_ifs <;> simp
            · by_cases hk5 : k = 5
              · simp only [eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3, eq_false hk4,
                  eq_true hk5, ↓reduceIte]; split_ifs <;> simp
              · by_cases hk6 : k = 6
                · simp only [eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3, eq_false hk4,
                    eq_false hk5, eq_true hk6, ↓reduceIte]; split_ifs <;> simp
                · by_cases hk7 : k = 7
                  · simp only [eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3, eq_false hk4,
                      eq_false hk5, eq_false hk6, eq_true hk7, ↓reduceIte]; split_ifs <;> simp
                  · simp only [eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3, eq_false hk4,
                      eq_false hk5, eq_false hk6, eq_false hk7, ↓reduceIte, List.not_mem_nil,
                      IsEmpty.forall_iff, implies_true]

private theorem checkStep_eq (x : ℕ × ℕ × ℕ × SymTree) :
    checkStep x ((checkSub x).map fun y => checkTreeKind y.1 y.2.1 y.2.2.1 y.2.2.2) =
      some (checkTreeKind x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rcases x with ⟨k, n1, n2, t⟩
  have hr0_eq : ∀ (r' : SymTree) (b : Bool),
      (decide (r'.toNat % 2 = 0 ∧ r'.toNat / 2 = 0) && b) =
      (match r' with | .leaf 0 => b | _ => false) := by
    intro r' b
    cases r' with
    | leaf n => cases n <;> simp [SymTree.toNat]
    | node _ _ _ => simp [SymTree.toNat]
  have hl_lt_eq : ∀ (l' : SymTree) (b : Bool),
      (decide (l'.toNat % 2 = 0 ∧ l'.toNat / 2 < n1) && b) =
      (match l' with | .leaf v => decide (v < n1) && b | _ => false) := by
    intro l' b; cases l' <;> simp [SymTree.toNat]
  cases t with
  | leaf n =>
    have hmod : (SymTree.leaf n).toNat % 2 = 0 := by simp [SymTree.toNat]
    have hdiv : (SymTree.leaf n).toNat / 2 = n := by simp [SymTree.toNat]
    simp only [checkStep, hmod, ↓reduceIte, hdiv, checkTreeKind]
  | node tag l r =>
    have hmod : (SymTree.node tag l r).toNat % 2 = 1 := by simp [SymTree.toNat]
    have hdiv : (SymTree.node tag l r).toNat / 2 =
        Nat.pair tag (Nat.pair l.toNat r.toNat) := by simp [SymTree.toNat]; omega
    by_cases hk0 : k = 0
    · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
        SymTree.ofNat_toNat, eq_true hk0, ↓reduceIte, checkTreeKind]
      congr 1
      split_ifs <;> first | rfl | exact hr0_eq r _ | (cases l <;> cases r <;> simp [SymTree.toNat])
    · by_cases hk1 : k = 1
      · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
          SymTree.ofNat_toNat, eq_false hk0, eq_true hk1, ↓reduceIte, checkTreeKind]
        congr 1
        split_ifs <;>
          first
          | omega
          | rfl
          | exact hr0_eq r _
          | (cases l with
             | leaf c =>
               cases r with
               | leaf n => cases n <;> simp [SymTree.toNat]
               | node _ _ _ => simp [SymTree.toNat]
             | node _ _ _ => simp [SymTree.toNat])
      · by_cases hk2 : k = 2
        · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
            SymTree.ofNat_toNat, eq_false hk0, eq_false hk1, eq_true hk2, ↓reduceIte, checkTreeKind]
          congr 1; split_ifs <;> first | omega | rfl | exact hr0_eq r _
        · by_cases hk3 : k = 3
          · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
              SymTree.ofNat_toNat, eq_false hk0, eq_false hk1, eq_false hk2, eq_true hk3,
              ↓reduceIte, checkTreeKind]
            congr 1; split_ifs <;> first | omega | rfl | exact hl_lt_eq l _ | exact hr0_eq r _
          · by_cases hk4 : k = 4
            · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
                SymTree.ofNat_toNat, eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3,
                eq_true hk4, ↓reduceIte, checkTreeKind]
              congr 1; split_ifs <;> first | omega | rfl | exact hr0_eq r _
            · by_cases hk5 : k = 5
              · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
                  SymTree.ofNat_toNat, eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3,
                  eq_false hk4, eq_true hk5, ↓reduceIte, checkTreeKind]
                congr 1; split_ifs <;> first | omega | rfl | exact hl_lt_eq l _ | exact hr0_eq r _
              · by_cases hk6 : k = 6
                · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
                    SymTree.ofNat_toNat, eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3,
                    eq_false hk4, eq_false hk5, eq_true hk6, ↓reduceIte, checkTreeKind]
                  congr 1; split_ifs <;> first | omega | rfl | exact hl_lt_eq l _ | exact hr0_eq r _
                · by_cases hk7 : k = 7
                  · simp only [checkStep, checkSub, hmod, Nat.one_ne_zero, hdiv, Nat.unpair_pair,
                      SymTree.ofNat_toNat, eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3,
                      eq_false hk4, eq_false hk5, eq_false hk6, eq_true hk7, ↓reduceIte,
                      checkTreeKind]
                    congr 1; split_ifs <;> first | omega | rfl | exact hr0_eq r _
                  · simp only [checkStep, hmod, Nat.one_ne_zero,
                      eq_false hk0, eq_false hk1, eq_false hk2, eq_false hk3,
                      eq_false hk4, eq_false hk5, eq_false hk6, eq_false hk7, ↓reduceIte,
                      checkTreeKind]

/-- `checkTreeKind` is primitive recursive via `Primrec.nat_omega_rec'` on `SymTree.toNat`. -/
theorem primrec_checkTreeKind :
    Primrec (fun x : ℕ × ℕ × ℕ × SymTree => checkTreeKind x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  Primrec.nat_omega_rec' (m := fun x : ℕ × ℕ × ℕ × SymTree => x.2.2.2.toNat)
    (l := checkSub) (g := checkStep) _
    ((Primrec.encode (α := SymTree)).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    primrec_checkSub primrec_checkStep checkSub_lt checkStep_eq

private theorem ratNQToTree_of_decode_all (t : SymTree) :
    (∀ l φ, treeToRatNQ l t = some φ → ratNQToTree φ = t) ∧
    (∀ l e, treeToRatProb l t = some e → ratProbToTree e = t) ∧
    (∀ l ψ, treeToRatPath l t = some ψ → ratPathToTree ψ = t) := by
  induction t with
  | leaf n =>
    refine ⟨fun l φ h => ?_, fun l e h => by simp [treeToRatProb] at h,
      fun l ψ h => by simp [treeToRatPath] at h⟩
    simp only [treeToRatNQ] at h
    split_ifs at h with hn
    subst hn; simp only [Option.some.injEq] at h; subst h; rfl
  | node tag l r ihl ihr =>
    refine ⟨fun k φ h => ?_, fun k e h => ?_, fun k ψ h => ?_⟩
    · simp only [treeToRatNQ] at h
      split_ifs at h with h1 h2 h3 h10
      · subst h1
        cases l with
        | leaf a =>
          cases r with
          | leaf i =>
            dsimp only at h
            split_ifs at h with hlt
            simp only [Option.some.injEq] at h
            subst h; rfl
          | node _ _ _ => cases h
        | node _ _ _ => cases h
      · subst h2
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨φ₁, h₁, φ₂, h₂, rfl⟩
        simp [ihl.1 k φ₁ h₁, ihr.1 k φ₂ h₂]
      · subst h3
        cases r with
        | leaf n =>
          cases n with
          | zero =>
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨φ', h₁, rfl⟩; simp [ihl.1 k φ' h₁]
          | succ _ => simp at h
        | node _ _ _ => simp at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨op, hop, e₁, h₁, e₂, h₂, rfl⟩
        have htag : 10 + relOpToNat op = tag := by
          have := relOpToNat_of_natToRelOp hop; omega
        simp [htag, ihl.2.1 k e₁ h₁, ihr.2.1 k e₂ h₂]
    · simp only [treeToRatProb] at h
      split_ifs at h with h4 h5 h6 h7 h8
      · subst h4
        cases r with
        | leaf n =>
          cases n with
          | zero =>
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨ψ', h₁, rfl⟩; simp [ihl.2.2 k ψ' h₁]
          | succ _ => simp at h
        | node _ _ _ => simp at h
      · subst h5
        cases l with
        | leaf c =>
          cases r with
          | leaf n =>
            cases n with
            | zero =>
              simp only [Option.bind_eq_some_iff] at h
              rcases h with ⟨rv, hdec, hif⟩
              split_ifs at hif with hv
              simp only [Option.some.injEq] at hif; subst hif
              have henc : Encodable.encode rv = c := Encodable.decode₂_eq_some.1 hdec
              simp [ratToRaw_rawToRat rv hv, henc]
            | succ _ => simp at h
          | node _ _ _ => simp at h
        | node _ _ _ => simp at h
      · subst h6
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨e₁, h₁, e₂, h₂, rfl⟩; simp [ihl.2.1 k e₁ h₁, ihr.2.1 k e₂ h₂]
      · subst h7
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨e₁, h₁, e₂, h₂, rfl⟩; simp [ihl.2.1 k e₁ h₁, ihr.2.1 k e₂ h₂]
      · subst h8
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨e₁, h₁, e₂, h₂, rfl⟩; simp [ihl.2.1 k e₁ h₁, ihr.2.1 k e₂ h₂]
    · simp only [treeToRatPath] at h
      split_ifs at h with h9 h20
      · subst h9
        cases r with
        | leaf n =>
          cases n with
          | zero =>
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨φ', h₁, rfl⟩; simp [ihl.1 k φ' h₁]
          | succ _ => simp at h
        | node _ _ _ => simp at h
      · subst h20
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨φ₁, h₁, φ₂, h₂, rfl⟩; simp [ihl.1 k φ₁ h₁, ihr.1 k φ₂ h₂]

private theorem ratHyperStateToTree_of_decode (t : SymTree) :
    ∀ nSc nSt φ, treeToRatHyperState nSc nSt t = some φ → ratHyperStateToTree φ = t := by
  induction t with
  | leaf _ => intro _ _ _ h; simp [treeToRatHyperState] at h
  | node tag l r _ ihr =>
    intro nSc nSt φ h
    simp only [treeToRatHyperState] at h
    split_ifs at h with h30 h31 h32
    · subst h30
      cases l with
      | leaf v =>
        dsimp only at h
        split_ifs at h with hv
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨φ', h1, rfl⟩; simp [ratHyperStateToTree, ihr nSc (nSt + 1) φ' h1]
      | node _ _ _ => simp at h
    · subst h31
      cases l with
      | leaf v =>
        dsimp only at h
        split_ifs at h with hv
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨φ', h1, rfl⟩; simp [ratHyperStateToTree, ihr nSc (nSt + 1) φ' h1]
      | node _ _ _ => simp at h
    · subst h32
      cases r with
      | leaf n =>
        cases n with
        | zero =>
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨φ', h1, rfl⟩
          simp [ratHyperStateToTree, (ratNQToTree_of_decode_all l).1 nSt φ' h1]
        | succ _ => simp at h
      | node _ _ _ => simp at h

private theorem ratHyperSchedToTree_of_decode (t : SymTree) :
    ∀ nSc φ, treeToRatHyperSched nSc t = some φ → ratHyperSchedToTree φ = t := by
  induction t with
  | leaf _ => intro _ _ h; simp [treeToRatHyperSched] at h
  | node tag l r ihl _ =>
    intro nSc φ h
    simp only [treeToRatHyperSched] at h
    split_ifs at h with h33 h34 h35
    · subst h33; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [ratHyperSchedToTree, ihl (nSc + 1) φ' h1]
      · cases h
      · cases h
    · subst h34; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [ratHyperSchedToTree, ihl (nSc + 1) φ' h1]
      · cases h
      · cases h
    · subst h35; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩
        simp [ratHyperSchedToTree, ratHyperStateToTree_of_decode l nSc 0 φ' h1]
      · cases h
      · cases h

private theorem ratStutToTree_of_decode (t : SymTree) :
    ∀ nSt nSu φ, treeToRatStut nSt nSu t = some φ → ratStutToTree φ = t := by
  induction t with
  | leaf _ => intro _ _ _ h; simp [treeToRatStut] at h
  | node tag l r _ ihr =>
    intro nSt nSu φ h
    simp only [treeToRatStut] at h
    split_ifs at h with h40 h41 h42
    · subst h40; rcases l with v | ⟨_, _, _⟩
      · dsimp only at h; split_ifs at h with hv
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨φ', h1, rfl⟩; simp [ihr nSt (nSu + 1) φ' h1]
      · cases h
    · subst h41; rcases l with v | ⟨_, _, _⟩
      · dsimp only at h; split_ifs at h with hv
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨φ', h1, rfl⟩; simp [ihr nSt (nSu + 1) φ' h1]
      · cases h
    · subst h42; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [(ratNQToTree_of_decode_all l).1 nSu φ' h1]
      · cases h
      · cases h

private theorem ratStateToTree_of_decode (t : SymTree) :
    ∀ nSc nSt φ, treeToRatState nSc nSt t = some φ → ratStateToTree φ = t := by
  induction t with
  | leaf _ => intro _ _ _ h; simp [treeToRatState] at h
  | node tag l r _ ihr =>
    intro nSc nSt φ h
    simp only [treeToRatState] at h
    split_ifs at h with h43 h44 h45
    · subst h43; rcases l with v | ⟨_, _, _⟩
      · dsimp only at h; split_ifs at h with hv
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨φ', h1, rfl⟩; simp [ihr nSc (nSt + 1) φ' h1]
      · cases h
    · subst h44; rcases l with v | ⟨_, _, _⟩
      · dsimp only at h; split_ifs at h with hv
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨φ', h1, rfl⟩; simp [ihr nSc (nSt + 1) φ' h1]
      · cases h
    · subst h45; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [ratStutToTree_of_decode l nSt 0 φ' h1]
      · cases h
      · cases h

private theorem ratSchedToTree_of_decode (t : SymTree) :
    ∀ nSc φ, treeToRatSched nSc t = some φ → ratSchedToTree φ = t := by
  induction t with
  | leaf _ => intro _ _ h; simp [treeToRatSched] at h
  | node tag l r ihl _ =>
    intro nSc φ h
    simp only [treeToRatSched] at h
    split_ifs at h with h46 h47 h48
    · subst h46; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [ihl (nSc + 1) φ' h1]
      · cases h
      · cases h
    · subst h47; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [ihl (nSc + 1) φ' h1]
      · cases h
      · cases h
    · subst h48; rcases r with (_ | _) | ⟨_, _, _⟩ <;> simp only [Option.map_eq_some_iff] at h
      · rcases h with ⟨φ', h1, rfl⟩; simp [ratStateToTree_of_decode l nSc 0 φ' h1]
      · cases h
      · cases h

/-- Bijection between `RatHyperPCTLFormula ℕ` and valid `SymTree` values (`kind = 4`). -/
def ratHyperPCTLEquivSub :
    RatHyperPCTLFormula ℕ ≃ { t : SymTree // checkTreeKind 4 0 0 t = true } where
  toFun φ := ⟨ratHyperSchedToTree φ, by
    rw [checkTreeKind_hyperSched_iff, treeToRatHyperSched_roundtrip]; rfl⟩
  invFun t := (treeToRatHyperSched 0 t.1).get (by rw [← checkTreeKind_hyperSched_iff]; exact t.2)
  left_inv φ := by simp [treeToRatHyperSched_roundtrip]
  right_inv t := by
    apply Subtype.ext
    have hsome := Option.some_get (by rw [← checkTreeKind_hyperSched_iff]; exact t.2 :
      (treeToRatHyperSched 0 t.1).isSome)
    exact ratHyperSchedToTree_of_decode t.1 0 _ hsome.symm

/-- Bijection between `RatAHyperPCTLFormula ℕ` and valid `SymTree` values (`kind = 7`). -/
def ratAHyperPCTLEquivSub :
    RatAHyperPCTLFormula ℕ ≃ { t : SymTree // checkTreeKind 7 0 0 t = true } where
  toFun φ := ⟨ratSchedToTree φ, by
    rw [checkTreeKind_sched_iff, treeToRatSched_roundtrip]; rfl⟩
  invFun t := (treeToRatSched 0 t.1).get (by rw [← checkTreeKind_sched_iff]; exact t.2)
  left_inv φ := by simp [treeToRatSched_roundtrip]
  right_inv t := by
    apply Subtype.ext
    have hsome := Option.some_get (by rw [← checkTreeKind_sched_iff]; exact t.2 :
      (treeToRatSched 0 t.1).isSome)
    exact ratSchedToTree_of_decode t.1 0 _ hsome.symm

theorem primrecPred_validHyperPCTLTree :
    PrimrecPred (fun t : SymTree => checkTreeKind 4 0 0 t = true) :=
  Primrec.eq.comp
    (primrec_checkTreeKind.comp
      (Primrec.pair (Primrec.const 4)
        (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) Primrec.id))))
    (Primrec.const true)

theorem primrecPred_validAHyperPCTLTree :
    PrimrecPred (fun t : SymTree => checkTreeKind 7 0 0 t = true) :=
  Primrec.eq.comp
    (primrec_checkTreeKind.comp
      (Primrec.pair (Primrec.const 7)
        (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) Primrec.id))))
    (Primrec.const true)

instance : Primcodable (RatHyperPCTLFormula ℕ) :=
  let _ : Primcodable { t : SymTree // checkTreeKind 4 0 0 t = true } :=
    Primcodable.subtype primrecPred_validHyperPCTLTree
  Primcodable.ofEquiv { t : SymTree // checkTreeKind 4 0 0 t = true } ratHyperPCTLEquivSub

instance : Primcodable (RatAHyperPCTLFormula ℕ) :=
  let _ : Primcodable { t : SymTree // checkTreeKind 7 0 0 t = true } :=
    Primcodable.subtype primrecPred_validAHyperPCTLTree
  Primcodable.ofEquiv { t : SymTree // checkTreeKind 7 0 0 t = true } ratAHyperPCTLEquivSub

theorem primrec_ratAHyperPCTL_iff {α : Type*} [Primcodable α]
    {f : α → RatAHyperPCTLFormula ℕ} :
    Primrec f ↔ Primrec (fun a => ratSchedToTree (f a)) := by
  let _ : Primcodable { t : SymTree // checkTreeKind 7 0 0 t = true } :=
    Primcodable.subtype primrecPred_validAHyperPCTLTree
  have h1 : Primrec f ↔ Primrec (fun a => ratAHyperPCTLEquivSub (f a)) :=
    (Primrec.of_equiv_iff (α := { t : SymTree // checkTreeKind 7 0 0 t = true })
      ratAHyperPCTLEquivSub).symm
  have h2 : Primrec (fun a => ratAHyperPCTLEquivSub (f a)) ↔
      Primrec (fun a => (ratAHyperPCTLEquivSub (f a)).1) :=
    (Primrec.subtype_val_iff (hp := primrecPred_validAHyperPCTLTree)).symm
  exact h1.trans h2

end FormulaCoding

end Papers.arxiv_2307_05282

end
