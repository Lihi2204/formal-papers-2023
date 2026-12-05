module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.SmallBlocksP1Base
public import Papers.arxiv_2303_07302.SmallBlocksP1Split

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Shared Stream-Checker Engine for 8-Qubit Problem 1

This module implements the pure-`Nat` packed-witness stream verifier shared across all three
`8`-qubit Problem 1 formalizations (`alteredGridDiagTurnPair ≤ 6`, `grid2x4Pair ≤ 7`,
`grid2x4DiagPair ≤ 6`), together with the unified soundness theorem `solvesProblem1_of_p1Engine`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Packed Op-Table & Stream Primitives -/

/-- Unpack a `24`-bit layer opcode from an `8`-per-word `192`-bit table. -/
@[expose, inline] def opLookupOf (opRow : ℕ → ℕ) (idx : ℕ) : ℕ :=
  (opRow (idx / 8) / pow24 (idx % 8)) % 16777216

/-- Structurally recursive binary-tree range checker (`O(d)` kernel recursion depth). -/
@[expose] def allRangeTree (f : ℕ → Bool) (numOps : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if Nat.blt lo numOps then f lo else true
  | d + 1, lo =>
    allRangeTree f numOps d lo && allRangeTree f numOps d (lo + 2 ^ d)

private theorem allRangeTree_sound (f : ℕ → Bool) (numOps : ℕ) :
    ∀ d lo, allRangeTree f numOps d lo = true →
      ∀ idx, lo ≤ idx → idx < lo + 2 ^ d → idx < numOps → f idx = true
  | 0, lo, h, idx, hlo, hhi, hlt => by
    have heq : idx = lo := by omega
    subst heq
    unfold allRangeTree at h
    have hb : Nat.blt idx numOps = true := Nat.blt_eq.mpr hlt
    simpa [hb] using h
  | d + 1, lo, h, idx, hlo, hhi, hlt => by
    unfold allRangeTree at h
    simp only [Bool.and_eq_true] at h
    by_cases hmid : idx < lo + 2 ^ d
    · exact allRangeTree_sound f numOps d lo h.1 idx hlo hmid hlt
    · exact allRangeTree_sound f numOps d (lo + 2 ^ d) h.2 idx (by omega)
        (by rw [Nat.pow_succ, Nat.mul_two] at hhi; omega) hlt

/-- Check that every opcode index `0 .. numOps - 1` (`numOps ≤ 2048`) decodes to a valid layer
for `adj`. -/
@[expose] def allOpsValid (adj : ℕ → ℕ → Bool) (opRow : ℕ → ℕ) (numOps : ℕ) : Bool :=
  Nat.ble numOps 2048 &&
    allRangeTree (fun idx ↦ validOpCode adj (opLookupOf opRow idx)) numOps 11 0

theorem validOpCode_of_allOpsValid {adj : ℕ → ℕ → Bool} {opRow : ℕ → ℕ} {numOps : ℕ}
    (h : allOpsValid adj opRow numOps = true) {idx : ℕ} (hidx : idx < numOps) :
    validOpCode adj (opLookupOf opRow idx) = true := by
  unfold allOpsValid at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact allRangeTree_sound _ numOps 11 0 h.2 idx (Nat.zero_le _) (by omega) hidx

/-- Apply `k` layer opcodes packed base-`opBase` in `code` to `m`, checking `idx < numOps` at
every step and `botZero` at the end. -/
@[expose] def chkOps (opLookup : ℕ → ℕ) (numOps opBase : ℕ) : ℕ → ℕ → M8 → Bool
  | 0, _, m => m.botZero
  | k + 1, code, m =>
    p1ForceN (code % opBase) fun idx ↦
    if Nat.blt idx numOps then
      p1ForceN (code / opBase) fun rest ↦
      p1ForceM8 (applyOpCode8 (opLookup idx) m) fun m' ↦
      chkOps opLookup numOps opBase k rest m'
    else false

theorem chkOps_sound (opLookup : ℕ → ℕ) (numOps opBase : ℕ) (adj : ℕ → ℕ → Bool)
    (hvalid : ∀ idx, idx < numOps → validOpCode adj (opLookup idx) = true) :
    ∀ (k code : ℕ) (m : M8), chkOps opLookup numOps opBase k code m = true →
      ∃ cs : List ℕ, cs.length = k ∧ (∀ c ∈ cs, validOpCode adj c = true) ∧
        (cs.foldl (fun acc c ↦ applyOpCode8 c acc) m).botZero = true
  | 0, _, m, h => ⟨[], rfl, (fun _ hc ↦ nomatch hc), h⟩
  | k + 1, code, m, h => by
    unfold chkOps at h
    rw [p1ForceN_eq] at h
    split_ifs at h with hlt
    rw [p1ForceN_eq, p1ForceM8_eq] at h
    have hidx : code % opBase < numOps := Nat.blt_eq.mp hlt
    obtain ⟨cs, hlen, hcs, hz⟩ := chkOps_sound opLookup numOps opBase adj hvalid k
      (code / opBase) (applyOpCode8 (opLookup (code % opBase)) m) h
    refine ⟨opLookup (code % opBase) :: cs, by simp [hlen], ?_, hz⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hvalid _ hidx
    · exact hcs c hc'

/-- Bit-packed stream state for `Nat` witness tables. -/
structure P1Stream where
  /-- Current unpacked word quotient holding remaining entries in this word. -/
  cur : ℕ
  /-- Number of packed entries still remaining in `cur`. -/
  rem : ℕ
  /-- Remaining packed `Nat` words not yet popped into `cur`. -/
  rest : List ℕ

/-- Pop one base-`base` entry from a packed stream (`perWord` entries per word). -/
@[expose, inline] def popStream (base perWord : ℕ) (st : P1Stream) : Option (ℕ × P1Stream) :=
  match st with
  | ⟨cur, rem, rest⟩ =>
    match rem with
    | 0 =>
      match rest with
      | [] => none
      | w :: ws =>
        p1ForceN (w % base) fun v ↦
        p1ForceN (w / base) fun q ↦
          some (v, ⟨q, perWord - 1, ws⟩)
    | r + 1 =>
      p1ForceN (cur % base) fun v ↦
      p1ForceN (cur / base) fun q ↦
        some (v, ⟨q, r, rest⟩)

/-! ## Cell Geometry, Masks & Row Updates -/

/-- Set row `r` (`0..7`) of an `M8` to `v`. -/
@[expose, inline] def setRow8 (r v : ℕ) (m : M8) : M8 :=
  match r with
  | 0 => { m with r0 := v }
  | 1 => { m with r1 := v }
  | 2 => { m with r2 := v }
  | 3 => { m with r3 := v }
  | 4 => { m with r4 := v }
  | 5 => { m with r5 := v }
  | 6 => { m with r6 := v }
  | _ => { m with r7 := v }

theorem setRow8_row (r v : ℕ) (hr : r < 8) (m : M8) (i : Fin 8) :
    (setRow8 r v m).row i = if i.val = r then v else m.row i := by
  fin_cases i <;> (interval_cases r <;> rfl)

/-- Initial `M8` with unit vectors `1, 2, 4, 8` on pivot rows `p0, p1, p2, p3` and `0` elsewhere. -/
@[expose] def pivM8 (p0 p1 p2 p3 : ℕ) : M8 :=
  setRow8 p3 8 (setRow8 p2 4 (setRow8 p1 2 (setRow8 p0 1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)))

/-- Test membership in `{p0, p1, p2, p3}`. -/
@[expose, inline] def isPiv4 (p0 p1 p2 p3 r : ℕ) : Bool :=
  Nat.beq r p0 || Nat.beq r p1 || Nat.beq r p2 || Nat.beq r p3

/-- Sorted list of the 4 non-pivot rows in `{0..7}`. -/
@[expose] def nonPivList (p0 p1 p2 p3 : ℕ) : List ℕ :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).filter (fun r ↦ !(isPiv4 p0 p1 p2 p3 r))

/-- Full RCEF bitmask of column positions `< q` for row `q`. -/
@[expose] def fullMask (p0 p1 p2 p3 q : ℕ) : ℕ :=
  (if Nat.blt p0 q then 1 else 0) + (if Nat.blt p1 q then 2 else 0) +
  (if Nat.blt p2 q then 4 else 0) + (if Nat.blt p3 q then 8 else 0)

/-- Bitmask of column positions in row `q` zeroed by `H_top × H_bot` reduction. -/
@[expose] def killMask (p0 p1 p2 p3 q : ℕ) : ℕ :=
  if Nat.beq q 4 || Nat.beq q 5 then
    (if Nat.blt p0 2 then 1 else 0) + (if Nat.blt p1 2 then 2 else 0) +
    (if Nat.blt p2 2 then 4 else 0) + (if Nat.blt p3 2 then 8 else 0)
  else if Nat.beq q 6 || Nat.beq q 7 then
    (if Nat.beq p0 2 || Nat.beq p0 3 then 1 else 0) +
    (if Nat.beq p1 2 || Nat.beq p1 3 then 2 else 0) +
    (if Nat.beq p2 2 || Nat.beq p2 3 then 4 else 0) +
    (if Nat.beq p3 2 || Nat.beq p3 3 then 8 else 0)
  else 0

/-- Bitmask of surviving column positions in reduced RCEF for row `q`. -/
@[expose] def allowMask (p0 p1 p2 p3 q : ℕ) : ℕ :=
  fullMask p0 p1 p2 p3 q - killMask p0 p1 p2 p3 q

/-- Canonical cell predicate for pair-swap symmetries `2k ↔ 2k + 1`. -/
@[expose] def isCanonCell (p0 p1 p2 p3 : ℕ) : Bool :=
  !(!isPiv4 p0 p1 p2 p3 0 && isPiv4 p0 p1 p2 p3 1) &&
  !(!isPiv4 p0 p1 p2 p3 2 && isPiv4 p0 p1 p2 p3 3) &&
  !(!isPiv4 p0 p1 p2 p3 4 && isPiv4 p0 p1 p2 p3 5) &&
  !(!isPiv4 p0 p1 p2 p3 6 && isPiv4 p0 p1 p2 p3 7)

/-! ## Generic Sub-Cell & Slice Verifiers -/

/-- Configuration parameters for the shared 8-qubit Problem 1 verifier. -/
structure P1Cfg where
  /-- Packed layer-opcode lookup table (`8` × `24`-bit opcodes per `Nat` word). -/
  opRow : ℕ → ℕ
  /-- Total number of valid layer opcodes (including no-op at index `0`). -/
  numOps : ℕ
  /-- Radix used to pack layer indices inside a witness code. -/
  opBase : ℕ
  /-- Depth budget for orbit-reduced witnesses (combined with the depth-2 `H_top × H_bot` layer). -/
  dShort : ℕ
  /-- Total depth budget for Problem 1 (`dFull = dShort + 2`). -/
  dFull : ℕ
  /-- Radix per packed entry in the main reduced-Schubert witness stream. -/
  mainBase : ℕ
  /-- Sentinel value signalling fallback from the orbit witness to the direct `dFull` stream. -/
  mainSentinel : ℕ
  /-- Number of main-stream entries packed per `Nat` word. -/
  mainPerWord : ℕ
  /-- Radix per packed entry in the expanded direct-witness stream. -/
  expBase : ℕ
  /-- Number of expanded-stream entries packed per `Nat` word. -/
  expPerWord : ℕ
  /-- Whether pair-swap automorphisms (`2k ↔ 2k + 1`) are applied to canonicalize cells. -/
  useAut : Bool
  /-- Row unpermutation mapping split-canonical coordinates back to the hardware graph vertices. -/
  unperm : M8 → M8

/-- Monadic fold over a `List α`, short-circuiting on `none`. -/
@[expose] def foldOpt {α σ : Type} (f : σ → α → Option σ) : σ → List α → Option σ
  | s, [] => some s
  | s, a :: as =>
    match f s a with
    | none => none
    | some s' => foldOpt f s' as

theorem foldOpt_some_mem {α σ : Type} {f : σ → α → Option σ} {s s_end : σ} {l : List α}
    (h : foldOpt f s l = some s_end) :
    ∀ a ∈ l, ∃ s₁ s₂, f s₁ a = some s₂ := by
  induction l generalizing s with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    unfold foldOpt at h
    cases hfx : f s x with
    | none => simp [hfx] at h
    | some s' =>
      simp only [hfx] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact ⟨s, s', hfx⟩
      · exact ih h a hxs

/-- Check one expanded matrix `m_exp` against `stExp` (skipping `useAut`-dominated rows). -/
@[expose, inline] def chkExpEntry (cfg : P1Cfg) (np45 np67 : Bool) (stExp : P1Stream)
    (m_exp : M8) : Option P1Stream :=
  p1ForceM8 m_exp fun m_exp ↦
  if cfg.useAut && ((np45 && Nat.blt m_exp.r5 m_exp.r4) ||
      (np67 && Nat.blt m_exp.r7 m_exp.r6)) then
    some stExp
  else
    match popStream cfg.expBase cfg.expPerWord stExp with
    | none => none
    | some (ecode, stExp') =>
      p1ForceM8 (cfg.unperm m_exp) fun m_unp ↦
      if chkOps (opLookupOf cfg.opRow) cfg.numOps cfg.opBase cfg.dFull ecode m_unp then
        some stExp'
      else none

/-- Check all `k0..k3` expansions of a missed reduced matrix `m_red`. -/
@[expose] def chkExp4 (cfg : P1Cfg) (q0 q1 q2 q3 v0 v1 v2 v3 km0 km1 km2 km3 : ℕ)
    (np45 np67 : Bool) (m_red : M8) (stExp : P1Stream) : Option P1Stream :=
  foldOpt (fun st0 k0 ↦
    p1ForceM8 (setRow8 q0 (v0 + k0) m_red) fun m0 ↦
    foldOpt (fun st1 k1 ↦
      p1ForceM8 (setRow8 q1 (v1 + k1) m0) fun m1 ↦
      foldOpt (fun st2 k2 ↦
        p1ForceM8 (setRow8 q2 (v2 + k2) m1) fun m2 ↦
        foldOpt (fun st3 k3 ↦
          chkExpEntry cfg np45 np67 st3 (setRow8 q3 (v3 + k3) m2))
          st2 (subMask km3))
        st1 (subMask km2))
      st0 (subMask km1))
    stExp (subMask km0)

/-- Check one reduced matrix `m_red`: either an orbit witness (`code < mainSentinel`) or full
expansion over `killMask`. Pattern-matches `st` strictly so `stExp` never accumulates nested
`.2` projection thunks across iterations in Lean's call-by-name kernel. -/
@[expose, inline] def chkMainEntry (cfg : P1Cfg) (q0 q1 q2 q3 v0 v1 v2 v3 km0 km1 km2 km3 : ℕ)
    (np23 np45 np67 : Bool) (st : P1Stream × P1Stream) (m_red : M8) :
    Option (P1Stream × P1Stream) :=
  match st with
  | (stMain, stExp) =>
    p1ForceM8 m_red fun m_red ↦
    if cfg.useAut && ((np23 && Nat.blt m_red.r3 m_red.r2) ||
        (np45 && Nat.blt m_red.r5 m_red.r4)) then
      some (stMain, stExp)
    else
      match popStream cfg.mainBase cfg.mainPerWord stMain with
      | none => none
      | some (code, stMain') =>
        if Nat.blt code cfg.mainSentinel then
          p1ForceN (code % 16) fun mt' ↦
          p1ForceN ((code / 16) % 16) fun mb' ↦
          p1ForceN (code / 256) fun opsCode ↦
          p1ForceM8 (cfg.unperm (applyH8 mt' mb' m_red)) fun m_unp ↦
            if chkOps (opLookupOf cfg.opRow) cfg.numOps cfg.opBase cfg.dShort opsCode m_unp then
              some (stMain', stExp)
            else none
        else
          match chkExp4 cfg q0 q1 q2 q3 v0 v1 v2 v3 km0 km1 km2 km3 np45 np67 m_red stExp with
          | none => none
          | some stExp' => some (stMain', stExp')

/-- Verify one sub-cell `(p0, p1, p2, p3, v0, mainWords, expWords)`. -/
@[expose] def chkSubCell (cfg : P1Cfg)
    (task : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  let (p0, p1, p2, p3, v0, mainWords, expWords) := task
  match nonPivList p0 p1 p2 p3 with
  | [q0, q1, q2, q3] =>
    let a1 := allowMask p0 p1 p2 p3 q1
    let a2 := allowMask p0 p1 p2 p3 q2
    let a3 := allowMask p0 p1 p2 p3 q3
    let km0 := killMask p0 p1 p2 p3 q0
    let km1 := killMask p0 p1 p2 p3 q1
    let km2 := killMask p0 p1 p2 p3 q2
    let km3 := killMask p0 p1 p2 p3 q3
    let np23 := !isPiv4 p0 p1 p2 p3 2 && !isPiv4 p0 p1 p2 p3 3
    let np45 := !isPiv4 p0 p1 p2 p3 4 && !isPiv4 p0 p1 p2 p3 5
    let np67 := !isPiv4 p0 p1 p2 p3 6 && !isPiv4 p0 p1 p2 p3 7
    p1ForceM8 (setRow8 q0 v0 (pivM8 p0 p1 p2 p3)) fun m0 ↦
    let st0 : P1Stream × P1Stream := (⟨0, 0, mainWords⟩, ⟨0, 0, expWords⟩)
    (foldOpt (fun st1 v1 ↦
      p1ForceM8 (setRow8 q1 v1 m0) fun m1 ↦
      foldOpt (fun st2 v2 ↦
        p1ForceM8 (setRow8 q2 v2 m1) fun m2 ↦
        foldOpt (fun st3 v3 ↦
          chkMainEntry cfg q0 q1 q2 q3 v0 v1 v2 v3 km0 km1 km2 km3 np23 np45 np67 st3
            (setRow8 q3 v3 m2))
          st2 (subMask a3))
        st1 (subMask a2))
      st0 (subMask a1)).isSome
  | _ => false

/-- Verify an entire slice of sub-cell tasks. -/
@[expose] def chkSlice (cfg : P1Cfg)
    (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ)) : Bool :=
  tasks.all (chkSubCell cfg)

/-- Check that every valid `(p0, p1, p2, p3, v0)` sub-cell key appears in some slice `0..31`. -/
@[expose] def allSubCellsCovered (useAut : Bool)
    (sliceOf : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ)) : Bool :=
  let keys : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (List.range 32).flatMap (fun s ↦
      (sliceOf s).map (fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)))
  (List.range 8).all fun p0 ↦
  (List.range 8).all fun p1 ↦
  (List.range 8).all fun p2 ↦
  (List.range 8).all fun p3 ↦
    if !(Nat.blt p0 p1 && Nat.blt p1 p2 && Nat.blt p2 p3) then true
    else if useAut && !(isCanonCell p0 p1 p2 p3) then true
    else
      match nonPivList p0 p1 p2 p3 with
      | q0 :: _ =>
        (subMask (allowMask p0 p1 p2 p3 q0)).all fun v0 ↦
          keys.any (fun k ↦
            Nat.beq k.1 p0 && Nat.beq k.2.1 p1 && Nat.beq k.2.2.1 p2 &&
            Nat.beq k.2.2.2.1 p3 && Nat.beq k.2.2.2.2 v0)
      | [] => false

/-! ## Finite Arithmetic & Bitmask Helpers -/

private def p1And4 (x y : ℕ) : ℕ :=
  (if Nat.beq (x % 2) 1 && Nat.beq (y % 2) 1 then 1 else 0) +
  (if Nat.beq ((x / 2) % 2) 1 && Nat.beq ((y / 2) % 2) 1 then 2 else 0) +
  (if Nat.beq ((x / 4) % 2) 1 && Nat.beq ((y / 4) % 2) 1 then 4 else 0) +
  (if Nat.beq ((x / 8) % 2) 1 && Nat.beq ((y / 8) % 2) 1 then 8 else 0)

private theorem r4_ofNat_inj_fin : ∀ a b : Fin 16,
    (∀ j : Fin 4, (R4.ofNat a.val).toVec j = (R4.ofNat b.val).toVec j) → a = b := by decide

private theorem r4_ofNat_inj {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (h : ∀ j : Fin 4, (R4.ofNat a).toVec j = (R4.ofNat b).toVec j) : a = b :=
  congrArg Fin.val (r4_ofNat_inj_fin ⟨a, ha⟩ ⟨b, hb⟩ h)

private theorem r4_split_mask_fin : ∀ am km v : Fin 16,
    (∀ j : Fin 4, (R4.ofNat am.val).get j = true → (R4.ofNat km.val).get j = false) →
    (∀ j : Fin 4, (R4.ofNat am.val).get j = false → (R4.ofNat km.val).get j = false →
      (R4.ofNat v.val).toVec j = 0) →
    (subMask am.val).contains (p1And4 v.val am.val) = true ∧
    (subMask km.val).contains (p1And4 v.val km.val) = true ∧
      v.val = p1And4 v.val am.val + p1And4 v.val km.val ∧
      (∀ j : Fin 4, (R4.ofNat km.val).get j = true →
        (R4.ofNat (p1And4 v.val am.val)).toVec j = 0) ∧
      (∀ j : Fin 4, (R4.ofNat km.val).get j = false →
        (R4.ofNat (p1And4 v.val am.val)).toVec j = (R4.ofNat v.val).toVec j) := by decide

private theorem r4_split_mask (am km v : ℕ) (ham : am < 16) (hkm : km < 16) (hv : v < 16)
    (hdisj : ∀ j : Fin 4, (R4.ofNat am).get j = true → (R4.ofNat km).get j = false)
    (hsub : ∀ j : Fin 4, (R4.ofNat am).get j = false → (R4.ofNat km).get j = false →
      (R4.ofNat v).toVec j = 0) :
    ∃ a k, a ∈ subMask am ∧ k ∈ subMask km ∧ v = a + k ∧
      (∀ j : Fin 4, (R4.ofNat km).get j = true → (R4.ofNat a).toVec j = 0) ∧
      (∀ j : Fin 4, (R4.ofNat km).get j = false → (R4.ofNat a).toVec j = (R4.ofNat v).toVec j) := by
  obtain ⟨ha, hk, hadd, hz, heq⟩ := r4_split_mask_fin ⟨am, ham⟩ ⟨km, hkm⟩ ⟨v, hv⟩ hdisj hsub
  exact ⟨p1And4 v am, p1And4 v km, List.contains_iff_mem.mp ha, List.contains_iff_mem.mp hk,
    hadd, hz, heq⟩

private theorem allow_cut_fin : ∀ am km : Fin 16,
    (∀ i j : Fin 4, (R4.ofNat km.val).get i = true → (R4.ofNat am.val).get j = true →
      i.val < j.val) →
    ∃ c : Fin 5, (∀ k ∈ subMask km.val, k < 2 ^ c.val) ∧
      (∀ x ∈ subMask am.val, 2 ^ c.val ∣ x) := by decide

private theorem allow_le_of_exp_le (am km a b ka kb : ℕ)
    (ham : am < 16) (hkm : km < 16)
    (hord : ∀ i j : Fin 4, (R4.ofNat km).get i = true → (R4.ofNat am).get j = true → i < j)
    (ha : a ∈ subMask am) (hb : b ∈ subMask am)
    (hka : ka ∈ subMask km) (hkb : kb ∈ subMask km)
    (hle : a + ka ≤ b + kb) : a ≤ b := by
  obtain ⟨c, hkm_lt, ham_dvd⟩ := allow_cut_fin ⟨am, ham⟩ ⟨km, hkm⟩ (fun i j hi hj ↦ hord i j hi hj)
  have hka_lt := hkm_lt ka hka
  have hkb_lt := hkm_lt kb hkb
  obtain ⟨qa, rfl⟩ := ham_dvd a ha
  obtain ⟨qb, rfl⟩ := ham_dvd b hb
  by_contra hgt
  push Not at hgt
  have hqb_lt : qb < qa := by
    by_contra hle'
    push Not at hle'
    have : 2 ^ c.val * qa ≤ 2 ^ c.val * qb := Nat.mul_le_mul_left _ hle'
    omega
  have : 2 ^ c.val * (qb + 1) ≤ 2 ^ c.val * qa := Nat.mul_le_mul_left _ hqb_lt
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

private def checkNonPiv (p0 p1 p2 p3 : ℕ) : Bool :=
  match nonPivList p0 p1 p2 p3 with
  | [q0, q1, q2, q3] =>
    Nat.blt q0 q1 && Nat.blt q1 q2 && Nat.blt q2 q3 && Nat.blt q3 8 &&
    ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun r ↦
      (Nat.beq r p0 || Nat.beq r p1 || Nat.beq r p2 || Nat.beq r p3) !=
      (Nat.beq r q0 || Nat.beq r q1 || Nat.beq r q2 || Nat.beq r q3))
  | _ => false

private theorem checkNonPiv_fin : ∀ p0 p1 p2 p3 : Fin 8,
    p0 < p1 → p1 < p2 → p2 < p3 → checkNonPiv p0.val p1.val p2.val p3.val = true := by decide

private theorem nonPivList_spec (p0 p1 p2 p3 : ℕ)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h38 : p3 < 8) :
    ∃ q0 q1 q2 q3 : ℕ,
      nonPivList p0 p1 p2 p3 = [q0, q1, q2, q3] ∧
      q0 < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < 8 ∧
      (∀ r : ℕ, r < 8 →
        ((r = p0 ∨ r = p1 ∨ r = p2 ∨ r = p3) ↔ ¬(r = q0 ∨ r = q1 ∨ r = q2 ∨ r = q3))) := by
  have h := checkNonPiv_fin ⟨p0, by omega⟩ ⟨p1, by omega⟩ ⟨p2, by omega⟩ ⟨p3, h38⟩ h01 h12 h23
  unfold checkNonPiv at h
  cases heq : nonPivList p0 p1 p2 p3 with
  | nil => rw [heq] at h; cases h
  | cons q0 l1 =>
    cases l1 with
    | nil => rw [heq] at h; cases h
    | cons q1 l2 =>
      cases l2 with
      | nil => rw [heq] at h; cases h
      | cons q2 l3 =>
        cases l3 with
        | nil => rw [heq] at h; cases h
        | cons q3 l4 =>
          cases l4 with
          | nil =>
            rw [heq] at h
            simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
            rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
            refine ⟨q0, q1, q2, q3, rfl, h1, h2, h3, h4, ?_⟩
            intro r hr
            have hmem : r ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases r <;> decide
            have hne := hall r hmem
            have hbf : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b :=
              fun a b ↦ by simp [Bool.eq_false_iff, Nat.beq_eq]
            cases hA : (Nat.beq r p0 || Nat.beq r p1 || Nat.beq r p2 || Nat.beq r p3) <;>
              cases hB : (Nat.beq r q0 || Nat.beq r q1 || Nat.beq r q2 || Nat.beq r q3)
            · simp [hA, hB] at hne
            · simp only [Bool.or_eq_false_iff, Bool.or_eq_true, Nat.beq_eq, hbf] at hA hB; tauto
            · simp only [Bool.or_eq_false_iff, Bool.or_eq_true, Nat.beq_eq, hbf] at hA hB; tauto
            · simp [hA, hB] at hne
          | cons _ _ => rw [heq] at h; cases h

private theorem mask_props_fin : ∀ p0 p1 p2 p3 q : Fin 8,
    p0 < p1 → p1 < p2 → p2 < p3 →
    allowMask p0.val p1.val p2.val p3.val q.val < 16 ∧
    killMask p0.val p1.val p2.val p3.val q.val < 16 ∧
    (∀ j : Fin 4, (R4.ofNat (allowMask p0.val p1.val p2.val p3.val q.val)).get j = true →
      (R4.ofNat (killMask p0.val p1.val p2.val p3.val q.val)).get j = false) ∧
    (∀ j : Fin 4,
      ((R4.ofNat (killMask p0.val p1.val p2.val p3.val q.val)).get j = true ↔
        ((q.val = 4 ∨ q.val = 5) ∧ (([p0.val, p1.val, p2.val, p3.val][j.val]'(by simp)) = 0 ∨
          ([p0.val, p1.val, p2.val, p3.val][j.val]'(by simp)) = 1)) ∨
        ((q.val = 6 ∨ q.val = 7) ∧ (([p0.val, p1.val, p2.val, p3.val][j.val]'(by simp)) = 2 ∨
          ([p0.val, p1.val, p2.val, p3.val][j.val]'(by simp)) = 3)))) ∧
    (∀ j : Fin 4,
      ((R4.ofNat (allowMask p0.val p1.val p2.val p3.val q.val)).get j = true ↔
        ([p0.val, p1.val, p2.val, p3.val][j.val]'(by simp)) < q.val ∧
        (R4.ofNat (killMask p0.val p1.val p2.val p3.val q.val)).get j = false)) := by decide

private theorem mask_props (p0 p1 p2 p3 q : ℕ)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h38 : p3 < 8) (hq : q < 8) :
    allowMask p0 p1 p2 p3 q < 16 ∧ killMask p0 p1 p2 p3 q < 16 ∧
    (∀ j : Fin 4, (R4.ofNat (allowMask p0 p1 p2 p3 q)).get j = true →
      (R4.ofNat (killMask p0 p1 p2 p3 q)).get j = false) ∧
    (∀ j : Fin 4,
      ((R4.ofNat (killMask p0 p1 p2 p3 q)).get j = true ↔
        ((q = 4 ∨ q = 5) ∧ (([p0, p1, p2, p3][j.val]'(by simp)) = 0 ∨
          ([p0, p1, p2, p3][j.val]'(by simp)) = 1)) ∨
        ((q = 6 ∨ q = 7) ∧ (([p0, p1, p2, p3][j.val]'(by simp)) = 2 ∨
          ([p0, p1, p2, p3][j.val]'(by simp)) = 3)))) ∧
    (∀ j : Fin 4,
      ((R4.ofNat (allowMask p0 p1 p2 p3 q)).get j = true ↔
        ([p0, p1, p2, p3][j.val]'(by simp)) < q ∧
        (R4.ofNat (killMask p0 p1 p2 p3 q)).get j = false)) :=
  mask_props_fin ⟨p0, by omega⟩ ⟨p1, by omega⟩ ⟨p2, by omega⟩ ⟨p3, h38⟩ ⟨q, hq⟩ h01 h12 h23

/-! ## Unified Soundness Theorem -/

/-- Normalize `IsRCEF8 M piv` into a canonical pair-swap cell (`isCanonCell = true`) when
pair-swaps preserve `SolvesP1At`. -/
private theorem normalize_canon_cell {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (S : SplitSpec G) {d : ℕ}
    (hswap : ∀ (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2)),
      SolvesP1At G ((N.submatrix (pairSwap8 k) id).submatrix S.pi.symm id) d →
      SolvesP1At G (N.submatrix S.pi.symm id) d)
    (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8) (hM : IsRCEF8 M piv)
    (hcanon : ∀ (M' : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv' : Fin 4 → Fin 8),
      IsRCEF8 M' piv' →
      isCanonCell (piv' 0).val (piv' 1).val (piv' 2).val (piv' 3).val = true →
      SolvesP1At G (M'.submatrix S.pi.symm id) d) :
    SolvesP1At G (M.submatrix S.pi.symm id) d := by
  -- Helper: normalize one pair `k` without changing membership in any other pair `k' ≠ k`.
  have hstep : ∀ (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2)) (p : Fin 4 → Fin 8),
      IsRCEF8 N p →
      ∃ N' p', IsRCEF8 N' p' ∧
        (SolvesP1At G (N'.submatrix S.pi.symm id) d → SolvesP1At G (N.submatrix S.pi.symm id) d) ∧
        ¬((∀ j, p' j ≠ ⟨2 * k.val, by omega⟩) ∧ (∃ j, p' j = ⟨2 * k.val + 1, by omega⟩)) ∧
        (∀ k' : Fin 4, k' ≠ k →
          ((∀ j, p' j ≠ ⟨2 * k'.val, by omega⟩) ↔ (∀ j, p j ≠ ⟨2 * k'.val, by omega⟩))) ∧
        (∀ k' : Fin 4, k' ≠ k →
          ((∃ j, p' j = ⟨2 * k'.val + 1, by omega⟩) ↔
            (∃ j, p j = ⟨2 * k'.val + 1, by omega⟩))) := by
    intro k N p hN
    by_cases hbad : (∀ j, p j ≠ ⟨2 * k.val, by omega⟩) ∧ (∃ j, p j = ⟨2 * k.val + 1, by omega⟩)
    · rcases hbad with ⟨h0, j₀, h1⟩
      refine ⟨N.submatrix (pairSwap8 k) id, Function.update p j₀ ⟨2 * k.val, by omega⟩,
        rcef8_pair_swap_pivot hN k j₀ h0 h1, hswap k N, ?_, ?_, ?_⟩
      · rintro ⟨hno, _⟩; exact hno j₀ (Function.update_self j₀ _ p)
      · intro k' hne
        have hne_val : k'.val ≠ k.val := fun h ↦ hne (Fin.ext h)
        constructor
        · intro h j heq
          by_cases hj : j = j₀
          · subst hj; rw [h1] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · exact h j (by rw [Function.update_of_ne hj]; exact heq)
        · intro h j heq
          by_cases hj : j = j₀
          · subst hj; rw [Function.update_self] at heq
            have := congrArg Fin.val heq; dsimp at this; omega
          · rw [Function.update_of_ne hj] at heq; exact h j heq
      · intro k' hne
        have hne_val : k'.val ≠ k.val := fun h ↦ hne (Fin.ext h)
        constructor
        · rintro ⟨j, heq⟩
          by_cases hj : j = j₀
          · subst hj; rw [Function.update_self] at heq
            have := congrArg Fin.val heq; dsimp at this; omega
          · rw [Function.update_of_ne hj] at heq; exact ⟨j, heq⟩
        · rintro ⟨j, heq⟩
          by_cases hj : j = j₀
          · subst hj; rw [h1] at heq
            have := congrArg Fin.val heq; dsimp at this; omega
          · exact ⟨j, by rw [Function.update_of_ne hj]; exact heq⟩
    · exact ⟨N, p, hN, id, hbad, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨M1, p1, hM1, hw1, hok0, he0, ho0⟩ := hstep 0 M piv hM
  obtain ⟨M2, p2, hM2, hw2, hok1, he1, ho1⟩ := hstep 1 M1 p1 hM1
  obtain ⟨M3, p3, hM3, hw3, hok2, he2, ho2⟩ := hstep 2 M2 p2 hM2
  obtain ⟨M4, p4, hM4, hw4, hok3, he3, ho3⟩ := hstep 3 M3 p3 hM3
  apply hw1; apply hw2; apply hw3; apply hw4
  apply hcanon M4 p4 hM4
  have hok_all : ∀ k : Fin 4,
      ¬((∀ j, p4 j ≠ ⟨2 * k.val, by omega⟩) ∧ (∃ j, p4 j = ⟨2 * k.val + 1, by omega⟩)) := by
    intro k
    fin_cases k
    · change ¬((∀ j, p4 j ≠ ⟨2 * (0 : Fin 4).val, by omega⟩) ∧
        (∃ j, p4 j = ⟨2 * (0 : Fin 4).val + 1, by omega⟩))
      rwa [he3 0 (by decide), ho3 0 (by decide), he2 0 (by decide), ho2 0 (by decide),
        he1 0 (by decide), ho1 0 (by decide)]
    · change ¬((∀ j, p4 j ≠ ⟨2 * (1 : Fin 4).val, by omega⟩) ∧
        (∃ j, p4 j = ⟨2 * (1 : Fin 4).val + 1, by omega⟩))
      rwa [he3 1 (by decide), ho3 1 (by decide), he2 1 (by decide), ho2 1 (by decide)]
    · change ¬((∀ j, p4 j ≠ ⟨2 * (2 : Fin 4).val, by omega⟩) ∧
        (∃ j, p4 j = ⟨2 * (2 : Fin 4).val + 1, by omega⟩))
      rwa [he3 2 (by decide), ho3 2 (by decide)]
    · exact hok3
  have hisPiv_iff : ∀ r : Fin 8,
      isPiv4 (p4 0).val (p4 1).val (p4 2).val (p4 3).val r.val = true ↔ ∃ j : Fin 4, p4 j = r := by
    intro r
    simp only [isPiv4, Bool.or_eq_true, Nat.beq_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩
      · exact ⟨2, Fin.ext h.symm⟩
      · exact ⟨3, Fin.ext h.symm⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
  unfold isCanonCell
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false']
  have hpair_ok : ∀ k : Fin 4,
      isPiv4 (p4 0).val (p4 1).val (p4 2).val (p4 3).val (2 * k.val) = true ∨
      isPiv4 (p4 0).val (p4 1).val (p4 2).val (p4 3).val (2 * k.val + 1) = false := by
    intro k
    cases h0 : isPiv4 (p4 0).val (p4 1).val (p4 2).val (p4 3).val (2 * k.val)
    · right
      cases h1 : isPiv4 (p4 0).val (p4 1).val (p4 2).val (p4 3).val (2 * k.val + 1)
      · rfl
      · exfalso
        exact hok_all k ⟨(fun j hj ↦ by
          have := (hisPiv_iff ⟨2 * k.val, by omega⟩).mpr ⟨j, hj⟩
          rw [h0] at this; cases this),
          (hisPiv_iff ⟨2 * k.val + 1, by omega⟩).mp h1⟩
    · left; rfl
  exact ⟨⟨⟨hpair_ok 0, hpair_ok 1⟩, hpair_ok 2⟩, hpair_ok 3⟩

/-- Normalize non-pivot row pairs `(2,3)`, `(4,5)`, `(6,7)` so `r_{2k} ≤ r_{2k+1}` whenever
neither `2k` nor `2k+1` is a pivot row. -/
private theorem normalize_nonpiv_pairs {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (S : SplitSpec G) {d : ℕ}
    (hswap : ∀ (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2)),
      SolvesP1At G ((N.submatrix (pairSwap8 k) id).submatrix S.pi.symm id) d →
      SolvesP1At G (N.submatrix S.pi.symm id) d)
    (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8) (hM : IsRCEF8 M piv)
    (hord : ∀ (M' : Matrix (Fin 8) (Fin 4) (ZMod 2)),
      IsRCEF8 M' piv →
      ((∀ j, piv j ≠ 2) → (∀ j, piv j ≠ 3) → (M8.ofMatrix M').r2 ≤ (M8.ofMatrix M').r3) →
      ((∀ j, piv j ≠ 4) → (∀ j, piv j ≠ 5) → (M8.ofMatrix M').r4 ≤ (M8.ofMatrix M').r5) →
      ((∀ j, piv j ≠ 6) → (∀ j, piv j ≠ 7) → (M8.ofMatrix M').r6 ≤ (M8.ofMatrix M').r7) →
      SolvesP1At G (M'.submatrix S.pi.symm id) d) :
    SolvesP1At G (M.submatrix S.pi.symm id) d := by
  have hof_swap : ∀ (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2)) (i : Fin 8),
      (M8.ofMatrix (N.submatrix (pairSwap8 k) id)).row i =
        (M8.ofMatrix N).row (pairSwap8 k i) := by
    intro k N i
    have hlt1 : (M8.ofMatrix (N.submatrix (pairSwap8 k) id)).row i < 16 :=
      M8.row_lt16 (M8.ofMatrix_lt16 _) i
    have hlt2 : (M8.ofMatrix N).row (pairSwap8 k i) < 16 :=
      M8.row_lt16 (M8.ofMatrix_lt16 N) (pairSwap8 k i)
    apply r4_ofNat_inj hlt1 hlt2
    intro j
    rw [← M8.toMatrix_apply, M8.toMatrix_ofMatrix, ← M8.toMatrix_apply, M8.toMatrix_ofMatrix]
    rfl
  have hpair : ∀ (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2)), IsRCEF8 N piv →
      ∃ N', IsRCEF8 N' piv ∧
        (SolvesP1At G (N'.submatrix S.pi.symm id) d → SolvesP1At G (N.submatrix S.pi.symm id) d) ∧
        ((∀ j, piv j ≠ ⟨2 * k.val, by omega⟩) → (∀ j, piv j ≠ ⟨2 * k.val + 1, by omega⟩) →
          (M8.ofMatrix N').row ⟨2 * k.val, by omega⟩ ≤
            (M8.ofMatrix N').row ⟨2 * k.val + 1, by omega⟩) ∧
        (∀ i : Fin 8, i ≠ ⟨2 * k.val, by omega⟩ → i ≠ ⟨2 * k.val + 1, by omega⟩ →
          (M8.ofMatrix N').row i = (M8.ofMatrix N).row i) := by
    intro k N hN
    by_cases hnp : (∀ j, piv j ≠ ⟨2 * k.val, by omega⟩) ∧
        (∀ j, piv j ≠ ⟨2 * k.val + 1, by omega⟩) ∧
        (M8.ofMatrix N).row ⟨2 * k.val + 1, by omega⟩ < (M8.ofMatrix N).row ⟨2 * k.val, by omega⟩
    · rcases hnp with ⟨h0, h1, hlt⟩
      refine ⟨N.submatrix (pairSwap8 k) id, rcef8_pair_swap_nonpiv hN k h0 h1, hswap k N, ?_, ?_⟩
      · intro _ _
        rw [hof_swap k N, hof_swap k N, pairSwap8_apply_even k, pairSwap8_apply_odd k]
        exact le_of_lt hlt
      · intro i hi0 hi1
        rw [hof_swap k N, pairSwap8_apply_of_ne k i hi0 hi1]
    · refine ⟨N, hN, id, ?_, fun _ _ _ ↦ rfl⟩
      intro h0 h1
      by_contra hgt; push Not at hgt
      exact hnp ⟨h0, h1, hgt⟩
  obtain ⟨M1, hM1, hw1, h23, _⟩ := hpair 1 M hM
  obtain ⟨M2, hM2, hw2, h45, hfix2⟩ := hpair 2 M1 hM1
  obtain ⟨M3, hM3, hw3, h67, hfix3⟩ := hpair 3 M2 hM2
  apply hw1; apply hw2; apply hw3
  refine hord M3 hM3 ?_ ?_ ?_
  · intro h2 h3
    change (M8.ofMatrix M3).row 2 ≤ (M8.ofMatrix M3).row 3
    rw [hfix3 2 (by decide) (by decide), hfix3 3 (by decide) (by decide),
      hfix2 2 (by decide) (by decide), hfix2 3 (by decide) (by decide)]
    exact h23 h2 h3
  · intro h4 h5
    change (M8.ofMatrix M3).row 4 ≤ (M8.ofMatrix M3).row 5
    rw [hfix3 4 (by decide) (by decide), hfix3 5 (by decide) (by decide)]
    exact h45 h4 h5
  · intro h6 h7
    exact h67 h6 h7

/-- Unified soundness theorem for the 8-qubit Problem 1 stream-checker engine:
given a `SplitSpec G`, valid packed opcode table, 32 passing slices, full sub-cell coverage,
and (when `cfg.useAut = true`) pair-swap symmetry, `SolvesProblem1 G cfg.dFull` holds. -/
theorem solvesProblem1_of_p1Engine {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (S : SplitSpec G) (cfg : P1Cfg) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin 8, adj u.val v.val = true → G.Adj (p1Equiv8 u) (p1Equiv8 v))
    (hd : 2 + cfg.dShort = cfg.dFull)
    (hmain_sent : cfg.mainSentinel ≤ cfg.mainBase)
    (hunperm_lt : ∀ m : M8, m.Lt16 → (cfg.unperm m).Lt16)
    (hunperm_mat : ∀ m : M8, m.Lt16 →
      (cfg.unperm m).toMatrix = m.toMatrix.submatrix S.pi.symm id)
    (hops : allOpsValid adj cfg.opRow cfg.numOps = true)
    (sliceOf : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ))
    (hslices : ∀ s < 32, chkSlice cfg (sliceOf s) = true)
    (hcov : allSubCellsCovered cfg.useAut sliceOf = true)
    (hswap : cfg.useAut = true → ∀ (k : Fin 4) (N : Matrix (Fin 8) (Fin 4) (ZMod 2)),
      SolvesP1At G ((N.submatrix (pairSwap8 k) id).submatrix S.pi.symm id) cfg.dFull →
      SolvesP1At G (N.submatrix S.pi.symm id) cfg.dFull) :
    SolvesProblem1 G cfg.dFull := by
  have _ := hmain_sent
  have hvalid : ∀ idx < cfg.numOps, validOpCode adj (opLookupOf cfg.opRow idx) = true :=
    fun idx hidx ↦ validOpCode_of_allOpsValid hops hidx
  refine solvesProblem1_of_solvesP1At fun B hB ↦ ?_
  -- Reindex `B` into `S.pi`-order and reduce columns to `IsRCEF8 M piv`.
  have hBpi : Matrix.rank (B.submatrix S.pi id) = 4 := by
    have h1 : Matrix.rank ((B.submatrix S.pi id).submatrix S.pi.symm id) = Matrix.rank B := by
      congr 1; ext i j; simp
    have hle1 : Matrix.rank (B.submatrix S.pi id) ≤ Matrix.rank B :=
      Matrix.rank_submatrix_le (r := S.pi) (c := id) B
    have hle2 : Matrix.rank B ≤ Matrix.rank (B.submatrix S.pi id) := by
      rw [← h1]
      exact Matrix.rank_submatrix_le (r := S.pi.symm) (c := id) (B.submatrix S.pi id)
    omega
  obtain ⟨U, piv, hU, hRCEF⟩ := exists_rcef8_mul_right (B.submatrix S.pi id) hBpi
  have hB_eq : B * U = (B.submatrix S.pi id * U).submatrix S.pi.symm id := by
    ext i j; simp [Matrix.mul_apply]
  refine solvesP1At_of_mul_right hU ?_
  rw [hB_eq]
  -- Core solver assuming canonical cell and non-pivot ordering when `cfg.useAut = true`.
  have hsolve_canon : ∀ (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8),
      IsRCEF8 M piv →
      (cfg.useAut = true →
        isCanonCell (piv 0).val (piv 1).val (piv 2).val (piv 3).val = true) →
      (cfg.useAut = true →
        ((∀ j, piv j ≠ 2) → (∀ j, piv j ≠ 3) → (M8.ofMatrix M).r2 ≤ (M8.ofMatrix M).r3) ∧
        ((∀ j, piv j ≠ 4) → (∀ j, piv j ≠ 5) → (M8.ofMatrix M).r4 ≤ (M8.ofMatrix M).r5) ∧
        ((∀ j, piv j ≠ 6) → (∀ j, piv j ≠ 7) → (M8.ofMatrix M).r6 ≤ (M8.ofMatrix M).r7)) →
      SolvesP1At G (M.submatrix S.pi.symm id) cfg.dFull := by
    intro M piv hM hcanon_cell hord_pairs
    obtain ⟨mt, mb, m_red, hmt, hmb, hm_red_lt, hm_red_rcef, hm_back, hm_unch⟩ :=
      exists_h_reduce_rcef8 M piv hM
    rw [isReducedRCEF8_iff] at hm_red_rcef
    set p0 := (piv 0).val
    set p1 := (piv 1).val
    set p2 := (piv 2).val
    set p3 := (piv 3).val
    have hM_unp := hM
    rw [isRCEF8_iff] at hM_unp
    rcases hM_unp with ⟨hstrict, hpiv_id, habove⟩
    have h01 : p0 < p1 := hstrict (by decide : (0 : Fin 4) < 1)
    have h12 : p1 < p2 := hstrict (by decide : (1 : Fin 4) < 2)
    have h23 : p2 < p3 := hstrict (by decide : (2 : Fin 4) < 3)
    have h38 : p3 < 8 := (piv 3).isLt
    obtain ⟨q0, q1, q2, q3, hnp_eq, hq01, hq12, hq23, hq38, hpart⟩ :=
      nonPivList_spec p0 p1 p2 p3 h01 h12 h23 h38
    have hq0_lt : q0 < 8 := by omega
    have hq1_lt : q1 < 8 := by omega
    have hq2_lt : q2 < 8 := by omega
    -- Show each non-pivot row `q` of `m_red` lies in `subMask (allowMask ... q)`,
    -- and each non-pivot row `q` of `m_exp = M8.ofMatrix M` splits as `v + k` with
    -- `k ∈ subMask (killMask ... q)`.
    have hpiv_list : ∀ j : Fin 4, ([p0, p1, p2, p3][j.val]'(by simp)) = (piv j).val := by
      intro j; fin_cases j <;> rfl
    have hrow_decomp : ∀ (q : Fin 8),
        (∀ j : Fin 4, piv j ≠ q) →
        m_red.row q ∈ subMask (allowMask p0 p1 p2 p3 q.val) ∧
        ∃ k ∈ subMask (killMask p0 p1 p2 p3 q.val),
          (M8.ofMatrix M).row q = m_red.row q + k := by
      intro q hq_np
      obtain ⟨ham_lt, hkm_lt, hdisj, hkm_iff, ham_iff⟩ :=
        mask_props p0 p1 p2 p3 q.val h01 h12 h23 h38 q.isLt
      have hred_lt : m_red.row q < 16 := M8.row_lt16 hm_red_lt q
      have hexp_lt : (M8.ofMatrix M).row q < 16 := M8.row_lt16 (M8.ofMatrix_lt16 M) q
      have hred_mem : m_red.row q ∈ subMask (allowMask p0 p1 p2 p3 q.val) := by
        rw [mem_subMask_iff _ _ ham_lt hred_lt]
        intro j hfa
        rw [← M8.toMatrix_apply]
        by_cases hkill : (R4.ofNat (killMask p0 p1 p2 p3 q.val)).get j = true
        · have hk := (hkm_iff j).mp hkill
          rw [hpiv_list j] at hk
          rcases hk with ⟨hq45, hp01⟩ | ⟨hq67, hp23⟩
          · exact hm_red_rcef.2.1 q (Or.imp Fin.ext Fin.ext hq45) j (Or.imp Fin.ext Fin.ext hp01)
          · exact hm_red_rcef.2.2 q (Or.imp Fin.ext Fin.ext hq67) j (Or.imp Fin.ext Fin.ext hp23)
        · have hkf : (R4.ofNat (killMask p0 p1 p2 p3 q.val)).get j = false :=
            Bool.eq_false_iff.mpr hkill
          have hnotlt : ¬((piv j).val < q.val) := by
            intro hlt
            have := (ham_iff j).mpr ⟨by rwa [hpiv_list j], hkf⟩
            rw [hfa] at this; cases this
          have hqlt : q < piv j := by
            have hne : (piv j).val ≠ q.val := fun h ↦ hq_np j (Fin.ext h)
            change q.val < (piv j).val; omega
          have hmr := hm_red_rcef.1
          rw [isRCEF8_iff] at hmr
          exact hmr.2.2 q j hqlt
      have hexp_sub : ∀ j : Fin 4,
          (R4.ofNat (allowMask p0 p1 p2 p3 q.val)).get j = false →
          (R4.ofNat (killMask p0 p1 p2 p3 q.val)).get j = false →
          (R4.ofNat ((M8.ofMatrix M).row q)).toVec j = 0 := by
        intro j hfa hfk
        rw [← M8.toMatrix_apply, M8.toMatrix_ofMatrix]
        have hnotlt : ¬((piv j).val < q.val) := by
          intro hlt
          have := (ham_iff j).mpr ⟨by rwa [hpiv_list j], hfk⟩
          rw [hfa] at this; cases this
        have hqlt : q < piv j := by
          have hne : (piv j).val ≠ q.val := fun h ↦ hq_np j (Fin.ext h)
          change q.val < (piv j).val; omega
        exact habove q j hqlt
      obtain ⟨a, k, ha_mem, hk_mem, heq_ak, ha_zero, ha_eq⟩ :=
        r4_split_mask (allowMask p0 p1 p2 p3 q.val) (killMask p0 p1 p2 p3 q.val)
          ((M8.ofMatrix M).row q) ham_lt hkm_lt hexp_lt hdisj hexp_sub
      have ha_eq_red : a = m_red.row q := by
        apply r4_ofNat_inj (mem_subMask_lt16 ha_mem) hred_lt
        intro j
        rw [← M8.toMatrix_apply]
        by_cases hkill : (R4.ofNat (killMask p0 p1 p2 p3 q.val)).get j = true
        · rw [ha_zero j hkill]
          have hk := (hkm_iff j).mp hkill
          rw [hpiv_list j] at hk
          symm
          rcases hk with ⟨hq45, hp01⟩ | ⟨hq67, hp23⟩
          · exact hm_red_rcef.2.1 q (Or.imp Fin.ext Fin.ext hq45) j (Or.imp Fin.ext Fin.ext hp01)
          · exact hm_red_rcef.2.2 q (Or.imp Fin.ext Fin.ext hq67) j (Or.imp Fin.ext Fin.ext hp23)
        · have hkf : (R4.ofNat (killMask p0 p1 p2 p3 q.val)).get j = false :=
            Bool.eq_false_iff.mpr hkill
          rw [ha_eq j hkf, ← M8.toMatrix_apply, M8.toMatrix_ofMatrix]
          apply hm_unch q j
          intro hbad
          have htr : (R4.ofNat (killMask p0 p1 p2 p3 q.val)).get j = true := by
            rw [hkm_iff j, hpiv_list j]
            rcases hbad with ⟨hq45, hp01⟩ | ⟨hq67, hp23⟩
            · left; exact ⟨Or.imp (congrArg Fin.val) (congrArg Fin.val) hq45,
                Or.imp (congrArg Fin.val) (congrArg Fin.val) hp01⟩
            · right; exact ⟨Or.imp (congrArg Fin.val) (congrArg Fin.val) hq67,
                Or.imp (congrArg Fin.val) (congrArg Fin.val) hp23⟩
          rw [hkf] at htr; cases htr
      exact ⟨hred_mem, k, hk_mem, by rw [← ha_eq_red]; exact heq_ak⟩
    have hq_np : ∀ q : Fin 8, (q.val = q0 ∨ q.val = q1 ∨ q.val = q2 ∨ q.val = q3) →
        ∀ j : Fin 4, piv j ≠ q := by
      intro q hq j heq
      have hp_mem : q.val = p0 ∨ q.val = p1 ∨ q.val = p2 ∨ q.val = p3 := by
        rw [← heq]; fin_cases j <;> simp [p0, p1, p2, p3]
      exact ((hpart q.val q.isLt).mp hp_mem) hq
    let Q0 : Fin 8 := ⟨q0, hq0_lt⟩
    let Q1 : Fin 8 := ⟨q1, hq1_lt⟩
    let Q2 : Fin 8 := ⟨q2, hq2_lt⟩
    let Q3 : Fin 8 := ⟨q3, hq38⟩
    obtain ⟨hv0_mem, k0, hk0_mem, he0⟩ := hrow_decomp Q0 (hq_np Q0 (Or.inl rfl))
    obtain ⟨hv1_mem, k1, hk1_mem, he1⟩ := hrow_decomp Q1 (hq_np Q1 (Or.inr (Or.inl rfl)))
    obtain ⟨hv2_mem, k2, hk2_mem, he2⟩ := hrow_decomp Q2 (hq_np Q2 (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨hv3_mem, k3, hk3_mem, he3⟩ := hrow_decomp Q3 (hq_np Q3 (Or.inr (Or.inr (Or.inr rfl))))
    set v0 := m_red.row Q0
    set v1 := m_red.row Q1
    set v2 := m_red.row Q2
    set v3 := m_red.row Q3
    -- Reconstruct `m_red` and `M8.ofMatrix M` via `setRow8`.
    have hm_red_eq : m_red = setRow8 q3 v3 (setRow8 q2 v2 (setRow8 q1 v1
        (setRow8 q0 v0 (pivM8 p0 p1 p2 p3)))) := by
      have hmr := hm_red_rcef.1
      rw [isRCEF8_iff] at hmr
      have hrow : ∀ i : Fin 8, m_red.row i =
          (setRow8 q3 v3 (setRow8 q2 v2 (setRow8 q1 v1
            (setRow8 q0 v0 (pivM8 p0 p1 p2 p3))))).row i := by
        intro i
        rw [setRow8_row q3 v3 hq38, setRow8_row q2 v2 hq2_lt, setRow8_row q1 v1 hq1_lt,
          setRow8_row q0 v0 hq0_lt]
        unfold pivM8
        rw [setRow8_row p3 8 h38, setRow8_row p2 4 (by omega),
          setRow8_row p1 2 (by omega), setRow8_row p0 1 (by omega)]
        by_cases h3 : i.val = q3
        · simp only [h3, ↓reduceIte]; have hi : i = Q3 := Fin.ext h3; rw [hi]
        · by_cases h2 : i.val = q2
          · simp only [h3, ↓reduceIte]; simp only [h2, ↓reduceIte]
            have hi : i = Q2 := Fin.ext h2; rw [hi]
          · by_cases h1 : i.val = q1
            · simp only [h3, h2, ↓reduceIte]; simp only [h1, ↓reduceIte]
              have hi : i = Q1 := Fin.ext h1; rw [hi]
            · by_cases h0 : i.val = q0
              · simp only [h3, h2, h1, ↓reduceIte]; simp only [h0, ↓reduceIte]
                have hi : i = Q0 := Fin.ext h0; rw [hi]
              · simp only [h3, h2, h1, h0, ↓reduceIte]
                have hp_or : i.val = p0 ∨ i.val = p1 ∨ i.val = p2 ∨ i.val = p3 :=
                  (hpart i.val i.isLt).mpr (by tauto)
                have hred_lt_i : m_red.row i < 16 := M8.row_lt16 hm_red_lt i
                rcases hp_or with hi0 | hi1 | hi2 | hi3
                · have hi : i = piv 0 := Fin.ext hi0
                  have hne3 : ¬(i.val = p3) := by omega
                  have hne2 : ¬(i.val = p2) := by omega
                  have hne1 : ¬(i.val = p1) := by omega
                  simp only [hne3, hne2, hne1, ↓reduceIte]
                  simp only [hi0, ↓reduceIte]
                  apply r4_ofNat_inj hred_lt_i (by omega)
                  intro j; rw [← M8.toMatrix_apply, hi, hmr.2.1 0 j]; fin_cases j <;> rfl
                · have hi : i = piv 1 := Fin.ext hi1
                  have hne3 : ¬(i.val = p3) := by omega
                  have hne2 : ¬(i.val = p2) := by omega
                  simp only [hne3, hne2, ↓reduceIte]
                  simp only [hi1, ↓reduceIte]
                  apply r4_ofNat_inj hred_lt_i (by omega)
                  intro j; rw [← M8.toMatrix_apply, hi, hmr.2.1 1 j]; fin_cases j <;> rfl
                · have hi : i = piv 2 := Fin.ext hi2
                  have hne3 : ¬(i.val = p3) := by omega
                  simp only [hne3, ↓reduceIte]
                  simp only [hi2, ↓reduceIte]
                  apply r4_ofNat_inj hred_lt_i (by omega)
                  intro j; rw [← M8.toMatrix_apply, hi, hmr.2.1 2 j]; fin_cases j <;> rfl
                · have hi : i = piv 3 := Fin.ext hi3
                  simp only [hi3, ↓reduceIte]
                  apply r4_ofNat_inj hred_lt_i (by omega)
                  intro j; rw [← M8.toMatrix_apply, hi, hmr.2.1 3 j]; fin_cases j <;> rfl
      exact M8.ext_row hrow
    have hm_exp_eq : M8.ofMatrix M = setRow8 q3 (v3 + k3) (setRow8 q2 (v2 + k2)
        (setRow8 q1 (v1 + k1) (setRow8 q0 (v0 + k0) m_red))) := by
      have hrow : ∀ i : Fin 8, (M8.ofMatrix M).row i =
          (setRow8 q3 (v3 + k3) (setRow8 q2 (v2 + k2)
            (setRow8 q1 (v1 + k1) (setRow8 q0 (v0 + k0) m_red)))).row i := by
        intro i
        rw [setRow8_row q3 _ hq38, setRow8_row q2 _ hq2_lt, setRow8_row q1 _ hq1_lt,
          setRow8_row q0 _ hq0_lt]
        by_cases h3 : i.val = q3
        · simp only [h3, ↓reduceIte]; have hi : i = Q3 := Fin.ext h3; rw [hi, he3]
        · by_cases h2 : i.val = q2
          · simp only [h3, ↓reduceIte]; simp only [h2, ↓reduceIte]
            have hi : i = Q2 := Fin.ext h2; rw [hi, he2]
          · by_cases h1 : i.val = q1
            · simp only [h3, h2, ↓reduceIte]; simp only [h1, ↓reduceIte]
              have hi : i = Q1 := Fin.ext h1; rw [hi, he1]
            · by_cases h0 : i.val = q0
              · simp only [h3, h2, h1, ↓reduceIte]; simp only [h0, ↓reduceIte]
                have hi : i = Q0 := Fin.ext h0; rw [hi, he0]
              · simp only [h3, h2, h1, h0, ↓reduceIte]
                have hexp_lt_i : (M8.ofMatrix M).row i < 16 := M8.row_lt16 (M8.ofMatrix_lt16 M) i
                have hred_lt_i : m_red.row i < 16 := M8.row_lt16 hm_red_lt i
                have hp_or : i.val = p0 ∨ i.val = p1 ∨ i.val = p2 ∨ i.val = p3 :=
                  (hpart i.val i.isLt).mpr (by tauto)
                have hmr := hm_red_rcef.1
                rw [isRCEF8_iff] at hmr
                apply r4_ofNat_inj hexp_lt_i hred_lt_i
                intro j
                rw [← M8.toMatrix_apply, M8.toMatrix_ofMatrix, ← M8.toMatrix_apply]
                rcases hp_or with hi0 | hi1 | hi2 | hi3
                · have hi : i = piv 0 := Fin.ext hi0; rw [hi, hpiv_id 0 j, hmr.2.1 0 j]
                · have hi : i = piv 1 := Fin.ext hi1; rw [hi, hpiv_id 1 j, hmr.2.1 1 j]
                · have hi : i = piv 2 := Fin.ext hi2; rw [hi, hpiv_id 2 j, hmr.2.1 2 j]
                · have hi : i = piv 3 := Fin.ext hi3; rw [hi, hpiv_id 3 j, hmr.2.1 3 j]
      exact M8.ext_row hrow
    -- Locate `(p0, p1, p2, p3, v0)` in some slice `s < 32`.
    have htask : ∃ mainWords expWords,
        chkSubCell cfg (p0, p1, p2, p3, v0, mainWords, expWords) = true := by
      unfold allSubCellsCovered at hcov
      dsimp only at hcov
      have hp0 := List.all_eq_true.mp hcov p0 (List.mem_range.mpr (by omega))
      have hp1 := List.all_eq_true.mp hp0 p1 (List.mem_range.mpr (by omega))
      have hp2 := List.all_eq_true.mp hp1 p2 (List.mem_range.mpr (by omega))
      have hp3 := List.all_eq_true.mp hp2 p3 (List.mem_range.mpr h38)
      have hord_b : (Nat.blt p0 p1 && Nat.blt p1 p2 && Nat.blt p2 p3) = true := by
        simp [Nat.blt_eq, h01, h12, h23]
      simp only [hord_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp3
      have hnot_aut : (cfg.useAut && !isCanonCell p0 p1 p2 p3) = false := by
        cases hc : cfg.useAut
        · rfl
        · simp [hcanon_cell hc]
      simp only [hnot_aut, Bool.false_eq_true, ↓reduceIte, hnp_eq] at hp3
      have hv0_hit := List.all_eq_true.mp hp3 v0 hv0_mem
      obtain ⟨k, hk_mem, hk_eq⟩ := List.any_eq_true.mp hv0_hit
      obtain ⟨s, hs_mem, hk_map⟩ := List.mem_flatMap.mp hk_mem
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hk_map
      have hs_lt : s < 32 := List.mem_range.mp hs_mem
      have hchk_t : chkSubCell cfg t = true := List.all_eq_true.mp (hslices s hs_lt) t ht_mem
      rcases t with ⟨tp0, tp1, tp2, tp3, tv0, mw, ew⟩
      dsimp only at ht_eq
      subst ht_eq
      simp only [Bool.and_eq_true, Nat.beq_eq] at hk_eq
      rcases hk_eq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨mw, ew, hchk_t⟩
    obtain ⟨mainWords, expWords, hsub⟩ := htask
    unfold chkSubCell at hsub
    simp only [hnp_eq, p1ForceM8_eq] at hsub
    obtain ⟨st_end, hfold1⟩ := Option.isSome_iff_exists.mp hsub
    obtain ⟨st1a, st1b, hfold2⟩ := foldOpt_some_mem hfold1 v1 hv1_mem
    obtain ⟨st2a, st2b, hfold3⟩ := foldOpt_some_mem hfold2 v2 hv2_mem
    obtain ⟨st3a, st3b, hmain⟩ := foldOpt_some_mem hfold3 v3 hv3_mem
    rw [← hm_red_eq] at hmain
    -- Show `m_red` is NOT skipped by `useAut` in `chkMainEntry`.
    have hisPiv_false : ∀ r : Fin 8,
        isPiv4 p0 p1 p2 p3 r.val = false → ∀ j : Fin 4, piv j ≠ r := by
      intro r hr j heq
      have htr : isPiv4 p0 p1 p2 p3 r.val = true := by
        rw [← heq]; fin_cases j <;> simp [isPiv4, p0, p1, p2, p3]
      rw [hr] at htr; cases htr
    have hnot_skip_main :
        (cfg.useAut &&
          ((!isPiv4 p0 p1 p2 p3 2 && !isPiv4 p0 p1 p2 p3 3 && Nat.blt m_red.r3 m_red.r2) ||
           (!isPiv4 p0 p1 p2 p3 4 && !isPiv4 p0 p1 p2 p3 5 && Nat.blt m_red.r5 m_red.r4))) =
        false := by
      cases hc : cfg.useAut
      · rfl
      · simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false']
        obtain ⟨h23_le, h45_le, _⟩ := hord_pairs hc
        constructor
        · by_cases hnp23 : isPiv4 p0 p1 p2 p3 2 = false ∧ isPiv4 p0 p1 p2 p3 3 = false
          · right
            have hp2 := hisPiv_false 2 hnp23.1
            have hp3 := hisPiv_false 3 hnp23.2
            have hle := h23_le hp2 hp3
            have hr2 : m_red.r2 = (M8.ofMatrix M).r2 := by
              have hlt1 : m_red.r2 < 16 := by rw [M8.lt16_iff] at hm_red_lt; exact hm_red_lt.2.2.1
              have hlt2 : (M8.ofMatrix M).r2 < 16 := by
                have h := M8.ofMatrix_lt16 M; rw [M8.lt16_iff] at h; exact h.2.2.1
              apply r4_ofNat_inj hlt1 hlt2
              intro j
              have h1 : (R4.ofNat m_red.r2).toVec j = m_red.toMatrix 2 j :=
                (M8.toMatrix_apply m_red 2 j).symm
              have h2 : (R4.ofNat (M8.ofMatrix M).r2).toVec j = M 2 j :=
                (M8.toMatrix_apply (M8.ofMatrix M) 2 j).symm.trans
                  (congrFun (congrFun (M8.toMatrix_ofMatrix M) 2) j)
              rw [h1, h2]
              exact (hm_unch 2 j (by
                rintro (⟨h | h, _⟩ | ⟨h | h, _⟩) <;> exact absurd h (by decide))).symm
            have hr3 : m_red.r3 = (M8.ofMatrix M).r3 := by
              have hlt1 : m_red.r3 < 16 := by
                rw [M8.lt16_iff] at hm_red_lt; exact hm_red_lt.2.2.2.1
              have hlt2 : (M8.ofMatrix M).r3 < 16 := by
                have h := M8.ofMatrix_lt16 M; rw [M8.lt16_iff] at h; exact h.2.2.2.1
              apply r4_ofNat_inj hlt1 hlt2
              intro j
              have h1 : (R4.ofNat m_red.r3).toVec j = m_red.toMatrix 3 j :=
                (M8.toMatrix_apply m_red 3 j).symm
              have h2 : (R4.ofNat (M8.ofMatrix M).r3).toVec j = M 3 j :=
                (M8.toMatrix_apply (M8.ofMatrix M) 3 j).symm.trans
                  (congrFun (congrFun (M8.toMatrix_ofMatrix M) 3) j)
              rw [h1, h2]
              exact (hm_unch 3 j (by
                rintro (⟨h | h, _⟩ | ⟨h | h, _⟩) <;> exact absurd h (by decide))).symm
            rw [hr2, hr3]
            exact Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.blt_eq] at h; omega)
          · left
            by_cases h2 : isPiv4 p0 p1 p2 p3 2 = false
            · right; exact Bool.eq_true_of_not_eq_false (fun h3 ↦ hnp23 ⟨h2, h3⟩)
            · left; exact Bool.eq_true_of_not_eq_false h2
        · by_cases hnp45 : isPiv4 p0 p1 p2 p3 4 = false ∧ isPiv4 p0 p1 p2 p3 5 = false
          · right
            have hp4 := hisPiv_false 4 hnp45.1
            have hp5 := hisPiv_false 5 hnp45.2
            have hle := h45_le hp4 hp5
            obtain ⟨hm4_mem, k4, hk4_mem, he4⟩ := hrow_decomp 4 hp4
            obtain ⟨hm5_mem, k5, hk5_mem, he5⟩ := hrow_decomp 5 hp5
            obtain ⟨ham_lt, hkm_lt, _, hkm_iff, ham_iff⟩ :=
              mask_props p0 p1 p2 p3 4 h01 h12 h23 h38 (by omega)
            have ham_eq : allowMask p0 p1 p2 p3 5 = allowMask p0 p1 p2 p3 4 := by
              have h4ne : ∀ j : Fin 4, (piv j).val ≠ 4 := fun j h ↦ hp4 j (Fin.ext h)
              have hlt_iff : ∀ x, x ≠ 4 → (x < 5 ↔ x < 4) := fun x hx ↦ by omega
              simp only [allowMask, fullMask, killMask, Nat.blt_eq]
              simp only [hlt_iff p0 (h4ne 0), hlt_iff p1 (h4ne 1), hlt_iff p2 (h4ne 2),
                hlt_iff p3 (h4ne 3)]
              rfl
            have hkm_eq : killMask p0 p1 p2 p3 5 = killMask p0 p1 p2 p3 4 := by
              simp [killMask]
            change m_red.row 5 ∈ subMask (allowMask p0 p1 p2 p3 5) at hm5_mem
            change k5 ∈ subMask (killMask p0 p1 p2 p3 5) at hk5_mem
            rw [ham_eq] at hm5_mem
            rw [hkm_eq] at hk5_mem
            have hord_4 : ∀ i j : Fin 4,
                (R4.ofNat (killMask p0 p1 p2 p3 4)).get i = true →
                (R4.ofNat (allowMask p0 p1 p2 p3 4)).get j = true → i < j := by
              intro i j hi hj
              have hki := (hkm_iff i).mp hi
              have haj := (ham_iff j).mp hj
              rw [hpiv_list i] at hki
              rw [hpiv_list j] at haj
              have hpi_lt2 : (piv i).val < 2 := by
                rcases hki with ⟨_, h01'⟩ | ⟨h67', _⟩
                · rcases h01' with h | h <;> omega
                · omega
              have hpj_ge2 : 2 ≤ (piv j).val := by
                by_contra hlt2
                push Not at hlt2
                have htr : (R4.ofNat (killMask p0 p1 p2 p3 4)).get j = true := by
                  rw [hkm_iff j, hpiv_list j]; left; exact ⟨Or.inl rfl, by omega⟩
                rw [haj.2] at htr; cases htr
              have hpij : piv i < piv j := by change (piv i).val < (piv j).val; omega
              by_contra hji; push Not at hji
              exact not_lt_of_ge (hstrict.monotone hji) hpij
            have hle_red : m_red.r4 ≤ m_red.r5 := by
              change m_red.row 4 ≤ m_red.row 5
              apply allow_le_of_exp_le (allowMask p0 p1 p2 p3 4) (killMask p0 p1 p2 p3 4)
                (m_red.row 4) (m_red.row 5) k4 k5 ham_lt hkm_lt hord_4 hm4_mem hm5_mem
                hk4_mem hk5_mem
              rw [← he4, ← he5]; exact hle
            exact Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.blt_eq] at h; omega)
          · left
            by_cases h4 : isPiv4 p0 p1 p2 p3 4 = false
            · right; exact Bool.eq_true_of_not_eq_false (fun h5 ↦ hnp45 ⟨h4, h5⟩)
            · left; exact Bool.eq_true_of_not_eq_false h4
    rcases st3a with ⟨stMain3, stExp3⟩
    unfold chkMainEntry at hmain
    dsimp only at hmain
    rw [p1ForceM8_eq, hnot_skip_main] at hmain
    simp only [Bool.false_eq_true, ↓reduceIte] at hmain
    cases hpop : popStream cfg.mainBase cfg.mainPerWord stMain3 with
    | none => simp [hpop] at hmain
    | some p =>
      rcases p with ⟨code, stMain'⟩
      simp only [hpop] at hmain
      split_ifs at hmain with hlt_sent
      · -- Branch 1: Orbit witness (`2 + dShort = dFull`).
        simp only [p1ForceN_eq, p1ForceM8_eq] at hmain
        split_ifs at hmain with hchk
        obtain ⟨cs, hlen, hcs, hz⟩ := chkOps_sound (opLookupOf cfg.opRow) cfg.numOps cfg.opBase
          adj hvalid cfg.dShort (code / 256)
          (cfg.unperm (applyH8 (code % 16) ((code / 16) % 16) m_red)) hchk
        have hsol := S.solvesP1At_of_orbit_witness adj hadj m_red hm_red_lt mt mb
          (code % 16) ((code / 16) % 16) hmt hmb (Nat.mod_lt _ (by omega))
          (Nat.mod_lt _ (by omega)) cs hcs
          (cfg.unperm (applyH8 (code % 16) ((code / 16) % 16) m_red))
          (hunperm_lt _ (applyH8_lt16 _ _ _ hm_red_lt))
          (hunperm_mat _ (applyH8_lt16 _ _ _ hm_red_lt)) hz
        rw [hlen, hd, ← hm_back, M8.toMatrix_ofMatrix] at hsol
        exact hsol
      · -- Branch 2: Direct witness on `m_exp` (`dFull`).
        cases hexp_res : chkExp4 cfg q0 q1 q2 q3 v0 v1 v2 v3
            (killMask p0 p1 p2 p3 q0) (killMask p0 p1 p2 p3 q1)
            (killMask p0 p1 p2 p3 q2) (killMask p0 p1 p2 p3 q3)
            (!isPiv4 p0 p1 p2 p3 4 && !isPiv4 p0 p1 p2 p3 5)
            (!isPiv4 p0 p1 p2 p3 6 && !isPiv4 p0 p1 p2 p3 7) m_red stExp3 with
        | none => simp [hexp_res] at hmain
        | some stExp' =>
          unfold chkExp4 at hexp_res
          simp only [p1ForceM8_eq] at hexp_res
          obtain ⟨e0a, e0b, hexp1⟩ := foldOpt_some_mem hexp_res k0 hk0_mem
          obtain ⟨e1a, e1b, hexp2⟩ := foldOpt_some_mem hexp1 k1 hk1_mem
          obtain ⟨e2a, e2b, hexp3⟩ := foldOpt_some_mem hexp2 k2 hk2_mem
          obtain ⟨e3a, e3b, hexp_ent⟩ := foldOpt_some_mem hexp3 k3 hk3_mem
          rw [← hm_exp_eq] at hexp_ent
          have hnot_skip_exp :
              (cfg.useAut &&
                ((!isPiv4 p0 p1 p2 p3 4 && !isPiv4 p0 p1 p2 p3 5 &&
                    Nat.blt (M8.ofMatrix M).r5 (M8.ofMatrix M).r4) ||
                 (!isPiv4 p0 p1 p2 p3 6 && !isPiv4 p0 p1 p2 p3 7 &&
                    Nat.blt (M8.ofMatrix M).r7 (M8.ofMatrix M).r6))) = false := by
            cases hc : cfg.useAut
            · rfl
            · simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                Bool.not_eq_false']
              obtain ⟨_, h45_le, h67_le⟩ := hord_pairs hc
              constructor
              · by_cases hnp45 : isPiv4 p0 p1 p2 p3 4 = false ∧ isPiv4 p0 p1 p2 p3 5 = false
                · right
                  have hle := h45_le (hisPiv_false 4 hnp45.1) (hisPiv_false 5 hnp45.2)
                  exact Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.blt_eq] at h; omega)
                · left
                  by_cases h4 : isPiv4 p0 p1 p2 p3 4 = false
                  · right; exact Bool.eq_true_of_not_eq_false (fun h5 ↦ hnp45 ⟨h4, h5⟩)
                  · left; exact Bool.eq_true_of_not_eq_false h4
              · by_cases hnp67 : isPiv4 p0 p1 p2 p3 6 = false ∧ isPiv4 p0 p1 p2 p3 7 = false
                · right
                  have hle := h67_le (hisPiv_false 6 hnp67.1) (hisPiv_false 7 hnp67.2)
                  exact Bool.eq_false_iff.mpr (fun h ↦ by rw [Nat.blt_eq] at h; omega)
                · left
                  by_cases h6 : isPiv4 p0 p1 p2 p3 6 = false
                  · right; exact Bool.eq_true_of_not_eq_false (fun h7 ↦ hnp67 ⟨h6, h7⟩)
                  · left; exact Bool.eq_true_of_not_eq_false h6
          unfold chkExpEntry at hexp_ent
          rw [p1ForceM8_eq, hnot_skip_exp] at hexp_ent
          simp only [Bool.false_eq_true, ↓reduceIte] at hexp_ent
          cases hepop : popStream cfg.expBase cfg.expPerWord e3a with
          | none => simp [hepop] at hexp_ent
          | some ep =>
            rcases ep with ⟨ecode, stExp''⟩
            simp only [hepop, p1ForceM8_eq] at hexp_ent
            split_ifs at hexp_ent with hchk
            obtain ⟨cs, hlen, hcs, hz⟩ := chkOps_sound (opLookupOf cfg.opRow) cfg.numOps
              cfg.opBase adj hvalid cfg.dFull ecode (cfg.unperm (M8.ofMatrix M)) hchk
            have hsol := solvesP1At_of_opCodeList adj hadj cs hcs
              (cfg.unperm (M8.ofMatrix M)) (hunperm_lt _ (M8.ofMatrix_lt16 M)) hz
            rw [hlen, hunperm_mat _ (M8.ofMatrix_lt16 M), M8.toMatrix_ofMatrix] at hsol
            exact hsol
  -- Dispatch based on `cfg.useAut`.
  cases hc : cfg.useAut
  · exact hsolve_canon (B.submatrix S.pi id * U) piv hRCEF
      (fun h ↦ by rw [hc] at h; cases h) (fun h ↦ by rw [hc] at h; cases h)
  · exact normalize_canon_cell S (hswap hc) (B.submatrix S.pi id * U) piv hRCEF
      fun M1 piv1 hM1 hcan1 ↦
        normalize_nonpiv_pairs S (hswap hc) M1 piv1 hM1
          fun M2 hM2 h23 h45 h67 ↦
            hsolve_canon M2 piv1 hM2 (fun _ ↦ hcan1) (fun _ ↦ ⟨h23, h45, h67⟩)

end Papers.arxiv_2303_07302

end
