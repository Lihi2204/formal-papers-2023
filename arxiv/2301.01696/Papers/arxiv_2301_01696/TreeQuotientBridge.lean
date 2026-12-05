module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.REEnum
public import Papers.arxiv_2301_01696.TreeQuotientHost

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import Mathlib.Computability.Primrec.List

/-!
# Computability Bridge and Master Quotient-Host Hardness Wrapper

This module bridges Mathlib's `Primrec`/`Computable` API to CslibFrontier's `IsComputable` on
framed bit-string encodings (`encPair`, `encList`, `encOption`, `encGraph`, `encGridMinorCert`),
and packages `re_find_computable`, `parityW1Hard_paritySub_of_computableGadgetFamily`, and
`TreeQuotientHost` into a single master theorem `parityW1Hard_paritySub_of_computableQuotientCheck`
shared by Section 4.1 (`TreeCaseH`), Section 4.2 (`TreeCaseStar`), and Section 4.3
(`TreeCaseFork`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. `Primcodable` Instances for `Graph` and `GridMinorCert` -/

section PrimcodableInstances

/-- Equivalence between `Graph` and its underlying `(vertices, edges)` pair. -/
@[expose]
def graphEquiv : Graph ≃ List ℕ × List (ℕ × ℕ) where
  toFun G := (G.vertices, G.edges)
  invFun p := Graph.mk p.1 p.2
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Equivalence between `GridMinorCert` and its underlying `(pattern, (k, cell))` tuple. -/
@[expose]
def gridMinorCertEquiv : GridMinorCert ≃ Graph × (ℕ × List (ℕ × (ℕ × ℕ))) where
  toFun c := (c.pattern, (c.k, c.cell))
  invFun p := GridMinorCert.mk p.1 p.2.1 p.2.2
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- `Primcodable` instance on `Graph`, inherited via its fields `List ℕ × List (ℕ × ℕ)`. -/
instance instPrimcodableGraph : Primcodable Graph :=
  Primcodable.ofEquiv (List ℕ × List (ℕ × ℕ)) graphEquiv

/-- `Primcodable` instance on `GridMinorCert`, inherited via its fields. -/
instance instPrimcodableGridMinorCert : Primcodable GridMinorCert :=
  Primcodable.ofEquiv (Graph × (ℕ × List (ℕ × (ℕ × ℕ)))) gridMinorCertEquiv

theorem primrec_graph_vertices : Primrec Graph.vertices :=
  (Primrec.fst.comp (Primrec.of_equiv (e := graphEquiv))).of_eq fun _ => rfl

theorem primrec_graph_edges : Primrec Graph.edges :=
  (Primrec.snd.comp (Primrec.of_equiv (e := graphEquiv))).of_eq fun _ => rfl

theorem primrec_graph_mk : Primrec₂ Graph.mk :=
  (Primrec.of_equiv_symm (e := graphEquiv)).to₂.of_eq fun _ _ => rfl

theorem primrec_gridMinorCert_pattern : Primrec GridMinorCert.pattern :=
  (Primrec.fst.comp (Primrec.of_equiv (e := gridMinorCertEquiv))).of_eq fun _ => rfl

theorem primrec_gridMinorCert_k : Primrec GridMinorCert.k :=
  ((Primrec.fst.comp Primrec.snd).comp
    (Primrec.of_equiv (e := gridMinorCertEquiv))).of_eq fun _ => rfl

theorem primrec_gridMinorCert_cell : Primrec GridMinorCert.cell :=
  ((Primrec.snd.comp Primrec.snd).comp
    (Primrec.of_equiv (e := gridMinorCertEquiv))).of_eq fun _ => rfl

theorem primrec_gridMinorCert_mk {α : Type*} [Primcodable α]
    {fp : α → Graph} {fk : α → ℕ} {fc : α → List (ℕ × (ℕ × ℕ))}
    (hp : Primrec fp) (hk : Primrec fk) (hc : Primrec fc) :
    Primrec (fun a => GridMinorCert.mk (fp a) (fk a) (fc a)) :=
  ((Primrec.of_equiv_symm (e := gridMinorCertEquiv)).comp
    (hp.pair (hk.pair hc))).of_eq fun _ => rfl

end PrimcodableInstances

/-! ### 2. `Computable` → `IsComputable` on `List Bool` (`encBits`) -/

section BitsBridge

private def bitsToNat (w : List Bool) : ℕ :=
  w.foldr Nat.bit 1

private def natToBits (n : ℕ) : List Bool :=
  n.bits.dropLast

private theorem bitsToNat_pos (w : List Bool) : 0 < bitsToNat w := by
  induction w with
  | nil => decide
  | cons b l ih =>
    change 0 < Nat.bit b (bitsToNat l)
    rw [Nat.bit_val]
    cases b <;> omega

private theorem bits_bitsToNat (w : List Bool) : (bitsToNat w).bits = w ++ [true] := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    change (Nat.bit b (bitsToNat l)).bits = b :: (l ++ [true])
    rw [Nat.bits_append_bit _ _ (fun h => absurd h (bitsToNat_pos l).ne'), ih]

private theorem natToBits_bitsToNat (w : List Bool) : natToBits (bitsToNat w) = w := by
  simp [natToBits, bits_bitsToNat]

private theorem reverse_tail_reverse_eq_dropLast (w : List Bool) :
    w.reverse.tail.reverse = w.dropLast := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      have hne : (b :: t).reverse ≠ [] := by simp
      rw [List.reverse_cons, List.tail_append_of_ne_nil hne, List.reverse_append,
        List.reverse_singleton, List.singleton_append, ih,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t)]

private theorem primrec_bitsToNat : Primrec bitsToNat := by
  have hbit : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => Nat.bit p.1 p.2) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂.of_eq
      fun _ p => by cases p.1 <;> rfl
  exact (Primrec.list_foldr Primrec.id (Primrec.const 1) hbit).of_eq fun _ => rfl

private theorem primrec_natToBits : Primrec natToBits := by
  have hrev := Primrec.list_reverse.comp
    (Primrec.list_tail.comp (Primrec.list_reverse.comp Turing.PartrecToTM2.primrec_bits))
  exact hrev.of_eq fun n => reverse_tail_reverse_eq_dropLast n.bits

private theorem isComputable_bitsToNat : IsComputable bitsToNat encBits encNat := by
  have happ : ComputableInPolyTime (fun w : List Bool => w ++ [true]) encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.listAppend' ComputableInPolyTime.bitsToList
        (ComputableInPolyTime.const [true]))
  rcases isComputable_iff.mp happ.isComputable with ⟨k, State, hFin, tm, htm⟩
  refine isComputable_iff.mpr ⟨k, State, hFin, tm, fun w => ?_⟩
  simpa [encBits_apply, encNat_apply, bits_bitsToNat] using htm w

private theorem isComputable_natToBits : IsComputable natToBits encNat encBits := by
  have hdl : ComputableInPolyTime (fun w : List Bool => w.reverse.tail.reverse) encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.listReverse encBool).comp
        ((ComputableInPolyTime.tail (encA := encBool) (encL := encList encBool)).comp
          ((ComputableInPolyTime.listReverse encBool).comp ComputableInPolyTime.bitsToList)))
  rcases isComputable_iff.mp hdl.isComputable with ⟨k, State, hFin, tm, htm⟩
  refine isComputable_iff.mpr ⟨k, State, hFin, tm, fun n => ?_⟩
  simpa [encBits_apply, encNat_apply, natToBits, reverse_tail_reverse_eq_dropLast] using htm n.bits

/-- Every Mathlib-`Computable` function on `List Bool` is `IsComputable` on `encBits`. -/
theorem isComputable_of_computable_bits {f : List Bool → List Bool} (hf : Computable f) :
    IsComputable f encBits encBits := by
  have hg : Computable (fun n : ℕ => bitsToNat (f (natToBits n))) :=
    primrec_bitsToNat.to_comp.comp (hf.comp primrec_natToBits.to_comp)
  have htm : IsComputable (fun n : ℕ => bitsToNat (f (natToBits n))) encNat encNat :=
    isComputable_nat_of_computable hg
  have hcomp : IsComputable (natToBits ∘ (fun n => bitsToNat (f (natToBits n))) ∘ bitsToNat)
      encBits encBits :=
    isComputable_natToBits.comp (htm.comp isComputable_bitsToNat)
  have heq : (natToBits ∘ (fun n => bitsToNat (f (natToBits n))) ∘ bitsToNat) = f := by
    funext w; simp [natToBits_bitsToNat]
  rwa [heq] at hcomp

/-- Generic bridge: if `g : List Bool → List Bool` is `Computable` and simulates `f` on encoded
inputs (`∀ a, g (encIn a) = encOut (f a)`), then `IsComputable f encIn encOut`. -/
theorem isComputable_of_computable_sim {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {g : List Bool → List Bool}
    (hg : Computable g) (hsim : ∀ a, g (encIn a) = encOut (f a)) :
    IsComputable f encIn encOut := by
  rcases isComputable_iff.mp (isComputable_of_computable_bits hg) with ⟨k, State, hFin, tm, htm⟩
  refine isComputable_iff.mpr ⟨k, State, hFin, tm, fun a => ?_⟩
  simpa [encBits_apply, hsim a] using htm (encIn a)

end BitsBridge

/-! ### 3. `Primrec` Encoders and Decoders for Framed Bit-String Encodings -/

section FramedPrimrec

private theorem primrec_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {z : α → σ} {g : α → σ × β → σ}
    (hf : Primrec f) (hz : Primrec z) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).foldl (fun acc x => g a (acc, x)) (z a)) := by
  have hg' : Primrec₂ (fun (a : α) (p : β × σ) => g a (p.2, p.1)) :=
    (hg.comp Primrec.fst
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))).to₂
  have hrev := Primrec.list_foldr (Primrec.list_reverse.comp hf) hz hg'
  refine hrev.of_eq fun a => ?_
  rw [List.foldr_reverse]

private def splitFrameStep (acc : ℕ × List Bool × List Bool) (x : Bool) :
    ℕ × List Bool × List Bool :=
  if acc.1 = 0 then
    if x then (1, acc.2.1, acc.2.2) else (2, acc.2.1, acc.2.2)
  else if acc.1 = 1 then
    (0, x :: acc.2.1, acc.2.2)
  else
    (2, acc.2.1, x :: acc.2.2)

private def splitFrame (w : List Bool) : List Bool × List Bool :=
  let r := w.foldl splitFrameStep (0, [], [])
  (r.2.1.reverse, r.2.2.reverse)

private theorem splitFrameStep_frame_loop (a u cur : List Bool) :
    (frame a ++ u).foldl splitFrameStep (0, cur, []) =
      (2, a.reverse ++ cur, u.reverse) := by
  induction a generalizing cur with
  | nil =>
    simp only [frame_nil, List.singleton_append, List.foldl_cons, splitFrameStep, ↓reduceIte,
      Bool.false_eq_true, List.reverse_nil, List.nil_append]
    have hrest : ∀ (v acc1 acc2 : List Bool),
        v.foldl splitFrameStep (2, acc1, acc2) = (2, acc1, v.reverse ++ acc2) := by
      intro v
      induction v with
      | nil => intro _ _; simp
      | cons c cs ih =>
        intro acc1 acc2
        simp only [List.foldl_cons, splitFrameStep, OfNat.ofNat_ne_zero, ↓reduceIte,
          Nat.reduceEqDiff, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih acc1 (c :: acc2)
    simpa using hrest u cur []
  | cons b bs ih =>
    simp only [frame_cons, List.cons_append, List.foldl_cons, splitFrameStep, ↓reduceIte,
      Nat.one_ne_zero, List.reverse_cons, List.append_assoc]
    exact ih (b :: cur)

private theorem splitFrame_frame_append (a u : List Bool) :
    splitFrame (frame a ++ u) = (a, u) := by
  unfold splitFrame
  rw [splitFrameStep_frame_loop]
  simp

private theorem primrec_splitFrame : Primrec splitFrame := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : (ℕ × List Bool × List Bool) × Bool) =>
      splitFrameStep p.1 p.2) := by
    let Q := List Bool × (ℕ × List Bool × List Bool) × Bool
    have hacc : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
    have hx : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
    have hs : Primrec (fun q : Q => q.2.1.1) := Primrec.fst.comp hacc
    have h1 : Primrec (fun q : Q => q.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hacc)
    have h2 : Primrec (fun q : Q => q.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hacc)
    have hb0 : Primrec (fun q : Q =>
        if q.2.2 then (1, q.2.1.2.1, q.2.1.2.2) else (2, q.2.1.2.1, q.2.1.2.2)) :=
      Primrec.ite (Primrec.eq.comp hx (Primrec.const true))
        ((Primrec.const 1).pair (h1.pair h2)) ((Primrec.const 2).pair (h1.pair h2))
    have hb1 : Primrec (fun q : Q => (0, q.2.2 :: q.2.1.2.1, q.2.1.2.2)) :=
      (Primrec.const 0).pair ((Primrec.list_cons.comp hx h1).pair h2)
    have hb2 : Primrec (fun q : Q => (2, q.2.1.2.1, q.2.2 :: q.2.1.2.2)) :=
      (Primrec.const 2).pair (h1.pair (Primrec.list_cons.comp hx h2))
    exact (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) hb0
      (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1)) hb1 hb2)).to₂
  have hfold := primrec_list_foldl Primrec.id (Primrec.const (0, [], [])) hstep
  exact (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp hfold))).pair
    (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))

private def decListStep {α : Type*} (dec : List Bool → α)
    (acc : Bool × List Bool × List α) (x : Bool) : Bool × List Bool × List α :=
  if acc.1 then
    (false, x :: acc.2.1, acc.2.2)
  else if x then
    (true, acc.2.1, acc.2.2)
  else
    (false, [], dec acc.2.1.reverse :: acc.2.2)

private def decListBits {α : Type*} (dec : List Bool → α) (w : List Bool) : List α :=
  (w.foldl (decListStep dec) (false, [], [])).2.2.reverse

private theorem decListStep_frame_append {α : Type*} (dec : List Bool → α)
    (a u cur : List Bool) (out : List α) :
    (frame a ++ u).foldl (decListStep dec) (false, cur, out) =
      u.foldl (decListStep dec) (false, [], dec (cur.reverse ++ a) :: out) := by
  induction a generalizing cur with
  | nil =>
    simp [frame_nil, decListStep]
  | cons b bs ih =>
    simp only [frame_cons, List.cons_append, List.foldl_cons, decListStep, Bool.false_eq_true,
      ↓reduceIte]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: cur)

private theorem decListBits_encList {α : Type*} {enc : α ↪ List Bool}
    (dec : List Bool → α) (hdec : ∀ a, dec (enc a) = a) (l : List α) :
    decListBits dec (encList enc l) = l := by
  have hgen : ∀ (l : List α) (out : List α),
      (encList enc l).foldl (decListStep dec) (false, [], out) = (false, [], l.reverse ++ out) := by
    intro l
    induction l with
    | nil => intro out; simp
    | cons a as ih =>
      intro out
      rw [encList_cons, decListStep_frame_append]
      simp only [List.reverse_nil, List.nil_append, hdec a, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih (a :: out)
  simp [decListBits, hgen]

private theorem primrec_decListBits {α : Type*} [Primcodable α] {dec : List Bool → α}
    (hdec : Primrec dec) : Primrec (decListBits dec) := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : (Bool × List Bool × List α) × Bool) =>
      decListStep dec p.1 p.2) := by
    let Q := List Bool × (Bool × List Bool × List α) × Bool
    have hacc : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
    have hx : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
    have hst : Primrec (fun q : Q => q.2.1.1) := Primrec.fst.comp hacc
    have hcur : Primrec (fun q : Q => q.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hacc)
    have hout : Primrec (fun q : Q => q.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hacc)
    have hbT := (Primrec.const false).pair ((Primrec.list_cons.comp hx hcur).pair hout)
    have hbFT := (Primrec.const true).pair (hcur.pair hout)
    have hbFF := (Primrec.const false).pair
      ((Primrec.const ([] : List Bool)).pair
        (Primrec.list_cons.comp (hdec.comp (Primrec.list_reverse.comp hcur)) hout))
    exact (Primrec.ite (Primrec.eq.comp hst (Primrec.const true)) hbT
      (Primrec.ite (Primrec.eq.comp hx (Primrec.const true)) hbFT hbFF)).to₂
  have hfold := primrec_list_foldl Primrec.id (Primrec.const (false, [], ([] : List α))) hstep
  exact Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp hfold))

private def decNatBits (w : List Bool) : ℕ :=
  w.foldr Nat.bit 0

private theorem decNatBits_encNat (n : ℕ) : decNatBits (encNat n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    by_cases h : m = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; rfl
    · have h' : m = 0 → b = true := by
        intro hm
        cases b
        · exact absurd ⟨hm, rfl⟩ h
        · rfl
      rw [encNat_apply, Nat.bits_append_bit m b h']
      change Nat.bit b (decNatBits (encNat m)) = Nat.bit b m
      rw [ih]

private theorem primrec_decNatBits : Primrec decNatBits := by
  have hbit : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => Nat.bit p.1 p.2) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂.of_eq
      fun _ p => by cases p.1 <;> rfl
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hbit).of_eq fun _ => rfl

private def decPairBits {α β : Type*} (decA : List Bool → α) (decB : List Bool → β)
    (w : List Bool) : α × β :=
  let p := splitFrame w
  (decA p.1, decB p.2)

private theorem decPairBits_encPair {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (decA : List Bool → α) (decB : List Bool → β)
    (hA : ∀ a, decA (encA a) = a) (hB : ∀ b, decB (encB b) = b) (p : α × β) :
    decPairBits decA decB (encPair encA encB p) = p := by
  simp [decPairBits, encPair_apply, splitFrame_frame_append, hA, hB]

private theorem primrec_decPairBits {α β : Type*} [Primcodable α] [Primcodable β]
    {decA : List Bool → α} {decB : List Bool → β}
    (hA : Primrec decA) (hB : Primrec decB) : Primrec (decPairBits decA decB) :=
  (hA.comp (Primrec.fst.comp primrec_splitFrame)).pair
    (hB.comp (Primrec.snd.comp primrec_splitFrame))

private def decGraphBits (w : List Bool) : Graph :=
  let p := decPairBits (decListBits decNatBits)
    (decListBits (decPairBits decNatBits decNatBits)) w
  Graph.mk p.1 p.2

private theorem decGraphBits_encGraph (G : Graph) : decGraphBits (encGraph G) = G := by
  have hp : decPairBits (decListBits decNatBits)
      (decListBits (decPairBits decNatBits decNatBits)) (encGraph G) = (G.vertices, G.edges) :=
    decPairBits_encPair _ _ (decListBits_encList _ decNatBits_encNat)
      (decListBits_encList _ (decPairBits_encPair _ _ decNatBits_encNat decNatBits_encNat))
      (G.vertices, G.edges)
  unfold decGraphBits
  rw [hp]

private theorem primrec_decGraphBits : Primrec decGraphBits :=
  have hp := primrec_decPairBits (primrec_decListBits primrec_decNatBits)
    (primrec_decListBits (primrec_decPairBits primrec_decNatBits primrec_decNatBits))
  primrec_graph_mk.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp)

private theorem primrec_frame : Primrec (frame : List Bool → List Bool) := by
  have hstep : Primrec (fun p : List Bool × (Bool × List Bool) => true :: p.2.1 :: p.2.2) :=
    Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec (fun w : List Bool =>
      w.foldr (fun b acc => true :: b :: acc) ([] : List Bool)) :=
    Primrec.list_foldr Primrec.id (Primrec.const ([] : List Bool)) hstep.to₂
  have hmap : Primrec (fun w : List Bool => w.flatMap fun b => [true, b]) :=
    hfold.of_eq fun w => by
      induction w with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, ih]
  exact (Primrec.list_append.comp hmap (Primrec.const [false])).of_eq fun _ => rfl

private theorem primrec_encNat : Primrec (fun n : ℕ => encNat n) :=
  Turing.PartrecToTM2.primrec_bits.of_eq fun _ => rfl

private theorem primrec_encPair {α β : Type*} [Primcodable α] [Primcodable β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (hA : Primrec (fun a => encA a)) (hB : Primrec (fun b => encB b)) :
    Primrec (fun p : α × β => encPair encA encB p) :=
  (Primrec.list_append.comp (primrec_frame.comp (hA.comp Primrec.fst)) (hB.comp Primrec.snd)).of_eq
    fun _ => rfl

private theorem primrec_encList {α : Type*} [Primcodable α] {encA : α ↪ List Bool}
    (hA : Primrec (fun a => encA a)) : Primrec (fun l : List α => encList encA l) := by
  have hstep : Primrec₂ (fun (_ : List α) (p : α × List Bool) =>
      frame (encA p.1) ++ p.2) :=
    (Primrec.list_append.comp (primrec_frame.comp (hA.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const ([] : List Bool)) hstep).of_eq fun l => by
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [id_eq, List.foldr_cons, encList_cons]
      exact congrArg (frame (encA a) ++ ·) ih

private theorem primrec_encOption {α : Type*} [Primcodable α] {encA : α ↪ List Bool}
    (hA : Primrec (fun a => encA a)) : Primrec (fun o : Option α => encOption encA o) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const ([] : List Bool))
    (Primrec.list_cons.comp (Primrec.const true) (hA.comp Primrec.snd)).to₂).of_eq fun o => by
      cases o <;> rfl

private theorem primrec_encGraph : Primrec (fun G : Graph => encGraph G) :=
  have he := primrec_encPair (primrec_encList primrec_encNat)
    (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))
  (he.comp (primrec_graph_vertices.pair primrec_graph_edges)).of_eq fun _ => rfl

private theorem primrec_encGridMinorCert :
    Primrec (fun c : GridMinorCert => encGridMinorCert c) :=
  have he := primrec_encPair primrec_encGraph
    (primrec_encPair primrec_encNat
      (primrec_encList (primrec_encPair primrec_encNat
        (primrec_encPair primrec_encNat primrec_encNat))))
  (he.comp (primrec_gridMinorCert_pattern.pair
    (primrec_gridMinorCert_k.pair primrec_gridMinorCert_cell))).of_eq fun _ => rfl

/-- Any Mathlib-`Computable` quotient witness finder
`check : ℕ × Graph → Option (GridMinorCert × List (ℕ × ℕ))` is `IsComputable` with respect to
`encPair encUnary encGraph` and
`encOption (encPair encGridMinorCert (encList (encPair encNat encNat)))`. -/
theorem isComputable_quotientCheck_of_computable
    {check : ℕ × Graph → Option (GridMinorCert × List (ℕ × ℕ))}
    (hcomp : Computable check) :
    IsComputable check (encPair encUnary encGraph)
      (encOption (encPair encGridMinorCert (encList (encPair encNat encNat)))) := by
  let decIn : List Bool → ℕ × Graph := decPairBits List.length decGraphBits
  have hdecIn_prim : Primrec decIn :=
    primrec_decPairBits Primrec.list_length primrec_decGraphBits
  have hdecIn_eq : ∀ p : ℕ × Graph, decIn (encPair encUnary encGraph p) = p := fun p =>
    decPairBits_encPair List.length decGraphBits (fun n => by simp [encUnary_apply])
      decGraphBits_encGraph p
  let encOutFn : Option (GridMinorCert × List (ℕ × ℕ)) → List Bool :=
    fun o => encOption (encPair encGridMinorCert (encList (encPair encNat encNat))) o
  have hencOut_prim : Primrec encOutFn :=
    primrec_encOption
      (primrec_encPair primrec_encGridMinorCert
        (primrec_encList (primrec_encPair primrec_encNat primrec_encNat)))
  exact isComputable_of_computable_sim
    (hencOut_prim.to_comp.comp (hcomp.comp hdecIn_prim.to_comp))
    (fun p => by
      change encOutFn (check (decIn (encPair encUnary encGraph p))) = encOutFn (check p)
      rw [hdecIn_eq p])

end FramedPrimrec

/-! ### 4. Master Quotient-Host `⊕W[1]`-Hardness Theorem -/

section MasterQuotientHardness

/-- **Master Computable Quotient-Check `⊕W[1]`-Hardness Theorem**:
Given an RE graph class `𝒯`, a padding mode `padMode : Option Bool`, and a Mathlib-`Computable`
witness finder `check : ℕ × Graph → Option (GridMinorCert × List (ℕ × ℕ))` that succeeds for every
`k ≥ 2` on some `T ∈ 𝒯` and produces a valid `k × k` grid-minor certificate `c` (with no isolated
vertices in `c.pattern`) plus a `QuotientCoreSpec T c.pattern coreMap` whose induced fracture has
at most `2` blocks per vertex and whose quotient host rainbow-copy parity matches
`#ColEmb((Q ♯ τ, c_τ) → (G, c))` modulo `2`, `ParitySub 𝒯` is `⊕W[1]`-hard. -/
theorem parityW1Hard_paritySub_of_computableQuotientCheck
    {𝒯 : Set Graph} (hRE : IsRecursivelyEnumerable 𝒯)
    (padMode : Option Bool)
    {check : ℕ × Graph → Option (GridMinorCert × List (ℕ × ℕ))}
    (hcomp : Computable check)
    (hex : ∀ k ≥ 2, ∃ T ∈ 𝒯, (check (k, T)).isSome = true)
    (hsound : ∀ k ≥ 2, ∀ T ∈ 𝒯, ∀ c coreMap,
      check (k, T) = some (c, coreMap) →
      c.IsValid ∧ c.k = k ∧ NoIsolated c.pattern.induced ∧
      ∃ (hspec : QuotientCoreSpec T c.pattern coreMap),
        (∀ v, (coreFracture hspec).numBlocks v ≤ 2) ∧
        (∀ (x : CpHomInstance) (hx : x.IsValidSurjective) (hpat : x.pattern = c.pattern),
          let xp := applyPadMode padMode x
          Odd (Nat.card {S : (quotientHost ((T, coreMap), xp)).2.toGraph.induced.Subgraph //
              Nonempty (S.coe ≃g T.induced) ∧
              (quotientHost ((T, coreMap), xp)).2.IsRainbow S}) ↔
            Odd (colEmbCount (canonicalCol c.pattern.induced (coreFracture hspec))
              (hpat ▸ (x.toQColoured hx) :
                QColouredGraph c.pattern.induced {v // v ∈ x.host.vertices})))) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  let Gad := GridMinorCert × List (ℕ × ℕ)
  let encGad : Gad ↪ List Bool :=
    encPair encGridMinorCert (encList (encPair encNat encNat))
  let Fam := Graph × Gad
  let encFam : Fam ↪ List Bool := encPair encGraph encGad
  let decNat : PartialDecoder encNat := PartialDecoder.ofDecoder Decoder.nat
  let decCore : PartialDecoder (encList (encPair encNat encNat)) :=
    PartialDecoder.list (PartialDecoder.pair decNat decNat)
  let decFam : PartialDecoder encFam :=
    PartialDecoder.pair graphDecoder (PartialDecoder.pair gridMinorCertDecoder decCore)
  obtain ⟨fam, hfam_comp, hfam_spec⟩ :=
    re_find_computable hRE (isComputable_quotientCheck_of_computable hcomp) hex
  have hcert_poly : ComputableInPolyTime (fun w : Fam => w.2.1) encFam encGridMinorCert :=
    (ComputableInPolyTime.fst encGridMinorCert (encList (encPair encNat encNat))).comp
      (ComputableInPolyTime.snd encGraph encGad)
  have hmkHost_poly : ComputableInPolyTime
      (fun p : Fam × CpHomInstance => quotientHost ((p.1.1, p.1.2.2), p.2))
      (encPair encFam encCpHomInstance) (encPair encGraph encEdgeColHost) := by
    have hp1 := ComputableInPolyTime.fst encFam encCpHomInstance
    have hp2 := ComputableInPolyTime.snd encFam encCpHomInstance
    have hT := (ComputableInPolyTime.fst encGraph encGad).comp hp1
    have hcore := (ComputableInPolyTime.snd encGridMinorCert
      (encList (encPair encNat encNat))).comp
      ((ComputableInPolyTime.snd encGraph encGad).comp hp1)
    exact computableInPolyTime_quotientHost.comp ((hT.prod hcore).prod hp2)
  have hboundC_poly : ComputableInPolyTime
      (fun w : Fam => (canonicalEdges w.1).length) encFam encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp
        (computableInPolyTime_canonicalEdges.comp (ComputableInPolyTime.fst encGraph encGad)))
  let hspecAt : ∀ k, 2 ≤ k →
      QuotientCoreSpec (fam k).1 (fam k).2.1.pattern (fam k).2.2 := fun k hk =>
    (hsound k hk (fam k).1 (hfam_spec k hk).1 (fam k).2.1 (fam k).2.2
      (hfam_spec k hk).2).2.2.2.choose
  let τAt : ∀ k, Fracture (fam k).2.1.pattern.induced := fun k =>
    if hk : 2 ≤ k then coreFracture (hspecAt k hk)
    else ⟨fun _ => ⊥⟩
  refine parityW1Hard_paritySub_of_computableGadgetFamily decFam hfam_comp
    (fun w : Fam => w.2.1) hcert_poly
    (fun k hk => ?_) τAt (fun k hk v => ?_) padMode
    (fun p : Fam × CpHomInstance => quotientHost ((p.1.1, p.1.2.2), p.2)) hmkHost_poly
    (fun w : Fam => (canonicalEdges w.1).length) hboundC_poly
    (fun k hk _ => (hfam_spec k hk).1)
    (fun _ _ _ => le_rfl)
    (fun k hk x hx hpat => ?_)
  · have hs := hsound k hk (fam k).1 (hfam_spec k hk).1 (fam k).2.1 (fam k).2.2 (hfam_spec k hk).2
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · dsimp only [τAt]
    simp only [hk, ↓reduceDIte]
    exact (hsound k hk (fam k).1 (hfam_spec k hk).1 (fam k).2.1 (fam k).2.2
      (hfam_spec k hk).2).2.2.2.choose_spec.1 v
  · have hsp := (hsound k hk (fam k).1 (hfam_spec k hk).1 (fam k).2.1 (fam k).2.2
      (hfam_spec k hk).2).2.2.2.choose_spec
    refine ⟨quotientHost_isColorDisjoint (hspecAt k hk), le_rfl, ?_⟩
    have hτ : τAt k = coreFracture (hspecAt k hk) := by simp [τAt, hk]
    rw [hτ]
    exact hsp.2 x hx hpat

end MasterQuotientHardness

end Papers.arxiv_2301_01696
