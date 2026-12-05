module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.FullLabel
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Label Encodings and Polylogarithmic Bit-Length Bounds

This module equips `FullVertexLabel` (and every constituent pure-data label structure) with a
canonical injective binary encoding `encFullLabel : FullVertexLabel ↪ List Bool` and total
polynomial-time decoder `decFullLabel : Turing.MultiTapeTM.Decoder encFullLabel`, and proves the
explicit `O((Nat.log 2 |V| + 2) ^ 9)` bit-length upper bound (`encFullLabel_length_le`) for every
finite directed planar graph.

## Main definitions

* `Papers.arxiv_2307_07222.encFullLabel`: injective binary encoding of `FullVertexLabel`.
* `Papers.arxiv_2307_07222.decFullLabel`: total polynomial-time decoder for `encFullLabel`.
* `Papers.arxiv_2307_07222.fullDecode`: universal bitstring decoder `(L_s, L_t, L_f) ↦ Bool`.

## Main results

* `Papers.arxiv_2307_07222.fullDecode_encFullLabel`: exact round-trip agreement with `fullQuery`.
* `Papers.arxiv_2307_07222.encFullLabel_length_le`: explicit `O((log |V| + 2)^9)` bit-length
  bound for every finite directed planar graph.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Turing.MultiTapeTM

section EncodingsAndDecoders

/-- Trivial encoding for `Unit` (empty bitstring). -/
@[expose] def encUnit : Unit ↪ List Bool :=
  ⟨fun _ ↦ [], fun _ _ _ ↦ rfl⟩

/-- Total decoder for `Unit`. -/
private def decUnit : Decoder encUnit where
  decode _ := ()
  decode_enc _ := rfl
  computable := ⟨1, 0, ComputableInDegree.const ()⟩

/-- Equivalence flattening `PathId` to `Bool × PieceId × ℕ`. -/
@[expose] def equivPathId : PathId ≃ Bool × PieceId × ℕ where
  toFun
    | .sep p i => (false, p, i)
    | .bdry p i => (true, p, i)
  invFun
    | (false, p, i) => .sep p i
    | (true, p, i) => .bdry p i
  left_inv := fun x ↦ by cases x <;> rfl
  right_inv := fun ⟨b, p, i⟩ ↦ by cases b <;> rfl

/-- Binary embedding of `PathId`. -/
@[expose] def encPathId : PathId ↪ List Bool :=
  equivPathId.toEmbedding.trans (encPair encBool (encPair encBits encNat))

private def decPathId : Decoder encPathId :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.nat)).map
    equivPathId.symm equivPathId equivPathId.symm_apply_apply (fun _ ↦ by simp [encPathId])

/-- Equivalence flattening `ThorupLabel`. -/
@[expose] def equivThorup : ThorupLabel ≃ PieceId × List (PieceId × ℕ × Option ℕ × Option ℕ) where
  toFun l := (l.homeId, l.entries)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `ThorupLabel`. -/
@[expose] def encThorup : ThorupLabel ↪ List Bool :=
  equivThorup.toEmbedding.trans
    (encPair encBits (encList (encPair encBits (encPair encNat
      (encPair (encOption encNat) (encOption encNat))))))

private def decThorup : Decoder encThorup :=
  (Decoder.pair Decoder.bits (Decoder.list (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
    (Decoder.pair (Decoder.option Decoder.nat) (Decoder.option Decoder.nat)))))).map
    equivThorup.symm equivThorup equivThorup.symm_apply_apply (fun _ ↦ by simp [encThorup])

/-- Equivalence flattening `CrossingEntry`. -/
@[expose] def equivCrossing : CrossingEntry ≃ ℕ × Option ℕ × Option ℕ where
  toFun e := (e.testEnd, e.firstBefore, e.firstAfter)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `CrossingEntry`. -/
@[expose] def encCrossing : CrossingEntry ↪ List Bool :=
  equivCrossing.toEmbedding.trans (encPair encNat (encPair (encOption encNat) (encOption encNat)))

private def decCrossing : Decoder encCrossing :=
  (Decoder.pair Decoder.nat (Decoder.pair (Decoder.option Decoder.nat)
    (Decoder.option Decoder.nat))).map
    equivCrossing.symm equivCrossing equivCrossing.symm_apply_apply (fun _ ↦ by simp [encCrossing])

/-- Type alias for a nested detour interval chain in a secondary label. -/
abbrev AuxChainTy := List ((ℕ × ℕ) × Option (ℕ × ℕ))

/-- Binary embedding of `AuxChainTy`. -/
@[expose] def encAuxChain : AuxChainTy ↪ List Bool :=
  encList (encPair (encPair encNat encNat) (encOption (encPair encNat encNat)))

private def decAuxChain : Decoder encAuxChain :=
  Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat)
    (Decoder.option (Decoder.pair Decoder.nat Decoder.nat)))

/-- Equivalence flattening `SecondaryVertexLabel`. -/
@[expose] def equivSec : SecondaryVertexLabel ≃
    ℕ × AuxChainTy × AuxChainTy × Option CrossingEntry × Option CrossingEntry ×
      Option CrossingEntry × Option CrossingEntry where
  toFun l := (l.idx, l.auxFwd, l.auxRev, l.bypassLeft, l.bypassRight, l.bywayLeft, l.bywayRight)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `SecondaryVertexLabel`. -/
@[expose] def encSec : SecondaryVertexLabel ↪ List Bool :=
  equivSec.toEmbedding.trans
    (encPair encNat (encPair encAuxChain (encPair encAuxChain
      (encPair (encOption encCrossing) (encPair (encOption encCrossing)
        (encPair (encOption encCrossing) (encOption encCrossing)))))))

private def decSec : Decoder encSec :=
  (Decoder.pair Decoder.nat (Decoder.pair decAuxChain (Decoder.pair decAuxChain
    (Decoder.pair (Decoder.option decCrossing) (Decoder.pair (Decoder.option decCrossing)
      (Decoder.pair (Decoder.option decCrossing) (Decoder.option decCrossing))))))).map
    equivSec.symm equivSec equivSec.symm_apply_apply (fun _ ↦ by simp [encSec])

/-- Equivalence flattening `Cor41SEntry`. -/
@[expose] def equivCor41SEntry : Cor41SEntry ≃
    PieceId × ℕ × PathId × Option ℕ × Bool × Option ℕ where
  toFun e := (e.hsf, e.psfIdx, e.targetPid, e.firstInHsf, e.inI, e.firstAvoidS)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `Cor41SEntry`. -/
@[expose] def encCor41SEntry : Cor41SEntry ↪ List Bool :=
  equivCor41SEntry.toEmbedding.trans
    (encPair encBits (encPair encNat (encPair encPathId
      (encPair (encOption encNat) (encPair encBool (encOption encNat))))))

private def decCor41SEntry : Decoder encCor41SEntry :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.pair decPathId
    (Decoder.pair (Decoder.option Decoder.nat)
      (Decoder.pair Decoder.bool (Decoder.option Decoder.nat)))))).map
    equivCor41SEntry.symm equivCor41SEntry equivCor41SEntry.symm_apply_apply
    (fun _ ↦ by simp [encCor41SEntry])

/-- Equivalence flattening `Cor41FEntry`. -/
@[expose] def equivCor41FEntry : Cor41FEntry ≃
    PieceId × ℕ × PathId × Bool × Option ℕ × Option ℕ where
  toFun e := (e.hsf, e.psfIdx, e.targetPid, e.fOnS, e.ftPrefixEnd, e.firstFromU)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `Cor41FEntry`. -/
@[expose] def encCor41FEntry : Cor41FEntry ↪ List Bool :=
  equivCor41FEntry.toEmbedding.trans
    (encPair encBits (encPair encNat (encPair encPathId
      (encPair encBool (encPair (encOption encNat) (encOption encNat))))))

private def decCor41FEntry : Decoder encCor41FEntry :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.pair decPathId
    (Decoder.pair Decoder.bool (Decoder.pair (Decoder.option Decoder.nat)
      (Decoder.option Decoder.nat)))))).map
    equivCor41FEntry.symm equivCor41FEntry equivCor41FEntry.symm_apply_apply
    (fun _ ↦ by simp [encCor41FEntry])

/-- Equivalence flattening `Cor41SLabel`. -/
@[expose] def equivCor41SLabel : Cor41SLabel ≃
    ℕ × List PieceId × List (ℕ × PathId × Option ℕ) × List (PathId × Option ℕ) ×
      List (PieceId × PathId × Option ℕ) × List Cor41SEntry where
  toFun l := (l.vertId, l.ancPieces, l.explicit, l.firstGlobal, l.firstInPiece, l.pairEntries)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `Cor41SLabel`. -/
@[expose] def encCor41SLabel : Cor41SLabel ↪ List Bool :=
  equivCor41SLabel.toEmbedding.trans
    (encPair encNat (encPair (encList encBits)
      (encPair (encList (encPair encNat (encPair encPathId (encOption encNat))))
        (encPair (encList (encPair encPathId (encOption encNat)))
          (encPair (encList (encPair encBits (encPair encPathId (encOption encNat))))
            (encList encCor41SEntry))))))

private def decCor41SLabel : Decoder encCor41SLabel :=
  (Decoder.pair Decoder.nat (Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat
      (Decoder.pair decPathId (Decoder.option Decoder.nat))))
      (Decoder.pair (Decoder.list (Decoder.pair decPathId (Decoder.option Decoder.nat)))
        (Decoder.pair (Decoder.list (Decoder.pair Decoder.bits
          (Decoder.pair decPathId (Decoder.option Decoder.nat))))
          (Decoder.list decCor41SEntry)))))).map
    equivCor41SLabel.symm equivCor41SLabel equivCor41SLabel.symm_apply_apply
    (fun _ ↦ by simp [encCor41SLabel])

/-- Equivalence flattening `Cor41FLabel`. -/
@[expose] def equivCor41FLabel : Cor41FLabel ≃
    ℕ × List PieceId × List (ℕ × PathId × Option ℕ) × List (PathId × Option ℕ) ×
      List Cor41FEntry where
  toFun l := (l.vertId, l.ancPieces, l.explicit, l.firstGlobal, l.pairEntries)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `Cor41FLabel`. -/
@[expose] def encCor41FLabel : Cor41FLabel ↪ List Bool :=
  equivCor41FLabel.toEmbedding.trans
    (encPair encNat (encPair (encList encBits)
      (encPair (encList (encPair encNat (encPair encPathId (encOption encNat))))
        (encPair (encList (encPair encPathId (encOption encNat)))
          (encList encCor41FEntry)))))

private def decCor41FLabel : Decoder encCor41FLabel :=
  (Decoder.pair Decoder.nat (Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat
      (Decoder.pair decPathId (Decoder.option Decoder.nat))))
      (Decoder.pair (Decoder.list (Decoder.pair decPathId (Decoder.option Decoder.nat)))
        (Decoder.list decCor41FEntry))))).map
    equivCor41FLabel.symm equivCor41FLabel equivCor41FLabel.symm_apply_apply
    (fun _ ↦ by simp [encCor41FLabel])

/-- Equivalence flattening `ClaimZSEntry α`. -/
@[expose] def equivClaimZSEntry (α : Type) : ClaimZSEntry α ≃
    PieceId × Bool × ℕ × PieceId × ℕ × Option (ℕ × α) × Option ((ℕ × ℕ) × α) ×
      Option ((ℕ × ℕ) × α) where
  toFun e := (e.htf, e.childBit, e.sepIdx, e.hsf, e.psfIdx, e.directCand, e.int1, e.int2)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `ClaimZSEntry α` given an embedding `encA` of `α`. -/
@[expose] def encClaimZSEntry {α : Type} (encA : α ↪ List Bool) : ClaimZSEntry α ↪ List Bool :=
  (equivClaimZSEntry α).toEmbedding.trans
    (encPair encBits (encPair encBool (encPair encNat (encPair encBits (encPair encNat
      (encPair (encOption (encPair encNat encA))
        (encPair (encOption (encPair (encPair encNat encNat) encA))
          (encOption (encPair (encPair encNat encNat) encA)))))))))

private def decClaimZSEntry {α : Type} {encA : α ↪ List Bool} (decA : Decoder encA) :
    Decoder (encClaimZSEntry encA) :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bool (Decoder.pair Decoder.nat
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.option (Decoder.pair Decoder.nat decA))
        (Decoder.pair (Decoder.option (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) decA))
          (Decoder.option (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) decA))))))))).map
    (equivClaimZSEntry α).symm (equivClaimZSEntry α) (equivClaimZSEntry α).symm_apply_apply
    (fun _ ↦ by simp [encClaimZSEntry])

/-- Equivalence flattening `ClaimZFEntry α`. -/
@[expose] def equivClaimZFEntry (α : Type) : ClaimZFEntry α ≃ PieceId × ℕ × Option (ℕ × α) where
  toFun e := (e.hsf, e.psfIdx, e.firstZAfter)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `ClaimZFEntry α` given an embedding `encA` of `α`. -/
@[expose] def encClaimZFEntry {α : Type} (encA : α ↪ List Bool) : ClaimZFEntry α ↪ List Bool :=
  (equivClaimZFEntry α).toEmbedding.trans
    (encPair encBits (encPair encNat (encOption (encPair encNat encA))))

private def decClaimZFEntry {α : Type} {encA : α ↪ List Bool} (decA : Decoder encA) :
    Decoder (encClaimZFEntry encA) :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
    (Decoder.option (Decoder.pair Decoder.nat decA)))).map
    (equivClaimZFEntry α).symm (equivClaimZFEntry α) (equivClaimZFEntry α).symm_apply_apply
    (fun _ ↦ by simp [encClaimZFEntry])

/-- Equivalence flattening `EntrySLabel α`. -/
@[expose] def equivEntrySLabel (α : Type) : EntrySLabel α ≃
    ℕ × PieceId × List PieceId × List (PieceId × Bool × ℕ × Option (ℕ × α)) ×
      List (ℕ × PieceId × Bool × ℕ × Option (ℕ × α)) × List (ClaimZSEntry α) where
  toFun l := (l.vertId, l.homeId, l.ancPieces, l.firstAll, l.explicit, l.zEntries)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `EntrySLabel α` given an embedding `encA` of `α`. -/
@[expose] def encEntrySLabel {α : Type} (encA : α ↪ List Bool) : EntrySLabel α ↪ List Bool :=
  (equivEntrySLabel α).toEmbedding.trans
    (encPair encNat (encPair encBits (encPair (encList encBits)
      (encPair (encList (encPair encBits (encPair encBool (encPair encNat
        (encOption (encPair encNat encA))))))
        (encPair (encList (encPair encNat (encPair encBits (encPair encBool (encPair encNat
          (encOption (encPair encNat encA)))))))
          (encList (encClaimZSEntry encA)))))))

private def decEntrySLabel {α : Type} {encA : α ↪ List Bool} (decA : Decoder encA) :
    Decoder (encEntrySLabel encA) :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.bits (Decoder.pair Decoder.bool
      (Decoder.pair Decoder.nat (Decoder.option (Decoder.pair Decoder.nat decA))))))
      (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.bool (Decoder.pair Decoder.nat
          (Decoder.option (Decoder.pair Decoder.nat decA)))))))
        (Decoder.list (decClaimZSEntry decA))))))).map
    (equivEntrySLabel α).symm (equivEntrySLabel α) (equivEntrySLabel α).symm_apply_apply
    (fun _ ↦ by simp [encEntrySLabel])

/-- Equivalence flattening `EntryFLabel α`. -/
@[expose] def equivEntryFLabel (α : Type) : EntryFLabel α ≃
    ℕ × PieceId × List PieceId × ℕ × ℕ × List (ℕ × Bool × Option (ℕ × α)) ×
      List (ClaimZFEntry α) where
  toFun l := (l.vertId, l.homeId, l.ancPieces, l.sepIdx, l.posOnPath, l.explicit, l.zEntries)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `EntryFLabel α` given an embedding `encA` of `α`. -/
@[expose] def encEntryFLabel {α : Type} (encA : α ↪ List Bool) : EntryFLabel α ↪ List Bool :=
  (equivEntryFLabel α).toEmbedding.trans
    (encPair encNat (encPair encBits (encPair (encList encBits)
      (encPair encNat (encPair encNat
        (encPair (encList (encPair encNat (encPair encBool (encOption (encPair encNat encA)))))
          (encList (encClaimZFEntry encA))))))))

private def decEntryFLabel {α : Type} {encA : α ↪ List Bool} (decA : Decoder encA) :
    Decoder (encEntryFLabel encA) :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat (Decoder.pair Decoder.bool
        (Decoder.option (Decoder.pair Decoder.nat decA)))))
        (Decoder.list (decClaimZFEntry decA)))))))).map
    (equivEntryFLabel α).symm (equivEntryFLabel α) (equivEntryFLabel α).symm_apply_apply
    (fun _ ↦ by simp [encEntryFLabel])

/-- Flattened nested product type equivalent to `SingleSliceDirLabel`. -/
abbrev DirLabelFlat :=
  (ℕ × PieceId × Bool × List (ℕ × ℕ × Bool)) ×
  (List (PieceId × ThorupLabel) × List (PieceId × List (ℕ × Option ℕ))) ×
  (Cor41SLabel × Cor41FLabel × Cor41SLabel × Cor41FLabel) ×
  (List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ × SecondaryVertexLabel) ×
  (EntrySLabel SecondaryVertexLabel × EntryFLabel SecondaryVertexLabel ×
    EntrySLabel Unit × EntryFLabel Unit)

/-- Equivalence flattening `SingleSliceDirLabel` into `DirLabelFlat`. -/
@[expose] def equivDirLabel : SingleSliceDirLabel ≃ DirLabelFlat where
  toFun l :=
    ((l.vertId, l.homeId, l.homeIsLeaf, l.leafFT),
     (l.interiorThorup, l.bdryLastInPiece),
     (l.cor41FwdS, l.cor41FwdF, l.cor41RevS, l.cor41RevF),
     (l.homeBdryLens, l.homeSepLens, l.homeSepIdx, l.homeSepPos, l.homeSecLabel),
     (l.entryFwdS, l.entryFwdF, l.entryRevS, l.entryRevF))
  invFun p :=
    ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2,
     p.2.1.1, p.2.1.2,
     p.2.2.1.1, p.2.2.1.2.1, p.2.2.1.2.2.1, p.2.2.1.2.2.2,
     p.2.2.2.1.1, p.2.2.2.1.2.1, p.2.2.2.1.2.2.1, p.2.2.2.1.2.2.2.1, p.2.2.2.1.2.2.2.2,
     p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `DirLabelFlat`. -/
@[expose] def encDirFlat : DirLabelFlat ↪ List Bool :=
  encPair
    (encPair encNat (encPair encBits (encPair encBool
      (encList (encPair encNat (encPair encNat encBool))))))
    (encPair
      (encPair (encList (encPair encBits encThorup))
        (encList (encPair encBits (encList (encPair encNat (encOption encNat))))))
      (encPair
        (encPair encCor41SLabel (encPair encCor41FLabel
          (encPair encCor41SLabel encCor41FLabel)))
        (encPair
          (encPair (encList (encPair encNat encNat)) (encPair (encList (encPair encNat encNat))
            (encPair encNat (encPair encNat encSec))))
          (encPair (encEntrySLabel encSec) (encPair (encEntryFLabel encSec)
            (encPair (encEntrySLabel encUnit) (encEntryFLabel encUnit)))))))

private def decDirFlat : Decoder encDirFlat :=
  Decoder.pair
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.bool
      (Decoder.list (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.bool))))))
    (Decoder.pair
      (Decoder.pair (Decoder.list (Decoder.pair Decoder.bits decThorup))
        (Decoder.list (Decoder.pair Decoder.bits
          (Decoder.list (Decoder.pair Decoder.nat (Decoder.option Decoder.nat))))))
      (Decoder.pair
        (Decoder.pair decCor41SLabel (Decoder.pair decCor41FLabel
          (Decoder.pair decCor41SLabel decCor41FLabel)))
        (Decoder.pair
          (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
            (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
              (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat decSec))))
          (Decoder.pair (decEntrySLabel decSec) (Decoder.pair (decEntryFLabel decSec)
            (Decoder.pair (decEntrySLabel decUnit) (decEntryFLabel decUnit)))))))

/-- Binary embedding of `SingleSliceDirLabel`. -/
@[expose] def encDirLabel : SingleSliceDirLabel ↪ List Bool :=
  equivDirLabel.toEmbedding.trans encDirFlat

private def decDirLabel : Decoder encDirLabel :=
  decDirFlat.map equivDirLabel.symm equivDirLabel equivDirLabel.symm_apply_apply
    (fun _ ↦ by simp [encDirLabel])

/-- Equivalence flattening `SingleSliceLabel`. -/
@[expose] def equivSingleSlice : SingleSliceLabel ≃
    SingleSliceDirLabel × SingleSliceDirLabel × ThorupLabel where
  toFun l := (l.fwd, l.rev, l.univThorup)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `SingleSliceLabel`. -/
@[expose] def encSingleSlice : SingleSliceLabel ↪ List Bool :=
  equivSingleSlice.toEmbedding.trans (encPair encDirLabel (encPair encDirLabel encThorup))

private def decSingleSlice : Decoder encSingleSlice :=
  (Decoder.pair decDirLabel (Decoder.pair decDirLabel decThorup)).map
    equivSingleSlice.symm equivSingleSlice equivSingleSlice.symm_apply_apply
    (fun _ ↦ by simp [encSingleSlice])

/-- Equivalence flattening `SmallSliceLabel`. -/
@[expose] def equivSmallSlice : SmallSliceLabel ≃
    ℕ × List (ℕ × ℕ × Bool) × List (ℕ × Bool) where
  toFun l := (l.vertId, l.ftTable, l.noFaultTable)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `SmallSliceLabel`. -/
@[expose] def encSmallSlice : SmallSliceLabel ↪ List Bool :=
  equivSmallSlice.toEmbedding.trans
    (encPair encNat (encPair (encList (encPair encNat (encPair encNat encBool)))
      (encList (encPair encNat encBool))))

private def decSmallSlice : Decoder encSmallSlice :=
  (Decoder.pair Decoder.nat (Decoder.pair
    (Decoder.list (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.bool)))
    (Decoder.list (Decoder.pair Decoder.nat Decoder.bool)))).map
    equivSmallSlice.symm equivSmallSlice equivSmallSlice.symm_apply_apply
    (fun _ ↦ by simp [encSmallSlice])

/-- Equivalence flattening `SliceLabel`. -/
@[expose] def equivSliceLabel : SliceLabel ≃ Option SmallSliceLabel × Option SingleSliceLabel where
  toFun l := (l.small, l.large)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary embedding of `SliceLabel`. -/
@[expose] def encSliceLabel : SliceLabel ↪ List Bool :=
  equivSliceLabel.toEmbedding.trans
    (encPair (encOption encSmallSlice) (encOption encSingleSlice))

private def decSliceLabel : Decoder encSliceLabel :=
  (Decoder.pair (Decoder.option decSmallSlice) (Decoder.option decSingleSlice)).map
    equivSliceLabel.symm equivSliceLabel equivSliceLabel.symm_apply_apply
    (fun _ ↦ by simp [encSliceLabel])

/-- Equivalence flattening `FullVertexLabel`. -/
@[expose] def equivFullLabel : FullVertexLabel ≃ ℕ × ℕ × List (ℕ × SliceLabel) where
  toFun l := (l.compId, l.primarySlice, l.slices)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective binary encoding of `FullVertexLabel`. -/
@[expose] def encFullLabel : FullVertexLabel ↪ List Bool :=
  equivFullLabel.toEmbedding.trans
    (encPair encNat (encPair encNat (encList (encPair encNat encSliceLabel))))

/-- Canonical polynomial-time binary decoder inverting `encFullLabel`. -/
def decFullLabel : Decoder encFullLabel :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat
    (Decoder.list (Decoder.pair Decoder.nat decSliceLabel)))).map
    equivFullLabel.symm equivFullLabel equivFullLabel.symm_apply_apply
    (fun _ ↦ by simp [encFullLabel])

/-- Universal bitstring decoder for fault-tolerant reachability labeling in planar digraphs. -/
@[expose] def fullDecode (p : List Bool × List Bool × List Bool) : Bool :=
  fullQuery (decFullLabel.decode p.1) (decFullLabel.decode p.2.1) (decFullLabel.decode p.2.2)

/-- Exact round-trip agreement between `fullDecode` on encoded labels and `fullQuery`. -/
theorem fullDecode_encFullLabel (ls lt lf : FullVertexLabel) :
    fullDecode (encFullLabel ls, encFullLabel lt, encFullLabel lf) = fullQuery ls lt lf := by
  simp only [fullDecode, decFullLabel.decode_enc]

end EncodingsAndDecoders

section BitLengthBounds

private lemma length_encNat_le_log {n N : ℕ} (h : n ≤ N) :
    (encNat n).length ≤ Nat.log 2 N + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  refine Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_pow_succ_log_self (by decide) N))

private lemma length_encOption_le {α : Type*} {enc : α ↪ List Bool} {o : Option α} {B : ℕ}
    (h : ∀ a, o = some a → (enc a).length ≤ B) :
    (encOption enc o).length ≤ B + 1 := by
  cases o with
  | none => simp
  | some a => simp only [encOption_some, List.length_cons]; have := h a rfl; omega

private lemma length_encList_le_mul {α : Type*} {enc : α ↪ List Bool} {l : List α} {M B : ℕ}
    (hlen : l.length ≤ M) (helem : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ M * (2 * B + 1) := by
  rw [length_encList]
  calc (l.map fun a ↦ 2 * (enc a).length + 1).sum
      ≤ l.length * (2 * B + 1) := by
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have h1 := helem a (List.mem_cons_self ..)
          have h2 := ih (by simp at hlen; omega) (fun x hx ↦ helem x (List.mem_cons_of_mem _ hx))
          omega
    _ ≤ M * (2 * B + 1) := Nat.mul_le_mul_right _ hlen

private lemma length_encPair_le {α β : Type*} {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}
    {p : α × β} {B₁ B₂ : ℕ} (h₁ : (enc₁ p.1).length ≤ B₁) (h₂ : (enc₂ p.2).length ≤ B₂) :
    (encPair enc₁ enc₂ p).length ≤ 2 * B₁ + 1 + B₂ := by
  rw [length_encPair]; omega

private lemma length_encPathId_le {D : ℕ} {pid : PathId}
    (hp : pid.piece.length ≤ D + 1) (hi : pid.idx ≤ 30 * (D + 2) ^ 3) :
    (encPathId pid).length ≤ 2 * (D + 2) + (Nat.log 2 (30 * (D + 2) ^ 3) + 1) + 4 := by
  have h1 : (encBits pid.piece).length ≤ D + 1 := hp
  have h2 : (encNat pid.idx).length ≤ Nat.log 2 (30 * (D + 2) ^ 3) + 1 := length_encNat_le_log hi
  cases pid with
  | sep p i =>
    have h1' : p.length ≤ D + 1 := hp
    have h2' : (encNat i).length ≤ Nat.log 2 (30 * (D + 2) ^ 3) + 1 := h2
    simp only [encPathId, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, equivPathId,
      Equiv.coe_fn_mk, length_encPair, encBool_apply, List.length_singleton, encBits_apply]
    omega
  | bdry p i =>
    have h1' : p.length ≤ D + 1 := hp
    have h2' : (encNat i).length ≤ Nat.log 2 (30 * (D + 2) ^ 3) + 1 := h2
    simp only [encPathId, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, equivPathId,
      Equiv.coe_fn_mk, length_encPair, encBool_apply, List.length_singleton, encBits_apply]
    omega

private lemma log_poly_le (L : ℕ) (hL : 2 ≤ L) :
    Nat.log 2 (30 * (3 * L) ^ 3) + 1 ≤ 20 * L := by
  have hle : 30 * (3 * L) ^ 3 < 2 ^ (20 * L) := by
    have hpow : ∀ n : ℕ, 2 ≤ n → 810 * n ^ 3 < 2 ^ (20 * n) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 2
        · have : k = 1 := by omega
          subst this; decide
        · have hk2 : 2 ≤ k := by omega
          have hih := ih hk2
          have h1 : 810 * (k + 1) ^ 3 ≤ 8 * (810 * k ^ 3) := by
            have : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by nlinarith [sq_nonneg k]
            nlinarith
          have h2 : 8 * 2 ^ (20 * k) ≤ 2 ^ (20 * (k + 1)) := by
            rw [show 20 * (k + 1) = 20 * k + 20 by ring, pow_add]
            have h8 : 8 ≤ 2 ^ 20 := by decide
            have h := Nat.mul_le_mul_right (2 ^ (20 * k)) h8
            linarith
          omega
    have := hpow L hL
    have heq : 30 * (3 * L) ^ 3 = 810 * L ^ 3 := by ring
    omega
  have := Nat.log_lt_of_lt_pow (by positivity) hle
  omega

private lemma length_encSec_le {N : ℕ} {l : SecondaryVertexLabel} (hb : SecLabelBounded N l) :
    (encSec l).length ≤ 400 * (Nat.log 2 N + 2) ^ 2 := by
  set L := Nat.log 2 N + 2
  have hL : 2 ≤ L := by omega
  have hnat : ∀ n, n ≤ N → (encNat n).length ≤ L := fun n hn ↦
    le_trans (length_encNat_le_log hn) (by omega)
  have hpair : ∀ p : ℕ × ℕ, p.1 ≤ N → p.2 ≤ N → (encPair encNat encNat p).length ≤ 3 * L + 1 :=
    fun p h1 h2 ↦ le_trans (length_encPair_le (hnat p.1 h1) (hnat p.2 h2)) (by omega)
  have hchain : ∀ c : AuxChainTy, c.length ≤ L →
      (∀ p ∈ c, p.1.1 ≤ N ∧ p.1.2 ≤ N ∧ ∀ d, p.2 = some d → d.1 ≤ N ∧ d.2 ≤ N) →
      (encAuxChain c).length ≤ L * (24 * L + 1) := fun c hlen hmem ↦ by
    refine le_trans (length_encList_le_mul hlen (B := 12 * L) fun p hp ↦ ?_) (by nlinarith)
    obtain ⟨h1, h2, hd⟩ := hmem p hp
    have hp1 := hpair p.1 h1 h2
    have hp2 : (encOption (encPair encNat encNat) p.2).length ≤ 3 * L + 2 :=
      length_encOption_le fun d hdeq ↦ hpair d (hd d hdeq).1 (hd d hdeq).2
    exact le_trans (length_encPair_le hp1 hp2) (by omega)
  have hcross : ∀ c, c ∈ [l.bypassLeft, l.bypassRight, l.bywayLeft, l.bywayRight] →
      (encOption encCrossing c).length ≤ 6 * L + 6 := fun c hc ↦
    le_trans (length_encOption_le (B := 6 * L + 5) fun e he ↦ by
      obtain ⟨h1, h2, h3⟩ := hb.cross_mem c hc e he
      simp only [encCrossing, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, equivCrossing,
        Equiv.coe_fn_mk, length_encPair]
      have ha := hnat e.testEnd h1
      have hb' : (encOption encNat e.firstBefore).length ≤ L + 1 :=
        length_encOption_le fun x hx ↦ hnat x (h2 x hx)
      have hc' : (encOption encNat e.firstAfter).length ≤ L + 1 :=
        length_encOption_le fun x hx ↦ hnat x (h3 x hx)
      omega) (by omega)
  simp only [encSec, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, equivSec,
    Equiv.coe_fn_mk, length_encPair]
  have hi := hnat l.idx hb.idx_le
  have hf := hchain l.auxFwd (by have := hb.auxFwd_len; omega) hb.auxFwd_mem
  have hr := hchain l.auxRev (by have := hb.auxRev_len; omega) hb.auxRev_mem
  have hc1 := hcross l.bypassLeft (by simp)
  have hc2 := hcross l.bypassRight (by simp)
  have hc3 := hcross l.bywayLeft (by simp)
  have hc4 := hcross l.bywayRight (by simp)
  nlinarith

private lemma length_encThorup_le {D N : ℕ} {l : ThorupLabel}
    (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2)) (hb : ThorupLabelBounded D N l) :
    (encThorup l).length ≤ 7000 * (Nat.log 2 N + 2) ^ 3 := by
  set L := Nat.log 2 N + 2
  have hL : 2 ≤ L := by omega
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := fun n hn ↦
    le_trans (length_encNat_le_log hn) (by omega)
  have hnatD : ∀ n, n ≤ 6 * (D + 1) → (encNat n).length ≤ 20 * L := fun n hn ↦ by
    have hle : n ≤ 30 * (3 * L) ^ 3 := by
      have h3 : (3 * L) ^ 3 = 27 * L ^ 3 := by ring
      have hL3 : L ≤ L ^ 3 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L) (by decide : 1 ≤ 3)
      omega
    exact le_trans (length_encNat_le_log hle) (log_poly_le L hL)
  have hent :
      (encList (encPair encBits (encPair encNat (encPair (encOption encNat) (encOption encNat))))
        l.entries).length ≤ (6 * (3 * L) ^ 2) * (2 * (60 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.entries_len
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))) fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb.entries_mem e he
    have ha : (encBits e.1).length ≤ 3 * L := by simp only [encBits_apply]; omega
    have hb' := hnatD e.2.1 h2
    have hc : (encOption encNat e.2.2.1).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h3 x hx)
    have hd : (encOption encNat e.2.2.2).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h4 x hx)
    simp only [length_encPair]; omega
  simp only [encThorup, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, equivThorup,
    Equiv.coe_fn_mk, length_encPair, encBits_apply]
  have hhome := hb.homeId_len
  nlinarith [sq_nonneg L]

private lemma length_encNat_le_L {N : ℕ} (n : ℕ) (hn : n ≤ N) :
    (encNat n).length ≤ Nat.log 2 N + 2 :=
  le_trans (length_encNat_le_log hn) (by omega)

private lemma length_encNat_le_20L {D N : ℕ} (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2))
    (n : ℕ) (hn : n ≤ 30 * (D + 2) ^ 3) : (encNat n).length ≤ 20 * (Nat.log 2 N + 2) := by
  have hle : n ≤ 30 * (3 * (Nat.log 2 N + 2)) ^ 3 :=
    le_trans hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 3))
  exact le_trans (length_encNat_le_log hle) (log_poly_le _ (by omega))

private lemma length_encPathId_le_30L {D N : ℕ} (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2))
    (pid : PathId) (hp : pid.piece.length ≤ D + 1) (hi : pid.idx ≤ 30 * (D + 2) ^ 3) :
    (encPathId pid).length ≤ 30 * (Nat.log 2 N + 2) := by
  have h1 := length_encPathId_le hp hi
  have h2 : Nat.log 2 (30 * (D + 2) ^ 3) + 1 ≤ 20 * (Nat.log 2 N + 2) :=
    le_trans (Nat.add_le_add_right (Nat.log_mono_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 3))) 1) (log_poly_le _ (by omega))
  omega

private lemma length_encAncPieces_le {D N : ℕ} (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2))
    {l : List PieceId} (hlen : l.length ≤ 2 * (D + 1)) (hmem : ∀ p ∈ l, p.length ≤ D) :
    (encList encBits l).length ≤ 6 * (Nat.log 2 N + 2) * (6 * (Nat.log 2 N + 2) + 1) := by
  set L := Nat.log 2 N + 2
  rw [show 6 * L + 1 = 2 * (3 * L) + 1 by ring]
  exact length_encList_le_mul (enc := encBits) (l := l) (M := 6 * L) (B := 3 * L) (by omega)
    (fun p hp ↦ by simp only [encBits_apply]; have := hmem p hp; omega)

private lemma length_encCor41S_le {D N : ℕ} {l : Cor41SLabel}
    (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2)) (hb : Cor41SLabelBounded D N l) :
    (encCor41SLabel l).length ≤ 10 ^ 12 * (Nat.log 2 N + 2) ^ 9 := by
  set L := Nat.log 2 N + 2
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := length_encNat_le_L
  have hnat3 : ∀ n, n ≤ 30 * (D + 2) ^ 3 → (encNat n).length ≤ 20 * L := length_encNat_le_20L hD
  have hpid : ∀ pid : PathId, pid.piece.length ≤ D + 1 → pid.idx ≤ 30 * (D + 2) ^ 3 →
      (encPathId pid).length ≤ 30 * L := length_encPathId_le_30L hD
  have hpow : ∀ k, (D + 2) ^ k ≤ (3 * L) ^ k := fun k ↦ Nat.pow_le_pow_left hD k
  have hL1 : ∀ k, 1 ≤ L ^ k := fun k ↦ Nat.one_le_pow _ _ (by omega)
  have hLp : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab
  have hanc : (encList encBits l.ancPieces).length ≤ 6 * L * (6 * L + 1) :=
    length_encAncPieces_le hD hb.ancPieces_len hb.ancPieces_mem
  have hexp :
      (encList (encPair encNat (encPair encPathId (encOption encNat))) l.explicit).length ≤
        2500 * (3 * L) ^ 6 * (2 * (100 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hpow 6)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb.explicit_mem e he
    have := hnatN e.1 h1; have := hpid e.2.1 h2 h3
    have : (encOption encNat e.2.2).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h4 x hx)
    simp only [length_encPair]; omega
  have hfg :
      (encList (encPair encPathId (encOption encNat)) l.firstGlobal).length ≤
        200 * (3 * L) ^ 4 * (2 * (100 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.firstGlobal_len (Nat.mul_le_mul_left _ (hpow 4)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hb.firstGlobal_mem e he
    have := hpid e.1 h1 h2
    have : (encOption encNat e.2).length ≤ L + 1 := length_encOption_le fun x hx ↦ hnatN x (h3 x hx)
    simp only [length_encPair]; omega
  have hfip :
      (encList (encPair encBits (encPair encPathId (encOption encNat))) l.firstInPiece).length ≤
        400 * (3 * L) ^ 5 * (2 * (100 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.firstInPiece_len (Nat.mul_le_mul_left _ (hpow 5)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb.firstInPiece_mem e he
    have : (encBits e.1).length ≤ 3 * L := by simp only [encBits_apply]; omega
    have := hpid e.2.1 h2 h3
    have : (encOption encNat e.2.2).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h4 x hx)
    simp only [length_encPair]; omega
  have hpe : (encList encCor41SEntry l.pairEntries).length ≤
      12000 * (3 * L) ^ 8 * (2 * (130 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.pairEntries_len (Nat.mul_le_mul_left _ (hpow 8)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb.pairEntries_mem e he
    simp only [encCor41SEntry, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      equivCor41SEntry, Equiv.coe_fn_mk, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have := hnat3 e.psfIdx h2; have := hpid e.targetPid h3 h4
    have : (encOption encNat e.firstInHsf).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h5 x hx)
    have : (encOption encNat e.firstAvoidS).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h6 x hx)
    omega
  simp only [encCor41SLabel, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    equivCor41SLabel,
    Equiv.coe_fn_mk, length_encPair]
  have hv := hnatN l.vertId hb.vertId_le
  have h2_le_L9 : L ^ 2 ≤ L ^ 9 := hLp 2 9 (by decide)
  have h5_le_L9 : L ^ 5 ≤ L ^ 9 := hLp 5 9 (by decide)
  have h6_le_L9 : L ^ 6 ≤ L ^ 9 := hLp 6 9 (by decide)
  have h7_le_L9 : L ^ 7 ≤ L ^ 9 := hLp 7 9 (by decide)
  have h8_le_L9 : L ^ 8 ≤ L ^ 9 := hLp 8 9 (by decide)
  have h1_le_L9 : 1 ≤ L ^ 9 := hL1 9
  have hL_le_L9 : L ≤ L ^ 9 := by simpa using hLp 1 9 (by decide)
  have hmul : 12000 * (3 * L) ^ 8 * (2 * (130 * L) + 1) ≤ 3 * 10 ^ 10 * L ^ 9 := by
    have h1 : 2 * (130 * L) + 1 ≤ 261 * L := by omega
    calc 12000 * (3 * L) ^ 8 * (2 * (130 * L) + 1)
        ≤ 12000 * (3 * L) ^ 8 * (261 * L) := Nat.mul_le_mul_left _ h1
      _ = 20549052000 * L ^ 9 := by ring
      _ ≤ 3 * 10 ^ 10 * L ^ 9 := Nat.mul_le_mul_right _ (by decide)
  have hmul_exp : 2500 * (3 * L) ^ 6 * (2 * (100 * L) + 1) ≤ 10 ^ 9 * L ^ 9 := by
    have h1 : 2 * (100 * L) + 1 ≤ 201 * L := by omega
    calc 2500 * (3 * L) ^ 6 * (2 * (100 * L) + 1)
        ≤ 2500 * (3 * L) ^ 6 * (201 * L) := Nat.mul_le_mul_left _ h1
      _ = 366322500 * L ^ 7 := by ring
      _ ≤ 10 ^ 9 * L ^ 9 := Nat.mul_le_mul (by decide) h7_le_L9
  have hmul_fg : 200 * (3 * L) ^ 4 * (2 * (100 * L) + 1) ≤ 10 ^ 8 * L ^ 9 := by
    have h1 : 2 * (100 * L) + 1 ≤ 201 * L := by omega
    calc 200 * (3 * L) ^ 4 * (2 * (100 * L) + 1)
        ≤ 200 * (3 * L) ^ 4 * (201 * L) := Nat.mul_le_mul_left _ h1
      _ = 3256200 * L ^ 5 := by ring
      _ ≤ 10 ^ 8 * L ^ 9 := Nat.mul_le_mul (by decide) h5_le_L9
  have hmul_fip : 400 * (3 * L) ^ 5 * (2 * (100 * L) + 1) ≤ 10 ^ 8 * L ^ 9 := by
    have h1 : 2 * (100 * L) + 1 ≤ 201 * L := by omega
    calc 400 * (3 * L) ^ 5 * (2 * (100 * L) + 1)
        ≤ 400 * (3 * L) ^ 5 * (201 * L) := Nat.mul_le_mul_left _ h1
      _ = 19537200 * L ^ 6 := by ring
      _ ≤ 10 ^ 8 * L ^ 9 := Nat.mul_le_mul (by decide) h6_le_L9
  have hmul_anc : 6 * L * (6 * L + 1) ≤ 100 * L ^ 9 := by
    have h1 : 6 * L + 1 ≤ 7 * L := by omega
    calc 6 * L * (6 * L + 1) ≤ 6 * L * (7 * L) := Nat.mul_le_mul_left _ h1
      _ = 42 * L ^ 2 := by ring
      _ ≤ 100 * L ^ 9 := Nat.mul_le_mul (by decide) h2_le_L9
  omega

private lemma length_encCor41F_le {D N : ℕ} {l : Cor41FLabel}
    (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2)) (hb : Cor41FLabelBounded D N l) :
    (encCor41FLabel l).length ≤ 10 ^ 12 * (Nat.log 2 N + 2) ^ 9 := by
  set L := Nat.log 2 N + 2
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := length_encNat_le_L
  have hnat3 : ∀ n, n ≤ 30 * (D + 2) ^ 3 → (encNat n).length ≤ 20 * L := length_encNat_le_20L hD
  have hpid : ∀ pid : PathId, pid.piece.length ≤ D + 1 → pid.idx ≤ 30 * (D + 2) ^ 3 →
      (encPathId pid).length ≤ 30 * L := length_encPathId_le_30L hD
  have hpow : ∀ k, (D + 2) ^ k ≤ (3 * L) ^ k := fun k ↦ Nat.pow_le_pow_left hD k
  have hL1 : ∀ k, 1 ≤ L ^ k := fun k ↦ Nat.one_le_pow _ _ (by omega)
  have hLp : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab
  have hanc : (encList encBits l.ancPieces).length ≤ 6 * L * (6 * L + 1) :=
    length_encAncPieces_le hD hb.ancPieces_len hb.ancPieces_mem
  have hexp :
      (encList (encPair encNat (encPair encPathId (encOption encNat))) l.explicit).length ≤
        2500 * (3 * L) ^ 6 * (2 * (100 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hpow 6)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb.explicit_mem e he
    have := hnatN e.1 h1; have := hpid e.2.1 h2 h3
    have : (encOption encNat e.2.2).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h4 x hx)
    simp only [length_encPair]; omega
  have hfg :
      (encList (encPair encPathId (encOption encNat)) l.firstGlobal).length ≤
        200 * (3 * L) ^ 4 * (2 * (100 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.firstGlobal_len (Nat.mul_le_mul_left _ (hpow 4)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hb.firstGlobal_mem e he
    have := hpid e.1 h1 h2
    have : (encOption encNat e.2).length ≤ L + 1 := length_encOption_le fun x hx ↦ hnatN x (h3 x hx)
    simp only [length_encPair]; omega
  have hpe : (encList encCor41FEntry l.pairEntries).length ≤
      24000 * (3 * L) ^ 8 * (2 * (130 * L) + 1) := by
    refine length_encList_le_mul (le_trans hb.pairEntries_len (Nat.mul_le_mul_left _ (hpow 8)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb.pairEntries_mem e he
    simp only [encCor41FEntry, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      equivCor41FEntry, Equiv.coe_fn_mk, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have := hnat3 e.psfIdx h2; have := hpid e.targetPid h3 h4
    have : (encOption encNat e.ftPrefixEnd).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h5 x hx)
    have : (encOption encNat e.firstFromU).length ≤ L + 1 :=
      length_encOption_le fun x hx ↦ hnatN x (h6 x hx)
    omega
  simp only [encCor41FLabel, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    equivCor41FLabel,
    Equiv.coe_fn_mk, length_encPair]
  have hv := hnatN l.vertId hb.vertId_le
  have h2_le_L9 : L ^ 2 ≤ L ^ 9 := hLp 2 9 (by decide)
  have h5_le_L9 : L ^ 5 ≤ L ^ 9 := hLp 5 9 (by decide)
  have h7_le_L9 : L ^ 7 ≤ L ^ 9 := hLp 7 9 (by decide)
  have h1_le_L9 : 1 ≤ L ^ 9 := hL1 9
  have hL_le_L9 : L ≤ L ^ 9 := by simpa using hLp 1 9 (by decide)
  have hmul : 24000 * (3 * L) ^ 8 * (2 * (130 * L) + 1) ≤ 6 * 10 ^ 10 * L ^ 9 := by
    have h1 : 2 * (130 * L) + 1 ≤ 261 * L := by omega
    calc 24000 * (3 * L) ^ 8 * (2 * (130 * L) + 1)
        ≤ 24000 * (3 * L) ^ 8 * (261 * L) := Nat.mul_le_mul_left _ h1
      _ = 41098104000 * L ^ 9 := by ring
      _ ≤ 6 * 10 ^ 10 * L ^ 9 := Nat.mul_le_mul_right _ (by decide)
  have hmul_exp : 2500 * (3 * L) ^ 6 * (2 * (100 * L) + 1) ≤ 10 ^ 9 * L ^ 9 := by
    have h1 : 2 * (100 * L) + 1 ≤ 201 * L := by omega
    calc 2500 * (3 * L) ^ 6 * (2 * (100 * L) + 1)
        ≤ 2500 * (3 * L) ^ 6 * (201 * L) := Nat.mul_le_mul_left _ h1
      _ = 366322500 * L ^ 7 := by ring
      _ ≤ 10 ^ 9 * L ^ 9 := Nat.mul_le_mul (by decide) h7_le_L9
  have hmul_fg : 200 * (3 * L) ^ 4 * (2 * (100 * L) + 1) ≤ 10 ^ 8 * L ^ 9 := by
    have h1 : 2 * (100 * L) + 1 ≤ 201 * L := by omega
    calc 200 * (3 * L) ^ 4 * (2 * (100 * L) + 1)
        ≤ 200 * (3 * L) ^ 4 * (201 * L) := Nat.mul_le_mul_left _ h1
      _ = 3256200 * L ^ 5 := by ring
      _ ≤ 10 ^ 8 * L ^ 9 := Nat.mul_le_mul (by decide) h5_le_L9
  have hmul_anc : 6 * L * (6 * L + 1) ≤ 100 * L ^ 9 := by
    have h1 : 6 * L + 1 ≤ 7 * L := by omega
    calc 6 * L * (6 * L + 1) ≤ 6 * L * (7 * L) := Nat.mul_le_mul_left _ h1
      _ = 42 * L ^ 2 := by ring
      _ ≤ 100 * L ^ 9 := Nat.mul_le_mul (by decide) h2_le_L9
  omega

private lemma length_encEntryS_le {α : Type} {encA : α ↪ List Bool} {P : α → Prop}
    {D N : ℕ} {l : EntrySLabel α} (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2))
    (hP : ∀ x, P x → (encA x).length ≤ 400 * (Nat.log 2 N + 2) ^ 2)
    (hb : EntrySLabelBounded D N P l) :
    (encEntrySLabel encA l).length ≤ 10 ^ 12 * (Nat.log 2 N + 2) ^ 9 := by
  set L := Nat.log 2 N + 2
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := length_encNat_le_L
  have hnat3 : ∀ n, n ≤ 30 * (D + 2) ^ 3 → (encNat n).length ≤ 20 * L := length_encNat_le_20L hD
  have hnatD : ∀ n, n ≤ 6 * (D + 1) → (encNat n).length ≤ 20 * L := fun n hn ↦
    hnat3 n (by nlinarith [sq_nonneg D])
  have hpow : ∀ k, (D + 2) ^ k ≤ (3 * L) ^ k := fun k ↦ Nat.pow_le_pow_left hD k
  have hLp : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab
  have hL2 : L ≤ L ^ 2 := by simpa using hLp 1 2 (by decide)
  have hopt1 : ∀ o : Option (ℕ × α), (∀ ip, o = some ip → ip.1 ≤ N ∧ P ip.2) →
      (encOption (encPair encNat encA) o).length ≤ 410 * L ^ 2 := fun o ho ↦
    le_trans (length_encOption_le (B := 405 * L ^ 2) fun ip hip ↦ by
      obtain ⟨h1, h2⟩ := ho ip hip
      have := hnatN ip.1 h1; have := hP ip.2 h2
      simp only [length_encPair]; omega) (by nlinarith)
  have hopt2 : ∀ o : Option ((ℕ × ℕ) × α),
      (∀ x, o = some x → x.1.1 ≤ N ∧ x.1.2 ≤ N ∧ P x.2) →
      (encOption (encPair (encPair encNat encNat) encA) o).length ≤ 420 * L ^ 2 := fun o ho ↦
    le_trans (length_encOption_le (B := 415 * L ^ 2) fun x hx ↦ by
      obtain ⟨h1, h2, h3⟩ := ho x hx
      have := hnatN x.1.1 h1; have := hnatN x.1.2 h2; have := hP x.2 h3
      simp only [length_encPair]; omega) (by nlinarith)
  have hanc : (encList encBits l.ancPieces).length ≤ 6 * L * (6 * L + 1) :=
    length_encAncPieces_le hD hb.ancPieces_len hb.ancPieces_mem
  have hfa :
      (encList (encPair encBits (encPair encBool (encPair encNat
        (encOption (encPair encNat encA))))) l.firstAll).length ≤
          24 * (3 * L) ^ 2 * (2 * (500 * L ^ 2) + 1) := by
    refine length_encList_le_mul (le_trans hb.firstAll_len (Nat.mul_le_mul_left _ (hpow 2)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hb.firstAll_mem e he
    have : (encBits e.1).length ≤ 3 * L := by simp only [encBits_apply]; omega
    have := hnatD e.2.2.1 h2; have := hopt1 e.2.2.2 h3
    simp only [length_encPair, encBool_apply, List.length_singleton]; nlinarith
  have hexp :
      (encList (encPair encNat (encPair encBits (encPair encBool (encPair encNat
        (encOption (encPair encNat encA)))))) l.explicit).length ≤
          300 * (3 * L) ^ 4 * (2 * (500 * L ^ 2) + 1) := by
    refine length_encList_le_mul (le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hpow 4)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb.explicit_mem e he
    have := hnatN e.1 h1
    have : (encBits e.2.1).length ≤ 3 * L := by simp only [encBits_apply]; omega
    have := hnatD e.2.2.2.1 h3; have := hopt1 e.2.2.2.2 h4
    simp only [length_encPair, encBool_apply, List.length_singleton]; nlinarith
  have hz : (encList (encClaimZSEntry encA) l.zEntries).length ≤
      1500 * (3 * L) ^ 6 * (2 * (2200 * L ^ 2) + 1) := by
    refine length_encList_le_mul (le_trans hb.zEntries_len (Nat.mul_le_mul_left _ (hpow 6)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb.zEntries_mem e he
    simp only [encClaimZSEntry, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      equivClaimZSEntry, Equiv.coe_fn_mk, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have := hnatD e.sepIdx h2; have := hnat3 e.psfIdx h4
    have := hopt1 e.directCand h5; have := hopt2 e.int1 h6; have := hopt2 e.int2 h7
    nlinarith
  simp only [encEntrySLabel, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    equivEntrySLabel,
    Equiv.coe_fn_mk, length_encPair, encBits_apply]
  have hv := hnatN l.vertId hb.vertId_le
  have hh := hb.homeId_len
  have h1_le_L9 : 1 ≤ L ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hL_le_L9 : L ≤ L ^ 9 := by simpa using hLp 1 9 (by decide)
  have h2_le_L9 : L ^ 2 ≤ L ^ 9 := hLp 2 9 (by decide)
  have h4_le_L9 : L ^ 4 ≤ L ^ 9 := hLp 4 9 (by decide)
  have h6_le_L9 : L ^ 6 ≤ L ^ 9 := hLp 6 9 (by decide)
  have h8_le_L9 : L ^ 8 ≤ L ^ 9 := hLp 8 9 (by decide)
  have hmul_z : 1500 * (3 * L) ^ 6 * (2 * (2200 * L ^ 2) + 1) ≤ 10 ^ 10 * L ^ 9 := by
    have h1 : 2 * (2200 * L ^ 2) + 1 ≤ 4401 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    calc 1500 * (3 * L) ^ 6 * (2 * (2200 * L ^ 2) + 1)
        ≤ 1500 * (3 * L) ^ 6 * (4401 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 4812493500 * L ^ 8 := by ring
      _ ≤ 10 ^ 10 * L ^ 9 := Nat.mul_le_mul (by decide) h8_le_L9
  have hmul_e : 300 * (3 * L) ^ 4 * (2 * (500 * L ^ 2) + 1) ≤ 10 ^ 8 * L ^ 9 := by
    have h1 : 2 * (500 * L ^ 2) + 1 ≤ 1001 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    calc 300 * (3 * L) ^ 4 * (2 * (500 * L ^ 2) + 1)
        ≤ 300 * (3 * L) ^ 4 * (1001 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 24324300 * L ^ 6 := by ring
      _ ≤ 10 ^ 8 * L ^ 9 := Nat.mul_le_mul (by decide) h6_le_L9
  have hmul_f : 24 * (3 * L) ^ 2 * (2 * (500 * L ^ 2) + 1) ≤ 10 ^ 7 * L ^ 9 := by
    have h1 : 2 * (500 * L ^ 2) + 1 ≤ 1001 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    calc 24 * (3 * L) ^ 2 * (2 * (500 * L ^ 2) + 1)
        ≤ 24 * (3 * L) ^ 2 * (1001 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 216216 * L ^ 4 := by ring
      _ ≤ 10 ^ 7 * L ^ 9 := Nat.mul_le_mul (by decide) h4_le_L9
  have hmul_a : 6 * L * (6 * L + 1) ≤ 100 * L ^ 9 := by
    have h1 : 6 * L + 1 ≤ 7 * L := by omega
    calc 6 * L * (6 * L + 1) ≤ 6 * L * (7 * L) := Nat.mul_le_mul_left _ h1
      _ = 42 * L ^ 2 := by ring
      _ ≤ 100 * L ^ 9 := Nat.mul_le_mul (by decide) h2_le_L9
  omega

private lemma length_encEntryF_le {α : Type} {encA : α ↪ List Bool} {P : α → Prop}
    {D N : ℕ} {l : EntryFLabel α} (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2))
    (hP : ∀ x, P x → (encA x).length ≤ 400 * (Nat.log 2 N + 2) ^ 2)
    (hb : EntryFLabelBounded D N P l) :
    (encEntryFLabel encA l).length ≤ 10 ^ 10 * (Nat.log 2 N + 2) ^ 9 := by
  set L := Nat.log 2 N + 2
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := length_encNat_le_L
  have hnat3 : ∀ n, n ≤ 30 * (D + 2) ^ 3 → (encNat n).length ≤ 20 * L := length_encNat_le_20L hD
  have hnatD : ∀ n, n ≤ 6 * (D + 1) → (encNat n).length ≤ 20 * L := fun n hn ↦
    hnat3 n (by nlinarith [sq_nonneg D])
  have hpow : ∀ k, (D + 2) ^ k ≤ (3 * L) ^ k := fun k ↦ Nat.pow_le_pow_left hD k
  have hLp : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab
  have hL2 : L ≤ L ^ 2 := by simpa using hLp 1 2 (by decide)
  have hopt1 : ∀ o : Option (ℕ × α), (∀ ip, o = some ip → ip.1 ≤ N ∧ P ip.2) →
      (encOption (encPair encNat encA) o).length ≤ 410 * L ^ 2 := fun o ho ↦
    le_trans (length_encOption_le (B := 405 * L ^ 2) fun ip hip ↦ by
      obtain ⟨h1, h2⟩ := ho ip hip
      have := hnatN ip.1 h1; have := hP ip.2 h2
      simp only [length_encPair]; omega) (by nlinarith)
  have hanc : (encList encBits l.ancPieces).length ≤ 6 * L * (6 * L + 1) :=
    length_encAncPieces_le hD hb.ancPieces_len hb.ancPieces_mem
  have hexp :
      (encList (encPair encNat (encPair encBool (encOption (encPair encNat encA))))
        l.explicit).length ≤ 24 * (3 * L) ^ 2 * (2 * (500 * L ^ 2) + 1) := by
    refine length_encList_le_mul (le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hpow 2)))
      fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := hb.explicit_mem e he
    have := hnatN e.1 h1; have := hopt1 e.2.2 h2
    simp only [length_encPair, encBool_apply, List.length_singleton]; nlinarith
  have hz : (encList (encClaimZFEntry encA) l.zEntries).length ≤
      120 * (3 * L) ^ 4 * (2 * (500 * L ^ 2) + 1) := by
    refine length_encList_le_mul (le_trans hb.zEntries_len (Nat.mul_le_mul_left _ (hpow 4)))
      fun e he ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hb.zEntries_mem e he
    simp only [encClaimZFEntry, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      equivClaimZFEntry, Equiv.coe_fn_mk, length_encPair, encBits_apply]
    have := hnat3 e.psfIdx h2; have := hopt1 e.firstZAfter h3
    nlinarith
  simp only [encEntryFLabel, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    equivEntryFLabel,
    Equiv.coe_fn_mk, length_encPair, encBits_apply]
  have hv := hnatN l.vertId hb.vertId_le
  have hh := hb.homeId_len
  have hs := hnatD l.sepIdx hb.sepIdx_le
  have hp := hnatN l.posOnPath hb.posOnPath_le
  have h1_le_L9 : 1 ≤ L ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hL_le_L9 : L ≤ L ^ 9 := by simpa using hLp 1 9 (by decide)
  have h2_le_L9 : L ^ 2 ≤ L ^ 9 := hLp 2 9 (by decide)
  have h4_le_L9 : L ^ 4 ≤ L ^ 9 := hLp 4 9 (by decide)
  have h6_le_L9 : L ^ 6 ≤ L ^ 9 := hLp 6 9 (by decide)
  have hmul_z : 120 * (3 * L) ^ 4 * (2 * (500 * L ^ 2) + 1) ≤ 10 ^ 8 * L ^ 9 := by
    have h1 : 2 * (500 * L ^ 2) + 1 ≤ 1001 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    calc 120 * (3 * L) ^ 4 * (2 * (500 * L ^ 2) + 1)
        ≤ 120 * (3 * L) ^ 4 * (1001 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 9729720 * L ^ 6 := by ring
      _ ≤ 10 ^ 8 * L ^ 9 := Nat.mul_le_mul (by decide) h6_le_L9
  have hmul_e : 24 * (3 * L) ^ 2 * (2 * (500 * L ^ 2) + 1) ≤ 10 ^ 7 * L ^ 9 := by
    have h1 : 2 * (500 * L ^ 2) + 1 ≤ 1001 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    calc 24 * (3 * L) ^ 2 * (2 * (500 * L ^ 2) + 1)
        ≤ 24 * (3 * L) ^ 2 * (1001 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 216216 * L ^ 4 := by ring
      _ ≤ 10 ^ 7 * L ^ 9 := Nat.mul_le_mul (by decide) h4_le_L9
  have hmul_a : 6 * L * (6 * L + 1) ≤ 100 * L ^ 9 := by
    have h1 : 6 * L + 1 ≤ 7 * L := by omega
    calc 6 * L * (6 * L + 1) ≤ 6 * L * (7 * L) := Nat.mul_le_mul_left _ h1
      _ = 42 * L ^ 2 := by ring
      _ ≤ 100 * L ^ 9 := Nat.mul_le_mul (by decide) h2_le_L9
  omega

private lemma length_encDirLabel_le {D N : ℕ} {l : SingleSliceDirLabel}
    (hD : D + 2 ≤ 3 * (Nat.log 2 N + 2)) (hb : DirLabelBounded D N l) :
    (encDirLabel l).length ≤ 10 ^ 14 * (Nat.log 2 N + 2) ^ 9 := by
  set L := Nat.log 2 N + 2
  have hL : 2 ≤ L := by omega
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := fun n hn ↦
    le_trans (length_encNat_le_log hn) (by omega)
  have hnat3 : ∀ n, n ≤ 30 * (D + 2) ^ 3 → (encNat n).length ≤ 20 * L := fun n hn ↦ by
    have hle : n ≤ 30 * (3 * L) ^ 3 :=
      le_trans hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 3))
    exact le_trans (length_encNat_le_log hle) (log_poly_le L hL)
  have hnatD : ∀ n, n ≤ 6 * (D + 1) → (encNat n).length ≤ 20 * L := fun n hn ↦
    hnat3 n (by nlinarith [sq_nonneg D])
  have hpow : ∀ k, (D + 2) ^ k ≤ (3 * L) ^ k := fun k ↦ Nat.pow_le_pow_left hD k
  have hLp : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab
  have h1_le_L9 : 1 ≤ L ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hL_le_L9 : L ≤ L ^ 9 := by simpa using hLp 1 9 (by decide)
  have h2_le_L9 : L ^ 2 ≤ L ^ 9 := hLp 2 9 (by decide)
  have h4_le_L9 : L ^ 4 ≤ L ^ 9 := hLp 4 9 (by decide)
  have h5_le_L9 : L ^ 5 ≤ L ^ 9 := hLp 5 9 (by decide)
  have hleaf :
      (encList (encPair encNat (encPair encNat encBool)) l.leafFT).length ≤
        9 * (2 * (5 * L + 3) + 1) := by
    refine length_encList_le_mul hb.leafFT_len fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := hb.leafFT_mem e he
    have := hnatN e.1 h1; have := hnatN e.2.1 h2
    simp only [length_encPair, encBool_apply, List.length_singleton]; omega
  have hith :
      (encList (encPair encBits encThorup) l.interiorThorup).length ≤
        3 * L * (2 * (7010 * L ^ 3) + 1) := by
    refine length_encList_le_mul (by have := hb.interiorThorup_len; omega) fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := hb.interiorThorup_mem e he
    have : (encThorup e.2).length ≤ 7000 * L ^ 3 := length_encThorup_le hD h2
    simp only [length_encPair, encBits_apply]
    have : L ≤ L ^ 3 := by simpa using hLp 1 3 (by decide)
    omega
  have hbdry :
      (encList (encPair encBits (encList (encPair encNat (encOption encNat))))
        l.bdryLastInPiece).length ≤ 6 * L * (2 * (10 ^ 5 * L ^ 4) + 1) := by
    refine length_encList_le_mul (by have := hb.bdryLastInPiece_len; omega) fun e he ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hb.bdryLastInPiece_mem e he
    have hinner :
        (encList (encPair encNat (encOption encNat)) e.2).length ≤
          30 * (3 * L) ^ 3 * (2 * (42 * L + 2) + 1) := by
      refine length_encList_le_mul (le_trans h2 (Nat.mul_le_mul_left _ (hpow 3))) fun x hx ↦ ?_
      have := hnat3 x.1 (h3 x hx).1
      have : (encOption encNat x.2).length ≤ L + 1 :=
        length_encOption_le fun a ha ↦ hnatN a ((h3 x hx).2 a ha)
      simp only [length_encPair]; omega
    simp only [length_encPair, encBits_apply]
    have h3eq : (3 * L) ^ 3 = 27 * L ^ 3 := by ring
    have h4eq : L ^ 3 * L = L ^ 4 := by ring
    have : L ≤ L ^ 4 := by simpa using hLp 1 4 (by decide)
    have : 2 * (42 * L + 2) + 1 ≤ 87 * L := by omega
    nlinarith
  have hblen :
      (encList (encPair encNat encNat) l.homeBdryLens).length ≤
        30 * (3 * L) ^ 3 * (2 * (42 * L + 1) + 1) := by
    refine length_encList_le_mul (le_trans hb.homeBdryLens_len (Nat.mul_le_mul_left _ (hpow 3)))
      fun e he ↦ ?_
    have := hnat3 e.1 (hb.homeBdryLens_mem e he).1
    have := hnatN e.2 (hb.homeBdryLens_mem e he).2
    simp only [length_encPair]; omega
  have hslen :
      (encList (encPair encNat encNat) l.homeSepLens).length ≤
        18 * L * (2 * (42 * L + 1) + 1) := by
    refine length_encList_le_mul (by have := hb.homeSepLens_len; omega) fun e he ↦ ?_
    have := hnatD e.1 (hb.homeSepLens_mem e he).1
    have := hnatN e.2 (hb.homeSepLens_mem e he).2
    simp only [length_encPair]; omega
  have hc1 : (encCor41SLabel l.cor41FwdS).length ≤ 10 ^ 12 * L ^ 9 :=
    length_encCor41S_le hD hb.cor41FwdS_bd
  have hc2 : (encCor41FLabel l.cor41FwdF).length ≤ 10 ^ 12 * L ^ 9 :=
    length_encCor41F_le hD hb.cor41FwdF_bd
  have hc3 : (encCor41SLabel l.cor41RevS).length ≤ 10 ^ 12 * L ^ 9 :=
    length_encCor41S_le hD hb.cor41RevS_bd
  have hc4 : (encCor41FLabel l.cor41RevF).length ≤ 10 ^ 12 * L ^ 9 :=
    length_encCor41F_le hD hb.cor41RevF_bd
  have hsec : (encSec l.homeSecLabel).length ≤ 400 * L ^ 2 :=
    length_encSec_le hb.homeSecLabel_bd
  have he1 : (encEntrySLabel encSec l.entryFwdS).length ≤ 10 ^ 12 * L ^ 9 :=
    length_encEntryS_le hD (fun _ hx ↦ length_encSec_le hx) hb.entryFwdS_bd
  have he2 : (encEntryFLabel encSec l.entryFwdF).length ≤ 10 ^ 10 * L ^ 9 :=
    length_encEntryF_le hD (fun _ hx ↦ length_encSec_le hx) hb.entryFwdF_bd
  have he3 : (encEntrySLabel encUnit l.entryRevS).length ≤ 10 ^ 12 * L ^ 9 :=
    length_encEntryS_le hD (encA := encUnit) (fun _ _ ↦ Nat.zero_le _) hb.entryRevS_bd
  have he4 : (encEntryFLabel encUnit l.entryRevF).length ≤ 10 ^ 10 * L ^ 9 :=
    length_encEntryF_le hD (encA := encUnit) (fun _ _ ↦ Nat.zero_le _) hb.entryRevF_bd
  have hv := hnatN l.vertId hb.vertId_le
  have hh := hb.homeId_len
  have hsi := hnatD l.homeSepIdx hb.homeSepIdx_le
  have hsp := hnatN l.homeSepPos hb.homeSepPos_le
  simp only [encDirLabel, encDirFlat, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    equivDirLabel, Equiv.coe_fn_mk, length_encPair, encBits_apply, encBool_apply,
    List.length_singleton]
  have h_ith : 3 * L * (2 * (7010 * L ^ 3) + 1) ≤ 10 ^ 6 * L ^ 9 := by
    have h1 : 2 * (7010 * L ^ 3) + 1 ≤ 14021 * L ^ 3 := by
      have : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega); omega
    calc 3 * L * (2 * (7010 * L ^ 3) + 1)
        ≤ 3 * L * (14021 * L ^ 3) := Nat.mul_le_mul_left _ h1
      _ = 42063 * L ^ 4 := by ring
      _ ≤ 10 ^ 6 * L ^ 9 := Nat.mul_le_mul (by decide) h4_le_L9
  have h_bdry : 6 * L * (2 * (10 ^ 5 * L ^ 4) + 1) ≤ 10 ^ 7 * L ^ 9 := by
    have h1 : 2 * (10 ^ 5 * L ^ 4) + 1 ≤ 200001 * L ^ 4 := by
      have : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ (by omega); omega
    calc 6 * L * (2 * (10 ^ 5 * L ^ 4) + 1)
        ≤ 6 * L * (200001 * L ^ 4) := Nat.mul_le_mul_left _ h1
      _ = 1200006 * L ^ 5 := by ring
      _ ≤ 10 ^ 7 * L ^ 9 := Nat.mul_le_mul (by decide) h5_le_L9
  have h_blen : 30 * (3 * L) ^ 3 * (2 * (42 * L + 1) + 1) ≤ 10 ^ 6 * L ^ 9 := by
    have h1 : 2 * (42 * L + 1) + 1 ≤ 86 * L := by omega
    calc 30 * (3 * L) ^ 3 * (2 * (42 * L + 1) + 1)
        ≤ 30 * (3 * L) ^ 3 * (86 * L) := Nat.mul_le_mul_left _ h1
      _ = 69660 * L ^ 4 := by ring
      _ ≤ 10 ^ 6 * L ^ 9 := Nat.mul_le_mul (by decide) h4_le_L9
  have h_slen : 18 * L * (2 * (42 * L + 1) + 1) ≤ 10 ^ 5 * L ^ 9 := by
    have h1 : 2 * (42 * L + 1) + 1 ≤ 86 * L := by omega
    calc 18 * L * (2 * (42 * L + 1) + 1)
        ≤ 18 * L * (86 * L) := Nat.mul_le_mul_left _ h1
      _ = 1548 * L ^ 2 := by ring
      _ ≤ 10 ^ 5 * L ^ 9 := Nat.mul_le_mul (by decide) h2_le_L9
  omega

/-- **Explicit polylogarithmic bit-length bound**: for every finite directed planar graph
`G : Digraph V`, `encFullLabel (fullLabel G hpl v)` has length `≤ 10 ^ 16 * (Nat.log 2 |V| +
  2) ^ 9`. -/
theorem encFullLabel_length_le {V : Type*} [Fintype V] (G : Digraph V)
    (hpl : IsDirectedPlanar G) (v : V) :
    (encFullLabel (fullLabel G hpl v)).length ≤
      10 ^ 16 * (Nat.log 2 (Fintype.card V) + 2) ^ 9 := by
  set N := Fintype.card V
  set D := 2 * Nat.log 2 N + 4
  set L := Nat.log 2 N + 2
  have hL : 2 ≤ L := by omega
  have hD : D + 2 ≤ 3 * L := by omega
  have hb := fullLabel_bounds G hpl v
  have hnatN : ∀ n, n ≤ N → (encNat n).length ≤ L := fun n hn ↦
    le_trans (length_encNat_le_log hn) (by omega)
  have h1_le_L9 : 1 ≤ L ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hL_le_L9 : L ≤ L ^ 9 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L) (by decide : 1 ≤ 9)
  have h3_le_L9 : L ^ 3 ≤ L ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hslice_le : ∀ sl, SliceLabelBounded D N sl →
    (encSliceLabel sl).length ≤ 10 ^ 15 * L ^ 9 := by
    intro sl hsl
    have hsm : (encOption encSmallSlice sl.small).length ≤ 400 * L + 301 :=
      le_trans (length_encOption_le (B := 400 * L + 300) fun s hs ↦ by
        have hbs := hsl.small_bd s hs
        have hft :
            (encList (encPair encNat (encPair encNat encBool)) s.ftTable).length ≤
              16 * (2 * (5 * L + 3) + 1) := by
          refine length_encList_le_mul hbs.ftTable_len fun e he ↦ ?_
          have := hnatN e.1 (hbs.ftTable_mem e he).1
          have := hnatN e.2.1 (hbs.ftTable_mem e he).2
          simp only [length_encPair, encBool_apply, List.length_singleton]; omega
        have hnf :
            (encList (encPair encNat encBool) s.noFaultTable).length ≤
              4 * (2 * (2 * L + 2) + 1) := by
          refine length_encList_le_mul hbs.noFaultTable_len fun e he ↦ ?_
          have := hnatN e.1 (hbs.noFaultTable_mem e he)
          simp only [length_encPair, encBool_apply, List.length_singleton]; omega
        simp only [encSmallSlice, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          equivSmallSlice, Equiv.coe_fn_mk, length_encPair]
        have := hnatN s.vertId hbs.vertId_le; omega) (by omega)
    have hlg : (encOption encSingleSlice sl.large).length ≤ 8 * 10 ^ 14 * L ^ 9 :=
      le_trans (length_encOption_le (B := 7 * 10 ^ 14 * L ^ 9) fun s hs ↦ by
        have hbl := hsl.large_bd s hs
        have hf : (encDirLabel s.fwd).length ≤ 10 ^ 14 * L ^ 9 :=
          length_encDirLabel_le hD hbl.fwd_bd
        have hr : (encDirLabel s.rev).length ≤ 10 ^ 14 * L ^ 9 :=
          length_encDirLabel_le hD hbl.rev_bd
        have hu : (encThorup s.univThorup).length ≤ 7000 * L ^ 3 :=
          length_encThorup_le hD hbl.univThorup_bd
        simp only [encSingleSlice, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          equivSingleSlice, Equiv.coe_fn_mk, length_encPair]
        omega) (by omega)
    simp only [encSliceLabel, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      equivSliceLabel, Equiv.coe_fn_mk, length_encPair]
    omega
  have hslices : (encList (encPair encNat encSliceLabel) (fullLabel G hpl v).slices).length ≤
      3 * (2 * (2 * L + 1 + 10 ^ 15 * L ^ 9) + 1) := by
    refine length_encList_le_mul hb.slices_len fun e he ↦ ?_
    have := hnatN e.1 (hb.slices_mem e he).1
    have := hslice_le e.2 (hb.slices_mem e he).2
    simp only [length_encPair]; omega
  simp only [encFullLabel, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, equivFullLabel,
    Equiv.coe_fn_mk, length_encPair]
  have hc := hnatN _ hb.compId_le
  have hp := hnatN _ hb.primarySlice_le
  omega

end BitLengthBounds

end Papers.arxiv_2307_07222
