module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.PebbleTreeZipper
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Inner `(k + 1)`-Pebble Tree Transducer on Huet-Zipper Skeletons

This module constructs the inner `(k + 1)`-pebble tree transducer `zipInnerTransducer` used in the
inductive step of Theorem `thm:pebble-to-macro` (`main.tex:940-943`, Engelfriet & Maneth 2003) and
proves its simulation invariant on positive pebble-stack depth (`zipInner_sim_depthPos`), together
with the tree-position grafting/climbing helper lemmas.

## Main definitions

* `Papers.arxiv_2301_09234.ZipInnerQ`: control states of the inner `(k + 1)`-pebble tree
  transducer operating on Huet-zipper skeletons.
* `Papers.arxiv_2301_09234.zipInnerTransducer`: the `(k + 1)`-pebble tree transducer simulating a
  `(k + 2)`-pebble tree transducer on its depth-`0` Huet-zipper skeleton.

## Main results

* `Papers.arxiv_2301_09234.zipInner_sim_depthPos`: strong-inductive simulation of derivations
  with bottom pebble fixed at `u` (`stk ++ [u]`).
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Inner `(k + 1)`-pebble tree transducer -/

/-- Control states of the inner `(k + 1)`-pebble tree transducer executing on a Huet-zipper
skeleton over `zipAlphabet Γ Δ Q`. -/
inductive ZipInnerQ (Δ : RankedAlphabet.{0}) (Q : Type) : Type
  | main
  | goChild (b : Δ.Sym) (c : Fin (Δ.rank b))
  | sim (q : Q)
  | toCopy (q : Q)
  | toZip (q : Q)
  | climb (qRet : Q)
  deriving DecidableEq

/-- `Fintype` instance for `ZipInnerQ Δ Q`. -/
@[instance_reducible]
noncomputable def zipInnerQFintype (Δ : RankedAlphabet.{0}) (Q : Type) [Fintype Q] :
    Fintype (ZipInnerQ Δ Q) :=
  Fintype.ofEquiv (Fin 1 ⊕ ((b : Δ.Sym) × Fin (Δ.rank b)) ⊕ Q ⊕ Q ⊕ Q ⊕ Q)
    { toFun
        | .inl _ => .main
        | .inr (.inl ⟨b, c⟩) => .goChild b c
        | .inr (.inr (.inl q)) => .sim q
        | .inr (.inr (.inr (.inl q))) => .toCopy q
        | .inr (.inr (.inr (.inr (.inl q)))) => .toZip q
        | .inr (.inr (.inr (.inr (.inr q)))) => .climb q
      invFun
        | .main => .inl 0
        | .goChild b c => .inr (.inl ⟨b, c⟩)
        | .sim q => .inr (.inr (.inl q))
        | .toCopy q => .inr (.inr (.inr (.inl q)))
        | .toZip q => .inr (.inr (.inr (.inr (.inl q))))
        | .climb q => .inr (.inr (.inr (.inr (.inr q))))
      left_inv := fun x => by
        rcases x with x | ⟨_, _⟩ | _ | _ | _ | _
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Whether a position's parent in a Huet-zipper skeleton is child `1` of a `.subcall` node
(identifying the frozen bottom pebble `u`). -/
@[expose] def zipIsAtU {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (pInfo : ParentInfo (zipAlphabet Γ Δ Q)) : Bool :=
  match pInfo with
  | some ⟨.subcall _ _, j⟩ => decide (j.1 = 1)
  | _ => false

/-- Original `ParentInfo Γ` decoded from the Huet-zipper parent info at a `.copyNode`. -/
@[expose] def zipParentOrig {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (pInfo : ParentInfo (zipAlphabet Γ Δ Q)) : ParentInfo Γ :=
  match pInfo with
  | some ⟨.subcall _ pi, _⟩ => pi
  | some ⟨.copyNode s', j⟩ => some ⟨s', j⟩
  | some ⟨.zipStep s' _ _, j⟩ => some ⟨s', j⟩
  | _ => none

/-- Inner `(k + 1)`-pebble tree transducer simulating `P : PebbleTreeTransducer Γ Δ (k + 2)` on
its depth-`0` Huet-zipper skeleton over `zipAlphabet Γ Δ P.Q`. -/
@[expose]
noncomputable def zipInnerTransducer {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q)) :
    PebbleTreeTransducer (zipAlphabet Γ Δ P.Q) Δ (k + 1) where
  Q := ZipInnerQ Δ P.Q
  fintype := zipInnerQFintype Δ P.Q
  q₀ := .main
  delta d st sym pInfo mask :=
    match st with
    | .main =>
      match sym with
      | .outNode b => .output b (fun c => .goChild b c)
      | .subcall qCallee _ => .down (.sim qCallee) ⟨1, by rw [zipAlphabet_rank_subcall]; omega⟩
      | _ => .stay .main
    | .goChild b c =>
      match sym with
      | .outNode b' => if h : b' = b then .down .main (h ▸ c) else .stay .main
      | _ => .stay .main
    | .toCopy q =>
      match sym with
      | .subcall _ _ => .down (.sim q) ⟨1, by rw [zipAlphabet_rank_subcall]; omega⟩
      | _ => .stay (.toCopy q)
    | .toZip q =>
      match sym with
      | .subcall _ _ => .down (.sim q) ⟨0, by rw [zipAlphabet_rank_subcall]; omega⟩
      | _ => .stay (.toZip q)
    | .climb qRet =>
      match sym with
      | .subcall _ _ =>
        .down .main ⟨2 + (eQ qRet).1, by
          rw [zipAlphabet_rank_subcall]; have := (eQ qRet).2; omega⟩
      | _ => .up (.climb qRet)
    | .sim q =>
      match sym with
      | .copyNode s =>
        let maskP : Fin (k + 2) → Bool := Fin.cons (zipIsAtU pInfo) mask
        match P.delta ⟨d.1 + 1, by omega⟩ q s (zipParentOrig pInfo) maskP with
        | .stay q' => .stay (.sim q')
        | .output b next => .output b (fun c => .sim (next c))
        | .drop q' => .drop (.sim q')
        | .lift q' => if d.1 = 0 then .stay (.climb q') else .lift (.sim q')
        | .down q' j => .down (.sim q') j
        | .up q' =>
          match pInfo with
          | some ⟨.subcall _ _, _⟩ => .up (.toZip q')
          | _ => .up (.sim q')
      | .zipStep s idx pi =>
        let maskP : Fin (k + 2) → Bool := Fin.cons false mask
        match P.delta ⟨d.1 + 1, by omega⟩ q s pi maskP with
        | .stay q' => .stay (.sim q')
        | .output b next => .output b (fun c => .sim (next c))
        | .drop q' => .drop (.sim q')
        | .lift q' => if d.1 = 0 then .stay (.climb q') else .lift (.sim q')
        | .down q' j =>
          if j = idx then
            match pInfo with
            | some ⟨.subcall _ _, _⟩ => .up (.toCopy q')
            | _ => .up (.sim q')
          else .down (.sim q') j
        | .up q' => .down (.sim q') idx
      | _ => .stay (.sim q)

theorem zipInnerTransducer_q₀ {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q)) :
    (zipInnerTransducer P eQ).q₀ = .main := rfl

theorem zipInnerTransducer_delta_main_outNode {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (d : Fin (k + 1)) (b : Δ.Sym) (pInfo : ParentInfo (zipAlphabet Γ Δ P.Q))
    (mask : Fin (k + 1) → Bool) :
    (zipInnerTransducer P eQ).delta d .main (.outNode b) pInfo mask =
      .output b (fun c => .goChild b c) := rfl

theorem zipInnerTransducer_delta_main_subcall {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (d : Fin (k + 1)) (qC : P.Q) (uPi : ParentInfo Γ) (pInfo : ParentInfo (zipAlphabet Γ Δ P.Q))
    (mask : Fin (k + 1) → Bool) :
    (zipInnerTransducer P eQ).delta d .main (.subcall qC uPi) pInfo mask =
      .down (.sim qC) ⟨1, by rw [zipAlphabet_rank_subcall]; omega⟩ := rfl

theorem zipInnerTransducer_delta_goChild_outNode {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (d : Fin (k + 1)) (b : Δ.Sym) (c : Fin (Δ.rank b))
    (pInfo : ParentInfo (zipAlphabet Γ Δ P.Q)) (mask : Fin (k + 1) → Bool) :
    (zipInnerTransducer P eQ).delta d (.goChild b c) (.outNode b) pInfo mask =
      .down .main c := by
  simp [zipInnerTransducer]

theorem zipInnerTransducer_delta_climb_subcall {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (d : Fin (k + 1)) (qRet qC : P.Q) (uPi : ParentInfo Γ)
    (pInfo : ParentInfo (zipAlphabet Γ Δ P.Q)) (mask : Fin (k + 1) → Bool) :
    (zipInnerTransducer P eQ).delta d (.climb qRet) (.subcall qC uPi) pInfo mask =
      .down .main ⟨2 + (eQ qRet).1, by
        rw [zipAlphabet_rank_subcall]; have := (eQ qRet).2; omega⟩ := rfl

/-! ## Tree-position grafting, casting, and depth helpers -/

/-- Child index into a `.subcall` node of `zipAlphabet Γ Δ Q`, exposing the `2 + card Q` bound. -/
abbrev zipSubChildIdx {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (qC : Q) (uPi : ParentInfo Γ) (j : Fin (2 + Fintype.card Q)) :
    Fin ((zipAlphabet Γ Δ Q).rank (.subcall qC uPi)) := j

/-- Position encoding inside a `.subcall` node `subPos` whose children `0` and `1` store
`zipAbove u (.node .zipRoot Fin.elim0) none` and `copyTree u.subtreeAt`. -/
@[expose] noncomputable def zipEncPos {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} {T : RankedTree (zipAlphabet Γ Δ Q)} (subPos : TreePos T)
    (u : TreePos t) {qC : Q}
    {chSub : Fin (2 + Fintype.card Q) → RankedTree (zipAlphabet Γ Δ Q)}
    (hsub : subPos.subtreeAt = .node (.subcall qC u.parentInfo) chSub)
    (hch0 : chSub (zipSubChildIdx (Δ := Δ) qC u.parentInfo ⟨0, by omega⟩) =
      zipAbove u (.node .zipRoot Fin.elim0) none)
    (hch1 : chSub (zipSubChildIdx (Δ := Δ) qC u.parentInfo ⟨1, by omega⟩) = copyTree u.subtreeAt)
    (w : TreePos t) : TreePos T :=
  match zipEnc (Δ := Δ) (Q := Q) u w (.node .zipRoot Fin.elim0) none with
  | .inl p => subPos.graft (hsub.symm ▸
      @TreePos.child (zipAlphabet Γ Δ Q) (.subcall qC u.parentInfo) chSub
        (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p))
  | .inr p => subPos.graft (hsub.symm ▸
      @TreePos.child (zipAlphabet Γ Δ Q) (.subcall qC u.parentInfo) chSub
        (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p))

theorem zipEncPos_self {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} {T : RankedTree (zipAlphabet Γ Δ Q)} (subPos : TreePos T)
    (u : TreePos t) {qC : Q}
    {chSub : Fin (2 + Fintype.card Q) → RankedTree (zipAlphabet Γ Δ Q)}
    (hsub : subPos.subtreeAt = .node (.subcall qC u.parentInfo) chSub)
    (hch0 : chSub (zipSubChildIdx (Δ := Δ) qC u.parentInfo ⟨0, by omega⟩) =
      zipAbove u (.node .zipRoot Fin.elim0) none)
    (hch1 : chSub (zipSubChildIdx (Δ := Δ) qC u.parentInfo ⟨1, by omega⟩) = copyTree u.subtreeAt) :
    zipEncPos subPos u hsub hch0 hch1 u = subPos.graft (hsub.symm ▸
      @TreePos.child (zipAlphabet Γ Δ Q) (.subcall qC u.parentInfo) chSub
        (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩)
        (hch1.symm ▸ (TreePos.root (t := copyTree u.subtreeAt)))) := by
  dsimp only [zipEncPos]; rw [zipEnc_self]

private def TreePos.depth {Γ : RankedAlphabet.{0}} : {t : RankedTree Γ} → TreePos t → ℕ
  | _, .root => 0
  | _, .child _ p => p.depth + 1

private theorem TreePos.depth_moveDown {Γ : RankedAlphabet.{0}} {t : RankedTree Γ}
    (q : TreePos t) (j : Fin (Γ.rank q.symAt)) :
    (q.moveDown j).depth = q.depth + 1 := by
  induction q with
  | @root t => cases t with | node _ _ => rfl
  | child i q ih =>
    simp only [TreePos.depth]
    exact congrArg Nat.succ (ih j)

private theorem TreePos.depth_moveUp {Γ : RankedAlphabet.{0}} {t : RankedTree Γ}
    {p q : TreePos t} (h : p.moveUp = some q) : q.depth + 1 = p.depth := by
  rcases TreePos.exists_moveDown_of_moveUp h with ⟨j, rfl, _⟩
  exact (q.depth_moveDown j).symm

private theorem TreePos.eq_root_of_depth_zero {Γ : RankedAlphabet.{0}} {t : RankedTree Γ}
    {r : TreePos t} (hr : r.depth = 0) : r = .root := by
  cases r with
  | root => rfl
  | child _ _ => simp [TreePos.depth] at hr

/-- Symbol at a grafted position after transporting across `p.subtreeAt = u`. -/
theorem graft_cast_symAt {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) :
    (p.graft (h.symm ▸ q)).symAt = q.symAt := by
  rw [TreePos.graft_symAt]; cases h; rfl

/-- Subtree at a grafted position after transporting across `p.subtreeAt = u`. -/
theorem graft_cast_subtreeAt {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) :
    (p.graft (h.symm ▸ q)).subtreeAt = q.subtreeAt := by
  rw [TreePos.graft_subtreeAt]; cases h; rfl

/-- Parent info at a grafted non-root position. -/
theorem graft_cast_parentInfo_of_some {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) {pi : (s : Γ.Sym) × Fin (Γ.rank s)}
    (hq : q.parentInfo = some pi) : (p.graft (h.symm ▸ q)).parentInfo = some pi := by
  apply p.graft_parentInfo_of_some
  cases h; exact hq

/-- Moving up from a grafted non-root position commutes with `graft`. -/
theorem graft_cast_moveUp_of_some {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) {q q' : TreePos u} (hq : q.moveUp = some q') :
    (p.graft (h.symm ▸ q)).moveUp = some (p.graft (h.symm ▸ q')) := by
  cases h
  exact p.graft_moveUp_of_some hq

/-- Moving down from a grafted position commutes with `graft`. -/
theorem graft_cast_moveDown {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) (j : Fin (Γ.rank q.symAt))
    (hsym : (p.graft (h.symm ▸ q)).symAt = q.symAt) :
    (p.graft (h.symm ▸ q)).moveDown (j.cast (by rw [hsym])) = p.graft (h.symm ▸ q.moveDown j) := by
  induction p with
  | @root t => cases h; rfl
  | child k p ih => exact congrArg (TreePos.child k) (ih h hsym)

/-- Moving down from `p` when `p.subtreeAt = .node s ch` equals grafting `.child i .root`. -/
theorem moveDown_of_subtreeAt_eq {Γ : RankedAlphabet.{0}} {t : RankedTree Γ}
    (p : TreePos t) {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ}
    (hsub : p.subtreeAt = .node s ch) (i : Fin (Γ.rank s)) (hsym : p.symAt = s) :
    p.moveDown (i.cast (by rw [hsym])) = p.graft (hsub.symm ▸ TreePos.child i .root) := by
  induction p with
  | @root t => cases hsub; rfl
  | child j p ih => exact congrArg (TreePos.child j) (ih hsub hsym)

/-- Transporting a `TreePos` across a tree equality preserves `symAt`. -/
theorem cast_treePos_symAt {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (a : TreePos t₁) : (h ▸ a : TreePos t₂).symAt = a.symAt := by
  cases h; rfl

/-- Transporting a `TreePos` across a tree equality preserves `parentInfo`. -/
theorem cast_treePos_parentInfo {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (a : TreePos t₁) : (h ▸ a : TreePos t₂).parentInfo = a.parentInfo := by
  cases h; rfl

/-- Transporting a `TreePos` across a tree equality preserves `moveUp`. -/
theorem cast_treePos_moveUp {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) {a b : TreePos t₁} (hup : a.moveUp = some b) :
    (h ▸ a : TreePos t₂).moveUp = some (h ▸ b) := by
  cases h; exact hup

/-- Transporting a `TreePos` across a tree equality preserves `moveDown`. -/
theorem cast_treePos_moveDown {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (a : TreePos t₁) (j : Fin (Γ.rank a.symAt))
    (hsym : (h ▸ a : TreePos t₂).symAt = a.symAt) :
    (h ▸ a : TreePos t₂).moveDown (j.cast (by rw [hsym])) = (h ▸ a.moveDown j : TreePos t₂) := by
  cases h; rfl

/-- Transporting `.root` across a tree equality yields `.root`. -/
theorem cast_treePos_root {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ} (h : t₁ = t₂) :
    (h ▸ (TreePos.root (t := t₁)) : TreePos t₂) = .root := by
  cases h; rfl

/-- Injectivity of `TreePos` transport across a tree equality. -/
theorem cast_treePos_eq {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ} (h : t₁ = t₂)
    {a b : TreePos t₁} (heq : (h ▸ a : TreePos t₂) = (h ▸ b)) : a = b := by
  cases h; exact heq

/-- Extracting `p.symAt = s` from `p.subtreeAt = .node s ch`. -/
theorem symAt_of_subtreeAt_eq {Γ : RankedAlphabet.{0}} {t : RankedTree Γ} (p : TreePos t)
    {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ} (h : p.subtreeAt = .node s ch) :
    p.symAt = s := by
  rcases p.subtreeAt_eq_node with ⟨_, h'⟩
  rw [h] at h'; cases h'; rfl

/-- Moving down from equal tree positions with equal child indices yields equal positions. -/
theorem moveDown_congr {Γ : RankedAlphabet.{0}} {t : RankedTree Γ} {a b : TreePos t}
    (hab : a = b) (i : Fin (Γ.rank a.symAt)) (j : Fin (Γ.rank b.symAt)) (hij : i.1 = j.1) :
    a.moveDown i = b.moveDown j := by
  subst hab; congr 1; exact Fin.ext hij

/-! ## Climbing out of a `.subcall` child back to the continuation -/

/-- Climbing up from any position strictly inside child `0` or child `1` of a `.subcall` node
`subPos` reaches `subPos` and descends into continuation child `2 + eQ qRet` in state `.main`. -/
private theorem zipInner_climb {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    {T : RankedTree (zipAlphabet Γ Δ P.Q)} (subPos : TreePos T)
    {qC : P.Q} {uPi : ParentInfo Γ}
    {chSub : Fin (2 + Fintype.card P.Q) → RankedTree (zipAlphabet Γ Δ P.Q)}
    (hsub : subPos.subtreeAt = .node (.subcall qC uPi) chSub)
    (hno : ∀ {pos : TreePos T},
      (∃ (c : Fin 2) (r : TreePos (chSub (zipSubChildIdx qC uPi ⟨c.1, by omega⟩))),
        pos = subPos.graft (hsub.symm ▸
          @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
            (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r)) →
      ∀ q pi, pos.symAt ≠ .subcall q pi)
    {qRet : P.Q} {out : RankedTree Δ} {m : ℕ}
    (hcont : (zipInnerTransducer P eQ).Deriv T []
      (subPos.graft (hsub.symm ▸
        @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
          (zipSubChildIdx qC uPi ⟨2 + (eQ qRet).1, by have := (eQ qRet).2; omega⟩) .root))
      .main out m)
    (c : Fin 2) (r : TreePos (chSub (zipSubChildIdx qC uPi ⟨c.1, by omega⟩))) :
    ∃ m', (zipInnerTransducer P eQ).Deriv T []
      (subPos.graft (hsub.symm ▸
        @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
          (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r))
      (.climb qRet) out m' := by
  let PI := zipInnerTransducer P eQ
  have hsymSub : subPos.symAt = .subcall qC uPi := symAt_of_subtreeAt_eq subPos hsub
  have hAtSub : PI.Deriv T [] subPos (.climb qRet) out (m + 1) := by
    let idx0 : Fin ((zipAlphabet Γ Δ P.Q).rank (.subcall qC uPi)) :=
      zipSubChildIdx qC uPi ⟨2 + (eQ qRet).1, by have := (eQ qRet).2; omega⟩
    let idxRet : Fin ((zipAlphabet Γ Δ P.Q).rank subPos.symAt) := idx0.cast (by rw [hsymSub])
    have hact : PI.delta ⟨0, Nat.zero_lt_succ _⟩ (.climb qRet) subPos.symAt subPos.parentInfo
        (treeCoincMask (k + 1) [] subPos) = .down .main idxRet := by
      dsimp only [PI, zipInnerTransducer, idxRet, idx0, zipSubChildIdx]
      generalize hs : subPos.symAt = s0 at hsymSub ⊢
      subst hsymSub; rfl
    have hmd : subPos.moveDown idxRet =
        subPos.graft (hsub.symm ▸
          @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub idx0 .root) :=
      moveDown_of_subtreeAt_eq subPos hsub idx0 hsymSub
    exact .down (Nat.zero_lt_succ _) idxRet hact (hmd ▸ hcont)
  suffices ∀ d (r : TreePos (chSub (zipSubChildIdx qC uPi ⟨c.1, by omega⟩))), r.depth = d →
      ∃ m', PI.Deriv T []
        (subPos.graft (hsub.symm ▸
          @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
            (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r))
        (.climb qRet) out m' from
    this r.depth r rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hrr : r = .root := TreePos.eq_root_of_depth_zero hr
    subst hrr
    let pos := subPos.graft (hsub.symm ▸
      @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
        (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) .root)
    have hup : pos.moveUp = some subPos := by
      have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
          (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) .root).moveUp = some TreePos.root := rfl
      have h2 := graft_cast_moveUp_of_some subPos hsub h1
      rwa [cast_treePos_root, TreePos.graft_root] at h2
    have hact : PI.delta ⟨0, Nat.zero_lt_succ _⟩ (.climb qRet) pos.symAt pos.parentInfo
        (treeCoincMask (k + 1) [] pos) = .up (.climb qRet) := by
      have hns := hno ⟨c, .root, rfl⟩
      dsimp only [PI, zipInnerTransducer]
      cases hs : pos.symAt with
      | subcall q pi => exact absurd hs (hns q pi)
      | outNode _ => rfl
      | copyNode _ => rfl
      | zipRoot => rfl
      | zipStep _ _ _ => rfl
    exact ⟨m + 2, .up (Nat.zero_lt_succ _) hact hup hAtSub⟩
  | succ d ih =>
    intro r hr
    cases hrup : r.moveUp with
    | none =>
      have := TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff r).1 hrup)
      subst this; simp [TreePos.depth] at hr
    | some r' =>
      have hdr' : r'.depth = d := by have := TreePos.depth_moveUp hrup; omega
      rcases ih r' hdr' with ⟨m', hm'⟩
      let pos := subPos.graft (hsub.symm ▸
        @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
          (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r)
      have hup : pos.moveUp =
          some (subPos.graft (hsub.symm ▸
            @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
              (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r')) := by
        have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
            (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r).moveUp =
            some (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC uPi) chSub
              (zipSubChildIdx qC uPi ⟨c.1, by omega⟩) r') := by
          simp only [TreePos.moveUp_child]; rw [hrup]
        exact graft_cast_moveUp_of_some subPos hsub h1
      have hact : PI.delta ⟨0, Nat.zero_lt_succ _⟩ (.climb qRet) pos.symAt pos.parentInfo
          (treeCoincMask (k + 1) [] pos) = .up (.climb qRet) := by
        have hns := hno ⟨c, r, rfl⟩
        dsimp only [PI, zipInnerTransducer]
        cases hs : pos.symAt with
        | subcall q pi => exact absurd hs (hns q pi)
        | outNode _ => rfl
        | copyNode _ => rfl
        | zipRoot => rfl
        | zipStep _ _ _ => rfl
      exact ⟨m' + 1, .up (Nat.zero_lt_succ _) hact hup hm'⟩

/-! ## Positive-depth simulation of `(k + 2)`-pebble derivations -/

/-- Uniform transition-action simulation helper for `zipInnerTransducer` in `.sim q` state on
non-movement actions (`stay`, `output`, `drop`, `lift`). -/
private theorem zipInner_delta_nonmove {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    {t : RankedTree Γ} {T : RankedTree (zipAlphabet Γ Δ P.Q)}
    {u v : TreePos t} {stk : List (TreePos t)} (hlt : stk.length < k + 1)
    {enc : TreePos t → TreePos T}
    (hmaskP : treeCoincMask (k + 2) (stk ++ [u]) v =
      Fin.cons (decide (u = v)) (treeCoincMask (k + 1) (stk.map enc) (enc v)))
    (hsim : match zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
      | .inr _ =>
        (enc v).symAt = .copyNode v.symAt ∧
        zipIsAtU (enc v).parentInfo = decide (u = v) ∧
        zipParentOrig (enc v).parentInfo = v.parentInfo
      | .inl p =>
        match p.symAt with
        | .copyNode s =>
          (enc v).symAt = .copyNode s ∧ s = v.symAt ∧
          zipIsAtU (enc v).parentInfo = decide (u = v) ∧
          zipParentOrig (enc v).parentInfo = v.parentInfo
        | .zipStep s idx pi =>
          (enc v).symAt = .zipStep s idx pi ∧ s = v.symAt ∧ pi = v.parentInfo ∧
          decide (u = v) = false
        | _ => False)
    (q : P.Q) :
    (∀ q', P.delta ⟨(stk ++ [u]).length, by simp; omega⟩ q v.symAt v.parentInfo
        (treeCoincMask (k + 2) (stk ++ [u]) v) = .stay q' →
      (zipInnerTransducer P eQ).delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
        (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .stay (.sim q')) ∧
    (∀ b next, P.delta ⟨(stk ++ [u]).length, by simp; omega⟩ q v.symAt v.parentInfo
        (treeCoincMask (k + 2) (stk ++ [u]) v) = .output b next →
      (zipInnerTransducer P eQ).delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
        (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) =
        .output b (fun c => .sim (next c))) ∧
    (∀ q', P.delta ⟨(stk ++ [u]).length, by simp; omega⟩ q v.symAt v.parentInfo
        (treeCoincMask (k + 2) (stk ++ [u]) v) = .drop q' →
      (zipInnerTransducer P eQ).delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
        (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .drop (.sim q')) ∧
    (∀ q', P.delta ⟨(stk ++ [u]).length, by simp; omega⟩ q v.symAt v.parentInfo
        (treeCoincMask (k + 2) (stk ++ [u]) v) = .lift q' →
      (zipInnerTransducer P eQ).delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
        (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) =
        if stk.length = 0 then .stay (.climb q') else .lift (.sim q')) := by
  have hfin : (⟨(stk.map enc).length + 1, by simp; omega⟩ : Fin (k + 2)) =
      ⟨(stk ++ [u]).length, by simp; omega⟩ := by ext; simp
  cases hzv : zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
  | inr p =>
    rw [hzv] at hsim; dsimp only at hsim
    rcases hsim with ⟨hsym, hisAtU, hpOrig⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q' hact
      dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
      rw [hisAtU, hpOrig, ← hmaskP, hfin, hact]
    · intro b next hact
      dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
      rw [hisAtU, hpOrig, ← hmaskP, hfin, hact]
    · intro q' hact
      dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
      rw [hisAtU, hpOrig, ← hmaskP, hfin, hact]
    · intro q' hact
      dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
      rw [hisAtU, hpOrig, ← hmaskP, hfin, hact]; simp
  | inl p =>
    rw [hzv] at hsim; dsimp only at hsim
    cases hpsym : p.symAt with
    | copyNode s =>
      rw [hpsym] at hsim; dsimp only at hsim
      rcases hsim with ⟨hsym, hsv, hisAtU, hpOrig⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q' hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hisAtU, hpOrig, ← hmaskP, hfin]; subst hsv; rw [hact]
      · intro b next hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hisAtU, hpOrig, ← hmaskP, hfin]; subst hsv; rw [hact]
      · intro q' hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hisAtU, hpOrig, ← hmaskP, hfin]; subst hsv; rw [hact]
      · intro q' hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hisAtU, hpOrig, ← hmaskP, hfin]; subst hsv; rw [hact]; simp
    | zipStep s idx pi =>
      rw [hpsym] at hsim; dsimp only at hsim
      rcases hsim with ⟨hsym, hsv, hpi_eq, hne_u⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q' hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hpi_eq, ← hne_u, ← hmaskP, hfin]; subst hsv; rw [hact]
      · intro b next hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hpi_eq, ← hne_u, ← hmaskP, hfin]; subst hsv; rw [hact]
      · intro q' hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hpi_eq, ← hne_u, ← hmaskP, hfin]; subst hsv; rw [hact]
      · intro q' hact
        dsimp only [zipInnerTransducer]; rw [hsym]; dsimp only
        rw [hpi_eq, ← hne_u, ← hmaskP, hfin]; subst hsv; rw [hact]; simp
    | outNode _ => rw [hpsym] at hsim; exact False.elim hsim
    | subcall _ _ => rw [hpsym] at hsim; exact False.elim hsim
    | zipRoot => rw [hpsym] at hsim; exact False.elim hsim

/-- Strong-inductive simulation of all positive-depth derivations of `P` with bottom pebble pinned
at `u` (`stk ++ [u]`): given a `.subcall` node `subPos` whose children `0` and `1` hold `zipAbove u`
and `copyTree u.subtreeAt` and whose continuation children `2 + eQ qRet` simulate every shorter
depth-`0` derivation at `u`, `zipInnerTransducer P eQ` derives `out` from `zipEncPos ... v` with
stack `stk.map (zipEncPos ...)`. -/
theorem zipInner_sim_depthPos {Γ Δ : RankedAlphabet.{0}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ (k + 2)) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    {t : RankedTree Γ} {T : RankedTree (zipAlphabet Γ Δ P.Q)} (subPos : TreePos T)
    (u : TreePos t) (qC : P.Q)
    (chSub : Fin (2 + Fintype.card P.Q) → RankedTree (zipAlphabet Γ Δ P.Q))
    (hsub : subPos.subtreeAt = .node (.subcall qC u.parentInfo) chSub)
    (hch0 : chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) =
      zipAbove u (.node .zipRoot Fin.elim0) none)
    (hch1 : chSub (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) = copyTree u.subtreeAt) :
    ∀ n,
      (∀ qRet out' n', n' < n → P.Deriv t [] u qRet out' n' →
        ∃ m, (zipInnerTransducer P eQ).Deriv T []
          (subPos.graft (hsub.symm ▸
            @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
              (zipSubChildIdx qC u.parentInfo ⟨2 + (eQ qRet).1, by have := (eQ qRet).2; omega⟩)
              .root))
          .main out' m) →
      ∀ (stk : List (TreePos t)) (v : TreePos t) (q : P.Q) (out : RankedTree Δ),
        P.Deriv t (stk ++ [u]) v q out n →
        ∃ m, (zipInnerTransducer P eQ).Deriv T
          (stk.map (zipEncPos subPos u hsub hch0 hch1))
          (zipEncPos subPos u hsub hch0 hch1 v) (.sim q) out m := by
  let PI := zipInnerTransducer P eQ
  let enc : TreePos t → TreePos T := zipEncPos subPos u hsub hch0 hch1
  have henc_inj : Function.Injective enc := by
    intro w₁ w₂ heq
    apply zipEnc_injective (Δ := Δ) (Q := P.Q) u (.node .zipRoot Fin.elim0) none
    dsimp only [enc, zipEncPos] at heq
    cases h1 : zipEnc (Δ := Δ) (Q := P.Q) u w₁ (.node .zipRoot Fin.elim0) none with
    | inl p₁ =>
      rw [h1] at heq
      cases h2 : zipEnc (Δ := Δ) (Q := P.Q) u w₂ (.node .zipRoot Fin.elim0) none with
      | inl p₂ =>
        rw [h2] at heq
        have hg := cast_treePos_eq hsub.symm (TreePos.graft_injective _ heq)
        injection hg with _ _ _ hp
        exact congrArg Sum.inl (cast_treePos_eq hch0.symm hp)
      | inr p₂ =>
        rw [h2] at heq
        have hg := cast_treePos_eq hsub.symm (TreePos.graft_injective _ heq)
        injection hg with _ _ h01 _; simp [zipSubChildIdx] at h01
    | inr p₁ =>
      rw [h1] at heq
      cases h2 : zipEnc (Δ := Δ) (Q := P.Q) u w₂ (.node .zipRoot Fin.elim0) none with
      | inl p₂ =>
        rw [h2] at heq
        have hg := cast_treePos_eq hsub.symm (TreePos.graft_injective _ heq)
        injection hg with _ _ h10 _; simp [zipSubChildIdx] at h10
      | inr p₂ =>
        rw [h2] at heq
        have hg := cast_treePos_eq hsub.symm (TreePos.graft_injective _ heq)
        injection hg with _ _ _ hp
        exact congrArg Sum.inr (cast_treePos_eq hch1.symm hp)
  have hnoSub : ∀ {pos : TreePos T},
      (∃ (c : Fin 2) (r : TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨c.1, by omega⟩))),
        pos = subPos.graft (hsub.symm ▸
          @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
            (zipSubChildIdx qC u.parentInfo ⟨c.1, by omega⟩) r)) →
      ∀ q' pi, pos.symAt ≠ .subcall q' pi := by
    intro pos ⟨c, r, hpos⟩ q' pi
    subst hpos
    rw [graft_cast_symAt subPos hsub]
    rcases c with ⟨c, hc⟩
    match c, hc with
    | 0, _ =>
      change r.symAt ≠ .subcall q' pi
      have hwf : ZipTreeWF (chSub (zipSubChildIdx (Δ := Δ) qC u.parentInfo ⟨0, by omega⟩)) := by
        rw [hch0]; exact zipOfPos_wf u
      exact zipTreeWF_no_subcall hwf r q' pi
    | 1, _ =>
      change r.symAt ≠ .subcall q' pi
      have hwf : CopyTreeWF (chSub (zipSubChildIdx (Δ := Δ) qC u.parentInfo ⟨1, by omega⟩)) := by
        rw [hch1]; exact copyTree_wf u.subtreeAt
      exact copyTreeWF_no_subcall hwf r q' pi
  have hsymSub : subPos.symAt = .subcall qC u.parentInfo := symAt_of_subtreeAt_eq subPos hsub
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hcont stk v q out hd
    have hmask_eq : treeCoincMask (k + 1) (stk.map enc) (enc v) =
        treeCoincMask (k + 1) stk v :=
      treeCoincMask_map_injective (k + 1) enc henc_inj stk v
    have hmaskP : treeCoincMask (k + 2) (stk ++ [u]) v =
        Fin.cons (decide (u = v)) (treeCoincMask (k + 1) (stk.map enc) (enc v)) := by
      rw [treeCoincMask_append_singleton, hmask_eq]
    have hsp := zipEnc_sym_parent (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none
    have hdelta_sim :
        match zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
        | .inr p =>
          (enc v).symAt = .copyNode v.symAt ∧
          zipIsAtU (enc v).parentInfo = decide (u = v) ∧
          zipParentOrig (enc v).parentInfo = v.parentInfo ∧
          (p.moveUp = none ↔ (∃ q' pi' j', (enc v).parentInfo = some ⟨.subcall q' pi', j'⟩))
        | .inl p =>
          match p.symAt with
          | .copyNode s =>
            (enc v).symAt = .copyNode s ∧ s = v.symAt ∧
            zipIsAtU (enc v).parentInfo = decide (u = v) ∧
            zipParentOrig (enc v).parentInfo = v.parentInfo ∧
            (∀ q' pi' j', (enc v).parentInfo ≠ some ⟨.subcall q' pi', j'⟩)
          | .zipStep s idx pi =>
            (enc v).symAt = .zipStep s idx pi ∧ s = v.symAt ∧ pi = v.parentInfo ∧
            decide (u = v) = false ∧
            (p.moveUp = none ↔ (∃ q' pi' j', (enc v).parentInfo = some ⟨.subcall q' pi', j'⟩))
          | _ => False := by
      cases hzv : zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
      | inr p =>
        rw [hzv] at hsp; dsimp only at hsp ⊢
        rcases hsp with ⟨hpsym, hproot, hppi⟩
        have hencv : enc v = subPos.graft (hsub.symm ▸
            @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
              (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p)) := by
          dsimp only [enc, zipEncPos]; rw [hzv]
        have hsym_e : (enc v).symAt = .copyNode v.symAt := by
          rw [hencv, graft_cast_symAt subPos hsub]
          change (hch1.symm ▸ p :
            TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩))).symAt =
            .copyNode v.symAt
          rw [cast_treePos_symAt]; exact hpsym
        cases hp_pi : p.parentInfo with
        | none =>
          rw [hp_pi] at hppi
          have hvu : v = u := hppi
          have hpup_none : p.moveUp = none := (TreePos.moveUp_eq_none_iff p).2 hp_pi
          have hepi : (enc v).parentInfo =
              some ⟨.subcall qC u.parentInfo, zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩⟩ := by
            rw [hencv]
            apply graft_cast_parentInfo_of_some subPos hsub
            simp only [TreePos.parentInfo_child, cast_treePos_parentInfo, hp_pi]
          refine ⟨hsym_e, ?_, ?_, ?_⟩
          · rw [hepi, hvu]; simp [zipIsAtU]
          · rw [hepi, hvu]; rfl
          · exact ⟨fun _ => ⟨qC, u.parentInfo, zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩, hepi⟩,
              fun _ => hpup_none⟩
        | some pi =>
          rw [hp_pi] at hppi
          cases pi with
          | mk sym idx =>
            cases sym with
            | copyNode s' =>
              have hp_ne_root : p ≠ .root := fun hr => by subst hr; cases hp_pi
              have hv_ne_u : u ≠ v := fun heq => hp_ne_root (hproot.2 heq.symm)
              have hpup_ne : p.moveUp ≠ none := fun h =>
                hp_ne_root (TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff p).1 h))
              have hepi : (enc v).parentInfo = some ⟨.copyNode s', idx⟩ := by
                rw [hencv]
                apply graft_cast_parentInfo_of_some subPos hsub
                simp only [TreePos.parentInfo_child, cast_treePos_parentInfo, hp_pi]
              refine ⟨hsym_e, ?_, ?_, ?_⟩
              · rw [hepi]; simp [zipIsAtU, hv_ne_u]
              · rw [hepi]; exact hppi.symm
              · exact ⟨fun h => absurd h hpup_ne,
                  fun ⟨_, _, _, hc⟩ => by rw [hepi] at hc; cases hc⟩
            | outNode _ => exact False.elim hppi
            | subcall _ _ => exact False.elim hppi
            | zipRoot => exact False.elim hppi
            | zipStep _ _ _ => exact False.elim hppi
      | inl p =>
        rw [hzv] at hsp; dsimp only at hsp ⊢
        rcases hsp with ⟨hzip_s, hstep_pi, hvp_pi⟩
        have hv_ne_u : u ≠ v := fun h => by subst h; rw [zipEnc_self] at hzv; cases hzv
        have hencv : enc v = subPos.graft (hsub.symm ▸
            @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
              (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)) := by
          dsimp only [enc, zipEncPos]; rw [hzv]
        have hsym_e : (enc v).symAt = p.symAt := by
          rw [hencv, graft_cast_symAt subPos hsub]
          change (hch0.symm ▸ p :
            TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩))).symAt = p.symAt
          rw [cast_treePos_symAt]
        cases hpsym : p.symAt with
        | copyNode s =>
          rw [hpsym] at hzip_s hstep_pi hvp_pi hsym_e; dsimp only
          have hsv : s = v.symAt := Option.some.inj hzip_s
          have hv_ne_root : v ≠ .root := fun h => by
            subst h
            exact zipEnc_root_symAt_ne_copyNode u (.node .zipRoot Fin.elim0) none hzv s hpsym
          cases hvpi : v.parentInfo with
          | none => exact absurd (TreePos.eq_root_of_parentInfo_none hvpi) hv_ne_root
          | some x =>
            rw [hvpi] at hvp_pi
            cases hppi : p.parentInfo with
            | none => rw [hppi] at hvp_pi; exact False.elim hvp_pi
            | some ppi =>
              rw [hppi] at hvp_pi
              have hepi : (enc v).parentInfo = some ppi := by
                rw [hencv]
                apply graft_cast_parentInfo_of_some subPos hsub
                simp only [TreePos.parentInfo_child, cast_treePos_parentInfo, hppi]
              cases ppi with
              | mk psym pidx =>
                cases psym with
                | copyNode s' =>
                  refine ⟨hsym_e, hsv, ?_, ?_, ?_⟩
                  · rw [hepi]; simp [zipIsAtU, hv_ne_u]
                  · rw [hepi]; exact congrArg some hvp_pi.symm
                  · intro _ _ _ hc; rw [hepi] at hc; cases hc
                | zipStep s' _ _ =>
                  refine ⟨hsym_e, hsv, ?_, ?_, ?_⟩
                  · rw [hepi]; simp [zipIsAtU, hv_ne_u]
                  · rw [hepi]; exact congrArg some hvp_pi.symm
                  · intro _ _ _ hc; rw [hepi] at hc; cases hc
                | outNode _ => exact False.elim hvp_pi
                | subcall _ _ => exact False.elim hvp_pi
                | zipRoot => exact False.elim hvp_pi
        | zipStep s idx pi =>
          rw [hpsym] at hzip_s hstep_pi hvp_pi hsym_e; dsimp only
          have hsv : s = v.symAt := Option.some.inj hzip_s
          have hpi_eq : pi = v.parentInfo := by
            cases hvpi : v.parentInfo <;> rw [hvpi] at hstep_pi <;> exact hstep_pi
          refine ⟨hsym_e, hsv, hpi_eq, by simp [hv_ne_u], ?_⟩
          cases hppi : p.parentInfo with
          | none =>
            have hpup_none : p.moveUp = none := (TreePos.moveUp_eq_none_iff p).2 hppi
            have hepi : (enc v).parentInfo =
                some ⟨.subcall qC u.parentInfo, zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩⟩ := by
              rw [hencv]
              apply graft_cast_parentInfo_of_some subPos hsub
              simp only [TreePos.parentInfo_child, cast_treePos_parentInfo, hppi]
            exact ⟨fun _ => ⟨qC, u.parentInfo, zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩, hepi⟩,
              fun _ => hpup_none⟩
          | some ppi =>
            have hpup_ne : p.moveUp ≠ none := fun h => by
              rw [(TreePos.moveUp_eq_none_iff p).1 h] at hppi; cases hppi
            have hepi : (enc v).parentInfo = some ppi := by
              rw [hencv]
              apply graft_cast_parentInfo_of_some subPos hsub
              simp only [TreePos.parentInfo_child, cast_treePos_parentInfo, hppi]
            have hno_sub_p : ∀ q' pi' j', ppi ≠ ⟨.subcall q' pi', j'⟩ := by
              intro q' pi' j' hcontra
              cases hmu : p.moveUp with
              | none => exact hpup_ne hmu
              | some q_par =>
                rcases TreePos.exists_moveDown_of_moveUp hmu with ⟨_, _, hpar_pi⟩
                rw [hppi, hcontra] at hpar_pi
                have hq_sym : q_par.symAt = .subcall q' pi' := by
                  injection hpar_pi with hp'
                  exact (congrArg Sigma.fst hp').symm
                exact zipTreeWF_no_subcall (zipOfPos_wf u) q_par q' pi' hq_sym
            exact ⟨fun h => absurd h hpup_ne, fun ⟨q', pi', j', hc⟩ => by
              rw [hepi] at hc; exact False.elim (hno_sub_p q' pi' j' (Option.some.inj hc))⟩
        | outNode _ => rw [hpsym] at hstep_pi; exact False.elim hstep_pi
        | subcall _ _ => rw [hpsym] at hstep_pi; exact False.elim hstep_pi
        | zipRoot => rw [hpsym] at hstep_pi; exact False.elim hstep_pi
    have hsim_core :
        match zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
        | .inr _ =>
          (enc v).symAt = .copyNode v.symAt ∧
          zipIsAtU (enc v).parentInfo = decide (u = v) ∧
          zipParentOrig (enc v).parentInfo = v.parentInfo
        | .inl p =>
          match p.symAt with
          | .copyNode s =>
            (enc v).symAt = .copyNode s ∧ s = v.symAt ∧
            zipIsAtU (enc v).parentInfo = decide (u = v) ∧
            zipParentOrig (enc v).parentInfo = v.parentInfo
          | .zipStep s idx pi =>
            (enc v).symAt = .zipStep s idx pi ∧ s = v.symAt ∧ pi = v.parentInfo ∧
            decide (u = v) = false
          | _ => False := by
      cases hzv : zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
      | inr p =>
        rw [hzv] at hdelta_sim; dsimp only at hdelta_sim ⊢
        exact ⟨hdelta_sim.1, hdelta_sim.2.1, hdelta_sim.2.2.1⟩
      | inl p =>
        rw [hzv] at hdelta_sim; dsimp only at hdelta_sim ⊢
        cases hs : p.symAt with
        | copyNode s =>
          rw [hs] at hdelta_sim; dsimp only at hdelta_sim ⊢
          exact ⟨hdelta_sim.1, hdelta_sim.2.1, hdelta_sim.2.2.1, hdelta_sim.2.2.2.1⟩
        | zipStep s idx pi =>
          rw [hs] at hdelta_sim; dsimp only at hdelta_sim ⊢
          exact ⟨hdelta_sim.1, hdelta_sim.2.1, hdelta_sim.2.2.1, hdelta_sim.2.2.2.1⟩
        | outNode _ => rw [hs] at hdelta_sim; exact False.elim hdelta_sim
        | subcall _ _ => rw [hs] at hdelta_sim; exact False.elim hdelta_sim
        | zipRoot => rw [hs] at hdelta_sim; exact False.elim hdelta_sim
    generalize hstk_eq : stk ++ [u] = stk0 at hd
    cases hd with
    | stay hstk hact hsubd =>
      rename_i q' n_sub
      subst hstk_eq
      have hlt : stk.length < k + 1 := by simp at hstk; omega
      rcases ih n_sub (Nat.lt_succ_self _)
        (fun qRet out' n' hn' hd' => hcont qRet out' n' (by omega) hd')
        stk v q' out hsubd with ⟨m, hm⟩
      have hact_pi := (zipInner_delta_nonmove P eQ hlt hmaskP hsim_core q).1 q' hact
      exact ⟨m + 1, .stay (by simp; omega) hact_pi hm⟩
    | output hstk hact hsubd =>
      rename_i b next ch_out ns
      subst hstk_eq
      have hlt : stk.length < k + 1 := by simp at hstk; omega
      have hrec_c : ∀ c : Fin (Δ.rank b),
          ∃ m_c, PI.Deriv T (stk.map enc) (enc v) (.sim (next c)) (ch_out c) m_c := by
        intro c
        have hlt_n : ns c < 1 + Finset.univ.sup ns := by
          have := Finset.le_sup (f := ns) (Finset.mem_univ c); omega
        exact ih (ns c) hlt_n
          (fun qRet out' n' hn' hd' => hcont qRet out' n' (by omega) hd')
          stk v (next c) (ch_out c) (hsubd c)
      choose ms hms using hrec_c
      have hact_pi := (zipInner_delta_nonmove P eQ hlt hmaskP hsim_core q).2.1 b next hact
      exact ⟨1 + Finset.univ.sup ms, .output (by simp; omega) hact_pi hms⟩
    | drop hstk hpush hact hsubd =>
      rename_i q' n_sub
      subst hstk_eq
      have hlt : stk.length < k + 1 := by simp at hstk; omega
      have hpush' : (stk.map enc).length + 1 < k + 1 := by simp at hpush ⊢; omega
      have hsubd' : P.Deriv t ((v :: stk) ++ [u]) v q' out n_sub := hsubd
      rcases ih n_sub (Nat.lt_succ_self _)
        (fun qRet out' n' hn' hd' => hcont qRet out' n' (by omega) hd')
        (v :: stk) v q' out hsubd' with ⟨m, hm⟩
      have hact_pi := (zipInner_delta_nonmove P eQ hlt hmaskP hsim_core q).2.2.1 q' hact
      exact ⟨m + 1, .drop (by simp; omega) hpush' hact_pi hm⟩
    | lift hstk hact hsubd =>
      rename_i pTop rest q' n_sub
      have hlt : stk.length < k + 1 := by
        have hlen := congrArg List.length hstk_eq
        simp at hstk hlen; omega
      have hact_l : P.delta ⟨(stk ++ [u]).length, by simp; omega⟩ q v.symAt v.parentInfo
          (treeCoincMask (k + 2) (stk ++ [u]) v) = .lift q' := by
        have hfin_l : (⟨(stk ++ [u]).length, by simp; omega⟩ : Fin (k + 2)) =
            ⟨(pTop :: rest).length, hstk⟩ := by
          ext; dsimp only; exact congrArg List.length hstk_eq
        rw [hfin_l, hstk_eq]
        exact hact
      have hact_pi := (zipInner_delta_nonmove P eQ hlt hmaskP hsim_core q).2.2.2 q' hact_l
      cases stk with
      | nil =>
        cases hstk_eq
        rcases hcont q' out n_sub (Nat.lt_succ_self _) hsubd with ⟨m_cont, hm_cont⟩
        have hclimb : ∃ m', PI.Deriv T [] (enc v) (.climb q') out m' := by
          dsimp only [enc, zipEncPos]
          cases hzv : zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
          | inl p =>
            exact zipInner_climb P eQ subPos hsub hnoSub hm_cont ⟨0, by omega⟩ (hch0.symm ▸ p)
          | inr p =>
            exact zipInner_climb P eQ subPos hsub hnoSub hm_cont ⟨1, by omega⟩ (hch1.symm ▸ p)
        rcases hclimb with ⟨m', hm'⟩
        exact ⟨m' + 1, .stay (Nat.zero_lt_succ _) (by simpa [enc] using hact_pi) hm'⟩
      | cons top stk' =>
        cases hstk_eq
        rcases ih n_sub (Nat.lt_succ_self _)
          (fun qRet out' n' hn' hd' => hcont qRet out' n' (by omega) hd')
          stk' pTop q' out hsubd with ⟨m, hm⟩
        exact ⟨m + 1, .lift (by simp at hlt ⊢; omega) (by simpa [enc] using hact_pi) hm⟩
    | down hstk j hact hsubd =>
      rename_i q' n_sub
      subst hstk_eq
      have hlt : stk.length < k + 1 := by simp at hstk; omega
      have hfin : (⟨(stk.map enc).length + 1, by simp; omega⟩ : Fin (k + 2)) =
          ⟨(stk ++ [u]).length, by simp; omega⟩ := by ext; simp
      rcases ih n_sub (Nat.lt_succ_self _)
        (fun qRet out' n' hn' hd' => hcont qRet out' n' (by omega) hd')
        stk (v.moveDown j) q' out hsubd with ⟨m, hm⟩
      have hmd := zipEnc_moveDown (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none j
      cases hzv : zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
      | inr p =>
        rw [hzv] at hdelta_sim; dsimp only at hdelta_sim
        rcases hdelta_sim with ⟨hsym, hisAtU, hpOrig, _⟩
        split at hmd
        next p0 h0 =>
          rw [hzv] at h0; cases h0
          have henc_cur : enc v = subPos.graft (hsub.symm ▸
              @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p)) := by
            dsimp only [enc, zipEncPos]; rw [hzv]
          let jIdx : Fin ((zipAlphabet Γ Δ P.Q).rank (enc v).symAt) :=
            j.cast (by rw [hsym])
          have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
              (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) =
              .down (.sim q') jIdx := by
            dsimp only [PI, zipInnerTransducer, jIdx]
            generalize hse : (enc v).symAt = s0 at hsym ⊢
            subst hsym; dsimp only
            rw [hisAtU, hpOrig, ← hmaskP, hfin, hact]; rfl
          have henc_nxt : enc (v.moveDown j) = (enc v).moveDown jIdx := by
            let jC : Fin ((zipAlphabet Γ Δ P.Q).rank
                (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p)).symAt) :=
              j.cast (by
                change Γ.rank v.symAt = (zipAlphabet Γ Δ P.Q).rank
                  (hch1.symm ▸ p :
                    TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩))).symAt
                rw [cast_treePos_symAt]
                have := zipEnc_sym_parent (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none
                rw [hzv] at this; rw [this.1])
            have h1 := graft_cast_moveDown subPos hsub
              (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p))
              jC (graft_cast_symAt subPos hsub _)
            let jP : Fin ((zipAlphabet Γ Δ P.Q).rank p.symAt) :=
              j.cast (by
                have := zipEnc_sym_parent (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none
                rw [hzv] at this; rw [this.1])
            have hlhs : enc (v.moveDown j) = subPos.graft (hsub.symm ▸
                @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p.moveDown jP)) := by
              dsimp only [enc, zipEncPos]; rw [hmd]
            rw [hlhs, moveDown_congr henc_cur jIdx
              (jC.cast (by rw [graft_cast_symAt subPos hsub])) rfl]
            refine Eq.trans ?_ h1.symm
            congr 1; congr 1
            change @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p.moveDown jP) =
              @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) ((hch1.symm ▸ p).moveDown _)
            congr 1
            exact (cast_treePos_moveDown hch1.symm p jP (cast_treePos_symAt _ _)).symm
          exact ⟨m + 1, .down (by simp; omega) jIdx hact_pi (henc_nxt ▸ hm)⟩
        next _ h0 => rw [hzv] at h0; cases h0
      | inl p =>
        rw [hzv] at hdelta_sim; dsimp only at hdelta_sim
        split at hmd
        next _ h0 => rw [hzv] at h0; cases h0
        next p0 h0 =>
          rw [hzv] at h0; cases h0
          have henc_cur : enc v = subPos.graft (hsub.symm ▸
              @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)) := by
            dsimp only [enc, zipEncPos]; rw [hzv]
          cases hpsym : p.symAt with
          | copyNode s =>
            rw [hpsym] at hdelta_sim; dsimp only at hdelta_sim
            rcases hdelta_sim with ⟨hsym, hsv, hisAtU, hpOrig, _⟩
            split at hmd
            next s' hs' =>
              rw [hpsym] at hs'; cases hs'
              let jIdx : Fin ((zipAlphabet Γ Δ P.Q).rank (enc v).symAt) :=
                j.cast (by rw [hsym, hsv])
              have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q)
                  (enc v).symAt (enc v).parentInfo
                  (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .down (.sim q') jIdx := by
                dsimp only [PI, zipInnerTransducer, jIdx]
                generalize hse : (enc v).symAt = s0 at hsym ⊢
                subst hsym; dsimp only
                rw [hisAtU, hpOrig, ← hmaskP, hfin]; subst hsv; rw [hact]; rfl
              have henc_nxt : enc (v.moveDown j) = (enc v).moveDown jIdx := by
                let jC : Fin ((zipAlphabet Γ Δ P.Q).rank
                    (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                      (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)).symAt) :=
                  j.cast (by
                    change Γ.rank v.symAt = (zipAlphabet Γ Δ P.Q).rank
                      (hch0.symm ▸ p :
                        TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩))).symAt
                    rw [cast_treePos_symAt, hpsym, hsv])
                have h1 := graft_cast_moveDown subPos hsub
                  (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                    (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p))
                  jC (graft_cast_symAt subPos hsub _)
                let jP : Fin ((zipAlphabet Γ Δ P.Q).rank p.symAt) :=
                  j.cast (by rw [hpsym, hsv])
                have hlhs : enc (v.moveDown j) = subPos.graft (hsub.symm ▸
                    @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                      (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩)
                      (hch0.symm ▸ p.moveDown jP)) := by
                  dsimp only [enc, zipEncPos]; rw [hmd]
                rw [hlhs, moveDown_congr henc_cur jIdx
                  (jC.cast (by rw [graft_cast_symAt subPos hsub])) rfl]
                refine Eq.trans ?_ h1.symm
                congr 1; congr 1
                change @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                    (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p.moveDown jP) =
                  @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                    (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) ((hch0.symm ▸ p).moveDown _)
                congr 1
                exact (cast_treePos_moveDown hch0.symm p jP (cast_treePos_symAt _ _)).symm
              exact ⟨m + 1, .down (by simp; omega) jIdx hact_pi (henc_nxt ▸ hm)⟩
            next _ _ _ hs' => rw [hpsym] at hs'; cases hs'
            next h1 _ => exact absurd hpsym (h1 s)
          | zipStep s idx pi =>
            rw [hpsym] at hdelta_sim; dsimp only at hdelta_sim
            rcases hdelta_sim with ⟨hsym, hsv, hpi_eq, hne_u, hroot_iff⟩
            split at hmd
            next _ hs' => rw [hpsym] at hs'; cases hs'
            next s' idx' pi' hs' =>
              rw [hpsym] at hs'; cases hs'
              split_ifs at hmd with hji
              · cases hpup : p.moveUp with
                | none =>
                  rw [hpup] at hmd
                  rcases hroot_iff.1 hpup with ⟨q0, pi0, j0, hepi⟩
                  have hpr : p = .root :=
                    TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff p).1 hpup)
                  have hup_sub : (enc v).moveUp = some subPos := by
                    have hcur0 : enc v = subPos.graft (hsub.symm ▸
                        @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                          (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) .root) := by
                      rw [henc_cur]; cases hpr; rw [cast_treePos_root]
                    rw [hcur0]
                    have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo)
                        chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) .root).moveUp =
                        some TreePos.root := rfl
                    have h2 := graft_cast_moveUp_of_some subPos hsub h1
                    rwa [cast_treePos_root, TreePos.graft_root] at h2
                  have hact1 : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q)
                      (enc v).symAt (enc v).parentInfo
                      (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .up (.toCopy q') := by
                    dsimp only [PI, zipInnerTransducer]
                    rw [hsym]; dsimp only
                    rw [hpi_eq, ← hne_u, ← hmaskP, hfin]
                    subst hsv; rw [hact]
                    have hji' : j = idx := hji
                    simp only [hji', ↓reduceIte, hepi]
                  let idx1 : Fin ((zipAlphabet Γ Δ P.Q).rank subPos.symAt) :=
                    (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩).cast (by rw [hsymSub])
                  have hact2 : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.toCopy q')
                      subPos.symAt subPos.parentInfo
                      (treeCoincMask (k + 1) (stk.map enc) subPos) = .down (.sim q') idx1 := by
                    dsimp only [PI, zipInnerTransducer, idx1, zipSubChildIdx]
                    generalize hs : subPos.symAt = s0 at hsymSub ⊢
                    subst hsymSub; rfl
                  have henc_nxt : enc (v.moveDown j) = subPos.moveDown idx1 := by
                    dsimp only [enc, zipEncPos]; rw [hmd]; dsimp only; rw [cast_treePos_root]
                    exact (moveDown_of_subtreeAt_eq subPos hsub
                      (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) hsymSub).symm
                  exact ⟨m + 2, .up (by simp; omega) hact1 hup_sub
                    (.down (by simp; omega) idx1 hact2 (henc_nxt ▸ hm))⟩
                | some p' =>
                  rw [hpup] at hmd
                  have hno_sub : ∀ q0 pi0 j0,
                      (enc v).parentInfo ≠ some ⟨.subcall q0 pi0, j0⟩ := by
                    intro q0 pi0 j0 hc
                    have hnone := hroot_iff.2 ⟨q0, pi0, j0, hc⟩
                    rw [hpup] at hnone; cases hnone
                  have hup_e : (enc v).moveUp = some (enc (v.moveDown j)) := by
                    dsimp only [enc, zipEncPos]; rw [hzv, hmd]; dsimp only
                    have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo)
                        chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩)
                        (hch0.symm ▸ p)).moveUp =
                        some (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo)
                          chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩)
                          (hch0.symm ▸ p')) := by
                      simp only [TreePos.moveUp_child]
                      rw [cast_treePos_moveUp hch0.symm hpup]
                    exact graft_cast_moveUp_of_some subPos hsub h1
                  have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q)
                      (enc v).symAt (enc v).parentInfo
                      (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .up (.sim q') := by
                    dsimp only [PI, zipInnerTransducer]
                    rw [hsym]; dsimp only
                    rw [hpi_eq, ← hne_u, ← hmaskP, hfin]
                    subst hsv; rw [hact]
                    have hji' : j = idx := hji
                    dsimp only; rw [hji']; simp only [↓reduceIte]
                  exact ⟨m + 1, .up (by simp; omega) hact_pi hup_e hm⟩
              · let jIdx : Fin ((zipAlphabet Γ Δ P.Q).rank (enc v).symAt) :=
                  j.cast (by rw [hsym]; exact congrArg Γ.rank hsv.symm)
                have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q)
                    (enc v).symAt (enc v).parentInfo
                    (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .down (.sim q') jIdx := by
                  dsimp only [PI, zipInnerTransducer, jIdx]
                  generalize hse : (enc v).symAt = s0 at hsym ⊢
                  subst hsym; dsimp only
                  rw [hpi_eq, ← hne_u, ← hmaskP, hfin]
                  subst hsv; rw [hact]
                  have hji' : j ≠ idx := hji
                  simp only [hji', ↓reduceIte]; rfl
                have henc_nxt : enc (v.moveDown j) = (enc v).moveDown jIdx := by
                  let jC : Fin ((zipAlphabet Γ Δ P.Q).rank
                      (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                        (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)).symAt) :=
                    j.cast (by
                      change Γ.rank v.symAt = (zipAlphabet Γ Δ P.Q).rank
                        (hch0.symm ▸ p :
                          TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩))).symAt
                      rw [cast_treePos_symAt, hpsym]; exact congrArg Γ.rank hsv.symm)
                  have h1 := graft_cast_moveDown subPos hsub
                    (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                      (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p))
                    jC (graft_cast_symAt subPos hsub _)
                  let jP : Fin ((zipAlphabet Γ Δ P.Q).rank p.symAt) :=
                    j.cast (by rw [hpsym]; exact congrArg Γ.rank hsv.symm)
                  have hlhs : enc (v.moveDown j) = subPos.graft (hsub.symm ▸
                      @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                        (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩)
                        (hch0.symm ▸ p.moveDown jP)) := by
                    dsimp only [enc, zipEncPos]; rw [hmd]
                  rw [hlhs, moveDown_congr henc_cur jIdx
                    (jC.cast (by rw [graft_cast_symAt subPos hsub])) rfl]
                  refine Eq.trans ?_ h1.symm
                  congr 1; congr 1
                  change @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                      (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p.moveDown jP) =
                    @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                      (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) ((hch0.symm ▸ p).moveDown _)
                  congr 1
                  exact (cast_treePos_moveDown hch0.symm p jP (cast_treePos_symAt _ _)).symm
                exact ⟨m + 1, .down (by simp; omega) jIdx hact_pi (henc_nxt ▸ hm)⟩
            next _ h2 => exact absurd hpsym (h2 s idx pi)
          | outNode _ => rw [hpsym] at hdelta_sim; exact False.elim hdelta_sim
          | subcall _ _ => rw [hpsym] at hdelta_sim; exact False.elim hdelta_sim
          | zipRoot => rw [hpsym] at hdelta_sim; exact False.elim hdelta_sim
    | up hstk hact hup hsubd =>
      rename_i v' q' n_sub
      subst hstk_eq
      have hlt : stk.length < k + 1 := by simp at hstk; omega
      have hfin : (⟨(stk.map enc).length + 1, by simp; omega⟩ : Fin (k + 2)) =
          ⟨(stk ++ [u]).length, by simp; omega⟩ := by ext; simp
      rcases ih n_sub (Nat.lt_succ_self _)
        (fun qRet out' n' hn' hd' => hcont qRet out' n' (by omega) hd')
        stk v' q' out hsubd with ⟨m, hm⟩
      have hmu := zipEnc_moveUp (Δ := Δ) (Q := P.Q) u v v' (.node .zipRoot Fin.elim0)
        (.zipRoot Fin.elim0) none hup
      cases hzv : zipEnc (Δ := Δ) (Q := P.Q) u v (.node .zipRoot Fin.elim0) none with
      | inr p =>
        rw [hzv] at hdelta_sim hmu; dsimp only at hdelta_sim hmu
        rcases hdelta_sim with ⟨hsym, hisAtU, hpOrig, hroot_iff⟩
        have henc_cur : enc v = subPos.graft (hsub.symm ▸
            @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
              (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p)) := by
          dsimp only [enc, zipEncPos]; rw [hzv]
        cases hpup : p.moveUp with
        | none =>
          rw [hpup] at hmu
          rcases hroot_iff.1 hpup with ⟨q0, pi0, j0, hepi⟩
          have hpr : p = .root :=
            TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff p).1 hpup)
          have hup_sub : (enc v).moveUp = some subPos := by
            have hcur1 : enc v = subPos.graft (hsub.symm ▸
                @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) .root) := by
              rw [henc_cur]; cases hpr; rw [cast_treePos_root]
            rw [hcur1]
            have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) .root).moveUp =
                some TreePos.root := rfl
            have h2 := graft_cast_moveUp_of_some subPos hsub h1
            rwa [cast_treePos_root, TreePos.graft_root] at h2
          have hact1 : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
              (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) =
              .up (.toZip q') := by
            dsimp only [PI, zipInnerTransducer]
            rw [hsym]; dsimp only
            rw [hisAtU, hpOrig, ← hmaskP, hfin, hact, hepi]
          let idx0 : Fin ((zipAlphabet Γ Δ P.Q).rank subPos.symAt) :=
            (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩).cast (by rw [hsymSub])
          have hact2 : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.toZip q')
              subPos.symAt subPos.parentInfo (treeCoincMask (k + 1) (stk.map enc) subPos) =
              .down (.sim q') idx0 := by
            dsimp only [PI, zipInnerTransducer, idx0, zipSubChildIdx]
            generalize hs : subPos.symAt = s0 at hsymSub ⊢
            subst hsymSub; rfl
          have henc_nxt : enc v' = subPos.moveDown idx0 := by
            dsimp only [enc, zipEncPos]; rw [hmu]; dsimp only; rw [cast_treePos_root]
            exact (moveDown_of_subtreeAt_eq subPos hsub
              (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) hsymSub).symm
          exact ⟨m + 2, .up (by simp; omega) hact1 hup_sub
            (.down (by simp; omega) idx0 hact2 (henc_nxt ▸ hm))⟩
        | some p' =>
          rw [hpup] at hmu
          have hno_sub : ∀ q0 pi0 j0, (enc v).parentInfo ≠ some ⟨.subcall q0 pi0, j0⟩ := by
            intro q0 pi0 j0 hc
            have hnone := hroot_iff.2 ⟨q0, pi0, j0, hc⟩
            rw [hpup] at hnone; cases hnone
          have hup_e : (enc v).moveUp = some (enc v') := by
            dsimp only [enc, zipEncPos]; rw [hzv, hmu]; dsimp only
            have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p)).moveUp =
                some (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨1, by omega⟩) (hch1.symm ▸ p')) := by
              simp only [TreePos.moveUp_child]
              rw [cast_treePos_moveUp hch1.symm hpup]
            exact graft_cast_moveUp_of_some subPos hsub h1
          have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q) (enc v).symAt
              (enc v).parentInfo (treeCoincMask (k + 1) (stk.map enc) (enc v)) =
              .up (.sim q') := by
            dsimp only [PI, zipInnerTransducer]
            rw [hsym]; dsimp only
            rw [hisAtU, hpOrig, ← hmaskP, hfin, hact]
            cases hepi : (enc v).parentInfo with
            | none => rfl
            | some pi0 =>
              cases pi0 with
              | mk sym0 j0 =>
                cases sym0 with
                | subcall q0 pi0 => exact absurd hepi (hno_sub q0 pi0 j0)
                | outNode _ => rfl
                | copyNode _ => rfl
                | zipRoot => rfl
                | zipStep _ _ _ => rfl
          exact ⟨m + 1, .up (by simp; omega) hact_pi hup_e hm⟩
      | inl p =>
        rw [hzv] at hdelta_sim hmu; dsimp only at hdelta_sim hmu
        have henc_cur : enc v = subPos.graft (hsub.symm ▸
            @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
              (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)) := by
          dsimp only [enc, zipEncPos]; rw [hzv]
        cases hpsym : p.symAt with
        | copyNode s =>
          rw [hpsym] at hdelta_sim; dsimp only at hdelta_sim
          rcases hdelta_sim with ⟨hsym, hsv, hisAtU, hpOrig, hno_sub⟩
          split at hmu
          next _ hs' =>
            cases hpup : p.moveUp with
            | none => rw [hpup] at hmu; exact False.elim hmu
            | some p' =>
              rw [hpup] at hmu
              have hup_e : (enc v).moveUp = some (enc v') := by
                dsimp only [enc, zipEncPos]; rw [hzv, hmu]; dsimp only
                have h1 : (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                    (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)).moveUp =
                    some (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                      (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p')) := by
                  simp only [TreePos.moveUp_child]
                  rw [cast_treePos_moveUp hch0.symm hpup]
                exact graft_cast_moveUp_of_some subPos hsub h1
              have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q)
                  (enc v).symAt (enc v).parentInfo
                  (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .up (.sim q') := by
                dsimp only [PI, zipInnerTransducer]
                rw [hsym]; dsimp only
                rw [hisAtU, hpOrig, ← hmaskP, hfin]; subst hsv; rw [hact]
                cases hepi : (enc v).parentInfo with
                | none => rfl
                | some pi0 =>
                  cases pi0 with
                  | mk sym0 j0 =>
                    cases sym0 with
                    | subcall q0 pi0 => exact absurd hepi (hno_sub q0 pi0 j0)
                    | outNode _ => rfl
                    | copyNode _ => rfl
                    | zipRoot => rfl
                    | zipStep _ _ _ => rfl
              exact ⟨m + 1, .up (by simp; omega) hact_pi hup_e hm⟩
          next _ _ _ hs' => rw [hpsym] at hs'; cases hs'
          next h1 _ => exact absurd hpsym (h1 s)
        | zipStep s idx pi =>
          rw [hpsym] at hdelta_sim; dsimp only at hdelta_sim
          rcases hdelta_sim with ⟨hsym, hsv, hpi_eq, hne_u, _⟩
          split at hmu
          next _ hs' => rw [hpsym] at hs'; cases hs'
          next s' idx' pi' hs' =>
            rw [hpsym] at hs'; cases hs'
            let idxE : Fin ((zipAlphabet Γ Δ P.Q).rank (enc v).symAt) :=
              idx.cast (by rw [hsym])
            have hact_pi : PI.delta ⟨(stk.map enc).length, by simp; omega⟩ (.sim q)
                (enc v).symAt (enc v).parentInfo
                (treeCoincMask (k + 1) (stk.map enc) (enc v)) = .down (.sim q') idxE := by
              dsimp only [PI, zipInnerTransducer, idxE]
              generalize hse : (enc v).symAt = s0 at hsym ⊢
              subst hsym; dsimp only
              rw [hpi_eq, ← hne_u, ← hmaskP, hfin]; subst hsv; rw [hact]; rfl
            have henc_nxt : enc v' = (enc v).moveDown idxE := by
              let jC : Fin ((zipAlphabet Γ Δ P.Q).rank
                  (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                    (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p)).symAt) :=
                idx.cast (by
                  change Γ.rank s = (zipAlphabet Γ Δ P.Q).rank
                    (hch0.symm ▸ p :
                      TreePos (chSub (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩))).symAt
                  rw [cast_treePos_symAt, hpsym])
              have h1 := graft_cast_moveDown subPos hsub
                (@TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p))
                jC (graft_cast_symAt subPos hsub _)
              let jP : Fin ((zipAlphabet Γ Δ P.Q).rank p.symAt) :=
                idx.cast (by rw [hpsym])
              have hlhs : enc v' = subPos.graft (hsub.symm ▸
                  @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                    (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩)
                    (hch0.symm ▸ p.moveDown jP)) := by
                dsimp only [enc, zipEncPos]; rw [hmu]
              rw [hlhs, moveDown_congr henc_cur idxE
                (jC.cast (by rw [graft_cast_symAt subPos hsub])) rfl]
              refine Eq.trans ?_ h1.symm
              congr 1; congr 1
              change @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) (hch0.symm ▸ p.moveDown jP) =
                @TreePos.child (zipAlphabet Γ Δ P.Q) (.subcall qC u.parentInfo) chSub
                  (zipSubChildIdx qC u.parentInfo ⟨0, by omega⟩) ((hch0.symm ▸ p).moveDown _)
              congr 1
              exact (cast_treePos_moveDown hch0.symm p jP (cast_treePos_symAt _ _)).symm
            exact ⟨m + 1, .down (by simp; omega) idxE hact_pi (henc_nxt ▸ hm)⟩
          next _ h2 => exact absurd hpsym (h2 s idx pi)
        | outNode _ => rw [hpsym] at hdelta_sim; exact False.elim hdelta_sim
        | subcall _ _ => rw [hpsym] at hdelta_sim; exact False.elim hdelta_sim
        | zipRoot => rw [hpsym] at hdelta_sim; exact False.elim hdelta_sim

end Papers.arxiv_2301_09234

end
