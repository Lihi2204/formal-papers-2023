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

public import Papers.arxiv_2301_09234.PebbleTree
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Huet-Zipper Tree Encoding for Pebble Tree Transducer Decomposition

This module builds the Huet-zipper intermediate ranked alphabet `zipAlphabet Γ Δ Q`, the upward
context tree `zipAbove` / `zipOfPos`, structural invariants `CopyTreeWF` and `ZipTreeWF`, and the
bijective position encoding `zipEnc` together with its injectivity and down/up movement laws. These
are used by `PebbleTreeDecomp.lean` to prove Theorem `thm:pebble-to-macro` (`main.tex:940-943`).

## Main definitions

* `Papers.arxiv_2301_09234.ZipSym`, `Papers.arxiv_2301_09234.zipAlphabet`: intermediate ranked
  alphabet for Huet-zipper skeletons.
* `Papers.arxiv_2301_09234.copyTree`, `Papers.arxiv_2301_09234.zipAbove`,
  `Papers.arxiv_2301_09234.zipOfPos`: copy and inverted-path Huet-zipper constructors.
* `Papers.arxiv_2301_09234.zipEnc`: position bijection mapping any `v : TreePos t` into
  `TreePos (zipAbove u z pInfo) ⊕ TreePos (copyTree u.subtreeAt)`.

## Main results

* `Papers.arxiv_2301_09234.zipOfPos_moveDown`: one-step zipper descent identity.
* `Papers.arxiv_2301_09234.zipEnc_sym_parent`, `Papers.arxiv_2301_09234.zipEnc_injective`,
  `Papers.arxiv_2301_09234.zipEnc_moveDown`, `Papers.arxiv_2301_09234.zipEnc_moveUp`:
  symbol, parent, injectivity, and movement correspondence for `zipEnc`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Huet-zipper intermediate alphabet `zipAlphabet Γ Δ Q` -/

/-- Symbols of the Huet-zipper intermediate ranked alphabet `zipAlphabet Γ Δ Q`. -/
inductive ZipSym (Γ Δ : RankedAlphabet.{0}) (Q : Type) : Type
  | outNode (d : Δ.Sym)
  | subcall (q : Q) (pInfo : ParentInfo Γ)
  | copyNode (s : Γ.Sym)
  | zipRoot
  | zipStep (p : Γ.Sym) (idx : Fin (Γ.rank p)) (pInfo : ParentInfo Γ)

/-- `Fintype` instance for `ZipSym Γ Δ Q`. -/
@[instance_reducible]
noncomputable def zipSymFintype (Γ Δ : RankedAlphabet.{0}) (Q : Type)
    [Fintype Q] : Fintype (ZipSym Γ Δ Q) := by
  classical
  exact Fintype.ofEquiv
    (Δ.Sym ⊕ (Q × ParentInfo Γ) ⊕ Γ.Sym ⊕ Fin 1 ⊕
      ((p : Γ.Sym) × Fin (Γ.rank p) × ParentInfo Γ))
    { toFun
        | .inl d => .outNode d
        | .inr (.inl (q, pi)) => .subcall q pi
        | .inr (.inr (.inl s)) => .copyNode s
        | .inr (.inr (.inr (.inl _))) => .zipRoot
        | .inr (.inr (.inr (.inr ⟨p, i, pi⟩))) => .zipStep p i pi
      invFun
        | .outNode d => .inl d
        | .subcall q pi => .inr (.inl (q, pi))
        | .copyNode s => .inr (.inr (.inl s))
        | .zipRoot => .inr (.inr (.inr (.inl 0)))
        | .zipStep p i pi => .inr (.inr (.inr (.inr ⟨p, i, pi⟩)))
      left_inv := fun x => by
        rcases x with _ | ⟨_, _⟩ | _ | x | ⟨_, _, _⟩
        · rfl
        · rfl
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subsingleton.elim _ _)
        · rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Intermediate ranked alphabet used in the Huet-zipper decomposition of `(k + 2)`-pebble tree
transducers. -/
noncomputable abbrev zipAlphabet (Γ Δ : RankedAlphabet.{0}) (Q : Type) [Fintype Q] :
    RankedAlphabet.{0} where
  Sym := ZipSym Γ Δ Q
  fintype := zipSymFintype Γ Δ Q
  decEq := Classical.decEq _
  rank
    | .outNode d => Δ.rank d
    | .subcall _ _ => 2 + Fintype.card Q
    | .copyNode s => Γ.rank s
    | .zipRoot => 0
    | .zipStep p _ _ => Γ.rank p

theorem zipAlphabet_rank_outNode {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] (d : Δ.Sym) :
    (zipAlphabet Γ Δ Q).rank (.outNode d) = Δ.rank d := rfl

theorem zipAlphabet_rank_subcall {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (q : Q) (pi : ParentInfo Γ) :
    (zipAlphabet Γ Δ Q).rank (.subcall q pi) = 2 + Fintype.card Q := rfl

theorem zipAlphabet_rank_copyNode {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] (s : Γ.Sym) :
    (zipAlphabet Γ Δ Q).rank (.copyNode s) = Γ.rank s := rfl

theorem zipAlphabet_rank_zipRoot {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    (zipAlphabet Γ Δ Q).rank .zipRoot = 0 := rfl

theorem zipAlphabet_rank_zipStep {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (p : Γ.Sym) (i : Fin (Γ.rank p)) (pi : ParentInfo Γ) :
    (zipAlphabet Γ Δ Q).rank (.zipStep p i pi) = Γ.rank p := rfl

/-- Direct relabeling of a `Γ`-tree into `.copyNode`-tagged nodes of `zipAlphabet Γ Δ Q`. -/
@[expose] noncomputable def copyTree {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    RankedTree Γ → RankedTree (zipAlphabet Γ Δ Q)
  | .node s ch => .node (.copyNode s) (fun i => copyTree (ch i))

theorem copyTree_node {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] (s : Γ.Sym)
    (ch : Fin (Γ.rank s) → RankedTree Γ) :
    copyTree (Δ := Δ) (Q := Q) (.node s ch) =
      .node (.copyNode s) (fun i => copyTree (ch i)) := rfl

/-- Inverted Huet-zipper context above position `u` with outer hole filled by `z` and root parent
tag `pInfo`. -/
@[expose] noncomputable def zipAbove {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    {t : RankedTree Γ} → TreePos t → RankedTree (zipAlphabet Γ Δ Q) →
      ParentInfo Γ → RankedTree (zipAlphabet Γ Δ Q)
  | _, .root, z, _ => z
  | .node s ch, .child i p, z, pInfo =>
    zipAbove p (.node (.zipStep s i pInfo) (fun j => if j = i then z else copyTree (ch j)))
      (some ⟨s, i⟩)

/-- Canonical Huet-zipper context strictly above position `pos` in a `Γ`-tree. -/
@[expose] noncomputable def zipOfPos {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (pos : TreePos t) : RankedTree (zipAlphabet Γ Δ Q) :=
  zipAbove pos (.node .zipRoot Fin.elim0) none

/-- Moving down from `pos` along child `j` prepends a `.zipStep` node to `zipAbove`. -/
theorem zipAbove_moveDown {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    ∀ {t : RankedTree Γ} (pos : TreePos t) (ch : Fin (Γ.rank pos.symAt) → RankedTree Γ),
      pos.subtreeAt = .node pos.symAt ch →
      ∀ (j : Fin (Γ.rank pos.symAt)) (z : RankedTree (zipAlphabet Γ Δ Q)) (pInfo : ParentInfo Γ),
        zipAbove (pos.moveDown j) z pInfo =
          .node (.zipStep pos.symAt j
            (match pos.parentInfo with | none => pInfo | some pi => some pi))
            (fun k => if k = j then zipAbove pos z pInfo else copyTree (ch k)) := by
  intro t pos
  induction pos with
  | @root t =>
    cases t with
    | node s ch' =>
      intro ch hsub j z pInfo
      cases hsub
      rfl
  | @child s ch0 i p ih =>
    intro ch hsub j z pInfo
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch0 k))
    have hrec := ih ch hsub j z' (some ⟨s, i⟩)
    change zipAbove (p.moveDown j) z' (some ⟨s, i⟩) = _
    rw [hrec]
    simp only [TreePos.parentInfo_child, zipAbove, z']
    cases p.parentInfo <;> rfl

/-- One-step descent identity for `zipOfPos`. -/
theorem zipOfPos_moveDown {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (pos : TreePos t) (ch : Fin (Γ.rank pos.symAt) → RankedTree Γ)
    (hsub : pos.subtreeAt = .node pos.symAt ch) (j : Fin (Γ.rank pos.symAt)) :
    zipOfPos (Δ := Δ) (Q := Q) (pos.moveDown j) =
      .node (.zipStep pos.symAt j pos.parentInfo)
        (fun k => if k = j then zipOfPos pos else copyTree (ch k)) := by
  have h := zipAbove_moveDown (Δ := Δ) (Q := Q) pos ch hsub j (.node .zipRoot Fin.elim0) none
  cases hpi : pos.parentInfo <;> rw [hpi] at h <;> simpa [zipOfPos, hpi] using h

/-! ## Structural invariants `CopyTreeWF` and `ZipTreeWF` -/

/-- Structural invariant for trees built purely from `.copyNode` symbols. -/
inductive CopyTreeWF {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    RankedTree (zipAlphabet Γ Δ Q) → Prop
  | copyNode (s : Γ.Sym) (ch : Fin (Γ.rank s) → RankedTree (zipAlphabet Γ Δ Q))
      (hch : ∀ i, CopyTreeWF (ch i)) : CopyTreeWF (.node (.copyNode s) ch)

/-- Structural invariant for inverted Huet-zipper context trees: a spine of `.zipStep` nodes ending
at `.zipRoot`, with `.copyNode` sibling subtrees off the spine. -/
inductive ZipTreeWF {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    RankedTree (zipAlphabet Γ Δ Q) → Prop
  | zipRoot (ch : Fin 0 → RankedTree (zipAlphabet Γ Δ Q)) : ZipTreeWF (.node .zipRoot ch)
  | zipStep (p : Γ.Sym) (idx : Fin (Γ.rank p)) (pi : ParentInfo Γ)
      (ch : Fin (Γ.rank p) → RankedTree (zipAlphabet Γ Δ Q))
      (hidx : ZipTreeWF (ch idx)) (hother : ∀ j, j ≠ idx → CopyTreeWF (ch j)) :
      ZipTreeWF (.node (.zipStep p idx pi) ch)

/-- Every `copyTree t` satisfies `CopyTreeWF`. -/
theorem copyTree_wf {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] (t : RankedTree Γ) :
    CopyTreeWF (copyTree (Δ := Δ) (Q := Q) t) := by
  induction t with
  | node s ch ih => exact .copyNode s _ ih

/-- Every `zipAbove u z pInfo` preserves `ZipTreeWF`. -/
theorem zipAbove_wf {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    ∀ {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q)),
      ZipTreeWF z → ∀ pInfo, ZipTreeWF (zipAbove u z pInfo) := by
  intro t u
  induction u with
  | root => intro z hz _; exact hz
  | child i u' ih =>
    intro z hz pInfo
    refine ih _ (.zipStep _ i pInfo _ (by simpa using hz) fun j hj => ?_) _
    simpa [hj] using copyTree_wf _

/-- Every `zipOfPos u` satisfies `ZipTreeWF`. -/
theorem zipOfPos_wf {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u : TreePos t) :
    ZipTreeWF (zipOfPos (Δ := Δ) (Q := Q) u) :=
  zipAbove_wf u (.node .zipRoot Fin.elim0) (.zipRoot Fin.elim0) none

/-- Every position in a `CopyTreeWF` tree carries a `.copyNode` symbol. -/
theorem copyTreeWF_symAt {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {z : RankedTree (zipAlphabet Γ Δ Q)} (hz : CopyTreeWF z) (p : TreePos z) :
    ∃ s : Γ.Sym, p.symAt = .copyNode s := by
  induction p with
  | root => cases hz with | copyNode s _ _ => exact ⟨s, rfl⟩
  | child i p ih =>
    cases hz with
    | copyNode s ch hch => exact ih (hch i)

/-- A `ZipTreeWF` tree contains no `.subcall` nodes. -/
theorem zipTreeWF_no_subcall {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {z : RankedTree (zipAlphabet Γ Δ Q)} (hz : ZipTreeWF z) (p : TreePos z) (q : Q)
    (pi : ParentInfo Γ) : p.symAt ≠ .subcall q pi := by
  induction p with
  | root =>
    cases hz with
    | zipRoot _ => intro h; cases h
    | zipStep _ _ _ _ _ _ => intro h; cases h
  | child i p ih =>
    cases hz with
    | zipRoot _ => exact Fin.elim0 i
    | zipStep s idx _ ch hidx hother =>
      by_cases hi : i = idx
      · exact ih (hi ▸ hidx)
      · rcases copyTreeWF_symAt (hother i hi) p with ⟨s', hs'⟩
        change p.symAt ≠ .subcall q pi
        rw [hs']; intro h; cases h

/-- A `CopyTreeWF` tree contains no `.subcall` nodes. -/
theorem copyTreeWF_no_subcall {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {z : RankedTree (zipAlphabet Γ Δ Q)} (hz : CopyTreeWF z) (p : TreePos z) (q : Q)
    (pi : ParentInfo Γ) : p.symAt ≠ .subcall q pi := by
  rcases copyTreeWF_symAt hz p with ⟨s, hs⟩
  rw [hs]; intro h; cases h

private theorem zipTreeWF_child_copy {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {z : RankedTree (zipAlphabet Γ Δ Q)} (hz : ZipTreeWF z) {p : TreePos z} {s : Γ.Sym}
    (hs : p.symAt = .copyNode s) (j : Fin (Γ.rank s)) :
    ∃ s', (p.moveDown (j.cast (by rw [hs]))).symAt = .copyNode s' := by
  induction p with
  | root =>
    cases hz with
    | zipRoot _ => cases hs
    | zipStep _ _ _ _ _ _ => cases hs
  | child i p ih =>
    cases hz with
    | zipRoot _ => exact Fin.elim0 i
    | zipStep p0 idx _ ch hidx hother =>
      by_cases hi : i = idx
      · exact ih (hi ▸ hidx) hs
      · exact copyTreeWF_symAt (hother i hi)
          (p.moveDown (j.cast (by rw [show p.symAt = .copyNode s from hs])))

private theorem zipTreeWF_child_zipStep_other {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {z : RankedTree (zipAlphabet Γ Δ Q)} (hz : ZipTreeWF z) {p : TreePos z} {s : Γ.Sym}
    {idx : Fin (Γ.rank s)} {pi : ParentInfo Γ} (hs : p.symAt = .zipStep s idx pi)
    {j : Fin (Γ.rank s)} (hji : j ≠ idx) :
    ∃ s', (p.moveDown (j.cast (by rw [hs]))).symAt = .copyNode s' := by
  induction p with
  | root =>
    cases hz with
    | zipRoot _ => cases hs
    | zipStep s0 idx0 pi0 ch hidx hother =>
      cases hs
      exact copyTreeWF_symAt (hother j hji) .root
  | child i p ih =>
    cases hz with
    | zipRoot _ => exact Fin.elim0 i
    | zipStep p0 idx0 _ ch hidx hother =>
      by_cases hi : i = idx0
      · exact ih (hi ▸ hidx) hs
      · rcases copyTreeWF_symAt (hother i hi) p with ⟨s', hs'⟩
        change p.symAt = .zipStep s idx pi at hs
        rw [hs'] at hs; cases hs

private theorem zipTreeWF_parent_of_zipStep {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {z : RankedTree (zipAlphabet Γ Δ Q)} (hz : ZipTreeWF z) {p q : TreePos z}
    (hup : p.moveUp = some q) {s : Γ.Sym} {idx : Fin (Γ.rank s)} {pi : ParentInfo Γ}
    (hs : p.symAt = .zipStep s idx pi) :
    ∃ (s' : Γ.Sym) (idx' : Fin (Γ.rank s')) (pi' : ParentInfo Γ)
      (hs' : q.symAt = .zipStep s' idx' pi'),
      p = q.moveDown (idx'.cast (by rw [hs'])) := by
  rcases TreePos.exists_moveDown_of_moveUp hup with ⟨j, rfl, hpi_drop⟩
  clear hup hpi_drop
  induction q with
  | root =>
    cases hz with
    | zipRoot _ => exact Fin.elim0 j
    | zipStep s' idx' pi' ch hidx hother =>
      by_cases hji : j = idx'
      · refine ⟨s', idx', pi', rfl, ?_⟩; congr 1
      · rcases copyTreeWF_symAt (hother j hji) .root with ⟨s0, hs0⟩
        change (TreePos.root (t := ch j)).symAt = .zipStep s idx pi at hs
        rw [hs0] at hs; cases hs
  | child i q ih =>
    cases hz with
    | zipRoot _ => exact Fin.elim0 i
    | zipStep p0 idx0 _ ch hidx hother =>
      by_cases hi : i = idx0
      · rcases ih (hi ▸ hidx) j hs with ⟨s', idx', pi', hs', hpeq⟩
        refine ⟨s', idx', pi', hs', ?_⟩
        change TreePos.child i (q.moveDown j) = TreePos.child i (q.moveDown _)
        rw [hpeq]
        rfl
      · rcases copyTreeWF_symAt (hother i hi) (q.moveDown j) with ⟨s0, hs0⟩
        change (q.moveDown j).symAt = .zipStep s idx pi at hs
        rw [hs0] at hs; cases hs

/-! ## Zipper position encoding `zipEnc` and its injectivity / movement laws -/

/-- Position transporter from `t` to `copyTree t`. -/
@[expose] noncomputable def copyPos {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    {t : RankedTree Γ} → TreePos t → TreePos (copyTree (Δ := Δ) (Q := Q) t)
  | .node _ _, .root => .root
  | .node _ _, .child i p => .child i (copyPos p)

/-- `copyPos` preserves the underlying `Γ`-symbol wrapped in `.copyNode`. -/
theorem copyPos_symAt {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (p : TreePos t) :
    (copyPos (Δ := Δ) (Q := Q) p).symAt = .copyNode p.symAt := by
  induction p with
  | @root t => cases t with | node s ch => rfl
  | child _ _ ih => exact ih

private theorem copyPos_root {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    (t : RankedTree Γ) : copyPos (Δ := Δ) (Q := Q) (TreePos.root (t := t)) = .root := by
  cases t; rfl

/-- `copyPos` commutes with `TreePos.moveDown`. -/
theorem copyPos_moveDown {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (p : TreePos t) (j : Fin (Γ.rank p.symAt)) :
    (copyPos (Δ := Δ) (Q := Q) p).moveDown (j.cast (by rw [copyPos_symAt])) =
      copyPos (p.moveDown j) := by
  induction p with
  | @root t =>
    cases t with
    | node s ch =>
      have h1 : copyPos (Δ := Δ) (Q := Q) ((TreePos.root (t := .node s ch)).moveDown j) =
          @TreePos.child (zipAlphabet Γ Δ Q) (.copyNode s) (fun k => copyTree (ch k)) j
            (copyPos (TreePos.root (t := ch j))) := rfl
      have h2 : @TreePos.child (zipAlphabet Γ Δ Q) (.copyNode s) (fun k => copyTree (ch k)) j
            (copyPos (TreePos.root (t := ch j))) =
          @TreePos.child (zipAlphabet Γ Δ Q) (.copyNode s) (fun k => copyTree (ch k)) j
            TreePos.root :=
        congrArg _ (copyPos_root (ch j))
      exact (h1.trans h2).symm
  | @child s ch i p ih =>
    exact congrArg
      (@TreePos.child (zipAlphabet Γ Δ Q) (.copyNode s) (fun k => copyTree (ch k)) i)
      (ih j)

/-- `copyPos` commutes with `TreePos.moveUp`. -/
theorem copyPos_moveUp {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} {p q : TreePos t} (h : p.moveUp = some q) :
    (copyPos (Δ := Δ) (Q := Q) p).moveUp = some (copyPos q) := by
  rcases TreePos.exists_moveDown_of_moveUp h with ⟨j, rfl, _⟩
  rw [← copyPos_moveDown q j, TreePos.moveUp_moveDown]

/-- `copyPos` is injective. -/
theorem copyPos_injective {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} {p q : TreePos t}
    (h : copyPos (Δ := Δ) (Q := Q) p = copyPos q) : p = q := by
  induction p with
  | @root t =>
    cases t with
    | node s ch => cases q with | root => rfl | child _ _ => cases h
  | child i p ih =>
    cases q with
    | root => cases h
    | child j q =>
      injection h with _ _ hij hp
      subst hij
      exact congrArg (TreePos.child i) (ih (eq_of_heq hp))

private theorem graft_cast_subtreeAt {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) :
    (p.graft (h.symm ▸ q)).subtreeAt = q.subtreeAt := by
  rw [TreePos.graft_subtreeAt]; cases h; rfl

private theorem graft_cast_symAt {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) :
    (p.graft (h.symm ▸ q)).symAt = q.symAt := by
  rw [TreePos.graft_symAt]; cases h; rfl

private theorem graft_cast_parentInfo_of_some {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) {pi : (s : Γ.Sym) × Fin (Γ.rank s)}
    (hq : q.parentInfo = some pi) :
    (p.graft (h.symm ▸ q)).parentInfo = some pi := by
  apply p.graft_parentInfo_of_some
  cases h; exact hq

private theorem moveDown_of_subtreeAt_eq {Γ : RankedAlphabet.{0}} {t : RankedTree Γ}
    (p : TreePos t) {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ}
    (hsub : p.subtreeAt = .node s ch) (i : Fin (Γ.rank s)) (hsym : p.symAt = s) :
    p.moveDown (i.cast (by rw [hsym])) = p.graft (hsub.symm ▸ TreePos.child i .root) := by
  induction p with
  | @root t => cases hsub; rfl
  | child j p ih => exact congrArg (TreePos.child j) (ih hsub hsym)

private theorem graft_cast_moveDown {Γ : RankedAlphabet.{0}} {t u : RankedTree Γ}
    (p : TreePos t) (h : p.subtreeAt = u) (q : TreePos u) (j : Fin (Γ.rank q.symAt))
    (hsym : (p.graft (h.symm ▸ q)).symAt = q.symAt) :
    (p.graft (h.symm ▸ q)).moveDown (j.cast (by rw [hsym])) = p.graft (h.symm ▸ q.moveDown j) := by
  induction p with
  | @root t => cases h; rfl
  | child k p ih => exact congrArg (TreePos.child k) (ih h hsym)

private theorem sigma_mk_fin_cast {α : Type*} {r : α → ℕ} {a₁ a₂ : α} (h : a₁ = a₂)
    (hr : r a₂ = r a₁) (j : Fin (r a₂)) :
    (⟨a₁, j.cast hr⟩ : (a : α) × Fin (r a)) = ⟨a₂, j⟩ := by
  subst h; rfl

private theorem ite_eq_of_eq {α : Sort*} {β : Type*} [DecidableEq β] {x y : β} (h : x = y)
    (a b : α) : (if x = y then a else b) = a := by
  simp [h]

private theorem ite_eq_of_ne {α : Sort*} {β : Type*} [DecidableEq β] {x y : β} (h : x ≠ y)
    (a b : α) : (if x = y then a else b) = b := by
  simp [h]

private theorem cast_treePos_eq {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ} (h : t₁ = t₂)
    {a b : TreePos t₁} (heq : (h ▸ a : TreePos t₂) = (h ▸ b)) : a = b := by
  cases h; exact heq

private theorem cast_treePos_root {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ} (h : t₁ = t₂) :
    (h ▸ (TreePos.root (t := t₁)) : TreePos t₂) = .root := by
  cases h; rfl

private theorem cast_treePos_parentInfo {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (a : TreePos t₁) : (h ▸ a : TreePos t₂).parentInfo = a.parentInfo := by
  cases h; rfl

private theorem cast_treePos_symAt {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (a : TreePos t₁) : (h ▸ a : TreePos t₂).symAt = a.symAt := by
  cases h; rfl

private theorem cast_treePos_moveDown {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (a : TreePos t₁) (j : Fin (Γ.rank a.symAt))
    (hsym : (h ▸ a : TreePos t₂).symAt = a.symAt) :
    (h ▸ a : TreePos t₂).moveDown (j.cast (by rw [hsym])) = (h ▸ a.moveDown j : TreePos t₂) := by
  cases h; rfl

private theorem cast_treePos_root_graft {Γ : RankedAlphabet.{0}} {t₁ t₂ : RankedTree Γ}
    (h : t₁ = t₂) (h' : (h ▸ TreePos.root : TreePos t₂).subtreeAt = t₁) (q : TreePos t₁) :
    (h ▸ TreePos.root : TreePos t₂).graft (h'.symm ▸ q) = (h ▸ q : TreePos t₂) := by
  cases h; rfl

private theorem symAt_of_subtreeAt_eq {Γ : RankedAlphabet.{0}} {t : RankedTree Γ} (p : TreePos t)
    {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ} (h : p.subtreeAt = .node s ch) :
    p.symAt = s := by
  rcases p.subtreeAt_eq_node with ⟨_, h'⟩
  rw [h] at h'; cases h'; rfl

/-- Position of the outer hole `z` inside `zipAbove u z pInfo`, bundled with its subtree proof. -/
private noncomputable def zipHolePosAux {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    {t : RankedTree Γ} → (u : TreePos t) →
      (z : RankedTree (zipAlphabet Γ Δ Q)) → (pInfo : ParentInfo Γ) →
      { p : TreePos (zipAbove u z pInfo) // p.subtreeAt = z }
  | _, .root, _, _ => ⟨.root, rfl⟩
  | .node s ch, .child i u', z, pInfo =>
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun j => if j = i then z else copyTree (ch j))
    let recRes := zipHolePosAux u' z' (some ⟨s, i⟩)
    let q : TreePos z' :=
      TreePos.child i ((ite_eq_of_eq (rfl : i = i) z (copyTree (ch i))).symm ▸ .root)
    ⟨recRes.1.graft (recRes.2.symm ▸ q), by
      have h1 := graft_cast_subtreeAt recRes.1 recRes.2 q
      change (recRes.1.graft (recRes.2.symm ▸ q)).subtreeAt = z
      rw [h1]
      simp only [q, TreePos.subtreeAt_child]
      rw [cast_treePos_root]
      simp [TreePos.subtreeAt_root]⟩

/-- Position of the outer hole `z` inside `zipAbove u z pInfo`. -/
private noncomputable def zipHolePos {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
    (pInfo : ParentInfo Γ) : TreePos (zipAbove u z pInfo) :=
  (zipHolePosAux u z pInfo).1

private theorem zipHolePos_subtree {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
    (pInfo : ParentInfo Γ) : (zipHolePos u z pInfo).subtreeAt = z :=
  (zipHolePosAux u z pInfo).2

/-- Encoding of an arbitrary position `v : TreePos t` into either the inverted zipper context
`zipAbove u z pInfo` (`.inl`) or the copied subtree `copyTree u.subtreeAt` (`.inr`). -/
noncomputable def zipEnc {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    {t : RankedTree Γ} → (u v : TreePos t) →
      (z : RankedTree (zipAlphabet Γ Δ Q)) → (pInfo : ParentInfo Γ) →
      TreePos (zipAbove u z pInfo) ⊕ TreePos (copyTree (Δ := Δ) (Q := Q) u.subtreeAt)
  | .node _ _, .root, v, _, _ => .inr (copyPos v)
  | .node s ch, .child i u', .root, z, pInfo =>
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun j => if j = i then z else copyTree (ch j))
    .inl (zipHolePos u' z' (some ⟨s, i⟩))
  | .node s ch, .child i u', .child j v', z, pInfo =>
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    if hji : j = i then
      zipEnc u' (hji ▸ v') z' (some ⟨s, i⟩)
    else
      .inl ((zipHolePos u' z' (some ⟨s, i⟩)).graft
        ((zipHolePos_subtree u' z' (some ⟨s, i⟩)).symm ▸
          TreePos.child j ((ite_eq_of_ne hji z (copyTree (ch j))).symm ▸ copyPos v')))

private theorem zipEnc_child_root_eq {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (u' : TreePos (ch i))
    (z : RankedTree (zipAlphabet Γ Δ Q)) (pInfo : ParentInfo Γ) :
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    zipEnc (.child i u') .root z pInfo = .inl (zipHolePos u' z' (some ⟨s, i⟩)) := rfl

private theorem zipEnc_child_child_eq {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (u' : TreePos (ch i))
    (j : Fin (Γ.rank s)) (v' : TreePos (ch j))
    (z : RankedTree (zipAlphabet Γ Δ Q)) (pInfo : ParentInfo Γ) :
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    zipEnc (.child i u') (.child j v') z pInfo =
      if hji : j = i then
        zipEnc u' (hji ▸ v') z' (some ⟨s, i⟩)
      else
        .inl ((zipHolePos u' z' (some ⟨s, i⟩)).graft
          ((zipHolePos_subtree u' z' (some ⟨s, i⟩)).symm ▸
            TreePos.child j ((ite_eq_of_ne hji z (copyTree (ch j))).symm ▸ copyPos v'))) := rfl

/-- `zipEnc` maps `u` itself to the root of the copied subtree `copyTree u.subtreeAt`. -/
theorem zipEnc_self {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
    (pInfo : ParentInfo Γ) : zipEnc u u z pInfo = .inr .root := by
  induction u generalizing z pInfo with
  | @root t => cases t with | node _ _ => rfl
  | child i u' ih =>
    rw [zipEnc_child_child_eq]
    simp only [↓reduceDIte]
    exact ih _ _

/-- Underlying `Γ`-symbol carried by a `.copyNode` or `.zipStep` symbol. -/
@[expose] def zipSymOf {Γ Δ : RankedAlphabet.{0}} {Q : Type} :
    ZipSym Γ Δ Q → Option Γ.Sym
  | .copyNode s => some s
  | .zipStep p _ _ => some p
  | _ => none

private theorem zipHolePos_moveDown_eq {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {s : Γ.Sym} {ch : Fin (Γ.rank s) → RankedTree Γ} {i : Fin (Γ.rank s)}
    (u' : TreePos (ch i)) (z : RankedTree (zipAlphabet Γ Δ Q)) (pInfo : ParentInfo Γ) :
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    have hsym : (zipHolePos u' z' (some ⟨s, i⟩)).symAt = .zipStep s i pInfo :=
      symAt_of_subtreeAt_eq _ (zipHolePos_subtree u' z' (some ⟨s, i⟩))
    (zipHolePos u' z' (some ⟨s, i⟩)).moveDown (i.cast (by rw [hsym])) =
      zipHolePos (.child i u') z pInfo := by
  intro z' hsym
  have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
  have h1 := moveDown_of_subtreeAt_eq (zipHolePos u' z' (some ⟨s, i⟩)) hsub i hsym
  simpa only [zipHolePos, zipHolePosAux, cast_treePos_root] using h1

/-- The root position `.root` is never encoded by `zipEnc` to a `.copyNode` inside the zipper
context. -/
theorem zipEnc_root_symAt_ne_copyNode {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q)) (pi : ParentInfo Γ)
    {p : TreePos (zipAbove u z pi)} (h : zipEnc u .root z pi = .inl p) (s : Γ.Sym) :
    p.symAt ≠ .copyNode s := by
  cases u with
  | @root t =>
    cases t with | node _ _ => simp [zipEnc] at h
  | @child s'' ch'' k u'' =>
    let z'' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s'' k pi) (fun m => if m = k then z else copyTree (ch'' m))
    rw [zipEnc_child_root_eq] at h
    cases h
    have hs_step : (zipHolePos u'' z'' (some ⟨s'', k⟩)).symAt = .zipStep s'' k pi :=
      symAt_of_subtreeAt_eq _ (zipHolePos_subtree u'' z'' (some ⟨s'', k⟩))
    change (zipHolePos u'' z'' (some ⟨s'', k⟩)).symAt ≠ .copyNode s
    rw [hs_step]
    intro hc; cases hc

private theorem zipHolePos_moveUp_eq {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q)) (pi : ParentInfo Γ) :
    ((zipHolePos u z pi).moveUp = none → zipEnc u .root z pi = .inr .root) ∧
    (∀ p', (zipHolePos u z pi).moveUp = some p' → zipEnc u .root z pi = .inl p') := by
  cases u with
  | @root t =>
    have hmu : (zipHolePos (t := t) .root z pi).moveUp = none := rfl
    refine ⟨fun _ => zipEnc_self (TreePos.root (t := t)) z pi, fun p' h => ?_⟩
    rw [hmu] at h; cases h
  | @child s'' ch'' k u'' =>
    let z'' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s'' k pi) (fun m => if m = k then z else copyTree (ch'' m))
    have hup := zipHolePos_moveDown_eq u'' z pi
    have hmu : (zipHolePos (.child k u'') z pi).moveUp =
        some (zipHolePos u'' z'' (some ⟨s'', k⟩)) := by
      have h1 := TreePos.moveUp_moveDown (zipHolePos u'' z'' (some ⟨s'', k⟩)) (k.cast (by
        rw [symAt_of_subtreeAt_eq _ (zipHolePos_subtree u'' z'' (some ⟨s'', k⟩))]))
      dsimp only [z''] at h1
      dsimp only at hup
      rw [hup] at h1
      exact h1
    refine ⟨fun h => (by rw [hmu] at h; cases h), fun p' h => ?_⟩
    rw [hmu] at h
    cases h
    rw [zipEnc_child_root_eq]

/-- Symbol and parent-information correspondence for `zipEnc u v z pInfo`. -/
theorem zipEnc_sym_parent {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    ∀ {t : RankedTree Γ} (u v : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
      (pInfo : ParentInfo Γ),
      match zipEnc u v z pInfo with
      | .inl p =>
        zipSymOf p.symAt = some v.symAt ∧
        (match p.symAt with
          | .copyNode _ => True
          | .zipStep _ _ pi => pi = (match v.parentInfo with | none => pInfo | some x => some x)
          | _ => False) ∧
        (match v.parentInfo with
          | none => True
          | some x =>
            match p.symAt with
            | .copyNode _ =>
              match p.parentInfo with
              | some ⟨.copyNode s', j⟩ => x = ⟨s', j⟩
              | some ⟨.zipStep s' _ _, j⟩ => x = ⟨s', j⟩
              | _ => False
            | .zipStep _ _ pi => pi = some x
            | _ => False)
      | .inr p =>
        p.symAt = .copyNode v.symAt ∧
        (p = .root ↔ v = u) ∧
        (match p.parentInfo with
          | none => v = u
          | some ⟨.copyNode s', j⟩ => v.parentInfo = some ⟨s', j⟩
          | _ => False) := by
  intro t u
  induction u with
  | @root t =>
    cases t with
    | node s ch =>
      intro v z pInfo
      dsimp only [zipEnc]
      refine ⟨copyPos_symAt v, ?_, ?_⟩
      · cases v with
        | root => exact ⟨fun _ => rfl, fun _ => rfl⟩
        | child _ _ => constructor <;> (intro h; cases h)
      · change match (copyPos (Δ := Δ) (Q := Q) v).parentInfo with
          | none => v = .root
          | some ⟨.copyNode s', j⟩ => v.parentInfo = some ⟨s', j⟩
          | _ => False
        cases hpi : (copyPos (Δ := Δ) (Q := Q) v).parentInfo with
        | none =>
          have hroot := TreePos.eq_root_of_parentInfo_none hpi
          cases v with
          | root => rfl
          | child _ _ => cases hroot
        | some pi =>
          cases hup : (copyPos (Δ := Δ) (Q := Q) v).moveUp with
          | none =>
            have := (TreePos.moveUp_eq_none_iff _).1 hup
            rw [this] at hpi; cases hpi
          | some pq =>
            rcases TreePos.exists_moveDown_of_moveUp hup with ⟨j, hj, hpi'⟩
            rw [hpi] at hpi'; cases hpi'
            cases hvup : v.moveUp with
            | none =>
              have hr := TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff v).1 hvup)
              subst hr; cases hup
            | some q =>
              have hcm := copyPos_moveUp (Δ := Δ) (Q := Q) hvup
              rw [hup] at hcm; cases hcm
              rcases TreePos.exists_moveDown_of_moveUp hvup with ⟨j', hj', hvpi⟩
              have hcm2 : copyPos (Δ := Δ) (Q := Q) (q.moveDown j') =
                  (copyPos q).moveDown (j'.cast (by rw [copyPos_symAt])) :=
                (copyPos_moveDown q j').symm
              rw [← hj', hj] at hcm2
              have hsym : (copyPos (Δ := Δ) (Q := Q) q).symAt = .copyNode q.symAt := copyPos_symAt q
              have hj_eq : j = j'.cast (by rw [hsym]) := TreePos.moveDown_injective hcm2
              subst hj_eq
              have hpi_eq : (⟨(copyPos (Δ := Δ) (Q := Q) q).symAt,
                  j'.cast (by rw [hsym])⟩ :
                  (x : (zipAlphabet Γ Δ Q).Sym) × Fin ((zipAlphabet Γ Δ Q).rank x)) =
                  ⟨.copyNode q.symAt, j'⟩ :=
                sigma_mk_fin_cast (r := (zipAlphabet Γ Δ Q).rank) hsym _ j'
              rw [hpi_eq]
              exact hvpi
  | @child s ch i u' ih =>
    intro v z pInfo
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    dsimp only [zipAbove]
    cases v with
    | root =>
      rw [zipEnc_child_root_eq]
      dsimp only
      have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
      have hsym : (zipHolePos u' z' (some ⟨s, i⟩)).symAt = .zipStep s i pInfo :=
        symAt_of_subtreeAt_eq _ hsub
      rw [hsym]
      exact ⟨rfl, rfl, trivial⟩
    | child j v' =>
      rw [zipEnc_child_child_eq]
      dsimp only
      split_ifs with hji
      · subst hji
        have hrec := ih v' z' (some ⟨s, j⟩)
        cases hres : zipEnc u' v' z' (some ⟨s, j⟩) with
        | inl p =>
          rw [hres] at hrec
          dsimp only at hrec ⊢
          rcases hrec with ⟨hs1, hs2, hs3⟩
          refine ⟨hs1, ?_, ?_⟩
          · cases hvp : v'.parentInfo with
            | none =>
              rw [hvp] at hs2
              cases hp : p.symAt <;> simp only [TreePos.parentInfo_child, hvp, hp] at hs2 ⊢
              exact hs2
            | some x =>
              rw [hvp] at hs2
              cases hp : p.symAt <;> simp only [TreePos.parentInfo_child, hvp, hp] at hs2 ⊢
              exact hs2
          · cases hvp : v'.parentInfo with
            | none =>
              have hvroot := TreePos.eq_root_of_parentInfo_none hvp
              subst hvroot
              simp only [TreePos.parentInfo_child_root]
              cases hpsym : p.symAt with
              | copyNode s_c =>
                exact absurd hpsym (zipEnc_root_symAt_ne_copyNode u' z' (some ⟨s, j⟩) hres s_c)
              | zipStep _ _ pi'' =>
                rw [hpsym, hvp] at hs2
                exact hs2
              | outNode _ => rw [hpsym] at hs2; exact False.elim hs2
              | subcall _ _ => rw [hpsym] at hs2; exact False.elim hs2
              | zipRoot => rw [hpsym] at hs2; exact False.elim hs2
            | some x =>
              rw [hvp] at hs3
              cases hp : p.symAt <;>
                simp only [TreePos.parentInfo_child, hvp, hp] at hs3 ⊢ <;> exact hs3
        | inr p =>
          rw [hres] at hrec
          dsimp only at hrec ⊢
          rcases hrec with ⟨hs1, hs2, hs3⟩
          refine ⟨hs1, ⟨fun hr => congrArg _ (hs2.1 hr), fun heq => hs2.2 (by
            cases heq; rfl)⟩, ?_⟩
          change match p.parentInfo with
            | none => TreePos.child j v' = TreePos.child j u'
            | some ⟨.copyNode s', j'⟩ => (TreePos.child j v').parentInfo = some ⟨s', j'⟩
            | _ => False
          cases hpi : p.parentInfo with
          | none =>
            rw [hpi] at hs3; exact congrArg (TreePos.child j) hs3
          | some pi =>
            rw [hpi] at hs3
            cases pi with
            | mk sym idx =>
              cases sym with
              | copyNode s'' =>
                change (match v'.parentInfo with
                  | none => some (⟨s, j⟩ : (x : Γ.Sym) × Fin (Γ.rank x))
                  | some y => some y) = some ⟨s'', idx⟩
                rw [hs3]
              | outNode _ => exact False.elim hs3
              | subcall _ _ => exact False.elim hs3
              | zipRoot => exact False.elim hs3
              | zipStep _ _ _ => exact False.elim hs3
      · dsimp only
        have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
        let pHole := zipHolePos u' z' (some ⟨s, i⟩)
        let qSub0 : TreePos z' :=
          TreePos.child j ((ite_eq_of_ne hji z (copyTree (ch j))).symm ▸ copyPos v')
        have hsym_q0 : qSub0.symAt = .copyNode v'.symAt := by
          change ((ite_eq_of_ne hji z (copyTree (ch j))).symm ▸ copyPos (Δ := Δ) (Q := Q) v' :
            TreePos (if j = i then z else copyTree (ch j))).symAt = .copyNode v'.symAt
          rw [cast_treePos_symAt]
          exact copyPos_symAt v'
        have hsym : (pHole.graft (hsub.symm ▸ qSub0)).symAt = .copyNode v'.symAt :=
          (graft_cast_symAt pHole hsub qSub0).trans hsym_q0
        change zipSymOf (pHole.graft (hsub.symm ▸ qSub0)).symAt = _ ∧ _ ∧ _
        rw [hsym]
        refine ⟨rfl, trivial, ?_⟩
        cases hvp : v'.parentInfo with
        | none =>
          have hvroot := TreePos.eq_root_of_parentInfo_none hvp
          subst hvroot
          have hpi_q0 : qSub0.parentInfo = some ⟨.zipStep s i pInfo, j⟩ := by
            simp only [qSub0, TreePos.parentInfo_child, cast_treePos_parentInfo, copyPos_root,
              TreePos.parentInfo_root]
          rw [graft_cast_parentInfo_of_some pHole hsub qSub0 hpi_q0]
          simp [TreePos.parentInfo_child_root]
        | some x =>
          have hvup : ∃ q, v'.moveUp = some q := by
            cases h : v'.moveUp with
            | none => rw [(TreePos.moveUp_eq_none_iff v').1 h] at hvp; cases hvp
            | some q => exact ⟨q, rfl⟩
          rcases hvup with ⟨q, hqup⟩
          rcases TreePos.exists_moveDown_of_moveUp hqup with ⟨m, hm, hvpi⟩
          rw [hvp] at hvpi; cases hvpi
          have hcm := copyPos_moveUp (Δ := Δ) (Q := Q) hqup
          rcases TreePos.exists_moveDown_of_moveUp hcm with ⟨m', hm', hcm_pi⟩
          have hsym_cq : (copyPos (Δ := Δ) (Q := Q) q).symAt = .copyNode q.symAt := copyPos_symAt q
          have hcm2 : copyPos (Δ := Δ) (Q := Q) (q.moveDown m) =
              (copyPos q).moveDown (m.cast (by rw [hsym_cq])) := (copyPos_moveDown q m).symm
          rw [← hm, hm'] at hcm2
          have hm_eq : m' = m.cast (by rw [hsym_cq]) := TreePos.moveDown_injective hcm2
          have hcp_pi : (copyPos (Δ := Δ) (Q := Q) v').parentInfo =
              some ⟨.copyNode q.symAt, m⟩ := by
            subst hm_eq
            rw [hcm_pi]
            congr 1
            exact sigma_mk_fin_cast (r := (zipAlphabet Γ Δ Q).rank) hsym_cq _ m
          have hpi_q0 : qSub0.parentInfo = some ⟨.copyNode q.symAt, m⟩ := by
            simp only [qSub0, TreePos.parentInfo_child, cast_treePos_parentInfo, hcp_pi]
          rw [graft_cast_parentInfo_of_some pHole hsub qSub0 hpi_q0]
          simp [TreePos.parentInfo_child, hvp]

/-- `zipEnc u · z pInfo` is injective in the target position `v`. -/
theorem zipEnc_injective {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    ∀ {t : RankedTree Γ} (u : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
      (pInfo : ParentInfo Γ) {v₁ v₂ : TreePos t},
      zipEnc u v₁ z pInfo = zipEnc u v₂ z pInfo → v₁ = v₂ := by
  intro t u
  induction u with
  | @root t =>
    cases t with
    | node s ch =>
      intro z pInfo v₁ v₂ h
      exact copyPos_injective (Sum.inr.inj h)
  | @child s ch i u' ih =>
    intro z pInfo v₁ v₂ h
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    have hnot_in_hole : ∀ {s0 : RankedTree Γ} (u0 v0 : TreePos s0)
        (z0 : RankedTree (zipAlphabet Γ Δ Q)) (pi0 : ParentInfo Γ)
        (p0 : TreePos (zipAbove u0 z0 pi0)),
        zipEnc u0 v0 z0 pi0 = .inl p0 →
        ∀ (q0 : TreePos z0),
          p0 ≠ (zipHolePos u0 z0 pi0).graft ((zipHolePos_subtree u0 z0 pi0).symm ▸ q0) := by
      intro s0 u0
      induction u0 with
      | @root s0 => cases s0 with | node _ _ => intro v0 z0 pi0 p0 heq; simp [zipEnc] at heq
      | @child s0 ch0 i0 u0' ih0 =>
        intro v0 z0 pi0 p0 heq q0 hcontra
        let z0' : RankedTree (zipAlphabet Γ Δ Q) :=
          .node (.zipStep s0 i0 pi0) (fun k => if k = i0 then z0 else copyTree (ch0 k))
        have hhole_eq : (zipHolePos (.child i0 u0') z0 pi0).graft
            ((zipHolePos_subtree (.child i0 u0') z0 pi0).symm ▸ q0) =
            (zipHolePos u0' z0' (some ⟨s0, i0⟩)).graft
              ((zipHolePos_subtree u0' z0' (some ⟨s0, i0⟩)).symm ▸
                TreePos.child i0
                  ((ite_eq_of_eq (rfl : i0 = i0) z0 (copyTree (ch0 i0))).symm ▸ q0)) := by
          have hsub := zipHolePos_subtree u0' z0' (some ⟨s0, i0⟩)
          have hsub2 := zipHolePos_subtree (.child i0 u0') z0 pi0
          have hcomp : ∀ {tA tB tC : RankedTree (zipAlphabet Γ Δ Q)}
              (a : TreePos tA) (ha : a.subtreeAt = tB) (b : TreePos tB)
              (hb : b.subtreeAt = tC) (hab : (a.graft (ha.symm ▸ b)).subtreeAt = tC)
              (c : TreePos tC),
              (a.graft (ha.symm ▸ b)).graft (hab.symm ▸ c) =
                a.graft (ha.symm ▸ b.graft (hb.symm ▸ c)) := by
            intro tA tB tC a ha b hb hab c
            induction a with
            | @root tA => cases ha; cases hb; rfl
            | child k a' iha => exact congrArg (TreePos.child k) (iha ha hab)
          let b0 : TreePos z0' :=
            TreePos.child i0
              ((ite_eq_of_eq (rfl : i0 = i0) z0 (copyTree (ch0 i0))).symm ▸ TreePos.root)
          have hb : b0.subtreeAt = z0 := by
            simp only [b0, TreePos.subtreeAt_child]
            rw [cast_treePos_root]; simp [TreePos.subtreeAt_root]
          have hstep := hcomp (zipHolePos u0' z0' (some ⟨s0, i0⟩)) hsub b0 hb hsub2 q0
          refine hstep.trans ?_
          congr 1; congr 1
          change @TreePos.child (zipAlphabet Γ Δ Q) (.zipStep s0 i0 pi0)
              (fun k => if k = i0 then z0 else copyTree (ch0 k)) i0
              (((ite_eq_of_eq (rfl : i0 = i0) z0 (copyTree (ch0 i0))).symm ▸
                (TreePos.root (t := z0))).graft (hb.symm ▸ q0)) =
            @TreePos.child (zipAlphabet Γ Δ Q) (.zipStep s0 i0 pi0)
              (fun k => if k = i0 then z0 else copyTree (ch0 k)) i0
              ((ite_eq_of_eq (rfl : i0 = i0) z0 (copyTree (ch0 i0))).symm ▸ q0)
          congr 1
          exact cast_treePos_root_graft (ite_eq_of_eq (rfl : i0 = i0) z0 (copyTree (ch0 i0))).symm
            hb q0
        rw [hhole_eq] at hcontra
        cases v0 with
        | root =>
          rw [zipEnc_child_root_eq] at heq
          cases heq
          have hsub := zipHolePos_subtree u0' z0' (some ⟨s0, i0⟩)
          have h1 : (zipHolePos u0' z0' (some ⟨s0, i0⟩)).graft (hsub.symm ▸ TreePos.root) =
              (zipHolePos u0' z0' (some ⟨s0, i0⟩)).graft
                (hsub.symm ▸ TreePos.child i0
                  ((ite_eq_of_eq (rfl : i0 = i0) z0 (copyTree (ch0 i0))).symm ▸ q0)) := by
            rw [cast_treePos_root, TreePos.graft_root]; exact hcontra
          have h2 := cast_treePos_eq hsub.symm (TreePos.graft_injective _ h1)
          cases h2
        | child j0 v0' =>
          rw [zipEnc_child_child_eq] at heq
          split_ifs at heq with hj0
          · subst hj0
            exact ih0 v0' z0' (some ⟨s0, j0⟩) p0 heq
              (TreePos.child j0
                ((ite_eq_of_eq (rfl : j0 = j0) z0 (copyTree (ch0 j0))).symm ▸ q0)) hcontra
          · cases heq
            have hsub := zipHolePos_subtree u0' z0' (some ⟨s0, i0⟩)
            have h2 := cast_treePos_eq hsub.symm (TreePos.graft_injective _ hcontra)
            injection h2 with _ _ hji _
            exact hj0 hji
    cases v₁ with
    | root =>
      cases v₂ with
      | root => rfl
      | child j₂ v₂' =>
        rw [zipEnc_child_root_eq, zipEnc_child_child_eq] at h
        split_ifs at h with hj₂
        · subst hj₂
          exact absurd (by rw [cast_treePos_root, TreePos.graft_root])
            (hnot_in_hole u' v₂' z' (some ⟨s, j₂⟩) _ h.symm TreePos.root)
        · have h1 := Sum.inl.inj h
          have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
          have h2 : (zipHolePos u' z' (some ⟨s, i⟩)).graft (hsub.symm ▸ TreePos.root) =
              (zipHolePos u' z' (some ⟨s, i⟩)).graft
                (hsub.symm ▸ TreePos.child j₂
                  ((ite_eq_of_ne hj₂ z (copyTree (ch j₂))).symm ▸ copyPos v₂')) := by
            rw [cast_treePos_root, TreePos.graft_root]; exact h1
          have h3 := cast_treePos_eq hsub.symm (TreePos.graft_injective _ h2)
          cases h3
    | child j₁ v₁' =>
      cases v₂ with
      | root =>
        rw [zipEnc_child_child_eq, zipEnc_child_root_eq] at h
        split_ifs at h with hj₁
        · subst hj₁
          exact absurd (by rw [cast_treePos_root, TreePos.graft_root])
            (hnot_in_hole u' v₁' z' (some ⟨s, j₁⟩) _ h TreePos.root)
        · have h1 := Sum.inl.inj h
          have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
          have h2 : (zipHolePos u' z' (some ⟨s, i⟩)).graft (hsub.symm ▸ TreePos.root) =
              (zipHolePos u' z' (some ⟨s, i⟩)).graft
                (hsub.symm ▸ TreePos.child j₁
                  ((ite_eq_of_ne hj₁ z (copyTree (ch j₁))).symm ▸ copyPos v₁')) := by
            rw [cast_treePos_root, TreePos.graft_root]; exact h1.symm
          have h3 := cast_treePos_eq hsub.symm (TreePos.graft_injective _ h2)
          cases h3
      | child j₂ v₂' =>
        rw [zipEnc_child_child_eq, zipEnc_child_child_eq] at h
        by_cases hj₁ : j₁ = i <;> by_cases hj₂ : j₂ = i
        · subst hj₁ hj₂
          simp only [↓reduceDIte] at h
          exact congrArg (TreePos.child _) (ih z' (some ⟨s, _⟩) h)
        · subst hj₁
          simp only [↓reduceDIte, hj₂] at h
          exact absurd rfl (hnot_in_hole u' v₁' z' (some ⟨s, j₁⟩) _ h
            (TreePos.child j₂ ((ite_eq_of_ne hj₂ z (copyTree (ch j₂))).symm ▸ copyPos v₂')))
        · subst hj₂
          simp only [↓reduceDIte, hj₁] at h
          exact absurd rfl (hnot_in_hole u' v₂' z' (some ⟨s, j₂⟩) _ h.symm
            (TreePos.child j₁ ((ite_eq_of_ne hj₁ z (copyTree (ch j₁))).symm ▸ copyPos v₁')))
        · simp only [hj₁, hj₂, ↓reduceDIte] at h
          have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
          have h1 := cast_treePos_eq hsub.symm (TreePos.graft_injective _ (Sum.inl.inj h))
          injection h1 with _ _ hj_eq hv_heq
          subst hj_eq
          have hv_eq := eq_of_heq hv_heq
          have hv_cp : copyPos (Δ := Δ) (Q := Q) v₁' = copyPos v₂' :=
            cast_treePos_eq (ite_eq_of_ne hj₁ z (copyTree (ch j₁))).symm hv_eq
          exact congrArg (TreePos.child j₁) (copyPos_injective hv_cp)

/-- Effect of moving down in `t` on the encoded zipper position `zipEnc u v z pInfo`. -/
theorem zipEnc_moveDown {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q] :
    ∀ {t : RankedTree Γ} (u v : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
      (pInfo : ParentInfo Γ) (j : Fin (Γ.rank v.symAt)),
      match h1 : zipEnc u v z pInfo with
      | .inr p =>
        zipEnc u (v.moveDown j) z pInfo =
          .inr (p.moveDown (j.cast (by
            have hs := zipEnc_sym_parent u v z pInfo
            rw [h1] at hs; rw [hs.1])))
      | .inl p =>
        match hsym : p.symAt with
        | .copyNode s =>
          zipEnc u (v.moveDown j) z pInfo =
            .inl (p.moveDown (j.cast (by
              have hs := zipEnc_sym_parent u v z pInfo
              rw [h1] at hs; dsimp only at hs; rw [hsym] at hs
              have hvs : s = v.symAt := Option.some.inj hs.1
              rw [hsym]; exact congrArg Γ.rank hvs.symm)))
        | .zipStep s idx _ =>
          if j.cast (by
              have hs := zipEnc_sym_parent u v z pInfo
              rw [h1] at hs; dsimp only at hs; rw [hsym] at hs
              exact congrArg Γ.rank (Option.some.inj hs.1).symm) = idx then
            match p.moveUp with
            | none => zipEnc u (v.moveDown j) z pInfo = .inr .root
            | some p' => zipEnc u (v.moveDown j) z pInfo = .inl p'
          else
            zipEnc u (v.moveDown j) z pInfo =
              .inl (p.moveDown (j.cast (by
                have hs := zipEnc_sym_parent u v z pInfo
                rw [h1] at hs; dsimp only at hs; rw [hsym] at hs
                have hvs : s = v.symAt := Option.some.inj hs.1
                rw [hsym]; exact congrArg Γ.rank hvs.symm)))
        | _ => True := by
  intro t u
  induction u with
  | @root t =>
    cases t with
    | node s ch =>
      intro v z pInfo j
      dsimp only [zipEnc]
      exact congrArg Sum.inr (copyPos_moveDown v j).symm
  | @child s ch i u' ih =>
    intro v z pInfo j
    let z' : RankedTree (zipAlphabet Γ Δ Q) :=
      .node (.zipStep s i pInfo) (fun k => if k = i then z else copyTree (ch k))
    dsimp only [zipAbove]
    cases v with
    | root =>
      have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
      have hsym : (zipHolePos u' z' (some ⟨s, i⟩)).symAt = .zipStep s i pInfo :=
        symAt_of_subtreeAt_eq _ hsub
      split
      next p h1 => rw [zipEnc_child_root_eq] at h1; cases h1
      next p h1 =>
        rw [zipEnc_child_root_eq] at h1
        cases h1
        split
        next s' hsym' => rw [hsym] at hsym'; cases hsym'
        next s' idx pi' hsym' =>
          rw [hsym] at hsym'; cases hsym'
          split_ifs with hji
          · change j = i at hji
            let j0 : Fin (Γ.rank s) := j
            have hj0 : j0 = i := hji
            subst hj0
            have hmd_root : zipEnc (.child j0 u') ((TreePos.root (t := .node s ch)).moveDown j)
                z pInfo = zipEnc u' .root z' (some ⟨s, j0⟩) := by
              change zipEnc (.child j0 u') (.child j0 .root) z pInfo = _
              rw [zipEnc_child_child_eq]; simp only [↓reduceDIte]; rfl
            have hmu := zipHolePos_moveUp_eq u' z' (some ⟨s, j0⟩)
            cases hmu' : (zipHolePos u' z' (some ⟨s, j0⟩)).moveUp with
            | none => rw [hmd_root]; exact hmu.1 hmu'
            | some p' => rw [hmd_root]; exact hmu.2 p' hmu'
          · change j ≠ i at hji
            let j0 : Fin (Γ.rank s) := j
            change zipEnc (.child i u') (.child j0 .root) z pInfo = _
            rw [zipEnc_child_child_eq]
            simp only [show j0 ≠ i from hji, ↓reduceDIte]
            congr 1
            have h1 := moveDown_of_subtreeAt_eq (zipHolePos u' z' (some ⟨s, i⟩)) hsub j0 hsym
            refine Eq.trans ?_ h1.symm
            congr 1
            have hcr : ((ite_eq_of_ne (show j0 ≠ i from hji) z (copyTree (ch j0))).symm ▸
                copyPos (Δ := Δ) (Q := Q) (TreePos.root (t := ch j0)) :
                TreePos (if j0 = i then z else copyTree (ch j0))) = TreePos.root := by
              rw [copyPos_root, cast_treePos_root]
            exact congrArg (fun (x : TreePos z') => (hsub.symm ▸ x))
              (congrArg (@TreePos.child (zipAlphabet Γ Δ Q) (.zipStep s i pInfo)
                (fun k => if k = i then z else copyTree (ch k)) j0) hcr)
        next _ _ => trivial
    | child m v' =>
      by_cases hmi : m = i
      · subst hmi
        have hrec := ih v' z' (some ⟨s, m⟩) j
        have hcur : zipEnc (.child m u') (.child m v') z pInfo = zipEnc u' v' z' (some ⟨s, m⟩) := by
          rw [zipEnc_child_child_eq]; simp only [↓reduceDIte]; rfl
        have hmd_eq : zipEnc (.child m u') ((TreePos.child m v').moveDown j) z pInfo =
            zipEnc u' (v'.moveDown j) z' (some ⟨s, m⟩) := by
          change zipEnc (.child m u') (.child m (v'.moveDown j)) z pInfo = _
          rw [zipEnc_child_child_eq]; simp only [↓reduceDIte]; rfl
        split
        next p h1 =>
          rw [hcur] at h1
          split at hrec
          next q hq => rw [h1] at hq; cases hq; rw [hmd_eq]; exact hrec
          next q hq => rw [h1] at hq; cases hq
        next p h1 =>
          rw [hcur] at h1
          split at hrec
          next q hq => rw [h1] at hq; cases hq
          next q hq =>
            rw [h1] at hq; cases hq
            split
            next s' hsym' =>
              split at hrec
              next s'' hsym'' =>
                rw [hsym'] at hsym''; cases hsym''
                rw [hmd_eq]; exact hrec
              next _ _ _ hsym'' => rw [hsym'] at hsym''; cases hsym''
              next h1 _ => exact absurd hsym' (h1 s')
            next s' idx pi' hsym' =>
              split at hrec
              next _ hsym'' => rw [hsym'] at hsym''; cases hsym''
              next s'' idx'' pi'' hsym'' =>
                rw [hsym'] at hsym''; cases hsym''
                split_ifs with hji
                · split_ifs at hrec with hji'
                  · split at hrec
                    next he1 =>
                      split
                      next _ => rw [hmd_eq]; exact hrec
                      next _ he2 => rw [he1] at he2; cases he2
                    next p1 he1 =>
                      split
                      next he2 => rw [he1] at he2; cases he2
                      next p2 he2 =>
                        have hpeq : some p1 = some p2 := he1.symm.trans he2
                        cases hpeq
                        rw [hmd_eq]; exact hrec
                  · exact absurd hji hji'
                · split_ifs at hrec with hji'
                  · exact absurd hji' hji
                  · rw [hmd_eq]; exact hrec
              next _ h2 => exact absurd hsym' (h2 s' idx pi')
            next _ _ => trivial
      · have hsub := zipHolePos_subtree u' z' (some ⟨s, i⟩)
        let pHole := zipHolePos u' z' (some ⟨s, i⟩)
        let qSub0 : TreePos z' :=
          TreePos.child m ((ite_eq_of_ne hmi z (copyTree (ch m))).symm ▸ copyPos v')
        have hsym_q0 : qSub0.symAt = .copyNode v'.symAt := by
          change ((ite_eq_of_ne hmi z (copyTree (ch m))).symm ▸ copyPos (Δ := Δ) (Q := Q) v' :
            TreePos (if m = i then z else copyTree (ch m))).symAt = .copyNode v'.symAt
          rw [cast_treePos_symAt]
          exact copyPos_symAt v'
        have hsym_q : (pHole.graft (hsub.symm ▸ qSub0)).symAt = .copyNode v'.symAt :=
          (graft_cast_symAt pHole hsub qSub0).trans hsym_q0
        have hcur : zipEnc (.child i u') (.child m v') z pInfo =
            .inl (pHole.graft (hsub.symm ▸ qSub0)) := by
          rw [zipEnc_child_child_eq]; simp only [hmi, ↓reduceDIte]; rfl
        split
        next p h1 => rw [hcur] at h1; cases h1
        next p h1 =>
          rw [hcur] at h1
          cases h1
          split
          next s' hsym' =>
            rw [hsym_q] at hsym'; cases hsym'
            change zipEnc (.child i u') (.child m (v'.moveDown j)) z pInfo = _
            rw [zipEnc_child_child_eq]; simp only [hmi, ↓reduceDIte]
            congr 1
            have hmd := graft_cast_moveDown pHole hsub qSub0
              (j.cast (by rw [hsym_q0]; rfl)) (graft_cast_symAt pHole hsub qSub0)
            refine Eq.trans ?_ hmd.symm
            congr 1; congr 1
            change @TreePos.child (zipAlphabet Γ Δ Q) (.zipStep s i pInfo)
                (fun k => if k = i then z else copyTree (ch k)) m
                ((ite_eq_of_ne hmi z (copyTree (ch m))).symm ▸ copyPos (v'.moveDown j)) =
              @TreePos.child (zipAlphabet Γ Δ Q) (.zipStep s i pInfo)
                (fun k => if k = i then z else copyTree (ch k)) m
                (((ite_eq_of_ne hmi z (copyTree (ch m))).symm ▸ copyPos v').moveDown _)
            congr 1
            rw [← copyPos_moveDown v' j]
            exact (cast_treePos_moveDown (ite_eq_of_ne hmi z (copyTree (ch m))).symm
              (copyPos v') (j.cast (by rw [copyPos_symAt]; rfl)) (cast_treePos_symAt _ _)).symm
          next s' idx pi' hsym' => rw [hsym_q] at hsym'; cases hsym'
          next _ _ => trivial

/-- Effect of moving up in `t` on the encoded zipper position `zipEnc u v z pInfo`. -/
theorem zipEnc_moveUp {Γ Δ : RankedAlphabet.{0}} {Q : Type} [Fintype Q]
    {t : RankedTree Γ} (u v v' : TreePos t) (z : RankedTree (zipAlphabet Γ Δ Q))
    (hz : ZipTreeWF z) (pInfo : ParentInfo Γ) (hup : v.moveUp = some v') :
    match zipEnc u v z pInfo with
    | .inr p =>
      match p.moveUp with
      | none => zipEnc u v' z pInfo = .inl .root
      | some p' => zipEnc u v' z pInfo = .inr p'
    | .inl p =>
      match hsym : p.symAt with
      | .copyNode _ =>
        match p.moveUp with
        | none => False
        | some p' => zipEnc u v' z pInfo = .inl p'
      | .zipStep s idx _ =>
        zipEnc u v' z pInfo = .inl (p.moveDown (idx.cast (by rw [hsym])))
      | _ => False := by
  have hwf : ZipTreeWF (zipAbove u z pInfo) := zipAbove_wf u z hz pInfo
  rcases TreePos.exists_moveDown_of_moveUp hup with ⟨j, rfl, _⟩
  have hmd := zipEnc_moveDown u v' z pInfo j
  generalize hres : zipEnc u (v'.moveDown j) z pInfo = res at hmd ⊢
  split at hmd
  next q h2 =>
    subst hmd
    simp only [TreePos.moveUp_moveDown, h2]
  next q h2 =>
    have hq_sp := zipEnc_sym_parent u v' z pInfo
    rw [h2] at hq_sp
    dsimp only at hq_sp
    split at hmd
    next s hqsym =>
      subst hmd
      have hvs : s = v'.symAt := by rw [hqsym] at hq_sp; exact Option.some.inj hq_sp.1
      rcases zipTreeWF_child_copy hwf hqsym (j.cast (congrArg Γ.rank hvs.symm)) with ⟨s', hs'⟩
      simp only [Fin.cast_cast] at hs'
      dsimp only
      split
      next _ _ => simp only [TreePos.moveUp_moveDown, h2]
      next _ _ _ hsym => rw [hs'] at hsym; cases hsym
      next h1 _ => exact h1 s' hs'
    next s idx pi hqsym =>
      split_ifs at hmd with hji
      · cases hqup : q.moveUp with
        | none =>
          rw [hqup] at hmd
          subst hmd
          dsimp only
          simp only [TreePos.moveUp_root]
          have hqr := TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff q).1 hqup)
          subst hqr; exact h2
        | some q' =>
          rw [hqup] at hmd
          subst hmd
          rcases zipTreeWF_parent_of_zipStep hwf hqup hqsym with ⟨s', idx', pi', hq'sym, hq_eq⟩
          dsimp only
          split
          next _ hsym => rw [hq'sym] at hsym; cases hsym
          next s0 idx0 pi0 hsym =>
            rw [hq'sym] at hsym; cases hsym
            rw [← hq_eq, h2]
          next _ h2' => exact h2' s' idx' pi' hq'sym
      · subst hmd
        rcases zipTreeWF_child_zipStep_other hwf hqsym hji with ⟨s', hs'⟩
        simp only [Fin.cast_cast] at hs'
        dsimp only
        split
        next _ _ => simp only [TreePos.moveUp_moveDown, h2]
        next _ _ _ hsym => rw [hs'] at hsym; cases hsym
        next h1 _ => exact h1 s' hs'
    next h1 h2 =>
      cases hq : q.symAt with
      | copyNode s => exact absurd hq (h1 s)
      | zipStep s idx pi => exact absurd hq (h2 s idx pi)
      | outNode _ => rw [hq] at hq_sp; exact False.elim hq_sp.2.1
      | subcall _ _ => rw [hq] at hq_sp; exact False.elim hq_sp.2.1
      | zipRoot => rw [hq] at hq_sp; exact False.elim hq_sp.2.1

end Papers.arxiv_2301_09234

end
