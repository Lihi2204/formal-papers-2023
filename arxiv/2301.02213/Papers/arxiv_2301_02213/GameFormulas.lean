module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.GameUltraproduct

/-!
# First-Order Game Formulas $\phi_n(\mathcal{N})$ and Axiomatization $\sigma_n$ (Proposition 2,
Corollary 1)

Formalization of term networks, first-order game formulas $\phi_n(\mathcal{N})$, and universal
axiomatization sentences $\sigma_n$ (`main.tex:189-247`), proving Proposition 2 (`prop:fmlasgame`)
and Corollary 1 (`cor:fmlasgame`), together with a computable list-based enumeration
`repSentenceComputable : ℕ → wkRALang.Sentence` witnessing the recursive enumerability of the
axiomatization. All proofs use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `TermNetwork`: finite term-labelled networks (`main.tex:191-193`), with `TermNetwork.freshNode`,
  `TermNetwork.lift`, `TermNetwork.extend`, `TermNetwork.init₁`, `TermNetwork.init₂`, and
  `TermNetwork.realize`.
- `gameFormula`: first-order game formula $\phi_n(\mathcal{N})$ (`main.tex:225-235`).
- `repSentence`: sentence $\sigma_n$ expressing $\exists$'s winning strategy in
  $\Gamma_n(\mathcal{A})$ (`main.tex:238`).
- `realize_repSentence_iff`: Proposition 2 (`prop:fmlasgame`, `main.tex:215-218`), proving
  $\mathcal{A} \models \sigma_n \iff \exists$ has a winning strategy for $\Gamma_n(\mathcal{A})$.
- `isRepresentable_iff_forall_repSentence`: Corollary 1 (`cor:fmlasgame`, `main.tex:244-247`),
  proving $\mathcal{A} \in \mathsf{RwkRA} \iff \forall n < \omega,\, \mathcal{A} \models \sigma_n$.
- `repSentenceComputable`, `realize_repSentenceComputable_iff`,
  `isRepresentable_iff_forall_repSentenceComputable`: computable enumeration of equivalent
  sentences witnessing recursive enumerability (`main.tex:244-247`).

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`, Section 2):
- `main.tex:191-213`: `TermNetwork`, `TermNetwork.freshNode`, `TermNetwork.lift`,
  `TermNetwork.extend`, `TermNetwork.init₁`, `TermNetwork.init₂`, `TermNetwork.realize`.
- `main.tex:215-239`: `gameFormula`, `repSentence`, `realize_repSentence_iff` (Proposition 2).
- `main.tex:244-247`: `isRepresentable_iff_forall_repSentence` (Corollary 1),
  `repSentenceComputable`, `realize_repSentenceComputable_iff`,
  `isRepresentable_iff_forall_repSentenceComputable`.

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma FirstOrder FirstOrder.Language

/-! ### Term Networks, Game Formulas, Proposition 2, and Corollary 1 -/

section TermNetworksAndFormulas

/-- A *term network* (`main.tex:191-193`): a finite node set in `ℕ` together with finite sets of
terms in `wkRALang.Term α` containing `1` on the diagonal and `⊤` on all pairs. -/
@[ext] structure TermNetwork (α : Type*) where
  /-- Finite set of node indices. -/
  nodes : Finset ℕ
  /-- Finite set of terms labelling each pair of nodes. -/
  label : ℕ → ℕ → Finset (wkRALang.Term α)
  /-- `1` belongs to every diagonal label set. -/
  one_mem : ∀ x ∈ nodes, wkTermOne ∈ label x x
  /-- `⊤` belongs to every pairwise label set. -/
  top_mem : ∀ x ∈ nodes, ∀ y ∈ nodes, wkTermTop ∈ label x y

namespace TermNetwork

/-- Canonical fresh node index $x^+ \notin N$ (`N.nodes.sup id + 1`). -/
def freshNode {α : Type*} (N : TermNetwork α) : ℕ := N.nodes.sup id + 1

/-- `freshNode N` does not belong to `N.nodes`. -/
theorem freshNode_notMem {α : Type*} (N : TermNetwork α) : N.freshNode ∉ N.nodes := by
  intro hmem
  have hle := Finset.le_sup (f := id) hmem
  dsimp [freshNode] at hle
  omega

/-- Relabel all terms in a term network into `α ⊕ Fin k`. -/
@[expose] noncomputable def lift {α : Type*} (N : TermNetwork α) (k : ℕ) :
    TermNetwork (α ⊕ Fin k) where
  nodes := N.nodes
  label x y :=
    let := Classical.decEq (wkRALang.Term (α ⊕ Fin k))
    (N.label x y).image (Term.relabel Sum.inl)
  one_mem x hx :=
    let := Classical.decEq (wkRALang.Term (α ⊕ Fin k))
    Finset.mem_image.mpr ⟨wkTermOne, N.one_mem x hx, relabel_wkTermOne Sum.inl⟩
  top_mem x hx y hy :=
    let := Classical.decEq (wkRALang.Term (α ⊕ Fin k))
    Finset.mem_image.mpr ⟨wkTermTop, N.top_mem x hx y hy, relabel_wkTermTop Sum.inl⟩

/-- Single-step extension $\mathcal{N}^{+, x, y, t}$ (`main.tex:196-203`), with `{wkTermTop}` on
all off-diagonal pairs involving a fresh node $y \notin N$, including $(y, x)$. -/
@[expose] noncomputable def extend {α : Type*} (N : TermNetwork α) (x y : ℕ)
    (t : wkRALang.Term α) : TermNetwork α where
  nodes := insert y N.nodes
  label z w :=
    let := Classical.decEq (wkRALang.Term α)
    if _hy : y ∈ N.nodes then
      if z = x ∧ w = y then insert t (N.label z w) else N.label z w
    else if z = y ∧ w = y then {wkTermOne, wkTermTop} else if z = x ∧ w = y then {t, wkTermTop}
      else if z = y ∨ w = y then {wkTermTop} else N.label z w
  one_mem z hz := by
    classical
    by_cases hy : y ∈ N.nodes
    · simp only [dite_eq_left hy]
      have hz' : z ∈ N.nodes := (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hy) id
      split_ifs <;> simp [N.one_mem z hz']
    · simp only [dite_eq_right hy]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp
      · have hne : z ≠ y := fun h ↦ hy (h ▸ hz')
        simp [hne, N.one_mem z hz']
  top_mem z hz w hw := by
    classical
    by_cases hy : y ∈ N.nodes
    · have hz' : z ∈ N.nodes := (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hy) id
      have hw' : w ∈ N.nodes := (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hy) id
      simp only [dite_eq_left hy]
      split_ifs <;> simp [N.top_mem z hz' w hw']
    · simp only [dite_eq_right hy]
      have hz' : z = y ∨ z ∈ N.nodes := Finset.mem_insert.mp hz
      have hw' : w = y ∨ w ∈ N.nodes := Finset.mem_insert.mp hw
      split_ifs <;> simp_all [N.top_mem]

/-- One-node initial term network $\mathcal{N}^{1, a, b}$ (`main.tex:209`). -/
@[expose] noncomputable def init₁ {α : Type*} (a b : wkRALang.Term α) : TermNetwork α where
  nodes := {0}
  label _ _ :=
    let := Classical.decEq (wkRALang.Term α)
    {wkTermTop, wkTermOne, a, wkTermTilde b}
  one_mem _ _ :=
    let := Classical.decEq (wkRALang.Term α)
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  top_mem _ _ _ _ :=
    let := Classical.decEq (wkRALang.Term α)
    Finset.mem_insert_self _ _

/-- Nodes of `TermNetwork.init₁`. -/
theorem init₁_nodes {α : Type*} (a b : wkRALang.Term α) :
    (init₁ a b).nodes = {0} := rfl

/-- Label sets of `TermNetwork.init₁`. -/
theorem init₁_label {α : Type*} (a b : wkRALang.Term α) (z w : ℕ) :
    (init₁ a b).label z w =
      let := Classical.decEq (wkRALang.Term α)
      {wkTermTop, wkTermOne, a, wkTermTilde b} := rfl

/-- Two-node initial term network $\mathcal{N}^{2, a, b}$ (`main.tex:210-211`). -/
@[expose] noncomputable def init₂ {α : Type*} (a b : wkRALang.Term α) : TermNetwork α where
  nodes := {0, 1}
  label z w :=
    let := Classical.decEq (wkRALang.Term α)
    if z = 0 ∧ w = 1 then {wkTermTop, a}
    else if z = 1 ∧ w = 0 then {wkTermTop, wkTermTilde b} else {wkTermTop, wkTermOne}
  one_mem z hz := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp only [zero_ne_one, and_false, false_and, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, or_true]
    · simp only [one_ne_zero, and_false, false_and, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, or_true]
  top_mem z w _ _ := by
    classical
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or]

/-- Nodes of `TermNetwork.init₂`. -/
theorem init₂_nodes {α : Type*} (a b : wkRALang.Term α) :
    (init₂ a b).nodes = {0, 1} := rfl

/-- Label sets of `TermNetwork.init₂`. -/
theorem init₂_label {α : Type*} (a b : wkRALang.Term α) (z w : ℕ) :
    (init₂ a b).label z w =
      let := Classical.decEq (wkRALang.Term α)
      if z = 0 ∧ w = 1 then {wkTermTop, a}
      else if z = 1 ∧ w = 0 then {wkTermTop, wkTermTilde b} else {wkTermTop, wkTermOne} := rfl

/-- Realize a term network in $\mathcal{A}$ under variable assignment $v : \alpha \to A$. -/
@[expose] def realize {α : Type*} {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (N : TermNetwork α) (v : α → A) : Network A where
  nodes := ULift.{u} {x : ℕ // x ∈ N.nodes}
  label x y := {c : A | ∃ t ∈ N.label x.down.1 y.down.1, t.realize v = c}
  one_mem x := ⟨wkTermOne, N.one_mem x.down.1 x.down.2, rfl⟩
  top_mem x y := ⟨wkTermTop, N.top_mem x.down.1 x.down.2 y.down.1 y.down.2, rfl⟩

private theorem extend_label_mem_self {α : Type*} (N : TermNetwork α) {x y : ℕ}
    (hy : y ∈ N.nodes) (t : wkRALang.Term α) :
    t ∈ (N.extend x y t).label x y := by
  classical
  dsimp [extend]
  simp [hy]

private theorem extend_label_of_mem {α : Type*} (N : TermNetwork α) {x y z w : ℕ}
    (hy : y ∈ N.nodes) (t s : wkRALang.Term α) (hs : s ∈ N.label z w) :
    s ∈ (N.extend x y t).label z w := by
  classical
  dsimp [extend]
  simp only [hy, ↓reduceIte]
  split_ifs
  · convert Finset.mem_insert_of_mem hs
  · exact hs

private theorem extend_label_self_right {α : Type*} (N : TermNetwork α) {x z : ℕ}
    (hx : x ∈ N.nodes) (t : wkRALang.Term α) :
    t ∈ (N.extend x z t).label x z := by
  classical
  dsimp [extend]
  by_cases hz : z ∈ N.nodes
  · simp [hz]
  · have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    simp [hz, hxz]

private theorem lift_label_mem_of_mem {α : Type*} (N : TermNetwork α) (k : ℕ) {x y : ℕ}
    {t : wkRALang.Term α} (ht : t ∈ N.label x y) :
    t.relabel Sum.inl ∈ (N.lift k).label x y := by
  classical
  dsimp [lift]
  convert Finset.mem_image.mpr ⟨t, ht, rfl⟩

private theorem extend_label_of_mem_nodes {α : Type*} (N : TermNetwork α) {x z u₁ u₂ : ℕ}
    (hu₁ : u₁ ∈ N.nodes) (hu₂ : u₂ ∈ N.nodes) (t s : wkRALang.Term α)
    (hs : s ∈ N.label u₁ u₂) :
    s ∈ (N.extend x z t).label u₁ u₂ := by
  classical
  dsimp [extend]
  by_cases hz : z ∈ N.nodes
  · simp only [hz, ↓reduceIte]
    split_ifs
    · convert Finset.mem_insert_of_mem hs
    · exact hs
  · have h1 : u₁ ≠ z := fun h ↦ hz (h ▸ hu₁)
    have h2 : u₂ ≠ z := fun h ↦ hz (h ▸ hu₂)
    simp [hz, h1, h2, hs]

private theorem extend_label_mem_iff_of_mem_nodes {α : Type*} (N : TermNetwork α) {x y u₁ u₂ : ℕ}
    (hy : y ∈ N.nodes) (t s : wkRALang.Term α) :
    s ∈ (N.extend x y t).label u₁ u₂ ↔
      (u₁ = x ∧ u₂ = y ∧ s = t) ∨ s ∈ N.label u₁ u₂ := by
  let := Classical.decEq (wkRALang.Term α)
  dsimp [extend]
  simp only [hy, ↓reduceIte]
  split_ifs with h1
  · constructor
    · intro hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact Or.inl ⟨h1.1, h1.2, rfl⟩
      · exact Or.inr hs'
    · rintro (⟨_, _, rfl⟩ | hs')
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hs'
  · exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ False.elim (h1 ⟨h'.1, h'.2.1⟩)) id⟩

private theorem extend_label_mem_iff_of_notMem_node {α : Type*} (N : TermNetwork α) {x z u₁ u₂ : ℕ}
    (hz : z ∉ N.nodes) (t s : wkRALang.Term α) :
    s ∈ (N.extend x z t).label u₁ u₂ ↔
      if u₁ = z ∧ u₂ = z then s = wkTermOne ∨ s = wkTermTop
      else if u₁ = x ∧ u₂ = z then s = t ∨ s = wkTermTop
      else if u₁ = z ∨ u₂ = z then s = wkTermTop
      else s ∈ N.label u₁ u₂ := by
  classical
  dsimp [extend]
  simp only [hz, ↓reduceIte]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem lift_label_mem_iff {α : Type*} (N : TermNetwork α) (k : ℕ) {u₁ u₂ : ℕ}
    (s : wkRALang.Term (α ⊕ Fin k)) :
    s ∈ (N.lift k).label u₁ u₂ ↔ ∃ tm ∈ N.label u₁ u₂, tm.relabel Sum.inl = s := by
  classical
  dsimp [lift]
  constructor
  · intro hs
    have hs' : s ∈ (N.label u₁ u₂).image (Term.relabel Sum.inl) := by convert hs
    exact Finset.mem_image.mp hs'
  · intro hs
    convert Finset.mem_image.mpr hs

private theorem init₁_label_mem_iff {α : Type*} (a b s : wkRALang.Term α) (z w : ℕ) :
    s ∈ (init₁ a b).label z w ↔ s = wkTermTop ∨ s = wkTermOne ∨ s = a ∨ s = wkTermTilde b := by
  classical
  rw [init₁_label]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem init₂_label_mem_iff {α : Type*} (a b s : wkRALang.Term α) (z w : ℕ) :
    s ∈ (init₂ a b).label z w ↔
      if z = 0 ∧ w = 1 then s = wkTermTop ∨ s = a
      else if z = 1 ∧ w = 0 then s = wkTermTop ∨ s = wkTermTilde b
      else s = wkTermTop ∨ s = wkTermOne := by
  classical
  rw [init₂_label]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton]

end TermNetwork

private def bigAnd {α : Type*} (fs : List (wkRALang.Formula α)) :
    wkRALang.Formula α := fs.foldr (· ⊓ ·) ⊤

private def bigOr {α : Type*} (fs : List (wkRALang.Formula α)) :
    wkRALang.Formula α := fs.foldr (· ⊔ ·) ⊥

private def univClose2 {α : Type*} (φ : wkRALang.Formula (α ⊕ Fin 2)) : wkRALang.Formula α :=
  (BoundedFormula.relabel id φ).all.all

private def univClose1 {α : Type*} (φ : wkRALang.Formula (α ⊕ Fin 1)) : wkRALang.Formula α :=
  (BoundedFormula.relabel id φ).all

private def eqTerm {α : Type*} (s t : wkRALang.Term α) : wkRALang.Formula α := s.equal t

private def leTerm {α : Type*} (s t : wkRALang.Term α) : wkRALang.Formula α :=
  (wkTermSup s t).equal t

/-- First-order game formula $\phi_n(\mathcal{N})$ (`main.tex:225-235`) expressing that a finite
term network $\mathcal{N}$ can remain consistent for $n$ conservative game moves. -/
noncomputable def gameFormula {α : Type*} : ℕ → TermNetwork α → wkRALang.Formula α
  | 0, N =>
    bigAnd (N.nodes.toList.flatMap fun x ↦ N.nodes.toList.flatMap fun y ↦
      (N.label x y).toList.flatMap fun t ↦
        (N.label y x).toList.map fun t' ↦ (eqTerm t (wkTermTilde t')).not)
  | n + 1, N =>
    let N₂ := N.lift 2
    let a₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 0)
    let b₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 1)
    let N₁ := N.lift 1
    let a₁ : wkRALang.Term (α ⊕ Fin 1) := Term.var (Sum.inr 0)
    let fJoin := bigAnd (N.nodes.toList.flatMap fun x ↦ N.nodes.toList.flatMap fun y ↦
      (N.label x y).toList.map fun t ↦
        univClose2 ((leTerm (t.relabel Sum.inl) (wkTermSup a₂ b₂)).imp
          (gameFormula n (N₂.extend x y a₂) ⊔ gameFormula n (N₂.extend x y b₂))))
    let fInv := bigAnd (N.nodes.toList.flatMap fun x ↦ N.nodes.toList.flatMap fun y ↦
      (N.label x y).toList.map fun _ ↦
        univClose1 (gameFormula n (N₁.extend x y a₁) ⊔
          gameFormula n (N₁.extend y x (wkTermTilde a₁))))
    let fComp := bigAnd (N.nodes.toList.flatMap fun x ↦ N.nodes.toList.flatMap fun y ↦
      N.nodes.toList.flatMap fun z ↦ (N.label x y).toList.flatMap fun t ↦
        (N.label y z).toList.map fun t' ↦ gameFormula n (N.extend x z (wkTermMul t t')))
    let fWit := bigAnd (N.nodes.toList.flatMap fun x ↦ N.nodes.toList.flatMap fun y ↦
      (N.label x y).toList.map fun t ↦
        let zOpts := (insert N.freshNode N.nodes).toList.map fun z ↦
          gameFormula n ((N₂.extend x z a₂).extend z y b₂)
        univClose2 ((eqTerm (t.relabel Sum.inl) (wkTermMul a₂ b₂)).imp (bigOr zOpts)))
    fJoin ⊓ fInv ⊓ fComp ⊓ fWit

/-- Universal first-order sentence $\sigma_n$ (`main.tex:238`) axiomatising the existence of a
winning strategy for $\exists$ in $\Gamma_n(\mathcal{A})$. -/
noncomputable def repSentence (n : ℕ) : wkRALang.Sentence :=
  let a₀ : wkRALang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let b₀ : wkRALang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  univClose2 ((leTerm a₀ b₀).not.imp
    (gameFormula n (TermNetwork.init₁ a₀ b₀) ⊔
      gameFormula n (TermNetwork.init₂ a₀ b₀)))

section PropTwo

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

private theorem realize_bigAnd {α : Type*} (fs : List (wkRALang.Formula α)) (v : α → A) :
    (bigAnd fs).Realize v ↔ ∀ φ ∈ fs, φ.Realize v :=
  BoundedFormula.realize_foldr_inf fs v default

private theorem realize_bigOr {α : Type*} (fs : List (wkRALang.Formula α)) (v : α → A) :
    (bigOr fs).Realize v ↔ ∃ φ ∈ fs, φ.Realize v :=
  BoundedFormula.realize_foldr_sup fs v default

private theorem realize_all2 {α : Type*} (φ : wkRALang.Formula (α ⊕ Fin 2)) (v : α → A) :
    (univClose2 φ).Realize v ↔ ∀ a b : A, φ.Realize (Sum.elim v ![a, b]) := by
  simp only [univClose2, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel, Function.comp_id]
  refine forall₂_congr fun a b ↦ ?_
  rw [iff_iff_eq]
  congr 1
  · ext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  · exact Subsingleton.elim _ _

private theorem realize_all1 {α : Type*} (φ : wkRALang.Formula (α ⊕ Fin 1)) (v : α → A) :
    (univClose1 φ).Realize v ↔ ∀ a : A, φ.Realize (Sum.elim v ![a]) := by
  simp only [univClose1, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel, Function.comp_id]
  refine forall_congr' fun a ↦ ?_
  rw [iff_iff_eq]
  congr 1
  · ext i
    rcases i with i | i
    · rfl
    · fin_cases i
      rfl
  · exact Subsingleton.elim _ _

private theorem realize_gameFormula_zero {α : Type*} (N : TermNetwork α) (v : α → A) :
    (gameFormula 0 N).Realize v ↔ (N.realize v).IsConsistent := by
  rw [gameFormula, Network.isConsistent_iff]
  simp only [realize_bigAnd, List.forall_mem_flatMap, List.forall_mem_map, Finset.mem_toList]
  constructor
  · intro h x y c ⟨t, ht, htv⟩ ⟨t', ht', ht'v⟩
    have hneq := h x.down.1 x.down.2 y.down.1 y.down.2 t ht t' ht'
    simp only [Formula.realize_not, eqTerm, Formula.realize_equal, realize_wkTermTilde] at hneq
    have htv' : Term.realize v t = ~Term.realize v t' := by
      have ht'c : ~c = Term.realize v t' := ht'v.symm
      calc Term.realize v t = c := htv
        _ = ~(~c) := (tilde_tilde c).symm
        _ = ~Term.realize v t' := congrArg HasTilde.tilde ht'c
    exact hneq htv'
  · intro h x hx y hy t ht t' ht'
    simp only [Formula.realize_not, eqTerm, Formula.realize_equal, realize_wkTermTilde]
    intro heq
    exact h ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ (t.realize v) ⟨t, ht, rfl⟩
      ⟨t', ht', by rw [heq, tilde_tilde]⟩

private def extend_realize_prenetwork_in {α : Type*} (N : TermNetwork α)
    {x y : ℕ} (hy : y ∈ N.nodes) (t : wkRALang.Term α) (v : α → A) :
    Network.PrenetworkHom (N.realize v) ((N.extend x y t).realize v) where
  toFun u := ⟨⟨u.down.1, Finset.mem_insert_of_mem u.down.2⟩⟩
  injective _ _ h := ULift.ext (Subtype.ext (congrArg (fun z ↦ z.down.1) h))
  map_label u₁ u₂ _ := by
    dsimp [TermNetwork.realize] at u₁ u₂ ⊢
    rintro ⟨s, hs, rfl⟩
    exact ⟨s, TermNetwork.extend_label_of_mem N hy t s hs, rfl⟩

private def lift_extend_prenetwork {α : Type*} (N : TermNetwork α) (k : ℕ)
    (x y : ℕ) (t : wkRALang.Term (α ⊕ Fin k)) (v : α → A) (w : Fin k → A) :
    Network.PrenetworkHom (N.realize v) (((N.lift k).extend x y t).realize (Sum.elim v w)) where
  toFun u := ⟨⟨u.down.1, Finset.mem_insert_of_mem u.down.2⟩⟩
  injective _ _ h := ULift.ext (Subtype.ext (congrArg (fun z ↦ z.down.1) h))
  map_label u₁ u₂ _ := by
    dsimp [TermNetwork.realize] at u₁ u₂ ⊢
    rintro ⟨s, hs, rfl⟩
    refine ⟨s.relabel Sum.inl, ?_, by simp [Term.realize_relabel]⟩
    exact TermNetwork.extend_label_of_mem_nodes (N.lift k) u₁.down.2 u₂.down.2 t _
      (TermNetwork.lift_label_mem_of_mem N k hs)

private def embed_extend_in {α : Type*} (N : TermNetwork α) (v : α → A) (M' : Network A)
    (f : Network.PrenetworkHom (N.realize v) M') {x y : ℕ} (_hx : x ∈ N.nodes) (hy : y ∈ N.nodes)
    (t : wkRALang.Term α) (ht : t.realize v ∈ M'.label (f ⟨⟨x, _hx⟩⟩) (f ⟨⟨y, hy⟩⟩)) :
    Network.PrenetworkHom ((N.extend x y t).realize v) M' where
  toFun u := f ⟨⟨u.down.1, (Finset.mem_insert.mp u.down.2).elim (fun h ↦ h.symm ▸ hy) id⟩⟩
  injective _ _ h := ULift.ext (Subtype.ext (congrArg (fun z ↦ z.down.1) (f.injective h)))
  map_label u₁ u₂ _ := by
    dsimp [TermNetwork.realize] at u₁ u₂ ⊢
    rintro ⟨s, hs, rfl⟩
    rcases (TermNetwork.extend_label_mem_iff_of_mem_nodes N hy t s).mp hs with
      ⟨hxEq, hyEq, rfl⟩ | hs'
    · have hfx : f ⟨⟨u₁.down.1, (Finset.mem_insert.mp u₁.down.2).elim (fun h ↦ h.symm ▸ hy) id⟩⟩ =
          f ⟨⟨x, _hx⟩⟩ := congrArg f (ULift.ext (Subtype.ext hxEq))
      have hfy : f ⟨⟨u₂.down.1, (Finset.mem_insert.mp u₂.down.2).elim (fun h ↦ h.symm ▸ hy) id⟩⟩ =
          f ⟨⟨y, hy⟩⟩ := congrArg f (ULift.ext (Subtype.ext hyEq))
      rw [hfx, hfy]
      exact ht
    · exact f.map_label _ _ ⟨s, hs', rfl⟩

private def embed_lift_extend_in {α : Type*} (N : TermNetwork α) (k : ℕ) (v : α → A)
    (w : Fin k → A) (M' : Network A) (f : Network.PrenetworkHom (N.realize v) M')
    {x y : ℕ} (hx : x ∈ N.nodes) (hy : y ∈ N.nodes) (t : wkRALang.Term (α ⊕ Fin k))
    (ht : t.realize (Sum.elim v w) ∈ M'.label (f ⟨⟨x, hx⟩⟩) (f ⟨⟨y, hy⟩⟩)) :
    Network.PrenetworkHom (((N.lift k).extend x y t).realize (Sum.elim v w)) M' where
  toFun u := f ⟨⟨u.down.1, (Finset.mem_insert.mp u.down.2).elim (fun h ↦ h.symm ▸ hy) id⟩⟩
  injective _ _ h := ULift.ext (Subtype.ext (congrArg (fun z ↦ z.down.1) (f.injective h)))
  map_label u₁ u₂ _ := by
    dsimp [TermNetwork.realize] at u₁ u₂ ⊢
    rintro ⟨s, hs, rfl⟩
    have hyLift : y ∈ (N.lift k).nodes := hy
    rcases (TermNetwork.extend_label_mem_iff_of_mem_nodes (N.lift k) hyLift t s).mp hs with
      ⟨hxEq, hyEq, rfl⟩ | hs'
    · have hfx : f ⟨⟨u₁.down.1, (Finset.mem_insert.mp u₁.down.2).elim (fun h ↦ h.symm ▸ hy) id⟩⟩ =
          f ⟨⟨x, hx⟩⟩ := congrArg f (ULift.ext (Subtype.ext hxEq))
      have hfy : f ⟨⟨u₂.down.1, (Finset.mem_insert.mp u₂.down.2).elim (fun h ↦ h.symm ▸ hy) id⟩⟩ =
          f ⟨⟨y, hy⟩⟩ := congrArg f (ULift.ext (Subtype.ext hyEq))
      rw [hfx, hfy]
      exact ht
    · obtain ⟨tm, htm, rfl⟩ := (TermNetwork.lift_label_mem_iff N k s).mp hs'
      simpa [Term.realize_relabel] using f.map_label _ _ ⟨tm, htm, rfl⟩

private def embed_lift_extend_fresh {α : Type*} (N : TermNetwork α) (v : α → A)
    (d e : A) (M' : Network A) (f : Network.PrenetworkHom (N.realize v) M')
    {x y : ℕ} (hx : x ∈ N.nodes) (hy : y ∈ N.nodes)
    (w : M'.nodes) (hwNot : ∀ z : ℕ, ∀ hz : z ∈ N.nodes, f ⟨⟨z, hz⟩⟩ ≠ w)
    (hd : d ∈ M'.label (f ⟨⟨x, hx⟩⟩) w) (he : e ∈ M'.label w (f ⟨⟨y, hy⟩⟩)) :
    Network.PrenetworkHom
      ((((N.lift 2).extend x N.freshNode (Term.var (Sum.inr 0))).extend
        N.freshNode y (Term.var (Sum.inr 1))).realize (Sum.elim v ![d, e])) M' := by
  let z := N.freshNode
  let a₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 0)
  let b₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 1)
  have hyIn : y ∈ ((N.lift 2).extend x z a₂).nodes :=
    (Finset.mem_insert_of_mem hy : y ∈ insert z (N.lift 2).nodes)
  have hzNot : z ∉ N.nodes := N.freshNode_notMem
  have hzNotLift : z ∉ (N.lift 2).nodes := hzNot
  have hxz : x ≠ z := fun h ↦ hzNot (h ▸ hx)
  refine
    { toFun := fun u ↦ if hu : u.down.1 ∈ N.nodes then f ⟨⟨u.down.1, hu⟩⟩ else w
      injective := fun u₁ u₂ h ↦ ?_
      map_label := fun u₁ u₂ c hc ↦ ?_ }
  · dsimp only at h
    by_cases h1 : u₁.down.1 ∈ N.nodes <;> by_cases h2 : u₂.down.1 ∈ N.nodes
    · simp only [dite_eq_left h1, dite_eq_left h2] at h
      exact ULift.ext (Subtype.ext (congrArg (fun q ↦ q.down.1) (f.injective h)))
    · simp only [dite_eq_left h1, dite_eq_right h2] at h
      exact absurd h (hwNot _ h1)
    · simp only [dite_eq_right h1, dite_eq_left h2] at h
      exact absurd h.symm (hwNot _ h2)
    · simp only [dite_eq_right h1, dite_eq_right h2] at h
      have eqZ : ∀ u : ULift.{u} {q : ℕ // q ∈ (((N.lift 2).extend x z a₂).extend z y b₂).nodes},
          u.down.1 ∉ N.nodes → u.down.1 = z := fun u hu ↦ by
        have hu' := u.down.2
        dsimp [TermNetwork.extend, TermNetwork.lift] at hu'
        rcases Finset.mem_insert.mp hu' with h' | h'
        · exact absurd (h'.symm ▸ hy) hu
        · exact (Finset.mem_insert.mp h').elim id (fun h'' ↦ absurd h'' hu)
      exact ULift.ext (Subtype.ext ((eqZ u₁ h1).trans (eqZ u₂ h2).symm))
  · dsimp [TermNetwork.realize] at u₁ u₂
    obtain ⟨s, hs, rfl⟩ := hc
    have memN : ∀ u : ULift.{u} {q : ℕ // q ∈ (((N.lift 2).extend x z a₂).extend z y b₂).nodes},
        u.down.1 ≠ z → u.down.1 ∈ N.nodes := fun u huz ↦ by
      have hu' := u.down.2
      dsimp [TermNetwork.extend, TermNetwork.lift] at hu'
      rcases Finset.mem_insert.mp hu' with h' | h'
      · exact h'.symm ▸ hy
      · exact (Finset.mem_insert.mp h').elim (fun h'' ↦ absurd h'' huz) id
    rcases (TermNetwork.extend_label_mem_iff_of_mem_nodes ((N.lift 2).extend x z a₂)
        hyIn b₂ s).mp hs with ⟨hu1z, hu2y, rfl⟩ | hs1
    · have hu1 : u₁.down.1 ∉ N.nodes := by
        intro h
        change N.freshNode ∉ N.nodes at hzNot
        exact hzNot (hu1z ▸ h)
      have hu2 : u₂.down.1 ∈ N.nodes := hu2y.symm ▸ hy
      simp only [dite_eq_right hu1, dite_eq_left hu2]
      have hfy : f ⟨⟨u₂.down.1, hu2⟩⟩ = f ⟨⟨y, hy⟩⟩ := congrArg f (ULift.ext (Subtype.ext hu2y))
      rw [hfy]
      exact he
    · rw [TermNetwork.extend_label_mem_iff_of_notMem_node (N.lift 2) hzNotLift a₂ s] at hs1
      by_cases hu1 : u₁.down.1 = z <;> by_cases hu2 : u₂.down.1 = z
      · have h1n : u₁.down.1 ∉ N.nodes := fun h ↦ hzNot (hu1 ▸ h)
        have h2n : u₂.down.1 ∉ N.nodes := fun h ↦ hzNot (hu2 ▸ h)
        simp only [dite_eq_right h1n, dite_eq_right h2n]
        simp only [hu1, hu2, and_self, ↓reduceIte] at hs1
        rcases hs1 with rfl | rfl
        · exact M'.one_mem _
        · exact M'.top_mem _ _
      · have h1n : u₁.down.1 ∉ N.nodes := fun h ↦ hzNot (hu1 ▸ h)
        simp only [dite_eq_right h1n, dite_eq_left (memN u₂ hu2)]
        simp only [hu1, hu2, and_false, true_or, ↓reduceIte] at hs1
        subst hs1
        exact M'.top_mem _ _
      · have h2n : u₂.down.1 ∉ N.nodes := fun h ↦ hzNot (hu2 ▸ h)
        simp only [dite_eq_left (memN u₁ hu1), dite_eq_right h2n]
        by_cases ha1x : u₁.down.1 = x
        · simp only [ha1x, hu2, hxz, and_self, false_and, ↓reduceIte] at hs1
          rcases hs1 with rfl | rfl
          · have hfx : f ⟨⟨u₁.down.1, memN u₁ hu1⟩⟩ = f ⟨⟨x, hx⟩⟩ :=
              congrArg f (ULift.ext (Subtype.ext ha1x))
            rw [hfx]
            exact hd
          · exact M'.top_mem _ _
        · simp only [ha1x, hu2, hu1, false_and, or_true, ↓reduceIte] at hs1
          subst hs1
          exact M'.top_mem _ _
      · simp only [dite_eq_left (memN u₁ hu1), dite_eq_left (memN u₂ hu2)]
        simp only [hu1, hu2, and_false, or_self, ↓reduceIte] at hs1
        obtain ⟨tm, htm, rfl⟩ := (TermNetwork.lift_label_mem_iff N 2 s).mp hs1
        simpa [Term.realize_relabel] using f.map_label _ _ ⟨tm, htm, rfl⟩

private theorem realize_gameFormula_iff :
    ∀ (n : ℕ) {α : Type*} (N : TermNetwork α) (v : α → A),
      (gameFormula n N).Realize v ↔ ExistsWinsFromNat A n (N.realize v)
  | 0, _, N, v => (realize_gameFormula_zero N v).trans (existsWinsFromNat_zero _).symm
  | n + 1, α, N, v => by
    classical
    let N₂ := N.lift 2
    let a₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 0)
    let b₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 1)
    let N₁ := N.lift 1
    let a₁ : wkRALang.Term (α ⊕ Fin 1) := Term.var (Sum.inr 0)
    rw [gameFormula]
    dsimp only
    simp only [Formula.realize_inf, realize_bigAnd, List.forall_mem_flatMap, Finset.mem_toList]
    rw [existsWinsFromNat_succ, repGameStep_iff]
    constructor
    · rintro ⟨⟨⟨hJoin, hInv⟩, hComp⟩, hWit⟩
      have hCons : (N.realize v).IsConsistent := by
        by_cases hEmpty : N.nodes = ∅
        · rw [Network.isConsistent_iff]
          intro u
          exact absurd u.down.2 (by simp [hEmpty])
        · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
          have hφ := hInv x₀ hx₀ x₀ hx₀
            (univClose1 (gameFormula n (N₁.extend x₀ x₀ a₁) ⊔
              gameFormula n (N₁.extend x₀ x₀ (wkTermTilde a₁))))
            (List.mem_map.mpr ⟨wkTermOne, Finset.mem_toList.mpr (N.one_mem x₀ hx₀), rfl⟩)
          rw [realize_all1] at hφ
          rcases (Formula.realize_sup.mp (hφ 1)) with hL | hR
          · exact ((realize_gameFormula_iff n _ _).mp hL).isConsistent.of_prenetworkHom
              (lift_extend_prenetwork N 1 x₀ x₀ a₁ v ![1])
          · exact ((realize_gameFormula_iff n _ _).mp hR).isConsistent.of_prenetworkHom
              (lift_extend_prenetwork N 1 x₀ x₀ (wkTermTilde a₁) v ![1])
      refine ⟨hCons, ?_, ?_, ?_, ?_⟩
      · intro x y c d e ⟨t, ht, htv⟩ hle
        have hφ := hJoin x.down.1 x.down.2 y.down.1 y.down.2
          (univClose2 ((leTerm (t.relabel Sum.inl) (wkTermSup a₂ b₂)).imp
            (gameFormula n (N₂.extend x.down.1 y.down.1 a₂) ⊔
              gameFormula n (N₂.extend x.down.1 y.down.1 b₂))))
          (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩)
        rw [realize_all2] at hφ
        have hle' : (leTerm (t.relabel Sum.inl) (wkTermSup a₂ b₂)).Realize
            (Sum.elim v ![d, e]) := by
          simp only [leTerm, Formula.realize_equal, realize_wkTermSup, Term.realize_relabel]
          have hrel : Term.realize (Sum.elim v ![d, e] ∘ Sum.inl) t = c := htv
          have ha2v : Term.realize (Sum.elim v ![d, e]) a₂ = d := rfl
          have hb2v : Term.realize (Sum.elim v ![d, e]) b₂ = e := rfl
          rw [hrel, ha2v, hb2v]
          exact sup_eq_right.mpr hle
        rcases Formula.realize_sup.mp (Formula.realize_imp.mp (hφ d e) hle') with hL | hR
        · refine ⟨_, lift_extend_prenetwork N 2 x.down.1 y.down.1 a₂ v ![d, e],
            Or.inl ⟨a₂, ?_, rfl⟩, (realize_gameFormula_iff n _ _).mp hL⟩
          exact TermNetwork.extend_label_mem_self N₂ y.down.2 a₂
        · refine ⟨_, lift_extend_prenetwork N 2 x.down.1 y.down.1 b₂ v ![d, e],
            Or.inr ⟨b₂, ?_, rfl⟩, (realize_gameFormula_iff n _ _).mp hR⟩
          exact TermNetwork.extend_label_mem_self N₂ y.down.2 b₂
      · intro x y c d hd
        have hφ := hInv x.down.1 x.down.2 y.down.1 y.down.2
          (univClose1 (gameFormula n (N₁.extend x.down.1 y.down.1 a₁) ⊔
            gameFormula n (N₁.extend y.down.1 x.down.1 (wkTermTilde a₁))))
          (List.mem_map.mpr ⟨wkTermTop,
            Finset.mem_toList.mpr (N.top_mem x.down.1 x.down.2 y.down.1 y.down.2), rfl⟩)
        rw [realize_all1] at hφ
        rcases Formula.realize_sup.mp (hφ c) with hL | hR
        · refine ⟨_, lift_extend_prenetwork N 1 x.down.1 y.down.1 a₁ v ![c],
            Or.inl ⟨a₁, ?_, rfl⟩, (realize_gameFormula_iff n _ _).mp hL⟩
          exact TermNetwork.extend_label_mem_self N₁ y.down.2 a₁
        · refine ⟨_, lift_extend_prenetwork N 1 y.down.1 x.down.1 (wkTermTilde a₁) v ![c],
            Or.inr ⟨wkTermTilde a₁, ?_, ?_⟩, (realize_gameFormula_iff n _ _).mp hR⟩
          · exact TermNetwork.extend_label_mem_self N₁ x.down.2 (wkTermTilde a₁)
          · change ~(Term.realize (Sum.elim v ![c]) a₁) = d
            have ha1v : Term.realize (Sum.elim v ![c]) a₁ = c := rfl
            rw [ha1v, hd]
      · intro x y z c d ⟨t, ht, htv⟩ ⟨t', ht', ht'v⟩
        have hφ := hComp x.down.1 x.down.2 y.down.1 y.down.2 z.down.1 z.down.2 t ht
          (gameFormula n (N.extend x.down.1 z.down.1 (wkTermMul t t')))
          (List.mem_map.mpr ⟨t', Finset.mem_toList.mpr ht', rfl⟩)
        refine ⟨_, extend_realize_prenetwork_in N z.down.2 (wkTermMul t t') v,
          ⟨wkTermMul t t', ?_, by simp [htv, ht'v]⟩,
          (realize_gameFormula_iff n _ _).mp hφ⟩
        exact TermNetwork.extend_label_mem_self N z.down.2 (wkTermMul t t')
      · intro x y c d e ⟨t, ht, htv⟩ heq
        have hφ := hWit x.down.1 x.down.2 y.down.1 y.down.2
          (univClose2 ((eqTerm (t.relabel Sum.inl) (wkTermMul a₂ b₂)).imp
            (bigOr ((insert N.freshNode N.nodes).toList.map fun z ↦
              gameFormula n ((N₂.extend x.down.1 z a₂).extend z y.down.1 b₂)))))
          (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩)
        rw [realize_all2] at hφ
        have heq' : (eqTerm (t.relabel Sum.inl) (wkTermMul a₂ b₂)).Realize
            (Sum.elim v ![d, e]) := by
          simp only [eqTerm, Formula.realize_equal, realize_wkTermMul, Term.realize_relabel]
          have hrel : Term.realize (Sum.elim v ![d, e] ∘ Sum.inl) t = c := htv
          have ha2v : Term.realize (Sum.elim v ![d, e]) a₂ = d := rfl
          have hb2v : Term.realize (Sum.elim v ![d, e]) b₂ = e := rfl
          rw [hrel, ha2v, hb2v]
          exact heq
        obtain ⟨ψ, hψ, hPhiZ⟩ :=
          (realize_bigOr _ _).mp (Formula.realize_imp.mp (hφ d e) heq')
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hψ
        let N' := (N₂.extend x.down.1 z a₂).extend z y.down.1 b₂
        have hyIn : y.down.1 ∈ (N₂.extend x.down.1 z a₂).nodes := Finset.mem_insert_of_mem y.down.2
        have hzIn : z ∈ N'.nodes := Finset.mem_insert_of_mem (Finset.mem_insert_self z N₂.nodes)
        let f : Network.PrenetworkHom (N.realize v) (N'.realize (Sum.elim v ![d, e])) :=
          { toFun := fun u ↦ ⟨⟨u.down.1,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.down.2)⟩⟩
            injective := fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg (fun q ↦ q.down.1) h))
            map_label := by
              rintro u₁ u₂ s ⟨tm, htm, rfl⟩
              refine ⟨tm.relabel Sum.inl, ?_, by simp [Term.realize_relabel]⟩
              exact TermNetwork.extend_label_of_mem _ hyIn b₂ _
                (TermNetwork.extend_label_of_mem_nodes N₂ u₁.down.2 u₂.down.2 a₂ _
                  (TermNetwork.lift_label_mem_of_mem N 2 htm)) }
        refine ⟨_, f, ⟨⟨z, hzIn⟩⟩, ?_, ?_, (realize_gameFormula_iff n _ _).mp hPhiZ⟩
        · refine ⟨a₂, ?_, rfl⟩
          exact TermNetwork.extend_label_of_mem (N₂.extend x.down.1 z a₂) hyIn b₂ a₂
            (TermNetwork.extend_label_self_right N₂ x.down.2 a₂)
        · refine ⟨b₂, ?_, rfl⟩
          exact TermNetwork.extend_label_mem_self (N₂.extend x.down.1 z a₂) hyIn b₂
    · intro hWin
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro x hx y hy ψ hψ
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
        rw [realize_all2]
        intro d e
        rw [Formula.realize_imp]
        intro hle
        simp only [leTerm, Formula.realize_equal, realize_wkTermSup, Term.realize_relabel,
          Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at hle
        obtain ⟨M', f, hde, hW'⟩ :=
          hWin.2.1 ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ (t.realize v) d e ⟨t, Finset.mem_toList.mp ht, rfl⟩
            (sup_eq_right.mp hle)
        rw [Formula.realize_sup]
        rcases hde with hd | he
        · exact Or.inl ((realize_gameFormula_iff n _ _).mpr
            (hW'.of_prenetworkHom (embed_lift_extend_in N 2 v ![d, e] M' f hx hy a₂ hd)))
        · exact Or.inr ((realize_gameFormula_iff n _ _).mpr
            (hW'.of_prenetworkHom (embed_lift_extend_in N 2 v ![d, e] M' f hx hy b₂ he)))
      · intro x hx y hy ψ hψ
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ
        rw [realize_all1]
        intro d
        rw [Formula.realize_sup]
        obtain ⟨M', f, hd, hW'⟩ := hWin.2.2.1 ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ d (~d) rfl
        rcases hd with hd₁ | hd₂
        · exact Or.inl ((realize_gameFormula_iff n _ _).mpr
            (hW'.of_prenetworkHom (embed_lift_extend_in N 1 v ![d] M' f hx hy a₁ hd₁)))
        · exact Or.inr ((realize_gameFormula_iff n _ _).mpr
            (hW'.of_prenetworkHom
              (embed_lift_extend_in N 1 v ![d] M' f hy hx (wkTermTilde a₁) hd₂)))
      · intro x hx y hy z hz t ht ψ hψ
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hψ
        obtain ⟨M', f, hmul, hW'⟩ := hWin.2.2.2.1 ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ ⟨⟨z, hz⟩⟩
          (t.realize v) (t'.realize v) ⟨t, ht, rfl⟩ ⟨t', Finset.mem_toList.mp ht', rfl⟩
        exact (realize_gameFormula_iff n _ _).mpr
          (hW'.of_prenetworkHom (embed_extend_in N v M' f hx hz (wkTermMul t t') hmul))
      · intro x hx y hy ψ hψ
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
        rw [realize_all2]
        intro d e
        rw [Formula.realize_imp]
        intro heq
        simp only [eqTerm, Formula.realize_equal, realize_wkTermMul, Term.realize_relabel,
          Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at heq
        obtain ⟨M', f, w, hd, he, hW'⟩ :=
          hWin.2.2.2.2 ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ (t.realize v) d e
            ⟨t, Finset.mem_toList.mp ht, rfl⟩ heq
        rw [realize_bigOr]
        by_cases hwImg : ∃ z : ℕ, ∃ hz : z ∈ N.nodes, f ⟨⟨z, hz⟩⟩ = w
        · obtain ⟨z, hz, rfl⟩ := hwImg
          let f₁ := embed_lift_extend_in N 2 v ![d, e] M' f hx hz a₂ hd
          have he₁ : (b₂.relabel Sum.inl).realize (Sum.elim (Sum.elim v ![d, e]) Fin.elim0) ∈
              M'.label (f₁ ⟨⟨z, Finset.mem_insert_self z N₂.nodes⟩⟩)
                (f₁ ⟨⟨y, Finset.mem_insert_of_mem hy⟩⟩) := by
            have hbz : (b₂.relabel Sum.inl).realize (Sum.elim (Sum.elim v ![d, e]) Fin.elim0) =
                e := rfl
            rw [hbz]
            exact he
          let f₂ := embed_lift_extend_in (N₂.extend x z a₂) 0 (Sum.elim v ![d, e]) Fin.elim0 M'
            f₁ (Finset.mem_insert_self z N₂.nodes) (Finset.mem_insert_of_mem hy)
            (b₂.relabel Sum.inl) he₁
          refine ⟨_, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr (Finset.mem_insert_of_mem hz), rfl⟩,
            (realize_gameFormula_iff n _ _).mpr (hW'.of_prenetworkHom ?_)⟩
          refine ⟨fun u ↦ f ⟨⟨u.down.1, (Finset.mem_insert.mp u.down.2).elim (fun h ↦ h.symm ▸ hy)
              (fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ h'.symm ▸ hz) id)⟩⟩,
            fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg (fun q ↦ q.down.1) (f.injective h))),
            fun u₁ u₂ c hc ↦ ?_⟩
          have hu1_lift : u₁.down.1 ∈ ((N₂.extend x z a₂).lift 0).nodes :=
            Finset.mem_of_subset (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem hy,
              Finset.Subset.rfl⟩) u₁.down.2
          have hu2_lift : u₂.down.1 ∈ ((N₂.extend x z a₂).lift 0).nodes :=
            Finset.mem_of_subset (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem hy,
              Finset.Subset.rfl⟩) u₂.down.2
          have hf₂_eq : ∀ (u : ULift.{u} {q : ℕ // q ∈ ((N₂.extend x z a₂).extend z y b₂).nodes})
              (hu : u.down.1 ∈ ((N₂.extend x z a₂).lift 0).nodes),
              f₂ ⟨⟨u.down.1, Finset.mem_insert_of_mem hu⟩⟩ =
                f ⟨⟨u.down.1, (Finset.mem_insert.mp u.down.2).elim (fun h ↦ h.symm ▸ hy)
                  (fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ h'.symm ▸ hz) id)⟩⟩ := by
            intro u hu
            rfl
          change c ∈ M'.label _ _
          have hc' : c ∈ M'.label
              (f₂ ⟨⟨u₁.down.1, Finset.mem_insert_of_mem hu1_lift⟩⟩)
              (f₂ ⟨⟨u₂.down.1, Finset.mem_insert_of_mem hu2_lift⟩⟩) := by
            refine f₂.map_label ⟨⟨u₁.down.1, Finset.mem_insert_of_mem hu1_lift⟩⟩
              ⟨⟨u₂.down.1, Finset.mem_insert_of_mem hu2_lift⟩⟩ ?_
            obtain ⟨s, hs, rfl⟩ := hc
            refine ⟨s.relabel Sum.inl, ?_, by simp [Term.realize_relabel]⟩
            have hExtendStep : ∀ (t₀ : wkRALang.Term (α ⊕ Fin 2)),
                t₀ ∈ (N₂.extend x z a₂).label u₁.down.1 u₂.down.1 →
                t₀.relabel Sum.inl ∈
                  (((N₂.extend x z a₂).lift 0).extend z y (b₂.relabel Sum.inl)).label
                    u₁.down.1 u₂.down.1 := fun t₀ ht₀ ↦
              TermNetwork.extend_label_of_mem _ (Finset.mem_insert_of_mem hy) _ _
                (TermNetwork.lift_label_mem_of_mem _ 0 ht₀)
            have hyIn' : y ∈ (N₂.extend x z a₂).nodes := Finset.mem_insert_of_mem hy
            rcases (TermNetwork.extend_label_mem_iff_of_mem_nodes
                (N₂.extend x z a₂) hyIn' b₂ s).mp hs with ⟨hu1Eq, hu2Eq, rfl⟩ | hs''
            · rw [hu1Eq, hu2Eq]
              exact TermNetwork.extend_label_mem_self _ (Finset.mem_insert_of_mem hy) _
            · exact hExtendStep s hs''
          rwa [hf₂_eq u₁ hu1_lift, hf₂_eq u₂ hu2_lift] at hc'
        · push Not at hwImg
          refine ⟨_, List.mem_map.mpr ⟨N.freshNode,
            Finset.mem_toList.mpr (Finset.mem_insert_self _ _), rfl⟩,
            (realize_gameFormula_iff n _ _).mpr
              (hW'.of_prenetworkHom (embed_lift_extend_fresh N v d e M' f hx hy w hwImg hd he))⟩

/-- **Proposition 2 (`prop:fmlasgame`, `main.tex:215-218`)**:
For every $n < \omega$, $\mathcal{A} \models \sigma_n$ if and only if $\exists$ has a winning
strategy for $\Gamma_n(\mathcal{A})$. -/
theorem realize_repSentence_iff (n : ℕ) :
    Sentence.Realize A (repSentence n) ↔ ExistsWinsRepGame A n := by
  classical
  rw [repSentence]
  simp only [Sentence.Realize, realize_all2, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, leTerm, Formula.realize_equal,
    realize_wkTermSup, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, sup_eq_right]
  simp_rw [existsWinsRepGame_iff, existsWinsFrom_nat]
  let a₀ : wkRALang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let b₀ : wkRALang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  have hInit1_zero : 0 ∈ (TermNetwork.init₁ a₀ b₀).nodes := by
    rw [TermNetwork.init₁_nodes]
    exact Finset.mem_singleton_self 0
  have hInit1_a : a₀ ∈ (TermNetwork.init₁ a₀ b₀).label 0 0 :=
    (TermNetwork.init₁_label_mem_iff a₀ b₀ a₀ 0 0).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hInit1_nb : wkTermTilde b₀ ∈ (TermNetwork.init₁ a₀ b₀).label 0 0 :=
    (TermNetwork.init₁_label_mem_iff a₀ b₀ (wkTermTilde b₀) 0 0).mpr
      (Or.inr (Or.inr (Or.inr rfl)))
  have hInit2_zero : 0 ∈ (TermNetwork.init₂ a₀ b₀).nodes := by
    rw [TermNetwork.init₂_nodes]
    exact Finset.mem_insert_self 0 {1}
  have hInit2_one : 1 ∈ (TermNetwork.init₂ a₀ b₀).nodes := by
    rw [TermNetwork.init₂_nodes]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
  have hInit2_a : a₀ ∈ (TermNetwork.init₂ a₀ b₀).label 0 1 := by
    rw [TermNetwork.init₂_label_mem_iff]
    simp
  have hInit2_nb : wkTermTilde b₀ ∈ (TermNetwork.init₂ a₀ b₀).label 1 0 := by
    rw [TermNetwork.init₂_label_mem_iff]
    simp
  constructor
  · intro h a b hab
    let v : Empty ⊕ Fin 2 → A := Sum.elim default ![a, b]
    have h12 : (gameFormula n (TermNetwork.init₁ a₀ b₀)).Realize v ∨
        (gameFormula n (TermNetwork.init₂ a₀ b₀)).Realize v := by
      simpa [v, a₀, b₀] using h a b hab
    rcases h12 with h1 | h2
    · refine ⟨(TermNetwork.init₁ a₀ b₀).realize v,
        ⟨⟨0, hInit1_zero⟩⟩, ⟨⟨0, hInit1_zero⟩⟩,
        ⟨a₀, hInit1_a, rfl⟩,
        ⟨wkTermTilde b₀, hInit1_nb, rfl⟩,
        (realize_gameFormula_iff n _ v).mp h1⟩
    · refine ⟨(TermNetwork.init₂ a₀ b₀).realize v,
        ⟨⟨0, hInit2_zero⟩⟩, ⟨⟨1, hInit2_one⟩⟩,
        ⟨a₀, hInit2_a, rfl⟩,
        ⟨wkTermTilde b₀, hInit2_nb, rfl⟩,
        (realize_gameFormula_iff n _ v).mp h2⟩
  · intro h a b hab
    let v : Empty ⊕ Fin 2 → A := Sum.elim default ![a, b]
    obtain ⟨N₀, x, y, ha, hnb, hW⟩ := h a b hab
    have h12 : (gameFormula n (TermNetwork.init₁ a₀ b₀)).Realize v ∨
        (gameFormula n (TermNetwork.init₂ a₀ b₀)).Realize v := by
      by_cases hxy : x = y
      · subst hxy
        refine Or.inl ((realize_gameFormula_iff n _ v).mpr (hW.of_prenetworkHom ?_))
        refine ⟨fun _ ↦ x, ?_, fun _ _ c hc ↦ ?_⟩
        · rintro ⟨⟨u₁, hu₁⟩⟩ ⟨⟨u₂, hu₂⟩⟩ _
          rw [TermNetwork.init₁_nodes, Finset.mem_singleton] at hu₁ hu₂
          subst hu₁ hu₂
          rfl
        · obtain ⟨s, hs, rfl⟩ := hc
          rw [TermNetwork.init₁_label_mem_iff] at hs
          rcases hs with rfl | rfl | rfl | rfl
          · exact N₀.top_mem x x
          · exact N₀.one_mem x
          · exact ha
          · exact hnb
      · refine Or.inr ((realize_gameFormula_iff n _ v).mpr (hW.of_prenetworkHom ?_))
        refine ⟨fun u ↦ if u.down.1 = 0 then x else y, ?_, fun u₁ u₂ c hc ↦ ?_⟩
        · rintro ⟨⟨u₁, hu₁⟩⟩ ⟨⟨u₂, hu₂⟩⟩ hEq
          rw [TermNetwork.init₂_nodes] at hu₁ hu₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
          rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
          · exact ULift.ext (Subtype.ext (h1.trans h2.symm))
          · dsimp only at hEq
            simp only [h1, h2, ↓reduceIte] at hEq
            exact absurd hEq hxy
          · dsimp only at hEq
            simp only [h1, h2, one_ne_zero, ↓reduceIte] at hEq
            exact absurd hEq.symm hxy
          · exact ULift.ext (Subtype.ext (h1.trans h2.symm))
        · obtain ⟨s, hs, rfl⟩ := hc
          have hu1 : u₁.down.1 ∈ ({0, 1} : Finset ℕ) :=
            (TermNetwork.init₂_nodes a₀ b₀) ▸ u₁.down.2
          have hu2 : u₂.down.1 ∈ ({0, 1} : Finset ℕ) :=
            (TermNetwork.init₂_nodes a₀ b₀) ▸ u₂.down.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
          rw [TermNetwork.init₂_label_mem_iff] at hs
          rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
          · simp only [h1, h2, zero_ne_one, and_false, false_and, ↓reduceIte] at hs ⊢
            rcases hs with rfl | rfl
            · exact N₀.top_mem x x
            · exact N₀.one_mem x
          · simp only [h1, h2, and_self, ↓reduceIte] at hs ⊢
            rcases hs with rfl | rfl
            · exact N₀.top_mem x y
            · exact ha
          · simp only [h1, h2, one_ne_zero, false_and, and_self, ↓reduceIte] at hs ⊢
            rcases hs with rfl | rfl
            · exact N₀.top_mem y x
            · exact hnb
          · simp only [h1, h2, one_ne_zero, and_false, false_and, ↓reduceIte] at hs ⊢
            rcases hs with rfl | rfl
            · exact N₀.top_mem y y
            · exact N₀.one_mem y
    simpa [v, a₀, b₀] using h12

end PropTwo

/-- **Corollary 1 (`cor:fmlasgame`, `main.tex:244-247`)**:
$\mathcal{A} \in \mathsf{RwkRA} = \mathbb{SP}\{\mathbf{wk}(X, \le)\}$ if and only if
$\mathcal{A} \models \sigma_n$ for all $n < \omega$. -/
theorem isSubdirectWeakeningRep_iff_forall_repSentence
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsSubdirectWeakeningRep A ↔ ∀ n : ℕ, Sentence.Realize A (repSentence n) := by
  simp_rw [realize_repSentence_iff]
  exact ⟨fun h n ↦
      ExistsWinsRepGame.of_inf n (isSubdirectWeakeningRep_imp_existsWinsRepGame_omega h),
    fun h ↦ (isSubdirectWeakeningRep_iff_existsWinsRepGame_omega).mpr
      (existsWinsRepGame_omega_of_forall_nat h)⟩

/-- Relativized weakening representation form of **Corollary 1 (`cor:fmlasgame`,
`main.tex:120, 184, 244-247`)**: `ExistsRelWeakeningRep A` if and only if
$\mathcal{A} \models \sigma_n$ for all $n < \omega$. -/
theorem existsRelWeakeningRep_iff_forall_repSentence
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    ExistsRelWeakeningRep A ↔ ∀ n : ℕ, Sentence.Realize A (repSentence n) :=
  isSubdirectWeakeningRep_iff_existsRelWeakeningRep.symm.trans
    isSubdirectWeakeningRep_iff_forall_repSentence

/-- Soundness of the universal axiomatization $\Sigma = \{\sigma_n \mid n < \omega\}$ for
single-poset representations (`IsRepresentable`). -/
theorem isRepresentable_imp_forall_repSentence
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (hRep : IsRepresentable A) (n : ℕ) :
    Sentence.Realize A (repSentence n) :=
  (isSubdirectWeakeningRep_iff_forall_repSentence.mp hRep.toSubdirectWeakeningRep) n

/-! ### Computable Enumeration of the Axiomatization -/

section ComputableEnumeration

private structure ListTermNetwork (α : Type*) where
  nodes : List ℕ
  label : ℕ → ℕ → List (wkRALang.Term α)

private def ListTermNetwork.freshNode {α : Type*} (N : ListTermNetwork α) : ℕ :=
  N.nodes.foldr max 0 + 1

private def ListTermNetwork.lift {α : Type*} (N : ListTermNetwork α) (k : ℕ) :
    ListTermNetwork (α ⊕ Fin k) where
  nodes := N.nodes
  label x y := (N.label x y).map (Term.relabel Sum.inl)

private def ListTermNetwork.extend {α : Type*} (N : ListTermNetwork α)
    (x y : ℕ) (t : wkRALang.Term α) : ListTermNetwork α where
  nodes := y :: N.nodes
  label z w :=
    if y ∈ N.nodes then if z = x ∧ w = y then t :: N.label z w else N.label z w
    else if z = y ∧ w = y then [wkTermOne, wkTermTop]
      else if z = x ∧ w = y then [t, wkTermTop]
      else if z = y ∨ w = y then [wkTermTop] else N.label z w

private def ListTermNetwork.init₁ {α : Type*} (a b : wkRALang.Term α) : ListTermNetwork α where
  nodes := [0]
  label _ _ := [wkTermTop, wkTermOne, a, wkTermTilde b]

private def ListTermNetwork.init₂ {α : Type*} (a b : wkRALang.Term α) : ListTermNetwork α where
  nodes := [0, 1]
  label z w := if z = 0 ∧ w = 1 then [wkTermTop, a]
    else if z = 1 ∧ w = 0 then [wkTermTop, wkTermTilde b] else [wkTermTop, wkTermOne]

private noncomputable def ListTermNetwork.toTermNetwork {α : Type*} (N : ListTermNetwork α) :
    TermNetwork α := by
  classical
  exact
    { nodes := N.nodes.toFinset
      label x y :=
        if x = y then insert wkTermOne (insert wkTermTop (N.label x y).toFinset)
        else insert wkTermTop (N.label x y).toFinset
      one_mem x _ := by simp
      top_mem x _ y _ := by split_ifs <;> simp }

/-- Computable game formula $\phi^{\mathrm{list}}_n(\mathcal{N})$ built without `Finset.toList`. -/
private def gameFormulaList {α : Type*} : ℕ → ListTermNetwork α → wkRALang.Formula α
  | 0, N =>
    bigAnd (N.nodes.flatMap fun x ↦ N.nodes.flatMap fun y ↦
      (N.label x y).flatMap fun t ↦
        (N.label y x).map fun t' ↦ (eqTerm t (wkTermTilde t')).not)
  | n + 1, N =>
    let N₂ := N.lift 2
    let a₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 0)
    let b₂ : wkRALang.Term (α ⊕ Fin 2) := Term.var (Sum.inr 1)
    let N₁ := N.lift 1
    let a₁ : wkRALang.Term (α ⊕ Fin 1) := Term.var (Sum.inr 0)
    let fJoin := bigAnd (N.nodes.flatMap fun x ↦ N.nodes.flatMap fun y ↦
      (N.label x y).map fun t ↦
        univClose2 ((leTerm (t.relabel Sum.inl) (wkTermSup a₂ b₂)).imp
          (gameFormulaList n (N₂.extend x y a₂) ⊔
            gameFormulaList n (N₂.extend x y b₂))))
    let fInv := bigAnd (N.nodes.flatMap fun x ↦ N.nodes.flatMap fun y ↦
      (N.label x y).map fun _ ↦
        univClose1 (gameFormulaList n (N₁.extend x y a₁) ⊔
          gameFormulaList n (N₁.extend y x (wkTermTilde a₁))))
    let fComp := bigAnd (N.nodes.flatMap fun x ↦ N.nodes.flatMap fun y ↦
      N.nodes.flatMap fun z ↦ (N.label x y).flatMap fun t ↦
        (N.label y z).map fun t' ↦ gameFormulaList n (N.extend x z (wkTermMul t t')))
    let fWit := bigAnd (N.nodes.flatMap fun x ↦ N.nodes.flatMap fun y ↦
      (N.label x y).map fun t ↦
        let zOpts := (N.freshNode :: N.nodes).map fun z ↦
          gameFormulaList n ((N₂.extend x z a₂).extend z y b₂)
        univClose2 ((eqTerm (t.relabel Sum.inl) (wkTermMul a₂ b₂)).imp (bigOr zOpts)))
    fJoin ⊓ fInv ⊓ fComp ⊓ fWit

/-- Computable universal sentence $\sigma^{\mathrm{comp}}_n$ (`main.tex:238, 244-247`), providing a
constructive enumeration `ℕ → wkRALang.Sentence` of the axiomatization of $\mathsf{RwkRA}$. -/
def repSentenceComputable (n : ℕ) : wkRALang.Sentence :=
  let a₀ : wkRALang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let b₀ : wkRALang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  univClose2 ((leTerm a₀ b₀).not.imp
    (gameFormulaList n (ListTermNetwork.init₁ a₀ b₀) ⊔
      gameFormulaList n (ListTermNetwork.init₂ a₀ b₀)))

private structure ListTermNetwork.IsClosed {α : Type*} (N : ListTermNetwork α) : Prop where
  one_mem : ∀ x ∈ N.nodes, wkTermOne ∈ N.label x x
  top_mem : ∀ x ∈ N.nodes, ∀ y ∈ N.nodes, wkTermTop ∈ N.label x y

private theorem ListTermNetwork.IsClosed.nodes_eq {α : Type*} (N : ListTermNetwork α) :
    N.toTermNetwork.nodes = N.nodes.toFinset := rfl

private theorem ListTermNetwork.IsClosed.mem_label_iff {α : Type*} {N : ListTermNetwork α}
    (h : N.IsClosed) {x y : ℕ} (hx : x ∈ N.nodes) (hy : y ∈ N.nodes)
    (t : wkRALang.Term α) :
    t ∈ N.toTermNetwork.label x y ↔ t ∈ N.label x y := by
  classical
  dsimp [ListTermNetwork.toTermNetwork]
  split_ifs with hxy
  · subst hxy
    simp only [Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (rfl | rfl | ht)
      · exact h.one_mem x hx
      · exact h.top_mem x hx x hx
      · exact ht
    · exact fun ht ↦ Or.inr (Or.inr ht)
  · simp only [Finset.mem_insert, List.mem_toFinset]
    exact ⟨fun ht ↦ ht.elim (fun h1 ↦ h1 ▸ h.top_mem x hx y hy) id, Or.inr⟩

private theorem ListTermNetwork.IsClosed.lift {α : Type*} {N : ListTermNetwork α}
    (h : N.IsClosed) (k : ℕ) : (N.lift k).IsClosed where
  one_mem x hx := List.mem_map.mpr ⟨wkTermOne, h.one_mem x hx, relabel_wkTermOne Sum.inl⟩
  top_mem x hx y hy :=
    List.mem_map.mpr ⟨wkTermTop, h.top_mem x hx y hy, relabel_wkTermTop Sum.inl⟩

private theorem ListTermNetwork.IsClosed.extend {α : Type*} {N : ListTermNetwork α}
    (h : N.IsClosed) (x y : ℕ) (t : wkRALang.Term α) : (N.extend x y t).IsClosed where
  one_mem z hz := by
    dsimp [ListTermNetwork.extend] at hz ⊢
    by_cases hy : y ∈ N.nodes
    · have hz' : z ∈ N.nodes := (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hy) id
      simp only [hy, ↓reduceIte]
      split_ifs
      · exact List.mem_cons_of_mem _ (h.one_mem z hz')
      · exact h.one_mem z hz'
    · simp only [hy, ↓reduceIte]
      rcases List.mem_cons.mp hz with rfl | hz'
      · simp
      · have hne : z ≠ y := fun e ↦ hy (e ▸ hz')
        simp [hne, h.one_mem z hz']
  top_mem z hz w hw := by
    dsimp [ListTermNetwork.extend] at hz hw ⊢
    by_cases hy : y ∈ N.nodes
    · have hz' : z ∈ N.nodes := (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hy) id
      have hw' : w ∈ N.nodes := (List.mem_cons.mp hw).elim (fun e ↦ e ▸ hy) id
      simp only [hy, ↓reduceIte]
      split_ifs
      · exact List.mem_cons_of_mem _ (h.top_mem z hz' w hw')
      · exact h.top_mem z hz' w hw'
    · simp only [hy, ↓reduceIte]
      have hz' : z = y ∨ z ∈ N.nodes := List.mem_cons.mp hz
      have hw' : w = y ∨ w ∈ N.nodes := List.mem_cons.mp hw
      split_ifs <;> simp_all [h.top_mem]

private theorem ListTermNetwork.init₁_isClosed {α : Type*} (a b : wkRALang.Term α) :
    (ListTermNetwork.init₁ a b).IsClosed where
  one_mem _ _ := by simp [ListTermNetwork.init₁]
  top_mem _ _ _ _ := by simp [ListTermNetwork.init₁]

private theorem ListTermNetwork.init₂_isClosed {α : Type*} (a b : wkRALang.Term α) :
    (ListTermNetwork.init₂ a b).IsClosed where
  one_mem z hz := by
    simp only [ListTermNetwork.init₂, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl <;> simp
  top_mem _ _ _ _ := by dsimp [ListTermNetwork.init₂]; split_ifs <;> simp

private theorem foldr_max_eq_sup (l : List ℕ) : l.foldr max 0 = l.toFinset.sup id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, List.toFinset_cons, Finset.sup_insert, id_eq, ih]

private theorem listTermNetwork_freshNode_eq {α : Type*} (N : ListTermNetwork α) :
    N.freshNode = N.toTermNetwork.freshNode := by
  dsimp [ListTermNetwork.freshNode, ListTermNetwork.toTermNetwork, TermNetwork.freshNode]
  rw [foldr_max_eq_sup]

private theorem listTermNetwork_lift_toTermNetwork {α : Type*} (N : ListTermNetwork α) (k : ℕ) :
    (N.lift k).toTermNetwork = N.toTermNetwork.lift k := by
  classical
  ext x y t
  · simp [ListTermNetwork.lift, ListTermNetwork.toTermNetwork, TermNetwork.lift]
  · simp only [ListTermNetwork.lift, ListTermNetwork.toTermNetwork, TermNetwork.lift]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Finset.mem_insert, List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | ⟨s, hs, rfl⟩)
        · exact ⟨wkTermOne, Or.inl rfl, relabel_wkTermOne Sum.inl⟩
        · exact ⟨wkTermTop, Or.inr (Or.inl rfl), relabel_wkTermTop Sum.inl⟩
        · exact ⟨s, Or.inr (Or.inr hs), rfl⟩
      · rintro ⟨s, rfl | rfl | hs, rfl⟩
        · exact Or.inl (relabel_wkTermOne Sum.inl)
        · exact Or.inr (Or.inl (relabel_wkTermTop Sum.inl))
        · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
    · simp only [hxy, ↓reduceIte, Finset.mem_insert, List.mem_toFinset, List.mem_map,
        Finset.mem_image]
      constructor
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨wkTermTop, Or.inl rfl, relabel_wkTermTop Sum.inl⟩
        · exact ⟨s, Or.inr hs, rfl⟩
      · rintro ⟨s, rfl | hs, rfl⟩
        · exact Or.inl (relabel_wkTermTop Sum.inl)
        · exact Or.inr ⟨s, hs, rfl⟩

private theorem listTermNetwork_extend_toTermNetwork {α : Type*} (N : ListTermNetwork α)
    (x y : ℕ) (t : wkRALang.Term α) :
    (N.extend x y t).toTermNetwork = N.toTermNetwork.extend x y t := by
  classical
  ext z w s
  · simp only [ListTermNetwork.extend, ListTermNetwork.toTermNetwork, TermNetwork.extend,
      List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
  · dsimp [ListTermNetwork.extend, ListTermNetwork.toTermNetwork, TermNetwork.extend]
    by_cases hyN : y ∈ N.nodes
    · have hyIn : y ∈ N.nodes.toFinset := List.mem_toFinset.mpr hyN
      simp only [hyN, hyIn, ↓reduceIte]
      by_cases hzw : z = w <;> split_ifs <;>
        simp_all [Finset.mem_insert, List.mem_toFinset] <;> tauto
    · have hyNot : y ∉ N.nodes.toFinset := fun h ↦ hyN (List.mem_toFinset.mp h)
      simp only [hyN, hyNot, ↓reduceIte]
      by_cases hzw : z = w <;> split_ifs <;>
        simp_all [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]

private theorem listTermNetwork_init₁_toTermNetwork {α : Type*} (a b : wkRALang.Term α) :
    (ListTermNetwork.init₁ a b).toTermNetwork = TermNetwork.init₁ a b := by
  classical
  apply TermNetwork.ext
  · rw [TermNetwork.init₁_nodes]
    change [0].toFinset = {0}
    simp
  · funext x y
    rw [TermNetwork.init₁_label]
    apply Finset.ext
    intro t
    dsimp [ListTermNetwork.init₁, ListTermNetwork.toTermNetwork]
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false] <;> tauto

private theorem listTermNetwork_init₂_toTermNetwork {α : Type*} (a b : wkRALang.Term α) :
    (ListTermNetwork.init₂ a b).toTermNetwork = TermNetwork.init₂ a b := by
  classical
  apply TermNetwork.ext
  · rw [TermNetwork.init₂_nodes]
    change [0, 1].toFinset = {0, 1}
    simp
  · funext x y
    rw [TermNetwork.init₂_label]
    apply Finset.ext
    intro t
    dsimp [ListTermNetwork.init₂, ListTermNetwork.toTermNetwork]
    by_cases hxy : x = y
    · split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false]
        tauto
    · split_ifs <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false] <;> tauto

private theorem realize_gameFormulaList_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    ∀ (n : ℕ) {α : Type*} (N : ListTermNetwork α), N.IsClosed → ∀ (v : α → A),
      (gameFormulaList n N).Realize v ↔ (gameFormula n N.toTermNetwork).Realize v
  | 0, α, N, hN, v => by
    rw [gameFormulaList, gameFormula]
    simp only [realize_bigAnd, List.forall_mem_flatMap, List.forall_mem_map,
      Finset.mem_toList, ListTermNetwork.IsClosed.nodes_eq, List.mem_toFinset]
    constructor
    · intro h x hx y hy t ht t' ht'
      rw [hN.mem_label_iff hx hy] at ht
      rw [hN.mem_label_iff hy hx] at ht'
      exact h x hx y hy t ht t' ht'
    · intro h x hx y hy t ht t' ht'
      have ht₁ : t ∈ N.toTermNetwork.label x y := (hN.mem_label_iff hx hy t).mpr ht
      have ht₂ : t' ∈ N.toTermNetwork.label y x := (hN.mem_label_iff hy hx t').mpr ht'
      exact h x hx y hy t ht₁ t' ht₂
  | n + 1, α, N, hN, v => by
    rw [gameFormulaList, gameFormula]
    dsimp only
    simp only [Formula.realize_inf, realize_bigAnd, List.forall_mem_flatMap,
      List.forall_mem_map, Finset.mem_toList, ListTermNetwork.IsClosed.nodes_eq, List.mem_toFinset,
      realize_all2, realize_all1, Formula.realize_imp, Formula.realize_sup, realize_bigOr,
      listTermNetwork_freshNode_eq]
    refine and_congr (and_congr (and_congr ?_ ?_) ?_) ?_
    · constructor
      · intro h x hx y hy t ht d e hle
        rw [hN.mem_label_iff hx hy] at ht
        rcases h x hx y hy t ht d e hle with h1 | h2
        · refine Or.inl ?_
          rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork]
          exact (realize_gameFormulaList_iff n _ ((hN.lift 2).extend _ _ _) _).mp h1
        · refine Or.inr ?_
          rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork]
          exact (realize_gameFormulaList_iff n _ ((hN.lift 2).extend _ _ _) _).mp h2
      · intro h x hx y hy t ht d e hle
        have ht₁ : t ∈ N.toTermNetwork.label x y := (hN.mem_label_iff hx hy t).mpr ht
        rcases h x hx y hy t ht₁ d e hle with h1 | h2
        · rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork] at h1
          exact Or.inl
            ((realize_gameFormulaList_iff n _ ((hN.lift 2).extend _ _ _) _).mpr h1)
        · rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork] at h2
          exact Or.inr
            ((realize_gameFormulaList_iff n _ ((hN.lift 2).extend _ _ _) _).mpr h2)
    · constructor
      · intro h x hx y hy t ht d
        rw [hN.mem_label_iff hx hy] at ht
        rcases h x hx y hy t ht d with h1 | h2
        · refine Or.inl ?_
          rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork]
          exact (realize_gameFormulaList_iff n _ ((hN.lift 1).extend _ _ _) _).mp h1
        · refine Or.inr ?_
          rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork]
          exact (realize_gameFormulaList_iff n _ ((hN.lift 1).extend _ _ _) _).mp h2
      · intro h x hx y hy t ht d
        have ht₁ : t ∈ N.toTermNetwork.label x y := (hN.mem_label_iff hx hy t).mpr ht
        rcases h x hx y hy t ht₁ d with h1 | h2
        · rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork] at h1
          exact Or.inl
            ((realize_gameFormulaList_iff n _ ((hN.lift 1).extend _ _ _) _).mpr h1)
        · rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork] at h2
          exact Or.inr
            ((realize_gameFormulaList_iff n _ ((hN.lift 1).extend _ _ _) _).mpr h2)
    · constructor
      · intro h x hx y hy z hz t ht t' ht'
        rw [hN.mem_label_iff hx hy] at ht
        rw [hN.mem_label_iff hy hz] at ht'
        rw [← listTermNetwork_extend_toTermNetwork]
        exact (realize_gameFormulaList_iff n _ (hN.extend _ _ _) _).mp
          (h x hx y hy z hz t ht t' ht')
      · intro h x hx y hy z hz t ht t' ht'
        have ht₁ : t ∈ N.toTermNetwork.label x y := (hN.mem_label_iff hx hy t).mpr ht
        have ht₂ : t' ∈ N.toTermNetwork.label y z := (hN.mem_label_iff hy hz t').mpr ht'
        have h1 := h x hx y hy z hz t ht₁ t' ht₂
        rw [← listTermNetwork_extend_toTermNetwork] at h1
        exact (realize_gameFormulaList_iff n _ (hN.extend _ _ _) _).mpr h1
    · constructor
      · intro h x hx y hy t ht d e heq
        rw [hN.mem_label_iff hx hy] at ht
        obtain ⟨φ, hφ, hW⟩ := h x hx y hy t ht d e heq
        rw [List.mem_map] at hφ
        obtain ⟨z, hz, rfl⟩ := hφ
        rw [List.mem_cons] at hz
        refine ⟨_, List.mem_map.mpr ⟨z, ?_, rfl⟩, ?_⟩
        · simp only [Finset.mem_toList, Finset.mem_insert, List.mem_toFinset]
          exact hz
        · rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork,
            ← listTermNetwork_extend_toTermNetwork]
          exact (realize_gameFormulaList_iff n _ (((hN.lift 2).extend _ _ _).extend _ _ _) _).mp hW
      · intro h x hx y hy t ht d e heq
        have ht₁ : t ∈ N.toTermNetwork.label x y := (hN.mem_label_iff hx hy t).mpr ht
        obtain ⟨φ, hφ, hW⟩ := h x hx y hy t ht₁ d e heq
        rw [List.mem_map] at hφ
        obtain ⟨z, hz, rfl⟩ := hφ
        simp only [Finset.mem_toList, Finset.mem_insert, List.mem_toFinset] at hz
        rw [← listTermNetwork_lift_toTermNetwork, ← listTermNetwork_extend_toTermNetwork,
          ← listTermNetwork_extend_toTermNetwork] at hW
        refine ⟨_, List.mem_map.mpr ⟨z, ?_, rfl⟩,
          (realize_gameFormulaList_iff n _
            (((hN.lift 2).extend _ _ _).extend _ _ _) _).mpr hW⟩
        rw [List.mem_cons]
        exact hz

/-- Every computable sentence $\sigma^{\mathrm{comp}}_n$ is semantically equivalent to $\sigma_n$
(`main.tex:238, 244-247`). -/
theorem realize_repSentenceComputable_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (n : ℕ) : Sentence.Realize A (repSentenceComputable n) ↔
      Sentence.Realize A (repSentence n) := by
  rw [repSentenceComputable, repSentence]
  simp only [Sentence.Realize, realize_all2, Formula.realize_imp, Formula.realize_sup]
  refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ or_congr ?_ ?_
  · rw [← listTermNetwork_init₁_toTermNetwork]
    exact realize_gameFormulaList_iff n _ (ListTermNetwork.init₁_isClosed _ _) _
  · rw [← listTermNetwork_init₂_toTermNetwork]
    exact realize_gameFormulaList_iff n _ (ListTermNetwork.init₂_isClosed _ _) _

/-- Computable form of **Corollary 1 (`cor:fmlasgame`, `main.tex:244-247`)**:
$\mathcal{A} \in \mathsf{RwkRA}$ if and only if $\mathcal{A} \models \sigma^{\mathrm{comp}}_n$
for all $n < \omega$, witnessed by the constructive enumeration
`repSentenceComputable : ℕ → wkRALang.Sentence`. -/
theorem isSubdirectWeakeningRep_iff_forall_repSentenceComputable
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsSubdirectWeakeningRep A ↔ ∀ n : ℕ, Sentence.Realize A (repSentenceComputable n) := by
  simp_rw [realize_repSentenceComputable_iff]
  exact isSubdirectWeakeningRep_iff_forall_repSentence

/-- Relativized weakening representation form of computable **Corollary 1 (`cor:fmlasgame`,
`main.tex:120, 184, 244-247`)**: `ExistsRelWeakeningRep A` if and only if
$\mathcal{A} \models \sigma^{\mathrm{comp}}_n$ for all $n < \omega$. -/
theorem existsRelWeakeningRep_iff_forall_repSentenceComputable
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    ExistsRelWeakeningRep A ↔ ∀ n : ℕ, Sentence.Realize A (repSentenceComputable n) :=
  isSubdirectWeakeningRep_iff_existsRelWeakeningRep.symm.trans
    isSubdirectWeakeningRep_iff_forall_repSentenceComputable

end ComputableEnumeration

end TermNetworksAndFormulas

end Papers.arxiv_2301_02213
