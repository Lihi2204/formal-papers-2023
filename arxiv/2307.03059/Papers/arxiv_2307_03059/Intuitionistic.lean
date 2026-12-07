module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v2),
   https://arxiv.org/abs/2307.03059v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03059.ClassicalSystem

/-!
# Intuitionistic Systems $\mathsf{acLL}_\Sigma$ and $\mathsf{acLL}^+_\Sigma$ and Embedding Soundness

Syntax, subexponential upsets, two-sided structured sequent calculi ($\mathsf{acLL}_\Sigma$ and its
six-rule associative extension $\mathsf{acLL}^+_\Sigma$, both cut-free and with cut), the negative
antecedent / positive succedent embedding into $\mathsf{CacLL}_\Sigma$, soundness of the embedding,
and the necessity of top-level exchange and associativity in the classical target, from Eben
Blaisdell, Max I. Kanovich, Stepan L. Kuznetsov, Elaine Pimentel, and Andre Scedrov, *"Explorations
in Subexponential non-associative non-commutative Linear Logic (extended version)"*
(`arXiv:2307.03059v2`). Proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.IntForm`, `AllBangAx`, `AllBangAxStruct`, `upsetInt`, `upsetIntStruct`:
  intuitionistic formulas, bang-labelled leaf predicates, and partial subexponential upsets.
- `Papers.arxiv_2307_03059.IntForm.trans`, `IntForm.ntrans`, `ntransTree`, `ntransStruct`,
  `ntransCtx`, `translatedSequent`: embedding into $\mathsf{CacLL}_\Sigma$.
- `Papers.arxiv_2307_03059.AcLLCutFree`, `AcLL`, `AcLLPlusCutFree`, `AcLLPlus`: intuitionistic
  structured sequent systems and their equivalence when no subexponential licenses associativity.
- `Papers.arxiv_2307_03059.acllPlusCutFree_soundness`, `acllPlus_soundness`,
  `acllCutFree_soundness`, `acll_soundness`: embedding soundness into $\mathsf{CacLL}_\Sigma$.
- `Papers.arxiv_2307_03059.CNLNoStruct`, `not_cnlNoStruct_impR_id`, `not_cnlNoStruct_curry`:
  necessity of top-level structural rules in classical derivations of translated tautologies.

## Source correspondence

- Section 3 (`sec:emb`): `IntForm`, `IntForm.trans`, `IntForm.ntrans`, `ntransTree`, `ntransStruct`,
  `ntransCtx`, `translatedSequent`.
- Section 3, Lemma 3.1 & Appendix C (`app:sound`): `AcLLCutFree`, `AcLL`, `acllCutFree_soundness`,
  `acll_soundness`, `acllPlusCutFree_soundness`, `acllPlus_soundness`.
- Section 3 (structural rules): `cacllCutFree_translated_impR_id`, `cacllCutFree_translated_curry`,
  `CNLNoStruct`, `not_cnlNoStruct_impR_id`, `not_cnlNoStruct_curry`.
- Section 3.2, Definition 7 ($\mathsf{acLL}^+_\Sigma$): `AcLLPlusCutFree`, `AcLLPlus`,
  `AcLLCutFree.toAcLLPlusCutFree`, `AcLL.toAcLLPlus`, `acllPlusCutFree_iff_acllCutFree_of_no_assoc`,
  `acllPlus_iff_acll_of_no_assoc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03059

private theorem struct_empty_eq_none {α : Type*} : (Struct.empty : Struct α) = none :=
  (Struct.leafCount_eq_zero_iff Struct.empty).mp Struct.leafCount_empty

/-! ### Intuitionistic Formulas -/

/-- Formulas of intuitionistic non-associative non-commutative subexponential linear logic
($\mathsf{acLL}_\Sigma$ and $\mathsf{acLL}^+_\Sigma$) with label type `I` and atom type `At`.
Here `impR A B` denotes $A \to B$ and `impL B A` denotes the left residual $B \leftarrow A$. -/
inductive IntForm (I At : Type*) : Type _
  | atom (p : At) : IntForm I At
  | tensor (A B : IntForm I At) : IntForm I At
  | impR (A B : IntForm I At) : IntForm I At
  | impL (B A : IntForm I At) : IntForm I At
  | amp (A B : IntForm I At) : IntForm I At
  | oplus (A B : IntForm I At) : IntForm I At
  | bang (i : I) (A : IntForm I At) : IntForm I At
  | one : IntForm I At
  | top : IntForm I At
  deriving DecidableEq, Repr

namespace IntForm

variable {I At : Type*}

/-- Syntactic complexity (connective/atom count) of an intuitionistic formula. -/
def size : IntForm I At → ℕ
  | atom _ | one | top => 1
  | tensor A B | impR A B | amp A B | oplus A B => A.size + B.size + 1
  | impL B A => B.size + A.size + 1
  | bang _ A => A.size + 1

@[simp] theorem size_atom (p : At) : (atom p : IntForm I At).size = 1 := by rfl
@[simp] theorem size_tensor (A B : IntForm I At) : (tensor A B).size = A.size + B.size + 1 := by rfl
@[simp] theorem size_impR (A B : IntForm I At) : (impR A B).size = A.size + B.size + 1 := by rfl
@[simp] theorem size_impL (B A : IntForm I At) : (impL B A).size = B.size + A.size + 1 := by rfl
@[simp] theorem size_amp (A B : IntForm I At) : (amp A B).size = A.size + B.size + 1 := by rfl
@[simp] theorem size_oplus (A B : IntForm I At) : (oplus A B).size = A.size + B.size + 1 := by rfl
@[simp] theorem size_bang (i : I) (A : IntForm I At) : (bang i A).size = A.size + 1 := by rfl
@[simp] theorem size_one : (one : IntForm I At).size = 1 := by rfl
@[simp] theorem size_top : (top : IntForm I At).size = 1 := by rfl
@[simp] theorem size_pos (A : IntForm I At) : 0 < A.size := by cases A <;> simp

end IntForm

/-! ### Subexponential Leaf Predicates and Upsets on Intuitionistic Structures -/

/-- Predicate `AllBangAx sig ax Γ` (`!^{ax} Γ`), asserting that every leaf of `Γ` has the form
`!^k A` with `ax ∈ sig.f k`. -/
def AllBangAx {I At : Type*} [Preorder I] (sig : SDML I) (ax : SubexpAxiom) :
    BinTree (IntForm I At) → Prop
  | .leaf (.bang k _) => ax ∈ sig.f k
  | .leaf _ => False
  | .node l r => AllBangAx sig ax l ∧ AllBangAx sig ax r

/-- Extension of `AllBangAx` to possibly empty structures `Struct (IntForm I At)`. -/
def AllBangAxStruct {I At : Type*} [Preorder I] (sig : SDML I) (ax : SubexpAxiom) :
    Struct (IntForm I At) → Prop
  | none => True
  | some Γ => AllBangAx sig ax Γ

namespace AllBangAx

variable {I At : Type*} [Preorder I] {sig : SDML I} {ax : SubexpAxiom}

@[simp] theorem leaf_bang_iff (k : I) (A : IntForm I At) :
    AllBangAx sig ax (.leaf (.bang k A)) ↔ ax ∈ sig.f k := by rfl
@[simp] theorem not_leaf_atom (p : At) : ¬ AllBangAx sig ax (.leaf (.atom p : IntForm I At)) := id
@[simp] theorem not_leaf_tensor (A B : IntForm I At) : ¬ AllBangAx sig ax (.leaf (.tensor A B)) :=
  id
@[simp] theorem not_leaf_impR (A B : IntForm I At) : ¬ AllBangAx sig ax (.leaf (.impR A B)) := id
@[simp] theorem not_leaf_impL (B A : IntForm I At) : ¬ AllBangAx sig ax (.leaf (.impL B A)) := id
@[simp] theorem not_leaf_amp (A B : IntForm I At) : ¬ AllBangAx sig ax (.leaf (.amp A B)) := id
@[simp] theorem not_leaf_oplus (A B : IntForm I At) : ¬ AllBangAx sig ax (.leaf (.oplus A B)) := id
@[simp] theorem not_leaf_one : ¬ AllBangAx sig ax (.leaf (.one : IntForm I At)) := id
@[simp] theorem not_leaf_top : ¬ AllBangAx sig ax (.leaf (.top : IntForm I At)) := id
@[simp] theorem node_iff (l r : BinTree (IntForm I At)) :
    AllBangAx sig ax (.node l r) ↔ AllBangAx sig ax l ∧ AllBangAx sig ax r := by rfl

theorem leaf_iff (G : IntForm I At) :
    AllBangAx sig ax (.leaf G) ↔ ∃ k A, G = .bang k A ∧ ax ∈ sig.f k := by cases G <;> simp

theorem iff_forall_mem_leaves (Γ : BinTree (IntForm I At)) :
    AllBangAx sig ax Γ ↔ ∀ G ∈ Γ.leaves, ∃ k A, G = .bang k A ∧ ax ∈ sig.f k := by
  induction Γ with
  | leaf G => simp [leaf_iff]
  | node l r ihl ihr => simp [ihl, ihr, or_imp, forall_and]

@[simp] theorem rev_iff (Γ : BinTree (IntForm I At)) :
    AllBangAx sig ax Γ.rev ↔ AllBangAx sig ax Γ := by induction Γ <;> simp [leaf_iff, and_comm, *]

theorem mono_sdml {sig₁ sig₂ : SDML I} (h : ∀ k, sig₁.f k ⊆ sig₂.f k)
    {Γ : BinTree (IntForm I At)} (hΓ : AllBangAx sig₁ ax Γ) : AllBangAx sig₂ ax Γ := by
  rw [iff_forall_mem_leaves] at hΓ ⊢
  exact fun G hG => let ⟨k, A, hEq, hax⟩ := hΓ G hG; ⟨k, A, hEq, h k hax⟩

theorem mono_ax {ax₁ ax₂ : SubexpAxiom} (h : ∀ k, ax₁ ∈ sig.f k → ax₂ ∈ sig.f k)
    {Γ : BinTree (IntForm I At)} (hΓ : AllBangAx sig ax₁ Γ) : AllBangAx sig ax₂ Γ := by
  rw [iff_forall_mem_leaves] at hΓ ⊢
  exact fun G hG => let ⟨k, A, hEq, hax⟩ := hΓ G hG; ⟨k, A, hEq, h k hax⟩

end AllBangAx

namespace AllBangAxStruct

variable {I At : Type*} [Preorder I] {sig : SDML I} {ax : SubexpAxiom}

@[simp] theorem none_iff : AllBangAxStruct (At := At) sig ax none ↔ True := by rfl
@[simp] theorem empty_iff : AllBangAxStruct (At := At) sig ax Struct.empty ↔ True := by
  rw [struct_empty_eq_none]; rfl
@[simp] theorem some_iff (Γ : BinTree (IntForm I At)) :
    AllBangAxStruct sig ax (some Γ) ↔ AllBangAx sig ax Γ := by rfl
@[simp] theorem merge_iff (s₁ s₂ : Struct (IntForm I At)) :
    AllBangAxStruct sig ax (Struct.merge s₁ s₂) ↔
      AllBangAxStruct sig ax s₁ ∧ AllBangAxStruct sig ax s₂ := by cases s₁ <;> cases s₂ <;> simp
@[simp] theorem rev_iff (s : Struct (IntForm I At)) :
    AllBangAxStruct sig ax (Struct.rev s) ↔ AllBangAxStruct sig ax s := by cases s <;> simp

theorem iff_forall_mem_leaves (s : Struct (IntForm I At)) :
    AllBangAxStruct sig ax s ↔ ∀ G ∈ Struct.leaves s, ∃ k A, G = .bang k A ∧ ax ∈ sig.f k := by
  cases s <;> simp [AllBangAx.iff_forall_mem_leaves]

theorem mono_sdml {sig₁ sig₂ : SDML I} (h : ∀ k, sig₁.f k ⊆ sig₂.f k)
    {s : Struct (IntForm I At)} (hs : AllBangAxStruct sig₁ ax s) : AllBangAxStruct sig₂ ax s := by
  cases s with | none => trivial | some Γ => exact AllBangAx.mono_sdml h hs

end AllBangAxStruct

/-- Partial upset operation `Γ^{↑i}` on non-empty intuitionistic structures: keeps leaves `!^j A`
with `i ≤ j`, erases leaves `!^k A` with `¬(i ≤ k)` and `W ∈ sig.f k` to `none`, and returns `none`
(undefined) otherwise. -/
noncomputable def upsetInt {I At : Type*} [Preorder I] (sig : SDML I) (i : I) :
    BinTree (IntForm I At) → Option (Struct (IntForm I At))
  | .leaf (.bang k A) => by
    classical
    exact if i ≤ k then some (some (.leaf (.bang k A)))
      else if SubexpAxiom.W ∈ sig.f k then some none else none
  | .leaf _ => none
  | .node l r => Option.map₂ Struct.merge (upsetInt sig i l) (upsetInt sig i r)

/-- Partial upset operation `Γ^{↑i}` extended to possibly empty intuitionistic structures. -/
noncomputable def upsetIntStruct {I At : Type*} [Preorder I] (sig : SDML I) (i : I) :
    Struct (IntForm I At) → Option (Struct (IntForm I At))
  | none => some none
  | some Γ => upsetInt sig i Γ

section UpsetInt

variable {I At : Type*} [Preorder I] {sig : SDML I} {i : I}

@[simp] theorem upsetInt_node (l r : BinTree (IntForm I At)) :
    upsetInt sig i (.node l r) = Option.map₂ Struct.merge (upsetInt sig i l) (upsetInt sig i r) :=
  by rfl
@[simp] theorem upsetInt_leaf_atom (p : At) :
    upsetInt sig i (.leaf (.atom p : IntForm I At)) = none := by rfl
@[simp] theorem upsetInt_leaf_tensor (A B : IntForm I At) :
    upsetInt sig i (.leaf (.tensor A B)) = none := by rfl
@[simp] theorem upsetInt_leaf_impR (A B : IntForm I At) :
    upsetInt sig i (.leaf (.impR A B)) = none := by rfl
@[simp] theorem upsetInt_leaf_impL (B A : IntForm I At) :
    upsetInt sig i (.leaf (.impL B A)) = none := by rfl
@[simp] theorem upsetInt_leaf_amp (A B : IntForm I At) :
    upsetInt sig i (.leaf (.amp A B)) = none := by rfl
@[simp] theorem upsetInt_leaf_oplus (A B : IntForm I At) :
    upsetInt sig i (.leaf (.oplus A B)) = none := by rfl
@[simp] theorem upsetInt_leaf_one : upsetInt sig i (.leaf (.one : IntForm I At)) = none := by rfl
@[simp] theorem upsetInt_leaf_top : upsetInt sig i (.leaf (.top : IntForm I At)) = none := by rfl

theorem upsetInt_leaf_bang_of_le {k : I} (A : IntForm I At) (hik : i ≤ k) :
    upsetInt sig i (.leaf (.bang k A)) = some (some (.leaf (.bang k A))) := by
  classical simp [upsetInt, hik]
theorem upsetInt_leaf_bang_of_not_le_of_mem {k : I} (A : IntForm I At)
    (hik : ¬ i ≤ k) (hW : SubexpAxiom.W ∈ sig.f k) :
    upsetInt sig i (.leaf (.bang k A)) = some none := by classical simp [upsetInt, hik, hW]
theorem upsetInt_leaf_bang_of_not_le_of_not_mem {k : I} (A : IntForm I At)
    (hik : ¬ i ≤ k) (hW : SubexpAxiom.W ∉ sig.f k) :
    upsetInt sig i (.leaf (.bang k A)) = none := by classical simp [upsetInt, hik, hW]
theorem upsetInt_leaf_eq_some_iff (G : IntForm I At) (s : Struct (IntForm I At)) :
    upsetInt sig i (.leaf G) = some s ↔
      ∃ k A, G = .bang k A ∧ ((i ≤ k ∧ s = some (.leaf (.bang k A))) ∨
        (¬ i ≤ k ∧ SubexpAxiom.W ∈ sig.f k ∧ s = none)) := by
  classical
  cases G with
  | bang k A =>
    by_cases hik : i ≤ k <;> by_cases hW : SubexpAxiom.W ∈ sig.f k <;>
      simp [upsetInt, hik, hW] <;> grind
  | _ => simp
private theorem upsetInt_node_eq_some (l r : BinTree (IntForm I At)) (s : Struct (IntForm I At)) :
    upsetInt sig i (.node l r) = some s ↔
      ∃ s₁ s₂, upsetInt sig i l = some s₁ ∧ upsetInt sig i r = some s₂ ∧
        s = Struct.merge s₁ s₂ := by
  cases hl : upsetInt sig i l <;> cases hr : upsetInt sig i r <;>
    simp [upsetInt, hl, hr, Option.map₂, eq_comm]
@[simp] theorem upsetIntStruct_none : upsetIntStruct (At := At) sig i none = some none := by rfl
@[simp] theorem upsetIntStruct_empty :
    upsetIntStruct (At := At) sig i Struct.empty = some none := by rw [struct_empty_eq_none]; rfl
@[simp] theorem upsetIntStruct_some (Γ : BinTree (IntForm I At)) :
    upsetIntStruct sig i (some Γ) = upsetInt sig i Γ := by rfl
@[simp] theorem upsetIntStruct_merge (s₁ s₂ : Struct (IntForm I At)) :
    upsetIntStruct sig i (Struct.merge s₁ s₂) =
      Option.map₂ Struct.merge (upsetIntStruct sig i s₁) (upsetIntStruct sig i s₂) := by
  cases s₁ with
  | none => cases h₂ : upsetIntStruct sig i s₂ <;> simp [Option.map₂, h₂]
  | some t₁ =>
    cases s₂ with
    | none => cases h₁ : upsetInt sig i t₁ <;> simp [Option.map₂, h₁]
    | some t₂ => simp
@[simp] theorem upsetInt_rev (Γ : BinTree (IntForm I At)) :
    upsetInt sig i Γ.rev = (upsetInt sig i Γ).map Struct.rev := by
  induction Γ with
  | leaf G =>
    classical simp only [BinTree.rev_leaf]
    cases G with
    | bang k A =>
      by_cases hik : i ≤ k <;> by_cases hW : SubexpAxiom.W ∈ sig.f k <;> simp [upsetInt, hik, hW]
    | _ => simp
  | node l r ihl ihr =>
    simp only [BinTree.rev_node, upsetInt_node, ihl, ihr]
    cases upsetInt sig i l <;> cases upsetInt sig i r <;> simp [Option.map₂]
@[simp] theorem upsetIntStruct_rev (s : Struct (IntForm I At)) :
    upsetIntStruct sig i (Struct.rev s) = (upsetIntStruct sig i s).map Struct.rev := by
  cases s <;> simp

/-- Every leaf in `Γ'` when `upsetInt sig i Γ = some Γ'` has the form `!^j A` with `i ≤ j`. -/
theorem AllBangAx.of_mem_upsetInt {Γ : BinTree (IntForm I At)} {Γ' : Struct (IntForm I At)}
    (h : upsetInt sig i Γ = some Γ') {G : IntForm I At} (hG : G ∈ Struct.leaves Γ') :
    ∃ j A, G = .bang j A ∧ i ≤ j := by
  induction Γ generalizing Γ' with
  | leaf G₀ =>
    obtain ⟨k, A, rfl, ⟨hik, rfl⟩ | ⟨_, _, rfl⟩⟩ := (upsetInt_leaf_eq_some_iff G₀ Γ').mp h
    · simp only [Struct.leaves_some, BinTree.leaves_leaf, List.mem_singleton] at hG
      exact ⟨k, A, hG, hik⟩
    · simp at hG
  | node l r ihl ihr =>
    obtain ⟨s₁, s₂, hl, hr, rfl⟩ := (upsetInt_node_eq_some l r Γ').mp h
    simp only [Struct.leaves_merge, List.mem_append] at hG
    exact hG.elim (ihl hl) (ihr hr)

/-- If `ax ∈ sig.f i` and `upsetInt sig i Γ = some Γ'`, then `AllBangAxStruct sig ax Γ'`. -/
theorem AllBangAxStruct.of_upsetInt {ax : SubexpAxiom} (hax : ax ∈ sig.f i)
    {Γ : BinTree (IntForm I At)} {Γ' : Struct (IntForm I At)}
    (h : upsetInt sig i Γ = some Γ') : AllBangAxStruct sig ax Γ' := by
  rw [AllBangAxStruct.iff_forall_mem_leaves]
  exact fun _ hG => let ⟨j, A, hEq, hij⟩ := AllBangAx.of_mem_upsetInt h hG
    ⟨j, A, hEq, sig.mono hij hax⟩
theorem upsetInt_of_forall_mem_leaves {Γ' : BinTree (IntForm I At)}
    (h : ∀ G ∈ Γ'.leaves, ∃ j A, G = .bang j A ∧ i ≤ j) :
    upsetInt sig i Γ' = some (some Γ') := by
  induction Γ' with
  | leaf G => obtain ⟨j, A, rfl, hij⟩ := h G (by simp); exact upsetInt_leaf_bang_of_le A hij
  | node l r ihl ihr =>
    simp [ihl (fun G hG => h G (by simp [hG])), ihr (fun G hG => h G (by simp [hG]))]

/-- Idempotence of `upsetInt`: if `Γ^{↑i} = Γ'` (non-empty), then `(Γ')^{↑i} = Γ'`. -/
theorem upsetInt_idem {Γ Γ' : BinTree (IntForm I At)}
    (h : upsetInt sig i Γ = some (some Γ')) : upsetInt sig i Γ' = some (some Γ') :=
  upsetInt_of_forall_mem_leaves (fun _ hG => AllBangAx.of_mem_upsetInt h (by simpa using hG))

/-- Idempotence of `upsetIntStruct`. -/
theorem upsetIntStruct_idem {s s' : Struct (IntForm I At)}
    (h : upsetIntStruct sig i s = some s') : upsetIntStruct sig i s' = some s' := by
  cases s with
  | none => cases h; rfl
  | some Γ => cases s' with | none => rfl | some Γ' => exact upsetInt_idem h

end UpsetInt

/-! ### Embedding Translation into Classical Formulas, Structures, and Contexts -/

namespace IntForm

variable {I At : Type*}

/-- Positive translation $\widehat{A}$ of an intuitionistic formula `A` into a classical formula,
mapping $A \to B$ to $\widehat{A}^\perp \parr \widehat{B}$ and $B \leftarrow A$ to
$\widehat{B} \parr \widehat{A}^\perp$. -/
def trans : IntForm I At → ClassForm I At
  | atom p => .atom p
  | tensor A B => .tensor A.trans B.trans
  | impR A B => .parr A.trans.neg B.trans
  | impL B A => .parr B.trans A.trans.neg
  | amp A B => .amp A.trans B.trans
  | oplus A B => .oplus A.trans B.trans
  | bang i A => .bang i A.trans
  | one => .one
  | top => .top

/-- Negative translation $\widehat{A}^\perp := (\widehat{A})^\perp$ of an intuitionistic formula. -/
def ntrans (A : IntForm I At) : ClassForm I At := A.trans.neg
theorem ntrans_def (A : IntForm I At) : A.ntrans = A.trans.neg := by rfl
@[simp] theorem trans_atom (p : At) : (atom p : IntForm I At).trans = .atom p := by rfl
@[simp] theorem trans_tensor (A B : IntForm I At) :
    (tensor A B).trans = .tensor A.trans B.trans := by rfl
@[simp] theorem trans_impR (A B : IntForm I At) : (impR A B).trans = .parr A.ntrans B.trans := by
  rfl
@[simp] theorem trans_impL (B A : IntForm I At) : (impL B A).trans = .parr B.trans A.ntrans := by
  rfl
@[simp] theorem trans_amp (A B : IntForm I At) : (amp A B).trans = .amp A.trans B.trans := by rfl
@[simp] theorem trans_oplus (A B : IntForm I At) :
    (oplus A B).trans = .oplus A.trans B.trans := by rfl
@[simp] theorem trans_bang (i : I) (A : IntForm I At) : (bang i A).trans = .bang i A.trans := by
  rfl
@[simp] theorem trans_one : (one : IntForm I At).trans = .one := by rfl
@[simp] theorem trans_top : (top : IntForm I At).trans = .top := by rfl
@[simp] theorem ntrans_atom (p : At) : (atom p : IntForm I At).ntrans = .coatom p := by
  simp [ntrans]
@[simp] theorem ntrans_tensor (A B : IntForm I At) :
    (tensor A B).ntrans = .parr B.ntrans A.ntrans := by simp [ntrans]
@[simp] theorem ntrans_impR (A B : IntForm I At) :
    (impR A B).ntrans = .tensor B.ntrans A.trans := by simp [ntrans]
@[simp] theorem ntrans_impL (B A : IntForm I At) :
    (impL B A).ntrans = .tensor A.trans B.ntrans := by simp [ntrans]
@[simp] theorem ntrans_amp (A B : IntForm I At) :
    (amp A B).ntrans = .oplus A.ntrans B.ntrans := by simp [ntrans]
@[simp] theorem ntrans_oplus (A B : IntForm I At) :
    (oplus A B).ntrans = .amp A.ntrans B.ntrans := by simp [ntrans]
@[simp] theorem ntrans_bang (i : I) (A : IntForm I At) :
    (bang i A).ntrans = .quest i A.ntrans := by simp [ntrans]
@[simp] theorem ntrans_one : (one : IntForm I At).ntrans = .bot := by simp [ntrans]
@[simp] theorem ntrans_top : (top : IntForm I At).ntrans = .zero := by simp [ntrans]
@[simp] theorem neg_trans (A : IntForm I At) : A.trans.neg = A.ntrans := by rfl
@[simp] theorem neg_ntrans (A : IntForm I At) : A.ntrans.neg = A.trans := ClassForm.neg_neg A.trans
@[simp] theorem size_trans (A : IntForm I At) : A.trans.size = A.size := by
  have hns : ∀ X : IntForm I At, X.ntrans.size = X.trans.size := fun X => by
    rw [ntrans_def, ClassForm.size_neg]
  induction A <;> simp [*]
@[simp] theorem size_ntrans (A : IntForm I At) : A.ntrans.size = A.size := by
  rw [ntrans_def, ClassForm.size_neg, size_trans]

/-- Disjointness of positive and negative formula translations: no classical formula is
simultaneously of the form $\widehat{A}$ and $\widehat{B}^\perp$. -/
theorem trans_ne_ntrans (A B : IntForm I At) : A.trans ≠ B.ntrans := by
  induction A generalizing B <;> cases B <;> simp [*]
private theorem ntrans_eq_ntrans_iff {A B : IntForm I At} :
    A.ntrans = B.ntrans ↔ A.trans = B.trans := by rw [ntrans_def, ntrans_def, ClassForm.neg_inj]

/-- Injectivity of the positive formula translation `IntForm.trans`. -/
@[simp] theorem trans_inj {A B : IntForm I At} : A.trans = B.trans ↔ A = B := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  induction A generalizing B <;> cases B <;>
    simp [ntrans_eq_ntrans_iff, trans_ne_ntrans, (trans_ne_ntrans _ _).symm] <;> grind

/-- Injectivity of the negative formula translation `IntForm.ntrans`. -/
@[simp] theorem ntrans_inj {A B : IntForm I At} : A.ntrans = B.ntrans ↔ A = B :=
  ntrans_eq_ntrans_iff.trans trans_inj

end IntForm

/-- Negative translation $\widehat{\Gamma}^\perp$ of a non-empty intuitionistic structure `Γ`,
reversing binary tree order (`(Γ, Δ)` maps to `(Δ̂⊥, Γ̂⊥)`). -/
def ntransTree {I At : Type*} (Γ : BinTree (IntForm I At)) : BinTree (ClassForm I At) :=
  Γ.rev.map IntForm.ntrans

/-- Negative translation $\widehat{\Gamma}^\perp$ extended to `Struct (IntForm I At)`. -/
def ntransStruct {I At : Type*} (Γ : Struct (IntForm I At)) : Struct (ClassForm I At) :=
  Struct.map IntForm.ntrans (Struct.rev Γ)

/-- Negative translation $\widehat{\Theta\{\cdot\}}^\perp$ of a single-hole intuitionistic context,
reversing sibling order around the hole. -/
def ntransCtx {I At : Type*} (Θ : Ctx (IntForm I At)) : Ctx (ClassForm I At) :=
  Θ.rev.map IntForm.ntrans

/-- Classical translation $(\widehat{\Gamma}^\perp, \widehat{C})$ of an intuitionistic sequent
$\Gamma \Rightarrow C$ (reducing to $\widehat{C}$ when $\Gamma = \varnothing$). -/
def translatedSequent {I At : Type*} (Γ : Struct (IntForm I At)) (C : IntForm I At) :
    BinTree (ClassForm I At) := Struct.mergeRight (ntransStruct Γ) (.leaf C.trans)

section TranslationAPI

variable {I At : Type*}

theorem ntransTree_def (Γ : BinTree (IntForm I At)) : ntransTree Γ = Γ.rev.map IntForm.ntrans := by
  rfl
theorem ntransStruct_def (Γ : Struct (IntForm I At)) :
    ntransStruct Γ = Struct.map IntForm.ntrans (Struct.rev Γ) := by rfl
theorem ntransCtx_def (Θ : Ctx (IntForm I At)) : ntransCtx Θ = Θ.rev.map IntForm.ntrans := by rfl
theorem translatedSequent_def (Γ : Struct (IntForm I At)) (C : IntForm I At) :
    translatedSequent Γ C = Struct.mergeRight (ntransStruct Γ) (.leaf C.trans) := by rfl
@[simp] theorem ntransTree_leaf (A : IntForm I At) : ntransTree (.leaf A) = .leaf A.ntrans := by
  simp [ntransTree]
@[simp] theorem ntransTree_node (Γ Δ : BinTree (IntForm I At)) :
    ntransTree (.node Γ Δ) = .node (ntransTree Δ) (ntransTree Γ) := by simp [ntransTree]
@[simp] theorem ntransTree_rev (Γ : BinTree (IntForm I At)) :
    ntransTree Γ.rev = (ntransTree Γ).rev := by simp [ntransTree]
@[simp] theorem leafCount_ntransTree (Γ : BinTree (IntForm I At)) :
    (ntransTree Γ).leafCount = Γ.leafCount := by simp [ntransTree]
theorem leaves_ntransTree (Γ : BinTree (IntForm I At)) :
    (ntransTree Γ).leaves = Γ.leaves.reverse.map IntForm.ntrans := by simp [ntransTree]

@[simp] theorem ntransTree_inj {Γ₁ Γ₂ : BinTree (IntForm I At)} :
    ntransTree Γ₁ = ntransTree Γ₂ ↔ Γ₁ = Γ₂ := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  induction Γ₁ generalizing Γ₂ with
  | leaf A => cases Γ₂ <;> simp
  | node l₁ r₁ ihl ihr =>
    cases Γ₂ with
    | leaf _ => simp
    | node _ _ =>
      simp only [ntransTree_node, BinTree.node.injEq]; exact fun ⟨hr, hl⟩ => ⟨ihl hl, ihr hr⟩

@[simp] theorem ntransStruct_none : ntransStruct (I := I) (At := At) none = none := by
  simp [ntransStruct]
@[simp] theorem ntransStruct_empty :
    ntransStruct (I := I) (At := At) Struct.empty = Struct.empty := by simp [ntransStruct]
@[simp] theorem ntransStruct_some (Γ : BinTree (IntForm I At)) :
    ntransStruct (some Γ) = some (ntransTree Γ) := by simp [ntransStruct, ntransTree]
@[simp] theorem ntransStruct_single (A : IntForm I At) :
    ntransStruct (Struct.single A) = Struct.single A.ntrans := by simp [ntransStruct]
@[simp] theorem ntransStruct_merge (s₁ s₂ : Struct (IntForm I At)) :
    ntransStruct (Struct.merge s₁ s₂) = Struct.merge (ntransStruct s₂) (ntransStruct s₁) := by
  cases s₁ <;> cases s₂ <;> simp
@[simp] theorem ntransTree_mergeRight (s : Struct (IntForm I At)) (t : BinTree (IntForm I At)) :
    ntransTree (Struct.mergeRight s t) = Struct.mergeLeft (ntransTree t) (ntransStruct s) := by
  cases s <;> simp
@[simp] theorem ntransTree_mergeLeft (t : BinTree (IntForm I At)) (s : Struct (IntForm I At)) :
    ntransTree (Struct.mergeLeft t s) = Struct.mergeRight (ntransStruct s) (ntransTree t) := by
  cases s <;> simp
@[simp] theorem ntransStruct_rev (s : Struct (IntForm I At)) :
    ntransStruct (Struct.rev s) = Struct.rev (ntransStruct s) := by cases s <;> simp
@[simp] theorem ntransStruct_eq_none_iff (s : Struct (IntForm I At)) :
    ntransStruct s = none ↔ s = none := by cases s <;> simp
@[simp] theorem leafCount_ntransStruct (s : Struct (IntForm I At)) :
    Struct.leafCount (ntransStruct s) = Struct.leafCount s := by cases s <;> simp
@[simp] theorem ntransStruct_inj {s₁ s₂ : Struct (IntForm I At)} :
    ntransStruct s₁ = ntransStruct s₂ ↔ s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp
@[simp] theorem ntransCtx_hole : ntransCtx (I := I) (At := At) .hole = .hole := by simp [ntransCtx]
@[simp] theorem ntransCtx_left (Θ : Ctx (IntForm I At)) (r : BinTree (IntForm I At)) :
    ntransCtx (.left Θ r) = .right (ntransTree r) (ntransCtx Θ) := by simp [ntransCtx, ntransTree]
@[simp] theorem ntransCtx_right (l : BinTree (IntForm I At)) (Θ : Ctx (IntForm I At)) :
    ntransCtx (.right l Θ) = .left (ntransCtx Θ) (ntransTree l) := by simp [ntransCtx, ntransTree]
@[simp] theorem ntransCtx_comp (Θ₁ Θ₂ : Ctx (IntForm I At)) :
    ntransCtx (Θ₁.comp Θ₂) = (ntransCtx Θ₁).comp (ntransCtx Θ₂) := by simp [ntransCtx]
@[simp] theorem ntransCtx_fill (Θ : Ctx (IntForm I At)) (Δ : BinTree (IntForm I At)) :
    (ntransCtx Θ).fill (ntransTree Δ) = ntransTree (Θ.fill Δ) := by
  simp [ntransCtx, ntransTree, ← Ctx.map_fill]
@[simp] theorem ntransCtx_fillStruct (Θ : Ctx (IntForm I At)) (s : Struct (IntForm I At)) :
    (ntransCtx Θ).fillStruct (ntransStruct s) = ntransStruct (Θ.fillStruct s) := by
  simp [ntransCtx, ntransStruct, ← Ctx.map_fillStruct]
@[simp] theorem ntransCtx_eq_hole_iff (Θ : Ctx (IntForm I At)) :
    ntransCtx Θ = .hole ↔ Θ = .hole := by cases Θ <;> simp

@[simp] theorem ntransCtx_inj {Θ₁ Θ₂ : Ctx (IntForm I At)} :
    ntransCtx Θ₁ = ntransCtx Θ₂ ↔ Θ₁ = Θ₂ := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  induction Θ₁ generalizing Θ₂ with
  | hole => cases Θ₂ <;> simp
  | left c₁ r₁ ih =>
    cases Θ₂ with
    | left c₂ r₂ =>
      simp only [ntransCtx_left, Ctx.right.injEq, ntransTree_inj]
      exact fun ⟨hr, hc⟩ => congrArg₂ Ctx.left (ih hc) hr
    | _ => simp
  | right l₁ c₁ ih =>
    cases Θ₂ with
    | right l₂ c₂ =>
      simp only [ntransCtx_right, Ctx.left.injEq, ntransTree_inj]
      exact fun ⟨hc, hl⟩ => congrArg₂ Ctx.right hl (ih hc)
    | _ => simp

/-- Designating the hole of `ntransCtx Θ` coincides with negatively translating `designateRev Θ`. -/
theorem designate_ntransCtx (Θ : Ctx (IntForm I At)) :
    designate (ntransCtx Θ) = ntransStruct (designateRev Θ) := by
  rw [ntransCtx_def, designate_map, designate_rev_eq, ntransStruct_def]

@[simp] theorem translatedSequent_none (C : IntForm I At) :
    translatedSequent (I := I) none C = .leaf C.trans := by simp [translatedSequent]
@[simp] theorem translatedSequent_empty (C : IntForm I At) :
    translatedSequent (I := I) Struct.empty C = .leaf C.trans := by simp [translatedSequent]
@[simp] theorem translatedSequent_some (Γ : BinTree (IntForm I At)) (C : IntForm I At) :
    translatedSequent (some Γ) C = .node (ntransTree Γ) (.leaf C.trans) := by
  simp [translatedSequent]
@[simp] theorem translatedSequent_inj {Γ₁ Γ₂ : Struct (IntForm I At)} {C₁ C₂ : IntForm I At} :
    translatedSequent Γ₁ C₁ = translatedSequent Γ₂ C₂ ↔ Γ₁ = Γ₂ ∧ C₁ = C₂ := by
  cases Γ₁ <;> cases Γ₂ <;> simp

end TranslationAPI

section SubexpTranslationBridge

variable {I At : Type*} [Preorder I] (sig : SDML I)

/-- Negative tree translation intertwines `AllQuestAx` on classical formulas with `AllBangAx`. -/
@[simp] theorem AllQuestAx_ntransTree_iff (ax : SubexpAxiom) (Δ : BinTree (IntForm I At)) :
    AllQuestAx sig ax (ntransTree Δ) ↔ AllBangAx sig ax Δ := by
  induction Δ with
  | leaf G => cases G <;> simp [AllQuestAx.leaf_iff]
  | node l r ihl ihr => simp [ihl, ihr, and_comm]

/-- Negative structure translation intertwines `AllQuestAxStruct` with `AllBangAxStruct`. -/
@[simp] theorem AllQuestAxStruct_ntransStruct_iff (ax : SubexpAxiom) (s : Struct (IntForm I At)) :
    AllQuestAxStruct sig ax (ntransStruct s) ↔ AllBangAxStruct sig ax s := by cases s <;> simp

private theorem upsetClassical_leaf_of_forall_ne_quest {i : I} (G : ClassForm I At)
    (h : ∀ k F, G ≠ .quest k F) : upsetClassical sig i (.leaf G) = none := by
  cases hu : upsetClassical sig i (.leaf G) with
  | none => rfl
  | some s =>
    obtain ⟨k, F, hEq, _⟩ := (upsetClassical_leaf_eq_some_iff G s).mp hu
    exact False.elim (h k F hEq)

/-- Classical upset on a negatively translated tree equals the negative structure translation of
the intuitionistic upset. -/
@[simp] theorem upsetClassical_ntransTree (i : I) (Γ : BinTree (IntForm I At)) :
    upsetClassical sig i (ntransTree Γ) = (upsetInt sig i Γ).map ntransStruct := by
  induction Γ with
  | leaf G =>
    classical
    cases G with
    | bang k A =>
      by_cases hik : i ≤ k
      · simp [upsetClassical_leaf_quest_of_le, upsetInt_leaf_bang_of_le, hik]
      · by_cases hW : SubexpAxiom.W ∈ sig.f k
        · simp [upsetClassical_leaf_quest_of_not_le_of_mem,
            upsetInt_leaf_bang_of_not_le_of_mem, hik, hW]
        · simp [upsetClassical_leaf_quest_of_not_le_of_not_mem,
            upsetInt_leaf_bang_of_not_le_of_not_mem, hik, hW]
    | _ =>
      simp only [ntransTree_leaf, upsetInt_leaf_atom, upsetInt_leaf_tensor, upsetInt_leaf_impR,
        upsetInt_leaf_impL, upsetInt_leaf_amp, upsetInt_leaf_oplus, upsetInt_leaf_one,
        upsetInt_leaf_top, Option.map_none]
      exact upsetClassical_leaf_of_forall_ne_quest sig _ (by simp)
  | node l r ihl ihr =>
    simp only [ntransTree_node, upsetClassical_node, upsetInt_node, ihl, ihr]
    cases upsetInt sig i l <;> cases upsetInt sig i r <;> simp [Option.map₂]

/-- Classical upset on a negatively translated structure equals the negative structure translation
of the intuitionistic structure upset. -/
@[simp] theorem upsetClassicalStruct_ntransStruct (i : I) (s : Struct (IntForm I At)) :
    upsetClassicalStruct sig i (ntransStruct s) = (upsetIntStruct sig i s).map ntransStruct := by
  cases s <;> simp

end SubexpTranslationBridge

/-! ### Intuitionistic Structured Sequent Systems $\mathsf{acLL}_\Sigma$ and
$\mathsf{acLL}^+_\Sigma$ -/

/-- Cut-free intuitionistic structured sequent system $\mathsf{acLL}_\Sigma \setminus
\{\mathsf{cut}\}$ over an `SDML` signature `sig`, equipped with the two subexponential
associativity rules `bangA1` (`A1L`) and `bangA2` (`A2R`). -/
inductive AcLLCutFree {I At : Type*} [Preorder I] (sig : SDML I) :
    Struct (IntForm I At) → IntForm I At → Prop
  | init (A) : AcLLCutFree sig (some (.leaf A)) A
  | tensorL (Θ : Ctx (IntForm I At)) (A B C) :
      AcLLCutFree sig (some (Θ.fill (.node (.leaf A) (.leaf B)))) C →
      AcLLCutFree sig (some (Θ.fill (.leaf (.tensor A B)))) C
  | tensorR (Γ Δ) (A B) : AcLLCutFree sig Γ A → AcLLCutFree sig Δ B →
      AcLLCutFree sig (Struct.merge Γ Δ) (.tensor A B)
  | impRL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLLCutFree sig Δ A →
      AcLLCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLCutFree sig (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C
  | impRR (Γ) (A B) : AcLLCutFree sig (some (Struct.mergeLeft (.leaf A) Γ)) B →
      AcLLCutFree sig Γ (.impR A B)
  | impLL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLLCutFree sig Δ A →
      AcLLCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLCutFree sig (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C
  | impLR (Γ) (A B) : AcLLCutFree sig (some (Struct.mergeRight Γ (.leaf A))) B →
      AcLLCutFree sig Γ (.impL B A)
  | oplusL (Θ : Ctx (IntForm I At)) (A B C) : AcLLCutFree sig (some (Θ.fill (.leaf A))) C →
      AcLLCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLCutFree sig (some (Θ.fill (.leaf (.oplus A B)))) C
  | oplusR1 (Γ) (A₁ A₂) : AcLLCutFree sig Γ A₁ → AcLLCutFree sig Γ (.oplus A₁ A₂)
  | oplusR2 (Γ) (A₁ A₂) : AcLLCutFree sig Γ A₂ → AcLLCutFree sig Γ (.oplus A₁ A₂)
  | ampL1 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLLCutFree sig (some (Θ.fill (.leaf A₁))) C →
      AcLLCutFree sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampL2 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLLCutFree sig (some (Θ.fill (.leaf A₂))) C →
      AcLLCutFree sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampR (Γ) (A B) : AcLLCutFree sig Γ A → AcLLCutFree sig Γ B → AcLLCutFree sig Γ (.amp A B)
  | oneL (Θ : Ctx (IntForm I At)) (C) : AcLLCutFree sig (Θ.fillStruct none) C →
      AcLLCutFree sig (some (Θ.fill (.leaf .one))) C
  | oneR : AcLLCutFree sig none .one
  | topR (Γ) : AcLLCutFree sig Γ .top
  | prom {Γ Γ' i A} : upsetIntStruct sig i Γ = some Γ' → AcLLCutFree sig Γ' A →
      AcLLCutFree sig Γ (.bang i A)
  | der (Θ : Ctx (IntForm I At)) (i A C) : AcLLCutFree sig (some (Θ.fill (.leaf A))) C →
      AcLLCutFree sig (some (Θ.fill (.leaf (.bang i A)))) C
  | bangW {Θ : Ctx (IntForm I At)} {Δ C} : AllBangAx sig .W Δ →
      AcLLCutFree sig (Θ.fillStruct none) C → AcLLCutFree sig (some (Θ.fill Δ)) C
  | bangC {K : ContractCtx (IntForm I At)} {Δ Γ' C} : K.hasKeep = true → AllBangAx sig .C Δ →
      K.plugKeep Δ = some Γ' → AcLLCutFree sig (some (K.plugBothTree Δ)) C →
      AcLLCutFree sig (some Γ') C
  | bangE1 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLLCutFree sig (some (Θ.fill (.node Ψ Δ))) C → AcLLCutFree sig (some (Θ.fill (.node Δ Ψ))) C
  | bangE2 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLLCutFree sig (some (Θ.fill (.node Δ Ψ))) C → AcLLCutFree sig (some (Θ.fill (.node Ψ Δ))) C
  | bangA1 {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₁ →
      AcLLCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2 {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₃ →
      AcLLCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C

/-- Full intuitionistic structured sequent system $\mathsf{acLL}_\Sigma$ including `cut`. -/
inductive AcLL {I At : Type*} [Preorder I] (sig : SDML I) :
    Struct (IntForm I At) → IntForm I At → Prop
  | init (A) : AcLL sig (some (.leaf A)) A
  | tensorL (Θ : Ctx (IntForm I At)) (A B C) :
      AcLL sig (some (Θ.fill (.node (.leaf A) (.leaf B)))) C →
      AcLL sig (some (Θ.fill (.leaf (.tensor A B)))) C
  | tensorR (Γ Δ) (A B) : AcLL sig Γ A → AcLL sig Δ B → AcLL sig (Struct.merge Γ Δ) (.tensor A B)
  | impRL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLL sig Δ A →
      AcLL sig (some (Θ.fill (.leaf B))) C →
      AcLL sig (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C
  | impRR (Γ) (A B) : AcLL sig (some (Struct.mergeLeft (.leaf A) Γ)) B → AcLL sig Γ (.impR A B)
  | impLL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLL sig Δ A →
      AcLL sig (some (Θ.fill (.leaf B))) C →
      AcLL sig (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C
  | impLR (Γ) (A B) : AcLL sig (some (Struct.mergeRight Γ (.leaf A))) B → AcLL sig Γ (.impL B A)
  | oplusL (Θ : Ctx (IntForm I At)) (A B C) : AcLL sig (some (Θ.fill (.leaf A))) C →
      AcLL sig (some (Θ.fill (.leaf B))) C → AcLL sig (some (Θ.fill (.leaf (.oplus A B)))) C
  | oplusR1 (Γ) (A₁ A₂) : AcLL sig Γ A₁ → AcLL sig Γ (.oplus A₁ A₂)
  | oplusR2 (Γ) (A₁ A₂) : AcLL sig Γ A₂ → AcLL sig Γ (.oplus A₁ A₂)
  | ampL1 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLL sig (some (Θ.fill (.leaf A₁))) C →
      AcLL sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampL2 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLL sig (some (Θ.fill (.leaf A₂))) C →
      AcLL sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampR (Γ) (A B) : AcLL sig Γ A → AcLL sig Γ B → AcLL sig Γ (.amp A B)
  | oneL (Θ : Ctx (IntForm I At)) (C) : AcLL sig (Θ.fillStruct none) C →
      AcLL sig (some (Θ.fill (.leaf .one))) C
  | oneR : AcLL sig none .one
  | topR (Γ) : AcLL sig Γ .top
  | prom {Γ Γ' i A} : upsetIntStruct sig i Γ = some Γ' → AcLL sig Γ' A → AcLL sig Γ (.bang i A)
  | der (Θ : Ctx (IntForm I At)) (i A C) : AcLL sig (some (Θ.fill (.leaf A))) C →
      AcLL sig (some (Θ.fill (.leaf (.bang i A)))) C
  | bangW {Θ : Ctx (IntForm I At)} {Δ C} : AllBangAx sig .W Δ → AcLL sig (Θ.fillStruct none) C →
      AcLL sig (some (Θ.fill Δ)) C
  | bangC {K : ContractCtx (IntForm I At)} {Δ Γ' C} : K.hasKeep = true → AllBangAx sig .C Δ →
      K.plugKeep Δ = some Γ' → AcLL sig (some (K.plugBothTree Δ)) C → AcLL sig (some Γ') C
  | bangE1 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLL sig (some (Θ.fill (.node Ψ Δ))) C → AcLL sig (some (Θ.fill (.node Δ Ψ))) C
  | bangE2 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLL sig (some (Θ.fill (.node Δ Ψ))) C → AcLL sig (some (Θ.fill (.node Ψ Δ))) C
  | bangA1 {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₁ →
      AcLL sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLL sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2 {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₃ →
      AcLL sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLL sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | cut (Θ : Ctx (IntForm I At)) (Δ) (A C) : AcLL sig Δ A → AcLL sig (some (Θ.fill (.leaf A))) C →
      AcLL sig (Θ.fillStruct Δ) C

/-- Cut-free extended intuitionistic system $\mathsf{acLL}^+_\Sigma \setminus \{\mathsf{cut}\}$,
replacing the two associativity rules of $\mathsf{acLL}_\Sigma$ with the six subexponential
associativity rules `bangA1L`, `bangA1M`, `bangA1R`, `bangA2L`, `bangA2M`, and `bangA2R`. -/
inductive AcLLPlusCutFree {I At : Type*} [Preorder I] (sig : SDML I) :
    Struct (IntForm I At) → IntForm I At → Prop
  | init (A) : AcLLPlusCutFree sig (some (.leaf A)) A
  | tensorL (Θ : Ctx (IntForm I At)) (A B C) :
      AcLLPlusCutFree sig (some (Θ.fill (.node (.leaf A) (.leaf B)))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf (.tensor A B)))) C
  | tensorR (Γ Δ) (A B) : AcLLPlusCutFree sig Γ A → AcLLPlusCutFree sig Δ B →
      AcLLPlusCutFree sig (Struct.merge Γ Δ) (.tensor A B)
  | impRL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLLPlusCutFree sig Δ A →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLPlusCutFree sig (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C
  | impRR (Γ) (A B) : AcLLPlusCutFree sig (some (Struct.mergeLeft (.leaf A) Γ)) B →
      AcLLPlusCutFree sig Γ (.impR A B)
  | impLL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLLPlusCutFree sig Δ A →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLPlusCutFree sig (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C
  | impLR (Γ) (A B) : AcLLPlusCutFree sig (some (Struct.mergeRight Γ (.leaf A))) B →
      AcLLPlusCutFree sig Γ (.impL B A)
  | oplusL (Θ : Ctx (IntForm I At)) (A B C) : AcLLPlusCutFree sig (some (Θ.fill (.leaf A))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf (.oplus A B)))) C
  | oplusR1 (Γ) (A₁ A₂) : AcLLPlusCutFree sig Γ A₁ → AcLLPlusCutFree sig Γ (.oplus A₁ A₂)
  | oplusR2 (Γ) (A₁ A₂) : AcLLPlusCutFree sig Γ A₂ → AcLLPlusCutFree sig Γ (.oplus A₁ A₂)
  | ampL1 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLLPlusCutFree sig (some (Θ.fill (.leaf A₁))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampL2 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLLPlusCutFree sig (some (Θ.fill (.leaf A₂))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampR (Γ) (A B) : AcLLPlusCutFree sig Γ A → AcLLPlusCutFree sig Γ B →
      AcLLPlusCutFree sig Γ (.amp A B)
  | oneL (Θ : Ctx (IntForm I At)) (C) : AcLLPlusCutFree sig (Θ.fillStruct none) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf .one))) C
  | oneR : AcLLPlusCutFree sig none .one
  | topR (Γ) : AcLLPlusCutFree sig Γ .top
  | prom {Γ Γ' i A} : upsetIntStruct sig i Γ = some Γ' → AcLLPlusCutFree sig Γ' A →
      AcLLPlusCutFree sig Γ (.bang i A)
  | der (Θ : Ctx (IntForm I At)) (i A C) : AcLLPlusCutFree sig (some (Θ.fill (.leaf A))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.leaf (.bang i A)))) C
  | bangW {Θ : Ctx (IntForm I At)} {Δ C} : AllBangAx sig .W Δ →
      AcLLPlusCutFree sig (Θ.fillStruct none) C → AcLLPlusCutFree sig (some (Θ.fill Δ)) C
  | bangC {K : ContractCtx (IntForm I At)} {Δ Γ' C} : K.hasKeep = true → AllBangAx sig .C Δ →
      K.plugKeep Δ = some Γ' → AcLLPlusCutFree sig (some (K.plugBothTree Δ)) C →
      AcLLPlusCutFree sig (some Γ') C
  | bangE1 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLLPlusCutFree sig (some (Θ.fill (.node Ψ Δ))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ Ψ))) C
  | bangE2 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ Ψ))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node Ψ Δ))) C
  | bangA1L {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₁ →
      AcLLPlusCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA1M {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₂ →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA1R {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₃ →
      AcLLPlusCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2L {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₁ →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA2M {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₂ →
      AcLLPlusCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2R {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₃ →
      AcLLPlusCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLPlusCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C

/-- Full extended intuitionistic system $\mathsf{acLL}^+_\Sigma$ including `cut` and all six
subexponential associativity rules. -/
inductive AcLLPlus {I At : Type*} [Preorder I] (sig : SDML I) :
    Struct (IntForm I At) → IntForm I At → Prop
  | init (A) : AcLLPlus sig (some (.leaf A)) A
  | tensorL (Θ : Ctx (IntForm I At)) (A B C) :
      AcLLPlus sig (some (Θ.fill (.node (.leaf A) (.leaf B)))) C →
      AcLLPlus sig (some (Θ.fill (.leaf (.tensor A B)))) C
  | tensorR (Γ Δ) (A B) : AcLLPlus sig Γ A → AcLLPlus sig Δ B →
      AcLLPlus sig (Struct.merge Γ Δ) (.tensor A B)
  | impRL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLLPlus sig Δ A →
      AcLLPlus sig (some (Θ.fill (.leaf B))) C →
      AcLLPlus sig (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C
  | impRR (Γ) (A B) : AcLLPlus sig (some (Struct.mergeLeft (.leaf A) Γ)) B →
      AcLLPlus sig Γ (.impR A B)
  | impLL (Θ : Ctx (IntForm I At)) (Δ) (A B C) : AcLLPlus sig Δ A →
      AcLLPlus sig (some (Θ.fill (.leaf B))) C →
      AcLLPlus sig (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C
  | impLR (Γ) (A B) : AcLLPlus sig (some (Struct.mergeRight Γ (.leaf A))) B →
      AcLLPlus sig Γ (.impL B A)
  | oplusL (Θ : Ctx (IntForm I At)) (A B C) : AcLLPlus sig (some (Θ.fill (.leaf A))) C →
      AcLLPlus sig (some (Θ.fill (.leaf B))) C → AcLLPlus sig (some (Θ.fill (.leaf (.oplus A B)))) C
  | oplusR1 (Γ) (A₁ A₂) : AcLLPlus sig Γ A₁ → AcLLPlus sig Γ (.oplus A₁ A₂)
  | oplusR2 (Γ) (A₁ A₂) : AcLLPlus sig Γ A₂ → AcLLPlus sig Γ (.oplus A₁ A₂)
  | ampL1 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLLPlus sig (some (Θ.fill (.leaf A₁))) C →
      AcLLPlus sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampL2 (Θ : Ctx (IntForm I At)) (A₁ A₂ C) : AcLLPlus sig (some (Θ.fill (.leaf A₂))) C →
      AcLLPlus sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampR (Γ) (A B) : AcLLPlus sig Γ A → AcLLPlus sig Γ B → AcLLPlus sig Γ (.amp A B)
  | oneL (Θ : Ctx (IntForm I At)) (C) : AcLLPlus sig (Θ.fillStruct none) C →
      AcLLPlus sig (some (Θ.fill (.leaf .one))) C
  | oneR : AcLLPlus sig none .one
  | topR (Γ) : AcLLPlus sig Γ .top
  | prom {Γ Γ' i A} : upsetIntStruct sig i Γ = some Γ' → AcLLPlus sig Γ' A →
      AcLLPlus sig Γ (.bang i A)
  | der (Θ : Ctx (IntForm I At)) (i A C) : AcLLPlus sig (some (Θ.fill (.leaf A))) C →
      AcLLPlus sig (some (Θ.fill (.leaf (.bang i A)))) C
  | bangW {Θ : Ctx (IntForm I At)} {Δ C} : AllBangAx sig .W Δ → AcLLPlus sig (Θ.fillStruct none) C →
      AcLLPlus sig (some (Θ.fill Δ)) C
  | bangC {K : ContractCtx (IntForm I At)} {Δ Γ' C} : K.hasKeep = true → AllBangAx sig .C Δ →
      K.plugKeep Δ = some Γ' → AcLLPlus sig (some (K.plugBothTree Δ)) C → AcLLPlus sig (some Γ') C
  | bangE1 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLLPlus sig (some (Θ.fill (.node Ψ Δ))) C → AcLLPlus sig (some (Θ.fill (.node Δ Ψ))) C
  | bangE2 {Θ : Ctx (IntForm I At)} {Δ Ψ C} : AllBangAx sig .E Δ →
      AcLLPlus sig (some (Θ.fill (.node Δ Ψ))) C → AcLLPlus sig (some (Θ.fill (.node Ψ Δ))) C
  | bangA1L {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₁ →
      AcLLPlus sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLPlus sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA1M {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₂ →
      AcLLPlus sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLPlus sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA1R {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A1 Δ₃ →
      AcLLPlus sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLPlus sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2L {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₁ →
      AcLLPlus sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLPlus sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA2M {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₂ →
      AcLLPlus sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLPlus sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2R {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C} : AllBangAx sig .A2 Δ₃ →
      AcLLPlus sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLPlus sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | cut (Θ : Ctx (IntForm I At)) (Δ) (A C) : AcLLPlus sig Δ A →
      AcLLPlus sig (some (Θ.fill (.leaf A))) C → AcLLPlus sig (Θ.fillStruct Δ) C

/-! ### System Embeddings and Associativity-Free Equivalence -/

section SystemEmbeddings

variable {I At : Type*} [Preorder I] {sig : SDML I}

/-- Every cut-free `AcLLCutFree` derivation embeds into `AcLL`. -/
theorem AcLLCutFree.toAcLL {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLCutFree sig Γ C) : AcLL sig Γ C := by
  induction h
  case oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  case oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  case ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  case ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  all_goals solve_by_elim [AcLL.init, AcLL.tensorL, AcLL.tensorR, AcLL.impRL, AcLL.impRR,
    AcLL.impLL, AcLL.impLR, AcLL.oplusL, AcLL.ampR, AcLL.oneL, AcLL.oneR, AcLL.topR,
    AcLL.prom, AcLL.der, AcLL.bangW, AcLL.bangC, AcLL.bangE1, AcLL.bangE2, AcLL.bangA1, AcLL.bangA2]

/-- Every cut-free `AcLLPlusCutFree` derivation embeds into `AcLLPlus`. -/
theorem AcLLPlusCutFree.toAcLLPlus {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLPlusCutFree sig Γ C) : AcLLPlus sig Γ C := by
  induction h
  case oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  case oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  case ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  case ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  all_goals solve_by_elim [AcLLPlus.init, AcLLPlus.tensorL, AcLLPlus.tensorR, AcLLPlus.impRL,
    AcLLPlus.impRR, AcLLPlus.impLL, AcLLPlus.impLR, AcLLPlus.oplusL, AcLLPlus.ampR,
    AcLLPlus.oneL, AcLLPlus.oneR, AcLLPlus.topR, AcLLPlus.prom, AcLLPlus.der, AcLLPlus.bangW,
    AcLLPlus.bangC, AcLLPlus.bangE1, AcLLPlus.bangE2, AcLLPlus.bangA1L, AcLLPlus.bangA1M,
    AcLLPlus.bangA1R, AcLLPlus.bangA2L, AcLLPlus.bangA2M, AcLLPlus.bangA2R]

/-- Every `AcLLCutFree` derivation embeds into `AcLLPlusCutFree` (`bangA1` is `bangA1L` and
`bangA2` is `bangA2R`). -/
theorem AcLLCutFree.toAcLLPlusCutFree {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLCutFree sig Γ C) : AcLLPlusCutFree sig Γ C := by
  induction h
  case oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  case oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  case ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  case ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  all_goals solve_by_elim [AcLLPlusCutFree.init, AcLLPlusCutFree.tensorL, AcLLPlusCutFree.tensorR,
    AcLLPlusCutFree.impRL, AcLLPlusCutFree.impRR, AcLLPlusCutFree.impLL, AcLLPlusCutFree.impLR,
    AcLLPlusCutFree.oplusL, AcLLPlusCutFree.ampR, AcLLPlusCutFree.oneL, AcLLPlusCutFree.oneR,
    AcLLPlusCutFree.topR, AcLLPlusCutFree.prom, AcLLPlusCutFree.der, AcLLPlusCutFree.bangW,
    AcLLPlusCutFree.bangC, AcLLPlusCutFree.bangE1, AcLLPlusCutFree.bangE2,
    AcLLPlusCutFree.bangA1L, AcLLPlusCutFree.bangA2R]

/-- Every `AcLL` derivation embeds into `AcLLPlus`. -/
theorem AcLL.toAcLLPlus {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLL sig Γ C) : AcLLPlus sig Γ C := by
  induction h
  case oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  case oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  case ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  case ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  case cut Θ Δ A C _ _ ih₁ ih₂ => exact .cut Θ Δ A C ih₁ ih₂
  all_goals solve_by_elim [AcLLPlus.init, AcLLPlus.tensorL, AcLLPlus.tensorR, AcLLPlus.impRL,
    AcLLPlus.impRR, AcLLPlus.impLL, AcLLPlus.impLR, AcLLPlus.oplusL, AcLLPlus.ampR,
    AcLLPlus.oneL, AcLLPlus.oneR, AcLLPlus.topR, AcLLPlus.prom, AcLLPlus.der, AcLLPlus.bangW,
    AcLLPlus.bangC, AcLLPlus.bangE1, AcLLPlus.bangE2, AcLLPlus.bangA1L, AcLLPlus.bangA2R]

private theorem not_allBangAx_of_forall_not_mem {ax : SubexpAxiom}
    (hno : ∀ i, ax ∉ sig.f i) (Δ : BinTree (IntForm I At)) : ¬ AllBangAx sig ax Δ := by
  induction Δ with
  | leaf G => cases G <;> simp [hno]
  | node l _ ihl _ => exact fun ⟨hl, _⟩ => ihl hl

/-- When no subexponential label licenses `A1` or `A2`, `AcLLPlusCutFree` and `AcLLCutFree` have
identical theorems. -/
theorem acllPlusCutFree_iff_acllCutFree_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlusCutFree sig Γ C ↔ AcLLCutFree sig Γ C := by
  refine ⟨fun h => ?_, AcLLCutFree.toAcLLPlusCutFree⟩
  induction h
  case oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  case oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  case ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  case ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  all_goals try exact (not_allBangAx_of_forall_not_mem (fun i => (hno i).1) _ ‹_›).elim
  all_goals try exact (not_allBangAx_of_forall_not_mem (fun i => (hno i).2) _ ‹_›).elim
  all_goals solve_by_elim [AcLLCutFree.init, AcLLCutFree.tensorL, AcLLCutFree.tensorR,
    AcLLCutFree.impRL, AcLLCutFree.impRR, AcLLCutFree.impLL, AcLLCutFree.impLR,
    AcLLCutFree.oplusL, AcLLCutFree.ampR, AcLLCutFree.oneL, AcLLCutFree.oneR, AcLLCutFree.topR,
    AcLLCutFree.prom, AcLLCutFree.der, AcLLCutFree.bangW, AcLLCutFree.bangC,
    AcLLCutFree.bangE1, AcLLCutFree.bangE2]

/-- When no subexponential label licenses `A1` or `A2`, `AcLLPlus` and `AcLL` have identical
theorems. -/
theorem acllPlus_iff_acll_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlus sig Γ C ↔ AcLL sig Γ C := by
  refine ⟨fun h => ?_, AcLL.toAcLLPlus⟩
  induction h
  case oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  case oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  case ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  case ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  case cut Θ Δ A C _ _ ih₁ ih₂ => exact .cut Θ Δ A C ih₁ ih₂
  all_goals try exact (not_allBangAx_of_forall_not_mem (fun i => (hno i).1) _ ‹_›).elim
  all_goals try exact (not_allBangAx_of_forall_not_mem (fun i => (hno i).2) _ ‹_›).elim
  all_goals solve_by_elim [AcLL.init, AcLL.tensorL, AcLL.tensorR, AcLL.impRL, AcLL.impRR,
    AcLL.impLL, AcLL.impLR, AcLL.oplusL, AcLL.ampR, AcLL.oneL, AcLL.oneR, AcLL.topR,
    AcLL.prom, AcLL.der, AcLL.bangW, AcLL.bangC, AcLL.bangE1, AcLL.bangE2]

private theorem no_assoc_of_subset_cwe (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E}) :
    ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i := fun i => by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> { rcases hsub i h with h1 | h1 | h1 <;> cases h1 }

/-- Corollary: when `sig.f i ⊆ {C, W, E}` for every label `i`, `AcLLPlusCutFree` and `AcLLCutFree`
coincide. -/
theorem acllPlusCutFree_iff_acllCutFree_of_subset_cwe
    (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E}) {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlusCutFree sig Γ C ↔ AcLLCutFree sig Γ C :=
  acllPlusCutFree_iff_acllCutFree_of_no_assoc (no_assoc_of_subset_cwe hsub)

/-- Corollary: when `sig.f i ⊆ {C, W, E}` for every label `i`, `AcLLPlus` and `AcLL` coincide. -/
theorem acllPlus_iff_acll_of_subset_cwe
    (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E}) {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlus sig Γ C ↔ AcLL sig Γ C :=
  acllPlus_iff_acll_of_no_assoc (no_assoc_of_subset_cwe hsub)

end SystemEmbeddings

/-! ### Soundness of the Embedding into $\mathsf{CacLL}_\Sigma$ -/

section SoundnessHelpers

variable {I At : Type*}

private def succCtx (Γ : Struct (IntForm I At)) : Ctx (ClassForm I At) :=
  match ntransStruct Γ with | none => .hole | some t => .right t .hole
private theorem succCtx_fill (Γ : Struct (IntForm I At)) (t : BinTree (ClassForm I At)) :
    (succCtx Γ).fill t = Struct.mergeRight (ntransStruct Γ) t := by
  unfold succCtx; cases ntransStruct Γ <;> simp
private theorem antSeqCtx_fill (Θ : Ctx (IntForm I At)) (C X) :
    (Ctx.left (ntransCtx Θ) (.leaf C.trans)).fill (ntransTree X) =
      translatedSequent (some (Θ.fill X)) C := by simp [translatedSequent]
private theorem antSeqCtx_fillStruct_none (Θ : Ctx (IntForm I At)) (C : IntForm I At) :
    (Ctx.left (ntransCtx Θ) (.leaf C.trans)).fillStruct none =
      some (translatedSequent (Θ.fillStruct none) C) := by
  rw [Ctx.fillStruct_left, ← ntransStruct_none (I := I) (At := At), ntransCtx_fillStruct,
    ← Struct.some_mergeRight, translatedSequent_def]
private theorem designate_antSeqCtx_correct (Θ : Ctx (IntForm I At)) (C : IntForm I At) (T) :
    StructEquiv (.node (designateRight (.leaf C.trans) (ntransCtx Θ)) T)
      ((Ctx.left (ntransCtx Θ) (.leaf C.trans)).fill T) := by
  have h := designate_correct (.left (ntransCtx Θ) (.leaf C.trans)) T
  rwa [designate_left_eq, Struct.mergeRight_some] at h
private theorem designateRight_equiv_fillStruct_none {α : Type*} (acc : BinTree α) (c : Ctx α) :
    StructEquiv (designateRight acc c) (Struct.mergeLeft acc (c.fillStruct none)) := by
  induction c generalizing acc with
  | hole => simpa using StructEquiv.refl acc
  | right Δ c ih =>
    have h := ih (.node acc Δ); rw [designateRight_right, Ctx.fillStruct_right]
    cases hc : c.fillStruct none with
    | none => simpa [hc] using h
    | some R =>
      rw [Struct.merge_some_some, Struct.mergeLeft_some]; rw [hc, Struct.mergeLeft_some] at h
      exact h.trans (.assoc2 acc Δ R)
  | left c Ψ ih =>
    have h := ih (.node Ψ acc); rw [designateRight_left, Ctx.fillStruct_left]
    cases hc : c.fillStruct none with
    | none =>
      rw [Struct.merge_none_left, Struct.mergeLeft_some]; rw [hc, Struct.mergeLeft_none] at h
      exact h.trans (.exch acc Ψ)
    | some L =>
      rw [Struct.merge_some_some, Struct.mergeLeft_some]; rw [hc, Struct.mergeLeft_some] at h
      exact h.trans ((StructEquiv.assoc2 Ψ acc L).trans
        ((StructEquiv.exch (.node acc L) Ψ).trans (.assoc2 acc L Ψ)))
private theorem designateRight_antSeqCtx_equiv (Θ : Ctx (IntForm I At)) (C : IntForm I At) :
    StructEquiv (designateRight (.leaf C.trans) (ntransCtx Θ))
      (translatedSequent (Θ.fillStruct none) C) := by
  have h1 := designateRight_equiv_fillStruct_none (.leaf C.trans) (ntransCtx Θ)
  rw [← ntransStruct_none (I := I) (At := At), ntransCtx_fillStruct] at h1
  rw [translatedSequent_def]
  cases hs : ntransStruct (Θ.fillStruct none) with
  | none => rw [hs, Struct.mergeLeft_none] at h1; simpa [hs] using h1
  | some t => rw [hs, Struct.mergeLeft_some] at h1; simpa [hs] using h1.trans (.exch t _)
private theorem mergeRight_merge_some_right_equiv {α : Type*} (s : Struct α) (D T : BinTree α) :
    StructEquiv (Struct.mergeRight (Struct.merge s (some D)) T) (.node D (Struct.mergeLeft T s)) :=
  by
  cases s with
  | none => simpa using StructEquiv.refl (.node D T)
  | some u =>
    simpa using (StructEquiv.assoc2 u D T).trans ((StructEquiv.exch _ u).trans (.assoc2 D T u))
private theorem mergeRight_merge_some_left_equiv {α : Type*} (D : BinTree α) (s : Struct α) (T) :
    StructEquiv (Struct.mergeRight (Struct.merge (some D) s) T) (.node D (Struct.mergeRight s T)) :=
  by cases s with | none => simpa using StructEquiv.refl _ | some u => simpa using .assoc2 D u T
private theorem impRR_premise_equiv (Γ : Struct (IntForm I At)) (A B : IntForm I At) :
    StructEquiv (translatedSequent (some (Struct.mergeLeft (.leaf A) Γ)) B)
      ((succCtx Γ).fill (.node (.leaf A.ntrans) (.leaf B.trans))) := by
  rw [succCtx_fill, translatedSequent_some, ntransTree_mergeLeft, ntransTree_leaf]
  cases ntransStruct Γ with
  | none => simpa using StructEquiv.refl _
  | some t => simpa using StructEquiv.assoc2 t (.leaf A.ntrans) (.leaf B.trans)
private theorem impLR_premise_equiv (Γ : Struct (IntForm I At)) (A B : IntForm I At) :
    StructEquiv (translatedSequent (some (Struct.mergeRight Γ (.leaf A))) B)
      ((succCtx Γ).fill (.node (.leaf B.trans) (.leaf A.ntrans))) := by
  rw [succCtx_fill, translatedSequent_some, ntransTree_mergeRight, ntransTree_leaf]
  cases ntransStruct Γ with
  | none => simpa using StructEquiv.exch (.leaf B.trans) (.leaf A.ntrans)
  | some t =>
    simpa using (StructEquiv.assoc2 (.leaf A.ntrans) t (.leaf B.trans)).trans
      ((StructEquiv.exch _ (.leaf A.ntrans)).trans (.assoc2 t (.leaf B.trans) (.leaf A.ntrans)))
private theorem assoc_a1m_pre {α : Type*} (D D₁ D₂ D₃ : BinTree α) :
    StructEquiv (.node D (.node (.node D₃ D₂) D₁)) (.node (.node (.node D₁ D) D₃) D₂) :=
  (StructEquiv.assoc1 D (.node D₃ D₂) D₁).trans ((StructEquiv.exch D₁ _).trans
    ((StructEquiv.assoc1 D₁ D (.node D₃ D₂)).trans (.assoc1 (.node D₁ D) D₃ D₂)))
private theorem assoc_a1m_post {α : Type*} (D D₁ D₂ D₃ : BinTree α) :
    StructEquiv (.node (.node D₁ (.node D D₃)) D₂) (.node D (.node D₃ (.node D₂ D₁))) :=
  (StructEquiv.exch D₂ _).trans ((StructEquiv.assoc1 D₂ D₁ (.node D D₃)).trans
    ((StructEquiv.exch (.node D D₃) (.node D₂ D₁)).trans (.assoc2 D D₃ (.node D₂ D₁))))
private theorem assoc_a1r_pre {α : Type*} (D D₁ D₂ D₃ : BinTree α) :
    StructEquiv (.node D (.node D₃ (.node D₂ D₁))) (.node (.node (.node D₂ D₁) D) D₃) :=
  (StructEquiv.exch _ D).trans ((StructEquiv.assoc2 D₃ (.node D₂ D₁) D).trans (.exch _ D₃))
private theorem assoc_a1r_post {α : Type*} (D D₁ D₂ D₃ : BinTree α) :
    StructEquiv (.node (.node D₂ (.node D₁ D)) D₃) (.node D (.node (.node D₃ D₂) D₁)) :=
  (StructEquiv.exch D₃ _).trans ((StructEquiv.assoc1 D₃ D₂ (.node D₁ D)).trans
    ((StructEquiv.assoc1 (.node D₃ D₂) D₁ D).trans (.exch D _)))
private theorem ntrans_plugKeep_eq {K : ContractCtx (IntForm I At)}
    {Δ Γ' : BinTree (IntForm I At)} (C : IntForm I At) (hplug : K.plugKeep Δ = some Γ') :
    (ContractCtx.node (K.rev.map IntForm.ntrans) (.leaf C.trans)).plugKeep (ntransTree Δ) =
      some (translatedSequent (some Γ') C) := by
  simp only [ContractCtx.plugKeep_node, ContractCtx.plugKeep_leaf, translatedSequent_some,
    ntransTree_def, ContractCtx.plugKeep_map, ContractCtx.plugKeep_rev, hplug, Struct.rev_some,
    Struct.map_some, Struct.merge_some_some]
private theorem ntrans_plugBothTree_eq (K : ContractCtx (IntForm I At)) (Δ) (C : IntForm I At) :
    (ContractCtx.node (K.rev.map IntForm.ntrans) (.leaf C.trans)).plugBothTree (ntransTree Δ) =
      translatedSequent (some (K.plugBothTree Δ)) C := by
  simp only [ContractCtx.plugBothTree_node, ContractCtx.plugBothTree_leaf, translatedSequent_some,
    ntransTree_def, ContractCtx.plugBothTree_map, ContractCtx.plugBothTree_rev]

end SoundnessHelpers

section Soundness

variable {I At : Type*} [Preorder I] {sig : SDML I} {P : BinTree (ClassForm I At) → Prop}

private structure ClassicalSink (sig : SDML I) (P : BinTree (ClassForm I At) → Prop) : Prop where
  of_equiv : ∀ {X Y}, StructEquiv X Y → P X → P Y
  of_rule : ∀ {X}, CacLLRule sig P X → P X
private theorem sink_cutFree : ClassicalSink sig (CacLLCutFree (At := At) sig) :=
  ⟨fun hs h => h.of_structEquiv hs, fun hr => hr.toCutFree⟩
private theorem cacllRule_toCacLL {Γ : BinTree (ClassForm I At)}
    (hr : CacLLRule sig (CacLL sig) Γ) : CacLL sig Γ := by
  cases hr
  case oplus1 Θ F₁ F₂ h => exact .oplus1 Θ F₁ F₂ h
  case oplus2 Θ F₁ F₂ h => exact .oplus2 Θ F₁ F₂ h
  all_goals solve_by_elim [CacLL.init, CacLL.one, CacLL.top, CacLL.bot, CacLL.parr, CacLL.tensor,
    CacLL.amp, CacLL.prom, CacLL.der, CacLL.questA1, CacLL.questA2, CacLL.questE, CacLL.questW,
    CacLL.questC]
private theorem sink_cacll : ClassicalSink sig (CacLL (At := At) sig) :=
  ⟨fun hs h => h.of_structEquiv hs, cacllRule_toCacLL⟩
private theorem sink_designated (S : ClassicalSink sig P) (Θ : Ctx (IntForm I At))
    (C : IntForm I At) {X Y : BinTree (IntForm I At)}
    (step : ∀ D, P (.node D (ntransTree X)) → P (.node D (ntransTree Y)))
    (h : P (translatedSequent (some (Θ.fill X)) C)) : P (translatedSequent (some (Θ.fill Y)) C) :=
  by
  rw [← antSeqCtx_fill] at h ⊢
  exact S.of_equiv (designate_antSeqCtx_correct Θ C _)
    (step _ (S.of_equiv (designate_antSeqCtx_correct Θ C _).symm h))
private theorem sink_init (S : ClassicalSink sig P) (A : IntForm I At) :
    P (translatedSequent (some (.leaf A)) A) := by
  rw [translatedSequent_some, ntransTree_leaf, IntForm.ntrans_def]
  exact S.of_equiv (.exch _ _) (S.of_rule (.init A.trans))
private theorem sink_tensorL (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {A B C}
    (ih : P (translatedSequent (some (Θ.fill (.node (.leaf A) (.leaf B)))) C)) :
    P (translatedSequent (some (Θ.fill (.leaf (.tensor A B)))) C) := by
  rw [← antSeqCtx_fill, ntransTree_node, ntransTree_leaf, ntransTree_leaf] at ih
  rw [← antSeqCtx_fill, ntransTree_leaf, IntForm.ntrans_tensor]; exact S.of_rule (.parr _ _ _ ih)
private theorem sink_tensorR (S : ClassicalSink sig P) {Γ Δ A B}
    (ih₁ : P (translatedSequent Γ A)) (ih₂ : P (translatedSequent Δ B)) :
    P (translatedSequent (Struct.merge Γ Δ) (.tensor A B)) := by
  rw [translatedSequent_def, ntransStruct_merge, IntForm.trans_tensor]
  exact S.of_rule (.tensor (ntransStruct Δ) (ntransStruct Γ) A.trans B.trans ih₂ ih₁)
private theorem sink_impRL (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ A B C}
    (ih₁ : P (translatedSequent Δ A)) (ih₂ : P (translatedSequent (some (Θ.fill (.leaf B))) C)) :
    P (translatedSequent (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C) := by
  let D := designateRight (.leaf C.trans) (ntransCtx Θ)
  rw [← antSeqCtx_fill, ntransTree_leaf] at ih₂
  have hB : P (Struct.mergeRight (some D) (.leaf B.ntrans)) :=
    Struct.mergeRight_some D _ ▸ S.of_equiv (designate_antSeqCtx_correct Θ C _).symm ih₂
  have ht := S.of_equiv (mergeRight_merge_some_right_equiv (ntransStruct Δ) D _)
    (S.of_rule (.tensor (ntransStruct Δ) (some D) B.ntrans A.trans ih₁ hB))
  rw [← antSeqCtx_fill, ntransTree_mergeRight, ntransTree_leaf, IntForm.ntrans_impR]
  exact S.of_equiv (designate_antSeqCtx_correct Θ C _) ht
private theorem sink_impRR (S : ClassicalSink sig P) {Γ A B}
    (ih : P (translatedSequent (some (Struct.mergeLeft (.leaf A) Γ)) B)) :
    P (translatedSequent Γ (.impR A B)) := by
  rw [translatedSequent_def, IntForm.trans_impR, ← succCtx_fill]
  exact S.of_rule (.parr (succCtx Γ) A.ntrans B.trans (S.of_equiv (impRR_premise_equiv Γ A B) ih))
private theorem sink_impLL (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ A B C}
    (ih₁ : P (translatedSequent Δ A)) (ih₂ : P (translatedSequent (some (Θ.fill (.leaf B))) C)) :
    P (translatedSequent (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C) := by
  let D := designateRight (.leaf C.trans) (ntransCtx Θ)
  rw [← antSeqCtx_fill, ntransTree_leaf] at ih₂
  have hB : P (Struct.mergeRight (some D) (.leaf B.ntrans)) :=
    Struct.mergeRight_some D _ ▸ S.of_equiv (designate_antSeqCtx_correct Θ C _).symm ih₂
  have ht := S.of_equiv (mergeRight_merge_some_left_equiv D (ntransStruct Δ) _)
    (S.of_rule (.tensor (some D) (ntransStruct Δ) A.trans B.ntrans hB ih₁))
  rw [← antSeqCtx_fill, ntransTree_mergeLeft, ntransTree_leaf, IntForm.ntrans_impL]
  exact S.of_equiv (designate_antSeqCtx_correct Θ C _) ht
private theorem sink_impLR (S : ClassicalSink sig P) {Γ A B}
    (ih : P (translatedSequent (some (Struct.mergeRight Γ (.leaf A))) B)) :
    P (translatedSequent Γ (.impL B A)) := by
  rw [translatedSequent_def, IntForm.trans_impL, ← succCtx_fill]
  exact S.of_rule (.parr (succCtx Γ) B.trans A.ntrans (S.of_equiv (impLR_premise_equiv Γ A B) ih))
private theorem sink_oplusL (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {A B C}
    (ih₁ : P (translatedSequent (some (Θ.fill (.leaf A))) C))
    (ih₂ : P (translatedSequent (some (Θ.fill (.leaf B))) C)) :
    P (translatedSequent (some (Θ.fill (.leaf (.oplus A B)))) C) := by
  rw [← antSeqCtx_fill, ntransTree_leaf] at ih₁ ih₂
  rw [← antSeqCtx_fill, ntransTree_leaf, IntForm.ntrans_oplus]; exact S.of_rule (.amp _ _ _ ih₁ ih₂)
private theorem sink_oplusR1 (S : ClassicalSink sig P) {Γ A₁ A₂}
    (ih : P (translatedSequent Γ A₁)) : P (translatedSequent Γ (.oplus A₁ A₂)) := by
  rw [translatedSequent_def, IntForm.trans_oplus, ← succCtx_fill]
  exact S.of_rule (.oplus1 (succCtx Γ) A₁.trans A₂.trans (by rwa [succCtx_fill]))
private theorem sink_oplusR2 (S : ClassicalSink sig P) {Γ A₁ A₂}
    (ih : P (translatedSequent Γ A₂)) : P (translatedSequent Γ (.oplus A₁ A₂)) := by
  rw [translatedSequent_def, IntForm.trans_oplus, ← succCtx_fill]
  exact S.of_rule (.oplus2 (succCtx Γ) A₁.trans A₂.trans (by rwa [succCtx_fill]))
private theorem sink_ampL1 (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {A₁ A₂ C}
    (ih : P (translatedSequent (some (Θ.fill (.leaf A₁))) C)) :
    P (translatedSequent (some (Θ.fill (.leaf (.amp A₁ A₂)))) C) := by
  rw [← antSeqCtx_fill, ntransTree_leaf] at ih
  rw [← antSeqCtx_fill, ntransTree_leaf, IntForm.ntrans_amp]; exact S.of_rule (.oplus1 _ _ _ ih)
private theorem sink_ampL2 (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {A₁ A₂ C}
    (ih : P (translatedSequent (some (Θ.fill (.leaf A₂))) C)) :
    P (translatedSequent (some (Θ.fill (.leaf (.amp A₁ A₂)))) C) := by
  rw [← antSeqCtx_fill, ntransTree_leaf] at ih
  rw [← antSeqCtx_fill, ntransTree_leaf, IntForm.ntrans_amp]; exact S.of_rule (.oplus2 _ _ _ ih)
private theorem sink_ampR (S : ClassicalSink sig P) {Γ A B}
    (ih₁ : P (translatedSequent Γ A)) (ih₂ : P (translatedSequent Γ B)) :
    P (translatedSequent Γ (.amp A B)) := by
  rw [translatedSequent_def, IntForm.trans_amp, ← succCtx_fill]
  exact S.of_rule (.amp (succCtx Γ) A.trans B.trans (by rwa [succCtx_fill]) (by rwa [succCtx_fill]))
private theorem sink_oneL (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {C}
    (ih : P (translatedSequent (Θ.fillStruct none) C)) :
    P (translatedSequent (some (Θ.fill (.leaf .one))) C) := by
  rw [← antSeqCtx_fill, ntransTree_leaf, IntForm.ntrans_one]
  exact S.of_rule (.bot (antSeqCtx_fillStruct_none Θ C) ih)
private theorem sink_oneR (S : ClassicalSink sig P) : P (translatedSequent none .one) := by
  rw [translatedSequent_none, IntForm.trans_one]; exact S.of_rule .one
private theorem sink_topR (S : ClassicalSink sig P) (Γ : Struct (IntForm I At)) :
    P (translatedSequent Γ .top) := by
  rw [translatedSequent_def, IntForm.trans_top, ← succCtx_fill]; exact S.of_rule (.top (succCtx Γ))
private theorem sink_prom (S : ClassicalSink sig P) {Γ₀ Γ' i A}
    (hup : upsetIntStruct sig i Γ₀ = some Γ') (ih : P (translatedSequent Γ' A)) :
    P (translatedSequent Γ₀ (.bang i A)) := by
  have hup' : upsetClassicalStruct sig i (ntransStruct Γ₀) = some (ntransStruct Γ') := by
    rw [upsetClassicalStruct_ntransStruct, hup]; rfl
  rw [translatedSequent_def, IntForm.trans_bang]; exact S.of_rule (.prom hup' ih)
private theorem sink_der (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {i A C}
    (ih : P (translatedSequent (some (Θ.fill (.leaf A))) C)) :
    P (translatedSequent (some (Θ.fill (.leaf (.bang i A)))) C) := by
  rw [← antSeqCtx_fill, ntransTree_leaf] at ih
  rw [← antSeqCtx_fill, ntransTree_leaf, IntForm.ntrans_bang]; exact S.of_rule (.der _ i _ ih)
private theorem sink_bangW (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ C}
    (hax : AllBangAx sig .W Δ) (ih : P (translatedSequent (Θ.fillStruct none) C)) :
    P (translatedSequent (some (Θ.fill Δ)) C) := by
  rw [← antSeqCtx_fill]
  exact S.of_rule (.questW ((AllQuestAx_ntransTree_iff sig .W _).mpr hax)
    (antSeqCtx_fillStruct_none _ _) ih)
private theorem sink_bangC (S : ClassicalSink sig P) {K : ContractCtx (IntForm I At)} {Δ Γ' C}
    (hkeep : K.hasKeep = true) (hax : AllBangAx sig .C Δ) (hplug : K.plugKeep Δ = some Γ')
    (ih : P (translatedSequent (some (K.plugBothTree Δ)) C)) : P (translatedSequent (some Γ') C) :=
  S.of_rule (.questC (by simp [hkeep]) ((AllQuestAx_ntransTree_iff sig .C _).mpr hax)
    (ntrans_plugKeep_eq _ hplug) (ntrans_plugBothTree_eq _ _ _ ▸ ih))
private theorem sink_bangE1 (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ Ψ C}
    (hax : AllBangAx sig .E Δ) (ih : P (translatedSequent (some (Θ.fill (.node Ψ Δ))) C)) :
    P (translatedSequent (some (Θ.fill (.node Δ Ψ))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv (.assoc2 _ _ _) (S.of_rule (.questE
    ((AllQuestAx_ntransTree_iff sig .E Δ).mpr hax) (S.of_equiv
      ((StructEquiv.assoc1 _ _ _).trans ((StructEquiv.exch _ _).trans (.assoc1 _ _ _))) hD)))
private theorem sink_bangE2 (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ Ψ C}
    (hax : AllBangAx sig .E Δ) (ih : P (translatedSequent (some (Θ.fill (.node Δ Ψ))) C)) :
    P (translatedSequent (some (Θ.fill (.node Ψ Δ))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv ((StructEquiv.assoc2 _ _ _).trans ((StructEquiv.exch _ _).trans (.assoc2 _ _ _)))
    (S.of_rule (.questE ((AllQuestAx_ntransTree_iff sig .E Δ).mpr hax)
      (S.of_equiv (.assoc1 _ _ _) hD)))
private theorem sink_bangA1L (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C}
    (hax : AllBangAx sig .A1 Δ₁)
    (ih : P (translatedSequent (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C)) :
    P (translatedSequent (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv (.assoc2 _ _ _) (S.of_rule (.questA1
    ((AllQuestAx_ntransTree_iff sig .A1 Δ₁).mpr hax)
    (S.of_equiv ((StructEquiv.assoc1 _ _ _).trans (.assoc1 _ _ _)) hD)))
private theorem sink_bangA1M (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C}
    (hax : AllBangAx sig .A1 Δ₂)
    (ih : P (translatedSequent (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C)) :
    P (translatedSequent (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv (assoc_a1m_post D _ _ _) (S.of_rule (.questA1
    ((AllQuestAx_ntransTree_iff sig .A1 Δ₂).mpr hax) (S.of_equiv (assoc_a1m_pre D _ _ _) hD)))
private theorem sink_bangA1R (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C}
    (hax : AllBangAx sig .A1 Δ₃)
    (ih : P (translatedSequent (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C)) :
    P (translatedSequent (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv (assoc_a1r_post D _ _ _) (S.of_rule (.questA1
    ((AllQuestAx_ntransTree_iff sig .A1 Δ₃).mpr hax) (S.of_equiv (assoc_a1r_pre D _ _ _) hD)))
private theorem sink_bangA2L (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C}
    (hax : AllBangAx sig .A2 Δ₁)
    (ih : P (translatedSequent (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C)) :
    P (translatedSequent (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv ((StructEquiv.assoc2 _ _ _).trans (.assoc2 _ _ _)) (S.of_rule (.questA2
    ((AllQuestAx_ntransTree_iff sig .A2 Δ₁).mpr hax) (S.of_equiv (.assoc1 _ _ _) hD)))
private theorem sink_bangA2M (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C}
    (hax : AllBangAx sig .A2 Δ₂)
    (ih : P (translatedSequent (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C)) :
    P (translatedSequent (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv (assoc_a1m_pre D _ _ _).symm (S.of_rule (.questA2
    ((AllQuestAx_ntransTree_iff sig .A2 Δ₂).mpr hax) (S.of_equiv (assoc_a1m_post D _ _ _).symm hD)))
private theorem sink_bangA2R (S : ClassicalSink sig P) {Θ : Ctx (IntForm I At)} {Δ₁ Δ₂ Δ₃ C}
    (hax : AllBangAx sig .A2 Δ₃)
    (ih : P (translatedSequent (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C)) :
    P (translatedSequent (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C) := by
  refine sink_designated S Θ C (fun D hD => ?_) ih; simp only [ntransTree_node] at hD ⊢
  exact S.of_equiv (assoc_a1r_pre D _ _ _).symm (S.of_rule (.questA2
    ((AllQuestAx_ntransTree_iff sig .A2 Δ₃).mpr hax) (S.of_equiv (assoc_a1r_post D _ _ _).symm hD)))

/-- Cut-free soundness of the embedding of $\mathsf{acLL}^+_\Sigma$ into
$\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$. -/
theorem acllPlusCutFree_soundness {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLPlusCutFree sig Γ C) : CacLLCutFree sig (translatedSequent Γ C) := by
  have S := sink_cutFree (At := At) (sig := sig)
  induction h
  all_goals solve_by_elim [sink_init S, sink_tensorL S, sink_tensorR S, sink_impRL S,
    sink_impRR S, sink_impLL S, sink_impLR S, sink_oplusL S, sink_oplusR1 S, sink_oplusR2 S,
    sink_ampL1 S, sink_ampL2 S, sink_ampR S, sink_oneL S, sink_oneR S, sink_topR S, sink_prom S,
    sink_der S, sink_bangW S, sink_bangC S, sink_bangE1 S, sink_bangE2 S, sink_bangA1L S,
    sink_bangA1M S, sink_bangA1R S, sink_bangA2L S, sink_bangA2M S, sink_bangA2R S]

/-- Soundness of the embedding of full $\mathsf{acLL}^+_\Sigma$ (including `cut`) into
$\mathsf{CacLL}_\Sigma$. -/
theorem acllPlus_soundness {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLPlus sig Γ C) : CacLL sig (translatedSequent Γ C) := by
  have S := sink_cacll (At := At) (sig := sig)
  induction h
  case cut Θ Δ A C _ _ ih₁ ih₂ =>
    let D := designateRight (.leaf C.trans) (ntransCtx Θ)
    rw [← antSeqCtx_fill, ntransTree_leaf] at ih₂
    have hA : CacLL sig (Struct.mergeLeft (.leaf A.trans.neg) (some D)) := by
      rw [Struct.mergeLeft_some]
      have hd := ih₂.of_structEquiv (designate_antSeqCtx_correct Θ C (.leaf A.ntrans)).symm
      rw [IntForm.ntrans_def] at hd; exact .exch hd
    rw [translatedSequent_def] at ih₁
    cases Δ with
    | none =>
      rw [ntransStruct_none] at ih₁
      have hcut : CacLL sig D := .cut (Γ := none) (Δ := some D) (A := A.trans) (by simp) ih₁ hA
      exact hcut.of_structEquiv (designateRight_antSeqCtx_equiv Θ C)
    | some Δ₀ =>
      rw [ntransStruct_some] at ih₁
      have hcut : CacLL sig (.node (ntransTree Δ₀) D) :=
        .cut (Γ := some (ntransTree Δ₀)) (Δ := some D) (A := A.trans) (by simp) ih₁ hA
      rw [Ctx.fillStruct_some, ← antSeqCtx_fill]
      exact (CacLL.exch hcut).of_structEquiv (designate_antSeqCtx_correct Θ C (ntransTree Δ₀))
  all_goals solve_by_elim [sink_init S, sink_tensorL S, sink_tensorR S, sink_impRL S,
    sink_impRR S, sink_impLL S, sink_impLR S, sink_oplusL S, sink_oplusR1 S, sink_oplusR2 S,
    sink_ampL1 S, sink_ampL2 S, sink_ampR S, sink_oneL S, sink_oneR S, sink_topR S, sink_prom S,
    sink_der S, sink_bangW S, sink_bangC S, sink_bangE1 S, sink_bangE2 S, sink_bangA1L S,
    sink_bangA1M S, sink_bangA1R S, sink_bangA2L S, sink_bangA2M S, sink_bangA2R S]

/-- Cut-free soundness of the embedding of $\mathsf{acLL}_\Sigma$ into
$\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$. -/
theorem acllCutFree_soundness {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLLCutFree sig Γ C) : CacLLCutFree sig (translatedSequent Γ C) :=
  acllPlusCutFree_soundness h.toAcLLPlusCutFree

/-- Soundness of the embedding of $\mathsf{acLL}_\Sigma$ into $\mathsf{CacLL}_\Sigma$. -/
theorem acll_soundness {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : AcLL sig Γ C) : CacLL sig (translatedSequent Γ C) :=
  acllPlus_soundness h.toAcLLPlus

end Soundness

/-! ### Necessity of Top-Level Exchange and Associativity in Classical Derivations -/

section StructuralObservations

variable {I At : Type*}

/-- Propositional fragment of cut-free classical non-associative non-commutative linear logic with
atomic literal axioms and without top-level structural rules (`exch`, `assoc1`, `assoc2`). -/
inductive CNLNoStruct : BinTree (ClassForm I At) → Prop
  | initAtom (p : At) : CNLNoStruct (.node (.leaf (.atom p)) (.leaf (.coatom p)))
  | initCoatom (p : At) : CNLNoStruct (.node (.leaf (.coatom p)) (.leaf (.atom p)))
  | one : CNLNoStruct (.leaf .one)
  | top (Θ : Ctx (ClassForm I At)) : CNLNoStruct (Θ.fill (.leaf .top))
  | bot {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)} :
      Θ.fillStruct none = some Γ' → CNLNoStruct Γ' → CNLNoStruct (Θ.fill (.leaf .bot))
  | parr (Θ : Ctx (ClassForm I At)) (F G : ClassForm I At) :
      CNLNoStruct (Θ.fill (.node (.leaf F) (.leaf G))) → CNLNoStruct (Θ.fill (.leaf (.parr F G)))
  | tensor (Γ Δ : Struct (ClassForm I At)) (F G : ClassForm I At) :
      CNLNoStruct (Struct.mergeRight Γ (.leaf G)) → CNLNoStruct (Struct.mergeRight Δ (.leaf F)) →
      CNLNoStruct (Struct.mergeRight (Struct.merge Γ Δ) (.leaf (.tensor F G)))
  | oplus1 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CNLNoStruct (Θ.fill (.leaf F₁)) → CNLNoStruct (Θ.fill (.leaf (.oplus F₁ F₂)))
  | oplus2 (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CNLNoStruct (Θ.fill (.leaf F₂)) → CNLNoStruct (Θ.fill (.leaf (.oplus F₁ F₂)))
  | amp (Θ : Ctx (ClassForm I At)) (F₁ F₂ : ClassForm I At) :
      CNLNoStruct (Θ.fill (.leaf F₁)) → CNLNoStruct (Θ.fill (.leaf F₂)) →
      CNLNoStruct (Θ.fill (.leaf (.amp F₁ F₂)))

/-- Every `CNLNoStruct` derivation is a valid derivation in `CacLLCutFree` for any signature. -/
theorem CNLNoStruct.toCacLLCutFree [Preorder I] (sig : SDML I)
    {Γ : BinTree (ClassForm I At)} (h : CNLNoStruct Γ) : CacLLCutFree sig Γ := by
  induction h
  case initAtom p => rw [← ClassForm.neg_atom]; exact CacLLCutFree.init (sig := sig) (.atom p)
  case initCoatom p => rw [← ClassForm.neg_coatom]; exact CacLLCutFree.init (sig := sig) (.coatom p)
  case oplus1 Θ F₁ F₂ _ ih => exact .oplus1 Θ F₁ F₂ ih
  case oplus2 Θ F₁ F₂ _ ih => exact .oplus2 Θ F₁ F₂ ih
  all_goals solve_by_elim [CacLLCutFree.one, CacLLCutFree.top, CacLLCutFree.bot,
    CacLLCutFree.parr, CacLLCutFree.tensor, CacLLCutFree.amp]

/-- Explicit cut-free classical derivation of the translation of $A \to B \Rightarrow A \to B$,
namely $\Rightarrow (\widehat{B}^\perp \otimes \widehat{A}, \widehat{A}^\perp \parr \widehat{B})$,
using top-level exchange. -/
theorem cacllCutFree_translated_impR_id [Preorder I] (sig : SDML I) (A B : IntForm I At) :
    CacLLCutFree sig (translatedSequent (some (.leaf (.impR A B))) (.impR A B)) := by
  have hA : CacLLCutFree sig (Struct.mergeRight (some (.leaf A.ntrans)) (.leaf A.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) A.ntrans
  have hB : CacLLCutFree sig (Struct.mergeRight (some (.leaf B.trans)) (.leaf B.ntrans)) := by
    simpa using CacLLCutFree.init (sig := sig) B.trans
  have ht : CacLLCutFree sig
      (.node (.node (.leaf A.ntrans) (.leaf B.trans)) (.leaf (.tensor B.ntrans A.trans))) := by
    simpa using CacLLCutFree.tensor (some (.leaf A.ntrans)) (some (.leaf B.trans)) _ _ hA hB
  have hex : CacLLCutFree sig ((Ctx.right (.leaf (.tensor B.ntrans A.trans)) .hole).fill
      (.node (.leaf A.ntrans) (.leaf B.trans))) := by simpa using CacLLCutFree.exch ht
  simpa using CacLLCutFree.parr (.right (.leaf (.tensor B.ntrans A.trans)) .hole) _ _ hex

/-- Currying sequent $B \Rightarrow A \to (A \otimes B)$ in `AcLLCutFree`. -/
theorem acllCutFree_curry [Preorder I] (sig : SDML I) (A B : IntForm I At) :
    AcLLCutFree sig (some (.leaf B)) (.impR A (.tensor A B)) := by
  refine .impRR (some (.leaf B)) A (.tensor A B) ?_
  simpa using AcLLCutFree.tensorR (sig := sig) (some (.leaf A)) (some (.leaf B)) A B
    (.init A) (.init B)

/-- Explicit cut-free classical derivation of the translation of
$B \Rightarrow A \to (A \otimes B)$, namely
$\Rightarrow (\widehat{B}^\perp, \widehat{A}^\perp \parr (\widehat{A} \otimes \widehat{B}))$,
using top-level right associativity `(A2)`. -/
theorem cacllCutFree_translated_curry [Preorder I] (sig : SDML I) (A B : IntForm I At) :
    CacLLCutFree sig (translatedSequent (some (.leaf B)) (.impR A (.tensor A B))) := by
  have hB : CacLLCutFree sig (Struct.mergeRight (some (.leaf B.ntrans)) (.leaf B.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) B.ntrans
  have hA : CacLLCutFree sig (Struct.mergeRight (some (.leaf A.ntrans)) (.leaf A.trans)) := by
    simpa using CacLLCutFree.init (sig := sig) A.ntrans
  have ht : CacLLCutFree sig
      (.node (.node (.leaf B.ntrans) (.leaf A.ntrans)) (.leaf (.tensor A.trans B.trans))) := by
    simpa using CacLLCutFree.tensor (some (.leaf B.ntrans)) (some (.leaf A.ntrans)) _ _ hB hA
  have has : CacLLCutFree sig ((Ctx.right (.leaf B.ntrans) .hole).fill
      (.node (.leaf A.ntrans) (.leaf (.tensor A.trans B.trans)))) := by
    simpa using CacLLCutFree.assoc2 ht
  simpa using CacLLCutFree.parr (.right (.leaf B.ntrans) .hole) _ _ has

private def IsNegFreeLeaf : ClassForm I At → Prop
  | .top | .bot | .parr _ _ | .oplus _ _ | .amp _ _ => False
  | _ => True
private theorem mem_leaves_fill_leaf {α : Type*} (Θ : Ctx α) (x : α) :
    x ∈ (Θ.fill (.leaf x)).leaves := by induction Θ <;> simp [*]
private theorem fill_leaf_eq_node_leaves {α : Type*} {Θ : Ctx α} {x l r : α}
    (h : Θ.fill (.leaf x) = .node (.leaf l) (.leaf r)) (hne : x ≠ l) :
    Θ = .right (.leaf l) .hole ∧ x = r := by
  cases Θ with
  | hole => simp at h
  | left c t =>
    simp only [Ctx.fill_left, BinTree.node.injEq] at h
    have hm := mem_leaves_fill_leaf c x; rw [h.1] at hm
    simp only [BinTree.leaves_leaf, List.mem_singleton] at hm; exact absurd hm hne
  | right t c =>
    simp only [Ctx.fill_right, BinTree.node.injEq] at h
    rcases h with ⟨rfl, hc⟩
    cases c with | hole => exact ⟨rfl, by simpa using hc⟩ | _ => simp at hc
private theorem not_cnlNoStruct_right_node {L M R : BinTree (ClassForm I At)}
    (hno : ∀ x ∈ (BinTree.node L (.node M R)).leaves, IsNegFreeLeaf x) :
    ¬ CNLNoStruct (.node L (.node M R)) := by
  intro h; generalize hEq : BinTree.node L (.node M R) = Γ₀ at h
  cases h with
  | initAtom _ | initCoatom _ | one => simp at hEq
  | top Θ => exact hno .top (hEq.symm ▸ mem_leaves_fill_leaf Θ .top)
  | @bot Θ _ _ _ => exact hno .bot (hEq.symm ▸ mem_leaves_fill_leaf Θ .bot)
  | parr Θ F G _ => exact hno (.parr F G) (hEq.symm ▸ mem_leaves_fill_leaf Θ (.parr F G))
  | tensor Γ Δ _ _ _ _ => rcases hs : Struct.merge Γ Δ with _ | t <;> simp [hs] at hEq
  | oplus1 Θ F₁ F₂ _ | oplus2 Θ F₁ F₂ _ =>
    exact hno (.oplus F₁ F₂) (hEq.symm ▸ mem_leaves_fill_leaf Θ (.oplus F₁ F₂))
  | amp Θ F₁ F₂ _ _ => exact hno (.amp F₁ F₂) (hEq.symm ▸ mem_leaves_fill_leaf Θ (.amp F₁ F₂))
private theorem not_mem_leaf_parr {x l F G : ClassForm I At} (hl : IsNegFreeLeaf l)
    (hx : ¬ IsNegFreeLeaf x) (hparr : ∀ A B, x ≠ .parr A B)
    (hm : x ∈ (BinTree.node (.leaf l) (.leaf (.parr F G))).leaves) : False := by
  simp only [BinTree.leaves_node, BinTree.leaves_leaf, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hEq
  · exact hx hl
  · exact hparr F G hEq
private theorem cnlNoStruct_leaf_parr_inv {l F G : ClassForm I At}
    (h : CNLNoStruct (.node (.leaf l) (.leaf (.parr F G)))) (hl : IsNegFreeLeaf l) :
    CNLNoStruct (.node (.leaf l) (.node (.leaf F) (.leaf G))) := by
  generalize hEq : BinTree.node (.leaf l) (.leaf (.parr F G)) = Γ₀ at h
  cases h with
  | initAtom _ | initCoatom _ | one => simp at hEq
  | top Θ => exact (not_mem_leaf_parr hl id (by simp) (hEq.symm ▸ mem_leaves_fill_leaf Θ .top)).elim
  | @bot Θ _ _ _ =>
    exact (not_mem_leaf_parr hl id (by simp) (hEq.symm ▸ mem_leaves_fill_leaf Θ .bot)).elim
  | tensor Γ Δ _ _ _ _ => rcases hs : Struct.merge Γ Δ with _ | t <;> simp [hs] at hEq
  | oplus1 Θ F₁ F₂ _ | oplus2 Θ F₁ F₂ _ =>
    exact (not_mem_leaf_parr hl id (by simp)
      (hEq.symm ▸ mem_leaves_fill_leaf Θ (.oplus F₁ F₂))).elim
  | amp Θ F₁ F₂ _ _ =>
    exact (not_mem_leaf_parr hl id (by simp)
      (hEq.symm ▸ mem_leaves_fill_leaf Θ (.amp F₁ F₂))).elim
  | parr Θ F' G' hp =>
    obtain ⟨rfl, hparr⟩ := fill_leaf_eq_node_leaves hEq.symm (by rintro rfl; exact hl)
    injection hparr with hF hG; subst hF hG; simpa using hp
private theorem not_cnlNoStruct_leaf_parr {l F G : ClassForm I At}
    (hl : IsNegFreeLeaf l) (hF : IsNegFreeLeaf F) (hG : IsNegFreeLeaf G) :
    ¬ CNLNoStruct (.node (.leaf l) (.leaf (.parr F G))) := fun h =>
  not_cnlNoStruct_right_node (fun x hx => by
    simp only [BinTree.leaves_node, BinTree.leaves_leaf, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (cnlNoStruct_leaf_parr_inv h hl)

/-- Without top-level structural rules, the translation
$\Rightarrow (q^\perp \otimes p, p^\perp \parr q)$ of atomic $p \to q \Rightarrow p \to q$ is not
derivable in `CNLNoStruct`. -/
theorem not_cnlNoStruct_impR_id (p q : At) :
    ¬ CNLNoStruct (I := I)
        (translatedSequent (some (.leaf (.impR (.atom p) (.atom q))))
          (.impR (.atom p) (.atom q))) := by
  simpa using not_cnlNoStruct_leaf_parr (I := I)
    (l := .tensor (.coatom q) (.atom p)) (F := .coatom p) (G := .atom q) trivial trivial trivial

/-- Without top-level structural rules, the translation
$\Rightarrow (q^\perp, p^\perp \parr (p \otimes q))$ of atomic $q \Rightarrow p \to (p \otimes q)$
is not derivable in `CNLNoStruct`. -/
theorem not_cnlNoStruct_curry (p q : At) :
    ¬ CNLNoStruct (I := I)
        (translatedSequent (some (.leaf (.atom q)))
          (.impR (.atom p) (.tensor (.atom p) (.atom q)))) := by
  simpa using not_cnlNoStruct_leaf_parr (I := I)
    (l := .coatom q) (F := .coatom p) (G := .tensor (.atom p) (.atom q)) trivial trivial trivial

end StructuralObservations

end Papers.arxiv_2307_03059
