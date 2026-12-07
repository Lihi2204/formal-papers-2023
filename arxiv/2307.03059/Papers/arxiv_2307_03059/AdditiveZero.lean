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
# Incompleteness of the Classical Translation with Additive Zero

Extension of intuitionistic non-associative non-commutative subexponential linear logic
$\mathsf{acLL}^+_\Sigma$ with the additive zero constant $0$ and left rule $(0L)$, soundness of
the classical embedding into $\mathsf{CacLL}_\Sigma$, cut-free classical provability of the
Schellinx–Kanovich–Kuznetsov–Nigam–Scedrov counterexample sequent (and its subexponential-free
companion), three-element Heyting algebra soundness for the extended intuitionistic calculus with
`cut`, and incompleteness of the classical translation in the presence of $0$, from Eben
Blaisdell, Max I. Kanovich, Stepan L. Kuznetsov, Elaine Pimentel, and Andre Scedrov,
*"Explorations in Subexponential non-associative non-commutative Linear Logic (extended version)"*
(`arXiv:2307.03059v2`). Proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.IntFormZero`: intuitionistic formulas extended with the additive
  constant `zero` ($0$).
- `Papers.arxiv_2307_03059.AllBangAxZero`, `Papers.arxiv_2307_03059.upsetIntZero`,
  `Papers.arxiv_2307_03059.translatedSequentZero`: intuitionistic subexponential helpers and
  order-reversing negative/positive sequent translation into `ClassForm`.
- `Papers.arxiv_2307_03059.AcLLZeroCutFree`, `Papers.arxiv_2307_03059.AcLLZero`: cut-free and
  full extended intuitionistic sequent calculi ($\mathsf{acLL}^+_\Sigma + (0L)$).
- `Papers.arxiv_2307_03059.acllZeroCutFree_soundness`,
  `Papers.arxiv_2307_03059.acllZero_soundness`: soundness of `AcLLZeroCutFree` and `AcLLZero`
  into `CacLLCutFree` and `CacLL`.
- `Papers.arxiv_2307_03059.schellinxAntecedent`,
  `Papers.arxiv_2307_03059.schellinx_translation_provable`,
  `Papers.arxiv_2307_03059.cnlZeroAntecedent`,
  `Papers.arxiv_2307_03059.cnlZero_translation_provable`: cut-free classical derivations of the
  translated counterexample sequents.
- `Papers.arxiv_2307_03059.IntFormZero.evalH3`,
  `Papers.arxiv_2307_03059.AcLLZero.evalH3_sound`: three-element Heyting algebra valuation and
  soundness for `AcLLZero` (including `cut` and all subexponential structural rules).
- `Papers.arxiv_2307_03059.schellinx_not_provable_acllZero`,
  `Papers.arxiv_2307_03059.cnlZero_not_provable_acllZero`,
  `Papers.arxiv_2307_03059.acllZero_incomplete_schellinx`,
  `Papers.arxiv_2307_03059.acllZero_incomplete`: unprovability in `AcLLZero` and incompleteness
  of the classical translation in the presence of additive zero.

## Source correspondence

- Section 3 (`sec:emb`) & Section 3.2 (Extending $\mathsf{acLL}$ to $\mathsf{acLL}^+$):
  `IntFormZero.trans`, `translatedSequentZero`, `AcLLZeroCutFree`, `AcLLZero`,
  `acllZero_soundness`.
- Section 3.3 (Incompleteness with Additive Constants, rule $(0L)$ and counterexample sequent
  $!^a ((r \leftarrow (0 \to q)) \leftarrow p), (s \leftarrow p) \to 0 \Rightarrow r$):
  `IntFormZero`, `AcLLZeroCutFree.zeroL`, `schellinxAntecedent`,
  `schellinx_translation_provable`, `IntFormZero.evalH3`, `AcLLZero.evalH3_sound`,
  `schellinx_not_provable_acllZero`, `acllZero_incomplete_schellinx`, `acllZero_incomplete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Intuitionistic Formulas with Additive Zero and Classical Translation -/

/-- Formulas of intuitionistic non-associative non-commutative subexponential linear logic
extended with the additive zero constant `zero` ($0$). -/
inductive IntFormZero (I At : Type*) : Type _
  | atom (p : At) : IntFormZero I At
  | tensor (A B : IntFormZero I At) : IntFormZero I At
  | impR (A B : IntFormZero I At) : IntFormZero I At
  | impL (B A : IntFormZero I At) : IntFormZero I At
  | amp (A B : IntFormZero I At) : IntFormZero I At
  | oplus (A B : IntFormZero I At) : IntFormZero I At
  | zero : IntFormZero I At
  | bang (i : I) (A : IntFormZero I At) : IntFormZero I At
  | one : IntFormZero I At
  | top : IntFormZero I At
  deriving DecidableEq, Repr

namespace IntFormZero

variable {I At : Type*}

/-- Positive translation $\widehat{A}$ of an extended intuitionistic formula into `ClassForm`,
mapping `zero` to `ClassForm.zero`. -/
def trans : IntFormZero I At → ClassForm I At
  | .atom p => .atom p
  | .tensor A B => .tensor A.trans B.trans
  | .impR A B => .parr A.trans.neg B.trans
  | .impL B A => .parr B.trans A.trans.neg
  | .amp A B => .amp A.trans B.trans
  | .oplus A B => .oplus A.trans B.trans
  | .zero => .zero
  | .bang i A => .bang i A.trans
  | .one => .one
  | .top => .top

/-- Negative translation $\widehat{A}^\perp := (\widehat{A})^\perp$ of an extended intuitionistic
formula into `ClassForm`. Note that `(zero : IntFormZero I At).ntrans = .top`. -/
def ntrans (A : IntFormZero I At) : ClassForm I At :=
  A.trans.neg

@[simp] theorem trans_atom (p : At) : (atom p : IntFormZero I At).trans = .atom p := by rfl
@[simp] theorem trans_tensor (A B : IntFormZero I At) :
    (tensor A B).trans = .tensor A.trans B.trans := by rfl
@[simp] theorem trans_impR (A B : IntFormZero I At) :
    (impR A B).trans = .parr A.trans.neg B.trans := by rfl
@[simp] theorem trans_impL (B A : IntFormZero I At) :
    (impL B A).trans = .parr B.trans A.trans.neg := by rfl
@[simp] theorem trans_amp (A B : IntFormZero I At) :
    (amp A B).trans = .amp A.trans B.trans := by rfl
@[simp] theorem trans_oplus (A B : IntFormZero I At) :
    (oplus A B).trans = .oplus A.trans B.trans := by rfl
@[simp] theorem trans_zero : (zero : IntFormZero I At).trans = .zero := by rfl
@[simp] theorem trans_bang (i : I) (A : IntFormZero I At) :
    (bang i A).trans = .bang i A.trans := by rfl
@[simp] theorem trans_one : (one : IntFormZero I At).trans = .one := by rfl
@[simp] theorem trans_top : (top : IntFormZero I At).trans = .top := by rfl

@[simp] theorem ntrans_def (A : IntFormZero I At) : A.ntrans = A.trans.neg := by rfl
theorem ntrans_neg (A : IntFormZero I At) : A.ntrans.neg = A.trans := by simp
theorem ntrans_atom (p : At) : (atom p : IntFormZero I At).ntrans = .coatom p := by simp
theorem ntrans_tensor (A B : IntFormZero I At) :
    (tensor A B).ntrans = .parr B.ntrans A.ntrans := by simp
theorem ntrans_impR (A B : IntFormZero I At) :
    (impR A B).ntrans = .tensor B.ntrans A.trans := by simp
theorem ntrans_impL (B A : IntFormZero I At) :
    (impL B A).ntrans = .tensor A.trans B.ntrans := by simp
theorem ntrans_amp (A B : IntFormZero I At) :
    (amp A B).ntrans = .oplus A.ntrans B.ntrans := by simp
theorem ntrans_oplus (A B : IntFormZero I At) :
    (oplus A B).ntrans = .amp A.ntrans B.ntrans := by simp
theorem ntrans_zero : (zero : IntFormZero I At).ntrans = .top := by simp
theorem ntrans_bang (i : I) (A : IntFormZero I At) :
    (bang i A).ntrans = .quest i A.ntrans := by simp
theorem ntrans_one : (one : IntFormZero I At).ntrans = .bot := by simp
theorem ntrans_top : (top : IntFormZero I At).ntrans = .zero := by simp

end IntFormZero

/-! ### Intuitionistic Subexponential Helpers and Structure Translation -/

/-- Predicate `AllBangAxZero sig ax Δ` (`!^{ax} Δ`), asserting that every leaf of `Δ` has the
form `!^k A` with `ax ∈ sig.f k`. -/
def AllBangAxZero {I At : Type*} [Preorder I] (sig : SDML I) (ax : SubexpAxiom) :
    BinTree (IntFormZero I At) → Prop
  | .leaf (.bang k _) => ax ∈ sig.f k
  | .leaf _ => False
  | .node l r => AllBangAxZero sig ax l ∧ AllBangAxZero sig ax r

/-- Extension of `AllBangAxZero` to possibly empty structures `Struct (IntFormZero I At)`. -/
def AllBangAxZeroStruct {I At : Type*} [Preorder I] (sig : SDML I) (ax : SubexpAxiom) :
    Struct (IntFormZero I At) → Prop
  | none => True
  | some Δ => AllBangAxZero sig ax Δ

/-- Partial intuitionistic upset operation `Γ^{↑i}` on non-empty structures over `IntFormZero`:
keeps leaves `!^j A` with `i ≤ j`, erases leaves `!^k A` with `¬(i ≤ k)` and `W ∈ sig.f k` to
`none`, and returns `none` (undefined) otherwise. -/
noncomputable def upsetIntZero {I At : Type*} [Preorder I] (sig : SDML I) (i : I) :
    BinTree (IntFormZero I At) → Option (Struct (IntFormZero I At))
  | .leaf (.bang k A) => by
      classical
      exact if i ≤ k then some (some (.leaf (.bang k A)))
        else if SubexpAxiom.W ∈ sig.f k then some none else none
  | .leaf _ => none
  | .node l r => Option.map₂ Struct.merge (upsetIntZero sig i l) (upsetIntZero sig i r)

/-- Partial intuitionistic upset operation `Γ^{↑i}` extended to possibly empty structures
`Struct (IntFormZero I At)`, returning `some none` on `none`. -/
noncomputable def upsetIntZeroStruct {I At : Type*} [Preorder I] (sig : SDML I) (i : I) :
    Struct (IntFormZero I At) → Option (Struct (IntFormZero I At))
  | none => some none
  | some Γ => upsetIntZero sig i Γ

/-- Negative order-reversing translation $\widehat{\Gamma}^\perp$ of a non-empty intuitionistic
structure, satisfying $\widehat{(\Gamma, \Delta)}^\perp = (\widehat{\Delta}^\perp,
\widehat{\Gamma}^\perp)$. -/
def ntransZeroTree {I At : Type*} (Γ : BinTree (IntFormZero I At)) : BinTree (ClassForm I At) :=
  (Γ.map IntFormZero.ntrans).rev

/-- Negative order-reversing translation $\widehat{\Gamma}^\perp$ of a possibly empty
intuitionistic structure. -/
def ntransZeroStruct {I At : Type*} (Γ : Struct (IntFormZero I At)) : Struct (ClassForm I At) :=
  Struct.rev (Struct.map IntFormZero.ntrans Γ)

/-- Negative order-reversing translation of a single-hole intuitionistic context. -/
def ntransZeroCtx {I At : Type*} (Θ : Ctx (IntFormZero I At)) : Ctx (ClassForm I At) :=
  (Θ.map IntFormZero.ntrans).rev

/-- Negative order-reversing translation of a multi-hole intuitionistic contraction context. -/
def ntransZeroContractCtx {I At : Type*} (K : ContractCtx (IntFormZero I At)) :
    ContractCtx (ClassForm I At) :=
  (K.map IntFormZero.ntrans).rev

/-- Classical one-sided sequent $(\widehat{\Gamma}^\perp, \widehat{C})$ (or $\widehat{C}$ when
$\Gamma = \varnothing$) corresponding to the intuitionistic sequent $\Gamma \Rightarrow C$. -/
def translatedSequentZero {I At : Type*} (Γ : Struct (IntFormZero I At))
    (C : IntFormZero I At) : BinTree (ClassForm I At) :=
  Struct.mergeRight (ntransZeroStruct Γ) (.leaf C.trans)

section TranslationSyntaxAPI

variable {I At : Type*}

@[simp] theorem ntransZeroTree_leaf (A : IntFormZero I At) :
    ntransZeroTree (.leaf A) = .leaf A.ntrans := by simp [ntransZeroTree]
@[simp] theorem ntransZeroTree_node (l r : BinTree (IntFormZero I At)) :
    ntransZeroTree (.node l r) = .node (ntransZeroTree r) (ntransZeroTree l) := by
  simp [ntransZeroTree]
@[simp] theorem ntransZeroStruct_none :
    ntransZeroStruct (none : Struct (IntFormZero I At)) = none := by simp [ntransZeroStruct]
@[simp] theorem ntransZeroStruct_some (Γ : BinTree (IntFormZero I At)) :
    ntransZeroStruct (some Γ) = some (ntransZeroTree Γ) := by
  simp [ntransZeroStruct, ntransZeroTree]
@[simp] theorem ntransZeroStruct_merge (s₁ s₂ : Struct (IntFormZero I At)) :
    ntransZeroStruct (Struct.merge s₁ s₂) =
      Struct.merge (ntransZeroStruct s₂) (ntransZeroStruct s₁) := by
  cases s₁ <;> cases s₂ <;> simp [ntransZeroStruct]
@[simp] theorem ntransZeroCtx_hole :
    ntransZeroCtx (.hole : Ctx (IntFormZero I At)) = .hole := by simp [ntransZeroCtx]
@[simp] theorem ntransZeroCtx_left (c : Ctx (IntFormZero I At)) (r : BinTree (IntFormZero I At)) :
    ntransZeroCtx (.left c r) = .right (ntransZeroTree r) (ntransZeroCtx c) := by
  simp [ntransZeroCtx, ntransZeroTree]
@[simp] theorem ntransZeroCtx_right (l : BinTree (IntFormZero I At)) (c : Ctx (IntFormZero I At)) :
    ntransZeroCtx (.right l c) = .left (ntransZeroCtx c) (ntransZeroTree l) := by
  simp [ntransZeroCtx, ntransZeroTree]
@[simp] theorem ntransZeroCtx_fill (Θ : Ctx (IntFormZero I At)) (t : BinTree (IntFormZero I At)) :
    ntransZeroTree (Θ.fill t) = (ntransZeroCtx Θ).fill (ntransZeroTree t) := by
  simp [ntransZeroTree, ntransZeroCtx]
@[simp] theorem ntransZeroCtx_fillStruct (Θ : Ctx (IntFormZero I At))
    (s : Struct (IntFormZero I At)) :
    ntransZeroStruct (Θ.fillStruct s) = (ntransZeroCtx Θ).fillStruct (ntransZeroStruct s) := by
  simp [ntransZeroStruct, ntransZeroCtx]
@[simp] theorem ntransZeroContractCtx_hasKeep (K : ContractCtx (IntFormZero I At)) :
    (ntransZeroContractCtx K).hasKeep = K.hasKeep := by simp [ntransZeroContractCtx]
@[simp] theorem ntransZeroContractCtx_plugBothTree (K : ContractCtx (IntFormZero I At))
    (Δ : BinTree (IntFormZero I At)) :
    ntransZeroTree (K.plugBothTree Δ) =
      (ntransZeroContractCtx K).plugBothTree (ntransZeroTree Δ) := by
  simp [ntransZeroTree, ntransZeroContractCtx]
@[simp] theorem ntransZeroContractCtx_plugKeep (K : ContractCtx (IntFormZero I At))
    (Δ : BinTree (IntFormZero I At)) :
    ntransZeroStruct (K.plugKeep Δ) =
      (ntransZeroContractCtx K).plugKeep (ntransZeroTree Δ) := by
  simp [ntransZeroStruct, ntransZeroTree, ntransZeroContractCtx]
@[simp] theorem translatedSequentZero_none (C : IntFormZero I At) :
    translatedSequentZero none C = .leaf C.trans := by simp [translatedSequentZero]
@[simp] theorem translatedSequentZero_some (Γ : BinTree (IntFormZero I At))
    (C : IntFormZero I At) :
    translatedSequentZero (some Γ) C = .node (ntransZeroTree Γ) (.leaf C.trans) := by
  simp [translatedSequentZero]

end TranslationSyntaxAPI

section TranslationSubexpAPI

variable {I At : Type*} [Preorder I] {sig : SDML I}

@[simp] theorem AllBangAxZero_leaf_bang_iff (ax : SubexpAxiom) (k : I) (A : IntFormZero I At) :
    AllBangAxZero sig ax (.leaf (.bang k A)) ↔ ax ∈ sig.f k := by rfl
@[simp] theorem AllBangAxZero_node_iff (ax : SubexpAxiom) (l r : BinTree (IntFormZero I At)) :
    AllBangAxZero sig ax (.node l r) ↔ AllBangAxZero sig ax l ∧ AllBangAxZero sig ax r := by rfl
@[simp] theorem AllBangAxZeroStruct_none_iff (ax : SubexpAxiom) :
    AllBangAxZeroStruct (At := At) sig ax none ↔ True := by rfl
@[simp] theorem AllBangAxZeroStruct_some_iff (ax : SubexpAxiom) (Δ : BinTree (IntFormZero I At)) :
    AllBangAxZeroStruct sig ax (some Δ) ↔ AllBangAxZero sig ax Δ := by rfl
@[simp] theorem upsetIntZero_node (i : I) (l r : BinTree (IntFormZero I At)) :
    upsetIntZero sig i (.node l r) =
      Option.map₂ Struct.merge (upsetIntZero sig i l) (upsetIntZero sig i r) := by rfl
@[simp] theorem upsetIntZeroStruct_none (i : I) :
    upsetIntZeroStruct (At := At) sig i none = some none := by rfl
@[simp] theorem upsetIntZeroStruct_some (i : I) (Γ : BinTree (IntFormZero I At)) :
    upsetIntZeroStruct sig i (some Γ) = upsetIntZero sig i Γ := by rfl

private theorem upsetClassical_leaf_eq_none_of_not_quest {i : I} {G : ClassForm I At}
    (h : ∀ k F, G ≠ .quest k F) :
    upsetClassical sig i (.leaf G) = none := by
  cases hu : upsetClassical sig i (.leaf G) with
  | none => rfl
  | some s =>
    obtain ⟨k, F, hEq, _⟩ := (upsetClassical_leaf_eq_some_iff G s).mp hu
    exact False.elim (h k F hEq)

theorem allBangAxZero_iff_allQuestAx (ax : SubexpAxiom)
    (Δ : BinTree (IntFormZero I At)) :
    AllBangAxZero sig ax Δ ↔ AllQuestAx sig ax (ntransZeroTree Δ) := by
  induction Δ with
  | leaf A => cases A <;> simp [AllBangAxZero, AllQuestAx.leaf_iff]
  | node l r ihl ihr => simp [ihl, ihr, and_comm]

theorem upsetClassical_ntransZeroTree (i : I) (Γ : BinTree (IntFormZero I At)) :
    upsetClassical sig i (ntransZeroTree Γ) =
      (upsetIntZero sig i Γ).map ntransZeroStruct := by
  induction Γ with
  | leaf A =>
    classical
    cases A with
    | bang k B =>
      by_cases hik : i ≤ k
      · simp [upsetIntZero, hik, upsetClassical_leaf_quest_of_le]
      · by_cases hW : SubexpAxiom.W ∈ sig.f k
        · simp [upsetIntZero, hik, hW, upsetClassical_leaf_quest_of_not_le_of_mem]
        · simp [upsetIntZero, hik, hW, upsetClassical_leaf_quest_of_not_le_of_not_mem]
    | _ =>
      simp only [ntransZeroTree_leaf, upsetIntZero, Option.map_none]
      exact upsetClassical_leaf_eq_none_of_not_quest (by intro k F; simp)
  | node l r ihl ihr =>
    simp only [ntransZeroTree_node, upsetClassical_node, upsetIntZero_node, ihr, ihl]
    cases upsetIntZero sig i l <;> cases upsetIntZero sig i r <;> simp [Option.map₂]

theorem upsetClassicalStruct_ntransZeroStruct (i : I) (Γ : Struct (IntFormZero I At)) :
    upsetClassicalStruct sig i (ntransZeroStruct Γ) =
      (upsetIntZeroStruct sig i Γ).map ntransZeroStruct := by
  cases Γ with
  | none => simp
  | some t => simpa using upsetClassical_ntransZeroTree (sig := sig) i t

end TranslationSubexpAPI

/-! ### Extended Intuitionistic Sequent Systems $\mathsf{acLL}^+_\Sigma + (0L)$ -/

/-- Cut-free intuitionistic structured sequent calculus $\mathsf{acLL}^+_\Sigma$ extended with
the additive zero rule `zeroL` ($\Theta\{0\} \Rightarrow C$). Includes all six subexponential
associativity rules (`bangA1L`, `bangA1M`, `bangA1R`, `bangA2L`, `bangA2M`, `bangA2R`). -/
inductive AcLLZeroCutFree {I At : Type*} [Preorder I] (sig : SDML I) :
    Struct (IntFormZero I At) → IntFormZero I At → Prop
  | init (A : IntFormZero I At) : AcLLZeroCutFree sig (some (.leaf A)) A
  | tensorL (Θ : Ctx (IntFormZero I At)) (A B C : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Θ.fill (.node (.leaf A) (.leaf B)))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf (.tensor A B)))) C
  | tensorR (Γ Δ : Struct (IntFormZero I At)) (A B : IntFormZero I At) :
      AcLLZeroCutFree sig Γ A → AcLLZeroCutFree sig Δ B →
      AcLLZeroCutFree sig (Struct.merge Γ Δ) (.tensor A B)
  | impRL (Θ : Ctx (IntFormZero I At)) (Δ : Struct (IntFormZero I At))
      (A B C : IntFormZero I At) :
      AcLLZeroCutFree sig Δ A → AcLLZeroCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLZeroCutFree sig (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C
  | impRR (Γ : Struct (IntFormZero I At)) (A B : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Struct.mergeLeft (.leaf A) Γ)) B →
      AcLLZeroCutFree sig Γ (.impR A B)
  | impLL (Θ : Ctx (IntFormZero I At)) (Δ : Struct (IntFormZero I At))
      (B A C : IntFormZero I At) :
      AcLLZeroCutFree sig Δ A → AcLLZeroCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLZeroCutFree sig (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C
  | impLR (Γ : Struct (IntFormZero I At)) (B A : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Struct.mergeRight Γ (.leaf A))) B →
      AcLLZeroCutFree sig Γ (.impL B A)
  | oplusL (Θ : Ctx (IntFormZero I At)) (A B C : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Θ.fill (.leaf A))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf B))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf (.oplus A B)))) C
  | oplusR1 (Γ : Struct (IntFormZero I At)) (A₁ A₂ : IntFormZero I At) :
      AcLLZeroCutFree sig Γ A₁ → AcLLZeroCutFree sig Γ (.oplus A₁ A₂)
  | oplusR2 (Γ : Struct (IntFormZero I At)) (A₁ A₂ : IntFormZero I At) :
      AcLLZeroCutFree sig Γ A₂ → AcLLZeroCutFree sig Γ (.oplus A₁ A₂)
  | ampL1 (Θ : Ctx (IntFormZero I At)) (A₁ A₂ C : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Θ.fill (.leaf A₁))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampL2 (Θ : Ctx (IntFormZero I At)) (A₁ A₂ C : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Θ.fill (.leaf A₂))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampR (Γ : Struct (IntFormZero I At)) (A B : IntFormZero I At) :
      AcLLZeroCutFree sig Γ A → AcLLZeroCutFree sig Γ B → AcLLZeroCutFree sig Γ (.amp A B)
  | zeroL (Θ : Ctx (IntFormZero I At)) (C : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Θ.fill (.leaf .zero))) C
  | oneL (Θ : Ctx (IntFormZero I At)) (C : IntFormZero I At) :
      AcLLZeroCutFree sig (Θ.fillStruct none) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf .one))) C
  | oneR : AcLLZeroCutFree sig none .one
  | topR (Γ : Struct (IntFormZero I At)) : AcLLZeroCutFree sig Γ .top
  | prom {Γ Γ' : Struct (IntFormZero I At)} {i : I} {A : IntFormZero I At} :
      upsetIntZeroStruct sig i Γ = some Γ' → AcLLZeroCutFree sig Γ' A →
      AcLLZeroCutFree sig Γ (.bang i A)
  | der (Θ : Ctx (IntFormZero I At)) (i : I) (A C : IntFormZero I At) :
      AcLLZeroCutFree sig (some (Θ.fill (.leaf A))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.leaf (.bang i A)))) C
  | bangW (Θ : Ctx (IntFormZero I At)) {Δ : BinTree (IntFormZero I At)} (C : IntFormZero I At) :
      AllBangAxZero sig .W Δ → AcLLZeroCutFree sig (Θ.fillStruct none) C →
      AcLLZeroCutFree sig (some (Θ.fill Δ)) C
  | bangC {K : ContractCtx (IntFormZero I At)} {Δ Γ' : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      K.hasKeep = true → AllBangAxZero sig .C Δ → K.plugKeep Δ = some Γ' →
      AcLLZeroCutFree sig (some (K.plugBothTree Δ)) C → AcLLZeroCutFree sig (some Γ') C
  | bangE1 (Θ : Ctx (IntFormZero I At)) {Δ Ψ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .E Δ → AcLLZeroCutFree sig (some (Θ.fill (.node Ψ Δ))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node Δ Ψ))) C
  | bangE2 (Θ : Ctx (IntFormZero I At)) {Δ Ψ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .E Δ → AcLLZeroCutFree sig (some (Θ.fill (.node Δ Ψ))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node Ψ Δ))) C
  | bangA1L (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A1 Δ₁ → AcLLZeroCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA1M (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A1 Δ₂ → AcLLZeroCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA1R (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A1 Δ₃ → AcLLZeroCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2L (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A2 Δ₁ → AcLLZeroCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA2M (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A2 Δ₂ → AcLLZeroCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2R (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A2 Δ₃ → AcLLZeroCutFree sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLZeroCutFree sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C

/-- Full intuitionistic structured sequent calculus $\mathsf{acLL}^+_\Sigma$ extended with
`zeroL` and `cut`. -/
inductive AcLLZero {I At : Type*} [Preorder I] (sig : SDML I) :
    Struct (IntFormZero I At) → IntFormZero I At → Prop
  | init (A : IntFormZero I At) : AcLLZero sig (some (.leaf A)) A
  | tensorL (Θ : Ctx (IntFormZero I At)) (A B C : IntFormZero I At) :
      AcLLZero sig (some (Θ.fill (.node (.leaf A) (.leaf B)))) C →
      AcLLZero sig (some (Θ.fill (.leaf (.tensor A B)))) C
  | tensorR (Γ Δ : Struct (IntFormZero I At)) (A B : IntFormZero I At) :
      AcLLZero sig Γ A → AcLLZero sig Δ B → AcLLZero sig (Struct.merge Γ Δ) (.tensor A B)
  | impRL (Θ : Ctx (IntFormZero I At)) (Δ : Struct (IntFormZero I At))
      (A B C : IntFormZero I At) :
      AcLLZero sig Δ A → AcLLZero sig (some (Θ.fill (.leaf B))) C →
      AcLLZero sig (some (Θ.fill (Struct.mergeRight Δ (.leaf (.impR A B))))) C
  | impRR (Γ : Struct (IntFormZero I At)) (A B : IntFormZero I At) :
      AcLLZero sig (some (Struct.mergeLeft (.leaf A) Γ)) B → AcLLZero sig Γ (.impR A B)
  | impLL (Θ : Ctx (IntFormZero I At)) (Δ : Struct (IntFormZero I At))
      (B A C : IntFormZero I At) :
      AcLLZero sig Δ A → AcLLZero sig (some (Θ.fill (.leaf B))) C →
      AcLLZero sig (some (Θ.fill (Struct.mergeLeft (.leaf (.impL B A)) Δ))) C
  | impLR (Γ : Struct (IntFormZero I At)) (B A : IntFormZero I At) :
      AcLLZero sig (some (Struct.mergeRight Γ (.leaf A))) B → AcLLZero sig Γ (.impL B A)
  | oplusL (Θ : Ctx (IntFormZero I At)) (A B C : IntFormZero I At) :
      AcLLZero sig (some (Θ.fill (.leaf A))) C → AcLLZero sig (some (Θ.fill (.leaf B))) C →
      AcLLZero sig (some (Θ.fill (.leaf (.oplus A B)))) C
  | oplusR1 (Γ : Struct (IntFormZero I At)) (A₁ A₂ : IntFormZero I At) :
      AcLLZero sig Γ A₁ → AcLLZero sig Γ (.oplus A₁ A₂)
  | oplusR2 (Γ : Struct (IntFormZero I At)) (A₁ A₂ : IntFormZero I At) :
      AcLLZero sig Γ A₂ → AcLLZero sig Γ (.oplus A₁ A₂)
  | ampL1 (Θ : Ctx (IntFormZero I At)) (A₁ A₂ C : IntFormZero I At) :
      AcLLZero sig (some (Θ.fill (.leaf A₁))) C →
      AcLLZero sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampL2 (Θ : Ctx (IntFormZero I At)) (A₁ A₂ C : IntFormZero I At) :
      AcLLZero sig (some (Θ.fill (.leaf A₂))) C →
      AcLLZero sig (some (Θ.fill (.leaf (.amp A₁ A₂)))) C
  | ampR (Γ : Struct (IntFormZero I At)) (A B : IntFormZero I At) :
      AcLLZero sig Γ A → AcLLZero sig Γ B → AcLLZero sig Γ (.amp A B)
  | zeroL (Θ : Ctx (IntFormZero I At)) (C : IntFormZero I At) :
      AcLLZero sig (some (Θ.fill (.leaf .zero))) C
  | oneL (Θ : Ctx (IntFormZero I At)) (C : IntFormZero I At) :
      AcLLZero sig (Θ.fillStruct none) C → AcLLZero sig (some (Θ.fill (.leaf .one))) C
  | oneR : AcLLZero sig none .one
  | topR (Γ : Struct (IntFormZero I At)) : AcLLZero sig Γ .top
  | cut (Θ : Ctx (IntFormZero I At)) (Δ : Struct (IntFormZero I At)) (A C : IntFormZero I At) :
      AcLLZero sig Δ A → AcLLZero sig (some (Θ.fill (.leaf A))) C →
      AcLLZero sig (Θ.fillStruct Δ) C
  | prom {Γ Γ' : Struct (IntFormZero I At)} {i : I} {A : IntFormZero I At} :
      upsetIntZeroStruct sig i Γ = some Γ' → AcLLZero sig Γ' A → AcLLZero sig Γ (.bang i A)
  | der (Θ : Ctx (IntFormZero I At)) (i : I) (A C : IntFormZero I At) :
      AcLLZero sig (some (Θ.fill (.leaf A))) C →
      AcLLZero sig (some (Θ.fill (.leaf (.bang i A)))) C
  | bangW (Θ : Ctx (IntFormZero I At)) {Δ : BinTree (IntFormZero I At)} (C : IntFormZero I At) :
      AllBangAxZero sig .W Δ → AcLLZero sig (Θ.fillStruct none) C →
      AcLLZero sig (some (Θ.fill Δ)) C
  | bangC {K : ContractCtx (IntFormZero I At)} {Δ Γ' : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      K.hasKeep = true → AllBangAxZero sig .C Δ → K.plugKeep Δ = some Γ' →
      AcLLZero sig (some (K.plugBothTree Δ)) C → AcLLZero sig (some Γ') C
  | bangE1 (Θ : Ctx (IntFormZero I At)) {Δ Ψ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .E Δ → AcLLZero sig (some (Θ.fill (.node Ψ Δ))) C →
      AcLLZero sig (some (Θ.fill (.node Δ Ψ))) C
  | bangE2 (Θ : Ctx (IntFormZero I At)) {Δ Ψ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .E Δ → AcLLZero sig (some (Θ.fill (.node Δ Ψ))) C →
      AcLLZero sig (some (Θ.fill (.node Ψ Δ))) C
  | bangA1L (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A1 Δ₁ → AcLLZero sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLZero sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA1M (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A1 Δ₂ → AcLLZero sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLZero sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA1R (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A1 Δ₃ → AcLLZero sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLZero sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2L (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A2 Δ₁ → AcLLZero sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLZero sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C
  | bangA2M (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A2 Δ₂ → AcLLZero sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C →
      AcLLZero sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C
  | bangA2R (Θ : Ctx (IntFormZero I At)) {Δ₁ Δ₂ Δ₃ : BinTree (IntFormZero I At)}
      (C : IntFormZero I At) :
      AllBangAxZero sig .A2 Δ₃ → AcLLZero sig (some (Θ.fill (.node Δ₁ (.node Δ₂ Δ₃)))) C →
      AcLLZero sig (some (Θ.fill (.node (.node Δ₁ Δ₂) Δ₃))) C

section AcLLZeroSoundness

variable {I At : Type*} [Preorder I] {sig : SDML I}

/-- Every cut-free derivation in `AcLLZeroCutFree` embeds into `AcLLZero`. -/
theorem AcLLZeroCutFree.toAcLLZero {Γ : Struct (IntFormZero I At)} {C : IntFormZero I At}
    (h : AcLLZeroCutFree sig Γ C) : AcLLZero sig Γ C := by
  induction h with
  | init A => exact .init A
  | tensorL Θ A B C _ ih => exact .tensorL Θ A B C ih
  | tensorR Γ Δ A B _ _ ih₁ ih₂ => exact .tensorR Γ Δ A B ih₁ ih₂
  | impRL Θ Δ A B C _ _ ih₁ ih₂ => exact .impRL Θ Δ A B C ih₁ ih₂
  | impRR Γ A B _ ih => exact .impRR Γ A B ih
  | impLL Θ Δ B A C _ _ ih₁ ih₂ => exact .impLL Θ Δ B A C ih₁ ih₂
  | impLR Γ B A _ ih => exact .impLR Γ B A ih
  | oplusL Θ A B C _ _ ih₁ ih₂ => exact .oplusL Θ A B C ih₁ ih₂
  | oplusR1 Γ A₁ A₂ _ ih => exact .oplusR1 Γ A₁ A₂ ih
  | oplusR2 Γ A₁ A₂ _ ih => exact .oplusR2 Γ A₁ A₂ ih
  | ampL1 Θ A₁ A₂ C _ ih => exact .ampL1 Θ A₁ A₂ C ih
  | ampL2 Θ A₁ A₂ C _ ih => exact .ampL2 Θ A₁ A₂ C ih
  | ampR Γ A B _ _ ih₁ ih₂ => exact .ampR Γ A B ih₁ ih₂
  | zeroL Θ C => exact .zeroL Θ C
  | oneL Θ C _ ih => exact .oneL Θ C ih
  | oneR => exact .oneR
  | topR Γ => exact .topR Γ
  | prom hup _ ih => exact .prom hup ih
  | der Θ i A C _ ih => exact .der Θ i A C ih
  | bangW Θ C hax _ ih => exact .bangW Θ C hax ih
  | bangC C hkeep hax hplug _ ih => exact .bangC C hkeep hax hplug ih
  | bangE1 Θ C hax _ ih => exact .bangE1 Θ C hax ih
  | bangE2 Θ C hax _ ih => exact .bangE2 Θ C hax ih
  | bangA1L Θ C hax _ ih => exact .bangA1L Θ C hax ih
  | bangA1M Θ C hax _ ih => exact .bangA1M Θ C hax ih
  | bangA1R Θ C hax _ ih => exact .bangA1R Θ C hax ih
  | bangA2L Θ C hax _ ih => exact .bangA2L Θ C hax ih
  | bangA2M Θ C hax _ ih => exact .bangA2M Θ C hax ih
  | bangA2R Θ C hax _ ih => exact .bangA2R Θ C hax ih

private def seqCtx {α : Type*} : Struct α → Ctx α
  | none => .hole
  | some t => .right t .hole

private theorem seqCtx_fill {α : Type*} (s : Struct α) (u : BinTree α) :
    (seqCtx s).fill u = Struct.mergeRight s u := by cases s <;> simp [seqCtx]

private theorem lift_left_ctx_cutFree (c : Ctx (ClassForm I At))
    (Z X Y : BinTree (ClassForm I At))
    (step : ∀ D, CacLLCutFree sig (.node D X) → CacLLCutFree sig (.node D Y))
    (h : CacLLCutFree sig ((Ctx.left c Z).fill X)) :
    CacLLCutFree sig ((Ctx.left c Z).fill Y) := by
  have hd₁ := designate_correct (.left c Z) X; have hd₂ := designate_correct (.left c Z) Y
  rw [designate_left_eq, Struct.mergeRight_some] at hd₁ hd₂
  exact (step _ (h.of_structEquiv hd₁.symm)).of_structEquiv hd₂

private theorem lift_left_ctx_cacll (c : Ctx (ClassForm I At))
    (Z X Y : BinTree (ClassForm I At))
    (step : ∀ D, CacLL sig (.node D X) → CacLL sig (.node D Y))
    (h : CacLL sig ((Ctx.left c Z).fill X)) :
    CacLL sig ((Ctx.left c Z).fill Y) := by
  have hd₁ := designate_correct (.left c Z) X; have hd₂ := designate_correct (.left c Z) Y
  rw [designate_left_eq, Struct.mergeRight_some] at hd₁ hd₂
  exact (step _ (h.of_structEquiv hd₁.symm)).of_structEquiv hd₂

private theorem structEquiv_designateRight_none {α : Type*} (Y : BinTree α) (c : Ctx α) :
    StructEquiv (designateRight Y c) (Struct.mergeRight (c.fillStruct none) Y) := by
  induction c generalizing Y with
  | hole => simpa using StructEquiv.refl Y
  | right X c ih =>
    have h1 := ih (.node Y X); rw [designateRight_right]
    cases hc : c.fillStruct none with
    | none =>
      rw [hc, Struct.mergeRight_none] at h1
      simp only [Ctx.fillStruct_right, hc, Struct.merge_none_right, Struct.mergeRight_some]
      exact h1.trans (.exch X Y)
    | some Z =>
      rw [hc, Struct.mergeRight_some] at h1
      simp only [Ctx.fillStruct_right, hc, Struct.merge_some_some, Struct.mergeRight_some]
      exact h1.trans ((StructEquiv.exch (.node Y X) Z).trans
        ((StructEquiv.assoc2 Y X Z).trans (.exch (.node X Z) Y)))
  | left c X ih =>
    have h1 := ih (.node X Y); rw [designateRight_left]
    cases hc : c.fillStruct none with
    | none =>
      rw [hc, Struct.mergeRight_none] at h1
      simp only [Ctx.fillStruct_left, hc, Struct.merge_none_left, Struct.mergeRight_some]
      exact h1
    | some Z =>
      rw [hc, Struct.mergeRight_some] at h1
      simp only [Ctx.fillStruct_left, hc, Struct.merge_some_some, Struct.mergeRight_some]
      exact h1.trans (.assoc1 Z X Y)

private theorem structEquiv_designateRight_fillStruct {α : Type*} (c : Ctx α) (Y : BinTree α)
    (s : Struct α) :
    StructEquiv (Struct.mergeRight s (designateRight Y c))
      (Struct.mergeRight (c.fillStruct s) Y) := by
  cases s with
  | none => simpa using structEquiv_designateRight_none Y c
  | some u =>
    simp only [Struct.mergeRight_some, Ctx.fillStruct_some]
    have hdes := designate_correct (.left c Y) u
    rw [designate_left_eq, Struct.mergeRight_some, Ctx.fill_left] at hdes
    exact (StructEquiv.exch (designateRight Y c) u).trans hdes

private theorem structEquiv_a1m_pre {α : Type*} (D X₁ Q₂ X₃ : BinTree α) :
    StructEquiv (.node D (.node (.node X₃ Q₂) X₁)) (.node (.node (.node X₁ D) X₃) Q₂) :=
  (StructEquiv.exch (.node (.node X₃ Q₂) X₁) D).trans
    ((StructEquiv.assoc2 (.node X₃ Q₂) X₁ D).trans
      ((StructEquiv.exch (.node X₁ D) (.node X₃ Q₂)).trans (.assoc1 (.node X₁ D) X₃ Q₂)))

private theorem structEquiv_a1m_post {α : Type*} (D X₁ Q₂ X₃ : BinTree α) :
    StructEquiv (.node (.node X₁ (.node D X₃)) Q₂) (.node D (.node X₃ (.node Q₂ X₁))) :=
  (StructEquiv.exch Q₂ (.node X₁ (.node D X₃))).trans
    ((StructEquiv.assoc1 Q₂ X₁ (.node D X₃)).trans
      ((StructEquiv.exch (.node D X₃) (.node Q₂ X₁)).trans (.assoc2 D X₃ (.node Q₂ X₁))))

private theorem structEquiv_a1r_pre {α : Type*} (D X₁ X₂ Q₃ : BinTree α) :
    StructEquiv (.node D (.node Q₃ (.node X₂ X₁))) (.node (.node (.node X₂ X₁) D) Q₃) :=
  (StructEquiv.assoc1 D Q₃ (.node X₂ X₁)).trans
    ((StructEquiv.exch (.node X₂ X₁) (.node D Q₃)).trans (.assoc1 (.node X₂ X₁) D Q₃))

private theorem structEquiv_a1r_post {α : Type*} (D X₁ X₂ Q₃ : BinTree α) :
    StructEquiv (.node (.node X₂ (.node X₁ D)) Q₃) (.node D (.node (.node Q₃ X₂) X₁)) :=
  (StructEquiv.exch Q₃ (.node X₂ (.node X₁ D))).trans
    ((StructEquiv.assoc1 Q₃ X₂ (.node X₁ D)).trans
      ((StructEquiv.assoc1 (.node Q₃ X₂) X₁ D).trans (.exch D (.node (.node Q₃ X₂) X₁))))

omit [Preorder I] in
private theorem left_fillStruct_none (Θ : Ctx (IntFormZero I At)) (C : IntFormZero I At) :
    (Ctx.left (ntransZeroCtx Θ) (.leaf C.trans)).fillStruct none =
      some (translatedSequentZero (Θ.fillStruct none) C) := by
  rw [Ctx.fillStruct_left, ← ntransZeroStruct_none, ← ntransZeroCtx_fillStruct,
    ← Struct.some_mergeRight]; rfl

/-- Soundness of cut-free `AcLLZeroCutFree` into `CacLLCutFree`. Note that `(zeroL)` maps
$\Theta\{0\} \Rightarrow C$ to $((\widehat{\Theta}^\perp)\{\top\}, \widehat{C})$, which is an
instance of `CacLLCutFree.top`. -/
theorem acllZeroCutFree_soundness {Γ : Struct (IntFormZero I At)} {C : IntFormZero I At}
    (h : AcLLZeroCutFree sig Γ C) :
    CacLLCutFree sig (translatedSequentZero Γ C) := by
  induction h with
  | init A =>
    simp only [translatedSequentZero_some, ntransZeroTree_leaf, IntFormZero.ntrans_def]
    exact .exch (.init A.trans)
  | tensorL Θ A B C _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.parr (.left (ntransZeroCtx Θ) (.leaf C.trans))
      B.ntrans A.ntrans (by simpa [translatedSequentZero] using ih)
  | tensorR Γ Δ A B _ _ ih₁ ih₂ =>
    simp only [translatedSequentZero, ntransZeroStruct_merge, IntFormZero.trans_tensor] at ih₁ ih₂ ⊢
    exact CacLLCutFree.tensor (ntransZeroStruct Δ) (ntransZeroStruct Γ) A.trans B.trans ih₂ ih₁
  | impRL Θ Δ A B C _ _ ih₁ ih₂ =>
    cases Δ with
    | none =>
      simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.leaf (.tensor B.ntrans A.trans))
        (fun D hB => by
          simpa using CacLLCutFree.tensor none (some D) B.ntrans A.trans
            (by simpa [translatedSequentZero] using ih₁) (by simpa using hB))
        (by simpa [translatedSequentZero] using ih₂)
    | some d =>
      simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.node (.leaf (.tensor B.ntrans A.trans)) (ntransZeroTree d))
        (fun D hB => .assoc2 (.exch (.assoc2 (by
          simpa using CacLLCutFree.tensor (some (ntransZeroTree d)) (some D) B.ntrans A.trans
            (by simpa [translatedSequentZero] using ih₁) (by simpa using hB)))))
        (by simpa [translatedSequentZero] using ih₂)
  | impRR Γ A B _ ih =>
    cases Γ with
    | none =>
      simpa [translatedSequentZero] using
        CacLLCutFree.parr .hole A.ntrans B.trans (by simpa [translatedSequentZero] using ih)
    | some g =>
      simpa [translatedSequentZero] using
        CacLLCutFree.parr (.right (ntransZeroTree g) .hole) A.ntrans B.trans
          (by simpa using CacLLCutFree.assoc2 (by simpa [translatedSequentZero] using ih))
  | impLL Θ Δ B A C _ _ ih₁ ih₂ =>
    cases Δ with
    | none =>
      simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.leaf (.tensor A.trans B.ntrans))
        (fun D hB => by
          simpa using CacLLCutFree.tensor (some D) none A.trans B.ntrans
            (by simpa using hB) (by simpa [translatedSequentZero] using ih₁))
        (by simpa [translatedSequentZero] using ih₂)
    | some d =>
      simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.node (ntransZeroTree d) (.leaf (.tensor A.trans B.ntrans)))
        (fun D hB => .assoc2 (by
          simpa using CacLLCutFree.tensor (some D) (some (ntransZeroTree d)) A.trans B.ntrans
            (by simpa using hB) (by simpa [translatedSequentZero] using ih₁)))
        (by simpa [translatedSequentZero] using ih₂)
  | impLR Γ B A _ ih =>
    cases Γ with
    | none =>
      simpa [translatedSequentZero] using CacLLCutFree.parr .hole B.trans A.ntrans
        (by simpa using CacLLCutFree.exch (by simpa [translatedSequentZero] using ih))
    | some g =>
      simpa [translatedSequentZero] using
        CacLLCutFree.parr (.right (ntransZeroTree g) .hole) B.trans A.ntrans
          (by simpa using CacLLCutFree.assoc2 (.exch (.assoc2
            (by simpa [translatedSequentZero] using ih))))
  | oplusL Θ A B C _ _ ih₁ ih₂ =>
    simpa [translatedSequentZero] using CacLLCutFree.amp (.left (ntransZeroCtx Θ) (.leaf C.trans))
      A.ntrans B.ntrans (by simpa [translatedSequentZero] using ih₁)
      (by simpa [translatedSequentZero] using ih₂)
  | oplusR1 Γ A₁ A₂ _ ih =>
    have h := CacLLCutFree.oplus1 (seqCtx (ntransZeroStruct Γ)) A₁.trans A₂.trans
      (by rwa [seqCtx_fill]); rwa [seqCtx_fill] at h
  | oplusR2 Γ A₁ A₂ _ ih =>
    have h := CacLLCutFree.oplus2 (seqCtx (ntransZeroStruct Γ)) A₁.trans A₂.trans
      (by rwa [seqCtx_fill]); rwa [seqCtx_fill] at h
  | ampL1 Θ A₁ A₂ C _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.oplus1
      (.left (ntransZeroCtx Θ) (.leaf C.trans)) A₁.ntrans A₂.ntrans
      (by simpa [translatedSequentZero] using ih)
  | ampL2 Θ A₁ A₂ C _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.oplus2
      (.left (ntransZeroCtx Θ) (.leaf C.trans)) A₁.ntrans A₂.ntrans
      (by simpa [translatedSequentZero] using ih)
  | ampR Γ A B _ _ ih₁ ih₂ =>
    have h := CacLLCutFree.amp (seqCtx (ntransZeroStruct Γ)) A.trans B.trans
      (by rwa [seqCtx_fill]) (by rwa [seqCtx_fill]); rwa [seqCtx_fill] at h
  | zeroL Θ C =>
    simpa [translatedSequentZero] using
      CacLLCutFree.top (sig := sig) (.left (ntransZeroCtx Θ) (.leaf C.trans))
  | oneL Θ C _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.bot (left_fillStruct_none Θ C) ih
  | oneR => simpa [translatedSequentZero] using CacLLCutFree.one (sig := sig)
  | topR Γ =>
    have h := CacLLCutFree.top (sig := sig) (seqCtx (ntransZeroStruct Γ)); rwa [seqCtx_fill] at h
  | @prom Γ Γ' i A hup _ ih =>
    have hup' : upsetClassicalStruct sig i (ntransZeroStruct Γ) = some (ntransZeroStruct Γ') := by
      rw [upsetClassicalStruct_ntransZeroStruct, hup]; rfl
    exact CacLLCutFree.prom hup' ih
  | der Θ i A C _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.der (.left (ntransZeroCtx Θ) (.leaf C.trans))
      i A.ntrans (by simpa [translatedSequentZero] using ih)
  | bangW Θ C hax _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.questW
      ((allBangAxZero_iff_allQuestAx .W _).mp hax) (left_fillStruct_none Θ C) ih
  | @bangC K Δ Γ' C hkeep hax hplug _ ih =>
    let K' : ContractCtx (ClassForm I At) := .node (ntransZeroContractCtx K) (.leaf C.trans)
    have hplug' : K'.plugKeep (ntransZeroTree Δ) = some (translatedSequentZero (some Γ') C) := by
      simp [K', ← ntransZeroContractCtx_plugKeep, hplug]
    exact CacLLCutFree.questC (by simp [K', hkeep]) ((allBangAxZero_iff_allQuestAx .C Δ).mp hax)
      hplug' (by simpa [K', ← ntransZeroContractCtx_plugBothTree, translatedSequentZero] using ih)
  | bangE1 Θ C hax _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.questE_ctx_right
      (.left (ntransZeroCtx Θ) (.leaf C.trans)) ((allBangAxZero_iff_allQuestAx .E _).mp hax)
      (by simpa [translatedSequentZero] using ih)
  | bangE2 Θ C hax _ ih =>
    simpa [translatedSequentZero] using CacLLCutFree.questE_ctx_left
      (.left (ntransZeroCtx Θ) (.leaf C.trans)) ((allBangAxZero_iff_allQuestAx .E _).mp hax)
      (by simpa [translatedSequentZero] using ih)
  | @bangA1L Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => .assoc2 (.questA1 ((allBangAxZero_iff_allQuestAx .A1 Δ₁).mp hax)
        (.assoc1 (.assoc1 h1)))) (by simpa [translatedSequentZero] using ih)
  | @bangA1M Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLLCutFree.questA1 ((allBangAxZero_iff_allQuestAx .A1 Δ₂).mp hax)
        (h1.of_structEquiv (structEquiv_a1m_pre D _ _ _))).of_structEquiv
        (structEquiv_a1m_post D _ _ _)) (by simpa [translatedSequentZero] using ih)
  | @bangA1R Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLLCutFree.questA1 ((allBangAxZero_iff_allQuestAx .A1 Δ₃).mp hax)
        (h1.of_structEquiv (structEquiv_a1r_pre D _ _ _))).of_structEquiv
        (structEquiv_a1r_post D _ _ _)) (by simpa [translatedSequentZero] using ih)
  | @bangA2L Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => .assoc2 (.assoc2 (.questA2 ((allBangAxZero_iff_allQuestAx .A2 Δ₁).mp hax)
        (.assoc1 h1)))) (by simpa [translatedSequentZero] using ih)
  | @bangA2M Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLLCutFree.questA2 ((allBangAxZero_iff_allQuestAx .A2 Δ₂).mp hax)
        (h1.of_structEquiv (structEquiv_a1m_post D _ _ _).symm)).of_structEquiv
        (structEquiv_a1m_pre D _ _ _).symm) (by simpa [translatedSequentZero] using ih)
  | @bangA2R Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cutFree (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLLCutFree.questA2 ((allBangAxZero_iff_allQuestAx .A2 Δ₃).mp hax)
        (h1.of_structEquiv (structEquiv_a1r_post D _ _ _).symm)).of_structEquiv
        (structEquiv_a1r_pre D _ _ _).symm) (by simpa [translatedSequentZero] using ih)

/-- Soundness of full `AcLLZero` (including `cut` and `zeroL`) into `CacLL`. -/
theorem acllZero_soundness {Γ : Struct (IntFormZero I At)} {C : IntFormZero I At}
    (h : AcLLZero sig Γ C) :
    CacLL sig (translatedSequentZero Γ C) := by
  induction h with
  | init A =>
    simp only [translatedSequentZero_some, ntransZeroTree_leaf, IntFormZero.ntrans_def]
    exact .exch (.init A.trans)
  | tensorL Θ A B C _ ih =>
    simpa [translatedSequentZero] using CacLL.parr (.left (ntransZeroCtx Θ) (.leaf C.trans))
      B.ntrans A.ntrans (by simpa [translatedSequentZero] using ih)
  | tensorR Γ Δ A B _ _ ih₁ ih₂ =>
    simp only [translatedSequentZero, ntransZeroStruct_merge, IntFormZero.trans_tensor] at ih₁ ih₂ ⊢
    exact CacLL.tensor (ntransZeroStruct Δ) (ntransZeroStruct Γ) A.trans B.trans ih₂ ih₁
  | impRL Θ Δ A B C _ _ ih₁ ih₂ =>
    cases Δ with
    | none =>
      simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.leaf (.tensor B.ntrans A.trans))
        (fun D hB => by
          simpa using CacLL.tensor none (some D) B.ntrans A.trans
            (by simpa [translatedSequentZero] using ih₁) (by simpa using hB))
        (by simpa [translatedSequentZero] using ih₂)
    | some d =>
      simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.node (.leaf (.tensor B.ntrans A.trans)) (ntransZeroTree d))
        (fun D hB => .assoc2 (.exch (.assoc2 (by
          simpa using CacLL.tensor (some (ntransZeroTree d)) (some D) B.ntrans A.trans
            (by simpa [translatedSequentZero] using ih₁) (by simpa using hB)))))
        (by simpa [translatedSequentZero] using ih₂)
  | impRR Γ A B _ ih =>
    cases Γ with
    | none =>
      simpa [translatedSequentZero] using
        CacLL.parr .hole A.ntrans B.trans (by simpa [translatedSequentZero] using ih)
    | some g =>
      simpa [translatedSequentZero] using
        CacLL.parr (.right (ntransZeroTree g) .hole) A.ntrans B.trans
          (by simpa using CacLL.assoc2 (by simpa [translatedSequentZero] using ih))
  | impLL Θ Δ B A C _ _ ih₁ ih₂ =>
    cases Δ with
    | none =>
      simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.leaf (.tensor A.trans B.ntrans))
        (fun D hB => by
          simpa using CacLL.tensor (some D) none A.trans B.ntrans
            (by simpa using hB) (by simpa [translatedSequentZero] using ih₁))
        (by simpa [translatedSequentZero] using ih₂)
    | some d =>
      simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans)
        (.leaf B.ntrans) (.node (ntransZeroTree d) (.leaf (.tensor A.trans B.ntrans)))
        (fun D hB => .assoc2 (by
          simpa using CacLL.tensor (some D) (some (ntransZeroTree d)) A.trans B.ntrans
            (by simpa using hB) (by simpa [translatedSequentZero] using ih₁)))
        (by simpa [translatedSequentZero] using ih₂)
  | impLR Γ B A _ ih =>
    cases Γ with
    | none =>
      simpa [translatedSequentZero] using CacLL.parr .hole B.trans A.ntrans
        (by simpa using CacLL.exch (by simpa [translatedSequentZero] using ih))
    | some g =>
      simpa [translatedSequentZero] using
        CacLL.parr (.right (ntransZeroTree g) .hole) B.trans A.ntrans
          (by simpa using CacLL.assoc2 (.exch (.assoc2
            (by simpa [translatedSequentZero] using ih))))
  | oplusL Θ A B C _ _ ih₁ ih₂ =>
    simpa [translatedSequentZero] using CacLL.amp (.left (ntransZeroCtx Θ) (.leaf C.trans))
      A.ntrans B.ntrans (by simpa [translatedSequentZero] using ih₁)
      (by simpa [translatedSequentZero] using ih₂)
  | oplusR1 Γ A₁ A₂ _ ih =>
    have h := CacLL.oplus1 (seqCtx (ntransZeroStruct Γ)) A₁.trans A₂.trans
      (by rwa [seqCtx_fill]); rwa [seqCtx_fill] at h
  | oplusR2 Γ A₁ A₂ _ ih =>
    have h := CacLL.oplus2 (seqCtx (ntransZeroStruct Γ)) A₁.trans A₂.trans
      (by rwa [seqCtx_fill]); rwa [seqCtx_fill] at h
  | ampL1 Θ A₁ A₂ C _ ih =>
    simpa [translatedSequentZero] using CacLL.oplus1 (.left (ntransZeroCtx Θ) (.leaf C.trans))
      A₁.ntrans A₂.ntrans (by simpa [translatedSequentZero] using ih)
  | ampL2 Θ A₁ A₂ C _ ih =>
    simpa [translatedSequentZero] using CacLL.oplus2 (.left (ntransZeroCtx Θ) (.leaf C.trans))
      A₁.ntrans A₂.ntrans (by simpa [translatedSequentZero] using ih)
  | ampR Γ A B _ _ ih₁ ih₂ =>
    have h := CacLL.amp (seqCtx (ntransZeroStruct Γ)) A.trans B.trans
      (by rwa [seqCtx_fill]) (by rwa [seqCtx_fill]); rwa [seqCtx_fill] at h
  | zeroL Θ C =>
    simpa [translatedSequentZero] using
      CacLL.top (sig := sig) (.left (ntransZeroCtx Θ) (.leaf C.trans))
  | oneL Θ C _ ih => simpa [translatedSequentZero] using CacLL.bot (left_fillStruct_none Θ C) ih
  | oneR => simpa [translatedSequentZero] using CacLL.one (sig := sig)
  | topR Γ => have h := CacLL.top (sig := sig) (seqCtx (ntransZeroStruct Γ)); rwa [seqCtx_fill] at h
  | cut Θ Δ A C _ _ ih₁ ih₂ =>
    let R : Ctx (ClassForm I At) := .left (ntransZeroCtx Θ) (.leaf C.trans)
    let D : BinTree (ClassForm I At) := designateRight (.leaf C.trans) (ntransZeroCtx Θ)
    have hA0 : CacLL sig (R.fill (.leaf A.ntrans)) := by
      simpa [R, translatedSequentZero] using ih₂
    have hA : CacLL sig (.node (.leaf A.trans.neg) D) := by
      have hd := designate_correct R (.leaf A.ntrans)
      rw [designate_left_eq, Struct.mergeRight_some] at hd
      exact .exch (by simpa [IntFormZero.ntrans_def] using hA0.of_structEquiv hd.symm)
    have hm : Struct.merge (ntransZeroStruct Δ) (some D) =
        some (Struct.mergeRight (ntransZeroStruct Δ) D) := by simp
    have hcut : CacLL sig (Struct.mergeRight (ntransZeroStruct Δ) D) :=
      CacLL.cut hm ih₁ (by simpa using hA)
    have hEq := structEquiv_designateRight_fillStruct (ntransZeroCtx Θ) (.leaf C.trans)
      (ntransZeroStruct Δ)
    rw [← ntransZeroCtx_fillStruct] at hEq
    exact hcut.of_structEquiv hEq
  | @prom Γ Γ' i A hup _ ih =>
    have hup' : upsetClassicalStruct sig i (ntransZeroStruct Γ) = some (ntransZeroStruct Γ') := by
      rw [upsetClassicalStruct_ntransZeroStruct, hup]; rfl
    exact CacLL.prom hup' ih
  | der Θ i A C _ ih =>
    simpa [translatedSequentZero] using CacLL.der (.left (ntransZeroCtx Θ) (.leaf C.trans))
      i A.ntrans (by simpa [translatedSequentZero] using ih)
  | bangW Θ C hax _ ih =>
    simpa [translatedSequentZero] using CacLL.questW
      ((allBangAxZero_iff_allQuestAx .W _).mp hax) (left_fillStruct_none Θ C) ih
  | @bangC K Δ Γ' C hkeep hax hplug _ ih =>
    let K' : ContractCtx (ClassForm I At) := .node (ntransZeroContractCtx K) (.leaf C.trans)
    have hplug' : K'.plugKeep (ntransZeroTree Δ) = some (translatedSequentZero (some Γ') C) := by
      simp [K', ← ntransZeroContractCtx_plugKeep, hplug]
    exact CacLL.questC (by simp [K', hkeep]) ((allBangAxZero_iff_allQuestAx .C Δ).mp hax)
      hplug' (by simpa [K', ← ntransZeroContractCtx_plugBothTree, translatedSequentZero] using ih)
  | bangE1 Θ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => .assoc2 (.questE ((allBangAxZero_iff_allQuestAx .E _).mp hax)
        (.assoc1 (.exch (.assoc1 h1))))) (by simpa [translatedSequentZero] using ih)
  | bangE2 Θ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => .assoc2 (.exch (.assoc2 (.questE ((allBangAxZero_iff_allQuestAx .E _).mp hax)
        (.assoc1 h1))))) (by simpa [translatedSequentZero] using ih)
  | @bangA1L Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => .assoc2 (.questA1 ((allBangAxZero_iff_allQuestAx .A1 Δ₁).mp hax)
        (.assoc1 (.assoc1 h1)))) (by simpa [translatedSequentZero] using ih)
  | @bangA1M Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLL.questA1 ((allBangAxZero_iff_allQuestAx .A1 Δ₂).mp hax)
        (h1.of_structEquiv (structEquiv_a1m_pre D _ _ _))).of_structEquiv
        (structEquiv_a1m_post D _ _ _)) (by simpa [translatedSequentZero] using ih)
  | @bangA1R Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLL.questA1 ((allBangAxZero_iff_allQuestAx .A1 Δ₃).mp hax)
        (h1.of_structEquiv (structEquiv_a1r_pre D _ _ _))).of_structEquiv
        (structEquiv_a1r_post D _ _ _)) (by simpa [translatedSequentZero] using ih)
  | @bangA2L Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => .assoc2 (.assoc2 (.questA2 ((allBangAxZero_iff_allQuestAx .A2 Δ₁).mp hax)
        (.assoc1 h1)))) (by simpa [translatedSequentZero] using ih)
  | @bangA2M Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLL.questA2 ((allBangAxZero_iff_allQuestAx .A2 Δ₂).mp hax)
        (h1.of_structEquiv (structEquiv_a1m_post D _ _ _).symm)).of_structEquiv
        (structEquiv_a1m_pre D _ _ _).symm) (by simpa [translatedSequentZero] using ih)
  | @bangA2R Θ Δ₁ Δ₂ Δ₃ C hax _ ih =>
    simpa [translatedSequentZero] using lift_left_ctx_cacll (ntransZeroCtx Θ) (.leaf C.trans) _ _
      (fun D h1 => (CacLL.questA2 ((allBangAxZero_iff_allQuestAx .A2 Δ₃).mp hax)
        (h1.of_structEquiv (structEquiv_a1r_post D _ _ _).symm)).of_structEquiv
        (structEquiv_a1r_pre D _ _ _).symm) (by simpa [translatedSequentZero] using ih)

end AcLLZeroSoundness

/-! ### Classical Provability of the Additive-Zero Counterexamples -/

/-- Antecedent structure $!^a ((r \leftarrow (0 \to q)) \leftarrow p), (s \leftarrow p) \to 0$ of
the Schellinx–Kanovich–Kuznetsov–Nigam–Scedrov sequent with succedent $r$. -/
def schellinxAntecedent {I At : Type*} (a : I) (p q r s : IntFormZero I At) :
    BinTree (IntFormZero I At) :=
  .node (.leaf (.bang a (.impL (.impL r (.impR .zero q)) p)))
    (.leaf (.impR (.impL s p) .zero))

/-- Subexponential-free curried companion antecedent
$r \leftarrow (p \otimes (0 \to q)), (s \leftarrow p) \to 0$ with succedent $r$, whose classical
translation is cut-free provable for every `SDML` signature without requiring `A1`. -/
def cnlZeroAntecedent {I At : Type*} (p q r s : IntFormZero I At) :
    BinTree (IntFormZero I At) :=
  .node (.leaf (.impL r (.tensor p (.impR .zero q))))
    (.leaf (.impR (.impL s p) .zero))

section ClassicalCounterexamples

variable {I At : Type*} [Preorder I] (sig : SDML I)

/-- Cut-free classical provability of the translated Schellinx–Kanovich–Kuznetsov–Nigam–Scedrov
sequent $\Rightarrow ((\top \otimes (\widehat{s} \parr \widehat{p}^\perp),
?^a(\widehat{p} \otimes ((\top \parr \widehat{q}) \otimes \widehat{r}^\perp))), \widehat{r})$
whenever `SubexpAxiom.A1 ∈ sig.f a`. -/
theorem schellinx_translation_provable {a : I} (ha : SubexpAxiom.A1 ∈ sig.f a)
    (p q r s : IntFormZero I At) :
    CacLLCutFree sig (translatedSequentZero (some (schellinxAntecedent a p q r s)) r) := by
  let P := p.trans; let Q := q.trans; let R := r.trans; let S := s.trans
  let X : ClassForm I At := .tensor P (.tensor (.parr .top Q) R.neg)
  let Qa : ClassForm I At := .quest a X
  have h1 : CacLLCutFree sig (.node (.leaf S) (.leaf (.parr .top Q))) := by
    simpa using CacLLCutFree.parr (sig := sig) (.right (.leaf S) .hole) .top Q
      (by simpa using CacLLCutFree.top (sig := sig) (.right (.leaf S) (.left .hole (.leaf Q))))
  have h2 : CacLLCutFree sig
      (.node (.node (.leaf R) (.leaf S)) (.leaf (.tensor (.parr .top Q) R.neg))) := by
    simpa using CacLLCutFree.tensor (sig := sig) (some (.leaf R)) (some (.leaf S))
      (.parr .top Q) R.neg (by simpa using CacLLCutFree.init R) (by simpa using h1)
  have h3 : CacLLCutFree sig
      (.node (.node (.node (.leaf R) (.leaf S)) (.leaf P.neg)) (.leaf X)) := by
    simpa [X] using CacLLCutFree.tensor (sig := sig)
      (some (.node (.leaf R) (.leaf S))) (some (.leaf P.neg))
      P (.tensor (.parr .top Q) R.neg) (by simpa using h2)
      (by simpa using CacLLCutFree.exch (.init P))
  have h4 : CacLLCutFree sig
      (.node (.node (.node (.leaf R) (.leaf S)) (.leaf P.neg)) (.leaf Qa)) := by
    simpa [Qa] using CacLLCutFree.der (sig := sig)
      (.right (.node (.node (.leaf R) (.leaf S)) (.leaf P.neg)) .hole) a X (by simpa using h3)
  have h5 : CacLLCutFree sig
      (.node (.node (.leaf R) (.node (.leaf S) (.leaf P.neg))) (.leaf Qa)) :=
    .questA1 ((AllQuestAx.leaf_quest_iff a X).mpr ha) h4
  have h6 : CacLLCutFree sig (.node (.node (.leaf Qa) (.leaf R)) (.leaf (.parr S P.neg))) := by
    simpa using CacLLCutFree.parr (sig := sig) (.right (.node (.leaf Qa) (.leaf R)) .hole) S P.neg
      (by simpa using CacLLCutFree.assoc1 (.exch h5))
  have h7 : CacLLCutFree sig
      (.node (.node (.leaf Qa) (.leaf R)) (.leaf (.tensor .top (.parr S P.neg)))) := by
    simpa using CacLLCutFree.tensor (sig := sig) (some (.node (.leaf Qa) (.leaf R))) none
      .top (.parr S P.neg) (by simpa using h6)
      (by simpa using CacLLCutFree.top (sig := sig) .hole)
  simpa [schellinxAntecedent, translatedSequentZero, Qa, X, P, Q, R, S] using
    CacLLCutFree.assoc1 (.exch h7)

/-- Cut-free classical provability of the translated subexponential-free companion sequent
for every `SDML` signature `sig` (requiring no subexponential structural axioms). -/
theorem cnlZero_translation_provable (p q r s : IntFormZero I At) :
    CacLLCutFree sig (translatedSequentZero (some (cnlZeroAntecedent p q r s)) r) := by
  let P := p.trans; let Q := q.trans; let R := r.trans; let S := s.trans
  let Y : ClassForm I At := .tensor (.tensor P (.parr .top Q)) R.neg
  have h1 : CacLLCutFree sig (.node (.leaf S) (.leaf (.parr .top Q))) := by
    simpa using CacLLCutFree.parr (sig := sig) (.right (.leaf S) .hole) .top Q
      (by simpa using CacLLCutFree.top (sig := sig) (.right (.leaf S) (.left .hole (.leaf Q))))
  have h2 : CacLLCutFree sig
      (.node (.node (.leaf S) (.leaf P.neg)) (.leaf (.tensor P (.parr .top Q)))) := by
    simpa using CacLLCutFree.tensor (sig := sig) (some (.leaf S)) (some (.leaf P.neg))
      P (.parr .top Q) (by simpa using h1) (by simpa using CacLLCutFree.exch (.init P))
  have h3 : CacLLCutFree sig
      (.node (.node (.leaf R) (.node (.leaf S) (.leaf P.neg))) (.leaf Y)) := by
    simpa [Y] using CacLLCutFree.tensor (sig := sig)
      (some (.leaf R)) (some (.node (.leaf S) (.leaf P.neg)))
      (.tensor P (.parr .top Q)) R.neg (by simpa using CacLLCutFree.init R) (by simpa using h2)
  have h4 : CacLLCutFree sig (.node (.node (.leaf Y) (.leaf R)) (.leaf (.parr S P.neg))) := by
    simpa using CacLLCutFree.parr (sig := sig) (.right (.node (.leaf Y) (.leaf R)) .hole) S P.neg
      (by simpa using CacLLCutFree.assoc1 (.exch h3))
  have h5 : CacLLCutFree sig
      (.node (.node (.leaf Y) (.leaf R)) (.leaf (.tensor .top (.parr S P.neg)))) := by
    simpa using CacLLCutFree.tensor (sig := sig) (some (.node (.leaf Y) (.leaf R))) none
      .top (.parr S P.neg) (by simpa using h4)
      (by simpa using CacLLCutFree.top (sig := sig) .hole)
  simpa [cnlZeroAntecedent, translatedSequentZero, Y, P, Q, R, S] using
    CacLLCutFree.assoc1 (.exch h5)

end ClassicalCounterexamples

/-! ### Three-Element Heyting Algebra Semantics and Unprovability in `AcLLZero` -/

/-- Bottom element $0$ of the three-element Heyting algebra `Fin 3` ($0 < 1 < 2$). -/
def h3Zero : Fin 3 := 0

/-- Top element $2$ of the three-element Heyting algebra `Fin 3` ($0 < 1 < 2$). -/
def h3Top : Fin 3 := 2

/-- Meet operation on the three-element Heyting algebra `Fin 3`. -/
def h3Meet (x y : Fin 3) : Fin 3 := min x y

/-- Join operation on the three-element Heyting algebra `Fin 3`. -/
def h3Join (x y : Fin 3) : Fin 3 := max x y

/-- Heyting implication on `Fin 3`: `2` when `x ≤ y`, and `y` otherwise. -/
def h3Imp (x y : Fin 3) : Fin 3 := if x ≤ y then 2 else y

/-- Valuation of `IntFormZero` in the three-element Heyting algebra `Fin 3`, forgetting
subexponential modalities and interpreting both `tensor` and `amp` as meet (`min`). -/
def IntFormZero.evalH3 {I At : Type*} (v : At → Fin 3) : IntFormZero I At → Fin 3
  | .atom p => v p
  | .tensor A B => h3Meet (A.evalH3 v) (B.evalH3 v)
  | .impR A B => h3Imp (A.evalH3 v) (B.evalH3 v)
  | .impL B A => h3Imp (A.evalH3 v) (B.evalH3 v)
  | .amp A B => h3Meet (A.evalH3 v) (B.evalH3 v)
  | .oplus A B => h3Join (A.evalH3 v) (B.evalH3 v)
  | .zero => h3Zero
  | .bang _ A => A.evalH3 v
  | .one => h3Top
  | .top => h3Top

/-- Conjunctive evaluation of a non-empty intuitionistic structure in `Fin 3`. -/
def evalH3Tree {I At : Type*} (v : At → Fin 3) : BinTree (IntFormZero I At) → Fin 3
  | .leaf A => A.evalH3 v
  | .node l r => h3Meet (evalH3Tree v l) (evalH3Tree v r)

/-- Conjunctive evaluation of a possibly empty intuitionistic structure in `Fin 3` (`2` on
`none`). -/
def evalH3Struct {I At : Type*} (v : At → Fin 3) : Struct (IntFormZero I At) → Fin 3
  | none => h3Top
  | some t => evalH3Tree v t

/-- Conjunctive evaluation of the fixed leaves of a single-hole intuitionistic context in
`Fin 3`. -/
def evalH3Ctx {I At : Type*} (v : At → Fin 3) : Ctx (IntFormZero I At) → Fin 3
  | .hole => h3Top
  | .left c r => h3Meet (evalH3Ctx v c) (evalH3Tree v r)
  | .right l c => h3Meet (evalH3Tree v l) (evalH3Ctx v c)

section HeytingSoundness

private theorem h3_le_trans {a b c : Fin 3} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  Nat.le_trans h₁ h₂

private theorem h3_le_top (x : Fin 3) : x ≤ h3Top :=
  Nat.le_of_lt_succ x.isLt

private theorem h3_zero_le (x : Fin 3) : h3Zero ≤ x :=
  Nat.zero_le x.val

private theorem h3Meet_top_left (x : Fin 3) : h3Meet h3Top x = x := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> (try omega) <;> decide +revert

private theorem h3Meet_top_right (x : Fin 3) : h3Meet x h3Top = x := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> (try omega) <;> decide +revert

private theorem h3Meet_zero_right (x : Fin 3) : h3Meet x h3Zero = h3Zero := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> (try omega) <;> decide +revert

private theorem h3Meet_comm (x y : Fin 3) : h3Meet x y = h3Meet y x := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    (try omega) <;> decide +revert

private theorem h3Meet_assoc (x y z : Fin 3) : h3Meet (h3Meet x y) z = h3Meet x (h3Meet y z) := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    rcases z with ⟨_ | _ | _ | _, hz⟩ <;> (try omega) <;> decide +revert

private theorem h3Meet_le_left (x y : Fin 3) : h3Meet x y ≤ x := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    (try omega) <;> decide +revert

private theorem h3Meet_le_right (x y : Fin 3) : h3Meet x y ≤ y := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    (try omega) <;> decide +revert

private theorem le_h3Meet {z x y : Fin 3} (hx : z ≤ x) (hy : z ≤ y) : z ≤ h3Meet x y := by
  revert hx hy
  rcases z with ⟨_ | _ | _ | _, hz⟩ <;> rcases x with ⟨_ | _ | _ | _, hx'⟩ <;>
    rcases y with ⟨_ | _ | _ | _, hy'⟩ <;> (try omega) <;> decide +revert

private theorem h3Meet_mono {a b c d : Fin 3} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    h3Meet a c ≤ h3Meet b d :=
  le_h3Meet (h3_le_trans (h3Meet_le_left a c) h₁) (h3_le_trans (h3Meet_le_right a c) h₂)

private theorem le_h3Join_left (x y : Fin 3) : x ≤ h3Join x y := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    (try omega) <;> decide +revert

private theorem le_h3Join_right (x y : Fin 3) : y ≤ h3Join x y := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    (try omega) <;> decide +revert

private theorem h3Meet_join_le {c a b z : Fin 3} (ha : h3Meet c a ≤ z) (hb : h3Meet c b ≤ z) :
    h3Meet c (h3Join a b) ≤ z := by
  revert ha hb
  rcases c with ⟨_ | _ | _ | _, hc⟩ <;> rcases a with ⟨_ | _ | _ | _, ha'⟩ <;>
    rcases b with ⟨_ | _ | _ | _, hb'⟩ <;> rcases z with ⟨_ | _ | _ | _, hz⟩ <;>
    (try omega) <;> decide +revert

private theorem h3Imp_adj_left {x y z : Fin 3} (h : h3Meet x y ≤ z) : y ≤ h3Imp x z := by
  revert h
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _, hy⟩ <;>
    rcases z with ⟨_ | _ | _ | _, hz⟩ <;> (try omega) <;> decide +revert

private theorem h3Imp_mp {d a b : Fin 3} (h : d ≤ a) : h3Meet d (h3Imp a b) ≤ b := by
  revert h
  rcases d with ⟨_ | _ | _ | _, hd⟩ <;> rcases a with ⟨_ | _ | _ | _, ha⟩ <;>
    rcases b with ⟨_ | _ | _ | _, hb⟩ <;> (try omega) <;> decide +revert

section EvalH3Syntax

variable {I At : Type*}

@[simp] private theorem evalH3Struct_merge (v : At → Fin 3)
    (s₁ s₂ : Struct (IntFormZero I At)) :
    evalH3Struct v (Struct.merge s₁ s₂) = h3Meet (evalH3Struct v s₁) (evalH3Struct v s₂) := by
  cases s₁ <;> cases s₂ <;> simp [evalH3Struct, evalH3Tree, h3Meet_top_left, h3Meet_top_right]

@[simp] private theorem evalH3Tree_mergeRight (v : At → Fin 3)
    (s : Struct (IntFormZero I At)) (t : BinTree (IntFormZero I At)) :
    evalH3Tree v (Struct.mergeRight s t) = h3Meet (evalH3Struct v s) (evalH3Tree v t) := by
  cases s <;> simp [evalH3Struct, evalH3Tree, h3Meet_top_left]

@[simp] private theorem evalH3Tree_mergeLeft (v : At → Fin 3)
    (t : BinTree (IntFormZero I At)) (s : Struct (IntFormZero I At)) :
    evalH3Tree v (Struct.mergeLeft t s) = h3Meet (evalH3Tree v t) (evalH3Struct v s) := by
  cases s <;> simp [evalH3Struct, evalH3Tree, h3Meet_top_right]

@[simp] private theorem evalH3Tree_fill (v : At → Fin 3)
    (Θ : Ctx (IntFormZero I At)) (t : BinTree (IntFormZero I At)) :
    evalH3Tree v (Θ.fill t) = h3Meet (evalH3Ctx v Θ) (evalH3Tree v t) := by
  induction Θ with
  | hole => simp [evalH3Ctx, h3Meet_top_left]
  | left c r ih =>
    simp only [Ctx.fill_left, evalH3Tree, ih, evalH3Ctx, h3Meet_assoc]
    rw [h3Meet_comm (evalH3Tree v t) (evalH3Tree v r)]
  | right l c ih =>
    simp only [Ctx.fill_right, evalH3Tree, ih, evalH3Ctx, h3Meet_assoc]

@[simp] private theorem evalH3Struct_fillStruct (v : At → Fin 3)
    (Θ : Ctx (IntFormZero I At)) (s : Struct (IntFormZero I At)) :
    evalH3Struct v (Θ.fillStruct s) = h3Meet (evalH3Ctx v Θ) (evalH3Struct v s) := by
  induction Θ with
  | hole => simp [evalH3Ctx, h3Meet_top_left]
  | left c r ih =>
    rw [Ctx.fillStruct_left, evalH3Struct_merge, ih, evalH3Struct, evalH3Ctx, h3Meet_assoc,
      h3Meet_comm (evalH3Struct v s) (evalH3Tree v r), ← h3Meet_assoc]
  | right l c ih =>
    rw [Ctx.fillStruct_right, evalH3Struct_merge, ih, evalH3Struct, evalH3Ctx, ← h3Meet_assoc]

private theorem evalH3Struct_plugKeep_le_of_hasKeep (v : At → Fin 3)
    {K : ContractCtx (IntFormZero I At)} {Δ : BinTree (IntFormZero I At)}
    (hk : K.hasKeep = true) :
    evalH3Struct v (K.plugKeep Δ) ≤ evalH3Tree v Δ := by
  induction K with
  | keep => simp [evalH3Struct]
  | drop => simp at hk
  | leaf _ => simp at hk
  | node l r ihl ihr =>
    simp only [ContractCtx.hasKeep_node, Bool.or_eq_true] at hk
    rw [ContractCtx.plugKeep_node, evalH3Struct_merge]
    rcases hk with hkl | hkr
    · exact h3_le_trans (h3Meet_le_left _ _) (ihl hkl)
    · exact h3_le_trans (h3Meet_le_right _ _) (ihr hkr)

private theorem h3Meet_plugKeep_le_plugBothTree (v : At → Fin 3)
    (K : ContractCtx (IntFormZero I At)) (Δ : BinTree (IntFormZero I At)) :
    h3Meet (evalH3Struct v (K.plugKeep Δ)) (evalH3Tree v Δ) ≤
      evalH3Tree v (K.plugBothTree Δ) := by
  induction K with
  | keep => simp [evalH3Struct, h3Meet_le_left]
  | drop =>
    simp only [ContractCtx.plugKeep_drop, evalH3Struct, h3Meet_top_left,
      ContractCtx.plugBothTree_drop]
    exact Nat.le_refl _
  | leaf _ => simp [evalH3Struct, evalH3Tree, h3Meet_le_left]
  | node l r ihl ihr =>
    rw [ContractCtx.plugKeep_node, evalH3Struct_merge, ContractCtx.plugBothTree_node, evalH3Tree]
    exact le_h3Meet
      (h3_le_trans (h3Meet_mono (h3Meet_le_left _ _) (Nat.le_refl _)) ihl)
      (h3_le_trans (h3Meet_mono (h3Meet_le_right _ _) (Nat.le_refl _)) ihr)

private theorem evalH3Struct_plugKeep_le_plugBothTree (v : At → Fin 3)
    {K : ContractCtx (IntFormZero I At)} (Δ : BinTree (IntFormZero I At))
    (hk : K.hasKeep = true) :
    evalH3Struct v (K.plugKeep Δ) ≤ evalH3Tree v (K.plugBothTree Δ) :=
  h3_le_trans (le_h3Meet (Nat.le_refl _) (evalH3Struct_plugKeep_le_of_hasKeep v hk))
    (h3Meet_plugKeep_le_plugBothTree v K Δ)

end EvalH3Syntax

variable {I At : Type*} [Preorder I] {sig : SDML I}

private theorem evalH3_le_of_upsetIntZero {i : I} (v : At → Fin 3)
    {Γ : BinTree (IntFormZero I At)} {s : Struct (IntFormZero I At)}
    (h : upsetIntZero sig i Γ = some s) :
    evalH3Tree v Γ ≤ evalH3Struct v s := by
  induction Γ generalizing s with
  | leaf A =>
    classical
    cases A with
    | bang k B =>
      by_cases hik : i ≤ k
      · simp only [upsetIntZero, hik, ↓reduceIte, Option.some.injEq] at h
        subst h; exact Nat.le_refl _
      · by_cases hW : SubexpAxiom.W ∈ sig.f k
        · simp only [upsetIntZero, hik, ↓reduceIte, hW, Option.some.injEq] at h
          subst h; exact h3_le_top _
        · simp [upsetIntZero, hik, hW] at h
    | _ => simp [upsetIntZero] at h
  | node l r ihl ihr =>
    cases hl : upsetIntZero sig i l with
    | none => simp [hl] at h
    | some s₁ =>
      cases hr : upsetIntZero sig i r with
      | none => simp [hl, hr] at h
      | some s₂ =>
        have hs : Struct.merge s₁ s₂ = s := by simpa [hl, hr, Option.map₂] using h
        subst hs; rw [evalH3Struct_merge]; exact h3Meet_mono (ihl hl) (ihr hr)

private theorem evalH3_le_of_upsetIntZeroStruct {i : I} (v : At → Fin 3)
    {Γ Γ' : Struct (IntFormZero I At)} (h : upsetIntZeroStruct sig i Γ = some Γ') :
    evalH3Struct v Γ ≤ evalH3Struct v Γ' := by
  cases Γ with
  | none =>
    simp only [upsetIntZeroStruct_none, Option.some.injEq] at h
    subst h; exact Nat.le_refl _
  | some t => exact evalH3_le_of_upsetIntZero v h

/-- Three-element Heyting algebra soundness of `AcLLZero` (including `cut`, `zeroL`, and all
subexponential rules) for every signature `sig : SDML I`. -/
theorem AcLLZero.evalH3_sound {Γ : Struct (IntFormZero I At)} {C : IntFormZero I At}
    (h : AcLLZero sig Γ C) (v : At → Fin 3) :
    evalH3Struct v Γ ≤ C.evalH3 v := by
  induction h with
  | init A => exact Nat.le_refl _
  | tensorL Θ A B C _ ih => simpa [evalH3Struct, evalH3Tree, IntFormZero.evalH3] using ih
  | tensorR Γ Δ A B _ _ ih₁ ih₂ => rw [evalH3Struct_merge]; exact h3Meet_mono ih₁ ih₂
  | impRL Θ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree_mergeRight, evalH3Tree,
      IntFormZero.evalH3] at ih₂ ⊢
    exact h3_le_trans (h3Meet_mono (Nat.le_refl _) (h3Imp_mp ih₁)) ih₂
  | impRR Γ A B _ ih =>
    simp only [evalH3Struct, evalH3Tree_mergeLeft, evalH3Tree] at ih
    exact h3Imp_adj_left ih
  | impLL Θ Δ B A C _ _ ih₁ ih₂ =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree_mergeLeft, evalH3Tree,
      IntFormZero.evalH3] at ih₂ ⊢
    exact h3_le_trans (h3Meet_mono (Nat.le_refl _) (by rw [h3Meet_comm]; exact h3Imp_mp ih₁)) ih₂
  | impLR Γ B A _ ih =>
    simp only [evalH3Struct, evalH3Tree_mergeRight, evalH3Tree] at ih
    exact h3Imp_adj_left (by rwa [h3Meet_comm])
  | oplusL Θ A B C _ _ ih₁ ih₂ =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree, IntFormZero.evalH3] at ih₁ ih₂ ⊢
    exact h3Meet_join_le ih₁ ih₂
  | oplusR1 Γ A₁ A₂ _ ih => exact h3_le_trans ih (le_h3Join_left _ _)
  | oplusR2 Γ A₁ A₂ _ ih => exact h3_le_trans ih (le_h3Join_right _ _)
  | ampL1 Θ A₁ A₂ C _ ih =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree, IntFormZero.evalH3] at ih ⊢
    exact h3_le_trans (h3Meet_mono (Nat.le_refl _) (h3Meet_le_left _ _)) ih
  | ampL2 Θ A₁ A₂ C _ ih =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree, IntFormZero.evalH3] at ih ⊢
    exact h3_le_trans (h3Meet_mono (Nat.le_refl _) (h3Meet_le_right _ _)) ih
  | ampR Γ A B _ _ ih₁ ih₂ => exact le_h3Meet ih₁ ih₂
  | zeroL Θ C =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree, IntFormZero.evalH3, h3Meet_zero_right]
    exact h3_zero_le _
  | oneL Θ C _ ih =>
    rw [evalH3Struct_fillStruct, evalH3Struct, h3Meet_top_right] at ih
    simpa [evalH3Struct, evalH3Tree, IntFormZero.evalH3, h3Meet_top_right] using ih
  | oneR => exact Nat.le_refl _
  | topR Γ => exact h3_le_top _
  | cut Θ Δ A C _ _ ih₁ ih₂ =>
    simp only [evalH3Struct, evalH3Tree_fill, evalH3Tree] at ih₂
    rw [evalH3Struct_fillStruct]
    exact h3_le_trans (h3Meet_mono (Nat.le_refl _) ih₁) ih₂
  | prom hup _ ih => exact h3_le_trans (evalH3_le_of_upsetIntZeroStruct v hup) ih
  | der Θ i A C _ ih => simpa [evalH3Struct, evalH3Tree, IntFormZero.evalH3] using ih
  | bangW Θ C _ _ ih =>
    rw [evalH3Struct_fillStruct, evalH3Struct, h3Meet_top_right] at ih
    simp only [evalH3Struct, evalH3Tree_fill]
    exact h3_le_trans (h3Meet_le_left _ _) ih
  | @bangC _ Δ _ _ hkeep _ hplug _ ih =>
    have hp := evalH3Struct_plugKeep_le_plugBothTree v Δ hkeep
    rw [hplug] at hp; exact h3_le_trans hp ih
  | bangE1 Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, h3Meet_comm] using ih
  | bangE2 Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, h3Meet_comm] using ih
  | bangA1L Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, h3Meet_assoc] using ih
  | bangA1M Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, h3Meet_assoc] using ih
  | bangA1R Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, h3Meet_assoc] using ih
  | bangA2L Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, ← h3Meet_assoc] using ih
  | bangA2M Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, ← h3Meet_assoc] using ih
  | bangA2R Θ C _ _ ih => simpa [evalH3Struct, evalH3Tree, ← h3Meet_assoc] using ih

/-- Countermodel valuation `v : Fin 4 → Fin 3` (`p ↦ 1, q ↦ 0, r ↦ 1, s ↦ 0`) refuting the
additive-zero counterexamples in `AcLLZero`. -/
def schellinxVal : Fin 4 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0

omit [Preorder I] in
/-- Under `schellinxVal`, `schellinxAntecedent a (.atom 0) (.atom 1) (.atom 2) (.atom 3)`
evaluates to `2` while `.atom 2` evaluates to `1`. -/
theorem evalH3_schellinxAntecedent (a : I) :
    evalH3Struct schellinxVal
      (some (schellinxAntecedent a
        (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3))) = 2 ∧
      (IntFormZero.atom (I := I) (2 : Fin 4)).evalH3 schellinxVal = 1 :=
  ⟨rfl, rfl⟩

/-- The Schellinx–Kanovich–Kuznetsov–Nigam–Scedrov sequent over four distinct atoms is
unprovable in `AcLLZero sig` (even with `cut`) for every signature `sig` and label `a`. -/
theorem schellinx_not_provable_acllZero (sig : SDML I) (a : I) :
    ¬ AcLLZero sig
        (some (schellinxAntecedent a
          (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3)))
        (.atom 2) := by
  intro h
  have hs := h.evalH3_sound schellinxVal
  obtain ⟨hL, hR⟩ := evalH3_schellinxAntecedent a
  rw [hL, hR] at hs
  exact absurd hs (by decide)

/-- Cut-free unprovability corollary for `schellinxAntecedent` in `AcLLZeroCutFree`. -/
theorem schellinx_not_provable_acllZeroCutFree (sig : SDML I) (a : I) :
    ¬ AcLLZeroCutFree sig
        (some (schellinxAntecedent a
          (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3)))
        (.atom 2) :=
  fun h => schellinx_not_provable_acllZero sig a h.toAcLLZero

/-- The subexponential-free companion sequent over four distinct atoms is unprovable in
`AcLLZero sig` (even with `cut`) for every signature `sig`. -/
theorem cnlZero_not_provable_acllZero (sig : SDML I) :
    ¬ AcLLZero sig
        (some (cnlZeroAntecedent (I := I)
          (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3)))
        (.atom 2) := by
  intro h
  have hs := h.evalH3_sound schellinxVal
  have hL : evalH3Struct schellinxVal
      (some (cnlZeroAntecedent (I := I)
        (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3))) = 2 := rfl
  have hR : (IntFormZero.atom (I := I) (2 : Fin 4)).evalH3 schellinxVal = 1 := rfl
  rw [hL, hR] at hs
  exact absurd hs (by decide)

/-- Incompleteness of `AcLLZero` witnessed directly by the
Schellinx–Kanovich–Kuznetsov–Nigam–Scedrov sequent whenever `SubexpAxiom.A1 ∈ sig.f a`. -/
theorem acllZero_incomplete_schellinx (sig : SDML I) {a : I} (ha : SubexpAxiom.A1 ∈ sig.f a) :
    CacLLCutFree sig
      (translatedSequentZero
        (some (schellinxAntecedent a
          (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3)))
        (.atom 2)) ∧
    ¬ AcLLZero sig
      (some (schellinxAntecedent a
        (.atom (0 : Fin 4)) (.atom 1) (.atom 2) (.atom 3)))
      (.atom 2) :=
  ⟨schellinx_translation_provable sig ha _ _ _ _, schellinx_not_provable_acllZero sig a⟩

/-- Incompleteness of `AcLLZero` with respect to `CacLLCutFree` for every `SDML` signature
`sig : SDML I`: there exists an extended intuitionistic sequent `Γ ⇒ C` over four atomic
propositions whose classical translation is cut-free provable in `CacLLCutFree sig`, yet `Γ ⇒ C`
is not provable in `AcLLZero sig` (even with `cut`). -/
theorem acllZero_incomplete (sig : SDML I) :
    ∃ (Γ : Struct (IntFormZero I (Fin 4))) (C : IntFormZero I (Fin 4)),
      CacLLCutFree sig (translatedSequentZero Γ C) ∧ ¬ AcLLZero sig Γ C :=
  ⟨some (cnlZeroAntecedent (.atom 0) (.atom 1) (.atom 2) (.atom 3)), .atom 2,
    cnlZero_translation_provable sig _ _ _ _, cnlZero_not_provable_acllZero sig⟩

end HeytingSoundness

end Papers.arxiv_2307_03059
