module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v1),
   https://arxiv.org/abs/2307.03059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03059.Intuitionistic

/-!
# Formula Counter and Intuitionistic Polarization

Integer-valued formula and structure counters ($\natural$), counter values on positively and
negatively translated intuitionistic formulas, counter-based disjointness of positive and
negative translations, intuitionistic polarization of classical sequents, the sharp upper-bound
invariant and all-negative unprovability theorem across
$\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$, exact equality and polarization on
$\top/\mathbf{0}$-free sequents, and canonical uniqueness modulo top-level structural
equivalence, from Section 3 of Eben Blaisdell, Max I. Kanovich, Stepan L. Kuznetsov, Elaine
Pimentel, and Andre Scedrov, *"Explorations in Subexponential non-associative non-commutative
Linear Logic (extended version)"* (`arXiv:2307.03059v1`). Proven under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.ClassForm.ctr`, `Papers.arxiv_2307_03059.ctrTree`,
  `Papers.arxiv_2307_03059.ctrStruct`: integer counter $\natural$ on classical formulas,
  non-empty binary tree structures, and possibly empty structures.
- `Papers.arxiv_2307_03059.ctr_trans`, `Papers.arxiv_2307_03059.ctr_ntrans`,
  `Papers.arxiv_2307_03059.ctrTree_ntransTree`,
  `Papers.arxiv_2307_03059.ctrStruct_ntransStruct`,
  `Papers.arxiv_2307_03059.trans_ne_ntrans_of_ctr`: counter evaluation on $\widehat{C}$ (`0`)
  and $\widehat{C}^\perp$ (`1`) and counter-based disjointness $\widehat{A} \neq \widehat{B}^\perp$.
- `Papers.arxiv_2307_03059.IsTransLeaf`, `Papers.arxiv_2307_03059.IsNtransLeaf`,
  `Papers.arxiv_2307_03059.IsIntTranslated`, `Papers.arxiv_2307_03059.AllIntTranslated`,
  `Papers.arxiv_2307_03059.IsIntPolarizable`,
  `Papers.arxiv_2307_03059.isIntPolarizable_iff_ctr`: translated-leaf predicates,
  intuitionistically polarizable sequents, and their exact counter characterization
  $\natural(\Gamma) = n - 1$.
- `Papers.arxiv_2307_03059.polarization_top_counterexample`: genuine counterexample
  $\Rightarrow (p, \top) = (\widehat{p}, \widehat{\top})$ to exact counter equality and
  polarization in the presence of the additive unit $\top$.
- `Papers.arxiv_2307_03059.ctrTree_le_leafCount_sub_one`,
  `Papers.arxiv_2307_03059.not_cacllCutFree_all_ntrans`,
  `Papers.arxiv_2307_03059.not_cacllCutFree_ntransTree`,
  `Papers.arxiv_2307_03059.not_cacllCutFree_mergeRight_ntrans`: unconditional counter upper
  bound $\natural(\Gamma) \le n - 1$ for cut-free provable translated sequents and unprovability
  of any sequent with exclusively negatively translated leaves.
- `Papers.arxiv_2307_03059.IntForm.TopFree`,
  `Papers.arxiv_2307_03059.ClassForm.TopZeroFree`,
  `Papers.arxiv_2307_03059.ctrTree_eq_leafCount_sub_one_of_topZeroFree`,
  `Papers.arxiv_2307_03059.isIntPolarizable_of_cacllCutFree_of_topZeroFree`: exact counter
  equality $\natural(\Gamma) = n - 1$ and intuitionistic polarization on $\top/\mathbf{0}$-free
  sequents.
- `Papers.arxiv_2307_03059.polarizable_unique_ntrans_trans`,
  `Papers.arxiv_2307_03059.translatedSequent_structEquiv_iff`,
  `Papers.arxiv_2307_03059.exists_ntransCtx_of_structEquiv_translatedSequent`: canonical
  uniqueness of $(\widehat{\Delta}^\perp, \widehat{C})$ modulo top-level structural equivalence.

## Source correspondence

- Section 3, Definition (`classical-AMSLO23-arxiv.tex`, lines 998–1016): `ClassForm.ctr`,
  `ctrTree`, `ctrStruct`, `ctrTree_eq_sum_leaves`.
- Section 3, Lemma 3.2 (`classical-AMSLO23-arxiv.tex`, lines 1020–1022): `ctr_trans`,
  `ctr_ntrans`, `ctrTree_ntransTree`, `ctrStruct_ntransStruct`.
- Section 3, Corollary 3.1 (`classical-AMSLO23-arxiv.tex`, lines 1026–1028):
  `trans_ne_ntrans_of_ctr`.
- Section 3, Lemma 3.3 (`classical-AMSLO23-arxiv.tex`, lines 1030–1032) & Appendix D
  (`appendices.tex`, lines 832–846): `ctrTree_le_leafCount_sub_one`,
  `not_cacllCutFree_all_ntrans`, `not_cacllCutFree_ntransTree`,
  `not_cacllCutFree_mergeRight_ntrans`, `ctrTree_eq_leafCount_sub_one_of_topZeroFree`.
- Section 3, Definition & Lemma 3.4 (`classical-AMSLO23-arxiv.tex`, lines 1036–1045):
  `IsIntPolarizable`, `isIntPolarizable_iff_ctr`, `exists_trans_leaf_of_cacllCutFree`,
  `isIntPolarizable_of_cacllCutFree_of_topZeroFree`.
- Section 3, Remark 3.1 (`classical-AMSLO23-arxiv.tex`, lines 1047–1049):
  `polarizable_unique_ntrans_trans`, `translatedSequent_structEquiv_iff`.

## Formalization Notes

In `arXiv:2307.03059v1`, Section 3 (`classical-AMSLO23-arxiv.tex`, lines 998–1016) defines the
formula counter $\natural(A)$ on atoms, coatoms, $\mathbf{1}$, $\bot$, $\parr$, $\otimes$,
$\oplus$, $\with$, $?^i$, and $!^i$, omitting explicit clauses for $\top$ and $\mathbf{0}$ even
though $\top$ belongs to the grammar of both $\mathsf{CacLL}_\Sigma$ (line 146) and
$\mathsf{acLL}_\Sigma$ (line 664) with $\widehat{\top} = \top$ and
$\widehat{\top}^\perp = \mathbf{0}$. Lemma 3.2 (lines 1020–1022), asserting
$\natural(\widehat{C}) = 0$ and $\natural(\widehat{C}^\perp) = 1$ for every
$\mathsf{acLL}_\Sigma$ formula $C$, uniquely determines $\natural(\top) = 0$ and
$\natural(\mathbf{0}) = 1$.

Further, Lemma 3.3 (lines 1030–1032) and Lemma 3.4 (lines 1040–1045) state that for every
provable sequent $\Rightarrow \Gamma$ of $n$ formulas all of the form $\widehat{C}$ or
$\widehat{C}^\perp$, one has $\sum_{A \in \Gamma} \natural(A) = n - 1$ and $\Gamma$ is
intuitionistically polarizable (contains a unique formula of the form $\widehat{C}$). Because
the $(\top)$ axiom $\Rightarrow \Gamma\{\top\}$ permits arbitrary side formulas in
$\Gamma\{\cdot\}$, the two-formula sequent $\Rightarrow (p, \top) = (\widehat{p}, \widehat{\top})$
is cut-free provable for every signature $\Sigma$, yet satisfies
$\natural((p, \top)) = 0 + 0 = 0 \neq 2 - 1 = 1$ and contains two positively translated formulas
(`polarization_top_counterexample`). Unconditionally across all formulas (including $\top$ and
$\mathbf{0}$), cut-free provability implies the sharp upper bound $\natural(\Gamma) \le n - 1$
(`ctrTree_le_leafCount_sub_one`), which suffices unconditionally for the all-negative
unprovability step used in Appendix D (`not_cacllCutFree_mergeRight_ntrans`); when no formula in
$\Gamma$ contains $\top$ or $\mathbf{0}$ (`ClassForm.TopZeroFree`), $(\top)$ cannot apply and
the exact equality $\natural(\Gamma) = n - 1$ and `IsIntPolarizable Γ` hold
(`ctrTree_eq_leafCount_sub_one_of_topZeroFree`,
`isIntPolarizable_of_cacllCutFree_of_topZeroFree`).
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Formula and Structure Counter -/

namespace ClassForm

variable {I At : Type*}

/-- Integer counter $\natural(F)$ on classical formulas, assigning `0` to positive atoms and units
(`atom`, `one`, `top`), `1` to negative coatoms and units (`coatom`, `bot`, `zero`), `A.ctr +
B.ctr - 1` to `parr A B`, `A.ctr + B.ctr` to `tensor A B`, `A.ctr` to additive binary connectives,
and preserving the counter across subexponential modalities. -/
def ctr : ClassForm I At → ℤ
  | atom _ => 0
  | coatom _ => 1
  | one => 0
  | bot => 1
  | top => 0
  | zero => 1
  | parr A B => A.ctr + B.ctr - 1
  | tensor A B => A.ctr + B.ctr
  | oplus A _ => A.ctr
  | amp A _ => A.ctr
  | quest _ A => A.ctr
  | bang _ A => A.ctr

@[simp] theorem ctr_atom (p : At) : (atom p : ClassForm I At).ctr = 0 := by rfl
@[simp] theorem ctr_coatom (p : At) : (coatom p : ClassForm I At).ctr = 1 := by rfl
@[simp] theorem ctr_one : (one : ClassForm I At).ctr = 0 := by rfl
@[simp] theorem ctr_bot : (bot : ClassForm I At).ctr = 1 := by rfl
@[simp] theorem ctr_top : (top : ClassForm I At).ctr = 0 := by rfl
@[simp] theorem ctr_zero : (zero : ClassForm I At).ctr = 1 := by rfl
@[simp] theorem ctr_parr (A B : ClassForm I At) :
    (parr A B).ctr = A.ctr + B.ctr - 1 := by rfl
@[simp] theorem ctr_tensor (A B : ClassForm I At) :
    (tensor A B).ctr = A.ctr + B.ctr := by rfl
@[simp] theorem ctr_oplus (A B : ClassForm I At) : (oplus A B).ctr = A.ctr := by rfl
@[simp] theorem ctr_amp (A B : ClassForm I At) : (amp A B).ctr = A.ctr := by rfl
@[simp] theorem ctr_quest (i : I) (A : ClassForm I At) : (quest i A).ctr = A.ctr := by rfl
@[simp] theorem ctr_bang (i : I) (A : ClassForm I At) : (bang i A).ctr = A.ctr := by rfl

/-- Tight negation reflects the formula counter around `1`: `(F.neg).ctr = 1 - F.ctr`. -/
@[simp] theorem ctr_neg (F : ClassForm I At) : F.neg.ctr = 1 - F.ctr := by
  induction F <;> simp [*] <;> omega

end ClassForm

/-- Integer counter $\natural(\Gamma)$ extended additively to non-empty classical structures. -/
def ctrTree {I At : Type*} : BinTree (ClassForm I At) → ℤ
  | .leaf A => A.ctr
  | .node l r => ctrTree l + ctrTree r

/-- Integer counter $\natural(s)$ extended to possibly empty classical structures
(`0` on `none`). -/
def ctrStruct {I At : Type*} : Struct (ClassForm I At) → ℤ
  | none => 0
  | some t => ctrTree t

section CounterAPI

variable {I At : Type*}

@[simp] theorem ctrTree_leaf (A : ClassForm I At) : ctrTree (.leaf A) = A.ctr := by rfl

@[simp] theorem ctrTree_node (l r : BinTree (ClassForm I At)) :
    ctrTree (.node l r) = ctrTree l + ctrTree r := by rfl

@[simp] theorem ctrTree_rev (Γ : BinTree (ClassForm I At)) : ctrTree Γ.rev = ctrTree Γ := by
  induction Γ <;> simp [*]; omega

/-- Equivalence between the tree-recursive counter `ctrTree Γ` and the sum of `ClassForm.ctr`
across `Γ.leaves`. -/
theorem ctrTree_eq_sum_leaves (Γ : BinTree (ClassForm I At)) :
    ctrTree Γ = (Γ.leaves.map ClassForm.ctr).sum := by
  induction Γ <;> simp [*]

@[simp] theorem ctrStruct_none : ctrStruct (I := I) (At := At) none = 0 := by rfl

@[simp] theorem ctrStruct_empty : ctrStruct (I := I) (At := At) Struct.empty = 0 := by
  have h : (Struct.empty : Struct (ClassForm I At)) = none :=
    (Struct.leafCount_eq_zero_iff _).mp Struct.leafCount_empty
  rw [h]
  rfl

@[simp] theorem ctrStruct_some (Γ : BinTree (ClassForm I At)) :
    ctrStruct (some Γ) = ctrTree Γ := by rfl

@[simp] theorem ctrStruct_single (A : ClassForm I At) :
    ctrStruct (Struct.single A) = A.ctr := by
  have h : Struct.single A = some (.leaf A) := by
    have h1 := Struct.leaves_single A
    cases hs : Struct.single A with
    | none => simp [hs] at h1
    | some t =>
      rw [hs, Struct.leaves_some] at h1
      cases t with
      | leaf b =>
        simp only [BinTree.leaves_leaf, List.cons.injEq, and_true] at h1
        exact congrArg (fun x => some (BinTree.leaf x)) h1
      | node l r =>
        have hlen := congrArg List.length h1
        have hl := l.leafCount_pos
        have hr := r.leafCount_pos
        simp only [BinTree.leaves_node, List.length_append, BinTree.length_leaves,
          List.length_singleton] at hlen
        omega
  rw [h, ctrStruct_some, ctrTree_leaf]

@[simp] theorem ctrStruct_merge (s₁ s₂ : Struct (ClassForm I At)) :
    ctrStruct (Struct.merge s₁ s₂) = ctrStruct s₁ + ctrStruct s₂ := by
  cases s₁ <;> cases s₂ <;> simp

@[simp] theorem ctrTree_mergeRight (s : Struct (ClassForm I At))
    (t : BinTree (ClassForm I At)) :
    ctrTree (Struct.mergeRight s t) = ctrStruct s + ctrTree t := by
  cases s <;> simp

@[simp] theorem ctrTree_mergeLeft (t : BinTree (ClassForm I At))
    (s : Struct (ClassForm I At)) :
    ctrTree (Struct.mergeLeft t s) = ctrTree t + ctrStruct s := by
  cases s <;> simp

@[simp] theorem ctrStruct_rev (s : Struct (ClassForm I At)) :
    ctrStruct (Struct.rev s) = ctrStruct s := by
  cases s <;> simp

@[simp] theorem ctrTree_fill (Θ : Ctx (ClassForm I At)) (t : BinTree (ClassForm I At)) :
    ctrTree (Θ.fill t) = ctrStruct (Θ.fillStruct none) + ctrTree t := by
  induction Θ with
  | hole => simp
  | left c r ih =>
    simp only [Ctx.fill_left, ctrTree_node, Ctx.fillStruct_left, ctrStruct_merge,
      ctrStruct_some, ih]
    omega
  | right l c ih =>
    simp only [Ctx.fill_right, ctrTree_node, Ctx.fillStruct_right, ctrStruct_merge,
      ctrStruct_some, ih]
    omega

theorem ctrStruct_fillStruct (Θ : Ctx (ClassForm I At)) (s : Struct (ClassForm I At)) :
    ctrStruct (Θ.fillStruct s) = ctrStruct (Θ.fillStruct none) + ctrStruct s := by
  cases s with
  | none => simp
  | some t => simp

/-- Top-level structural equivalence preserves `ctrTree`. -/
theorem StructEquiv.ctrTree_eq {Γ Δ : BinTree (ClassForm I At)} (h : StructEquiv Γ Δ) :
    ctrTree Γ = ctrTree Δ := by
  induction h <;> simp [*] <;> omega

end CounterAPI

/-! ### Counter Evaluation on Translated Formulas and Structures -/

section TranslationCounter

variable {I At : Type*}

/-- Every positively translated intuitionistic formula has counter `0`. -/
@[simp] theorem ctr_trans (C : IntForm I At) : C.trans.ctr = 0 := by
  have hnt : ∀ X : IntForm I At, X.ntrans.ctr = 1 - X.trans.ctr := fun X => by
    rw [IntForm.ntrans_def, ClassForm.ctr_neg]
  induction C <;> simp_all

/-- Every negatively translated intuitionistic formula has counter `1`. -/
@[simp] theorem ctr_ntrans (C : IntForm I At) : C.ntrans.ctr = 1 := by
  rw [IntForm.ntrans_def, ClassForm.ctr_neg, ctr_trans]
  rfl

/-- Counter of a negatively translated non-empty intuitionistic tree equals its leaf count. -/
@[simp] theorem ctrTree_ntransTree (Γ : BinTree (IntForm I At)) :
    ctrTree (ntransTree Γ) = (Γ.leafCount : ℤ) := by
  induction Γ <;> simp [*]; omega

/-- Counter of a negatively translated intuitionistic structure equals its leaf count. -/
@[simp] theorem ctrStruct_ntransStruct (Γ : Struct (IntForm I At)) :
    ctrStruct (ntransStruct Γ) = (Struct.leafCount Γ : ℤ) := by
  cases Γ <;> simp

/-- Counter of a translated sequent $(\widehat{\Gamma}^\perp, \widehat{C})$ equals the antecedent
leaf count. -/
@[simp] theorem ctrTree_translatedSequent (Γ : Struct (IntForm I At)) (C : IntForm I At) :
    ctrTree (translatedSequent Γ C) = (Struct.leafCount Γ : ℤ) := by
  simp [translatedSequent_def]

/-- Counter-based proof that no classical formula is simultaneously of the form $\widehat{A}$ and
$\widehat{B}^\perp$. -/
theorem trans_ne_ntrans_of_ctr (A B : IntForm I At) : A.trans ≠ B.ntrans := by
  intro h
  have hctr := congrArg ClassForm.ctr h
  simp only [ctr_trans, ctr_ntrans] at hctr
  omega

end TranslationCounter

/-! ### Translated-Leaf Predicates and Intuitionistic Polarization -/

/-- Predicate asserting that `F` is a positively translated intuitionistic formula $\widehat{C}$. -/
def IsTransLeaf {I At : Type*} (F : ClassForm I At) : Prop :=
  ∃ C : IntForm I At, F = C.trans

/-- Predicate asserting that `F` is a negatively translated intuitionistic formula
$\widehat{C}^\perp$. -/
def IsNtransLeaf {I At : Type*} (F : ClassForm I At) : Prop :=
  ∃ C : IntForm I At, F = C.ntrans

/-- Predicate asserting that `F` is either positively or negatively translated from an
intuitionistic formula. -/
def IsIntTranslated {I At : Type*} (F : ClassForm I At) : Prop :=
  IsTransLeaf F ∨ IsNtransLeaf F

/-- Predicate asserting that every leaf of a classical structure `Γ` is of the form $\widehat{C}$ or
$\widehat{C}^\perp$. -/
def AllIntTranslated {I At : Type*} (Γ : BinTree (ClassForm I At)) : Prop :=
  ∀ F ∈ Γ.leaves, IsIntTranslated F

/-- Predicate asserting that `Γ` is intuitionistically polarizable: `Γ` decomposes as
`Θ.fill (.leaf C.trans)` with a single positive occurrence $\widehat{C}$ and every remaining leaf of
`Θ` of the form $\widehat{D}^\perp$. -/
def IsIntPolarizable {I At : Type*} (Γ : BinTree (ClassForm I At)) : Prop :=
  ∃ Θ : Ctx (ClassForm I At), ∃ C : IntForm I At,
    Γ = Θ.fill (.leaf C.trans) ∧
      ∀ F ∈ Struct.leaves (Θ.fillStruct none), IsNtransLeaf F

section StructuralLeafHelpers

variable {α : Type*}

private theorem leafCount_mergeRight (s : Struct α) (t : BinTree α) :
    (Struct.mergeRight s t).leafCount = Struct.leafCount s + t.leafCount := by
  cases s <;> simp

private theorem leafCount_mergeLeft (t : BinTree α) (s : Struct α) :
    (Struct.mergeLeft t s).leafCount = t.leafCount + Struct.leafCount s := by
  cases s <;> simp

private theorem leafCount_fill (Θ : Ctx α) (t : BinTree α) :
    (Θ.fill t).leafCount = Struct.leafCount (Θ.fillStruct none) + t.leafCount := by
  induction Θ with
  | hole => simp
  | left c r ih =>
    simp only [Ctx.fill_left, BinTree.leafCount_node, Ctx.fillStruct_left,
      Struct.leafCount_merge, Struct.leafCount_some, ih]
    omega
  | right l c ih =>
    simp only [Ctx.fill_right, BinTree.leafCount_node, Ctx.fillStruct_right,
      Struct.leafCount_merge, Struct.leafCount_some, ih]
    omega

private theorem mem_leaves_mergeRight_iff (s : Struct α) (t : BinTree α) (x : α) :
    x ∈ (Struct.mergeRight s t).leaves ↔ x ∈ Struct.leaves s ∨ x ∈ t.leaves := by
  cases s <;> simp

private theorem mem_leaves_mergeLeft_iff (t : BinTree α) (s : Struct α) (x : α) :
    x ∈ (Struct.mergeLeft t s).leaves ↔ x ∈ t.leaves ∨ x ∈ Struct.leaves s := by
  cases s <;> simp

private theorem mem_leaves_fill_iff (Θ : Ctx α) (t : BinTree α) (x : α) :
    x ∈ (Θ.fill t).leaves ↔ x ∈ Struct.leaves (Θ.fillStruct none) ∨ x ∈ t.leaves := by
  induction Θ with
  | hole => simp
  | left c r ih =>
    simp only [Ctx.fill_left, BinTree.leaves_node, List.mem_append, Ctx.fillStruct_left,
      Struct.leaves_merge, Struct.leaves_some, ih]
    grind
  | right l c ih =>
    simp only [Ctx.fill_right, BinTree.leaves_node, List.mem_append, Ctx.fillStruct_right,
      Struct.leaves_merge, Struct.leaves_some, ih]
    grind

private theorem mem_leaves_plugKeep_of_hasKeep {K : ContractCtx α} (hk : K.hasKeep = true)
    (Δ : BinTree α) {x : α} (hx : x ∈ Δ.leaves) :
    x ∈ Struct.leaves (K.plugKeep Δ) := by
  induction K with
  | keep => simpa using hx
  | drop => simp at hk
  | leaf _ => simp at hk
  | node l r ihl ihr =>
    simp only [ContractCtx.hasKeep_node, Bool.or_eq_true] at hk
    simp only [ContractCtx.plugKeep_node, Struct.leaves_merge, List.mem_append]
    exact hk.elim (fun hl => Or.inl (ihl hl)) (fun hr => Or.inr (ihr hr))

private theorem mem_leaves_plugBothTree_or (K : ContractCtx α) (Δ : BinTree α) {x : α}
    (hx : x ∈ (K.plugBothTree Δ).leaves) :
    x ∈ Struct.leaves (K.plugKeep Δ) ∨ x ∈ Δ.leaves := by
  induction K with
  | keep => exact Or.inl (by simpa using hx)
  | drop => exact Or.inr (by simpa using hx)
  | leaf a => exact Or.inl (by simpa using hx)
  | node l r ihl ihr =>
    simp only [ContractCtx.plugBothTree_node, BinTree.leaves_node, List.mem_append] at hx
    simp only [ContractCtx.plugKeep_node, Struct.leaves_merge, List.mem_append]
    rcases hx with hxl | hxr
    · exact (ihl hxl).elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact (ihr hxr).elim (fun h => Or.inl (Or.inr h)) Or.inr

private theorem mem_leaves_plugKeep_of_plugBothTree {K : ContractCtx α} (hk : K.hasKeep = true)
    {Δ Γ' : BinTree α} (hplug : K.plugKeep Δ = some Γ') {x : α}
    (hx : x ∈ (K.plugBothTree Δ).leaves) :
    x ∈ Γ'.leaves := by
  have hor := mem_leaves_plugBothTree_or K Δ hx
  have hmem : x ∈ Struct.leaves (K.plugKeep Δ) :=
    hor.elim id (mem_leaves_plugKeep_of_hasKeep hk Δ)
  simpa [hplug] using hmem

end StructuralLeafHelpers

section PolarizationAPI

variable {I At : Type*}

theorem isTransLeaf_iff (F : ClassForm I At) :
    IsTransLeaf F ↔ ∃ C : IntForm I At, F = C.trans := by rfl

theorem isNtransLeaf_iff (F : ClassForm I At) :
    IsNtransLeaf F ↔ ∃ C : IntForm I At, F = C.ntrans := by rfl

theorem isIntTranslated_iff (F : ClassForm I At) :
    IsIntTranslated F ↔ IsTransLeaf F ∨ IsNtransLeaf F := by rfl

theorem allIntTranslated_iff (Γ : BinTree (ClassForm I At)) :
    AllIntTranslated Γ ↔ ∀ F ∈ Γ.leaves, IsIntTranslated F := by rfl

theorem isIntPolarizable_iff (Γ : BinTree (ClassForm I At)) :
    IsIntPolarizable Γ ↔ ∃ Θ : Ctx (ClassForm I At), ∃ C : IntForm I At,
      Γ = Θ.fill (.leaf C.trans) ∧
        ∀ F ∈ Struct.leaves (Θ.fillStruct none), IsNtransLeaf F := by rfl

@[simp] theorem isTransLeaf_trans (C : IntForm I At) : IsTransLeaf C.trans := ⟨C, rfl⟩
@[simp] theorem isNtransLeaf_ntrans (C : IntForm I At) : IsNtransLeaf C.ntrans := ⟨C, rfl⟩

@[simp] theorem not_isNtransLeaf_trans (C : IntForm I At) : ¬ IsNtransLeaf C.trans := by
  rintro ⟨B, h⟩
  exact trans_ne_ntrans_of_ctr C B h

@[simp] theorem not_isTransLeaf_ntrans (C : IntForm I At) : ¬ IsTransLeaf C.ntrans := by
  rintro ⟨A, h⟩
  exact trans_ne_ntrans_of_ctr A C h.symm

theorem IsTransLeaf.not_isNtransLeaf {F : ClassForm I At} (h : IsTransLeaf F) :
    ¬ IsNtransLeaf F := by
  rcases h with ⟨C, rfl⟩
  exact not_isNtransLeaf_trans C

theorem IsNtransLeaf.not_isTransLeaf {F : ClassForm I At} (h : IsNtransLeaf F) :
    ¬ IsTransLeaf F := fun ht => ht.not_isNtransLeaf h

theorem IsTransLeaf.ctr_eq {F : ClassForm I At} (h : IsTransLeaf F) : F.ctr = 0 := by
  rcases h with ⟨C, rfl⟩
  exact ctr_trans C

theorem IsNtransLeaf.ctr_eq {F : ClassForm I At} (h : IsNtransLeaf F) : F.ctr = 1 := by
  rcases h with ⟨C, rfl⟩
  exact ctr_ntrans C

theorem IsTransLeaf.isIntTranslated {F : ClassForm I At} (h : IsTransLeaf F) :
    IsIntTranslated F := Or.inl h

theorem IsNtransLeaf.isIntTranslated {F : ClassForm I At} (h : IsNtransLeaf F) :
    IsIntTranslated F := Or.inr h

@[simp] theorem isTransLeaf_neg_iff {F : ClassForm I At} :
    IsTransLeaf F.neg ↔ IsNtransLeaf F := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C, by rw [← ClassForm.neg_neg F, h, IntForm.neg_trans]⟩
  · rintro ⟨C, rfl⟩
    exact ⟨C, IntForm.neg_ntrans C⟩

@[simp] theorem isNtransLeaf_neg_iff {F : ClassForm I At} :
    IsNtransLeaf F.neg ↔ IsTransLeaf F := by
  rw [← isTransLeaf_neg_iff, ClassForm.neg_neg]

@[simp] theorem isIntTranslated_neg_iff {F : ClassForm I At} :
    IsIntTranslated F.neg ↔ IsIntTranslated F := by
  simp [IsIntTranslated, or_comm]

@[simp] theorem not_isTransLeaf_quest (i : I) (F : ClassForm I At) :
    ¬ IsTransLeaf (.quest i F) := by
  rintro ⟨C, h⟩
  cases C <;> simp at h

@[simp] theorem not_isNtransLeaf_bang (i : I) (F : ClassForm I At) :
    ¬ IsNtransLeaf (.bang i F) := by
  rintro ⟨C, h⟩
  cases C <;> simp at h

theorem isNtransLeaf_of_isIntTranslated_quest {i : I} {F : ClassForm I At}
    (h : IsIntTranslated (.quest i F)) : IsNtransLeaf (.quest i F) :=
  h.elim (fun ht => (not_isTransLeaf_quest i F ht).elim) id

private theorem isIntTranslated_parr_inv {F G : ClassForm I At}
    (h : IsIntTranslated (.parr F G)) : IsIntTranslated F ∧ IsIntTranslated G := by
  rcases h with ⟨C, hC⟩ | ⟨C, hC⟩ <;> cases C <;> simp_all [IsIntTranslated]

private theorem isIntTranslated_tensor_inv {F G : ClassForm I At}
    (h : IsIntTranslated (.tensor F G)) : IsIntTranslated F ∧ IsIntTranslated G := by
  rcases h with ⟨C, hC⟩ | ⟨C, hC⟩ <;> cases C <;> simp_all [IsIntTranslated]

private theorem isIntTranslated_oplus_inv {F₁ F₂ : ClassForm I At}
    (h : IsIntTranslated (.oplus F₁ F₂)) :
    IsIntTranslated F₁ ∧ IsIntTranslated F₂ ∧ F₁.ctr = F₂.ctr := by
  rcases h with ⟨C, hC⟩ | ⟨C, hC⟩ <;> cases C <;> simp_all [IsIntTranslated]

private theorem isIntTranslated_amp_inv {F₁ F₂ : ClassForm I At}
    (h : IsIntTranslated (.amp F₁ F₂)) :
    IsIntTranslated F₁ ∧ IsIntTranslated F₂ ∧ F₁.ctr = F₂.ctr := by
  rcases h with ⟨C, hC⟩ | ⟨C, hC⟩ <;> cases C <;> simp_all [IsIntTranslated]

private theorem isIntTranslated_bang_inv {i : I} {F : ClassForm I At}
    (h : IsIntTranslated (.bang i F)) : IsTransLeaf F := by
  rcases h with ⟨C, hC⟩ | hn
  · cases C <;> simp_all
  · exact (not_isNtransLeaf_bang i F hn).elim

private theorem isIntTranslated_quest_inv {i : I} {F : ClassForm I At}
    (h : IsIntTranslated (.quest i F)) : IsNtransLeaf F := by
  rcases h with ht | ⟨C, hC⟩
  · exact (not_isTransLeaf_quest i F ht).elim
  · cases C <;> simp_all

theorem StructEquiv.allIntTranslated_iff {Γ Δ : BinTree (ClassForm I At)} (h : StructEquiv Γ Δ) :
    AllIntTranslated Γ ↔ AllIntTranslated Δ := by
  simp only [AllIntTranslated, h.mem_leaves_iff]

private theorem ctr_bounds_of_isIntTranslated {F : ClassForm I At} (h : IsIntTranslated F) :
    0 ≤ F.ctr ∧ F.ctr ≤ 1 := by
  rcases h with ht | hn
  · simp [ht.ctr_eq]
  · simp [hn.ctr_eq]

private theorem ctrTree_le_leafCount_of_allIntTranslated {Γ : BinTree (ClassForm I At)}
    (h : AllIntTranslated Γ) : ctrTree Γ ≤ (Γ.leafCount : ℤ) := by
  induction Γ with
  | leaf F =>
    have hb := ctr_bounds_of_isIntTranslated (h F (by simp))
    simpa using hb.2
  | node l r ihl ihr =>
    have hl := ihl (fun F hF => h F (by simp [hF]))
    have hr := ihr (fun F hF => h F (by simp [hF]))
    simp only [ctrTree_node, BinTree.leafCount_node]
    omega

private theorem ctrStruct_le_leafCount_of_allIntTranslated {s : Struct (ClassForm I At)}
    (h : ∀ F ∈ Struct.leaves s, IsIntTranslated F) :
    ctrStruct s ≤ (Struct.leafCount s : ℤ) := by
  cases s with
  | none => simp
  | some t =>
    simpa using ctrTree_le_leafCount_of_allIntTranslated (fun F hF => h F (by simpa using hF))

private theorem ctrTree_eq_leafCount_of_all_ntrans {Γ : BinTree (ClassForm I At)}
    (h : ∀ F ∈ Γ.leaves, IsNtransLeaf F) : ctrTree Γ = (Γ.leafCount : ℤ) := by
  induction Γ with
  | leaf F => simpa using (h F (by simp)).ctr_eq
  | node l r ihl ihr =>
    have hl := ihl (fun F hF => h F (by simp [hF]))
    have hr := ihr (fun F hF => h F (by simp [hF]))
    simp only [ctrTree_node, BinTree.leafCount_node]
    omega

private theorem ctrStruct_eq_leafCount_of_all_ntrans {s : Struct (ClassForm I At)}
    (h : ∀ F ∈ Struct.leaves s, IsNtransLeaf F) : ctrStruct s = (Struct.leafCount s : ℤ) := by
  cases s with
  | none => simp
  | some t =>
    simpa using ctrTree_eq_leafCount_of_all_ntrans (fun F hF => h F (by simpa using hF))

private theorem all_ntrans_of_ctrTree_eq_leafCount {Γ : BinTree (ClassForm I At)}
    (hAll : AllIntTranslated Γ) (hctr : ctrTree Γ = (Γ.leafCount : ℤ)) :
    ∀ F ∈ Γ.leaves, IsNtransLeaf F := by
  induction Γ with
  | leaf F =>
    intro G hG
    simp only [BinTree.leaves_leaf, List.mem_singleton] at hG
    rcases hG with rfl
    rcases hAll G (by simp) with ht | hn
    · simp [ht.ctr_eq] at hctr
    · exact hn
  | node l r ihl ihr =>
    have hlAll : AllIntTranslated l := fun F hF => hAll F (by simp [hF])
    have hrAll : AllIntTranslated r := fun F hF => hAll F (by simp [hF])
    have hlLe := ctrTree_le_leafCount_of_allIntTranslated hlAll
    have hrLe := ctrTree_le_leafCount_of_allIntTranslated hrAll
    simp only [ctrTree_node, BinTree.leafCount_node] at hctr
    intro F hF
    simp only [BinTree.leaves_node, List.mem_append] at hF
    exact hF.elim (ihl hlAll (by omega) F) (ihr hrAll (by omega) F)

private theorem ctrTree_plugBothTree_sub_leafCount (K : ContractCtx (ClassForm I At))
    {Δ : BinTree (ClassForm I At)} (hΔ : ctrTree Δ = (Δ.leafCount : ℤ)) :
    ctrTree (K.plugBothTree Δ) - ((K.plugBothTree Δ).leafCount : ℤ) =
      ctrStruct (K.plugKeep Δ) - (Struct.leafCount (K.plugKeep Δ) : ℤ) := by
  induction K with
  | keep => simp
  | drop => simp [hΔ]
  | leaf a => simp
  | node l r ihl ihr =>
    simp only [ContractCtx.plugBothTree_node, ctrTree_node, BinTree.leafCount_node,
      ContractCtx.plugKeep_node, ctrStruct_merge, Struct.leafCount_merge]
    omega

/-- Exact counter characterization of intuitionistic polarizability: a structure `Γ` has a single
positive leaf $\widehat{C}$ with all remaining leaves of the form $\widehat{D}^\perp$ if and only if
all leaves of `Γ` are translated intuitionistic formulas and $\natural(\Gamma) = n - 1$. -/
theorem isIntPolarizable_iff_ctr (Γ : BinTree (ClassForm I At)) :
    IsIntPolarizable Γ ↔ AllIntTranslated Γ ∧ ctrTree Γ = (Γ.leafCount : ℤ) - 1 := by
  constructor
  · rintro ⟨Θ, C, rfl, hN⟩
    refine ⟨?_, ?_⟩
    · intro F hF
      rw [mem_leaves_fill_iff] at hF
      rcases hF with hF | hF
      · exact (hN F hF).isIntTranslated
      · simp only [BinTree.leaves_leaf, List.mem_singleton] at hF
        exact hF ▸ (isTransLeaf_trans C).isIntTranslated
    · rw [ctrTree_fill, leafCount_fill, ctrStruct_eq_leafCount_of_all_ntrans hN]
      simp
  · rintro ⟨hAll, hctr⟩
    induction Γ with
    | leaf F =>
      rcases hAll F (by simp) with ⟨C, rfl⟩ | hn
      · exact ⟨.hole, C, by simp, by simp⟩
      · simp [hn.ctr_eq] at hctr
    | node l r ihl ihr =>
      have hlAll : AllIntTranslated l := fun F hF => hAll F (by simp [hF])
      have hrAll : AllIntTranslated r := fun F hF => hAll F (by simp [hF])
      have hlLe := ctrTree_le_leafCount_of_allIntTranslated hlAll
      have hrLe := ctrTree_le_leafCount_of_allIntTranslated hrAll
      simp only [ctrTree_node, BinTree.leafCount_node] at hctr
      by_cases hlr : ctrTree r = (r.leafCount : ℤ)
      · obtain ⟨Θl, C, rfl, hNl⟩ := ihl hlAll (by omega)
        have hNr := all_ntrans_of_ctrTree_eq_leafCount hrAll hlr
        refine ⟨.left Θl r, C, by simp, ?_⟩
        intro F hF
        simp only [Ctx.fillStruct_left, Struct.leaves_merge, Struct.leaves_some,
          List.mem_append] at hF
        exact hF.elim (hNl F) (hNr F)
      · have hll : ctrTree l = (l.leafCount : ℤ) := by omega
        obtain ⟨Θr, C, rfl, hNr⟩ := ihr hrAll (by omega)
        have hNl := all_ntrans_of_ctrTree_eq_leafCount hlAll hll
        refine ⟨.right l Θr, C, by simp, ?_⟩
        intro F hF
        simp only [Ctx.fillStruct_right, Struct.leaves_merge, Struct.leaves_some,
          List.mem_append] at hF
        exact hF.elim (hNl F) (hNr F)

/-- Top-level structural equivalence preserves intuitionistic polarizability. -/
theorem StructEquiv.isIntPolarizable_iff {Γ Δ : BinTree (ClassForm I At)} (h : StructEquiv Γ Δ) :
    IsIntPolarizable Γ ↔ IsIntPolarizable Δ := by
  rw [isIntPolarizable_iff_ctr, isIntPolarizable_iff_ctr, h.allIntTranslated_iff, h.ctrTree_eq,
    h.leafCount_eq]

/-- Every translated sequent $(\widehat{\Gamma}^\perp, \widehat{C})$ is intuitionistically
polarizable. -/
theorem isIntPolarizable_translatedSequent (Γ : Struct (IntForm I At)) (C : IntForm I At) :
    IsIntPolarizable (translatedSequent Γ C) := by
  cases Γ with
  | none => exact ⟨.hole, C, by simp, by simp⟩
  | some Δ =>
    refine ⟨.right (ntransTree Δ) .hole, C, by simp, ?_⟩
    intro F hF
    simp only [Ctx.fillStruct_right, Ctx.fillStruct_hole, Struct.merge_none_right,
      Struct.leaves_some, leaves_ntransTree, List.mem_map] at hF
    rcases hF with ⟨A, _, rfl⟩
    exact isNtransLeaf_ntrans A

end PolarizationAPI

/-! ### $\top/\mathbf{0}$-Free Predicates -/

/-- Predicate asserting that an intuitionistic formula contains no occurrence of $\top$. -/
def IntForm.TopFree {I At : Type*} : IntForm I At → Prop
  | .top => False
  | .atom _ | .one => True
  | .tensor A B | .impR A B | .amp A B | .oplus A B => A.TopFree ∧ B.TopFree
  | .impL B A => B.TopFree ∧ A.TopFree
  | .bang _ A => A.TopFree

/-- Predicate asserting that a classical formula contains no occurrence of $\top$ or
$\mathbf{0}$. -/
def ClassForm.TopZeroFree {I At : Type*} : ClassForm I At → Prop
  | .top | .zero => False
  | .atom _ | .coatom _ | .one | .bot => True
  | .tensor F G | .parr F G | .oplus F G | .amp F G => F.TopZeroFree ∧ G.TopZeroFree
  | .bang _ F | .quest _ F => F.TopZeroFree

section TopZeroFreeAPI

variable {I At : Type*}

@[simp] theorem IntForm.topFree_atom (p : At) : (IntForm.atom p : IntForm I At).TopFree := trivial
@[simp] theorem IntForm.topFree_one : (IntForm.one : IntForm I At).TopFree := trivial
@[simp] theorem IntForm.not_topFree_top : ¬ (IntForm.top : IntForm I At).TopFree := id
@[simp] theorem IntForm.topFree_tensor (A B : IntForm I At) :
    (IntForm.tensor A B).TopFree ↔ A.TopFree ∧ B.TopFree := by rfl
@[simp] theorem IntForm.topFree_impR (A B : IntForm I At) :
    (IntForm.impR A B).TopFree ↔ A.TopFree ∧ B.TopFree := by rfl
@[simp] theorem IntForm.topFree_impL (B A : IntForm I At) :
    (IntForm.impL B A).TopFree ↔ B.TopFree ∧ A.TopFree := by rfl
@[simp] theorem IntForm.topFree_amp (A B : IntForm I At) :
    (IntForm.amp A B).TopFree ↔ A.TopFree ∧ B.TopFree := by rfl
@[simp] theorem IntForm.topFree_oplus (A B : IntForm I At) :
    (IntForm.oplus A B).TopFree ↔ A.TopFree ∧ B.TopFree := by rfl
@[simp] theorem IntForm.topFree_bang (i : I) (A : IntForm I At) :
    (IntForm.bang i A).TopFree ↔ A.TopFree := by rfl

@[simp] theorem ClassForm.topZeroFree_atom (p : At) :
    (ClassForm.atom p : ClassForm I At).TopZeroFree := trivial
@[simp] theorem ClassForm.topZeroFree_coatom (p : At) :
    (ClassForm.coatom p : ClassForm I At).TopZeroFree := trivial
@[simp] theorem ClassForm.topZeroFree_one :
    (ClassForm.one : ClassForm I At).TopZeroFree := trivial
@[simp] theorem ClassForm.topZeroFree_bot :
    (ClassForm.bot : ClassForm I At).TopZeroFree := trivial
@[simp] theorem ClassForm.not_topZeroFree_top :
    ¬ (ClassForm.top : ClassForm I At).TopZeroFree := id
@[simp] theorem ClassForm.not_topZeroFree_zero :
    ¬ (ClassForm.zero : ClassForm I At).TopZeroFree := id
@[simp] theorem ClassForm.topZeroFree_tensor (F G : ClassForm I At) :
    (ClassForm.tensor F G).TopZeroFree ↔ F.TopZeroFree ∧ G.TopZeroFree := by rfl
@[simp] theorem ClassForm.topZeroFree_parr (F G : ClassForm I At) :
    (ClassForm.parr F G).TopZeroFree ↔ F.TopZeroFree ∧ G.TopZeroFree := by rfl
@[simp] theorem ClassForm.topZeroFree_oplus (F G : ClassForm I At) :
    (ClassForm.oplus F G).TopZeroFree ↔ F.TopZeroFree ∧ G.TopZeroFree := by rfl
@[simp] theorem ClassForm.topZeroFree_amp (F G : ClassForm I At) :
    (ClassForm.amp F G).TopZeroFree ↔ F.TopZeroFree ∧ G.TopZeroFree := by rfl
@[simp] theorem ClassForm.topZeroFree_bang (i : I) (F : ClassForm I At) :
    (ClassForm.bang i F).TopZeroFree ↔ F.TopZeroFree := by rfl
@[simp] theorem ClassForm.topZeroFree_quest (i : I) (F : ClassForm I At) :
    (ClassForm.quest i F).TopZeroFree ↔ F.TopZeroFree := by rfl

@[simp] theorem ClassForm.topZeroFree_neg (F : ClassForm I At) :
    F.neg.TopZeroFree ↔ F.TopZeroFree := by
  induction F <;> simp [and_comm, *]

@[simp] theorem IntForm.topZeroFree_trans (C : IntForm I At) :
    C.trans.TopZeroFree ↔ C.TopFree := by
  have hnt : ∀ X : IntForm I At, X.ntrans.TopZeroFree ↔ X.trans.TopZeroFree := fun X => by
    rw [IntForm.ntrans_def, ClassForm.topZeroFree_neg]
  induction C <;> simp_all

@[simp] theorem IntForm.topZeroFree_ntrans (C : IntForm I At) :
    C.ntrans.TopZeroFree ↔ C.TopFree := by
  rw [IntForm.ntrans_def, ClassForm.topZeroFree_neg, IntForm.topZeroFree_trans]

end TopZeroFreeAPI

/-! ### Counterexample with $\top$, Counter Invariants, and All-Negative Unprovability -/

section CounterInvariant

variable {I At : Type*} [Preorder I]

/-- Genuine counterexample with the additive unit $\top$: for any signature `sig` and atom `p`,
the two-leaf sequent $\Gamma = (p, \top) = (\widehat{p}, \widehat{\top})$ has all leaves
translated from intuitionistic formulas and is cut-free provable in $\mathsf{CacLL}_\Sigma$ via
$(\top)$, yet has `leafCount = 2`, `ctrTree Γ = 0 ≠ 2 - 1`, and is not intuitionistically
polarizable. -/
theorem polarization_top_counterexample (sig : SDML I) (p : At) :
    let Γ : BinTree (ClassForm I At) := .node (.leaf (.atom p)) (.leaf .top)
    AllIntTranslated Γ ∧ CacLLCutFree sig Γ ∧ CacLL sig Γ ∧
      Γ.leafCount = 2 ∧ ctrTree Γ = 0 ∧ ctrTree Γ ≠ (Γ.leafCount : ℤ) - 1 ∧
      ¬ IsIntPolarizable Γ := by
  dsimp only
  have hcf : CacLLCutFree sig (.node (.leaf (.atom p)) (.leaf .top)) := by
    simpa using CacLLCutFree.top (sig := sig) (.right (.leaf (.atom p)) .hole)
  refine ⟨?_, hcf, hcf.toCacLL, by simp, by simp, by simp, ?_⟩
  · intro F hF
    simp only [BinTree.leaves_node, BinTree.leaves_leaf, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact Or.inl ⟨.atom p, by simp⟩
    · exact Or.inl ⟨.top, by simp⟩
  · rw [isIntPolarizable_iff_ctr]
    simp

private theorem upsetClassical_all_quest {sig : SDML I} {i : I}
    {Γ : BinTree (ClassForm I At)} {Γ' : Struct (ClassForm I At)}
    (hup : upsetClassical sig i Γ = some Γ') :
    (∀ G ∈ Γ.leaves, ∃ k F, G = .quest k F) ∧
      (∀ G ∈ Struct.leaves Γ', G ∈ Γ.leaves) := by
  induction Γ generalizing Γ' with
  | leaf G₀ =>
    rw [upsetClassical_leaf_eq_some_iff] at hup
    obtain ⟨k, F, rfl, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := hup
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
  | node l r ihl ihr =>
    cases hl : upsetClassical sig i l with
    | none => simp [hl] at hup
    | some s₁ =>
      cases hr : upsetClassical sig i r with
      | none => simp [hl, hr] at hup
      | some s₂ =>
        have hs : Struct.merge s₁ s₂ = Γ' := by simpa [hl, hr, Option.map₂] using hup
        subst hs
        obtain ⟨hql, hml⟩ := ihl hl
        obtain ⟨hqr, hmr⟩ := ihr hr
        refine ⟨?_, ?_⟩
        · intro G hG
          simp only [BinTree.leaves_node, List.mem_append] at hG
          exact hG.elim (hql G) (hqr G)
        · intro G hG
          simp only [Struct.leaves_merge, List.mem_append] at hG
          simp only [BinTree.leaves_node, List.mem_append]
          exact hG.elim (fun h => Or.inl (hml G h)) (fun h => Or.inr (hmr G h))

private theorem upsetClassicalStruct_ntrans_preserved {sig : SDML I} {i : I}
    {Γ Γ' : Struct (ClassForm I At)} (hup : upsetClassicalStruct sig i Γ = some Γ')
    (hAll : ∀ G ∈ Struct.leaves Γ, IsIntTranslated G) :
    (∀ G ∈ Struct.leaves Γ, IsNtransLeaf G) ∧
      (∀ G ∈ Struct.leaves Γ', IsNtransLeaf G) ∧
      (∀ G ∈ Struct.leaves Γ', G ∈ Struct.leaves Γ) := by
  cases Γ with
  | none =>
    simp only [upsetClassicalStruct_none, Option.some.injEq] at hup
    subst hup
    exact ⟨by simp, by simp, by simp⟩
  | some G₀ =>
    rw [upsetClassicalStruct_some] at hup
    obtain ⟨hq, hsub⟩ := upsetClassical_all_quest (sig := sig) (i := i) hup
    have hN : ∀ G ∈ Struct.leaves (some G₀), IsNtransLeaf G := by
      intro G hG
      rw [Struct.leaves_some] at hG
      obtain ⟨k, F, rfl⟩ := hq G hG
      exact isNtransLeaf_of_isIntTranslated_quest (hAll _ (by simpa using hG))
    refine ⟨hN, ?_, ?_⟩
    · intro G hG
      exact hN G (by simpa using hsub G hG)
    · intro G hG
      simpa using hsub G hG

private theorem ctrTree_cacllCutFree_aux {sig : SDML I} {Γ : BinTree (ClassForm I At)}
    (h : CacLLCutFree sig Γ) (hAll : AllIntTranslated Γ) :
    ctrTree Γ ≤ (Γ.leafCount : ℤ) - 1 ∧
      ((∀ F ∈ Γ.leaves, F.TopZeroFree) → ctrTree Γ = (Γ.leafCount : ℤ) - 1) := by
  induction h with
  | init A =>
    simp only [ctrTree_node, ctrTree_leaf, ClassForm.ctr_neg, BinTree.leafCount_node,
      BinTree.leafCount_leaf]
    omega
  | one => simp
  | top Θ =>
    refine ⟨?_, fun hTF => ?_⟩
    · have hΘ : ∀ F ∈ Struct.leaves (Θ.fillStruct none), IsIntTranslated F :=
        fun F hF => hAll F ((mem_leaves_fill_iff Θ (.leaf .top) F).mpr (Or.inl hF))
      have hle := ctrStruct_le_leafCount_of_allIntTranslated hΘ
      rw [ctrTree_fill, leafCount_fill]
      simpa using hle
    · exact False.elim
        (hTF .top ((mem_leaves_fill_iff Θ (.leaf .top) .top).mpr (Or.inr (by simp))))
  | @bot Θ Γ' hΘ _ ih =>
    have hsub : ∀ F ∈ Γ'.leaves, F ∈ (Θ.fill (.leaf .bot)).leaves := by
      intro F hF
      refine (mem_leaves_fill_iff Θ (.leaf .bot) F).mpr (Or.inl ?_)
      simpa [hΘ] using hF
    obtain ⟨ihLe, ihEq⟩ := ih (fun F hF => hAll F (hsub F hF))
    rw [ctrTree_fill, leafCount_fill, hΘ]
    simp only [ctrStruct_some, Struct.leafCount_some, ctrTree_leaf, ClassForm.ctr_bot,
      BinTree.leafCount_leaf]
    exact ⟨by omega, fun hTF => by have _ := ihEq (fun F hF => hTF F (hsub F hF)); omega⟩
  | parr Θ F G _ ih =>
    have hmem : ClassForm.parr F G ∈ (Θ.fill (.leaf (.parr F G))).leaves :=
      (mem_leaves_fill_iff Θ (.leaf (.parr F G)) _).mpr (Or.inr (by simp))
    obtain ⟨hF, hG⟩ := isIntTranslated_parr_inv (hAll _ hmem)
    have hpremAll : AllIntTranslated (Θ.fill (.node (.leaf F) (.leaf G))) := by
      intro X hX
      rw [mem_leaves_fill_iff] at hX
      rcases hX with hX | hX
      · exact hAll X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl hX))
      · simp only [BinTree.leaves_node, BinTree.leaves_leaf, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hX
        exact hX.elim (fun e => e ▸ hF) (fun e => e ▸ hG)
    obtain ⟨ihLe, ihEq⟩ := ih hpremAll
    rw [ctrTree_fill, leafCount_fill] at ihLe ihEq ⊢
    simp only [ctrTree_node, ctrTree_leaf, ClassForm.ctr_parr, BinTree.leafCount_node,
      BinTree.leafCount_leaf] at ihLe ihEq ⊢
    refine ⟨by omega, fun hTF => ?_⟩
    obtain ⟨hFtf, hGtf⟩ := (ClassForm.topZeroFree_parr F G).mp (hTF _ hmem)
    have hEq := ihEq (fun X hX => by
      rw [mem_leaves_fill_iff] at hX
      rcases hX with hX | hX
      · exact hTF X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl hX))
      · simp only [BinTree.leaves_node, BinTree.leaves_leaf, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hX
        exact hX.elim (fun e => e ▸ hFtf) (fun e => e ▸ hGtf))
    omega
  | tensor Γ₁ Δ₁ F G _ _ ih₁ ih₂ =>
    have hmem : ClassForm.tensor F G ∈
        (Struct.mergeRight (Struct.merge Γ₁ Δ₁) (.leaf (.tensor F G))).leaves :=
      (mem_leaves_mergeRight_iff (Struct.merge Γ₁ Δ₁) _ _).mpr (Or.inr (by simp))
    obtain ⟨hF, hG⟩ := isIntTranslated_tensor_inv (hAll _ hmem)
    have h₁All : AllIntTranslated (Struct.mergeRight Γ₁ (.leaf G)) := by
      intro X hX
      rw [mem_leaves_mergeRight_iff] at hX
      rcases hX with hX | hX
      · exact hAll X ((mem_leaves_mergeRight_iff (Struct.merge Γ₁ Δ₁) _ X).mpr
          (Or.inl (by simp [hX])))
      · simp only [BinTree.leaves_leaf, List.mem_singleton] at hX
        exact hX ▸ hG
    have h₂All : AllIntTranslated (Struct.mergeRight Δ₁ (.leaf F)) := by
      intro X hX
      rw [mem_leaves_mergeRight_iff] at hX
      rcases hX with hX | hX
      · exact hAll X ((mem_leaves_mergeRight_iff (Struct.merge Γ₁ Δ₁) _ X).mpr
          (Or.inl (by simp [hX])))
      · simp only [BinTree.leaves_leaf, List.mem_singleton] at hX
        exact hX ▸ hF
    obtain ⟨ih₁Le, ih₁Eq⟩ := ih₁ h₁All
    obtain ⟨ih₂Le, ih₂Eq⟩ := ih₂ h₂All
    simp only [ctrTree_mergeRight, ctrTree_leaf, leafCount_mergeRight,
      BinTree.leafCount_leaf] at ih₁Le ih₁Eq ih₂Le ih₂Eq
    simp only [ctrTree_mergeRight, ctrStruct_merge, ctrTree_leaf, ClassForm.ctr_tensor,
      leafCount_mergeRight, Struct.leafCount_merge, BinTree.leafCount_leaf]
    refine ⟨by omega, fun hTF => ?_⟩
    obtain ⟨hFtf, hGtf⟩ := (ClassForm.topZeroFree_tensor F G).mp (hTF _ hmem)
    have h₁ := ih₁Eq (fun X hX => by
      rw [mem_leaves_mergeRight_iff] at hX
      rcases hX with hX | hX
      · exact hTF X ((mem_leaves_mergeRight_iff (Struct.merge Γ₁ Δ₁) _ X).mpr
          (Or.inl (by simp [hX])))
      · simp only [BinTree.leaves_leaf, List.mem_singleton] at hX
        exact hX ▸ hGtf)
    have h₂ := ih₂Eq (fun X hX => by
      rw [mem_leaves_mergeRight_iff] at hX
      rcases hX with hX | hX
      · exact hTF X ((mem_leaves_mergeRight_iff (Struct.merge Γ₁ Δ₁) _ X).mpr
          (Or.inl (by simp [hX])))
      · simp only [BinTree.leaves_leaf, List.mem_singleton] at hX
        exact hX ▸ hFtf)
    omega
  | oplus1 Θ F₁ F₂ _ ih =>
    have hmem : ClassForm.oplus F₁ F₂ ∈ (Θ.fill (.leaf (.oplus F₁ F₂))).leaves :=
      (mem_leaves_fill_iff Θ (.leaf (.oplus F₁ F₂)) _).mpr (Or.inr (by simp))
    obtain ⟨hF₁, _, _⟩ := isIntTranslated_oplus_inv (hAll _ hmem)
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => ((mem_leaves_fill_iff Θ _ X).mp hX).elim
      (fun h => hAll X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h)))
      (fun h => by simp only [BinTree.leaves_leaf, List.mem_singleton] at h; exact h ▸ hF₁))
    rw [ctrTree_fill, leafCount_fill] at ihLe ihEq ⊢
    simp only [ctrTree_leaf, ClassForm.ctr_oplus, BinTree.leafCount_leaf] at ihLe ihEq ⊢
    refine ⟨ihLe, fun hTF => ihEq (fun X hX => ?_)⟩
    obtain ⟨hF₁tf, _⟩ := (ClassForm.topZeroFree_oplus F₁ F₂).mp (hTF _ hmem)
    rcases (mem_leaves_fill_iff Θ _ X).mp hX with h | h
    · exact hTF X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h))
    · simp only [BinTree.leaves_leaf, List.mem_singleton] at h
      exact h ▸ hF₁tf
  | oplus2 Θ F₁ F₂ _ ih =>
    have hmem : ClassForm.oplus F₁ F₂ ∈ (Θ.fill (.leaf (.oplus F₁ F₂))).leaves :=
      (mem_leaves_fill_iff Θ (.leaf (.oplus F₁ F₂)) _).mpr (Or.inr (by simp))
    obtain ⟨_, hF₂, hctrEq⟩ := isIntTranslated_oplus_inv (hAll _ hmem)
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => ((mem_leaves_fill_iff Θ _ X).mp hX).elim
      (fun h => hAll X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h)))
      (fun h => by simp only [BinTree.leaves_leaf, List.mem_singleton] at h; exact h ▸ hF₂))
    rw [ctrTree_fill, leafCount_fill] at ihLe ihEq ⊢
    simp only [ctrTree_leaf, ClassForm.ctr_oplus, hctrEq, BinTree.leafCount_leaf] at ihLe ihEq ⊢
    refine ⟨ihLe, fun hTF => ihEq (fun X hX => ?_)⟩
    obtain ⟨_, hF₂tf⟩ := (ClassForm.topZeroFree_oplus F₁ F₂).mp (hTF _ hmem)
    rcases (mem_leaves_fill_iff Θ _ X).mp hX with h | h
    · exact hTF X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h))
    · simp only [BinTree.leaves_leaf, List.mem_singleton] at h
      exact h ▸ hF₂tf
  | amp Θ F₁ F₂ _ _ ih₁ _ =>
    have hmem : ClassForm.amp F₁ F₂ ∈ (Θ.fill (.leaf (.amp F₁ F₂))).leaves :=
      (mem_leaves_fill_iff Θ (.leaf (.amp F₁ F₂)) _).mpr (Or.inr (by simp))
    obtain ⟨hF₁, _, _⟩ := isIntTranslated_amp_inv (hAll _ hmem)
    obtain ⟨ihLe, ihEq⟩ := ih₁ (fun X hX => ((mem_leaves_fill_iff Θ _ X).mp hX).elim
      (fun h => hAll X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h)))
      (fun h => by simp only [BinTree.leaves_leaf, List.mem_singleton] at h; exact h ▸ hF₁))
    rw [ctrTree_fill, leafCount_fill] at ihLe ihEq ⊢
    simp only [ctrTree_leaf, ClassForm.ctr_amp, BinTree.leafCount_leaf] at ihLe ihEq ⊢
    refine ⟨ihLe, fun hTF => ihEq (fun X hX => ?_)⟩
    obtain ⟨hF₁tf, _⟩ := (ClassForm.topZeroFree_amp F₁ F₂).mp (hTF _ hmem)
    rcases (mem_leaves_fill_iff Θ _ X).mp hX with h | h
    · exact hTF X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h))
    · simp only [BinTree.leaves_leaf, List.mem_singleton] at h
      exact h ▸ hF₁tf
  | @exch Γ₁ Δ₁ _ ih =>
    have heq := StructEquiv.exch Γ₁ Δ₁
    obtain ⟨ihLe, ihEq⟩ := ih (heq.allIntTranslated_iff.mpr hAll)
    simp only [ctrTree_node, BinTree.leafCount_node] at ihLe ihEq ⊢
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X ((heq.mem_leaves_iff X).mp hX)); omega⟩
  | @assoc1 Γ₁ Δ₁ Ψ₁ _ ih =>
    have heq := StructEquiv.assoc1 Γ₁ Δ₁ Ψ₁
    obtain ⟨ihLe, ihEq⟩ := ih (heq.allIntTranslated_iff.mpr hAll)
    simp only [ctrTree_node, BinTree.leafCount_node] at ihLe ihEq ⊢
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X ((heq.mem_leaves_iff X).mp hX)); omega⟩
  | @assoc2 Γ₁ Δ₁ Ψ₁ _ ih =>
    have heq := StructEquiv.assoc2 Γ₁ Δ₁ Ψ₁
    obtain ⟨ihLe, ihEq⟩ := ih (heq.allIntTranslated_iff.mpr hAll)
    simp only [ctrTree_node, BinTree.leafCount_node] at ihLe ihEq ⊢
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X ((heq.mem_leaves_iff X).mp hX)); omega⟩
  | @prom Γ₀ Γ' i F hup _ _ =>
    have hbang : IsIntTranslated (.bang i F) :=
      hAll _ ((mem_leaves_mergeRight_iff Γ₀ _ _).mpr (Or.inr (by simp)))
    have hF : IsTransLeaf F := isIntTranslated_bang_inv hbang
    have hΓ₀ : ∀ G ∈ Struct.leaves Γ₀, IsIntTranslated G :=
      fun G hG => hAll G ((mem_leaves_mergeRight_iff Γ₀ _ G).mpr (Or.inl hG))
    obtain ⟨hN₀, _, _⟩ := upsetClassicalStruct_ntrans_preserved hup hΓ₀
    rw [ctrTree_mergeRight, leafCount_mergeRight, ctrStruct_eq_leafCount_of_all_ntrans hN₀]
    simp [hF.ctr_eq]
  | der Θ i F _ ih =>
    have hmem : ClassForm.quest i F ∈ (Θ.fill (.leaf (.quest i F))).leaves :=
      (mem_leaves_fill_iff Θ (.leaf (.quest i F)) _).mpr (Or.inr (by simp))
    have hF : IsNtransLeaf F := isIntTranslated_quest_inv (hAll _ hmem)
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => ((mem_leaves_fill_iff Θ _ X).mp hX).elim
      (fun h => hAll X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h)))
      (fun h => by
        simp only [BinTree.leaves_leaf, List.mem_singleton] at h
        exact h ▸ hF.isIntTranslated))
    rw [ctrTree_fill, leafCount_fill] at ihLe ihEq ⊢
    simp only [ctrTree_leaf, ClassForm.ctr_quest, BinTree.leafCount_leaf] at ihLe ihEq ⊢
    refine ⟨ihLe, fun hTF => ihEq (fun X hX => ?_)⟩
    have hFtf : F.TopZeroFree := (ClassForm.topZeroFree_quest i F).mp (hTF _ hmem)
    rcases (mem_leaves_fill_iff Θ _ X).mp hX with h | h
    · exact hTF X ((mem_leaves_fill_iff Θ _ X).mpr (Or.inl h))
    · simp only [BinTree.leaves_leaf, List.mem_singleton] at h
      exact h ▸ hFtf
  | @questA1 Δ₁ Δ₂ Δ₃ G _ _ ih =>
    have hsub : ∀ X ∈ (BinTree.node (.node (.node Δ₁ Δ₂) Δ₃) G).leaves,
        X ∈ (BinTree.node (.node Δ₁ (.node Δ₂ Δ₃)) G).leaves := fun X hX => by
      simp only [BinTree.leaves_node, List.mem_append] at hX ⊢
      grind
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => hAll X (hsub X hX))
    simp only [ctrTree_node, BinTree.leafCount_node] at ihLe ihEq ⊢
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X (hsub X hX)); omega⟩
  | @questA2 Δ₁ Δ₂ Δ₃ G _ _ ih =>
    have hsub : ∀ X ∈ (BinTree.node (.node Δ₁ (.node Δ₂ Δ₃)) G).leaves,
        X ∈ (BinTree.node (.node (.node Δ₁ Δ₂) Δ₃) G).leaves := fun X hX => by
      simp only [BinTree.leaves_node, List.mem_append] at hX ⊢
      grind
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => hAll X (hsub X hX))
    simp only [ctrTree_node, BinTree.leafCount_node] at ihLe ihEq ⊢
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X (hsub X hX)); omega⟩
  | @questE Δ₁ Δ₂ G _ _ ih =>
    have hsub : ∀ X ∈ (BinTree.node (.node Δ₂ Δ₁) G).leaves,
        X ∈ (BinTree.node (.node Δ₁ Δ₂) G).leaves := fun X hX => by
      simp only [BinTree.leaves_node, List.mem_append] at hX ⊢
      grind
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => hAll X (hsub X hX))
    simp only [ctrTree_node, BinTree.leafCount_node] at ihLe ihEq ⊢
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X (hsub X hX)); omega⟩
  | @questW Θ Δ Γ' hax hΘ _ ih =>
    have hsub : ∀ X ∈ Γ'.leaves, X ∈ (Θ.fill Δ).leaves := by
      intro X hX
      refine (mem_leaves_fill_iff Θ Δ X).mpr (Or.inl ?_)
      simpa [hΘ] using hX
    have hΔN : ∀ X ∈ Δ.leaves, IsNtransLeaf X := by
      intro X hX
      obtain ⟨k, F, rfl, _⟩ := (AllQuestAx.iff_forall_mem_leaves Δ).mp hax X hX
      exact isNtransLeaf_of_isIntTranslated_quest
        (hAll _ ((mem_leaves_fill_iff Θ Δ _).mpr (Or.inr hX)))
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => hAll X (hsub X hX))
    rw [ctrTree_fill, leafCount_fill, hΘ, ctrTree_eq_leafCount_of_all_ntrans hΔN]
    simp only [ctrStruct_some, Struct.leafCount_some]
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X (hsub X hX)); omega⟩
  | @questC K Δ Γ' hkeep hax hplug _ ih =>
    have hsub : ∀ X ∈ (K.plugBothTree Δ).leaves, X ∈ Γ'.leaves :=
      fun _ hX => mem_leaves_plugKeep_of_plugBothTree hkeep hplug hX
    have hΔN : ∀ X ∈ Δ.leaves, IsNtransLeaf X := by
      intro X hX
      obtain ⟨k, F, rfl, _⟩ := (AllQuestAx.iff_forall_mem_leaves Δ).mp hax X hX
      have hmem : ClassForm.quest k F ∈ Γ'.leaves := by
        have hm := mem_leaves_plugKeep_of_hasKeep hkeep Δ hX
        simpa [hplug] using hm
      exact isNtransLeaf_of_isIntTranslated_quest (hAll _ hmem)
    obtain ⟨ihLe, ihEq⟩ := ih (fun X hX => hAll X (hsub X hX))
    have hdiff := ctrTree_plugBothTree_sub_leafCount K (ctrTree_eq_leafCount_of_all_ntrans hΔN)
    rw [hplug, ctrStruct_some, Struct.leafCount_some] at hdiff
    exact ⟨by omega, fun hTF => by
      have _ := ihEq (fun X hX => hTF X (hsub X hX)); omega⟩

/-- Unconditional counter upper bound: for every cut-free provable sequent `Γ` in
$\mathsf{CacLL}_\Sigma$ whose leaves are all translated intuitionistic formulas ($\widehat{C}$ or
$\widehat{C}^\perp$), $\natural(\Gamma) \le |\Gamma| - 1$. -/
theorem ctrTree_le_leafCount_sub_one {sig : SDML I} {Γ : BinTree (ClassForm I At)}
    (h : CacLLCutFree sig Γ) (hAll : AllIntTranslated Γ) :
    ctrTree Γ ≤ (Γ.leafCount : ℤ) - 1 :=
  (ctrTree_cacllCutFree_aux h hAll).1

/-- Exact counter equality on $\top/\mathbf{0}$-free sequents: for every cut-free provable sequent
`Γ` whose leaves are translated intuitionistic formulas containing neither $\top$ nor $\mathbf{0}$,
$\natural(\Gamma) = |\Gamma| - 1$. -/
theorem ctrTree_eq_leafCount_sub_one_of_topZeroFree {sig : SDML I}
    {Γ : BinTree (ClassForm I At)} (h : CacLLCutFree sig Γ) (hAll : AllIntTranslated Γ)
    (hTF : ∀ F ∈ Γ.leaves, F.TopZeroFree) :
    ctrTree Γ = (Γ.leafCount : ℤ) - 1 :=
  (ctrTree_cacllCutFree_aux h hAll).2 hTF

/-- Intuitionistic polarization on $\top/\mathbf{0}$-free sequents: every cut-free provable sequent
`Γ` whose leaves are translated intuitionistic formulas containing neither $\top$ nor $\mathbf{0}$
is intuitionistically polarizable (has a unique positive leaf $\widehat{C}$ and all remaining leaves
of the form $\widehat{D}^\perp$). -/
theorem isIntPolarizable_of_cacllCutFree_of_topZeroFree {sig : SDML I}
    {Γ : BinTree (ClassForm I At)} (h : CacLLCutFree sig Γ) (hAll : AllIntTranslated Γ)
    (hTF : ∀ F ∈ Γ.leaves, F.TopZeroFree) :
    IsIntPolarizable Γ :=
  (isIntPolarizable_iff_ctr Γ).mpr ⟨hAll, ctrTree_eq_leafCount_sub_one_of_topZeroFree h hAll hTF⟩

/-- Every cut-free provable sequent `Γ` whose leaves are all translated intuitionistic formulas
contains at least one positively translated leaf $\widehat{C}$. -/
theorem exists_trans_leaf_of_cacllCutFree {sig : SDML I} {Γ : BinTree (ClassForm I At)}
    (h : CacLLCutFree sig Γ) (hAll : AllIntTranslated Γ) :
    ∃ F ∈ Γ.leaves, IsTransLeaf F := by
  by_contra hno
  have hN : ∀ F ∈ Γ.leaves, IsNtransLeaf F := by
    intro F hF
    rcases hAll F hF with ht | hn
    · exact False.elim (hno ⟨F, hF, ht⟩)
    · exact hn
  have hle := ctrTree_le_leafCount_sub_one h hAll
  have heq := ctrTree_eq_leafCount_of_all_ntrans hN
  omega

/-- No sequent whose leaves are all negatively translated ($\widehat{C}^\perp$) is cut-free
provable in $\mathsf{CacLL}_\Sigma$. -/
theorem not_cacllCutFree_all_ntrans (sig : SDML I) {Γ : BinTree (ClassForm I At)}
    (hN : ∀ F ∈ Γ.leaves, IsNtransLeaf F) :
    ¬ CacLLCutFree sig Γ := by
  intro hprov
  have hAll : AllIntTranslated Γ := fun F hF => (hN F hF).isIntTranslated
  have hle := ctrTree_le_leafCount_sub_one hprov hAll
  have heq := ctrTree_eq_leafCount_of_all_ntrans hN
  omega

/-- No negatively translated structure $\Rightarrow \widehat{\Delta}^\perp$ is cut-free provable in
$\mathsf{CacLL}_\Sigma$. -/
theorem not_cacllCutFree_ntransTree (sig : SDML I) (Δ : BinTree (IntForm I At)) :
    ¬ CacLLCutFree sig (ntransTree Δ) := by
  refine not_cacllCutFree_all_ntrans sig (fun F hF => ?_)
  rw [leaves_ntransTree, List.mem_map] at hF
  rcases hF with ⟨A, _, rfl⟩
  exact isNtransLeaf_ntrans A

/-- No sequent of the form $\Rightarrow (\widehat{\Delta}^\perp, \widehat{B}^\perp)$ is cut-free
provable in $\mathsf{CacLL}_\Sigma$. -/
theorem not_cacllCutFree_mergeRight_ntrans (sig : SDML I)
    (Δ : Struct (IntForm I At)) (B : IntForm I At) :
    ¬ CacLLCutFree sig (Struct.mergeRight (ntransStruct Δ) (.leaf B.ntrans)) := by
  refine not_cacllCutFree_all_ntrans sig (fun F hF => ?_)
  rw [mem_leaves_mergeRight_iff] at hF
  rcases hF with hF | hF
  · cases Δ with
    | none => simp at hF
    | some D =>
      simp only [ntransStruct_some, Struct.leaves_some, leaves_ntransTree, List.mem_map] at hF
      rcases hF with ⟨A, _, rfl⟩
      exact isNtransLeaf_ntrans A
  · simp only [BinTree.leaves_leaf, List.mem_singleton] at hF
    exact hF ▸ isNtransLeaf_ntrans B

/-- Left-merged variant: no sequent of the form
$\Rightarrow (\widehat{B}^\perp, \widehat{\Delta}^\perp)$ is cut-free provable in
$\mathsf{CacLL}_\Sigma$. -/
theorem not_cacllCutFree_mergeLeft_ntrans (sig : SDML I)
    (B : IntForm I At) (Δ : Struct (IntForm I At)) :
    ¬ CacLLCutFree sig (Struct.mergeLeft (.leaf B.ntrans) (ntransStruct Δ)) := by
  refine not_cacllCutFree_all_ntrans sig (fun F hF => ?_)
  rw [mem_leaves_mergeLeft_iff] at hF
  rcases hF with hF | hF
  · simp only [BinTree.leaves_leaf, List.mem_singleton] at hF
    exact hF ▸ isNtransLeaf_ntrans B
  · cases Δ with
    | none => simp at hF
    | some D =>
      simp only [ntransStruct_some, Struct.leaves_some, leaves_ntransTree, List.mem_map] at hF
      rcases hF with ⟨A, _, rfl⟩
      exact isNtransLeaf_ntrans A

end CounterInvariant

/-! ### Canonical Uniqueness Modulo Structural Equivalence -/

section CanonicalUniqueness

variable {I At : Type*}

/-- Every classical binary tree whose leaves are all negatively translated equals `ntransTree Δ` for
some intuitionistic binary tree `Δ`. -/
theorem exists_ntransTree_of_all_ntrans {T : BinTree (ClassForm I At)}
    (h : ∀ F ∈ T.leaves, IsNtransLeaf F) :
    ∃ Δ : BinTree (IntForm I At), T = ntransTree Δ := by
  induction T with
  | leaf F =>
    obtain ⟨A, rfl⟩ := h F (by simp)
    exact ⟨.leaf A, by simp⟩
  | node l r ihl ihr =>
    obtain ⟨Δl, rfl⟩ := ihl (fun F hF => h F (by simp [hF]))
    obtain ⟨Δr, rfl⟩ := ihr (fun F hF => h F (by simp [hF]))
    exact ⟨.node Δr Δl, by simp⟩

/-- Every classical structure whose leaves are all negatively translated equals `ntransStruct Δ` for
some intuitionistic structure `Δ`. -/
theorem exists_ntransStruct_of_all_ntrans {S : Struct (ClassForm I At)}
    (h : ∀ F ∈ Struct.leaves S, IsNtransLeaf F) :
    ∃ Δ : Struct (IntForm I At), S = ntransStruct Δ := by
  cases S with
  | none => exact ⟨none, by simp⟩
  | some T =>
    obtain ⟨Δ, rfl⟩ := exists_ntransTree_of_all_ntrans (fun F hF => h F (by simpa using hF))
    exact ⟨some Δ, by simp⟩

/-- Every classical single-hole context whose non-hole leaves are all negatively translated equals
`ntransCtx Θ₀` for some intuitionistic single-hole context `Θ₀`. -/
theorem exists_ntransCtx_of_all_ntrans {Θ : Ctx (ClassForm I At)}
    (h : ∀ F ∈ Struct.leaves (Θ.fillStruct none), IsNtransLeaf F) :
    ∃ Θ₀ : Ctx (IntForm I At), Θ = ntransCtx Θ₀ := by
  induction Θ with
  | hole => exact ⟨.hole, by simp⟩
  | left c r ih =>
    rw [Ctx.fillStruct_left, Struct.leaves_merge, Struct.leaves_some] at h
    obtain ⟨c₀, rfl⟩ := ih (fun F hF => h F (List.mem_append_left _ hF))
    obtain ⟨r₀, rfl⟩ := exists_ntransTree_of_all_ntrans
      (fun F hF => h F (List.mem_append_right _ hF))
    exact ⟨.right r₀ c₀, by simp⟩
  | right l c ih =>
    rw [Ctx.fillStruct_right, Struct.leaves_merge, Struct.leaves_some] at h
    obtain ⟨l₀, rfl⟩ := exists_ntransTree_of_all_ntrans
      (fun F hF => h F (List.mem_append_left _ hF))
    obtain ⟨c₀, rfl⟩ := ih (fun F hF => h F (List.mem_append_right _ hF))
    exact ⟨.left c₀ l₀, by simp⟩

private theorem map_mark_ntransTree_eq_inl (D : BinTree (IntForm I At)) (C : IntForm I At)
    [DecidablePred (· = C.trans)] :
    (ntransTree D).map (fun x : ClassForm I At => if x = C.trans then Sum.inr () else Sum.inl x) =
      (ntransTree D).map Sum.inl := by
  induction D with
  | leaf A =>
    have hne : A.ntrans ≠ C.trans := (IntForm.trans_ne_ntrans C A).symm
    simp [hne]
  | node l r ihl ihr =>
    simp [ihl, ihr]

/-- Two translated sequents $(\widehat{\Delta_1}^\perp, \widehat{C_1})$ and
$(\widehat{\Delta_2}^\perp, \widehat{C_2})$ are top-level structurally equivalent if and only if
both their intuitionistic antecedents and their succedents are equal. -/
theorem translatedSequent_structEquiv_iff {Δ₁ Δ₂ : Struct (IntForm I At)} {C₁ C₂ : IntForm I At} :
    StructEquiv (translatedSequent Δ₁ C₁) (translatedSequent Δ₂ C₂) ↔ Δ₁ = Δ₂ ∧ C₁ = C₂ := by
  refine ⟨fun h => ?_, ?_⟩
  · have hmem₁ : C₁.trans ∈ (translatedSequent Δ₁ C₁).leaves := by
      rw [translatedSequent_def, mem_leaves_mergeRight_iff]
      exact Or.inr (by simp)
    have hmem₂ := (h.mem_leaves_iff C₁.trans).mp hmem₁
    rw [translatedSequent_def, mem_leaves_mergeRight_iff] at hmem₂
    have hC : C₁ = C₂ := by
      rcases hmem₂ with hleft | hright
      · cases Δ₂ with
        | none => simp at hleft
        | some D₂ =>
          simp only [ntransStruct_some, Struct.leaves_some, leaves_ntransTree,
            List.mem_map] at hleft
          rcases hleft with ⟨A, _, hEq⟩
          exact False.elim (IntForm.trans_ne_ntrans C₁ A hEq.symm)
      · simp only [BinTree.leaves_leaf, List.mem_singleton] at hright
        exact IntForm.trans_inj.mp hright
    subst hC
    refine ⟨?_, rfl⟩
    cases Δ₁ with
    | none =>
      cases Δ₂ with
      | none => rfl
      | some D₂ =>
        have hlc := h.leafCount_eq
        have hpos := D₂.leafCount_pos
        simp only [translatedSequent_none, translatedSequent_some, BinTree.leafCount_leaf,
          BinTree.leafCount_node, leafCount_ntransTree] at hlc
        omega
    | some D₁ =>
      cases Δ₂ with
      | none =>
        have hlc := h.leafCount_eq
        have hpos := D₁.leafCount_pos
        simp only [translatedSequent_none, translatedSequent_some, BinTree.leafCount_leaf,
          BinTree.leafCount_node, leafCount_ntransTree] at hlc
        omega
      | some D₂ =>
        classical
        simp only [translatedSequent_some] at h
        let mark : ClassForm I At → ClassForm I At ⊕ Unit :=
          fun x => if x = C₁.trans then Sum.inr () else Sum.inl x
        have hmap := h.map mark
        simp only [BinTree.map_node, BinTree.map_leaf, mark, ↓reduceIte,
          map_mark_ntransTree_eq_inl] at hmap
        exact congrArg some (ntransTree_inj.mp (structEquiv_marked_right_unique hmap))
  · rintro ⟨rfl, rfl⟩
    exact .refl _

/-- Every intuitionistically polarizable sequent `Γ` is structurally equivalent to a **unique**
translated sequent $(\widehat{\Delta}^\perp, \widehat{C})$. -/
theorem polarizable_unique_ntrans_trans {Γ : BinTree (ClassForm I At)} (h : IsIntPolarizable Γ) :
    ∃! p : Struct (IntForm I At) × IntForm I At, StructEquiv Γ (translatedSequent p.1 p.2) := by
  obtain ⟨Θ, C, rfl, hN⟩ := h
  obtain ⟨Θ₀, rfl⟩ := exists_ntransCtx_of_all_ntrans hN
  have hex : StructEquiv ((ntransCtx Θ₀).fill (.leaf C.trans))
      (translatedSequent (designateRev Θ₀) C) := by
    have hd := (designate_correct (ntransCtx Θ₀) (.leaf C.trans)).symm
    rwa [designate_ntransCtx, ← translatedSequent_def] at hd
  refine ⟨(designateRev Θ₀, C), hex, ?_⟩
  rintro ⟨Δ', C'⟩ h'
  obtain ⟨hΔ, hC⟩ := translatedSequent_structEquiv_iff.mp (hex.symm.trans h')
  exact Prod.ext hΔ.symm hC.symm

/-- Characterization of intuitionistic polarizability via structural equivalence to a translated
sequent $(\widehat{\Delta}^\perp, \widehat{C})$. -/
theorem isIntPolarizable_iff_exists_structEquiv_translatedSequent
    (Γ : BinTree (ClassForm I At)) :
    IsIntPolarizable Γ ↔
      ∃ (Δ : Struct (IntForm I At)) (C : IntForm I At), StructEquiv Γ (translatedSequent Δ C) := by
  constructor
  · intro h
    obtain ⟨⟨Δ, C⟩, hEq, _⟩ := polarizable_unique_ntrans_trans h
    exact ⟨Δ, C, hEq⟩
  · rintro ⟨Δ, C, hEq⟩
    exact hEq.isIntPolarizable_iff.mpr (isIntPolarizable_translatedSequent Δ C)

/-- Context lifting along structural equivalence to a translated sequent: if `S₀` is structurally
equivalent to $(\widehat{\Gamma}^\perp, \widehat{C})$, then `S₀ = (ntransCtx Θ₀).fill (.leaf
C.trans)` for an intuitionistic context `Θ₀` with `designateRev Θ₀ = Γ` and
`designate (ntransCtx Θ₀) = ntransStruct Γ`. -/
theorem exists_ntransCtx_of_structEquiv_translatedSequent
    {S₀ : BinTree (ClassForm I At)} {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hEq : StructEquiv S₀ (translatedSequent Γ C)) :
    ∃ Θ₀ : Ctx (IntForm I At),
      S₀ = (ntransCtx Θ₀).fill (.leaf C.trans) ∧
        designateRev Θ₀ = Γ ∧
        designate (ntransCtx Θ₀) = ntransStruct Γ := by
  have hpol : IsIntPolarizable S₀ :=
    hEq.isIntPolarizable_iff.mpr (isIntPolarizable_translatedSequent Γ C)
  obtain ⟨Θ, C', rfl, hN⟩ := hpol
  obtain ⟨Θ₀, rfl⟩ := exists_ntransCtx_of_all_ntrans hN
  have hex : StructEquiv (translatedSequent (designateRev Θ₀) C')
      ((ntransCtx Θ₀).fill (.leaf C'.trans)) := by
    have hd := designate_correct (ntransCtx Θ₀) (.leaf C'.trans)
    rwa [designate_ntransCtx, ← translatedSequent_def] at hd
  obtain ⟨hΓ, hC⟩ := translatedSequent_structEquiv_iff.mp (hex.trans hEq)
  subst hC
  exact ⟨Θ₀, rfl, hΓ, by rw [designate_ntransCtx, hΓ]⟩

end CanonicalUniqueness

end Papers.arxiv_2307_03059
