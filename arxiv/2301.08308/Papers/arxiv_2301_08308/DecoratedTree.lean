module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_08308.Defs

/-!
# Decorated Rooted Trees, Integral Polynomials, and Terminal-Branch Invariants

This module develops the combinatorics, algebraic translation, evaluation, operator-linearity
criteria, and terminal-branch invariants $E(T), N(T), D(T)$ for vertex-edge decorated rooted trees
and forests in Gustavson and Rosen (`arXiv:2301.08308v1`, Sections 2–4), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_08308

/-! ### 1. Positions, Trunk Pruning, and Subtree Replacement -/

namespace DecoratedTree
section Positions
variable {B Ω : Type*}

/-- Characterization of `T.subtreeAt (i :: q) = some S`. -/
theorem subtreeAt_cons_eq_some_iff {T S : DecoratedTree B Ω} {i : ℕ} {q : List ℕ} :
    T.subtreeAt (i :: q) = some S ↔
      ∃ ω c, T.branches[i]? = some (ω, c) ∧ c.subtreeAt q = some S := by
  rw [subtreeAt_cons]
  cases T.branches[i]? with
  | none => simp
  | some x =>
    rcases x with ⟨ω₀, c₀⟩
    simp

/-- Looking up a concatenated address `p ++ q` composes `subtreeAt p` with `subtreeAt q`. -/
theorem subtreeAt_append (T : DecoratedTree B Ω) (p q : List ℕ) :
    T.subtreeAt (p ++ q) = (T.subtreeAt p).bind fun S ↦ S.subtreeAt q := by
  induction p generalizing T with
  | nil => simp
  | cons i p ih =>
    simp only [List.cons_append, subtreeAt_cons]
    cases T.branches[i]? with | none => rfl | some x => exact ih x.2

/-- Definitional characterization of `ValidPos`. -/
theorem validPos_def (T : DecoratedTree B Ω) (p : List ℕ) :
    T.ValidPos p ↔ (T.subtreeAt p).isSome := Iff.rfl

/-- The root address `[]` is always a valid position. -/
theorem validPos_nil (T : DecoratedTree B Ω) : T.ValidPos [] := rfl

/-- A position `p` is valid in `T` iff `T.subtreeAt p` returns some subtree. -/
theorem validPos_iff_exists_subtreeAt (T : DecoratedTree B Ω) (p : List ℕ) :
    T.ValidPos p ↔ ∃ S, T.subtreeAt p = some S := Option.isSome_iff_exists

/-- Characterization of validity for a nonempty address `i :: p`. -/
theorem validPos_cons_iff (T : DecoratedTree B Ω) (i : ℕ) (p : List ℕ) :
    T.ValidPos (i :: p) ↔ ∃ x, T.branches[i]? = some x ∧ x.2.ValidPos p := by
  rw [validPos_def, subtreeAt_cons]; cases T.branches[i]? <;> simp

/-- Valid positions are closed under taking list prefixes. -/
theorem ValidPos.of_append {T : DecoratedTree B Ω} {p q : List ℕ}
    (h : T.ValidPos (p ++ q)) : T.ValidPos p := by
  rw [validPos_def, subtreeAt_append] at h
  cases hsub : T.subtreeAt p <;> simp [hsub] at h ⊢

/-- Adjoining `U` at a valid position `p` of `T.trunkAt p` agrees with `T.replaceAt p U`. -/
theorem trunkAt_replaceAt_eq {T : DecoratedTree B Ω} {p : List ℕ} (U : DecoratedTree B Ω)
    (hp : T.ValidPos p) : (T.trunkAt p).replaceAt p U = T.replaceAt p U := by
  induction p generalizing T with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨⟨ω, c⟩, hx, hc⟩ := (T.validPos_cons_iff i p).mp hp
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hx
    simp only [trunkAt_cons, replaceAt_cons, hx, branches_node, label_node,
      List.getElem?_set_self hi, List.set_set, ih hc]

/-- Replacing position `p` by its existing subtree `S` leaves `T` unchanged. -/
theorem replaceAt_subtreeAt {T S : DecoratedTree B Ω} {p : List ℕ}
    (hSub : T.subtreeAt p = some S) : T.replaceAt p S = T := by
  induction p generalizing T with
  | nil => simp_all
  | cons i p ih =>
    obtain ⟨ω, c, hx, hq⟩ := subtreeAt_cons_eq_some_iff.mp hSub
    obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hx
    simp only [replaceAt_cons, hx, ih hq]
    rw [← hget, List.set_getElem_self, node_label_branches]

/-- Looking up position `p` after `T.replaceAt p U` at a valid position returns `some U`. -/
theorem subtreeAt_replaceAt_self {T : DecoratedTree B Ω} {p : List ℕ}
    (U : DecoratedTree B Ω) (hp : T.ValidPos p) :
    (T.replaceAt p U).subtreeAt p = some U := by
  induction p generalizing T with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨⟨ω, c⟩, hx, hc⟩ := (T.validPos_cons_iff i p).mp hp
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hx
    simp only [replaceAt_cons, hx, subtreeAt_cons, branches_node,
      List.getElem?_set_self hi, ih hc]

end Positions

/-! ### 2. Grafting, Extension, and Forest Operations -/

section TreeOperations
variable {B Ω : Type*}

/-- Definitional equation for `DecoratedTree.single`. -/
theorem single_def (b : B) : (single b : DecoratedTree B Ω) = .node b [] := rfl

/-- Definitional equation for `DecoratedTree.graft`. -/
theorem graft_def [Mul B] (T U : DecoratedTree B Ω) :
    T.graft U = .node (T.label * U.label) (T.branches ++ U.branches) := by
  cases T; cases U; rfl

end TreeOperations
end DecoratedTree

namespace DecoratedForest
section ForestOperations
variable {B Ω : Type*}

/-- View a single decorated tree `T` as a singleton forest `{T}`. -/
@[expose] def ofTree (T : DecoratedTree B Ω) : DecoratedForest B Ω := {T}
theorem ofTree_def (T : DecoratedTree B Ω) : ofTree T = ({T} : DecoratedForest B Ω) := rfl

/-- Bilinear extension of the grafting product $\veebar$ to decorated forests. -/
@[expose] def graft [Mul B] (F₁ F₂ : DecoratedForest B Ω) : DecoratedForest B Ω :=
  F₁.bind fun T₁ ↦ F₂.map fun T₂ ↦ T₁.graft T₂
theorem graft_def [Mul B] (F₁ F₂ : DecoratedForest B Ω) :
    graft F₁ F₂ = F₁.bind fun T₁ ↦ F₂.map fun T₂ ↦ T₁.graft T₂ := rfl
@[simp, grind =] theorem zero_graft [Mul B] (F : DecoratedForest B Ω) : graft 0 F = 0 :=
  Multiset.zero_bind _
@[simp, grind =] theorem graft_zero [Mul B] (F : DecoratedForest B Ω) : graft F 0 = 0 := by
  induction F using Multiset.induction_on with | empty => rfl | cons _ _ _ => simp [graft]
@[simp, grind =] theorem add_graft [Mul B] (F₁ F₂ G : DecoratedForest B Ω) :
    graft (F₁ + F₂) G = graft F₁ G + graft F₂ G := Multiset.add_bind F₁ F₂ _
@[simp, grind =] theorem cons_graft [Mul B] (T : DecoratedTree B Ω) (F₁ F₂ : DecoratedForest B Ω) :
    graft (T ::ₘ F₁) F₂ = F₂.map (T.graft ·) + graft F₁ F₂ := Multiset.cons_bind T F₁ _
@[simp, grind =] theorem singleton_graft_singleton [Mul B] (T₁ T₂ : DecoratedTree B Ω) :
    graft ({T₁} : DecoratedForest B Ω) {T₂} = {T₁.graft T₂} := by simp [graft]

/-- Additive extension of $\Lambda_\omega$ to decorated forests. -/
@[expose] def extend [One B] (ω : Ω) (F : DecoratedForest B Ω) : DecoratedForest B Ω :=
  F.map (DecoratedTree.extend ω)
theorem extend_def [One B] (ω : Ω) (F : DecoratedForest B Ω) :
    extend ω F = F.map (DecoratedTree.extend ω) := rfl
@[simp, grind =] theorem extend_zero [One B] (ω : Ω) :
    extend ω (0 : DecoratedForest B Ω) = 0 := Multiset.map_zero _
@[simp, grind =] theorem extend_add [One B] (ω : Ω) (F₁ F₂ : DecoratedForest B Ω) :
    extend ω (F₁ + F₂) = extend ω F₁ + extend ω F₂ := Multiset.map_add _ F₁ F₂
@[simp, grind =] theorem extend_cons [One B] (ω : Ω) (T : DecoratedTree B Ω)
    (F : DecoratedForest B Ω) :
    extend ω (T ::ₘ F) = T.extend ω ::ₘ extend ω F := Multiset.map_cons _ T F
@[simp, grind =] theorem extend_singleton [One B] (ω : Ω) (T : DecoratedTree B Ω) :
    extend ω ({T} : DecoratedForest B Ω) = {T.extend ω} := Multiset.map_singleton _ T

end ForestOperations
end DecoratedForest

/-! ### 3. Translation Between Trees, Forests, Monomials, and Integral Expressions -/

namespace MonomialIntegralPoly
variable {B Ω : Type*}

/-- Embed a syntactic operated monomial into `IntegralExpr B Ω`. -/
@[expose] def toIntegralExpr : MonomialIntegralPoly B Ω → IntegralExpr B Ω
  | .coeff b => .coeff b
  | .consIntOp ω arg rest => .mul (.intOp ω arg.toIntegralExpr) rest.toIntegralExpr

/-- Convert a syntactic operated monomial into its corresponding `DecoratedTree`. -/
@[expose] def toDecoratedTree : MonomialIntegralPoly B Ω → DecoratedTree B Ω
  | .coeff b => .node b []
  | .consIntOp ω arg rest =>
    let T := rest.toDecoratedTree; .node T.label ((ω, arg.toDecoratedTree) :: T.branches)

@[simp, grind =] theorem toDecoratedTree_coeff (b : B) :
    (coeff b : MonomialIntegralPoly B Ω).toDecoratedTree = .node b [] := rfl
@[simp, grind =] theorem toDecoratedTree_consIntOp (ω : Ω)
    (arg rest : MonomialIntegralPoly B Ω) :
    (consIntOp ω arg rest).toDecoratedTree = .node rest.toDecoratedTree.label
      ((ω, arg.toDecoratedTree) :: rest.toDecoratedTree.branches) := rfl

end MonomialIntegralPoly

namespace DecoratedTree
section Translation
variable {B Ω : Type*}

/-- Convert a `DecoratedTree` into a syntactic `MonomialIntegralPoly`. -/
@[expose] def toMonomialIntegralPoly : DecoratedTree B Ω → MonomialIntegralPoly B Ω
  | .node b bs => fromBranches b bs
where
  /-- Helper accumulating branches into nested `MonomialIntegralPoly.consIntOp` terms. -/
  fromBranches (b : B) : List (Ω × DecoratedTree B Ω) → MonomialIntegralPoly B Ω
    | [] => .coeff b
    | (ω, c) :: rest => .consIntOp ω (toMonomialIntegralPoly c) (fromBranches b rest)

private theorem toDecoratedTree_fromBranches (b : B) (bs : List (Ω × DecoratedTree B Ω))
    (ih : ∀ x ∈ bs, x.2.toMonomialIntegralPoly.toDecoratedTree = x.2) :
    (toMonomialIntegralPoly.fromBranches b bs).toDecoratedTree = .node b bs := by
  induction bs with
  | nil => rfl
  | cons x rest ihList =>
    rcases x with ⟨ω, c⟩
    simp [toMonomialIntegralPoly.fromBranches,
      ihList fun y hy ↦ ih y (List.mem_cons_of_mem _ hy), ih (ω, c) List.mem_cons_self]

/-- Canonical bijection between decorated rooted trees and syntactic monomial integral
polynomials. -/
def equivMonomialIntegralPoly : DecoratedTree B Ω ≃ MonomialIntegralPoly B Ω where
  toFun := toMonomialIntegralPoly
  invFun := MonomialIntegralPoly.toDecoratedTree
  left_inv T := by induction T with | node b bs ih => exact toDecoratedTree_fromBranches b bs ih
  right_inv m := by
    induction m with
    | coeff b => rfl
    | consIntOp ω arg rest iharg ihrest =>
      cases hr : rest.toDecoratedTree with
      | node b bs =>
        have hbs : toMonomialIntegralPoly.fromBranches b bs = rest := by
          simpa [toMonomialIntegralPoly, hr] using ihrest
        simp [hr, toMonomialIntegralPoly, toMonomialIntegralPoly.fromBranches, iharg, hbs]

@[simp] theorem equivMonomialIntegralPoly_apply (T : DecoratedTree B Ω) :
    equivMonomialIntegralPoly T = T.toMonomialIntegralPoly := by simp [equivMonomialIntegralPoly]
@[simp] theorem equivMonomialIntegralPoly_symm_apply (m : MonomialIntegralPoly B Ω) :
    equivMonomialIntegralPoly.symm m = m.toDecoratedTree := by simp [equivMonomialIntegralPoly]

/-- Translate a decorated rooted tree into an `IntegralExpr`. -/
@[expose] def toIntegralExpr [One B] : DecoratedTree B Ω → IntegralExpr B Ω
  | .node b [] => .coeff b
  | .node b (x :: xs) => .mul (.coeff b) (branchesToIntegralExpr (x :: xs))
where
  /-- Helper translating a non-empty branch list into a product of operated sub-expressions. -/
  branchesToIntegralExpr : List (Ω × DecoratedTree B Ω) → IntegralExpr B Ω
    | [] => .coeff 1
    | [(ω, c)] => .intOp ω (toIntegralExpr c)
    | (ω, c) :: x₂ :: rest =>
      .mul (.intOp ω (toIntegralExpr c)) (branchesToIntegralExpr (x₂ :: rest))

@[simp, grind =] theorem toIntegralExpr_node_nil [One B] (b : B) :
    (DecoratedTree.node b ([] : List (Ω × DecoratedTree B Ω))).toIntegralExpr = .coeff b := rfl
@[simp, grind =] theorem toIntegralExpr_node_singleton [One B] (b : B) (ω : Ω)
    (c : DecoratedTree B Ω) :
    (DecoratedTree.node b [(ω, c)]).toIntegralExpr = .mul (.coeff b) (.intOp ω c.toIntegralExpr) :=
  rfl

end Translation
end DecoratedTree

namespace DecoratedForest

/-- Sum the `IntegralExpr` translations of an ordered list of decorated trees. -/
@[expose] def listToIntegralExpr {B Ω : Type*} [One B] :
    List (DecoratedTree B Ω) → IntegralExpr B Ω
  | [] => .zero
  | T :: rest => .add T.toIntegralExpr (listToIntegralExpr rest)

/-- Translate a decorated forest into an `IntegralExpr` via `Quotient.out`. -/
@[expose] noncomputable def toIntegralExpr {B Ω : Type*} [One B] (F : DecoratedForest B Ω) :
    IntegralExpr B Ω := listToIntegralExpr F.out

end DecoratedForest

namespace IntegralExpr
section ToForest
variable {B Ω : Type*} [CommRing B]

/-- Expand an `IntegralExpr` into a `DecoratedForest` using `graft`, root negation, and `extend`. -/
@[expose] def toForest : IntegralExpr B Ω → DecoratedForest B Ω
  | .coeff b => {.node b []}
  | .zero => 0
  | .add e₁ e₂ => e₁.toForest + e₂.toForest
  | .neg e => e.toForest.map DecoratedTree.negRoot
  | .mul e₁ e₂ => DecoratedForest.graft e₁.toForest e₂.toForest
  | .intOp ω e => DecoratedForest.extend ω e.toForest

@[simp, grind =] theorem toForest_coeff (b : B) :
    (coeff b : IntegralExpr B Ω).toForest = {.node b []} := rfl
@[simp, grind =] theorem toForest_zero : (zero : IntegralExpr B Ω).toForest = 0 := rfl
@[simp, grind =] theorem toForest_add (e₁ e₂ : IntegralExpr B Ω) :
    (add e₁ e₂).toForest = e₁.toForest + e₂.toForest := rfl
@[simp, grind =] theorem toForest_neg (e : IntegralExpr B Ω) :
    (neg e).toForest = e.toForest.map DecoratedTree.negRoot := rfl
@[simp, grind =] theorem toForest_mul (e₁ e₂ : IntegralExpr B Ω) :
    (mul e₁ e₂).toForest = DecoratedForest.graft e₁.toForest e₂.toForest := rfl
@[simp, grind =] theorem toForest_intOp (ω : Ω) (e : IntegralExpr B Ω) :
    (intOp ω e).toForest = DecoratedForest.extend ω e.toForest := rfl

end ToForest
end IntegralExpr

/-! ### 4. Algebraic Evaluation of Trees, Forests, and Integral Expressions -/

section Evaluation
variable {R A B Ω : Type*} [CommSemiring R] [CommRing A] [Module R A] [CommRing B]
variable (φ : B →+* A) (P : Ω → A →ₗ[R] A)

/-- Evaluate a `DecoratedTree B Ω` in `A` along `φ : B →+* A` and `P : Ω → A →ₗ[R] A`. -/
@[expose] def DecoratedTree.evalWith : DecoratedTree B Ω → A
  | .node b bs => φ b * (bs.attach.map fun ⟨x, _⟩ ↦ P x.1 (x.2.evalWith)).prod
decreasing_by have h := List.sizeOf_lt_of_mem ‹_›; cases x; simp_all; omega

@[simp, grind =] theorem DecoratedTree.evalWith_node (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    DecoratedTree.evalWith φ P (.node b bs) =
      φ b * (bs.map fun x ↦ P x.1 (x.2.evalWith φ P)).prod := by
  rw [DecoratedTree.evalWith, List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Evaluate a `DecoratedForest B Ω` by summing the evaluations of its trees. -/
@[expose] def DecoratedForest.evalWith (F : DecoratedForest B Ω) : A :=
  (F.map (DecoratedTree.evalWith φ P)).sum
theorem DecoratedForest.evalWith_def (F : DecoratedForest B Ω) :
    DecoratedForest.evalWith φ P F = (F.map (DecoratedTree.evalWith φ P)).sum := rfl
@[simp, grind =] theorem DecoratedForest.evalWith_zero :
    DecoratedForest.evalWith φ P (0 : DecoratedForest B Ω) = 0 := by simp [DecoratedForest.evalWith]
@[simp, grind =] theorem DecoratedForest.evalWith_add (F₁ F₂ : DecoratedForest B Ω) :
    DecoratedForest.evalWith φ P (F₁ + F₂) =
      DecoratedForest.evalWith φ P F₁ + DecoratedForest.evalWith φ P F₂ := by
  simp [DecoratedForest.evalWith]
@[simp, grind =] theorem DecoratedForest.evalWith_cons (T : DecoratedTree B Ω)
    (F : DecoratedForest B Ω) :
    DecoratedForest.evalWith φ P (T ::ₘ F) =
      T.evalWith φ P + DecoratedForest.evalWith φ P F := by simp [DecoratedForest.evalWith]
@[simp, grind =] theorem DecoratedForest.evalWith_singleton (T : DecoratedTree B Ω) :
    DecoratedForest.evalWith φ P ({T} : DecoratedForest B Ω) = T.evalWith φ P := by
  simp [DecoratedForest.evalWith]
@[simp, grind =] theorem DecoratedForest.evalWith_ofTree (T : DecoratedTree B Ω) :
    DecoratedForest.evalWith φ P (DecoratedForest.ofTree T) = T.evalWith φ P := by
  simp [DecoratedForest.ofTree]

/-- Evaluate an `IntegralExpr B Ω` in `A` along `φ : B →+* A` and `P : Ω → A →ₗ[R] A`. -/
@[expose] def IntegralExpr.evalWith : IntegralExpr B Ω → A
  | .coeff b => φ b
  | .zero => 0
  | .add e₁ e₂ => e₁.evalWith + e₂.evalWith
  | .neg e => -(e.evalWith)
  | .mul e₁ e₂ => e₁.evalWith * e₂.evalWith
  | .intOp ω e => P ω e.evalWith

@[simp, grind =] theorem IntegralExpr.evalWith_coeff (b : B) :
    (IntegralExpr.coeff b).evalWith φ P = φ b := rfl
@[simp, grind =] theorem IntegralExpr.evalWith_zero :
    (IntegralExpr.zero : IntegralExpr B Ω).evalWith φ P = 0 := rfl
@[simp, grind =] theorem IntegralExpr.evalWith_add (e₁ e₂ : IntegralExpr B Ω) :
    (e₁.add e₂).evalWith φ P = e₁.evalWith φ P + e₂.evalWith φ P := rfl
@[simp, grind =] theorem IntegralExpr.evalWith_neg (e : IntegralExpr B Ω) :
    e.neg.evalWith φ P = -(e.evalWith φ P) := rfl
@[simp, grind =] theorem IntegralExpr.evalWith_mul (e₁ e₂ : IntegralExpr B Ω) :
    (e₁.mul e₂).evalWith φ P = e₁.evalWith φ P * e₂.evalWith φ P := rfl
@[simp, grind =] theorem IntegralExpr.evalWith_intOp (ω : Ω) (e : IntegralExpr B Ω) :
    (e.intOp ω).evalWith φ P = P ω (e.evalWith φ P) := rfl

/-- Evaluating $T \veebar U$ multiplies the evaluations of $T$ and $U$. -/
@[simp, grind =] theorem DecoratedTree.evalWith_graft (T U : DecoratedTree B Ω) :
    (T.graft U).evalWith φ P = T.evalWith φ P * U.evalWith φ P := by
  cases T; cases U; simp [mul_mul_mul_comm]

/-- Evaluating the forest grafting product multiplies the evaluations of the two forests. -/
@[simp, grind =] theorem DecoratedForest.evalWith_graft (F₁ F₂ : DecoratedForest B Ω) :
    DecoratedForest.evalWith φ P (DecoratedForest.graft F₁ F₂) =
      DecoratedForest.evalWith φ P F₁ * DecoratedForest.evalWith φ P F₂ := by
  have hmap : ∀ (T₁ : DecoratedTree B Ω) (G : DecoratedForest B Ω),
      DecoratedForest.evalWith φ P (G.map (T₁.graft ·)) =
        T₁.evalWith φ P * DecoratedForest.evalWith φ P G := fun T₁ G ↦ by
    induction G using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih, mul_add]
  induction F₁ using Multiset.induction_on with
  | empty => simp | cons _ _ ih => simp [hmap, ih, add_mul]

/-- Evaluating $\Lambda_\omega(T)$ applies $P_\omega$ to the evaluation of $T$. -/
@[simp, grind =] theorem DecoratedTree.evalWith_extend (ω : Ω) (T : DecoratedTree B Ω) :
    (T.extend ω).evalWith φ P = P ω (T.evalWith φ P) := by
  rw [DecoratedTree.extend_def]
  simp

/-- Evaluating $\Lambda_\omega(F)$ applies $P_\omega$ to the evaluation of $F$. -/
@[simp, grind =] theorem DecoratedForest.evalWith_extend (ω : Ω) (F : DecoratedForest B Ω) :
    DecoratedForest.evalWith φ P (DecoratedForest.extend ω F) =
      P ω (DecoratedForest.evalWith φ P F) := by
  induction F using Multiset.induction_on with | empty => simp | cons T F ih => simp [ih]

@[simp, grind =] theorem DecoratedTree.evalWith_negRoot (T : DecoratedTree B Ω) :
    T.negRoot.evalWith φ P = -(T.evalWith φ P) := by cases T; simp

/-- Translating a `DecoratedTree` to an `IntegralExpr` preserves `evalWith`. -/
@[simp, grind =] theorem DecoratedTree.evalWith_toIntegralExpr (T : DecoratedTree B Ω) :
    T.toIntegralExpr.evalWith φ P = T.evalWith φ P := by
  induction T with
  | node b bs ih =>
    cases bs with
    | nil => simp [DecoratedTree.toIntegralExpr]
    | cons x xs =>
      simp only [DecoratedTree.toIntegralExpr, IntegralExpr.evalWith_mul,
        IntegralExpr.evalWith_coeff, DecoratedTree.evalWith_node]; congr 1
      have hbr : ∀ l : List (Ω × DecoratedTree B Ω), l ≠ [] →
          (∀ y ∈ l, y.2.toIntegralExpr.evalWith φ P = y.2.evalWith φ P) →
          (DecoratedTree.toIntegralExpr.branchesToIntegralExpr l).evalWith φ P =
            (l.map fun y ↦ P y.1 (y.2.evalWith φ P)).prod := by
        intro l; induction l with
        | nil => intro hne; exact (hne rfl).elim
        | cons y ys ihl =>
          rcases y with ⟨ω, c⟩; cases ys with
          | nil =>
            exact fun _ hy ↦ by simp [DecoratedTree.toIntegralExpr.branchesToIntegralExpr,
              hy (ω, c) List.mem_cons_self]
          | cons y₂ ys' =>
            intro _ hy
            rw [DecoratedTree.toIntegralExpr.branchesToIntegralExpr, IntegralExpr.evalWith_mul,
              IntegralExpr.evalWith_intOp, hy (ω, c) List.mem_cons_self,
              ihl (List.cons_ne_nil _ _) fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)]; rfl
      exact hbr (x :: xs) (List.cons_ne_nil _ _) ih

/-- Translating a `DecoratedForest` to an `IntegralExpr` preserves `evalWith`. -/
@[simp, grind =] theorem DecoratedForest.evalWith_toIntegralExpr (F : DecoratedForest B Ω) :
    (DecoratedForest.toIntegralExpr F).evalWith φ P = DecoratedForest.evalWith φ P F := by
  have hlist : ∀ L : List (DecoratedTree B Ω),
      (DecoratedForest.listToIntegralExpr L).evalWith φ P =
        DecoratedForest.evalWith φ P (Multiset.ofList L) := by
    intro L; induction L with
    | nil => simp [DecoratedForest.listToIntegralExpr]
    | cons T rest ih =>
      simp [DecoratedForest.listToIntegralExpr, ih, ← Multiset.cons_coe]
  have hrep : (Multiset.ofList F.out : DecoratedForest B Ω) = F := Quotient.out_eq F
  rw [DecoratedForest.toIntegralExpr, hlist, hrep]

/-- Expanding an `IntegralExpr` into a `DecoratedForest` preserves `evalWith`. -/
@[simp, grind =] theorem IntegralExpr.evalWith_toForest (e : IntegralExpr B Ω) :
    DecoratedForest.evalWith φ P e.toForest = e.evalWith φ P := by
  induction e with
  | coeff _ | zero => simp
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | intOp _ _ ih => simp [ih]
  | neg e ih =>
    rw [IntegralExpr.toForest_neg, IntegralExpr.evalWith_neg, ← ih]
    induction e.toForest using Multiset.induction_on with
    | empty => simp | cons T F ihF => simp [ihF, add_comm]

private theorem list_prod_set_add {M : Type*} [CommSemiring M] (L : List M) (i : ℕ)
    (hi : i < L.length) (y₁ y₂ : M) :
    (L.set i (y₁ + y₂)).prod = (L.set i y₁).prod + (L.set i y₂).prod := by
  induction L generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp [add_mul]
    | succ j => simp [ih j (Nat.lt_of_succ_lt_succ hi), mul_add]

/-- Replacing a subtree `S` at position `p` in `T` by `U` with equal evaluation preserves
`evalWith`. -/
theorem DecoratedTree.evalWith_replaceAt_congr {T S U : DecoratedTree B Ω} {p : List ℕ}
    (hSub : T.subtreeAt p = some S) (hEq : S.evalWith φ P = U.evalWith φ P) :
    (T.replaceAt p U).evalWith φ P = T.evalWith φ P := by
  induction p generalizing T with
  | nil => simp_all
  | cons i q ih =>
    obtain ⟨ω, c, hx, hq⟩ := DecoratedTree.subtreeAt_cons_eq_some_iff.mp hSub
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    rw [DecoratedTree.replaceAt_cons, hx, DecoratedTree.evalWith_node, List.map_set, ih hq]
    have hmap_get : (T.branches.map fun y ↦ P y.1 (y.2.evalWith φ P))[i]'(by simpa using hi) =
        P ω (c.evalWith φ P) := by simp [hget]
    rw [← hmap_get, List.set_getElem_self, ← DecoratedTree.evalWith_node,
      DecoratedTree.node_label_branches]

/-- Contextual linearity of tree evaluation across an additive subtree replacement. -/
theorem DecoratedTree.evalWith_replaceAt_add {T S U₁ U₂ : DecoratedTree B Ω} {p : List ℕ}
    (hSub : T.subtreeAt p = some S)
    (hEq : S.evalWith φ P = U₁.evalWith φ P + U₂.evalWith φ P) :
    (T.replaceAt p U₁).evalWith φ P + (T.replaceAt p U₂).evalWith φ P = T.evalWith φ P := by
  induction p generalizing T with
  | nil => simp_all
  | cons i q ih =>
    obtain ⟨ω, c, hx, hq⟩ := DecoratedTree.subtreeAt_cons_eq_some_iff.mp hSub
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    let L : List A := T.branches.map fun y ↦ P y.1 (y.2.evalWith φ P)
    have hiL : i < L.length := by simpa [L] using hi
    have hP : P ω ((c.replaceAt q U₁).evalWith φ P) + P ω ((c.replaceAt q U₂).evalWith φ P) =
        L[i] := by simp [L, hget, ← map_add, ih hq]
    rw [← T.node_label_branches, DecoratedTree.evalWith_node, DecoratedTree.node_label_branches]
    simp only [DecoratedTree.replaceAt_cons, hx, DecoratedTree.evalWith_node, List.map_set]
    change φ T.label * (L.set i (P ω ((c.replaceAt q U₁).evalWith φ P))).prod +
        φ T.label * (L.set i (P ω ((c.replaceAt q U₂).evalWith φ P))).prod = φ T.label * L.prod
    rw [← mul_add, ← list_prod_set_add L i hiL, hP, List.set_getElem_self]

end Evaluation

section DirectEval
variable {R A Ω : Type*} [CommSemiring R] [CommRing A] [Module R A] (P : Ω → A →ₗ[R] A)

/-- Direct evaluation of a `DecoratedTree A Ω` in `A` along `P : Ω → A →ₗ[R] A`. -/
@[expose] def DecoratedTree.eval (T : DecoratedTree A Ω) : A := T.evalWith (RingHom.id A) P
theorem DecoratedTree.eval_def (T : DecoratedTree A Ω) :
    T.eval P = T.evalWith (RingHom.id A) P := rfl

/-- Direct evaluation of a `DecoratedForest A Ω` in `A` along `P : Ω → A →ₗ[R] A`. -/
@[expose] def DecoratedForest.eval (F : DecoratedForest A Ω) : A :=
  DecoratedForest.evalWith (RingHom.id A) P F
theorem DecoratedForest.eval_def (F : DecoratedForest A Ω) :
    DecoratedForest.eval P F = DecoratedForest.evalWith (RingHom.id A) P F := rfl

/-- Direct evaluation of an `IntegralExpr A Ω` in `A` along `P : Ω → A →ₗ[R] A`. -/
@[expose] def IntegralExpr.eval (e : IntegralExpr A Ω) : A := e.evalWith (RingHom.id A) P
theorem IntegralExpr.eval_def (e : IntegralExpr A Ω) :
    e.eval P = e.evalWith (RingHom.id A) P := rfl

end DirectEval

/-! ### 5. Branching Points and Operator Linearity -/

namespace DecoratedTree
section Branching
variable {B Ω : Type*}

/-- Boolean test checking whether `T` contains a node with at least two outgoing branches. -/
@[expose] def hasBranchingBool : DecoratedTree B Ω → Bool
  | .node _ bs => decide (2 ≤ bs.length) || bs.attach.any fun ⟨x, _⟩ ↦ x.2.hasBranchingBool
decreasing_by have h := List.sizeOf_lt_of_mem ‹_›; cases x; simp_all; omega

@[simp, grind =] theorem hasBranchingBool_node (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).hasBranchingBool =
      (decide (2 ≤ bs.length) || bs.any fun x ↦ x.2.hasBranchingBool) := by
  rw [hasBranchingBool]; congr 1; exact Bool.eq_iff_iff.mpr (by simp)

/-- `T` has a branching point if `T.hasBranchingBool = true`. -/
@[expose] def HasBranchingPoint (T : DecoratedTree B Ω) : Prop := T.hasBranchingBool = true
theorem hasBranchingPoint_def (T : DecoratedTree B Ω) :
    T.HasBranchingPoint ↔ T.hasBranchingBool = true := Iff.rfl
instance instDecidablePredHasBranchingPoint : DecidablePred (@HasBranchingPoint B Ω) :=
  fun T ↦ inferInstanceAs (Decidable (T.hasBranchingBool = true))

/-- `T` is branchless (a chain) if it contains no branching points. -/
@[expose] def IsBranchless (T : DecoratedTree B Ω) : Prop := ¬ T.HasBranchingPoint
theorem isBranchless_def (T : DecoratedTree B Ω) :
    T.IsBranchless ↔ ¬ T.HasBranchingPoint := Iff.rfl
instance instDecidablePredIsBranchless : DecidablePred (@IsBranchless B Ω) :=
  fun T ↦ inferInstanceAs (Decidable (¬ T.HasBranchingPoint))

@[grind =] theorem isBranchless_iff_hasBranchingBool_eq_false {T : DecoratedTree B Ω} :
    T.IsBranchless ↔ T.hasBranchingBool = false := by
  rw [isBranchless_def, hasBranchingPoint_def, Bool.not_eq_true]
theorem hasBranchingPoint_node_iff (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).HasBranchingPoint ↔
      2 ≤ bs.length ∨ ∃ x ∈ bs, x.2.HasBranchingPoint := by simp [hasBranchingPoint_def]
@[simp, grind =] theorem isBranchless_node_iff (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).IsBranchless ↔ bs.length < 2 ∧ ∀ x ∈ bs, x.2.IsBranchless := by
  rw [isBranchless_def, hasBranchingPoint_node_iff]; push Not; exact Iff.rfl
@[simp] theorem not_hasBranchingPoint_single (b : B) :
    ¬ (single b : DecoratedTree B Ω).HasBranchingPoint := by
  simp [single_def, hasBranchingPoint_node_iff]
@[simp] theorem isBranchless_single (b : B) : (single b : DecoratedTree B Ω).IsBranchless := by
  simp [single_def]
@[simp] theorem hasBranchingPoint_node_singleton_iff (b : B) (ω : Ω) (c : DecoratedTree B Ω) :
    (DecoratedTree.node b [(ω, c)]).HasBranchingPoint ↔ c.HasBranchingPoint := by
  simp [hasBranchingPoint_node_iff]

/-- `T` has a branching point iff some valid position `p` roots a subtree `S` with `2 ≤`
branches. -/
theorem hasBranchingPoint_iff_exists_pos (T : DecoratedTree B Ω) :
    T.HasBranchingPoint ↔ ∃ p S, T.subtreeAt p = some S ∧ 2 ≤ S.branches.length := by
  induction T with
  | node b bs ih =>
    rw [hasBranchingPoint_node_iff]; refine ⟨?_, ?_⟩
    · rintro (h2 | ⟨x, hx, hxB⟩)
      · exact ⟨[], .node b bs, rfl, h2⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨q, S, hq, hS⟩ := (ih bs[i] hx).mp hxB
        exact ⟨i :: q, S, by simp [List.getElem?_eq_getElem hi, hq], hS⟩
    · rintro ⟨_ | ⟨i, q⟩, S, hp, hS⟩
      · simp only [subtreeAt_nil, Option.some.injEq] at hp; subst hp; exact Or.inl hS
      · obtain ⟨ω, c, hx, hq⟩ := subtreeAt_cons_eq_some_iff.mp hp
        have hmem := List.mem_of_getElem? hx
        exact Or.inr ⟨(ω, c), hmem, (ih (ω, c) hmem).mpr ⟨q, S, hq, hS⟩⟩

/-- Every tree with a branching point has a deepest branching position whose children are all
branchless chains. -/
theorem exists_max_branching_pos_of_hasBranchingPoint {T : DecoratedTree B Ω}
    (hT : T.HasBranchingPoint) :
    ∃ p S, T.subtreeAt p = some S ∧ 2 ≤ S.branches.length ∧
      ∀ x ∈ S.branches, x.2.IsBranchless := by
  induction T with
  | node b bs ih =>
    by_cases hex : ∃ x ∈ bs, x.2.HasBranchingPoint
    · obtain ⟨x, hx, hxB⟩ := hex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨q, S, hq, hS, hbl⟩ := ih bs[i] hx hxB
      exact ⟨i :: q, S, by simp [List.getElem?_eq_getElem hi, hq], hS, hbl⟩
    · push Not at hex
      rcases (hasBranchingPoint_node_iff b bs).mp hT with h2 | ⟨x, hx, hxB⟩
      · exact ⟨[], .node b bs, rfl, h2, hex⟩
      · exact (hex x hx hxB).elim

/-- Every branchless decorated tree translates to an `IntegralExpr.IsChainExpr`. -/
theorem isChainExpr_toIntegralExpr_of_isBranchless [One B] {T : DecoratedTree B Ω}
    (hT : T.IsBranchless) : T.toIntegralExpr.IsChainExpr := by
  induction T with
  | node b bs ih =>
    obtain ⟨hlen, hch⟩ := (isBranchless_node_iff b bs).mp hT
    rcases bs with _ | ⟨⟨ω, c⟩, _ | _⟩
    · exact .coeff b
    · exact .mul_coeff_intOp b ω (ih (ω, c) List.mem_cons_self (hch (ω, c) List.mem_cons_self))
    · simp at hlen

/-- Every branchless decorated tree translates to an operator-linear `IntegralExpr`. -/
theorem isOperatorLinear_toIntegralExpr_of_isBranchless [One B] {T : DecoratedTree B Ω}
    (hT : T.IsBranchless) : T.toIntegralExpr.IsOperatorLinear :=
  .of_chain (isChainExpr_toIntegralExpr_of_isBranchless hT)

end Branching
end DecoratedTree

namespace DecoratedForest

/-- If every tree in `F` is branchless, `DecoratedForest.toIntegralExpr F` is operator linear. -/
theorem isOperatorLinear_toIntegralExpr_of_isBranchless {B Ω : Type*} [One B]
    {F : DecoratedForest B Ω} (hF : ∀ T ∈ F, T.IsBranchless) :
    (DecoratedForest.toIntegralExpr F).IsOperatorLinear := by
  have hlist : ∀ L : List (DecoratedTree B Ω), (∀ T ∈ L, T.IsBranchless) →
      (listToIntegralExpr L).IsOperatorLinear := by
    intro L; induction L with
    | nil => intro _; exact .zero
    | cons T rest ih =>
      intro hL
      exact .add
        (DecoratedTree.isOperatorLinear_toIntegralExpr_of_isBranchless (hL T List.mem_cons_self))
        (ih fun U hU ↦ hL U (List.mem_cons_of_mem _ hU))
  rw [DecoratedForest.toIntegralExpr]
  exact hlist F.out fun T hT ↦ hF T (Quotient.out_eq F ▸ Multiset.mem_coe.mpr hT)

end DecoratedForest

namespace IntegralExpr
section OperatorLinearForest
variable {B Ω : Type*} [CommRing B]

private theorem isBranchless_of_mem_toForest_of_isChainExpr {e : IntegralExpr B Ω}
    (he : e.IsChainExpr) : ∀ T ∈ e.toForest, T.IsBranchless := by
  induction he with
  | coeff b => simp
  | intOp ω _ ih =>
    intro T hT
    simp only [toForest_intOp, DecoratedForest.extend_def, Multiset.mem_map] at hT
    rcases hT with ⟨T', hT', rfl⟩
    simp [DecoratedTree.extend_def, ih T' hT']
  | mul_coeff_intOp b ω _ ih =>
    intro T hT
    simp only [toForest_mul, toForest_coeff, toForest_intOp, DecoratedForest.graft_def,
      DecoratedForest.extend_def, Multiset.singleton_bind, Multiset.mem_map] at hT
    rcases hT with ⟨_, ⟨T', hT', rfl⟩, rfl⟩
    simp [DecoratedTree.extend_def, ih T' hT']

/-- Every decorated tree in the forest expansion of an operator-linear expression is
branchless. -/
theorem isBranchless_of_mem_toForest_of_isOperatorLinear :
    ∀ {e : IntegralExpr B Ω}, e.IsOperatorLinear → ∀ T ∈ e.toForest, T.IsBranchless := by
  intro e he
  induction he with
  | of_chain hc => exact isBranchless_of_mem_toForest_of_isChainExpr hc
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    intro T hT
    rcases Multiset.mem_add.mp (by simpa using hT) with h₁ | h₂
    · exact ih₁ T h₁
    · exact ih₂ T h₂
  | neg _ ih =>
    intro T hT
    obtain ⟨T', hT', rfl⟩ := Multiset.mem_map.mp (by simpa using hT)
    cases T' with | node b bs => simpa using ih (.node b bs) hT'

end OperatorLinearForest
end IntegralExpr

/-! ### 6. Terminal Branches and Invariants $E(T), N(T), D(T)$ -/

namespace DecoratedTree
section Invariants
variable {B Ω : Type*}

/-- The total number of edges $E(T)$ in a decorated tree `T`. -/
@[expose] def edgeCount : DecoratedTree B Ω → ℕ
  | .node _ bs => (bs.attach.map fun ⟨x, _⟩ ↦ 1 + x.2.edgeCount).sum
decreasing_by have h := List.sizeOf_lt_of_mem ‹_›; cases x; simp_all; omega

@[simp, grind =] theorem edgeCount_node (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).edgeCount = (bs.map fun x ↦ 1 + x.2.edgeCount).sum := by
  rw [edgeCount, List.map_attach_eq_pmap, List.pmap_eq_map]
@[simp, grind =] theorem edgeCount_single (b : B) : (single b : DecoratedTree B Ω).edgeCount = 0 :=
  by simp [single_def]
@[grind =] theorem edgeCount_node_singleton (b : B) (ω : Ω) (c : DecoratedTree B Ω) :
    (DecoratedTree.node b [(ω, c)]).edgeCount = 1 + c.edgeCount := by simp
@[simp, grind =] theorem edgeCount_graft [Mul B] (T U : DecoratedTree B Ω) :
    (T.graft U).edgeCount = T.edgeCount + U.edgeCount := by cases T; cases U; simp
@[simp, grind =] theorem edgeCount_extend [One B] (ω : Ω) (T : DecoratedTree B Ω) :
    (T.extend ω).edgeCount = 1 + T.edgeCount := by simp [extend_def]

private theorem list_sum_set_add (L : List ℕ) (i : ℕ) (hi : i < L.length) (y : ℕ) :
    (L.set i y).sum + L[i] = L.sum + y := by
  induction L generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ j =>
      have hj := ih j (Nat.lt_of_succ_lt_succ hi)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; omega

/-- Edge-count balance under subtree replacement at position `p`. -/
theorem edgeCount_replaceAt {T S : DecoratedTree B Ω} {p : List ℕ} (U : DecoratedTree B Ω)
    (hSub : T.subtreeAt p = some S) :
    (T.replaceAt p U).edgeCount + S.edgeCount = T.edgeCount + U.edgeCount := by
  induction p generalizing T with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at hSub; subst hSub; exact Nat.add_comm _ _
  | cons i q ih =>
    obtain ⟨ω, c, hx, hq⟩ := subtreeAt_cons_eq_some_iff.mp hSub
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    have ihc := ih hq
    let L : List ℕ := T.branches.map fun y ↦ 1 + y.2.edgeCount
    have hiL : i < L.length := by simpa [L] using hi
    have hLi : L[i] = 1 + c.edgeCount := by simp [L, hget]
    have hset := list_sum_set_add L i hiL (1 + (c.replaceAt q U).edgeCount)
    rw [← T.node_label_branches, edgeCount_node, node_label_branches]
    simp only [replaceAt_cons, hx, edgeCount_node, List.map_set]
    change (L.set i (1 + (c.replaceAt q U).edgeCount)).sum + S.edgeCount = L.sum + U.edgeCount
    omega

/-- Replacing `S` at `p` by `U` with `U.edgeCount = S.edgeCount` preserves `edgeCount`. -/
theorem edgeCount_replaceAt_eq_of_edgeCount_eq {T S U : DecoratedTree B Ω} {p : List ℕ}
    (hSub : T.subtreeAt p = some S) (hU : U.edgeCount = S.edgeCount) :
    (T.replaceAt p U).edgeCount = T.edgeCount := by
  have h := edgeCount_replaceAt U hSub; omega

/-- Edge-label list along the first downward path of `T`. -/
@[expose] def chainEdges : DecoratedTree B Ω → List Ω
  | .node _ [] => []
  | .node _ ((ω, c) :: _) => ω :: c.chainEdges
@[simp, grind =] theorem chainEdges_node_nil (b : B) :
    (DecoratedTree.node b ([] : List (Ω × DecoratedTree B Ω))).chainEdges = [] := rfl
@[simp, grind =] theorem chainEdges_node_cons (b : B) (ω : Ω) (c : DecoratedTree B Ω)
    (rest : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b ((ω, c) :: rest)).chainEdges = ω :: c.chainEdges := rfl

/-- On a branchless tree, `T.chainEdges.length` equals `T.edgeCount`. -/
theorem length_chainEdges_of_isBranchless {T : DecoratedTree B Ω} (hT : T.IsBranchless) :
    T.chainEdges.length = T.edgeCount := by
  induction T with
  | node b bs ih =>
    obtain ⟨hlen, hch⟩ := (isBranchless_node_iff b bs).mp hT
    rcases bs with _ | ⟨⟨ω, c⟩, _ | _⟩
    · simp
    · simp [ih (ω, c) List.mem_cons_self (hch (ω, c) List.mem_cons_self), Nat.add_comm]
    · simp at hlen

/-- Terminal branches strictly emanating from branching points of `T`. -/
@[expose] def strictTerminalBranches : DecoratedTree B Ω → List (List Ω)
  | .node _ bs =>
    if bs.length < 2 then
      (bs.attach.map fun ⟨x, _⟩ ↦ x.2.strictTerminalBranches).flatten
    else
      (bs.attach.map fun ⟨x, _⟩ ↦
        if x.2.hasBranchingBool then x.2.strictTerminalBranches
        else [x.1 :: x.2.chainEdges]).flatten
decreasing_by all_goals have h := List.sizeOf_lt_of_mem ‹_›; cases x; simp_all; omega

theorem strictTerminalBranches_node (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).strictTerminalBranches =
      if bs.length < 2 then (bs.map fun x ↦ x.2.strictTerminalBranches).flatten
      else (bs.map fun x ↦
        if x.2.hasBranchingBool then x.2.strictTerminalBranches
        else [x.1 :: x.2.chainEdges]).flatten := by
  rw [strictTerminalBranches]; split_ifs <;> rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- The list of terminal branches of `T`: `T.strictTerminalBranches` if `T` has a branching point,
and `[T.chainEdges]` when `T` is branchless. -/
@[expose] def terminalBranches (T : DecoratedTree B Ω) : List (List Ω) :=
  if T.hasBranchingBool then T.strictTerminalBranches else [T.chainEdges]
theorem terminalBranches_def (T : DecoratedTree B Ω) :
    T.terminalBranches =
      if T.hasBranchingBool then T.strictTerminalBranches else [T.chainEdges] := rfl

/-- The total number of terminal branches $N(T)$ of a decorated tree `T`. -/
@[expose] def terminalBranchCount (T : DecoratedTree B Ω) : ℕ := T.terminalBranches.length
theorem terminalBranchCount_def (T : DecoratedTree B Ω) :
    T.terminalBranchCount = T.terminalBranches.length := rfl

/-- The sum of lengths $D(T)$ of all terminal branches of `T`. -/
@[expose] def terminalEdgeSum (T : DecoratedTree B Ω) : ℕ :=
  (T.terminalBranches.map List.length).sum
theorem terminalEdgeSum_def (T : DecoratedTree B Ω) :
    T.terminalEdgeSum = (T.terminalBranches.map List.length).sum := rfl

@[simp] theorem terminalBranches_of_isBranchless {T : DecoratedTree B Ω} (hT : T.IsBranchless) :
    T.terminalBranches = [T.chainEdges] := by
  simp [terminalBranches_def, isBranchless_iff_hasBranchingBool_eq_false.mp hT]
@[simp] theorem terminalBranchCount_of_isBranchless {T : DecoratedTree B Ω} (hT : T.IsBranchless) :
    T.terminalBranchCount = 1 := by
  rw [terminalBranchCount_def, terminalBranches_of_isBranchless hT, List.length_singleton]
@[simp] theorem terminalEdgeSum_of_isBranchless {T : DecoratedTree B Ω} (hT : T.IsBranchless) :
    T.terminalEdgeSum = T.edgeCount := by
  rw [terminalEdgeSum_def, terminalBranches_of_isBranchless hT, List.map_singleton,
    List.sum_singleton, length_chainEdges_of_isBranchless hT]
@[grind =] theorem terminalBranchCount_single (b : B) :
    (single b : DecoratedTree B Ω).terminalBranchCount = 1 :=
  terminalBranchCount_of_isBranchless (isBranchless_single b)
@[grind =] theorem terminalEdgeSum_single (b : B) :
    (single b : DecoratedTree B Ω).terminalEdgeSum = 0 := by
  rw [terminalEdgeSum_of_isBranchless (isBranchless_single b), edgeCount_single]

/-- Attaching a unary root `.node a [(ω, c)]` preserves `terminalBranchCount`. -/
@[simp, grind =] theorem terminalBranchCount_node_singleton (a : B) (ω : Ω)
    (c : DecoratedTree B Ω) :
    (DecoratedTree.node a [(ω, c)]).terminalBranchCount = c.terminalBranchCount := by
  by_cases hc : c.hasBranchingBool = true
  · have hroot : (DecoratedTree.node a [(ω, c)]).hasBranchingBool = true := by simp [hc]
    simp [terminalBranchCount_def, terminalBranches_def, hroot, hc, strictTerminalBranches_node]
  · have hc' : c.IsBranchless :=
      isBranchless_iff_hasBranchingBool_eq_false.mpr (Bool.eq_false_iff.mpr hc)
    have hroot' : (DecoratedTree.node a [(ω, c)]).IsBranchless :=
      (isBranchless_node_iff a [(ω, c)]).mpr
        ⟨by simp, fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hc'⟩
    rw [terminalBranchCount_of_isBranchless hroot', terminalBranchCount_of_isBranchless hc']

/-- Attaching a unary root above a branching subtree `c` preserves `terminalEdgeSum`. -/
@[simp] theorem terminalEdgeSum_node_singleton_of_hasBranchingPoint (a : B) (ω : Ω)
    {c : DecoratedTree B Ω} (hc : c.HasBranchingPoint) :
    (DecoratedTree.node a [(ω, c)]).terminalEdgeSum = c.terminalEdgeSum := by
  have hcB : c.hasBranchingBool = true := hc
  have hrootB : (DecoratedTree.node a [(ω, c)]).hasBranchingBool = true := by simp [hcB]
  simp [terminalEdgeSum_def, terminalBranches_def, hrootB, hcB, strictTerminalBranches_node]

/-- At a branching root (`2 ≤ bs.length`), `terminalBranchCount` sums child
`terminalBranchCount`s. -/
@[simp] theorem terminalBranchCount_node_of_two_le (a : B) {bs : List (Ω × DecoratedTree B Ω)}
    (hbs : 2 ≤ bs.length) :
    (DecoratedTree.node a bs).terminalBranchCount =
      (bs.map fun x ↦ x.2.terminalBranchCount).sum := by
  have hrootB : (DecoratedTree.node a bs).hasBranchingBool = true := by simp [hbs]
  have hnotlt : ¬ bs.length < 2 := Nat.not_lt.mpr hbs
  simp only [terminalBranchCount_def, terminalBranches_def, hrootB, ↓reduceIte,
    strictTerminalBranches_node, hnotlt, List.length_flatten, List.map_map]
  congr 1; refine List.map_congr_left fun x _ ↦ ?_
  by_cases hx : x.2.hasBranchingBool = true
  · simp [Function.comp_apply, hx]
  · have hx' : x.2.IsBranchless :=
      isBranchless_iff_hasBranchingBool_eq_false.mpr (Bool.eq_false_iff.mpr hx)
    simp [Function.comp_apply, hx]

/-- At a branching root (`2 ≤ bs.length`), `terminalEdgeSum` sums `x.2.terminalEdgeSum` over
branching children and `1 + x.2.edgeCount` over branchless children. -/
@[simp] theorem terminalEdgeSum_node_of_two_le (a : B) {bs : List (Ω × DecoratedTree B Ω)}
    (hbs : 2 ≤ bs.length) :
    (DecoratedTree.node a bs).terminalEdgeSum =
      (bs.map fun x ↦
        if x.2.hasBranchingBool then x.2.terminalEdgeSum else 1 + x.2.edgeCount).sum := by
  have hrootB : (DecoratedTree.node a bs).hasBranchingBool = true := by simp [hbs]
  have hnotlt : ¬ bs.length < 2 := Nat.not_lt.mpr hbs
  simp only [terminalEdgeSum_def, terminalBranches_def, hrootB, ↓reduceIte,
    strictTerminalBranches_node, hnotlt, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1; refine List.map_congr_left fun x _ ↦ ?_
  by_cases hx : x.2.hasBranchingBool = true
  · simp [Function.comp_apply, hx]
  · have hx' : x.2.IsBranchless :=
      isBranchless_iff_hasBranchingBool_eq_false.mpr (Bool.eq_false_iff.mpr hx)
    simp [Function.comp_apply, hx, length_chainEdges_of_isBranchless hx', Nat.add_comm]

/-- Every decorated tree has at least one terminal branch ($0 < N(T)$). -/
theorem pos_terminalBranchCount (T : DecoratedTree B Ω) : 0 < T.terminalBranchCount := by
  induction T with
  | node a bs ih =>
    rcases bs with _ | ⟨⟨ω, c⟩, _ | ⟨x₂, xs'⟩⟩
    · rw [← single_def, terminalBranchCount_single]; exact Nat.zero_lt_one
    · rw [terminalBranchCount_node_singleton]; exact ih (ω, c) List.mem_cons_self
    · rw [terminalBranchCount_node_of_two_le a (by simp)]
      simp only [List.map_cons, List.sum_cons]
      have hc : 0 < c.terminalBranchCount := ih (ω, c) List.mem_cons_self; omega

/-- A decorated tree has $2 \le N(T)$ if and only if it contains a branching point. -/
theorem two_le_terminalBranchCount_iff (T : DecoratedTree B Ω) :
    2 ≤ T.terminalBranchCount ↔ T.HasBranchingPoint := by
  refine ⟨fun h2 ↦ by_contra fun hnb ↦ by have h1 := terminalBranchCount_of_isBranchless hnb; omega,
    fun hB ↦ ?_⟩
  induction T with
  | node a bs ih =>
    rcases bs with _ | ⟨⟨ω₁, c₁⟩, _ | ⟨x₂, xs'⟩⟩
    · rw [← single_def] at hB; exact (not_hasBranchingPoint_single a hB).elim
    · rw [terminalBranchCount_node_singleton]
      exact ih (ω₁, c₁) List.mem_cons_self ((hasBranchingPoint_node_singleton_iff a ω₁ c₁).mp hB)
    · rw [terminalBranchCount_node_of_two_le a (by simp)]
      simp only [List.map_cons, List.sum_cons]
      have h1 := pos_terminalBranchCount c₁; have h2 := pos_terminalBranchCount x₂.2; omega

/-- A decorated tree has $N(T) = 1$ if and only if it is branchless. -/
theorem terminalBranchCount_eq_one_iff (T : DecoratedTree B Ω) :
    T.terminalBranchCount = 1 ↔ T.IsBranchless :=
  ⟨fun h1 hB ↦ by have h2 := (two_le_terminalBranchCount_iff T).mpr hB; omega,
    terminalBranchCount_of_isBranchless⟩

/-- Every tree containing a branching point has at least two edges ($2 \le E(T)$). -/
theorem two_le_edgeCount_of_hasBranchingPoint {T : DecoratedTree B Ω}
    (hT : T.HasBranchingPoint) : 2 ≤ T.edgeCount := by
  induction T with
  | node a bs ih =>
    rcases bs with _ | ⟨⟨ω₁, c₁⟩, _ | _⟩
    · rw [← single_def] at hT; exact (not_hasBranchingPoint_single a hT).elim
    · have hc : 2 ≤ c₁.edgeCount :=
        ih (ω₁, c₁) List.mem_cons_self ((hasBranchingPoint_node_singleton_iff a ω₁ c₁).mp hT)
      rw [edgeCount_node_singleton]; omega
    · simp only [edgeCount_node, List.map_cons, List.sum_cons]; omega

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (hfg : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hfg x List.mem_cons_self
    have hxs := ih fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy); omega

/-- For every decorated tree `T`, $D(T) \le E(T)$. -/
theorem terminalEdgeSum_le_edgeCount (T : DecoratedTree B Ω) :
    T.terminalEdgeSum ≤ T.edgeCount := by
  induction T with
  | node a bs ih =>
    by_cases hB : (DecoratedTree.node a bs).HasBranchingPoint
    · rcases bs with _ | ⟨⟨ω₁, c₁⟩, _ | _⟩
      · rw [← single_def] at hB; exact (not_hasBranchingPoint_single a hB).elim
      · have hcB := (hasBranchingPoint_node_singleton_iff a ω₁ c₁).mp hB
        have hc : c₁.terminalEdgeSum ≤ c₁.edgeCount := ih (ω₁, c₁) List.mem_cons_self
        rw [terminalEdgeSum_node_singleton_of_hasBranchingPoint a ω₁ hcB, edgeCount_node_singleton]
        omega
      · rw [terminalEdgeSum_node_of_two_le a (by simp), edgeCount_node]
        refine list_sum_map_le _ _ _ fun x hx ↦ ?_
        by_cases hxB : x.2.hasBranchingBool = true
        · have hle := ih x hx; simp [hxB]; omega
        · simp [hxB]
    · rw [terminalEdgeSum_of_isBranchless hB]

private theorem terminalBranchCount_le_terminalEdgeSum_of_hasBranchingPoint
    {T : DecoratedTree B Ω} (hT : T.HasBranchingPoint) :
    T.terminalBranchCount ≤ T.terminalEdgeSum := by
  induction T with
  | node a bs ih =>
    rcases bs with _ | ⟨⟨ω₁, c₁⟩, _ | _⟩
    · rw [← single_def] at hT; exact (not_hasBranchingPoint_single a hT).elim
    · have hcB := (hasBranchingPoint_node_singleton_iff a ω₁ c₁).mp hT
      rw [terminalBranchCount_node_singleton,
        terminalEdgeSum_node_singleton_of_hasBranchingPoint a ω₁ hcB]
      exact ih (ω₁, c₁) List.mem_cons_self hcB
    · rw [terminalBranchCount_node_of_two_le a (by simp),
        terminalEdgeSum_node_of_two_le a (by simp)]
      refine list_sum_map_le _ _ _ fun x hx ↦ ?_
      by_cases hxB : x.2.hasBranchingBool = true
      · simpa [hxB] using ih x hx hxB
      · have hx' : x.2.IsBranchless :=
          isBranchless_iff_hasBranchingBool_eq_false.mpr (Bool.eq_false_iff.mpr hxB)
        simp only [Bool.eq_false_iff.mpr hxB, Bool.false_eq_true, ↓reduceIte,
          terminalBranchCount_of_isBranchless hx']; omega

/-- For every decorated tree with $1 \le E(T)$, we have $N(T) \le D(T)$. -/
theorem terminalBranchCount_le_terminalEdgeSum (T : DecoratedTree B Ω) (hE : 1 ≤ T.edgeCount) :
    T.terminalBranchCount ≤ T.terminalEdgeSum := by
  by_cases hB : T.HasBranchingPoint
  · exact terminalBranchCount_le_terminalEdgeSum_of_hasBranchingPoint hB
  · rw [terminalBranchCount_of_isBranchless hB, terminalEdgeSum_of_isBranchless hB]; exact hE

/-- Every tree containing a branching point has positive terminal-edge sum ($0 < D(T)$). -/
theorem pos_terminalEdgeSum_of_hasBranchingPoint {T : DecoratedTree B Ω}
    (hT : T.HasBranchingPoint) : 0 < T.terminalEdgeSum := by
  have hN := (two_le_terminalBranchCount_iff T).mpr hT
  have hND := terminalBranchCount_le_terminalEdgeSum_of_hasBranchingPoint hT
  omega

/-- Terminal-branch count balance under subtree replacement at any valid position `p`. -/
theorem terminalBranchCount_replaceAt {T S : DecoratedTree B Ω} {p : List ℕ}
    (U : DecoratedTree B Ω) (hSub : T.subtreeAt p = some S) :
    (T.replaceAt p U).terminalBranchCount + S.terminalBranchCount =
      T.terminalBranchCount + U.terminalBranchCount := by
  have hne : ∀ (a : B) (bs : List (Ω × DecoratedTree B Ω)), bs ≠ [] →
      (DecoratedTree.node a bs).terminalBranchCount =
        (bs.map fun x ↦ x.2.terminalBranchCount).sum := by
    rintro a (_ | ⟨⟨ω, c⟩, _ | _⟩) hbs
    · exact (hbs rfl).elim
    · simp
    · exact terminalBranchCount_node_of_two_le a (by simp)
  induction p generalizing T with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at hSub; subst hSub; exact Nat.add_comm _ _
  | cons i q ih =>
    obtain ⟨ω, c, hx, hq⟩ := subtreeAt_cons_eq_some_iff.mp hSub
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    have hbs_ne : T.branches ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
    have hset_ne : T.branches.set i (ω, c.replaceAt q U) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_set]; exact Nat.zero_lt_of_lt hi)
    have ihc := ih hq
    let L : List ℕ := T.branches.map fun y ↦ y.2.terminalBranchCount
    have hiL : i < L.length := by simpa [L] using hi
    have hLi : L[i] = c.terminalBranchCount := by simp [L, hget]
    have hset := list_sum_set_add L i hiL (c.replaceAt q U).terminalBranchCount
    rw [← T.node_label_branches, hne T.label T.branches hbs_ne, node_label_branches]
    simp only [replaceAt_cons, hx, hne T.label _ hset_ne, List.map_set]
    change (L.set i (c.replaceAt q U).terminalBranchCount).sum + S.terminalBranchCount =
        L.sum + U.terminalBranchCount
    omega

end Invariants
end DecoratedTree

namespace DecoratedForest
section Invariants
variable {B Ω : Type*}

/-- The total number of edges $E(F)$ across all trees in a forest `F`. -/
@[expose] def edgeCount (F : DecoratedForest B Ω) : ℕ := (F.map DecoratedTree.edgeCount).sum
theorem edgeCount_def (F : DecoratedForest B Ω) :
    edgeCount F = (F.map DecoratedTree.edgeCount).sum := rfl
@[simp, grind =] theorem edgeCount_zero : edgeCount (0 : DecoratedForest B Ω) = 0 := rfl
@[simp, grind =] theorem edgeCount_add (F₁ F₂ : DecoratedForest B Ω) :
    edgeCount (F₁ + F₂) = edgeCount F₁ + edgeCount F₂ := by simp [edgeCount]
@[simp, grind =] theorem edgeCount_cons (T : DecoratedTree B Ω) (F : DecoratedForest B Ω) :
    edgeCount (T ::ₘ F) = T.edgeCount + edgeCount F := by simp [edgeCount]
@[simp, grind =] theorem edgeCount_singleton (T : DecoratedTree B Ω) :
    edgeCount ({T} : DecoratedForest B Ω) = T.edgeCount := by simp [edgeCount]

/-- The total number of terminal branches $N(F)$ across all trees in a forest `F`. -/
@[expose] def terminalBranchCount (F : DecoratedForest B Ω) : ℕ :=
  (F.map DecoratedTree.terminalBranchCount).sum
theorem terminalBranchCount_def (F : DecoratedForest B Ω) :
    terminalBranchCount F = (F.map DecoratedTree.terminalBranchCount).sum := rfl
@[simp, grind =] theorem terminalBranchCount_zero :
    terminalBranchCount (0 : DecoratedForest B Ω) = 0 := rfl
@[simp, grind =] theorem terminalBranchCount_add (F₁ F₂ : DecoratedForest B Ω) :
    terminalBranchCount (F₁ + F₂) = terminalBranchCount F₁ + terminalBranchCount F₂ := by
  simp [terminalBranchCount]
@[simp, grind =] theorem terminalBranchCount_cons (T : DecoratedTree B Ω)
    (F : DecoratedForest B Ω) :
    terminalBranchCount (T ::ₘ F) = T.terminalBranchCount + terminalBranchCount F := by
  simp [terminalBranchCount]
@[simp, grind =] theorem terminalBranchCount_singleton (T : DecoratedTree B Ω) :
    terminalBranchCount ({T} : DecoratedForest B Ω) = T.terminalBranchCount := by
  simp [terminalBranchCount]

/-- The total terminal-branch edge sum $D(F)$ across all trees in a forest `F`. -/
@[expose] def terminalEdgeSum (F : DecoratedForest B Ω) : ℕ :=
  (F.map DecoratedTree.terminalEdgeSum).sum
theorem terminalEdgeSum_def (F : DecoratedForest B Ω) :
    terminalEdgeSum F = (F.map DecoratedTree.terminalEdgeSum).sum := rfl
@[simp, grind =] theorem terminalEdgeSum_zero :
    terminalEdgeSum (0 : DecoratedForest B Ω) = 0 := rfl
@[simp, grind =] theorem terminalEdgeSum_add (F₁ F₂ : DecoratedForest B Ω) :
    terminalEdgeSum (F₁ + F₂) = terminalEdgeSum F₁ + terminalEdgeSum F₂ := by
  simp [terminalEdgeSum]
@[simp, grind =] theorem terminalEdgeSum_cons (T : DecoratedTree B Ω) (F : DecoratedForest B Ω) :
    terminalEdgeSum (T ::ₘ F) = T.terminalEdgeSum + terminalEdgeSum F := by simp [terminalEdgeSum]
@[simp, grind =] theorem terminalEdgeSum_singleton (T : DecoratedTree B Ω) :
    terminalEdgeSum ({T} : DecoratedForest B Ω) = T.terminalEdgeSum := by simp [terminalEdgeSum]

/-- For every forest `F`, $D(F) \le E(F)$. -/
theorem terminalEdgeSum_le_edgeCount (F : DecoratedForest B Ω) :
    terminalEdgeSum F ≤ edgeCount F := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons T F ih =>
    simp only [terminalEdgeSum_cons, edgeCount_cons]
    have hT := T.terminalEdgeSum_le_edgeCount; omega

end Invariants
end DecoratedForest

end Papers.arxiv_2301_08308
