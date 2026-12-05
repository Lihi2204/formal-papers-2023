module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Flores, Angelo Taranto, Eric Bond,
   Yakir Forman, "A Formalization of Operads in Coq", arXiv:2303.08894,
   https://arxiv.org/abs/2303.08894. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Operad.Multicategory
public import Papers.arxiv_2303_08894.OperadModel

/-!
# The Curried Type Operad, Type-Cast Calculus, and `Sets_T` Currying Equivalence

This module formalizes Section 4 (Subsections 4.1–4.2), Remark 11, and Example 5 of Flores,
Taranto, Bond, and Forman, *"A Formalization of Operads in Coq"* (`arXiv:2303.08894`), defining
explicit type casts and their four manipulation laws (`Note 17`), constructing the curried
multi-arrow operad `typeOperad` with its computable permutation equivalence `typePermOfEquiv`,
establishing Remark 11 nullary-to-unit-slot equivalences, and proving currying equivalences
with product-based `Sets_T` operations and `CategoryTheory.SymmetricMulticategory`
multimorphisms on `Type v` (while `compose_horiz_assoc` and the operad axioms live in
`Papers.arxiv_2303_08894.TypeOperadLaws`).

## Main declarations

- `Papers.arxiv_2303_08894.typeCast`, `Papers.arxiv_2303_08894.typeCast_trans`,
  `Papers.arxiv_2303_08894.typeCast_comp`, `Papers.arxiv_2303_08894.typeCast_rfl`,
  `Papers.arxiv_2303_08894.typeCast_proof_irrel`,
  `Papers.arxiv_2303_08894.typeCast_arrow_apply`: explicit type-cast function and its four
  manipulation rules.
- `Papers.arxiv_2303_08894.arr`, `Papers.arxiv_2303_08894.typeUnit`,
  `Papers.arxiv_2303_08894.typePermEquiv`, `Papers.arxiv_2303_08894.postComp`,
  `Papers.arxiv_2303_08894.compose`, `Papers.arxiv_2303_08894.typeMultiComp`,
  `Papers.arxiv_2303_08894.typeMultiComp_def`, `Papers.arxiv_2303_08894.typeOperad`,
  `Papers.arxiv_2303_08894.typeOperad_getD_punit`: curried multi-arrow types, colored units,
  permutation equivalences, recursive multi-composition, the `ColoredOperad (Type u)`
  structure, and in-bounds `PUnit` default-element irrelevance.
- `Papers.arxiv_2303_08894.prodTypes`, `Papers.arxiv_2303_08894.evalArr`,
  `Papers.arxiv_2303_08894.curryArgs`, `Papers.arxiv_2303_08894.curryEquiv`,
  `Papers.arxiv_2303_08894.arrMultihomEquiv`,
  `Papers.arxiv_2303_08894.arrMultihomEquiv_unit`,
  `Papers.arxiv_2303_08894.arrMultihomEquiv_unit_reindex`,
  `Papers.arxiv_2303_08894.arrMultihomEquiv_unit_eq_reindex`: currying equivalence with
  product-indexed `Sets_T` operations, canonical equivalence with
  `CategoryTheory.SymmetricMulticategory` multimorphisms on `Type v`, and unit compatibility.
- `Papers.arxiv_2303_08894.arrNilEquivPUnit`, `Papers.arxiv_2303_08894.setsNilEquivPUnit`:
  Remark 11 nullary-to-unit-slot equivalences for `arr` and `Sets_T`.
- `Papers.arxiv_2303_08894.typePermOfEquiv`,
  `Papers.arxiv_2303_08894.evalArr_typePermOfEquiv`,
  `Papers.arxiv_2303_08894.typePermOfEquiv_apply`: computable permutation equivalence on `arr`
  indexed by `Equiv.Perm (Fin c.length)` and its coordinate evaluation laws.

## Source correspondence

Corresponds to `CALCO23PaperArXiv.tex` (`arXiv:2303.08894`):

- `\label{exsets}`: `Papers.arxiv_2303_08894.prodTypes`,
  `Papers.arxiv_2303_08894.evalArr`, `Papers.arxiv_2303_08894.curryArgs`,
  `Papers.arxiv_2303_08894.curryEquiv`
- Remark 11 (`CALCO23PaperArXiv.tex:441-443`): `Papers.arxiv_2303_08894.arrNilEquivPUnit`,
  `Papers.arxiv_2303_08894.setsNilEquivPUnit`
- `\label{defoperad1}` item 2, Note 14 (`CALCO23PaperArXiv.tex:239, 508-516`):
  `Papers.arxiv_2303_08894.typePermOfEquiv`,
  `Papers.arxiv_2303_08894.evalArr_typePermOfEquiv`,
  `Papers.arxiv_2303_08894.typePermOfEquiv_apply`
- `\label{extype1}`, `\label{operadnote1remark}`:
  `Papers.arxiv_2303_08894.arr`, `Papers.arxiv_2303_08894.typeUnit`,
  `Papers.arxiv_2303_08894.typePermEquiv`, `Papers.arxiv_2303_08894.postComp`,
  `Papers.arxiv_2303_08894.compose`, `Papers.arxiv_2303_08894.typeMultiComp`,
  `Papers.arxiv_2303_08894.typeMultiComp_def`, `Papers.arxiv_2303_08894.typeOperad`,
  `Papers.arxiv_2303_08894.typeOperad_getD_punit`
- `\label{typecast}`, `\label{tcnote}`: `Papers.arxiv_2303_08894.typeCast`,
  `Papers.arxiv_2303_08894.typeCast_trans`, `Papers.arxiv_2303_08894.typeCast_comp`,
  `Papers.arxiv_2303_08894.typeCast_rfl`, `Papers.arxiv_2303_08894.typeCast_self`,
  `Papers.arxiv_2303_08894.typeCast_proof_irrel`,
  `Papers.arxiv_2303_08894.typeCast_arrow_apply`

## Formalization notes

In Note 17 item 4 (`\label{tcnote}`, line 552 of `CALCO23PaperArXiv.tex`, `arXiv:2303.08894v1`),
the domain-cast equation writes `\mathcal{C}_{A \to B = B \to C} f` for `f : B \to C`, an index
swap for `\mathcal{C}_{(B \to C) = (A \to C)} f`. `typeCast_arrow_apply` and
`typeCast_arrow_dom_apply` state the well-typed general and domain-cast equations. See
`Papers/arxiv_2303_08894/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2303_08894.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08894

universe u v

section TypeCast

/-- Explicit type cast along an equality of types `h : A = B`. -/
def typeCast {A B : Type u} (h : A = B) (a : A) : B :=
  cast h a

/-- Unfolding definition of `typeCast`. -/
lemma typeCast_def {A B : Type u} (h : A = B) (a : A) :
    typeCast h a = cast h a := rfl

/-- Casting along a reflexive equality `rfl` is the identity. -/
@[simp, grind =]
theorem typeCast_rfl {A : Type u} (a : A) :
    typeCast (rfl : A = A) a = a := rfl

/-- Casting along any self-equality proof `h : A = A` is the identity (`Note 17` item 2). -/
theorem typeCast_self {A : Type u} (h : A = A) (a : A) :
    typeCast h a = a := by
  cases h
  rfl

/-- Composition of two type casts equals a single type cast along the transitive equality. -/
@[simp]
theorem typeCast_trans {A B C : Type u} (h₁ : A = B) (h₂ : B = C) (a : A) :
    typeCast h₂ (typeCast h₁ a) = typeCast (h₁.trans h₂) a := by
  subst h₁ h₂
  rfl

/-- Function-composition form of Note 17 item 1:
`typeCast h₂ ∘ typeCast h₁ = typeCast (h₁.trans h₂)`. -/
theorem typeCast_comp {A B C : Type u} (h₁ : A = B) (h₂ : B = C) :
    typeCast h₂ ∘ typeCast h₁ = typeCast (h₁.trans h₂) :=
  funext (typeCast_trans h₁ h₂)

/-- Any two type casts between the same types `A = B` agree pointwise. -/
theorem typeCast_proof_irrel {A B : Type u} (h₁ h₂ : A = B) (a : A) :
    typeCast h₁ a = typeCast h₂ a := by
  cases Subsingleton.elim h₁ h₂
  rfl

/-- Applying a cast function `(A₁ → B₁) = (A₂ → B₂)` to `a : A₂` casts `a` back to `A₁`,
applies `f`, and casts the result forward to `B₂`. -/
theorem typeCast_arrow_apply {A₁ A₂ B₁ B₂ : Type u} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : A₁ → B₁) (a : A₂) :
    typeCast (congrArg₂ (· → ·) hA hB) f a = typeCast hB (f (typeCast hA.symm a)) := by
  subst hA hB
  rfl

/-- Applying a domain-cast function `(A₁ → C) = (A₂ → C)` to `a : A₂` evaluates `f` on
`typeCast hA.symm a`. -/
theorem typeCast_arrow_dom_apply {A₁ A₂ C : Type u} (hA : A₁ = A₂) (f : A₁ → C) (a : A₂) :
    typeCast (congrArg (· → C) hA) f a = f (typeCast hA.symm a) := by
  subst hA
  rfl

/-- Applying a codomain-cast function `(A → B₁) = (A → B₂)` to `a : A` casts `f a` to `B₂`. -/
@[simp]
theorem typeCast_arrow_cod_apply {A B₁ B₂ : Type u} (hB : B₁ = B₂) (f : A → B₁) (a : A) :
    typeCast (congrArg (A → ·) hB) f a = typeCast hB (f a) := by
  subst hB
  rfl

end TypeCast

section CurriedArr

/-- Curried multi-arrow type `arr [c_0, ..., c_{n-1}] d = c_0 → ... → c_{n-1} → d`. -/
def arr : List (Type u) → Type u → Type u
  | [], d => d
  | c :: cs, d => c → arr cs d

/-- Evaluating `arr` on the empty list returns `d`. -/
lemma arr_nil (d : Type u) : arr [] d = d := rfl

/-- Evaluating `arr` on `c :: cs` yields the function type `c → arr cs d`. -/
lemma arr_cons (c : Type u) (cs : List (Type u)) (d : Type u) :
    arr (c :: cs) d = (c → arr cs d) := rfl

/-- Appending input lists corresponds to curried nesting of `arr`. -/
theorem arr_append (c₁ c₂ : List (Type u)) (d : Type u) :
    arr (c₁ ++ c₂) d = arr c₁ (arr c₂ d) := by
  induction c₁ with
  | nil => rfl
  | cons c cs ih =>
    change (c → arr (cs ++ c₂) d) = (c → arr cs (arr c₂ d))
    rw [ih]

/-- Splitting `arr c d` at index `i < c.length` isolates the `i`-th domain `c.getD i d`. -/
theorem arr_split_at {c : List (Type u)} {i : ℕ} (hi : i < c.length) (d : Type u) :
    arr c d = arr (c.take i) (c.getD i d → arr (c.drop (i + 1)) d) := by
  have hget : c.getD i d = c[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hc : c = c.take i ++ (c.getD i d :: c.drop (i + 1)) := by
    rw [hget, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  calc
    arr c d = arr (c.take i ++ (c.getD i d :: c.drop (i + 1))) d := congrArg (arr · d) hc
    _ = arr (c.take i) (c.getD i d → arr (c.drop (i + 1)) d) := arr_append _ _ d

/-- Evaluating `arr` on a substituted list `bullet c i b` nests `arr (c.take i)`, `arr b`, and
`arr (c.drop (i + 1))`. -/
theorem arr_bullet (c b : List (Type u)) (i : ℕ) (d : Type u) :
    arr (bullet c i b) d = arr (c.take i) (arr b (arr (c.drop (i + 1)) d)) := by
  rw [bullet_def, List.append_assoc, arr_append, arr_append]

/-- The `c`-colored identity operation `id : c → c` in `arr [c] c`. -/
def typeUnit (c : Type u) : arr [c] c := id

/-- Adjacent argument transposition equivalence `(x → y → R) ≃ (y → x → R)`. -/
private def swapArgsEquiv (x y : Type u) (R : Type u) : (x → y → R) ≃ (y → x → R) where
  toFun f b a := f a b
  invFun g a b := g b a
  left_inv _ := rfl
  right_inv _ := rfl

/-- Permutation invariance of `arr c d` induced by `List.Perm c c'`. -/
noncomputable def typePermEquiv (d : Type u) {c c' : List (Type u)} (h : c.Perm c') :
    arr c d ≃ arr c' d :=
  Classical.choice <| by
    induction h with
    | nil => exact ⟨Equiv.refl d⟩
    | cons x _ ih =>
      rcases ih with ⟨e⟩
      exact ⟨Equiv.arrowCongr (Equiv.refl x) e⟩
    | swap x y l => exact ⟨swapArgsEquiv y x (arr l d)⟩
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁⟩
      rcases ih₂ with ⟨e₂⟩
      exact ⟨e₁.trans e₂⟩

/-- Post-composition of a unary map `f : t → t'` onto the return value of `g : arr b t`. -/
def postComp : (b : List (Type u)) → {t t' : Type u} → (t → t') → arr b t → arr b t'
  | [], _, _, f, g => f g
  | _ :: bs, _, _, f, g => fun x ↦ postComp bs f (g x)

/-- Unfolding `postComp` on the empty list. -/
@[simp, grind =]
lemma postComp_nil {t t' : Type u} (f : t → t') (g : t) :
    postComp [] f g = f g := rfl

/-- Unfolding `postComp` on a nonempty list `b₀ :: bs`. -/
@[simp, grind =]
lemma postComp_cons {b₀ : Type u} {bs : List (Type u)} {t t' : Type u}
    (f : t → t') (g : b₀ → arr bs t) (x : b₀) :
    postComp (b₀ :: bs) f g x = postComp bs f (g x) := rfl

/-- Recursive multi-composition `arr c' (t → t') → arr b t → arr c' (arr b t')`. -/
def compose : (c' : List (Type u)) → {b : List (Type u)} → {t t' : Type u} →
    arr c' (t → t') → arr b t → arr c' (arr b t')
  | [], b, _, _, f, g => postComp b f g
  | _ :: cs, _, _, _, f, g => fun x ↦ compose cs (f x) g

/-- Unfolding `compose` on the empty prefix `[]`. -/
@[simp, grind =]
lemma compose_nil {b : List (Type u)} {t t' : Type u} (f : t → t') (g : arr b t) :
    compose [] f g = postComp b f g := rfl

/-- Unfolding `compose` on a nonempty prefix `c₀ :: cs`. -/
@[simp, grind =]
lemma compose_cons {c₀ : Type u} {cs b : List (Type u)} {t t' : Type u}
    (f : c₀ → arr cs (t → t')) (g : arr b t) (x : c₀) :
    compose (c₀ :: cs) f g x = compose cs (f x) g := rfl

/-- Partial multi-composition on `arr` at slot `i < c.length`. -/
def typeMultiComp (i n : ℕ) (d ci : Type u) (b c : List (Type u))
    (hc : c.length = n) (hi : i < n) (hci : c.getD i d = ci)
    (fg : arr c d × arr b ci) : arr (bullet c i b) d :=
  have hi_c : i < c.length := hc ▸ hi
  have h_split : arr c d = arr (c.take i) (ci → arr (c.drop (i + 1)) d) := by
    rw [arr_split_at hi_c d, hci]
  let f' : arr (c.take i) (ci → arr (c.drop (i + 1)) d) := typeCast h_split fg.1
  typeCast (arr_bullet c b i d).symm (compose (c.take i) f' fg.2)

/-- Unfolding definition of `typeMultiComp`. -/
lemma typeMultiComp_def (i n : ℕ) (d ci : Type u) (b c : List (Type u))
    (hc : c.length = n) (hi : i < n) (hci : c.getD i d = ci)
    (fg : arr c d × arr b ci) :
    typeMultiComp i n d ci b c hc hi hci fg =
      typeCast (arr_bullet c b i d).symm
        (compose (c.take i)
          (typeCast (by rw [arr_split_at (hc ▸ hi) d, hci]) fg.1) fg.2) := rfl

/-- The curried operad of types `typeOperad : ColoredOperad (Type u)`. -/
noncomputable def typeOperad : ColoredOperad.{u + 1, u} (Type u) where
  op d c := arr c d
  unit := typeUnit
  permEquiv d _ _ _ h := typePermEquiv d h
  multiComp i n d ci b c hc _ _ hi hci fg := typeMultiComp i n d ci b c hc hi hci fg

/-- Projection `typeOperad.op d c` reduces definitionally to `arr c d`. -/
lemma typeOperad_op (d : Type u) (c : List (Type u)) :
    typeOperad.op d c = arr c d := rfl

/-- Default-element irrelevance for `List.getD` on type lists in bounds (`Remark 9` item 4):
for `i < c.length`, `c.getD i d = c.getD i PUnit.{u + 1}`. -/
theorem typeOperad_getD_punit {c : List (Type u)} {i : ℕ} (hi : i < c.length) (d : Type u) :
    c.getD i d = c.getD i PUnit.{u + 1} :=
  getD_eq_getD_of_lt hi d PUnit.{u + 1}

end CurriedArr

section ProductAndBridge

/-- Iterated right-associated Cartesian product `c_0 × (c_1 × ... × PUnit)` of a type list,
representing the domain of operations in the set-theoretic operad `Sets_T`. -/
def prodTypes : List (Type u) → Type u
  | [] => PUnit
  | c :: cs => c × prodTypes cs

/-- Concatenating argument tuples along `c₁ ++ c₂`. -/
def appendProd : {c₁ c₂ : List (Type u)} → prodTypes c₁ → prodTypes c₂ → prodTypes (c₁ ++ c₂)
  | [], _, _, ys => ys
  | _ :: _, _, (x, xs), ys => (x, appendProd xs ys)

/-- Evaluating a curried multi-arrow `f : arr c d` on an argument tuple `xs : prodTypes c`. -/
def evalArr : {c : List (Type u)} → {d : Type u} → arr c d → prodTypes c → d
  | [], _, f, _ => f
  | _ :: _, _, f, (x, xs) => evalArr (f x) xs

/-- Currying a function `g : prodTypes c → d` into `arr c d`. -/
def curryArgs : {c : List (Type u)} → {d : Type u} → (prodTypes c → d) → arr c d
  | [], _, g => g PUnit.unit
  | _ :: _, _, g => fun x ↦ curryArgs fun xs ↦ g (x, xs)

/-- Currying equivalence `arr c d ≃ (prodTypes c → d)` identifying the curried operad `typeOperad`
with the product-based operad `Sets_T`. -/
def curryEquiv (c : List (Type u)) (d : Type u) : arr c d ≃ (prodTypes c → d) where
  toFun := evalArr
  invFun := curryArgs
  left_inv f := by
    induction c with
    | nil => rfl
    | cons c₀ cs ih =>
      funext x
      exact ih (f x)
  right_inv g := by
    induction c with
    | nil =>
      funext ⟨⟩
      rfl
    | cons c₀ cs ih =>
      funext ⟨x, xs⟩
      exact congrFun (ih fun ys ↦ g (x, ys)) xs

/-- Pointwise extensionality for `arr c d` via `evalArr`. -/
theorem arr_ext {c : List (Type u)} {d : Type u} {f₁ f₂ : arr c d}
    (h : ∀ xs : prodTypes c, evalArr f₁ xs = evalArr f₂ xs) : f₁ = f₂ :=
  (curryEquiv c d).injective (funext h)

/-- Evaluating `evalArr` across `c₁ ++ c₂` decomposes as nested evaluation. -/
theorem evalArr_append {c₁ c₂ : List (Type u)} {d : Type u}
    (f : arr (c₁ ++ c₂) d) (xs₁ : prodTypes c₁) (xs₂ : prodTypes c₂) :
    evalArr f (appendProd xs₁ xs₂) =
      evalArr (evalArr (typeCast (arr_append c₁ c₂ d) f) xs₁) xs₂ := by
  induction c₁ with
  | nil => rfl
  | cons c₀ cs ih =>
    rcases xs₁ with ⟨x, xs⟩
    have h_f :
        typeCast (arr_append (c₀ :: cs) c₂ d) f x =
          typeCast (arr_append cs c₂ d) (f x) := by
      rw [typeCast_proof_irrel (arr_append (c₀ :: cs) c₂ d)
        (congrArg (c₀ → ·) (arr_append cs c₂ d)) f]
      exact typeCast_arrow_cod_apply (arr_append cs c₂ d) f x
    change evalArr (f x) (appendProd xs xs₂) =
      evalArr (evalArr (typeCast (arr_append (c₀ :: cs) c₂ d) f x) xs) xs₂
    rw [h_f]
    exact ih (f x) xs

/-- Evaluating `postComp b f g` on `ys : prodTypes b` applies `f` to `evalArr g ys`. -/
theorem evalArr_postComp {b : List (Type u)} {t t' : Type u}
    (f : t → t') (g : arr b t) (ys : prodTypes b) :
    evalArr (postComp b f g) ys = f (evalArr g ys) := by
  induction b with
  | nil => rfl
  | cons b₀ bs ih =>
    rcases ys with ⟨y, ys'⟩
    exact ih (g y) ys'

/-- Evaluating `compose c' f g` on `xs : prodTypes c'` and `ys : prodTypes b` feeds `evalArr g ys`
into `evalArr f xs`. -/
theorem evalArr_compose {c' b : List (Type u)} {t t' : Type u}
    (f : arr c' (t → t')) (g : arr b t) (xs : prodTypes c') (ys : prodTypes b) :
    evalArr (evalArr (compose c' f g) xs) ys = evalArr f xs (evalArr g ys) := by
  induction c' with
  | nil => exact evalArr_postComp f g ys
  | cons c₀ cs ih =>
    rcases xs with ⟨x, xs'⟩
    exact ih (f x) xs'

/-- Helper transporting a codomain type equality through `evalArr`. -/
private theorem evalArr_cast_cod {c : List (Type u)} {B₁ B₂ : Type u} (hB : B₁ = B₂)
    (f : arr c B₁) (xs : prodTypes c) :
    evalArr (typeCast (congrArg (arr c) hB) f) xs = typeCast hB (evalArr f xs) := by
  subst hB
  rfl

/-- Helper transporting both function list and argument list simultaneously in `evalArr`. -/
private theorem evalArr_cast_both {L₁ L₂ : List (Type u)} (hL : L₁ = L₂) (d : Type u)
    (f : arr L₁ d) (xs : prodTypes L₁) :
    evalArr (typeCast (congrArg (arr · d) hL) f) (typeCast (congrArg prodTypes hL) xs) =
      evalArr f xs := by
  subst hL
  rfl

/-- Prepending an element to a `prodTypes` tuple. -/
def consProd {c : Type u} {cs : List (Type u)} (x : c) (xs : prodTypes cs) :
    prodTypes (c :: cs) :=
  (x, xs)

/-- Evaluation law for `typeMultiComp`: evaluating `(f ∘_i g)` on `(xs₁, ys, xs₃)` evaluates
`g` on `ys` and feeds the result into slot `i` of `f`. -/
theorem evalArr_typeMultiComp {c b : List (Type u)} {i n : ℕ} {d ci : Type u}
    (hc : c.length = n) (hi : i < n) (hci : c.getD i d = ci)
    (f : arr c d) (g : arr b ci)
    (xs₁ : prodTypes (c.take i)) (ys : prodTypes b) (xs₃ : prodTypes (c.drop (i + 1))) :
    let h_split_app : arr c d = arr (c.take i ++ (ci :: c.drop (i + 1))) d := by
      rw [arr_split_at (hc ▸ hi) d, hci, arr_append]
      rfl
    let h_bul : c.take i ++ (b ++ c.drop (i + 1)) = bullet c i b := by
      rw [bullet_def, List.append_assoc]
    evalArr (typeMultiComp i n d ci b c hc hi hci (f, g))
      (typeCast (congrArg prodTypes h_bul)
        (appendProd (c₁ := c.take i) (c₂ := b ++ c.drop (i + 1)) xs₁
          (appendProd (c₁ := b) (c₂ := c.drop (i + 1)) ys xs₃))) =
      evalArr (typeCast h_split_app f)
        (appendProd (c₁ := c.take i) (c₂ := ci :: c.drop (i + 1)) xs₁
          (consProd (evalArr g ys) xs₃)) := by
  intro h_split_app h_bul
  dsimp only [typeMultiComp]
  have h1 := congrArg (arr (c.take i)) (arr_append b (c.drop (i + 1)) d).symm
  have h2 := (arr_append (c.take i) (b ++ c.drop (i + 1)) d).symm
  have h3 := congrArg (arr · d) h_bul
  rw [typeCast_proof_irrel (arr_bullet c b i d).symm (h1.trans (h2.trans h3)),
    ← typeCast_trans h1 (h2.trans h3), ← typeCast_trans h2 h3,
    evalArr_cast_both h_bul d, evalArr_append, typeCast_trans,
    typeCast_rfl, evalArr_cast_cod (arr_append b (c.drop (i + 1)) d).symm,
    evalArr_append, typeCast_trans, typeCast_rfl, evalArr_compose]
  conv_rhs =>
    rw [evalArr_append, typeCast_trans,
      typeCast_proof_irrel _ (by rw [arr_split_at (hc ▸ hi) d, hci]; rfl)]
  rfl

/-- Equivalence between right-associated `prodTypes c` and dependent tuples
`(i : Fin c.length) → c[i]`. -/
def prodEquivPi : (l : List (Type v)) → prodTypes l ≃ ((i : Fin l.length) → l[i])
  | [] =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun ⟨⟩ ↦ rfl
      right_inv := fun g ↦ funext fun i ↦ Fin.elim0 i }
  | x :: xs =>
    { toFun := fun ⟨a, as⟩ ↦ Fin.cases a (fun i ↦ prodEquivPi xs as i)
      invFun := fun g ↦ (g 0, (prodEquivPi xs).symm (fun i ↦ g i.succ))
      left_inv := fun ⟨a, as⟩ ↦ Prod.ext rfl ((prodEquivPi xs).symm_apply_apply as)
      right_inv := fun g ↦ funext fun i ↦ by
        refine Fin.cases rfl (fun j ↦ ?_) i
        simp [(prodEquivPi xs).apply_symm_apply] }

/-- Canonical equivalence bridging curried operations `arr c d` in `typeOperad` with
coordinate-free multimorphisms `CategoryTheory.SymmetricMulticategory.Multihom` on `Type v`. -/
def arrMultihomEquiv (c : List (Type v)) (d : Type v) :
    arr c d ≃
      CategoryTheory.SymmetricMulticategory.Multihom (C := Type v)
        (fun i : Fin c.length ↦ c[i]) d :=
  (curryEquiv c d).trans (Equiv.arrowCongr (prodEquivPi c) (Equiv.refl d))

/-- Nullary-to-unit-slot equivalence `arr [] d ≃ arr [PUnit.{u + 1}] d` (Remark 11). -/
def arrNilEquivPUnit (d : Type u) : arr [] d ≃ arr [PUnit.{u + 1}] d where
  toFun x _ := x
  invFun f := f PUnit.unit
  left_inv _ := rfl
  right_inv _ := funext fun ⟨⟩ ↦ rfl

/-- Nullary-to-unit-slot equivalence `(prodTypes [] → d) ≃ (prodTypes [PUnit.{u + 1}] → d)` in
`Sets_T` (Remark 11). -/
def setsNilEquivPUnit (d : Type u) :
    (prodTypes [] → d) ≃ (prodTypes [PUnit.{u + 1}] → d) where
  toFun f _ := f PUnit.unit
  invFun g _ := g (PUnit.unit, PUnit.unit)
  left_inv _ := funext fun ⟨⟩ ↦ rfl
  right_inv _ := funext fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl

/-- Computable permutation equivalence `arr c d ≃ arr (List.ofFn fun i ↦ c[σ i]) d` indexed by
`σ : Equiv.Perm (Fin c.length)` (Definition 1 item 2 and Note 14). -/
def typePermOfEquiv (d : Type u) (c : List (Type u)) (σ : Equiv.Perm (Fin c.length)) :
    arr c d ≃ arr (List.ofFn fun i ↦ c[σ i]) d :=
  let c' := List.ofFn fun i ↦ c[σ i]
  let idxEquiv : Fin c.length ≃ Fin c'.length :=
    { toFun := fun i ↦ Fin.cast List.length_ofFn.symm (σ.symm i)
      invFun := fun j ↦ σ (Fin.cast List.length_ofFn j)
      left_inv := fun i ↦ by simp
      right_inv := fun j ↦ by simp }
  let piPerm : ((i : Fin c.length) → c[i]) ≃ ((j : Fin c'.length) → c'[j]) :=
    (Equiv.piCongrLeft' (fun i : Fin c.length ↦ c[i]) idxEquiv).trans
      (Equiv.piCongrRight fun j : Fin c'.length ↦ Equiv.cast (List.getElem_ofFn j.isLt).symm)
  (curryEquiv c d).trans
    ((Equiv.arrowCongr ((prodEquivPi c).trans (piPerm.trans (prodEquivPi c').symm))
      (Equiv.refl d)).trans (curryEquiv c' d).symm)

/-- Evaluating `typePermOfEquiv d c σ f` on the `σ`-permuted coordinate tuple of `xs : prodTypes c`
equals `evalArr f xs`. -/
theorem evalArr_typePermOfEquiv (d : Type u) (c : List (Type u))
    (σ : Equiv.Perm (Fin c.length)) (f : arr c d) (xs : prodTypes c) :
    evalArr (typePermOfEquiv d c σ f)
      ((prodEquivPi (List.ofFn fun i ↦ c[σ i])).symm fun j ↦
        cast (List.getElem_ofFn j.isLt).symm
          (prodEquivPi c xs (σ (Fin.cast List.length_ofFn j)))) =
      evalArr f xs := by
  dsimp only [typePermOfEquiv, Equiv.trans_apply]
  refine (congrFun ((curryEquiv (List.ofFn fun i ↦ c[σ i]) d).apply_symm_apply _) _).trans ?_
  rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.refl_apply,
    Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    (prodEquivPi _).apply_symm_apply]
  refine (congrArg (fun z ↦ evalArr f ((prodEquivPi c).symm z))
    ((Equiv.symm_apply_eq _).mpr rfl)).trans ?_
  exact congrArg (evalArr f) ((prodEquivPi c).left_inv xs)

/-- Pointwise evaluation of `typePermOfEquiv d c σ f` on any tuple
`ys : prodTypes (List.ofFn fun i ↦ c[σ i])` permutes coordinates by `σ.symm`. -/
theorem typePermOfEquiv_apply (d : Type u) (c : List (Type u))
    (σ : Equiv.Perm (Fin c.length)) (f : arr c d)
    (ys : prodTypes (List.ofFn fun i ↦ c[σ i])) :
    evalArr (typePermOfEquiv d c σ f) ys =
      evalArr f ((prodEquivPi c).symm fun i ↦
        cast (by simp [List.getElem_ofFn])
          (prodEquivPi _ ys (Fin.cast List.length_ofFn.symm (σ.symm i)))) := by
  let xs := (prodEquivPi c).symm fun i ↦
    cast (by simp [List.getElem_ofFn])
      (prodEquivPi _ ys (Fin.cast List.length_ofFn.symm (σ.symm i)))
  have hys :
      ((prodEquivPi (List.ofFn fun i ↦ c[σ i])).symm fun j ↦
        cast (List.getElem_ofFn j.isLt).symm
          (prodEquivPi c xs (σ (Fin.cast List.length_ofFn j)))) = ys := by
    rw [Equiv.symm_apply_eq]; funext j; dsimp only [xs]; rw [(prodEquivPi c).apply_symm_apply]
    apply eq_of_heq; refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    rw [show Fin.cast _ (σ.symm (σ (Fin.cast _ j))) = j by simp]
  exact (congrArg (evalArr (typePermOfEquiv d c σ f)) hys.symm).trans
    (evalArr_typePermOfEquiv d c σ f xs)

/-- Compatibility of `arrMultihomEquiv` with the colored unit `typeUnit c` and
`CategoryTheory.SymmetricMulticategory.id c`. -/
theorem arrMultihomEquiv_unit (c : Type v) (x : (i : Fin [c].length) → ([c])[i]) :
    arrMultihomEquiv [c] c (typeUnit c) x =
      CategoryTheory.SymmetricMulticategory.id (C := Type v) c (fun _ ↦ x 0) :=
  rfl

private lemma congrProfile_type_apply {I : Type} [Finite I] {X₁ X₂ : I → Type v} {Y : Type v}
    (h : X₁ = X₂) (θ : CategoryTheory.SymmetricMulticategory.Multihom (C := Type v) X₁ Y)
    (x : (i : I) → X₂ i) :
    CategoryTheory.SymmetricMulticategory.congrProfile h θ x =
      θ (fun i ↦ cast (congrFun h.symm i) (x i)) := by subst h; rfl

/-- Equivalence of `arrMultihomEquiv [c] c (typeUnit c)` with `SymmetricMulticategory.reindex`
of `SymmetricMulticategory.id c` along the canonical identification `Fin [c].length ≃ PUnit`. -/
theorem arrMultihomEquiv_unit_eq_reindex (c : Type v) :
    CategoryTheory.SymmetricMulticategory.congrProfile (X₂ := fun _ : Fin [c].length ↦ c)
        (funext fun i : Fin [c].length ↦ match i with | ⟨0, _⟩ => rfl)
        (arrMultihomEquiv [c] c (typeUnit c)) =
      CategoryTheory.SymmetricMulticategory.reindex
        (⟨fun _ ↦ PUnit.unit, fun _ ↦ 0,
          fun i ↦ match i with | ⟨0, _⟩ => rfl, fun ⟨⟩ ↦ rfl⟩ : Fin [c].length ≃ PUnit)
        (CategoryTheory.SymmetricMulticategory.id (C := Type v) c) := by
  funext x; rw [congrProfile_type_apply, arrMultihomEquiv_unit]; exact cast_eq _ (x 0)

/-- Pointwise compatibility of `arrMultihomEquiv [c] c (typeUnit c)` with
`CategoryTheory.SymmetricMulticategory.id c` on `x : Fin 1 → c` after profile transport. -/
theorem arrMultihomEquiv_unit_reindex (c : Type v) (x : Fin 1 → c) :
    CategoryTheory.SymmetricMulticategory.congrProfile (X₂ := fun _ : Fin [c].length ↦ c)
        (funext fun i : Fin [c].length ↦ match i with | ⟨0, _⟩ => rfl)
        (arrMultihomEquiv [c] c (typeUnit c)) x =
      CategoryTheory.SymmetricMulticategory.id (C := Type v) c (fun _ ↦ x 0) :=
  congrFun (arrMultihomEquiv_unit_eq_reindex c) x

end ProductAndBridge

end Papers.arxiv_2303_08894
