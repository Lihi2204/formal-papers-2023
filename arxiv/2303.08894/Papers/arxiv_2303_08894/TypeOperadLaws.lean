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

public import Papers.arxiv_2303_08894.TypeOperad

import Mathlib.Data.List.Basic

/-!
# Verification of the Colored Operad Laws for `typeOperad`

Formalizes Subsection 4.2 of Flores, Taranto, Bond, and Forman,
*"A Formalization of Operads in Coq"* (`arXiv:2303.08894`, lines 527–570),
proving the unit and horizontal/vertical associativity laws for `postComp` and `compose` by list
induction and Note 17 `typeCast` algebra, and deriving all four colored operad axioms
(`typeOperadLaws`) directly from those `compose`/`postComp` identities.

## Main declarations

- `Papers.arxiv_2303_08894.postComp_id`, `Papers.arxiv_2303_08894.compose_id_right`: unit laws
  for `postComp` and `compose`.
- `Papers.arxiv_2303_08894.compose_horiz_assoc`,
  `Papers.arxiv_2303_08894.compose_vert_assoc`: horizontal associativity (`\eqref{eq:compHaa}`)
  and vertical associativity for `compose`.
- `Papers.arxiv_2303_08894.typeOperad_leftUnit`, `Papers.arxiv_2303_08894.typeOperad_rightUnit`,
  `Papers.arxiv_2303_08894.typeOperad_horizAssoc`,
  `Papers.arxiv_2303_08894.typeOperad_vertAssoc`, `Papers.arxiv_2303_08894.typeOperadLaws`:
  `ColoredOperadLaws` for `typeOperad` derived directly from `postComp`/`compose` and Note 17.
- `Papers.arxiv_2303_08894.typeOperad_horizAssoc_witness`,
  `Papers.arxiv_2303_08894.typeOperad_vertAssoc_witness`: concrete non-degenerate witnesses on
  `typeOperad.{0}`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08894

universe u

section ProductSplitting

/-- Splitting a tuple `prodTypes (c₁ ++ c₂)` into `prodTypes c₁ × prodTypes c₂`. -/
def splitProd : {c₁ c₂ : List (Type u)} → prodTypes (c₁ ++ c₂) → prodTypes c₁ × prodTypes c₂
  | [], _, ys => (PUnit.unit, ys)
  | _ :: _, _, (x, xs) => let p := splitProd xs; (consProd x p.1, p.2)

/-- Re-concatenating `splitProd p` recovers `p`. -/
@[simp, grind =]
theorem appendProd_splitProd {c₁ c₂ : List (Type u)} (p : prodTypes (c₁ ++ c₂)) :
    appendProd (splitProd p).1 (splitProd p).2 = p := by
  induction c₁ with
  | nil => rfl
  | cons _ _ ih => rcases p with ⟨_, xs⟩; exact Prod.ext rfl (ih xs)

/-- Casting along `A × B₁ = A × B₂` acts on the second component of a pair. -/
private lemma typeCast_prod_snd {A B₁ B₂ : Type u} (h : (A × B₁) = (A × B₂))
    (h₂ : B₁ = B₂) (a : A) (b : B₁) :
    typeCast h (a, b) = (a, typeCast h₂ b) := by
  subst h₂
  cases h
  rfl

/-- Note 17 items 3 and 4 for arrow types with shared domain `x`: applying a cast
`(x → B₁) = (x → B₂)` to `a : x` commutes with `typeCast` along `h_tail : B₁ = B₂`. -/
private lemma typeCast_arrow_cons {x B₁ B₂ : Type u}
    (h_eq : (x → B₁) = (x → B₂)) (h_tail : B₁ = B₂) (f : x → B₁) (a : x) :
    typeCast h_eq f a = typeCast h_tail (f a) := by
  subst h_tail
  cases h_eq
  rfl

/-- Associativity of `appendProd` across `(c₁ ++ c₂) ++ c₃ = c₁ ++ (c₂ ++ c₃)`. -/
theorem appendProd_assoc {c₁ c₂ c₃ : List (Type u)}
    (xs₁ : prodTypes c₁) (xs₂ : prodTypes c₂) (xs₃ : prodTypes c₃) :
    typeCast (congrArg prodTypes (List.append_assoc c₁ c₂ c₃))
      (appendProd (appendProd xs₁ xs₂) xs₃) =
      appendProd xs₁ (appendProd xs₂ xs₃) := by
  induction c₁ with
  | nil => rfl
  | cons c₀ cs ih =>
    rcases xs₁ with ⟨x, xs⟩
    have h₁ : typeCast (congrArg prodTypes (List.append_assoc (c₀ :: cs) c₂ c₃))
        (appendProd (appendProd (c₁ := c₀ :: cs) (x, xs) xs₂) xs₃) =
        (x, typeCast (congrArg prodTypes (List.append_assoc cs c₂ c₃))
          (appendProd (appendProd xs xs₂) xs₃)) :=
      typeCast_prod_snd _ (congrArg prodTypes (List.append_assoc cs c₂ c₃)) x _
    exact h₁.trans (congrArg (x, ·) (ih xs))

/-- Evaluating a list-cast curried function `typeCast (congrArg (arr · d) hL) f` transports the
list equality onto the argument tuple. -/
theorem evalArr_cast_list {L₁ L₂ : List (Type u)} (hL : L₁ = L₂) (d : Type u)
    (f : arr L₁ d) (xs : prodTypes L₂) :
    evalArr (typeCast (congrArg (arr · d) hL) f) xs =
      evalArr f (typeCast (congrArg prodTypes hL.symm) xs) := by
  subst hL; rfl

/-- Evaluating `evalArr` on a split list `c = c₁ ++ (ci :: c₃)` matches `evalArr` on the
singleton-split type `arr c₁ (ci → arr c₃ d)`. -/
theorem evalArr_split_cons {c c₁ c₃ : List (Type u)} {d ci : Type u}
    (hc : c = c₁ ++ (ci :: c₃)) (h_split : arr c d = arr c₁ (ci → arr c₃ d))
    (f : arr c d) (xs₁ : prodTypes c₁) (y : ci) (xs₃ : prodTypes c₃) :
    evalArr (c := ci :: c₃) (evalArr (c := c₁)
        (typeCast h_split f) xs₁) (consProd y xs₃) =
      evalArr (c := c) f (typeCast (congrArg prodTypes hc.symm)
        (appendProd (c₁ := c₁) (c₂ := ci :: c₃) xs₁ (consProd y xs₃))) := by
  subst hc
  induction c₁ with
  | nil => cases h_split; rfl
  | cons c₀ cs ih =>
    rcases xs₁ with ⟨x, xs⟩
    have h' : arr (cs ++ (ci :: c₃)) d = arr cs (ci → arr c₃ d) := arr_append cs (ci :: c₃) d
    have hcast : typeCast h_split f x = typeCast h' (f x) :=
      typeCast_arrow_cons h_split h' f x
    change evalArr (c := ci :: c₃) (evalArr (c := cs) (typeCast h_split f x) xs) (consProd y xs₃) =
      evalArr (c := cs ++ (ci :: c₃)) (f x)
        (appendProd (c₁ := cs) (c₂ := ci :: c₃) xs (consProd y xs₃))
    rw [hcast]
    exact ih xs h' (f x)

/-- Post-composing with `id` is the identity on `arr b t`. -/
theorem postComp_id {b : List (Type u)} {t : Type u} (g : arr b t) :
    postComp b (id : t → t) g = g := by
  induction b with | nil => rfl | cons _ _ ih => funext x; exact ih (g x)

/-- `compose` with `id : ci → ci` as the inner operation is the identity. -/
theorem compose_id_right {c' : List (Type u)} {ci t' : Type u} (f : arr c' (ci → t')) :
    compose c' (b := [ci]) f (id : ci → ci) = f := by
  induction c' with | nil => rfl | cons _ _ ih => funext x; exact ih (f x)

/-- `cast` equals `typeCast` definitionally. -/
lemma cast_eq_typeCast {A B : Type u} (h : A = B) (a : A) :
    cast h a = typeCast h a := rfl

end ProductSplitting

section ComposeLaws

/-- Rewriting an arbitrary `typeCast h₁ a` to a target proof `h₂ : A = B`. -/
private lemma typeCast_irrel_to {A B : Type u} {h₁ : A = B} (h₂ : A = B) (a : A) :
    typeCast h₁ a = typeCast h₂ a := typeCast_proof_irrel h₁ h₂ a

/-- Transporting list, inner-argument, and codomain equalities out of `compose L₁`. -/
private lemma compose_congr {L₁ L₂ b₁ b₂ : List (Type u)} {t t₁ t₂ : Type u}
    (hL : L₁ = L₂) (hb : b₁ = b₂) (ht : t₁ = t₂) (f : arr L₁ (t → t₁)) (g : arr b₁ t) :
    compose L₁ f g = typeCast (by rw [hL, hb, ht])
      (compose L₂ (typeCast (by rw [hL, ht]) f) (typeCast (by rw [hb]) g)) := by
  subst hL hb ht; rfl

/-- Horizontal associativity law for `compose` (`\eqref{eq:compHaa}` in Section 4.2): nested
compositions at two distinct slots commute up to explicit `typeCast` identifications, proved by
induction on `c₁` and `a` and Note 17 `typeCast` rules. -/
theorem compose_horiz_assoc {c₁ c₂ c₃ a b : List (Type u)} {ci cj d : Type u}
    (α : arr (c₁ ++ (ci :: (c₂ ++ (cj :: c₃)))) d) (β : arr a ci) (γ : arr b cj)
    (hL₁ : arr (c₁ ++ (ci :: (c₂ ++ (cj :: c₃)))) d = arr c₁ (ci → arr (c₂ ++ (cj :: c₃)) d))
    (hL₂ : arr c₁ (arr a (arr (c₂ ++ (cj :: c₃)) d)) = arr (c₁ ++ a ++ c₂) (cj → arr c₃ d))
    (hR₁ : arr (c₁ ++ (ci :: (c₂ ++ (cj :: c₃)))) d = arr (c₁ ++ (ci :: c₂)) (cj → arr c₃ d))
    (hR₂ : arr (c₁ ++ (ci :: c₂)) (arr b (arr c₃ d)) = arr c₁ (ci → arr (c₂ ++ b ++ c₃) d))
    (h_res : arr (c₁ ++ a ++ c₂) (arr b (arr c₃ d)) = arr c₁ (arr a (arr (c₂ ++ b ++ c₃) d))) :
    typeCast h_res
        (compose (c₁ ++ a ++ c₂) (typeCast hL₂ (compose c₁ (typeCast hL₁ α) β)) γ) =
      compose c₁ (typeCast hR₂ (compose (c₁ ++ (ci :: c₂)) (typeCast hR₁ α) γ)) β := by
  induction c₁ with
  | nil =>
    have hL₁_eq : typeCast hL₁ α = α := typeCast_self hL₁ α
    induction a with
    | nil =>
      have hR₁_cod : arr (c₂ ++ (cj :: c₃)) d = arr c₂ (cj → arr c₃ d) :=
        arr_append c₂ (cj :: c₃) d
      have hR₂_app :
          typeCast hR₂ (compose (ci :: c₂) (typeCast hR₁ α) γ) β =
            typeCast h_res (compose (ci :: c₂) (typeCast hR₁ α) γ β) :=
        typeCast_arrow_cons hR₂ h_res _ β
      have hR₁_app : typeCast hR₁ α β = typeCast hR₁_cod (α β) :=
        typeCast_arrow_cons hR₁ hR₁_cod α β
      have hL₂_app : typeCast hL₂ (α β) = typeCast hR₁_cod (α β) :=
        typeCast_proof_irrel hL₂ hR₁_cod (α β)
      change typeCast h_res (compose c₂ (typeCast hL₂ (typeCast hL₁ α β)) γ) =
        typeCast hR₂ (compose (ci :: c₂) (typeCast hR₁ α) γ) β
      rw [hL₁_eq, hL₂_app, hR₂_app]
      exact congrArg (typeCast h_res) (congrArg (fun f ↦ compose c₂ f γ) hR₁_app.symm)
    | cons a₀ as ih =>
      funext y
      have hL₂_t : arr [] (arr as (arr (c₂ ++ (cj :: c₃)) d)) =
          arr ([] ++ as ++ c₂) (cj → arr c₃ d) := by
        simp only [List.nil_append, arr_nil]
        rw [arr_append as c₂]
        congr 1
        exact arr_append c₂ (cj :: c₃) d
      have h_res_t : arr ([] ++ as ++ c₂) (arr b (arr c₃ d)) =
          arr [] (arr as (arr (c₂ ++ b ++ c₃) d)) := by
        simp only [List.nil_append, arr_nil]
        rw [arr_append as c₂, List.append_assoc c₂ b c₃, arr_append c₂, arr_append b]
      have h_res_app :
          typeCast h_res (compose (a₀ :: (as ++ c₂))
              (typeCast hL₂ (compose [] (typeCast hL₁ α) β)) γ) y =
            typeCast h_res_t (compose (a₀ :: (as ++ c₂))
              (typeCast hL₂ (compose [] (typeCast hL₁ α) β)) γ y) :=
        typeCast_arrow_cons h_res h_res_t _ y
      have hL₂_app :
          typeCast hL₂ (compose [] (typeCast hL₁ α) β) y =
            typeCast hL₂_t (compose [] (typeCast hL₁ α) (β y)) :=
        typeCast_arrow_cons hL₂ hL₂_t _ y
      refine h_res_app.trans ?_
      refine (congrArg (fun f ↦ typeCast h_res_t (compose (as ++ c₂) f γ)) hL₂_app).trans ?_
      exact ih (β y) hL₂_t h_res_t
  | cons c₀ cs ih =>
    funext x
    have hL₁' : arr (cs ++ (ci :: (c₂ ++ (cj :: c₃)))) d =
        arr cs (ci → arr (c₂ ++ (cj :: c₃)) d) :=
      arr_append cs (ci :: (c₂ ++ (cj :: c₃))) d
    have hL₂' : arr cs (arr a (arr (c₂ ++ (cj :: c₃)) d)) =
        arr (cs ++ a ++ c₂) (cj → arr c₃ d) := by
      rw [List.append_assoc cs a c₂, arr_append cs, arr_append a]
      congr 2
      exact arr_append c₂ (cj :: c₃) d
    have hR₁' : arr (cs ++ (ci :: (c₂ ++ (cj :: c₃)))) d =
        arr (cs ++ (ci :: c₂)) (cj → arr c₃ d) := by
      rw [show cs ++ (ci :: (c₂ ++ (cj :: c₃))) = (cs ++ (ci :: c₂)) ++ (cj :: c₃) by
        simp only [List.append_assoc, List.cons_append], arr_append]
      rfl
    have hR₂' : arr (cs ++ (ci :: c₂)) (arr b (arr c₃ d)) =
        arr cs (ci → arr (c₂ ++ b ++ c₃) d) := by
      rw [arr_append cs]
      congr 1
      change (ci → arr c₂ (arr b (arr c₃ d))) = (ci → arr (c₂ ++ b ++ c₃) d)
      rw [List.append_assoc, arr_append c₂, arr_append b]
    have h_res' : arr (cs ++ a ++ c₂) (arr b (arr c₃ d)) =
        arr cs (arr a (arr (c₂ ++ b ++ c₃) d)) := by
      rw [List.append_assoc cs a c₂, arr_append cs, arr_append a,
        List.append_assoc c₂ b c₃, arr_append c₂, arr_append b]
    have h_res_app :
        typeCast h_res (compose (c₀ :: (cs ++ a ++ c₂))
            (typeCast hL₂ (compose (c₀ :: cs) (typeCast hL₁ α) β)) γ) x =
          typeCast h_res' (compose (c₀ :: (cs ++ a ++ c₂))
            (typeCast hL₂ (compose (c₀ :: cs) (typeCast hL₁ α) β)) γ x) :=
      typeCast_arrow_cons h_res h_res' _ x
    have hL₂_app :
        typeCast hL₂ (compose (c₀ :: cs) (typeCast hL₁ α) β) x =
          typeCast hL₂' (compose (c₀ :: cs) (typeCast hL₁ α) β x) :=
      typeCast_arrow_cons hL₂ hL₂' _ x
    have hL₁_app : typeCast hL₁ α x = typeCast hL₁' (α x) :=
      typeCast_arrow_cons hL₁ hL₁' α x
    have hR₂_app :
        typeCast hR₂ (compose (c₀ :: (cs ++ (ci :: c₂))) (typeCast hR₁ α) γ) x =
          typeCast hR₂' (compose (c₀ :: (cs ++ (ci :: c₂))) (typeCast hR₁ α) γ x) :=
      typeCast_arrow_cons hR₂ hR₂' _ x
    have hR₁_app : typeCast hR₁ α x = typeCast hR₁' (α x) :=
      typeCast_arrow_cons hR₁ hR₁' α x
    refine h_res_app.trans ?_
    refine (congrArg (fun f ↦ typeCast h_res' (compose (cs ++ a ++ c₂) f γ)) hL₂_app).trans ?_
    refine (congrArg (fun f ↦
      typeCast h_res' (compose (cs ++ a ++ c₂) (typeCast hL₂' (compose cs f β)) γ))
      hL₁_app).trans ?_
    refine (ih (α x) hL₁' hL₂' hR₁' hR₂' h_res').trans ?_
    refine (congrArg (fun f ↦
      compose cs (typeCast hR₂' (compose (cs ++ (ci :: c₂)) f γ)) β) hR₁_app.symm).trans ?_
    exact congrArg (fun f ↦ compose cs f β) hR₂_app.symm

/-- Vertical associativity law for `compose` (Section 4.2, lines 569–570): nested composition at
slot `j` inside `g` commutes with outer composition along `c₁ ++ b₁` up to explicit `typeCast`
identifications, proved by induction on `c₁`, `b₁`, and `a` and Note 17 `typeCast` rules. -/
theorem compose_vert_assoc {c₁ c₃ b₁ b₃ a : List (Type u)} {ci bj d : Type u}
    (f : arr c₁ (ci → arr c₃ d)) (g : arr b₁ (bj → arr b₃ ci)) (γ : arr a bj)
    (hb : arr b₁ (bj → arr b₃ ci) = arr (b₁ ++ (bj :: b₃)) ci)
    (hL : arr c₁ (arr (b₁ ++ (bj :: b₃)) (arr c₃ d)) =
      arr (c₁ ++ b₁) (bj → arr (b₃ ++ c₃) d))
    (hR : arr b₁ (arr a (arr b₃ ci)) = arr (b₁ ++ a ++ b₃) ci)
    (h_res : arr (c₁ ++ b₁) (arr a (arr (b₃ ++ c₃) d)) =
      arr c₁ (arr (b₁ ++ a ++ b₃) (arr c₃ d))) :
    typeCast h_res
        (compose (c₁ ++ b₁) (typeCast hL (compose c₁ f (typeCast hb g))) γ) =
      compose c₁ f (typeCast hR (compose b₁ g γ)) := by
  induction c₁ with
  | nil =>
    induction b₁ with
    | nil =>
      have hb_eq : typeCast hb g = g := typeCast_self hb g
      induction a with
      | nil =>
        have hR_eq : typeCast hR (g γ) = g γ := typeCast_self hR (g γ)
        have hL_app :
            typeCast hL (postComp (bj :: b₃) f g) γ =
              typeCast (arr_append b₃ c₃ d).symm (postComp (bj :: b₃) f g γ) :=
          typeCast_arrow_cons hL (arr_append b₃ c₃ d).symm _ γ
        have h_comb :
            typeCast h_res (typeCast (arr_append b₃ c₃ d).symm (postComp b₃ f (g γ))) =
              postComp b₃ f (g γ) :=
          (typeCast_trans (arr_append b₃ c₃ d).symm h_res (postComp b₃ f (g γ))).trans
            (typeCast_self _ _)
        change typeCast h_res (typeCast hL (postComp (bj :: b₃) f (typeCast hb g)) γ) =
          postComp b₃ f (typeCast hR (g γ))
        rw [hb_eq, hR_eq, hL_app]
        exact h_comb
      | cons a₀ as ih =>
        funext z
        have hR_t : arr [] (arr as (arr b₃ ci)) = arr ([] ++ as ++ b₃) ci := by
          simp only [List.nil_append, arr_nil]
          exact (arr_append as b₃ ci).symm
        have h_res_t : arr ([] ++ []) (arr as (arr (b₃ ++ c₃) d)) =
            arr [] (arr ([] ++ as ++ b₃) (arr c₃ d)) := by
          simp only [List.nil_append, arr_nil]
          rw [arr_append as b₃]
          congr 1
          exact arr_append b₃ c₃ d
        have h_res_app :
            typeCast h_res (postComp (a₀ :: as)
                (typeCast hL (postComp (bj :: b₃) f (typeCast hb g))) γ) z =
              typeCast h_res_t (postComp (a₀ :: as)
                (typeCast hL (postComp (bj :: b₃) f (typeCast hb g))) γ z) :=
          typeCast_arrow_cons h_res h_res_t _ z
        have hR_app :
            typeCast hR (postComp (a₀ :: as) g γ) z =
              typeCast hR_t (postComp (a₀ :: as) g γ z) :=
          typeCast_arrow_cons hR hR_t _ z
        refine h_res_app.trans ?_
        refine (ih (γ z) hR_t h_res_t).trans ?_
        exact congrArg (postComp (as ++ b₃) f) hR_app.symm
    | cons b₀ bs ih =>
      funext y
      have hb_t : arr bs (bj → arr b₃ ci) = arr (bs ++ (bj :: b₃)) ci :=
        (arr_append bs (bj :: b₃) ci).symm
      have hL_t : arr [] (arr (bs ++ (bj :: b₃)) (arr c₃ d)) =
          arr ([] ++ bs) (bj → arr (b₃ ++ c₃) d) := by
        simp only [List.nil_append, arr_nil]
        rw [arr_append bs]
        change arr bs (bj → arr b₃ (arr c₃ d)) = arr bs (bj → arr (b₃ ++ c₃) d)
        congr 2
        exact (arr_append b₃ c₃ d).symm
      have hR_t : arr bs (arr a (arr b₃ ci)) = arr (bs ++ a ++ b₃) ci := by
        rw [List.append_assoc bs a b₃, arr_append bs, arr_append a]
      have h_res_t : arr ([] ++ bs) (arr a (arr (b₃ ++ c₃) d)) =
          arr [] (arr (bs ++ a ++ b₃) (arr c₃ d)) := by
        simp only [List.nil_append, arr_nil]
        rw [List.append_assoc bs a b₃, arr_append bs, arr_append a]
        congr 2
        exact arr_append b₃ c₃ d
      have h_res_app :
          typeCast h_res (compose (b₀ :: bs)
              (typeCast hL (postComp (b₀ :: (bs ++ (bj :: b₃))) f (typeCast hb g))) γ) y =
            typeCast h_res_t (compose (b₀ :: bs)
              (typeCast hL (postComp (b₀ :: (bs ++ (bj :: b₃))) f (typeCast hb g))) γ y) :=
        typeCast_arrow_cons h_res h_res_t _ y
      have hL_app :
          typeCast hL (postComp (b₀ :: (bs ++ (bj :: b₃))) f (typeCast hb g)) y =
            typeCast hL_t (postComp (b₀ :: (bs ++ (bj :: b₃))) f (typeCast hb g) y) :=
        typeCast_arrow_cons hL hL_t _ y
      have hb_app : typeCast hb g y = typeCast hb_t (g y) :=
        typeCast_arrow_cons hb hb_t g y
      have hR_app :
          typeCast hR (compose (b₀ :: bs) g γ) y =
            typeCast hR_t (compose (b₀ :: bs) g γ y) :=
        typeCast_arrow_cons hR hR_t _ y
      refine h_res_app.trans ?_
      refine (congrArg (fun k ↦ typeCast h_res_t (compose bs k γ)) hL_app).trans ?_
      refine (congrArg (fun k ↦
        typeCast h_res_t (compose bs (typeCast hL_t (postComp (bs ++ (bj :: b₃)) f k)) γ))
        hb_app).trans ?_
      refine (ih (g y) hb_t hR_t hL_t h_res_t).trans ?_
      exact congrArg (postComp (bs ++ a ++ b₃) f) hR_app.symm
  | cons c₀ cs ih =>
    funext x
    have hL' : arr cs (arr (b₁ ++ (bj :: b₃)) (arr c₃ d)) =
        arr (cs ++ b₁) (bj → arr (b₃ ++ c₃) d) := by
      rw [arr_append b₁, arr_append cs b₁]
      change arr cs (arr b₁ (bj → arr b₃ (arr c₃ d))) = arr cs (arr b₁ (bj → arr (b₃ ++ c₃) d))
      congr 3
      exact (arr_append b₃ c₃ d).symm
    have h_res' : arr (cs ++ b₁) (arr a (arr (b₃ ++ c₃) d)) =
        arr cs (arr (b₁ ++ a ++ b₃) (arr c₃ d)) := by
      rw [arr_append cs b₁, List.append_assoc b₁ a b₃, arr_append b₁, arr_append a]
      congr 3
      exact arr_append b₃ c₃ d
    have h_res_app :
        typeCast h_res (compose (c₀ :: (cs ++ b₁))
            (typeCast hL (compose (c₀ :: cs) f (typeCast hb g))) γ) x =
          typeCast h_res' (compose (c₀ :: (cs ++ b₁))
            (typeCast hL (compose (c₀ :: cs) f (typeCast hb g))) γ x) :=
      typeCast_arrow_cons h_res h_res' _ x
    have hL_app :
        typeCast hL (compose (c₀ :: cs) f (typeCast hb g)) x =
          typeCast hL' (compose (c₀ :: cs) f (typeCast hb g) x) :=
      typeCast_arrow_cons hL hL' _ x
    refine h_res_app.trans ?_
    refine (congrArg (fun k ↦ typeCast h_res' (compose (cs ++ b₁) k γ)) hL_app).trans ?_
    exact ih (f x) hL' h_res'

end ComposeLaws

section TypeOperadLaws

/-- Left unity holds for `typeOperad`, proved directly from `postComp_id` and Note 17. -/
theorem typeOperad_leftUnit (n : ℕ) (d : Type u) (c : List (Type u))
    (hn : 1 ≤ n) (hc : c.length = n) (α : typeOperad.op d c) :
    let h_type : typeOperad.op d (bullet [d] 0 c) = typeOperad.op d c :=
      congrArg (typeOperad.op d) (bullet_singleton_zero d c)
    cast h_type
      (typeOperad.multiComp 0 1 d d c [d] rfl (Nat.le_refl 1) (hc ▸ hn) Nat.zero_lt_one rfl
        (typeOperad.unit d, α)) = α := by
  intro h_type
  have h_type' : arr (bullet [d] 0 c) d = arr c d := h_type
  have h_len : [d].length = 1 := rfl
  have h_get : [d].getD 0 d = d := rfl
  let α' : arr c d := α
  change typeCast h_type'
    (typeMultiComp 0 1 d d c [d] h_len Nat.zero_lt_one h_get (typeUnit d, α')) = α'
  rw [typeMultiComp_def, typeCast_trans]
  have h_unit :
      typeCast (by rw [arr_split_at (h_len ▸ Nat.zero_lt_one) d, h_get] :
        arr [d] d = arr ([d].take 0) (d → arr ([d].drop (0 + 1)) d)) (typeUnit d) =
        (id : d → d) :=
    typeCast_self _ (typeUnit d)
  have h_post :
      postComp c (typeCast (by rw [arr_split_at (h_len ▸ Nat.zero_lt_one) d, h_get] :
        arr [d] d = arr ([d].take 0) (d → arr ([d].drop (0 + 1)) d)) (typeUnit d)) α' = α' :=
    (congrArg (fun f : d → d ↦ postComp c f α') h_unit).trans (postComp_id α')
  exact (typeCast_self _ _).trans h_post

/-- Right unity holds for `typeOperad`, proved directly from `compose_id_right` and Note 17. -/
theorem typeOperad_rightUnit (n i : ℕ) (d ci : Type u) (c : List (Type u))
    (hn : 1 ≤ n) (hi : i < n) (hc : c.length = n) (hci : c.getD i d = ci)
    (α : typeOperad.op d c) :
    let h_type : typeOperad.op d (bullet c i [ci]) = typeOperad.op d c := by
      rw [← hci]
      exact congrArg (typeOperad.op d) (bullet_right_singleton (hc ▸ hi) d)
    cast h_type
      (typeOperad.multiComp i n d ci [ci] c hc hn (Nat.le_refl 1) hi hci
        (α, typeOperad.unit ci)) = α := by
  subst ci; intro h_type
  have h_type' : arr (bullet c i [c.getD i d]) d = arr c d := h_type
  let α' : arr c d := α
  change typeCast h_type'
    (typeMultiComp i n d (c.getD i d) [c.getD i d] c hc hi rfl
      (α', typeUnit (c.getD i d))) = α'
  rw [typeMultiComp_def, typeCast_trans]
  have h_split : arr c d = arr (c.take i) (c.getD i d → arr (c.drop (i + 1)) d) :=
    arr_split_at (hc ▸ hi) d
  have h_comp :
      compose (c.take i) (typeCast h_split α') (typeUnit (c.getD i d)) = typeCast h_split α' :=
    compose_id_right (typeCast h_split α')
  have h_outer : arr (c.take i) (c.getD i d → arr (c.drop (i + 1)) d) = arr c d :=
    (arr_bullet c [c.getD i d] i d).symm.trans h_type'
  rw [typeCast_irrel_to h_split, h_comp]
  exact (typeCast_proof_irrel _ h_outer _).trans
    ((typeCast_trans h_split h_outer α').trans (typeCast_self _ α'))

/-- Horizontal associativity holds for `typeOperad`, proved directly from `compose_horiz_assoc`
and Note 17 `typeCast` rules. -/
theorem typeOperad_horizAssoc (P : HorizAssocParams typeOperad.{u}) :
    let hi_c : P.i < P.c.length := P.hc ▸ Nat.lt_trans P.hij P.hjn
    let hj_c : P.j < P.c.length := P.hc ▸ P.hjn
    let h_len_ia : (bullet P.c P.i P.a).length = P.n + P.l - 1 := by
      rw [bullet_length hi_c, P.hc, P.ha]
    let h_len_jb : (bullet P.c P.j P.b).length = P.n + P.m - 1 := by
      rw [bullet_length hj_c, P.hc, P.hb]
    let h_idx_j : P.l - 1 + P.j < P.n + P.l - 1 := by
      have := P.hij; have := P.hjn; have := P.hl; omega
    let h_idx_i : P.i < P.n + P.m - 1 := by
      have := P.hij; have := P.hjn; have := P.hm; omega
    let h_get_cj : (bullet P.c P.i P.a).getD (P.l - 1 + P.j) P.d = P.cj := by
      rw [← P.ha, bullet_getD_right P.hij hj_c (P.ha ▸ P.hl) P.d, P.hcj]
    let h_get_ci : (bullet P.c P.j P.b).getD P.i P.d = P.ci := by
      rw [bullet_getD_left P.hij hj_c P.d, P.hci]
    let h_type :
        typeOperad.op P.d (bullet (bullet P.c P.i P.a) (P.l - 1 + P.j) P.b) =
          typeOperad.op P.d (bullet (bullet P.c P.j P.b) P.i P.a) := by
      rw [← P.ha]
      exact congrArg (typeOperad.op P.d)
        (bullet_horiz_assoc P.hij hj_c (P.ha ▸ P.hl))
    cast h_type
      (typeOperad.multiComp (P.l - 1 + P.j) (P.n + P.l - 1) P.d P.cj P.b (bullet P.c P.i P.a)
        h_len_ia (by have := P.hn; have := P.hl; omega) (P.hb ▸ P.hm) h_idx_j h_get_cj
        (typeOperad.multiComp P.i P.n P.d P.ci P.a P.c P.hc (by have := P.hn; omega)
          (P.ha ▸ P.hl) (Nat.lt_trans P.hij P.hjn) P.hci (P.α, P.β), P.γ)) =
      typeOperad.multiComp P.i (P.n + P.m - 1) P.d P.ci P.a (bullet P.c P.j P.b)
        h_len_jb (by have := P.hn; have := P.hm; omega) (P.ha ▸ P.hl) h_idx_i h_get_ci
        (typeOperad.multiComp P.j P.n P.d P.cj P.b P.c P.hc (by have := P.hn; omega)
          (P.hb ▸ P.hm) P.hjn P.hcj (P.α, P.γ), P.β) := by
  rcases P with ⟨n, m, l, i, j, d, ci, cj, a, b, c, α, β, γ, hn, hm, hl, hij, hjn, hc, hb, ha,
    hci, hcj⟩
  subst ci cj
  intro hi_c hj_c h_len_ia h_len_jb h_idx_j h_idx_i h_get_cj h_get_ci h_type
  have h_type' : arr (bullet (bullet c i a) (l - 1 + j) b) d =
      arr (bullet (bullet c j b) i a) d := h_type
  let α' : arr c d := α; let β' : arr a (c.getD i d) := β; let γ' : arr b (c.getD j d) := γ
  change typeCast h_type'
      (typeMultiComp (l - 1 + j) (n + l - 1) d (c.getD j d) b (bullet c i a)
        h_len_ia h_idx_j h_get_cj
        (typeMultiComp i n d (c.getD i d) a c hc (Nat.lt_trans hij hjn) rfl (α', β'), γ')) =
    typeMultiComp i (n + m - 1) d (c.getD i d) a (bullet c j b)
      h_len_jb h_idx_i h_get_ci
      (typeMultiComp j n d (c.getD j d) b c hc hjn rfl (α', γ'), β')
  have hi_c : i < c.length := hc ▸ Nat.lt_trans hij hjn
  have hj_c : j < c.length := hc ▸ hjn
  set c₁ := c.take i; set c₂ := (c.drop (i + 1)).take (j - i - 1); set c₃ := c.drop (j + 1)
  let Ci := c.getD i d; let Cj := c.getD j d
  have h_drop_i : c.drop (i + 1) = c₂ ++ (Cj :: c₃) := by
    have h1 : j - i - 1 < (c.drop (i + 1)).length := by simp; omega
    rw [← List.take_append_drop (j - i - 1) (c.drop (i + 1)),
      List.drop_eq_getElem_cons h1, List.getElem_drop, List.drop_drop]
    simp [c₂, Cj, c₃, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_c,
      show i + 1 + (j - i - 1) = j by omega, show i + 1 + (j - i - 1 + 1) = j + 1 by omega]
  have hc_split : c = c₁ ++ (Ci :: (c₂ ++ (Cj :: c₃))) := by
    have hget : Ci = c[i] := by
      simp [Ci, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_c]
    conv_lhs => rw [← List.take_append_drop i c, List.drop_eq_getElem_cons hi_c, ← hget, h_drop_i]
  have h_len_c₁ : c₁.length = i := List.length_take_of_le (Nat.le_of_lt hi_c)
  have h_cia_take : (bullet c i a).take (l - 1 + j) = c₁ ++ a ++ c₂ := by
    rw [← ha, bullet_def, List.take_append,
      List.take_of_length_le (by rw [List.length_append, h_len_c₁]; omega),
      List.length_append, h_len_c₁, show a.length - 1 + j - (i + a.length) = j - i - 1 by omega]
  have h_cia_drop : (bullet c i a).drop (l - 1 + j + 1) = c₃ := by
    rw [← ha, bullet_def, List.drop_append,
      List.drop_of_length_le (by rw [List.length_append, h_len_c₁]; omega),
      List.nil_append, List.length_append, h_len_c₁, List.drop_drop]
    congr 1
    omega
  have h_cjb_take : (bullet c j b).take i = c₁ := by
    have h_len_cj : (c.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_c)
    rw [bullet_def, List.append_assoc, List.take_append, h_len_cj,
      show i - j = 0 by omega, List.take_zero, List.append_nil, List.take_take,
      Nat.min_eq_left (Nat.le_of_lt hij)]
  have h_cjb_drop : (bullet c j b).drop (i + 1) = c₂ ++ b ++ c₃ := by
    have h_len_cj : (c.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_c)
    rw [bullet_def, List.append_assoc, List.drop_append, h_len_cj,
      show i + 1 - j = 0 by omega, List.drop_zero, List.drop_take,
      show j - (i + 1) = j - i - 1 by omega, List.append_assoc]
  have h_take_j : c.take j = c₁ ++ (Ci :: c₂) := by
    have h2 : c = (c₁ ++ (Ci :: c₂)) ++ (Cj :: c₃) :=
      hc_split.trans (by simp only [List.append_assoc, List.cons_append])
    have h_len_j : (c₁ ++ (Ci :: c₂)).length = j := by
      simp only [c₁, c₂, List.length_append, List.length_cons, List.length_take, List.length_drop]
      omega
    rw [h2, List.take_append, List.take_of_length_le (Nat.le_of_eq h_len_j),
      h_len_j, Nat.sub_self, List.take_zero, List.append_nil]
  have hL₁ : arr (c₁ ++ (Ci :: (c₂ ++ (Cj :: c₃)))) d =
      arr c₁ (Ci → arr (c₂ ++ (Cj :: c₃)) d) :=
    arr_append c₁ (Ci :: (c₂ ++ (Cj :: c₃))) d
  have hL₂ : arr c₁ (arr a (arr (c₂ ++ (Cj :: c₃)) d)) = arr (c₁ ++ a ++ c₂) (Cj → arr c₃ d) := by
    rw [List.append_assoc, arr_append c₁, arr_append a]
    congr 2
    exact arr_append c₂ (Cj :: c₃) d
  have hR₁ : arr (c₁ ++ (Ci :: (c₂ ++ (Cj :: c₃)))) d = arr (c₁ ++ (Ci :: c₂)) (Cj → arr c₃ d) := by
    rw [show c₁ ++ (Ci :: (c₂ ++ (Cj :: c₃))) = (c₁ ++ (Ci :: c₂)) ++ (Cj :: c₃) by
      simp only [List.append_assoc, List.cons_append], arr_append]; rfl
  have hR₂ : arr (c₁ ++ (Ci :: c₂)) (arr b (arr c₃ d)) = arr c₁ (Ci → arr (c₂ ++ b ++ c₃) d) := by
    rw [arr_append c₁]; congr 1
    change (Ci → arr c₂ (arr b (arr c₃ d))) = (Ci → arr (c₂ ++ b ++ c₃) d)
    rw [List.append_assoc, arr_append c₂, arr_append b]
  have h_res : arr (c₁ ++ a ++ c₂) (arr b (arr c₃ d)) = arr c₁ (arr a (arr (c₂ ++ b ++ c₃) d)) := by
    rw [List.append_assoc, arr_append c₁, arr_append a, List.append_assoc,
      arr_append c₂, arr_append b]
  have h_split_c : arr c d = arr (c₁ ++ (Ci :: (c₂ ++ (Cj :: c₃)))) d := congrArg (arr · d) hc_split
  let α₀ : arr (c₁ ++ (Ci :: (c₂ ++ (Cj :: c₃)))) d := typeCast h_split_c α'
  rw [typeMultiComp_def, typeMultiComp_def, typeMultiComp_def, typeMultiComp_def]
  rw [compose_congr h_cia_take rfl (congrArg (arr · d) h_cia_drop),
    compose_congr (rfl : c.take i = c₁) rfl (congrArg (arr · d) h_drop_i),
    compose_congr h_cjb_take rfl (congrArg (arr · d) h_cjb_drop),
    compose_congr h_take_j rfl (rfl : arr c₃ d = arr c₃ d)]
  simp only [typeCast_rfl, typeCast_trans]
  rw [typeCast_irrel_to (h_split_c.trans hL₁), typeCast_irrel_to (h_split_c.trans hR₁),
    ← typeCast_trans h_split_c hL₁, ← typeCast_trans h_split_c hR₁,
    typeCast_irrel_to hL₂, typeCast_irrel_to hR₂]
  change typeCast _ (compose (c₁ ++ a ++ c₂) (typeCast hL₂ (compose c₁ (typeCast hL₁ α₀) β')) γ') =
    typeCast _ (compose c₁ (typeCast hR₂ (compose (c₁ ++ (Ci :: c₂)) (typeCast hR₁ α₀) γ')) β')
  rw [← compose_horiz_assoc α₀ β' γ' hL₁ hL₂ hR₁ hR₂ h_res, typeCast_trans h_res]

/-- Vertical associativity holds for `typeOperad`, proved directly from `compose_vert_assoc`
and Note 17 `typeCast` rules. -/
theorem typeOperad_vertAssoc (k m n i j : ℕ) (d ci bj : Type u) (a b c : List (Type u))
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hi : i < n) (hj : j < m)
    (hc : c.length = n) (hb : b.length = m) (ha : a.length = k)
    (hci : c.getD i d = ci) (hbj : b.getD j ci = bj)
    (α : typeOperad.op d c) (β : typeOperad.op ci b) (γ : typeOperad.op bj a) :
    let hi_c : i < c.length := hc ▸ hi
    let hj_b : j < b.length := hb ▸ hj
    let h_len_ib : (bullet c i b).length = n + m - 1 := by rw [bullet_length hi_c, hc, hb]
    let h_len_ja : 1 ≤ (bullet b j a).length := by rw [bullet_length hj_b, hb, ha]; omega
    let h_idx_ij : i + j < n + m - 1 := by omega
    let h_get_bj : (bullet c i b).getD (i + j) d = bj := by
      calc (bullet c i b).getD (i + j) d = b.getD j d :=
            bullet_getD_mid (Nat.le_of_lt hi_c) hj_b d
        _ = b.getD j ci := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_b]; rfl
        _ = bj := hbj
    let h_type :
        typeOperad.op d (bullet (bullet c i b) (i + j) a) =
          typeOperad.op d (bullet c i (bullet b j a)) :=
      congrArg (typeOperad.op d) (bullet_vert_assoc hi_c hj_b).symm
    cast h_type
      (typeOperad.multiComp (i + j) (n + m - 1) d bj a (bullet c i b)
        h_len_ib (by omega) (ha ▸ hk) h_idx_ij h_get_bj
        (typeOperad.multiComp i n d ci b c hc hn (hb ▸ hm) hi hci (α, β), γ)) =
      typeOperad.multiComp i n d ci (bullet b j a) c hc hn h_len_ja hi hci
        (α, typeOperad.multiComp j m ci bj a b hb hm (ha ▸ hk) hj hbj (β, γ)) := by
  subst ci bj; intro hi_c hj_b h_len_ib h_len_ja h_idx_ij h_get_bj h_type
  have h_type' : arr (bullet (bullet c i b) (i + j) a) d = arr (bullet c i (bullet b j a)) d :=
    h_type
  let α' : arr c d := α; let β' : arr b (c.getD i d) := β
  let γ' : arr a (b.getD j (c.getD i d)) := γ
  change typeCast h_type'
      (typeMultiComp (i + j) (n + m - 1) d (b.getD j (c.getD i d)) a (bullet c i b)
        h_len_ib h_idx_ij h_get_bj
        (typeMultiComp i n d (c.getD i d) b c hc hi rfl (α', β'), γ')) =
    typeMultiComp i n d (c.getD i d) (bullet b j a) c hc hi rfl
      (α', typeMultiComp j m (c.getD i d) (b.getD j (c.getD i d)) a b hb hj rfl (β', γ'))
  have hi_c : i < c.length := hc ▸ hi; have hj_b : j < b.length := hb ▸ hj
  set c₁ := c.take i; set c₃ := c.drop (i + 1); set b₁ := b.take j; set b₃ := b.drop (j + 1)
  let Ci := c.getD i d; let Bj := b.getD j Ci
  have h_cib_take : (bullet c i b).take (i + j) = c₁ ++ b₁ := by
    simp only [bullet_def, List.append_assoc, List.take_append]
    rw [List.take_of_length_le (by simp only [List.length_take_of_le (Nat.le_of_lt hi_c)]; omega),
      List.length_take_of_le (Nat.le_of_lt hi_c), Nat.add_sub_cancel_left,
      show j - b.length = 0 by omega, List.take_zero, List.append_nil]
  have h_cib_drop : (bullet c i b).drop (i + j + 1) = b₃ ++ c₃ := by
    simp only [bullet_def, List.append_assoc, List.drop_append]
    rw [List.drop_of_length_le (by simp only [List.length_take_of_le (Nat.le_of_lt hi_c)]; omega),
      List.length_take_of_le (Nat.le_of_lt hi_c), List.nil_append,
      show i + j + 1 - i = j + 1 by omega, show j + 1 - b.length = 0 by omega, List.drop_zero]
  have hb_split : b = b₁ ++ (Bj :: b₃) := by
    have hget : b.getD j Ci = b[j] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_b, Option.getD_some]
    rw [show Bj = b[j] from hget, ← List.drop_eq_getElem_cons hj_b, List.take_append_drop]
  have h_bul_b : bullet b j a = b₁ ++ a ++ b₃ := by
    simp only [bullet_def, List.append_assoc, b₁, b₃]
  have hf_split : arr c d = arr c₁ (Ci → arr c₃ d) := by rw [arr_split_at hi_c d]
  have hg_split : arr b Ci = arr b₁ (Bj → arr b₃ Ci) := by rw [arr_split_at hj_b Ci]
  let f₀ : arr c₁ (Ci → arr c₃ d) := typeCast hf_split α'
  let g₀ : arr b₁ (Bj → arr b₃ Ci) := typeCast hg_split β'
  have hb_cast : arr b₁ (Bj → arr b₃ Ci) = arr (b₁ ++ (Bj :: b₃)) Ci :=
    (arr_append b₁ (Bj :: b₃) Ci).symm
  have hL : arr c₁ (arr (b₁ ++ (Bj :: b₃)) (arr c₃ d)) =
      arr (c₁ ++ b₁) (Bj → arr (b₃ ++ c₃) d) := by
    rw [arr_append b₁, arr_append c₁ b₁]
    change arr c₁ (arr b₁ (Bj → arr b₃ (arr c₃ d))) = arr c₁ (arr b₁ (Bj → arr (b₃ ++ c₃) d))
    congr 3; exact (arr_append b₃ c₃ d).symm
  have hR : arr b₁ (arr a (arr b₃ Ci)) = arr (b₁ ++ a ++ b₃) Ci := by
    rw [List.append_assoc, arr_append b₁, arr_append a]
  have h_res : arr (c₁ ++ b₁) (arr a (arr (b₃ ++ c₃) d)) =
      arr c₁ (arr (b₁ ++ a ++ b₃) (arr c₃ d)) := by
    rw [arr_append c₁, List.append_assoc, arr_append b₁, arr_append a, arr_append b₃]
  rw [typeMultiComp_def, typeMultiComp_def, typeMultiComp_def, typeMultiComp_def]
  rw [compose_congr h_cib_take rfl (congrArg (arr · d) h_cib_drop),
    compose_congr (rfl : c.take i = c₁) hb_split (rfl : arr c₃ d = arr c₃ d),
    compose_congr (rfl : c.take i = c₁) h_bul_b (rfl : arr c₃ d = arr c₃ d),
    compose_congr (rfl : b.take j = b₁) rfl (rfl : arr b₃ Ci = arr b₃ Ci)]
  simp only [typeCast_rfl, typeCast_trans]
  rw [typeCast_irrel_to (hg_split.trans hb_cast), ← typeCast_trans hg_split hb_cast,
    typeCast_irrel_to hf_split, typeCast_irrel_to hg_split, typeCast_irrel_to hR]
  change typeCast _ (compose (c₁ ++ b₁) (typeCast _ (compose c₁ f₀ (typeCast hb_cast g₀))) γ') =
    typeCast _ (compose c₁ f₀ (typeCast hR (compose b₁ g₀ γ')))
  rw [typeCast_irrel_to hL, ← compose_vert_assoc f₀ g₀ γ' hb_cast hL hR h_res, typeCast_trans h_res]

/-- The curried type operad `typeOperad` satisfies all four operad axioms (`ColoredOperadLaws`). -/
theorem typeOperadLaws : ColoredOperadLaws typeOperad.{u} where
  horizAssoc := typeOperad_horizAssoc
  vertAssoc := typeOperad_vertAssoc
  leftUnit := typeOperad_leftUnit
  rightUnit := typeOperad_rightUnit

/-- Non-degenerate concrete witness for `typeOperad_horizAssoc` on `typeOperad.{0}`:
composing `α : ℕ → Bool → ℕ`, `β : ℕ → ℕ → ℕ`, and `γ : Bool → Bool` at slots `0 < 1` and
evaluating on `(3, 4, false)` yields `21`. -/
theorem typeOperad_horizAssoc_witness :
    let α : typeOperad.{0}.op ℕ [ℕ, Bool] := fun x flag ↦ if flag then x + 10 else x
    let β : typeOperad.{0}.op ℕ [ℕ, ℕ] := fun u v ↦ u + 2 * v
    let γ : typeOperad.{0}.op Bool [Bool] := fun flag ↦ !flag
    typeOperad.{0}.multiComp 0 2 ℕ ℕ [ℕ, ℕ] (bullet [ℕ, Bool] 1 [Bool])
      rfl (by decide) (by decide) (by decide) rfl
      (typeOperad.{0}.multiComp 1 2 ℕ Bool [Bool] [ℕ, Bool]
        rfl (by decide) (by decide) (by decide) rfl (α, γ), β)
      3 4 false = (21 : ℕ) := by
  intro α β γ
  let P : HorizAssocParams typeOperad.{0} :=
    { n := 2, m := 1, l := 2, i := 0, j := 1, d := ℕ, ci := ℕ, cj := Bool
      a := [ℕ, ℕ], b := [Bool], c := [ℕ, Bool], α := α, β := β, γ := γ
      hn := by decide, hm := by decide, hl := by decide, hij := by decide, hjn := by decide
      hc := rfl, hb := rfl, ha := rfl, hci := rfl, hcj := rfl }
  exact (congrFun (congrFun (congrFun (typeOperad_horizAssoc P).symm 3) 4) false).trans rfl

/-- Non-degenerate concrete witness for `typeOperad_vertAssoc` on `typeOperad.{0}`:
composing `α : ℕ → Bool → ℕ`, `β : Bool → ℕ → ℕ`, and `γ : ℕ → ℕ → ℕ` vertically at slots
`i = 0`, `j = 1` and evaluating on `(true, 3, 4, false)` yields `45`. -/
theorem typeOperad_vertAssoc_witness :
    let α : typeOperad.{0}.op ℕ [ℕ, Bool] := fun x flag ↦ if flag then x + 5 else x * 3
    let β : typeOperad.{0}.op ℕ [Bool, ℕ] := fun flag y ↦ if flag then y + 1 else y + 4
    let γ : typeOperad.{0}.op ℕ [ℕ, ℕ] := fun u v ↦ u * v + 2
    typeOperad.{0}.multiComp 0 2 ℕ ℕ (bullet [Bool, ℕ] 1 [ℕ, ℕ]) [ℕ, Bool]
      rfl (by decide) (by decide) (by decide) rfl
      (α, typeOperad.{0}.multiComp 1 2 ℕ ℕ [ℕ, ℕ] [Bool, ℕ]
        rfl (by decide) (by decide) (by decide) rfl (β, γ))
      true 3 4 false = (45 : ℕ) := by
  intro α β γ
  have h := typeOperad_vertAssoc 2 2 2 0 1 ℕ ℕ ℕ [ℕ, ℕ] [Bool, ℕ] [ℕ, Bool]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl α β γ
  exact (congrFun (congrFun (congrFun (congrFun h.symm true) 3) 4) false).trans rfl

end TypeOperadLaws

end Papers.arxiv_2303_08894
