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

public import PaperLib.CategoryTheory.Operad.Basic
public import Papers.arxiv_2303_08894.TarskiUniverse
public import Papers.arxiv_2303_08894.TypeOperadLaws

/-!
# The Product-Indexed Operad of Sets `Sets_T` and Operadic Bridges

This module formalizes Example 5 of Flores, Taranto, Bond, and Forman,
*"A Formalization of Operads in Coq"* (`arXiv:2303.08894`, `CALCO23PaperArXiv.tex:346-354`),
constructing the product-indexed colored operad of sets `setsOperad` on `Type u`, establishing its
coordinate-evaluation formula and all four `ColoredOperadLaws` by currying transport from
`typeOperadLaws`, pulling back to arbitrary Tarski universes `setsOperadOn` (including
`simpleSetsOperad` on `SimpleCode`), and establishing canonical equivalences with
`CategoryTheory.SymmetricMulticategory` multimorphisms on `Type v` and single-colored endomorphism
operads `CategoryTheory.Operad.typeEnd`.

## Main declarations

- `Papers.arxiv_2303_08894.setsOperad`: product-indexed colored operad `Sets_T` on `Type u`
  whose operations are functions `prodTypes c → d`.
- `Papers.arxiv_2303_08894.setsOperad_op`,
  `Papers.arxiv_2303_08894.setsOperad_unit_apply`,
  `Papers.arxiv_2303_08894.setsOperad_multiComp_apply`: definitional projections and the explicit
  coordinate-evaluation formula for partial multi-composition matching Example 5.
- `Papers.arxiv_2303_08894.setsOperadLaws`: verification of all four colored operad axioms for
  `setsOperad` by transport along `curryEquiv` from `typeOperadLaws`.
- `Papers.arxiv_2303_08894.setsOperadOn`,
  `Papers.arxiv_2303_08894.setsOperadOn_op`,
  `Papers.arxiv_2303_08894.setsOperadOnLaws`,
  `Papers.arxiv_2303_08894.simpleSetsOperad`,
  `Papers.arxiv_2303_08894.simpleSetsOperadLaws`: pullback of `setsOperad` to an arbitrary
  Tarski universe `el : Code → Type v` and its instantiation on `SimpleCode`.
- `Papers.arxiv_2303_08894.setsOperad_multiComp_witness`,
  `Papers.arxiv_2303_08894.setsOperad_horizAssoc_witness`: concrete non-degenerate witnesses on
  `setsOperad.{0}`.
- `Papers.arxiv_2303_08894.setsOperad_multihomEquiv`,
  `Papers.arxiv_2303_08894.setsOperad_multihomEquiv_apply`,
  `Papers.arxiv_2303_08894.curryEquiv_trans_setsOperad_multihomEquiv`,
  `Papers.arxiv_2303_08894.setsOperad_multihomEquiv_unit`,
  `Papers.arxiv_2303_08894.prodReplicateEquiv`,
  `Papers.arxiv_2303_08894.setsOperad_singleSorted_typeEnd`,
  `Papers.arxiv_2303_08894.setsOperad_singleSorted_typeEnd_unit`: canonical equivalences
  connecting `setsOperad` with `CategoryTheory.SymmetricMulticategory` on `Type v` and connecting
  its single-colored pullback with `CategoryTheory.Operad.typeEnd`.

## Source correspondence

Corresponds to `CALCO23PaperArXiv.tex` (`arXiv:2303.08894`):

- `\label{exsets}` (`CALCO23PaperArXiv.tex:346-354`): `Papers.arxiv_2303_08894.setsOperad`,
  `Papers.arxiv_2303_08894.setsOperad_op`, `Papers.arxiv_2303_08894.setsOperad_unit_apply`,
  `Papers.arxiv_2303_08894.setsOperad_multiComp_apply`,
  `Papers.arxiv_2303_08894.setsOperadLaws`, `Papers.arxiv_2303_08894.setsOperadOn`,
  `Papers.arxiv_2303_08894.setsOperadOnLaws`, `Papers.arxiv_2303_08894.simpleSetsOperad`,
  `Papers.arxiv_2303_08894.simpleSetsOperadLaws`
- `\label{defoperad1}`, `\label{relwork}`:
  `Papers.arxiv_2303_08894.setsOperad_multihomEquiv`,
  `Papers.arxiv_2303_08894.setsOperad_singleSorted_typeEnd`

## Formalization notes

As documented in `Papers/arxiv_2303_08894/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2303_08894.OperadModel`, Definition 3 item 3 (`\label{defoperad2}`, line 302 of
`CALCO23PaperArXiv.tex`, `arXiv:2303.08894v1`) writes left unity with slot index `1` under
0-based list indexing; `setsOperadLaws` and `setsOperadOnLaws` prove `ColoredOperadLaws` using
the repaired 0-based slot index `0`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08894

universe u v

section SetsOperad

/-- The product-indexed colored operad of sets `Sets_T` (Example 5) on `T = Type u`, where
operations in `setsOperad.op d c` are functions `prodTypes c → d`. -/
noncomputable def setsOperad : ColoredOperad.{u + 1, u} (Type u) where
  op d c := prodTypes c → d
  unit _ := fun x ↦ x.1
  permEquiv d c c' _ h :=
    (curryEquiv c d).symm.trans ((typePermEquiv d h).trans (curryEquiv c' d))
  multiComp i n d ci b c hc _ _ hi hci fg :=
    evalArr (typeMultiComp i n d ci b c hc hi hci (curryArgs fg.1, curryArgs fg.2))

/-- Projection `setsOperad.op d c` reduces definitionally to `prodTypes c → d`. -/
lemma setsOperad_op (d : Type u) (c : List (Type u)) :
    setsOperad.op d c = (prodTypes c → d) := rfl

/-- The colored unit `setsOperad.unit c` acts as the identity on the unary product `c × PUnit`. -/
@[simp, grind =]
lemma setsOperad_unit_apply (c : Type u) (x : c) (p : PUnit) :
    setsOperad.unit c (x, p) = x := rfl

/-- Round-trip cancellation `curryArgs (evalArr f) = f`. -/
private lemma curryArgs_evalArr {c : List (Type u)} {d : Type u} (f : arr c d) :
    curryArgs (evalArr f) = f :=
  (curryEquiv c d).symm_apply_apply f

/-- Round-trip cancellation `evalArr (curryArgs g) = g`. -/
private lemma evalArr_curryArgs {c : List (Type u)} {d : Type u} (g : prodTypes c → d) :
    evalArr (curryArgs g) = g :=
  (curryEquiv c d).apply_symm_apply g

/-- Coordinate evaluation formula for `setsOperad.multiComp` matching Example 5:
`(f ∘_i g)(x_0, ..., x_{i-1}, y, x_{i+1}, ..., x_{n-1}) =
f(x_0, ..., x_{i-1}, g(y), x_{i+1}, ..., x_{n-1})`. -/
theorem setsOperad_multiComp_apply {c b : List (Type u)} {i n : ℕ} {d ci : Type u}
    (hc : c.length = n) (hn : 1 ≤ n) (hb : 1 ≤ b.length) (hi : i < n) (hci : c.getD i d = ci)
    (f : setsOperad.op d c) (g : setsOperad.op ci b)
    (xs₁ : prodTypes (c.take i)) (ys : prodTypes b) (xs₃ : prodTypes (c.drop (i + 1))) :
    let h_bul : c.take i ++ (b ++ c.drop (i + 1)) = bullet c i b := by
      rw [bullet_def, List.append_assoc]
    let h_split : c.take i ++ (ci :: c.drop (i + 1)) = c := by
      have hi_c : i < c.length := hc ▸ hi
      have hget : c.getD i d = c[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_c, Option.getD_some]
      rw [← hci, hget, ← List.drop_eq_getElem_cons hi_c, List.take_append_drop]
    setsOperad.multiComp i n d ci b c hc hn hb hi hci (f, g)
      (typeCast (congrArg prodTypes h_bul)
        (appendProd (c₁ := c.take i) (c₂ := b ++ c.drop (i + 1)) xs₁
          (appendProd (c₁ := b) (c₂ := c.drop (i + 1)) ys xs₃))) =
      f (typeCast (congrArg prodTypes h_split)
        (appendProd (c₁ := c.take i) (c₂ := ci :: c.drop (i + 1)) xs₁
          (consProd (g ys) xs₃))) := by
  intro h_bul h_split
  change evalArr (typeMultiComp i n d ci b c hc hi hci (curryArgs f, curryArgs g)) _ = _
  rw [evalArr_typeMultiComp hc hi hci (curryArgs f) (curryArgs g) xs₁ ys xs₃]
  have hg : evalArr (curryArgs g) ys = g ys := congrFun (evalArr_curryArgs g) ys
  rw [hg, typeCast_proof_irrel _ (congrArg (arr · d) h_split.symm),
    evalArr_cast_list h_split.symm d (curryArgs f)]
  exact congrFun (evalArr_curryArgs f) _

/-- Helper transporting a list-equality cast across `evalArr` between `setsOperad` and
`typeOperad`. -/
private lemma cast_evalArr {L₁ L₂ : List (Type u)} (h : L₁ = L₂) (d : Type u)
    (h₁ : setsOperad.op d L₁ = setsOperad.op d L₂)
    (h₂ : typeOperad.op d L₁ = typeOperad.op d L₂) (f : arr L₁ d) :
    cast h₁ (evalArr f) = evalArr (cast h₂ f) := by
  subst h
  rfl

/-- `setsOperad` satisfies all four colored operad axioms (`ColoredOperadLaws`), proved by
transport along `curryEquiv` from `typeOperadLaws`. -/
theorem setsOperadLaws : ColoredOperadLaws setsOperad.{u} where
  horizAssoc P := by
    let P' : HorizAssocParams typeOperad.{u} :=
      { n := P.n, m := P.m, l := P.l, i := P.i, j := P.j
        d := P.d, ci := P.ci, cj := P.cj, a := P.a, b := P.b, c := P.c
        α := curryArgs P.α, β := curryArgs P.β, γ := curryArgs P.γ
        hn := P.hn, hm := P.hm, hl := P.hl, hij := P.hij, hjn := P.hjn
        hc := P.hc, hb := P.hb, ha := P.ha, hci := P.hci, hcj := P.hcj }
    have h_bul : bullet (bullet P.c P.i P.a) (P.l - 1 + P.j) P.b =
        bullet (bullet P.c P.j P.b) P.i P.a := by
      rw [← P.ha]
      exact bullet_horiz_assoc P.hij (P.hc ▸ P.hjn) (P.ha ▸ P.hl)
    have h_base := typeOperadLaws.{u}.horizAssoc P'
    dsimp only [setsOperad]
    rw [curryArgs_evalArr, curryArgs_evalArr]
    refine (cast_evalArr h_bul P.d _ (by
      rw [← P.ha]
      exact congrArg (typeOperad.op P.d)
        (bullet_horiz_assoc P.hij (P.hc ▸ P.hjn) (P.ha ▸ P.hl))) _).trans ?_
    exact congrArg evalArr h_base
  vertAssoc k m n i j d ci bj a b c hn hm hk hi hj hc hb ha hci hbj α β γ := by
    have h_bul : bullet (bullet c i b) (i + j) a = bullet c i (bullet b j a) :=
      (bullet_vert_assoc (hc ▸ hi) (hb ▸ hj)).symm
    have h_base := typeOperadLaws.{u}.vertAssoc k m n i j d ci bj a b c hn hm hk hi hj hc hb ha
      hci hbj (curryArgs α) (curryArgs β) (curryArgs γ)
    dsimp only [setsOperad]
    rw [curryArgs_evalArr, curryArgs_evalArr]
    refine (cast_evalArr h_bul d _ (congrArg (typeOperad.op d) h_bul) _).trans ?_
    exact congrArg evalArr h_base
  leftUnit n d c hn hc α := by
    have h_base := typeOperadLaws.{u}.leftUnit n d c hn hc (curryArgs α)
    dsimp only [setsOperad]
    refine (cast_evalArr (bullet_singleton_zero d c) d _
      (congrArg (typeOperad.op d) (bullet_singleton_zero d c)) _).trans ?_
    exact (congrArg evalArr h_base).trans (evalArr_curryArgs α)
  rightUnit n i d ci c hn hi hc hci α := by
    have h_bul : bullet c i [ci] = c := by
      rw [← hci]
      exact bullet_right_singleton (hc ▸ hi) d
    have h_base := typeOperadLaws.{u}.rightUnit n i d ci c hn hi hc hci (curryArgs α)
    dsimp only [setsOperad]
    refine (cast_evalArr h_bul d _ (congrArg (typeOperad.op d) h_bul) _).trans ?_
    exact (congrArg evalArr h_base).trans (evalArr_curryArgs α)

end SetsOperad

section TarskiSuboperads

/-- Product-indexed colored operad `Sets_T` restricted to any collection of types decoded by
`el : Code → Type v`, obtained by pulling back `setsOperad.{v}` along `el`. -/
noncomputable def setsOperadOn {Code : Type u} (el : Code → Type v) :
    ColoredOperad.{u, v} Code :=
  pullbackOperad el setsOperad.{v}

/-- Projection `(setsOperadOn el).op d c` reduces definitionally to
`prodTypes (c.map el) → el d`. -/
lemma setsOperadOn_op {Code : Type u} (el : Code → Type v) (d : Code) (c : List Code) :
    (setsOperadOn el).op d c = (prodTypes (c.map el) → el d) := rfl

/-- The restricted product-indexed operad `setsOperadOn el` satisfies all four
`ColoredOperadLaws`. -/
theorem setsOperadOnLaws {Code : Type u} (el : Code → Type v) :
    ColoredOperadLaws (setsOperadOn el) :=
  pullbackOperadLaws el setsOperadLaws.{v}

/-- Instantiation of `Sets_T` on the inductive Tarski universe `SimpleCode` from Example 12,
closed under finite products and function types. -/
noncomputable def simpleSetsOperad : ColoredOperad.{0, 0} SimpleCode :=
  setsOperadOn elSimple

/-- `simpleSetsOperad` satisfies all four `ColoredOperadLaws`. -/
theorem simpleSetsOperadLaws : ColoredOperadLaws simpleSetsOperad :=
  setsOperadOnLaws elSimple

end TarskiSuboperads

section Witnesses

/-- Non-degenerate concrete witness for `setsOperad_multiComp_apply` on `setsOperad.{0}`:
substituting `γ : Bool × PUnit → Bool` (`!flag`) into slot `1` of
`α : ℕ × Bool × PUnit → ℕ` (`if flag then x + 10 else x`) and evaluating at `(11, false, ())`
yields `21`. -/
theorem setsOperad_multiComp_witness :
    let α : setsOperad.{0}.op ℕ [ℕ, Bool] := fun ⟨x, flag, _⟩ ↦ if flag then x + 10 else x
    let γ : setsOperad.{0}.op Bool [Bool] := fun ⟨flag, _⟩ ↦ !flag
    setsOperad.{0}.multiComp 1 2 ℕ Bool [Bool] [ℕ, Bool]
      rfl (by decide) (by decide) (by decide) rfl (α, γ) (11, false, PUnit.unit) = (21 : ℕ) := by
  intro α γ
  exact setsOperad_multiComp_apply (c := [ℕ, Bool]) (b := [Bool]) (i := 1) (n := 2)
    (d := ℕ) (ci := Bool) rfl (by decide) (by decide) (by decide) rfl α γ
    (11, PUnit.unit) (false, PUnit.unit) PUnit.unit

/-- Non-degenerate concrete witness for `setsOperadLaws.horizAssoc` on `setsOperad.{0}`:
composing `α : ℕ × Bool × PUnit → ℕ`, `β : ℕ × ℕ × PUnit → ℕ`, and `γ : Bool × PUnit → Bool`
at slots `0 < 1` and evaluating on `(3, 4, false, ())` yields `21`. -/
theorem setsOperad_horizAssoc_witness :
    let α : setsOperad.{0}.op ℕ [ℕ, Bool] := fun ⟨x, flag, _⟩ ↦ if flag then x + 10 else x
    let β : setsOperad.{0}.op ℕ [ℕ, ℕ] := fun ⟨u, v, _⟩ ↦ u + 2 * v
    let γ : setsOperad.{0}.op Bool [Bool] := fun ⟨flag, _⟩ ↦ !flag
    setsOperad.{0}.multiComp 0 2 ℕ ℕ [ℕ, ℕ] (bullet [ℕ, Bool] 1 [Bool])
      rfl (by decide) (by decide) (by decide) rfl
      (setsOperad.{0}.multiComp 1 2 ℕ Bool [Bool] [ℕ, Bool]
        rfl (by decide) (by decide) (by decide) rfl (α, γ), β)
      (3, 4, false, PUnit.unit) = (21 : ℕ) := by
  intro α β γ
  let P : HorizAssocParams setsOperad.{0} :=
    { n := 2, m := 1, l := 2, i := 0, j := 1, d := ℕ, ci := ℕ, cj := Bool
      a := [ℕ, ℕ], b := [Bool], c := [ℕ, Bool], α := α, β := β, γ := γ
      hn := by decide, hm := by decide, hl := by decide, hij := by decide, hjn := by decide
      hc := rfl, hb := rfl, ha := rfl, hci := rfl, hcj := rfl }
  exact (congrFun (setsOperadLaws.{0}.horizAssoc P).symm (3, 4, false, PUnit.unit)).trans rfl

end Witnesses

section OperadBridges

/-- Canonical equivalence bridging product-indexed operations in `setsOperad.{v}` with
coordinate-free multimorphisms `CategoryTheory.SymmetricMulticategory.Multihom` on `Type v`. -/
def setsOperad_multihomEquiv (c : List (Type v)) (d : Type v) :
    setsOperad.{v}.op d c ≃
      CategoryTheory.SymmetricMulticategory.Multihom (C := Type v)
        (fun i : Fin c.length ↦ c[i]) d :=
  Equiv.arrowCongr (prodEquivPi c) (Equiv.refl d)

/-- Pointwise evaluation of `setsOperad_multihomEquiv`. -/
@[simp, grind =]
lemma setsOperad_multihomEquiv_apply (c : List (Type v)) (d : Type v)
    (f : setsOperad.{v}.op d c) (x : (i : Fin c.length) → c[i]) :
    setsOperad_multihomEquiv c d f x = f ((prodEquivPi c).symm x) := rfl

/-- `setsOperad_multihomEquiv` commutes with `curryEquiv` and `arrMultihomEquiv`. -/
theorem curryEquiv_trans_setsOperad_multihomEquiv (c : List (Type v)) (d : Type v) :
    (curryEquiv c d).trans (setsOperad_multihomEquiv c d) = arrMultihomEquiv c d := rfl

/-- Compatibility of `setsOperad_multihomEquiv` with the colored unit `setsOperad.unit c` and
`CategoryTheory.SymmetricMulticategory.id c`. -/
theorem setsOperad_multihomEquiv_unit (c : Type v) (x : (i : Fin [c].length) → ([c])[i]) :
    setsOperad_multihomEquiv [c] c (setsOperad.{v}.unit c) x =
      CategoryTheory.SymmetricMulticategory.id (C := Type v) c (fun _ ↦ x 0) :=
  (CategoryTheory.type_id_apply c (fun _ ↦ x 0)).symm

/-- Equivalence between right-associated `n`-fold products `prodTypes (List.replicate n X)` and
tuples `Fin n → X`. -/
def prodReplicateEquiv (X : Type v) : (n : ℕ) → prodTypes (List.replicate n X) ≃ (Fin n → X)
  | 0 =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun ⟨⟩ ↦ rfl
      right_inv := fun g ↦ funext fun i ↦ Fin.elim0 i }
  | n + 1 =>
    { toFun := fun ⟨a, as⟩ ↦ Fin.cases a (fun i ↦ prodReplicateEquiv X n as i)
      invFun := fun g ↦ (g 0, (prodReplicateEquiv X n).symm (fun i ↦ g i.succ))
      left_inv := fun ⟨a, as⟩ ↦ Prod.ext rfl ((prodReplicateEquiv X n).symm_apply_apply as)
      right_inv := fun g ↦ funext fun i ↦ by
        refine Fin.cases rfl (fun j ↦ ?_) i
        exact congrFun ((prodReplicateEquiv X n).apply_symm_apply (fun k ↦ g k.succ)) j }

/-- Canonical equivalence identifying `n`-ary operations of the single-colored pullback of
`setsOperad.{v}` to a single type `X` with arity-`n` operations of the symmetric endomorphism
operad `CategoryTheory.Operad.typeEnd X`. -/
def setsOperad_singleSorted_typeEnd (X : Type v) (n : ℕ) :
    singleSortedOp (pullbackOperad (fun _ : PUnit ↦ X) setsOperad.{v}) n ≃
      (CategoryTheory.Operad.typeEnd X).Op (Fin n) :=
  (Equiv.arrowCongr
    ((Equiv.cast (congrArg prodTypes List.map_replicate)).trans
      (prodReplicateEquiv X n))
    (Equiv.refl X)).trans
    (Equiv.cast (CategoryTheory.Operad.typeEnd_op X (Fin n)).symm)

/-- Compatibility of `setsOperad_singleSorted_typeEnd` with the unary unit of the single-colored
pullback and the reindexed unit of `CategoryTheory.Operad.typeEnd X`. -/
theorem setsOperad_singleSorted_typeEnd_unit (X : Type v) :
    setsOperad_singleSorted_typeEnd X 1
        (singleSortedUnit (pullbackOperad (fun _ : PUnit ↦ X) setsOperad.{v})) =
      (CategoryTheory.Operad.typeEnd X).reindex
        (⟨fun _ ↦ PUnit.unit, fun _ ↦ 0,
          fun i ↦ match i with | ⟨0, _⟩ => rfl, fun ⟨⟩ ↦ rfl⟩ : Fin 1 ≃ PUnit)
        (CategoryTheory.Operad.typeEnd X).unit := by
  funext x
  rw [CategoryTheory.Operad.typeEnd_reindex_apply, CategoryTheory.Operad.typeEnd_unit_apply]
  rfl

end OperadBridges

end Papers.arxiv_2303_08894
