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

public import Papers.arxiv_2301_02213.GameCompleteness

import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Ultraproduct Completeness and Relativized Weakening Representations

Ultraproduct generalization of Proposition 1 (`prop:repgame`) to arbitrary cardinalities
(`isSubdirectWeakeningRep_iff_existsWinsRepGame_omega`), relativized weakening relation algebras
(`RelWeakeningRel`, `ExistsRelWeakeningRep`, `isSubdirectWeakeningRep_iff_existsRelWeakeningRep`,
`existsRelWeakeningRep_iff_existsWinsRepGame_omega`), and the compactness reduction from
finite-horizon winning strategies $\Gamma_n(\mathcal{A})$ ($n < \omega$) to
$\Gamma_\omega(\mathcal{A})$ (`existsWinsRepGame_omega_of_forall_nat`). All proofs use only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isSubdirectWeakeningRep_iff_existsWinsRepGame_omega`: Proposition 1 (`prop:repgame`,
  `main.tex:163-165`), proving $\mathcal{A} \in \mathsf{RwkRA} \iff \exists$ has a winning strategy
  for $\Gamma_\omega(\mathcal{A})$.
- `RelWeakeningRel`: weakening relations on a poset $(X, \le)$ restricted to an equivalence
  relation $E \supseteq {\le}$ (`main.tex:120, 184`).
- `ExistsRelWeakeningRep`: existence of an embedding into a relativized weakening relation
  algebra (`main.tex:120, 184`).
- `IsRepresentable.toExistsRelWeakeningRep`, `isSubdirectWeakeningRep_iff_existsRelWeakeningRep`,
  `existsRelWeakeningRep_iff_existsWinsRepGame_omega`: equivalence between subdirect and
  relativized weakening representations (`main.tex:120, 163-165, 184`).
- `existsWinsRepGame_omega_of_forall_nat`: compactness reduction from finite-horizon strategies
  $\Gamma_n(\mathcal{A})$ ($n < \omega$) to $\Gamma_\omega(\mathcal{A})$.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`, Sections 1 and 2):
- `main.tex:120, 184`: `RelWeakeningRel`, `ExistsRelWeakeningRep`,
  `IsRepresentable.toExistsRelWeakeningRep`, `isSubdirectWeakeningRep_iff_existsRelWeakeningRep`.
- `main.tex:163-165, 184-187`: `isSubdirectWeakeningRep_iff_existsWinsRepGame_omega`
  (Proposition 1), `existsRelWeakeningRep_iff_existsWinsRepGame_omega`,
  `existsWinsRepGame_omega_of_forall_nat`.

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma FirstOrder FirstOrder.Language

section UltraproductLift

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

private instance instSubstructureAlg (S : wkRALang.Substructure A) :
    CyclicInvolutiveUnitalDLatticeMagma S where
  sup a b := ⟨a.1 ⊔ b.1, S.fun_mem WkRAFunc.sup ![a.1, b.1]
    (Fin.cases a.2 (Fin.cases b.2 (fun i : Fin 0 ↦ i.elim0)))⟩
  inf a b := ⟨a.1 ⊓ b.1, S.fun_mem WkRAFunc.inf ![a.1, b.1]
    (Fin.cases a.2 (Fin.cases b.2 (fun i : Fin 0 ↦ i.elim0)))⟩
  bot := ⟨⊥, S.fun_mem WkRAFunc.bot (fun i : Fin 0 ↦ i.elim0) (fun i : Fin 0 ↦ i.elim0)⟩
  top := ⟨⊤, S.fun_mem WkRAFunc.top (fun i : Fin 0 ↦ i.elim0) (fun i : Fin 0 ↦ i.elim0)⟩
  mul a b := ⟨a.1 * b.1, S.fun_mem WkRAFunc.mul ![a.1, b.1]
    (Fin.cases a.2 (Fin.cases b.2 (fun i : Fin 0 ↦ i.elim0)))⟩
  one := ⟨1, S.fun_mem WkRAFunc.one (fun i : Fin 0 ↦ i.elim0) (fun i : Fin 0 ↦ i.elim0)⟩
  tilde a := ⟨~a.1, S.fun_mem WkRAFunc.tilde ![a.1] (Fin.cases a.2 (fun i : Fin 0 ↦ i.elim0))⟩
  le a b := a.1 ≤ b.1
  lt a b := a.1 ≤ b.1 ∧ ¬b.1 ≤ a.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  le_top _ := le_top
  bot_le _ := bot_le
  sup_mul_sup _ _ _ _ := Subtype.ext (sup_mul_sup _ _ _ _)
  mul_bot _ := Subtype.ext (mul_bot _)
  bot_mul _ := Subtype.ext (bot_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  one_mul _ := Subtype.ext (one_mul _)
  tilde_tilde _ := Subtype.ext (tilde_tilde _)
  tilde_inf _ _ := Subtype.ext (tilde_inf _ _)

private def substructureSubtypeHom (S : wkRALang.Substructure A) : Hom S A where
  toFun := Subtype.val
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_tilde' _ := rfl

private instance : Countable (Σ l, wkRALang.Functions l) := by
  let enc : (Σ l, wkRALang.Functions l) → Fin 7
    | ⟨0, .bot⟩ => 0 | ⟨0, .top⟩ => 1 | ⟨0, .one⟩ => 2 | ⟨1, .tilde⟩ => 3
    | ⟨2, .inf⟩ => 4 | ⟨2, .sup⟩ => 5 | ⟨2, .mul⟩ => 6
  refine Function.Injective.countable (f := enc) ?_
  rintro ⟨_, f₁⟩ ⟨_, f₂⟩ h
  cases f₁ <;> cases f₂ <;> simp [enc] at h <;> rfl

/-- Ultraproduct lift (`main.tex:186`): if every finitely generated subalgebra of $\mathcal{A}$
belongs to $\mathsf{RwkRA}$, then $\mathcal{A} \in \mathsf{RwkRA}$. -/
private theorem isSubdirectWeakeningRep_of_forall_finset_closure
    (hFin : ∀ s : Finset A, IsSubdirectWeakeningRep
      (@Substructure.closure wkRALang A (instWkRALangStructure A) (s : Set A))) :
    IsSubdirectWeakeningRep A := by
  classical
  by_cases hSub : Subsingleton A
  · rw [isSubdirectWeakeningRep_iff]
    exact ⟨PEmpty, PEmpty.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      fun a b _ ↦ Subsingleton.elim a b⟩
  · rw [not_subsingleton_iff_nontrivial] at hSub
    let S : Finset A → wkRALang.Substructure A :=
      fun s ↦ @Substructure.closure wkRALang A (instWkRALangStructure A) (s : Set A)
    have one_ne_bot : (1 : A) ≠ ⊥ := fun h1 ↦ by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne A
      exact hxy (by rw [← one_mul x, ← one_mul y, h1, bot_mul, bot_mul])
    let fam : ∀ s : Finset A, Σ' (Is : Type u) (Xs : Is → Type u)
        (_ : ∀ i, PartialOrder (Xs i)) (hs : ∀ i, Hom (S s) (WeakeningRel (Xs i))),
        ∀ x y : S s, (∀ i, hs i x = hs i y) → x = y := fun s ↦ by
      have hs := (isSubdirectWeakeningRep_iff _).mp (hFin s)
      exact ⟨Classical.choose hs, Classical.choose (Classical.choose_spec hs),
        Classical.choose (Classical.choose_spec (Classical.choose_spec hs)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hs))),
        Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hs)))⟩
    have hExistsNonemptyIdx : ∀ s : Finset A, ∃ j : (fam s).1, Nonempty ((fam s).2.1 j) := by
      intro s
      have hex : ∃ j : (fam s).1, (fam s).2.2.2.1 j 1 ≠ (fam s).2.2.2.1 j ⊥ := by
        by_contra hAll
        push Not at hAll
        exact one_ne_bot (congrArg Subtype.val ((fam s).2.2.2.2 1 ⊥ hAll))
      obtain ⟨j, hj⟩ := hex
      refine ⟨j, ?_⟩
      by_contra hEmp
      rw [not_nonempty_iff] at hEmp
      apply hj
      ext ⟨x, _⟩
      exact (hEmp.false x).elim
    let 𝒰 : Ultrafilter (Finset A) := Ultrafilter.of (Filter.atTop : Filter (Finset A))
    have hMem : ∀ a : A, ∀ᶠ s in (𝒰 : Filter (Finset A)), a ∈ S s := fun a ↦
      Filter.Eventually.filter_mono (Ultrafilter.of_le _)
        (Filter.eventually_atTop.2 ⟨{a}, fun s hs ↦
          Substructure.subset_closure (by exact_mod_cast hs (Finset.mem_singleton_self a))⟩)
    let Idx := {p : A × A // p.1 ≠ p.2}
    let idxChoice : Idx → ∀ s : Finset A, (fam s).1 := fun p s ↦
      if h : ∃ i : (fam s).1, ∃ (ha : p.1.1 ∈ S s) (hb : p.1.2 ∈ S s),
          (fam s).2.2.2.1 i ⟨p.1.1, ha⟩ ≠ (fam s).2.2.2.1 i ⟨p.1.2, hb⟩
      then Classical.choose h else Classical.choose (hExistsNonemptyIdx s)
    let XComp : Idx → Finset A → Type u := fun p s ↦ (fam s).2.1 (idxChoice p s)
    let instPOComp : ∀ p s, PartialOrder (XComp p s) := fun p s ↦ (fam s).2.2.1 (idxChoice p s)
    let hComp : ∀ p s, Hom (S s) (WeakeningRel (XComp p s)) :=
      fun p s ↦ (fam s).2.2.2.1 (idxChoice p s)
    have hNonempty : ∀ p s, Nonempty (XComp p s) := fun p s ↦ by
      dsimp only [XComp, idxChoice]
      split_ifs with hex
      · by_contra hEmp
        rw [not_nonempty_iff] at hEmp
        obtain ⟨_, _, hne⟩ := Classical.choose_spec hex
        apply hne
        ext ⟨x, _⟩
        exact (hEmp.false x).elim
      · exact Classical.choose_spec (hExistsNonemptyIdx s)
    let setoidP : ∀ p : Idx, Setoid (∀ s, XComp p s) :=
      fun p ↦ (𝒰 : Filter (Finset A)).productSetoid (XComp p)
    let XProd : Idx → Type u := fun p ↦ Quotient (setoidP p)
    let instPOProd : ∀ p, PartialOrder (XProd p) := fun p ↦
      { le := Quotient.lift₂
          (fun x y : ∀ s, XComp p s ↦
            ∀ᶠ s in (𝒰 : Filter (Finset A)), @LE.le _ (instPOComp p s).toLE (x s) (y s))
          (fun _ _ _ _ hx hy ↦
            propext ⟨fun h ↦ by filter_upwards [hx, hy, h] with s hxs hys hs; rwa [← hxs, ← hys],
                     fun h ↦ by filter_upwards [hx, hy, h] with s hxs hys hs; rwa [hxs, hys]⟩)
        le_refl := Quotient.ind fun _ ↦
          Filter.Eventually.of_forall fun s ↦ (instPOComp p s).le_refl _
        le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ by
          change ∀ᶠ s in (𝒰 : Filter (Finset A)), _
          filter_upwards [h₁, h₂] with s hs₁ hs₂
          exact (instPOComp p s).le_trans _ _ _ hs₁ hs₂
        le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ by
          apply Quotient.sound
          change ∀ᶠ s in (𝒰 : Filter (Finset A)), _
          filter_upwards [h₁, h₂] with s hs₁ hs₂
          exact (instPOComp p s).le_antisymm _ _ hs₁ hs₂ }
    let wit (a : A) (s : Finset A) : S s := if ha : a ∈ S s then ⟨a, ha⟩ else ⊥
    have hwit : ∀ a : A, ∀ᶠ s in (𝒰 : Filter (Finset A)), (wit a s : A) = a := fun a ↦ by
      filter_upwards [hMem a] with s ha
      simp [wit, ha]
    let H (p : Idx) (a : A) : WeakeningRel (XProd p) :=
      { carrier := {q : XProd p × XProd p | Quotient.liftOn₂ q.1 q.2
          (fun x y ↦ ∀ᶠ s in (𝒰 : Filter (Finset A)), (x s, y s) ∈ hComp p s (wit a s))
          (fun _ _ _ _ hx hy ↦
            propext ⟨fun h ↦ by filter_upwards [hx, hy, h] with s hxs hys hs; rwa [← hxs, ← hys],
                     fun h ↦ by filter_upwards [hx, hy, h] with s hxs hys hs; rwa [hxs, hys]⟩)}
        isWeakening := by
          rw [isWeakeningRelation_def]
          rintro ⟨x'⟩ ⟨x⟩ ⟨y⟩ ⟨y'⟩ hx hxy hy
          change ∀ᶠ s in (𝒰 : Filter (Finset A)), _
          filter_upwards [hx, hxy, hy] with s hs₁ hs₂ hs₃
          exact (hComp p s (wit a s)).weakening hs₁ hs₂ hs₃ }
    have memH : ∀ {p : Idx} {x y : ∀ s, XComp p s} {a : A},
        (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p a ↔
          ∀ᶠ s in (𝒰 : Filter (Finset A)), (x s, y s) ∈ hComp p s (wit a s) :=
      fun {_ _ _ _} ↦ Iff.rfl
    let hom (p : Idx) : Hom A (WeakeningRel (XProd p)) :=
      { toFun := H p
        map_inf' := fun a b ↦ by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_inf]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p (a ⊓ b) ↔
            (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p a ∧
              (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p b
          simp only [memH, ← Filter.eventually_and]
          refine Filter.eventually_congr ?_
          filter_upwards [hwit (a ⊓ b), hwit a, hwit b] with s hab ha hb
          have hw : wit (a ⊓ b) s = wit a s ⊓ wit b s := Subtype.ext <| by
            change (wit (a ⊓ b) s : A) = (wit a s : A) ⊓ (wit b s : A)
            rw [hab, ha, hb]
          rw [hw, (hComp p s).map_inf, WeakeningRel.mem_inf]
        map_sup' := fun a b ↦ by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_sup]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p (a ⊔ b) ↔
            (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p a ∨
              (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p b
          simp only [memH, ← Ultrafilter.eventually_or]
          refine Filter.eventually_congr ?_
          filter_upwards [hwit (a ⊔ b), hwit a, hwit b] with s hab ha hb
          have hw : wit (a ⊔ b) s = wit a s ⊔ wit b s := Subtype.ext <| by
            change (wit (a ⊔ b) s : A) = (wit a s : A) ⊔ (wit b s : A)
            rw [hab, ha, hb]
          rw [hw, (hComp p s).map_sup, WeakeningRel.mem_sup]
        map_bot' := by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_bot]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p ⊥ ↔ False
          simp only [memH, iff_false]
          intro hbot
          have hfalse : ∀ᶠ _ : Finset A in (𝒰 : Filter (Finset A)), False := by
            filter_upwards [hbot, hwit ⊥] with s hs hb
            rw [show wit ⊥ s = ⊥ from Subtype.ext hb, (hComp p s).map_bot] at hs
            exact hs
          exact 𝒰.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
        map_top' := by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_top]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p ⊤ ↔ True
          simp only [memH, iff_true]
          filter_upwards [hwit ⊤] with s ht
          rw [show wit ⊤ s = ⊤ from Subtype.ext ht, (hComp p s).map_top]
          exact Set.mem_univ _
        map_mul' := fun a b ↦ by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_mul]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p (a * b) ↔
            ∃ z : XProd p,
              (Quotient.mk (setoidP p) x, z) ∈ H p a ∧ (z, Quotient.mk (setoidP p) y) ∈ H p b
          simp only [memH]
          have hwMul : ∀ᶠ s in (𝒰 : Filter (Finset A)), wit (a * b) s = wit a s * wit b s := by
            filter_upwards [hwit (a * b), hwit a, hwit b] with s hmul ha hb
            exact Subtype.ext <| by
              change (wit (a * b) s : A) = (wit a s : A) * (wit b s : A)
              rw [hmul, ha, hb]
          refine ⟨fun hab ↦ ?_, fun ⟨z, ha, hb⟩ ↦ ?_⟩
          · have hex : ∀ᶠ s in (𝒰 : Filter (Finset A)), ∃ z : XComp p s,
                (x s, z) ∈ hComp p s (wit a s) ∧ (z, y s) ∈ hComp p s (wit b s) := by
              filter_upwards [hab, hwMul] with s hs hmul
              rw [hmul, (hComp p s).map_mul, WeakeningRel.mem_mul] at hs
              exact hs
            let zFn : ∀ s, XComp p s := fun s ↦
              if h : ∃ z : XComp p s,
                  (x s, z) ∈ hComp p s (wit a s) ∧ (z, y s) ∈ hComp p s (wit b s)
              then Classical.choose h else Classical.choice (hNonempty p s)
            refine ⟨Quotient.mk (setoidP p) zFn, ?_, ?_⟩
            · rw [memH]
              filter_upwards [hex] with s hs
              simpa only [zFn, dite_eq_left hs] using (Classical.choose_spec hs).1
            · rw [memH]
              filter_upwards [hex] with s hs
              simpa only [zFn, dite_eq_left hs] using (Classical.choose_spec hs).2
          · obtain ⟨zf⟩ := z
            change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) zf) ∈ H p a at ha
            change (Quotient.mk (setoidP p) zf, Quotient.mk (setoidP p) y) ∈ H p b at hb
            rw [memH] at ha hb
            filter_upwards [ha, hb, hwMul] with s hsa hsb hmul
            rw [hmul, (hComp p s).map_mul, WeakeningRel.mem_mul]
            exact ⟨zf s, hsa, hsb⟩
        map_one' := by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_one]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p 1 ↔
            @LE.le _ (instPOProd p).toLE (Quotient.mk (setoidP p) x) (Quotient.mk (setoidP p) y)
          simp only [memH]
          refine Filter.eventually_congr ?_
          filter_upwards [hwit 1] with s h1
          rw [show wit 1 s = 1 from Subtype.ext h1, (hComp p s).map_one, WeakeningRel.mem_one]
        map_tilde' := fun a ↦ by
          ext ⟨⟨x⟩, ⟨y⟩⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_tilde]
          change (Quotient.mk (setoidP p) x, Quotient.mk (setoidP p) y) ∈ H p (~a) ↔
            (Quotient.mk (setoidP p) y, Quotient.mk (setoidP p) x) ∉ H p a
          simp only [memH]
          rw [← Ultrafilter.eventually_not]
          refine Filter.eventually_congr ?_
          filter_upwards [hwit (~a), hwit a] with s hna ha
          have hw : wit (~a) s = ~(wit a s) := Subtype.ext <| by
            change (wit (~a) s : A) = ~((wit a s : A))
            rw [hna, ha]
          rw [hw, (hComp p s).map_tilde, WeakeningRel.mem_tilde] }
    rw [isSubdirectWeakeningRep_iff]
    refine ⟨Idx, XProd, instPOProd, hom, ?_⟩
    intro a b hab
    by_contra hne
    let p : Idx := ⟨(a, b), hne⟩
    have hex : ∀ᶠ s in (𝒰 : Filter (Finset A)),
        ∃ q : XComp p s × XComp p s, (q ∈ hComp p s (wit a s)) ↔ (q ∉ hComp p s (wit b s)) := by
      filter_upwards [hMem a, hMem b] with s ha hb
      have hSubNe : (⟨a, ha⟩ : S s) ≠ ⟨b, hb⟩ := fun hEq ↦ hne (congrArg Subtype.val hEq)
      have hexI : ∃ i : (fam s).1, ∃ (ha' : p.1.1 ∈ S s) (hb' : p.1.2 ∈ S s),
          (fam s).2.2.2.1 i ⟨p.1.1, ha'⟩ ≠ (fam s).2.2.2.1 i ⟨p.1.2, hb'⟩ := by
        by_contra hAll
        push Not at hAll
        exact hSubNe ((fam s).2.2.2.2 ⟨a, ha⟩ ⟨b, hb⟩ fun i ↦ hAll i ha hb)
      have hhne : hComp p s (wit a s) ≠ hComp p s (wit b s) := by
        dsimp only [wit]
        rw [dite_eq_left ha, dite_eq_left hb]
        dsimp only [hComp]
        let Q : (fam s).1 → Prop := fun i ↦
          ∀ (ha' : p.1.1 ∈ S s) (hb' : p.1.2 ∈ S s),
            (fam s).2.2.2.1 i ⟨p.1.1, ha'⟩ ≠ (fam s).2.2.2.1 i ⟨p.1.2, hb'⟩
        suffices hQ : Q (idxChoice p s) from hQ ha hb
        dsimp only [idxChoice]
        rw [dite_eq_left hexI]
        intro _ _
        exact (Classical.choose_spec hexI).2.2
      by_cases hsub : (hComp p s (wit a s) : Set (XComp p s × XComp p s)) ⊆ hComp p s (wit b s)
      · obtain ⟨q, hqb, hqa⟩ := Set.not_subset.mp fun hsub' ↦
          hhne (SetLike.ext' (Set.Subset.antisymm hsub hsub'))
        exact ⟨q, fun h _ ↦ hqa h, fun h ↦ False.elim (h hqb)⟩
      · obtain ⟨q, hqa, hqb⟩ := Set.not_subset.mp hsub
        exact ⟨q, fun _ ↦ hqb, fun _ ↦ hqa⟩
    let qFn : ∀ s, XComp p s × XComp p s := fun s ↦
      if h : ∃ q : XComp p s × XComp p s, (q ∈ hComp p s (wit a s)) ↔ (q ∉ hComp p s (wit b s))
      then Classical.choose h
      else (Classical.choice (hNonempty p s), Classical.choice (hNonempty p s))
    have hdiff : ∀ᶠ s in (𝒰 : Filter (Finset A)),
        ((qFn s) ∈ hComp p s (wit a s)) ↔ ((qFn s) ∉ hComp p s (wit b s)) := by
      filter_upwards [hex] with s hs
      simpa only [qFn, dite_eq_left hs] using Classical.choose_spec hs
    have hmem :
        (Quotient.mk (setoidP p) (fun s ↦ (qFn s).1),
         Quotient.mk (setoidP p) (fun s ↦ (qFn s).2)) ∈ hom p a ↔
        (Quotient.mk (setoidP p) (fun s ↦ (qFn s).1),
         Quotient.mk (setoidP p) (fun s ↦ (qFn s).2)) ∈ hom p b := by
      rw [hab p]
    change (∀ᶠ s in (𝒰 : Filter (Finset A)), qFn s ∈ hComp p s (wit a s)) ↔
      (∀ᶠ s in (𝒰 : Filter (Finset A)), qFn s ∈ hComp p s (wit b s)) at hmem
    have hnot : (∀ᶠ s in (𝒰 : Filter (Finset A)), qFn s ∈ hComp p s (wit a s)) ↔
        ¬∀ᶠ s in (𝒰 : Filter (Finset A)), qFn s ∈ hComp p s (wit b s) := by
      rw [← Ultrafilter.eventually_not]
      exact Filter.eventually_congr hdiff
    tauto

/-- **Proposition 1 (`prop:repgame`, `main.tex:163-165`)**:
$\mathcal{A} \in \mathsf{RwkRA} = \mathbb{SP}\{\mathbf{wk}(X, \le)\}$ if and only if $\exists$ has a
winning strategy for $\Gamma_\omega(\mathcal{A})$. -/
theorem isSubdirectWeakeningRep_iff_existsWinsRepGame_omega :
    IsSubdirectWeakeningRep A ↔ ExistsWinsRepGame A ⊤ := by
  refine ⟨isSubdirectWeakeningRep_imp_existsWinsRepGame_omega, fun hWin ↦ ?_⟩
  refine isSubdirectWeakeningRep_of_forall_finset_closure fun s ↦ ?_
  let S := @Substructure.closure wkRALang A (instWkRALangStructure A) (s : Set A)
  have : Countable S := (s.countable_toSet).substructure_closure (L := wkRALang)
  exact existsWinsRepGame_omega_imp_isSubdirectWeakeningRep_countable
    (hWin.of_injectiveHom_omega (substructureSubtypeHom S) Subtype.val_injective)

end UltraproductLift

/-- Weakening relations on a poset $(X, \le)$ restricted to an equivalence relation
$E \supseteq {\le}$ (`main.tex:120`, `main.tex:184`). -/
@[ext]
structure RelWeakeningRel (X : Type u) [PartialOrder X]
    (E : Set (X × X)) (hE_eq : Equivalence (fun x y ↦ (x, y) ∈ E))
    (hE_le : posetLeRel X ⊆ E) : Type u where
  /-- Underlying binary relation contained in `E`. -/
  carrier : Set (X × X)
  /-- Weakening closure condition. -/
  isWeakening : IsWeakeningRelation carrier
  /-- Containment in the ambient equivalence relation `E`. -/
  subset_eqv : carrier ⊆ E

namespace RelWeakeningRel

variable {X : Type u} [PartialOrder X] {E : Set (X × X)}
  {hE_eq : Equivalence (fun x y ↦ (x, y) ∈ E)} {hE_le : posetLeRel X ⊆ E}

instance : SetLike (RelWeakeningRel X E hE_eq hE_le) (X × X) where
  coe := RelWeakeningRel.carrier
  coe_injective R S h := by
    obtain ⟨c₁, hw₁, hs₁⟩ := R
    obtain ⟨c₂, hw₂, hs₂⟩ := S
    simp only at h
    subst h
    rfl

/-- Membership in `RelWeakeningRel` reduces to membership in `carrier`. -/
@[simp]
theorem mem_carrier {R : RelWeakeningRel X E hE_eq hE_le} {p : X × X} :
    p ∈ R.carrier ↔ p ∈ R :=
  Iff.rfl

/-- Weakening closure applied to elements of `RelWeakeningRel`. -/
theorem weakening {R : RelWeakeningRel X E hE_eq hE_le} {x' x y y' : X}
    (hx : x' ≤ x) (hxy : (x, y) ∈ R) (hy : y ≤ y') : (x', y') ∈ R := by
  have hw := R.isWeakening
  rw [isWeakeningRelation_def] at hw
  exact hw hx hxy hy

instance : DistribLattice (RelWeakeningRel X E hE_eq hE_le) where
  sup R S :=
    ⟨(R : Set (X × X)) ∪ S,
      by
        rw [isWeakeningRelation_def]
        rintro x' x y y' hx (h1 | h2) hy
        · exact Or.inl (R.weakening hx h1 hy)
        · exact Or.inr (S.weakening hx h2 hy),
      Set.union_subset R.subset_eqv S.subset_eqv⟩
  inf R S :=
    ⟨(R : Set (X × X)) ∩ S,
      by
        rw [isWeakeningRelation_def]
        rintro x' x y y' hx ⟨h1, h2⟩ hy
        exact ⟨R.weakening hx h1 hy, S.weakening hx h2 hy⟩,
      Set.inter_subset_left.trans R.subset_eqv⟩
  le R S := (R : Set (X × X)) ⊆ S
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := SetLike.ext' (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf _ _ _ _ hp := by
    rcases hp with ⟨h1 | h2, h3 | h4⟩
    exacts [Or.inl h1, Or.inl h1, Or.inl h3, Or.inr ⟨h2, h4⟩]

instance : BoundedOrder (RelWeakeningRel X E hE_eq hE_le) where
  top :=
    ⟨E,
      by
        rw [isWeakeningRelation_def]
        intro x' x y y' hx hxy hy
        exact hE_eq.trans (hE_le (mem_posetLeRel.mpr hx))
          (hE_eq.trans hxy (hE_le (mem_posetLeRel.mpr hy))),
      Set.Subset.rfl⟩
  bot :=
    ⟨∅,
      by
        rw [isWeakeningRelation_def]
        intro _ _ _ _ _ h _
        exact False.elim h,
      Set.empty_subset E⟩
  le_top R := R.subset_eqv
  bot_le _ := Set.empty_subset _

instance : Mul (RelWeakeningRel X E hE_eq hE_le) where
  mul R S :=
    ⟨relComp R S,
      by
        rw [isWeakeningRelation_def]
        intro x' x z z' hx'x hxz hzz'
        rw [mem_relComp] at hxz ⊢
        obtain ⟨y, hxy, hyz⟩ := hxz
        exact ⟨y, R.weakening hx'x hxy le_rfl, S.weakening le_rfl hyz hzz'⟩,
      fun p hp ↦ by
        rw [mem_relComp] at hp
        obtain ⟨y, hxy, hyz⟩ := hp
        exact hE_eq.trans (R.subset_eqv hxy) (S.subset_eqv hyz)⟩

instance : One (RelWeakeningRel X E hE_eq hE_le) where
  one :=
    ⟨posetLeRel X,
      by
        rw [isWeakeningRelation_def]
        intro x' x y y' hx'x hxy hyy'
        rw [mem_posetLeRel] at hxy ⊢
        exact hx'x.trans (hxy.trans hyy'),
      hE_le⟩

instance : HasTilde (RelWeakeningRel X E hE_eq hE_le) where
  tilde R :=
    ⟨E ∩ relTilde R,
      by
        rw [isWeakeningRelation_def]
        rintro x' x y y' hx'x ⟨hE, hxy⟩ hyy'
        rw [Set.mem_inter_iff, mem_relTilde]
        rw [mem_relTilde] at hxy
        exact ⟨hE_eq.trans (hE_le (mem_posetLeRel.mpr hx'x))
          (hE_eq.trans hE (hE_le (mem_posetLeRel.mpr hyy'))),
          fun hy'x' ↦ hxy (R.weakening hyy' hy'x' hx'x)⟩,
      Set.inter_subset_left⟩

@[simp]
theorem mem_bot (p : X × X) : p ∈ (⊥ : RelWeakeningRel X E hE_eq hE_le) ↔ False := Iff.rfl

@[simp]
theorem mem_top (p : X × X) : p ∈ (⊤ : RelWeakeningRel X E hE_eq hE_le) ↔ p ∈ E := Iff.rfl

@[simp]
theorem mem_inf (R S : RelWeakeningRel X E hE_eq hE_le) (p : X × X) :
    p ∈ R ⊓ S ↔ p ∈ R ∧ p ∈ S := Iff.rfl

@[simp]
theorem mem_sup (R S : RelWeakeningRel X E hE_eq hE_le) (p : X × X) :
    p ∈ R ⊔ S ↔ p ∈ R ∨ p ∈ S := Iff.rfl

@[simp]
theorem mem_mul (R S : RelWeakeningRel X E hE_eq hE_le) (p : X × X) :
    p ∈ R * S ↔ ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S :=
  mem_relComp

@[simp]
theorem mem_one (p : X × X) : p ∈ (1 : RelWeakeningRel X E hE_eq hE_le) ↔ p.1 ≤ p.2 :=
  mem_posetLeRel

@[simp]
theorem mem_tilde (R : RelWeakeningRel X E hE_eq hE_le) (p : X × X) :
    p ∈ ~R ↔ p ∈ E ∧ (p.2, p.1) ∉ R := by
  change p ∈ E ∩ relTilde R ↔ p ∈ E ∧ (p.2, p.1) ∉ R
  rw [Set.mem_inter_iff, mem_relTilde]
  exact Iff.rfl

instance instCyclicInvolutiveUnitalDLatticeMagma :
    CyclicInvolutiveUnitalDLatticeMagma (RelWeakeningRel X E hE_eq hE_le) where
  sup_mul_sup R S U V := by
    ext ⟨x, z⟩
    change (x, z) ∈ (R ⊔ S) * (U ⊔ V) ↔ (x, z) ∈ R * U ⊔ R * V ⊔ S * U ⊔ S * V
    simp only [mem_mul, mem_sup]
    constructor
    · rintro ⟨y, hR | hS, hU | hV⟩
      · exact Or.inl (Or.inl (Or.inl ⟨y, hR, hU⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨y, hR, hV⟩))
      · exact Or.inl (Or.inr ⟨y, hS, hU⟩)
      · exact Or.inr ⟨y, hS, hV⟩
    · rintro (((⟨y, hR, hU⟩ | ⟨y, hR, hV⟩) | ⟨y, hS, hU⟩) | ⟨y, hS, hV⟩)
      · exact ⟨y, Or.inl hR, Or.inl hU⟩
      · exact ⟨y, Or.inl hR, Or.inr hV⟩
      · exact ⟨y, Or.inr hS, Or.inl hU⟩
      · exact ⟨y, Or.inr hS, Or.inr hV⟩
  mul_bot R := by
    ext ⟨x, z⟩
    change (x, z) ∈ R * (⊥ : RelWeakeningRel X E hE_eq hE_le) ↔
      (x, z) ∈ (⊥ : RelWeakeningRel X E hE_eq hE_le)
    simp
  bot_mul R := by
    ext ⟨x, z⟩
    change (x, z) ∈ (⊥ : RelWeakeningRel X E hE_eq hE_le) * R ↔
      (x, z) ∈ (⊥ : RelWeakeningRel X E hE_eq hE_le)
    simp
  mul_one R := by
    ext ⟨x, z⟩
    change (x, z) ∈ R * (1 : RelWeakeningRel X E hE_eq hE_le) ↔ (x, z) ∈ R
    simp only [mem_mul, mem_one]
    exact ⟨fun ⟨y, hxy, hyz⟩ ↦ R.weakening le_rfl hxy hyz, fun hxz ↦ ⟨z, hxz, le_rfl⟩⟩
  one_mul R := by
    ext ⟨x, z⟩
    change (x, z) ∈ (1 : RelWeakeningRel X E hE_eq hE_le) * R ↔ (x, z) ∈ R
    simp only [mem_mul, mem_one]
    exact ⟨fun ⟨y, hxy, hyz⟩ ↦ R.weakening hxy hyz le_rfl, fun hxz ↦ ⟨x, le_rfl, hxz⟩⟩
  tilde_tilde R := by
    ext ⟨x, y⟩
    change (x, y) ∈ ~(~R) ↔ (x, y) ∈ R
    simp only [mem_tilde, not_and, not_not]
    exact ⟨fun ⟨hE, h⟩ ↦ h (hE_eq.symm hE), fun h ↦ ⟨R.subset_eqv h, fun _ ↦ h⟩⟩
  tilde_inf R S := by
    ext ⟨x, y⟩
    change (x, y) ∈ ~(R ⊓ S) ↔ (x, y) ∈ ~R ⊔ ~S
    simp only [mem_tilde, mem_inf, mem_sup, not_and_or]
    tauto

end RelWeakeningRel

/-- $\mathcal{A}$ embeds into a relativized weakening relation algebra
`RelWeakeningRel X E hE_eq hE_le` over some poset $(X, \le)$ and equivalence relation
$E \supseteq {\le}$ (`main.tex:120`, `main.tex:184`). -/
def ExistsRelWeakeningRep (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  ∃ (X : Type u) (_ : PartialOrder X) (E : Set (X × X))
    (hE_eq : Equivalence (fun x y ↦ (x, y) ∈ E)) (hE_le : posetLeRel X ⊆ E)
    (h : Hom A (RelWeakeningRel X E hE_eq hE_le)), Function.Injective h

/-- Definitional unfolding of `ExistsRelWeakeningRep`. -/
theorem existsRelWeakeningRep_def (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    ExistsRelWeakeningRep A =
      ∃ (X : Type u) (_ : PartialOrder X) (E : Set (X × X))
        (hE_eq : Equivalence (fun x y ↦ (x, y) ∈ E)) (hE_le : posetLeRel X ⊆ E)
        (h : Hom A (RelWeakeningRel X E hE_eq hE_le)), Function.Injective h := by
  unfold ExistsRelWeakeningRep
  rfl

/-- Characterization of `ExistsRelWeakeningRep`. -/
theorem existsRelWeakeningRep_iff (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    ExistsRelWeakeningRep A ↔
      ∃ (X : Type u) (_ : PartialOrder X) (E : Set (X × X))
        (hE_eq : Equivalence (fun x y ↦ (x, y) ∈ E)) (hE_le : posetLeRel X ⊆ E)
        (h : Hom A (RelWeakeningRel X E hE_eq hE_le)), Function.Injective h :=
  Iff.rfl

section RelWeakeningTheorems

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

/-- Every single-poset representation in the sense of `IsRepresentable` gives a relativized
weakening representation with $E = X^2$ (`Set.univ`). -/
theorem IsRepresentable.toExistsRelWeakeningRep (hRep : IsRepresentable A) :
    ExistsRelWeakeningRep A := by
  rw [existsRelWeakeningRep_iff]
  obtain ⟨X, instPO, h, hh⟩ := hRep
  have hE_eq : Equivalence (fun x y : X ↦ (x, y) ∈ (Set.univ : Set (X × X))) :=
    ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩
  have hE_le : posetLeRel X ⊆ (Set.univ : Set (X × X)) := Set.subset_univ _
  let H : Hom A (RelWeakeningRel X Set.univ hE_eq hE_le) :=
    { toFun := fun a ↦ ⟨(h a : Set (X × X)), (h a).isWeakening, Set.subset_univ _⟩
      map_inf' := fun a b ↦ by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_inf]
        change p ∈ h (a ⊓ b) ↔ p ∈ h a ∧ p ∈ h b
        rw [h.map_inf, WeakeningRel.mem_inf]
      map_sup' := fun a b ↦ by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_sup]
        change p ∈ h (a ⊔ b) ↔ p ∈ h a ∨ p ∈ h b
        rw [h.map_sup, WeakeningRel.mem_sup]
      map_bot' := by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_bot]
        change p ∈ h ⊥ ↔ False
        rw [h.map_bot, WeakeningRel.mem_bot]
      map_top' := by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_top]
        change p ∈ h ⊤ ↔ p ∈ (Set.univ : Set (X × X))
        rw [h.map_top, WeakeningRel.mem_top]
        simp
      map_mul' := fun a b ↦ by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_mul]
        change p ∈ h (a * b) ↔ ∃ y : X, (p.1, y) ∈ h a ∧ (y, p.2) ∈ h b
        rw [h.map_mul, WeakeningRel.mem_mul]
      map_one' := by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_one]
        change p ∈ h 1 ↔ p.1 ≤ p.2
        rw [h.map_one, WeakeningRel.mem_one]
      map_tilde' := fun a ↦ by
        ext p
        simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_tilde]
        change p ∈ h (~a) ↔ p ∈ (Set.univ : Set (X × X)) ∧ (p.2, p.1) ∉ h a
        rw [h.map_tilde, WeakeningRel.mem_tilde]
        simp }
  refine ⟨X, instPO, Set.univ, hE_eq, hE_le, H, fun a b hab ↦ hh.injective ?_⟩
  ext p
  have hmem : p ∈ H a ↔ p ∈ H b := by rw [hab]
  exact hmem

/-- Equivalence between subdirect weakening representations (`IsSubdirectWeakeningRep`) and
relativized weakening representations (`ExistsRelWeakeningRep`, `main.tex:120, 184`). -/
theorem isSubdirectWeakeningRep_iff_existsRelWeakeningRep :
    IsSubdirectWeakeningRep A ↔ ExistsRelWeakeningRep A := by
  rw [isSubdirectWeakeningRep_iff, existsRelWeakeningRep_iff]
  constructor
  · rintro ⟨I, X, instPO, h, hinj⟩
    let Y := Σ i : I, X i
    let instPOY : PartialOrder Y :=
      { le := fun p q ↦ ∃ hi : p.1 = q.1, (instPO p.1).le p.2 (hi ▸ q.2)
        lt := fun p q ↦ ∃ hi : p.1 = q.1, (instPO p.1).lt p.2 (hi ▸ q.2)
        le_refl := fun p ↦ ⟨rfl, (instPO p.1).le_refl p.2⟩
        le_trans := by
          rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨hij, hxy⟩ ⟨hjk, hyz⟩
          dsimp only at hij hjk hxy hyz
          subst hij hjk
          exact ⟨rfl, (instPO i).le_trans x y z hxy hyz⟩
        lt_iff_le_not_ge := by
          rintro ⟨i, x⟩ ⟨j, y⟩
          by_cases hij : i = j
          · subst hij
            simp [(instPO i).lt_iff_le_not_ge]
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        le_antisymm := by
          rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hij, hxy⟩ ⟨_, hyx⟩
          dsimp only at hij hxy hyx
          subst hij
          exact congrArg (Sigma.mk i) ((instPO i).le_antisymm x y hxy hyx) }
    let E : Set (Y × Y) := {q : Y × Y | q.1.1 = q.2.1}
    have hE_eq : Equivalence (fun x y : Y ↦ (x, y) ∈ E) :=
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
    have hE_le : posetLeRel Y ⊆ E := fun p hp ↦ by
      rw [mem_posetLeRel] at hp
      exact hp.1
    let H : @Hom A (RelWeakeningRel Y E hE_eq hE_le) _
        (@RelWeakeningRel.instCyclicInvolutiveUnitalDLatticeMagma Y instPOY E hE_eq hE_le) :=
      { toFun := fun a ↦
          { carrier := {q : Y × Y | ∃ hi : q.1.1 = q.2.1, (q.1.2, hi ▸ q.2.2) ∈ h q.1.1 a}
            isWeakening := by
              rw [isWeakeningRelation_def]
              rintro ⟨i', x'⟩ ⟨i, x⟩ ⟨j, y⟩ ⟨j', y'⟩ ⟨hi, hx⟩ ⟨hij, hxy⟩ ⟨hj, hy⟩
              dsimp only at hi hij hj hx hxy hy
              subst hi hij hj
              exact ⟨rfl, (h i' a).weakening hx hxy hy⟩
            subset_eqv := fun _ ⟨hi, _⟩ ↦ hi }
        map_inf' := fun a b ↦ by
          ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_inf]
          change (∃ hi : i = j, (x, hi ▸ y) ∈ h i (a ⊓ b)) ↔
            (∃ hi : i = j, (x, hi ▸ y) ∈ h i a) ∧ (∃ hi : i = j, (x, hi ▸ y) ∈ h i b)
          by_cases hij : i = j
          · subst hij
            simp [(h i).map_inf, WeakeningRel.mem_inf]
          · simp [hij]
        map_sup' := fun a b ↦ by
          ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_sup]
          change (∃ hi : i = j, (x, hi ▸ y) ∈ h i (a ⊔ b)) ↔
            (∃ hi : i = j, (x, hi ▸ y) ∈ h i a) ∨ (∃ hi : i = j, (x, hi ▸ y) ∈ h i b)
          by_cases hij : i = j
          · subst hij
            simp [(h i).map_sup, WeakeningRel.mem_sup]
          · simp [hij]
        map_bot' := by
          ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_bot]
          change (∃ hi : i = j, (x, hi ▸ y) ∈ h i ⊥) ↔ False
          simp [(h i).map_bot]
        map_top' := by
          ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_top]
          change (∃ hi : i = j, (x, hi ▸ y) ∈ h i ⊤) ↔ i = j
          by_cases hij : i = j
          · subst hij
            simp [(h i).map_top]
          · simp [hij]
        map_mul' := fun a b ↦ by
          ext ⟨⟨i, x⟩, ⟨k, z⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_mul]
          change (∃ hi : i = k, (x, hi ▸ z) ∈ h i (a * b)) ↔
            ∃ q : Y, (∃ hi : i = q.1, (x, hi ▸ q.2) ∈ h i a) ∧
              (∃ hj : q.1 = k, (q.2, hj ▸ z) ∈ h q.1 b)
          constructor
          · rintro ⟨hik, hxz⟩
            subst hik
            rw [(h i).map_mul, WeakeningRel.mem_mul] at hxz
            obtain ⟨y, hxy, hyz⟩ := hxz
            exact ⟨⟨i, y⟩, ⟨rfl, hxy⟩, ⟨rfl, hyz⟩⟩
          · rintro ⟨⟨j, y⟩, ⟨hij, hxy⟩, ⟨hjk, hyz⟩⟩
            dsimp only at hij hjk hxy hyz
            subst hij hjk
            refine ⟨rfl, ?_⟩
            rw [(h i).map_mul, WeakeningRel.mem_mul]
            exact ⟨y, hxy, hyz⟩
        map_one' := by
          ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_one]
          change (∃ hi : i = j, (x, hi ▸ y) ∈ h i 1) ↔
            ∃ hi : i = j, (instPO i).le x (hi ▸ y)
          by_cases hij : i = j
          · subst hij
            simp [(h i).map_one, WeakeningRel.mem_one]
          · simp [hij]
        map_tilde' := fun a ↦ by
          ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
          simp only [RelWeakeningRel.mem_carrier, RelWeakeningRel.mem_tilde]
          change (∃ hi : i = j, (x, hi ▸ y) ∈ h i (~a)) ↔
            i = j ∧ ¬∃ hi : j = i, (y, hi ▸ x) ∈ h j a
          by_cases hij : i = j
          · subst hij
            simp [(h i).map_tilde, WeakeningRel.mem_tilde]
          · simp [hij] }
    refine ⟨Y, instPOY, E, hE_eq, hE_le, H, fun a b hab ↦ hinj a b fun i ↦ ?_⟩
    ext ⟨x, y⟩
    have hmem : (⟨i, x⟩, ⟨i, y⟩) ∈ H a ↔ (⟨i, x⟩, ⟨i, y⟩) ∈ H b := by rw [hab]
    change (∃ hi : i = i, (x, hi ▸ y) ∈ h i a) ↔ (∃ hi : i = i, (x, hi ▸ y) ∈ h i b) at hmem
    simp only [exists_true_left] at hmem
    exact hmem
  · rintro ⟨X, instPO, E, hE_eq, hE_le, h, hinj⟩
    let st : Setoid X := ⟨fun x y ↦ (x, y) ∈ E, hE_eq⟩
    let I := Quotient st
    let Xi : I → Type u := fun q ↦ {x : X // Quotient.mk st x = q}
    let instPOi : ∀ q : I, PartialOrder (Xi q) := fun _ ↦ inferInstance
    let hi : ∀ q : I, Hom A (WeakeningRel (Xi q)) := fun q ↦
      { toFun := fun a ↦
          { carrier := {p : Xi q × Xi q | (p.1.1, p.2.1) ∈ h a}
            isWeakening := by
              rw [isWeakeningRelation_def]
              exact fun _ _ _ _ hx hxy hy ↦ (h a).weakening hx hxy hy }
        map_inf' := fun a b ↦ by
          ext ⟨x, y⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_inf]
          change (x.1, y.1) ∈ h (a ⊓ b) ↔ (x.1, y.1) ∈ h a ∧ (x.1, y.1) ∈ h b
          simp [h.map_inf]
        map_sup' := fun a b ↦ by
          ext ⟨x, y⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_sup]
          change (x.1, y.1) ∈ h (a ⊔ b) ↔ (x.1, y.1) ∈ h a ∨ (x.1, y.1) ∈ h b
          simp [h.map_sup]
        map_bot' := by
          ext ⟨x, y⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_bot]
          change (x.1, y.1) ∈ h ⊥ ↔ False
          simp [h.map_bot]
        map_top' := by
          ext ⟨x, y⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_top]
          change (x.1, y.1) ∈ h ⊤ ↔ True
          rw [h.map_top, RelWeakeningRel.mem_top]
          exact iff_true_intro (Quotient.exact (x.2.trans y.2.symm))
        map_mul' := fun a b ↦ by
          ext ⟨x, z⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_mul]
          change (x.1, z.1) ∈ h (a * b) ↔
            ∃ y : Xi q, (x.1, y.1) ∈ h a ∧ (y.1, z.1) ∈ h b
          rw [h.map_mul, RelWeakeningRel.mem_mul]
          refine ⟨fun ⟨y, hxy, hyz⟩ ↦ ⟨⟨y, ?_⟩, hxy, hyz⟩, fun ⟨y, hxy, hyz⟩ ↦ ⟨y.1, hxy, hyz⟩⟩
          exact (Quotient.sound ((h a).subset_eqv hxy)).symm.trans x.2
        map_one' := by
          ext ⟨x, y⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_one]
          change (x.1, y.1) ∈ h 1 ↔ x.1 ≤ y.1
          rw [h.map_one, RelWeakeningRel.mem_one]
        map_tilde' := fun a ↦ by
          ext ⟨x, y⟩
          simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_tilde]
          change (x.1, y.1) ∈ h (~a) ↔ (y.1, x.1) ∉ h a
          rw [h.map_tilde, RelWeakeningRel.mem_tilde]
          exact and_iff_right (Quotient.exact (x.2.trans y.2.symm)) }
    refine ⟨I, Xi, instPOi, hi, fun a b hab ↦ hinj ?_⟩
    ext ⟨x, y⟩
    by_cases hxy : (x, y) ∈ E
    · let q := Quotient.mk st x
      have hyq : Quotient.mk st y = q := (Quotient.sound hxy).symm
      have hmem : (⟨x, rfl⟩, ⟨y, hyq⟩) ∈ hi q a ↔ (⟨x, rfl⟩, ⟨y, hyq⟩) ∈ hi q b := by
        rw [hab q]
      exact hmem
    · exact iff_of_false (fun ha ↦ hxy ((h a).subset_eqv ha))
        (fun hb ↦ hxy ((h b).subset_eqv hb))

/-- Equivalence between relativized weakening representability (`ExistsRelWeakeningRep`) and
existence of a winning strategy for $\exists$ in $\Gamma_\omega(\mathcal{A})$ (`prop:repgame`,
`main.tex:120, 163-165, 184`). -/
theorem existsRelWeakeningRep_iff_existsWinsRepGame_omega :
    ExistsRelWeakeningRep A ↔ ExistsWinsRepGame A ⊤ :=
  isSubdirectWeakeningRep_iff_existsRelWeakeningRep.symm.trans
    isSubdirectWeakeningRep_iff_existsWinsRepGame_omega

/-- Compactness reduction: if $\exists$ has a winning strategy in $\Gamma_n(\mathcal{A})$ for every
$n < \omega$, then $\exists$ has a winning strategy in $\Gamma_\omega(\mathcal{A})$. -/
theorem existsWinsRepGame_omega_of_forall_nat
    (hAll : ∀ n : ℕ, ExistsWinsRepGame A n) : ExistsWinsRepGame A ⊤ := by
  rw [← isSubdirectWeakeningRep_iff_existsWinsRepGame_omega]
  refine isSubdirectWeakeningRep_of_forall_finset_closure fun s ↦ ?_
  let S := @Substructure.closure wkRALang A (instWkRALangStructure A) (s : Set A)
  have : Countable S := (s.countable_toSet).substructure_closure (L := wkRALang)
  exact existsWinsRepGame_forall_nat_imp_isSubdirectWeakeningRep_countable fun n ↦
    (hAll n).of_injectiveHom_nat (substructureSubtypeHom S) Subtype.val_injective

end RelWeakeningTheorems

end Papers.arxiv_2301_02213
