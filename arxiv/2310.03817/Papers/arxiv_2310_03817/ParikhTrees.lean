module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2310_03817.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Parse-Tree Decomposition for Parikh's Theorem

This module proves the context-free direction of Parikh's Theorem
(`contextFree_implies_semilinear`): the Parikh image of every context-free language over any
alphabet `α` is a semilinear set in `α → ℕ`. All declarations live inside
`namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open scoped Pointwise

universe u

/-! ### 1. Parse Trees and Single-Hole Contexts -/

/-- Parse tree of a context-free grammar `g` rooted at symbol `s : Symbol α g.NT`. -/
private inductive PTree {α : Type u} (g : ContextFreeGrammar α) : Symbol α g.NT → Type u
  | leaf (a : α) : PTree g (.terminal a)
  | node (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
      (ch : (i : Fin r.output.length) → PTree g r.output[i]) : PTree g (.nonterminal r.input)

/-- Parse context of `g` rooted at nonterminal `A` with a single nonterminal hole `B`. -/
private inductive PCtx {α : Type u} (g : ContextFreeGrammar α) (B : g.NT) : g.NT → Type u
  | hole : PCtx g B B
  | step (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
      (hidx : Fin r.output.length) (hB' : g.NT) (heq : r.output[hidx] = .nonterminal hB')
      (sub : PCtx g B hB')
      (other : (i : Fin r.output.length) → i ≠ hidx → PTree g r.output[i]) : PCtx g B r.input

/-- Terminal yield of a parse tree. -/
private def PTree.yield {α : Type u} {g : ContextFreeGrammar α} :
    {s : Symbol α g.NT} → PTree g s → List α
  | _, .leaf a => [a]
  | _, .node _ _ ch => (List.ofFn fun i ↦ (ch i).yield).flatten

/-- Parikh vector of a parse tree. -/
private noncomputable def PTree.pv {α : Type u} {g : ContextFreeGrammar α} {s : Symbol α g.NT}
    (τ : PTree g s) : α → ℕ :=
  parikhVec τ.yield

/-- Size (number of rule-application nodes) of a parse tree. -/
private def PTree.size {α : Type u} {g : ContextFreeGrammar α} :
    {s : Symbol α g.NT} → PTree g s → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ ch => 1 + ∑ i, (ch i).size

/-- Height (longest root-to-leaf rule-node count) of a parse tree. -/
private def PTree.height {α : Type u} {g : ContextFreeGrammar α} :
    {s : Symbol α g.NT} → PTree g s → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ ch => 1 + Finset.univ.sup fun i ↦ (ch i).height

/-- Set of nonterminals appearing in a parse tree. -/
private noncomputable def PTree.nts {α : Type u} {g : ContextFreeGrammar α} :
    {s : Symbol α g.NT} → PTree g s → Finset g.NT
  | _, .leaf _ => ∅
  | _, .node r _ ch =>
    let _ := Classical.decEq g.NT
    insert r.input (Finset.univ.biUnion fun i ↦ (ch i).nts)

private theorem PTree.size_pos {α : Type u} {g : ContextFreeGrammar α} {A : g.NT}
    (τ : PTree g (.nonterminal A)) : 0 < τ.size := by
  cases τ; simp [PTree.size]

private theorem PTree.height_pos {α : Type u} {g : ContextFreeGrammar α} {A : g.NT}
    (τ : PTree g (.nonterminal A)) : 0 < τ.height := by
  cases τ; simp [PTree.height]

private theorem PTree.root_mem_nts {α : Type u} {g : ContextFreeGrammar α} {A : g.NT}
    (τ : PTree g (.nonterminal A)) : A ∈ τ.nts := by
  cases τ
  classical
  simp [PTree.nts]

private theorem PTree.pv_node {α : Type u} {g : ContextFreeGrammar α}
    (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
    (ch : (i : Fin r.output.length) → PTree g r.output[i]) :
    (PTree.node r hr ch).pv = ∑ i : Fin r.output.length, (ch i).pv := by
  have hflat : ∀ l : List (List α), parikhVec l.flatten = (l.map parikhVec).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatten_cons, parikhVec_append, ih]
  rw [PTree.pv, PTree.yield, hflat, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Plug a parse tree `τ : PTree g (.nonterminal B)` into the hole of `c : PCtx g B A`. -/
private def PCtx.plug {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    {A : g.NT} → PCtx g B A → PTree g (.nonterminal B) → PTree g (.nonterminal A)
  | _, .hole, τ => τ
  | _, .step r hr hidx _ heq sub other, τ =>
    .node r hr fun i ↦
      if hi : i = hidx then
        cast (by rw [hi, heq]) (sub.plug τ)
      else
        other i hi

/-- Size (number of rule-application nodes) of a context. -/
private def PCtx.size {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    {A : g.NT} → PCtx g B A → ℕ
  | _, .hole => 0
  | _, .step r _ hidx _ _ sub other =>
    1 + sub.size + ∑ i : Fin r.output.length, if hi : i = hidx then 0 else (other i hi).size

/-- Spine length (number of steps from root to hole) of a context. -/
private def PCtx.spineLen {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    {A : g.NT} → PCtx g B A → ℕ
  | _, .hole => 0
  | _, .step _ _ _ _ _ sub _ => 1 + sub.spineLen

/-- Height of a context (counting the hole as height `1`). -/
private def PCtx.height {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    {A : g.NT} → PCtx g B A → ℕ
  | _, .hole => 1
  | _, .step r _ hidx _ _ sub other =>
    1 + max sub.height (Finset.univ.sup fun i : Fin r.output.length ↦
      if hi : i = hidx then 0 else (other i hi).height)

/-- Parikh vector of terminals contributed by a context. -/
private noncomputable def PCtx.pv {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    {A : g.NT} → PCtx g B A → (α → ℕ)
  | _, .hole => 0
  | _, .step r _ hidx _ _ sub other =>
    sub.pv + ∑ i : Fin r.output.length, if hi : i = hidx then 0 else (other i hi).pv

/-- Set of nonterminals appearing in a context (excluding the hole itself unless repeated). -/
private noncomputable def PCtx.nts {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    {A : g.NT} → PCtx g B A → Finset g.NT
  | _, .hole => ∅
  | _, .step r _ hidx _ _ sub other =>
    let _ := Classical.decEq g.NT
    insert r.input (sub.nts ∪ Finset.univ.biUnion fun i : Fin r.output.length ↦
      if hi : i = hidx then ∅ else (other i hi).nts)

/-- Vertical composition of two contexts: plugs `c₂` into the hole of `c₁`. -/
private def PCtx.comp {α : Type u} {g : ContextFreeGrammar α} {C B : g.NT} :
    {A : g.NT} → PCtx g B A → PCtx g C B → PCtx g C A
  | _, .hole, c₂ => c₂
  | _, .step r hr hidx hB' heq sub other, c₂ =>
    .step r hr hidx hB' heq (sub.comp c₂) other

private theorem PCtx.comp_assoc {α : Type u} {g : ContextFreeGrammar α} {D₁ D₂ D₃ D₄ : g.NT}
    (a : PCtx g D₂ D₁) (b : PCtx g D₃ D₂) (c : PCtx g D₄ D₃) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  induction a with
  | hole => rfl
  | step _ _ _ _ _ _ _ ih => simp [PCtx.comp, ih]

private theorem PCtx.plug_comp {α : Type u} {g : ContextFreeGrammar α} {C B A : g.NT}
    (c₁ : PCtx g B A) (c₂ : PCtx g C B) (τ : PTree g (.nonterminal C)) :
    (c₁.comp c₂).plug τ = c₁.plug (c₂.plug τ) := by
  induction c₁ with
  | hole => rfl
  | step r hr hidx hB' heq sub other ih =>
    simp only [PCtx.comp, PCtx.plug]
    congr 1
    funext i
    split_ifs with hi
    · subst hi; simp only [ih]
    · rfl

private theorem PTree.size_cast {α : Type u} {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (h : s₁ = s₂) (τ : PTree g s₁) : (cast (congrArg (PTree g) h) τ).size = τ.size := by
  subst h; rfl

private theorem PTree.pv_cast {α : Type u} {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (h : s₁ = s₂) (τ : PTree g s₁) : (cast (congrArg (PTree g) h) τ).pv = τ.pv := by
  subst h; rfl

private theorem PTree.nts_cast {α : Type u} {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (h : s₁ = s₂) (τ : PTree g s₁) : (cast (congrArg (PTree g) h) τ).nts = τ.nts := by
  subst h; rfl

private theorem PTree.height_cast {α : Type u} {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (h : s₁ = s₂) (τ : PTree g s₁) : (cast (congrArg (PTree g) h) τ).height = τ.height := by
  subst h; rfl

private def PCtx.castHole {α : Type u} {g : ContextFreeGrammar α} {B₁ B₂ A : g.NT}
    (h : B₁ = B₂) (c : PCtx g B₁ A) : PCtx g B₂ A := h ▸ c

private def PCtx.castRoot {α : Type u} {g : ContextFreeGrammar α} {B A₁ A₂ : g.NT}
    (h : A₁ = A₂) (c : PCtx g B A₁) : PCtx g B A₂ := h ▸ c

private def PTree.castNT {α : Type u} {g : ContextFreeGrammar α} {A₁ A₂ : g.NT}
    (h : A₁ = A₂) (τ : PTree g (.nonterminal A₁)) : PTree g (.nonterminal A₂) := h ▸ τ

private theorem PCtx.plug_castHole {α : Type u} {g : ContextFreeGrammar α} {B₁ B₂ A : g.NT}
    (h : B₁ = B₂) (c : PCtx g B₁ A) (τ : PTree g (.nonterminal B₁)) :
    (c.castHole h).plug (τ.castNT h) = c.plug τ := by subst h; rfl

private theorem PCtx.plug_castHole_castRoot {α : Type u} {g : ContextFreeGrammar α}
    {B₁ B₂ A₁ A₂ : g.NT} (hB : B₁ = B₂) (hA : A₁ = A₂) (c : PCtx g B₁ A₁)
    (τ : PTree g (.nonterminal B₁)) :
    ((c.castHole hB).castRoot hA).plug (τ.castNT hB) = (c.plug τ).castNT hA := by
  subst hB; subst hA; rfl

private theorem PCtx.castHole_comp_castRoot {α : Type u} {g : ContextFreeGrammar α}
    {C B₁ B₂ A : g.NT} (h : B₁ = B₂) (c₁ : PCtx g B₁ A) (c₂ : PCtx g C B₁) :
    (c₁.castHole h).comp (c₂.castRoot h) = c₁.comp c₂ := by subst h; rfl

private theorem PCtx.comp_castHole_castRoot {α : Type u} {g : ContextFreeGrammar α}
    {C₁ C₂ B₁ B₂ A : g.NT} (hB : B₁ = B₂) (hC : C₁ = C₂)
    (c₁ : PCtx g B₁ A) (c₂ : PCtx g C₁ B₁) :
    (c₁.castHole hB).comp ((c₂.castHole hC).castRoot hB) = (c₁.comp c₂).castHole hC := by
  subst hB; subst hC; rfl

private theorem PCtx.castHole_castRoot_comp_castRoot {α : Type u} {g : ContextFreeGrammar α}
    {C B₁ B₂ A₁ A₂ : g.NT} (hB : B₁ = B₂) (hA : A₁ = A₂)
    (c₁ : PCtx g B₁ A₁) (c₂ : PCtx g C B₁) :
    ((c₁.castHole hB).castRoot hA).comp (c₂.castRoot hB) = (c₁.comp c₂).castRoot hA := by
  subst hB; subst hA; rfl

private theorem PCtx.size_castHole {α : Type u} {g : ContextFreeGrammar α} {B₁ B₂ A : g.NT}
    (h : B₁ = B₂) (c : PCtx g B₁ A) : (c.castHole h).size = c.size := by subst h; rfl

private theorem PCtx.size_castRoot {α : Type u} {g : ContextFreeGrammar α} {B A₁ A₂ : g.NT}
    (h : A₁ = A₂) (c : PCtx g B A₁) : (c.castRoot h).size = c.size := by subst h; rfl

private theorem PTree.nts_castNT {α : Type u} {g : ContextFreeGrammar α} {A₁ A₂ : g.NT}
    (h : A₁ = A₂) (τ : PTree g (.nonterminal A₁)) : (τ.castNT h).nts = τ.nts := by subst h; rfl

private theorem PTree.castNT_rfl {α : Type u} {g : ContextFreeGrammar α} {A : g.NT}
    (τ : PTree g (.nonterminal A)) : τ.castNT rfl = τ := rfl

private theorem PCtx.size_plug {α : Type u} {g : ContextFreeGrammar α} {B A : g.NT}
    (c : PCtx g B A) (τ : PTree g (.nonterminal B)) :
    (c.plug τ).size = c.size + τ.size := by
  induction c with
  | hole => simp [PCtx.plug, PCtx.size]
  | step r hr hidx hB' heq sub other ih =>
    simp only [PCtx.plug, PCtx.size, PTree.size]
    have hsplit : (∑ i : Fin r.output.length,
        (if hi : i = hidx then cast (by rw [hi, heq]) (sub.plug τ) else other i hi).size) =
        (sub.plug τ).size +
          ∑ i : Fin r.output.length, if hi : i = hidx then 0 else (other i hi).size := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hidx)]
      have hhead : (if hi : hidx = hidx then cast (by rw [hi, heq]) (sub.plug τ)
          else other hidx hi).size = (sub.plug τ).size := by
        simp only [↓reduceDIte]
        exact PTree.size_cast heq.symm (sub.plug τ)
      rw [hhead]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hidx)]
      simp only [↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ hidx := (Finset.mem_erase.mp hi).1
      simp only [hne, ↓reduceDIte]
    rw [hsplit, ih]
    omega

private theorem PCtx.pv_plug {α : Type u} {g : ContextFreeGrammar α} {B A : g.NT}
    (c : PCtx g B A) (τ : PTree g (.nonterminal B)) :
    (c.plug τ).pv = c.pv + τ.pv := by
  induction c with
  | hole => simp [PCtx.plug, PCtx.pv]
  | step r hr hidx hB' heq sub other ih =>
    simp only [PCtx.plug, PCtx.pv]
    rw [PTree.pv_node]
    have hsplit : (∑ i : Fin r.output.length,
        (if hi : i = hidx then cast (by rw [hi, heq]) (sub.plug τ) else other i hi).pv) =
        (sub.plug τ).pv +
          ∑ i : Fin r.output.length, if hi : i = hidx then 0 else (other i hi).pv := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hidx)]
      have hhead : (if hi : hidx = hidx then cast (by rw [hi, heq]) (sub.plug τ)
          else other hidx hi).pv = (sub.plug τ).pv := by
        simp only [↓reduceDIte]
        exact PTree.pv_cast heq.symm (sub.plug τ)
      rw [hhead]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hidx)]
      simp only [↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ hidx := (Finset.mem_erase.mp hi).1
      simp only [hne, ↓reduceDIte]
    rw [hsplit, ih]
    abel

private theorem PCtx.nts_plug {α : Type u} {g : ContextFreeGrammar α} [DecidableEq g.NT]
    {B A : g.NT} (c : PCtx g B A) (τ : PTree g (.nonterminal B)) :
    (c.plug τ).nts = c.nts ∪ τ.nts := by
  induction c with
  | hole => simp [PCtx.plug, PCtx.nts]
  | step r hr hidx hB' heq sub other ih =>
    ext X
    simp only [PCtx.plug, PCtx.nts, PTree.nts, Finset.mem_insert, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    have hih : X ∈ (sub.plug τ).nts ↔ X ∈ sub.nts ∨ X ∈ τ.nts := by
      rw [ih, Finset.mem_union]
    constructor
    · rintro (rfl | ⟨i, hi⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases he : i = hidx
        · subst he
          simp only [↓reduceDIte] at hi
          rw [PTree.nts_cast heq.symm, hih] at hi
          rcases hi with hsub | hτ
          · exact Or.inl (Or.inr (Or.inl hsub))
          · exact Or.inr hτ
        · exact Or.inl (Or.inr (Or.inr ⟨i, by simpa [he] using hi⟩))
    · rintro ((rfl | hsub | ⟨i, hi⟩) | hτ)
      · exact Or.inl rfl
      · refine Or.inr ⟨hidx, ?_⟩
        simp only [↓reduceDIte]
        rw [PTree.nts_cast heq.symm, hih]
        exact Or.inl hsub
      · by_cases he : i = hidx
        · simp [he] at hi
        · exact Or.inr ⟨i, by simpa [he] using hi⟩
      · refine Or.inr ⟨hidx, ?_⟩
        simp only [↓reduceDIte]
        rw [PTree.nts_cast heq.symm, hih]
        exact Or.inr hτ

private theorem PCtx.size_comp {α : Type u} {g : ContextFreeGrammar α} {C B A : g.NT}
    (c₁ : PCtx g B A) (c₂ : PCtx g C B) : (c₁.comp c₂).size = c₁.size + c₂.size := by
  induction c₁ with
  | hole => simp [PCtx.comp, PCtx.size]
  | step _ _ _ _ _ _ _ ih => simp only [PCtx.comp, PCtx.size, ih]; omega

private theorem PCtx.pv_comp {α : Type u} {g : ContextFreeGrammar α} {C B A : g.NT}
    (c₁ : PCtx g B A) (c₂ : PCtx g C B) : (c₁.comp c₂).pv = c₁.pv + c₂.pv := by
  induction c₁ with
  | hole => simp [PCtx.comp, PCtx.pv]
  | step _ _ _ _ _ _ _ ih => simp only [PCtx.comp, PCtx.pv, ih]; abel

private theorem PCtx.nts_comp {α : Type u} {g : ContextFreeGrammar α} [DecidableEq g.NT]
    {C B A : g.NT} (c₁ : PCtx g B A) (c₂ : PCtx g C B) : (c₁.comp c₂).nts = c₁.nts ∪ c₂.nts := by
  induction c₁ with
  | hole => simp [PCtx.comp, PCtx.nts]
  | step _ _ _ _ _ _ _ ih =>
    simp only [PCtx.comp, PCtx.nts, ih]
    ext X
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto

/-! ### 2. Equivalence Between Derivations and Parse Trees -/

private theorem derives_iff_exists_ptree {α : Type u} (g : ContextFreeGrammar α) (A : g.NT)
    (w : List α) :
    g.Derives [.nonterminal A] (w.map Symbol.terminal) ↔
      ∃ τ : PTree g (.nonterminal A), τ.yield = w := by
  constructor
  · intro hder
    have hgen : ∀ {u : List (Symbol α g.NT)} {w : List α},
        g.Derives u (w.map Symbol.terminal) →
          ∃ (ts : (i : Fin u.length) → PTree g u[i]),
            w = (List.ofFn fun i ↦ (ts i).yield).flatten := by
      intro u w hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl =>
        refine ⟨fun i ↦ cast (congrArg (PTree g) (by simp))
            (PTree.leaf (g := g) (w[i.val]'(by simpa using i.isLt))), ?_⟩
        have h1 : (List.ofFn fun i : Fin (w.map Symbol.terminal).length ↦
            (cast (congrArg (PTree g) (by simp))
              (PTree.leaf (g := g) (w[i.val]'(by simpa using i.isLt))) :
              PTree g (w.map Symbol.terminal)[i]).yield) = w.map fun a ↦ [a] := by
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          rw [List.getElem_ofFn, List.getElem_map]
          have hcast : ∀ {s₁ s₂ : Symbol α g.NT} (h : s₁ = s₂) (t : PTree g s₁),
              (cast (congrArg (PTree g) h) t).yield = t.yield := by rintro _ _ rfl _; rfl
          exact hcast (by simp) _
        rw [h1]
        clear h1
        induction w with
        | nil => rfl
        | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
      | @head u₁ u₂ hprod _ ih =>
        obtain ⟨ts₂, hw₂⟩ := ih
        obtain ⟨r, hr, hrew⟩ := hprod
        obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
        have hget_r : ∀ j : Fin r.output.length,
            (p ++ r.output ++ q)[(⟨p.length + j.val,
              by simp only [List.length_append]; omega⟩ : Fin (p ++ r.output ++ q).length)] =
              r.output[j] := by
          intro j
          change (p ++ r.output ++ q)[p.length + j.val]'(by simp only [List.length_append]; omega) =
            r.output[j.val]
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        let ch : (j : Fin r.output.length) → PTree g r.output[j] := fun j ↦
          cast (congrArg (PTree g) (hget_r j))
            (ts₂ ⟨p.length + j.val, by simp only [List.length_append]; omega⟩)
        let τr : PTree g (.nonterminal r.input) := PTree.node r hr ch
        have hcast_yield : ∀ {s₁ s₂ : Symbol α g.NT} (h : s₁ = s₂) (t : PTree g s₁),
            (cast (congrArg (PTree g) h) t).yield = t.yield := by rintro _ _ rfl _; rfl
        have hτr_yield : τr.yield =
            (List.ofFn fun j : Fin r.output.length ↦
              (ts₂ ⟨p.length + j.val,
                by simp only [List.length_append]; omega⟩).yield).flatten := by
          simp only [τr, PTree.yield]
          congr 1
          refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
          rw [List.getElem_ofFn, List.getElem_ofFn]
          exact hcast_yield (hget_r ⟨j, by simpa using hj1⟩) _
        have hget_p : ∀ (i : Fin (p ++ [Symbol.nonterminal r.input] ++ q).length)
            (h1 : i.val < p.length),
            (p ++ r.output ++ q)[(⟨i.val,
              by simp only [List.length_append]; omega⟩ : Fin (p ++ r.output ++ q).length)] =
              (p ++ [Symbol.nonterminal r.input] ++ q)[i] := by
          intro i h1
          change (p ++ r.output ++ q)[i.val]'(by simp only [List.length_append]; omega) =
            (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left h1,
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left h1]
        have hget_mid : ∀ (i : Fin (p ++ [Symbol.nonterminal r.input] ++ q).length),
            i.val = p.length →
              Symbol.nonterminal r.input = (p ++ [Symbol.nonterminal r.input] ++ q)[i] := by
          intro i h2
          change Symbol.nonterminal r.input = (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]
          rw [List.getElem_append_left
              (by simp only [List.length_append, List.length_singleton]; omega),
            List.getElem_append_right (by omega)]
          simp [h2]
        have hget_q : ∀ (i : Fin (p ++ [Symbol.nonterminal r.input] ++ q).length)
            (h1 : ¬i.val < p.length) (h2 : i.val ≠ p.length),
            (p ++ r.output ++ q)[(⟨i.val - 1 + r.output.length,
              by
                have hi := i.isLt
                simp only [List.length_append, List.length_singleton] at hi ⊢
                omega⟩ : Fin (p ++ r.output ++ q).length)] =
              (p ++ [Symbol.nonterminal r.input] ++ q)[i] := by
          intro i h1 h2
          have hi := i.isLt
          simp only [List.length_append, List.length_singleton] at hi
          change (p ++ r.output ++ q)[i.val - 1 + r.output.length]'(by
              simp only [List.length_append]; omega) =
            (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]
          rw [List.getElem_append_right (by simp only [List.length_append]; omega),
            List.getElem_append_right
              (by simp only [List.length_append, List.length_singleton]; omega)]
          congr 1
          simp only [List.length_append, List.length_singleton]
          omega
        let ts₁ : (i : Fin (p ++ [Symbol.nonterminal r.input] ++ q).length) →
            PTree g (p ++ [Symbol.nonterminal r.input] ++ q)[i] := fun i ↦
          if h1 : i.val < p.length then
            cast (congrArg (PTree g) (hget_p i h1))
              (ts₂ ⟨i.val, by simp only [List.length_append]; omega⟩)
          else if h2 : i.val = p.length then
            cast (congrArg (PTree g) (hget_mid i h2)) τr
          else
            cast (congrArg (PTree g) (hget_q i h1 h2))
              (ts₂ ⟨i.val - 1 + r.output.length, by
                have hi := i.isLt
                simp only [List.length_append, List.length_singleton] at hi ⊢
                omega⟩)
        refine ⟨ts₁, ?_⟩
        rw [hw₂]
        have hts₂_eq : ∀ {i₁ i₂ : Fin (p ++ r.output ++ q).length},
            i₁.val = i₂.val → (ts₂ i₁).yield = (ts₂ i₂).yield := by
          intro i₁ i₂ h; cases Fin.ext h; rfl
        have hsplit₂ : (List.ofFn fun i ↦ (ts₂ i).yield) =
            (List.ofFn fun j : Fin p.length ↦ (ts₂ ⟨j.val, by simp; omega⟩).yield) ++
            (List.ofFn fun j : Fin r.output.length ↦
              (ts₂ ⟨p.length + j.val, by simp; omega⟩).yield) ++
            (List.ofFn fun j : Fin q.length ↦
              (ts₂ ⟨p.length + r.output.length + j.val, by simp; omega⟩).yield) := by
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          rw [List.getElem_ofFn]
          by_cases hk1' : k < p.length
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_ofFn]
          · by_cases hk2' : k < p.length + r.output.length
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_ofFn]
              exact hts₂_eq (by simp; omega)
            · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
              exact hts₂_eq (by simp; omega)
        have hsplit₁ : (List.ofFn fun i ↦ (ts₁ i).yield) =
            (List.ofFn fun j : Fin p.length ↦ (ts₂ ⟨j.val, by simp; omega⟩).yield) ++
            [τr.yield] ++
            (List.ofFn fun j : Fin q.length ↦
              (ts₂ ⟨p.length + r.output.length + j.val, by simp; omega⟩).yield) := by
          refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
          rw [List.getElem_ofFn]
          dsimp only [ts₁]
          by_cases hk1' : k < p.length
          · simp only [hk1', ↓reduceDIte]
            rw [hcast_yield (hget_p ⟨k, by simp at hk1 ⊢; omega⟩ hk1'),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_ofFn]
          · by_cases hk2' : k = p.length
            · simp only [hk1', ↓reduceDIte]
              simp only [hk2', ↓reduceDIte]
              rw [hcast_yield (hget_mid ⟨k, by simp at hk1 ⊢; omega⟩ hk2'),
                List.getElem_append_left (by simp),
                List.getElem_append_right (by simp)]
              simp
            · simp only [hk1', hk2', ↓reduceDIte]
              rw [hcast_yield (hget_q ⟨k, by simp at hk1 ⊢; omega⟩ hk1' hk2'),
                List.getElem_append_right (by simp; omega), List.getElem_ofFn]
              exact hts₂_eq (by simp; omega)
        rw [hsplit₂, hsplit₁]
        simp [List.flatten_append, hτr_yield]
    obtain ⟨ts, hw⟩ := hgen hder
    refine ⟨ts ⟨0, by simp⟩, ?_⟩
    rw [hw]
    simp
  · rintro ⟨τ, rfl⟩
    have hder_all : ∀ {s : Symbol α g.NT} (t : PTree g s),
        g.Derives [s] (t.yield.map Symbol.terminal) := by
      intro s t
      induction t with
      | leaf a => exact ContextFreeGrammar.Derives.refl _
      | node r hr ch ih =>
        have hstep : g.Produces [.nonterminal r.input] r.output :=
          ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
        have hlist : ∀ (n : ℕ) (hn : n ≤ r.output.length),
            g.Derives (r.output.take n)
              (((List.ofFn fun i : Fin n ↦ (ch ⟨i.val, by omega⟩).yield).flatten).map
                Symbol.terminal) := by
          intro n
          induction n with
          | zero =>
            intro _
            simp only [List.take_zero, List.ofFn_zero, List.flatten_nil, List.map_nil]
            exact ContextFreeGrammar.Derives.refl _
          | succ n ihn =>
            intro hn
            have htake : r.output.take (n + 1) = r.output.take n ++ [r.output[n]'(by omega)] :=
              List.take_succ_eq_append_getElem (by omega)
            have hofFn : (List.ofFn fun i : Fin (n + 1) ↦ (ch ⟨i.val, by omega⟩).yield).flatten =
                (List.ofFn fun i : Fin n ↦ (ch ⟨i.val, by omega⟩).yield).flatten ++
                  (ch ⟨n, by omega⟩).yield := by
              rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
                List.flatten_singleton]
              rfl
            rw [htake, hofFn, List.map_append]
            exact ((ihn (by omega)).append_right _).trans ((ih ⟨n, by omega⟩).append_left _)
        have hall := hlist r.output.length le_rfl
        rw [List.take_length] at hall
        exact hstep.trans_derives hall
    exact hder_all τ

/-! ### 3. Tree Pumping, Deepest Chains, and Spine Decomposition -/

/-- Insert a `B`-to-`B` context at any occurrence of `B` inside `τ : PTree g s`. -/
private theorem ptree_plug_at_mem {α : Type u} {g : ContextFreeGrammar α} [DecidableEq g.NT]
    {B : g.NT} :
    ∀ {s : Symbol α g.NT} (τ : PTree g s), B ∈ τ.nts → ∀ (c : PCtx g B B),
      ∃ τ' : PTree g s, τ'.pv = τ.pv + c.pv ∧ τ'.nts = τ.nts ∪ c.nts := by
  intro s τ
  induction τ with
  | leaf a => intro hB; simp [PTree.nts] at hB
  | node r hr ch ih =>
    intro hB c
    simp only [PTree.nts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hB
    rcases hB with rfl | ⟨i₀, hi₀⟩
    · refine ⟨c.plug (.node r hr ch), ?_, ?_⟩
      · rw [PCtx.pv_plug, add_comm]
      · rw [PCtx.nts_plug, Finset.union_comm]
    · obtain ⟨t₀', ht₀'_pv, ht₀'_nts⟩ := ih i₀ hi₀ c
      let ch' : (i : Fin r.output.length) → PTree g r.output[i] := fun i ↦
        if hi : i = i₀ then hi ▸ t₀' else ch i
      refine ⟨.node r hr ch', ?_, ?_⟩
      · rw [PTree.pv_node, PTree.pv_node]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have h1 : (ch' i₀).pv = (ch i₀).pv + c.pv := by simp [ch', ht₀'_pv]
        have hrest : (∑ i ∈ Finset.univ.erase i₀, (ch' i).pv) =
            ∑ i ∈ Finset.univ.erase i₀, (ch i).pv := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [ch', hne]
        rw [h1, hrest]
        abel
      · simp only [PTree.nts]
        ext X
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · rintro (rfl | ⟨i, hi⟩)
          · exact Or.inl (Or.inl rfl)
          · by_cases he : i = i₀
            · subst i
              simp only [ch', ↓reduceDIte, ht₀'_nts, Finset.mem_union] at hi
              rcases hi with h1 | h2
              · exact Or.inl (Or.inr ⟨i₀, h1⟩)
              · exact Or.inr h2
            · simp only [ch', he, ↓reduceDIte] at hi
              exact Or.inl (Or.inr ⟨i, hi⟩)
        · rintro ((rfl | ⟨i, hi⟩) | hc)
          · exact Or.inl rfl
          · by_cases he : i = i₀
            · subst i
              exact Or.inr ⟨i₀, by simp [ch', ht₀'_nts, hi]⟩
            · exact Or.inr ⟨i, by simp [ch', he, hi]⟩
          · exact Or.inr ⟨i₀, by simp [ch', ht₀'_nts, hc]⟩

/-- Deepest path decomposition of a parse tree of height `H`: yields a chain of `H` contexts and
subtrees along a root-to-leaf path. -/
private theorem ptree_exists_deepest_chain {α : Type u} {g : ContextFreeGrammar α} :
    ∀ {s : Symbol α g.NT} (τ : PTree g s) {A : g.NT} (hs : s = .nonterminal A),
      ∃ (ntsSeq : Fin τ.height → g.NT)
        (ctxSeq : (t : Fin τ.height) → PCtx g (ntsSeq t) A)
        (subSeq : (t : Fin τ.height) → PTree g (.nonterminal (ntsSeq t))),
        (∀ t, (ctxSeq t).plug (subSeq t) = cast (congrArg (PTree g) hs) τ) ∧
        (∀ t₁ t₂ : Fin τ.height, t₁ < t₂ →
          ∃ c : PCtx g (ntsSeq t₂) (ntsSeq t₁),
            0 < c.size ∧ c.plug (subSeq t₂) = subSeq t₁ ∧
            (ctxSeq t₁).comp c = ctxSeq t₂) := by
  intro s τ
  induction τ with
  | leaf a => intro A hs; cases hs
  | node r hr ch ih =>
    intro A hs
    cases hs
    set H := (PTree.node r hr ch).height
    by_cases hH1 : H = 1
    · refine ⟨fun _ ↦ r.input, fun _ ↦ .hole, fun _ ↦ .node r hr ch,
        fun _ ↦ rfl, fun t₁ t₂ hlt ↦ by have := t₁.isLt; have := t₂.isLt; omega⟩
    · have hHpos : 0 < Finset.univ.sup fun i : Fin r.output.length ↦ (ch i).height := by
        dsimp only [H, PTree.height] at hH1 ⊢; omega
      have hne : (Finset.univ : Finset (Fin r.output.length)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hHpos
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun i : Fin r.output.length ↦ (ch i).height)
      have hi₀_pos : 0 < (ch i₀).height := hi₀_max ▸ hHpos
      have hi₀_nt : ∃ C : g.NT, r.output[i₀] = .nonterminal C := by
        cases hsym : r.output[i₀] with
        | terminal a =>
          have ht : (cast (congrArg (PTree g) hsym) (ch i₀)).height = 0 := by
            cases cast (congrArg (PTree g) hsym) (ch i₀); rfl
          rw [PTree.height_cast hsym] at ht
          omega
        | nonterminal C => exact ⟨C, rfl⟩
      obtain ⟨C, heq⟩ := hi₀_nt
      have hHsub : (ch i₀).height + 1 = H := by
        dsimp only [H, PTree.height]
        rw [← hi₀_max]; omega
      obtain ⟨nts', ctx', sub', hplug', hchain'⟩ := ih i₀ heq
      let step0 : PCtx g C r.input := .step r hr i₀ C heq .hole fun i _ ↦ ch i
      have hstep0_plug : step0.plug (cast (congrArg (PTree g) heq) (ch i₀)) = .node r hr ch := by
        simp only [step0, PCtx.plug]
        congr 1; funext i; split_ifs with hi
        · subst hi
          have hcc : ∀ {s₁ s₂ : Symbol α g.NT} (h : s₁ = s₂) (t : PTree g s₁),
              cast (congrArg (PTree g) h.symm) (cast (congrArg (PTree g) h) t) = t := by
            rintro _ _ rfl _; rfl
          exact hcc heq (ch i)
        · rfl
      have hstep0_pos : 0 < step0.size := by simp [step0, PCtx.size]
      let ntsSeq : Fin H → g.NT := fun t ↦
        if ht : t.val = 0 then r.input
        else nts' ⟨t.val - 1, by have := t.isLt; omega⟩
      have hnts0 : ∀ (t : Fin H), t.val = 0 → r.input = ntsSeq t := fun t ht ↦ by
        simp [ntsSeq, ht]
      have hntsS : ∀ (t : Fin H) (ht : t.val ≠ 0),
          nts' ⟨t.val - 1, by have := t.isLt; omega⟩ = ntsSeq t := fun t ht ↦ by
        simp [ntsSeq, ht]
      let ctxSeq : (t : Fin H) → PCtx g (ntsSeq t) r.input := fun t ↦
        if ht : t.val = 0 then PCtx.hole.castHole (hnts0 t ht)
        else (step0.comp (ctx' ⟨t.val - 1, by have := t.isLt; omega⟩)).castHole (hntsS t ht)
      let subSeq : (t : Fin H) → PTree g (.nonterminal (ntsSeq t)) := fun t ↦
        if ht : t.val = 0 then (PTree.node r hr ch).castNT (hnts0 t ht)
        else (sub' ⟨t.val - 1, by have := t.isLt; omega⟩).castNT (hntsS t ht)
      refine ⟨ntsSeq, ctxSeq, subSeq, fun t ↦ ?_, fun t₁ t₂ hlt ↦ ?_⟩
      · dsimp only [ctxSeq, subSeq]
        split_ifs with ht
        · rw [PCtx.plug_castHole]; rfl
        · rw [PCtx.plug_castHole, PCtx.plug_comp, hplug', hstep0_plug]; rfl
      · by_cases ht1 : t₁.val = 0
        · have ht2 : t₂.val ≠ 0 := by have : t₁.val < t₂.val := hlt; omega
          let idx₂ : Fin (ch i₀).height := ⟨t₂.val - 1, by have := t₂.isLt; omega⟩
          let c : PCtx g (ntsSeq t₂) (ntsSeq t₁) :=
            ((step0.comp (ctx' idx₂)).castHole (hntsS t₂ ht2)).castRoot (hnts0 t₁ ht1)
          refine ⟨c, ?_, ?_, ?_⟩
          · dsimp only [c]
            rw [PCtx.size_castRoot, PCtx.size_castHole, PCtx.size_comp]; omega
          · dsimp only [c, subSeq]
            simp only [ht1, ht2, ↓reduceDIte]
            rw [PCtx.plug_castHole_castRoot, PCtx.plug_comp, hplug', hstep0_plug]
          · dsimp only [c, ctxSeq]
            simp only [ht1, ht2, ↓reduceDIte]
            rw [PCtx.comp_castHole_castRoot]
            rfl
        · have ht2 : t₂.val ≠ 0 := by have : t₁.val < t₂.val := hlt; omega
          let idx₁ : Fin (ch i₀).height := ⟨t₁.val - 1, by have := t₁.isLt; omega⟩
          let idx₂ : Fin (ch i₀).height := ⟨t₂.val - 1, by have := t₂.isLt; omega⟩
          have hlt' : idx₁ < idx₂ :=
            Fin.lt_def.mpr (by dsimp [idx₁, idx₂]; have : t₁.val < t₂.val := hlt; omega)
          obtain ⟨c', hc'_pos, hc'_plug, hc'_comp⟩ := hchain' idx₁ idx₂ hlt'
          let c : PCtx g (ntsSeq t₂) (ntsSeq t₁) :=
            (c'.castHole (hntsS t₂ ht2)).castRoot (hntsS t₁ ht1)
          refine ⟨c, ?_, ?_, ?_⟩
          · dsimp only [c]
            rw [PCtx.size_castRoot, PCtx.size_castHole]; exact hc'_pos
          · dsimp only [c, subSeq]
            simp only [ht1, ht2, ↓reduceDIte]
            rw [PCtx.plug_castHole_castRoot, hc'_plug]
          · dsimp only [c, ctxSeq]
            simp only [ht1, ht2, ↓reduceDIte]
            rw [PCtx.comp_castHole_castRoot, PCtx.comp_assoc, hc'_comp]

/-- Spine decomposition of a context `c : PCtx g B A`: yields the `c.spineLen` internal
nonterminals along the spine, with prefix/suffix and intermediate splitting contexts. -/
private theorem pctx_spine_chain {α : Type u} {g : ContextFreeGrammar α} {B : g.NT} :
    ∀ {A : g.NT} (c : PCtx g B A),
      ∃ (ntsSeq : Fin c.spineLen → g.NT)
        (topSeq : (t : Fin c.spineLen) → PCtx g (ntsSeq t) A)
        (botSeq : (t : Fin c.spineLen) → PCtx g B (ntsSeq t)),
        (∀ t, ntsSeq t ∈ c.nts) ∧
        (∀ t, 0 < (botSeq t).size) ∧
        (∀ t, (topSeq t).comp (botSeq t) = c) ∧
        (∀ t₁ t₂ : Fin c.spineLen, t₁ < t₂ →
          ∃ mid : PCtx g (ntsSeq t₂) (ntsSeq t₁),
            0 < mid.size ∧ mid.comp (botSeq t₂) = botSeq t₁ ∧
            (topSeq t₁).comp mid = topSeq t₂) := by
  classical
  intro A c
  induction c with
  | hole =>
    exact ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
  | step r hr hidx hB' heq sub other ih =>
    obtain ⟨nts', top', bot', hmem', hpos', hcomp', hmid'⟩ := ih
    let step0 : PCtx g hB' r.input := .step r hr hidx hB' heq .hole other
    have hstep_pos : 0 < step0.size := by simp [step0, PCtx.size]
    let ntsSeq : Fin (1 + sub.spineLen) → g.NT := fun t ↦
      if ht : t.val = 0 then r.input
      else nts' ⟨t.val - 1, by have := t.isLt; omega⟩
    have hnts0 : ∀ (t : Fin (1 + sub.spineLen)), t.val = 0 → r.input = ntsSeq t := fun t ht ↦ by
      simp only [ntsSeq, ht, ↓reduceDIte]
    have hntsS : ∀ (t : Fin (1 + sub.spineLen)) (ht : t.val ≠ 0),
        nts' ⟨t.val - 1, by have := t.isLt; omega⟩ = ntsSeq t := fun t ht ↦ by
      simp only [ntsSeq, ht, ↓reduceDIte]
    let topSeq : (t : Fin (1 + sub.spineLen)) → PCtx g (ntsSeq t) r.input := fun t ↦
      if ht : t.val = 0 then PCtx.hole.castHole (hnts0 t ht)
      else (step0.comp (top' ⟨t.val - 1, by have := t.isLt; omega⟩)).castHole (hntsS t ht)
    let botSeq : (t : Fin (1 + sub.spineLen)) → PCtx g B (ntsSeq t) := fun t ↦
      if ht : t.val = 0 then (PCtx.step r hr hidx hB' heq sub other).castRoot (hnts0 t ht)
      else (bot' ⟨t.val - 1, by have := t.isLt; omega⟩).castRoot (hntsS t ht)
    refine ⟨ntsSeq, topSeq, botSeq, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t₁ t₂ hlt ↦ ?_⟩
    · dsimp only [ntsSeq]
      split_ifs with ht
      · simp [PCtx.nts]
      · simp only [PCtx.nts, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl (hmem' _))
    · dsimp only [botSeq]
      split_ifs with ht
      · rw [PCtx.size_castRoot]; simp [PCtx.size]
      · rw [PCtx.size_castRoot]; exact hpos' _
    · dsimp only [topSeq, botSeq]
      split_ifs with ht
      · rw [PCtx.castHole_comp_castRoot]; rfl
      · rw [PCtx.castHole_comp_castRoot, PCtx.comp_assoc, hcomp']; rfl
    · by_cases ht1 : t₁.val = 0
      · have ht2 : t₂.val ≠ 0 := by have : t₁.val < t₂.val := hlt; omega
        let idx₂ : Fin sub.spineLen :=
          ⟨t₂.val - 1, by have := t₂.isLt; simp only [PCtx.spineLen] at this; omega⟩
        let mid : PCtx g (ntsSeq t₂) (ntsSeq t₁) :=
          ((step0.comp (top' idx₂)).castHole (hntsS t₂ ht2)).castRoot (hnts0 t₁ ht1)
        refine ⟨mid, ?_, ?_, ?_⟩
        · dsimp only [mid]
          rw [PCtx.size_castRoot, PCtx.size_castHole, PCtx.size_comp]; omega
        · dsimp only [mid, botSeq]
          simp only [ht1, ht2, ↓reduceDIte]
          rw [PCtx.castHole_castRoot_comp_castRoot, PCtx.comp_assoc, hcomp']; rfl
        · dsimp only [mid, topSeq]
          simp only [ht1, ht2, ↓reduceDIte]
          rw [PCtx.comp_castHole_castRoot]; rfl
      · have ht2 : t₂.val ≠ 0 := by have : t₁.val < t₂.val := hlt; omega
        let idx₁ : Fin sub.spineLen :=
          ⟨t₁.val - 1, by have := t₁.isLt; simp only [PCtx.spineLen] at this; omega⟩
        let idx₂ : Fin sub.spineLen :=
          ⟨t₂.val - 1, by have := t₂.isLt; simp only [PCtx.spineLen] at this; omega⟩
        have hlt' : idx₁ < idx₂ :=
          Fin.lt_def.mpr (by dsimp [idx₁, idx₂]; have : t₁.val < t₂.val := hlt; omega)
        obtain ⟨m', hm'_pos, hm'_bot, hm'_top⟩ := hmid' idx₁ idx₂ hlt'
        let mid : PCtx g (ntsSeq t₂) (ntsSeq t₁) :=
          (m'.castHole (hntsS t₂ ht2)).castRoot (hntsS t₁ ht1)
        refine ⟨mid, ?_, ?_, ?_⟩
        · dsimp only [mid]
          rw [PCtx.size_castRoot, PCtx.size_castHole]; exact hm'_pos
        · dsimp only [mid, botSeq]
          simp only [ht1, ht2, ↓reduceDIte]
          rw [PCtx.castHole_castRoot_comp_castRoot, hm'_bot]
        · dsimp only [mid, topSeq]
          simp only [ht1, ht2, ↓reduceDIte]
          rw [PCtx.comp_castHole_castRoot, PCtx.comp_assoc, hm'_top]

private theorem ptree_exists_deepest_chain_nt {α : Type u} {g : ContextFreeGrammar α} {A : g.NT}
    (τ : PTree g (.nonterminal A)) :
    ∃ (ntsSeq : Fin τ.height → g.NT)
      (ctxSeq : (t : Fin τ.height) → PCtx g (ntsSeq t) A)
      (subSeq : (t : Fin τ.height) → PTree g (.nonterminal (ntsSeq t))),
      (∀ t, (ctxSeq t).plug (subSeq t) = τ) ∧
      (∀ t₁ t₂ : Fin τ.height, t₁ < t₂ →
        ∃ c : PCtx g (ntsSeq t₂) (ntsSeq t₁),
          0 < c.size ∧ c.plug (subSeq t₂) = subSeq t₁ ∧
          (ctxSeq t₁).comp c = ctxSeq t₂) :=
  ptree_exists_deepest_chain τ rfl

/-! ### 4. Loop Excision and Bounded-Height Decomposition -/

/-- Any parse tree `τ : PTree g s` with `τ.nts ⊆ U` and `U.card < τ.height` splits off a proper
loop context. -/
private theorem ptree_excise_loop_of_tall {α : Type u} {g : ContextFreeGrammar α}
    {s : Symbol α g.NT} (U : Finset g.NT) (τ : PTree g s)
    (hnts : τ.nts ⊆ U) (htall : U.card < τ.height) :
    ∃ (D : g.NT) (τ' : PTree g s) (cLoop : PCtx g D D),
      D ∈ U ∧ 0 < cLoop.size ∧ τ'.size + cLoop.size = τ.size ∧
      τ'.pv + cLoop.pv = τ.pv ∧ τ'.nts ⊆ τ.nts ∧ cLoop.nts ⊆ τ.nts := by
  classical
  cases τ with
  | leaf a => simp [PTree.height] at htall
  | node r hr ch =>
    let τ0 : PTree g (.nonterminal r.input) := .node r hr ch
    obtain ⟨ntsSeq, ctxSeq, subSeq, hplug, hchain⟩ := ptree_exists_deepest_chain_nt τ0
    have hmemU : ∀ t : Fin τ0.height, ntsSeq t ∈ U := fun t ↦ by
      have h1 : ntsSeq t ∈ (subSeq t).nts := (subSeq t).root_mem_nts
      have h2 : (subSeq t).nts ⊆ τ0.nts := by
        rw [← hplug t, PCtx.nts_plug]; exact Finset.subset_union_right
      exact hnts (h2 h1)
    let f : Fin τ0.height → U := fun t ↦ ⟨ntsSeq t, hmemU t⟩
    have hcard : Fintype.card U < Fintype.card (Fin τ0.height) := by
      simpa [Fintype.card_coe] using htall
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ t₁ t₂ : Fin τ0.height, t₁ < t₂ ∧ ntsSeq t₁ = ntsSeq t₂ := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact ⟨i, j, hlt, congrArg Subtype.val hij_eq⟩
      · exact ⟨j, i, hgt, (congrArg Subtype.val hij_eq).symm⟩
    obtain ⟨t₁, t₂, hlt, hnt_eq⟩ := hpair
    obtain ⟨c, hc_pos, hc_plug, _⟩ := hchain t₁ t₂ hlt
    let D := ntsSeq t₁
    let cLoop : PCtx g D D := c.castHole hnt_eq.symm
    let sub₂ : PTree g (.nonterminal D) := (subSeq t₂).castNT hnt_eq.symm
    let τ' : PTree g (.nonterminal r.input) := (ctxSeq t₁).plug sub₂
    have hτ_eq : (ctxSeq t₁).plug (cLoop.plug sub₂) = τ0 := by
      have h1 : cLoop.plug sub₂ = subSeq t₁ :=
        (PCtx.plug_castHole hnt_eq.symm c (subSeq t₂)).trans hc_plug
      rw [h1, hplug t₁]
    refine ⟨D, τ', cLoop, hmemU t₁, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [cLoop]; rw [PCtx.size_castHole]; exact hc_pos
    · change τ'.size + cLoop.size = τ0.size
      have h1 := congrArg PTree.size hτ_eq
      rw [PCtx.size_plug, PCtx.size_plug] at h1
      rw [PCtx.size_plug]; omega
    · change τ'.pv + cLoop.pv = τ0.pv
      have h1 := congrArg PTree.pv hτ_eq
      rw [PCtx.pv_plug, PCtx.pv_plug] at h1
      rw [PCtx.pv_plug, ← h1]; abel
    · change τ'.nts ⊆ τ0.nts
      rw [← hτ_eq, PCtx.nts_plug, PCtx.nts_plug, PCtx.nts_plug]
      intro X hX
      simp only [Finset.mem_union] at hX ⊢
      rcases hX with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · change cLoop.nts ⊆ τ0.nts
      rw [← hτ_eq, PCtx.nts_plug, PCtx.nts_plug]
      intro X hX
      simp only [Finset.mem_union]
      exact Or.inr (Or.inl hX)

/-- If a context `c` has `c.nts ⊆ U` and `c.spineLen + (U.card + 1) < c.height`, then some
side-subtree has height `> U.card` and can be shrunk by excising a proper loop context. -/
private theorem pctx_excise_side_of_tall {α : Type u} {g : ContextFreeGrammar α} {B : g.NT}
    (U : Finset g.NT) :
    ∀ {A : g.NT} (c : PCtx g B A),
      c.nts ⊆ U → c.spineLen + (U.card + 1) < c.height →
      ∃ (D : g.NT) (c' : PCtx g B A) (cLoop : PCtx g D D),
        D ∈ U ∧ 0 < c'.size ∧ 0 < cLoop.size ∧ c'.size + cLoop.size = c.size ∧
        c'.pv + cLoop.pv = c.pv ∧ c'.nts ⊆ c.nts ∧ cLoop.nts ⊆ c.nts := by
  classical
  intro A c
  induction c with
  | hole =>
    intro _ htall; simp [PCtx.spineLen, PCtx.height] at htall
  | step r hr hidx hB' heq sub other ih =>
    intro hnts htall
    simp only [PCtx.spineLen, PCtx.height] at htall
    by_cases hsub_tall : sub.spineLen + (U.card + 1) < sub.height
    · have hsub_nts : sub.nts ⊆ U := fun X hX ↦ hnts (by simp [PCtx.nts, hX])
      obtain ⟨D, sub', cLoop, hDU, _, hpos, hsz, hpv, hsub'_nts, hloop_nts⟩ :=
        ih hsub_nts hsub_tall
      refine ⟨D, .step r hr hidx hB' heq sub' other, cLoop, hDU, by simp [PCtx.size], hpos,
        ?_, ?_, ?_, ?_⟩
      · simp only [PCtx.size]; omega
      · simp only [PCtx.pv]; rw [← hpv]; abel
      · intro X hX
        simp only [PCtx.nts, Finset.mem_insert, Finset.mem_union] at hX ⊢
        rcases hX with rfl | hsub' | hoth
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hsub'_nts hsub'))
        · exact Or.inr (Or.inr hoth)
      · intro X hX
        simp only [PCtx.nts, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl (hloop_nts hX))
    · have hsup_tall : U.card + 1 < Finset.univ.sup fun i : Fin r.output.length ↦
          if hi : i = hidx then 0 else (other i hi).height := by
        omega
      have hne : (Finset.univ : Finset (Fin r.output.length)).Nonempty := ⟨hidx, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun i : Fin r.output.length ↦ if hi : i = hidx then 0 else (other i hi).height)
      have hi₀_tall : U.card + 1 < (if hi : i₀ = hidx then 0 else (other i₀ hi).height) :=
        hi₀_max ▸ hsup_tall
      have hi₀_ne : i₀ ≠ hidx := by intro h; simp only [h, ↓reduceDIte] at hi₀_tall; omega
      simp only [hi₀_ne, ↓reduceDIte] at hi₀_tall
      let t₀ : PTree g r.output[i₀] := other i₀ hi₀_ne
      have ht₀_nts : t₀.nts ⊆ U := by
        intro X hX
        apply hnts
        simp only [PCtx.nts, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨i₀, by simpa [hi₀_ne] using hX⟩)
      obtain ⟨D, t₀', cLoop, hDU, hpos, hsz, hpv, ht₀'_nts, hloop_nts⟩ :=
        ptree_excise_loop_of_tall U t₀ ht₀_nts (by dsimp only [t₀]; omega)
      let other' : (i : Fin r.output.length) → i ≠ hidx → PTree g r.output[i] := fun i hi ↦
        if hii : i = i₀ then hii ▸ t₀' else other i hi
      refine ⟨D, .step r hr hidx hB' heq sub other', cLoop, hDU, by simp [PCtx.size], hpos,
        ?_, ?_, ?_, ?_⟩
      · simp only [PCtx.size]
        have hsum_eq : (∑ i : Fin r.output.length,
            if hi : i = hidx then 0 else (other' i hi).size) + cLoop.size =
            ∑ i : Fin r.output.length, if hi : i = hidx then 0 else (other i hi).size := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h1 : (if hi : i₀ = hidx then 0 else (other' i₀ hi).size) = t₀'.size := by
            simp [hi₀_ne, other']
          have h2 : (if hi : i₀ = hidx then 0 else (other i₀ hi).size) = t₀.size := by
            simp [hi₀_ne, t₀]
          have hrest : (∑ i ∈ Finset.univ.erase i₀,
              if hi : i = hidx then 0 else (other' i hi).size) =
              ∑ i ∈ Finset.univ.erase i₀, if hi : i = hidx then 0 else (other i hi).size := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            by_cases hih : i = hidx <;> simp [hih, other', hne]
          rw [h1, h2, hrest]; omega
        omega
      · simp only [PCtx.pv]
        have hsum_eq : (∑ i : Fin r.output.length,
            if hi : i = hidx then 0 else (other' i hi).pv) + cLoop.pv =
            ∑ i : Fin r.output.length, if hi : i = hidx then 0 else (other i hi).pv := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h1 : (if hi : i₀ = hidx then (0 : α → ℕ) else (other' i₀ hi).pv) = t₀'.pv := by
            simp [hi₀_ne, other']
          have h2 : (if hi : i₀ = hidx then (0 : α → ℕ) else (other i₀ hi).pv) = t₀.pv := by
            simp [hi₀_ne, t₀]
          have hrest : (∑ i ∈ Finset.univ.erase i₀,
              if hi : i = hidx then (0 : α → ℕ) else (other' i hi).pv) =
              ∑ i ∈ Finset.univ.erase i₀, if hi : i = hidx then 0 else (other i hi).pv := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            by_cases hih : i = hidx <;> simp [hih, other', hne]
          rw [h1, h2, hrest, ← hpv]; abel
        rw [add_assoc, hsum_eq]
      · intro X hX
        simp only [PCtx.nts, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and] at hX ⊢
        rcases hX with rfl | hsub' | ⟨i, hi⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsub')
        · by_cases hih : i = hidx
          · simp [hih] at hi
          · by_cases hii : i = i₀
            · subst i
              have ht' : X ∈ t₀'.nts := by simpa [hi₀_ne, other'] using hi
              exact Or.inr (Or.inr ⟨i₀, by simpa [hi₀_ne, t₀] using ht₀'_nts ht'⟩)
            · exact Or.inr (Or.inr ⟨i, by simpa [hih, other', hii] using hi⟩)
      · intro X hX
        simp only [PCtx.nts, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨i₀, by simpa [hi₀_ne, t₀] using hloop_nts hX⟩)

/-- Every pumpable context `c : PCtx g B B` with `c.nts ⊆ U` has Parikh vector in the additive
submonoid generated by bounded-height (`≤ 2 * U.card + 1`) pumpable contexts on `U`. -/
private theorem pctx_pv_mem_closure_small {α : Type u} {g : ContextFreeGrammar α}
    (U : Finset g.NT) :
    let smallP : Set (α → ℕ) :=
      { v | ∃ D ∈ U, ∃ c : PCtx g D D, c.nts ⊆ U ∧ c.height ≤ 2 * U.card + 1 ∧ c.pv = v }
    ∀ (sz : ℕ) (B : g.NT), B ∈ U → ∀ (c : PCtx g B B),
      c.size = sz → c.nts ⊆ U → c.pv ∈ AddSubmonoid.closure smallP := by
  classical
  intro smallP sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro B hBU c hsz hnts
    by_cases hle : c.height ≤ 2 * U.card + 1
    · exact AddSubmonoid.subset_closure ⟨B, hBU, c, hnts, hle, rfl⟩
    · have htall : 2 * U.card + 1 < c.height := not_le.mp hle
      by_cases hspine : U.card < c.spineLen
      · obtain ⟨ntsSeq, topSeq, botSeq, hmem, hpos, hcomp, hmid⟩ := pctx_spine_chain c
        let f : Fin c.spineLen → U := fun t ↦ ⟨ntsSeq t, hnts (hmem t)⟩
        have hcard : Fintype.card U < Fintype.card (Fin c.spineLen) := by
          simpa [Fintype.card_coe] using hspine
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hpair : ∃ t₁ t₂ : Fin c.spineLen, t₁ < t₂ ∧ ntsSeq t₁ = ntsSeq t₂ := by
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · exact ⟨i, j, hlt, congrArg Subtype.val hij_eq⟩
          · exact ⟨j, i, hgt, (congrArg Subtype.val hij_eq).symm⟩
        obtain ⟨t₁, t₂, hlt, hnt_eq⟩ := hpair
        obtain ⟨mid, hmid_pos, hmid_bot, _⟩ := hmid t₁ t₂ hlt
        let D := ntsSeq t₁
        let cMid : PCtx g D D := mid.castHole hnt_eq.symm
        let bot₂ : PCtx g B D := (botSeq t₂).castRoot hnt_eq.symm
        let cRem : PCtx g B B := (topSeq t₁).comp bot₂
        have hc_eq : (topSeq t₁).comp (cMid.comp bot₂) = c := by
          have h1 : cMid.comp bot₂ = botSeq t₁ :=
            (PCtx.castHole_comp_castRoot hnt_eq.symm mid (botSeq t₂)).trans hmid_bot
          rw [h1, hcomp t₁]
        have hmid_pos' : 0 < cMid.size := by
          dsimp only [cMid]; rw [PCtx.size_castHole]; exact hmid_pos
        have hbot_pos' : 0 < bot₂.size := by
          dsimp only [bot₂]; rw [PCtx.size_castRoot]; exact hpos t₂
        have hsz_sum : cRem.size + cMid.size = sz := by
          have h1 := congrArg PCtx.size hc_eq
          rw [PCtx.size_comp, PCtx.size_comp] at h1
          rw [PCtx.size_comp]; omega
        have hrem_lt : cRem.size < sz := by omega
        have hmid_lt : cMid.size < sz := by
          have : 0 < cRem.size := by rw [PCtx.size_comp]; omega
          omega
        have hpv_sum : cRem.pv + cMid.pv = c.pv := by
          have h1 := congrArg PCtx.pv hc_eq
          rw [PCtx.pv_comp, PCtx.pv_comp] at h1
          rw [PCtx.pv_comp, ← h1]; abel
        have hrem_nts : cRem.nts ⊆ U := by
          intro X hX
          apply hnts
          rw [← hc_eq, PCtx.nts_comp, PCtx.nts_comp]
          rw [PCtx.nts_comp] at hX
          simp only [Finset.mem_union] at hX ⊢
          rcases hX with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hmid_nts : cMid.nts ⊆ U := by
          intro X hX
          apply hnts
          rw [← hc_eq, PCtx.nts_comp, PCtx.nts_comp]
          simp only [Finset.mem_union]
          exact Or.inr (Or.inl hX)
        rw [← hpv_sum]
        exact AddSubmonoid.add_mem _
          (ih cRem.size hrem_lt B hBU cRem rfl hrem_nts)
          (ih cMid.size hmid_lt D (hnts (hmem t₁)) cMid rfl hmid_nts)
      · have hside_tall : c.spineLen + (U.card + 1) < c.height := by omega
        obtain ⟨D, c', cLoop, hDU, hc'_pos, hpos, hsz_sum, hpv_sum, hc'_nts, hloop_nts⟩ :=
          pctx_excise_side_of_tall U c hnts hside_tall
        have hc'_lt : c'.size < sz := by omega
        have hloop_lt : cLoop.size < sz := by omega
        rw [← hpv_sum]
        exact AddSubmonoid.add_mem _
          (ih c'.size hc'_lt B hBU c' rfl (hc'_nts.trans hnts))
          (ih cLoop.size hloop_lt D hDU cLoop rfl (hloop_nts.trans hnts))

/-- Every parse tree `τ : PTree g (.nonterminal A)` with `τ.nts = U` has Parikh vector equal to
`base + p` where `base` comes from a tree of height `≤ U.card * U.card` with `nts = U` and `p`
lies in the additive submonoid generated by bounded-height (`≤ 2 * U.card + 1`) pumpable contexts
on `U`. -/
private theorem ptree_pv_decomp {α : Type u} {g : ContextFreeGrammar α} (A : g.NT)
    (U : Finset g.NT) :
    let smallB : Set (α → ℕ) :=
      { v | ∃ τ : PTree g (.nonterminal A), τ.nts = U ∧ τ.height ≤ U.card * U.card ∧ τ.pv = v }
    let smallP : Set (α → ℕ) :=
      { v | ∃ D ∈ U, ∃ c : PCtx g D D, c.nts ⊆ U ∧ c.height ≤ 2 * U.card + 1 ∧ c.pv = v }
    ∀ (sz : ℕ) (τ : PTree g (.nonterminal A)), τ.size = sz → τ.nts = U →
      ∃ b ∈ smallB, ∃ p ∈ AddSubmonoid.closure smallP, τ.pv = b + p := by
  classical
  intro smallB smallP sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro τ hsz hnts
    by_cases hle : τ.height ≤ U.card * U.card
    · exact ⟨τ.pv, ⟨τ, hnts, hle, rfl⟩, 0, AddSubmonoid.zero_mem _, (add_zero _).symm⟩
    · have htall : U.card * U.card < τ.height := not_le.mp hle
      obtain ⟨ntsSeq, ctxSeq, subSeq, hplug, hchain⟩ := ptree_exists_deepest_chain_nt τ
      have hsub_sub : ∀ t : Fin τ.height, (subSeq t).nts ⊆ U := fun t ↦ by
        rw [← hnts, ← hplug t, PCtx.nts_plug]; exact Finset.subset_union_right
      have hsub_pos : ∀ t : Fin τ.height, 0 < (subSeq t).nts.card := fun t ↦
        Finset.card_pos.mpr ⟨ntsSeq t, (subSeq t).root_mem_nts⟩
      have hsub_le : ∀ t : Fin τ.height, (subSeq t).nts.card ≤ U.card := fun t ↦
        Finset.card_le_card (hsub_sub t)
      let f : Fin τ.height → Fin U.card × U := fun t ↦
        (⟨(subSeq t).nts.card - 1, by have := hsub_pos t; have := hsub_le t; omega⟩,
          ⟨ntsSeq t, hsub_sub t (subSeq t).root_mem_nts⟩)
      have hcard : Fintype.card (Fin U.card × U) < Fintype.card (Fin τ.height) := by
        simpa [Fintype.card_prod, Fintype.card_coe] using htall
      obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ t₁ t₂ : Fin τ.height, t₁ < t₂ ∧ ntsSeq t₁ = ntsSeq t₂ ∧
          (subSeq t₁).nts.card = (subSeq t₂).nts.card := by
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · refine ⟨i, j, hlt, congrArg (fun p ↦ p.2.val) hij_eq, ?_⟩
          have hc := congrArg (fun p ↦ p.1.val) hij_eq
          dsimp [f] at hc
          have := hsub_pos i; have := hsub_pos j; omega
        · refine ⟨j, i, hgt, (congrArg (fun p ↦ p.2.val) hij_eq).symm, ?_⟩
          have hc := congrArg (fun p ↦ p.1.val) hij_eq
          dsimp [f] at hc
          have := hsub_pos i; have := hsub_pos j; omega
      obtain ⟨t₁, t₂, hlt, hnt_eq, hcard_eq⟩ := hpair
      obtain ⟨c, hc_pos, hc_plug, _⟩ := hchain t₁ t₂ hlt
      let D := ntsSeq t₁
      let cLoop : PCtx g D D := c.castHole hnt_eq.symm
      let sub₂ : PTree g (.nonterminal D) := (subSeq t₂).castNT hnt_eq.symm
      let τ' : PTree g (.nonterminal A) := (ctxSeq t₁).plug sub₂
      have hsub_eq_nts : sub₂.nts = (subSeq t₁).nts := by
        have hsub_le_set : sub₂.nts ⊆ (subSeq t₁).nts := by
          have h1 : cLoop.plug sub₂ = subSeq t₁ :=
            (PCtx.plug_castHole hnt_eq.symm c (subSeq t₂)).trans hc_plug
          rw [← h1, PCtx.nts_plug]; exact Finset.subset_union_right
        have hcard' : (subSeq t₁).nts.card ≤ sub₂.nts.card := by
          have : sub₂.nts.card = (subSeq t₂).nts.card := by
            dsimp only [sub₂]; rw [PTree.nts_castNT]
          omega
        exact Finset.eq_of_subset_of_card_le hsub_le_set hcard'
      have hτ'_nts : τ'.nts = U := by
        rw [← hnts, ← hplug t₁, PCtx.nts_plug, PCtx.nts_plug, hsub_eq_nts]
      have hτ_eq : (ctxSeq t₁).plug (cLoop.plug sub₂) = τ := by
        have h1 : cLoop.plug sub₂ = subSeq t₁ :=
          (PCtx.plug_castHole hnt_eq.symm c (subSeq t₂)).trans hc_plug
        rw [h1, hplug t₁]
      have hcLoop_pos : 0 < cLoop.size := by
        dsimp only [cLoop]; rw [PCtx.size_castHole]; exact hc_pos
      have hτ'_lt : τ'.size < sz := by
        have h1 := congrArg PTree.size hτ_eq
        rw [PCtx.size_plug, PCtx.size_plug] at h1
        rw [PCtx.size_plug]; omega
      have hpv_eq : τ.pv = τ'.pv + cLoop.pv := by
        have h1 := congrArg PTree.pv hτ_eq
        rw [PCtx.pv_plug, PCtx.pv_plug] at h1
        rw [PCtx.pv_plug, ← h1]; abel
      have hcLoop_nts : cLoop.nts ⊆ U := by
        intro X hX
        rw [← hnts, ← hτ_eq, PCtx.nts_plug, PCtx.nts_plug]
        simp [hX]
      obtain ⟨b, hb, p₁, hp₁, hτ'_pv⟩ := ih τ'.size hτ'_lt τ' rfl hτ'_nts
      have hp₂ : cLoop.pv ∈ AddSubmonoid.closure smallP :=
        pctx_pv_mem_closure_small U cLoop.size D (hsub_sub t₁ (subSeq t₁).root_mem_nts) cLoop rfl
          hcLoop_nts
      refine ⟨b, hb, p₁ + cLoop.pv, AddSubmonoid.add_mem _ hp₁ hp₂, ?_⟩
      rw [hpv_eq, hτ'_pv, add_assoc]

/-! ### 5. Finiteness of Bounded-Height Parikh Vectors and Parikh's Theorem -/

/-- Finiteness of the set of Parikh vectors of parse trees of height `≤ H`. -/
private theorem finite_ptree_pv_of_height_le {α : Type u} (g : ContextFreeGrammar α) :
    ∀ (H : ℕ) (s : Symbol α g.NT),
      { v : α → ℕ | ∃ τ : PTree g s, τ.height ≤ H ∧ τ.pv = v }.Finite := by
  intro H
  induction H with
  | zero =>
    intro s
    cases s with
    | terminal a =>
      refine (Set.finite_singleton (parikhVec [a])).subset ?_
      rintro v ⟨τ, _, rfl⟩
      cases τ; rfl
    | nonterminal A =>
      have hempty :
          { v : α → ℕ | ∃ τ : PTree g (.nonterminal A), τ.height ≤ 0 ∧ τ.pv = v } = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro τ hle _; have := τ.height_pos; omega
      rw [hempty]
      exact Set.finite_empty
  | succ H ih =>
    intro s
    cases s with
    | terminal a =>
      refine (Set.finite_singleton (parikhVec [a])).subset ?_
      rintro v ⟨τ, _, rfl⟩
      cases τ; rfl
    | nonterminal A =>
      let S_r (r : ContextFreeRule α g.NT) : Set (α → ℕ) :=
        (fun f : Fin r.output.length → (α → ℕ) ↦ ∑ i, f i) ''
          Set.pi Set.univ fun i : Fin r.output.length ↦
            { v | ∃ τ : PTree g r.output[i], τ.height ≤ H ∧ τ.pv = v }
      have hfin_r : ∀ r : ContextFreeRule α g.NT, (S_r r).Finite := fun r ↦
        (Set.Finite.pi fun i ↦ ih r.output[i]).image _
      have hsub : { v : α → ℕ | ∃ τ : PTree g (.nonterminal A), τ.height ≤ H + 1 ∧ τ.pv = v } ⊆
          ⋃ r ∈ (g.rules : Set (ContextFreeRule α g.NT)), S_r r := by
        rintro v ⟨τ, hle, rfl⟩
        cases τ with
        | node r hr ch =>
          refine Set.mem_biUnion hr ⟨fun i ↦ (ch i).pv, fun i _ ↦ ?_, (PTree.pv_node r hr ch).symm⟩
          have hi_le : (ch i).height ≤ H := by
            have hsup := Finset.le_sup (f := fun j : Fin r.output.length ↦ (ch j).height)
              (Finset.mem_univ i)
            simp only [PTree.height] at hle
            omega
          exact ⟨ch i, hi_le, rfl⟩
      exact (g.rules.finite_toSet.biUnion fun r _ ↦ hfin_r r).subset hsub

/-- Finiteness of the set of Parikh vectors of parse contexts of height `≤ H`. -/
private theorem finite_pctx_pv_of_height_le {α : Type u} (g : ContextFreeGrammar α) :
    ∀ (H : ℕ) (B A : g.NT),
      { v : α → ℕ | ∃ c : PCtx g B A, c.height ≤ H ∧ c.pv = v }.Finite := by
  intro H
  induction H with
  | zero =>
    intro B A
    have hempty : { v : α → ℕ | ∃ c : PCtx g B A, c.height ≤ 0 ∧ c.pv = v } = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro c hle _; cases c <;> simp [PCtx.height] at hle
    rw [hempty]
    exact Set.finite_empty
  | succ H ih =>
    intro B A
    let S_ri (r : ContextFreeRule α g.NT) (hidx : Fin r.output.length) : Set (α → ℕ) :=
      match r.output[hidx] with
      | .terminal _ => ∅
      | .nonterminal hB' =>
        (fun p : (α → ℕ) × (Fin r.output.length → (α → ℕ)) ↦ p.1 + ∑ i, p.2 i) ''
          ({ v | ∃ sub : PCtx g B hB', sub.height ≤ H ∧ sub.pv = v } ×ˢ
            Set.pi Set.univ fun i : Fin r.output.length ↦
              if i = hidx then {0}
              else { v | ∃ τ : PTree g r.output[i], τ.height ≤ H ∧ τ.pv = v })
    have hfin_ri : ∀ (r : ContextFreeRule α g.NT) (hidx : Fin r.output.length),
        (S_ri r hidx).Finite := by
      intro r hidx
      dsimp only [S_ri]
      cases r.output[hidx] with
      | terminal _ => exact Set.finite_empty
      | nonterminal hB' =>
        apply Set.Finite.image
        apply Set.Finite.prod (ih B hB')
        apply Set.Finite.pi
        intro i
        split_ifs
        · exact Set.finite_singleton _
        · exact finite_ptree_pv_of_height_le g H r.output[i]
    have hsub : { v : α → ℕ | ∃ c : PCtx g B A, c.height ≤ H + 1 ∧ c.pv = v } ⊆
        {0} ∪ ⋃ r ∈ (g.rules : Set (ContextFreeRule α g.NT)), ⋃ hidx : Fin r.output.length,
          S_ri r hidx := by
      rintro v ⟨c, hle, rfl⟩
      cases c with
      | hole => exact Or.inl rfl
      | step r hr hidx hB' heq sub other =>
        right
        refine Set.mem_biUnion hr (Set.mem_iUnion.mpr ⟨hidx, ?_⟩)
        dsimp only [S_ri]
        simp only [heq]
        have hsub_le : sub.height ≤ H := by
          simp only [PCtx.height] at hle
          have := le_max_left sub.height (Finset.univ.sup fun i : Fin r.output.length ↦
            if hi : i = hidx then 0 else (other i hi).height)
          omega
        refine ⟨(sub.pv, fun i ↦ if hi : i = hidx then 0 else (other i hi).pv),
          ⟨⟨sub, hsub_le, rfl⟩, fun i _ ↦ ?_⟩, rfl⟩
        by_cases hi : i = hidx
        · simp [hi]
        · simp only [hi, ↓reduceIte, ↓reduceDIte]
          have hi_le : (other i hi).height ≤ H := by
            have hsup := Finset.le_sup (f := fun j : Fin r.output.length ↦
              if hj : j = hidx then 0 else (other j hj).height) (Finset.mem_univ i)
            simp only [hi, ↓reduceDIte] at hsup
            simp only [PCtx.height] at hle
            have := le_max_right sub.height (Finset.univ.sup fun j : Fin r.output.length ↦
              if hj : j = hidx then 0 else (other j hj).height)
            omega
          exact ⟨other i hi, hi_le, rfl⟩
    refine ((Set.finite_singleton 0).union
      (g.rules.finite_toSet.biUnion fun r _ ↦ Set.finite_iUnion fun hidx ↦ hfin_ri r hidx)).subset
      hsub

/-- Finite set of all nonterminals occurring in `g.initial` or in any rule of `g`. -/
private noncomputable def activeNTs {α : Type u} (g : ContextFreeGrammar α) : Finset g.NT :=
  let _ := Classical.decEq g.NT
  insert g.initial (g.rules.biUnion fun r ↦
    insert r.input (r.output.filterMap fun s ↦ match s with
      | .terminal _ => none
      | .nonterminal B => some B).toFinset)

private theorem ptree_nts_subset_activeNTs {α : Type u} {g : ContextFreeGrammar α} :
    ∀ {s : Symbol α g.NT} (τ : PTree g s), τ.nts ⊆ activeNTs g := by
  classical
  intro s τ
  induction τ with
  | leaf _ => simp [PTree.nts]
  | node r hr ch ih =>
    intro X hX
    simp only [PTree.nts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hX
    rcases hX with rfl | ⟨i, hi⟩
    · simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨r, hr, Or.inl rfl⟩
    · exact ih i hi

/-- The Parikh image of every context-free language is a semilinear set (Parikh 1966). -/
theorem contextFree_implies_semilinear {α : Type u} {L : _root_.Language α}
    (hcf : L.IsContextFree) : IsSemilinearSet (parikhImage L) := by
  classical
  obtain ⟨g, rfl⟩ := hcf
  have hpar_eq : parikhImage g.language =
      ⋃ U ∈ (activeNTs g).powerset,
        { v | ∃ τ : PTree g (.nonterminal g.initial), τ.nts = U ∧ τ.pv = v } := by
    ext v
    simp only [mem_parikhImage_iff, ContextFreeGrammar.mem_language_iff, derives_iff_exists_ptree,
      Set.mem_iUnion, Finset.mem_powerset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ.nts, ptree_nts_subset_activeNTs τ, τ, rfl, rfl⟩
    · rintro ⟨U, _, τ, _, rfl⟩
      exact ⟨τ.yield, ⟨τ, rfl⟩, rfl⟩
  rw [hpar_eq]
  refine IsSemilinearSet.biUnion_finset fun U _ ↦ ?_
  let smallB : Set (α → ℕ) :=
    { v | ∃ τ : PTree g (.nonterminal g.initial),
      τ.nts = U ∧ τ.height ≤ U.card * U.card ∧ τ.pv = v }
  let smallP : Set (α → ℕ) :=
    { v | ∃ D ∈ U, ∃ c : PCtx g D D, c.nts ⊆ U ∧ c.height ≤ 2 * U.card + 1 ∧ c.pv = v }
  have hfinB : smallB.Finite :=
    (finite_ptree_pv_of_height_le g (U.card * U.card) (.nonterminal g.initial)).subset
      fun v ⟨τ, _, hle, hv⟩ ↦ ⟨τ, hle, hv⟩
  have hfinP : smallP.Finite := by
    have hsub : smallP ⊆ ⋃ D ∈ (U : Set g.NT),
        { v | ∃ c : PCtx g D D, c.height ≤ 2 * U.card + 1 ∧ c.pv = v } := by
      rintro v ⟨D, hDU, c, _, hle, rfl⟩
      exact Set.mem_biUnion hDU ⟨c, hle, rfl⟩
    exact (U.finite_toSet.biUnion fun D _ ↦
      finite_pctx_pv_of_height_le g (2 * U.card + 1) D D).subset hsub
  have heqU : { v | ∃ τ : PTree g (.nonterminal g.initial), τ.nts = U ∧ τ.pv = v } =
      ⋃ b ∈ smallB, b +ᵥ (AddSubmonoid.closure smallP : Set (α → ℕ)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨τ, hnts, rfl⟩
      obtain ⟨b, hb, p, hp, hsum⟩ := ptree_pv_decomp g.initial U τ.size τ rfl hnts
      exact ⟨b, hb, p, hp, hsum.symm⟩
    · rintro ⟨b, ⟨τ₀, hτ₀_nts, _, rfl⟩, p, hp, rfl⟩
      have hclos : ∀ q ∈ AddSubmonoid.closure smallP,
          ∀ τ₁ : PTree g (.nonterminal g.initial), τ₁.nts = U →
            ∃ τ₂ : PTree g (.nonterminal g.initial), τ₂.nts = U ∧ τ₂.pv = τ₁.pv + q := by
        intro q hq
        induction hq using AddSubmonoid.closure_induction with
        | mem x hx =>
          intro τ₁ hτ₁_nts
          obtain ⟨D, hDU, c, hc_nts, _, rfl⟩ := hx
          obtain ⟨τ', hτ'_pv, hτ'_nts⟩ := ptree_plug_at_mem τ₁ (hτ₁_nts ▸ hDU) c
          exact ⟨τ', by rw [hτ'_nts, hτ₁_nts, Finset.union_eq_left.mpr hc_nts], hτ'_pv⟩
        | zero => intro τ₁ hτ₁; exact ⟨τ₁, hτ₁, (add_zero _).symm⟩
        | add x y _ _ ihx ihy =>
          intro τ₁ hτ₁
          obtain ⟨τx, hτx_nts, hτx_pv⟩ := ihx τ₁ hτ₁
          obtain ⟨τxy, hτxy_nts, hτxy_pv⟩ := ihy τx hτx_nts
          exact ⟨τxy, hτxy_nts, by rw [hτxy_pv, hτx_pv, add_assoc]⟩
      exact hclos p hp τ₀ hτ₀_nts
  rw [heqU]
  exact IsSemilinearSet.biUnion hfinB fun b _ ↦
    ((IsLinearSet.closure_of_finite hfinP).vadd b).isSemilinearSet

end Papers.arxiv_2310_03817
