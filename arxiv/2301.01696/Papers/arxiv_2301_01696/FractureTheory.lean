module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fracture Algebra, Partition-Lattice Möbius Inversion, and Inclusion-Exclusion

This module proves the purely combinatorial backbone of Section 2 of Goldberg and Roth
(`arXiv:2301.01696`) unconditionally under standard Lean axioms:

## Main results

* `Papers.arxiv_2301_01696.sum_setoidMobius_left`,
  `Papers.arxiv_2301_01696.sum_setoidMobius_right`: the partition-lattice Möbius inversion
  identities with `μ(ρ, ⊤) = (-1)^{|ρ|-1} (|ρ|-1)!`.
* `Papers.arxiv_2301_01696.colSubCount_eq_sum_colEmb`: bijection between edge-colourful
  subgraphs `ColSub(H → (G, c_E))` and fractured colour-preserving embeddings
  `∑_{Q♯ρ ≃g H} #ColEmb(Q♯ρ, G)`.
* `Papers.arxiv_2301_01696.colHomCount_eq_sum_colEmb`: every colour-preserving homomorphism
  from `Q ♯ ρ` factors uniquely through a colour-preserving embedding from some coarsening
  `Q ♯ σ` (`σ ≥ ρ`).
* `Papers.arxiv_2301_01696.colSubCount_eq_fracture_lincomb`: the fracture homomorphism basis
  expansion `[PeyerimhoffRSSVW22, Lemma 4.1 & Corollary 4.3]` with explicit top coefficient
  `fractureCoeff Q H (Fracture.top Q)`.
* `Papers.arxiv_2301_01696.fiberProduct`, `Papers.arxiv_2301_01696.colHomCount_fiberProduct`,
  `Papers.arxiv_2301_01696.fracture_lincomb_inversion`: fiber-product isolation and exact/mod-2
  complexity monotonicity on fractured graphs (`lem:complexity_monotonicty`).
* `Papers.arxiv_2301_01696.colSubCount_eq_alt_sum`,
  `Papers.arxiv_2301_01696.colSubCount_mod_two`: edge-colour inclusion-exclusion
  (`lem:remove_edgecols`).
-/

public section

namespace Papers.arxiv_2301_01696

open Finset

/-! ### Graphs Without Isolated Vertices -/

section NoIsolated

variable {V : Type*}

/-- A graph has no isolated vertices if every vertex has at least one neighbour. -/
@[expose]
def NoIsolated (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

theorem noIsolated_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : NoIsolated G) : NoIsolated H := fun w => by
  obtain ⟨u, hu⟩ := hG (e.symm w)
  refine ⟨e u, ?_⟩
  have := e.map_rel_iff.mpr hu
  simpa using this

theorem fractureGraph_noIsolated {Q : SimpleGraph V} (ρ : Fracture Q) :
    NoIsolated (fractureGraph Q ρ) := by
  rintro ⟨v, b⟩
  induction b using Quotient.inductionOn with
  | _ e =>
    rcases e with ⟨⟨s, hs⟩, hvs⟩
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : Q.Adj x y := hs
      rcases Sym2.mem_iff.mp hvs with rfl | rfl
      · refine ⟨⟨y, Quotient.mk (ρ.rel y) (incidentEdgeOfAdj hxy.symm)⟩, hxy, rfl, rfl⟩
      · refine ⟨⟨x, Quotient.mk (ρ.rel x) (incidentEdgeOfAdj hxy)⟩, hxy.symm, ?_, rfl⟩
        exact congrArg (Quotient.mk (ρ.rel v)) (Subtype.ext (Subtype.ext Sym2.eq_swap))

/-- If `Q` has no isolated vertices, `Q ♯ ⊤` is isomorphic to `Q`. -/
@[expose]
noncomputable def fractureTopIso {Q : SimpleGraph V} (hQ : NoIsolated Q) :
    fractureGraph Q (Fracture.top Q) ≃g Q where
  toFun x := x.1
  invFun v := ⟨v, Quotient.mk ((Fracture.top Q).rel v) (incidentEdgeOfAdj (hQ v).choose_spec)⟩
  left_inv := by
    rintro ⟨v, b⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    induction b using Quotient.inductionOn with
    | _ e => exact Quotient.sound (by trivial)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨u, bu⟩ ⟨v, bv⟩
    constructor
    · intro h
      refine ⟨h, ?_, ?_⟩
      · induction bu using Quotient.inductionOn with
        | _ e => exact Quotient.sound (by trivial)
      · induction bv using Quotient.inductionOn with
        | _ e => exact Quotient.sound (by trivial)
    · rintro ⟨h, -, -⟩; exact h

/-- Colour-preserving homomorphisms from `(Q ♯ ⊤, c_⊤)` biject with those from `(Q, id)`. -/
@[expose]
noncomputable def colHomTopEquiv {W : Type*} {Q : SimpleGraph V} (hQ : NoIsolated Q)
    (G : QColouredGraph Q W) :
    ColHom (canonicalCol Q (Fracture.top Q)) G ≃ ColHom (QColouredGraph.id Q) G where
  toFun φ :=
    { toHom := φ.toHom.comp (fractureTopIso hQ).symm.toHom
      col_comp := fun v => φ.col_comp ((fractureTopIso hQ).symm v) }
  invFun ψ :=
    { toHom := ψ.toHom.comp (fractureTopIso hQ).toHom
      col_comp := fun x => ψ.col_comp x.1 }
  left_inv φ := by
    ext x
    change φ.toHom ((fractureTopIso hQ).symm ((fractureTopIso hQ) x)) = φ.toHom x
    rw [(fractureTopIso hQ).symm_apply_apply]
  right_inv ψ := by
    ext v
    change ψ.toHom ((fractureTopIso hQ) ((fractureTopIso hQ).symm v)) = ψ.toHom v
    rw [(fractureTopIso hQ).apply_symm_apply]

theorem colHomCount_top {W : Type*} {Q : SimpleGraph V} (hQ : NoIsolated Q)
    (G : QColouredGraph Q W) :
    colHomCount (canonicalCol Q (Fracture.top Q)) G =
      colHomCount (QColouredGraph.id Q) G :=
  Nat.card_congr (colHomTopEquiv hQ G)

end NoIsolated

/-! ### Partition-Lattice Möbius Inversion on `Setoid` -/

section PartitionMobius

/-- A finite `Setoid α` has finitely many elements (by equivalence with binary relations). -/
noncomputable instance instFintypeSetoid {α : Type*} [Fintype α] : Fintype (Setoid α) := by
  classical
  refine Fintype.ofInjective (fun s : Setoid α => fun p : α × α => s.r p.1 p.2) ?_
  intro s₁ s₂ h
  ext a b
  exact eq_iff_iff.mp (congrFun h (a, b))

/-- The Möbius weight `(-1)^{k-1} (k-1)!` of a `k`-block partition (with `1` when `k = 0`). -/
@[expose]
def mobiusBlockWeight (k : ℕ) : ℤ :=
  if k = 0 then 1 else (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ)

theorem mobiusBlockWeight_def (k : ℕ) :
    mobiusBlockWeight k = (if k = 0 then 1 else (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ)) := rfl

/-- Key cancellation identity: `(-1)^k k! + k * (-1)^{k-1} (k-1)! = 0` for `k ≥ 1`. -/
private theorem mobiusBlockWeight_step {k : ℕ} (hk : 1 ≤ k) :
    mobiusBlockWeight (k + 1) + (k : ℤ) * mobiusBlockWeight k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [mobiusBlockWeight, Nat.succ_ne_zero, ↓reduceIte,
    Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

/-- Restriction of a `Setoid (Option α)` to `α`. -/
@[expose]
def restrictOption {α : Type*} (s : Setoid (Option α)) : Setoid α where
  r a b := s.r (some a) (some b)
  iseqv := ⟨fun _ => s.refl _, fun h => s.symm h, fun h₁ h₂ => s.trans h₁ h₂⟩

/-- Extending a `Setoid α` to `Option α` by making `none` a new singleton block. -/
@[expose]
def extendSingleton {α : Type*} (s : Setoid α) : Setoid (Option α) where
  r x y := match x, y with
    | none, none => True
    | some a, some b => s.r a b
    | _, _ => False
  iseqv :=
    ⟨fun x => by cases x with | none => trivial | some a => exact s.refl a,
     fun {x y} h => by cases x <;> cases y <;> first | exact h | exact s.symm h,
     fun {x y z} h₁ h₂ => by
       cases x <;> cases y <;> cases z
       · trivial
       · exact False.elim h₂
       · exact False.elim h₁
       · exact False.elim h₁
       · exact False.elim h₁
       · exact False.elim h₁
       · exact False.elim h₂
       · exact s.trans h₁ h₂⟩

/-- Extending a `Setoid α` to `Option α` by placing `none` into the block `q : Quotient s`. -/
@[expose]
def extendIntoBlock {α : Type*} (s : Setoid α) (q : Quotient s) : Setoid (Option α) where
  r x y := match x, y with
    | none, none => True
    | none, some b => Quotient.mk s b = q
    | some a, none => Quotient.mk s a = q
    | some a, some b => s.r a b
  iseqv :=
    ⟨fun x => by cases x with | none => trivial | some a => exact s.refl a,
     fun {x y} h => by cases x <;> cases y <;> first | exact h | exact s.symm h,
     fun {x y z} h₁ h₂ => by
       cases x with
       | none =>
         cases y with
         | none => exact h₂
         | some b =>
           cases z with
           | none => trivial
           | some c => exact (Quotient.sound h₂).symm.trans h₁
       | some a =>
         cases y with
         | none =>
           cases z with
           | none => exact h₁
           | some c => exact Quotient.exact (h₁.trans h₂.symm)
         | some b =>
           cases z with
           | none => exact (Quotient.sound h₁).trans h₂
           | some c => exact s.trans h₁ h₂⟩

private theorem card_quotient_extendSingleton {α : Type*} [Finite α] (s : Setoid α) :
    Nat.card (Quotient (extendSingleton s)) = Nat.card (Quotient s) + 1 := by
  classical
  cases nonempty_fintype α
  have e : Quotient (extendSingleton s) ≃ Option (Quotient s) :=
    { toFun := Quotient.lift (fun x => match x with
        | none => none
        | some a => some (Quotient.mk s a)) (by
          rintro (_ | a) (_ | b) h
          · rfl
          · exact False.elim h
          · exact False.elim h
          · exact congrArg some (Quotient.sound h))
      invFun := fun o => match o with
        | none => Quotient.mk (extendSingleton s) none
        | some q => Quotient.lift (fun a => Quotient.mk (extendSingleton s) (some a))
            (fun _ _ h => Quotient.sound h) q
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ x => cases x <;> rfl
      right_inv := by
        intro o
        cases o with
        | none => rfl
        | some q =>
          induction q using Quotient.inductionOn with
          | _ a => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

private theorem card_quotient_extendIntoBlock {α : Type*}
    (s : Setoid α) (q : Quotient s) :
    Nat.card (Quotient (extendIntoBlock s q)) = Nat.card (Quotient s) := by
  classical
  have e : Quotient (extendIntoBlock s q) ≃ Quotient s :=
    { toFun := Quotient.lift (fun x => match x with
        | none => q
        | some a => Quotient.mk s a) (by
          rintro (_ | a) (_ | b) h
          · rfl
          · exact h.symm
          · exact h
          · exact Quotient.sound h)
      invFun := Quotient.lift (fun a => Quotient.mk (extendIntoBlock s q) (some a))
        (fun _ _ h => Quotient.sound h)
      left_inv := by
        intro x
        induction x using Quotient.inductionOn with
        | _ o =>
          cases o with
          | none =>
            induction q using Quotient.inductionOn with
            | _ a =>
              exact Quotient.sound (rfl : Quotient.mk s a = Quotient.mk s a)
          | some a => rfl
      right_inv := by
        intro x
        induction x using Quotient.inductionOn with
        | _ a => rfl }
  exact Nat.card_congr e

/-- Classification of extensions of `s : Setoid α` to `Option α`: either `none` is a singleton
block or `none` joins a unique block `q : Quotient s`. -/
private noncomputable def setoidOptionFiberEquiv {α : Type*} (s : Setoid α) :
    {t : Setoid (Option α) // restrictOption t = s} ≃ Option (Quotient s) := by
  classical
  refine
    { toFun := fun ⟨t, _⟩ =>
        if h : ∃ a : α, t.r none (some a) then
          some (Quotient.mk s h.choose)
        else
          none
      invFun := fun o => match o with
        | none => ⟨extendSingleton s, by ext a b; rfl⟩
        | some q => ⟨extendIntoBlock s q, by ext a b; rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨t, rfl⟩
    apply Subtype.ext
    dsimp only
    split_ifs with h
    · ext x y
      cases x with
      | none =>
        cases y with
        | none => exact ⟨fun _ => t.refl _, fun _ => trivial⟩
        | some b =>
          change Quotient.mk (restrictOption t) b = Quotient.mk (restrictOption t) h.choose ↔
            t.r none (some b)
          rw [Quotient.eq]
          exact ⟨fun hb => t.trans h.choose_spec (t.symm hb),
            fun hnb => t.trans (t.symm hnb) h.choose_spec⟩
      | some a =>
        cases y with
        | none =>
          change Quotient.mk (restrictOption t) a = Quotient.mk (restrictOption t) h.choose ↔
            t.r (some a) none
          rw [Quotient.eq]
          exact ⟨fun ha => t.trans ha (t.symm h.choose_spec),
            fun han => t.trans han h.choose_spec⟩
        | some b => exact Iff.rfl
    · ext x y
      cases x with
      | none =>
        cases y with
        | none => exact ⟨fun _ => t.refl _, fun _ => trivial⟩
        | some b =>
          exact ⟨fun h1 => False.elim h1, fun hnb => h ⟨b, hnb⟩⟩
      | some a =>
        cases y with
        | none =>
          exact ⟨fun h1 => False.elim h1, fun han => h ⟨a, t.symm han⟩⟩
        | some b => exact Iff.rfl
  · intro o
    cases o with
    | none =>
      dsimp only
      have hne : ¬∃ a : α, (extendSingleton s).r none (some a) := by
        rintro ⟨a, ha⟩; exact False.elim ha
      simp only [hne, ↓reduceDIte]
    | some q =>
      induction q using Quotient.inductionOn with
      | _ a =>
        dsimp only
        have hex : ∃ x : α, (extendIntoBlock s (Quotient.mk s a)).r none (some x) := ⟨a, rfl⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg some hex.choose_spec

/-- Transport a `Setoid` across an equivalence without changing the number of quotient blocks. -/
private def setoidEquiv {α β : Type*} (e : α ≃ β) : Setoid α ≃ Setoid β where
  toFun s :=
    { r := fun x y => s.r (e.symm x) (e.symm y)
      iseqv := ⟨fun _ => s.refl _, fun h => s.symm h, fun h₁ h₂ => s.trans h₁ h₂⟩ }
  invFun s :=
    { r := fun x y => s.r (e x) (e y)
      iseqv := ⟨fun _ => s.refl _, fun h => s.symm h, fun h₁ h₂ => s.trans h₁ h₂⟩ }
  left_inv s := by
    ext x y
    change s.r (e.symm (e x)) (e.symm (e y)) ↔ s.r x y
    simp
  right_inv s := by
    ext x y
    change s.r (e (e.symm x)) (e (e.symm y)) ↔ s.r x y
    simp

private theorem card_quotient_setoidEquiv {α β : Type*} (e : α ≃ β) (s : Setoid α) :
    Nat.card (Quotient (setoidEquiv e s)) = Nat.card (Quotient s) := by
  refine Nat.card_congr
    { toFun := Quotient.lift (fun b => Quotient.mk s (e.symm b)) (fun _ _ h => Quotient.sound h)
      invFun := Quotient.lift (fun a => Quotient.mk (setoidEquiv e s) (e a))
        (fun _ _ h => Quotient.sound (by
          change s.r (e.symm (e _)) (e.symm (e _))
          simpa using h))
      left_inv := fun q => Quotient.inductionOn q fun b => by simp
      right_inv := fun q => Quotient.inductionOn q fun a => by simp }

/-- Core partition-lattice Möbius sum over all partitions of `Fin n`: equals `1` if `n ≤ 1`
and `0` if `n ≥ 2`. -/
theorem sum_mobiusBlockWeight_fin :
    ∀ n : ℕ, ∑ s : Setoid (Fin n), mobiusBlockWeight (Nat.card (Quotient s)) =
      if n ≤ 1 then 1 else 0
  | 0 => by
    classical
    have huniq : Unique (Setoid (Fin 0)) :=
      { default := ⊤
        uniq := fun s => by ext a; exact Fin.elim0 a }
    rw [Finset.sum_eq_single (default : Setoid (Fin 0))]
    · have h0 : Nat.card (Quotient (default : Setoid (Fin 0))) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun q => Quotient.inductionOn q Fin.elim0⟩)
      rw [h0]
      simp [mobiusBlockWeight]
    · intro s _ hs; exact absurd (huniq.uniq s) hs
    · intro h; exact absurd (Finset.mem_univ _) h
  | 1 => by
    classical
    have huniq : Unique (Setoid (Fin 1)) :=
      { default := ⊤
        uniq := fun s => by
          ext a b
          have : a = b := Subsingleton.elim a b
          subst this
          simp }
    rw [Finset.sum_eq_single (default : Setoid (Fin 1))]
    · have h1 : Nat.card (Quotient (default : Setoid (Fin 1))) = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ 0⟩⟩
        induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y =>
            have : x = y := Subsingleton.elim x y
            subst this
            rfl
      rw [h1]
      simp [mobiusBlockWeight]
    · intro s _ hs; exact absurd (huniq.uniq s) hs
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 2 => by
    classical
    let e : Option (Fin (n + 1)) ≃ Fin (n + 2) := (finSuccEquiv (n + 1)).symm
    have hsum :
        ∑ s : Setoid (Fin (n + 2)), mobiusBlockWeight (Nat.card (Quotient s)) =
          ∑ t : Setoid (Option (Fin (n + 1))), mobiusBlockWeight (Nat.card (Quotient t)) := by
      refine Fintype.sum_equiv (setoidEquiv e).symm _ _ fun s => ?_
      rw [← card_quotient_setoidEquiv e ((setoidEquiv e).symm s), Equiv.apply_symm_apply]
    rw [hsum]
    simp only [show ¬(n + 2 ≤ 1) by omega, ↓reduceIte]
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrictOption)
      (t := (Finset.univ : Finset (Setoid (Fin (n + 1))))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hfib :
        ∑ t ∈ Finset.univ.filter (fun t : Setoid (Option (Fin (n + 1))) =>
            restrictOption t = s),
          mobiusBlockWeight (Nat.card (Quotient t)) =
          ∑ o : Option (Quotient s),
            mobiusBlockWeight (Nat.card (Quotient ((setoidOptionFiberEquiv s).symm o).1)) := by
      refine Finset.sum_nbij' (fun t => if h : restrictOption t = s then
          setoidOptionFiberEquiv s ⟨t, h⟩ else none)
        (fun o => ((setoidOptionFiberEquiv s).symm o).1) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro o _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((setoidOptionFiberEquiv s).symm o).2
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [ht]
      · intro o _
        have h2 := ((setoidOptionFiberEquiv s).symm o).2
        simp [h2]
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [ht]
    rw [hfib, Fintype.sum_option]
    have hnone : ((setoidOptionFiberEquiv s).symm none).1 = extendSingleton s := rfl
    have hsome : ∀ q : Quotient s,
        ((setoidOptionFiberEquiv s).symm (some q)).1 = extendIntoBlock s q := fun _ => rfl
    simp only [hnone, hsome, card_quotient_extendSingleton, card_quotient_extendIntoBlock,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hpos : 1 ≤ Nat.card (Quotient s) := by
      have : Nonempty (Quotient s) := ⟨Quotient.mk s 0⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
    exact mobiusBlockWeight_step hpos

/-- Partition-lattice Möbius sum over any finite type `α`: equals `1` iff `Fintype.card α ≤ 1`. -/
theorem sum_mobiusBlockWeight_fintype {α : Type*} [Fintype α] :
    ∑ s : Setoid α, mobiusBlockWeight (Nat.card (Quotient s)) =
      if Fintype.card α ≤ 1 then 1 else 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← sum_mobiusBlockWeight_fin (Fintype.card α)]
  exact Fintype.sum_equiv (setoidEquiv e) _ _ fun s => by rw [card_quotient_setoidEquiv]

/-- The sub-blocks of `ρ` contained in a block `b : Quotient σ` when `ρ ≤ σ`. -/
@[expose]
def subBlocks {α : Type*} {ρ σ : Setoid α} (h : ρ ≤ σ) (b : Quotient σ) : Set (Quotient ρ) :=
  {a : Quotient ρ | Quotient.lift (Quotient.mk σ) (fun _ _ hab => Quotient.sound (h hab)) a = b}

/-- The Möbius function `μ(ρ, σ)` on the partition lattice `Setoid α`. -/
@[expose]
noncomputable def setoidMobius {α : Type*} [Fintype α] (ρ σ : Setoid α) : ℤ := by
  classical
  exact if h : ρ ≤ σ then
    ∏ b : Quotient σ, mobiusBlockWeight (Nat.card (subBlocks h b))
  else 0

theorem setoidMobius_self {α : Type*} [Fintype α] (ρ : Setoid α) :
    setoidMobius ρ ρ = 1 := by
  classical
  simp only [setoidMobius, le_refl, ↓reduceDIte]
  refine Finset.prod_eq_one fun b _ => ?_
  have hcard : Nat.card (subBlocks (le_refl ρ) b) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩, ⟨⟨b, ?_⟩⟩⟩
    · have hx' : x = b := by
        induction x using Quotient.inductionOn with
        | _ a => exact hx
      have hy' : y = b := by
        induction y using Quotient.inductionOn with
        | _ a => exact hy
      exact hx'.trans hy'.symm
    · induction b using Quotient.inductionOn with
      | _ a => rfl
  rw [hcard]
  simp [mobiusBlockWeight]

theorem setoidMobius_top {α : Type*} [Fintype α] (ρ : Setoid α) :
    setoidMobius ρ ⊤ = mobiusBlockWeight (Nat.card (Quotient ρ)) := by
  classical
  have hle : ρ ≤ (⊤ : Setoid α) := fun _ _ _ => trivial
  simp only [setoidMobius, hle, ↓reduceDIte]
  rcases isEmpty_or_nonempty α with hE | hNE
  · have : IsEmpty (Quotient (⊤ : Setoid α)) := ⟨fun q => Quotient.inductionOn q hE.false⟩
    have : IsEmpty (Quotient ρ) := ⟨fun q => Quotient.inductionOn q hE.false⟩
    have h0 : Nat.card (Quotient ρ) = 0 := Nat.card_eq_zero.mpr (Or.inl this)
    rw [h0]
    simp [mobiusBlockWeight]
  · obtain ⟨a₀⟩ := hNE
    let q₀ : Quotient (⊤ : Setoid α) := Quotient.mk ⊤ a₀
    have huniq : ∀ b : Quotient (⊤ : Setoid α), b = q₀ :=
      fun q => Quotient.inductionOn q fun _ => Quotient.sound trivial
    rw [Finset.prod_eq_single q₀]
    · have heq : Nat.card (subBlocks hle q₀) = Nat.card (Quotient ρ) := by
        refine Nat.card_congr
          { toFun := Subtype.val
            invFun := fun a => ⟨a, huniq _⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq]
    · intro b _ hb; exact absurd (huniq b) hb
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Equivalence between the interval `[ρ, σ]` in `Setoid α` and tuples of partitions of the
sub-blocks `subBlocks h b` for `b : Quotient σ`. -/
private noncomputable def intervalEquivPiSetoid {α : Type*} {ρ σ : Setoid α} (h : ρ ≤ σ) :
    {τ : Setoid α // ρ ≤ τ ∧ τ ≤ σ} ≃ ((b : Quotient σ) → Setoid (subBlocks h b)) := by
  classical
  refine
    { toFun := fun ⟨τ, hρτ, _⟩ _ =>
        { r := fun x y =>
            Quotient.lift₂ (fun u v => τ.r u v)
              (fun _ _ _ _ hu hv => propext ⟨fun h1 => τ.trans (τ.symm (hρτ hu))
                (τ.trans h1 (hρτ hv)), fun h2 => τ.trans (hρτ hu) (τ.trans h2 (τ.symm (hρτ hv)))⟩)
              x.1 y.1
          iseqv :=
            ⟨fun x => Quotient.inductionOn x.1 fun u => τ.refl u,
             fun {x y} hxy => Quotient.inductionOn₂ x.1 y.1 (fun _ _ h' => τ.symm h') hxy,
             fun {x y z} hxy hyz =>
               Quotient.inductionOn₃ x.1 y.1 z.1 (fun _ _ _ h1 h2 => τ.trans h1 h2) hxy hyz⟩ }
      invFun := fun f =>
        ⟨{ r := fun u v =>
             ∃ (b : Quotient σ) (hu : Quotient.mk σ u = b) (hv : Quotient.mk σ v = b),
               (f b).r ⟨Quotient.mk ρ u, hu⟩ ⟨Quotient.mk ρ v, hv⟩
           iseqv :=
             ⟨fun u => ⟨Quotient.mk σ u, rfl, rfl, (f (Quotient.mk σ u)).refl _⟩,
              fun {u v} ⟨b, hu, hv, hf⟩ => ⟨b, hv, hu, (f b).symm hf⟩,
              fun {u v w} ⟨b₁, hu, hv₁, hf₁⟩ ⟨b₂, hv₂, hw, hf₂⟩ => by
                have hb : b₁ = b₂ := hv₁.symm.trans hv₂
                subst hb
                exact ⟨b₁, hu, hw, (f b₁).trans hf₁ hf₂⟩⟩ },
         fun {u v} huv => ⟨Quotient.mk σ u, rfl, (Quotient.sound (h huv)).symm, by
           have heq : (⟨Quotient.mk ρ u, rfl⟩ : subBlocks h (Quotient.mk σ u)) =
               ⟨Quotient.mk ρ v, (Quotient.sound (h huv)).symm⟩ :=
             Subtype.ext (Quotient.sound huv)
           rw [heq]⟩,
         fun {u v} ⟨_, hu, hv, _⟩ => Quotient.exact (hu.trans hv.symm)⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨τ, hρτ, hτσ⟩
    apply Subtype.ext
    ext u v
    constructor
    · rintro ⟨_, _, _, hτ⟩; exact hτ
    · intro hτ
      exact ⟨Quotient.mk σ u, rfl, (Quotient.sound (hτσ hτ)).symm, hτ⟩
  · intro f
    funext b
    ext ⟨x, hx⟩ ⟨y, hy⟩
    induction x using Quotient.inductionOn with
    | _ u =>
      induction y using Quotient.inductionOn with
      | _ v =>
        change (∃ b' : Quotient σ, ∃ (hu : Quotient.mk σ u = b') (hv : Quotient.mk σ v = b'),
          (f b').r ⟨Quotient.mk ρ u, hu⟩ ⟨Quotient.mk ρ v, hv⟩) ↔
          (f b).r ⟨Quotient.mk ρ u, hx⟩ ⟨Quotient.mk ρ v, hy⟩
        constructor
        · rintro ⟨b', hu, hv, hf⟩
          have hb : b' = b := hu.symm.trans hx
          subst hb
          exact hf
        · intro hf
          exact ⟨b, hx, hy, hf⟩

/-- **Partition-lattice Möbius inversion (left)**: `∑_{ρ ≤ τ ≤ σ} μ(τ, σ) = [ρ = σ]`. -/
theorem sum_setoidMobius_left {α : Type*} [Fintype α] (ρ σ : Setoid α) (h : ρ ≤ σ) :
    ∑ τ : Setoid α, (@ite ℤ (ρ ≤ τ ∧ τ ≤ σ)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (setoidMobius τ σ) 0) =
      @ite ℤ (ρ = σ) (Classical.propDecidable _) 1 0 := by
  classical
  have hcard_eq : ∀ (x : {τ : Setoid α // ρ ≤ τ ∧ τ ≤ σ}) (b : Quotient σ),
      Nat.card (subBlocks x.2.2 b) =
        Nat.card (Quotient (intervalEquivPiSetoid h x b)) := by
    rintro ⟨τ, hρτ, hτσ⟩ b
    let toF : subBlocks hτσ b → Quotient (intervalEquivPiSetoid h ⟨τ, hρτ, hτσ⟩ b) :=
      fun ⟨q, hq⟩ =>
        Quotient.mk (intervalEquivPiSetoid h ⟨τ, hρτ, hτσ⟩ b)
          ⟨Quotient.mk ρ q.out, by
            change Quotient.mk σ q.out = b
            have hqout : Quotient.mk τ q.out = q := Quotient.out_eq q
            have hq' : Quotient.lift (Quotient.mk σ) (fun _ _ hab => Quotient.sound (hτσ hab))
                (Quotient.mk τ q.out) = b := by rw [hqout]; exact hq
            exact hq'⟩
    let invF : Quotient (intervalEquivPiSetoid h ⟨τ, hρτ, hτσ⟩ b) → subBlocks hτσ b :=
      Quotient.lift (fun ⟨q, hq⟩ =>
          ⟨Quotient.lift (Quotient.mk τ) (fun _ _ h' => Quotient.sound (hρτ h')) q, by
            induction q using Quotient.inductionOn with
            | _ u => exact hq⟩)
        (by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          induction x using Quotient.inductionOn with
          | _ u =>
            induction y using Quotient.inductionOn with
            | _ v => exact Subtype.ext (Quotient.sound hxy))
    refine Nat.card_congr
      { toFun := toF
        invFun := invF
        left_inv := by
          rintro ⟨q, hq⟩
          exact Subtype.ext (Quotient.out_eq q)
        right_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ x =>
            rcases x with ⟨q', hq'⟩
            induction q' using Quotient.inductionOn with
            | _ u =>
              apply Quotient.sound
              change τ.r (Quotient.mk τ u).out u
              exact Quotient.exact (Quotient.out_eq (Quotient.mk τ u)) }
  have hsum1 :
      ∑ τ : Setoid α, (if ρ ≤ τ ∧ τ ≤ σ then setoidMobius τ σ else 0) =
        ∑ x : {τ : Setoid α // ρ ≤ τ ∧ τ ≤ σ},
          ∏ b : Quotient σ,
            mobiusBlockWeight (Nat.card (Quotient (intervalEquivPiSetoid h x b))) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun τ => if hτ : ρ ≤ τ ∧ τ ≤ σ then ⟨τ, hτ⟩ else ⟨ρ, le_rfl, h⟩)
      Subtype.val ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x _; simp [x.2]
    · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ; simp [hτ]
    · intro x _; simp [x.2]
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rw [dite_eq_left_of_eq_true (eq_true hτ)]
      simp only [setoidMobius, hτ.2, ↓reduceDIte]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [hcard_eq ⟨τ, hτ⟩ b]
  rw [hsum1]
  rw [Fintype.sum_equiv (intervalEquivPiSetoid h) _
    (fun f => ∏ b : Quotient σ, mobiusBlockWeight (Nat.card (Quotient (f b)))) (fun _ => rfl)]
  rw [← Fintype.prod_sum (fun (_ : Quotient σ) s => mobiusBlockWeight (Nat.card (Quotient s)))]
  have hinner : ∀ b : Quotient σ,
      ∑ s : Setoid (subBlocks h b), mobiusBlockWeight (Nat.card (Quotient s)) =
        if Fintype.card (subBlocks h b) ≤ 1 then 1 else 0 := fun _ =>
    sum_mobiusBlockWeight_fintype
  simp_rw [hinner]
  split_ifs with hρσ
  · subst hρσ
    refine Finset.prod_eq_one fun b _ => ?_
    have hle1 : Fintype.card (subBlocks h b) ≤ 1 := by
      rw [← Nat.card_eq_fintype_card]
      have : Nat.card (subBlocks h b) = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩, ⟨⟨b, ?_⟩⟩⟩
        · induction x using Quotient.inductionOn with
          | _ u =>
            induction y using Quotient.inductionOn with
            | _ v => exact hx.trans hy.symm
        · induction b using Quotient.inductionOn with
          | _ u => rfl
      omega
    simp only [hle1, ↓reduceIte]
  · have hex : ∃ b : Quotient σ, ¬(Fintype.card (subBlocks h b) ≤ 1) := by
      by_contra hall
      push Not at hall
      apply hρσ
      apply le_antisymm h
      intro u v huv
      let b := Quotient.mk σ u
      have hcard := hall b
      have hsub : Subsingleton (subBlocks h b) :=
        Fintype.card_le_one_iff_subsingleton.mp hcard
      have hu : (⟨Quotient.mk ρ u, rfl⟩ : subBlocks h b) =
          ⟨Quotient.mk ρ v, (Quotient.sound huv).symm⟩ :=
        Subsingleton.elim _ _
      exact Quotient.exact (congrArg Subtype.val hu)
    obtain ⟨b₀, hb₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp only [hb₀, ↓reduceIte])

/-- **Partition-lattice Möbius inversion (right)**: `∑_{ρ ≤ τ ≤ σ} μ(ρ, τ) = [ρ = σ]`. -/
theorem sum_setoidMobius_right {α : Type*} [Fintype α] (ρ σ : Setoid α) (h : ρ ≤ σ) :
    ∑ τ : Setoid α, (@ite ℤ (ρ ≤ τ ∧ τ ≤ σ)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (setoidMobius ρ τ) 0) =
      @ite ℤ (ρ = σ) (Classical.propDecidable _) 1 0 := by
  classical
  have hmain : ∀ n : ℕ, ∀ (a b : Setoid α), a ≤ b →
      (Finset.univ.filter (fun t : Setoid α => a ≤ t ∧ t ≤ b)).card = n →
      ∑ t : Setoid α, (if a ≤ t ∧ t ≤ b then setoidMobius a t else 0) =
        if a = b then 1 else 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hab hcard
      by_cases heq : a = b
      · subst heq
        rw [Finset.sum_eq_single a]
        · simp [setoidMobius_self]
        · intro t _ hta
          have : ¬(a ≤ t ∧ t ≤ a) := fun ⟨h1, h2⟩ => hta (le_antisymm h2 h1)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      · simp only [heq, ↓reduceIte]
        have hord1 :
            ∑ x : Setoid α, ∑ y : Setoid α,
              (if a ≤ x ∧ x ≤ y ∧ y ≤ b then setoidMobius a x * setoidMobius y b else 0) =
              setoidMobius a b := by
          have hstep : ∀ x : Setoid α,
              ∑ y : Setoid α,
                (if a ≤ x ∧ x ≤ y ∧ y ≤ b then setoidMobius a x * setoidMobius y b else 0) =
                if a ≤ x ∧ x = b then setoidMobius a x else 0 := by
            intro x
            by_cases hax : a ≤ x
            · by_cases hxb : x ≤ b
              · have h1 :
                    ∑ y : Setoid α,
                      (if a ≤ x ∧ x ≤ y ∧ y ≤ b then setoidMobius a x * setoidMobius y b else 0) =
                      setoidMobius a x *
                        ∑ y : Setoid α, (if x ≤ y ∧ y ≤ b then setoidMobius y b else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  simp only [hax, true_and]
                  split_ifs <;> ring
                rw [h1, sum_setoidMobius_left x b hxb]
                by_cases hxe : x = b
                · subst hxe; simp [hax]
                · simp [hxe]
              · have hne : x ≠ b := fun h' => hxb (h' ▸ le_rfl)
                simp only [hax, hne, and_false, ↓reduceIte]
                refine Finset.sum_eq_zero fun y _ => ?_
                have hneg : ¬(x ≤ y ∧ y ≤ b) := fun ⟨h1, h2⟩ => hxb (h1.trans h2)
                simp only [hneg, and_false, ↓reduceIte]
            · simp only [hax, false_and, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hstep]
          rw [Finset.sum_eq_single b]
          · simp [hab]
          · intro x _ hxb; simp [hxb]
          · intro h; exact absurd (Finset.mem_univ b) h
        have hord2 :
            ∑ y : Setoid α, ∑ x : Setoid α,
              (if a ≤ x ∧ x ≤ y ∧ y ≤ b then setoidMobius a x * setoidMobius y b else 0) =
              (∑ t : Setoid α, (if a ≤ t ∧ t ≤ b then setoidMobius a t else 0)) +
                setoidMobius a b := by
          have hstep : ∀ y : Setoid α,
              ∑ x : Setoid α,
                (if a ≤ x ∧ x ≤ y ∧ y ≤ b then setoidMobius a x * setoidMobius y b else 0) =
                if y = b then
                  ∑ t : Setoid α, (if a ≤ t ∧ t ≤ b then setoidMobius a t else 0)
                else if y = a then setoidMobius a b else 0 := by
            intro y
            by_cases hyb : y = b
            · subst hyb
              simp only [↓reduceIte, setoidMobius_self, mul_one]
              refine Finset.sum_congr rfl fun x _ => ?_
              simp
            · simp only [hyb, ↓reduceIte]
              by_cases hay : a ≤ y ∧ y ≤ b
              · have h1 :
                    ∑ x : Setoid α,
                      (if a ≤ x ∧ x ≤ y ∧ y ≤ b then setoidMobius a x * setoidMobius y b else 0) =
                      (∑ x : Setoid α, (if a ≤ x ∧ x ≤ y then setoidMobius a x else 0)) *
                        setoidMobius y b := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  simp only [hay.2, and_true]
                  split_ifs <;> ring
                rw [h1]
                have hlt :
                    (Finset.univ.filter (fun t : Setoid α => a ≤ t ∧ t ≤ y)).card < n := by
                  rw [← hcard]
                  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
                  · intro t ht
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                    exact ⟨ht.1, ht.2.trans hay.2⟩
                  · intro heqS
                    have hbmem : b ∈ Finset.univ.filter (fun t : Setoid α => a ≤ t ∧ t ≤ b) := by
                      simp [hab]
                    rw [← heqS] at hbmem
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbmem
                    exact hyb (le_antisymm hay.2 hbmem.2)
                rw [ih _ hlt a y hay.1 rfl]
                by_cases hya : y = a
                · subst hya; simp
                · have hne' : a ≠ y := fun h' => hya h'.symm
                  simp [hya, hne']
              · have hya : y ≠ a := fun h' => hay ⟨h' ▸ le_rfl, h' ▸ hab⟩
                simp only [hya, ↓reduceIte]
                refine Finset.sum_eq_zero fun x _ => ?_
                have hneg : ¬(a ≤ x ∧ x ≤ y ∧ y ≤ b) := fun ⟨h1, h2, h3⟩ => hay ⟨h1.trans h2, h3⟩
                simp only [hneg, ↓reduceIte]
          have hsplit :
              ∑ y : Setoid α,
                (if y = b then ∑ t : Setoid α, (if a ≤ t ∧ t ≤ b then setoidMobius a t else 0)
                 else if y = a then setoidMobius a b else 0) =
              (∑ t : Setoid α, (if a ≤ t ∧ t ≤ b then setoidMobius a t else 0)) +
                setoidMobius a b := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
            simp only [↓reduceIte]
            congr 1
            rw [Finset.sum_eq_single a]
            · simp [heq]
            · intro y hy hya
              have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
              simp [hyb, hya]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨heq, Finset.mem_univ a⟩) h
          exact (Finset.sum_congr rfl fun y _ => hstep y).trans hsplit
        rw [Finset.sum_comm] at hord1
        linarith
  exact hmain _ ρ σ h rfl

end PartitionMobius

/-! ### Product Möbius Inversion on the Fracture Poset -/

section FractureMobius

variable {V : Type*} [Fintype V]

/-- Equivalence between `Fracture Q` and the product of partition lattices on incident edges. -/
@[expose]
def fractureEquivPi (Q : SimpleGraph V) :
    Fracture Q ≃ ((v : V) → Setoid (IncidentEdge Q v)) where
  toFun ρ := ρ.rel
  invFun r := ⟨r⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeFracture (Q : SimpleGraph V) : Fintype (Fracture Q) := by
  classical
  exact Fintype.ofEquiv _ (fractureEquivPi Q).symm

/-- The Möbius function `μ(ρ, σ) = ∏_{v ∈ V} μ_Π(ρ_v, σ_v)` on the fracture poset. -/
@[expose]
noncomputable def fractureMobius {Q : SimpleGraph V} (ρ σ : Fracture Q) : ℤ := by
  classical
  exact ∏ v : V, setoidMobius (ρ.rel v) (σ.rel v)

theorem fractureMobius_self {Q : SimpleGraph V} (ρ : Fracture Q) :
    fractureMobius ρ ρ = 1 := by
  classical
  simp [fractureMobius, setoidMobius_self]

theorem fractureMobius_top {Q : SimpleGraph V} (ρ : Fracture Q) :
    fractureMobius ρ (Fracture.top Q) = ρ.mobiusTop := by
  classical
  simp only [fractureMobius, Fracture.top_def, Fracture.mobiusTop_def, Fracture.numBlocks_def,
    setoidMobius_top, mobiusBlockWeight]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h0 : Nat.card (Quotient (ρ.rel v)) = 0 <;> simp

/-- Left Möbius inversion on the fracture lattice: `∑_{ρ ≤ τ ≤ σ} μ(τ, σ) = [ρ = σ]`. -/
theorem sum_fractureMobius_left {Q : SimpleGraph V} (ρ σ : Fracture Q) (h : ρ ≤ σ) :
    ∑ τ : Fracture Q,
        (@ite ℤ (ρ ≤ τ ∧ τ ≤ σ)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (fractureMobius τ σ) 0) =
      @ite ℤ (ρ = σ) (Classical.propDecidable _) 1 0 := by
  classical
  have hterm : ∀ τ : Fracture Q,
      (if ρ ≤ τ ∧ τ ≤ σ then fractureMobius τ σ else 0) =
        ∏ v : V,
          (if ρ.rel v ≤ τ.rel v ∧ τ.rel v ≤ σ.rel v then
            setoidMobius (τ.rel v) (σ.rel v) else 0) := by
    intro τ
    by_cases hf : ρ ≤ τ ∧ τ ≤ σ
    · simp only [hf, and_true, ↓reduceIte, fractureMobius]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hv : ρ.rel v ≤ τ.rel v ∧ τ.rel v ≤ σ.rel v := ⟨hf.1 v, hf.2 v⟩
      simp only [hv, and_true, ↓reduceIte]
    · simp only [hf, ↓reduceIte]
      have hex : ∃ v : V, ¬(ρ.rel v ≤ τ.rel v ∧ τ.rel v ≤ σ.rel v) := by
        by_contra hall
        push Not at hall
        exact hf ⟨fun v => (hall v).1, fun v => (hall v).2⟩
      obtain ⟨v₀, hv₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp only [hv₀, ↓reduceIte])).symm
  have hsum :
      ∑ τ : Fracture Q, (if ρ ≤ τ ∧ τ ≤ σ then fractureMobius τ σ else 0) =
        ∑ f : (v : V) → Setoid (IncidentEdge Q v),
          ∏ v : V, (if ρ.rel v ≤ f v ∧ f v ≤ σ.rel v then setoidMobius (f v) (σ.rel v) else 0) :=
    Fintype.sum_equiv (fractureEquivPi Q) _ _ hterm
  rw [hsum, ← Fintype.prod_sum (fun v s =>
    if ρ.rel v ≤ s ∧ s ≤ σ.rel v then setoidMobius s (σ.rel v) else 0)]
  have hinner : ∀ v : V,
      ∑ s : Setoid (IncidentEdge Q v),
        (if ρ.rel v ≤ s ∧ s ≤ σ.rel v then setoidMobius s (σ.rel v) else 0) =
        if ρ.rel v = σ.rel v then 1 else 0 := fun v =>
    sum_setoidMobius_left (ρ.rel v) (σ.rel v) (h v)
  simp_rw [hinner]
  by_cases hρσ : ρ = σ
  · subst hρσ; simp
  · simp only [hρσ, ↓reduceIte]
    have hex : ∃ v : V, ρ.rel v ≠ σ.rel v := by
      by_contra hall
      push Not at hall
      exact hρσ (Fracture.ext (funext hall))
    obtain ⟨v₀, hv₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp only [hv₀, ↓reduceIte])

/-- Right Möbius inversion on the fracture lattice: `∑_{ρ ≤ τ ≤ σ} μ(ρ, τ) = [ρ = σ]`. -/
theorem sum_fractureMobius_right {Q : SimpleGraph V} (ρ σ : Fracture Q) (h : ρ ≤ σ) :
    ∑ τ : Fracture Q,
        (@ite ℤ (ρ ≤ τ ∧ τ ≤ σ)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (fractureMobius ρ τ) 0) =
      @ite ℤ (ρ = σ) (Classical.propDecidable _) 1 0 := by
  classical
  have hterm : ∀ τ : Fracture Q,
      (if ρ ≤ τ ∧ τ ≤ σ then fractureMobius ρ τ else 0) =
        ∏ v : V,
          (if ρ.rel v ≤ τ.rel v ∧ τ.rel v ≤ σ.rel v then
            setoidMobius (ρ.rel v) (τ.rel v) else 0) := by
    intro τ
    by_cases hf : ρ ≤ τ ∧ τ ≤ σ
    · simp only [hf, and_true, ↓reduceIte, fractureMobius]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hv : ρ.rel v ≤ τ.rel v ∧ τ.rel v ≤ σ.rel v := ⟨hf.1 v, hf.2 v⟩
      simp only [hv, and_true, ↓reduceIte]
    · simp only [hf, ↓reduceIte]
      have hex : ∃ v : V, ¬(ρ.rel v ≤ τ.rel v ∧ τ.rel v ≤ σ.rel v) := by
        by_contra hall
        push Not at hall
        exact hf ⟨fun v => (hall v).1, fun v => (hall v).2⟩
      obtain ⟨v₀, hv₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp only [hv₀, ↓reduceIte])).symm
  have hsum :
      ∑ τ : Fracture Q, (if ρ ≤ τ ∧ τ ≤ σ then fractureMobius ρ τ else 0) =
        ∑ f : (v : V) → Setoid (IncidentEdge Q v),
          ∏ v : V, (if ρ.rel v ≤ f v ∧ f v ≤ σ.rel v then setoidMobius (ρ.rel v) (f v) else 0) :=
    Fintype.sum_equiv (fractureEquivPi Q) _ _ hterm
  rw [hsum, ← Fintype.prod_sum (fun v s =>
    if ρ.rel v ≤ s ∧ s ≤ σ.rel v then setoidMobius (ρ.rel v) s else 0)]
  have hinner : ∀ v : V,
      ∑ s : Setoid (IncidentEdge Q v),
        (if ρ.rel v ≤ s ∧ s ≤ σ.rel v then setoidMobius (ρ.rel v) s else 0) =
        if ρ.rel v = σ.rel v then 1 else 0 := fun v =>
    sum_setoidMobius_right (ρ.rel v) (σ.rel v) (h v)
  simp_rw [hinner]
  by_cases hρσ : ρ = σ
  · subst hρσ; simp
  · simp only [hρσ, ↓reduceIte]
    have hex : ∃ v : V, ρ.rel v ≠ σ.rel v := by
      by_contra hall
      push Not at hall
      exact hρσ (Fracture.ext (funext hall))
    obtain ⟨v₀, hv₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp only [hv₀, ↓reduceIte])

end FractureMobius

end Papers.arxiv_2301_01696
