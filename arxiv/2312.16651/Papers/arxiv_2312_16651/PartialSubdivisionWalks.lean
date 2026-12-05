module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.HColored

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Walk Splicing, the Flower Lemma, and Ray Extraction in Partial $H$-Subdivisions

This module formalizes the kernel theorem for infinite quasi-transitive digraphs, $H$-walk
splicing at subdivided arcs, the Flower Lemma, and asymmetric ray extraction from Section 2 of
`arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I. Hoekstra-Mendoza,
Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16651.hasKernel_of_quasiTrans_of_noAsymRay`,
  `Papers.arxiv_2312_16651.hasKernel_of_isTrans_of_noAsymRay`
- `Papers.arxiv_2312_16651.getLast?_append_cons`,
  `Papers.arxiv_2312_16651.exists_init_penult_of_isHWalkFromTo`,
  `Papers.arxiv_2312_16651.exists_second_tail_of_isHWalkFromTo`,
  `Papers.arxiv_2312_16651.isHColorChain_cons_cons_iff`
- `Papers.arxiv_2312_16651.PartialHSubdivision.isHWalkFromTo_append_tail_of_inr`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.hReach_trans_inr`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.not_hasInfiniteOutwardPath`
- `Papers.arxiv_2312_16651.flower_lemma`
- `Papers.arxiv_2312_16651.PartialHSubdivision.finite_walk_mem_of_asym_seq`,
  `Papers.arxiv_2312_16651.PartialHSubdivision.hasInfiniteOutwardPath_of_asym_seq`

## Source correspondence

- `\label{1}` (lines 856–858): `hasKernel_of_quasiTrans_of_noAsymRay`,
  `hasKernel_of_isTrans_of_noAsymRay`.
- `\label{2}` (lines 865–878): `PartialHSubdivision.isHWalkFromTo_append_tail_of_inr`,
  `PartialHSubdivision.hReach_trans_inr`.
- `\label{3}` (lines 880–897): `PartialHSubdivision.not_hasInfiniteOutwardPath`.
- `\label{4}` (lines 899–908): `flower_lemma`.
- `\label{6}` (lines 1016–1018): `PartialHSubdivision.finite_walk_mem_of_asym_seq`.
- `\label{7}` (lines 1020–1074): `PartialHSubdivision.hasInfiniteOutwardPath_of_asym_seq`.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Section 1: Kernels in Infinite Quasi-Transitive Digraphs Without Asymmetric Rays -/

section TransitiveNoAsymRay
variable {V : Type*}

private lemma wellFounded_of_no_descending_chain {α : Type*} {r : α → α → Prop}
    (hno : ¬ ∃ g : ℕ → α, ∀ n : ℕ, r (g (n + 1)) (g n)) : WellFounded r := by
  classical
  refine ⟨fun x₀ ↦ by_contra fun hx₀ ↦ ?_⟩
  have hstep : ∀ z : {x : α // ¬ Acc r x}, ∃ w : {x : α // ¬ Acc r x}, r w.1 z.1 := by
    rintro ⟨x, hx⟩; by_contra hall; push Not at hall
    exact hx (Acc.intro x fun y hyx ↦ of_not_not fun hny ↦ hall ⟨y, hny⟩ hyx)
  choose next hnext using hstep
  let seq : ℕ → {x : α // ¬ Acc r x} := fun n ↦ Nat.rec ⟨x₀, hx₀⟩ (fun _ z ↦ next z) n
  exact hno ⟨fun n ↦ (seq n).1, fun n ↦ hnext (seq n)⟩

/-- **Rojas-Monroy–Villarreal-Valdés theorem (quasi-transitive form)**: every (possibly infinite)
loopless quasi-transitive digraph `D` in which every infinite outward path contains at least one
symmetric arc admits a kernel. -/
theorem hasKernel_of_quasiTrans_of_noAsymRay {D : Digraph V} (hloop : D.IsLoopless)
    (hqtrans : ∀ ⦃a b c : V⦄, a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c)
    (hnoRay : ¬ ∃ f : ℕ → V, Function.Injective f ∧
      ∀ n : ℕ, D.Adj (f n) (f (n + 1)) ∧ ¬ D.Adj (f (n + 1)) (f n)) : HasKernel D := by
  classical
  let asym : V → V → Prop := fun u v ↦ D.Adj u v ∧ ¬ D.Adj v u
  have hasym_trans : ∀ {u v w : V}, asym u v → asym v w → asym u w := fun huv hvw ↦
    ⟨hqtrans (fun h ↦ huv.2 (h ▸ hvw.1)) huv.1 hvw.1,
      fun hwu ↦ huv.2 (hqtrans (hloop.ne_of_adj huv.1).symm hvw.1 hwu)⟩
  let symmRel : V → V → Prop := fun u v ↦ u = v ∨ (D.Adj u v ∧ D.Adj v u)
  let s : Setoid V :=
    ⟨symmRel, fun _ ↦ Or.inl rfl,
      fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩,
      fun {a _ c} hab hbc ↦ by
        rcases hab with rfl | ⟨hab₁, hab₂⟩; · exact hbc
        rcases hbc with rfl | ⟨hbc₁, hbc₂⟩; · exact Or.inr ⟨hab₁, hab₂⟩
        exact if hac : a = c then Or.inl hac
          else Or.inr ⟨hqtrans hac hab₁ hbc₁, hqtrans (Ne.symm hac) hbc₂ hab₂⟩⟩
  have hasym_r : ∀ {u v v' : V}, asym u v → symmRel v v' → asym u v' := by
    rintro u v v' huv (rfl | ⟨h1, _⟩); · exact huv
    exact ⟨hqtrans (fun h ↦ huv.2 (h ▸ h1)) huv.1 h1,
      fun h2 ↦ huv.2 (hqtrans (hloop.ne_of_adj huv.1).symm h1 h2)⟩
  have hasym_l : ∀ {u u' v : V}, symmRel u u' → asym u v → asym u' v := by
    rintro u u' v (rfl | ⟨_, h2⟩) huv; · exact huv
    exact ⟨hqtrans (fun h ↦ huv.2 (h ▸ h2)) h2 huv.1,
      fun h1 ↦ huv.2 (hqtrans (hloop.ne_of_adj huv.1).symm h1 h2)⟩
  let qRel : Quotient s → Quotient s → Prop := Quotient.lift₂ asym fun _ _ _ _ ha hb ↦
    propext ⟨fun h ↦ hasym_l ha (hasym_r h hb),
      fun h ↦ hasym_l (s.symm ha) (hasym_r h (s.symm hb))⟩
  have hwf : WellFounded (fun q₁ q₂ : Quotient s ↦ qRel q₂ q₁) :=
    wellFounded_of_no_descending_chain fun ⟨g, hg⟩ ↦ by
      let f : ℕ → V := fun n ↦ (g n).out
      have hf_step : ∀ n : ℕ, asym (f n) (f (n + 1)) := fun n ↦ by
        have hq := hg n; rwa [← Quotient.out_eq (g n), ← Quotient.out_eq (g (n + 1))] at hq
      have hf_lt : ∀ {m n : ℕ}, m < n → asym (f m) (f n) := fun {m _} hlt ↦ by
        induction hlt with
        | refl => exact hf_step m
        | @step k _ ih => exact hasym_trans ih (hf_step k)
      refine hnoRay ⟨f, fun m n hmn ↦ ?_, hf_step⟩
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have h := hf_lt hlt; rw [hmn] at h; exact (h.2 h.1).elim
      · rfl
      · have h := hf_lt hgt; rw [← hmn] at h; exact (h.2 h.1).elim
  let stepFn : ∀ q : Quotient s, (∀ q' : Quotient s, qRel q q' → Prop) → Prop :=
    fun q ih ↦ ∀ (q' : Quotient s) (h : qRel q q'), ¬ ih q' h
  let inQ : Quotient s → Prop := hwf.fix stepFn
  have hinQ_iff : ∀ q : Quotient s, inQ q ↔ ∀ q' : Quotient s, qRel q q' → ¬ inQ q' := fun q ↦ by
    change hwf.fix stepFn q ↔ ∀ q' : Quotient s, qRel q q' → ¬ hwf.fix stepFn q'
    rw [hwf.fix_eq stepFn q]
  let K : Set V := {v : V | ∃ q : Quotient s, inQ q ∧ v = q.out}
  refine hasKernel_iff.mpr ⟨K, D.isKernelSet_iff_sdiff.mpr ⟨isIndepSet_of_forall ?_, ?_⟩⟩
  · rintro _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩ huv
    by_cases hvu : D.Adj q₂.out q₁.out
    · have hq_eq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound (Or.inr ⟨huv, hvu⟩)
      rw [hq_eq] at huv; exact hloop q₂.out huv
    · have hrel : qRel (Quotient.mk s q₁.out) (Quotient.mk s q₂.out) := ⟨huv, hvu⟩
      rw [Quotient.out_eq q₁, Quotient.out_eq q₂] at hrel
      exact (hinQ_iff q₁).mp hq₁ q₂ hrel hq₂
  · intro u huK
    let q : Quotient s := Quotient.mk s u
    by_cases hq : inQ q
    · exact (Quotient.exact (Quotient.out_eq q).symm).elim (fun heq ↦ (huK ⟨q, hq, heq⟩).elim)
        fun ⟨hadj, _⟩ ↦ ⟨q.out, ⟨q, hq, rfl⟩, hadj⟩
    · have hnot := mt (hinQ_iff q).mpr hq; push Not at hnot
      obtain ⟨q', hqq', hq'⟩ := hnot
      have hqq'' : qRel (Quotient.mk s u) (Quotient.mk s q'.out) := by rwa [Quotient.out_eq q']
      exact ⟨q'.out, ⟨q', hq', rfl⟩, hqq''.1⟩

/-- **Rojas-Monroy–Villarreal-Valdés theorem**: every (possibly infinite) loopless transitive
digraph `D` in which every infinite outward path contains at least one symmetric arc admits a
kernel. -/
theorem hasKernel_of_isTrans_of_noAsymRay {D : Digraph V} (hloop : D.IsLoopless)
    (htrans : IsTrans V D.Adj) (hnoRay : ¬ ∃ f : ℕ → V, Function.Injective f ∧
      ∀ n : ℕ, D.Adj (f n) (f (n + 1)) ∧ ¬ D.Adj (f (n + 1)) (f n)) : HasKernel D :=
  hasKernel_of_quasiTrans_of_noAsymRay hloop (fun _ _ _ _ hab hbc ↦ htrans.trans _ _ _ hab hbc)
    hnoRay

end TransitiveNoAsymRay

/-! ### Section 2: $H$-Walk Splicing, Concatenation at Subdivided Arcs, and Infinite Rays -/

section WalkHelpersAndLemmas2And3
variable {V C : Type*}

/-- Appending a non-empty suffix `x :: xs` to `M` preserves `getLast?`. -/
theorem getLast?_append_cons {α : Type*} (M : List α) (x : α) (xs : List α) :
    (M ++ x :: xs).getLast? = (x :: xs).getLast? := by
  induction M with | nil => rfl | cons _ tl ih => rcases tl with _ | ⟨_, _⟩ <;> [rfl; exact ih]

private lemma isChain_append_pair_adj {α : Type*} {r : α → α → Prop} {M : List α} {p b : α}
    (hch : (M ++ [p, b]).IsChain r) : r p b := by
  induction M with
  | nil => exact (List.isChain_cons_cons.mp hch).1
  | cons _ tl ih =>
    rcases tl with _ | ⟨_, _⟩
    · exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    · exact ih (List.isChain_cons_cons.mp hch).2

/-- Every $H$-walk `L` from `a` to `b` splits as `init ++ [p, b]` with `Dc.digraph.Adj p b`. -/
theorem exists_init_penult_of_isHWalkFromTo {W : Type*} {H : Digraph C}
    {Dc : HColoredDigraph W C} {L : List W} {a b : W} (hL : IsHWalkFromTo H Dc L a b) :
    ∃ (init : List W) (p : W), L = init ++ [p, b] ∧ (init ++ [p, b]).head? = some a ∧
      Dc.digraph.Adj p b := by
  obtain ⟨hw, hhead, hlast⟩ := isHWalkFromTo_iff.mp hL
  obtain ⟨hlen, hch, _⟩ := isHWalk_iff.mp hw
  have haux : ∀ M : List W, 2 ≤ M.length → M.getLast? = some b →
      ∃ (init : List W) (p : W), M = init ++ [p, b] := by
    intro M; induction M with
    | nil => intro h; simp at h
    | cons x rest ih =>
      rcases rest with _ | ⟨y, _ | ⟨z, tail⟩⟩
      · intro h; simp at h
      · intro _ hl; simp only [List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hl; exact ⟨[], x, hl ▸ rfl⟩
      · intro _ hl; obtain ⟨init, p, heq⟩ := ih (by simp) (by simpa using hl)
        exact ⟨x :: init, p, by simp [heq]⟩
  obtain ⟨init, p, heq⟩ := haux L hlen hlast
  exact ⟨init, p, heq, heq ▸ hhead, isChain_append_pair_adj (heq ▸ hch)⟩

/-- Every $H$-walk `L` from `b` to `c` decomposes as `b :: d :: rest` with last element `some c`. -/
theorem exists_second_tail_of_isHWalkFromTo {W : Type*} {H : Digraph C}
    {Dc : HColoredDigraph W C} {L : List W} {b c : W} (hL : IsHWalkFromTo H Dc L b c) :
    ∃ (d : W) (rest : List W), L = b :: d :: rest ∧ (b :: d :: rest).getLast? = some c := by
  obtain ⟨hw, hhead, hlast⟩ := isHWalkFromTo_iff.mp hL
  obtain ⟨hlen, _, _⟩ := isHWalk_iff.mp hw
  rcases L with _ | ⟨x, _ | ⟨d, rest⟩⟩ <;> [simp at hlen; simp at hlen; skip]
  simp only [List.head?_cons, Option.some.injEq] at hhead
  exact ⟨d, rest, hhead ▸ rfl, hhead ▸ hlast⟩

/-- Characterization of `IsHColorChain H col` on lists of the form `x :: y :: tl`. -/
theorem isHColorChain_cons_cons_iff {W : Type*} (H : Digraph C) (col : W → W → C)
    (x y : W) (tl : List W) : IsHColorChain H col (x :: y :: tl) ↔
      (∀ z ∈ tl.head?, H.Adj (col x y) (col y z)) ∧ IsHColorChain H col (y :: tl) := by
  rcases tl with _ | ⟨z, rest⟩ <;> simp

private lemma isHWalk_splice {W : Type*} {H : Digraph C} {Dc : HColoredDigraph W C}
    {init : List W} {p b d : W} {rest : List W} (h₁ : IsHWalk H Dc (init ++ [p, b]))
    (h₂ : IsHWalk H Dc (b :: d :: rest)) (hcol : H.Adj (Dc.color p b) (Dc.color b d)) :
    IsHWalk H Dc (init ++ p :: b :: d :: rest) := by
  induction init with
  | nil =>
    obtain ⟨_, hch₁, _⟩ := isHWalk_iff.mp h₁; obtain ⟨_, hch₂, hcol₂⟩ := isHWalk_iff.mp h₂
    exact isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr
      ⟨(List.isChain_cons_cons.mp hch₁).1, hch₂⟩,
      isHColorChain_cons_cons_cons H Dc.color p b d rest |>.mpr ⟨hcol, hcol₂⟩⟩
  | cons x xs ih =>
    obtain ⟨_, hch₁, hcol₁⟩ := isHWalk_iff.mp h₁
    rcases xs with _ | ⟨y, zs⟩
    · obtain ⟨hc₁, _⟩ := isHColorChain_cons_cons_iff H Dc.color x p [b] |>.mp hcol₁
      obtain ⟨_, hch_s, hcol_s⟩ := isHWalk_iff.mp (ih (isHWalk_iff.mpr
        ⟨by simp, (List.isChain_cons_cons.mp hch₁).2, isHColorChain_pair H Dc.color p b⟩))
      exact isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr
        ⟨(List.isChain_cons_cons.mp hch₁).1, hch_s⟩,
        isHColorChain_cons_cons_iff H Dc.color x p (b :: d :: rest) |>.mpr ⟨hc₁, hcol_s⟩⟩
    · change IsHColorChain H Dc.color (x :: y :: (zs ++ [p, b])) at hcol₁
      obtain ⟨hc₁, hc₂⟩ := isHColorChain_cons_cons_iff H Dc.color x y (zs ++ [p, b]) |>.mp hcol₁
      obtain ⟨_, hch_s, hcol_s⟩ := isHWalk_iff.mp (ih (isHWalk_iff.mpr
        ⟨by simp, (List.isChain_cons_cons.mp hch₁).2, hc₂⟩))
      exact isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr
        ⟨(List.isChain_cons_cons.mp hch₁).1, hch_s⟩, isHColorChain_cons_cons_iff H Dc.color x y
          (zs ++ p :: b :: d :: rest) |>.mpr ⟨by rcases zs <;> simpa using hc₁, hcol_s⟩⟩

private lemma split_isHWalkFromTo_interior {W : Type*} {H : Digraph C}
    {Dc : HColoredDigraph W C} {L : List W} {u v y : W}
    (hL : IsHWalkFromTo H Dc L u v) (hy : y ∈ L) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∃ (init : List W) (p d : W) (rest : List W), L = init ++ p :: y :: d :: rest ∧
      IsHWalkFromTo H Dc (init ++ [p, y]) u y ∧ IsHWalkFromTo H Dc (y :: d :: rest) y v ∧
      Dc.digraph.Adj y d ∧ H.Adj (Dc.color p y) (Dc.color y d) := by
  induction L generalizing u with
  | nil => simp at hy
  | cons x tail ih =>
    obtain ⟨hw, hhead, hlast⟩ := isHWalkFromTo_iff.mp hL
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hw
    rcases tail with _ | ⟨z, _ | ⟨w, tail₀⟩⟩
    · simp at hlen
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; exact (List.mem_cons.mp hy).elim (fun h ↦ (hyu h).elim)
        fun h ↦ (hyv (List.mem_singleton.mp h)).elim
    · have hxz := (List.isChain_cons_cons.mp hch).1
      have hch_sub := (List.isChain_cons_cons.mp hch).2
      obtain ⟨hc_xzw, hcol_sub⟩ := isHColorChain_cons_cons_cons H Dc.color x z w tail₀ |>.mp hcol
      by_cases hzy : z = y
      · subst hzy; exact ⟨[], x, w, tail₀, rfl, isHWalkFromTo_pair H hxz, isHWalkFromTo_iff.mpr
          ⟨isHWalk_iff.mpr ⟨by simp, hch_sub, hcol_sub⟩, rfl, by simpa using hlast⟩,
          (List.isChain_cons_cons.mp hch_sub).1, hc_xzw⟩
      · obtain ⟨init, p, d, rest, heq, hw₁, hw₂, hyd, hcpd⟩ := ih (isHWalkFromTo_iff.mpr
          ⟨isHWalk_iff.mpr ⟨by simp, hch_sub, hcol_sub⟩, rfl, by simpa using hlast⟩)
          ((List.mem_cons.mp hy).resolve_left hyu) (Ne.symm hzy)
        refine ⟨x :: init, p, d, rest, by simp [heq], ?_, hw₂, hyd, hcpd⟩
        obtain ⟨hw₁_wk, hw₁_hd, hw₁_lt⟩ := isHWalkFromTo_iff.mp hw₁
        obtain ⟨_, hw₁_ch, hw₁_col⟩ := isHWalk_iff.mp hw₁_wk
        rcases init with _ | ⟨q₁, init'⟩
        · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hw₁_hd; subst hw₁_hd
          injection heq with _ h2; injection h2 with hzw_eq; subst hzw_eq
          exact isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr
            ⟨hxz, hw₁_ch⟩, isHColorChain_cons_cons_cons H Dc.color x p w [] |>.mpr
              ⟨hc_xzw, isHColorChain_pair H Dc.color p w⟩⟩, rfl, by simp⟩
        · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hw₁_hd; subst hw₁_hd
          injection heq with _ h2
          exact isHWalkFromTo_iff.mpr ⟨isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr
            ⟨hxz, hw₁_ch⟩, isHColorChain_cons_cons_iff H Dc.color x q₁ (init' ++ [p, y]) |>.mpr
              ⟨by rcases init' <;> injection h2 with hw_eq <;>
                    subst hw_eq <;> simpa using hc_xzw,
                hw₁_col⟩⟩, rfl, by simpa using hw₁_lt⟩

/-- If `W₁` is an $a$-$b$-$H$-walk and `W₂` is a $b$-$c$-$H$-walk in $R_H^G(D)$ with `b` a
subdivided arc (`Sum.inr b`), then `W₁ ++ W₂.tail` is an $a$-$c$-$H$-walk in $R_H^G(D)$ whose
vertex set is `V(W₁) ∪ V(W₂)`. -/
theorem PartialHSubdivision.isHWalkFromTo_append_tail_of_inr {H : Digraph C}
    {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc)
    {W₁ W₂ : List R.Vertex} {a c : R.Vertex} {b : ↥R.subdigraph.arcSet}
    (hW₁ : IsHWalkFromTo H R.toHColoredDigraph W₁ a (.inr b))
    (hW₂ : IsHWalkFromTo H R.toHColoredDigraph W₂ (.inr b) c) :
    IsHWalkFromTo H R.toHColoredDigraph (W₁ ++ W₂.tail) a c ∧
      ∀ z : R.Vertex, z ∈ W₁ ++ W₂.tail ↔ z ∈ W₁ ∨ z ∈ W₂ := by
  obtain ⟨init₁, p, heq₁, hhd₁, hpb⟩ := exists_init_penult_of_isHWalkFromTo hW₁
  obtain ⟨d, rest₂, heq₂, hlt₂⟩ := exists_second_tail_of_isHWalkFromTo hW₂
  have hwk₁ : IsHWalk H R.toHColoredDigraph (init₁ ++ [p, .inr b]) :=
    heq₁ ▸ (isHWalkFromTo_iff.mp hW₁).1
  have hwk₂ : IsHWalk H R.toHColoredDigraph (.inr b :: d :: rest₂) :=
    heq₂ ▸ (isHWalkFromTo_iff.mp hW₂).1
  have hbd := (List.isChain_cons_cons.mp (isHWalk_iff.mp hwk₂).2.1).1
  have hcol_p : R.toHColoredDigraph.color p (.inr b) = R.firstColor b := by
    rcases p with u | e <;> [exact R.color_inl_inr u b; exact (R.adj_inr_inr e b hpb).elim]
  have hcol_d : R.toHColoredDigraph.color (.inr b) d = R.secondColor b := by
    rcases d with v | f <;> [exact R.color_inr_inl b v; exact (R.adj_inr_inr b f hbd).elim]
  have hspl := isHWalk_splice hwk₁ hwk₂ (hcol_p.symm ▸ hcol_d.symm ▸ R.adj_color b)
  have heq_app : W₁ ++ W₂.tail = init₁ ++ p :: .inr b :: d :: rest₂ := by
    rw [heq₁, heq₂, List.tail_cons, List.append_assoc]; rfl
  refine ⟨isHWalkFromTo_iff.mpr ⟨heq_app ▸ hspl, ?_, ?_⟩, fun z ↦ ?_⟩
  · rw [heq_app]; rcases init₁ with _ | ⟨_, _⟩ <;> simpa using hhd₁
  · rw [heq_app, getLast?_append_cons init₁ p (.inr b :: d :: rest₂)]; exact hlt₂
  · rw [List.mem_append, heq₂]
    refine ⟨fun h ↦ h.imp_right (List.mem_cons_of_mem _), fun h ↦ h.elim Or.inl fun hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hzt <;> [ (rw [heq₁]; simp); exact Or.inr hzt ]

/-- $H$-reachability transitivity through a subdivided arc: if $a \xrightarrow{H} b$ and
$b \xrightarrow{H} c$ in $R_H^G(D)$ with $b \in A(G)$, then $a \xrightarrow{H} c$ in $R_H^G(D)$. -/
theorem PartialHSubdivision.hReach_trans_inr {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) {a c : R.Vertex} {b : ↥R.subdigraph.arcSet}
    (h₁ : HReach H R.toHColoredDigraph a (.inr b))
    (h₂ : HReach H R.toHColoredDigraph (.inr b) c) : HReach H R.toHColoredDigraph a c := by
  obtain ⟨W₁, hW₁⟩ := hReach_iff.mp h₁; obtain ⟨W₂, hW₂⟩ := hReach_iff.mp h₂
  exact hReach_iff.mpr ⟨W₁ ++ W₂.tail, (R.isHWalkFromTo_append_tail_of_inr hW₁ hW₂).1⟩

/-- If `Dc.digraph` has no infinite outward path, then its partial subdivision $R_H^G(D)$ also has
no infinite outward path. -/
theorem PartialHSubdivision.not_hasInfiniteOutwardPath {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (hno : ¬ HasInfiniteOutwardPath Dc.digraph) :
    ¬ HasInfiniteOutwardPath R.toHColoredDigraph.digraph := fun hray ↦ by
  obtain ⟨f, hf_inj, hf_adj⟩ := hasInfiniteOutwardPath_iff.mp hray
  let firstInl : ℕ → ℕ := fun n ↦ match f n with | .inl _ => n | .inr _ => n + 1
  have hfirst_inl : ∀ n : ℕ, ∃ u : V, f (firstInl n) = .inl u := fun n ↦ by
    dsimp [firstInl]; rcases hfn : f n with u | e; · exact ⟨u, hfn⟩
    have hadj := hf_adj n; rw [hfn] at hadj
    rcases hfn1 : f (n + 1) with v | e'
    · exact ⟨v, rfl⟩
    · rw [hfn1] at hadj; exact (R.adj_inr_inr e e' hadj).elim
  let idx : ℕ → ℕ := fun k ↦ Nat.rec (firstInl 0) (fun _ m ↦ firstInl (m + 1)) k
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
    change idx k < firstInl (idx k + 1)
    rcases hfn : f (idx k + 1) with _ | _ <;> simp [firstInl, hfn]
  choose g hg using fun k ↦ hfirst_inl (if k = 0 then 0 else idx (k - 1) + 1)
  have hfg : ∀ k : ℕ, f (idx k) = .inl (g k) := fun k ↦ by
    cases k with | zero => exact hg 0 | succ m => exact hg (m + 1)
  have hg_adj : ∀ k : ℕ, Dc.digraph.Adj (g k) (g (k + 1)) := fun k ↦ by
    have hidx_succ : idx (k + 1) = firstInl (idx k + 1) := rfl
    have hadj₁ := hf_adj (idx k); rw [hfg k] at hadj₁
    rcases hnext : f (idx k + 1) with v | e
    · have hidx_eq : idx (k + 1) = idx k + 1 := by simp [hidx_succ, firstInl, hnext]
      have hgv : .inl (g (k + 1)) = (Sum.inl v : R.Vertex) := by rw [← hfg (k + 1), hidx_eq, hnext]
      injection hgv with hgv'; rw [hnext, ← hgv'] at hadj₁
      exact (R.adj_inl_inl (g k) (g (k + 1)) |>.mp hadj₁).1
    · have hidx_eq : idx (k + 1) = idx k + 2 := by simp [hidx_succ, firstInl, hnext]
      rw [hnext] at hadj₁; have hue : g k = e.1.1 := R.adj_inl_inr (g k) e |>.mp hadj₁
      have hadj₂ := hf_adj (idx k + 1); rw [hnext, ← hidx_eq, hfg (k + 1)] at hadj₂
      rw [hue, R.adj_inr_inl e (g (k + 1)) |>.mp hadj₂]; exact R.subdigraph_le e.2
  exact hno (hasInfiniteOutwardPath_iff.mpr
    ⟨g, fun i j hij ↦ hidx_mono.injective (hf_inj (by rw [hfg i, hfg j, hij])), hg_adj⟩)

end WalkHelpersAndLemmas2And3

/-! ### Section 3: The Flower Lemma -/

section FlowerLemma
variable {V C : Type*}

/-- **Flower Lemma**: in an $H$-colored digraph `Dc` where every vertex `v` has finite outgoing
color set of cardinality at most `k`, if `a : Fin (2 * k + 2) → V` is injective, `W i` is an
`a i.castSucc` to `a i.succ` $H$-walk for each `i : Fin (2 * k + 1)`, and `y` lies strictly inside
every `W i`, then there exist `i, j : Fin (2 * k + 2)` with `1 ≤ i.1`, `i.1 < j.1`, `j.1 ≤ 2 * k`,
`a j ≠ a i`, and `HReach H Dc (a j) (a i)`. -/
theorem flower_lemma {H : Digraph C} {Dc : HColoredDigraph V C} {k : ℕ}
    (hout : ∀ v : V, (outColorSet Dc v).Finite ∧ (outColorSet Dc v).ncard ≤ k)
    {a : Fin (2 * k + 2) → V} (ha_inj : Function.Injective a) {W : Fin (2 * k + 1) → List V}
    (hW : ∀ i : Fin (2 * k + 1), IsHWalkFromTo H Dc (W i) (a i.castSucc) (a i.succ))
    {y : V} (hy : ∀ i : Fin (2 * k + 1), y ∈ W i ∧ y ≠ a i.castSucc ∧ y ≠ a i.succ) :
    ∃ i j : Fin (2 * k + 2),
      1 ≤ i.1 ∧ i.1 < j.1 ∧ j.1 ≤ 2 * k ∧ a j ≠ a i ∧ HReach H Dc (a j) (a i) := by
  classical
  let oddIdx : Fin (k + 1) → Fin (2 * k + 1) := fun m ↦ ⟨2 * m.1, by omega⟩
  have hsplit : ∀ m : Fin (k + 1), ∃ (init : List V) (p d : V) (rest : List V),
      IsHWalkFromTo H Dc (init ++ [p, y]) (a (oddIdx m).castSucc) y ∧
      IsHWalkFromTo H Dc (y :: d :: rest) y (a (oddIdx m).succ) ∧
      Dc.digraph.Adj y d ∧ H.Adj (Dc.color p y) (Dc.color y d) := fun m ↦ by
    obtain ⟨init, p, d, rest, _, h₁, h₂, hyd, hcol⟩ := split_isHWalkFromTo_interior
      (hW (oddIdx m)) (hy (oddIdx m)).1 (hy (oddIdx m)).2.1 (hy (oddIdx m)).2.2
    exact ⟨init, p, d, rest, h₁, h₂, hyd, hcol⟩
  choose init p d rest hpref hsuff hyd hcol using hsplit
  let S : Finset C := (hout y).1.toFinset
  have hS_card : S.card ≤ k := by
    have hnc : S.card = (outColorSet Dc y).ncard := by
      rw [← Set.ncard_coe_finset S, (hout y).1.coe_toFinset]
    exact hnc ▸ (hout y).2
  let outCol : Fin (k + 1) → ↥S := fun m ↦
    ⟨Dc.color y (d m), (hout y).1.mem_toFinset.mpr (mem_outColorSet_iff.mpr ⟨d m, hyd m, rfl⟩)⟩
  obtain ⟨m₁, m₂, hm_ne, hm_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt outCol
    (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
  obtain ⟨α, β, hαβ, hceq⟩ : ∃ α β : Fin (k + 1), α < β ∧ Dc.color y (d α) = Dc.color y (d β) := by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact ⟨m₁, m₂, hlt, Subtype.ext_iff.mp hm_eq⟩
    · exact (hm_ne rfl).elim
    · exact ⟨m₂, m₁, hgt, (Subtype.ext_iff.mp hm_eq).symm⟩
  have hwk_splice := isHWalk_splice (isHWalkFromTo_iff.mp (hpref β)).1
    (isHWalkFromTo_iff.mp (hsuff α)).1 (hceq.symm ▸ hcol β)
  have hhd_splice : (init β ++ p β :: y :: d α :: rest α).head? =
      some (a (oddIdx β).castSucc) := by
    have hhd := (isHWalkFromTo_iff.mp (hpref β)).2.1
    rcases hinit : init β with _ | ⟨_, _⟩ <;> simp_all
  have hlt_splice : (init β ++ p β :: y :: d α :: rest α).getLast? =
      some (a (oddIdx α).succ) := by
    rw [getLast?_append_cons (init β) (p β) (y :: d α :: rest α)]
    exact (isHWalkFromTo_iff.mp (hsuff α)).2.2
  let i : Fin (2 * k + 2) := (oddIdx α).succ; let j : Fin (2 * k + 2) := (oddIdx β).castSucc
  have hαβ_val : α.1 < β.1 := hαβ; have hβ_lt : β.1 < k + 1 := β.2
  have hij_lt : i.1 < j.1 := by change 2 * α.1 + 1 < 2 * β.1; omega
  exact ⟨i, j, by change 1 ≤ 2 * α.1 + 1; omega, hij_lt, by change 2 * β.1 ≤ 2 * k; omega,
    ha_inj.ne (Fin.ne_of_gt hij_lt), hReach_iff.mpr ⟨init β ++ p β :: y :: d α :: rest α,
      isHWalkFromTo_iff.mpr ⟨hwk_splice, hhd_splice, hlt_splice⟩⟩⟩

end FlowerLemma

/-! ### Section 4: Walk-Visit Finiteness, Asymmetric Sequences, and Ray Extraction -/

section AsymSeqAndLemma7
variable {V C : Type*}

private def concatWalks {α : Type*} (W : ℕ → List α) (s : ℕ) : ℕ → List α
  | 0 => W s
  | d + 1 => concatWalks W s d ++ (W (s + d + 1)).tail

private lemma isHWalkFromTo_concatWalks {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) {a : ℕ → ↥R.subdigraph.arcSet} {W : ℕ → List R.Vertex}
    (hW : ∀ i : ℕ, IsHWalkFromTo H R.toHColoredDigraph (W i) (.inr (a i)) (.inr (a (i + 1))))
    (s d : ℕ) : IsHWalkFromTo H R.toHColoredDigraph (concatWalks W s d)
      (.inr (a s)) (.inr (a (s + d + 1))) ∧
      ∀ z : R.Vertex, z ∈ concatWalks W s d ↔ ∃ m ≤ d, z ∈ W (s + m) := by
  induction d with
  | zero =>
    exact ⟨by simpa [concatWalks] using hW s, fun z ↦ by
      simp only [concatWalks, Nat.le_zero, exists_eq_left, Nat.add_zero]⟩
  | succ d ih =>
    obtain ⟨hw_d, hmem_d⟩ := ih
    have hnext : IsHWalkFromTo H R.toHColoredDigraph (W (s + d + 1))
        (.inr (a (s + d + 1))) (.inr (a (s + (d + 1) + 1))) := by
      simpa [Nat.add_assoc] using hW (s + d + 1)
    obtain ⟨hw_app, hmem_app⟩ := R.isHWalkFromTo_append_tail_of_inr hw_d hnext
    refine ⟨hw_app, fun z ↦ ?_⟩
    change z ∈ concatWalks W s d ++ (W (s + d + 1)).tail ↔ _
    rw [hmem_app, hmem_d]
    refine ⟨fun h ↦ h.elim (fun ⟨m, hm, hz⟩ ↦ ⟨m, Nat.le_succ_of_le hm, hz⟩)
      fun hz ↦ ⟨d + 1, le_rfl, by simpa [Nat.add_assoc] using hz⟩, fun ⟨m, hm, hz⟩ ↦ ?_⟩
    rcases Nat.of_le_succ hm with hle | rfl
    · exact Or.inl ⟨m, hle, hz⟩
    · exact Or.inr (by simpa [Nat.add_assoc] using hz)

/-- **Walk-visit finiteness for asymmetric arc sequences**: if `a : ℕ → ↥R.subdigraph.arcSet` is an
injective sequence of subdivided arcs in $R_H^G(D)$ (with bounded outgoing color sets) connected
consecutively by $H$-walks `W i` with no backward $H$-reachability $a_{i+1} \xrightarrow{H} a_i$,
then every vertex `z : R.Vertex` belongs to `W i` for only finitely many indices `i : ℕ`. -/
theorem PartialHSubdivision.finite_walk_mem_of_asym_seq {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) {k : ℕ}
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k)
    {a : ℕ → ↥R.subdigraph.arcSet} (ha_inj : Function.Injective a) {W : ℕ → List R.Vertex}
    (hW : ∀ i : ℕ, IsHWalkFromTo H R.toHColoredDigraph (W i) (.inr (a i)) (.inr (a (i + 1))))
    (hno_back : ∀ i : ℕ, ¬ HReach H R.toHColoredDigraph (.inr (a (i + 1))) (.inr (a i)))
    (z : R.Vertex) : {i : ℕ | z ∈ W i}.Finite := by
  by_contra hinf; change Set.Infinite {i : ℕ | z ∈ W i} at hinf
  have hB₁ : {i : ℕ | z = .inr (a i)}.Finite :=
    Set.Subsingleton.finite fun _ hi₁ _ hi₂ ↦ ha_inj (Sum.inr.inj (hi₁.symm.trans hi₂))
  have hB₂ : {i : ℕ | z = .inr (a (i + 1))}.Finite :=
    Set.Subsingleton.finite fun _ hi₁ _ hi₂ ↦
      Nat.succ.inj (ha_inj (Sum.inr.inj (hi₁.symm.trans hi₂)))
  let I' : Set ℕ :=
    {i : ℕ | z ∈ W i} \ ({i : ℕ | z = .inr (a i)} ∪ {i : ℕ | z = .inr (a (i + 1))})
  choose nextIdx hnext_mem hnext_gt using fun N : ℕ ↦ (hinf.sdiff (hB₁.union hB₂)).exists_gt N
  let r : ℕ → ℕ := fun m ↦ Nat.rec (nextIdx 0) (fun _ prev ↦ nextIdx (prev + 1)) m
  have hr_mem : ∀ m : ℕ, r m ∈ I' := fun m ↦ by cases m <;> [exact hnext_mem 0; exact hnext_mem _]
  have hr_step : ∀ m : ℕ, r m + 1 < r (m + 1) := fun m ↦ hnext_gt (r m + 1)
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun m ↦ by have := hr_step m; omega
  let idxSeq : ℕ → ℕ := fun n ↦ if n = 0 then r 0 else r (n - 1) + 1
  have hidxSeq_mono : StrictMono idxSeq := strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => simp [idxSeq]
    | succ m => change r m + 1 < r (m + 1) + 1; have := hr_step m; omega
  let d : Fin (2 * k + 2) → R.Vertex := fun t ↦ .inr (a (idxSeq t.1))
  have hd_inj : Function.Injective d :=
    fun _ _ h ↦ Fin.ext (hidxSeq_mono.injective (ha_inj (Sum.inr.inj h)))
  let CSeq : ℕ → List R.Vertex := fun n ↦
    if n = 0 then W (r 0) else concatWalks W (r (n - 1) + 1) (r n - (r (n - 1) + 1))
  have hCSeq_walk : ∀ n : ℕ, IsHWalkFromTo H R.toHColoredDigraph (CSeq n)
      (.inr (a (idxSeq n))) (.inr (a (idxSeq (n + 1)))) := fun n ↦ by
    cases n with
    | zero => simpa [CSeq, idxSeq] using hW (r 0)
    | succ m =>
      have hcw := (isHWalkFromTo_concatWalks R hW (r m + 1) (r (m + 1) - (r m + 1))).1
      have hlt := hr_step m
      have heq_end : r m + 1 + (r (m + 1) - (r m + 1)) + 1 = r (m + 1) + 1 := by omega
      rw [heq_end] at hcw; simpa [CSeq, idxSeq] using hcw
  have hz_CSeq : ∀ n : ℕ, z ∈ CSeq n ∧ z ≠ .inr (a (idxSeq n)) ∧ z ≠ .inr (a (idxSeq (n + 1))) :=
    fun n ↦ by
      cases n with
      | zero => exact ⟨(hr_mem 0).1, fun h ↦ (hr_mem 0).2 (Or.inl h),
          fun h ↦ (hr_mem 0).2 (Or.inr h)⟩
      | succ m =>
        have hm := hr_mem m; have hm1 := hr_mem (m + 1); have hlt := hr_step m
        have hmem_cw := (isHWalkFromTo_concatWalks R hW (r m + 1) (r (m + 1) - (r m + 1))).2 z
        have heq_idx : r m + 1 + (r (m + 1) - (r m + 1)) = r (m + 1) := by omega
        exact ⟨hmem_cw.mpr ⟨r (m + 1) - (r m + 1), le_rfl, by rw [heq_idx]; exact hm1.1⟩,
          fun h ↦ hm.2 (Or.inr h), fun h ↦ hm1.2 (Or.inr h)⟩
  obtain ⟨i, j, hi_ge, hij_lt, _, _, hreach_ji⟩ :=
    flower_lemma hout hd_inj (fun t ↦ hCSeq_walk t.1) (fun t ↦ hz_CSeq t.1)
  let α : ℕ := i.1 - 1; let β : ℕ := j.1 - 1
  have hdi : d i = .inr (a (r α + 1)) := by
    have hi0 : i.1 ≠ 0 := by omega
    exact congrArg (fun m ↦ (Sum.inr (a m) : R.Vertex)) (by simp [idxSeq, hi0, α])
  have hdj : d j = .inr (a (r β + 1)) := by
    have hj0 : j.1 ≠ 0 := by omega
    exact congrArg (fun m ↦ (Sum.inr (a m) : R.Vertex)) (by simp [idxSeq, hj0, β])
  rw [hdj, hdi] at hreach_ji
  have hr_lt : r α + 1 < r β := by
    have := hr_step α; have := hr_mono.monotone (by omega : α + 1 ≤ β); omega
  have hcw_mid := (isHWalkFromTo_concatWalks R hW (r α + 1) (r β - 1 - (r α + 1))).1
  have heq_mid : r α + 1 + (r β - 1 - (r α + 1)) + 1 = r β := by omega
  rw [heq_mid] at hcw_mid
  exact hno_back (r β) (R.hReach_trans_inr hreach_ji (hReach_iff.mpr ⟨_, hcw_mid⟩))

/-- **Infinite outward ray from an asymmetric sequence in $D_R$**: if $R_H^G(D)$ has finite
outgoing color sets of size at most `k` and admits an injective sequence
`a : ℕ → ↥R.subdigraph.arcSet` with $a_i \xrightarrow{H} a_{i+1}$ and
$a_{i+1} \not\xrightarrow{H} a_i$ for all `i : ℕ`, then $R_H^G(D)$ contains an infinite outward
path. -/
theorem PartialHSubdivision.hasInfiniteOutwardPath_of_asym_seq {H : Digraph C}
    {Dc : HColoredDigraph V C} (R : PartialHSubdivision H Dc) {k : ℕ}
    (hout : ∀ v : R.Vertex,
      (outColorSet R.toHColoredDigraph v).Finite ∧ (outColorSet R.toHColoredDigraph v).ncard ≤ k)
    {a : ℕ → ↥R.subdigraph.arcSet} (ha_inj : Function.Injective a)
    (hfwd : ∀ i : ℕ, HReach H R.toHColoredDigraph (.inr (a i)) (.inr (a (i + 1))))
    (hno_back : ∀ i : ℕ, ¬ HReach H R.toHColoredDigraph (.inr (a (i + 1))) (.inr (a i))) :
    HasInfiniteOutwardPath R.toHColoredDigraph.digraph := by
  classical
  choose W hW using fun i ↦ hReach_iff.mp (hfwd i)
  have hW_len : ∀ i : ℕ, 2 ≤ (W i).length :=
    fun i ↦ (isHWalk_iff.mp (isHWalkFromTo_iff.mp (hW i)).1).1
  let pos : ℕ → ℕ × ℕ := fun n ↦ Nat.rec (0, 0)
    (fun _ p ↦ if p.2 + 2 < (W p.1).length then (p.1, p.2 + 1) else (p.1 + 1, 0)) n
  have hpos_lt : ∀ n : ℕ, (pos n).2 + 1 < (W (pos n).1).length := fun n ↦ by
    induction n with
    | zero => have := hW_len 0; simp [pos]; omega
    | succ n _ =>
      have hstep : pos (n + 1) = if (pos n).2 + 2 < (W (pos n).1).length
          then ((pos n).1, (pos n).2 + 1) else ((pos n).1 + 1, 0) := rfl
      rw [hstep]; split_ifs with h <;> [exact h; (have := hW_len ((pos n).1 + 1); simp; omega)]
  let w : ℕ → R.Vertex := fun n ↦ (W (pos n).1)[(pos n).2]'(by have := hpos_lt n; omega)
  have hchain_getElem : ∀ (L : List R.Vertex), L.IsChain R.toHColoredDigraph.digraph.Adj →
      ∀ (j : ℕ) (hj : j + 1 < L.length), R.toHColoredDigraph.digraph.Adj L[j] L[j + 1] := by
    intro L; induction L with
    | nil => intro _ _ hj; simp at hj
    | cons x tl ih =>
      rcases tl with _ | ⟨y, _⟩
      · intro _ _ hj; simp at hj
      · intro hch j hj; cases j with
        | zero => exact (List.isChain_cons_cons.mp hch).1
        | succ j' => exact ih (List.isChain_cons_cons.mp hch).2 j' (by simpa using hj)
  have hw_adj : ∀ n : ℕ, R.toHColoredDigraph.digraph.Adj (w n) (w (n + 1)) := fun n ↦ by
    have hj1 := hpos_lt n
    have hadj := hchain_getElem (W (pos n).1)
      (isHWalk_iff.mp (isHWalkFromTo_iff.mp (hW (pos n).1)).1).2.1 (pos n).2 hj1
    have hstep : pos (n + 1) = if (pos n).2 + 2 < (W (pos n).1).length
        then ((pos n).1, (pos n).2 + 1) else ((pos n).1 + 1, 0) := rfl
    have hcongr : ∀ {k₁ k₂ i₁ i₂ : ℕ} (_ : k₁ = k₂) (_ : i₁ = i₂)
        (h₁ : i₁ < (W k₁).length) (h₂ : i₂ < (W k₂).length), (W k₁)[i₁]'h₁ = (W k₂)[i₂]'h₂ := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    by_cases h : (pos n).2 + 2 < (W (pos n).1).length
    · have hp : pos (n + 1) = ((pos n).1, (pos n).2 + 1) := by simp [hstep, h]
      have hwn : w (n + 1) = (W (pos n).1)[(pos n).2 + 1]'hj1 :=
        hcongr (congrArg Prod.fst hp) (congrArg Prod.snd hp) _ hj1
      exact hwn ▸ hadj
    · have hp : pos (n + 1) = ((pos n).1 + 1, 0) := by simp [hstep, h]
      have hlast_opt := (isHWalkFromTo_iff.mp (hW (pos n).1)).2.2
      have hne1 : W (pos n).1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLast?_eq_some_getLast hne1, Option.some.injEq] at hlast_opt
      have hlast_eq : (W (pos n).1)[(pos n).2 + 1]'hj1 = .inr (a ((pos n).1 + 1)) := by
        rw [← hlast_opt, List.getLast_eq_getElem hne1]; congr 1; omega
      have hhd_opt := (isHWalkFromTo_iff.mp (hW ((pos n).1 + 1))).2.1
      have hne2 : W ((pos n).1 + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by have := hW_len ((pos n).1 + 1); omega)
      rw [List.head?_eq_some_head hne2, Option.some.injEq] at hhd_opt
      have h0 : w (n + 1) = (W ((pos n).1 + 1))[0]'(by have := hW_len ((pos n).1 + 1); omega) :=
        hcongr (congrArg Prod.fst hp) (congrArg Prod.snd hp) _ _
      rwa [h0, ← List.head_eq_getElem hne2, hhd_opt, ← hlast_eq]
  let tot : ℕ → ℕ := fun B ↦ Nat.rec 0 (fun i s ↦ s + (W i).length) B
  have htot_succ : ∀ i : ℕ, tot (i + 1) = tot i + (W i).length := fun _ ↦ rfl
  have htot_mono : Monotone tot := monotone_nat_of_le_succ fun i ↦ by rw [htot_succ]; omega
  have htot_ge : ∀ n : ℕ, n ≤ tot (pos n).1 + (pos n).2 := fun n ↦ by
    induction n with
    | zero => simp [pos, tot]
    | succ n _ =>
      have hj1 := hpos_lt n
      have hstep : pos (n + 1) = if (pos n).2 + 2 < (W (pos n).1).length
          then ((pos n).1, (pos n).2 + 1) else ((pos n).1 + 1, 0) := rfl
      rw [hstep]; split_ifs <;> [ (simp; omega); (simp [htot_succ]; omega) ]
  have hw_bdd : ∀ z : R.Vertex, BddAbove {n : ℕ | w n = z} := fun z ↦ by
    have hfin := R.finite_walk_mem_of_asym_seq hout ha_inj hW hno_back z
    refine ⟨tot (hfin.toFinset.sup id + 1), fun n hn ↦ ?_⟩
    have hz_mem : z ∈ W (pos n).1 := hn ▸ List.getElem_mem _
    have hB := htot_mono
      (Nat.succ_le_succ (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hz_mem)))
    simp only [id_eq, Nat.succ_eq_add_one] at hB
    rw [htot_succ] at hB
    have := htot_ge n; have := hpos_lt n; omega
  let idx : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ cur ↦ sSup {n : ℕ | w n = w cur} + 1) m
  have hidx_succ : ∀ m : ℕ, idx (m + 1) = sSup {n : ℕ | w n = w (idx m)} + 1 := fun _ ↦ rfl
  have hsup_mem : ∀ m : ℕ, w (sSup {n : ℕ | w n = w (idx m)}) = w (idx m) :=
    fun m ↦ Nat.sSup_mem ⟨idx m, rfl⟩ (hw_bdd (w (idx m)))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hidx_succ]; have := le_csSup (hw_bdd (w (idx m))) (rfl : w (idx m) = w (idx m)); omega
  let ray : ℕ → R.Vertex := fun m ↦ w (idx m)
  have hray_adj : ∀ m : ℕ, R.toHColoredDigraph.digraph.Adj (ray m) (ray (m + 1)) := fun m ↦ by
    let s := sSup {n : ℕ | w n = w (idx m)}
    change R.toHColoredDigraph.digraph.Adj (w (idx m)) (w (s + 1))
    have hs : w s = w (idx m) := hsup_mem m
    exact hs ▸ hw_adj s
  refine hasInfiniteOutwardPath_iff.mpr ⟨ray, fun m₁ m₂ heq ↦ ?_, hray_adj⟩
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have h₁ := hidx_mono.monotone (by omega : m₁ + 1 ≤ m₂)
    have h₂ := le_csSup (hw_bdd (w (idx m₁))) heq.symm; rw [hidx_succ] at h₁; omega
  · rfl
  · have h₁ := hidx_mono.monotone (by omega : m₂ + 1 ≤ m₁)
    have h₂ := le_csSup (hw_bdd (w (idx m₂))) heq; rw [hidx_succ] at h₁; omega

end AsymSeqAndLemma7

end Papers.arxiv_2312_16651
