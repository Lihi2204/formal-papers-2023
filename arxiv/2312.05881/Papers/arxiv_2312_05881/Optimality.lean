module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Marius Deaconu, Javad Tayyebi,
   Mihai-Lucian Rîtan, "Maximum capacity path problem with loss factors", arXiv:2312.05881,
   https://arxiv.org/abs/2312.05881. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05881.Defs

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimality Conditions for the Generalized Maximum Capacity Path Problem

This module formalizes the necessary and sufficient label optimality conditions from Section 3
(lines 109–118) of Adrian Marius Deaconu, Javad Tayyebi, and Mihai-Lucian Rîtan, *"Maximum
capacity path problem with loss factors"* (`arXiv:2312.05881`).

## Main definitions

* `Papers.arxiv_2312_05881.GMCPNetwork.SatisfiesOptCond`: the label optimality inequality
  `d j ≥ p_{ij} * min u_{ij} (d i)` for every arc `(i, j) ∈ A`.
* `Papers.arxiv_2312_05881.GMCPNetwork.IsTightWalk`: predicate stating that equality holds in
  the optimality condition on every arc of a walk.

## Main results

* `GMCPNetwork.optFlow_satisfiesOptCond`: necessity — `N.optFlow` satisfies the optimality
  inequality on every arc (valid for arbitrary vertex types `V`).
* `GMCPNetwork.eq_optFlow_of_satisfiesOptCond`: sufficiency — any achievable label function
  `d ≤ N.optFlow` with `d s = ⊤` satisfying `SatisfiesOptCond` equals `N.optFlow`.
* `GMCPNetwork.optCond_eq_cases`: saturation / non-saturation dichotomy when equality holds on
  an arc (Section 3, line 117).
* `GMCPNetwork.walkFlow_eq_optFlow_of_isTightWalk`: every tight `s`-`v` walk is optimal.
* `GMCPNetwork.isTightWalk_after_last_saturated`: sharp repair of Section 3 (line 116) — on any
  optimal walk, equality holds on the last saturated arc and every arc strictly after it.
* `counterexample_optimalPath_strict_optCond`: 4-vertex counterexample proving that an optimal
  simple `s`-`t` path can have strict inequality `d*(j) > p_{ij} min(u_{ij}, d*(i))` on an arc
  strictly before its last saturated arc (logged in `README.md` `## Formalization Notes`).
-/

public section

open TauCeti
open scoped NNReal ENNReal

namespace Papers.arxiv_2312_05881

namespace GMCPNetwork

variable {V : Type*} (N : GMCPNetwork V)

/-- Necessary label optimality condition (Section 3, line 113):
`d j ≥ p_{ij} * min {u_{ij}, d i}` for every arc `(i, j) ∈ A`. -/
def SatisfiesOptCond (d : V → ℝ≥0∞) : Prop :=
  ∀ {i j : V}, N.graph.Adj i j →
    (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i) ≤ d j

/-- Semantic characterization of `SatisfiesOptCond`. -/
theorem satisfiesOptCond_iff {d : V → ℝ≥0∞} :
    N.SatisfiesOptCond d ↔
      ∀ {i j : V}, N.graph.Adj i j →
        (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i) ≤ d j :=
  Iff.rfl

/-- Apply `SatisfiesOptCond` along an arc `(i, j)`. -/
theorem SatisfiesOptCond.apply {d : V → ℝ≥0∞} (h : N.SatisfiesOptCond d)
    {i j : V} (hadj : N.graph.Adj i j) :
    (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i) ≤ d j :=
  h hadj

/-- Predicate stating that a walk `p` achieves equality `d j = p_{ij} * min {u_{ij}, d i}` on
every arc `(i, j)` of `p`. -/
def IsTightWalk (d : V → ℝ≥0∞) {u : V} : ∀ {v : V}, ArrowWalk N.graph.AdjHom u v → Prop
  | _, @Quiver.Path.nil _ .(_) .(u) => True
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ =>
      IsTightWalk d p ∧ d j = (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i)

@[simp]
theorem isTightWalk_nil (d : V → ℝ≥0∞) (u : V) :
    N.IsTightWalk d (ArrowWalk.nil (Q := N.graph.AdjHom) u) := by
  trivial

@[simp]
theorem isTightWalk_cons (d : V → ℝ≥0∞) {u i j : V}
    (p : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j) :
    N.IsTightWalk d (p.cons e) ↔
      N.IsTightWalk d p ∧ d j = (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i) := by
  rfl

/-- Helper: `min c (⨆ x, f x) = ⨆ x, min c (f x)` in `ℝ≥0∞`. -/
private lemma min_iSup_eq {ι : Type*} (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    min c (⨆ x, f x) = ⨆ x, min c (f x) := by
  apply le_antisymm
  · by_cases h : c ≤ ⨆ x, f x
    · rw [min_eq_left h]
      by_contra hlt
      push Not at hlt
      have hsup : ⨆ x, f x ≤ ⨆ x, min c (f x) := by
        refine iSup_le fun x ↦ ?_
        have hx : min c (f x) ≤ ⨆ y, min c (f y) := le_iSup (fun y ↦ min c (f y)) x
        have hxlt : min c (f x) < c := lt_of_le_of_lt hx hlt
        have hf : f x < c := by
          by_contra hge
          push Not at hge
          rw [min_eq_left hge] at hxlt
          exact lt_irrefl c hxlt
        rwa [min_eq_right hf.le] at hx
      exact not_lt_of_ge (le_trans h hsup) hlt
    · push Not at h
      rw [min_eq_right h.le]
      refine iSup_le fun x ↦ ?_
      have hfx : f x ≤ c := le_trans (le_iSup f x) h.le
      have : f x = min c (f x) := (min_eq_right hfx).symm
      rw [this]
      exact le_iSup (fun y ↦ min c (f y)) x
  · exact iSup_le fun x ↦ min_le_min_left c (le_iSup f x)

/-- **Necessary optimality condition (Section 3, line 113)**: the optimal flow labels `N.optFlow`
satisfy `N.optFlow j ≥ p_{ij} * min {u_{ij}, N.optFlow i}` for every arc `(i, j) ∈ A`. -/
theorem optFlow_satisfiesOptCond : N.SatisfiesOptCond N.optFlow := by
  intro i j hadj
  by_cases hreach : Nonempty (ArrowWalk N.graph.AdjHom N.source i)
  · have : Nonempty (ArrowWalk N.graph.AdjHom N.source i) := hreach
    rw [N.optFlow_eq_iSup i, min_iSup_eq, ENNReal.mul_iSup]
    refine iSup_le fun p ↦ ?_
    rw [← N.walkFlow_cons p ⟨hadj⟩]
    exact N.walkFlow_le_optFlow (p.cons ⟨hadj⟩)
  · rw [N.optFlow_eq_zero_of_isEmpty (not_nonempty_iff.mp hreach)]
    simp

/-- Every label function with `d s = ⊤` satisfying `SatisfiesOptCond` upper-bounds every walk's
flow. -/
theorem walkFlow_le_of_satisfiesOptCond {d : V → ℝ≥0∞}
    (hs : d N.source = ⊤) (hcond : N.SatisfiesOptCond d)
    {v : V} (p : ArrowWalk N.graph.AdjHom N.source v) :
    N.walkFlow p ≤ d v := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction p with
  | nil => simp [hs]
  | cons p e ih =>
      calc
        N.walkFlow (p.cons e)
            = (N.loss _ _ : ℝ≥0∞) * min (N.cap _ _ : ℝ≥0∞) (N.walkFlow p) :=
              N.walkFlow_cons p e
        _ ≤ (N.loss _ _ : ℝ≥0∞) * min (N.cap _ _ : ℝ≥0∞) (d _) := by gcongr
        _ ≤ d _ := hcond e.down

/-- Every label function with `d s = ⊤` satisfying `SatisfiesOptCond` upper-bounds `N.optFlow`. -/
theorem optFlow_le_of_satisfiesOptCond {d : V → ℝ≥0∞}
    (hs : d N.source = ⊤) (hcond : N.SatisfiesOptCond d) (v : V) :
    N.optFlow v ≤ d v :=
  N.optFlow_le_iff.mpr fun p ↦ N.walkFlow_le_of_satisfiesOptCond hs hcond p

/-- **Sufficient optimality condition (Section 3, lines 109–114)**: if `d s = ⊤`, every label is
achievable (`∀ v, d v ≤ N.optFlow v`), and `d` satisfies the optimality inequality on every arc,
then `d = N.optFlow`. -/
theorem eq_optFlow_of_satisfiesOptCond {d : V → ℝ≥0∞}
    (hs : d N.source = ⊤) (hle : ∀ v : V, d v ≤ N.optFlow v) (hcond : N.SatisfiesOptCond d) :
    d = N.optFlow :=
  funext fun v ↦ le_antisymm (hle v) (N.optFlow_le_of_satisfiesOptCond hs hcond v)

/-- Necessary and sufficient characterization of `N.optFlow` among achievable labelings with
`d s = ⊤`. -/
theorem eq_optFlow_iff_satisfiesOptCond {d : V → ℝ≥0∞}
    (hs : d N.source = ⊤) (hle : ∀ v : V, d v ≤ N.optFlow v) :
    d = N.optFlow ↔ N.SatisfiesOptCond d := by
  constructor
  · rintro rfl
    exact N.optFlow_satisfiesOptCond
  · exact N.eq_optFlow_of_satisfiesOptCond hs hle

/-- **Unsaturated / saturated arc dichotomy (Section 3, line 117)**: when equality holds on
`(i, j)`, `d j = p_{ij} d i` if `d i < u_{ij}` and `d j = p_{ij} u_{ij}` if `u_{ij} ≤ d i`. -/
theorem optCond_eq_cases {d : V → ℝ≥0∞} {i j : V}
    (heq : d j = (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i)) :
    (d i < (N.cap i j : ℝ≥0∞) → d j = (N.loss i j : ℝ≥0∞) * d i) ∧
    ((N.cap i j : ℝ≥0∞) ≤ d i → d j = (N.loss i j : ℝ≥0∞) * (N.cap i j : ℝ≥0∞)) := by
  constructor
  · intro hlt
    rw [heq, min_eq_right hlt.le]
  · intro hle
    rw [heq, min_eq_left hle]

/-- Every walk from `N.source` along which the optimality condition holds with equality is
optimal. -/
theorem walkFlow_eq_optFlow_of_isTightWalk {v : V}
    (p : ArrowWalk N.graph.AdjHom N.source v) (htight : N.IsTightWalk N.optFlow p) :
    N.walkFlow p = N.optFlow v := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rcases htight with ⟨hp, heq⟩
      rw [walkFlow_cons, ih hp, ← heq]

/-- Helper: strict multiplication cancellation on the left in `ℝ≥0∞`. -/
private lemma ennreal_lt_of_mul_lt_mul_left {a b c : ℝ≥0∞} (h : a * b < a * c) : b < c := by
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (mul_le_mul_right hle a) h

/-- **Sharp suffix tightness on every optimal walk (repaired Section 3, line 116)**: on ANY
nonempty optimal walk `p` (`N.walkFlow p = N.optFlow v`), at its last saturated arc
`p = p₁.comp (((nil a).cons e).comp p₂)`, equality in the optimality condition holds both on the
last saturated arc `e = (a, b)` and on every arc of the trailing suffix `p₂`. -/
theorem isTightWalk_after_last_saturated {v : V}
    (p : ArrowWalk N.graph.AdjHom N.source v) (hp : 0 < p.length)
    (hopt : N.walkFlow p = N.optFlow v) :
    ∃ (a b : V) (p₁ : ArrowWalk N.graph.AdjHom N.source a) (e : N.graph.AdjHom a b)
      (p₂ : ArrowWalk N.graph.AdjHom b v),
      p = p₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) a).cons e).comp p₂) ∧
      N.optFlow b = (N.loss a b : ℝ≥0∞) * min (N.cap a b : ℝ≥0∞) (N.optFlow a) ∧
      N.IsTightWalk N.optFlow p₂ := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  obtain ⟨a, b, p₁, e, p₂, hpeq, hflow, hpre, hstrict⟩ := N.exists_last_saturated_arc p hp
  have hkey : ∀ {w : V} (q : ArrowWalk N.graph.AdjHom b w) (r : ArrowWalk N.graph.AdjHom w v),
      p₂ = q.comp r →
      N.optFlow w = ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) ∧
      ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) < N.walkFlow q := by
    intro w q r hqr
    have hRr0 : (N.walkReliability r : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (ne_of_gt (N.walkReliability_pos r))
    have hRrt : (N.walkReliability r : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hmul_eq :
        (N.walkReliability r : ℝ≥0∞) *
            ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) =
          N.optFlow v := by
      rw [← hopt, hflow, hqr, walkReliability_comp]
      simp only [ENNReal.coe_mul]
      ring
    have hlt_q : ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) < N.walkFlow q := by
      apply ennreal_lt_of_mul_lt_mul_left (a := (N.walkReliability r : ℝ≥0∞))
      rw [hmul_eq, ← hopt]
      have hcomp : N.walkFlow p₂ ≤ (N.walkReliability r : ℝ≥0∞) * N.walkFlow q := by
        rw [hqr, walkFlow_comp]
        exact min_le_left _ _
      exact lt_of_lt_of_le hstrict hcomp
    have hle_opt : ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) ≤ N.optFlow w := by
      let wwalk : ArrowWalk N.graph.AdjHom N.source w :=
        p₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) a).cons e).comp q)
      have hwf : N.walkFlow wwalk =
          ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) := by
        have hassoc : wwalk = (p₁.cons e).comp q := by
          simp only [wwalk, ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons]
          rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
        rw [hassoc, walkFlow_comp, walkFlow_cons, min_eq_left hpre]
        have hcomm :
            (N.walkReliability q : ℝ≥0∞) * ((N.loss a b : ℝ≥0∞) * (N.cap a b : ℝ≥0∞)) =
              ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) := by
          simp only [ENNReal.coe_mul]
          ring
        rw [hcomm, min_eq_left hlt_q.le]
      rw [← hwf]
      exact N.walkFlow_le_optFlow wwalk
    have hge_opt : N.optFlow w ≤ ((N.cap a b * N.loss a b * N.walkReliability q : ℝ≥0) : ℝ≥0∞) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨s_w, hsw⟩ := N.lt_optFlow_iff.mp hlt
      have h1 : N.optFlow v < (N.walkReliability r : ℝ≥0∞) * N.walkFlow s_w := by
        rw [← hmul_eq, mul_comm (N.walkReliability r : ℝ≥0∞),
          mul_comm (N.walkReliability r : ℝ≥0∞)]
        exact ENNReal.mul_lt_mul_left hRr0 hRrt hsw
      have h2 : N.optFlow v < N.walkFlow r := by
        rw [← hopt]
        have hr : N.walkFlow p₂ ≤ N.walkFlow r := by
          rw [hqr, walkFlow_comp]
          exact min_le_right _ _
        exact lt_of_lt_of_le hstrict hr
      have hgt : N.optFlow v < N.walkFlow (s_w.comp r) := by
        rw [walkFlow_comp]
        exact lt_min h1 h2
      exact not_lt_of_ge (N.walkFlow_le_optFlow (s_w.comp r)) hgt
    exact ⟨le_antisymm hge_opt hle_opt, hlt_q⟩
  refine ⟨a, b, p₁, e, p₂, hpeq, ?_, ?_⟩
  · have hb := (hkey (ArrowWalk.nil (Q := N.graph.AdjHom) b) p₂
      (by exact (Quiver.Path.nil_comp p₂).symm)).1
    have ha_ge : (N.cap a b : ℝ≥0∞) ≤ N.optFlow a := le_trans hpre (N.walkFlow_le_optFlow p₁)
    rw [hb, min_eq_left ha_ge, walkReliability_nil, mul_one, ENNReal.coe_mul, mul_comm]
  · have htight_prefix : ∀ {w : V} (q : ArrowWalk N.graph.AdjHom b w)
        (r : ArrowWalk N.graph.AdjHom w v), p₂ = q.comp r → N.IsTightWalk N.optFlow q := by
      intro w q
      induction q with
      | nil => intro _ _; exact trivial
      | @cons i j q' e' ih =>
          intro r hqr
          have hqr' : p₂ = q'.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e').comp r) := by
            rw [hqr]
            change (q'.cons e').comp r = q'.comp (((Quiver.Path.nil).cons e').comp r)
            rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
          refine ⟨ih (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e').comp r) hqr', ?_⟩
          have hi := (hkey q' (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e').comp r) hqr').1
          obtain ⟨hj, hjlt⟩ := hkey (q'.cons e') r hqr
          rw [walkFlow_cons] at hjlt
          have hlt_cap : ((N.cap a b * N.loss a b * N.walkReliability q' : ℝ≥0) : ℝ≥0∞) <
              (N.cap i j : ℝ≥0∞) := by
            have hle_cap :
                (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (N.walkFlow q') ≤
                  (N.loss i j : ℝ≥0∞) * (N.cap i j : ℝ≥0∞) :=
              mul_le_mul_right (min_le_left _ _) _
            have hlt' : ((N.cap a b * N.loss a b * N.walkReliability (q'.cons e') : ℝ≥0) : ℝ≥0∞) <
                (N.loss i j : ℝ≥0∞) * (N.cap i j : ℝ≥0∞) := lt_of_lt_of_le hjlt hle_cap
            apply ennreal_lt_of_mul_lt_mul_left (a := (N.loss i j : ℝ≥0∞))
            have hcomm :
                (N.loss i j : ℝ≥0∞) *
                    ((N.cap a b * N.loss a b * N.walkReliability q' : ℝ≥0) : ℝ≥0∞) =
                  ((N.cap a b * N.loss a b * N.walkReliability (q'.cons e') : ℝ≥0) : ℝ≥0∞) := by
              rw [walkReliability_cons]
              simp only [ENNReal.coe_mul]
              ring
            rwa [hcomm]
          rw [hi, hj, min_eq_right hlt_cap.le, walkReliability_cons]
          simp only [ENNReal.coe_mul]
          ring
    exact htight_prefix p₂ (ArrowWalk.nil (Q := N.graph.AdjHom) v)
      (by exact (Quiver.Path.comp_nil p₂).symm)

end GMCPNetwork

/-! ### Counterexample to unqualified equality on every optimal path (Section 3, line 116) -/

/-- 4-vertex network (`0 = s`, `1 = a`, `2 = b`, `3 = t`) witnessing that an optimal simple
`s`-`t` path need not satisfy equality in `SatisfiesOptCond` on arcs strictly before its last
saturated arc: arcs are `(0, 1)` (cap 10), `(1, 3)` (cap 1), `(0, 2)` (cap 2), `(2, 1)` (cap 2),
all with loss factor `1`. -/
def strictOptCondExampleNet : GMCPNetwork (Fin 4) where
  graph :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1) }
  cap := fun i j ↦
    if i = 0 ∧ j = 1 then 10
    else if i = 1 ∧ j = 3 then 1
    else if i = 0 ∧ j = 2 then 2
    else if i = 2 ∧ j = 1 then 2
    else 0
  loss _ _ := 1
  loss_pos _ := zero_lt_one
  loss_le_one _ := le_rfl
  source := 0
  sink := 3

/-- **Counterexample to Section 3, line 116 (`arXiv:2312.05881`)**: in `strictOptCondExampleNet`,
the simple `s`-`t` path `0 → 2 → 1 → 3` is optimal (flow `1 = optFlow 3`), yet on its arc
`(2, 1)` strictly before the last saturated arc `(1, 3)`, the optimality inequality is strict
(`2 < 10 = optFlow 1`), so `IsTightWalk` fails. -/
theorem counterexample_optimalPath_strict_optCond :
    let N := strictOptCondExampleNet
    ∃ (p : ArrowWalk N.graph.AdjHom N.source N.sink),
      p.IsPath ∧
      N.walkFlow p = N.optFlow N.sink ∧
      ¬N.IsTightWalk N.optFlow p ∧
      (N.loss 2 1 : ℝ≥0∞) * min (N.cap 2 1 : ℝ≥0∞) (N.optFlow 2) < N.optFlow 1 := by
  intro N
  have h02 : N.graph.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h21 : N.graph.Adj 2 1 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have h13 : N.graph.Adj 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h01 : N.graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  let p : ArrowWalk N.graph.AdjHom N.source N.sink :=
    (((ArrowWalk.nil (Q := N.graph.AdjHom) (0 : Fin 4)).cons ⟨h02⟩).cons ⟨h21⟩).cons ⟨h13⟩
  have hp_path : p.IsPath := by
    rw [ArrowWalk.isPath_def]
    have hpv : p.vertices = [(0 : Fin 4), 2, 1, 3] := rfl
    rw [hpv]
    decide
  have hp_flow : N.walkFlow p = 1 := by
    simp only [p, GMCPNetwork.walkFlow_cons, GMCPNetwork.walkFlow_nil, N, strictOptCondExampleNet,
      ENNReal.coe_one, one_mul, min_top_right]
    norm_num
  -- Upper bound `N.optFlow` using the explicit label vector `d = (⊤, 10, 2, 1)`.
  let d : Fin 4 → ℝ≥0∞ := fun v ↦
    match v with
    | ⟨0, _⟩ => ⊤
    | ⟨1, _⟩ => 10
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
  have hd_cond : N.SatisfiesOptCond d := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [d, N, strictOptCondExampleNet, ENNReal.coe_one, one_mul]
        norm_num
  have hopt_le : ∀ v : Fin 4, N.optFlow v ≤ d v :=
    N.optFlow_le_of_satisfiesOptCond rfl hd_cond
  have hopt3 : N.optFlow 3 = 1 :=
    le_antisymm (hopt_le 3) (hp_flow ▸ N.walkFlow_le_optFlow p)
  have hopt1_ge : (10 : ℝ≥0∞) ≤ N.optFlow 1 := by
    let q01 : ArrowWalk N.graph.AdjHom N.source 1 :=
      (ArrowWalk.nil (Q := N.graph.AdjHom) (0 : Fin 4)).cons ⟨h01⟩
    have hq01 : N.walkFlow q01 = 10 := by
      simp [q01, N, strictOptCondExampleNet]
    exact hq01 ▸ N.walkFlow_le_optFlow q01
  have hopt1 : N.optFlow 1 = 10 := le_antisymm (hopt_le 1) hopt1_ge
  have hopt2_ge : (2 : ℝ≥0∞) ≤ N.optFlow 2 := by
    let q02 : ArrowWalk N.graph.AdjHom N.source 2 :=
      (ArrowWalk.nil (Q := N.graph.AdjHom) (0 : Fin 4)).cons ⟨h02⟩
    have hq02 : N.walkFlow q02 = 2 := by
      simp [q02, N, strictOptCondExampleNet]
    exact hq02 ▸ N.walkFlow_le_optFlow q02
  have hopt2 : N.optFlow 2 = 2 := le_antisymm (hopt_le 2) hopt2_ge
  have hstrict : (N.loss 2 1 : ℝ≥0∞) * min (N.cap 2 1 : ℝ≥0∞) (N.optFlow 2) < N.optFlow 1 := by
    rw [hopt2, hopt1]
    simp only [N, strictOptCondExampleNet, ENNReal.coe_one, one_mul]
    norm_num
  refine ⟨p, hp_path, ?_, ?_, hstrict⟩
  · simpa [N, strictOptCondExampleNet] using hp_flow.trans hopt3.symm
  · intro htight
    have h21eq : N.optFlow 1 = (N.loss 2 1 : ℝ≥0∞) * min (N.cap 2 1 : ℝ≥0∞) (N.optFlow 2) :=
      htight.1.2
    exact ne_of_lt hstrict h21eq.symm

end Papers.arxiv_2312_05881
