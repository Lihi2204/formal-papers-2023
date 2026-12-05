module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.ReductionValid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gadget Soundness and Global Completeness for `buildGridInstance`

This module characterizes collisions in `buildGridInstance K specs` in terms of the per-gadget
progress inequalities `GadgetHoldsAt`:

* **Soundness** (`buildGridInstance_gadgetHolds_of_noCollision`): absence of node collisions at
  time `t` implies `GadgetHoldsAt K τ t specs[g]` for every gadget `g`.
* **Completeness** (`buildGridInstance_noCollision_of_gadgetHolds`): if `GadgetHoldsAt` holds for
  every gadget at every time `t`, then `buildGridInstance K specs` has no cycle or node collisions.

## Main definitions

* `Papers.arxiv_2305_01015.coupProg`: progress of coupling index `k` (or `0` if out of range).
* `Papers.arxiv_2305_01015.GadgetHoldsAt`: exact inequality enforced by one gadget at time `t`.

## Main results

* `Papers.arxiv_2305_01015.buildGridInstance_gadgetHolds_of_noCollision`
* `Papers.arxiv_2305_01015.buildGridInstance_noCollision_of_gadgetHolds`
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Coupling progress and exact gadget vertex coordinates -/

/-- Execution progress of coupling index `k` at time `t` under `τ` (defaulting to `0` if
`k ≥ K`). -/
@[expose] noncomputable def coupProg {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ) (k : ℕ) : ℝ :=
  if h : k < K then progress (τ ⟨k, h⟩) t else 0

/-- `coupProg` is always nonnegative. -/
theorem coupProg_nonneg {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ) (k : ℕ) :
    0 ≤ coupProg τ t k := by
  unfold coupProg
  split_ifs
  · exact progress_nonneg _ _
  · exact le_refl 0

/-- `coupProg` is at most `1`. -/
theorem coupProg_le_one {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ) (k : ℕ) :
    coupProg τ t k ≤ 1 := by
  unfold coupProg
  split_ifs
  · exact progress_le_one _ _
  · norm_num

/-- For an in-range coupling index `k < K`, `coupProg τ t k = progress (τ ⟨k, hk⟩) t`. -/
theorem coupProg_of_lt {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ) {k : ℕ} (hk : k < K) :
    coupProg τ t k = progress (τ ⟨k, hk⟩) t := by
  unfold coupProg
  simp only [hk, ↓reduceDIte]

private theorem sum_ind_coupProg {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ) (k : ℕ) :
    (∑ c : Fin K, progress (τ c) t * ((if k == c.val then (1 : ℤ) else (0 : ℤ)) : ℝ)) =
      coupProg τ t k := by
  unfold coupProg
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin K)]
    · simp
    · intro c _ hne
      have hne' : k ≠ c.val := fun h => hne (Fin.ext h.symm)
      simp [beq_eq_false_iff_ne.mpr hne']
    · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin K)) h
  · apply Finset.sum_eq_zero
    intro c _
    have hne : k ≠ c.val := by have := c.isLt; omega
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem sum_eq_ite_coupProg {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ) (k : ℕ) :
    (∑ x : Fin K, if k = x.val then progress (τ x) t else 0) = coupProg τ t k := by
  rw [← sum_ind_coupProg τ t k]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : k = x.val <;> simp [hx]

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private noncomputable def gadgetPos {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) (r : ℕ) : ℝ × ℝ :=
  let tag := spec.1.1
  let a := coupProg τ t spec.1.2.1
  let b := coupProg τ t spec.1.2.2
  let c := coupProg τ t spec.2.1
  let d := coupProg τ t spec.2.2
  let p := (tmplRelCoords tag).getD r (0, 0)
  let disp : ℝ × ℝ :=
    if tag == 0 then
      if 1 ≤ r ∧ r ≤ 4 then (c, 0)
      else if r = 6 ∨ r = 7 then (a, 0)
      else if 8 ≤ r ∧ r ≤ 10 then (a + b, 0)
      else (0, 0)
    else if tag == 1 then
      if r = 1 ∨ r = 2 then (a, 0)
      else if 4 ≤ r ∧ r ≤ 6 then (b, 0)
      else (0, 0)
    else if tag == 2 then
      if r = 1 ∨ r = 2 then (a, 0)
      else if r = 3 ∨ r = 4 then (a + b, 0)
      else if 6 ≤ r ∧ r ≤ 11 then (c, 0)
      else (0, 0)
    else if tag == 3 then
      if r = 1 ∨ r = 2 then (a, 0)
      else if r = 3 ∨ r = 4 then (a + b, 0)
      else if r = 5 ∨ r = 6 then (a + b + c, 0)
      else if 8 ≤ r ∧ r ≤ 16 then (d, 0)
      else (0, 0)
    else
      if r = 3 then (0, b)
      else if 5 ≤ r ∧ r ≤ 7 then (a, 0)
      else (0, 0)
  ((p.1 : ℝ) + disp.1, (p.2 : ℝ) + disp.2)

private theorem sum_gadgetDisp_eq {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) (r : ℕ) :
    (∑ c : Fin K, progress (τ c) t * ((gadgetDisp spec c.val r).1 : ℝ)) =
      (gadgetPos τ t spec r).1 - (((tmplRelCoords spec.1.1).getD r (0, 0)).1 : ℝ) ∧
    (∑ c : Fin K, progress (τ c) t * ((gadgetDisp spec c.val r).2 : ℝ)) =
      (gadgetPos τ t spec r).2 - (((tmplRelCoords spec.1.1).getD r (0, 0)).2 : ℝ) := by
  unfold gadgetPos
  dsimp only
  split_ifs
  all_goals
    simp_rw [gadgetDisp_eq]
    simp [*, mul_add, Finset.sum_add_distrib, sum_eq_ite_coupProg]

private theorem nodePosAt_spine (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (τ : ContinuousSchedule K) (t : ℝ)
    (v : Fin ((buildGridInstance K specs).toShape hv).n) (hsp : v.val < 6 * specs.length) :
    nodePosAt ((buildGridInstance K specs).toOpSystem hv) τ t
        ((buildGridInstance K specs).toShape hv).anchor v = (0, (v.val : ℝ)) := by
  rw [buildGridInstance_nodePosAt K specs hv τ t v]
  have hpos : ((buildGridInstance K specs).toShape hv).pos v = ((0 : ℤ), (v.val : ℤ)) := by
    rw [GridInstance.toShape_pos, ← getD_eq_getElem _ (0, 0)]
    exact buildGridInstance_pos_spine K specs hsp
  have hdisp : ∀ c, dispOf specs c v.val = (0, 0) := fun _ => dispOf_spine hsp
  simp [hpos, hdisp]

private theorem nodePosAt_gadget (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (τ : ContinuousSchedule K) (t : ℝ) {g r : ℕ}
    (hg : g < specs.length) (hr : r < 18)
    (v : Fin ((buildGridInstance K specs).toShape hv).n)
    (hv_eq : v.val = 6 * specs.length + 18 * g + r) :
    nodePosAt ((buildGridInstance K specs).toOpSystem hv) τ t
        ((buildGridInstance K specs).toShape hv).anchor v =
      ((gadgetPos τ t specs[g] r).1,
       (gadgetPos τ t specs[g] r).2 + ((6 * g : ℕ) : ℝ)) := by
  rw [buildGridInstance_nodePosAt K specs hv τ t v]
  have hpos : ((buildGridInstance K specs).toShape hv).pos v =
      (((tmplRelCoords specs[g].1.1).getD r (0, 0)).1,
       ((tmplRelCoords specs[g].1.1).getD r (0, 0)).2 + ((6 * g : ℕ) : ℤ)) := by
    rw [GridInstance.toShape_pos, ← getD_eq_getElem _ (0, 0), hv_eq]
    exact buildGridInstance_pos_gadget K specs hg hr
  have hdisp : ∀ c, dispOf specs c v.val = gadgetDisp specs[g] c r := fun _ => by
    rw [hv_eq]; exact dispOf_gadget hg hr
  have hsx :
      (∑ c : Fin ((buildGridInstance K specs).toOpSystem hv).numCouplings,
        progress (τ c) t * ((dispOf specs c.val v.val).1 : ℝ)) =
      (∑ c : Fin K, progress (τ c) t * ((gadgetDisp specs[g] c.val r).1 : ℝ)) := by
    apply Finset.sum_congr rfl; intro c _; rw [hdisp c.val]
  have hsy :
      (∑ c : Fin ((buildGridInstance K specs).toOpSystem hv).numCouplings,
        progress (τ c) t * ((dispOf specs c.val v.val).2 : ℝ)) =
      (∑ c : Fin K, progress (τ c) t * ((gadgetDisp specs[g] c.val r).2 : ℝ)) := by
    apply Finset.sum_congr rfl; intro c _; rw [hdisp c.val]
  rw [hpos, hsx, hsy, (sum_gadgetDisp_eq τ t specs[g] r).1, (sum_gadgetDisp_eq τ t specs[g] r).2]
  exact Prod.ext (by dsimp; ring) (by dsimp; push_cast; ring)

/-! ### Gadget inequality predicate and soundness -/

/-- The exact progress inequality enforced by a single gadget `spec` at time `t`. -/
@[expose] def GadgetHoldsAt (K : ℕ) (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) : Prop :=
  let tag := spec.1.1
  let a := coupProg τ t spec.1.2.1
  let b := coupProg τ t spec.1.2.2
  let c := coupProg τ t spec.2.1
  let d := coupProg τ t spec.2.2
  if tag = 0 then c ≤ a + b
  else if tag = 1 then a ≤ b
  else if tag = 2 then a + b ≤ 1 + c
  else if tag = 3 then a + b + c ≤ 2 + d
  else ¬ (a < 1 ∧ 0 < b)

/-- `GadgetHoldsAt` specialization for template `0` (`c ≤ a + b`). -/
@[simp] theorem gadgetHoldsAt_zero (K : ℕ) (τ : ContinuousSchedule K) (t : ℝ) (a b c d : ℕ) :
    GadgetHoldsAt K τ t ((0, (a, b)), (c, d)) ↔
      coupProg τ t c ≤ coupProg τ t a + coupProg τ t b := Iff.rfl
/-- `GadgetHoldsAt` specialization for template `1` (`a ≤ b`). -/
@[simp] theorem gadgetHoldsAt_one (K : ℕ) (τ : ContinuousSchedule K) (t : ℝ) (a b c d : ℕ) :
    GadgetHoldsAt K τ t ((1, (a, b)), (c, d)) ↔
      coupProg τ t a ≤ coupProg τ t b := Iff.rfl
/-- `GadgetHoldsAt` specialization for template `2` (`a + b ≤ 1 + c`). -/
@[simp] theorem gadgetHoldsAt_two (K : ℕ) (τ : ContinuousSchedule K) (t : ℝ) (a b c d : ℕ) :
    GadgetHoldsAt K τ t ((2, (a, b)), (c, d)) ↔
      coupProg τ t a + coupProg τ t b ≤ 1 + coupProg τ t c := Iff.rfl
/-- `GadgetHoldsAt` specialization for template `3` (`a + b + c ≤ 2 + d`). -/
@[simp] theorem gadgetHoldsAt_three (K : ℕ) (τ : ContinuousSchedule K) (t : ℝ) (a b c d : ℕ) :
    GadgetHoldsAt K τ t ((3, (a, b)), (c, d)) ↔
      coupProg τ t a + coupProg τ t b + coupProg τ t c ≤ 2 + coupProg τ t d := Iff.rfl
/-- `GadgetHoldsAt` specialization for template `4` (`¬ (a < 1 ∧ 0 < b)`). -/
@[simp] theorem gadgetHoldsAt_four (K : ℕ) (τ : ContinuousSchedule K) (t : ℝ) (a b c d : ℕ) :
    GadgetHoldsAt K τ t ((4, (a, b)), (c, d)) ↔
      ¬ (coupProg τ t a < 1 ∧ 0 < coupProg τ t b) := Iff.rfl

private theorem not_isContractingPair_of_allExpansions {S : Shape} {ops : OpSystem S}
    (hE : ops.AllExpansions) (e₁ e₂ : Entity ops) : ¬ e₁.IsContractingPair e₂ := by
  cases e₁ with
  | exp _ _ _ _ => exact fun h => h
  | orig u =>
    cases e₂ with
    | exp _ _ _ _ => exact fun h => h
    | orig v =>
      intro h
      have hexp := hE u v .contract h
      cases hexp

/-- **Soundness**: absence of node collisions at time `t` implies `GadgetHoldsAt` for every gadget
in `buildGridInstance K specs`. -/
theorem buildGridInstance_gadgetHolds_of_noCollision (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (τ : ContinuousSchedule K) (t : ℝ)
    (hnc : ¬ HasNodeCollisionAtAnchor ((buildGridInstance K specs).toOpSystem hv) τ t
      ((buildGridInstance K specs).toShape hv).anchor)
    {g : ℕ} (hg : g < specs.length) :
    GadgetHoldsAt K τ t specs[g] := by
  let inst := buildGridInstance K specs
  let S := inst.toShape hv
  let ops := inst.toOpSystem hv
  have hE : ops.AllExpansions := buildGridInstance_allExpansions K specs hv
  have hn : S.n = 24 * specs.length := by
    rw [GridInstance.toShape_n]; exact buildGridInstance_positions_length K specs
  let mkV : ∀ r < 18, Fin S.n := fun r hr =>
    ⟨6 * specs.length + 18 * g + r, by rw [hn]; omega⟩
  have hno_ov : ∀ {r₁ r₂ : ℕ} (h1 : r₁ < 18) (h2 : r₂ < 18), r₁ ≠ r₂ →
      ¬ (Box.unitSquare (gadgetPos τ t specs[g] r₁)).Overlaps
        (Box.unitSquare (gadgetPos τ t specs[g] r₂)) := by
    intro r₁ r₂ h1 h2 hne hov
    apply hnc
    refine ⟨.orig (mkV r₁ h1), .orig (mkV r₂ h2), ?_,
      not_isContractingPair_of_allExpansions hE _ _, ?_⟩
    · intro heq
      have hv' : (mkV r₁ h1).val = (mkV r₂ h2).val := congrArg Fin.val (Entity.orig.inj heq)
      dsimp only [mkV] at hv'; omega
    · rw [entityBox_orig ops (τ : ContinuousSchedule ops.numCouplings) t S.anchor (mkV r₁ h1),
        entityBox_orig ops (τ : ContinuousSchedule ops.numCouplings) t S.anchor (mkV r₂ h2),
        nodePosAt_gadget K specs hv τ t hg h1 (mkV r₁ h1) rfl,
        nodePosAt_gadget K specs hv τ t hg h2 (mkV r₂ h2) rfl]
      have htr : ∀ p : ℝ × ℝ,
          Box.unitSquare (p.1, p.2 + ((6 * g : ℕ) : ℝ)) =
            (Box.unitSquare p).translate 0 ((6 * g : ℕ) : ℝ) := fun p => by
        ext <;> simp; ring
      rw [htr, htr, Box.overlaps_translate_iff]
      exact hov
  have ha0 := coupProg_nonneg τ t specs[g].1.2.1
  have ha1 := coupProg_le_one τ t specs[g].1.2.1
  have hb0 := coupProg_nonneg τ t specs[g].1.2.2
  have hb1 := coupProg_le_one τ t specs[g].1.2.2
  have hc0 := coupProg_nonneg τ t specs[g].2.1
  have hc1 := coupProg_le_one τ t specs[g].2.1
  have hd0 := coupProg_nonneg τ t specs[g].2.2
  have hd1 := coupProg_le_one τ t specs[g].2.2
  unfold GadgetHoldsAt
  dsimp only
  split_ifs with ht0 ht1 ht2 ht3
  · by_contra hlt; push Not at hlt
    apply hno_ov (r₁ := 4) (r₂ := 10) (by omega) (by omega) (by omega)
    rw [Box.unitSquare_overlaps_iff]
    simp only [gadgetPos, ht0, tmplRelCoords_zero]
    norm_num [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · by_contra hlt; push Not at hlt
    apply hno_ov (r₁ := 2) (r₂ := 6) (by omega) (by omega) (by omega)
    rw [Box.unitSquare_overlaps_iff]
    simp only [gadgetPos, ht1, tmplRelCoords_one]
    norm_num [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · by_contra hlt; push Not at hlt
    apply hno_ov (r₁ := 4) (r₂ := 11) (by omega) (by omega) (by omega)
    rw [Box.unitSquare_overlaps_iff]
    simp only [gadgetPos, ht2, tmplRelCoords_two]
    norm_num [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · by_contra hlt; push Not at hlt
    apply hno_ov (r₁ := 6) (r₂ := 16) (by omega) (by omega) (by omega)
    rw [Box.unitSquare_overlaps_iff]
    simp only [gadgetPos, ht3, tmplRelCoords_three]
    norm_num [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩
    apply hno_ov (r₁ := 3) (r₂ := 7) (by omega) (by omega) (by omega)
    rw [Box.unitSquare_overlaps_iff]
    have h0' : (specs[g].1.1 == 0) = false := beq_eq_false_iff_ne.mpr ht0
    have h1' : (specs[g].1.1 == 1) = false := beq_eq_false_iff_ne.mpr ht1
    have h2' : (specs[g].1.1 == 2) = false := beq_eq_false_iff_ne.mpr ht2
    have h3' : (specs[g].1.1 == 3) = false := beq_eq_false_iff_ne.mpr ht3
    have hrc := tmplRelCoords_ge_four (show 4 ≤ specs[g].1.1 by omega)
    simp only [gadgetPos, hrc, h0', h1', h2', h3', Bool.false_eq_true, ↓reduceIte]
    norm_num [abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Local entity classification and intra-gadget disjointness -/

private theorem box_disjoint_of_xMax_le_xMin {a b : Box} (h : a.xMax ≤ b.xMin) :
    ¬ a.Overlaps b := fun hov => by linarith [hov.2.2.2.2.2.1]

private theorem box_disjoint_of_yMax_le_yMin {a b : Box} (h : a.yMax ≤ b.yMin) :
    ¬ a.Overlaps b := fun hov => by linarith [hov.2.2.2.2.2.2.2]

private theorem box_disjoint_of_ne_row {a b : Box} {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (h1 : a.yMin = (r₁ : ℝ) ∧ a.yMax = (r₁ : ℝ) + 1)
    (h2 : b.yMin = (r₂ : ℝ) ∧ b.yMax = (r₂ : ℝ) + 1) : ¬ a.Overlaps b := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply box_disjoint_of_yMax_le_yMin
    have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
    linarith [h1.2, h2.1]
  · intro hov
    apply box_disjoint_of_yMax_le_yMin (a := b) (b := a) _ hov.symm
    have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
    linarith [h2.2, h1.1]

private inductive LocalEnt : Type
  | orig (r : ℕ)
  | exp (r₁ r₂ : ℕ)
  deriving DecidableEq

private noncomputable def localBox {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) : LocalEnt → Box
  | .orig r => Box.unitSquare (gadgetPos τ t spec r)
  | .exp r₁ r₂ =>
      expansionBox ((tmplRelCoords spec.1.1).getD r₁ (0, 0))
        ((tmplRelCoords spec.1.1).getD r₂ (0, 0))
        (gadgetPos τ t spec r₁) (gadgetPos τ t spec r₂)

private def validLocalEnts (tag : ℕ) : List LocalEnt :=
  (List.range 18).map LocalEnt.orig ++
    if tag = 0 then [.exp 0 1, .exp 5 6, .exp 7 8]
    else if tag = 1 then [.exp 0 1, .exp 3 4]
    else if tag = 2 then [.exp 0 1, .exp 2 3, .exp 5 6]
    else if tag = 3 then [.exp 0 1, .exp 2 3, .exp 4 5, .exp 7 8]
    else [.exp 2 3, .exp 4 5]

private def localRowOrder (tag : ℕ) : LocalEnt → ℕ × ℕ
  | .orig r =>
    if tag = 0 then
      if r = 0 then (0, 0) else if 1 ≤ r ∧ r ≤ 3 then (0, r + 1)
      else if r = 4 then (1, 0) else if r = 10 then (1, 1)
      else if r = 5 then (2, 0) else if r = 6 then (2, 2) else if r = 7 then (2, 3)
      else if r = 8 then (2, 5) else if r = 9 then (2, 6)
      else (4, r)
    else if tag = 1 then
      if r = 0 then (0, 0) else if r = 1 then (0, 2)
      else if r = 2 then (1, 0) else if r = 6 then (1, 1)
      else if r = 3 then (2, 0) else if r = 4 then (2, 2) else if r = 5 then (2, 3)
      else (4, r)
    else if tag = 2 then
      if r = 0 then (0, 0) else if r = 1 then (0, 2) else if r = 2 then (0, 3)
      else if r = 3 then (0, 5)
      else if r = 4 then (1, 0) else if r = 11 then (1, 1)
      else if r = 5 then (2, 0) else if 6 ≤ r ∧ r ≤ 10 then (2, r - 4)
      else (4, r)
    else
      if r = 0 then (0, 0) else if r = 1 then (0, 2) else if r = 2 then (0, 3)
      else if r = 3 then (0, 5) else if r = 4 then (0, 6) else if r = 5 then (0, 8)
      else if r = 6 then (1, 0) else if r = 16 then (1, 1)
      else if r = 7 then (2, 0) else if 8 ≤ r ∧ r ≤ 15 then (2, r - 6)
      else (4, r)
  | .exp r₁ _ =>
    if tag = 0 then
      if r₁ = 0 then (0, 1) else if r₁ = 5 then (2, 1) else (2, 4)
    else if tag = 1 then
      if r₁ = 0 then (0, 1) else (2, 1)
    else if tag = 2 then
      if r₁ = 0 then (0, 1) else if r₁ = 2 then (0, 4) else (2, 1)
    else
      if r₁ = 0 then (0, 1) else if r₁ = 2 then (0, 4) else if r₁ = 4 then (0, 7) else (2, 1)

private theorem localRowOrder_nodup (tag : ℕ) (ht : tag ≤ 3) :
    ((validLocalEnts tag).map (localRowOrder tag)).Nodup := by
  interval_cases tag <;> decide

private theorem localRowOrder_inj {tag : ℕ} (ht : tag ≤ 3) {e₁ e₂ : LocalEnt}
    (h1 : e₁ ∈ validLocalEnts tag) (h2 : e₂ ∈ validLocalEnts tag)
    (heq : localRowOrder tag e₁ = localRowOrder tag e₂) : e₁ = e₂ := by
  have hnd := localRowOrder_nodup tag ht
  exact (List.nodup_map_iff_inj_on (by interval_cases tag <;> decide)).mp hnd e₁ h1 e₂ h2 heq

private noncomputable def localBounds (tag : ℕ) (a b c d : ℝ) (row ord : ℕ) : ℝ × ℝ :=
  if tag = 0 then
    if row = 0 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + c)
      else ((ord : ℝ) + c, (ord : ℝ) + 1 + c)
    else if row = 1 then
      if ord = 0 then (4 + c, 5 + c) else (5 + a + b, 6 + a + b)
    else if row = 2 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + a)
      else if ord = 2 then (2 + a, 3 + a) else if ord = 3 then (3 + a, 4 + a)
      else if ord = 4 then (4 + a, 4 + a + b) else if ord = 5 then (4 + a + b, 5 + a + b)
      else (5 + a + b, 6 + a + b)
    else ((ord : ℝ) - 10, (ord : ℝ) - 9)
  else if tag = 1 then
    if row = 0 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + a) else (2 + a, 3 + a)
    else if row = 1 then
      if ord = 0 then (2 + a, 3 + a) else (3 + b, 4 + b)
    else if row = 2 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + b)
      else if ord = 2 then (2 + b, 3 + b) else (3 + b, 4 + b)
    else ((ord : ℝ) - 6, (ord : ℝ) - 5)
  else if tag = 2 then
    if row = 0 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + a)
      else if ord = 2 then (2 + a, 3 + a) else if ord = 3 then (3 + a, 4 + a)
      else if ord = 4 then (4 + a, 4 + a + b) else (4 + a + b, 5 + a + b)
    else if row = 1 then
      if ord = 0 then (4 + a + b, 5 + a + b) else (6 + c, 7 + c)
    else if row = 2 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + c)
      else ((ord : ℝ) + c, (ord : ℝ) + 1 + c)
    else ((ord : ℝ) - 11, (ord : ℝ) - 10)
  else
    if row = 0 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + a)
      else if ord = 2 then (2 + a, 3 + a) else if ord = 3 then (3 + a, 4 + a)
      else if ord = 4 then (4 + a, 4 + a + b) else if ord = 5 then (4 + a + b, 5 + a + b)
      else if ord = 6 then (5 + a + b, 6 + a + b) else if ord = 7 then (6 + a + b, 6 + a + b + c)
      else (6 + a + b + c, 7 + a + b + c)
    else if row = 1 then
      if ord = 0 then (6 + a + b + c, 7 + a + b + c) else (9 + d, 10 + d)
    else if row = 2 then
      if ord = 0 then (1, 2) else if ord = 1 then (2, 2 + d)
      else ((ord : ℝ) + d, (ord : ℝ) + 1 + d)
    else ((ord : ℝ) - 16, (ord : ℝ) - 15)

private theorem localBox_eq_bounds_orig {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (tag a' b' c' d' r : ℕ) (ht : tag ≤ 3) (hr : r < 18) :
    let ro := localRowOrder tag (.orig r)
    let xb := localBounds tag (coupProg τ t a') (coupProg τ t b')
      (coupProg τ t c') (coupProg τ t d') ro.1 ro.2
    localBox τ t ((tag, (a', b')), (c', d')) (.orig r) =
      ⟨xb.1, xb.2, (ro.1 : ℝ), (ro.1 : ℝ) + 1⟩ := by
  interval_cases tag
  · interval_cases r <;> (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos])
    all_goals ring
  · interval_cases r <;> (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos])
    all_goals ring
  · interval_cases r <;> (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos])
    all_goals ring
  · interval_cases r <;> (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos])
    all_goals ring

private theorem localBox_eq_bounds {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) (ht : spec.1.1 ≤ 3) {e : LocalEnt} (he : e ∈ validLocalEnts spec.1.1) :
    let ro := localRowOrder spec.1.1 e
    let xb := localBounds spec.1.1
      (coupProg τ t spec.1.2.1) (coupProg τ t spec.1.2.2)
      (coupProg τ t spec.2.1) (coupProg τ t spec.2.2) ro.1 ro.2
    localBox τ t spec e = ⟨xb.1, xb.2, (ro.1 : ℝ), (ro.1 : ℝ) + 1⟩ := by
  rcases spec with ⟨⟨tag, ⟨a', b'⟩⟩, ⟨c', d'⟩⟩
  dsimp only at ht he ⊢
  cases e with
  | orig r =>
    have hr : r < 18 := by
      simp only [validLocalEnts, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with ⟨r', hr', heq⟩ | h2
      · cases heq; exact hr'
      · split_ifs at h2 <;> simp at h2
    exact localBox_eq_bounds_orig τ t tag a' b' c' d' r ht hr
  | exp r₁ r₂ =>
    interval_cases tag <;>
      (simp only [validLocalEnts, List.mem_append, List.mem_map, List.mem_range, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        List.mem_cons, List.not_mem_nil, or_false] at he;
       rcases he with ⟨_, _, h⟩ | he; · cases h)
    · rcases he with h | h | h <;> cases h <;>
        (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos, expansionBox_eq])
      all_goals ring
    · rcases he with h | h <;> cases h <;>
        (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos, expansionBox_eq])
      all_goals ring
    · rcases he with h | h | h <;> cases h <;>
        (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos, expansionBox_eq])
      all_goals ring
    · rcases he with h | h | h | h <;> cases h <;>
        (ext <;> simp [localBox, localRowOrder, localBounds, gadgetPos, expansionBox_eq])
      all_goals ring

private def maxOrd (tag row : ℕ) : ℕ :=
  if tag = 0 then if row = 0 then 4 else if row = 1 then 1 else if row = 2 then 6 else 17
  else if tag = 1 then if row = 0 then 2 else if row = 1 then 1 else if row = 2 then 3 else 17
  else if tag = 2 then if row = 0 then 5 else if row = 1 then 1 else if row = 2 then 6 else 17
  else if row = 0 then 8 else if row = 1 then 1 else if row = 2 then 9 else 17

private theorem localRowOrder_props (tag : ℕ) (ht : tag ≤ 3) :
    ∀ e ∈ validLocalEnts tag,
      let ro := localRowOrder tag e
      (ro.1 = 0 ∨ ro.1 = 1 ∨ ro.1 = 2 ∨ ro.1 = 4) ∧
      ro.2 ≤ maxOrd tag ro.1 ∧
      (ro.1 = 4 →
        (tag = 0 → 11 ≤ ro.2) ∧ (tag = 1 → 7 ≤ ro.2) ∧
        (tag = 2 → 12 ≤ ro.2) ∧ (tag = 3 → 17 ≤ ro.2)) := by
  interval_cases tag <;> decide

private theorem localBounds_mono {tag : ℕ} (ht : tag ≤ 3) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hholds :
      if tag = 0 then c ≤ a + b
      else if tag = 1 then a ≤ b
      else if tag = 2 then a + b ≤ 1 + c
      else a + b + c ≤ 2 + d)
    {row o₁ o₂ : ℕ} (hrow : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 4)
    (ho1 : o₁ ≤ maxOrd tag row) (ho2 : o₂ ≤ maxOrd tag row) (h12 : o₁ < o₂) :
    (localBounds tag a b c d row o₁).2 ≤ (localBounds tag a b c d row o₂).1 := by
  have hcast : (o₁ : ℝ) + 1 ≤ (o₂ : ℝ) := by exact_mod_cast h12
  interval_cases tag
  · simp only [↓reduceIte] at hholds
    rcases hrow with rfl | rfl | rfl | rfl
    · have hge2 : ∀ m : ℕ, 2 ≤ m → (2 : ℝ) ≤ (m : ℝ) := fun m hm => by exact_mod_cast hm
      unfold localBounds
      simp only [↓reduceIte]
      by_cases h1 : o₁ = 0
      · subst h1; by_cases h2 : o₂ = 1
        · subst h2; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]; linarith
        · simp only [↓reduceIte, show o₂ ≠ 0 by omega, h2]; linarith [hge2 o₂ (by omega)]
      · by_cases h1' : o₁ = 1
        · subst h1'; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show o₂ ≠ 0 by omega, show o₂ ≠ 1 by omega]; linarith [hge2 o₂ (by omega)]
        · simp only [h1, h1', show o₂ ≠ 0 by omega, show o₂ ≠ 1 by omega, ↓reduceIte]; linarith
    · have h1 : o₁ = 0 := by dsimp [maxOrd] at ho1 ho2; omega
      have h2 : o₂ = 1 := by dsimp [maxOrd] at ho1 ho2; omega
      subst h1 h2; simp only [localBounds, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; linarith
    · have h1 : o₁ ≤ 6 := ho1; have h2 : o₂ ≤ 6 := ho2
      interval_cases o₁ <;> interval_cases o₂ <;>
        first | omega | (simp only [localBounds, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
          show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega,
          show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega,
          show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega,
          show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 0 by omega,
          show (6 : ℕ) ≠ 1 by omega, show (6 : ℕ) ≠ 2 by omega, show (6 : ℕ) ≠ 3 by omega,
          show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega]; linarith)
    · simp only [localBounds, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]; linarith
  · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hholds
    rcases hrow with rfl | rfl | rfl | rfl
    · have h1 : o₁ ≤ 2 := ho1; have h2 : o₂ ≤ 2 := ho2
      interval_cases o₁ <;> interval_cases o₂ <;>
        first | omega | (simp only [localBounds, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; linarith)
    · have h1 : o₁ = 0 := by dsimp [maxOrd] at ho1 ho2; omega
      have h2 : o₂ = 1 := by dsimp [maxOrd] at ho1 ho2; omega
      subst h1 h2; simp only [localBounds, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; linarith
    · have h1 : o₁ ≤ 3 := ho1; have h2 : o₂ ≤ 3 := ho2
      interval_cases o₁ <;> interval_cases o₂ <;>
        first | omega | (simp only [localBounds, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
          show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]; linarith)
    · simp only [localBounds, show (1 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 0 by omega,
        show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]; linarith
  · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hholds
    rcases hrow with rfl | rfl | rfl | rfl
    · have h1 : o₁ ≤ 5 := ho1; have h2 : o₂ ≤ 5 := ho2
      interval_cases o₁ <;> interval_cases o₂ <;>
        first | omega | (simp only [localBounds, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
          show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega,
          show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega,
          show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega,
          show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]; linarith)
    · have h1 : o₁ = 0 := by dsimp [maxOrd] at ho1 ho2; omega
      have h2 : o₂ = 1 := by dsimp [maxOrd] at ho1 ho2; omega
      subst h1 h2
      simp only [localBounds, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; linarith
    · have hge2 : ∀ m : ℕ, 2 ≤ m → (2 : ℝ) ≤ (m : ℝ) := fun m hm => by exact_mod_cast hm
      unfold localBounds
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      by_cases h1 : o₁ = 0
      · subst h1; by_cases h2 : o₂ = 1
        · subst h2; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]; linarith
        · simp only [↓reduceIte, show o₂ ≠ 0 by omega, h2]; linarith [hge2 o₂ (by omega)]
      · by_cases h1' : o₁ = 1
        · subst h1'; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show o₂ ≠ 0 by omega, show o₂ ≠ 1 by omega]; linarith [hge2 o₂ (by omega)]
        · simp only [h1, h1', show o₂ ≠ 0 by omega, show o₂ ≠ 1 by omega, ↓reduceIte]; linarith
    · simp only [localBounds, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
        ↓reduceIte]; linarith
  · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hholds
    rcases hrow with rfl | rfl | rfl | rfl
    · have h1 : o₁ ≤ 8 := ho1; have h2 : o₂ ≤ 8 := ho2
      interval_cases o₁ <;> interval_cases o₂ <;>
        first | omega | (simp only [localBounds, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
          show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega,
          show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega,
          show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega,
          show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 0 by omega,
          show (6 : ℕ) ≠ 1 by omega, show (6 : ℕ) ≠ 2 by omega, show (6 : ℕ) ≠ 3 by omega,
          show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega, show (7 : ℕ) ≠ 0 by omega,
          show (7 : ℕ) ≠ 1 by omega, show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega,
          show (7 : ℕ) ≠ 4 by omega, show (7 : ℕ) ≠ 5 by omega, show (7 : ℕ) ≠ 6 by omega,
          show (8 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 1 by omega, show (8 : ℕ) ≠ 2 by omega,
          show (8 : ℕ) ≠ 3 by omega, show (8 : ℕ) ≠ 4 by omega, show (8 : ℕ) ≠ 5 by omega,
          show (8 : ℕ) ≠ 6 by omega, show (8 : ℕ) ≠ 7 by omega, ↓reduceIte]; linarith)
    · have h1 : o₁ = 0 := by dsimp [maxOrd] at ho1 ho2; omega
      have h2 : o₂ = 1 := by dsimp [maxOrd] at ho1 ho2; omega
      subst h1 h2
      simp only [localBounds, show (1 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]; linarith
    · have hge2 : ∀ m : ℕ, 2 ≤ m → (2 : ℝ) ≤ (m : ℝ) := fun m hm => by exact_mod_cast hm
      unfold localBounds
      simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      by_cases h1 : o₁ = 0
      · subst h1; by_cases h2 : o₂ = 1
        · subst h2; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]; linarith
        · simp only [↓reduceIte, show o₂ ≠ 0 by omega, h2]; linarith [hge2 o₂ (by omega)]
      · by_cases h1' : o₁ = 1
        · subst h1'; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show o₂ ≠ 0 by omega, show o₂ ≠ 1 by omega]; linarith [hge2 o₂ (by omega)]
        · simp only [h1, h1', show o₂ ≠ 0 by omega, show o₂ ≠ 1 by omega, ↓reduceIte]; linarith
    · simp only [localBounds, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]; linarith

private theorem local_tag4_box {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) (ht : ¬ spec.1.1 ≤ 3) {e : LocalEnt} (he : e ∈ validLocalEnts spec.1.1) :
    let a := coupProg τ t spec.1.2.1
    let b := coupProg τ t spec.1.2.2
    let B := localBox τ t spec e
    (e = .orig 0 ∧ B = ⟨1, 2, 0, 1⟩) ∨
    (e = .orig 1 ∧ B = ⟨2, 3, 0, 1⟩) ∨
    (e = .orig 2 ∧ B = ⟨3, 4, 0, 1⟩) ∨
    (e = .exp 2 3 ∧ B = ⟨3, 4, 1, 1 + b⟩) ∨
    (e = .orig 3 ∧ B = ⟨3, 4, 1 + b, 2 + b⟩) ∨
    (e = .orig 7 ∧ B = ⟨3 + a, 4 + a, 2, 3⟩) ∨
    (e = .orig 4 ∧ B = ⟨1, 2, 3, 4⟩) ∨
    (e = .exp 4 5 ∧ B = ⟨2, 2 + a, 3, 4⟩) ∨
    (e = .orig 5 ∧ B = ⟨2 + a, 3 + a, 3, 4⟩) ∨
    (e = .orig 6 ∧ B = ⟨3 + a, 4 + a, 3, 4⟩) ∨
    (∃ r, 8 ≤ r ∧ r < 18 ∧ e = .orig r ∧
      B = ⟨((r - 7 : ℕ) : ℝ), ((r - 7 : ℕ) : ℝ) + 1, 4, 5⟩) := by
  have h0' : (spec.1.1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h1' : (spec.1.1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h2' : (spec.1.1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h3' : (spec.1.1 == 3) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hrc := tmplRelCoords_ge_four (show 4 ≤ spec.1.1 by omega)
  simp only [validLocalEnts, show spec.1.1 ≠ 0 by omega, show spec.1.1 ≠ 1 by omega,
    show spec.1.1 ≠ 2 by omega, show spec.1.1 ≠ 3 by omega, ↓reduceIte,
    List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨r, hr, rfl⟩ | rfl | rfl
  · interval_cases r
    · left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3']; norm_num
    · right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3']; norm_num
    · right; right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3']; norm_num
    · right; right; right; right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3'] <;> ring
    · right; right; right; right; right; right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3'] <;> norm_num
    · right; right; right; right; right; right; right; right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3'] <;> ring
    · right; right; right; right; right; right; right; right; right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3'] <;> ring
    · right; right; right; right; right; left; refine ⟨rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3'] <;> ring
    all_goals
      right; right; right; right; right; right; right; right; right; right
      refine ⟨_, by omega, by omega, rfl, ?_⟩
      ext <;> simp [localBox, gadgetPos, hrc, h0', h1', h2', h3']; norm_num
  · right; right; right; left; refine ⟨rfl, ?_⟩
    simp only [localBox, gadgetPos, hrc, expansionBox_eq, h0', h1', h2', h3',
      Bool.false_eq_true, ↓reduceIte]
    ext <;> dsimp <;> norm_num
  · right; right; right; right; right; right; right; left; refine ⟨rfl, ?_⟩
    simp only [localBox, gadgetPos, hrc, expansionBox_eq, h0', h1', h2', h3',
      Bool.false_eq_true, ↓reduceIte]
    ext <;> dsimp <;> norm_num

private theorem localBox_bounds {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) {e : LocalEnt} (he : e ∈ validLocalEnts spec.1.1) :
    1 ≤ (localBox τ t spec e).xMin ∧
    0 ≤ (localBox τ t spec e).yMin ∧
    (localBox τ t spec e).yMax ≤ 5 := by
  have ha0 := coupProg_nonneg τ t spec.1.2.1
  have hb0 := coupProg_nonneg τ t spec.1.2.2
  have hb1 := coupProg_le_one τ t spec.1.2.2
  have hc0 := coupProg_nonneg τ t spec.2.1
  have hd0 := coupProg_nonneg τ t spec.2.2
  by_cases ht : spec.1.1 ≤ 3
  · rw [localBox_eq_bounds τ t spec ht he]
    dsimp only
    rcases localRowOrder_props spec.1.1 ht e he with ⟨hrow, _, h4⟩
    refine ⟨?_, by exact_mod_cast Nat.zero_le _,
      by exact_mod_cast (show (localRowOrder spec.1.1 e).1 + 1 ≤ 5 by omega)⟩
    rcases spec with ⟨⟨tag, ⟨a', b'⟩⟩, ⟨c', d'⟩⟩
    dsimp only at ht he hrow h4 ha0 hb0 hc0 hd0 ⊢
    interval_cases tag
    · rcases hrow with hrow | hrow | hrow | hrow
      · simp only [localBounds, hrow, ↓reduceIte]
        split_ifs <;>
          first | linarith |
            (have : (2 : ℝ) ≤ ((localRowOrder 0 e).2 : ℝ) :=
              by exact_mod_cast (show 2 ≤ (localRowOrder 0 e).2 by omega)
             linarith)
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
          show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]
        have : (11 : ℝ) ≤ ((localRowOrder 0 e).2 : ℝ) := by exact_mod_cast (h4 hrow).1 rfl
        linarith
    · rcases hrow with hrow | hrow | hrow | hrow
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 0 by omega,
          show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]
        have : (7 : ℝ) ≤ ((localRowOrder 1 e).2 : ℝ) := by exact_mod_cast (h4 hrow).2.1 rfl
        linarith
    · rcases hrow with hrow | hrow | hrow | hrow
      · simp only [localBounds, hrow, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          ↓reduceIte]
        split_ifs <;>
          first | linarith |
            (have : (2 : ℝ) ≤ ((localRowOrder 2 e).2 : ℝ) :=
              by exact_mod_cast (show 2 ≤ (localRowOrder 2 e).2 by omega)
             linarith)
      · simp only [localBounds, hrow, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
          ↓reduceIte]
        have : (12 : ℝ) ≤ ((localRowOrder 2 e).2 : ℝ) := by exact_mod_cast (h4 hrow).2.2.1 rfl
        linarith
    · rcases hrow with hrow | hrow | hrow | hrow
      · simp only [localBounds, hrow, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (1 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega,
          show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [localBounds, hrow, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
          ↓reduceIte]
        split_ifs <;>
          first | linarith |
            (have : (2 : ℝ) ≤ ((localRowOrder 3 e).2 : ℝ) :=
              by exact_mod_cast (show 2 ≤ (localRowOrder 3 e).2 by omega)
             linarith)
      · simp only [localBounds, hrow, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
          show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]
        have : (17 : ℝ) ≤ ((localRowOrder 3 e).2 : ℝ) := by exact_mod_cast (h4 hrow).2.2.2 rfl
        linarith
  · rcases local_tag4_box τ t spec ht he with
      ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ |
      ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨r, hr1, _, _, hB⟩ <;>
      rw [hB] <;> dsimp only <;>
      first | exact ⟨by linarith, by linarith, by linarith⟩ |
        exact ⟨by exact_mod_cast (show 1 ≤ r - 7 by omega), by norm_num, by norm_num⟩

private theorem localBox_disjoint_of_holds {K : ℕ} (τ : ContinuousSchedule K) (t : ℝ)
    (spec : GadgetSpec) (hholds : GadgetHoldsAt K τ t spec)
    {e₁ e₂ : LocalEnt} (h1 : e₁ ∈ validLocalEnts spec.1.1) (h2 : e₂ ∈ validLocalEnts spec.1.1)
    (hne : e₁ ≠ e₂) :
    ¬ (localBox τ t spec e₁).Overlaps (localBox τ t spec e₂) := by
  have ha0 := coupProg_nonneg τ t spec.1.2.1
  have hb0 := coupProg_nonneg τ t spec.1.2.2
  have hb1 := coupProg_le_one τ t spec.1.2.2
  have hc0 := coupProg_nonneg τ t spec.2.1
  have hd0 := coupProg_nonneg τ t spec.2.2
  by_cases ht : spec.1.1 ≤ 3
  · rw [localBox_eq_bounds τ t spec ht h1, localBox_eq_bounds τ t spec ht h2]
    by_cases hrow : (localRowOrder spec.1.1 e₁).1 = (localRowOrder spec.1.1 e₂).1
    · have ho_ne : (localRowOrder spec.1.1 e₁).2 ≠ (localRowOrder spec.1.1 e₂).2 := fun h =>
        hne (localRowOrder_inj ht h1 h2 (Prod.ext hrow h))
      have hr1 := localRowOrder_props spec.1.1 ht e₁ h1
      have hr2 := localRowOrder_props spec.1.1 ht e₂ h2
      have hh' :
          if spec.1.1 = 0 then coupProg τ t spec.2.1 ≤
            coupProg τ t spec.1.2.1 + coupProg τ t spec.1.2.2
          else if spec.1.1 = 1 then coupProg τ t spec.1.2.1 ≤ coupProg τ t spec.1.2.2
          else if spec.1.1 = 2 then coupProg τ t spec.1.2.1 + coupProg τ t spec.1.2.2 ≤
            1 + coupProg τ t spec.2.1
          else coupProg τ t spec.1.2.1 + coupProg τ t spec.1.2.2 + coupProg τ t spec.2.1 ≤
            2 + coupProg τ t spec.2.2 := by
        unfold GadgetHoldsAt at hholds
        dsimp only at hholds
        rcases (show spec.1.1 = 0 ∨ spec.1.1 = 1 ∨ spec.1.1 = 2 ∨ spec.1.1 = 3 by omega) with
          h | h | h | h <;> simp_all
      rcases Nat.lt_or_gt_of_ne ho_ne with hlt | hgt
      · apply box_disjoint_of_xMax_le_xMin
        dsimp only; rw [hrow]
        exact localBounds_mono ht ha0 hb0 hc0 hd0 hh' (hrow ▸ hr1.1)
          (hrow ▸ hr1.2.1) hr2.2.1 hlt
      · intro hov
        apply box_disjoint_of_xMax_le_xMin _ hov.symm
        dsimp only; rw [← hrow]
        exact localBounds_mono ht ha0 hb0 hc0 hd0 hh' hr1.1
          (hrow.symm ▸ hr2.2.1) hr1.2.1 hgt
    · exact box_disjoint_of_ne_row hrow ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  · have hholds4 : ¬ (coupProg τ t spec.1.2.1 < 1 ∧ 0 < coupProg τ t spec.1.2.2) := by
      unfold GadgetHoldsAt at hholds
      dsimp only at hholds
      simp only [show spec.1.1 ≠ 0 by omega, show spec.1.1 ≠ 1 by omega,
        show spec.1.1 ≠ 2 by omega, show spec.1.1 ≠ 3 by omega, ↓reduceIte] at hholds
      exact hholds
    have hcase : ∀ e ∈ validLocalEnts spec.1.1,
        let B := localBox τ t spec e
        (B.yMin = 0 ∧ B.yMax = 1 ∧ ∃ k : ℕ, e = .orig k ∧ B.xMin = (k : ℝ) + 1 ∧
          B.xMax = (k : ℝ) + 2) ∨
        (1 ≤ B.yMin ∧ B.yMax ≤ 3 ∧
          ((e = .exp 2 3 ∧ B = ⟨3, 4, 1, 1 + coupProg τ t spec.1.2.2⟩) ∨
           (e = .orig 3 ∧ B = ⟨3, 4, 1 + coupProg τ t spec.1.2.2, 2 + coupProg τ t spec.1.2.2⟩) ∨
           (e = .orig 7 ∧ B = ⟨3 + coupProg τ t spec.1.2.1, 4 + coupProg τ t spec.1.2.1, 2, 3⟩))) ∨
        (B.yMin = 3 ∧ B.yMax = 4 ∧
          ((e = .orig 4 ∧ B.xMin = 1 ∧ B.xMax = 2) ∨
           (e = .exp 4 5 ∧ B.xMin = 2 ∧ B.xMax = 2 + coupProg τ t spec.1.2.1) ∨
           (e = .orig 5 ∧ B.xMin = 2 + coupProg τ t spec.1.2.1 ∧
             B.xMax = 3 + coupProg τ t spec.1.2.1) ∨
           (e = .orig 6 ∧ B.xMin = 3 + coupProg τ t spec.1.2.1 ∧
             B.xMax = 4 + coupProg τ t spec.1.2.1))) ∨
        (B.yMin = 4 ∧ B.yMax = 5 ∧ ∃ r : ℕ, e = .orig r ∧
          B.xMin = ((r - 7 : ℕ) : ℝ) ∧ B.xMax = ((r - 7 : ℕ) : ℝ) + 1 ∧ 8 ≤ r) := by
      intro e he
      rcases local_tag4_box τ t spec ht he with
        ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨rfl, hB⟩ |
        ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨rfl, hB⟩ | ⟨r, hr1, _, rfl, hB⟩
      · left; rw [hB]; exact ⟨rfl, rfl, 0, rfl, by norm_num, by norm_num⟩
      · left; rw [hB]; exact ⟨rfl, rfl, 1, rfl, by norm_num, by norm_num⟩
      · left; rw [hB]; exact ⟨rfl, rfl, 2, rfl, by norm_num, by norm_num⟩
      · right; left; rw [hB]; exact ⟨by linarith, by linarith, Or.inl ⟨rfl, rfl⟩⟩
      · right; left; rw [hB]; exact ⟨by linarith, by linarith, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · right; left; rw [hB]; exact ⟨by linarith, by linarith, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · right; right; left; rw [hB]; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · right; right; left; rw [hB]; exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · right; right; left; rw [hB]; exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · right; right; left; rw [hB]; exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
      · right; right; right; rw [hB]; exact ⟨rfl, rfl, r, rfl, rfl, rfl, hr1⟩
    rcases hcase e₁ h1 with ⟨hy1, hy1', k₁, rfl, hx1, hx1'⟩ | ⟨hy1, hy1', hm1⟩ |
        ⟨hy1, hy1', ht1⟩ | ⟨hy1, hy1', r₁, rfl, hx1, hx1', hr1⟩ <;>
      rcases hcase e₂ h2 with ⟨hy2, hy2', k₂, rfl, hx2, hx2'⟩ | ⟨hy2, hy2', hm2⟩ |
        ⟨hy2, hy2', ht2⟩ | ⟨hy2, hy2', r₂, rfl, hx2, hx2', hr2⟩
    · intro hov
      have hkn : k₁ ≠ k₂ := fun h => hne (congrArg LocalEnt.orig h)
      rcases Nat.lt_or_gt_of_ne hkn with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith [hov.2.2.2.2.2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith [hov.2.2.2.2.1]
    · exact box_disjoint_of_yMax_le_yMin (by linarith)
    · exact box_disjoint_of_yMax_le_yMin (by linarith)
    · exact box_disjoint_of_yMax_le_yMin (by linarith)
    · exact fun hov => box_disjoint_of_yMax_le_yMin (by linarith) hov.symm
    · rcases hm1 with ⟨rfl, hB1⟩ | ⟨rfl, hB1⟩ | ⟨rfl, hB1⟩ <;>
        rcases hm2 with ⟨rfl, hB2⟩ | ⟨rfl, hB2⟩ | ⟨rfl, hB2⟩ <;>
        try exact absurd rfl hne
      all_goals
        rw [hB1, hB2]
        intro hov; rw [Box.overlaps_iff] at hov; dsimp only at hov
        first | linarith | (apply hholds4; exact ⟨by linarith, by linarith⟩)
    · exact box_disjoint_of_yMax_le_yMin (by linarith)
    · exact box_disjoint_of_yMax_le_yMin (by linarith)
    · exact fun hov => box_disjoint_of_yMax_le_yMin (by linarith) hov.symm
    · exact fun hov => box_disjoint_of_yMax_le_yMin (by linarith) hov.symm
    · rcases ht1 with ⟨rfl, hx1, hx1'⟩ | ⟨rfl, hx1, hx1'⟩ |
          ⟨rfl, hx1, hx1'⟩ | ⟨rfl, hx1, hx1'⟩ <;>
        rcases ht2 with ⟨rfl, hx2, hx2'⟩ | ⟨rfl, hx2, hx2'⟩ |
          ⟨rfl, hx2, hx2'⟩ | ⟨rfl, hx2, hx2'⟩ <;>
        try exact absurd rfl hne
      all_goals intro hov; rw [Box.overlaps_iff] at hov; linarith
    · exact box_disjoint_of_yMax_le_yMin (by linarith)
    · exact fun hov => box_disjoint_of_yMax_le_yMin (by linarith) hov.symm
    · exact fun hov => box_disjoint_of_yMax_le_yMin (by linarith) hov.symm
    · exact fun hov => box_disjoint_of_yMax_le_yMin (by linarith) hov.symm
    · intro hov
      have hrn : r₁ ≠ r₂ := fun h => hne (congrArg LocalEnt.orig h)
      rcases Nat.lt_or_gt_of_ne hrn with hlt | hgt
      · have : ((r₁ - 7 : ℕ) : ℝ) + 1 ≤ ((r₂ - 7 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r₁ - 7 + 1 ≤ r₂ - 7)
        linarith [hov.2.2.2.2.2.1]
      · have : ((r₂ - 7 : ℕ) : ℝ) + 1 ≤ ((r₁ - 7 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r₂ - 7 + 1 ≤ r₁ - 7)
        linarith [hov.2.2.2.2.1]

/-- **Global Completeness**: if `GadgetHoldsAt` holds for every gadget at every time `t`, then
`buildGridInstance K specs` has no collisions under `τ`. -/
theorem buildGridInstance_noCollision_of_gadgetHolds (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (τ : ContinuousSchedule K)
    (hholds : ∀ t : ℝ, ∀ g (hg : g < specs.length), GadgetHoldsAt K τ t specs[g]) :
    ¬ HasCollision ((buildGridInstance K specs).toOpSystem hv) τ := by
  let inst := buildGridInstance K specs
  let S := inst.toShape hv
  let ops := inst.toOpSystem hv
  have hn : S.n = 24 * specs.length := by
    rw [GridInstance.toShape_n]; exact buildGridInstance_positions_length K specs
  have hclass : ∀ (t : ℝ) (e : Entity ops),
      (∃ y : ℕ, y < 6 * specs.length ∧
        (∃ v : Fin S.n, e = .orig v ∧ v.val = y) ∧
        entityBox ops τ t S.anchor e = ⟨0, 1, (y : ℝ), (y : ℝ) + 1⟩) ∨
      (∃ (g : ℕ) (hg : g < specs.length) (le : LocalEnt),
        le ∈ validLocalEnts specs[g].1.1 ∧
        (∀ r, le = .orig r → ∃ v : Fin S.n, e = .orig v ∧ v.val = 6 * specs.length + 18 * g + r) ∧
        (∀ r₁ r₂, le = .exp r₁ r₂ →
          ∃ u v hlt hexp, e = .exp u v hlt hexp ∧
            u.val = 6 * specs.length + 18 * g + r₁ ∧ v.val = 6 * specs.length + 18 * g + r₂) ∧
        entityBox ops τ t S.anchor e =
          (localBox τ t specs[g] le).translate 0 ((6 * g : ℕ) : ℝ)) := by
    intro t e
    cases e with
    | orig v =>
      by_cases hsp : v.val < 6 * specs.length
      · left
        refine ⟨v.val, hsp, ⟨v, rfl, rfl⟩, ?_⟩
        rw [entityBox_orig ops (τ : ContinuousSchedule ops.numCouplings) t S.anchor v,
          nodePosAt_spine K specs hv τ t v hsp]
        ext <;> simp
      · right
        let g := (v.val - 6 * specs.length) / 18
        let r := (v.val - 6 * specs.length) % 18
        have hlt_n : v.val < 24 * specs.length := by rw [← hn]; exact v.isLt
        have hg : g < specs.length := by omega
        have hr : r < 18 := by omega
        have hv_eq : v.val = 6 * specs.length + 18 * g + r := by omega
        refine ⟨g, hg, .orig r, ?_,
          (fun _ h => ⟨v, rfl, by cases h; exact hv_eq⟩),
          (fun _ _ h => by cases h), ?_⟩
        · simp only [validLocalEnts, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl ⟨r, hr, rfl⟩
        · rw [entityBox_orig ops (τ : ContinuousSchedule ops.numCouplings) t S.anchor v,
            nodePosAt_gadget K specs hv τ t hg hr v hv_eq]
          unfold localBox
          ext <;> simp; ring
    | exp u v hlt hexp =>
      right
      have hexp' := hexp
      rw [GridInstance.toOpSystem_op] at hexp'
      cases hfo : inst.findOp u.val v.val with
      | none => rw [hfo] at hexp'; cases hexp'
      | some o =>
        have hmem := List.mem_of_find?_eq_some hfo
        have hpred := List.find?_some hfo
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
        rw [buildGridInstance_ops, List.mem_flatMap] at hmem
        rcases hmem with ⟨sg, hsg, hgo⟩
        rcases List.getElem_of_mem hsg with ⟨g, hg, hsgeq⟩
        rw [List.getElem_zipIdx] at hsgeq
        have hg' : g < specs.length := by simpa using hg
        have hsg1 : sg.1 = specs[g] := (congrArg Prod.fst hsgeq).symm
        have hsg2 : sg.2 = g := by simpa using (congrArg Prod.snd hsgeq).symm
        rw [hsg1, hsg2] at hgo
        have hfinish : ∀ r₁ r₂, r₁ < r₂ → r₂ < 18 →
            LocalEnt.exp r₁ r₂ ∈ validLocalEnts specs[g].1.1 →
            o.1 = (6 * specs.length + 18 * g + r₁, 6 * specs.length + 18 * g + r₂) →
            ∃ (g' : ℕ) (hg'' : g' < specs.length) (le : LocalEnt),
              le ∈ validLocalEnts specs[g'].1.1 ∧
              (∀ r, le = .orig r →
                ∃ w : Fin S.n, Entity.exp u v hlt hexp = .orig w ∧
                  w.val = 6 * specs.length + 18 * g' + r) ∧
              (∀ a b, le = .exp a b →
                ∃ u' v' hlt' hexp', Entity.exp u v hlt hexp = .exp u' v' hlt' hexp' ∧
                  u'.val = 6 * specs.length + 18 * g' + a ∧
                  v'.val = 6 * specs.length + 18 * g' + b) ∧
              entityBox ops τ t S.anchor (.exp u v hlt hexp) =
                (localBox τ t specs[g'] le).translate 0 ((6 * g' : ℕ) : ℝ) := by
          intro r₁ r₂ h12 hr2 hval ho1
          have huv_lt : u.val < v.val := hlt
          rw [ho1] at hpred
          have hu_eq : u.val = 6 * specs.length + 18 * g + r₁ := by
            rcases hpred with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hv_eq : v.val = 6 * specs.length + 18 * g + r₂ := by
            rcases hpred with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hpu : S.pos u =
              (((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).1,
               ((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).2 + ((6 * g : ℕ) : ℤ)) := by
            rw [GridInstance.toShape_pos, ← getD_eq_getElem _ (0, 0), hu_eq]
            exact buildGridInstance_pos_gadget K specs hg' (by omega)
          have hpv : S.pos v =
              (((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).1,
               ((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).2 + ((6 * g : ℕ) : ℤ)) := by
            rw [GridInstance.toShape_pos, ← getD_eq_getElem _ (0, 0), hv_eq]
            exact buildGridInstance_pos_gadget K specs hg' hr2
          refine ⟨g, hg', .exp r₁ r₂, hval,
            (fun _ h => by cases h),
            (fun a b h => by cases h; exact ⟨u, v, hlt, hexp, rfl, hu_eq, hv_eq⟩), ?_⟩
          rw [entityBox_exp ops (τ : ContinuousSchedule ops.numCouplings) t S.anchor u v hlt hexp,
            nodePosAt_gadget K specs hv τ t hg' (by omega) u hu_eq,
            nodePosAt_gadget K specs hv τ t hg' hr2 v hv_eq, hpu, hpv]
          unfold localBox
          dsimp only
          rw [expansionBox_eq, expansionBox_eq]
          dsimp only
          have hcond : ∀ p q : ℤ × ℤ, ∀ k : ℤ,
              (q.2 + k = p.2 + k + 1 ↔ q.2 = p.2 + 1) := fun _ _ _ => by omega
          simp only [hcond]
          split_ifs <;> ext <;> simp <;> ring
        rw [gadgetOps_eq] at hgo
        split_ifs at hgo with h0 h1 h2 h3
        · have ht0 : specs[g].1.1 = 0 := beq_iff_eq.mp h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
          rcases hgo with rfl | rfl | rfl
          · exact hfinish 0 1 (by omega) (by omega) (by simp [validLocalEnts, ht0]) rfl
          · exact hfinish 5 6 (by omega) (by omega) (by simp [validLocalEnts, ht0]) rfl
          · exact hfinish 7 8 (by omega) (by omega) (by simp [validLocalEnts, ht0]) rfl
        · have ht1 : specs[g].1.1 = 1 := beq_iff_eq.mp h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
          rcases hgo with rfl | rfl
          · exact hfinish 0 1 (by omega) (by omega) (by simp [validLocalEnts, ht1]) rfl
          · exact hfinish 3 4 (by omega) (by omega) (by simp [validLocalEnts, ht1]) rfl
        · have ht2 : specs[g].1.1 = 2 := beq_iff_eq.mp h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
          rcases hgo with rfl | rfl | rfl
          · exact hfinish 0 1 (by omega) (by omega) (by simp [validLocalEnts, ht2]) rfl
          · exact hfinish 2 3 (by omega) (by omega) (by simp [validLocalEnts, ht2]) rfl
          · exact hfinish 5 6 (by omega) (by omega) (by simp [validLocalEnts, ht2]) rfl
        · have ht3 : specs[g].1.1 = 3 := beq_iff_eq.mp h3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
          rcases hgo with rfl | rfl | rfl | rfl
          · exact hfinish 0 1 (by omega) (by omega) (by simp [validLocalEnts, ht3]) rfl
          · exact hfinish 2 3 (by omega) (by omega) (by simp [validLocalEnts, ht3]) rfl
          · exact hfinish 4 5 (by omega) (by omega) (by simp [validLocalEnts, ht3]) rfl
          · exact hfinish 7 8 (by omega) (by omega) (by simp [validLocalEnts, ht3]) rfl
        · have hne0 : specs[g].1.1 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
          have hne1 : specs[g].1.1 ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
          have hne2 : specs[g].1.1 ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
          have hne3 : specs[g].1.1 ≠ 3 := fun h => h3 (beq_iff_eq.mpr h)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
          rcases hgo with rfl | rfl
          · exact hfinish 2 3 (by omega) (by omega)
              (by simp [validLocalEnts, hne0, hne1, hne2, hne3]) rfl
          · exact hfinish 4 5 (by omega) (by omega)
              (by simp [validLocalEnts, hne0, hne1, hne2, hne3]) rfl
  rintro ⟨t, hcyc | ⟨e₁, e₂, hne, _, hov⟩⟩
  · exact buildGridInstance_noCycleCollision K specs hv τ t hcyc
  · rcases hclass t e₁ with ⟨y₁, _, ⟨v₁, he1, hv1'⟩, hb1⟩ | ⟨g₁, hg1, le₁, hv1, ho1, hx1, hb1⟩ <;>
      rcases hclass t e₂ with ⟨y₂, _, ⟨v₂, he2, hv2'⟩, hb2⟩ | ⟨g₂, hg2, le₂, hv2, ho2, hx2, hb2⟩
    · rw [hb1, hb2] at hov
      have hyne : y₁ ≠ y₂ := fun h => by
        have : v₁ = v₂ := Fin.ext (by omega)
        subst this; exact hne (he1.trans he2.symm)
      exact box_disjoint_of_ne_row hyne ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hov
    · rw [hb1, hb2] at hov
      have hx := (localBox_bounds τ t specs[g₂] hv2).1
      apply box_disjoint_of_xMax_le_xMin _ hov
      simp only [Box.translate_xMin]; linarith
    · rw [hb1, hb2] at hov
      have hx := (localBox_bounds τ t specs[g₁] hv1).1
      apply box_disjoint_of_xMax_le_xMin _ hov.symm
      simp only [Box.translate_xMin]; linarith
    · rw [hb1, hb2] at hov
      by_cases hg_eq : g₁ = g₂
      · subst hg_eq
        rw [Box.overlaps_translate_iff] at hov
        have hle_ne : le₁ ≠ le₂ := by
          intro heq; subst heq
          cases le₁ with
          | orig r =>
            rcases ho1 r rfl with ⟨v₁, h1, hv1'⟩
            rcases ho2 r rfl with ⟨v₂, h2, hv2'⟩
            have : v₁ = v₂ := Fin.ext (by omega)
            subst this; exact hne (h1.trans h2.symm)
          | exp r₁ r₂ =>
            rcases hx1 r₁ r₂ rfl with ⟨u₁, v₁, _, _, h1, hu1, hv1'⟩
            rcases hx2 r₁ r₂ rfl with ⟨u₂, v₂, _, _, h2, hu2, hv2'⟩
            have hu : u₁ = u₂ := Fin.ext (by omega)
            have hv' : v₁ = v₂ := Fin.ext (by omega)
            subst hu hv'; exact hne (h1.trans h2.symm)
        exact localBox_disjoint_of_holds τ t specs[g₁] (hholds t g₁ hg1) hv1 hv2 hle_ne hov
      · have hb1' := localBox_bounds τ t specs[g₁] hv1
        have hb2' := localBox_bounds τ t specs[g₂] hv2
        rcases Nat.lt_or_gt_of_ne hg_eq with hlt | hgt
        · apply box_disjoint_of_yMax_le_yMin _ hov
          simp only [Box.translate_yMin, Box.translate_yMax]
          have : ((6 * g₁ : ℕ) : ℝ) + 5 ≤ ((6 * g₂ : ℕ) : ℝ) := by
            exact_mod_cast (show 6 * g₁ + 5 ≤ 6 * g₂ by omega)
          linarith [hb1'.2.2, hb2'.2.1]
        · apply box_disjoint_of_yMax_le_yMin _ hov.symm
          simp only [Box.translate_yMin, Box.translate_yMax]
          have : ((6 * g₂ : ℕ) : ℝ) + 5 ≤ ((6 * g₁ : ℕ) : ℝ) := by
            exact_mod_cast (show 6 * g₂ + 5 ≤ 6 * g₁ by omega)
          linarith [hb2'.2.2, hb1'.2.1]

end

end Papers.arxiv_2305_01015
