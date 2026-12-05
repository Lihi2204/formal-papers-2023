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

public import Papers.arxiv_2305_01015.ReductionBuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Validity and Closed-Form Kinematics of `buildGridInstance` (`arXiv:2305.01015`)

This module proves that every tree-shaped gadget assembly `buildGridInstance K specs` produced by
`ReductionBuild` is a valid `GridInstance`, satisfies `AllExpansions`, `AllHorizontal` (for tags
`≤ 3`), and `CouplingSizeLe 5` (for `buildGadgetSpecs`), admits a closed-form edge potential
`dispOf`, suffers zero cycle collisions under every schedule, and has exact closed-form vertex
positions `nodePosAt`.

## Main definitions

* `Papers.arxiv_2305_01015.SpecsValid`: well-formedness predicate on gadget specifications.
* `Papers.arxiv_2305_01015.gadgetDisp`, `Papers.arxiv_2305_01015.dispOf`: closed-form edge
  potential for `couplingEdgeDelta`.

## Main results

* `Papers.arxiv_2305_01015.buildGridInstance_valid`: validity of `buildGridInstance`.
* `Papers.arxiv_2305_01015.buildGridInstance_allExpansions`,
  `Papers.arxiv_2305_01015.buildGridInstance_allHorizontal`,
  `Papers.arxiv_2305_01015.buildGadgetSpecs_couplingSizeLe`: structural invariants for Theorem 7.
* `Papers.arxiv_2305_01015.buildGridInstance_noCycleCollision` and
  `Papers.arxiv_2305_01015.buildGridInstance_nodePosAt`: zero cycle collisions and closed-form
  kinematics.
-/

namespace Papers.arxiv_2305_01015

open Cslib.Logic.PL

public section

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-! ### Structural properties of `buildGridInstance` -/

/-- Well-formedness condition on a gadget specification list with `K` couplings. -/
@[expose] def SpecsValid (K : ℕ) (specs : List GadgetSpec) : Prop :=
  specs ≠ [] ∧ ∀ spec ∈ specs,
    spec.1.1 ≤ 4 ∧
    (spec.1.1 = 0 → spec.1.2.1 < K ∧ spec.1.2.2 < K ∧ spec.2.1 < K) ∧
    (spec.1.1 = 1 → spec.1.2.1 < K ∧ spec.1.2.2 < K) ∧
    (spec.1.1 = 2 → spec.1.2.1 < K ∧ spec.1.2.2 < K ∧ spec.2.1 < K) ∧
    (spec.1.1 = 3 → spec.1.2.1 < K ∧ spec.1.2.2 < K ∧ spec.2.1 < K ∧ spec.2.2 < K) ∧
    (spec.1.1 = 4 → spec.1.2.1 < K ∧ spec.1.2.2 < K)

/-- `buildGadgetSpecs` satisfies `SpecsValid (4*N + ψ.length + 2)` for any valid compacted formula
`ψ` whose variables are `< N` and clauses have length in `[1, 3]`. -/
theorem buildGadgetSpecs_valid (strictOrder : Bool) (N : ℕ) (ψ : CNF ℕ)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < N) :
    SpecsValid (N + N + N + N + ψ.length + 2) (buildGadgetSpecs strictOrder N ψ) := by
  unfold SpecsValid
  rw [buildGadgetSpecs_eq]
  refine ⟨?_, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    simp at hlen
  · intro spec hmem
    simp only [List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨ch, hch, rfl⟩) | ⟨j, hj, rfl⟩)
    · dsimp only
      refine ⟨by omega, fun _ => ⟨by omega, by omega, by omega⟩,
        fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · dsimp only
      refine ⟨by omega, fun h => by omega, fun h => by omega,
        fun _ => ⟨by omega, by omega, by omega⟩, fun h => by omega, fun h => by omega⟩
    · rcases List.getElem_of_mem hch with ⟨hidx, hhlt, hcheq⟩
      rw [List.getElem_zipIdx] at hcheq
      have hch1 : ch.1 = ψ[hidx]'(by simpa using hhlt) := (congrArg Prod.fst hcheq).symm
      have hch2 : ch.2 = hidx := by simpa using (congrArg Prod.snd hcheq).symm
      have hhlt' : ch.2 < ψ.length := by simpa [hch2] using hhlt
      have hc_mem : ch.1 ∈ ψ := hch1 ▸ List.getElem_mem _
      have hbar : ∀ k < ch.1.length, barCoup (ch.1.getD k (0, true)) < N + N := by
        intro k hk
        rw [getD_eq_getElem _ _ hk]
        have hl := hvars ch.1 hc_mem _ (List.getElem_mem hk)
        rw [barCoup_eq]; split_ifs <;> omega
      split_ifs with h1 h2
      · have h1' : ch.1.length = 1 := beq_iff_eq.mp h1
        have hb0 := hbar 0 (by omega)
        dsimp only
        refine ⟨by omega, fun h => by omega, fun _ => ⟨by omega, by omega⟩,
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · have h2' : ch.1.length = 2 := beq_iff_eq.mp h2
        have hb0 := hbar 0 (by omega)
        have hb1 := hbar 1 (by omega)
        dsimp only
        refine ⟨by omega, fun h => by omega, fun h => by omega,
          fun _ => ⟨by omega, by omega, by omega⟩, fun h => by omega, fun h => by omega⟩
      · by_cases h3 : 3 ≤ ch.1.length
        · have hb0 := hbar 0 (by omega)
          have hb1 := hbar 1 (by omega)
          have hb2 := hbar 2 (by omega)
          dsimp only
          refine ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => ⟨by omega, by omega, by omega, by omega⟩, fun h => by omega⟩
        · have h0 : ch.1.length = 0 := by
            have hne1 : ch.1.length ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
            have hne2 : ch.1.length ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
            omega
          have hbar0 : barCoup ((0 : ℕ), true) < N + N + N + N + ψ.length + 2 := by
            rw [barCoup_true]; omega
          have hget : ∀ k, ch.1.getD k ((0 : ℕ), true) = ((0 : ℕ), true) := fun k => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          simp only [hget]
          refine ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => ⟨hbar0, hbar0, hbar0, by omega⟩, fun h => by omega⟩
    · cases strictOrder
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, fun h => by omega, fun _ => ⟨by omega, by omega⟩,
          fun h => by omega, fun h => by omega, fun h => by omega⟩
      · simp only [↓reduceIte]
        refine ⟨by omega, fun h => by omega, fun h => by omega,
          fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- Every template has exactly `18` relative coordinates. -/
theorem tmplRelCoords_length (tag : ℕ) : (tmplRelCoords tag).length = 18 := by
  by_cases h : tag ≤ 3
  · interval_cases tag <;> rfl
  · rw [tmplRelCoords_ge_four (by omega)]; rfl

/-- Total number of modules in `buildGridInstance K specs` is `24 * specs.length`. -/
theorem buildGridInstance_positions_length (K : ℕ) (specs : List GadgetSpec) :
    (buildGridInstance K specs).positions.length = 24 * specs.length := by
  rw [buildGridInstance_positions]
  simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
  have hsum : (specs.zipIdx.map fun sg => (tmplRelCoords sg.1.1.1).length).sum =
      18 * specs.length := by
    have hmap : (specs.zipIdx.map fun sg => (tmplRelCoords sg.1.1.1).length) =
        List.replicate specs.length 18 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [tmplRelCoords_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  rw [hsum]; omega

/-- Position of a spine vertex `y < 6 * specs.length`. -/
theorem buildGridInstance_pos_spine (K : ℕ) (specs : List GadgetSpec) {y : ℕ}
    (hy : y < 6 * specs.length) :
    (buildGridInstance K specs).positions.getD y (0, 0) = ((0 : ℤ), (y : ℤ)) := by
  rw [buildGridInstance_positions]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hy]),
    List.getElem?_map, List.getElem?_range hy]
  rfl

/-- Position of gadget vertex `6 * specs.length + 18 * g + r` (`g < specs.length`, `r < 18`). -/
theorem buildGridInstance_pos_gadget (K : ℕ) (specs : List GadgetSpec) {g r : ℕ}
    (hg : g < specs.length) (hr : r < 18) :
    (buildGridInstance K specs).positions.getD (6 * specs.length + 18 * g + r) (0, 0) =
      let p := (tmplRelCoords specs[g].1.1).getD r (0, 0)
      (p.1, p.2 + ((6 * g : ℕ) : ℤ)) := by
  have hflat : ∀ (L : List (GadgetSpec × ℕ)) (g' r' : ℕ) (hg' : g' < L.length) (hr' : r' < 18),
      (L.flatMap fun sg =>
        (tmplRelCoords sg.1.1.1).map fun p => (p.1, p.2 + ((6 * sg.2 : ℕ) : ℤ)))[18 * g' + r']? =
      some (let p := (tmplRelCoords L[g'].1.1.1).getD r' (0, 0)
            (p.1, p.2 + ((6 * L[g'].2 : ℕ) : ℤ))) := by
    intro L
    induction L with
    | nil => intro _ _ hg'; cases hg'
    | cons hd tl ih =>
      intro g' r' hg' hr'
      simp only [List.flatMap_cons]
      have hlen_hd : ((tmplRelCoords hd.1.1.1).map fun p =>
          (p.1, p.2 + ((6 * hd.2 : ℕ) : ℤ))).length = 18 := by
        simp [tmplRelCoords_length]
      cases g' with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add]
        rw [List.getElem?_append_left (by omega), List.getElem?_map,
          List.getElem?_eq_getElem (by rw [tmplRelCoords_length]; exact hr')]
        simp only [Option.map_some, List.getElem_cons_zero]
        rw [getD_eq_getElem _ _ (by rw [tmplRelCoords_length]; exact hr')]
      | succ k =>
        rw [List.getElem?_append_right (by omega)]
        have hidx : 18 * (k + 1) + r' - 18 = 18 * k + r' := by omega
        rw [hlen_hd, hidx]
        exact ih k r' (by simpa using hg') hr'
  rw [buildGridInstance_positions]
  have hge_sp : ((List.range (6 * specs.length)).map fun (y : ℕ) => ((0 : ℤ), (y : ℤ))).length ≤
      6 * specs.length + 18 * g + r := by
    simp only [List.length_map, List.length_range]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge_sp]
  have hsub : 6 * specs.length + 18 * g + r -
      ((List.range (6 * specs.length)).map fun (y : ℕ) => ((0 : ℤ), (y : ℤ))).length =
      18 * g + r := by
    simp only [List.length_map, List.length_range]; omega
  rw [hsub, hflat specs.zipIdx g r (by simpa using hg) hr]
  simp [List.getElem_zipIdx]

private theorem tmpl_bounds (tag : ℕ) :
    (∀ p ∈ tmplRelCoords tag, 1 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) ∧
    (tmplRelCoords tag).Nodup ∧
    (∀ a ∈ tmplSpineAttach tag, a.1 < 6 ∧ a.2 < 18 ∧
      gridAdjBool (0, (a.1 : ℤ)) ((tmplRelCoords tag).getD a.2 (0, 0)) = true) ∧
    (∀ e ∈ tmplIntEdges tag, e.1 < e.2 ∧ e.2 < 18 ∧
      gridAdjBool ((tmplRelCoords tag).getD e.1 (0, 0))
        ((tmplRelCoords tag).getD e.2 (0, 0)) = true) := by
  by_cases h : tag ≤ 3
  · interval_cases tag <;> decide
  · rw [tmplRelCoords_ge_four (by omega), tmplIntEdges_ge_four (by omega), tmplSpineAttach_eq]
    simp only [beq_eq_false_iff_ne.mpr (by omega : tag ≠ 0),
      beq_eq_false_iff_ne.mpr (by omega : tag ≠ 1), beq_eq_false_iff_ne.mpr (by omega : tag ≠ 2),
      beq_eq_false_iff_ne.mpr (by omega : tag ≠ 3), Bool.false_eq_true, ↓reduceIte]; decide

private theorem reachStep_length (inst : GridInstance) (rv : List Bool) :
    (inst.reachStep rv).length = rv.length := by
  rw [GridInstance.reachStep_eq]; simp

private theorem reachStep_iter_length (inst : GridInstance) (k : ℕ) (rv : List Bool) :
    (inst.reachStep^[k] rv).length = rv.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', reachStep_length, ih]

private theorem reachStep_mono (inst : GridInstance) (rv : List Bool) (u : ℕ)
    (hu : u < rv.length) (h : rv.getD u false = true) :
    (inst.reachStep rv).getD u false = true := by
  rw [GridInstance.reachStep_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hu), Option.map_some, Option.getD_some,
    List.getElem_zipIdx]
  rw [getD_eq_getElem _ _ hu] at h
  simp [h]

private theorem reachStep_edge (inst : GridInstance) (rv : List Bool) (u v : ℕ)
    (hv : v < rv.length) (he : (u, v) ∈ inst.edges) (hu : rv.getD u false = true) :
    (inst.reachStep rv).getD v false = true := by
  rw [GridInstance.reachStep_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hv), Option.map_some, Option.getD_some,
    List.getElem_zipIdx]
  simp only [Nat.zero_add, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Or.inr ⟨(u, v), he, Or.inr ⟨rfl, hu⟩⟩

private theorem reachStep_iter_mono (inst : GridInstance) (rv : List Bool) (k u : ℕ)
    (hu : u < rv.length) (h : rv.getD u false = true) :
    (inst.reachStep^[k] rv).getD u false = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact reachStep_mono inst _ u (by rw [reachStep_iter_length]; exact hu) ih

private theorem tmpl_dist_le_12 (tag : ℕ) (r : ℕ) (hr : r < 18) :
    ∃ (dy r₀ : ℕ), (dy, r₀) ∈ tmplSpineAttach tag ∧
      r₀ ≤ r ∧ r - r₀ ≤ 11 ∧ ∀ k, r₀ ≤ k → k < r → (k, k + 1) ∈ tmplIntEdges tag := by
  have hdec : ∀ tag' ∈ [0, 1, 2, 3, 4], ∀ r' ∈ List.range 18,
      (tmplSpineAttach tag').any fun a =>
        decide (a.2 ≤ r' ∧ r' - a.2 ≤ 11) &&
          (List.range r').all fun k =>
            decide (k < a.2) || (tmplIntEdges tag').contains (k, k + 1) := by
    decide
  let tag' := if tag ≤ 3 then tag else 4
  have hmem_t : tag' ∈ [0, 1, 2, 3, 4] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, tag']; split_ifs <;> omega
  have h1 := hdec tag' hmem_t r (List.mem_range.mpr hr)
  have hattach_eq : tmplSpineAttach tag = tmplSpineAttach tag' := by
    by_cases h : tag ≤ 3
    · simp [tag', h]
    · rw [tmplSpineAttach_eq, tmplSpineAttach_eq]
      simp [tag', h, show tag ≠ 0 by omega, show tag ≠ 1 by omega,
        show tag ≠ 2 by omega, show tag ≠ 3 by omega]
  have hedges_eq : tmplIntEdges tag = tmplIntEdges tag' := by
    by_cases h : tag ≤ 3
    · simp [tag', h]
    · simp only [tag', h, ↓reduceIte]
      rw [tmplIntEdges_ge_four (by omega), tmplIntEdges_ge_four (le_refl 4)]
  rw [← hattach_eq, ← hedges_eq] at h1
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, List.contains_eq_mem] at h1
  rcases h1 with ⟨⟨dy, r₀⟩, hmem, ⟨hle, hdiff⟩, hsteps⟩
  refine ⟨dy, r₀, hmem, hle, hdiff, fun k hk1 hk2 => ?_⟩
  rcases hsteps k hk2 with hlt | hstep
  · omega
  · exact hstep

/-- Every `buildGridInstance K specs` with `SpecsValid K specs` is a valid `GridInstance`. -/
theorem buildGridInstance_valid (K : ℕ) (specs : List GadgetSpec)
    (hsv : SpecsValid K specs) : (buildGridInstance K specs).Valid := by
  let inst := buildGridInstance K specs
  have hGpos : 0 < specs.length := List.length_pos_of_ne_nil hsv.1
  have hn : inst.positions.length = 24 * specs.length :=
    buildGridInstance_positions_length K specs
  have hpos_nonempty : 0 < inst.positions.length := by omega
  have hpos_nd : inst.positions.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    have hdecode : ∀ idx : Fin inst.positions.length,
        (idx.val < 6 * specs.length → inst.positions[idx.val] = ((0 : ℤ), (idx.val : ℤ))) ∧
        (6 * specs.length ≤ idx.val →
          let g := (idx.val - 6 * specs.length) / 18
          let r := (idx.val - 6 * specs.length) % 18
          ∃ hg : g < specs.length,
            inst.positions[idx.val] =
              let p := (tmplRelCoords specs[g].1.1).getD r (0, 0)
              (p.1, p.2 + ((6 * g : ℕ) : ℤ))) := by
      intro idx
      constructor
      · intro hlt
        have h1 := buildGridInstance_pos_spine K specs hlt
        rwa [getD_eq_getElem _ _ idx.isLt] at h1
      · intro hge
        have hglt : (idx.val - 6 * specs.length) / 18 < specs.length := by
          have := idx.isLt; omega
        have hrlt : (idx.val - 6 * specs.length) % 18 < 18 := Nat.mod_lt _ (by omega)
        refine ⟨hglt, ?_⟩
        have h1 := buildGridInstance_pos_gadget K specs hglt hrlt
        have hidx_eq : 6 * specs.length + 18 * ((idx.val - 6 * specs.length) / 18) +
            (idx.val - 6 * specs.length) % 18 = idx.val := by omega
        rw [hidx_eq, getD_eq_getElem _ _ idx.isLt] at h1
        exact h1
    by_cases hi : i.val < 6 * specs.length <;> by_cases hj : j.val < 6 * specs.length
    · rw [(hdecode i).1 hi, (hdecode j).1 hj] at heq
      have hy : (i.val : ℤ) = (j.val : ℤ) := congrArg Prod.snd heq
      exact Fin.ext (by omega)
    · push Not at hj
      rcases (hdecode j).2 hj with ⟨hglt, hjeq⟩
      rw [(hdecode i).1 hi, hjeq] at heq
      have hrlt : (j.val - 6 * specs.length) % 18 < 18 := Nat.mod_lt _ (by omega)
      have hmem : (tmplRelCoords specs[(j.val - 6 * specs.length) / 18].1.1).getD
          ((j.val - 6 * specs.length) % 18) (0, 0) ∈
          tmplRelCoords specs[(j.val - 6 * specs.length) / 18].1.1 := by
        rw [getD_eq_getElem _ _ (by rw [tmplRelCoords_length]; exact hrlt)]
        exact List.getElem_mem _
      have hb := (tmpl_bounds specs[(j.val - 6 * specs.length) / 18].1.1).1 _ hmem
      have hx : (0 : ℤ) = _ := congrArg Prod.fst heq
      dsimp only at hx
      omega
    · push Not at hi
      rcases (hdecode i).2 hi with ⟨hglt, hieq⟩
      rw [hieq, (hdecode j).1 hj] at heq
      have hrlt : (i.val - 6 * specs.length) % 18 < 18 := Nat.mod_lt _ (by omega)
      have hmem : (tmplRelCoords specs[(i.val - 6 * specs.length) / 18].1.1).getD
          ((i.val - 6 * specs.length) % 18) (0, 0) ∈
          tmplRelCoords specs[(i.val - 6 * specs.length) / 18].1.1 := by
        rw [getD_eq_getElem _ _ (by rw [tmplRelCoords_length]; exact hrlt)]
        exact List.getElem_mem _
      have hb := (tmpl_bounds specs[(i.val - 6 * specs.length) / 18].1.1).1 _ hmem
      have hx := congrArg Prod.fst heq
      dsimp only at hx
      omega
    · push Not at hi hj
      set gi := (i.val - 6 * specs.length) / 18
      set ri := (i.val - 6 * specs.length) % 18
      set gj := (j.val - 6 * specs.length) / 18
      set rj := (j.val - 6 * specs.length) % 18
      rcases (hdecode i).2 hi with ⟨hgi, hieq⟩
      rcases (hdecode j).2 hj with ⟨hgj, hjeq⟩
      rw [hieq, hjeq] at heq
      have hri : ri < 18 := Nat.mod_lt _ (by omega)
      have hrj : rj < 18 := Nat.mod_lt _ (by omega)
      have hmemi : (tmplRelCoords specs[gi].1.1).getD ri (0, 0) ∈
          tmplRelCoords specs[gi].1.1 := by
        rw [getD_eq_getElem _ _ (by rw [tmplRelCoords_length]; exact hri)]
        exact List.getElem_mem _
      have hmemj : (tmplRelCoords specs[gj].1.1).getD rj (0, 0) ∈
          tmplRelCoords specs[gj].1.1 := by
        rw [getD_eq_getElem _ _ (by rw [tmplRelCoords_length]; exact hrj)]
        exact List.getElem_mem _
      have hbi := (tmpl_bounds specs[gi].1.1).1 _ hmemi
      have hbj := (tmpl_bounds specs[gj].1.1).1 _ hmemj
      have hx : ((tmplRelCoords specs[gi].1.1).getD ri (0, 0)).1 =
          ((tmplRelCoords specs[gj].1.1).getD rj (0, 0)).1 :=
        by simpa only [gi, ri, gj, rj] using congrArg Prod.fst heq
      have hy : ((tmplRelCoords specs[gi].1.1).getD ri (0, 0)).2 + ((6 * gi : ℕ) : ℤ) =
          ((tmplRelCoords specs[gj].1.1).getD rj (0, 0)).2 + ((6 * gj : ℕ) : ℤ) :=
        by simpa only [gi, ri, gj, rj] using congrArg Prod.snd heq
      push_cast at hy
      have hg_eq : gi = gj := by omega
      have hspec_eq : specs[gi] = specs[gj] := by congr 1
      have hp_eq : (tmplRelCoords specs[gi].1.1)[ri]'(by rw [tmplRelCoords_length]; exact hri) =
          (tmplRelCoords specs[gi].1.1)[rj]'(by rw [tmplRelCoords_length]; exact hrj) := by
        rw [← getD_eq_getElem (tmplRelCoords specs[gi].1.1) (0, 0),
          ← getD_eq_getElem (tmplRelCoords specs[gi].1.1) (0, 0)]
        rw [hspec_eq] at hx hy ⊢
        exact Prod.ext hx (by omega)
      have hr_eq : ri = rj :=
        (List.Nodup.getElem_inj_iff (tmpl_bounds specs[gi].1.1).2.1).mp hp_eq
      exact Fin.ext (by omega)
  have hpos_cnt : ∀ p ∈ inst.positions, inst.positions.count p = 1 := fun p hp => by
    have h1 := List.nodup_iff_count_le_one.mp hpos_nd p
    have h2 := List.count_pos_iff.mpr hp
    omega
  have hedges_ok : ∀ e ∈ inst.edges,
      e.1 < inst.positions.length ∧ e.2 < inst.positions.length ∧ e.1 ≠ e.2 ∧
        gridAdjBool (inst.positions.getD e.1 (0, 0)) (inst.positions.getD e.2 (0, 0)) = true := by
    intro e he
    rw [buildGridInstance_edges] at he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at he
    rcases he with ⟨y, hy, rfl⟩ | ⟨sg, hsg, hmem_e⟩
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [buildGridInstance_pos_spine K specs (by omega),
        buildGridInstance_pos_spine K specs (by omega), gridAdjBool_eq_true_iff]
      omega
    · rcases List.getElem_of_mem hsg with ⟨g, hg, hsgeq⟩
      rw [List.getElem_zipIdx] at hsgeq
      have hg' : g < specs.length := by simpa using hg
      have hsg1 : sg.1 = specs[g] := (congrArg Prod.fst hsgeq).symm
      have hsg2 : sg.2 = g := by simpa using (congrArg Prod.snd hsgeq).symm
      rcases hmem_e with ⟨⟨dy, slot⟩, ha, rfl⟩ | ⟨⟨r₁, r₂⟩, hi, rfl⟩
      · rw [hsg1] at ha; rw [hsg2]
        rcases (tmpl_bounds specs[g].1.1).2.2.1 _ ha with ⟨hdy, hsl, hadj⟩
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [buildGridInstance_pos_spine K specs (by omega),
          buildGridInstance_pos_gadget K specs hg' hsl]
        rw [gridAdjBool_eq_true_iff] at hadj ⊢
        have : ((6 * g + dy : ℕ) : ℤ) - (((tmplRelCoords specs[g].1.1).getD slot (0, 0)).2 +
            ((6 * g : ℕ) : ℤ)) = (dy : ℤ) - ((tmplRelCoords specs[g].1.1).getD slot (0, 0)).2 := by
          push_cast; ring
        dsimp only; rw [this]; exact hadj
      · rw [hsg1] at hi; rw [hsg2]
        rcases (tmpl_bounds specs[g].1.1).2.2.2 _ hi with ⟨h12, hr2, hadj⟩
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [buildGridInstance_pos_gadget K specs hg' (by omega),
          buildGridInstance_pos_gadget K specs hg' hr2]
        rw [gridAdjBool_eq_true_iff] at hadj ⊢
        have : (((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).2 + ((6 * g : ℕ) : ℤ)) -
            (((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).2 + ((6 * g : ℕ) : ℤ)) =
            ((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).2 -
              ((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).2 := by ring
        dsimp only; rw [this]; exact hadj
  have hconn_ok : inst.reachVec.all id = true := by
    let init : List Bool := inst.reachInit
    have hinit_len : init.length = inst.positions.length := by
      dsimp only [init]; rw [GridInstance.reachInit_eq]
      simp only [List.length_cons, List.length_replicate]; omega
    have hreach_spine : ∀ y < 6 * specs.length,
        (inst.reachStep^[y] init).getD y false = true := by
      intro y
      induction y with
      | zero =>
        intro _; dsimp only [init]; rw [GridInstance.reachInit_eq]; rfl
      | succ y ih =>
        intro hy
        have hprev := ih (by omega)
        rw [Function.iterate_succ_apply']
        apply reachStep_edge inst _ y (y + 1)
          (by rw [reachStep_iter_length, hinit_len]; omega) _ hprev
        rw [buildGridInstance_edges]
        simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨y, by omega, rfl⟩
    have hreach_all : ∀ v < inst.positions.length,
        (inst.reachStep^[inst.positions.length] init).getD v false = true := by
      intro v hv
      by_cases hsp : v < 6 * specs.length
      · have hle : v ≤ inst.positions.length := by omega
        have hsplit : inst.reachStep^[inst.positions.length] init =
            inst.reachStep^[inst.positions.length - v] (inst.reachStep^[v] init) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        rw [hsplit]
        exact reachStep_iter_mono inst _ _ v
          (by rw [reachStep_iter_length, hinit_len]; exact hv) (hreach_spine v hsp)
      · push Not at hsp
        let g := (v - 6 * specs.length) / 18
        let r := (v - 6 * specs.length) % 18
        have hg : g < specs.length := by omega
        have hr : r < 18 := Nat.mod_lt _ (by omega)
        rcases tmpl_dist_le_12 specs[g].1.1 r hr with ⟨dy, r₀, ha, hle, hdiff, hsteps⟩
        have hdy : dy < 6 := ((tmpl_bounds specs[g].1.1).2.2.1 _ ha).1
        have h0 := hreach_spine (6 * g + dy) (by omega)
        have hmem_zip : (specs[g], g) ∈ specs.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨g, by simp [hg], by simp [List.getElem_zipIdx]⟩
        have hattach_e : (6 * g + dy, 6 * specs.length + 18 * g + r₀) ∈ inst.edges := by
          rw [buildGridInstance_edges]
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨(specs[g], g), hmem_zip, Or.inl ⟨(dy, r₀), ha, rfl⟩⟩
        have h1 : (inst.reachStep^[6 * g + dy + 1] init).getD
            (6 * specs.length + 18 * g + r₀) false = true := by
          rw [Function.iterate_succ_apply']
          exact reachStep_edge inst _ _ _
            (by rw [reachStep_iter_length, hinit_len]; omega) hattach_e h0
        have hwalk : ∀ d ≤ r - r₀,
            (inst.reachStep^[6 * g + dy + 1 + d] init).getD
              (6 * specs.length + 18 * g + (r₀ + d)) false = true := by
          intro d
          induction d with
          | zero => intro _; simpa using h1
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have he_step : (6 * specs.length + 18 * g + (r₀ + d),
                6 * specs.length + 18 * g + (r₀ + (d + 1))) ∈ inst.edges := by
              rw [buildGridInstance_edges]
              simp only [List.mem_append, List.mem_flatMap, List.mem_map]
              refine Or.inr ⟨(specs[g], g), hmem_zip, Or.inr ⟨(r₀ + d, r₀ + d + 1), ?_, ?_⟩⟩
              · exact hsteps (r₀ + d) (by omega) (by omega)
              · exact Prod.ext (by omega) (by omega)
            rw [show 6 * g + dy + 1 + (d + 1) = (6 * g + dy + 1 + d) + 1 by omega,
              Function.iterate_succ_apply']
            exact reachStep_edge inst _ _ _
              (by rw [reachStep_iter_length, hinit_len]; omega) he_step hprev
        have hdone := hwalk (r - r₀) (le_refl _)
        have hv_eq : 6 * specs.length + 18 * g + (r₀ + (r - r₀)) = v := by omega
        rw [hv_eq] at hdone
        have hstep_le : 6 * g + dy + 1 + (r - r₀) ≤ inst.positions.length := by omega
        have hsplit : inst.reachStep^[inst.positions.length] init =
            inst.reachStep^[inst.positions.length - (6 * g + dy + 1 + (r - r₀))]
              (inst.reachStep^[6 * g + dy + 1 + (r - r₀)] init) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hstep_le]
        rw [hsplit]
        exact reachStep_iter_mono inst _ _ v
          (by rw [reachStep_iter_length, hinit_len]; exact hv) hdone
    rw [List.all_eq_true]
    intro b hb
    rcases List.getElem_of_mem hb with ⟨v, hv, hbeq⟩
    have hlen_rv : inst.reachVec.length = inst.positions.length := by
      rw [GridInstance.reachVec_eq, reachStep_iter_length, hinit_len]
    have hv' : v < inst.positions.length := hlen_rv ▸ hv
    have ht := hreach_all v hv'
    change inst.reachVec.getD v false = true at ht
    rw [getD_eq_getElem _ _ hv, hbeq] at ht
    exact ht
  have hops_range : ∀ o ∈ inst.ops,
      o.1.1 < inst.positions.length ∧ o.1.2 < inst.positions.length ∧
        inst.adjBool o.1.1 o.1.2 = true ∧ o.2.2 < K := by
    intro o ho
    rw [buildGridInstance_ops, List.mem_flatMap] at ho
    rcases ho with ⟨sg, hsg, hgo⟩
    rcases List.getElem_of_mem hsg with ⟨g, hg, hsgeq⟩
    rw [List.getElem_zipIdx] at hsgeq
    have hg' : g < specs.length := by simpa using hg
    have hsg1 : sg.1 = specs[g] := (congrArg Prod.fst hsgeq).symm
    have hsg2 : sg.2 = g := by simpa using (congrArg Prod.snd hsgeq).symm
    rw [hsg1, hsg2] at hgo
    have hspv := hsv.2 specs[g] (List.getElem_mem hg')
    have hmk : ∀ r₁ r₂ c, o = ((6 * specs.length + 18 * g + r₁,
        6 * specs.length + 18 * g + r₂), (true, c)) →
        r₁ < r₂ → r₂ < 18 → (r₁, r₂) ∈ tmplIntEdges specs[g].1.1 → c < K →
        o.1.1 < inst.positions.length ∧ o.1.2 < inst.positions.length ∧
          inst.adjBool o.1.1 o.1.2 = true ∧ o.2.2 < K := by
      intro r₁ r₂ c ho_eq h12 hr2 hint hc
      subst ho_eq
      dsimp only
      refine ⟨by rw [hn]; omega, by rw [hn]; omega, ?_, hc⟩
      rw [GridInstance.adjBool_eq]
      simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨by omega, (6 * specs.length + 18 * g + r₁, 6 * specs.length + 18 * g + r₂), ?_,
        Or.inl ⟨rfl, rfl⟩⟩
      rw [buildGridInstance_edges]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨sg, hsg, Or.inr ⟨(r₁, r₂), hsg1.symm ▸ hint, by rw [hsg2]⟩⟩
    rw [gadgetOps_eq] at hgo
    split_ifs at hgo with h0 h1 h2 h3
    · have ht0 : specs[g].1.1 = 0 := beq_iff_eq.mp h0
      rcases hspv.2.1 ht0 with ⟨ha, hb, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
      rcases hgo with rfl | rfl | rfl
      · exact hmk 0 1 _ rfl (by omega) (by omega) (by rw [ht0]; simp) hc
      · exact hmk 5 6 _ rfl (by omega) (by omega) (by rw [ht0]; simp) ha
      · exact hmk 7 8 _ rfl (by omega) (by omega) (by rw [ht0]; simp) hb
    · have ht1 : specs[g].1.1 = 1 := beq_iff_eq.mp h1
      rcases hspv.2.2.1 ht1 with ⟨ha, hb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
      rcases hgo with rfl | rfl
      · exact hmk 0 1 _ rfl (by omega) (by omega) (by rw [ht1]; simp) ha
      · exact hmk 3 4 _ rfl (by omega) (by omega) (by rw [ht1]; simp) hb
    · have ht2 : specs[g].1.1 = 2 := beq_iff_eq.mp h2
      rcases hspv.2.2.2.1 ht2 with ⟨ha, hb, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
      rcases hgo with rfl | rfl | rfl
      · exact hmk 0 1 _ rfl (by omega) (by omega) (by rw [ht2]; simp) ha
      · exact hmk 2 3 _ rfl (by omega) (by omega) (by rw [ht2]; simp) hb
      · exact hmk 5 6 _ rfl (by omega) (by omega) (by rw [ht2]; simp) hc
    · have ht3 : specs[g].1.1 = 3 := beq_iff_eq.mp h3
      rcases hspv.2.2.2.2.1 ht3 with ⟨ha, hb, hc, hd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
      rcases hgo with rfl | rfl | rfl | rfl
      · exact hmk 0 1 _ rfl (by omega) (by omega) (by rw [ht3]; simp) ha
      · exact hmk 2 3 _ rfl (by omega) (by omega) (by rw [ht3]; simp) hb
      · exact hmk 4 5 _ rfl (by omega) (by omega) (by rw [ht3]; simp) hc
      · exact hmk 7 8 _ rfl (by omega) (by omega) (by rw [ht3]; simp) hd
    · have ht4 : specs[g].1.1 = 4 := by
        have hle := hspv.1
        have hne0 : specs[g].1.1 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
        have hne1 : specs[g].1.1 ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
        have hne2 : specs[g].1.1 ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
        have hne3 : specs[g].1.1 ≠ 3 := fun h => h3 (beq_iff_eq.mpr h)
        omega
      rcases hspv.2.2.2.2.2 ht4 with ⟨ha, hb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
      rcases hgo with rfl | rfl
      · exact hmk 2 3 _ rfl (by omega) (by omega)
          (by rw [ht4, tmplIntEdges_ge_four (le_refl 4)]; simp) hb
      · exact hmk 4 5 _ rfl (by omega) (by omega)
          (by rw [ht4, tmplIntEdges_ge_four (le_refl 4)]; simp) ha
  have hops_disj : ∀ pv ∈ inst.positions.zipIdx,
      (inst.ops.filter fun o => o.1.1 == pv.2 || o.1.2 == pv.2).length ≤ 1 := by
    intro pv _
    let v := pv.2
    have hflt_single : ∀ (B : ℕ) (spec : GadgetSpec),
        ((gadgetOps B spec).filter fun o => o.1.1 == v || o.1.2 == v).length ≤ 1 := by
      intro B spec
      rw [gadgetOps_eq]
      split_ifs <;>
        simp only [List.filter_cons, List.filter_nil, Bool.or_eq_true, beq_iff_eq] <;>
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    have hflt_out : ∀ (B : ℕ) (spec : GadgetSpec),
        (v < B ∨ B + 18 ≤ v) →
        ((gadgetOps B spec).filter fun o => o.1.1 == v || o.1.2 == v) = [] := by
      intro B spec hout
      rw [List.filter_eq_nil_iff]
      intro o ho
      rw [gadgetOps_eq] at ho
      split_ifs at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;>
        rcases ho with rfl | rfl | rfl | rfl <;>
        simp only [Bool.or_eq_true, beq_iff_eq] <;> omega
    have hflat_len : ∀ (L : List (GadgetSpec × ℕ)),
        (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x.2 ≠ y.2) → L.Nodup →
        ((L.flatMap fun sg => gadgetOps (6 * specs.length + 18 * sg.2) sg.1).filter
          fun o => o.1.1 == v || o.1.2 == v).length ≤ 1 := by
      intro L hdisj hnd
      rw [List.filter_flatMap]
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.length_append]
        have hnd_tl := (List.nodup_cons.mp hnd).2
        have hdisj_tl : ∀ x ∈ tl, ∀ y ∈ tl, x ≠ y → x.2 ≠ y.2 := fun x hx y hy =>
          hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
        by_cases hin : 6 * specs.length + 18 * hd.2 ≤ v ∧ v < 6 * specs.length + 18 * hd.2 + 18
        · have htl_nil : (tl.flatMap fun sg =>
              (gadgetOps (6 * specs.length + 18 * sg.2) sg.1).filter
                fun o => o.1.1 == v || o.1.2 == v) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro sg hsg
            have hne_g : hd.2 ≠ sg.2 := hdisj hd (List.mem_cons_self ..) sg
              (List.mem_cons_of_mem _ hsg) (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hsg))
            exact hflt_out _ _ (by omega)
          rw [htl_nil, List.length_nil, Nat.add_zero]
          exact hflt_single _ _
        · rw [hflt_out _ _ (by omega), List.length_nil, Nat.zero_add]
          exact ih hdisj_tl hnd_tl
    change ((specs.zipIdx.flatMap fun sg => gadgetOps (6 * specs.length + 18 * sg.2) sg.1).filter
      fun o => o.1.1 == v || o.1.2 == v).length ≤ 1
    apply hflat_len
    · intro x hx y hy hxy heq
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      simp only [List.getElem_zipIdx] at heq
      have hij : i = j := by omega
      subst hij; exact hxy rfl
    · rw [List.nodup_iff_injective_getElem]
      intro i j heq
      have h2 := congrArg Prod.snd heq
      simp only [List.getElem_zipIdx] at h2
      exact Fin.ext (by omega)
  exact inst.valid_of_parts hpos_nonempty hpos_cnt hedges_ok
    (List.all_eq_true.mp hconn_ok) hops_range hops_disj

/-- Every operation in `buildGridInstance K specs` is an expansion. -/
theorem buildGridInstance_allExpansions (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid) :
    ((buildGridInstance K specs).toOpSystem hv).AllExpansions := by
  rw [← (buildGridInstance K specs).checkAllExpansions_iff hv,
    GridInstance.checkAllExpansions_eq, buildGridInstance_ops]
  simp only [List.all_eq_true, List.mem_flatMap]
  rintro o ⟨sg, _, hgo⟩
  rw [gadgetOps_eq] at hgo
  split_ifs at hgo <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo <;>
    rcases hgo with rfl | rfl | rfl | rfl <;> rfl

/-- When all gadgets in `specs` have `tag ≤ 3`, every operation in `buildGridInstance K specs` is
horizontal. -/
theorem buildGridInstance_allHorizontal (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid) (htags : ∀ spec ∈ specs, spec.1.1 ≤ 3) :
    ((buildGridInstance K specs).toOpSystem hv).AllHorizontal := by
  rw [← (buildGridInstance K specs).checkAllHorizontal_iff hv,
    GridInstance.checkAllHorizontal_eq, List.all_eq_true]
  intro o ho
  rw [buildGridInstance_ops, List.mem_flatMap] at ho
  rcases ho with ⟨sg, hsg, hgo⟩
  rcases List.getElem_of_mem hsg with ⟨g, hg, hsgeq⟩
  rw [List.getElem_zipIdx] at hsgeq
  have hg' : g < specs.length := by simpa using hg
  have hsg1 : sg.1 = specs[g] := (congrArg Prod.fst hsgeq).symm
  have hsg2 : sg.2 = g := by simpa using (congrArg Prod.snd hsgeq).symm
  rw [hsg1, hsg2] at hgo
  have hle3 := htags specs[g] (List.getElem_mem hg')
  have hcheck : ∀ r₁ r₂ c, o = ((6 * specs.length + 18 * g + r₁,
      6 * specs.length + 18 * g + r₂), (true, c)) → r₁ < 18 → r₂ < 18 →
      ((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).2 =
        ((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).2 →
      (((buildGridInstance K specs).positions.getD o.1.1 (0, 0)).2 ==
        ((buildGridInstance K specs).positions.getD o.1.2 (0, 0)).2) = true := by
    intro r₁ r₂ c heq hr1 hr2 hy
    subst heq
    rw [buildGridInstance_pos_gadget K specs hg' hr1,
      buildGridInstance_pos_gadget K specs hg' hr2, beq_iff_eq]
    dsimp only; rw [hy]
  rw [gadgetOps_eq] at hgo
  split_ifs at hgo with h0 h1 h2 h3
  · have ht : specs[g].1.1 = 0 := beq_iff_eq.mp h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
    rcases hgo with rfl | rfl | rfl <;>
      exact hcheck _ _ _ rfl (by omega) (by omega) (by rw [ht]; simp)
  · have ht : specs[g].1.1 = 1 := beq_iff_eq.mp h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
    rcases hgo with rfl | rfl <;>
      exact hcheck _ _ _ rfl (by omega) (by omega) (by rw [ht]; simp)
  · have ht : specs[g].1.1 = 2 := beq_iff_eq.mp h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
    rcases hgo with rfl | rfl | rfl <;>
      exact hcheck _ _ _ rfl (by omega) (by omega) (by rw [ht]; simp)
  · have ht : specs[g].1.1 = 3 := beq_iff_eq.mp h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo
    rcases hgo with rfl | rfl | rfl | rfl <;>
      exact hcheck _ _ _ rfl (by omega) (by omega) (by rw [ht]; simp)
  · exfalso
    have hne0 : specs[g].1.1 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hne1 : specs[g].1.1 ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
    have hne2 : specs[g].1.1 ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
    have hne3 : specs[g].1.1 ≠ 3 := fun h => h3 (beq_iff_eq.mpr h)
    omega

private def specCoups (spec : GadgetSpec) : List ℕ :=
  if spec.1.1 == 0 then [spec.2.1, spec.1.2.1, spec.1.2.2]
  else if spec.1.1 == 1 then [spec.1.2.1, spec.1.2.2]
  else if spec.1.1 == 2 then [spec.1.2.1, spec.1.2.2, spec.2.1]
  else if spec.1.1 == 3 then [spec.1.2.1, spec.1.2.2, spec.2.1, spec.2.2]
  else [spec.1.2.2, spec.1.2.1]

private theorem specCoups_0 (a b c d : ℕ) : specCoups ((0, (a, b)), (c, d)) = [c, a, b] := rfl
private theorem specCoups_1 (a b c d : ℕ) : specCoups ((1, (a, b)), (c, d)) = [a, b] := rfl
private theorem specCoups_2 (a b c d : ℕ) : specCoups ((2, (a, b)), (c, d)) = [a, b, c] := rfl
private theorem specCoups_3 (a b c d : ℕ) : specCoups ((3, (a, b)), (c, d)) = [a, b, c, d] := rfl
private theorem specCoups_4 (a b c d : ℕ) : specCoups ((4, (a, b)), (c, d)) = [b, a] := rfl

private theorem gadgetOps_map_coup (B : ℕ) (spec : GadgetSpec) :
    (gadgetOps B spec).map (fun o => o.2.2) = specCoups spec := by
  rw [gadgetOps_eq]; unfold specCoups; split_ifs <;> rfl

private theorem list_count_flatMap_eq {α β : Type*} [DecidableEq β] (L : List α)
    (f : α → List β) (k : β) :
    (L.flatMap f).count k = (L.map fun x => (f x).count k).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.count_append, ih]

private theorem sum_count_indicator_le_one (n : ℕ) (f : ℕ → ℕ) (hinj : Function.Injective f)
    (k : ℕ) : ((List.range n).map fun i => if f i = k then 1 else 0).sum ≤ 1 := by
  have haux : ∀ (L : List ℕ), L.Nodup → (L.map fun i => if f i = k then 1 else 0).sum ≤ 1 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨hna, hnd_tl⟩
      simp only [List.map_cons, List.sum_cons]
      split_ifs with hfa
      · have hzero : (tl.map fun i => if f i = k then 1 else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro x hx
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          split_ifs with hfb
          · exfalso; exact hna ((hinj (hfa.trans hfb.symm)) ▸ hb)
          · rfl
        omega
      · have := ih hnd_tl; omega
  exact haux (List.range n) List.nodup_range

/-- Every coupling in `buildGridInstance K (buildGadgetSpecs strictOrder N ψ)` has size at most `5`
whenever every variable occurs at most `3` times in `ψ`, all clause widths are `≤ 3`, and all
variables are `< N`. -/
theorem buildGadgetSpecs_couplingSizeLe (strictOrder : Bool) (N : ℕ) (ψ : CNF ℕ)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < N)
    (hne : ∀ c ∈ ψ, c ≠ [])
    (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (hcnt : ∀ v, ψ.vars.count v ≤ 3)
    (hv : (buildGridInstance (N + N + N + N + ψ.length + 2)
      (buildGadgetSpecs strictOrder N ψ)).Valid) :
    ((buildGridInstance (N + N + N + N + ψ.length + 2)
      (buildGadgetSpecs strictOrder N ψ)).toOpSystem hv).CouplingSizeLe 5 := by
  let K := N + N + N + N + ψ.length + 2
  let specs := buildGadgetSpecs strictOrder N ψ
  let inst := buildGridInstance K specs
  rw [← inst.checkCouplingSizeLe_iff 5 hv, GridInstance.checkCouplingSizeLe_eq, List.all_eq_true]
  intro o _
  rw [decide_eq_true_eq]
  let k := o.2.2
  have hflt_eq : (inst.ops.filter fun o' => o'.2.2 == k).length =
      (specs.flatMap specCoups).count k := by
    have hmap : inst.ops.map (fun o' => o'.2.2) = specs.flatMap specCoups := by
      rw [buildGridInstance_ops, List.map_flatMap]
      have heq : (specs.zipIdx.flatMap fun sg =>
          (gadgetOps (6 * specs.length + 18 * sg.2) sg.1).map fun o' => o'.2.2) =
          specs.zipIdx.flatMap fun sg => specCoups sg.1 := by
        congr 1; funext sg; exact gadgetOps_map_coup _ _
      rw [heq]
      have hz : specs.zipIdx.map Prod.fst = specs := List.zipIdx_map_fst 0 specs
      conv_rhs => rw [← hz, List.flatMap_map]
    rw [← hmap, List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  rw [hflt_eq]
  change ((buildGadgetSpecs strictOrder N ψ).flatMap specCoups).count k ≤ 5
  rw [buildGadgetSpecs_eq]
  simp only [List.flatMap_append, List.count_append]
  have hle_sum : ∀ (L : List ℕ) (f g : ℕ → ℕ), (∀ i ∈ L, f i ≤ g i) →
      (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hfg a (List.mem_cons_self ..)
      have h2 := ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)
      omega
  have hv1_lt : k < N + N →
      (((List.range N).map fun i => ((0, (i + i, i + i + 1)), (N + N + i, 0))).flatMap
        specCoups).count k ≤ 1 := by
    intro hk
    rw [List.flatMap_map, list_count_flatMap_eq]
    apply (hle_sum (List.range N) _ (fun i => if i = k / 2 then 1 else 0) (fun i _ => ?_)).trans
      (sum_count_indicator_le_one N id Function.injective_id (k / 2))
    simp only [specCoups_0, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hv2_lt : k < N + N →
      (((List.range N).map fun i =>
        ((2, (i + i, i + i + 1)), (N + N + N + 2 + ψ.length + i, 0))).flatMap
        specCoups).count k ≤ 1 := by
    intro hk
    rw [List.flatMap_map, list_count_flatMap_eq]
    apply (hle_sum (List.range N) _ (fun i => if i = k / 2 then 1 else 0) (fun i _ => ?_)).trans
      (sum_count_indicator_le_one N id Function.injective_id (k / 2))
    simp only [specCoups_2, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  let mkCl : Clause ℕ × ℕ → GadgetSpec := fun ch =>
    if ch.1.length == 1 then
      ((1, (barCoup (ch.1.getD 0 (0, true)), N + N + N + 2 + ch.2)), (0, 0))
    else if ch.1.length == 2 then
      ((2, (barCoup (ch.1.getD 0 (0, true)), barCoup (ch.1.getD 1 (0, true)))),
        (N + N + N + 2 + ch.2, 0))
    else
      ((3, (barCoup (ch.1.getD 0 (0, true)), barCoup (ch.1.getD 1 (0, true)))),
        (barCoup (ch.1.getD 2 (0, true)), N + N + N + 2 + ch.2))
  have hcl_lt : k < N + N → ((ψ.zipIdx.map mkCl).flatMap specCoups).count k ≤ 3 := by
    intro hk
    rw [List.flatMap_map, list_count_flatMap_eq]
    have haux : ∀ (L : List (Clause ℕ × ℕ)), (∀ ch ∈ L, ch.1 ≠ [] ∧ ch.1.length ≤ 3) →
        (L.map fun ch => (specCoups (mkCl ch)).count k).sum ≤
        (L.map fun ch => (ch.1.map Prod.fst).count (k / 2)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons ch tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have htl := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have hch := hL ch (List.mem_cons_self ..)
        have hbar_imp : ∀ l : Literal ℕ, barCoup l = k → l.1 = k / 2 := fun l hl => by
          rw [barCoup_eq] at hl; split_ifs at hl <;> omega
        have h1 : (specCoups (mkCl ch)).count k ≤ (ch.1.map Prod.fst).count (k / 2) := by
          rcases ch with ⟨c, hidx⟩
          dsimp only [mkCl]
          rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, rest⟩⟩⟩
          · exact absurd rfl hch.1
          · simp only [List.length_cons, List.length_nil,
              show (0 + 1 == 1) = true from rfl, ↓reduceIte, specCoups_1, List.getD_cons_zero,
              List.count_cons, List.count_nil, List.map_cons, List.map_nil, beq_iff_eq]
            have h0 := hbar_imp l0
            split_ifs <;> omega
          · simp only [List.length_cons, List.length_nil,
              show (0 + 1 + 1 == 1) = false from rfl, show (0 + 1 + 1 == 2) = true from rfl,
              Bool.false_eq_true, ↓reduceIte, specCoups_2, List.getD_cons_zero, List.getD_cons_succ,
              List.count_cons, List.count_nil, List.map_cons, List.map_nil, beq_iff_eq]
            have h0 := hbar_imp l0
            have h1' := hbar_imp l1
            split_ifs <;> omega
          · cases rest with
            | nil =>
              simp only [List.length_cons, List.length_nil,
                show (0 + 1 + 1 + 1 == 1) = false from rfl,
                show (0 + 1 + 1 + 1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                specCoups_3, List.getD_cons_zero, List.getD_cons_succ, List.count_cons,
                List.count_nil, List.map_cons, List.map_nil, beq_iff_eq]
              have h0 := hbar_imp l0
              have h1' := hbar_imp l1
              have h2 := hbar_imp l2
              split_ifs <;> omega
            | cons _ _ =>
              have hlen_gt := hch.2
              simp only [List.length_cons] at hlen_gt
              omega
        omega
    have hsum_vars : (ψ.zipIdx.map fun ch => (ch.1.map Prod.fst).count (k / 2)).sum =
        ψ.vars.count (k / 2) := by
      have h1 : (ψ.zipIdx.map fun ch => (ch.1.map Prod.fst).count (k / 2)) =
          ψ.map fun c => (c.map Prod.fst).count (k / 2) := by
        conv_rhs => rw [← List.zipIdx_map_fst 0 ψ, List.map_map]
        rfl
      rw [h1]
      have hgen : ∀ (L : CNF ℕ),
          (L.map fun c => (c.map Prod.fst).count (k / 2)).sum = L.vars.count (k / 2) := fun L => by
        induction L with
        | nil => simp [CNF.vars]
        | cons c tl ih => simp [CNF.vars, List.flatten_cons, List.map_append, List.count_append, ih]
      exact hgen ψ
    exact (haux ψ.zipIdx (fun ch hch => by
      have hm : ch.1 ∈ ψ := by
        rcases List.mem_iff_getElem.mp hch with ⟨i, hi, rfl⟩
        rw [List.getElem_zipIdx]; exact List.getElem_mem _
      exact ⟨hne ch.1 hm, hw ch.1 hm⟩)).trans (hsum_vars ▸ hcnt (k / 2))
  have hchain_lt : k < N + N →
      (((List.range (N + N + ψ.length + 1)).map fun j =>
        if strictOrder then ((4, (N + N + j, N + N + j + 1)), (0, 0))
        else ((1, (N + N + j + 1, N + N + j)), (0, 0))).flatMap specCoups).count k = 0 := by
    intro hk
    rw [List.count_eq_zero]
    intro hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨_, ⟨j, _, rfl⟩, hkc⟩
    cases strictOrder <;> simp [specCoups] at hkc <;> omega
  by_cases hk : k < N + N
  · have h1 := hv1_lt hk
    have h2 := hv2_lt hk
    have h3 := hcl_lt hk
    dsimp only [mkCl] at h3
    have h4 := hchain_lt hk
    omega
  · push Not at hk
    have hv1_ge : (((List.range N).map fun i => ((0, (i + i, i + i + 1)), (N + N + i, 0))).flatMap
        specCoups).count k ≤ 1 := by
      rw [List.flatMap_map, list_count_flatMap_eq]
      apply (hle_sum (List.range N) _ (fun i => if N + N + i = k then 1 else 0)
        (fun i hi => ?_)).trans
        (sum_count_indicator_le_one N (fun i => N + N + i) (fun _ _ h => by dsimp at h; omega) k)
      have hi' := List.mem_range.mp hi
      simp only [specCoups_0, List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hv2_ge : (((List.range N).map fun i =>
        ((2, (i + i, i + i + 1)), (N + N + N + 2 + ψ.length + i, 0))).flatMap
        specCoups).count k ≤ 1 := by
      rw [List.flatMap_map, list_count_flatMap_eq]
      apply (hle_sum (List.range N) _
        (fun i => if N + N + N + 2 + ψ.length + i = k then 1 else 0) (fun i hi => ?_)).trans
        (sum_count_indicator_le_one N (fun i => N + N + N + 2 + ψ.length + i)
          (fun _ _ h => by dsimp at h; omega) k)
      have hi' := List.mem_range.mp hi
      simp only [specCoups_2, List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hcl_ge : ((ψ.zipIdx.map mkCl).flatMap specCoups).count k ≤ 1 := by
      rw [List.flatMap_map, list_count_flatMap_eq]
      have hle_ind : (ψ.zipIdx.map fun ch => (specCoups (mkCl ch)).count k).sum ≤
          ((List.range ψ.length).map fun h => if N + N + N + 2 + h = k then 1 else 0).sum := by
        have hstep : ∀ ch ∈ ψ.zipIdx,
            (specCoups (mkCl ch)).count k ≤ if N + N + N + 2 + ch.2 = k then 1 else 0 := by
          intro ch hch
          rcases List.getElem_of_mem hch with ⟨i, hi, rfl⟩
          rw [List.getElem_zipIdx]
          have hc_mem : ψ[i]'(by simpa using hi) ∈ ψ := List.getElem_mem _
          have hne_i := hne _ hc_mem
          have hw_i := hw _ hc_mem
          have hvars_i := hvars _ hc_mem
          dsimp only [mkCl]
          generalize hc_eq : ψ[i]'(by simpa using hi) = c at hne_i hw_i hvars_i ⊢
          have hbar_lt : ∀ l ∈ c, barCoup l < N + N := fun l hl => by
            have := hvars_i l hl; rw [barCoup_eq]; split_ifs <;> omega
          rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, rest⟩⟩⟩
          · exact absurd rfl hne_i
          · have hb0 := hbar_lt l0 (by simp)
            simp only [List.length_cons, List.length_nil, show (0 + 1 == 1) = true from rfl,
              ↓reduceIte, specCoups_1, List.getD_cons_zero, List.count_cons, List.count_nil,
              beq_iff_eq]
            split_ifs <;> omega
          · have hb0 := hbar_lt l0 (by simp); have hb1 := hbar_lt l1 (by simp)
            simp only [List.length_cons, List.length_nil, show (0 + 1 + 1 == 1) = false from rfl,
              show (0 + 1 + 1 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, specCoups_2,
              List.getD_cons_zero, List.getD_cons_succ, List.count_cons, List.count_nil, beq_iff_eq]
            split_ifs <;> omega
          · cases rest with
            | nil =>
              have hb0 := hbar_lt l0 (by simp); have hb1 := hbar_lt l1 (by simp)
              have hb2 := hbar_lt l2 (by simp)
              simp only [List.length_cons, List.length_nil,
                show (0 + 1 + 1 + 1 == 1) = false from rfl,
                show (0 + 1 + 1 + 1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                specCoups_3, List.getD_cons_zero, List.getD_cons_succ, List.count_cons,
                List.count_nil, beq_iff_eq]
              split_ifs <;> omega
            | cons _ _ => simp only [List.length_cons] at hw_i; omega
        have hmap_le : ∀ (L : List (Clause ℕ × ℕ)) (f g : Clause ℕ × ℕ → ℕ),
            (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
          intro L f g hfg
          induction L with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := hfg a (List.mem_cons_self ..)
            have h2 := ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)
            omega
        have hle1 := hmap_le ψ.zipIdx _ (fun ch => if N + N + N + 2 + ch.2 = k then 1 else 0) hstep
        have hr_eq : (ψ.zipIdx.map fun ch => if N + N + N + 2 + ch.2 = k then 1 else 0) =
            (List.range ψ.length).map fun h => if N + N + N + 2 + h = k then 1 else 0 := by
          apply List.ext_getElem; · simp
          · intro i hi1 hi2; simp [List.getElem_zipIdx]
        rw [hr_eq] at hle1; exact hle1
      exact hle_ind.trans (sum_count_indicator_le_one ψ.length (fun h => N + N + N + 2 + h)
        (fun _ _ h => by dsimp at h; omega) k)
    have hchain_ge : (((List.range (N + N + ψ.length + 1)).map fun j =>
        if strictOrder then ((4, (N + N + j, N + N + j + 1)), (0, 0))
        else ((1, (N + N + j + 1, N + N + j)), (0, 0))).flatMap specCoups).count k ≤ 2 := by
      rw [List.flatMap_map, list_count_flatMap_eq]
      have h1 : ((List.range (N + N + ψ.length + 1)).map
          (fun x => (specCoups (if strictOrder then ((4, (N + N + x, N + N + x + 1)), (0, 0))
            else ((1, (N + N + x + 1, N + N + x)), (0, 0)))).count k)).sum ≤
          ((List.range (N + N + ψ.length + 1)).map
            fun j => (if N + N + j = k then 1 else 0) +
              (if N + N + j + 1 = k then 1 else 0)).sum := by
        apply hle_sum; intro j _
        cases strictOrder
        · simp only [Bool.false_eq_true, ↓reduceIte, specCoups_1, List.count_cons, List.count_nil,
            beq_iff_eq]; split_ifs <;> omega
        · simp only [↓reduceIte, specCoups_4, List.count_cons, List.count_nil, beq_iff_eq]
          split_ifs <;> omega
      have hadd : ∀ (L : List ℕ) (f g : ℕ → ℕ),
          (L.map fun j => f j + g j).sum = (L.map f).sum + (L.map g).sum := by
        intro L f g; induction L with | nil => simp | cons a tl ih => simp [ih]; omega
      rw [hadd] at h1
      have ha := sum_count_indicator_le_one (N + N + ψ.length + 1) (fun j => N + N + j)
        (fun _ _ h => by dsimp at h; omega) k
      have hb := sum_count_indicator_le_one (N + N + ψ.length + 1) (fun j => N + N + j + 1)
        (fun _ _ h => by dsimp at h; omega) k
      exact h1.trans (by omega)
    dsimp only [mkCl] at hcl_ge
    omega

/-! ### Closed-form edge potential and zero cycle collisions -/

/-- Closed-form displacement of slot `r` in gadget `spec` under unit expansion of coupling `c`. -/
@[expose] def gadgetDisp (spec : GadgetSpec) (c : ℕ) (r : ℕ) : ℤ × ℤ :=
  let tag := spec.1.1
  let ia : ℤ := if spec.1.2.1 == c then 1 else 0
  let ib : ℤ := if spec.1.2.2 == c then 1 else 0
  let ic : ℤ := if spec.2.1 == c then 1 else 0
  let id' : ℤ := if spec.2.2 == c then 1 else 0
  if tag == 0 then
    if 1 ≤ r ∧ r ≤ 4 then (ic, 0)
    else if r = 6 ∨ r = 7 then (ia, 0)
    else if 8 ≤ r ∧ r ≤ 10 then (ia + ib, 0)
    else (0, 0)
  else if tag == 1 then
    if r = 1 ∨ r = 2 then (ia, 0)
    else if 4 ≤ r ∧ r ≤ 6 then (ib, 0)
    else (0, 0)
  else if tag == 2 then
    if r = 1 ∨ r = 2 then (ia, 0)
    else if r = 3 ∨ r = 4 then (ia + ib, 0)
    else if 6 ≤ r ∧ r ≤ 11 then (ic, 0)
    else (0, 0)
  else if tag == 3 then
    if r = 1 ∨ r = 2 then (ia, 0)
    else if r = 3 ∨ r = 4 then (ia + ib, 0)
    else if r = 5 ∨ r = 6 then (ia + ib + ic, 0)
    else if 8 ≤ r ∧ r ≤ 16 then (id', 0)
    else (0, 0)
  else
    if r = 3 then (0, ib)
    else if 5 ≤ r ∧ r ≤ 7 then (ia, 0)
    else (0, 0)

/-- Closed-form formula for `gadgetDisp`. -/
theorem gadgetDisp_eq (spec : GadgetSpec) (c r : ℕ) :
    gadgetDisp spec c r =
      let ia : ℤ := if spec.1.2.1 == c then 1 else 0
      let ib : ℤ := if spec.1.2.2 == c then 1 else 0
      let ic : ℤ := if spec.2.1 == c then 1 else 0
      let id' : ℤ := if spec.2.2 == c then 1 else 0
      if spec.1.1 == 0 then
        if 1 ≤ r ∧ r ≤ 4 then (ic, 0) else if r = 6 ∨ r = 7 then (ia, 0)
        else if 8 ≤ r ∧ r ≤ 10 then (ia + ib, 0) else (0, 0)
      else if spec.1.1 == 1 then
        if r = 1 ∨ r = 2 then (ia, 0) else if 4 ≤ r ∧ r ≤ 6 then (ib, 0) else (0, 0)
      else if spec.1.1 == 2 then
        if r = 1 ∨ r = 2 then (ia, 0) else if r = 3 ∨ r = 4 then (ia + ib, 0)
        else if 6 ≤ r ∧ r ≤ 11 then (ic, 0) else (0, 0)
      else if spec.1.1 == 3 then
        if r = 1 ∨ r = 2 then (ia, 0) else if r = 3 ∨ r = 4 then (ia + ib, 0)
        else if r = 5 ∨ r = 6 then (ia + ib + ic, 0)
        else if 8 ≤ r ∧ r ≤ 16 then (id', 0) else (0, 0)
      else if r = 3 then (0, ib) else if 5 ≤ r ∧ r ≤ 7 then (ia, 0) else (0, 0) := rfl

/-- Global closed-form coupling potential `dispOf specs c v` for `buildGridInstance K specs`. -/
@[expose] def dispOf (specs : List GadgetSpec) (c : ℕ) (v : ℕ) : ℤ × ℤ :=
  if v < 6 * specs.length then (0, 0)
  else
    let g := (v - 6 * specs.length) / 18
    let r := (v - 6 * specs.length) % 18
    gadgetDisp (specs.getD g ((0, (0, 0)), (0, 0))) c r

/-- `dispOf` vanishes on every spine vertex `v < 6 * specs.length`. -/
theorem dispOf_spine {specs : List GadgetSpec} {c v : ℕ} (hv : v < 6 * specs.length) :
    dispOf specs c v = (0, 0) := by
  unfold dispOf; simp only [hv, ↓reduceIte]

/-- `dispOf` on gadget vertex `6 * specs.length + 18 * g + r` equals `gadgetDisp specs[g] c r`. -/
theorem dispOf_gadget {specs : List GadgetSpec} {c g r : ℕ} (hg : g < specs.length) (hr : r < 18) :
    dispOf specs c (6 * specs.length + 18 * g + r) = gadgetDisp specs[g] c r := by
  unfold dispOf
  have h1 : ¬ 6 * specs.length + 18 * g + r < 6 * specs.length := by omega
  have h2 : (6 * specs.length + 18 * g + r - 6 * specs.length) / 18 = g := by omega
  have h3 : (6 * specs.length + 18 * g + r - 6 * specs.length) % 18 = r := by omega
  simp only [h1, ↓reduceIte, h2, h3, getD_eq_getElem _ _ hg]

/-- Operation lookup on an internal edge `(B + r₁, B + r₂)` of gadget `g`. -/
theorem buildGridInstance_findOp_gadget (K : ℕ) (specs : List GadgetSpec)
    {g : ℕ} (hg : g < specs.length) {r₁ r₂ : ℕ} (hr1 : r₁ < 18) (hr2 : r₂ < 18) :
    (buildGridInstance K specs).findOp (6 * specs.length + 18 * g + r₁)
      (6 * specs.length + 18 * g + r₂) =
      (gadgetOps (6 * specs.length + 18 * g) specs[g]).find? fun o =>
        (o.1.1 == 6 * specs.length + 18 * g + r₁ && o.1.2 == 6 * specs.length + 18 * g + r₂) ||
        (o.1.1 == 6 * specs.length + 18 * g + r₂ && o.1.2 == 6 * specs.length + 18 * g + r₁) := by
  let S := 6 * specs.length
  let u := S + 18 * g + r₁
  let v := S + 18 * g + r₂
  let pred : ((ℕ × ℕ) × (Bool × ℕ)) → Bool := fun o =>
    (o.1.1 == u && o.1.2 == v) || (o.1.1 == v && o.1.2 == u)
  have hout : ∀ (g' : ℕ) (spec : GadgetSpec), g' ≠ g →
      ∀ o ∈ gadgetOps (S + 18 * g') spec, pred o = false := by
    intro g' spec hne o ho
    rw [Bool.eq_false_iff]; intro hp
    simp only [pred, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rw [gadgetOps_eq] at ho
    split_ifs at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;>
      rcases ho with rfl | rfl | rfl | rfl <;>
      rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (dsimp only at h1; omega)
  have haux : ∀ (L : List (GadgetSpec × ℕ)), L.Nodup →
      (∀ x ∈ L, x.2 ≠ g → ∀ o ∈ gadgetOps (S + 18 * x.2) x.1, pred o = false) →
      (specs[g], g) ∈ L → (∀ x ∈ L, x.2 = g → x = (specs[g], g)) →
      (L.flatMap fun sg => gadgetOps (S + 18 * sg.2) sg.1).find? pred =
        (gadgetOps (S + 18 * g) specs[g]).find? pred := by
    intro L
    induction L with
    | nil => intro _ _ hm; cases hm
    | cons hd tl ih =>
      intro hnd hall hmem huniq
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_tl⟩
      simp only [List.flatMap_cons, List.find?_append]
      by_cases hdg : hd.2 = g
      · have heq := huniq hd (List.mem_cons_self ..) hdg
        subst heq
        cases hf : (gadgetOps (S + 18 * g) specs[g]).find? pred with
        | some o => rfl
        | none =>
          simp only [Option.none_or]
          rw [List.find?_eq_none]
          intro o ho hp
          rcases List.mem_flatMap.mp ho with ⟨sg, hsg, hgo⟩
          have hne_sg : sg.2 ≠ g := fun h =>
            hnotmem ((huniq sg (List.mem_cons_of_mem _ hsg) h) ▸ hsg)
          have hfalse := hall sg (List.mem_cons_of_mem _ hsg) hne_sg o hgo
          rw [hp] at hfalse; cases hfalse
      · have hnone : (gadgetOps (S + 18 * hd.2) hd.1).find? pred = none := by
          rw [List.find?_eq_none]
          intro o ho hp
          have := hall hd (List.mem_cons_self ..) hdg o ho
          rw [hp] at this; cases this
        rw [hnone, Option.none_or]
        have hmem_tl : (specs[g], g) ∈ tl := by
          rcases List.mem_cons.mp hmem with h1 | h2
          · exfalso; exact hdg (congrArg Prod.snd h1).symm
          · exact h2
        exact ih hnd_tl (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hmem_tl
          (fun x hx => huniq x (List.mem_cons_of_mem _ hx))
  rw [GridInstance.findOp_eq, buildGridInstance_ops]
  apply haux specs.zipIdx
  · rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have h2 := congrArg Prod.snd heq
    simp only [List.getElem_zipIdx] at h2
    exact Fin.ext (by omega)
  · intro x _ hne; exact hout x.2 x.1 hne
  · rw [List.mem_iff_getElem]; exact ⟨g, by simp [hg], by simp [List.getElem_zipIdx]⟩
  · intro x hx hxg
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    simp only [List.getElem_zipIdx, Nat.zero_add] at hxg ⊢
    subst hxg; rfl

private theorem gadgetOps_shift_find? (B : ℕ) (spec : GadgetSpec) (r₁ r₂ : ℕ) :
    ((gadgetOps B spec).find? fun o =>
      (o.1.1 == B + r₁ && o.1.2 == B + r₂) || (o.1.1 == B + r₂ && o.1.2 == B + r₁)) =
      ((gadgetOps 0 spec).find? fun o =>
        (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁)).map fun o =>
          ((B + o.1.1, B + o.1.2), o.2) := by
  have hmap : gadgetOps B spec =
      (gadgetOps 0 spec).map fun o => ((B + o.1.1, B + o.1.2), o.2) := by
    rw [gadgetOps_eq, gadgetOps_eq]; split_ifs <;> simp
  rw [hmap, List.find?_map]
  have hpred : ∀ o : (ℕ × ℕ) × (Bool × ℕ),
      ((B + o.1.1 == B + r₁ && B + o.1.2 == B + r₂) ||
        (B + o.1.1 == B + r₂ && B + o.1.2 == B + r₁)) =
      ((o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁)) := fun o => by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    omega
  congr 1; congr 1; funext o; exact hpred o

private theorem tmpl_gadgetDisp_edge (spec : GadgetSpec) (c r₁ r₂ : ℕ)
    (hint : (r₁, r₂) ∈ tmplIntEdges spec.1.1) :
    vecSub (gadgetDisp spec c r₂) (gadgetDisp spec c r₁) =
      match (gadgetOps 0 spec).find? fun o =>
          (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁) with
      | none => (0, 0)
      | some o =>
          if o.2.2 == c then
            vecSub ((tmplRelCoords spec.1.1).getD r₂ (0, 0))
              ((tmplRelCoords spec.1.1).getD r₁ (0, 0))
          else (0, 0) := by
  rcases spec with ⟨⟨tag, ⟨a, b⟩⟩, ⟨c', d⟩⟩
  let tag' : ℕ := if tag ≤ 3 then tag else 4
  let ba : Bool := a == c
  let bb : Bool := b == c
  let bc : Bool := c' == c
  let bd : Bool := d == c
  let spec' : GadgetSpec := ((tag', (if ba then 1 else 0, if bb then 1 else 0)),
    (if bc then 1 else 0, if bd then 1 else 0))
  have htag_rel : tmplRelCoords tag = tmplRelCoords tag' := by
    by_cases h : tag ≤ 3
    · simp [tag', h]
    · simp only [tag', h, ↓reduceIte]
      rw [tmplRelCoords_ge_four (by omega), tmplRelCoords_ge_four (le_refl 4)]
  have htag_int : tmplIntEdges tag = tmplIntEdges tag' := by
    by_cases h : tag ≤ 3
    · simp [tag', h]
    · simp only [tag', h, ↓reduceIte]
      rw [tmplIntEdges_ge_four (by omega), tmplIntEdges_ge_four (le_refl 4)]
  have hdisp_eq : ∀ r, gadgetDisp ((tag, (a, b)), (c', d)) c r = gadgetDisp spec' 1 r := by
    intro r
    have hba : ((if ba then 1 else 0) == 1) = (a == c) := by cases h : (a == c) <;> simp [ba, h]
    have hbb : ((if bb then 1 else 0) == 1) = (b == c) := by cases h : (b == c) <;> simp [bb, h]
    have hbc : ((if bc then 1 else 0) == 1) = (c' == c) := by cases h : (c' == c) <;> simp [bc, h]
    have hbd : ((if bd then 1 else 0) == 1) = (d == c) := by cases h : (d == c) <;> simp [bd, h]
    unfold gadgetDisp
    dsimp only [spec']
    rw [hba, hbb, hbc, hbd]
    dsimp only [tag']
    rcases tag with _ | _ | _ | _ | _ <;> rfl
  have hrhs_eq :
      (match (gadgetOps 0 ((tag, (a, b)), (c', d))).find? fun o =>
          (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁) with
       | none => (0, 0)
       | some o =>
           if o.2.2 == c then
             vecSub ((tmplRelCoords tag).getD r₂ (0, 0)) ((tmplRelCoords tag).getD r₁ (0, 0))
           else (0, 0)) =
      (match (gadgetOps 0 spec').find? fun o =>
          (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁) with
       | none => (0, 0)
       | some o =>
           if o.2.2 == 1 then
             vecSub ((tmplRelCoords tag').getD r₂ (0, 0)) ((tmplRelCoords tag').getD r₁ (0, 0))
           else (0, 0)) := by
    rw [htag_rel]
    have hmap : gadgetOps 0 spec' = (gadgetOps 0 ((tag, (a, b)), (c', d))).map fun o =>
        (o.1, (o.2.1, if o.2.2 == c then 1 else 0)) := by
      dsimp only [spec', tag', ba, bb, bc, bd]
      by_cases h : tag ≤ 3
      · interval_cases tag <;> simp [gadgetOps_eq]
      · rw [gadgetOps_eq, gadgetOps_eq]
        simp [h, show tag ≠ 0 by omega, show tag ≠ 1 by omega,
          show tag ≠ 2 by omega, show tag ≠ 3 by omega]
    rw [hmap, List.find?_map]
    have hpred_eq :
        ((fun o : (ℕ × ℕ) × (Bool × ℕ) =>
            (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁)) ∘
          fun o : (ℕ × ℕ) × (Bool × ℕ) => (o.1, (o.2.1, if o.2.2 == c then 1 else 0))) =
        (fun o : (ℕ × ℕ) × (Bool × ℕ) =>
            (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁)) := rfl
    rw [hpred_eq]
    cases (gadgetOps 0 ((tag, (a, b)), (c', d))).find? fun o =>
        (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁) with
    | none => rfl
    | some o =>
      dsimp only [Option.map_some]
      cases (o.2.2 == c) <;> rfl
  rw [hdisp_eq r₂, hdisp_eq r₁, hrhs_eq]
  rw [htag_int] at hint
  have hdec : ∀ t ∈ [0, 1, 2, 3, 4], ∀ (b1 b2 b3 b4 : Bool), ∀ e ∈ tmplIntEdges t,
      let sp : GadgetSpec := ((t, (if b1 then 1 else 0, if b2 then 1 else 0)),
        (if b3 then 1 else 0, if b4 then 1 else 0))
      vecSub (gadgetDisp sp 1 e.2) (gadgetDisp sp 1 e.1) =
        match (gadgetOps 0 sp).find? fun o =>
            (o.1.1 == e.1 && o.1.2 == e.2) || (o.1.1 == e.2 && o.1.2 == e.1) with
        | none => (0, 0)
        | some o =>
            if o.2.2 == 1 then
              vecSub ((tmplRelCoords t).getD e.2 (0, 0)) ((tmplRelCoords t).getD e.1 (0, 0))
            else (0, 0) := by
    decide
  have ht_mem : tag' ∈ [0, 1, 2, 3, 4] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, tag']; split_ifs <;> omega
  exact hdec tag' ht_mem ba bb bc bd (r₁, r₂) hint

/-- `dispOf` is an exact edge potential for `couplingEdgeDelta` on every adjacent pair of vertices
in `buildGridInstance K specs`. -/
theorem dispOf_edge_eq (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (c : Fin ((buildGridInstance K specs).toOpSystem hv).numCouplings)
    {u v : Fin ((buildGridInstance K specs).toShape hv).n}
    (huv : ((buildGridInstance K specs).toShape hv).adj.Adj u v) :
    ((buildGridInstance K specs).toOpSystem hv).couplingEdgeDelta c u v =
      vecSub (dispOf specs c.val v.val) (dispOf specs c.val u.val) := by
  let inst := buildGridInstance K specs
  let S := 6 * specs.length
  have hmem_e : (u.val, v.val) ∈ inst.edges ∨ (v.val, u.val) ∈ inst.edges := by
    change inst.adjBool u.val v.val = true at huv
    rw [GridInstance.adjBool_eq] at huv
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at huv
    rcases huv.2 with ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr hab
  have hdir : ∀ (a b : Fin (inst.toShape hv).n), (a.val, b.val) ∈ inst.edges →
      (inst.toOpSystem hv).couplingEdgeDelta c a b =
        vecSub (dispOf specs c.val b.val) (dispOf specs c.val a.val) := by
    intro a b hab
    have hno_op_spine : ∀ x y : ℕ, x < S → inst.findOp x y = none := by
      intro x y hx
      rw [GridInstance.findOp_eq, List.find?_eq_none]
      intro o ho hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      rw [buildGridInstance_ops, List.mem_flatMap] at ho
      rcases ho with ⟨sg, _, hgo⟩
      rw [gadgetOps_eq] at hgo
      split_ifs at hgo <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hgo <;>
        rcases hgo with rfl | rfl | rfl | rfl <;>
        rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        ((try dsimp only at h1); (try dsimp only at h2); omega)
    rw [buildGridInstance_edges] at hab
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hab
    rcases hab with ⟨y, hy, heq⟩ | ⟨sg, hsg, hmem⟩
    · have ha : a.val = y := (congrArg Prod.fst heq).symm
      have hb : b.val = y + 1 := (congrArg Prod.snd heq).symm
      have hf : inst.findOp a.val b.val = none := hno_op_spine a.val b.val (by omega)
      have hcd : (inst.toOpSystem hv).couplingEdgeDelta c a b = (0, 0) := by
        rw [OpSystem.couplingEdgeDelta_eq, (inst.toOpSystem_coupling_eq_none hv a b).mpr hf]; simp
      rw [hcd, dispOf_spine (by omega), dispOf_spine (by omega), vecSub_self]
    · rcases List.getElem_of_mem hsg with ⟨g, hg, hsgeq⟩
      rw [List.getElem_zipIdx] at hsgeq
      have hg' : g < specs.length := by simpa using hg
      have hsg1 : sg.1 = specs[g] := (congrArg Prod.fst hsgeq).symm
      have hsg2 : sg.2 = g := by simpa using (congrArg Prod.snd hsgeq).symm
      rcases hmem with ⟨⟨dy, slot⟩, hatt, heq⟩ | ⟨⟨r₁, r₂⟩, hint, heq⟩
      · rw [hsg1] at hatt; rw [hsg2] at heq
        have ha : a.val = 6 * g + dy := (congrArg Prod.fst heq).symm
        have hb : b.val = S + 18 * g + slot := (congrArg Prod.snd heq).symm
        have hdy : dy < 6 := ((tmpl_bounds specs[g].1.1).2.2.1 _ hatt).1
        have hsl : slot < 18 := ((tmpl_bounds specs[g].1.1).2.2.1 _ hatt).2.1
        have hf : inst.findOp a.val b.val = none := hno_op_spine a.val b.val (by omega)
        have hcd : (inst.toOpSystem hv).couplingEdgeDelta c a b = (0, 0) := by
          rw [OpSystem.couplingEdgeDelta_eq, (inst.toOpSystem_coupling_eq_none hv a b).mpr hf]; simp
        have hgd0 : gadgetDisp specs[g] c.val slot = (0, 0) := by
          rw [tmplSpineAttach_eq] at hatt
          unfold gadgetDisp
          split_ifs at hatt <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hatt <;>
            rcases hatt with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all
        rw [hcd, hb, dispOf_gadget hg' hsl, dispOf_spine (show a.val < 6 * specs.length by omega),
          hgd0, vecSub_self]
      · rw [hsg1] at hint; rw [hsg2] at heq
        have ha : a.val = S + 18 * g + r₁ := (congrArg Prod.fst heq).symm
        have hb : b.val = S + 18 * g + r₂ := (congrArg Prod.snd heq).symm
        have hr12 := (tmpl_bounds specs[g].1.1).2.2.2 _ hint
        have hr1 : r₁ < 18 := by omega
        have hr2 : r₂ < 18 := hr12.2.1
        rw [ha, hb, dispOf_gadget hg' hr1, dispOf_gadget hg' hr2]
        have hpos_a : (inst.toShape hv).pos a =
            (((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).1,
             ((tmplRelCoords specs[g].1.1).getD r₁ (0, 0)).2 + ((6 * g : ℕ) : ℤ)) := by
          rw [GridInstance.toShape_pos, ← getD_eq_getElem _ (0, 0), ha]
          exact buildGridInstance_pos_gadget K specs hg' hr1
        have hpos_b : (inst.toShape hv).pos b =
            (((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).1,
             ((tmplRelCoords specs[g].1.1).getD r₂ (0, 0)).2 + ((6 * g : ℕ) : ℤ)) := by
          rw [GridInstance.toShape_pos, ← getD_eq_getElem _ (0, 0), hb]
          exact buildGridInstance_pos_gadget K specs hg' hr2
        have hf := buildGridInstance_findOp_gadget K specs hg' hr1 hr2
        rw [gadgetOps_shift_find? (6 * specs.length + 18 * g) specs[g] r₁ r₂, ← ha, ← hb] at hf
        change inst.findOp a.val b.val = _ at hf
        have htmpl := tmpl_gadgetDisp_edge specs[g] c.val r₁ r₂ hint
        rw [htmpl]
        cases h0 : ((gadgetOps 0 specs[g]).find? fun o =>
            (o.1.1 == r₁ && o.1.2 == r₂) || (o.1.1 == r₂ && o.1.2 == r₁)) with
        | none =>
          rw [h0, Option.map_none] at hf
          rw [OpSystem.couplingEdgeDelta_eq, (inst.toOpSystem_coupling_eq_none hv a b).mpr hf]; simp
        | some o =>
          rw [h0, Option.map_some] at hf
          have ho_exp : o.2.1 = true := by
            have hm := List.mem_of_find?_eq_some h0
            rw [gadgetOps_eq] at hm
            split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
              rcases hm with rfl | rfl | rfl | rfl <;> rfl
          have hop_ab : (inst.toOpSystem hv).op a b = some .expand := by
            rw [inst.toOpSystem_op hv, hf]; simp [ho_exp]
          have hc_iff : (inst.toOpSystem hv).coupling a b = some c ↔ o.2.2 = c.val := by
            rw [inst.toOpSystem_coupling_eq_some hv, hf]; simp
          rw [OpSystem.couplingEdgeDelta_eq, OpSystem.edgeDelta_of_expand hop_ab]
          by_cases hco : o.2.2 = c.val
          · simp only [hc_iff.mpr hco, hco, beq_self_eq_true, ↓reduceIte, hpos_a, hpos_b]
            exact Prod.ext (by simp [vecSub_fst]) (by simp [vecSub_snd])
          · have hnc : (inst.toOpSystem hv).coupling a b ≠ some c := mt hc_iff.mp hco
            have hbf : (o.2.2 == c.val) = false := beq_false_of_ne hco
            simp [hnc, hbf]
  rcases hmem_e with huv_e | hvu_e
  · exact hdir u v huv_e
  · have h := hdir v u hvu_e
    change (inst.toOpSystem hv).couplingEdgeDelta c u v = _
    rw [(inst.toOpSystem hv).couplingEdgeDelta_symm c v u, h]
    exact Prod.ext (by simp [vecNeg_fst, vecSub_fst]) (by simp [vecNeg_snd, vecSub_snd])

/-- Every `buildGridInstance K specs` satisfies `walkCouplingDelta c p = dispOf v - dispOf u`. -/
theorem buildGridInstance_walkCouplingDelta (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (c : Fin ((buildGridInstance K specs).toOpSystem hv).numCouplings)
    {u v : Fin ((buildGridInstance K specs).toShape hv).n}
    (p : ((buildGridInstance K specs).toShape hv).adj.Walk u v) :
    ((buildGridInstance K specs).toOpSystem hv).walkCouplingDelta c p =
      vecSub (dispOf specs c.val v.val) (dispOf specs c.val u.val) := by
  induction p with
  | nil => exact (vecSub_self _).symm
  | @cons a b d hab rest ih =>
    rw [OpSystem.walkCouplingDelta_cons, dispOf_edge_eq K specs hv c hab, ih]
    exact Prod.ext (by simp [vecAdd_fst, vecSub_fst]) (by simp [vecAdd_snd, vecSub_snd])

/-- Every `buildGridInstance K specs` is cycle-collision-free under every continuous schedule. -/
theorem buildGridInstance_noCycleCollision (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (τ : ContinuousSchedule ((buildGridInstance K specs).toOpSystem hv).numCouplings) (t : ℝ) :
    ¬ HasCycleCollisionAt ((buildGridInstance K specs).toOpSystem hv) τ t := by
  rintro ⟨u, p, hp⟩
  apply hp
  have h0 : ∀ c, ((buildGridInstance K specs).toOpSystem hv).walkCouplingDelta c p = (0, 0) :=
    fun c => by rw [buildGridInstance_walkCouplingDelta K specs hv c p, vecSub_self]
  exact Prod.ext (by simp [h0]) (by simp [h0])

/-- Exact closed-form position of any vertex `v` in `buildGridInstance K specs` at time `t`. -/
theorem buildGridInstance_nodePosAt (K : ℕ) (specs : List GadgetSpec)
    (hv : (buildGridInstance K specs).Valid)
    (τ : ContinuousSchedule ((buildGridInstance K specs).toOpSystem hv).numCouplings) (t : ℝ)
    (v : Fin ((buildGridInstance K specs).toShape hv).n) :
    nodePosAt ((buildGridInstance K specs).toOpSystem hv) τ t
        ((buildGridInstance K specs).toShape hv).anchor v =
      (((((buildGridInstance K specs).toShape hv).pos v).1 : ℝ) +
          ∑ c : Fin ((buildGridInstance K specs).toOpSystem hv).numCouplings,
            progress (τ c) t * ((dispOf specs c.val v.val).1 : ℝ),
       ((((buildGridInstance K specs).toShape hv).pos v).2 : ℝ) +
          ∑ c : Fin ((buildGridInstance K specs).toOpSystem hv).numCouplings,
            progress (τ c) t * ((dispOf specs c.val v.val).2 : ℝ)) := by
  let inst := buildGridInstance K specs
  obtain ⟨p⟩ := (inst.toShape hv).connected (inst.toShape hv).anchor v
  rw [nodePosAt_eq_of_walk _ _ _ (buildGridInstance_noCycleCollision K specs hv τ t) _ _ p]
  have hGpos : 0 < specs.length := by
    have h1 : 0 < (buildGridInstance K specs).positions.length := (inst.valid_parts hv).1
    have h2 := buildGridInstance_positions_length K specs
    omega
  have h0 : ∀ c : Fin (inst.toOpSystem hv).numCouplings,
      dispOf specs c.val (inst.toShape hv).anchor.val = (0, 0) := fun c =>
    dispOf_spine (by change 0 < 6 * specs.length; omega)
  refine Prod.ext ?_ ?_
  · dsimp only; rw [walkDisp_fst]; congr 1; apply Finset.sum_congr rfl; intro c _
    rw [buildGridInstance_walkCouplingDelta K specs hv c p, h0 c]; simp [vecSub_fst]
  · dsimp only; rw [walkDisp_snd]; congr 1; apply Finset.sum_congr rfl; intro c _
    rw [buildGridInstance_walkCouplingDelta K specs hv c p, h0 c]; simp [vecSub_snd]

end

end Papers.arxiv_2305_01015
