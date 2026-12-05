module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.CombinedStageBiSpec

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths


/-!
# Appendix B.2 (Theorem 7, Stage 4, Part 2): Planarity and Modular Count of `eqToBi`

Proves straight-line planarity (`eqToBi_isStraightLinePlanar`) and modular model-count
preservation (`eqToBi_modelCount_mod`) of `eqToBi` modulo `2 ^ r + 1`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Stage 4 (`eqToBi`): Definition, Bipartition, and Polynomial-Time Computability -/

/-! ### 3. Straight-Line Planarity of `eqToBi` -/

theorem eqToBi_isStraightLinePlanar (r : ℕ) {E : EqCNF}
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true)
    (hsl : E.IsStraightLinePlanar) :
    (eqToBi r E).IsStraightLinePlanar := by
  have hwf := hsl.1
  refine ⟨eqToBi_wellFormed r hwf htwo, ?_⟩
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  let V₀ := Fin n ⊕ (Fin m ⊕ Fin E.eqs.length)
  have hcl_len : ∀ j : Fin m, E.clauses[j.1].length = 2 :=
    fun j ↦ (htwo E.clauses[j.1] (List.getElem_mem j.2)).choose
  let v0Fin (j : Fin m) : Fin n :=
    ⟨(E.clauses[j.1][0]'(by rw [hcl_len j]; decide)).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, _,
       List.getElem_mem (by rw [hcl_len j]; decide)⟩)⟩
  let v1Fin (j : Fin m) : Fin n :=
    ⟨(E.clauses[j.1][1]'(by rw [hcl_len j]; decide)).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, _,
       List.getElem_mem (by rw [hcl_len j]; decide)⟩)⟩
  let halfEdges : List (V₀ × V₀) :=
    (List.finRange (2 * m)).map fun q ↦
      let j : Fin m := ⟨q.1 / 2, by omega⟩
      if q.1 % 2 = 0 then (Sum.inl (v0Fin j), Sum.inr (Sum.inl j))
      else (Sum.inr (Sum.inl j), Sum.inl (v1Fin j))
  have hhe_len : halfEdges.length = 2 * m := by simp [halfEdges]
  have hhe_adj : ∀ p ∈ halfEdges, E.bipartiteGraph.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    let j : Fin m := ⟨q.1 / 2, by omega⟩
    by_cases hmod : q.1 % 2 = 0 <;> simp only [hmod, ↓reduceIte]
    · change (v0Fin j).1 ∈ clauseVars (E.clauses[j.1])
      exact List.mem_map.mpr ⟨_, List.getElem_mem (by rw [hcl_len j]; decide), rfl⟩
    · change (v1Fin j).1 ∈ clauseVars (E.clauses[j.1])
      exact List.mem_map.mpr ⟨_, List.getElem_mem (by rw [hcl_len j]; decide), rfl⟩
  have hhe_nd : (halfEdges.map fun p ↦ s(p.1, p.2)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_finRange (2 * m))]
    intro q₁ _ q₂ _ heq
    dsimp only [Function.comp_apply] at heq
    let j₁ : Fin m := ⟨q₁.1 / 2, by omega⟩
    let j₂ : Fin m := ⟨q₂.1 / 2, by omega⟩
    by_cases hm1 : q₁.1 % 2 = 0 <;> by_cases hm2 : q₂.1 % 2 = 0 <;>
      simp only [hm1, hm2, ↓reduceIte] at heq
    · rcases Sym2.eq_iff.mp heq with ⟨_, hj_eq⟩ | ⟨himp, _⟩
      · have hj12 : j₁.1 = j₂.1 := Fin.mk.inj (Sum.inl.inj (Sum.inr.inj hj_eq))
        exact Fin.ext (by dsimp only [j₁, j₂] at hj12; omega)
      · cases himp
    · rcases Sym2.eq_iff.mp heq with ⟨himp, _⟩ | ⟨hv_eq, hj_eq⟩
      · cases himp
      · have hj12 : j₁ = j₂ := Fin.ext (Fin.mk.inj (Sum.inl.inj (Sum.inr.inj hj_eq)))
        have hv01 : (v0Fin j₁).1 = (v1Fin j₁).1 := by
          have hv : (v0Fin j₁).1 = (v1Fin j₂).1 := Fin.mk.inj (Sum.inl.inj hv_eq)
          rw [← hj12] at hv; exact hv
        exact absurd hv01 (htwo E.clauses[j₁.1] (List.getElem_mem j₁.2)).choose_spec.1
    · rcases Sym2.eq_iff.mp heq with ⟨himp, _⟩ | ⟨hj_eq, hv_eq⟩
      · cases himp
      · have hj12 : j₁ = j₂ := Fin.ext (Fin.mk.inj (Sum.inl.inj (Sum.inr.inj hj_eq)))
        have hv01 : (v0Fin j₁).1 = (v1Fin j₁).1 := by
          have hv : (v0Fin j₂).1 = (v1Fin j₁).1 := (Fin.mk.inj (Sum.inl.inj hv_eq)).symm
          rw [← hj12] at hv; exact hv
        exact absurd hv01 (htwo E.clauses[j₁.1] (List.getElem_mem j₁.2)).choose_spec.1
    · rcases Sym2.eq_iff.mp heq with ⟨hj_eq, _⟩ | ⟨himp, _⟩
      · have hj12 : j₁.1 = j₂.1 := Fin.mk.inj (Sum.inl.inj (Sum.inr.inj hj_eq))
        exact Fin.ext (by dsimp only [j₁, j₂] at hj12; omega)
      · cases himp
  let G₁ := subdivideEdgesFixedGraph E.bipartiteGraph halfEdges 5
  have hG₁ : PaperLib.SimpleGraph.HasStraightLineDrawing G₁ :=
    isStraightLinePlanar_subdivideEdgesFixed hsl.2 5 halfEdges hhe_adj hhe_nd
  let spineHubs : List (V₀ ⊕ (Fin halfEdges.length × Fin 6)) :=
    (List.finRange M3).map fun jh ↦
      let j := jh.1 / 3
      let h := jh.1 % 3
      if h = 0 then Sum.inr (⟨2 * j, by rw [hhe_len]; dsimp only [M3] at jh; omega⟩, 1)
      else if h = 1 then Sum.inr (⟨2 * j, by rw [hhe_len]; dsimp only [M3] at jh; omega⟩, 5)
      else Sum.inr (⟨2 * j + 1, by rw [hhe_len]; dsimp only [M3] at jh; omega⟩, 2)
  have hsh_len : spineHubs.length = M3 := by simp [spineHubs]
  let G₂ := attachPendantPathsGraph G₁ (2 * r) spineHubs
  have hG₂ : PaperLib.SimpleGraph.HasStraightLineDrawing G₂ :=
    isStraightLinePlanar_attachPendantPaths hG₁ (2 * r) spineHubs
  let leafHubs : List
      ((V₀ ⊕ (Fin halfEdges.length × Fin 6)) ⊕ (Fin spineHubs.length × Fin (2 * r))) :=
    (List.finRange (M3 * r)).map fun (idx : Fin (M3 * r)) ↦
      have hr0 : 0 < r := by
        by_contra h0; have := idx.2; simp [Nat.eq_zero_of_not_pos h0] at this
      have hjh : idx.1 / r < spineHubs.length := by
        rw [hsh_len]; exact (Nat.div_lt_iff_lt_mul hr0).mpr idx.2
      Sum.inr (⟨idx.1 / r, hjh⟩, ⟨2 * (idx.1 % r) + 1, by have := Nat.mod_lt idx.1 hr0; omega⟩)
  have hlh_len : leafHubs.length = M3 * r := by simp [leafHubs]
  let G₃ := attachPendantPathsGraph G₂ 2 leafHubs
  have hG₃ : PaperLib.SimpleGraph.HasStraightLineDrawing G₃ :=
    isStraightLinePlanar_attachPendantPaths hG₂ 2 leafHubs
  set E' := eqToBi r E
  have hget_eq : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) {i₁ i₂ : ℕ} (hi_eq : i₁ = i₂)
      (hi : i₁ < l₁.length), l₁[i₁]'hi = l₂[i₂]'(hi_eq ▸ h ▸ hi) := by
    rintro _ _ _ rfl _ _ rfl _; rfl
  have hC' : E'.clauses.length = 4 * m + M3 * r := by
    dsimp only [E']; rw [eqToBi_clauses]; dsimp only
    simp [List.length_append, List.length_flatMap, List.map_const', m, M3]; ring
  have hQ' : E'.eqs.length = E.eqs.length + M3 + M3 * r := by
    dsimp only [E']; rw [eqToBi_eqs]; dsimp only
    simp [List.length_append, List.length_flatMap, List.map_const', M3]; ring
  let emb : Fin E'.numVars ⊕ (Fin E'.clauses.length ⊕ Fin E'.eqs.length) →
      (((V₀ ⊕ (Fin halfEdges.length × Fin 6)) ⊕ (Fin spineHubs.length × Fin (2 * r))) ⊕
        (Fin leafHubs.length × Fin 2))
    | Sum.inl w =>
      if h0 : w.1 < n then
        Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨w.1, h0⟩)))
      else if h1 : w.1 < n + 6 * m then
        let j := (w.1 - n) / 6
        let k := (w.1 - n) % 6
        if hk : k < 3 then
          Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; omega⟩, ⟨2 * k + 1, by omega⟩)))
        else
          Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; omega⟩,
            ⟨2 * (k - 3), by omega⟩)))
      else if h2 : w.1 < n + 6 * m + M3 * r then
        let idx := w.1 - (n + 6 * m)
        have hidx : idx < M3 * r := by omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        Sum.inl (Sum.inr (⟨idx / r, by rw [hsh_len]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
          ⟨2 * (idx % r) + 1, by have := Nat.mod_lt idx hr0; omega⟩))
      else
        let idx := w.1 - (n + 6 * m + M3 * r)
        have hidx : idx < leafHubs.length := by
          rw [hlh_len]; have := w.2
          change w.1 < n + 6 * m + M3 * r + M3 * r at this; omega
        Sum.inr (⟨idx, hidx⟩, 1)
    | Sum.inr (Sum.inl c) =>
      if hc0 : c.1 < 4 * m then
        let j := c.1 / 4
        let s := c.1 % 4
        if hs : s < 2 then
          Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; omega⟩, ⟨4 * s, by omega⟩)))
        else
          Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; omega⟩,
            ⟨4 * (s - 2) + 1, by omega⟩)))
      else
        let idx := c.1 - 4 * m
        have hidx : idx < leafHubs.length := by
          rw [hlh_len]; have := Nat.lt_of_lt_of_eq c.2 hC'; omega
        Sum.inr (⟨idx, hidx⟩, 0)
    | Sum.inr (Sum.inr e) =>
      if he0 : e.1 < E.eqs.length then
        Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨e.1, he0⟩))))
      else if he1 : e.1 < E.eqs.length + M3 then
        let jh := e.1 - E.eqs.length
        let j := jh / 3
        let h := jh % 3
        if h = 0 then
          Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; dsimp only [M3] at he1; omega⟩, 2)))
        else if h = 1 then
          Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨j, by dsimp only [M3] at he1; omega⟩))))
        else
          Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; dsimp only [M3] at he1; omega⟩,
            3)))
      else
        let idx := e.1 - (E.eqs.length + M3)
        have hidx : idx < M3 * r := by have := Nat.lt_of_lt_of_eq e.2 hQ'; omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        Sum.inl (Sum.inr (⟨idx / r, by rw [hsh_len]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
          ⟨2 * (idx % r), by have := Nat.mod_lt idx hr0; omega⟩))
  have hemb_inj : Function.Injective emb := by
    let code : (((V₀ ⊕ (Fin halfEdges.length × Fin 6)) ⊕ (Fin spineHubs.length × Fin (2 * r))) ⊕
        (Fin leafHubs.length × Fin 2)) → ℕ × ℕ
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl w))) => (0, w.1)
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) => (2, E.eqs.length + (3 * j.1 + 1))
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr e)))) => (2, e.1)
      | Sum.inl (Sum.inl (Sum.inr (q, u))) =>
          let j := q.1 / 2
          if q.1 % 2 = 0 then
            if u.1 % 2 = 1 then (0, n + 6 * j + u.1 / 2)
            else if u.1 = 2 then (2, E.eqs.length + 3 * j)
            else (1, 4 * j + u.1 / 4)
          else
            if u.1 % 2 = 0 then (0, n + 6 * j + (3 + u.1 / 2))
            else if u.1 = 3 then (2, E.eqs.length + (3 * j + 2))
            else (1, 4 * j + (2 + u.1 / 4))
      | Sum.inl (Sum.inr (jh, u)) =>
          if u.1 % 2 = 1 then (0, n + 6 * m + (jh.1 * r + u.1 / 2))
          else (2, E.eqs.length + M3 + (jh.1 * r + u.1 / 2))
      | Sum.inr (idx, b) =>
          if b.1 = 0 then (1, 4 * m + idx.1)
          else (0, n + 6 * m + M3 * r + idx.1)
    have hcode : ∀ z, code (emb z) =
        match z with
        | Sum.inl w => (0, w.1)
        | Sum.inr (Sum.inl c) => (1, c.1)
        | Sum.inr (Sum.inr e) => (2, e.1) := by
      rintro (w | (c | e)) <;> dsimp only [emb] <;> split_ifs
      · rfl
      · dsimp only [code]
        have hev : (2 * ((w.1 - n) / 6)) % 2 = 0 := by omega
        have hj : (2 * ((w.1 - n) / 6)) / 2 = (w.1 - n) / 6 := by omega
        have hu : (2 * ((w.1 - n) % 6) + 1) % 2 = 1 := by omega
        have hd : (2 * ((w.1 - n) % 6) + 1) / 2 = (w.1 - n) % 6 := by omega
        rw [ite_eq_left hev, ite_eq_left hu, hj, hd]; congr 1; omega
      · dsimp only [code]
        have hodd : ¬ ((2 * ((w.1 - n) / 6) + 1) % 2 = 0) := by omega
        have hj : (2 * ((w.1 - n) / 6) + 1) / 2 = (w.1 - n) / 6 := by omega
        have hu : (2 * (((w.1 - n) % 6) - 3)) % 2 = 0 := by omega
        have hd : (2 * (((w.1 - n) % 6) - 3)) / 2 = ((w.1 - n) % 6) - 3 := by omega
        rw [ite_eq_right hodd, ite_eq_left hu, hj, hd]; congr 1; omega
      · dsimp only [code]
        have hu : (2 * ((w.1 - (n + 6 * m)) % r) + 1) % 2 = 1 := by omega
        have hd : (2 * ((w.1 - (n + 6 * m)) % r) + 1) / 2 = (w.1 - (n + 6 * m)) % r := by omega
        rw [ite_eq_left hu, hd]
        congr 1; rw [mul_comm ((w.1 - (n + 6 * m)) / r) r, Nat.div_add_mod]; omega
      · dsimp only [code]; simp; omega
      · dsimp only [code]
        have hev : (2 * (c.1 / 4)) % 2 = 0 := by omega
        have hj : (2 * (c.1 / 4)) / 2 = c.1 / 4 := by omega
        have hu1 : ¬ ((4 * (c.1 % 4)) % 2 = 1) := by omega
        have hu2 : ¬ (4 * (c.1 % 4) = 2) := by omega
        have hd : (4 * (c.1 % 4)) / 4 = c.1 % 4 := by omega
        rw [ite_eq_left hev, ite_eq_right hu1, ite_eq_right hu2, hj, hd]; congr 1; omega
      · dsimp only [code]
        have hodd : ¬ ((2 * (c.1 / 4) + 1) % 2 = 0) := by omega
        have hj : (2 * (c.1 / 4) + 1) / 2 = c.1 / 4 := by omega
        have hu1 : ¬ ((4 * (c.1 % 4 - 2) + 1) % 2 = 0) := by omega
        have hu2 : ¬ (4 * (c.1 % 4 - 2) + 1 = 3) := by omega
        have hd : (4 * (c.1 % 4 - 2) + 1) / 4 = c.1 % 4 - 2 := by omega
        rw [ite_eq_right hodd, ite_eq_right hu1, ite_eq_right hu2, hj, hd]; congr 1; omega
      · dsimp only [code]; simp; omega
      · rfl
      · dsimp only [code]; simp; omega
      · dsimp only [code]; congr 1; omega
      · dsimp only [code]; simp; omega
      · dsimp only [code]
        have hu : ¬ ((2 * ((e.1 - (E.eqs.length + M3)) % r)) % 2 = 1) := by omega
        have hd : (2 * ((e.1 - (E.eqs.length + M3)) % r)) / 2 =
            (e.1 - (E.eqs.length + M3)) % r := by omega
        rw [ite_eq_right hu, hd]
        congr 1; rw [mul_comm ((e.1 - (E.eqs.length + M3)) / r) r, Nat.div_add_mod]; omega
    intro z₁ z₂ heq
    have hc := (hcode z₁).symm.trans ((congrArg code heq).trans (hcode z₂))
    rcases z₁ with w₁ | (c₁ | e₁) <;> rcases z₂ with w₂ | (c₂ | e₂) <;>
      simp only [Prod.mk.injEq] at hc
    · exact congrArg Sum.inl (Fin.ext hc.2)
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hc.2)
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext hc.2)
  refine (isStraightLinePlanar_comap_injective hG₃ hemb_inj).mono ?_
  have hcheck : ∀ (w : Fin E'.numVars) (u : Fin E'.clauses.length ⊕ Fin E'.eqs.length),
      E'.bipartiteGraph.Adj (Sum.inl w) (Sum.inr u) →
        G₃.Adj (emb (Sum.inl w)) (emb (Sum.inr u)) := by
    intro w u hadj
    have hemb_gad : ∀ (j k : ℕ) (hj : j < m) (hk : k < 6) (hw : w.1 = n + 6 * j + k),
        emb (Sum.inl w) =
          if hk3 : k < 3 then
            Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; omega⟩, ⟨2 * k + 1, by omega⟩)))
          else
            Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; omega⟩,
              ⟨2 * (k - 3), by omega⟩))) := fun j k hj hk hw ↦ by
      dsimp only [emb]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      have hd : (w.1 - n) / 6 = j := by omega
      have hm : (w.1 - n) % 6 = k := by omega
      by_cases hk3 : k < 3
      · have hm3 : (w.1 - n) % 6 < 3 := by omega
        rw [dite_eq_left hk3, dite_eq_left hm3]
        congr 3; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · have hm3 : ¬ ((w.1 - n) % 6 < 3) := by omega
        rw [dite_eq_right hk3, dite_eq_right hm3]
        congr 3; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    rcases u with c | e
    · change w.1 ∈ clauseVars (E'.clauses[c.1]) at hadj
      by_cases hc0 : c.1 < 4 * m
      · let j := c.1 / 4
        let s := c.1 % 4
        have hj : j < m := by omega
        have hcl_eq : E'.clauses[c.1] =
            if s = 0 then [((v0Fin ⟨j, hj⟩).1, true), (n + 6 * j, true)]
            else if s = 1 then [(n + 6 * j + 1, true), (n + 6 * j + 2, true)]
            else if s = 2 then [(n + 6 * j + 3, true), (n + 6 * j + 4, true)]
            else [(n + 6 * j + 5, true), ((v1Fin ⟨j, hj⟩).1, true)] := by
          dsimp only [E']
          refine (hget_eq (eqToBi_clauses r E) rfl _).trans ?_
          dsimp only
          refine (List.getElem_append_left (i := c.1) (by
            simp only [flatMap_quad_len, List.length_range]; exact hc0)).trans ?_
          rw [flatMap_quad_getElem (List.range m) _ _ _ _ c.1 (by
            simp only [List.length_range]; exact hc0)]
          simp only [List.getElem_range]
          rw [List.getD_eq_getElem _ _ hj,
            List.getD_eq_getElem _ _ (by rw [hcl_len ⟨j, hj⟩]; decide),
            List.getD_eq_getElem _ _ (by rw [hcl_len ⟨j, hj⟩]; decide)]
        rw [hcl_eq] at hadj
        have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by dsimp only [s]; omega
        rcases hs4 with hs | hs | hs | hs
        · have hs2 : c.1 % 4 < 2 := by change s < 2; omega
          have hemb_c : emb (Sum.inr (Sum.inl c)) =
              Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; omega⟩, ⟨0, by omega⟩))) := by
            dsimp only [emb]; rw [dite_eq_left hc0, dite_eq_left hs2]
            congr 3; exact Prod.ext rfl (Fin.ext (by dsimp only; change 4 * s = 0; omega))
          rw [hemb_c]
          simp only [hs, ↓reduceIte, clauseVars_cons, clauseVars_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hadj
          rcases hadj with hw_x | hw_a0
          · have hwn : w.1 < n := hw_x ▸ (v0Fin ⟨j, hj⟩).2
            dsimp only [emb]; rw [dite_eq_left hwn]
            change G₁.Adj (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) (Sum.inr (⟨2 * j, _⟩, ⟨0, _⟩))
            refine Or.inl ⟨?_, rfl⟩
            dsimp only [halfEdges]
            rw [List.getElem_map, List.getElem_finRange]
            have hev : (2 * j) % 2 = 0 := by omega
            have hdiv : (2 * j) / 2 = j := by omega
            simp only [Fin.val_cast, hev, ↓reduceIte]
            refine congrArg Sum.inl (Fin.ext ?_)
            dsimp only
            rw [show (⟨(2 * j) / 2, by omega⟩ : Fin m) = ⟨j, hj⟩ from Fin.ext hdiv]
            exact hw_x
          · rw [hemb_gad j 0 hj (by decide) (by omega), dite_eq_left (by decide)]
            change G₁.Adj (Sum.inr (⟨2 * j, _⟩, 1)) (Sum.inr (⟨2 * j, _⟩, 0))
            exact ⟨rfl, Or.inr rfl⟩
        · have hs2 : c.1 % 4 < 2 := by change s < 2; omega
          have hemb_c : emb (Sum.inr (Sum.inl c)) =
              Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; omega⟩, ⟨4, by omega⟩))) := by
            dsimp only [emb]; rw [dite_eq_left hc0, dite_eq_left hs2]
            congr 3; exact Prod.ext rfl (Fin.ext (by dsimp only; change 4 * s = 4; omega))
          rw [hemb_c]
          simp only [hs, Nat.one_ne_zero, ↓reduceIte, clauseVars_cons,
            clauseVars_nil, List.mem_cons, List.not_mem_nil, or_false] at hadj
          rcases hadj with hw_a1 | hw_b0
          · rw [hemb_gad j 1 hj (by decide) hw_a1, dite_eq_left (by decide)]
            change G₁.Adj (Sum.inr (⟨2 * j, _⟩, 3)) (Sum.inr (⟨2 * j, _⟩, 4))
            exact ⟨rfl, Or.inl rfl⟩
          · rw [hemb_gad j 2 hj (by decide) hw_b0, dite_eq_left (by decide)]
            change G₁.Adj (Sum.inr (⟨2 * j, _⟩, 5)) (Sum.inr (⟨2 * j, _⟩, 4))
            exact ⟨rfl, Or.inr rfl⟩
        · have hs2 : ¬ (c.1 % 4 < 2) := by change ¬ (s < 2); omega
          have hemb_c : emb (Sum.inr (Sum.inl c)) =
              Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; omega⟩, ⟨1, by omega⟩))) := by
            dsimp only [emb]; rw [dite_eq_left hc0, dite_eq_right hs2]
            congr 3; exact Prod.ext rfl (Fin.ext (by dsimp only; change 4 * (s - 2) + 1 = 1; omega))
          rw [hemb_c]
          have hne0 : ¬ ((2 : ℕ) = 0) := by decide
          have hne1 : ¬ ((2 : ℕ) = 1) := by decide
          simp only [hs, hne0, hne1, ↓reduceIte, clauseVars_cons, clauseVars_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hadj
          rcases hadj with hw_b1 | hw_d0
          · rw [hemb_gad j 3 hj (by decide) hw_b1, dite_eq_right (by decide)]
            change G₁.Adj (Sum.inr (⟨2 * j + 1, _⟩, 0)) (Sum.inr (⟨2 * j + 1, _⟩, 1))
            exact ⟨rfl, Or.inl rfl⟩
          · rw [hemb_gad j 4 hj (by decide) hw_d0, dite_eq_right (by decide)]
            change G₁.Adj (Sum.inr (⟨2 * j + 1, _⟩, 2)) (Sum.inr (⟨2 * j + 1, _⟩, 1))
            exact ⟨rfl, Or.inr rfl⟩
        · have hs2 : ¬ (c.1 % 4 < 2) := by change ¬ (s < 2); omega
          have hemb_c : emb (Sum.inr (Sum.inl c)) =
              Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; omega⟩, ⟨5, by omega⟩))) := by
            dsimp only [emb]; rw [dite_eq_left hc0, dite_eq_right hs2]
            congr 3; exact Prod.ext rfl (Fin.ext (by dsimp only; change 4 * (s - 2) + 1 = 5; omega))
          rw [hemb_c]
          have hne0 : ¬ ((3 : ℕ) = 0) := by decide
          have hne1 : ¬ ((3 : ℕ) = 1) := by decide
          have hne2 : ¬ ((3 : ℕ) = 2) := by decide
          simp only [hs, hne0, hne1, hne2, ↓reduceIte, clauseVars_cons, clauseVars_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hadj
          rcases hadj with hw_d1 | hw_y
          · rw [hemb_gad j 5 hj (by decide) hw_d1, dite_eq_right (by decide)]
            change G₁.Adj (Sum.inr (⟨2 * j + 1, _⟩, 4)) (Sum.inr (⟨2 * j + 1, _⟩, 5))
            exact ⟨rfl, Or.inl rfl⟩
          · have hwn : w.1 < n := hw_y ▸ (v1Fin ⟨j, hj⟩).2
            dsimp only [emb]; rw [dite_eq_left hwn]
            change G₁.Adj (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) (Sum.inr (⟨2 * j + 1, _⟩, 5))
            refine Or.inr ⟨?_, rfl⟩
            dsimp only [halfEdges]
            rw [List.getElem_map, List.getElem_finRange]
            have hodd : ¬ ((2 * j + 1) % 2 = 0) := by omega
            have hdiv : (2 * j + 1) / 2 = j := by omega
            simp only [Fin.val_cast, hodd, ↓reduceIte]
            refine congrArg Sum.inl (Fin.ext ?_)
            dsimp only
            rw [show (⟨(2 * j + 1) / 2, by omega⟩ : Fin m) = ⟨j, hj⟩ from Fin.ext hdiv]
            exact hw_y
      · let idx := c.1 - 4 * m
        have hidx : idx < M3 * r := by have := Nat.lt_of_lt_of_eq c.2 hC'; omega
        have hcl_eq : E'.clauses[c.1] =
            [(n + 6 * m + idx, true), (n + 6 * m + M3 * r + idx, true)] := by
          dsimp only [E']
          refine (hget_eq (eqToBi_clauses r E) rfl _).trans ?_
          dsimp only
          refine (List.getElem_append_right (i := c.1) (by
            simp only [flatMap_quad_len, List.length_range]; dsimp only [m] at hc0; omega)).trans ?_
          refine (hget_eq rfl (by
            simp only [flatMap_quad_len, List.length_range]; rfl) _).trans ?_
          rw [getElem_flatMap_range_range_bi M3 r _ idx hidx]
          have hdm : idx / r * r + idx % r = idx := by rw [mul_comm]; exact Nat.div_add_mod idx r
          rw [hdm]
        rw [hcl_eq] at hadj
        simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hadj
        rcases hadj with hw_s | hw_w
        · dsimp only [emb]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
            dite_eq_right hc0]
          change G₃.Adj (Sum.inl _) (Sum.inr (⟨idx, _⟩, 0))
          refine ⟨?_, rfl⟩
          dsimp only [leafHubs]
          rw [List.getElem_map, List.getElem_finRange]
          have hsub : w.1 - (n + 6 * m) = idx := by omega
          congr 2 <;> ext <;> simp [hsub]
        · dsimp only [emb]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right hc0]
          change G₃.Adj (Sum.inr (⟨w.1 - (n + 6 * m + M3 * r), _⟩, 1)) (Sum.inr (⟨idx, _⟩, 0))
          exact ⟨Fin.ext (by dsimp only; omega), Or.inr rfl⟩
    · change w.1 = (E'.eqs[e.1]).1 ∨ w.1 = (E'.eqs[e.1]).2 at hadj
      by_cases he0 : e.1 < E.eqs.length
      · have heq_p : E'.eqs[e.1] = E.eqs[e.1] := by
          dsimp only [E']
          refine (hget_eq (eqToBi_eqs r E) rfl _).trans ?_
          dsimp only
          refine (List.getElem_append_left (i := e.1) (by
            simp only [List.length_append]; omega)).trans ?_
          exact List.getElem_append_left (i := e.1) he0
        rw [heq_p] at hadj
        have hp_wf := hwf.2 E.eqs[e.1] (List.getElem_mem he0)
        have hwn : w.1 < n := by rcases hadj with h | h <;> omega
        dsimp only [emb]
        rw [dite_eq_left hwn, dite_eq_left he0]
        change G₁.Adj (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) (Sum.inl (Sum.inr (Sum.inr ⟨e.1, he0⟩)))
        refine ⟨hadj, fun p hp hs ↦ ?_⟩
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
        by_cases hm_q : q.1 % 2 = 0 <;> simp only [hm_q, ↓reduceIte] at hs
        · rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · cases Sum.inr.inj h2
          · cases h1
        · rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases h1
          · cases Sum.inr.inj h2
      · by_cases he1 : e.1 < E.eqs.length + M3
        · let jh := e.1 - E.eqs.length
          have hjh : jh < M3 := by omega
          let j := jh / 3
          let h := jh % 3
          have hj : j < m := by dsimp only [M3] at hjh; omega
          have hjh_eq : 2 * jh = 6 * j + 2 * h := by dsimp only [j, h]; omega
          have heq_p : E'.eqs[e.1] = (n + 2 * jh, n + 2 * jh + 1) := by
            dsimp only [E']
            refine (hget_eq (eqToBi_eqs r E) rfl _).trans ?_
            dsimp only
            refine (List.getElem_append_left (i := e.1) (by
              simp only [List.length_append, List.length_map, List.length_range]; exact he1)).trans
              ?_
            refine (List.getElem_append_right (i := e.1) (Nat.not_lt.mp he0)).trans ?_
            rw [List.getElem_map, List.getElem_range]
          rw [heq_p] at hadj
          have hh3 : h = 0 ∨ h = 1 ∨ h = 2 := by dsimp only [h]; omega
          rcases hh3 with hh | hh | hh
          · have hemb_e : emb (Sum.inr (Sum.inr e)) =
                Sum.inl (Sum.inl (Sum.inr (⟨2 * j, by rw [hhe_len]; omega⟩, 2))) := by
              dsimp only [emb]; rw [dite_eq_right he0, dite_eq_left he1, ite_eq_left hh]
            rw [hemb_e]
            rcases hadj with hw0 | hw1
            · rw [hemb_gad j 0 hj (by decide) (by omega), dite_eq_left (by decide)]
              change G₁.Adj (Sum.inr (⟨2 * j, _⟩, 1)) (Sum.inr (⟨2 * j, _⟩, 2))
              exact ⟨rfl, Or.inl rfl⟩
            · rw [hemb_gad j 1 hj (by decide) (by omega), dite_eq_left (by decide)]
              change G₁.Adj (Sum.inr (⟨2 * j, _⟩, 3)) (Sum.inr (⟨2 * j, _⟩, 2))
              exact ⟨rfl, Or.inr rfl⟩
          · have hh0 : ¬ (h = 0) := by omega
            have hemb_e : emb (Sum.inr (Sum.inr e)) =
                Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨j, hj⟩)))) := by
              dsimp only [emb]; rw [dite_eq_right he0, dite_eq_left he1, ite_eq_right hh0,
                ite_eq_left hh]
            rw [hemb_e]
            rcases hadj with hw2 | hw3
            · rw [hemb_gad j 2 hj (by decide) (by omega), dite_eq_left (by decide)]
              change G₁.Adj (Sum.inr (⟨2 * j, _⟩, 5)) (Sum.inl (Sum.inr (Sum.inl ⟨j, hj⟩)))
              refine Or.inr ⟨?_, rfl⟩
              dsimp only [halfEdges]; rw [List.getElem_map, List.getElem_finRange]
              have hev : (2 * j) % 2 = 0 := by omega
              have hdiv : (2 * j) / 2 = j := by omega
              simp [hev, hdiv]
            · rw [hemb_gad j 3 hj (by decide) (by omega), dite_eq_right (by decide)]
              change G₁.Adj (Sum.inr (⟨2 * j + 1, _⟩, 0)) (Sum.inl (Sum.inr (Sum.inl ⟨j, hj⟩)))
              refine Or.inl ⟨?_, rfl⟩
              dsimp only [halfEdges]; rw [List.getElem_map, List.getElem_finRange]
              have hdiv : (2 * j + 1) / 2 = j := by omega
              simp [hdiv]
          · have hh0 : ¬ (h = 0) := by omega
            have hh1 : ¬ (h = 1) := by omega
            have hemb_e : emb (Sum.inr (Sum.inr e)) =
                Sum.inl (Sum.inl (Sum.inr (⟨2 * j + 1, by rw [hhe_len]; omega⟩, 3))) := by
              dsimp only [emb]; rw [dite_eq_right he0, dite_eq_left he1, ite_eq_right hh0,
                ite_eq_right hh1]
            rw [hemb_e]
            rcases hadj with hw4 | hw5
            · rw [hemb_gad j 4 hj (by decide) (by omega), dite_eq_right (by decide)]
              change G₁.Adj (Sum.inr (⟨2 * j + 1, _⟩, 2)) (Sum.inr (⟨2 * j + 1, _⟩, 3))
              exact ⟨rfl, Or.inl rfl⟩
            · rw [hemb_gad j 5 hj (by decide) (by omega), dite_eq_right (by decide)]
              change G₁.Adj (Sum.inr (⟨2 * j + 1, _⟩, 4)) (Sum.inr (⟨2 * j + 1, _⟩, 3))
              exact ⟨rfl, Or.inr rfl⟩
        · let idx := e.1 - (E.eqs.length + M3)
          have hidx : idx < M3 * r := by have := Nat.lt_of_lt_of_eq e.2 hQ'; omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          let jh := idx / r
          let t := idx % r
          have hjh : jh < M3 := (Nat.div_lt_iff_lt_mul hr0).mpr hidx
          have ht : t < r := Nat.mod_lt idx hr0
          have heq_p : E'.eqs[e.1] =
              (if decide (t = 0) then n + 2 * jh else n + 6 * m + (jh * r + (t - 1)),
               n + 6 * m + (jh * r + t)) := by
            dsimp only [E']
            refine (hget_eq (eqToBi_eqs r E) rfl _).trans ?_
            dsimp only
            refine (List.getElem_append_right (i := e.1) (by
              simp only [List.length_append, List.length_map, List.length_range]
              dsimp only [M3, m] at he1; omega)).trans ?_
            refine (hget_eq rfl (by
              simp only [List.length_append, List.length_map, List.length_range]; rfl) _).trans ?_
            exact getElem_flatMap_range_range_bi M3 r _ idx hidx
          have hjhrt_eq : jh * r + t = idx := by
            dsimp only [jh, t]; rw [mul_comm]; exact Nat.div_add_mod idx r
          rw [heq_p] at hadj
          have hemb_e : emb (Sum.inr (Sum.inr e)) =
              Sum.inl (Sum.inr (⟨jh, by rw [hsh_len]; exact hjh⟩, ⟨2 * t, by omega⟩)) := by
            dsimp only [emb]; rw [dite_eq_right he0, dite_eq_right he1]
          rw [hemb_e]
          rcases hadj with hw_fst | hw_snd
          · by_cases ht0 : t = 0
            · simp only [ht0, decide_true, ↓reduceIte] at hw_fst
              let j := jh / 3
              let h := jh % 3
              have hj : j < m := by dsimp only [M3] at hjh; omega
              rw [hemb_gad j (2 * h) hj (by dsimp only [h]; omega) (by dsimp only [j, h]; omega)]
              have hh3 : h = 0 ∨ h = 1 ∨ h = 2 := by dsimp only [h]; omega
              rcases hh3 with hh | hh | hh
              · rw [dite_eq_left (by omega : 2 * h < 3)]
                change G₂.Adj (Sum.inl _) (Sum.inr (⟨jh, _⟩, ⟨2 * t, _⟩))
                refine ⟨?_, by simp [ht0]⟩
                dsimp only [spineHubs]
                rw [List.getElem_map, List.getElem_finRange]
                have hh' : jh % 3 = 0 := hh
                simp [hh', hh, j]
              · rw [dite_eq_left (by omega : 2 * h < 3)]
                change G₂.Adj (Sum.inl _) (Sum.inr (⟨jh, _⟩, ⟨2 * t, _⟩))
                refine ⟨?_, by simp [ht0]⟩
                dsimp only [spineHubs]
                rw [List.getElem_map, List.getElem_finRange]
                have hh' : jh % 3 = 1 := hh
                simp [hh', hh, j]
              · rw [dite_eq_right (by omega : ¬ (2 * h < 3))]
                change G₂.Adj (Sum.inl _) (Sum.inr (⟨jh, _⟩, ⟨2 * t, _⟩))
                refine ⟨?_, by simp [ht0]⟩
                dsimp only [spineHubs]
                rw [List.getElem_map, List.getElem_finRange]
                have hh' : jh % 3 = 2 := hh
                simp [hh', hh, j]
            · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw_fst
              have hjhrt_prev : jh * r + (t - 1) < M3 * r := by omega
              dsimp only [emb]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              have hw_sub : w.1 - (n + 6 * m) = (t - 1) + r * jh := by
                have := mul_comm jh r; omega
              have hd_prev : (w.1 - (n + 6 * m)) / r = jh := by
                rw [hw_sub, Nat.add_mul_div_left _ _ hr0,
                  Nat.div_eq_of_lt (by omega), zero_add]
              have hm_prev : (w.1 - (n + 6 * m)) % r = t - 1 := by
                rw [hw_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              change G₂.Adj (Sum.inr (⟨(w.1 - (n + 6 * m)) / r, _⟩,
                ⟨2 * ((w.1 - (n + 6 * m)) % r) + 1, _⟩)) (Sum.inr (⟨jh, _⟩, ⟨2 * t, _⟩))
              exact ⟨Fin.ext hd_prev, Or.inl (by dsimp only; rw [hm_prev]; omega)⟩
          · dsimp only [emb]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            have hw_sub : w.1 - (n + 6 * m) = idx := by omega
            change G₂.Adj (Sum.inr (⟨(w.1 - (n + 6 * m)) / r, _⟩,
              ⟨2 * ((w.1 - (n + 6 * m)) % r) + 1, _⟩)) (Sum.inr (⟨jh, _⟩, ⟨2 * t, _⟩))
            exact ⟨Fin.ext (by dsimp only; rw [hw_sub]), Or.inr (by dsimp only; rw [hw_sub])⟩
  rintro (w₁ | u₁) (w₂ | u₂) hadj
  · simp at hadj
  · exact hcheck w₁ u₂ hadj
  · exact (hcheck w₂ u₁ hadj.symm).symm
  · simp at hadj

/-! ### 4. Modular Model-Count Identity of `eqToBi` -/

theorem eqToBi_modelCount_mod (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true) :
    (eqToBi r E).modelCount ≡ E.modelCount [MOD 2 ^ r + 1] := by
  let n := E.numVars
  let m := E.clauses.length
  let M3 := 3 * m
  have hcl_len : ∀ j : Fin m, E.clauses[j.1].length = 2 :=
    fun j ↦ (htwo E.clauses[j.1] (List.getElem_mem j.2)).choose
  let xFin (j : Fin m) : Fin n :=
    ⟨(E.clauses[j.1][0]'(by rw [hcl_len j]; decide)).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, _,
       List.getElem_mem (by rw [hcl_len j]; decide)⟩)⟩
  let yFin (j : Fin m) : Fin n :=
    ⟨(E.clauses[j.1][1]'(by rw [hcl_len j]; decide)).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, _,
       List.getElem_mem (by rw [hcl_len j]; decide)⟩)⟩
  let splitAssign : (Fin (eqToBi r E).numVars → Bool) ≃
      (Fin n → Bool) × (Fin M3 → Bool) × (Fin M3 → Bool) ×
        (Fin M3 → Fin r → Bool) × (Fin M3 → Fin r → Bool) :=
    { toFun := fun τ ↦
        (fun i ↦ τ ⟨i.1, by change i.1 < n + 6 * m + M3 * r + M3 * r; omega⟩,
         fun jh ↦ τ ⟨n + 2 * jh.1, by
           have := jh.2; dsimp only [M3] at this
           change n + 2 * jh.1 < n + 6 * m + M3 * r + M3 * r; omega⟩,
         fun jh ↦ τ ⟨n + 2 * jh.1 + 1, by
           have := jh.2; dsimp only [M3] at this
           change n + 2 * jh.1 + 1 < n + 6 * m + M3 * r + M3 * r; omega⟩,
         fun jh t ↦ τ ⟨n + 6 * m + (jh.1 * r + t.1), by
           have : jh.1 * r + t.1 < M3 * r := by
             have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt jh.2); nlinarith [t.2]
           change n + 6 * m + (jh.1 * r + t.1) < n + 6 * m + M3 * r + M3 * r; omega⟩,
         fun jh t ↦ τ ⟨n + 6 * m + M3 * r + (jh.1 * r + t.1), by
           have : jh.1 * r + t.1 < M3 * r := by
             have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt jh.2); nlinarith [t.2]
           change n + 6 * m + M3 * r + (jh.1 * r + t.1) < n + 6 * m + M3 * r + M3 * r; omega⟩)
      invFun := fun ⟨σ, h0, h1, s, w⟩ v ↦
        if hv0 : v.1 < n then σ ⟨v.1, hv0⟩
        else if hv1 : v.1 < n + 6 * m then
          let jh : Fin M3 := ⟨(v.1 - n) / 2, by dsimp only [M3]; omega⟩
          if (v.1 - n) % 2 = 0 then h0 jh else h1 jh
        else if hv2 : v.1 < n + 6 * m + M3 * r then
          let idx := v.1 - (n + 6 * m)
          have hidx : idx < M3 * r := by omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          s ⟨idx / r, (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩ ⟨idx % r, Nat.mod_lt _ hr0⟩
        else
          let idx := v.1 - (n + 6 * m + M3 * r)
          have hidx : idx < M3 * r := by
            have := v.2; change v.1 < n + 6 * m + M3 * r + M3 * r at this; omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          w ⟨idx / r, (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩ ⟨idx % r, Nat.mod_lt _ hr0⟩
      left_inv := fun τ ↦ by
        ext v; dsimp only
        split_ifs with hv0 hv1 hm2 hv2
        · rfl
        · congr 1; ext; dsimp only; omega
        · congr 1; ext; dsimp only; omega
        · congr 1; ext; dsimp only
          have hd := Nat.div_add_mod (v.1 - (n + 6 * m)) r
          have hm_c := mul_comm r ((v.1 - (n + 6 * m)) / r); omega
        · congr 1; ext; dsimp only
          have hd := Nat.div_add_mod (v.1 - (n + 6 * m + M3 * r)) r
          have hm_c := mul_comm r ((v.1 - (n + 6 * m + M3 * r)) / r); omega
      right_inv := fun ⟨σ, h0, h1, s, w⟩ ↦ by
        have hdm : ∀ (jh : Fin M3) (t : Fin r),
            (jh.1 * r + t.1) / r = jh.1 ∧ (jh.1 * r + t.1) % r = t.1 := fun jh t ↦ by
          have hr0 : 0 < r := Nat.zero_lt_of_lt t.2
          have heq : jh.1 * r + t.1 = t.1 + r * jh.1 := by ring
          exact ⟨by rw [heq, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt t.2, zero_add],
            by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]⟩
        refine Prod.ext (by ext i; dsimp only; rw [dite_eq_left i.2])
          (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · ext jh; dsimp only
          have hjh_m : 2 * jh.1 < 6 * m := by have := jh.2; dsimp only [M3] at this; omega
          rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left (by omega)]
          congr 1; ext; dsimp only; omega
        · ext jh; dsimp only
          have hjh_m : 2 * jh.1 + 1 < 6 * m := by have := jh.2; dsimp only [M3] at this; omega
          rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega)]
          congr 1; ext; dsimp only; omega
        · ext jh t; dsimp only
          have hjhrt : jh.1 * r + t.1 < M3 * r := by
            have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt jh.2); nlinarith [t.2]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          have hsub : n + 6 * m + (jh.1 * r + t.1) - (n + 6 * m) = jh.1 * r + t.1 := by omega
          congr 1 <;> ext <;> simp [hsub, (hdm jh t).1, (hdm jh t).2]
        · ext jh t; dsimp only
          have hjhrt : jh.1 * r + t.1 < M3 * r := by
            have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt jh.2); nlinarith [t.2]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          have hsub : n + 6 * m + M3 * r + (jh.1 * r + t.1) - (n + 6 * m + M3 * r) =
              jh.1 * r + t.1 := by omega
          congr 1 <;> ext <;> simp [hsub, (hdm jh t).1, (hdm jh t).2] }
  let σNat (σ : Fin n → Bool) (v : ℕ) : Bool := if h : v < n then σ ⟨v, h⟩ else false
  let hubFin (j : Fin m) (h : Fin 3) : Fin M3 :=
    ⟨3 * j.1 + h.1, by dsimp only [M3]; omega⟩
  have heval_iff : ∀ tup : (Fin n → Bool) × (Fin M3 → Bool) × (Fin M3 → Bool) ×
        (Fin M3 → Fin r → Bool) × (Fin M3 → Fin r → Bool),
      (eqToBi r E).eval (splitAssign.symm tup) = true ↔
        ((E.eqs.all fun p ↦ σNat tup.1 p.1 == σNat tup.1 p.2) = true ∧
          tup.2.2.1 = tup.2.1 ∧
          tup.2.2.2.1 = (fun jh _ ↦ tup.2.1 jh) ∧
          ∀ j : Fin m,
            biGadgetFullOK r (tup.1 (xFin j)) (tup.1 (yFin j))
              ((tup.2.1 (hubFin j 0), tup.2.1 (hubFin j 1), tup.2.1 (hubFin j 2)),
               (tup.2.2.2.2 (hubFin j 0), tup.2.2.2.2 (hubFin j 1),
                tup.2.2.2.2 (hubFin j 2)))) := by
    rintro ⟨σ, h0, h1, s, w⟩
    let τ := splitAssign.symm (σ, h0, h1, s, w)
    let τNat (v : ℕ) : Bool := if h : v < (eqToBi r E).numVars then τ ⟨v, h⟩ else false
    have hτ_var : ∀ v (hv : v < n), τNat v = σNat σ v := fun v hv ↦ by
      have hlt : v < (eqToBi r E).numVars := by
        change v < n + 6 * m + M3 * r + M3 * r; omega
      have h1 := congrFun (congrArg Prod.fst (splitAssign.apply_symm_apply (σ, h0, h1, s, w)))
        ⟨v, hv⟩
      dsimp only [τNat, σNat]
      rw [dite_eq_left hlt, dite_eq_left hv]
      exact h1
    have hτ_h0 : ∀ jh : Fin M3, τNat (n + 2 * jh.1) = h0 jh := fun jh ↦ by
      have hlt : n + 2 * jh.1 < (eqToBi r E).numVars := by
        have := jh.2; dsimp only [M3] at this
        change n + 2 * jh.1 < n + 6 * m + M3 * r + M3 * r; omega
      have h1 := congrFun
        (congrArg (Prod.fst ∘ Prod.snd) (splitAssign.apply_symm_apply (σ, h0, h1, s, w))) jh
      dsimp only [τNat]
      rw [dite_eq_left hlt]
      exact h1
    have hτ_h1 : ∀ jh : Fin M3, τNat (n + 2 * jh.1 + 1) = h1 jh := fun jh ↦ by
      have hlt : n + 2 * jh.1 + 1 < (eqToBi r E).numVars := by
        have := jh.2; dsimp only [M3] at this
        change n + 2 * jh.1 + 1 < n + 6 * m + M3 * r + M3 * r; omega
      have h1 := congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd)
        (splitAssign.apply_symm_apply (σ, h0, h1, s, w))) jh
      dsimp only [τNat]
      rw [dite_eq_left hlt]
      exact h1
    have hτ_s : ∀ (jh : Fin M3) (t : Fin r), τNat (n + 6 * m + (jh.1 * r + t.1)) = s jh t :=
      fun jh t ↦ by
        have hlt : n + 6 * m + (jh.1 * r + t.1) < (eqToBi r E).numVars := by
          have : jh.1 * r + t.1 < M3 * r := by
            have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt jh.2); nlinarith [t.2]
          change n + 6 * m + (jh.1 * r + t.1) < n + 6 * m + M3 * r + M3 * r; omega
        have h1 := congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd)
          (splitAssign.apply_symm_apply (σ, h0, h1, s, w))) jh) t
        dsimp only [τNat]
        rw [dite_eq_left hlt]
        exact h1
    have hτ_w : ∀ (jh : Fin M3) (t : Fin r),
        τNat (n + 6 * m + M3 * r + (jh.1 * r + t.1)) = w jh t := fun jh t ↦ by
      have hlt : n + 6 * m + M3 * r + (jh.1 * r + t.1) < (eqToBi r E).numVars := by
        have : jh.1 * r + t.1 < M3 * r := by
          have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt jh.2); nlinarith [t.2]
        change n + 6 * m + M3 * r + (jh.1 * r + t.1) < n + 6 * m + M3 * r + M3 * r; omega
      have h1 := congrFun (congrFun (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd)
        (splitAssign.apply_symm_apply (σ, h0, h1, s, w))) jh) t
      dsimp only [τNat]
      rw [dite_eq_left hlt]
      exact h1
    change (CNF.eval τNat (eqToBi r E).clauses &&
      (eqToBi r E).eqs.all fun p ↦ τNat p.1 == τNat p.2) = true ↔ _
    rw [eqToBi_clauses, eqToBi_eqs]; dsimp only
    simp only [CNF.eval_append, List.all_append, Bool.and_eq_true]
    have he0_iff :
        (E.eqs.all fun p ↦ τNat p.1 == τNat p.2) = true ↔
          (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true := by
      simp only [List.all_eq_true]
      refine forall₂_congr fun p hp ↦ ?_
      obtain ⟨ha, hb, _⟩ := hwf.2 p hp
      rw [hτ_var p.1 ha, hτ_var p.2 hb]
    have hhub_iff :
        (((List.range M3).map fun jh ↦ (n + 2 * jh, n + 2 * jh + 1)).all
          fun p ↦ τNat p.1 == τNat p.2) = true ↔ h1 = h0 := by
      simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
        beq_iff_eq, funext_iff]
      constructor
      · intro hall jh
        have h := hall jh.1 jh.2
        rw [hτ_h0 jh, hτ_h1 jh] at h; exact h.symm
      · intro hh jh hjh
        rw [hτ_h0 ⟨jh, hjh⟩, hτ_h1 ⟨jh, hjh⟩, hh ⟨jh, hjh⟩]
    constructor
    · rintro ⟨⟨hm_ev, hl_ev⟩, ⟨he0, hh_ev⟩, hs_ev⟩
      have hh_eq := hhub_iff.mp hh_ev
      have hs_eq : s = fun jh _ ↦ h0 jh := by
        ext jh t
        have hsp_all := List.all_eq_true.mp hs_ev
        have hind : ∀ k : ℕ, (hk : k < r) → s jh ⟨k, hk⟩ = h0 jh := by
          intro k; induction k with
          | zero =>
            intro hk
            have hp_mem : (n + 2 * jh.1, n + 6 * m + (jh.1 * r + 0)) ∈
                (List.range M3).flatMap fun jh' ↦
                  (List.range r).map fun t' ↦
                    (if decide (t' = 0) then n + 2 * jh'
                     else n + 6 * m + (jh' * r + (t' - 1)), n + 6 * m + (jh' * r + t')) :=
              List.mem_flatMap.mpr ⟨jh.1, List.mem_range.mpr jh.2,
                List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩⟩
            have hev := beq_iff_eq.mp (hsp_all _ hp_mem)
            dsimp only at hev
            rw [hτ_h0 jh, hτ_s jh ⟨0, hk⟩] at hev
            exact hev.symm
          | succ k ih =>
            intro hk
            have hp_mem : (n + 6 * m + (jh.1 * r + k), n + 6 * m + (jh.1 * r + (k + 1))) ∈
                (List.range M3).flatMap fun jh' ↦
                  (List.range r).map fun t' ↦
                    (if decide (t' = 0) then n + 2 * jh'
                     else n + 6 * m + (jh' * r + (t' - 1)), n + 6 * m + (jh' * r + t')) :=
              List.mem_flatMap.mpr ⟨jh.1, List.mem_range.mpr jh.2,
                List.mem_map.mpr ⟨k + 1, List.mem_range.mpr hk, rfl⟩⟩
            have hev := beq_iff_eq.mp (hsp_all _ hp_mem)
            dsimp only at hev
            rw [hτ_s jh ⟨k, by omega⟩, hτ_s jh ⟨k + 1, hk⟩, ih (by omega)] at hev
            exact hev.symm
        exact hind t.1 t.2
      refine ⟨he0_iff.mp he0, hh_eq, hs_eq, fun j ↦ ?_⟩
      have hm_j := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hm_ev j.1 (List.mem_range.mpr j.2)
      rw [List.getD_eq_getElem _ _ j.2,
        List.getD_eq_getElem _ _ (by rw [hcl_len j]; decide : 0 < E.clauses[j.1].length),
        List.getD_eq_getElem _ _ (by rw [hcl_len j]; decide : 1 < E.clauses[j.1].length)] at hm_j
      have hx_lt := (xFin j).2; have hy_lt := (yFin j).2
      have ha0 : τNat (n + 6 * j.1) = h0 (hubFin j 0) := by
        rw [show n + 6 * j.1 = n + 2 * (hubFin j 0).1 by dsimp only [hubFin]; omega]
        exact hτ_h0 (hubFin j 0)
      have ha1 : τNat (n + 6 * j.1 + 1) = h0 (hubFin j 0) := by
        rw [show n + 6 * j.1 + 1 = n + 2 * (hubFin j 0).1 + 1 by dsimp only [hubFin]; omega,
          hτ_h1 (hubFin j 0), hh_eq]
      have hb0 : τNat (n + 6 * j.1 + 2) = h0 (hubFin j 1) := by
        rw [show n + 6 * j.1 + 2 = n + 2 * (hubFin j 1).1 by dsimp only [hubFin]; omega]
        exact hτ_h0 (hubFin j 1)
      have hb1 : τNat (n + 6 * j.1 + 3) = h0 (hubFin j 1) := by
        rw [show n + 6 * j.1 + 3 = n + 2 * (hubFin j 1).1 + 1 by dsimp only [hubFin]; omega,
          hτ_h1 (hubFin j 1), hh_eq]
      have hd0 : τNat (n + 6 * j.1 + 4) = h0 (hubFin j 2) := by
        rw [show n + 6 * j.1 + 4 = n + 2 * (hubFin j 2).1 by dsimp only [hubFin]; omega]
        exact hτ_h0 (hubFin j 2)
      have hd1 : τNat (n + 6 * j.1 + 5) = h0 (hubFin j 2) := by
        rw [show n + 6 * j.1 + 5 = n + 2 * (hubFin j 2).1 + 1 by dsimp only [hubFin]; omega,
          hτ_h1 (hubFin j 2), hh_eq]
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval, beq_true] at hm_j
      rw [hτ_var _ hx_lt, hτ_var _ hy_lt, ha0, ha1, hb0, hb1, hd0, hd1] at hm_j
      have hleaf_ok : ∀ h : Fin 3, biLeafOK (h0 (hubFin j h)) (w (hubFin j h)) := fun h t ↦ by
        have hl1 := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hl_ev (hubFin j h).1
          (List.mem_range.mpr (hubFin j h).2)
        have hl2 := (CNF.eval_eq_true_iff _ _).mp hl1 _
          (List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩)
        rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          Literal.eval] at hl2
        dsimp only at hl2
        rw [hτ_s (hubFin j h) t, hτ_w (hubFin j h) t, hs_eq] at hl2
        simpa only [beq_true] using hl2
      refine ⟨?_, hleaf_ok 0, hleaf_ok 1, hleaf_ok 2⟩
      rw [biGadgetSpineOK_eq_and]
      have hx_ev : σNat σ (xFin j).1 = σ (xFin j) := dite_eq_left (xFin j).2
      have hy_ev : σNat σ (yFin j).1 = σ (yFin j) := dite_eq_left (yFin j).2
      rw [hx_ev] at hm_j; rw [hy_ev] at hm_j
      simp [hm_j.1, hm_j.2.1, hm_j.2.2.1, hm_j.2.2.2]
    · rintro ⟨he0', hh_eq, hs_eq, hgad⟩
      refine ⟨⟨?_, ?_⟩, ⟨he0_iff.mpr he0', hhub_iff.mpr hh_eq⟩, ?_⟩
      · refine (CNF.eval_flatMap_eq_true_iff _ _ _).mpr fun jNat hjR ↦ ?_
        let j : Fin m := ⟨jNat, List.mem_range.mp hjR⟩
        obtain ⟨hsp, _, _, _⟩ := hgad j
        rw [biGadgetSpineOK_eq_and] at hsp
        simp only [Bool.and_eq_true] at hsp
        rw [List.getD_eq_getElem _ _ j.2,
          List.getD_eq_getElem _ _ (by rw [hcl_len j]; decide : 0 < E.clauses[j.1].length),
          List.getD_eq_getElem _ _ (by rw [hcl_len j]; decide : 1 < E.clauses[j.1].length)]
        have ha0 : τNat (n + 6 * jNat) = h0 (hubFin j 0) := by
          rw [show n + 6 * jNat = n + 2 * (hubFin j 0).1 by dsimp only [j, hubFin]; omega]
          exact hτ_h0 (hubFin j 0)
        have ha1 : τNat (n + 6 * jNat + 1) = h0 (hubFin j 0) := by
          rw [show n + 6 * jNat + 1 = n + 2 * (hubFin j 0).1 + 1 by dsimp only [j, hubFin]; omega,
            hτ_h1 (hubFin j 0), hh_eq]
        have hb0 : τNat (n + 6 * jNat + 2) = h0 (hubFin j 1) := by
          rw [show n + 6 * jNat + 2 = n + 2 * (hubFin j 1).1 by dsimp only [j, hubFin]; omega]
          exact hτ_h0 (hubFin j 1)
        have hb1 : τNat (n + 6 * jNat + 3) = h0 (hubFin j 1) := by
          rw [show n + 6 * jNat + 3 = n + 2 * (hubFin j 1).1 + 1 by dsimp only [j, hubFin]; omega,
            hτ_h1 (hubFin j 1), hh_eq]
        have hd0 : τNat (n + 6 * jNat + 4) = h0 (hubFin j 2) := by
          rw [show n + 6 * jNat + 4 = n + 2 * (hubFin j 2).1 by dsimp only [j, hubFin]; omega]
          exact hτ_h0 (hubFin j 2)
        have hd1 : τNat (n + 6 * jNat + 5) = h0 (hubFin j 2) := by
          rw [show n + 6 * jNat + 5 = n + 2 * (hubFin j 2).1 + 1 by dsimp only [j, hubFin]; omega,
            hτ_h1 (hubFin j 2), hh_eq]
        have hx_ev : τNat (xFin j).1 = σ (xFin j) :=
          (hτ_var _ (xFin j).2).trans (dite_eq_left (xFin j).2)
        have hy_ev : τNat (yFin j).1 = σ (yFin j) :=
          (hτ_var _ (yFin j).2).trans (dite_eq_left (yFin j).2)
        simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Literal.eval, beq_true]
        rw [ha0, ha1, hb0, hb1, hd0, hd1]
        exact ⟨by have h1 := hsp.1.1.1; rw [← hx_ev] at h1; exact h1,
          hsp.1.1.2, hsp.1.2, by have h4 := hsp.2; rw [← hy_ev] at h4; exact h4⟩
      · refine (CNF.eval_flatMap_eq_true_iff _ _ _).mpr fun jhNat hjhR ↦ ?_
        have hjh : jhNat < M3 := List.mem_range.mp hjhR
        let j : Fin m := ⟨jhNat / 3, by dsimp only [M3] at hjh; omega⟩
        let h := jhNat % 3
        refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
        obtain ⟨tNat, htR, rfl⟩ := List.mem_map.mp hc
        let t : Fin r := ⟨tNat, List.mem_range.mp htR⟩
        have hjh_eq : (⟨jhNat, hjh⟩ : Fin M3) = hubFin j ⟨h, by omega⟩ :=
          Fin.ext (by dsimp only [hubFin, j, h]; omega)
        have hcl_ev : (h0 ⟨jhNat, hjh⟩ || w ⟨jhNat, hjh⟩ t) = true := by
          rw [hjh_eq]
          have hh3 : h = 0 ∨ h = 1 ∨ h = 2 := by dsimp only [h]; omega
          rcases hh3 with hh | hh | hh
          · rw [show (⟨h, by omega⟩ : Fin 3) = 0 from Fin.ext hh]; exact (hgad j).2.1 t
          · rw [show (⟨h, by omega⟩ : Fin 3) = 1 from Fin.ext hh]; exact (hgad j).2.2.1 t
          · rw [show (⟨h, by omega⟩ : Fin 3) = 2 from Fin.ext hh]; exact (hgad j).2.2.2 t
        rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          Literal.eval]
        dsimp only
        rw [hτ_s ⟨jhNat, hjh⟩ t, hτ_w ⟨jhNat, hjh⟩ t, hs_eq]
        simpa only [beq_true] using hcl_ev
      · simp only [List.all_flatMap, List.all_map, List.all_eq_true, List.mem_range,
          Function.comp_apply, beq_iff_eq]
        intro jhNat hjh tNat ht
        by_cases ht0 : tNat = 0
        · simp only [ht0, decide_true, ↓reduceIte]
          rw [hτ_h0 ⟨jhNat, hjh⟩, hτ_s ⟨jhNat, hjh⟩ ⟨0, by omega⟩, hs_eq]
        · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hτ_s ⟨jhNat, hjh⟩ ⟨tNat - 1, by omega⟩, hτ_s ⟨jhNat, hjh⟩ ⟨tNat, ht⟩, hs_eq]
  -- Collapse `(h1, s)` and group `(h0, w) : Fin (3 * m) → ...` into `Fin m` triples!
  let groupM3 : (Fin M3 → Bool) × (Fin M3 → Fin r → Bool) ≃
      (Fin m → (Bool × Bool × Bool) × ((Fin r → Bool) × (Fin r → Bool) × (Fin r → Bool))) :=
    { toFun := fun ⟨h0, w⟩ j ↦
        ((h0 (hubFin j 0), h0 (hubFin j 1), h0 (hubFin j 2)),
         (w (hubFin j 0), w (hubFin j 1), w (hubFin j 2)))
      invFun := fun G ↦
        (fun jh ↦
          let g := G ⟨jh.1 / 3, by have := jh.2; dsimp only [M3] at this; omega⟩
          if jh.1 % 3 = 0 then g.1.1 else if jh.1 % 3 = 1 then g.1.2.1 else g.1.2.2,
         fun jh ↦
          let g := G ⟨jh.1 / 3, by have := jh.2; dsimp only [M3] at this; omega⟩
          if jh.1 % 3 = 0 then g.2.1 else if jh.1 % 3 = 1 then g.2.2.1 else g.2.2.2)
      left_inv := fun ⟨h0, w⟩ ↦ by
        refine Prod.ext (funext fun jh ↦ ?_) (funext fun jh ↦ ?_)
        · dsimp only [hubFin]
          rcases hm : jh.1 % 3 with _ | _ | _ | k
          · simp only [↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]
            congr 1; ext; dsimp only; omega
          · simp only [zero_add, one_ne_zero, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod,
              Nat.one_mod]
            congr 1; ext; dsimp only; omega
          · simp only [zero_add, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte,
              OfNat.ofNat_ne_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
            congr 1; ext; dsimp only; omega
          · omega
        · dsimp only [hubFin]
          rcases hm : jh.1 % 3 with _ | _ | _ | k
          · simp only [↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]
            congr 1; ext; dsimp only; omega
          · simp only [zero_add, one_ne_zero, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod,
              Nat.one_mod]
            congr 1; ext; dsimp only; omega
          · simp only [zero_add, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte,
              OfNat.ofNat_ne_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
            congr 1; ext; dsimp only; omega
          · omega
      right_inv := fun G ↦ by
        ext j : 1
        rcases hG : G j with ⟨⟨ua, ub, ud⟩, ⟨wa, wb, wd⟩⟩
        have hd1 : (3 * j.1 + 1) / 3 = j.1 ∧ (3 * j.1 + 1) % 3 = 1 := ⟨by omega, by omega⟩
        have hd2 : (3 * j.1 + 2) / 3 = j.1 ∧ (3 * j.1 + 2) % 3 = 2 := ⟨by omega, by omega⟩
        dsimp only [hubFin, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp [hd1.1, hd1.2, hd2.1, hd2.2, hG] }
  let collapsedEquiv :
      {τ : Fin (eqToBi r E).numVars → Bool // (eqToBi r E).eval τ = true} ≃
      Σ σ : {σ : Fin n → Bool // (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
        ∀ j : Fin m, {g // biGadgetFullOK r (σ.1 (xFin j)) (σ.1 (yFin j)) g} :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        let tup := splitAssign τ
        have h := (heval_iff tup).mp ((congrArg (eqToBi r E).eval
          (splitAssign.symm_apply_apply τ)).trans hτ)
        ⟨⟨tup.1, h.1⟩, fun j ↦ ⟨groupM3 (tup.2.1, tup.2.2.2.2) j, h.2.2.2 j⟩⟩
      invFun := fun ⟨⟨σ, heq⟩, F⟩ ↦
        let hw := groupM3.symm (fun j ↦ (F j).1)
        let h0 := hw.1
        let w := hw.2
        let s := fun jh (_ : Fin r) ↦ h0 jh
        ⟨splitAssign.symm (σ, h0, h0, s, w),
         (heval_iff (σ, h0, h0, s, w)).mpr ⟨heq, rfl, rfl, fun j ↦ by
           change biGadgetFullOK r (σ (xFin j)) (σ (yFin j)) (groupM3 (h0, w) j)
           rw [congrFun (groupM3.apply_symm_apply (fun j' ↦ (F j').1)) j]
           exact (F j).2⟩⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have h := (heval_iff (splitAssign τ)).mp ((congrArg (eqToBi r E).eval
          (splitAssign.symm_apply_apply τ)).trans hτ)
        have hgw := groupM3.symm_apply_apply ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2)
        have h1_eq : (groupM3.symm (groupM3 ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2))).1 =
            (splitAssign τ).2.1 := congrArg Prod.fst hgw
        have h2_eq : (groupM3.symm (groupM3 ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2))).2 =
            (splitAssign τ).2.2.2.2 := congrArg Prod.snd hgw
        have htup : ((splitAssign τ).1,
            (groupM3.symm (groupM3 ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2))).1,
            (groupM3.symm (groupM3 ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2))).1,
            (fun jh (_ : Fin r) ↦
              (groupM3.symm (groupM3 ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2))).1 jh),
            (groupM3.symm (groupM3 ((splitAssign τ).2.1, (splitAssign τ).2.2.2.2))).2) =
            splitAssign τ := by
          rw [h1_eq, h2_eq]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext h.2.1.symm (Prod.ext h.2.2.1.symm rfl)))
        exact (congrArg splitAssign.symm htup).trans (splitAssign.symm_apply_apply τ)
      right_inv := fun ⟨⟨σ, heq⟩, F⟩ ↦ by
        dsimp only
        let hw := groupM3.symm (fun j' ↦ (F j').1)
        have hinv : splitAssign (splitAssign.symm (σ, hw.1, hw.1, fun jh _ ↦ hw.1 jh, hw.2)) =
            (σ, hw.1, hw.1, fun jh _ ↦ hw.1 jh, hw.2) :=
          splitAssign.apply_symm_apply (σ, hw.1, hw.1, fun jh _ ↦ hw.1 jh, hw.2)
        have h1 : (splitAssign (splitAssign.symm (σ, hw.1, hw.1, fun jh _ ↦ hw.1 jh, hw.2))).1 =
            σ := congrArg Prod.fst hinv
        refine Sigma.ext (Subtype.ext h1) ?_
        refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
        subst hj
        refine (Subtype.heq_iff_coe_eq fun g ↦ ?_).mpr ?_
        · dsimp only; rw [h1]
        · have hh0 : (splitAssign (splitAssign.symm
              (σ, hw.1, hw.1, fun jh _ ↦ hw.1 jh, hw.2))).2.1 = hw.1 :=
            congrArg (Prod.fst ∘ Prod.snd) hinv
          have hww : (splitAssign (splitAssign.symm
              (σ, hw.1, hw.1, fun jh _ ↦ hw.1 jh, hw.2))).2.2.2.2 = hw.2 :=
            congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hinv
          dsimp only
          rw [hh0, hww]
          exact congrFun (groupM3.apply_symm_apply (fun j' ↦ (F j').1)) j₁ }
  have hmc_lhs : (eqToBi r E).modelCount =
      Fintype.card {τ : Fin (eqToBi r E).numVars → Bool // (eqToBi r E).eval τ = true} :=
    (Fintype.card_subtype _).symm
  rw [hmc_lhs, Fintype.card_congr collapsedEquiv, Fintype.card_sigma]
  simp_rw [Fintype.card_pi]
  have hprod_mod : ∀ σ : {σ : Fin n → Bool //
      (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
      (∏ j : Fin m, Fintype.card {g // biGadgetFullOK r (σ.1 (xFin j)) (σ.1 (yFin j)) g}) ≡
        (if E.eval σ.1 then 1 else 0) [MOD 2 ^ r + 1] := by
    intro ⟨σ, heq⟩
    have hp1 :
        (∏ j : Fin m, Fintype.card {g // biGadgetFullOK r (σ (xFin j)) (σ (yFin j)) g}) ≡
        (∏ j : Fin m, if σ (xFin j) || σ (yFin j) then 1 else 0) [MOD 2 ^ r + 1] :=
      prod_modEq (2 ^ r + 1) Finset.univ _ _ fun j _ ↦ card_biGadgetFullOK_mod r _ _
    have hcl_eval : ∀ j : Fin m,
        E.clauses[j.1].eval (σNat σ) = (σ (xFin j) || σ (yFin j)) := fun j ↦ by
      obtain ⟨hcl2, _, hp0, hp1_t⟩ := htwo E.clauses[j.1] (List.getElem_mem j.2)
      rcases hc_eq : E.clauses[j.1] with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩ <;>
        simp [hc_eq] at hcl2
      have hx_eq : xFin j = ⟨l0.1, by
          have := (xFin j).2; simpa [xFin, hc_eq] using this⟩ := by
        ext; simp [xFin, hc_eq]
      have hy_eq : yFin j = ⟨l1.1, by
          have := (yFin j).2; simpa [yFin, hc_eq] using this⟩ := by
        ext; simp [yFin, hc_eq]
      simp only [hc_eq, List.getElem_cons_zero, List.getElem_cons_succ] at hp0 hp1_t
      have hl0_lt : l0.1 < n := by have := (xFin j).2; simpa [xFin, hc_eq] using this
      have hl1_lt : l1.1 < n := by have := (yFin j).2; simpa [yFin, hc_eq] using this
      simp [Clause.eval_cons, Clause.eval_nil, Literal.eval, σNat, hl0_lt, hl1_lt,
        hp0, hp1_t, hx_eq, hy_eq]
    have hev_eq : E.eval σ = E.clauses.eval (σNat σ) := by
      rw [EqCNF.eval_eq_and]
      have hall : (E.eqs.all fun p ↦
          (if h1 : p.1 < n then σ ⟨p.1, h1⟩ else false) ==
            (if h2 : p.2 < n then σ ⟨p.2, h2⟩ else false)) = true := heq
      rw [hall, Bool.and_true]
    rw [hev_eq]
    refine hp1.trans ?_
    by_cases hcs : E.clauses.eval (σNat σ) = true
    · rw [ite_eq_left hcs]
      have hall_j : ∀ j : Fin m, (σ (xFin j) || σ (yFin j)) = true := fun j ↦
        (hcl_eval j).symm.trans ((CNF.eval_eq_true_iff _ _).mp hcs _ (List.getElem_mem j.2))
      simp [hall_j, Nat.ModEq]
    · rw [ite_eq_right hcs]
      have hnot : ¬ ∀ c ∈ E.clauses, c.eval (σNat σ) = true := mt (CNF.eval_eq_true_iff _ _).mpr hcs
      push Not at hnot
      obtain ⟨c, hc, hcf⟩ := hnot
      obtain ⟨jNat, hj, rfl⟩ := List.getElem_of_mem hc
      let j₀ : Fin m := ⟨jNat, hj⟩
      have hj₀_f : (σ (xFin j₀) || σ (yFin j₀)) = false :=
        (hcl_eval j₀).symm.trans (Bool.eq_false_iff.mpr hcf)
      have hprod0 : (∏ j : Fin m, if σ (xFin j) || σ (yFin j) then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀_f])
      rw [hprod0]
  have hsum_mod := sum_modEq (2 ^ r + 1) Finset.univ _ _ fun σ _ ↦ hprod_mod σ
  refine hsum_mod.trans ?_
  have hrhs :
      (∑ σ : {σ : Fin n → Bool // (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
        if E.eval σ.1 then 1 else 0) =
      (Finset.univ.filter fun σ : Fin n → Bool ↦ E.eval σ = true).card := by
    rw [Finset.card_filter]
    let p : (Fin n → Bool) → Prop := fun σ ↦ (E.eqs.all fun q ↦ σNat σ q.1 == σNat σ q.2) = true
    have h1 : (∑ σ : {σ // p σ}, if E.eval σ.1 = true then 1 else 0) =
        ∑ σ ∈ Finset.univ.filter p, if E.eval σ = true then 1 else 0 :=
      (Finset.sum_subtype (p := p) (Finset.univ.filter p)
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun σ ↦ if E.eval σ = true then 1 else 0)).symm
    exact h1.trans (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      by_cases hev : E.eval σ = true
      · exact (hnot ((Bool.and_eq_true _ _).mp hev).2).elim
      · simp [hev])
  rw [hrhs]; rfl

end Papers.arxiv_2304_02524

end
