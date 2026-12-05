/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Francesco Belardo, Antonina P.
   Khramova, "A switching method for constructing cospectral gain graphs", arXiv:2304.03555,
   https://arxiv.org/abs/2304.03555, DOI: https://doi.org/10.1016/j.disc.2023.113838. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03555.GCospectralSwitching

/-!
# Explicit `π`-WQH Switching Example on 17 Vertices over `S₄`

Explicit 17-vertex `S₄`-gain graph `(Γ, ψ)` and partition `(C₀, C)` illustrating `π`-WQH
switching for the 4-dimensional permutation unitary representation `Matrix.permUnitary (Fin 4) ℂ`:

1. **Gain graph and partition (`exPiWQHGraph`, `exPiWQHC₀`, `exPiWQHC`)**:
   - Models the 17-vertex `S₄`-gain graph on `Fin 17` via the computable symmetric gain-code
     table `exPiWQHGainOpt : Fin 17 → Fin 17 → Option (Fin 4)` and involution decoder
     `exPiWQHDecode : Fin 4 → Equiv.Perm (Fin 4)` (`0 ↦ 1`, `1 ↦ (0 1)(2 3)`, `2 ↦ (0 1)`,
     `3 ↦ (2 3)`), with computable `DecidableRel exPiWQHGraph.graph.Adj`.
   - Verifies the 5-block partition `C₀ = {0}`, `C 0 0 = {1,2,3,4}`, `C 0 1 = {5,6,7,8}`,
     `C 1 0 = {9,10,11,12}`, `C 1 1 = {13,14,15,16}` (`exPiWQH_isVertexPartition`).
2. **`π`-WQH vs. `G`-WQH separation (`exPiWQH_isPiWQHPartition`, `exPiWQH_not_isGWQHPartition`)**:
   - Verifies that `(exPiWQHC₀, exPiWQHC)` is a `π`-WQH partition for
     `Matrix.permUnitary (Fin 4) ℂ`, since both `single 1 1 + single ((0 1)(2 3)) 1` and
     `single (0 1) 1 + single (2 3) 1` evaluate to the same `4 × 4` block matrix under
     `MonoidAlgebra.liftUnitary ℂ (Matrix.permUnitary (Fin 4) ℂ)`.
   - Shows that `(exPiWQHC₀, exPiWQHC)` is not a `G`-WQH partition because the group-algebra
     neighborhood gain sums at `1 ∈ C 0 0` and `5 ∈ C 0 1` have distinct coefficients at `1 : S₄`.
3. **`π`-cospectrality and non-`G`-cospectrality (`exPiWQH_arePiCospectral`,
   `exPiWQH_not_areGCospectral`, `exPiWQH_not_areSwitchingIso`)**:
   - Concludes `exPiWQHGraph.ArePiCospectral (wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC)
     (Matrix.permUnitary (Fin 4) ℂ)` via `arePiCospectral_wqhSwitch_of_isPiWQHPartition`.
   - Proves `¬ exPiWQHGraph.AreGCospectral (wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC)` (and
     hence `¬ exPiWQHGraph.AreSwitchingIso ...`) by comparing closed 3-walks: the switched graph
     contains the closed 3-walk `0 → 5 → 6 → 0` of odd permutation gain `(0 1)`, whereas every
     closed 3-walk in `exPiWQHGraph` has even permutation gain (`sign = 1`).

## Main declarations

* `Papers.arxiv_2304_03555.exPiWQHDecode`
* `Papers.arxiv_2304_03555.exPiWQHGainOpt`
* `Papers.arxiv_2304_03555.exPiWQHGraph`
* `Papers.arxiv_2304_03555.instDecidableRelExPiWQHGraphAdj`
* `Papers.arxiv_2304_03555.exPiWQHC₀`
* `Papers.arxiv_2304_03555.exPiWQHC`
* `Papers.arxiv_2304_03555.exPiWQH_isVertexPartition`
* `Papers.arxiv_2304_03555.exPiWQH_isPiWQHPartition`
* `Papers.arxiv_2304_03555.exPiWQH_not_isGWQHPartition`
* `Papers.arxiv_2304_03555.exPiWQH_arePiCospectral`
* `Papers.arxiv_2304_03555.exPiWQH_not_areGCospectral`
* `Papers.arxiv_2304_03555.exPiWQH_not_areSwitchingIso`
* `Papers.arxiv_2304_03555.exPiWQH_isNontrivialPiWQHPartition`

## Source correspondence

* `main.tex` (lines 336–363):
  `exPiWQHGraph`, `exPiWQHC₀`, `exPiWQHC`, `exPiWQH_isVertexPartition`,
  `exPiWQH_isPiWQHPartition`, `exPiWQH_not_isGWQHPartition`.
* `main.tex` (lines 437–739):
  `exPiWQH_arePiCospectral`, `exPiWQH_not_areGCospectral`, `exPiWQH_not_areSwitchingIso`.
* Literature note: the brief bibliographic comparison remark in
  `main.tex` line 738 references `[CDS2022]`'s external `π`-GM
  partition definition, which is not stated in `arxiv-2304.03555`; non-`G`-cospectrality and
  non-switching-isomorphism are proved here.

## Formalization Notes

* `main.tex` line 362 swaps the `(a)` and `(b)` labels of
  Condition 4 in prose: `Ψ₁(v₁) = 4 × 1_{S₄}, Ψ₂(v₁) = 4 × 0` satisfies part `(b)` and
  `Ψ₃(v₁) = Ψ₄(v₁) = 1_{S₄}` satisfies part `(a)`.
* `main.tex` lines 337–362 index the 17 vertices 1-based as
  `v₁..v₁₇`; here they are indexed 0-based on `Fin 17` (`0 = v₁`, `1..4 = v₂..v₅`,
  `5..8 = v₆..v₉`, `9..12 = v₁₀..v₁₃`, `13..16 = v₁₄..v₁₇`).
-/

@[expose] public section

namespace Papers.arxiv_2304_03555

open SimpleGraph SimpleGraph.GainGraph
open scoped Matrix GroupStarAlgebra

/-! ### 1. 17-Vertex `S₄`-Gain Graph and 5-Block Partition -/

/-- Decoder sending gain codes `0..3 : Fin 4` to the involutions `1`, `(0 1)(2 3)`, `(0 1)`,
and `(2 3)` in `Equiv.Perm (Fin 4)`. -/
def exPiWQHDecode : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 2 3

private lemma exPiWQHDecode_inv (c : Fin 4) : (exPiWQHDecode c)⁻¹ = exPiWQHDecode c := by
  fin_cases c
  · simp [exPiWQHDecode]
  · ext x; fin_cases x <;> rfl
  · simp [exPiWQHDecode, Equiv.swap_inv]
  · simp [exPiWQHDecode, Equiv.swap_inv]

/-- Computable symmetric optional gain-code table on `Fin 17` for the 17-vertex `S₄`-gain graph,
using codes `0 ↦ 1`, `1 ↦ (0 1)(2 3)`, `2 ↦ (0 1)`, `3 ↦ (2 3)`. -/
def exPiWQHGainOpt (u v : Fin 17) : Option (Fin 4) :=
  let upper (a b : Fin 17) : Option (Fin 4) :=
    match a.val, b.val with
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 11 | 0, 13 => some 0
    | 1, 2 | 3, 4 | 9, 10 | 11, 12 => some 1
    | 2, 3 | 1, 4 | 10, 11 | 9, 12 => some 0
    | 5, 6 | 7, 8 | 13, 14 | 15, 16 => some 2
    | 6, 7 | 5, 8 | 14, 15 | 13, 16 => some 3
    | _, _ => none
  if u < v then upper u v else if v < u then upper v u else none

/-- Self-pairs have `none` gain code in `exPiWQHGainOpt`. -/
@[simp]
theorem exPiWQHGainOpt_self (u : Fin 17) : exPiWQHGainOpt u u = none := by
  dsimp only [exPiWQHGainOpt]
  simp

/-- Symmetry of `exPiWQHGainOpt` in its endpoints. -/
theorem exPiWQHGainOpt_symm (u v : Fin 17) : exPiWQHGainOpt v u = exPiWQHGainOpt u v := by
  dsimp only [exPiWQHGainOpt]
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, lt_asymm h]
  · rfl
  · simp [h, lt_asymm h]

/-- The 17-vertex `S₄`-gain graph on `Fin 17` constructed from `exPiWQHGainOpt` and
`exPiWQHDecode`. -/
def exPiWQHGraph : GainGraph (Fin 17) (Equiv.Perm (Fin 4)) where
  graph :=
    { Adj := fun u v ↦ (exPiWQHGainOpt u v).isSome = true
      symm := ⟨fun u v huv ↦ by rw [exPiWQHGainOpt_symm]; exact huv⟩
      loopless := ⟨fun u hu ↦ by rw [exPiWQHGainOpt_self] at hu; exact Bool.noConfusion hu⟩ }
  gain d := exPiWQHDecode ((exPiWQHGainOpt d.fst d.snd).get d.adj)
  gain_symm d := by
    have hopt : exPiWQHGainOpt d.symm.fst d.symm.snd = exPiWQHGainOpt d.fst d.snd :=
      exPiWQHGainOpt_symm d.fst d.snd
    have hget : (exPiWQHGainOpt d.symm.fst d.symm.snd).get d.symm.adj =
        (exPiWQHGainOpt d.fst d.snd).get d.adj := by
      apply Option.some.inj
      rw [Option.some_get, Option.some_get, hopt]
    rw [hget, exPiWQHDecode_inv]

/-- Adjacency characterization for `exPiWQHGraph.graph`. -/
theorem exPiWQHGraph_adj (u v : Fin 17) :
    exPiWQHGraph.graph.Adj u v ↔ (exPiWQHGainOpt u v).isSome = true :=
  Iff.rfl

/-- Computable decidability of adjacency for `exPiWQHGraph.graph`. -/
scoped instance instDecidableRelExPiWQHGraphAdj : DecidableRel exPiWQHGraph.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((exPiWQHGainOpt u v).isSome = true))

/-- Dart-gain formula for `exPiWQHGraph`. -/
theorem exPiWQHGraph_gain (d : exPiWQHGraph.graph.Dart) :
    exPiWQHGraph.gain d =
      exPiWQHDecode ((exPiWQHGainOpt d.fst d.snd).get ((exPiWQHGraph_adj d.fst d.snd).mp d.adj)) :=
  rfl

/-- Singleton core block `C₀ = {0}` of the 17-vertex partition. -/
def exPiWQHC₀ : Finset (Fin 17) := {0}

/-- Four paired 4-vertex blocks `(C₁, C₂)` and `(C₃, C₄)` indexed by `Fin 2 × Fin 2` on `Fin 17`:
`(0, 0) ↦ {1, 2, 3, 4}`, `(0, 1) ↦ {5, 6, 7, 8}`, `(1, 0) ↦ {9, 10, 11, 12}`, and
`(1, 1) ↦ {13, 14, 15, 16}`. -/
def exPiWQHC : Fin 2 → Fin 2 → Finset (Fin 17)
  | 0, 0 => {1, 2, 3, 4}
  | 0, 1 => {5, 6, 7, 8}
  | 1, 0 => {9, 10, 11, 12}
  | 1, 1 => {13, 14, 15, 16}

/-- `(exPiWQHC₀, exPiWQHC)` is a partition of `Fin 17`. -/
theorem exPiWQH_isVertexPartition : IsVertexPartition exPiWQHC₀ exPiWQHC := by
  rw [isVertexPartition_def]
  refine ⟨?_, ?_⟩
  · rintro x - y - hxy
    dsimp only [Function.onFun]
    rcases x with ⟨⟩ | ⟨i, a⟩ <;> rcases y with ⟨⟩ | ⟨j, b⟩
    · exact absurd rfl hxy
    · rw [wqhBlockPart_inl, wqhBlockPart_inr]
      fin_cases j <;> fin_cases b <;> decide
    · rw [wqhBlockPart_inr, wqhBlockPart_inl]
      fin_cases i <;> fin_cases a <;> decide
    · rw [wqhBlockPart_inr, wqhBlockPart_inr]
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        first | exact absurd rfl hxy | decide
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sum.exists, Prod.exists,
      wqhBlockPart_inr]
    fin_cases v <;> decide

/-! ### 2. `π`-WQH Verification and Non-`G`-WQH Separation -/

private noncomputable def evalCodeOpt : Option (Fin 4) → MonoidAlgebra ℂ (Equiv.Perm (Fin 4))
  | none => 0
  | some c => MonoidAlgebra.single (exPiWQHDecode c) (1 : ℂ)

private lemma adjMatrix_eq_evalCodeOpt (u v : Fin 17) :
    exPiWQHGraph.adjMatrix ℂ u v = evalCodeOpt (exPiWQHGainOpt u v) := by
  cases h : exPiWQHGainOpt u v with
  | none =>
    have hnadj : ¬ exPiWQHGraph.graph.Adj u v := by rw [exPiWQHGraph_adj, h]; decide
    rw [adjMatrix_apply_of_not_adj ℂ exPiWQHGraph hnadj]; rfl
  | some c =>
    have hadj : exPiWQHGraph.graph.Adj u v := by rw [exPiWQHGraph_adj, h]; rfl
    rw [adjMatrix_apply_of_adj ℂ exPiWQHGraph hadj, exPiWQHGraph_gain]
    simp [h, evalCodeOpt]

private lemma list_sum_evalCodeOpt (v : Fin 17) (l : List (Fin 17)) :
    (l.map fun w ↦ evalCodeOpt (exPiWQHGainOpt v w)).sum =
      ((l.filterMap (exPiWQHGainOpt v)).map
        fun c ↦ MonoidAlgebra.single (exPiWQHDecode c) (1 : ℂ)).sum := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.filterMap_cons]
    cases h : exPiWQHGainOpt v w
    · rw [List.sum_cons, ih]; simp [evalCodeOpt]
    · rw [List.sum_cons, List.map_cons, List.sum_cons, ih]; simp [evalCodeOpt]

private def exPiWQHList : Fin 2 → Fin 2 → List (Fin 17)
  | 0, 0 => [1, 2, 3, 4]
  | 0, 1 => [5, 6, 7, 8]
  | 1, 0 => [9, 10, 11, 12]
  | 1, 1 => [13, 14, 15, 16]

private lemma exPiWQHC_eq_toFinset (i a : Fin 2) :
    exPiWQHC i a = (exPiWQHList i a).toFinset := by
  fin_cases i <;> fin_cases a <;> decide

private lemma exPiWQHList_nodup (i a : Fin 2) : (exPiWQHList i a).Nodup := by
  fin_cases i <;> fin_cases a <;> decide

private lemma ngs_eq_zero_of_filterMap {j b : Fin 2} (v : Fin 17)
    (hfm : (exPiWQHList j b).filterMap (exPiWQHGainOpt v) = []) :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC j b) v = 0 := by
  rw [neighborhoodGainSum_def, exPiWQHC_eq_toFinset j b,
    List.sum_toFinset _ (exPiWQHList_nodup j b)]
  simp only [adjMatrix_eq_evalCodeOpt]
  rw [list_sum_evalCodeOpt, hfm]
  simp

private lemma ngs_eq_pair_of_filterMap {j b : Fin 2} (v : Fin 17) {c₀ c₁ : Fin 4}
    (hfm : (exPiWQHList j b).filterMap (exPiWQHGainOpt v) = [c₀, c₁] ∨
      (exPiWQHList j b).filterMap (exPiWQHGainOpt v) = [c₁, c₀]) :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC j b) v =
      MonoidAlgebra.single (exPiWQHDecode c₀) (1 : ℂ) +
        MonoidAlgebra.single (exPiWQHDecode c₁) (1 : ℂ) := by
  rw [neighborhoodGainSum_def, exPiWQHC_eq_toFinset j b,
    List.sum_toFinset _ (exPiWQHList_nodup j b)]
  simp only [adjMatrix_eq_evalCodeOpt]
  rw [list_sum_evalCodeOpt]
  rcases hfm with h | h <;> rw [h]
  · simp
  · simp [add_comm]

private lemma ngs_zero_00 :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC 0 0) 0 =
      (exPiWQHC 0 0).card • optionSingle ℂ (some (1 : Equiv.Perm (Fin 4))) := by
  have hcard : (exPiWQHC 0 0).card = 4 := by decide
  rw [hcard, optionSingle_some, neighborhoodGainSum_def, exPiWQHC_eq_toFinset 0 0,
    List.sum_toFinset _ (exPiWQHList_nodup 0 0)]
  simp only [adjMatrix_eq_evalCodeOpt]
  rw [list_sum_evalCodeOpt]
  have hfm : (exPiWQHList 0 0).filterMap (exPiWQHGainOpt 0) = [0, 0, 0, 0] := rfl
  rw [hfm]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, exPiWQHDecode]
  module

private lemma ngs_zero_01 :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC 0 1) 0 =
      (exPiWQHC 0 1).card • optionSingle ℂ (none : Option (Equiv.Perm (Fin 4))) := by
  rw [ngs_eq_zero_of_filterMap 0 (by rfl), optionSingle_none, smul_zero]

private lemma ngs_zero_10 :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC 1 0) 0 =
      MonoidAlgebra.single (1 : Equiv.Perm (Fin 4)) (1 : ℂ) := by
  rw [neighborhoodGainSum_def, exPiWQHC_eq_toFinset 1 0,
    List.sum_toFinset _ (exPiWQHList_nodup 1 0)]
  simp only [adjMatrix_eq_evalCodeOpt]
  rw [list_sum_evalCodeOpt]
  have hfm : (exPiWQHList 1 0).filterMap (exPiWQHGainOpt 0) = [0] := rfl
  rw [hfm]
  simp [exPiWQHDecode]

private lemma ngs_zero_11 :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC 1 1) 0 =
      MonoidAlgebra.single (1 : Equiv.Perm (Fin 4)) (1 : ℂ) := by
  rw [neighborhoodGainSum_def, exPiWQHC_eq_toFinset 1 1,
    List.sum_toFinset _ (exPiWQHList_nodup 1 1)]
  simp only [adjMatrix_eq_evalCodeOpt]
  rw [list_sum_evalCodeOpt]
  have hfm : (exPiWQHList 1 1).filterMap (exPiWQHGainOpt 0) = [0] := rfl
  rw [hfm]
  simp [exPiWQHDecode]

private lemma ngs_block_eq {i j a b : Fin 2} {v : Fin 17} (hv : v ∈ exPiWQHC i a) :
    neighborhoodGainSum exPiWQHGraph (exPiWQHC j b) v =
      if i = j ∧ a = b then
        if b = 0 then
          MonoidAlgebra.single (exPiWQHDecode 0) (1 : ℂ) +
            MonoidAlgebra.single (exPiWQHDecode 1) (1 : ℂ)
        else
          MonoidAlgebra.single (exPiWQHDecode 2) (1 : ℂ) +
            MonoidAlgebra.single (exPiWQHDecode 3) (1 : ℂ)
      else 0 := by
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b
  · have hfm : ∀ w ∈ exPiWQHC 0 0,
        (exPiWQHList 0 0).filterMap (exPiWQHGainOpt w) = [0, 1] ∨
          (exPiWQHList 0 0).filterMap (exPiWQHGainOpt w) = [1, 0] := by decide
    simpa using ngs_eq_pair_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 0,
        (exPiWQHList 0 1).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 0,
        (exPiWQHList 1 0).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 0,
        (exPiWQHList 1 1).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 1,
        (exPiWQHList 0 0).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 1,
        (exPiWQHList 0 1).filterMap (exPiWQHGainOpt w) = [2, 3] ∨
          (exPiWQHList 0 1).filterMap (exPiWQHGainOpt w) = [3, 2] := by decide
    simpa using ngs_eq_pair_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 1,
        (exPiWQHList 1 0).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 0 1,
        (exPiWQHList 1 1).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 0,
        (exPiWQHList 0 0).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 0,
        (exPiWQHList 0 1).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 0,
        (exPiWQHList 1 0).filterMap (exPiWQHGainOpt w) = [0, 1] ∨
          (exPiWQHList 1 0).filterMap (exPiWQHGainOpt w) = [1, 0] := by decide
    simpa using ngs_eq_pair_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 0,
        (exPiWQHList 1 1).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 1,
        (exPiWQHList 0 0).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 1,
        (exPiWQHList 0 1).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 1,
        (exPiWQHList 1 0).filterMap (exPiWQHGainOpt w) = [] := by decide
    simpa using ngs_eq_zero_of_filterMap v (hfm v hv)
  · have hfm : ∀ w ∈ exPiWQHC 1 1,
        (exPiWQHList 1 1).filterMap (exPiWQHGainOpt w) = [2, 3] ∨
          (exPiWQHList 1 1).filterMap (exPiWQHGainOpt w) = [3, 2] := by decide
    simpa using ngs_eq_pair_of_filterMap v (hfm v hv)

private def exPiWQHBlockMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b ↦ if a.val / 2 = b.val / 2 then 1 else 0

private lemma permMatrix_apply_eq (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) :
    σ.permMatrix ℂ a b = if σ a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma ite_add_ite_cast_eq {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : (if p then (1 : ℕ) else 0) + (if q then 1 else 0) = if r then 1 else 0) :
    (if p then (1 : ℂ) else 0) + (if q then (1 : ℂ) else 0) = if r then (1 : ℂ) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

private lemma liftUnitary_perm_pair01 :
    MonoidAlgebra.liftUnitary ℂ (Matrix.permUnitary (Fin 4) ℂ)
        (MonoidAlgebra.single (exPiWQHDecode 0) (1 : ℂ) +
          MonoidAlgebra.single (exPiWQHDecode 1) (1 : ℂ)) = exPiWQHBlockMat := by
  rw [map_add, MonoidAlgebra.liftUnitary_apply_single, MonoidAlgebra.liftUnitary_apply_single,
    one_smul, one_smul, Matrix.coe_permUnitary_of_inv_eq (exPiWQHDecode_inv 0),
    Matrix.coe_permUnitary_of_inv_eq (exPiWQHDecode_inv 1)]
  ext a b
  simp only [Matrix.add_apply, permMatrix_apply_eq, exPiWQHBlockMat, Matrix.of_apply]
  refine ite_add_ite_cast_eq ?_
  revert a b; decide

private lemma liftUnitary_perm_pair23 :
    MonoidAlgebra.liftUnitary ℂ (Matrix.permUnitary (Fin 4) ℂ)
        (MonoidAlgebra.single (exPiWQHDecode 2) (1 : ℂ) +
          MonoidAlgebra.single (exPiWQHDecode 3) (1 : ℂ)) = exPiWQHBlockMat := by
  rw [map_add, MonoidAlgebra.liftUnitary_apply_single, MonoidAlgebra.liftUnitary_apply_single,
    one_smul, one_smul, Matrix.coe_permUnitary_of_inv_eq (exPiWQHDecode_inv 2),
    Matrix.coe_permUnitary_of_inv_eq (exPiWQHDecode_inv 3)]
  ext a b
  simp only [Matrix.add_apply, permMatrix_apply_eq, exPiWQHBlockMat, Matrix.of_apply]
  refine ite_add_ite_cast_eq ?_
  revert a b; decide

private lemma liftUnitary_ngs_block {i j a b : Fin 2} {v : Fin 17} (hv : v ∈ exPiWQHC i a) :
    MonoidAlgebra.liftUnitary ℂ (Matrix.permUnitary (Fin 4) ℂ)
        (neighborhoodGainSum exPiWQHGraph (exPiWQHC j b) v) =
      if i = j ∧ a = b then exPiWQHBlockMat else 0 := by
  rw [ngs_block_eq hv]
  split_ifs with h1 h2
  · exact liftUnitary_perm_pair01
  · exact liftUnitary_perm_pair23
  · exact map_zero _

/-- `(exPiWQHC₀, exPiWQHC)` is a `π`-WQH partition of `exPiWQHGraph` with respect to
`Matrix.permUnitary (Fin 4) ℂ`. -/
theorem exPiWQH_isPiWQHPartition :
    IsPiWQHPartition exPiWQHGraph (Matrix.permUnitary (Fin 4) ℂ) 2 exPiWQHC₀ exPiWQHC := by
  rw [isPiWQHPartition_def]
  refine ⟨exPiWQH_isVertexPartition, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j a b _ _ hv hv'
    rw [liftUnitary_ngs_block hv, liftUnitary_ngs_block hv']
  · intro i j _ _ hv hv'
    constructor
    · rw [liftUnitary_ngs_block hv, liftUnitary_ngs_block hv']
      simp
    · rw [liftUnitary_ngs_block hv, liftUnitary_ngs_block hv']
      simp
  · intro v hv i
    have hv0 : v = 0 := by simpa [exPiWQHC₀] using hv
    subst hv0
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inr ⟨some 1, none, by simp, ngs_zero_00, ngs_zero_01⟩
    · exact Or.inl (by rw [ngs_zero_10, ngs_zero_11])

/-- `(exPiWQHC₀, exPiWQHC)` is not a `G`-WQH partition of `exPiWQHGraph`. -/
theorem exPiWQH_not_isGWQHPartition :
    ¬ IsGWQHPartition exPiWQHGraph 2 exPiWQHC₀ exPiWQHC := by
  intro h
  have hsw := (h.swap_block_eq 0 0 (by decide : (1 : Fin 17) ∈ exPiWQHC 0 0)
    (by decide : (5 : Fin 17) ∈ exPiWQHC 0 1)).1
  rw [ngs_block_eq (by decide : (1 : Fin 17) ∈ exPiWQHC 0 0),
    ngs_block_eq (by decide : (5 : Fin 17) ∈ exPiWQHC 0 1)] at hsw
  simp only [↓reduceIte, and_self, show (1 : Fin 2) ≠ 0 from by decide] at hsw
  have hc := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 4)) ↦
    x.coeff (1 : Equiv.Perm (Fin 4))) hsw
  have h0 : exPiWQHDecode 0 = (1 : Equiv.Perm (Fin 4)) := rfl
  have h1 : exPiWQHDecode 1 ≠ (1 : Equiv.Perm (Fin 4)) := fun heq ↦
    absurd (Equiv.Perm.ext_iff.mp heq 0) (by decide)
  have h2 : exPiWQHDecode 2 ≠ (1 : Equiv.Perm (Fin 4)) := fun heq ↦
    absurd (Equiv.Perm.ext_iff.mp heq 0) (by decide)
  have h3 : exPiWQHDecode 3 ≠ (1 : Equiv.Perm (Fin 4)) := fun heq ↦
    absurd (Equiv.Perm.ext_iff.mp heq 2) (by decide)
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, h0, h1, h2, h3] at hc

/-! ### 3. `π`-Cospectrality and Non-`G`-Cospectrality / Non-Switching-Isomorphism -/

/-- `exPiWQHGraph` and its WQH switch `wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC` are
`π`-cospectral with respect to `Matrix.permUnitary (Fin 4) ℂ`. -/
theorem exPiWQH_arePiCospectral :
    exPiWQHGraph.ArePiCospectral
      (wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC) (Matrix.permUnitary (Fin 4) ℂ) :=
  arePiCospectral_wqhSwitch_of_isPiWQHPartition exPiWQHGraph
    (Matrix.permUnitary (Fin 4) ℂ) exPiWQH_isPiWQHPartition

private def isC24 (v : Fin 17) : Bool := (5 ≤ v.val && v.val ≤ 8) || 13 ≤ v.val

private lemma isC24_and_parity_of_gainOpt_two_or_three {x y : Fin 17}
    (hopt : exPiWQHGainOpt x y = some 2 ∨ exPiWQHGainOpt x y = some 3) :
    isC24 x = true ∧ isC24 y = true ∧ x.val % 2 ≠ y.val % 2 := by
  have hcheck : ∀ z : Fin 17,
      (exPiWQHGainOpt x z = some 2 ∨ exPiWQHGainOpt x z = some 3) →
        isC24 x = true ∧ isC24 z = true ∧ x.val % 2 ≠ z.val % 2 := by
    fin_cases x <;> decide
  exact hcheck y hopt

private lemma eq_thirteen_of_isC24_of_adj_zero {v : Fin 17}
    (hv : isC24 v = true) (h0v : exPiWQHGraph.graph.Adj 0 v) : v = 13 := by
  revert v hv h0v
  decide

private lemma parity_ne_of_isC24_of_adj {v w : Fin 17}
    (hv : isC24 v = true) (hvw : exPiWQHGraph.graph.Adj v w) (hw0 : w ≠ 0) :
    v.val % 2 ≠ w.val % 2 := by
  revert w hv hvw hw0
  fin_cases v <;> decide

private lemma not_closed_triangle_of_gainOpt_two_or_three {x y z : Fin 17}
    (hyz : exPiWQHGraph.graph.Adj y z) (hzx : exPiWQHGraph.graph.Adj z x)
    (hopt : exPiWQHGainOpt x y = some 2 ∨ exPiWQHGainOpt x y = some 3) : False := by
  have h1 := isC24_and_parity_of_gainOpt_two_or_three hopt
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hx13 := eq_thirteen_of_isC24_of_adj_zero h1.1 hzx
    have hy13 := eq_thirteen_of_isC24_of_adj_zero h1.2.1 hyz.symm
    subst hx13; subst hy13
    exact h1.2.2 rfl
  have hxz : x.val % 2 ≠ z.val % 2 := parity_ne_of_isC24_of_adj h1.1 hzx.symm hz0
  have hyz' : y.val % 2 ≠ z.val % 2 := parity_ne_of_isC24_of_adj h1.2.1 hyz hz0
  have hx2 : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hy2 : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hz2 : z.val % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private lemma gain_sign_eq_one_of_triangle {x y z : Fin 17}
    (hxy : exPiWQHGraph.graph.Adj x y) (hyz : exPiWQHGraph.graph.Adj y z)
    (hzx : exPiWQHGraph.graph.Adj z x) :
    Equiv.Perm.sign (exPiWQHGraph.gain ⟨(x, y), hxy⟩) = 1 := by
  have hsome : (exPiWQHGainOpt x y).isSome = true := (exPiWQHGraph_adj x y).mp hxy
  obtain ⟨c, hopt⟩ := Option.isSome_iff_exists.mp hsome
  have hget : (exPiWQHGainOpt x y).get hsome = c := by
    apply Option.some.inj
    rw [Option.some_get, hopt]
  rw [exPiWQHGraph_gain, hget]
  by_cases hc0 : c = 0
  · subst hc0; simp [exPiWQHDecode]
  · by_cases hc1 : c = 1
    · subst hc1
      have h1 : exPiWQHDecode 1 = Equiv.swap 0 1 * Equiv.swap 2 3 := rfl
      rw [h1, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    · by_cases hc2 : c = 2
      · subst hc2
        exact False.elim (not_closed_triangle_of_gainOpt_two_or_three hyz hzx (Or.inl hopt))
      · have hc3 : c = 3 := by omega
        subst hc3
        exact False.elim (not_closed_triangle_of_gainOpt_two_or_three hyz hzx (Or.inr hopt))

private lemma exPiWQHGraph_walkGain_sign_eq_one {u : Fin 17}
    (p : exPiWQHGraph.graph.Walk u u) (hp : p.length = 3) :
    Equiv.Perm.sign (exPiWQHGraph.walkGain p) = 1 := by
  rcases p with _ | @⟨_, a, _, h₁, p₁⟩
  · simp at hp
  rcases p₁ with _ | @⟨_, b, _, h₂, p₂⟩
  · simp at hp
  rcases p₂ with _ | @⟨_, c, _, h₃, p₃⟩
  · simp at hp
  rcases p₃ with _ | ⟨_, p₄⟩
  · rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, mul_one, map_mul, map_mul,
      gain_sign_eq_one_of_triangle h₁ h₂ h₃, gain_sign_eq_one_of_triangle h₂ h₃ h₁,
      gain_sign_eq_one_of_triangle h₃ h₁ h₂, one_mul, one_mul]
  · simp only [Walk.length_cons] at hp; omega

private lemma adj_and_gain_of_adjMatrix_eq_single {V G : Type*} [Group G]
    (Γ' : GainGraph V G) [DecidableRel Γ'.graph.Adj] {u v : V} {g : G}
    (h : Γ'.adjMatrix ℂ u v = MonoidAlgebra.single g (1 : ℂ)) :
    ∃ hadj : Γ'.graph.Adj u v, Γ'.gain ⟨(u, v), hadj⟩ = g := by
  by_cases hadj : Γ'.graph.Adj u v
  · rw [adjMatrix_apply_of_adj ℂ Γ' hadj] at h
    exact ⟨hadj, MonoidAlgebra.single_left_injective one_ne_zero h⟩
  · rw [adjMatrix_apply_of_not_adj ℂ Γ' hadj] at h
    exact absurd h.symm (MonoidAlgebra.single_ne_zero.mpr one_ne_zero)

/-- `exPiWQHGraph` and `wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC` are not `G`-cospectral. -/
theorem exPiWQH_not_areGCospectral :
    ¬ exPiWQHGraph.AreGCospectral (wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC) := by
  classical
  let Γα := wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC
  let σ : Equiv.Perm (Fin 4) := exPiWQHDecode 2
  intro hgc
  have h3 := ((areGCospectral_iff_walkGain exPiWQHGraph Γα).mp hgc).2 3 (by decide)
  let ev : (ConjClasses (Equiv.Perm (Fin 4)) →₀ ℕ) →+ ℕ :=
    ⟨⟨fun f ↦ f (ConjClasses.mk σ), rfl⟩, fun _ _ ↦ rfl⟩
  have hcoeff := congrArg ev h3
  have hpart := exPiWQH_isVertexPartition
  have hcard0 : (exPiWQHC 0 0).card = (exPiWQHC 0 1).card := by decide
  have h05_mat : Γα.adjMatrix ℂ 0 5 = MonoidAlgebra.single (1 : Equiv.Perm (Fin 4)) (1 : ℂ) := by
    have hsw := wqhSwitch_adjMatrix_of_mem_C₀_const ℂ exPiWQHGraph hpart hcard0
      (by decide : (0 : Fin 17) ∈ exPiWQHC₀) (by decide : (5 : Fin 17) ∈ exPiWQHC 0 1)
      ngs_zero_00 ngs_zero_01
    simpa [Γα] using hsw
  have h06_mat : Γα.adjMatrix ℂ 0 6 = MonoidAlgebra.single (1 : Equiv.Perm (Fin 4)) (1 : ℂ) := by
    have hsw := wqhSwitch_adjMatrix_of_mem_C₀_const ℂ exPiWQHGraph hpart hcard0
      (by decide : (0 : Fin 17) ∈ exPiWQHC₀) (by decide : (6 : Fin 17) ∈ exPiWQHC 0 1)
      ngs_zero_00 ngs_zero_01
    simpa [Γα] using hsw
  have h56_mat : Γα.adjMatrix ℂ 5 6 = MonoidAlgebra.single σ (1 : ℂ) := by
    have hsw := wqhSwitch_adjMatrix_of_not_mem_C₀ ℂ exPiWQHGraph (k := 2) (C := exPiWQHC)
      (by decide : (5 : Fin 17) ∉ exPiWQHC₀) (by decide : (6 : Fin 17) ∉ exPiWQHC₀)
    have h56_orig : exPiWQHGraph.adjMatrix ℂ 5 6 = MonoidAlgebra.single σ (1 : ℂ) := by
      have hopt : exPiWQHGainOpt 5 6 = some 2 := rfl
      rw [adjMatrix_eq_evalCodeOpt, hopt]
      rfl
    exact hsw.trans h56_orig
  obtain ⟨h05, hg05⟩ := adj_and_gain_of_adjMatrix_eq_single Γα h05_mat
  obtain ⟨h06, hg06⟩ := adj_and_gain_of_adjMatrix_eq_single Γα h06_mat
  obtain ⟨h56, hg56⟩ := adj_and_gain_of_adjMatrix_eq_single Γα h56_mat
  have h60 : Γα.graph.Adj 6 0 := h06.symm
  have hg60 : Γα.gain ⟨(6, 0), h60⟩ = 1 := by
    have hsymm : (⟨(6, 0), h60⟩ : Γα.graph.Dart) = (⟨(0, 6), h06⟩ : Γα.graph.Dart).symm := rfl
    rw [hsymm, gain_symm_apply, hg06, inv_one]
  let w : Γα.graph.Walk 0 0 := Walk.cons h05 (Walk.cons h56 (Walk.cons h60 Walk.nil))
  have hw_mem : w ∈ Γα.graph.finsetWalkLength 3 0 0 := mem_finsetWalkLength_iff.mpr rfl
  have hw_gain : Γα.walkGain w = σ := by
    rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, mul_one,
      hg05, hg56, hg60, one_mul, mul_one]
  have hpos : 0 < ev (∑ u : Fin 17, ∑ p ∈ Γα.graph.finsetWalkLength 3 u u,
      Finsupp.single (ConjClasses.mk (Γα.walkGain p)) (1 : ℕ)) := by
    simp only [map_sum]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ 0, ?_⟩
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, hw_mem, ?_⟩
    change 0 < (Finsupp.single (ConjClasses.mk (Γα.walkGain w)) (1 : ℕ)) (ConjClasses.mk σ)
    simp [hw_gain]
  have hzero : ev (∑ u : Fin 17, ∑ p ∈ exPiWQHGraph.graph.finsetWalkLength 3 u u,
      Finsupp.single (ConjClasses.mk (exPiWQHGraph.walkGain p)) (1 : ℕ)) = 0 := by
    simp only [map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    have hp3 : p.length = 3 := mem_finsetWalkLength_iff.mp hp
    have hs1 : Equiv.Perm.sign (exPiWQHGraph.walkGain p) = 1 :=
      exPiWQHGraph_walkGain_sign_eq_one p hp3
    change (Finsupp.single (ConjClasses.mk (exPiWQHGraph.walkGain p)) (1 : ℕ))
      (ConjClasses.mk σ) = 0
    rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
    intro hmk
    have hconj : IsConj (exPiWQHGraph.walkGain p) σ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    have hsign_eq : Equiv.Perm.sign σ = Equiv.Perm.sign (exPiWQHGraph.walkGain p) := by
      rw [← hg, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    have hsign_σ : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)
    rw [hsign_σ, hs1] at hsign_eq
    exact absurd hsign_eq (by decide)
  rw [hzero] at hcoeff
  omega

/-- `exPiWQHGraph` and `wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC` are not switching
isomorphic. -/
theorem exPiWQH_not_areSwitchingIso :
    ¬ exPiWQHGraph.AreSwitchingIso (wqhSwitch exPiWQHGraph 2 exPiWQHC₀ exPiWQHC) :=
  fun h ↦ exPiWQH_not_areGCospectral h.areGCospectral

/-- `(exPiWQHC₀, exPiWQHC)` is a nontrivial `π`-WQH partition of `exPiWQHGraph` with respect to
`Matrix.permUnitary (Fin 4) ℂ`. -/
theorem exPiWQH_isNontrivialPiWQHPartition :
    IsNontrivialPiWQHPartition exPiWQHGraph (Matrix.permUnitary (Fin 4) ℂ) 2 exPiWQHC₀ exPiWQHC :=
  ⟨exPiWQH_isPiWQHPartition, exPiWQH_not_areSwitchingIso⟩

end Papers.arxiv_2304_03555
