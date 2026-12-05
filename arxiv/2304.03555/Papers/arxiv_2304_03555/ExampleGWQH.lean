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
# Example of `G`-WQH Analysis, `π_id`-WQH Repair, and Nonabelian `G`-WQH Witness

Concrete `13`-vertex examples accompanying `main.tex`:

1. **The `ℂ𝕋₄` gain graph `(Γ, ψ)` from Example 3 (`exGWQHGraph`, `exGWQHC₀`,
   `exGWQHC`)**: computable gain code `exGWQHGainCode`, decoder `decodeRoot4`, computable
   `DecidableRel exGWQHGraph.graph.Adj`, and full entrywise verification
   (`exGWQHGraph_adjMatrix_spec`).
2. **Disproofs and sharp `π_id`-WQH repair**: proves `exGWQH_isVertexPartition` and
   `exGWQH_cond4`; shows that `IsGWQHPartition` does not hold (`exGWQH_not_isGWQHPartition`),
   refutes ordinary graph cospectrality via `12 ≠ 30` closed `3`-walks
   (`exGWQH_not_areCospectral_graph`), `G`-cospectrality (`exGWQH_not_areGCospectral`), and
   switching isomorphism (`exGWQH_not_areSwitchingIso`); and proves `exGWQH_isPiWQHPartition` and
   `exGWQH_arePiCospectral` for `π_id = Matrix.rootsOfUnityUnitary 4`.
3. **Genuine non-vacuous `G`-WQH witness over `Equiv.Perm (Fin 3)` (`gwqhWitnessGraph`)**:
   proves `gwqhWitness_isGWQHPartition`, `gwqhWitness_areGCospectral`, and
   `gwqhWitness_not_areSwitchingIso`.

## Main declarations

* `Papers.arxiv_2304_03555.gainGraphOfCode`, `Papers.arxiv_2304_03555.ζI`,
  `Papers.arxiv_2304_03555.decodeRoot4`, `Papers.arxiv_2304_03555.exGWQHGainCode`,
  `Papers.arxiv_2304_03555.exGWQHGraph`, `Papers.arxiv_2304_03555.exGWQHC₀`,
  `Papers.arxiv_2304_03555.exGWQHC`, `Papers.arxiv_2304_03555.exGWQHGraph_adjMatrix_spec`.
* `Papers.arxiv_2304_03555.exGWQH_isVertexPartition`,
  `Papers.arxiv_2304_03555.exGWQH_cond4`,
  `Papers.arxiv_2304_03555.exGWQH_not_isGWQHPartition`,
  `Papers.arxiv_2304_03555.exGWQHSwitchAdj`,
  `Papers.arxiv_2304_03555.exGWQH_not_areCospectral_graph`,
  `Papers.arxiv_2304_03555.exGWQH_not_areGCospectral`,
  `Papers.arxiv_2304_03555.exGWQH_not_areSwitchingIso`,
  `Papers.arxiv_2304_03555.exGWQH_not_connected`,
  `Papers.arxiv_2304_03555.exGWQH_switch_not_connected`,
  `Papers.arxiv_2304_03555.exGWQH_isPiWQHPartition`,
  `Papers.arxiv_2304_03555.exGWQH_arePiCospectral`,
  `Papers.arxiv_2304_03555.exGWQH_isNontrivialPiWQHPartition`.
* `Papers.arxiv_2304_03555.gwqhWitnessCode`, `Papers.arxiv_2304_03555.gwqhWitnessGraph`,
  `Papers.arxiv_2304_03555.gwqhWitnessC₀`, `Papers.arxiv_2304_03555.gwqhWitnessC`,
  `Papers.arxiv_2304_03555.gwqhWitnessSwitchAdj`,
  `Papers.arxiv_2304_03555.gwqhWitness_isGWQHPartition`,
  `Papers.arxiv_2304_03555.gwqhWitness_areGCospectral`,
  `Papers.arxiv_2304_03555.gwqhWitness_not_areSwitchingIso`,
  `Papers.arxiv_2304_03555.gwqhWitness_isNontrivialGWQHPartition`.

## Source correspondence

* `main.tex` (Example 3, lines 170–193; Example 7, lines 296–298):
  `exGWQHGraph`, `exGWQHC₀`, `exGWQHC`, `exGWQHGraph_adjMatrix_spec`, and the analysis/repair
  theorems (`exGWQH_not_isGWQHPartition` through `exGWQH_arePiCospectral`). See
  `README.md#formalization-notes` for details.
-/

@[expose] public section

namespace Papers.arxiv_2304_03555

open SimpleGraph SimpleGraph.GainGraph
open scoped Matrix GroupStarAlgebra

/-! ### 0. Shared Code-to-GainGraph, Partition, Switching & Trace Helpers -/

/-- Builds a `GainGraph V G` from a computable `Option C`-valued adjacency/gain code `code`,
code inversion `inv`, and decoder `decode : C → G`. -/
def gainGraphOfCode {V C G : Type*} [Group G] (code : V → V → Option C) (inv : C → C)
    (decode : C → G) (hself : ∀ u, code u u = none)
    (hsymm : ∀ u v, code v u = (code u v).map inv)
    (hdec : ∀ c, decode (inv c) = (decode c)⁻¹) : GainGraph V G where
  graph :=
    { Adj := fun u v ↦ (code u v).isSome = true
      symm := ⟨fun u v h ↦ by rw [hsymm, Option.isSome_map]; exact h⟩
      loopless := ⟨fun u h ↦ by rw [hself] at h; exact Bool.noConfusion h⟩ }
  gain d := decode ((code d.fst d.snd).get d.adj)
  gain_symm d := by
    have h1 : some ((code d.symm.fst d.symm.snd).get d.symm.adj) = code d.snd d.fst :=
      Option.some_get _
    have h2 : some ((code d.fst d.snd).get d.adj) = code d.fst d.snd := Option.some_get _
    have h3 := h1.trans (hsymm d.fst d.snd)
    rw [← h2, Option.map_some] at h3
    rw [Option.some.inj h3, hdec]

section GainGraphOfCode

variable {V C G : Type*} [Group G] (code : V → V → Option C) (inv : C → C)
  (decode : C → G) (hself : ∀ u, code u u = none)
  (hsymm : ∀ u v, code v u = (code u v).map inv) (hdec : ∀ c, decode (inv c) = (decode c)⁻¹)
  [instDec : DecidableRel (gainGraphOfCode code inv decode hself hsymm hdec).graph.Adj]

private lemma gainGraphOfCode_edgeOpt (u v : V) :
    edgeOpt (gainGraphOfCode code inv decode hself hsymm hdec) u v = (code u v).map decode := by
  rw [edgeOpt_def]
  split_ifs with h
  · have hget : some ((code u v).get h) = code u v := Option.some_get _
    change some (decode ((code u v).get h)) = _
    rw [← Option.map_some, hget]
  · cases hc : code u v
    · rfl
    · exact absurd (show (gainGraphOfCode code inv decode hself hsymm hdec).graph.Adj u v by
        change (code u v).isSome = true; simp [hc]) h

private lemma gainGraphOfCode_adjMatrix_of_code {u v : V} (c : C) (hc : code u v = some c) :
    (gainGraphOfCode code inv decode hself hsymm hdec).adjMatrix ℂ u v =
      MonoidAlgebra.single (decode c) 1 := by
  rw [← optionSingle_edgeOpt_eq_adjMatrix, gainGraphOfCode_edgeOpt, hc, Option.map_some,
    optionSingle_some]

private lemma gainGraphOfCode_adjMatrix_of_none {u v : V} (hc : code u v = none) :
    (gainGraphOfCode code inv decode hself hsymm hdec).adjMatrix ℂ u v = 0 := by
  rw [← optionSingle_edgeOpt_eq_adjMatrix, gainGraphOfCode_edgeOpt, hc, Option.map_none,
    optionSingle_none]

end GainGraphOfCode

private lemma isVertexPartition_of_eq {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V} (blk : Unit ⊕ Fin k × Fin 2 → Finset V)
    (hblk : ∀ x, wqhBlockPart C₀ C x = blk x)
    (hdisj : ∀ x y : Unit ⊕ Fin k × Fin 2, x ≠ y → Disjoint (blk x) (blk y))
    (hunion : Finset.univ.biUnion blk = Finset.univ) : IsVertexPartition C₀ C := by
  have heq : wqhBlockPart C₀ C = blk := funext hblk
  rw [isVertexPartition_def, heq]
  exact ⟨fun x _ y _ hxy ↦ hdisj x y hxy, hunion⟩

private lemma wqhSwitch_adj_iff_of_adjMatrix_eq {V G : Type*} [Group G] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj] {u v : V} {opt : Option G}
    (hmat : (wqhSwitch Γ k C₀ C).adjMatrix ℂ u v = optionSingle ℂ opt) :
    (wqhSwitch Γ k C₀ C).graph.Adj u v ↔ opt.isSome = true := by
  rw [wqhSwitch_adjMatrix_eq_optionSingle] at hmat
  rw [wqhSwitch_graph, optionSingle_injective ℂ hmat]

private lemma wqhSwitch_adj_iff_of_adjMatrix_eq_self {V G : Type*} [Group G] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj] {u v : V}
    (hmat : (wqhSwitch Γ k C₀ C).adjMatrix ℂ u v = Γ.adjMatrix ℂ u v) :
    (wqhSwitch Γ k C₀ C).graph.Adj u v ↔ Γ.graph.Adj u v := by
  rw [← optionSingle_edgeOpt_eq_adjMatrix ℂ Γ u v] at hmat
  rw [wqhSwitch_adj_iff_of_adjMatrix_eq Γ hmat, edgeOpt_def]
  split_ifs with h <;> simp [h]

private lemma trace_adjMatrix_cube_nat {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (adj : V → V → Bool)
    (hadj : ∀ u v, H.Adj u v ↔ adj u v = true) :
    ((H.adjMatrix ℕ) ^ 3).trace =
      ∑ u : V, ∑ a ∈ Finset.univ.filter (fun w ↦ adj u w = true),
        ∑ b ∈ Finset.univ.filter (fun w ↦ adj a w = true),
          if adj b u = true then (1 : ℕ) else 0 := by
  have hmul : (H.adjMatrix ℕ) ^ 3 = H.adjMatrix ℕ * (H.adjMatrix ℕ * H.adjMatrix ℕ) := by
    rw [pow_succ', pow_two]
  rw [hmul, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, hadj]
  have hinner :
      (∑ b : V, (if adj a b = true then (1 : ℕ) else 0) *
          if adj b u = true then (1 : ℕ) else 0) =
        ∑ b ∈ Finset.univ.filter (fun w ↦ adj a w = true),
          if adj b u = true then (1 : ℕ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : adj a b = true <;> simp [hab]
  rw [hinner]
  by_cases hua : adj u a = true <;> simp [hua]

/-! ### 1. Exact Graph & Partition from Example 3 -/

/-- Primitive fourth root of unity `i` in `rootsOfUnity 4 ℂ`. -/
noncomputable def ζI : rootsOfUnity 4 ℂ :=
  rootsOfUnity.mkOfPowEq Complex.I (by norm_num : Complex.I ^ 4 = 1)

private lemma coe_ζI : ((ζI : ℂˣ) : ℂ) = Complex.I := by simp [ζI]

private lemma coe_ζI_inv : (((ζI⁻¹ : rootsOfUnity 4 ℂ) : ℂˣ) : ℂ) = -Complex.I := by
  simp [ζI, Units.val_inv_eq_inv_val]

private lemma ζI_pow_four : ζI ^ 4 = 1 := by
  apply rootsOfUnity.coe_injective
  push_cast
  rw [coe_ζI]
  norm_num [Complex.I_sq]

private lemma ζI_ne_inv : ζI ≠ ζI⁻¹ := by
  intro h
  have hc := congrArg (fun z : rootsOfUnity 4 ℂ ↦ ((z : ℂˣ) : ℂ)) h
  rw [coe_ζI, coe_ζI_inv] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.I_im, Complex.neg_im] at him
  norm_num at him

/-- Decoding `Fin 4 → rootsOfUnity 4 ℂ` sending `0 ↦ 1`, `1 ↦ ζI`, `2 ↦ ζI^2`, `3 ↦ ζI⁻¹`. -/
noncomputable def decodeRoot4 : Fin 4 → rootsOfUnity 4 ℂ
  | 0 => 1
  | 1 => ζI
  | 2 => ζI ^ 2
  | 3 => ζI⁻¹

/-- Negation on `Fin 4` corresponds to inversion under `decodeRoot4`. -/
theorem decodeRoot4_neg (c : Fin 4) : decodeRoot4 (-c) = (decodeRoot4 c)⁻¹ := by
  fin_cases c
  · simp [decodeRoot4]
  · rfl
  · refine eq_inv_of_mul_eq_one_left ?_
    calc
      decodeRoot4 (-2) * decodeRoot4 2 = ζI ^ 2 * ζI ^ 2 := rfl
      _ = ζI ^ 4 := by group
      _ = 1 := ζI_pow_four
  · exact (inv_inv ζI).symm

/-- Computable gain code on `Fin 13` for the `ℂ𝕋₄`-gain graph `(Γ, ψ)`. -/
def exGWQHGainCode (u v : Fin 13) : Option (Fin 4) :=
  if (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 7 ∨ v = 10)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 7 ∨ u = 10)) then some 0
  else if (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨
      (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 12) ∨ (u = 12 ∧ v = 10) then some 1
  else if (u = 5 ∧ v = 4) ∨ (u = 6 ∧ v = 5) ∨ (u = 4 ∧ v = 6) ∨
      (u = 11 ∧ v = 10) ∨ (u = 12 ∧ v = 11) ∨ (u = 10 ∧ v = 12) then some 3
  else none

/-- Diagonal entries of `exGWQHGainCode` vanish. -/
theorem exGWQHGainCode_self : ∀ u : Fin 13, exGWQHGainCode u u = none := by decide

/-- Reversing vertices negates `exGWQHGainCode`. -/
theorem exGWQHGainCode_symm :
    ∀ u v : Fin 13, exGWQHGainCode v u = (exGWQHGainCode u v).map (-·) := by decide

/-- The `13`-vertex `rootsOfUnity 4 ℂ`-gain graph `(Γ, ψ)`. -/
noncomputable def exGWQHGraph : GainGraph (Fin 13) (rootsOfUnity 4 ℂ) :=
  gainGraphOfCode exGWQHGainCode (-·) decodeRoot4 exGWQHGainCode_self exGWQHGainCode_symm
    decodeRoot4_neg

/-- Computable decidability of adjacency for `exGWQHGraph.graph`. -/
scoped instance instDecidableRelExGWQHGraphAdj : DecidableRel exGWQHGraph.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((exGWQHGainCode u v).isSome = true))

private lemma exGWQHGraph_adj_iff (u v : Fin 13) :
    exGWQHGraph.graph.Adj u v ↔ (exGWQHGainCode u v).isSome = true := Iff.rfl

private lemma exGWQHGraph_adjMatrix_of_code {u v : Fin 13} (c : Fin 4)
    (hc : exGWQHGainCode u v = some c) :
    exGWQHGraph.adjMatrix ℂ u v = MonoidAlgebra.single (decodeRoot4 c) 1 :=
  gainGraphOfCode_adjMatrix_of_code exGWQHGainCode (-·) decodeRoot4 exGWQHGainCode_self
    exGWQHGainCode_symm decodeRoot4_neg (instDec := instDecidableRelExGWQHGraphAdj) c hc

private lemma exGWQHGraph_adjMatrix_of_none {u v : Fin 13} (hc : exGWQHGainCode u v = none) :
    exGWQHGraph.adjMatrix ℂ u v = 0 :=
  gainGraphOfCode_adjMatrix_of_none exGWQHGainCode (-·) decodeRoot4 exGWQHGainCode_self
    exGWQHGainCode_symm decodeRoot4_neg (instDec := instDecidableRelExGWQHGraphAdj) hc

/-- Singleton block `C₀ = {0}` of the vertex partition. -/
def exGWQHC₀ : Finset (Fin 13) := {0}

/-- Paired block family `C₁ = {1,2,3}`, `C₂ = {4,5,6}`, `C₃ = {7,8,9}`, `C₄ = {10,11,12}`. -/
def exGWQHC : Fin 2 → Fin 2 → Finset (Fin 13)
  | 0, 0 => {1, 2, 3}
  | 0, 1 => {4, 5, 6}
  | 1, 0 => {7, 8, 9}
  | 1, 1 => {10, 11, 12}

private lemma exGWQHGainCode_none_off_triangles :
    ∀ u v : Fin 13, u ≠ 0 → v ≠ 0 → ¬ (u ∈ exGWQHC 0 1 ∧ v ∈ exGWQHC 0 1) →
      ¬ (u ∈ exGWQHC 1 1 ∧ v ∈ exGWQHC 1 1) → exGWQHGainCode u v = none := by decide

/-- Entrywise verification that `exGWQHGraph.adjMatrix ℂ` matches the `13 × 13` matrix of
`(Γ, ψ)` in `ℂ𝕋₄`. -/
theorem exGWQHGraph_adjMatrix_spec :
    (∀ v ∈ ({1, 2, 3, 7, 10} : Finset (Fin 13)),
      exGWQHGraph.adjMatrix ℂ 0 v = MonoidAlgebra.single 1 1 ∧
      exGWQHGraph.adjMatrix ℂ v 0 = MonoidAlgebra.single 1 1) ∧
    (∀ v ∈ ({0, 4, 5, 6, 8, 9, 11, 12} : Finset (Fin 13)),
      exGWQHGraph.adjMatrix ℂ 0 v = 0 ∧ exGWQHGraph.adjMatrix ℂ v 0 = 0) ∧
    (exGWQHGraph.adjMatrix ℂ 4 5 = MonoidAlgebra.single ζI 1 ∧
      exGWQHGraph.adjMatrix ℂ 5 6 = MonoidAlgebra.single ζI 1 ∧
      exGWQHGraph.adjMatrix ℂ 6 4 = MonoidAlgebra.single ζI 1 ∧
      exGWQHGraph.adjMatrix ℂ 5 4 = MonoidAlgebra.single ζI⁻¹ 1 ∧
      exGWQHGraph.adjMatrix ℂ 6 5 = MonoidAlgebra.single ζI⁻¹ 1 ∧
      exGWQHGraph.adjMatrix ℂ 4 6 = MonoidAlgebra.single ζI⁻¹ 1 ∧
      exGWQHGraph.adjMatrix ℂ 4 4 = 0 ∧ exGWQHGraph.adjMatrix ℂ 5 5 = 0 ∧
      exGWQHGraph.adjMatrix ℂ 6 6 = 0) ∧
    (exGWQHGraph.adjMatrix ℂ 10 11 = MonoidAlgebra.single ζI 1 ∧
      exGWQHGraph.adjMatrix ℂ 11 12 = MonoidAlgebra.single ζI 1 ∧
      exGWQHGraph.adjMatrix ℂ 12 10 = MonoidAlgebra.single ζI 1 ∧
      exGWQHGraph.adjMatrix ℂ 11 10 = MonoidAlgebra.single ζI⁻¹ 1 ∧
      exGWQHGraph.adjMatrix ℂ 12 11 = MonoidAlgebra.single ζI⁻¹ 1 ∧
      exGWQHGraph.adjMatrix ℂ 10 12 = MonoidAlgebra.single ζI⁻¹ 1 ∧
      exGWQHGraph.adjMatrix ℂ 10 10 = 0 ∧ exGWQHGraph.adjMatrix ℂ 11 11 = 0 ∧
      exGWQHGraph.adjMatrix ℂ 12 12 = 0) ∧
    (∀ u v : Fin 13, u ≠ 0 → v ≠ 0 → ¬ (u ∈ exGWQHC 0 1 ∧ v ∈ exGWQHC 0 1) →
      ¬ (u ∈ exGWQHC 1 1 ∧ v ∈ exGWQHC 1 1) → exGWQHGraph.adjMatrix ℂ u v = 0) := by
  refine ⟨fun v hv ↦ ⟨exGWQHGraph_adjMatrix_of_code 0 (by revert v hv; decide),
      exGWQHGraph_adjMatrix_of_code 0 (by revert v hv; decide)⟩,
    fun v hv ↦ ⟨exGWQHGraph_adjMatrix_of_none (by revert v hv; decide),
      exGWQHGraph_adjMatrix_of_none (by revert v hv; decide)⟩,
    ⟨exGWQHGraph_adjMatrix_of_code 1 (by decide), exGWQHGraph_adjMatrix_of_code 1 (by decide),
      exGWQHGraph_adjMatrix_of_code 1 (by decide), exGWQHGraph_adjMatrix_of_code 3 (by decide),
      exGWQHGraph_adjMatrix_of_code 3 (by decide), exGWQHGraph_adjMatrix_of_code 3 (by decide),
      exGWQHGraph_adjMatrix_of_none (by decide), exGWQHGraph_adjMatrix_of_none (by decide),
      exGWQHGraph_adjMatrix_of_none (by decide)⟩,
    ⟨exGWQHGraph_adjMatrix_of_code 1 (by decide), exGWQHGraph_adjMatrix_of_code 1 (by decide),
      exGWQHGraph_adjMatrix_of_code 1 (by decide), exGWQHGraph_adjMatrix_of_code 3 (by decide),
      exGWQHGraph_adjMatrix_of_code 3 (by decide), exGWQHGraph_adjMatrix_of_code 3 (by decide),
      exGWQHGraph_adjMatrix_of_none (by decide), exGWQHGraph_adjMatrix_of_none (by decide),
      exGWQHGraph_adjMatrix_of_none (by decide)⟩,
    fun u v hu hv h2 h4 ↦
      exGWQHGraph_adjMatrix_of_none (exGWQHGainCode_none_off_triangles u v hu hv h2 h4)⟩

/-! ### 2. Disproofs and Sharp `π_id`-WQH Repair -/

/-- `(exGWQHC₀, exGWQHC)` is a partition of `Fin 13`. -/
theorem exGWQH_isVertexPartition : IsVertexPartition exGWQHC₀ exGWQHC := by
  let blk : Unit ⊕ Fin 2 × Fin 2 → Finset (Fin 13)
    | Sum.inl () => exGWQHC₀
    | Sum.inr (i, a) => exGWQHC i a
  refine isVertexPartition_of_eq blk ?_ (by decide) (by decide)
  rintro (u | ⟨i, a⟩)
  · cases u; simp [wqhBlockPart_inl, blk]
  · simp [wqhBlockPart_inr, blk]

private lemma exGWQH_neighborhoodGainSum_zero_C_zero_zero :
    neighborhoodGainSum exGWQHGraph (exGWQHC 0 0) 0 =
      (exGWQHC 0 0).card • optionSingle ℂ (some (1 : rootsOfUnity 4 ℂ)) := by
  rw [neighborhoodGainSum_def]
  have hterm : ∀ w ∈ exGWQHC 0 0,
      exGWQHGraph.adjMatrix ℂ 0 w = optionSingle ℂ (some (1 : rootsOfUnity 4 ℂ)) :=
    fun w hw ↦ (exGWQHGraph_adjMatrix_spec.1 w (by revert w hw; decide)).1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const]

private lemma exGWQH_neighborhoodGainSum_zero_C_zero_one :
    neighborhoodGainSum exGWQHGraph (exGWQHC 0 1) 0 =
      (exGWQHC 0 1).card • optionSingle ℂ (none : Option (rootsOfUnity 4 ℂ)) := by
  rw [neighborhoodGainSum_def, optionSingle_none, smul_zero]
  exact Finset.sum_eq_zero fun w hw ↦ (exGWQHGraph_adjMatrix_spec.2.1 w (by revert w hw; decide)).1

private lemma exGWQH_neighborhoodGainSum_zero_C_one_eq :
    neighborhoodGainSum exGWQHGraph (exGWQHC 1 0) 0 =
      neighborhoodGainSum exGWQHGraph (exGWQHC 1 1) 0 := by
  rw [neighborhoodGainSum_def, neighborhoodGainSum_def]
  change ∑ w ∈ ({7, 8, 9} : Finset (Fin 13)), exGWQHGraph.adjMatrix ℂ 0 w =
    ∑ w ∈ ({10, 11, 12} : Finset (Fin 13)), exGWQHGraph.adjMatrix ℂ 0 w
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    (exGWQHGraph_adjMatrix_spec.1 7 (by decide)).1,
    (exGWQHGraph_adjMatrix_spec.2.1 8 (by decide)).1,
    (exGWQHGraph_adjMatrix_spec.2.1 9 (by decide)).1,
    (exGWQHGraph_adjMatrix_spec.1 10 (by decide)).1,
    (exGWQHGraph_adjMatrix_spec.2.1 11 (by decide)).1,
    (exGWQHGraph_adjMatrix_spec.2.1 12 (by decide)).1]

/-- Condition 4 on `C₀ = {0}` holds for `exGWQHGraph` and `(exGWQHC₀, exGWQHC)`. -/
theorem exGWQH_cond4 : IsWQHPartitionCond4 exGWQHGraph 2 exGWQHC₀ exGWQHC := by
  rw [isWQHPartitionCond4_def]
  intro v hv i
  obtain rfl : v = 0 := Finset.mem_singleton.mp hv
  fin_cases i
  · exact Or.inr ⟨some 1, none, Option.some_ne_none 1,
      exGWQH_neighborhoodGainSum_zero_C_zero_zero,
      exGWQH_neighborhoodGainSum_zero_C_zero_one⟩
  · exact Or.inl exGWQH_neighborhoodGainSum_zero_C_one_eq

/-- `(exGWQHC₀, exGWQHC)` is not a `G`-WQH partition of `exGWQHGraph`, because
`Ψ_{0,0}(1) = 0` whereas `Ψ_{0,1}(4) = single ζI 1 + single ζI⁻¹ 1` has `ζI`-coefficient `1 ≠ 0`
in `ℂ𝕋₄`. -/
theorem exGWQH_not_isGWQHPartition : ¬ IsGWQHPartition exGWQHGraph 2 exGWQHC₀ exGWQHC := by
  intro h
  have hswap := (h.swap_block_eq 0 0 (by decide : (1 : Fin 13) ∈ exGWQHC 0 0)
    (by decide : (4 : Fin 13) ∈ exGWQHC 0 1)).1
  have hLHS : neighborhoodGainSum exGWQHGraph (exGWQHC 0 0) 1 = 0 := by
    rw [neighborhoodGainSum_def]
    exact Finset.sum_eq_zero fun w hw ↦ exGWQHGraph_adjMatrix_of_none (by revert w hw; decide)
  have hRHS : neighborhoodGainSum exGWQHGraph (exGWQHC 0 1) 4 =
      MonoidAlgebra.single ζI 1 + MonoidAlgebra.single ζI⁻¹ 1 := by
    rw [neighborhoodGainSum_def]
    have hC : exGWQHC 0 1 = {4, 5, 6} := rfl
    rw [hC, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rcases exGWQHGraph_adjMatrix_spec with ⟨-, -, ⟨h45, -, -, -, -, h46, h44, -, -⟩, -, -⟩
    rw [h44, h45, h46, zero_add]
  rw [hLHS, hRHS] at hswap
  have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (rootsOfUnity 4 ℂ) ↦ x.coeff ζI) hswap
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne ζI_ne_inv, add_zero] at hcoeff
  exact zero_ne_one hcoeff

/-- Explicit computable Boolean adjacency of `(wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph`. -/
def exGWQHSwitchAdj (u v : Fin 13) : Bool :=
  if u = 0 then (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 10)
  else if v = 0 then (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 10)
  else (exGWQHGainCode u v).isSome

private lemma exGWQHSwitchAdj_zero_eq (v : Fin 13) :
    exGWQHSwitchAdj 0 v = decide (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 10) := by
  simp [exGWQHSwitchAdj]

private lemma exGWQHSwitchAdj_symm : ∀ u v : Fin 13, exGWQHSwitchAdj v u = exGWQHSwitchAdj u v := by
  decide

private lemma exGWQHSwitch_adj_iff (u v : Fin 13) :
    (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph.Adj u v ↔ exGWQHSwitchAdj u v = true := by
  let Γ := exGWQHGraph
  have hpart := exGWQH_isVertexPartition
  have hcard : ∀ i : Fin 2, (exGWQHC i 0).card = (exGWQHC i 1).card := fun i ↦ by
    fin_cases i <;> decide
  have hzero (w : Fin 13) :
      (wqhSwitch Γ 2 exGWQHC₀ exGWQHC).graph.Adj 0 w ↔ exGWQHSwitchAdj 0 w = true := by
    by_cases hw0 : w = 0
    · subst hw0; simp [exGWQHSwitchAdj]
    · by_cases hw00 : w ∈ exGWQHC 0 0
      · have hfalse : w ≠ 4 ∧ w ≠ 5 ∧ w ≠ 6 ∧ w ≠ 7 ∧ w ≠ 10 := by revert w hw00; decide
        rw [wqhSwitch_adj_iff_of_adjMatrix_eq Γ (wqhSwitch_adjMatrix_of_mem_C₀_const ℂ Γ hpart
          (hcard 0) (by decide : (0 : Fin 13) ∈ exGWQHC₀) hw00
          exGWQH_neighborhoodGainSum_zero_C_zero_zero exGWQH_neighborhoodGainSum_zero_C_zero_one)]
        simp [exGWQHSwitchAdj_zero_eq, hfalse]
      · by_cases hw01 : w ∈ exGWQHC 0 1
        · have hmem : w = 4 ∨ w = 5 ∨ w = 6 := by revert w hw01; decide
          rw [wqhSwitch_adj_iff_of_adjMatrix_eq Γ (wqhSwitch_adjMatrix_of_mem_C₀_const ℂ Γ hpart
            (hcard 0) (by decide : (0 : Fin 13) ∈ exGWQHC₀) hw01
            exGWQH_neighborhoodGainSum_zero_C_zero_zero exGWQH_neighborhoodGainSum_zero_C_zero_one)]
          rcases hmem with rfl | rfl | rfl <;> simp [exGWQHSwitchAdj_zero_eq]
        · obtain ⟨a, hwa⟩ : ∃ a : Fin 2, w ∈ exGWQHC 1 a := by revert w hw0 hw00 hw01; decide
          have hiff : (exGWQHGainCode 0 w).isSome = true ↔
              (w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 10) := by revert a w hwa; decide
          rw [wqhSwitch_adj_iff_of_adjMatrix_eq_self Γ (wqhSwitch_adjMatrix_of_mem_C₀_eq ℂ Γ hpart
            (by decide : (0 : Fin 13) ∈ exGWQHC₀) hwa exGWQH_neighborhoodGainSum_zero_C_one_eq),
            exGWQHGraph_adj_iff]
          simpa [exGWQHSwitchAdj_zero_eq] using hiff
  by_cases hu : u = 0
  · subst hu; exact hzero v
  · by_cases hv : v = 0
    · subst hv; rw [SimpleGraph.adj_comm, exGWQHSwitchAdj_symm]; exact hzero u
    · rw [wqhSwitch_adj_iff_of_adjMatrix_eq_self Γ (wqhSwitch_adjMatrix_of_not_mem_C₀ ℂ Γ
        (by simp [exGWQHC₀, hu]) (by simp [exGWQHC₀, hv])), exGWQHGraph_adj_iff]
      simp [exGWQHSwitchAdj, hu, hv]

/-- `exGWQHGraph.graph` has `12` closed `3`-walks while
`(wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph` has `30`, so they are not cospectral. -/
theorem exGWQH_not_areCospectral_graph :
    ¬ exGWQHGraph.graph.AreCospectral (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph := by
  intro hcos
  have htr := hcos.trace_adjMatrix_pow_nat_eq 3
  have h1 := trace_adjMatrix_cube_nat exGWQHGraph.graph
    (fun u v ↦ (exGWQHGainCode u v).isSome) exGWQHGraph_adj_iff
  have h2 := trace_adjMatrix_cube_nat (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph
    exGWQHSwitchAdj exGWQHSwitch_adj_iff
  have hc1 :
      (∑ u : Fin 13, ∑ a ∈ Finset.univ.filter (fun w ↦ (exGWQHGainCode u w).isSome = true),
        ∑ b ∈ Finset.univ.filter (fun w ↦ (exGWQHGainCode a w).isSome = true),
          if (exGWQHGainCode b u).isSome = true then (1 : ℕ) else 0) = 12 := by decide
  have hc2 :
      (∑ u : Fin 13, ∑ a ∈ Finset.univ.filter (fun w ↦ exGWQHSwitchAdj u w = true),
        ∑ b ∈ Finset.univ.filter (fun w ↦ exGWQHSwitchAdj a w = true),
          if exGWQHSwitchAdj b u = true then (1 : ℕ) else 0) = 30 := by decide
  rw [h1, hc1, h2, hc2] at htr
  exact absurd htr (by decide)

/-- `exGWQHGraph` and its WQH switch are not `G`-cospectral. -/
theorem exGWQH_not_areGCospectral :
    ¬ exGWQHGraph.AreGCospectral (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC) := by
  intro hgc
  exact exGWQH_not_areCospectral_graph <|
    (arePiCospectral_trivialUnitary_iff exGWQHGraph
      (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC)).mp
      (hgc.arePiCospectral (Matrix.trivialUnitary (rootsOfUnity 4 ℂ) (Fin 1) ℂ))

/-- `exGWQHGraph` and its WQH switch are not switching isomorphic. -/
theorem exGWQH_not_areSwitchingIso :
    ¬ exGWQHGraph.AreSwitchingIso (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC) :=
  fun hsw ↦ exGWQH_not_areGCospectral hsw.areGCospectral

/-- `exGWQHGraph.graph` is disconnected (vertex `8` is isolated). -/
theorem exGWQH_not_connected : ¬ exGWQHGraph.graph.Connected := by
  intro h
  obtain ⟨w⟩ := h 8 0
  cases w with
  | cons hadj _ =>
    have hno : ∀ v : Fin 13, (exGWQHGainCode 8 v).isSome = false := by decide
    rw [exGWQHGraph_adj_iff, hno _] at hadj
    exact Bool.noConfusion hadj

/-- `(wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph` is also disconnected (vertex `8` is
isolated). -/
theorem exGWQH_switch_not_connected :
    ¬ (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC).graph.Connected := by
  intro h
  obtain ⟨w⟩ := h 8 0
  cases w with
  | cons hadj _ =>
    have hno : ∀ v : Fin 13, exGWQHSwitchAdj 8 v = false := by decide
    rw [exGWQHSwitch_adj_iff, hno _] at hadj
    exact Bool.noConfusion hadj

private lemma liftUnitary_rootsOfUnity4_single_add_inv :
    MonoidAlgebra.liftUnitary ℂ (Matrix.rootsOfUnityUnitary 4)
      (MonoidAlgebra.single ζI (1 : ℂ) + MonoidAlgebra.single ζI⁻¹ 1) = 0 := by
  ext a b
  rw [map_add, Matrix.add_apply, Matrix.zero_apply,
    MonoidAlgebra.liftUnitary_apply_single, MonoidAlgebra.liftUnitary_apply_single,
    one_smul, one_smul, Matrix.coe_rootsOfUnityUnitary_apply,
    Matrix.coe_rootsOfUnityUnitary_apply, coe_ζI, coe_ζI_inv, add_neg_cancel]

private lemma exGWQHC_ne_zero (j b : Fin 2) {w : Fin 13} (hw : w ∈ exGWQHC j b) : w ≠ 0 := by
  revert j b w hw; decide

private lemma exGWQH_liftUnitary_neighborhoodGainSum_eq_zero {i j : Fin 2} {a b : Fin 2}
    {v : Fin 13} (hv : v ∈ exGWQHC i a) :
    MonoidAlgebra.liftUnitary ℂ (Matrix.rootsOfUnityUnitary 4)
      (neighborhoodGainSum exGWQHGraph (exGWQHC j b) v) = 0 := by
  have hv0 : v ≠ 0 := exGWQHC_ne_zero i a hv
  by_cases hC2 : v ∈ exGWQHC 0 1 ∧ j = 0 ∧ b = 1
  · rcases hC2 with ⟨hv2, rfl, rfl⟩
    have hv_eq := hv2; simp only [exGWQHC, Finset.mem_insert, Finset.mem_singleton] at hv_eq
    have hsum : neighborhoodGainSum exGWQHGraph (exGWQHC 0 1) v =
        MonoidAlgebra.single ζI 1 + MonoidAlgebra.single ζI⁻¹ 1 := by
      rw [neighborhoodGainSum_def]; change ∑ w ∈ ({4, 5, 6} : Finset (Fin 13)), _ = _
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rcases exGWQHGraph_adjMatrix_spec with
        ⟨-, -, ⟨h45, h56, h64, h54, h65, h46, h44, h55, h66⟩, -, -⟩
      rcases hv_eq with rfl | rfl | rfl
      · rw [h44, h45, h46, zero_add]
      · rw [h54, h55, h56, zero_add, add_comm]
      · rw [h64, h65, h66, add_zero]
    rw [hsum, liftUnitary_rootsOfUnity4_single_add_inv]
  · by_cases hC4 : v ∈ exGWQHC 1 1 ∧ j = 1 ∧ b = 1
    · rcases hC4 with ⟨hv4, rfl, rfl⟩
      have hv_eq := hv4; simp only [exGWQHC, Finset.mem_insert, Finset.mem_singleton] at hv_eq
      have hsum : neighborhoodGainSum exGWQHGraph (exGWQHC 1 1) v =
          MonoidAlgebra.single ζI 1 + MonoidAlgebra.single ζI⁻¹ 1 := by
        rw [neighborhoodGainSum_def]; change ∑ w ∈ ({10, 11, 12} : Finset (Fin 13)), _ = _
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        rcases exGWQHGraph_adjMatrix_spec with
          ⟨-, -, -, ⟨h1011, h1112, h1210, h1110, h1211, h1012, h1010, h1111, h1212⟩, -⟩
        rcases hv_eq with rfl | rfl | rfl
        · rw [h1010, h1011, h1012, zero_add]
        · rw [h1110, h1111, h1112, zero_add, add_comm]
        · rw [h1210, h1211, h1212, add_zero]
      rw [hsum, liftUnitary_rootsOfUnity4_single_add_inv]
    · have hzero : neighborhoodGainSum exGWQHGraph (exGWQHC j b) v = 0 := by
        rw [neighborhoodGainSum_def]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hnot2 : ¬ (v ∈ exGWQHC 0 1 ∧ w ∈ exGWQHC 0 1) := fun ⟨hv2, hw2⟩ ↦ hC2
          ⟨hv2, (exGWQH_isVertexPartition.eq_of_mem_C hw hw2).1,
            (exGWQH_isVertexPartition.eq_of_mem_C hw hw2).2⟩
        have hnot4 : ¬ (v ∈ exGWQHC 1 1 ∧ w ∈ exGWQHC 1 1) := fun ⟨hv4, hw4⟩ ↦ hC4
          ⟨hv4, (exGWQH_isVertexPartition.eq_of_mem_C hw hw4).1,
            (exGWQH_isVertexPartition.eq_of_mem_C hw hw4).2⟩
        exact exGWQHGraph_adjMatrix_of_none
          (exGWQHGainCode_none_off_triangles v w hv0 (exGWQHC_ne_zero j b hw) hnot2 hnot4)
      rw [hzero, map_zero]

/-- Sharp `π_id`-WQH repair: `(exGWQHC₀, exGWQHC)` is a `π`-WQH partition of `exGWQHGraph` with
respect to `π = Matrix.rootsOfUnityUnitary 4`. -/
theorem exGWQH_isPiWQHPartition :
    IsPiWQHPartition exGWQHGraph (Matrix.rootsOfUnityUnitary 4) 2 exGWQHC₀ exGWQHC := by
  rw [isPiWQHPartition_def]
  refine ⟨exGWQH_isVertexPartition, fun i ↦ by fin_cases i <;> decide, ?_, ?_, exGWQH_cond4⟩
  · intro i j a b v v' hv hv'
    rw [exGWQH_liftUnitary_neighborhoodGainSum_eq_zero hv,
      exGWQH_liftUnitary_neighborhoodGainSum_eq_zero hv']
  · intro i j v v' hv hv'
    constructor <;>
      rw [exGWQH_liftUnitary_neighborhoodGainSum_eq_zero hv,
        exGWQH_liftUnitary_neighborhoodGainSum_eq_zero hv']

/-- Under `Matrix.rootsOfUnityUnitary 4`, `exGWQHGraph` and its WQH switch are `π`-cospectral. -/
theorem exGWQH_arePiCospectral :
    exGWQHGraph.ArePiCospectral (wqhSwitch exGWQHGraph 2 exGWQHC₀ exGWQHC)
      (Matrix.rootsOfUnityUnitary 4) :=
  arePiCospectral_wqhSwitch_of_isPiWQHPartition exGWQHGraph
    (Matrix.rootsOfUnityUnitary 4) exGWQH_isPiWQHPartition

/-- `(exGWQHC₀, exGWQHC)` is a nontrivial `π`-WQH partition of `exGWQHGraph` for
`π = Matrix.rootsOfUnityUnitary 4`. -/
theorem exGWQH_isNontrivialPiWQHPartition :
    IsNontrivialPiWQHPartition exGWQHGraph (Matrix.rootsOfUnityUnitary 4) 2 exGWQHC₀ exGWQHC :=
  ⟨exGWQH_isPiWQHPartition, exGWQH_not_areSwitchingIso⟩

/-! ### 3. Genuine Non-Vacuous `G`-WQH Witness over `Equiv.Perm (Fin 3)` -/

/-- Forward directed cycle predicate on `Fin 13` (`1→…→6→1`, `7→8→9→7`, `10→11→12→10`). -/
def isWitnessCycleFwd (u v : Fin 13) : Bool :=
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
  (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 1) ∨ (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 9) ∨
  (u = 9 ∧ v = 7) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 12) ∨ (u = 12 ∧ v = 10)

/-- Computable `Fin 3`-valued gain code on `Fin 13` for the `S₃`-gain witness (`0 ↦ ρ`, `1 ↦ ρ⁻¹`,
`2 ↦ σ`). -/
def gwqhWitnessCode (u v : Fin 13) : Option (Fin 3) :=
  if (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 6) ∨ (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 6) then some 2
  else if isWitnessCycleFwd u v then some 0
  else if isWitnessCycleFwd v u then some 1
  else none

/-- Code inversion on `Fin 3` (`0 ↔ 1`, `2 ↦ 2`). -/
def invCode3 : Fin 3 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 2

/-- Diagonal entries of `gwqhWitnessCode` vanish. -/
theorem gwqhWitnessCode_self : ∀ u : Fin 13, gwqhWitnessCode u u = none := by decide

/-- Reversing vertices applies `invCode3` to `gwqhWitnessCode`. -/
theorem gwqhWitnessCode_symm :
    ∀ u v : Fin 13, gwqhWitnessCode v u = (gwqhWitnessCode u v).map invCode3 := by decide

/-- Order-`3` permutation `(0 1 2)` in `Equiv.Perm (Fin 3)`. -/
def witnessRho : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

/-- Transposition `(0 1)` in `Equiv.Perm (Fin 3)` (non-commuting with `witnessRho`). -/
def witnessSigma : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1

/-- Decoder `Fin 3 → Equiv.Perm (Fin 3)` (`0 ↦ witnessRho`, `1 ↦ witnessRho⁻¹`,
`2 ↦ witnessSigma`). -/
def decodeWitnessS3 : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => witnessRho | 1 => witnessRho⁻¹ | 2 => witnessSigma

/-- `invCode3` corresponds to group inversion under `decodeWitnessS3`. -/
theorem decodeWitnessS3_invCode3 (c : Fin 3) :
    decodeWitnessS3 (invCode3 c) = (decodeWitnessS3 c)⁻¹ := by
  fin_cases c
  · rfl
  · exact (inv_inv witnessRho).symm
  · exact (Equiv.swap_inv (0 : Fin 3) 1).symm

/-- Genuine non-trivial `Equiv.Perm (Fin 3)`-gain graph on `13` vertices admitting a non-trivial
`G`-WQH partition. -/
def gwqhWitnessGraph : GainGraph (Fin 13) (Equiv.Perm (Fin 3)) :=
  gainGraphOfCode gwqhWitnessCode invCode3 decodeWitnessS3 gwqhWitnessCode_self
    gwqhWitnessCode_symm decodeWitnessS3_invCode3

/-- Computable decidability of adjacency for `gwqhWitnessGraph.graph`. -/
scoped instance instDecidableRelGwqhWitnessGraphAdj : DecidableRel gwqhWitnessGraph.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((gwqhWitnessCode u v).isSome = true))

private lemma gwqhWitnessGraph_adj_iff (u v : Fin 13) :
    gwqhWitnessGraph.graph.Adj u v ↔ (gwqhWitnessCode u v).isSome = true := Iff.rfl

private lemma gwqhWitnessGraph_adjMatrix_of_code {u v : Fin 13} (c : Fin 3)
    (hc : gwqhWitnessCode u v = some c) :
    gwqhWitnessGraph.adjMatrix ℂ u v = MonoidAlgebra.single (decodeWitnessS3 c) 1 :=
  gainGraphOfCode_adjMatrix_of_code gwqhWitnessCode invCode3 decodeWitnessS3 gwqhWitnessCode_self
    gwqhWitnessCode_symm decodeWitnessS3_invCode3 (instDec := instDecidableRelGwqhWitnessGraphAdj)
    c hc

private lemma gwqhWitnessGraph_adjMatrix_of_none {u v : Fin 13} (hc : gwqhWitnessCode u v = none) :
    gwqhWitnessGraph.adjMatrix ℂ u v = 0 :=
  gainGraphOfCode_adjMatrix_of_none gwqhWitnessCode invCode3 decodeWitnessS3 gwqhWitnessCode_self
    gwqhWitnessCode_symm decodeWitnessS3_invCode3 (instDec := instDecidableRelGwqhWitnessGraphAdj)
    hc

/-- Singleton block `C₀ = {0}` for `gwqhWitnessGraph`. -/
def gwqhWitnessC₀ : Finset (Fin 13) := {0}

/-- Paired blocks `C₁ = {1..6}` and `C₂ = {7..12}` for `gwqhWitnessGraph`. -/
def gwqhWitnessC : Fin 1 → Fin 2 → Finset (Fin 13)
  | 0, 0 => {1, 2, 3, 4, 5, 6}
  | 0, 1 => {7, 8, 9, 10, 11, 12}

private lemma gwqhWitness_isVertexPartition :
    IsVertexPartition gwqhWitnessC₀ gwqhWitnessC := by
  let blk : Unit ⊕ Fin 1 × Fin 2 → Finset (Fin 13)
    | Sum.inl () => gwqhWitnessC₀
    | Sum.inr (i, a) => gwqhWitnessC i a
  refine isVertexPartition_of_eq blk ?_ (by decide) (by decide)
  rintro (u | ⟨i, a⟩)
  · cases u; simp [wqhBlockPart_inl, blk]
  · simp [wqhBlockPart_inr, blk]

private def witnessNext : Fin 13 → Fin 13
  | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 1 | 7 => 8 | 8 => 9 | 9 => 7
  | 10 => 11 | 11 => 12 | 12 => 10 | _ => 0

private def witnessPrev : Fin 13 → Fin 13
  | 1 => 6 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 9 | 8 => 7 | 9 => 8
  | 10 => 12 | 11 => 10 | 12 => 11 | _ => 0

private lemma gwqhWitnessC_ne_zero (a : Fin 2) {w : Fin 13} (hw : w ∈ gwqhWitnessC 0 a) :
    w ≠ 0 := by revert a w hw; decide

private lemma gwqhWitness_sum_cycle (a : Fin 2) {v : Fin 13} (hv : v ∈ gwqhWitnessC 0 a) :
    neighborhoodGainSum gwqhWitnessGraph (gwqhWitnessC 0 a) v =
      MonoidAlgebra.single witnessRho 1 + MonoidAlgebra.single witnessRho⁻¹ 1 := by
  have hv0 : v ≠ 0 := gwqhWitnessC_ne_zero a hv
  have hnext_mem : witnessNext v ∈ gwqhWitnessC 0 a := by revert a v hv; decide
  have hprev_mem : witnessPrev v ∈ gwqhWitnessC 0 a := by revert a v hv; decide
  have hne : witnessNext v ≠ witnessPrev v := by revert a v hv; decide
  have hc_next : gwqhWitnessCode v (witnessNext v) = some 0 := by revert a v hv; decide
  have hc_prev : gwqhWitnessCode v (witnessPrev v) = some 1 := by revert a v hv; decide
  have hc_other : ∀ v w : Fin 13, v ≠ 0 → w ≠ 0 →
      w ≠ witnessNext v → w ≠ witnessPrev v → gwqhWitnessCode v w = none := by decide
  rw [neighborhoodGainSum_def, ← Finset.add_sum_erase _ _ hnext_mem,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hprev_mem⟩)]
  have hrest : (∑ w ∈ ((gwqhWitnessC 0 a).erase (witnessNext v)).erase (witnessPrev v),
      gwqhWitnessGraph.adjMatrix ℂ v w) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwC : w ∈ gwqhWitnessC 0 a := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    exact gwqhWitnessGraph_adjMatrix_of_none
      (hc_other v w hv0 (gwqhWitnessC_ne_zero a hwC) hw.2.1 hw.1)
  rw [hrest, add_zero, gwqhWitnessGraph_adjMatrix_of_code 0 hc_next,
    gwqhWitnessGraph_adjMatrix_of_code 1 hc_prev]; rfl

private lemma gwqhWitness_sum_cross_zero {a b : Fin 2} (hab : a ≠ b) {v : Fin 13}
    (hv : v ∈ gwqhWitnessC 0 a) :
    neighborhoodGainSum gwqhWitnessGraph (gwqhWitnessC 0 b) v = 0 := by
  rw [neighborhoodGainSum_def]
  exact Finset.sum_eq_zero fun w hw ↦
    gwqhWitnessGraph_adjMatrix_of_none (by revert a b hab v w hv hw; decide)

private lemma gwqhWitness_sum_zero_C1 :
    neighborhoodGainSum gwqhWitnessGraph (gwqhWitnessC 0 0) 0 =
      (gwqhWitnessC 0 0).card • optionSingle ℂ (some witnessSigma) := by
  rw [neighborhoodGainSum_def]
  have hterm : ∀ w ∈ gwqhWitnessC 0 0,
      gwqhWitnessGraph.adjMatrix ℂ 0 w = optionSingle ℂ (some witnessSigma) :=
    fun w hw ↦ gwqhWitnessGraph_adjMatrix_of_code 2 (by revert w hw; decide)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const]

private lemma gwqhWitness_sum_zero_C2 :
    neighborhoodGainSum gwqhWitnessGraph (gwqhWitnessC 0 1) 0 =
      (gwqhWitnessC 0 1).card • optionSingle ℂ (none : Option (Equiv.Perm (Fin 3))) := by
  rw [neighborhoodGainSum_def, optionSingle_none, smul_zero]
  exact Finset.sum_eq_zero fun w hw ↦ gwqhWitnessGraph_adjMatrix_of_none (by revert w hw; decide)

/-- `(gwqhWitnessC₀, gwqhWitnessC)` is a genuine `G`-WQH partition of `gwqhWitnessGraph`. -/
theorem gwqhWitness_isGWQHPartition :
    IsGWQHPartition gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC := by
  rw [isGWQHPartition_def]
  refine ⟨gwqhWitness_isVertexPartition, fun i ↦ by fin_cases i; decide, ?_, ?_, ?_⟩
  · intro i j a b v v' hv hv'
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    by_cases hab : a = b
    · subst hab; rw [gwqhWitness_sum_cycle a hv, gwqhWitness_sum_cycle a hv']
    · rw [gwqhWitness_sum_cross_zero hab hv, gwqhWitness_sum_cross_zero hab hv']
  · intro i j v v' hv hv'
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    exact ⟨(gwqhWitness_sum_cycle 0 hv).trans (gwqhWitness_sum_cycle 1 hv').symm,
      (gwqhWitness_sum_cross_zero (by decide) hv).trans
        (gwqhWitness_sum_cross_zero (by decide) hv').symm⟩
  · rw [isWQHPartitionCond4_def]
    intro v hv i
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : v = 0 := Finset.mem_singleton.mp hv
    exact Or.inr ⟨some witnessSigma, none, Option.some_ne_none witnessSigma,
      gwqhWitness_sum_zero_C1, gwqhWitness_sum_zero_C2⟩

/-- `gwqhWitnessGraph` and its WQH switch are `G`-cospectral over `Equiv.Perm (Fin 3)`. -/
theorem gwqhWitness_areGCospectral :
    gwqhWitnessGraph.AreGCospectral (wqhSwitch gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC) :=
  areGCospectral_wqhSwitch_of_isGWQHPartition gwqhWitnessGraph gwqhWitness_isGWQHPartition

/-- Computable Boolean adjacency of
`(wqhSwitch gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC).graph`. -/
def gwqhWitnessSwitchAdj (u v : Fin 13) : Bool :=
  if u = 0 then (7 ≤ v.val ∧ v.val ≤ 12)
  else if v = 0 then (7 ≤ u.val ∧ u.val ≤ 12)
  else isWitnessCycleFwd u v ∨ isWitnessCycleFwd v u

private lemma gwqhWitnessSwitchAdj_symm :
    ∀ u v : Fin 13, gwqhWitnessSwitchAdj v u = gwqhWitnessSwitchAdj u v := by decide

private lemma gwqhWitnessSwitch_adj_iff (u v : Fin 13) :
    (wqhSwitch gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC).graph.Adj u v ↔
      gwqhWitnessSwitchAdj u v = true := by
  let Γ := gwqhWitnessGraph
  have hpart := gwqhWitness_isVertexPartition
  have hcard : ∀ i : Fin 1, (gwqhWitnessC i 0).card = (gwqhWitnessC i 1).card := fun i ↦ by
    fin_cases i; decide
  have hzero (w : Fin 13) :
      (wqhSwitch Γ 1 gwqhWitnessC₀ gwqhWitnessC).graph.Adj 0 w ↔
        gwqhWitnessSwitchAdj 0 w = true := by
    by_cases hw0 : w = 0
    · subst hw0; simp [gwqhWitnessSwitchAdj]
    · by_cases hw00 : w ∈ gwqhWitnessC 0 0
      · have hfalse : ¬ (7 ≤ w.val ∧ w.val ≤ 12) := by revert w hw00; decide
        rw [wqhSwitch_adj_iff_of_adjMatrix_eq Γ (wqhSwitch_adjMatrix_of_mem_C₀_const ℂ Γ hpart
          (hcard 0) (by decide : (0 : Fin 13) ∈ gwqhWitnessC₀) hw00
          gwqhWitness_sum_zero_C1 gwqhWitness_sum_zero_C2)]
        simp [gwqhWitnessSwitchAdj, hfalse]
      · have hw01 : w ∈ gwqhWitnessC 0 1 := by revert w hw0 hw00; decide
        have htrue : 7 ≤ w.val ∧ w.val ≤ 12 := by revert w hw01; decide
        rw [wqhSwitch_adj_iff_of_adjMatrix_eq Γ (wqhSwitch_adjMatrix_of_mem_C₀_const ℂ Γ hpart
          (hcard 0) (by decide : (0 : Fin 13) ∈ gwqhWitnessC₀) hw01
          gwqhWitness_sum_zero_C1 gwqhWitness_sum_zero_C2)]
        simp [gwqhWitnessSwitchAdj, htrue]
  by_cases hu : u = 0
  · subst hu; exact hzero v
  · by_cases hv : v = 0
    · subst hv; rw [SimpleGraph.adj_comm, gwqhWitnessSwitchAdj_symm]; exact hzero u
    · have hiff : (gwqhWitnessCode u v).isSome = true ↔
          (isWitnessCycleFwd u v ∨ isWitnessCycleFwd v u) = true := by revert u v hu hv; decide
      rw [wqhSwitch_adj_iff_of_adjMatrix_eq_self Γ (wqhSwitch_adjMatrix_of_not_mem_C₀ ℂ Γ
        (by simp [gwqhWitnessC₀, hu]) (by simp [gwqhWitnessC₀, hv])), gwqhWitnessGraph_adj_iff]
      simpa [gwqhWitnessSwitchAdj, hu, hv] using hiff

/-- `gwqhWitnessGraph` and its WQH switch are not switching isomorphic: vertex `7` in
`gwqhWitnessGraph` has degree `2` with adjacent neighbors `8` and `9`, whereas every vertex of
degree `≤ 2` in the WQH switch has non-adjacent neighbors. -/
theorem gwqhWitness_not_areSwitchingIso :
    ¬ gwqhWitnessGraph.AreSwitchingIso
      (wqhSwitch gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC) := by
  rintro ⟨e, -, -⟩
  let H₁ := gwqhWitnessGraph.graph
  let H₂ := (wqhSwitch gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC).graph
  let S : Fin 13 → Finset (Fin 13) :=
    fun v ↦ Finset.univ.filter (fun w ↦ gwqhWitnessSwitchAdj v w = true)
  have he78 : gwqhWitnessSwitchAdj (e 7) (e 8) = true :=
    (gwqhWitnessSwitch_adj_iff (e 7) (e 8)).mp
      (e.map_adj_iff.mpr (by decide : gwqhWitnessGraph.graph.Adj 7 8))
  have he79 : gwqhWitnessSwitchAdj (e 7) (e 9) = true :=
    (gwqhWitnessSwitch_adj_iff (e 7) (e 9)).mp
      (e.map_adj_iff.mpr (by decide : gwqhWitnessGraph.graph.Adj 7 9))
  have he89 : gwqhWitnessSwitchAdj (e 8) (e 9) = true :=
    (gwqhWitnessSwitch_adj_iff (e 8) (e 9)).mp
      (e.map_adj_iff.mpr (by decide : gwqhWitnessGraph.graph.Adj 8 9))
  have hnbr7 : ∀ w : Fin 13, H₁.Adj 7 w → w = 8 ∨ w = 9 := by decide
  have hsub : S (e 7) ⊆ ({e 8, e 9} : Finset (Fin 13)) := by
    intro w hw
    have hadj₂ : H₂.Adj (e 7) w :=
      (gwqhWitnessSwitch_adj_iff (e 7) w).mpr (Finset.mem_filter.mp hw).2
    have hadj₁ : H₁.Adj 7 (e.symm w) := by
      simpa [H₁, e.symm_apply_apply] using e.symm.map_adj_iff.mpr hadj₂
    rcases hnbr7 (e.symm w) hadj₁ with h | h <;> simp [← h]
  have hno_tri : ∀ v : Fin 13, (S v).card ≤ 2 → ∀ x ∈ S v, ∀ y ∈ S v,
      gwqhWitnessSwitchAdj x y = false := by decide
  have hfalse := hno_tri (e 7) ((Finset.card_le_card hsub).trans Finset.card_le_two)
    (e 8) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he78⟩)
    (e 9) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he79⟩)
  rw [he89] at hfalse
  exact Bool.noConfusion hfalse

/-- `(gwqhWitnessC₀, gwqhWitnessC)` is a nontrivial `G`-WQH partition of `gwqhWitnessGraph`. -/
theorem gwqhWitness_isNontrivialGWQHPartition :
    IsNontrivialGWQHPartition gwqhWitnessGraph 1 gwqhWitnessC₀ gwqhWitnessC :=
  ⟨gwqhWitness_isGWQHPartition, gwqhWitness_not_areSwitchingIso⟩

end Papers.arxiv_2304_03555
