/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Chmutov, "Partial-dual genus
   polynomial as a weight system", arXiv:2307.15211, https://arxiv.org/abs/2307.15211, DOI:
   https://doi.org/10.46298/cm.11709. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15211/README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.ComputableGenus
public import PaperLib.Combinatorics.ChordDiagram.ConnectedSum
public import TauCeti.Combinatorics.PolygonalComplex.SingleFace
public import TauCeti.Combinatorics.PolygonalComplex.SurfaceModel

import PaperLib.Combinatorics.RibbonGraph.Contraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ribbon Graphs, Partial Duality, and Concrete Examples

This module formalizes Section 2, Subsection 2.1,
Subsection 2.2, the spanning-tree bouquet construction (`commat.tex:173`),
and the Section 3.2 sliding example (`commat.tex:242-260`) of Sergei Chmutov's
*Partial-dual genus polynomial as a weight system* (`arXiv:2307.15211`).

## Paper correspondence

* `commat.tex:77-81, 106-112`: ribbon graphs (`TauCeti.RibbonGraph`), Euler formula
  (`euler_formula_connected`, `euler_formula_surfaceGenus`), and Sliding Lemma (`sliding_lemma`).
* `commat.tex:84-92, 97-108, 165-167, 242-249, 274-275`:
  * Example (a) (`rg-ex1`, `cd-rg-ex1`): `exampleA` (`2` vertices of degrees `2` and `4`, `3`
    edges, `1` face, genus `1`) and `exampleA_chordDiagram_structure`.
  * Example (b) (`rg-ex2`): `exampleB` (`1` vertex, `2` edges, `1` face, genus `1`) and
    `partialDualGenusPoly_exampleB` (`2 + 2 * X`).
  * Example (c) (`basket`, `gr34`, `cd34ch4`): `exampleC` (`1` vertex, `3` edges, `2` faces,
    genus `1`) and `partialDualGenusPoly_exampleC` (`2 + 6 * X`).
  * Example (d) (`rg-ex3`): `exampleD` and vertex-flipped `exampleDFlipped` as closed
    non-orientable polygonal surface models (`TauCeti.SurfaceModel`) with `2` vertices, `3`
    edges, `1` hexagonal face, and Euler characteristic `0` (Klein bottle), obtained via boundary
    walks of the two half-twisted representations in `rg-ex3`.
* `commat.tex:120-154, 253-260`:
  * Step-by-step partial duality (`partialDual_step_by_step`).
  * Partial dual of Example (c) relative to the middle loop (`gr34-pd`, `cd34-pd1`):
    `exampleCPartialDual`, cellularly embedded in the sphere (`genus = 0`, `IsPlanar`).
  * Edge-sliding of Example (c) (`gr34-sl-1..2`, `cd34-sl1..5` to `cd35ch4`):
    `exampleCSlided` and explicit isomorphism `exampleCSlidedIsoCrossing` to the crossing
    three-chord bouquet `crossingThreeChordBouquet`.
* `commat.tex:173`: `exists_spanningTree_partialDual_bouquet`, showing that every connected
  finite ribbon graph has a spanning-tree edge subset whose partial dual is a connected
  one-vertex bouquet.
-/

public section

namespace Papers.arxiv_2307_15211

open PaperLib PaperLib.RibbonGraph TauCeti Equiv Equiv.Perm Finset Polynomial

universe u

/-! ### 1. General ribbon graph formulas, sliding, and partial duality -/

/-- Euler's formula for a connected orientable ribbon graph: `2 - 2g = V - E + F`. -/
theorem euler_formula_connected {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    (2 : ℤ) - 2 * (M.genus : ℤ) = (M.vertexCount : ℤ) - M.edgeCount + M.faceCount :=
  hM.two_sub_two_mul_genus.trans M.eulerChar_def

/-- Euler's formula for the total surface genus of an arbitrary finite ribbon graph:
`2 * g + (V - E + F) = 2 * c`. -/
theorem euler_formula_surfaceGenus (M : RibbonGraph.{u}) :
    2 * (M.surfaceGenus : ℤ) + ((M.vertexCount : ℤ) - M.edgeCount + M.faceCount) =
      2 * (M.componentCount : ℤ) := by
  rw [← M.eulerChar_def]
  exact M.two_mul_surfaceGenus_add_eulerChar

/-- Edge sliding preserves connectedness, combinatorial genus, and total surface genus. -/
theorem sliding_lemma (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).surfaceGenus = M.surfaceGenus ∧
      (M.slideEdge x).genus = M.genus ∧
      ((M.slideEdge x).IsConnected ↔ M.IsConnected) :=
  ⟨M.surfaceGenus_slideEdge x, M.genus_slideEdge x, M.isConnected_slideEdge_iff x⟩

/-- Partial duality relative to an edge subset can be performed one edge at a time. -/
theorem partialDual_step_by_step (M : RibbonGraph.{u}) {e : M.Edge} {A : Finset M.Edge}
    (he : e ∉ A) :
    M.partialDual (insert e A) =
      (M.partialDual A).partialDual ({e} : Finset (M.partialDual A).Edge) :=
  M.partialDual_insert_of_not_mem he

/-- The sum of the coefficients of the partial-dual genus polynomial equals `2 ^ E`. -/
theorem sum_coeffs_partialDualGenusPoly (M : RibbonGraph.{u}) :
    M.partialDualGenusPoly.eval 1 = (2 : ℤ) ^ M.edgeCount :=
  M.eval_one_partialDualGenusPoly

/-! ### 2. Helpers for small finite ribbon graphs -/

private theorem isConnected_of_fin_orbit {n : ℕ} [NeZero n]
    {rot edgeRev : Perm (Fin n)} (hpm : IsPerfectMatching edgeRev)
    (steps : Fin n → List Bool)
    (hsteps : ∀ x : Fin n,
      (steps x).foldl (fun d b ↦ if b then rot d else edgeRev d) (0 : Fin n) = x) :
    ({ D := Fin n, fintypeD := inferInstance, decidableEqD := inferInstance,
       rot := rot, edgeRev := edgeRev, isPerfectMatching_edgeRev := hpm } :
      RibbonGraph.{0}).IsConnected := by
  let M : RibbonGraph.{0} :=
    { D := Fin n, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := rot, edgeRev := edgeRev, isPerfectMatching_edgeRev := hpm }
  change M.IsConnected
  rw [M.isConnected_iff]
  have hfold : ∀ (l : List Bool) (d₀ : Fin n),
      ∃ g : M.monodromyGroup,
        g • d₀ = l.foldl (fun d b ↦ if b then rot d else edgeRev d) d₀ := by
    intro l
    induction l with
    | nil => intro d₀; exact ⟨1, one_smul _ _⟩
    | cons b bs ih =>
      intro d₀
      obtain ⟨g, hg⟩ := ih (if b then rot d₀ else edgeRev d₀)
      let s : M.monodromyGroup :=
        if b then ⟨rot, M.rot_mem_monodromyGroup⟩ else ⟨edgeRev, M.edgeRev_mem_monodromyGroup⟩
      refine ⟨g * s, ?_⟩
      rw [mul_smul]
      have hs : s • d₀ = if b then rot d₀ else edgeRev d₀ := by cases b <;> rfl
      rw [hs, hg]; rfl
  refine ⟨⟨(0 : Fin n)⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx⟩ := hfold (steps x) 0
  obtain ⟨gy, hgy⟩ := hfold (steps y) 0
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hsteps x, ← hgx, inv_smul_smul, hgy, hsteps y]

private theorem vertexCount_eq_of_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.vertexOf (reps i) = M.vertexOf x)
    (hdisj : ∀ i j : Fin k, M.vertexOf (reps i) = M.vertexOf (reps j) → i = j) :
    M.vertexCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.vertexOf (reps i)) := by
    refine ⟨hdisj, fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
    exact hcover x
  simpa [M.vertexCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem faceCount_eq_of_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.faceOf (reps i) = M.faceOf x)
    (hdisj : ∀ i j : Fin k, M.faceOf (reps i) = M.faceOf (reps j) → i = j) :
    M.faceCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.faceOf (reps i)) := by
    refine ⟨hdisj, fun f ↦ ?_⟩
    obtain ⟨x, rfl⟩ := M.faceOf_surjective f
    exact hcover x
  simpa [M.faceCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem edgeCount_eq_of_card_D (M : RibbonGraph.{0}) {e : ℕ}
    (hD : Fintype.card M.D = 2 * e) : M.edgeCount = e := by
  have h := M.two_mul_edgeCount
  omega

/-! ### 3. Concrete ribbon graph examples -/

/-- Two-vertex genus-one ribbon graph with vertex degrees two and four, three edges, and one
face. -/
@[expose] def exampleA : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5)
  edgeRev := Equiv.swap 0 3 * Equiv.swap 1 5 * Equiv.swap 2 4
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    decide

/-- The dart type of `exampleA` is `Fin 6`. -/
theorem exampleA_D : exampleA.D = Fin 6 := (rfl)

/-- `exampleA` has `2` vertices. -/
@[simp]
theorem vertexCount_exampleA : exampleA.vertexCount = 2 :=
  vertexCount_eq_of_reps exampleA (![0, 2] : Fin 2 → Fin 6) (by decide) (by decide)

/-- `exampleA` has `3` edges. -/
@[simp]
theorem edgeCount_exampleA : exampleA.edgeCount = 3 :=
  edgeCount_eq_of_card_D exampleA (Fintype.card_fin 6)

/-- `exampleA` has `1` face. -/
@[simp]
theorem faceCount_exampleA : exampleA.faceCount = 1 :=
  faceCount_eq_of_reps exampleA (![0] : Fin 1 → Fin 6) (by decide) (by decide)

/-- `exampleA` is connected. -/
@[simp]
theorem isConnected_exampleA : exampleA.IsConnected :=
  isConnected_of_fin_orbit exampleA.isPerfectMatching_edgeRev
    ![[], [true], [false, true, true, true], [false], [false, true], [false, true, true]]
    (by decide)

/-- `exampleA` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_exampleA : exampleA.eulerChar = 0 := by
  rw [exampleA.eulerChar_def, vertexCount_exampleA, edgeCount_exampleA, faceCount_exampleA]
  rfl

/-- `exampleA` has total surface genus `1`. -/
theorem surfaceGenus_exampleA : exampleA.surfaceGenus = 1 := by
  rw [exampleA.surfaceGenus_eq_genus_of_isConnected isConnected_exampleA, exampleA.genus_def,
    eulerChar_exampleA]
  rfl

/-- `exampleA` has combinatorial genus `1`. -/
@[simp]
theorem genus_exampleA : exampleA.genus = 1 := by
  rw [exampleA.genus_def, eulerChar_exampleA]
  rfl

/-- Two-circle chord-diagram vertex and edge structure of `exampleA`: one vertex circle of
degree `2`, one vertex circle of degree `4`, two edges joining the circles, and one loop on the
degree-`4` vertex alternating with those two edges. -/
theorem exampleA_chordDiagram_structure :
    exampleA.vertexOf (0 : Fin 6) = exampleA.vertexOf (1 : Fin 6) ∧
      exampleA.vertexOf (2 : Fin 6) = exampleA.vertexOf (3 : Fin 6) ∧
      exampleA.vertexOf (3 : Fin 6) = exampleA.vertexOf (4 : Fin 6) ∧
      exampleA.vertexOf (4 : Fin 6) = exampleA.vertexOf (5 : Fin 6) ∧
      exampleA.vertexOf (0 : Fin 6) ≠ exampleA.vertexOf (2 : Fin 6) ∧
      exampleA.vertexDegree (exampleA.vertexOf (0 : Fin 6)) = 2 ∧
      exampleA.vertexDegree (exampleA.vertexOf (2 : Fin 6)) = 4 ∧
      exampleA.edgeOf (0 : Fin 6) = exampleA.edgeOf (3 : Fin 6) ∧
      exampleA.edgeOf (1 : Fin 6) = exampleA.edgeOf (5 : Fin 6) ∧
      exampleA.edgeOf (2 : Fin 6) = exampleA.edgeOf (4 : Fin 6) := by
  rw [exampleA.vertexDegree_def, exampleA.vertexDegree_def]
  decide

/-- Genus-one one-vertex bouquet with two interleaved loops. -/
@[expose] def exampleB : RibbonGraph.{0} := torusBouquet

/-- Defining equation for `exampleB`. -/
theorem exampleB_def : exampleB = torusBouquet := (rfl)

/-- Perfect matching on four darts corresponding to the crossing two-chord diagram. -/
@[expose] def exampleBMatching : PerfectMatching (Fin (2 * 2)) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [isPerfectMatching_iff]; decide⟩

/-- `exampleB` coincides with the one-vertex ribbon graph of `exampleBMatching`. -/
theorem exampleB_eq_toRibbonGraph : exampleB = exampleBMatching.toRibbonGraph := by
  rfl

/-- `exampleB` has `1` vertex. -/
@[simp]
theorem vertexCount_exampleB : exampleB.vertexCount = 1 := vertexCount_torusBouquet

/-- `exampleB` has `2` edges. -/
@[simp]
theorem edgeCount_exampleB : exampleB.edgeCount = 2 := edgeCount_torusBouquet

/-- `exampleB` has `1` face. -/
@[simp]
theorem faceCount_exampleB : exampleB.faceCount = 1 := faceCount_torusBouquet

/-- `exampleB` is connected. -/
@[simp]
theorem isConnected_exampleB : exampleB.IsConnected := isConnected_torusBouquet

/-- `exampleB` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_exampleB : exampleB.eulerChar = 0 := eulerChar_torusBouquet

/-- `exampleB` has combinatorial genus `1`. -/
@[simp]
theorem genus_exampleB : exampleB.genus = 1 := genus_torusBouquet

/-- `exampleB` has total surface genus `1`. -/
theorem surfaceGenus_exampleB : exampleB.surfaceGenus = 1 := by
  rw [exampleB.surfaceGenus_eq_genus_of_isConnected isConnected_exampleB, genus_exampleB]

/-- The partial-dual genus polynomial of `exampleB` is `2 + 2 * X`. -/
theorem partialDualGenusPoly_exampleB :
    exampleB.partialDualGenusPoly = 2 + 2 * Polynomial.X := by
  have hlist : exampleB.computableGenusList (Equiv.refl (Fin 4)) = [1, 0, 0, 1] := by decide
  rw [exampleB.partialDualGenusPoly_eq_sum_computableGenusList (Equiv.refl (Fin 4)), hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one]
  ring

/-- Evaluating the partial-dual genus polynomial of `exampleB` at `1` equals `4 = 2 ^ 2`. -/
theorem eval_one_partialDualGenusPoly_exampleB :
    exampleB.partialDualGenusPoly.eval 1 = 4 := by
  rw [partialDualGenusPoly_exampleB]
  norm_num

/-- Perfect matching on six darts representing the basket chord diagram with one middle chord
crossed by two outer chords. -/
@[expose] def exampleCMatching : PerfectMatching (Fin (2 * 3)) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5, by rw [isPerfectMatching_iff]; decide⟩

/-- One-vertex genus-one basket ribbon graph with three edges and two faces. -/
@[expose] def exampleC : RibbonGraph.{0} := exampleCMatching.toRibbonGraph

/-- `exampleC` is the one-vertex ribbon graph of `exampleCMatching`. -/
theorem exampleC_eq_toRibbonGraph : exampleC = exampleCMatching.toRibbonGraph := (rfl)

/-- `exampleC` has `1` vertex. -/
@[simp]
theorem vertexCount_exampleC : exampleC.vertexCount = 1 :=
  exampleCMatching.toRibbonGraph_vertexCount (by omega)

/-- `exampleC` has `3` edges. -/
@[simp]
theorem edgeCount_exampleC : exampleC.edgeCount = 3 :=
  exampleCMatching.toRibbonGraph_edgeCount

/-- `exampleC` has `2` faces. -/
@[simp]
theorem faceCount_exampleC : exampleC.faceCount = 2 :=
  faceCount_eq_of_reps exampleC (![0, 2] : Fin 2 → Fin 6) (by decide) (by decide)

/-- `exampleC` is connected. -/
@[simp]
theorem isConnected_exampleC : exampleC.IsConnected :=
  exampleCMatching.toRibbonGraph_isConnected (by omega)

/-- `exampleC` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_exampleC : exampleC.eulerChar = 0 := by
  rw [exampleC.eulerChar_def, vertexCount_exampleC, edgeCount_exampleC, faceCount_exampleC]
  rfl

/-- `exampleC` has combinatorial genus `1`. -/
@[simp]
theorem genus_exampleC : exampleC.genus = 1 := by
  rw [exampleC.genus_def, eulerChar_exampleC]
  rfl

/-- `exampleC` has total surface genus `1`. -/
theorem surfaceGenus_exampleC : exampleC.surfaceGenus = 1 := by
  rw [exampleC.surfaceGenus_eq_genus_of_isConnected isConnected_exampleC, genus_exampleC]

/-- The partial-dual genus polynomial of `exampleC` is `2 + 6 * X`. -/
theorem partialDualGenusPoly_exampleC :
    exampleC.partialDualGenusPoly = 2 + 6 * Polynomial.X := by
  have hlist :
      exampleC.computableGenusList (Equiv.refl (Fin 6)) = [1, 1, 0, 1, 1, 0, 1, 1] := by
    decide
  rw [exampleC.partialDualGenusPoly_eq_sum_computableGenusList (Equiv.refl (Fin 6)), hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one]
  ring

/-- The chord-diagram partial-dual genus polynomial of `exampleCMatching` equals `2 + 6 * X`. -/
theorem partialDualGenusPoly_chordDiagram_exampleC :
    (Combinatorics.ChordDiagram.mk exampleCMatching).partialDualGenusPoly =
      2 + 6 * Polynomial.X := by
  rw [Combinatorics.ChordDiagram.partialDualGenusPoly_mk]
  exact partialDualGenusPoly_exampleC

/-! ### 4. Partial dual and edge-sliding of the basket ribbon graph -/

/-- Partial dual of `exampleC` relative to the middle loop `{1, 4}`. -/
@[expose] def exampleCPartialDual : RibbonGraph.{0} :=
  exampleC.partialDual {exampleC.edgeOf (1 : Fin 6)}

/-- Defining equation for `exampleCPartialDual`. -/
theorem exampleCPartialDual_def :
    exampleCPartialDual = exampleC.partialDual {exampleC.edgeOf (1 : Fin 6)} := (rfl)

/-- `exampleCPartialDual` has `2` vertices. -/
@[simp]
theorem vertexCount_exampleCPartialDual : exampleCPartialDual.vertexCount = 2 :=
  vertexCount_eq_of_reps exampleCPartialDual (![0, 1] : Fin 2 → Fin 6) (by decide) (by decide)

/-- `exampleCPartialDual` has `3` edges. -/
@[simp]
theorem edgeCount_exampleCPartialDual : exampleCPartialDual.edgeCount = 3 :=
  edgeCount_eq_of_card_D exampleCPartialDual (Fintype.card_fin 6)

/-- `exampleCPartialDual` has `3` faces. -/
@[simp]
theorem faceCount_exampleCPartialDual : exampleCPartialDual.faceCount = 3 :=
  faceCount_eq_of_reps exampleCPartialDual (![0, 2, 3] : Fin 3 → Fin 6) (by decide) (by decide)

/-- `exampleCPartialDual` is connected. -/
@[simp]
theorem isConnected_exampleCPartialDual : exampleCPartialDual.IsConnected := by
  rw [exampleCPartialDual_def, exampleC.isConnected_partialDual_iff]
  exact isConnected_exampleC

/-- `exampleCPartialDual` has Euler characteristic `2`. -/
@[simp]
theorem eulerChar_exampleCPartialDual : exampleCPartialDual.eulerChar = 2 := by
  rw [exampleCPartialDual.eulerChar_def, vertexCount_exampleCPartialDual,
    edgeCount_exampleCPartialDual, faceCount_exampleCPartialDual]
  rfl

/-- `exampleCPartialDual` has combinatorial genus `0`. -/
@[simp]
theorem genus_exampleCPartialDual : exampleCPartialDual.genus = 0 := by
  rw [exampleCPartialDual.genus_def, eulerChar_exampleCPartialDual]
  rfl

/-- `exampleCPartialDual` has total surface genus `0`. -/
theorem surfaceGenus_exampleCPartialDual : exampleCPartialDual.surfaceGenus = 0 := by
  rw [exampleCPartialDual.surfaceGenus_eq_genus_of_isConnected isConnected_exampleCPartialDual,
    genus_exampleCPartialDual]

/-- `exampleCPartialDual` is planar (cellularly embedded in a sphere). -/
@[simp]
theorem isPlanar_exampleCPartialDual : exampleCPartialDual.IsPlanar :=
  exampleCPartialDual.isPlanar_iff.mpr
    ⟨isConnected_exampleCPartialDual, genus_exampleCPartialDual⟩

/-- The two vertices of `exampleCPartialDual` partition the darts into `{0, 4, 5}` and
`{1, 2, 3}`, with all three edges joining distinct vertices. -/
theorem exampleCPartialDual_vertices :
    exampleCPartialDual.vertexOf (0 : Fin 6) = exampleCPartialDual.vertexOf (4 : Fin 6) ∧
      exampleCPartialDual.vertexOf (4 : Fin 6) = exampleCPartialDual.vertexOf (5 : Fin 6) ∧
      exampleCPartialDual.vertexOf (1 : Fin 6) = exampleCPartialDual.vertexOf (2 : Fin 6) ∧
      exampleCPartialDual.vertexOf (2 : Fin 6) = exampleCPartialDual.vertexOf (3 : Fin 6) ∧
      exampleCPartialDual.vertexOf (0 : Fin 6) ≠ exampleCPartialDual.vertexOf (1 : Fin 6) := by
  decide

/-- The crossing three-chord bouquet on six darts, with cyclic rotation `finRotate 6` and
antipodal pairing `(0 3)(1 4)(2 5)`. -/
@[expose] def crossingThreeChordBouquet : RibbonGraph.{0} := torusTriangulation1

/-- Defining equation for `crossingThreeChordBouquet`. -/
theorem crossingThreeChordBouquet_def :
    crossingThreeChordBouquet = torusTriangulation1 := (rfl)

/-- Sliding the left loop of `exampleC` along the middle loop. -/
@[expose] def exampleCSlided : RibbonGraph.{0} := exampleC.slideEdge (0 : Fin 6)

/-- Defining equation for `exampleCSlided`. -/
theorem exampleCSlided_def : exampleCSlided = exampleC.slideEdge (0 : Fin 6) := (rfl)

/-- `exampleCSlided` is connected. -/
@[simp]
theorem isConnected_exampleCSlided : exampleCSlided.IsConnected :=
  (exampleC.isConnected_slideEdge_iff (0 : Fin 6)).mpr isConnected_exampleC

/-- `exampleCSlided` has `1` vertex. -/
@[simp]
theorem vertexCount_exampleCSlided : exampleCSlided.vertexCount = 1 :=
  (exampleC.vertexCount_slideEdge_of_edgeOf_ne (x := (0 : Fin 6)) (by decide)).trans
    vertexCount_exampleC

/-- `exampleCSlided` has `3` edges. -/
@[simp]
theorem edgeCount_exampleCSlided : exampleCSlided.edgeCount = 3 :=
  edgeCount_eq_of_card_D exampleCSlided (Fintype.card_fin 6)

/-- `exampleCSlided` has `2` faces. -/
@[simp]
theorem faceCount_exampleCSlided : exampleCSlided.faceCount = 2 :=
  (exampleC.faceCount_slideEdge_of_edgeOf_ne (x := (0 : Fin 6)) (by decide)).trans
    faceCount_exampleC

/-- `exampleCSlided` has genus `1`, obtained by the Sliding Lemma. -/
@[simp]
theorem genus_exampleCSlided : exampleCSlided.genus = 1 :=
  (exampleC.genus_slideEdge (0 : Fin 6)).trans genus_exampleC

/-- Explicit ribbon-graph isomorphism from `exampleCSlided` to `crossingThreeChordBouquet`. -/
def exampleCSlidedIsoCrossing : exampleCSlided.Iso crossingThreeChordBouquet where
  dart := (Equiv.mk (![4, 0, 1, 2, 3, 5] : Fin 6 → Fin 6) ![1, 2, 3, 4, 0, 5]
    (by decide) (by decide) : Fin 6 ≃ Fin 6)
  map_rot := by intro d; revert d; decide
  map_edgeRev := by intro d; revert d; decide

/-- Sliding dart `3` of `exampleC` along the middle chord likewise produces a ribbon graph
isomorphic to `crossingThreeChordBouquet`. -/
def exampleCSlideThreeIsoCrossing :
    (exampleC.slideEdge (3 : Fin 6)).Iso crossingThreeChordBouquet where
  dart := (Equiv.mk (![0, 1, 3, 2, 4, 5] : Fin 6 → Fin 6) ![0, 1, 3, 2, 4, 5]
    (by decide) (by decide) : Fin 6 ≃ Fin 6)
  map_rot := by intro d; revert d; decide
  map_edgeRev := by intro d; revert d; decide

/-! ### 5. Non-orientable ribbon graph example -/

/-- Underlying one-skeleton of the non-orientable two-vertex ribbon graph of Example (d)
(`rg-ex3`, `commat.tex:90-92`), with one loop (edge `0`) at vertex `0` and two parallel edges
(edges `1`, `2`) between vertices `0` and `1`. -/
abbrev exampleDGraph : SerreGraph.{0, 0} where
  V := Fin 2
  E := Fin 3 × Bool
  src e := if e.1 = 0 then 0 else if e.2 then 1 else 0
  rev e := (e.1, !e.2)
  rev_rev := by intro ⟨i, b⟩; cases b <;> rfl
  rev_ne := by intro ⟨i, b⟩; cases b <;> simp

private def exampleDGeomEdgeEquiv : exampleDGraph.GeomEdge ≃ Fin 3 where
  toFun := SerreGraph.GeomEdge.lift exampleDGraph Prod.fst fun _ ↦ rfl
  invFun i := exampleDGraph.toGeomEdge (i, true)
  left_inv x := by
    obtain ⟨⟨i, b⟩, rfl⟩ := exampleDGraph.toGeomEdge_surjective x
    refine (exampleDGraph.toGeomEdge_eq_toGeomEdge_iff).2 ?_
    rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    cases b
    · exact .inr rfl
    · exact .inl rfl
  right_inv i :=
    SerreGraph.GeomEdge.lift_toGeomEdge exampleDGraph Prod.fst (fun _ ↦ rfl) (i, true)

/-- Identifying the six ribbon darts (`0, 1, 2, 3` around `V0` in cyclic order and `4, 5` around
`V1`) with darts of `exampleDGraph`: `0 ↦ (0, false)` (left loop end), `1 ↦ (1, false)` (top
parallel edge at `V0`), `2 ↦ (0, true)` (right loop end passing under edge `1`), `3 ↦ (2, false)`
(bottom parallel edge at `V0`), `4 ↦ (1, true)` (top parallel edge at `V1`), and `5 ↦ (2, true)`
(bottom parallel edge at `V1`). -/
def exampleDDartToEdge : Fin 6 → Fin 3 × Bool :=
  ![(0, false), (1, false), (0, true), (2, false), (1, true), (2, true)]

/-- Edge-reversal involution on the six ribbon darts of `rg-ex3`: loop `0 ↔ 2` and parallel
edges `1 ↔ 4`, `3 ↔ 5`. -/
def exampleDEdgeRev : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5

/-- Vertex cyclic rotation `(0 1 2 3)(4 5)` on the six darts of the right diagram of `rg-ex3`:
the two ends `0, 2` of loop `0` strictly alternate with parallel edges `1, 3` around `V0`. -/
def exampleDRot : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) * Equiv.swap 4 5

/-- Vertex cyclic rotation on the `V1`-flipped left diagram of `rg-ex3`, preserving `V0`'s
orientation `(0 1 2 3)` and inverting `V1`'s cycle `(4 5)`. -/
def exampleDFlippedRot : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) * (Equiv.swap (4 : Fin 6) 5)⁻¹

/-- Edge half-twist flags for the right diagram of `rg-ex3`: loop `0` is half-twisted while the
two parallel edges `1, 2` are untwisted. -/
def exampleDTwists : Fin 3 → Bool := ![true, false, false]

/-- Edge half-twist flags for the `V1`-flipped left diagram of `rg-ex3`: all three edges `0, 1, 2`
are half-twisted. -/
def exampleDFlippedTwists : Fin 3 → Bool := ![true, true, true]

/-- In `rg-ex3`, the right diagram has one half-twisted edge (`exampleDTwists`), whereas the
`V1`-flipped left diagram has all three edges half-twisted (`exampleDFlippedTwists`). -/
theorem exampleDTwists_ne_exampleDFlippedTwists : exampleDTwists ≠ exampleDFlippedTwists := by
  decide

/-- Vertex-disc boundary involution on ribbon corners `Fin 6 × Bool` for a local vertex
rotation `rot`: pairs `(d, true)` with `(rot d, false)`. -/
def exampleDRibbonVStep (rot : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 6 × Bool) where
  toFun p := if p.2 then (rot p.1, false) else (rot⁻¹ p.1, true)
  invFun p := if p.2 then (rot p.1, false) else (rot⁻¹ p.1, true)
  left_inv p := by rcases p with ⟨d, _ | _⟩ <;> simp
  right_inv p := by rcases p with ⟨d, _ | _⟩ <;> simp

/-- Edge-ribbon side involution on ribbon corners `Fin 6 × Bool` for edge half-twist flags `τ`:
pairs `(d, s)` with `(exampleDEdgeRev d, s)` on half-twisted edges (`τ = true`) and with
`(exampleDEdgeRev d, !s)` on untwisted edges (`τ = false`). -/
def exampleDRibbonEStep (τ : Fin 3 → Bool) : Equiv.Perm (Fin 6 × Bool) where
  toFun p := (exampleDEdgeRev p.1, if τ (exampleDDartToEdge p.1).1 then p.2 else !p.2)
  invFun p := (exampleDEdgeRev p.1, if τ (exampleDDartToEdge p.1).1 then p.2 else !p.2)
  left_inv p := by
    rcases p with ⟨d, s⟩
    have hed : (exampleDDartToEdge (exampleDEdgeRev d)).1 = (exampleDDartToEdge d).1 := by
      revert d; decide
    have hrev : exampleDEdgeRev (exampleDEdgeRev d) = d := by revert d; decide
    dsimp only
    rw [hed, hrev]
    cases τ (exampleDDartToEdge d).1 <;> simp
  right_inv p := by
    rcases p with ⟨d, s⟩
    have hed : (exampleDDartToEdge (exampleDEdgeRev d)).1 = (exampleDDartToEdge d).1 := by
      revert d; decide
    have hrev : exampleDEdgeRev (exampleDEdgeRev d) = d := by revert d; decide
    dsimp only
    rw [hed, hrev]
    cases τ (exampleDDartToEdge d).1 <;> simp

/-- Orientation-reversing flip of vertex `V1` on ribbon corner flags `Fin 6 × Bool`, toggling
corner sides on `{4, 5}` (incident to `V1`) and fixing `{0, 1, 2, 3}` (incident to `V0`). -/
def exampleDFlipV1 : Equiv.Perm (Fin 6 × Bool) where
  toFun p := (p.1, if exampleDGraph.src (exampleDDartToEdge p.1) = 1 then !p.2 else p.2)
  invFun p := (p.1, if exampleDGraph.src (exampleDDartToEdge p.1) = 1 then !p.2 else p.2)
  left_inv p := by rcases p with ⟨d, s⟩; dsimp only; split_ifs <;> simp
  right_inv p := by rcases p with ⟨d, s⟩; dsimp only; split_ifs <;> simp

/-- Directed boundary-walk step permutation for the right drawing of `rg-ex3`. -/
def exampleDBoundaryStep : Equiv.Perm (Fin 6 × Bool) :=
  exampleDRibbonVStep exampleDRot * exampleDRibbonEStep exampleDTwists

/-- Directed boundary-walk step permutation for the `V1`-flipped left drawing of `rg-ex3`. -/
def exampleDFlippedBoundaryStep : Equiv.Perm (Fin 6 × Bool) :=
  exampleDRibbonVStep exampleDFlippedRot * exampleDRibbonEStep exampleDFlippedTwists

/-- Flipping vertex `V1` via `exampleDFlipV1` conjugates the boundary-walk permutation of the
right diagram of `rg-ex3` to that of the `V1`-flipped left diagram. -/
theorem exampleD_flipV1_conj :
    exampleDFlipV1 * exampleDBoundaryStep * exampleDFlipV1 = exampleDFlippedBoundaryStep :=
  Equiv.ext fun p ↦ by revert p; decide

/-- The `12` ribbon corners of the right diagram of `rg-ex3` form a single boundary component
(`f = 1`) of length `6`. -/
theorem exampleD_single_boundary_component (p : Fin 6 × Bool) :
    ∃ k : Fin 6, p = (exampleDBoundaryStep ^ k.1) (0, false) ∨
      p = exampleDRibbonEStep exampleDTwists ((exampleDBoundaryStep ^ k.1) (0, false)) := by
  revert p
  decide

/-- The `12` ribbon corners of the `V1`-flipped left diagram of `rg-ex3` likewise form a single
boundary component (`f = 1`) of length `6`. -/
theorem exampleDFlipped_single_boundary_component (p : Fin 6 × Bool) :
    ∃ k : Fin 6, p = (exampleDFlippedBoundaryStep ^ k.1) (exampleDFlipV1 (0, false)) ∨
      p = exampleDRibbonEStep exampleDFlippedTwists
        ((exampleDFlippedBoundaryStep ^ k.1) (exampleDFlipV1 (0, false))) := by
  revert p
  decide

/-- Hexagonal face boundary word `a b c a⁻¹ b c` (`[(0, false), (1, false), (2, true), (0, true),
(1, false), (2, true)]`) obtained by capping the single boundary circle of `rg-ex3`. -/
abbrev exampleDFaceWord : List (Fin 3 × Bool) :=
  [(0, false), (1, false), (2, true), (0, true), (1, false), (2, true)]

/-- The boundary walk of the right diagram of `rg-ex3` (`exampleDBoundaryStep`) traces out
`exampleDFaceWord`. -/
theorem exampleDFaceWord_eq_boundary_trace :
    exampleDFaceWord =
      List.ofFn fun k : Fin 6 ↦ exampleDDartToEdge ((exampleDBoundaryStep ^ k.1) (0, false)).1 := by
  refine List.ext_getElem (by simp [exampleDFaceWord]) fun i hi₁ hi₂ ↦ ?_
  simp only [exampleDFaceWord, List.length_cons, List.length_nil] at hi₁
  interval_cases i <;> decide +revert

/-- The boundary walk of the `V1`-flipped left diagram of `rg-ex3` (`exampleDFlippedBoundaryStep`)
traces out the exact same hexagonal word `exampleDFaceWord`. -/
theorem exampleDFaceWord_eq_flipped_boundary_trace :
    exampleDFaceWord =
      List.ofFn fun k : Fin 6 ↦
        exampleDDartToEdge
          ((exampleDFlippedBoundaryStep ^ k.1) (exampleDFlipV1 (0, false))).1 := by
  refine List.ext_getElem (by simp [exampleDFaceWord]) fun i hi₁ hi₂ ↦ ?_
  simp only [exampleDFaceWord, List.length_cons, List.length_nil] at hi₁
  interval_cases i <;> decide +revert

/-- Hexagonal face boundary word traced directly from the `V1`-flipped left diagram of
`rg-ex3`. -/
abbrev exampleDFlippedFaceWord : List (Fin 3 × Bool) :=
  [(0, false), (1, false), (2, true), (0, true), (1, false), (2, true)]

/-- `exampleDFlippedFaceWord` coincides with `exampleDFaceWord`. -/
theorem exampleDFlippedFaceWord_eq : exampleDFlippedFaceWord = exampleDFaceWord := rfl

/-- Incidence consistency around the `6`-gon boundary word `exampleDFaceWord`. -/
theorem exampleDFaceWord_closed (i : Fin exampleDFaceWord.length) :
    exampleDGraph.tgt exampleDFaceWord[i] =
      exampleDGraph.src exampleDFaceWord[finRotate exampleDFaceWord.length i] := by
  revert i; decide

/-- Closed polygonal surface model for the non-orientable two-vertex ribbon graph of Example (d)
(`rg-ex3`, right diagram), obtained by gluing one hexagonal face-disc to its single boundary
component (`2` vertices, `3` edges, `1` face, Euler characteristic `0`, Klein bottle). -/
@[expose] def exampleD : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
    (List.cons_ne_nil _ _) exampleDFaceWord_closed
  finite_face := (inferInstance : Finite Unit)
  connected := by
    rw [exampleDGraph.connected_iff]
    refine ⟨⟨(0 : Fin 2)⟩, SerreGraph.preconnected_of_forall_nonempty_path exampleDGraph
      (0 : Fin 2) fun v ↦ ?_⟩
    fin_cases v
    · exact ⟨@Quiver.Path.nil _ exampleDGraph.toQuiver _⟩
    · exact ⟨@Quiver.Hom.toPath _ exampleDGraph.toQuiver _ _
        (exampleDGraph.dart ((1 : Fin 3), false))⟩
  hasSurfaceLink := fun v ↦ by
    fin_cases v
    · refine PolygonalComplex.hasSurfaceLink_singleFace
        (Γ := exampleDGraph) (w := exampleDFaceWord) (hw := List.cons_ne_nil _ _)
        (hclosed := exampleDFaceWord_closed) (0 : Fin 2) ((0, false) : Fin 3 × Bool) rfl
        (fun b hb ↦ ?_) (.inl fun e _ ↦ by
          rcases e with ⟨i, s⟩
          fin_cases i <;> cases s <;> decide)
      rcases b with ⟨i, s⟩
      fin_cases i <;> cases s <;> dsimp only at hb
      · exact ⟨.nil⟩
      · obtain ⟨p⟩ : Nonempty (((PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
            (List.cons_ne_nil _ _) exampleDFaceWord_closed).vertexLink 0).Path
            ⟨(1, false), rfl⟩ ⟨(0, true), rfl⟩) :=
          PolygonalComplex.nonempty_vertexLink_path_singleFace
            ⟨(0, true), rfl⟩ ⟨1, by decide⟩ rfl rfl rfl ⟨.nil⟩
        obtain ⟨q⟩ : Nonempty (((PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
            (List.cons_ne_nil _ _) exampleDFaceWord_closed).vertexLink 0).Path
            ⟨(1, false), rfl⟩ ⟨(0, false), rfl⟩) :=
          PolygonalComplex.nonempty_vertexLink_path_singleFace
            ⟨(0, false), rfl⟩ ⟨4, by decide⟩ rfl rfl rfl ⟨.nil⟩
        exact ⟨q.reverse.comp p⟩
      · obtain ⟨q⟩ : Nonempty (((PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
            (List.cons_ne_nil _ _) exampleDFaceWord_closed).vertexLink 0).Path
            ⟨(1, false), rfl⟩ ⟨(0, false), rfl⟩) :=
          PolygonalComplex.nonempty_vertexLink_path_singleFace
            ⟨(0, false), rfl⟩ ⟨4, by decide⟩ rfl rfl rfl ⟨.nil⟩
        exact ⟨q.reverse⟩
      · exact False.elim (by revert hb; decide)
      · exact PolygonalComplex.nonempty_vertexLink_path_singleFace
          ⟨(2, false), rfl⟩ ⟨0, by decide⟩ rfl rfl rfl ⟨.nil⟩
      · exact False.elim (by revert hb; decide)
    · refine PolygonalComplex.hasSurfaceLink_singleFace
        (Γ := exampleDGraph) (w := exampleDFaceWord) (hw := List.cons_ne_nil _ _)
        (hclosed := exampleDFaceWord_closed) (1 : Fin 2) ((1, true) : Fin 3 × Bool) rfl
        (fun b hb ↦ ?_) (.inl fun e _ ↦ by
          rcases e with ⟨i, s⟩
          fin_cases i <;> cases s <;> decide)
      rcases b with ⟨i, s⟩
      fin_cases i <;> cases s <;> dsimp only at hb
      · exact False.elim (by revert hb; decide)
      · exact False.elim (by revert hb; decide)
      · exact False.elim (by revert hb; decide)
      · exact ⟨.nil⟩
      · exact False.elim (by revert hb; decide)
      · obtain ⟨p⟩ : Nonempty (((PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
            (List.cons_ne_nil _ _) exampleDFaceWord_closed).vertexLink 1).Path
            ⟨(2, true), rfl⟩ ⟨(1, true), rfl⟩) :=
          PolygonalComplex.nonempty_vertexLink_path_singleFace
            ⟨(1, true), rfl⟩ ⟨2, by decide⟩ rfl rfl rfl ⟨.nil⟩
        exact ⟨p.reverse⟩

/-- Closed polygonal surface model constructed from the `V1`-flipped left diagram of `rg-ex3`,
where both parallel edges carry half-twists; combinatorially equal to `exampleD`. -/
@[expose] def exampleDFlipped : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := PolygonalComplex.singleFace exampleDGraph exampleDFlippedFaceWord
    (List.cons_ne_nil _ _) exampleDFaceWord_closed
  finite_face := (inferInstance : Finite Unit)
  connected := exampleD.connected
  hasSurfaceLink := exampleD.hasSurfaceLink

private theorem surfaceModel_eq {S₁ S₂ : SurfaceModel.{0, 0, 0}}
    (h : S₁.toPolygonalComplex = S₂.toPolygonalComplex) : S₁ = S₂ := by
  cases S₁
  cases S₂
  dsimp only at h
  subst h
  rfl

/-- Both representations in `rg-ex3` determine the exact same closed polygonal surface model. -/
theorem exampleD_eq_exampleDFlipped : exampleD = exampleDFlipped :=
  surfaceModel_eq rfl

/-- `exampleD` is not orientable, as the single hexagonal face traverses edge `(1, false)` twice
with the same orientation. -/
theorem not_isOrientable_exampleD : ¬ exampleD.IsOrientable := by
  dsimp only [exampleD]
  rw [PolygonalComplex.isOrientable_iff]
  rintro ⟨σ, hσ⟩
  have h14 := hσ ⟨(), ⟨1, by decide⟩⟩ ⟨(), ⟨4, by decide⟩⟩
    (fun hc ↦ by
      have hk := eq_of_heq (Sigma.mk.inj_iff.1 hc).2
      exact absurd (congrArg Fin.val hk) (by decide))
    (congrArg exampleDGraph.toGeomEdge
      (by rw [PolygonalComplex.outgoing_singleFace, PolygonalComplex.outgoing_singleFace]; rfl))
  cases hs : σ ()
  · rw [PolygonalComplex.orientedSide_of_eq_false _ hs,
      PolygonalComplex.orientedSide_of_eq_false _ hs,
      PolygonalComplex.outgoing_singleFace, PolygonalComplex.outgoing_singleFace] at h14
    exact exampleDGraph.rev_ne (exampleDFaceWord[4]'(by decide)) h14
  · rw [PolygonalComplex.orientedSide_of_eq_true _ hs,
      PolygonalComplex.orientedSide_of_eq_true _ hs,
      PolygonalComplex.outgoing_singleFace, PolygonalComplex.outgoing_singleFace] at h14
    exact exampleDGraph.rev_ne (exampleDFaceWord[4]'(by decide)) h14.symm

/-- `exampleD` has no boundary darts (the single face-disc caps its unique boundary circle). -/
@[simp]
theorem boundaryDarts_exampleD : exampleD.boundaryDarts = ∅ :=
  Set.eq_empty_of_forall_notMem fun e ↦
    SurfaceModel.linkDegree_eq_two_iff_notMem_boundaryDarts.1 <| by
      let C := PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
        (List.cons_ne_nil _ _) exampleDFaceWord_closed
      have h : ∀ d : C.graph.E, C.linkDegree d = 2 := fun d ↦ by
        dsimp only [C]
        rw [PolygonalComplex.linkDegree_singleFace]
        rcases d with ⟨i, s⟩
        fin_cases i <;> cases s <;> decide
      exact h e

/-- `exampleD` has Euler characteristic `0` (`2` vertices, `3` edges, `1` face — Klein bottle). -/
@[simp]
theorem eulerChar_exampleD : exampleD.eulerChar = 0 := by
  dsimp only [exampleD]
  rw [PolygonalComplex.eulerChar_singleFace, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_congr exampleDGeomEdgeEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- At vertex `0` of `exampleD`, the two ends `(0, false)` and `(0, true)` of loop `0` strictly
alternate with the parallel edges `(1, false)` and `(2, false)` in `exampleD.vertexLink 0`:
no link edge joins `(0, false)` directly to `(0, true)`, while both parallel edges link `(0, false)`
to `(0, true)`. -/
theorem exampleD_vertexLink_zero_alternating :
    (∀ d : (exampleD.vertexLink (0 : Fin 2)).E,
      ¬ (((exampleD.vertexLink (0 : Fin 2)).src d).1 = ((0, false) : Fin 3 × Bool) ∧
        ((exampleD.vertexLink (0 : Fin 2)).tgt d).1 = ((0, true) : Fin 3 × Bool))) ∧
      (∃ d : (exampleD.vertexLink (0 : Fin 2)).E,
        ((exampleD.vertexLink (0 : Fin 2)).src d).1 = ((0, false) : Fin 3 × Bool) ∧
          ((exampleD.vertexLink (0 : Fin 2)).tgt d).1 = ((1, false) : Fin 3 × Bool)) ∧
      (∃ d : (exampleD.vertexLink (0 : Fin 2)).E,
        ((exampleD.vertexLink (0 : Fin 2)).src d).1 = ((1, false) : Fin 3 × Bool) ∧
          ((exampleD.vertexLink (0 : Fin 2)).tgt d).1 = ((0, true) : Fin 3 × Bool)) ∧
      (∃ d : (exampleD.vertexLink (0 : Fin 2)).E,
        ((exampleD.vertexLink (0 : Fin 2)).src d).1 = ((0, true) : Fin 3 × Bool) ∧
          ((exampleD.vertexLink (0 : Fin 2)).tgt d).1 = ((2, false) : Fin 3 × Bool)) ∧
      (∃ d : (exampleD.vertexLink (0 : Fin 2)).E,
        ((exampleD.vertexLink (0 : Fin 2)).src d).1 = ((2, false) : Fin 3 × Bool) ∧
          ((exampleD.vertexLink (0 : Fin 2)).tgt d).1 = ((0, false) : Fin 3 × Bool)) := by
  let C := PolygonalComplex.singleFace exampleDGraph exampleDFaceWord
    (List.cons_ne_nil _ _) exampleDFaceWord_closed
  have h0 : C.cornerVertex ⟨(), ⟨0, by decide⟩⟩ = (0 : Fin 2) :=
    (C.src_outgoing _).symm.trans (by rw [PolygonalComplex.outgoing_singleFace]; rfl)
  have h1 : C.cornerVertex ⟨(), ⟨1, by decide⟩⟩ = (0 : Fin 2) :=
    (C.src_outgoing _).symm.trans (by rw [PolygonalComplex.outgoing_singleFace]; rfl)
  have h3 : C.cornerVertex ⟨(), ⟨3, by decide⟩⟩ = (0 : Fin 2) :=
    (C.src_outgoing _).symm.trans (by rw [PolygonalComplex.outgoing_singleFace]; rfl)
  have h4 : C.cornerVertex ⟨(), ⟨4, by decide⟩⟩ = (0 : Fin 2) :=
    (C.src_outgoing _).symm.trans (by rw [PolygonalComplex.outgoing_singleFace]; rfl)
  have hsrc_f (k : Fin exampleDFaceWord.length) (hk : C.cornerVertex ⟨(), k⟩ = (0 : Fin 2)) :
      ((C.vertexLink (0 : Fin 2)).src (⟨⟨(), k⟩, hk⟩, false)).1 =
        exampleDGraph.rev exampleDFaceWord[(finRotate exampleDFaceWord.length).symm k] := by
    rw [PolygonalComplex.vertexLink_src_false]
    dsimp only [C]
    rw [PolygonalComplex.incoming_singleFace]
  have hsrc_t (k : Fin exampleDFaceWord.length) (hk : C.cornerVertex ⟨(), k⟩ = (0 : Fin 2)) :
      ((C.vertexLink (0 : Fin 2)).src (⟨⟨(), k⟩, hk⟩, true)).1 = exampleDFaceWord[k] := by
    rw [PolygonalComplex.vertexLink_src_true]
    dsimp only [C]
    rw [PolygonalComplex.outgoing_singleFace]
  have htgt_f (k : Fin exampleDFaceWord.length) (hk : C.cornerVertex ⟨(), k⟩ = (0 : Fin 2)) :
      ((C.vertexLink (0 : Fin 2)).tgt (⟨⟨(), k⟩, hk⟩, false)).1 = exampleDFaceWord[k] :=
    (congrArg Subtype.val (PolygonalComplex.vertexLink_tgt C (⟨⟨(), k⟩, hk⟩, false))).trans
      (hsrc_t k hk)
  have htgt_t (k : Fin exampleDFaceWord.length) (hk : C.cornerVertex ⟨(), k⟩ = (0 : Fin 2)) :
      ((C.vertexLink (0 : Fin 2)).tgt (⟨⟨(), k⟩, hk⟩, true)).1 =
        exampleDGraph.rev exampleDFaceWord[(finRotate exampleDFaceWord.length).symm k] :=
    (congrArg Subtype.val (PolygonalComplex.vertexLink_tgt C (⟨⟨(), k⟩, hk⟩, true))).trans
      (hsrc_f k hk)
  have hC :
      (∀ d : (C.vertexLink (0 : Fin 2)).E,
        ¬ (((C.vertexLink (0 : Fin 2)).src d).1 = ((0, false) : Fin 3 × Bool) ∧
          ((C.vertexLink (0 : Fin 2)).tgt d).1 = ((0, true) : Fin 3 × Bool))) ∧
        (∃ d : (C.vertexLink (0 : Fin 2)).E,
          ((C.vertexLink (0 : Fin 2)).src d).1 = ((0, false) : Fin 3 × Bool) ∧
            ((C.vertexLink (0 : Fin 2)).tgt d).1 = ((1, false) : Fin 3 × Bool)) ∧
        (∃ d : (C.vertexLink (0 : Fin 2)).E,
          ((C.vertexLink (0 : Fin 2)).src d).1 = ((1, false) : Fin 3 × Bool) ∧
            ((C.vertexLink (0 : Fin 2)).tgt d).1 = ((0, true) : Fin 3 × Bool)) ∧
        (∃ d : (C.vertexLink (0 : Fin 2)).E,
          ((C.vertexLink (0 : Fin 2)).src d).1 = ((0, true) : Fin 3 × Bool) ∧
            ((C.vertexLink (0 : Fin 2)).tgt d).1 = ((2, false) : Fin 3 × Bool)) ∧
        (∃ d : (C.vertexLink (0 : Fin 2)).E,
          ((C.vertexLink (0 : Fin 2)).src d).1 = ((2, false) : Fin 3 × Bool) ∧
            ((C.vertexLink (0 : Fin 2)).tgt d).1 = ((0, false) : Fin 3 × Bool)) := by
    refine ⟨fun d ↦ ?_,
      ⟨⟨⟨⟨(), ⟨4, by decide⟩⟩, h4⟩, false⟩,
        (hsrc_f ⟨4, by decide⟩ h4).trans rfl, (htgt_f ⟨4, by decide⟩ h4).trans rfl⟩,
      ⟨⟨⟨⟨(), ⟨1, by decide⟩⟩, h1⟩, true⟩,
        (hsrc_t ⟨1, by decide⟩ h1).trans rfl, (htgt_t ⟨1, by decide⟩ h1).trans rfl⟩,
      ⟨⟨⟨⟨(), ⟨3, by decide⟩⟩, h3⟩, true⟩,
        (hsrc_t ⟨3, by decide⟩ h3).trans rfl, (htgt_t ⟨3, by decide⟩ h3).trans rfl⟩,
      ⟨⟨⟨⟨(), ⟨0, by decide⟩⟩, h0⟩, false⟩,
        (hsrc_f ⟨0, by decide⟩ h0).trans rfl, (htgt_f ⟨0, by decide⟩ h0).trans rfl⟩⟩
    rcases d with ⟨⟨⟨⟨⟩, k⟩, hk⟩, _ | _⟩
    · rw [hsrc_f k hk, htgt_f k hk]
      clear h0 h1 h3 h4 hk
      revert k; decide
    · rw [hsrc_t k hk, htgt_t k hk]
      clear h0 h1 h3 h4 hk
      revert k; decide
  exact hC

/-- `exampleDFlipped` is not orientable. -/
theorem not_isOrientable_exampleDFlipped : ¬ exampleDFlipped.IsOrientable := by
  rw [← exampleD_eq_exampleDFlipped]
  exact not_isOrientable_exampleD

/-- `exampleDFlipped` has no boundary darts. -/
@[simp]
theorem boundaryDarts_exampleDFlipped : exampleDFlipped.boundaryDarts = ∅ := by
  rw [← exampleD_eq_exampleDFlipped]
  exact boundaryDarts_exampleD

/-- `exampleDFlipped` has Euler characteristic `0` (`2` vertices, `3` edges, `1` face). -/
@[simp]
theorem eulerChar_exampleDFlipped : exampleDFlipped.eulerChar = 0 := by
  rw [← exampleD_eq_exampleDFlipped]
  exact eulerChar_exampleD

/-- `exampleD` and `exampleDFlipped` share the same underlying one-skeleton. -/
theorem exampleD_graph_eq : exampleD.graph = exampleDFlipped.graph := by rfl

/-! ### 6. Spanning-tree partial dual bouquet theorem -/

/-- Every connected finite ribbon graph has a spanning-tree edge subset `T` with
`T.card + 1 = M.vertexCount` whose partial dual `M.partialDual T` is a connected one-vertex
ribbon graph, and whose edge-restricted one-skeleton is connected on `M.Vertex`. -/
theorem exists_spanningTree_partialDual_bouquet {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    ∃ T : Finset M.Edge,
      T.card + 1 = M.vertexCount ∧
      (M.partialDual T).vertexCount = 1 ∧
      (M.partialDual T).IsConnected ∧
      (M.toSerreGraph.restrict {d : M.D | M.edgeOf d ∈ T}
        fun (d : M.D) (hd : d ∈ {d : M.D | M.edgeOf d ∈ T}) ↦ by
          change M.edgeOf (M.edgeRev d) ∈ T
          rw [M.edgeOf_edgeRev]
          exact hd).Connected := by
  classical
  obtain ⟨c⟩ := hM.nonempty_spanningTreeContraction
  let T : Finset M.Edge :=
    Finset.univ.filter fun e : M.Edge ↦ ∀ d : M.D, M.edgeOf d = e → c.matching d = d
  have hmatch_iff (d : M.D) : c.matching d = d ↔ M.edgeOf d ∈ T := by
    constructor
    · intro hd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun d' hd' ↦ ?_⟩
      rcases M.edgeOf_eq_edgeOf_iff.mp hd' with rfl | rfl
      · exact hd
      · rcases c.matching_apply_eq_or (M.edgeRev d) with hfix | hrev
        · exact hfix
        · rw [M.edgeRev_apply_apply] at hrev
          have hcontr : M.edgeRev d = d := by
            calc
              M.edgeRev d = c.matching (c.matching (M.edgeRev d)) :=
                (c.involutive_matching (M.edgeRev d)).symm
              _ = c.matching d := by rw [hrev]
              _ = d := hd
          exact False.elim (M.edgeRev_ne d hcontr)
    · intro hmem
      exact (Finset.mem_filter.mp hmem).2 d rfl
  have hsub_eq : M.edgeSubsetInv T = M.edgeRev * c.matching := by
    ext d
    rw [M.edgeSubsetInv_apply, Perm.mul_apply]
    by_cases hd : M.edgeOf d ∈ T
    · rw [ite_eq_left hd, (hmatch_iff d).mpr hd]
    · rw [ite_eq_right hd]
      have hne : c.matching d ≠ d := fun h ↦ hd ((hmatch_iff d).mp h)
      have hrev : c.matching d = M.edgeRev d := (c.matching_apply_eq_or d).resolve_left hne
      rw [hrev, M.edgeRev_apply_apply]
  have hrot_eq : (M.partialDual T).rot = c.rotation := by
    have hmul : M.edgeRev * c.matching * c.rotation = M.rot :=
      c.mul_matching_mul_rotation M.involutive_edgeRev
    have hstep : M.edgeSubsetInv T * M.rot = c.rotation := by
      calc
        M.edgeSubsetInv T * M.rot
          = M.edgeSubsetInv T * ((M.edgeRev * c.matching) * c.rotation) :=
              congrArg (M.edgeSubsetInv T * ·) hmul.symm
        _ = (M.edgeSubsetInv T * M.edgeSubsetInv T) * c.rotation := by
              rw [← hsub_eq, mul_assoc]
        _ = c.rotation := by rw [M.edgeSubsetInv_mul_self, one_mul]
    exact (M.rot_partialDual T).trans hstep
  have hV : (M.partialDual T).vertexCount = 1 := by
    rw [(M.partialDual T).vertexCount_eq_orbitCount]
    exact (congrArg orbitCount hrot_eq).trans c.orbitCount_rotation
  have hconn_pd : (M.partialDual T).IsConnected :=
    (M.isConnected_partialDual_iff T).mpr hM
  have hfiber (e : M.Edge) :
      (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e).card = 2 := by
    obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e
    have hset : (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = M.edgeOf d₀) =
        {d₀, M.edgeRev d₀} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, M.edgeOf_eq_edgeOf_iff]
    rw [hset, Finset.card_pair (M.edgeRev_ne d₀).symm]
  have hcard_eq : Fintype.card {d : M.D // c.matching d = d} = 2 * T.card := by
    rw [Fintype.card_subtype]
    let S_sub : Finset M.D := Finset.univ.filter fun d : M.D ↦ M.edgeOf d ∈ T
    have hfilt : (Finset.univ.filter fun d : M.D ↦ c.matching d = d) = S_sub := by
      ext d
      simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, hmatch_iff]
    rw [hfilt, Finset.card_eq_sum_card_fiberwise (f := M.edgeOf) (s := S_sub) (t := T)
      (fun d hd ↦ (Finset.mem_filter.mp hd).2)]
    have hcongr : ∑ e ∈ T, (S_sub.filter fun d : M.D ↦ M.edgeOf d = e).card =
        ∑ e ∈ T, (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e).card := by
      refine Finset.sum_congr rfl fun e he ↦ congrArg Finset.card ?_
      ext d
      simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hd
      rwa [hd]
    rw [hcongr]
    simp [hfiber, mul_comm]
  have hsplit : Fintype.card {d : M.D // c.matching d = d} +
      Fintype.card {d : M.D // c.matching d ≠ d} = Fintype.card M.D := by
    simp only [Fintype.card_subtype]
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun d : M.D ↦ c.matching d = d)
  have htwo_edge : 2 * involutionEdgeCount c.matching =
      Fintype.card {d : M.D // c.matching d ≠ d} :=
    two_mul_involutionEdgeCount c.involutive_matching
  have hadd_orb : involutionEdgeCount c.matching + orbitCount c.matching = Fintype.card M.D :=
    involutionEdgeCount_add_orbitCount c.matching
  have htwo_D : 2 * M.edgeCount = Fintype.card M.D := M.two_mul_edgeCount
  have hc_orb := c.orbitCount_matching
  rw [← M.edgeCount_eq_orbitCount, ← M.vertexCount_eq_orbitCount] at hc_orb
  have hcard : T.card + 1 = M.vertexCount := by omega
  let S : Set M.D := {d : M.D | M.edgeOf d ∈ T}
  have hS : ∀ (d : M.D), d ∈ S → M.toSerreGraph.rev d ∈ S := fun d hd ↦ by
    change M.edgeOf (M.edgeRev d) ∈ T
    rw [M.edgeOf_edgeRev]
    exact hd
  let ΓT := M.toSerreGraph.restrict S hS
  have hconn_T : ΓT.Connected := by
    obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM).1
    rw [ΓT.connected_iff]
    refine ⟨⟨M.vertexOf d₀⟩, SerreGraph.preconnected_of_forall_nonempty_path ΓT (M.vertexOf d₀)
      fun v ↦ ?_⟩
    obtain ⟨dv, rfl⟩ := M.vertexOf_surjective v
    have hsc : c.rotation.SameCycle d₀ dv := by
      have hle : orbitCount c.rotation ≤ 1 := by rw [c.orbitCount_rotation]
      exact orbitCount_le_one_iff.mp hle d₀ dv
    obtain ⟨k, hk⟩ := hsc
    have hstep (x : M.D) : Nonempty (ΓT.Path (M.vertexOf x) (M.vertexOf (c.rotation x))) := by
      have hrot_step : c.rotation x = (M.edgeSubsetInv T) (M.rot x) := by
        rw [← hrot_eq]
        rfl
      rw [hrot_step, M.edgeSubsetInv_apply]
      by_cases hx : M.edgeOf (M.rot x) ∈ T
      · rw [ite_eq_left hx]
        let arrow : Quiver.Hom (V := ΓT.V)
            (M.vertexOf x) (M.vertexOf (M.edgeRev (M.rot x))) :=
          ⟨⟨M.rot x, hx⟩, (M.toSerreGraph_src _).trans (M.vertexOf_rot x), rfl⟩
        exact ⟨arrow.toPath⟩
      · rw [ite_eq_right hx, M.vertexOf_rot]
        exact ⟨Quiver.Path.nil⟩
    have hzpow : ∀ z : ℤ,
        Nonempty (ΓT.Path (M.vertexOf d₀) (M.vertexOf ((c.rotation ^ z) d₀))) := by
      intro z
      induction z using Int.induction_on with
      | zero =>
        simpa using (⟨Quiver.Path.nil⟩ : Nonempty (ΓT.Path (M.vertexOf d₀) (M.vertexOf d₀)))
      | succ m ih =>
        obtain ⟨p⟩ := ih
        obtain ⟨q⟩ := hstep ((c.rotation ^ (m : ℤ)) d₀)
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
        exact ⟨p.comp q⟩
      | pred m ih =>
        obtain ⟨p⟩ := ih
        obtain ⟨q⟩ := hstep (c.rotation⁻¹ ((c.rotation ^ (-(m : ℤ))) d₀))
        have hq : c.rotation (c.rotation⁻¹ ((c.rotation ^ (-(m : ℤ))) d₀)) =
            (c.rotation ^ (-(m : ℤ))) d₀ := by
          simp
        rw [hq] at q
        rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
        exact ⟨p.comp q.reverse⟩
    rw [← hk]
    exact hzpow k
  exact ⟨T, hcard, hV, hconn_pd, hconn_T⟩

end Papers.arxiv_2307_15211
