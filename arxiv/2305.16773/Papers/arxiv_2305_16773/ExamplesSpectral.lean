module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Compression
public import Papers.arxiv_2305_16773.ZeroSpectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectral Examples

Concrete spectral computations for *Geometric and spectral analysis on weighted digraphs*
(`arXiv:2305.16773v1`):

1. Example `\label{exa:spec_par}` (1) (`specParG1`): 5-vertex digraph `G₁` with `L⁻` matrix,
   source `{0}`, sinks `{1, 2}`, `{3, 4}`, characteristic polynomial `X ^ 2 * (X - 2) ^ 3`,
   spectrum `{0, 2}`, and compression characteristic polynomials and spectra on `{0}`, `{1, 2}`,
   `{3, 4}`.
2. Example `\label{exa:spec_par}` (2) (`specParG2`): 8-vertex digraph `G₂` with `L⁻` matrix,
   source `{0, 1, 2}`, sinks `{3, 4, 5}`, `{6, 7}`, characteristic polynomial, spectrum,
   multiplicity-2 eigenvalue `0`, and block compression characteristic polynomials and spectra.
3. Example `\label{exa:ef_l_d_est}` (`efEstExa`): 7-vertex digraph with `L⁺` and `L⁻` matrices,
   exact characteristic polynomials, `-1 ∉ σ(L⁺)`, multiplicity-2 eigenvalue `1 ∈ σ(L⁺)`, and
   source/sink counts matching `0`-multiplicities `1` and `3`.

## Source correspondence

- `main.tex`:
  - `\label{exa:spec_par}` (lines 1529–1628): `specParG1`, `specParG2`, and associated results.
  - `\label{exa:ef_l_d_est}` (lines 1750–1803): `efEstExa` and associated results.
-/

public section

namespace Papers.arxiv_2305_16773

open Finset Polynomial WeightedDigraph

section PrivateHelpers

private def lapOutInt {n m : ℕ} (G : DirectedMultigraph (Fin n) (Fin m)) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun v w ↦
    if v = w then (#{a : Fin m | G.src a = v ∧ G.tgt a ≠ v} : ℤ)
    else -(#{a : Fin m | G.src a = v ∧ G.tgt a = w} : ℤ)

private def lapInInt {n m : ℕ} (G : DirectedMultigraph (Fin n) (Fin m)) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun v w ↦
    if v = w then (#{a : Fin m | G.tgt a = v ∧ G.src a ≠ v} : ℤ)
    else -(#{a : Fin m | G.src a = w ∧ G.tgt a = v} : ℤ)

private theorem ofCombinatorial_lapOutMatrix_eq_map {n m : ℕ}
    (G : DirectedMultigraph (Fin n) (Fin m)) :
    (ofCombinatorial G).lapOutMatrix = (lapOutInt G).map Int.cast := by
  ext v w
  rw [WeightedDigraph.lapOutMatrix_apply, Matrix.map_apply, lapOutInt]
  split_ifs with h
  · subst h
    have hsub : (ofCombinatorial G).outArcs {v} {v} ⊆ G.outEdges v := by
      intro a ha
      rw [WeightedDigraph.mem_outArcs, Set.mem_singleton_iff, Set.mem_singleton_iff,
        ofCombinatorial_graph] at ha
      exact (G.mem_outEdges v a).mpr ha.2
    have hsdiff : G.outEdges v \ (ofCombinatorial G).outArcs {v} {v} =
        Finset.univ.filter (fun a : Fin m ↦ G.src a = v ∧ G.tgt a ≠ v) := by
      ext a
      simp [DirectedMultigraph.mem_outEdges, WeightedDigraph.mem_outArcs]
      tauto
    have hcard : ((G.outEdges v).card : ℤ) - (((ofCombinatorial G).outArcs {v} {v}).card : ℤ) =
        (#{a : Fin m | G.src a = v ∧ G.tgt a ≠ v} : ℤ) := by
      have hle := Finset.card_le_card hsub
      rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
      omega
    have hcardC : ((G.outEdges v).card : ℂ) -
        (((ofCombinatorial G).outArcs {v} {v}).card : ℂ) =
        ((#{a : Fin m | G.src a = v ∧ G.tgt a ≠ v} : ℤ) : ℂ) := by
      exact_mod_cast hcard
    simpa [WeightedDigraph.arcMeasure_def, ofCombinatorial_mV, ofCombinatorial_mA] using hcardC
  · have hfilt : (ofCombinatorial G).outArcs {w} {v} =
        Finset.univ.filter (fun a : Fin m ↦ G.src a = v ∧ G.tgt a = w) := by
      ext a
      simp [WeightedDigraph.mem_outArcs, and_comm]
    simp [WeightedDigraph.arcMeasure_def, ofCombinatorial_mV, ofCombinatorial_mA, hfilt]

private theorem ofCombinatorial_lapInMatrix_eq_map {n m : ℕ}
    (G : DirectedMultigraph (Fin n) (Fin m)) :
    (ofCombinatorial G).lapInMatrix = (lapInInt G).map Int.cast := by
  ext v w
  rw [WeightedDigraph.lapInMatrix_apply, Matrix.map_apply, lapInInt]
  split_ifs with h
  · subst h
    have hsub : (ofCombinatorial G).inArcs {v} {v} ⊆ G.inEdges v := by
      intro a ha
      rw [WeightedDigraph.mem_inArcs, Set.mem_singleton_iff, Set.mem_singleton_iff,
        ofCombinatorial_graph] at ha
      exact (G.mem_inEdges v a).mpr ha.2
    have hsdiff : G.inEdges v \ (ofCombinatorial G).inArcs {v} {v} =
        Finset.univ.filter (fun a : Fin m ↦ G.tgt a = v ∧ G.src a ≠ v) := by
      ext a
      simp [DirectedMultigraph.mem_inEdges, WeightedDigraph.mem_inArcs]
      tauto
    have hcard : ((G.inEdges v).card : ℤ) - (((ofCombinatorial G).inArcs {v} {v}).card : ℤ) =
        (#{a : Fin m | G.tgt a = v ∧ G.src a ≠ v} : ℤ) := by
      have hle := Finset.card_le_card hsub
      rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
      omega
    have hcardC : ((G.inEdges v).card : ℂ) -
        (((ofCombinatorial G).inArcs {v} {v}).card : ℂ) =
        ((#{a : Fin m | G.tgt a = v ∧ G.src a ≠ v} : ℤ) : ℂ) := by
      exact_mod_cast hcard
    simpa [WeightedDigraph.arcMeasure_def, ofCombinatorial_mV, ofCombinatorial_mA] using hcardC
  · have hfilt : (ofCombinatorial G).inArcs {w} {v} =
        Finset.univ.filter (fun a : Fin m ↦ G.src a = w ∧ G.tgt a = v) := by
      ext a
      simp [WeightedDigraph.mem_inArcs]
    simp [WeightedDigraph.arcMeasure_def, ofCombinatorial_mV, ofCombinatorial_mA, hfilt]

private theorem ofCombinatorial_reaches_of_arc {V A : Type*} {G : DirectedMultigraph V A}
    {u v : V} (a : A) (hs : G.src a = u) (ht : G.tgt a = v) :
    (ofCombinatorial G).Reaches u v :=
  (ofCombinatorial G).reaches_of_arc a (by simp [hs]) (by simp [ht])

private theorem charpoly_fin_one {R : Type*} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) :
    M.charpoly = X - C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]

private theorem charpoly_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) - C (M 0 1) * C (M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne M _ _ (by decide),
    Matrix.charmatrix_apply_ne M _ _ (by decide)]
  ring

private theorem charpoly_fin_three_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly =
      (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) -
        (X - C (M 0 0)) * C (M 1 2) * C (M 2 1) -
        C (M 0 1) * C (M 1 0) * (X - C (M 2 2)) -
        C (M 0 1) * C (M 1 2) * C (M 2 0) -
        C (M 0 2) * C (M 1 0) * C (M 2 1) -
        C (M 0 2) * (X - C (M 1 1)) * C (M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne M (0 : Fin 3) 1 (by decide),
    Matrix.charmatrix_apply_ne M (0 : Fin 3) 2 (by decide),
    Matrix.charmatrix_apply_ne M (1 : Fin 3) 0 (by decide),
    Matrix.charmatrix_apply_ne M (1 : Fin 3) 2 (by decide),
    Matrix.charmatrix_apply_ne M (2 : Fin 3) 0 (by decide),
    Matrix.charmatrix_apply_ne M (2 : Fin 3) 1 (by decide)]
  ring

private theorem charpoly_compress_eq_submatrix {V A : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    (K : G.vertexSpace →ₗ[ℂ] G.vertexSpace) (e : U ≃ Fin d) :
    (WeightedL2.compress G.mV G.mV_pos U K).charpoly =
      ((LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
          (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis K).submatrix
        (fun i : Fin d ↦ (e.symm i).1) (fun j : Fin d ↦ (e.symm j).1)).charpoly := by
  classical
  rw [← LinearMap.charpoly_toMatrix _
      (WeightedL2.onb (m := fun u : U ↦ G.mV u.1) (hm := fun u ↦ G.mV_pos u.1)).toBasis,
    WeightedL2.toMatrix_onb_compress, ← Matrix.charpoly_reindex e]
  congr 1

private theorem mem_of_closed_in_of_reaches {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    (hclosed : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) {u v : V} (hv : v ∈ U)
    (hreach : G.Reaches u v) : u ∈ U := by
  rw [WeightedDigraph.reaches_iff] at hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | @head x y hxy _ ih =>
    obtain ⟨a, rfl, rfl⟩ := (G.adjDigraph_adj x y).mp hxy
    exact hclosed a ih

private theorem mem_of_closed_out_of_reaches {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    (hclosed : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) {u v : V} (hu : u ∈ U)
    (hreach : G.Reaches u v) : v ∈ U := by
  rw [WeightedDigraph.reaches_iff] at hreach
  induction hreach with
  | refl => exact hu
  | @tail x y _ hxy ih =>
    obtain ⟨a, rfl, rfl⟩ := (G.adjDigraph_adj x y).mp hxy
    exact hclosed a ih

private theorem isSourceSCC_of_closed_in {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    {u₀ : V} (hu₀ : u₀ ∈ U) (hclosed : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U)
    (hmut : ∀ u ∈ U, G.Reaches u₀ u ∧ G.Reaches u u₀) : G.IsSourceSCC U := by
  refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC u₀, ?_⟩, hclosed⟩
  ext v
  simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff]
  exact ⟨fun hv ↦ mem_of_closed_in_of_reaches hclosed hu₀ hv.1,
    fun hv ↦ ⟨(hmut v hv).2, (hmut v hv).1⟩⟩

private theorem isSinkSCC_of_closed_out {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    {u₀ : V} (hu₀ : u₀ ∈ U) (hclosed : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U)
    (hmut : ∀ u ∈ U, G.Reaches u₀ u ∧ G.Reaches u u₀) : G.IsSinkSCC U := by
  refine WeightedDigraph.isSourceSCC_reverse_iff.mp ?_
  refine isSourceSCC_of_closed_in hu₀ (fun a ha ↦ ?_) (fun u hu ↦ ?_)
  · simpa only [WeightedDigraph.reverse_src, WeightedDigraph.reverse_tgt] using
      hclosed a (by simpa only [WeightedDigraph.reverse_tgt] using ha)
  · simp only [WeightedDigraph.reaches_reverse_iff]
    exact ⟨(hmut u hu).2, (hmut u hu).1⟩

end PrivateHelpers

/-! ### 1. Spectral Partition Example `G₁` (`\label{exa:spec_par}` (1)) -/

section SpecParG1

/-- 5-vertex combinatorial digraph `G₁` from Example `exa:spec_par` (1), with arcs
`0→1, 1→2, 2→1, 0→3, 3→4, 4→3`. -/
def specParG1 : DirectedMultigraph (Fin 5) (Fin 6) where
  src := ![0, 1, 2, 0, 3, 4]
  tgt := ![1, 2, 1, 3, 4, 3]

theorem specParG1_def :
    specParG1 = ⟨![0, 1, 2, 0, 3, 4], ![1, 2, 1, 3, 4, 3]⟩ := by
  rw [specParG1]

private theorem specParG1_lapOutInt :
    lapOutInt specParG1 =
      !![ 2, -1,  0, -1,  0;
          0,  1, -1,  0,  0;
          0, -1,  1,  0,  0;
          0,  0,  0,  1, -1;
          0,  0,  0, -1,  1] := by
  decide

/-- Exact out-Laplacian matrix `L⁻_{G₁}` matching Figure `fig:exa:spec_par_1_1`. -/
theorem specParG1_lapOutMatrix :
    (ofCombinatorial specParG1).lapOutMatrix =
      !![ 2, -1,  0, -1,  0;
          0,  1, -1,  0,  0;
          0, -1,  1,  0,  0;
          0,  0,  0,  1, -1;
          0,  0,  0, -1,  1] := by
  rw [ofCombinatorial_lapOutMatrix_eq_map, specParG1_lapOutInt]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `G₁` has unique source `{0}`. -/
theorem specParG1_isSourceSCC_iff (F : Set (Fin 5)) :
    (ofCombinatorial specParG1).IsSourceSCC F ↔ F = {0} := by
  let G := ofCombinatorial specParG1
  have h0_src : G.IsSourceSCC {0} := by
    refine isSourceSCC_of_closed_in (u₀ := 0) rfl (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [specParG1, G] at ha ⊢
    · subst hu; exact ⟨G.reaches_refl 0, G.reaches_refl 0⟩
  have h0_reach : ∀ v : Fin 5, G.Reaches 0 v := by
    intro v
    have h01 : G.Reaches 0 1 := ofCombinatorial_reaches_of_arc 0 rfl rfl
    have h12 : G.Reaches 1 2 := ofCombinatorial_reaches_of_arc 1 rfl rfl
    have h03 : G.Reaches 0 3 := ofCombinatorial_reaches_of_arc 3 rfl rfl
    have h34 : G.Reaches 3 4 := ofCombinatorial_reaches_of_arc 4 rfl rfl
    fin_cases v
    · exact G.reaches_refl 0
    · exact h01
    · exact G.reaches_trans h01 h12
    · exact h03
    · exact G.reaches_trans h03 h34
  constructor
  · intro hF
    obtain ⟨v, hv⟩ := hF.nonempty
    have h0F : (0 : Fin 5) ∈ F := hF.mem_of_reaches hv (h0_reach v)
    by_contra hne
    exact Set.disjoint_left.mp (hF.disjoint_of_ne h0_src hne) h0F rfl
  · rintro rfl; exact h0_src

/-- `G₁` has exact sinks `{1, 2}` and `{3, 4}`. -/
theorem specParG1_isSinkSCC_iff (S : Set (Fin 5)) :
    (ofCombinatorial specParG1).IsSinkSCC S ↔ S = {1, 2} ∨ S = {3, 4} := by
  let G := ofCombinatorial specParG1
  have h12 : G.Reaches 1 2 := ofCombinatorial_reaches_of_arc 1 rfl rfl
  have h21 : G.Reaches 2 1 := ofCombinatorial_reaches_of_arc 2 rfl rfl
  have h34 : G.Reaches 3 4 := ofCombinatorial_reaches_of_arc 4 rfl rfl
  have h43 : G.Reaches 4 3 := ofCombinatorial_reaches_of_arc 5 rfl rfl
  have hS1 : G.IsSinkSCC {1, 2} := by
    refine isSinkSCC_of_closed_out (u₀ := 1) (by simp) (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [specParG1, G] at ha ⊢
    · rcases hu with rfl | rfl
      · exact ⟨G.reaches_refl 1, G.reaches_refl 1⟩
      · exact ⟨h12, h21⟩
  have hS2 : G.IsSinkSCC {3, 4} := by
    refine isSinkSCC_of_closed_out (u₀ := 3) (by simp) (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [specParG1, G] at ha ⊢
    · rcases hu with rfl | rfl
      · exact ⟨G.reaches_refl 3, G.reaches_refl 3⟩
      · exact ⟨h34, h43⟩
  constructor
  · intro hS
    obtain ⟨v, hv⟩ := hS.nonempty
    fin_cases v
    · have h1S : (1 : Fin 5) ∈ S := hS.mem_of_reaches hv (ofCombinatorial_reaches_of_arc 0 rfl rfl)
      left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) h1S (by simp)
    · left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) hv (by simp)
    · left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) hv (by simp)
    · right; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) hv (by simp)
    · right; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) hv (by simp)
  · rintro (rfl | rfl) <;> assumption

/-- Characteristic polynomial of `L⁻_{G₁}` equals `X ^ 2 * (X - 2) ^ 3`. -/
theorem specParG1_charpoly_lapOut :
    (ofCombinatorial specParG1).lapOut.charpoly = X ^ 2 * (X - 2) ^ 3 := by
  let b : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]
  have htri : (ofCombinatorial specParG1).lapOutMatrix.BlockTriangular b := by
    intro i j hij
    rw [specParG1_lapOutMatrix]
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have himg : Finset.univ.image b = Finset.univ := by decide
  let e0 : {i : Fin 5 // b i = 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e1 : {i : Fin 5 // b i = 1} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 1 then 0 else 1
      invFun := ![⟨1, rfl⟩, ⟨2, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e2 : {i : Fin 5 // b i = 2} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 3 then 0 else 1
      invFun := ![⟨3, rfl⟩, ⟨4, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hb0 : ((ofCombinatorial specParG1).lapOutMatrix.toSquareBlock b 0).charpoly = X - 2 := by
    rw [← Matrix.charpoly_reindex e0, charpoly_fin_one]
    have h00 : ((ofCombinatorial specParG1).lapOutMatrix.toSquareBlock b 0).reindex e0 e0 0 0 =
        (2 : ℂ) := by
      change (ofCombinatorial specParG1).lapOutMatrix 0 0 = 2
      rw [specParG1_lapOutMatrix]; simp
    rw [h00, map_ofNat]
  have hb1 : ((ofCombinatorial specParG1).lapOutMatrix.toSquareBlock b 1).charpoly =
      X * (X - 2) := by
    rw [← Matrix.charpoly_reindex e1, charpoly_fin_two]
    have hM : ((ofCombinatorial specParG1).lapOutMatrix.toSquareBlock b 1).reindex e1 e1 =
        !![1, -1; -1, 1] := by
      ext i j
      change (ofCombinatorial specParG1).lapOutMatrix (e1.symm i).1 (e1.symm j).1 = _
      rw [specParG1_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e1]
    rw [hM]; simp; ring
  have hb2 : ((ofCombinatorial specParG1).lapOutMatrix.toSquareBlock b 2).charpoly =
      X * (X - 2) := by
    rw [← Matrix.charpoly_reindex e2, charpoly_fin_two]
    have hM : ((ofCombinatorial specParG1).lapOutMatrix.toSquareBlock b 2).reindex e2 e2 =
        !![1, -1; -1, 1] := by
      ext i j
      change (ofCombinatorial specParG1).lapOutMatrix (e2.symm i).1 (e2.symm j).1 = _
      rw [specParG1_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e2]
    rw [hM]; simp; ring
  rw [← LinearMap.charpoly_toMatrix _ WeightedL2.onb.toBasis, ← WeightedDigraph.lapOutMatrix_def,
    htri.charpoly, himg, Fin.prod_univ_three, hb0, hb1, hb2]
  ring

/-- Spectrum of `L⁻_{G₁}` equals `{0, 2}`. -/
theorem specParG1_spectrum_lapOut :
    spectrum ℂ (ofCombinatorial specParG1).lapOut = {0, 2} := by
  ext μ
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, specParG1_charpoly_lapOut, IsRoot.def,
    eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_ofNat, mul_eq_zero,
    pow_eq_zero_iff (by norm_num), pow_eq_zero_iff (by norm_num), sub_eq_zero]
  simp

/-- Characteristic polynomials of the compressions of `L⁻_{G₁}` to `F = {0}`, `S₁ = {1, 2}`,
and `S₂ = {3, 4}` (with the induced-subdigraph identification on the sinks). -/
theorem specParG1_compress_charpoly :
    let G := ofCombinatorial specParG1
    (WeightedL2.compress G.mV G.mV_pos ({0} : Set (Fin 5)) G.lapOut).charpoly = X - 2 ∧
    (WeightedL2.compress G.mV G.mV_pos ({1, 2} : Set (Fin 5)) G.lapOut).charpoly = X * (X - 2) ∧
    (WeightedL2.compress G.mV G.mV_pos ({3, 4} : Set (Fin 5)) G.lapOut).charpoly = X * (X - 2) ∧
    (G.induce ({1, 2} : Set (Fin 5))).lapOut.charpoly = X * (X - 2) ∧
    (G.induce ({3, 4} : Set (Fin 5))).lapOut.charpoly = X * (X - 2) := by
  classical
  let G := ofCombinatorial specParG1
  let eF : ({0} : Set (Fin 5)) ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun ⟨i, hi⟩ ↦ by simp only [Set.mem_singleton_iff] at hi; subst hi; rfl
      right_inv := fun j ↦ by fin_cases j; rfl }
  let eS1 : ({1, 2} : Set (Fin 5)) ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 1 then 0 else 1
      invFun := ![⟨1, by simp⟩, ⟨2, by simp⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let eS2 : ({3, 4} : Set (Fin 5)) ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 3 then 0 else 1
      invFun := ![⟨3, by simp⟩, ⟨4, by simp⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hcF : (WeightedL2.compress G.mV G.mV_pos ({0} : Set (Fin 5)) G.lapOut).charpoly =
      X - 2 := by
    rw [charpoly_compress_eq_submatrix G {0} G.lapOut eF, ← WeightedDigraph.lapOutMatrix_def,
      charpoly_fin_one]
    have h00 : (G.lapOutMatrix.submatrix (fun i : Fin 1 ↦ (eF.symm i).1)
        (fun j : Fin 1 ↦ (eF.symm j).1)) 0 0 = 2 := by
      change G.lapOutMatrix 0 0 = 2
      rw [show G = ofCombinatorial specParG1 from rfl, specParG1_lapOutMatrix]; simp
    rw [h00, map_ofNat]
  have hcS1 : (WeightedL2.compress G.mV G.mV_pos ({1, 2} : Set (Fin 5)) G.lapOut).charpoly =
      X * (X - 2) := by
    rw [charpoly_compress_eq_submatrix G {1, 2} G.lapOut eS1,
      ← WeightedDigraph.lapOutMatrix_def, charpoly_fin_two]
    have hM : G.lapOutMatrix.submatrix (fun i : Fin 2 ↦ (eS1.symm i).1)
        (fun j : Fin 2 ↦ (eS1.symm j).1) = !![1, -1; -1, 1] := by
      ext i j
      change G.lapOutMatrix (eS1.symm i).1 (eS1.symm j).1 = _
      rw [show G = ofCombinatorial specParG1 from rfl, specParG1_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [eS1]
    rw [hM]; simp; ring
  have hcS2 : (WeightedL2.compress G.mV G.mV_pos ({3, 4} : Set (Fin 5)) G.lapOut).charpoly =
      X * (X - 2) := by
    rw [charpoly_compress_eq_submatrix G {3, 4} G.lapOut eS2,
      ← WeightedDigraph.lapOutMatrix_def, charpoly_fin_two]
    have hM : G.lapOutMatrix.submatrix (fun i : Fin 2 ↦ (eS2.symm i).1)
        (fun j : Fin 2 ↦ (eS2.symm j).1) = !![1, -1; -1, 1] := by
      ext i j
      change G.lapOutMatrix (eS2.symm i).1 (eS2.symm j).1 = _
      rw [show G = ofCombinatorial specParG1 from rfl, specParG1_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [eS2]
    rw [hM]; simp; ring
  have hiS1 : (G.induce ({1, 2} : Set (Fin 5))).lapOut.charpoly = X * (X - 2) := by
    have hS : G.IsSinkSCC {1, 2} := (specParG1_isSinkSCC_iff {1, 2}).mpr (.inl rfl)
    rw [← hcS1, hS.compress_lapOut_eq_induce]
    exact (LinearEquiv.charpoly_conj (G.induceVertexEquiv {1, 2}).toLinearEquiv
      (G.induce {1, 2}).lapOut).symm
  have hiS2 : (G.induce ({3, 4} : Set (Fin 5))).lapOut.charpoly = X * (X - 2) := by
    have hS : G.IsSinkSCC {3, 4} := (specParG1_isSinkSCC_iff {3, 4}).mpr (.inr rfl)
    rw [← hcS2, hS.compress_lapOut_eq_induce]
    exact (LinearEquiv.charpoly_conj (G.induceVertexEquiv {3, 4}).toLinearEquiv
      (G.induce {3, 4}).lapOut).symm
  exact ⟨hcF, hcS1, hcS2, hiS1, hiS2⟩

/-- Spectra of the compressions of `L⁻_{G₁}` to `F = {0}`, `S₁ = {1, 2}`, and `S₂ = {3, 4}`
in Example `exa:spec_par` (1). -/
theorem specParG1_compress_spectrum :
    let G := ofCombinatorial specParG1
    spectrum ℂ (WeightedL2.compress G.mV G.mV_pos ({0} : Set (Fin 5)) G.lapOut) = {2} ∧
    spectrum ℂ (WeightedL2.compress G.mV G.mV_pos ({1, 2} : Set (Fin 5)) G.lapOut) = {0, 2} ∧
    spectrum ℂ (WeightedL2.compress G.mV G.mV_pos ({3, 4} : Set (Fin 5)) G.lapOut) = {0, 2} := by
  intro G
  obtain ⟨hcF, hcS1, hcS2, -, -⟩ := specParG1_compress_charpoly
  refine ⟨?_, ?_, ?_⟩
  · ext μ
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, hcF, IsRoot.def, eval_sub, eval_X, eval_ofNat,
      sub_eq_zero, Set.mem_singleton_iff]
  · ext μ
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, hcS1, IsRoot.def, eval_mul, eval_X, eval_sub,
      eval_X, eval_ofNat]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext μ
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, hcS2, IsRoot.def, eval_mul, eval_X, eval_sub,
      eval_X, eval_ofNat]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

end SpecParG1

/-! ### 2. Spectral Partition Example `G₂` (`\label{exa:spec_par}` (2)) -/

section SpecParG2

/-- 8-vertex combinatorial digraph `G₂` from Example `exa:spec_par` (2), with 13 arcs
`4→3, 3→5, 5→4, 0→4, 2→3, 0→1, 1→2, 0→2, 2→0, 1→6, 2→7, 6→7, 7→6`. -/
def specParG2 : DirectedMultigraph (Fin 8) (Fin 13) where
  src := ![4, 3, 5, 0, 2, 0, 1, 0, 2, 1, 2, 6, 7]
  tgt := ![3, 5, 4, 4, 3, 1, 2, 2, 0, 6, 7, 7, 6]

theorem specParG2_def :
    specParG2 =
      ⟨![4, 3, 5, 0, 2, 0, 1, 0, 2, 1, 2, 6, 7],
       ![3, 5, 4, 4, 3, 1, 2, 2, 0, 6, 7, 7, 6]⟩ := by
  rw [specParG2]

private theorem specParG2_lapOutInt :
    lapOutInt specParG2 =
      !![ 3, -1, -1,  0, -1,  0,  0,  0;
          0,  2, -1,  0,  0,  0, -1,  0;
         -1,  0,  3, -1,  0,  0,  0, -1;
          0,  0,  0,  1,  0, -1,  0,  0;
          0,  0,  0, -1,  1,  0,  0,  0;
          0,  0,  0,  0, -1,  1,  0,  0;
          0,  0,  0,  0,  0,  0,  1, -1;
          0,  0,  0,  0,  0,  0, -1,  1] := by
  decide

/-- Exact out-Laplacian matrix `L⁻_{G₂}` matching Figure `fig:exa:spec_par_1_2`. -/
theorem specParG2_lapOutMatrix :
    (ofCombinatorial specParG2).lapOutMatrix =
      !![ 3, -1, -1,  0, -1,  0,  0,  0;
          0,  2, -1,  0,  0,  0, -1,  0;
         -1,  0,  3, -1,  0,  0,  0, -1;
          0,  0,  0,  1,  0, -1,  0,  0;
          0,  0,  0, -1,  1,  0,  0,  0;
          0,  0,  0,  0, -1,  1,  0,  0;
          0,  0,  0,  0,  0,  0,  1, -1;
          0,  0,  0,  0,  0,  0, -1,  1] := by
  rw [ofCombinatorial_lapOutMatrix_eq_map, specParG2_lapOutInt]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `G₂` has unique source `{0, 1, 2}`. -/
theorem specParG2_isSourceSCC_iff (F : Set (Fin 8)) :
    (ofCombinatorial specParG2).IsSourceSCC F ↔ F = {0, 1, 2} := by
  let G := ofCombinatorial specParG2
  have h01 : G.Reaches 0 1 := ofCombinatorial_reaches_of_arc 5 rfl rfl
  have h12 : G.Reaches 1 2 := ofCombinatorial_reaches_of_arc 6 rfl rfl
  have h20 : G.Reaches 2 0 := ofCombinatorial_reaches_of_arc 8 rfl rfl
  have hF0 : G.IsSourceSCC {0, 1, 2} := by
    refine isSourceSCC_of_closed_in (u₀ := 0) (by simp) (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [specParG2, G] at ha ⊢
    · rcases hu with rfl | rfl | rfl
      · exact ⟨G.reaches_refl 0, G.reaches_refl 0⟩
      · exact ⟨h01, G.reaches_trans h12 h20⟩
      · exact ⟨G.reaches_trans h01 h12, h20⟩
  have h0_reach : ∀ v : Fin 8, G.Reaches 0 v := by
    intro v
    have h04 : G.Reaches 0 4 := ofCombinatorial_reaches_of_arc 3 rfl rfl
    have h43 : G.Reaches 4 3 := ofCombinatorial_reaches_of_arc 0 rfl rfl
    have h35 : G.Reaches 3 5 := ofCombinatorial_reaches_of_arc 1 rfl rfl
    have h16 : G.Reaches 1 6 := ofCombinatorial_reaches_of_arc 9 rfl rfl
    have h27 : G.Reaches 2 7 := ofCombinatorial_reaches_of_arc 10 rfl rfl
    fin_cases v
    · exact G.reaches_refl 0
    · exact h01
    · exact G.reaches_trans h01 h12
    · exact G.reaches_trans h04 h43
    · exact h04
    · exact G.reaches_trans h04 (G.reaches_trans h43 h35)
    · exact G.reaches_trans h01 h16
    · exact G.reaches_trans (G.reaches_trans h01 h12) h27
  constructor
  · intro hF
    obtain ⟨v, hv⟩ := hF.nonempty
    have h0F : (0 : Fin 8) ∈ F := hF.mem_of_reaches hv (h0_reach v)
    by_contra hne
    exact Set.disjoint_left.mp (hF.disjoint_of_ne hF0 hne) h0F (by simp)
  · rintro rfl; exact hF0

/-- `G₂` has exact sinks `{3, 4, 5}` and `{6, 7}`. -/
theorem specParG2_isSinkSCC_iff (S : Set (Fin 8)) :
    (ofCombinatorial specParG2).IsSinkSCC S ↔ S = {3, 4, 5} ∨ S = {6, 7} := by
  let G := ofCombinatorial specParG2
  have h35 : G.Reaches 3 5 := ofCombinatorial_reaches_of_arc 1 rfl rfl
  have h54 : G.Reaches 5 4 := ofCombinatorial_reaches_of_arc 2 rfl rfl
  have h43 : G.Reaches 4 3 := ofCombinatorial_reaches_of_arc 0 rfl rfl
  have h67 : G.Reaches 6 7 := ofCombinatorial_reaches_of_arc 11 rfl rfl
  have h76 : G.Reaches 7 6 := ofCombinatorial_reaches_of_arc 12 rfl rfl
  have hS1 : G.IsSinkSCC {3, 4, 5} := by
    refine isSinkSCC_of_closed_out (u₀ := 3) (by simp) (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [specParG2, G] at ha ⊢
    · rcases hu with rfl | rfl | rfl
      · exact ⟨G.reaches_refl 3, G.reaches_refl 3⟩
      · exact ⟨G.reaches_trans h35 h54, h43⟩
      · exact ⟨h35, G.reaches_trans h54 h43⟩
  have hS2 : G.IsSinkSCC {6, 7} := by
    refine isSinkSCC_of_closed_out (u₀ := 6) (by simp) (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [specParG2, G] at ha ⊢
    · rcases hu with rfl | rfl
      · exact ⟨G.reaches_refl 6, G.reaches_refl 6⟩
      · exact ⟨h67, h76⟩
  constructor
  · intro hS
    obtain ⟨v, hv⟩ := hS.nonempty
    fin_cases v
    · have h4S : (4 : Fin 8) ∈ S := hS.mem_of_reaches hv (ofCombinatorial_reaches_of_arc 3 rfl rfl)
      left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) h4S (by simp)
    · have h6S : (6 : Fin 8) ∈ S := hS.mem_of_reaches hv (ofCombinatorial_reaches_of_arc 9 rfl rfl)
      right; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) h6S (by simp)
    · have h3S : (3 : Fin 8) ∈ S := hS.mem_of_reaches hv (ofCombinatorial_reaches_of_arc 4 rfl rfl)
      left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) h3S (by simp)
    · left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) hv (by simp)
    · left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) hv (by simp)
    · left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) hv (by simp)
    · right; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) hv (by simp)
    · right; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) hv (by simp)
  · rintro (rfl | rfl) <;> assumption

/-- Block characteristic polynomials and full `L⁻_{G₂}` characteristic polynomial in
Example `exa:spec_par` (2). -/
theorem specParG2_compress_charpoly :
    let G := ofCombinatorial specParG2
    (WeightedL2.compress G.mV G.mV_pos ({0, 1, 2} : Set (Fin 8)) G.lapOut).charpoly =
      (X - 3) * (X ^ 2 - 5 * X + 5) ∧
    (WeightedL2.compress G.mV G.mV_pos ({3, 4, 5} : Set (Fin 8)) G.lapOut).charpoly =
      X * (X ^ 2 - 3 * X + 3) ∧
    (WeightedL2.compress G.mV G.mV_pos ({6, 7} : Set (Fin 8)) G.lapOut).charpoly = X * (X - 2) := by
  classical
  let G := ofCombinatorial specParG2
  let eF : ({0, 1, 2} : Set (Fin 8)) ≃ Fin 3 :=
    { toFun := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2
      invFun := ![⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let eS1 : ({3, 4, 5} : Set (Fin 8)) ≃ Fin 3 :=
    { toFun := fun i ↦ if i.1 = 3 then 0 else if i.1 = 4 then 1 else 2
      invFun := ![⟨3, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let eS2 : ({6, 7} : Set (Fin 8)) ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 6 then 0 else 1
      invFun := ![⟨6, by simp⟩, ⟨7, by simp⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hcF :
      (WeightedL2.compress G.mV G.mV_pos ({0, 1, 2} : Set (Fin 8)) G.lapOut).charpoly =
        (X - 3) * (X ^ 2 - 5 * X + 5) := by
    rw [charpoly_compress_eq_submatrix G {0, 1, 2} G.lapOut eF,
      ← WeightedDigraph.lapOutMatrix_def, charpoly_fin_three_eq]
    have hM : G.lapOutMatrix.submatrix (fun i : Fin 3 ↦ (eF.symm i).1)
        (fun j : Fin 3 ↦ (eF.symm j).1) = !![3, -1, -1; 0, 2, -1; -1, 0, 3] := by
      ext i j
      change G.lapOutMatrix (eF.symm i).1 (eF.symm j).1 = _
      rw [show G = ofCombinatorial specParG2 from rfl, specParG2_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [eF]
    rw [hM]; simp [map_ofNat]; ring
  have hcS1 :
      (WeightedL2.compress G.mV G.mV_pos ({3, 4, 5} : Set (Fin 8)) G.lapOut).charpoly =
        X * (X ^ 2 - 3 * X + 3) := by
    rw [charpoly_compress_eq_submatrix G {3, 4, 5} G.lapOut eS1,
      ← WeightedDigraph.lapOutMatrix_def, charpoly_fin_three_eq]
    have hM : G.lapOutMatrix.submatrix (fun i : Fin 3 ↦ (eS1.symm i).1)
        (fun j : Fin 3 ↦ (eS1.symm j).1) = !![1, 0, -1; -1, 1, 0; 0, -1, 1] := by
      ext i j
      change G.lapOutMatrix (eS1.symm i).1 (eS1.symm j).1 = _
      rw [show G = ofCombinatorial specParG2 from rfl, specParG2_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [eS1]
    rw [hM]; simp; ring
  have hcS2 :
      (WeightedL2.compress G.mV G.mV_pos ({6, 7} : Set (Fin 8)) G.lapOut).charpoly =
        X * (X - 2) := by
    rw [charpoly_compress_eq_submatrix G {6, 7} G.lapOut eS2,
      ← WeightedDigraph.lapOutMatrix_def, charpoly_fin_two]
    have hM : G.lapOutMatrix.submatrix (fun i : Fin 2 ↦ (eS2.symm i).1)
        (fun j : Fin 2 ↦ (eS2.symm j).1) = !![1, -1; -1, 1] := by
      ext i j
      change G.lapOutMatrix (eS2.symm i).1 (eS2.symm j).1 = _
      rw [show G = ofCombinatorial specParG2 from rfl, specParG2_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [eS2]
    rw [hM]; simp; ring
  exact ⟨hcF, hcS1, hcS2⟩

/-- Characteristic polynomial of `L⁻_{G₂}` equals
`X ^ 2 * (X - 3) * (X - 2) * (X ^ 2 - 5 * X + 5) * (X ^ 2 - 3 * X + 3)`. -/
theorem specParG2_charpoly_lapOut :
    (ofCombinatorial specParG2).lapOut.charpoly =
      X ^ 2 * (X - 3) * (X - 2) * (X ^ 2 - 5 * X + 5) * (X ^ 2 - 3 * X + 3) := by
  let b : Fin 8 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2]
  have htri : (ofCombinatorial specParG2).lapOutMatrix.BlockTriangular b := by
    intro i j hij
    rw [specParG2_lapOutMatrix]
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have himg : Finset.univ.image b = Finset.univ := by decide
  let e0 : {i : Fin 8 // b i = 0} ≃ Fin 3 :=
    { toFun := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2
      invFun := ![⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e1 : {i : Fin 8 // b i = 1} ≃ Fin 3 :=
    { toFun := fun i ↦ if i.1 = 3 then 0 else if i.1 = 4 then 1 else 2
      invFun := ![⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e2 : {i : Fin 8 // b i = 2} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 6 then 0 else 1
      invFun := ![⟨6, rfl⟩, ⟨7, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hb0 : ((ofCombinatorial specParG2).lapOutMatrix.toSquareBlock b 0).charpoly =
      (X - 3) * (X ^ 2 - 5 * X + 5) := by
    rw [← Matrix.charpoly_reindex e0, charpoly_fin_three_eq]
    have hM : ((ofCombinatorial specParG2).lapOutMatrix.toSquareBlock b 0).reindex e0 e0 =
        !![3, -1, -1; 0, 2, -1; -1, 0, 3] := by
      ext i j
      change (ofCombinatorial specParG2).lapOutMatrix (e0.symm i).1 (e0.symm j).1 = _
      rw [specParG2_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e0]
    rw [hM]; simp [map_ofNat]; ring
  have hb1 : ((ofCombinatorial specParG2).lapOutMatrix.toSquareBlock b 1).charpoly =
      X * (X ^ 2 - 3 * X + 3) := by
    rw [← Matrix.charpoly_reindex e1, charpoly_fin_three_eq]
    have hM : ((ofCombinatorial specParG2).lapOutMatrix.toSquareBlock b 1).reindex e1 e1 =
        !![1, 0, -1; -1, 1, 0; 0, -1, 1] := by
      ext i j
      change (ofCombinatorial specParG2).lapOutMatrix (e1.symm i).1 (e1.symm j).1 = _
      rw [specParG2_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e1]
    rw [hM]; simp; ring
  have hb2 : ((ofCombinatorial specParG2).lapOutMatrix.toSquareBlock b 2).charpoly =
      X * (X - 2) := by
    rw [← Matrix.charpoly_reindex e2, charpoly_fin_two]
    have hM : ((ofCombinatorial specParG2).lapOutMatrix.toSquareBlock b 2).reindex e2 e2 =
        !![1, -1; -1, 1] := by
      ext i j
      change (ofCombinatorial specParG2).lapOutMatrix (e2.symm i).1 (e2.symm j).1 = _
      rw [specParG2_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e2]
    rw [hM]; simp; ring
  rw [← LinearMap.charpoly_toMatrix _ WeightedL2.onb.toBasis, ← WeightedDigraph.lapOutMatrix_def,
    htri.charpoly, himg, Fin.prod_univ_three, hb0, hb1, hb2]
  ring

/-- Eigenvalue `0` of `L⁻_{G₂}` has algebraic multiplicity `2` (confirming the two sinks
`{3, 4, 5}` and `{6, 7}`, whereas the source text wrote `{0, 2, 3, ...}` as a set without
repeating `0`). -/
theorem specParG2_rootMultiplicity_zero_lapOut :
    (ofCombinatorial specParG2).lapOut.charpoly.rootMultiplicity 0 = 2 := by
  rw [WeightedDigraph.charpoly_rootMultiplicity_zero_lapOut]
  have hset : {S : Set (Fin 8) | (ofCombinatorial specParG2).IsSinkSCC S} =
      {{3, 4, 5}, {6, 7}} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      specParG2_isSinkSCC_iff]
  have hne : ({3, 4, 5} : Set (Fin 8)) ≠ {6, 7} := fun h ↦ by
    have : (3 : Fin 8) ∈ ({6, 7} : Set (Fin 8)) := by rw [← h]; simp
    simp at this
  rw [hset, Set.ncard_pair hne]

private theorem quad_five_eq (μ : ℂ) :
    μ ^ 2 - 5 * μ + 5 =
      (μ - ((5 + Real.sqrt 5) / 2 : ℂ)) * (μ - ((5 - Real.sqrt 5) / 2 : ℂ)) := by
  have hprod : ((5 + Real.sqrt 5) / 2 : ℂ) * ((5 - Real.sqrt 5) / 2 : ℂ) = 5 := by
    have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    calc
      ((5 + Real.sqrt 5) / 2 : ℂ) * ((5 - Real.sqrt 5) / 2 : ℂ)
        = (25 - (Real.sqrt 5 : ℂ) ^ 2) / 4 := by ring
      _ = (25 - 5) / 4 := by rw [h5]
      _ = 5 := by norm_num
  have hsum : ((5 + Real.sqrt 5) / 2 : ℂ) + ((5 - Real.sqrt 5) / 2 : ℂ) = 5 := by ring
  calc
    μ ^ 2 - 5 * μ + 5
      = μ ^ 2 - (((5 + Real.sqrt 5) / 2 : ℂ) + ((5 - Real.sqrt 5) / 2 : ℂ)) * μ +
          ((5 + Real.sqrt 5) / 2 : ℂ) * ((5 - Real.sqrt 5) / 2 : ℂ) := by
          rw [hsum, hprod]
    _ = (μ - ((5 + Real.sqrt 5) / 2 : ℂ)) * (μ - ((5 - Real.sqrt 5) / 2 : ℂ)) := by ring

private theorem quad_three_eq (μ : ℂ) :
    μ ^ 2 - 3 * μ + 3 =
      (μ - (((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) *
        (μ - (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2)) := by
  have hprod :
      (((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
        (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2) = 3 := by
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc
      (((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2)
        = (9 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
      _ = (9 - (-1) * 3) / 4 := by rw [Complex.I_sq, h3]
      _ = 3 := by norm_num
  have hsum :
      (((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2) +
        (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2) = 3 := by ring
  calc
    μ ^ 2 - 3 * μ + 3
      = μ ^ 2 -
          ((((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2) +
            (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2)) * μ +
          (((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
            (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2) := by
          rw [hsum, hprod]
    _ = (μ - (((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) *
          (μ - (((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2)) := by ring

/-- Spectra of the block compressions of `L⁻_{G₂}` to `F = {0, 1, 2}`, `S₁ = {3, 4, 5}`, and
`S₂ = {6, 7}` in Example `exa:spec_par` (2). -/
theorem specParG2_compress_spectrum :
    let G := ofCombinatorial specParG2
    spectrum ℂ (WeightedL2.compress G.mV G.mV_pos ({0, 1, 2} : Set (Fin 8)) G.lapOut) =
      {3, ((5 + Real.sqrt 5) / 2 : ℂ), ((5 - Real.sqrt 5) / 2 : ℂ)} ∧
    spectrum ℂ (WeightedL2.compress G.mV G.mV_pos ({3, 4, 5} : Set (Fin 8)) G.lapOut) =
      {0, ((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2,
        ((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2} ∧
    spectrum ℂ (WeightedL2.compress G.mV G.mV_pos ({6, 7} : Set (Fin 8)) G.lapOut) = {0, 2} := by
  intro G
  obtain ⟨hcF, hcS1, hcS2⟩ := specParG2_compress_charpoly
  refine ⟨?_, ?_, ?_⟩
  · ext μ
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, hcF, IsRoot.def, eval_mul, eval_sub, eval_X,
      eval_ofNat, eval_add, eval_sub, eval_pow, eval_mul, eval_ofNat, eval_X, quad_five_eq]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext μ
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, hcS1, IsRoot.def, eval_mul, eval_X, eval_add,
      eval_sub, eval_pow, eval_mul, eval_ofNat, eval_X, quad_three_eq]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext μ
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, hcS2, IsRoot.def, eval_mul, eval_X, eval_sub,
      eval_X, eval_ofNat]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Spectrum of `L⁻_{G₂}` in Example `exa:spec_par` (2). -/
theorem specParG2_spectrum_lapOut :
    spectrum ℂ (ofCombinatorial specParG2).lapOut =
      {0, 2, 3, ((5 + Real.sqrt 5) / 2 : ℂ), ((5 - Real.sqrt 5) / 2 : ℂ),
        ((3 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2,
        ((3 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) / 2} := by
  ext μ
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, specParG2_charpoly_lapOut, IsRoot.def]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_ofNat]
  rw [quad_five_eq, quad_three_eq]
  simp only [mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0), sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  rw [or_left_comm (a := μ = 3) (b := μ = 2)]

end SpecParG2

/-! ### 3. Zero-Multiplicity and Spectrum Example -/

section EfEstExa

/-- 7-vertex combinatorial digraph from Example `exa:ef_l_d_est`, with arcs
`0→1, 0→2, 0→6, 2→4, 2→3, 3→2, 5→6, 6→5`. -/
def efEstExa : DirectedMultigraph (Fin 7) (Fin 8) where
  src := ![0, 0, 0, 2, 2, 3, 5, 6]
  tgt := ![1, 2, 6, 4, 3, 2, 6, 5]

theorem efEstExa_def :
    efEstExa = ⟨![0, 0, 0, 2, 2, 3, 5, 6], ![1, 2, 6, 4, 3, 2, 6, 5]⟩ := by
  rw [efEstExa]

private theorem efEstExa_lapInInt :
    lapInInt efEstExa =
      !![ 0,  0,  0,  0,  0,  0,  0;
         -1,  1,  0,  0,  0,  0,  0;
         -1,  0,  2, -1,  0,  0,  0;
          0,  0, -1,  1,  0,  0,  0;
          0,  0, -1,  0,  1,  0,  0;
          0,  0,  0,  0,  0,  1, -1;
         -1,  0,  0,  0,  0, -1,  2] := by
  decide

private theorem efEstExa_lapOutInt :
    lapOutInt efEstExa =
      !![ 3, -1, -1,  0,  0,  0, -1;
          0,  0,  0,  0,  0,  0,  0;
          0,  0,  2, -1, -1,  0,  0;
          0,  0, -1,  1,  0,  0,  0;
          0,  0,  0,  0,  0,  0,  0;
          0,  0,  0,  0,  0,  1, -1;
          0,  0,  0,  0,  0, -1,  1] := by
  decide

/-- Exact in-Laplacian matrix `L⁺` matching Figure `exa:ef_l_d_est:fig`. -/
theorem efEstExa_lapInMatrix :
    (ofCombinatorial efEstExa).lapInMatrix =
      !![ 0,  0,  0,  0,  0,  0,  0;
         -1,  1,  0,  0,  0,  0,  0;
         -1,  0,  2, -1,  0,  0,  0;
          0,  0, -1,  1,  0,  0,  0;
          0,  0, -1,  0,  1,  0,  0;
          0,  0,  0,  0,  0,  1, -1;
         -1,  0,  0,  0,  0, -1,  2] := by
  rw [ofCombinatorial_lapInMatrix_eq_map, efEstExa_lapInInt]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact out-Laplacian matrix `L⁻` matching Figure `exa:ef_l_d_est:fig`. -/
theorem efEstExa_lapOutMatrix :
    (ofCombinatorial efEstExa).lapOutMatrix =
      !![ 3, -1, -1,  0,  0,  0, -1;
          0,  0,  0,  0,  0,  0,  0;
          0,  0,  2, -1, -1,  0,  0;
          0,  0, -1,  1,  0,  0,  0;
          0,  0,  0,  0,  0,  0,  0;
          0,  0,  0,  0,  0,  1, -1;
          0,  0,  0,  0,  0, -1,  1] := by
  rw [ofCombinatorial_lapOutMatrix_eq_map, efEstExa_lapOutInt]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Example `exa:ef_l_d_est` has unique source `{0}`. -/
theorem efEstExa_isSourceSCC_iff (F : Set (Fin 7)) :
    (ofCombinatorial efEstExa).IsSourceSCC F ↔ F = {0} := by
  let G := ofCombinatorial efEstExa
  have hF0 : G.IsSourceSCC {0} := by
    refine isSourceSCC_of_closed_in (u₀ := 0) rfl (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [efEstExa, G] at ha ⊢
    · subst hu; exact ⟨G.reaches_refl 0, G.reaches_refl 0⟩
  have h0_reach : ∀ v : Fin 7, G.Reaches 0 v := by
    intro v
    have h01 : G.Reaches 0 1 := ofCombinatorial_reaches_of_arc 0 rfl rfl
    have h02 : G.Reaches 0 2 := ofCombinatorial_reaches_of_arc 1 rfl rfl
    have h06 : G.Reaches 0 6 := ofCombinatorial_reaches_of_arc 2 rfl rfl
    have h24 : G.Reaches 2 4 := ofCombinatorial_reaches_of_arc 3 rfl rfl
    have h23 : G.Reaches 2 3 := ofCombinatorial_reaches_of_arc 4 rfl rfl
    have h65 : G.Reaches 6 5 := ofCombinatorial_reaches_of_arc 7 rfl rfl
    fin_cases v
    · exact G.reaches_refl 0
    · exact h01
    · exact h02
    · exact G.reaches_trans h02 h23
    · exact G.reaches_trans h02 h24
    · exact G.reaches_trans h06 h65
    · exact h06
  constructor
  · intro hF
    obtain ⟨v, hv⟩ := hF.nonempty
    have h0F : (0 : Fin 7) ∈ F := hF.mem_of_reaches hv (h0_reach v)
    by_contra hne
    exact Set.disjoint_left.mp (hF.disjoint_of_ne hF0 hne) h0F rfl
  · rintro rfl; exact hF0

/-- Example `exa:ef_l_d_est` has exact three sinks `{1}`, `{4}`, and `{5, 6}`. -/
theorem efEstExa_isSinkSCC_iff (S : Set (Fin 7)) :
    (ofCombinatorial efEstExa).IsSinkSCC S ↔ S = {1} ∨ S = {4} ∨ S = {5, 6} := by
  let G := ofCombinatorial efEstExa
  have hS1 : G.IsSinkSCC {1} := by
    refine isSinkSCC_of_closed_out (u₀ := 1) rfl (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [efEstExa, G] at ha ⊢
    · subst hu; exact ⟨G.reaches_refl 1, G.reaches_refl 1⟩
  have hS2 : G.IsSinkSCC {4} := by
    refine isSinkSCC_of_closed_out (u₀ := 4) rfl (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [efEstExa, G] at ha ⊢
    · subst hu; exact ⟨G.reaches_refl 4, G.reaches_refl 4⟩
  have hS3 : G.IsSinkSCC {5, 6} := by
    have h56 : G.Reaches 5 6 := ofCombinatorial_reaches_of_arc 6 rfl rfl
    have h65 : G.Reaches 6 5 := ofCombinatorial_reaches_of_arc 7 rfl rfl
    refine isSinkSCC_of_closed_out (u₀ := 5) (by simp) (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [efEstExa, G] at ha ⊢
    · rcases hu with rfl | rfl
      · exact ⟨G.reaches_refl 5, G.reaches_refl 5⟩
      · exact ⟨h56, h65⟩
  constructor
  · intro hS
    obtain ⟨v, hv⟩ := hS.nonempty
    fin_cases v
    · have h1S : (1 : Fin 7) ∈ S := hS.mem_of_reaches hv (ofCombinatorial_reaches_of_arc 0 rfl rfl)
      left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) h1S rfl
    · left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS1 hne) hv rfl
    · have h4S : (4 : Fin 7) ∈ S := hS.mem_of_reaches hv (ofCombinatorial_reaches_of_arc 3 rfl rfl)
      right; left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) h4S rfl
    · have h4S : (4 : Fin 7) ∈ S :=
        hS.mem_of_reaches hv
          (G.reaches_trans (ofCombinatorial_reaches_of_arc 5 rfl rfl)
            (ofCombinatorial_reaches_of_arc 3 rfl rfl))
      right; left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) h4S rfl
    · right; left; by_contra hne; exact Set.disjoint_left.mp (hS.disjoint_of_ne hS2 hne) hv rfl
    · right; right; by_contra hne
      exact Set.disjoint_left.mp (hS.disjoint_of_ne hS3 hne) hv (by simp)
    · right; right; by_contra hne
      exact Set.disjoint_left.mp (hS.disjoint_of_ne hS3 hne) hv (by simp)
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Characteristic polynomial of `L⁺` in Example `exa:ef_l_d_est` equals
`X * (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) ^ 2`. -/
theorem efEstExa_charpoly_lapIn :
    (ofCombinatorial efEstExa).lapIn.charpoly = X * (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) ^ 2 := by
  let b : Fin 7 → Fin 5 := ![4, 3, 2, 2, 1, 0, 0]
  have htri : (ofCombinatorial efEstExa).lapInMatrix.BlockTriangular b := by
    intro i j hij
    rw [efEstExa_lapInMatrix]
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have himg : Finset.univ.image b = Finset.univ := by decide
  let e0 : {i : Fin 7 // b i = 0} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 5 then 0 else 1
      invFun := ![⟨5, rfl⟩, ⟨6, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e1 : {i : Fin 7 // b i = 1} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨4, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e2 : {i : Fin 7 // b i = 2} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 2 then 0 else 1
      invFun := ![⟨2, rfl⟩, ⟨3, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e3 : {i : Fin 7 // b i = 3} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨1, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e4 : {i : Fin 7 // b i = 4} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  have hb0 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 0).charpoly =
      X ^ 2 - 3 * X + 1 := by
    rw [← Matrix.charpoly_reindex e0, charpoly_fin_two]
    have hM : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 0).reindex e0 e0 =
        !![1, -1; -1, 2] := by
      ext i j
      change (ofCombinatorial efEstExa).lapInMatrix (e0.symm i).1 (e0.symm j).1 = _
      rw [efEstExa_lapInMatrix]
      fin_cases i <;> fin_cases j <;> simp [e0]
    rw [hM]; simp [map_ofNat]; ring
  have hb1 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 1).charpoly = X - 1 := by
    rw [← Matrix.charpoly_reindex e1, charpoly_fin_one]
    have h00 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 1).reindex e1 e1 0 0 =
        (1 : ℂ) := by
      change (ofCombinatorial efEstExa).lapInMatrix 4 4 = 1
      rw [efEstExa_lapInMatrix]; simp
    rw [h00]; norm_num
  have hb2 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 2).charpoly =
      X ^ 2 - 3 * X + 1 := by
    rw [← Matrix.charpoly_reindex e2, charpoly_fin_two]
    have hM : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 2).reindex e2 e2 =
        !![2, -1; -1, 1] := by
      ext i j
      change (ofCombinatorial efEstExa).lapInMatrix (e2.symm i).1 (e2.symm j).1 = _
      rw [efEstExa_lapInMatrix]
      fin_cases i <;> fin_cases j <;> simp [e2]
    rw [hM]; simp [map_ofNat]; ring
  have hb3 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 3).charpoly = X - 1 := by
    rw [← Matrix.charpoly_reindex e3, charpoly_fin_one]
    have h00 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 3).reindex e3 e3 0 0 =
        (1 : ℂ) := by
      change (ofCombinatorial efEstExa).lapInMatrix 1 1 = 1
      rw [efEstExa_lapInMatrix]; simp
    rw [h00]; norm_num
  have hb4 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 4).charpoly = X := by
    rw [← Matrix.charpoly_reindex e4, charpoly_fin_one]
    have h00 : ((ofCombinatorial efEstExa).lapInMatrix.toSquareBlock b 4).reindex e4 e4 0 0 =
        (0 : ℂ) := by
      change (ofCombinatorial efEstExa).lapInMatrix 0 0 = 0
      rw [efEstExa_lapInMatrix]; simp
    rw [h00]; norm_num
  rw [← LinearMap.charpoly_toMatrix _ WeightedL2.onb.toBasis, ← WeightedDigraph.lapInMatrix_def,
    htri.charpoly, himg, Fin.prod_univ_five, hb0, hb1, hb2, hb3, hb4]
  ring

/-- Characteristic polynomial of `L⁻` in Example `exa:ef_l_d_est` equals
`X ^ 3 * (X - 3) * (X - 2) * (X ^ 2 - 3 * X + 1)`. -/
theorem efEstExa_charpoly_lapOut :
    (ofCombinatorial efEstExa).lapOut.charpoly =
      X ^ 3 * (X - 3) * (X - 2) * (X ^ 2 - 3 * X + 1) := by
  let b : Fin 7 → Fin 5 := ![0, 3, 1, 1, 4, 2, 2]
  have htri : (ofCombinatorial efEstExa).lapOutMatrix.BlockTriangular b := by
    intro i j hij
    rw [efEstExa_lapOutMatrix]
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have himg : Finset.univ.image b = Finset.univ := by decide
  let e0 : {i : Fin 7 // b i = 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e1 : {i : Fin 7 // b i = 1} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 2 then 0 else 1
      invFun := ![⟨2, rfl⟩, ⟨3, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e2 : {i : Fin 7 // b i = 2} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 5 then 0 else 1
      invFun := ![⟨5, rfl⟩, ⟨6, rfl⟩]
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e3 : {i : Fin 7 // b i = 3} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨1, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e4 : {i : Fin 7 // b i = 4} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨4, rfl⟩
      left_inv := fun x ↦ by obtain ⟨i, hi⟩ := x; fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  have hb0 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 0).charpoly = X - 3 := by
    rw [← Matrix.charpoly_reindex e0, charpoly_fin_one]
    have h00 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 0).reindex e0 e0 0 0 =
        (3 : ℂ) := by
      change (ofCombinatorial efEstExa).lapOutMatrix 0 0 = 3
      rw [efEstExa_lapOutMatrix]; simp
    rw [h00, map_ofNat]
  have hb1 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 1).charpoly =
      X ^ 2 - 3 * X + 1 := by
    rw [← Matrix.charpoly_reindex e1, charpoly_fin_two]
    have hM : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 1).reindex e1 e1 =
        !![2, -1; -1, 1] := by
      ext i j
      change (ofCombinatorial efEstExa).lapOutMatrix (e1.symm i).1 (e1.symm j).1 = _
      rw [efEstExa_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e1]
    rw [hM]; simp [map_ofNat]; ring
  have hb2 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 2).charpoly =
      X * (X - 2) := by
    rw [← Matrix.charpoly_reindex e2, charpoly_fin_two]
    have hM : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 2).reindex e2 e2 =
        !![1, -1; -1, 1] := by
      ext i j
      change (ofCombinatorial efEstExa).lapOutMatrix (e2.symm i).1 (e2.symm j).1 = _
      rw [efEstExa_lapOutMatrix]
      fin_cases i <;> fin_cases j <;> simp [e2]
    rw [hM]; simp; ring
  have hb3 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 3).charpoly = X := by
    rw [← Matrix.charpoly_reindex e3, charpoly_fin_one]
    have h00 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 3).reindex e3 e3 0 0 =
        (0 : ℂ) := by
      change (ofCombinatorial efEstExa).lapOutMatrix 1 1 = 0
      rw [efEstExa_lapOutMatrix]; simp
    rw [h00]; norm_num
  have hb4 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 4).charpoly = X := by
    rw [← Matrix.charpoly_reindex e4, charpoly_fin_one]
    have h00 : ((ofCombinatorial efEstExa).lapOutMatrix.toSquareBlock b 4).reindex e4 e4 0 0 =
        (0 : ℂ) := by
      change (ofCombinatorial efEstExa).lapOutMatrix 4 4 = 0
      rw [efEstExa_lapOutMatrix]; simp
    rw [h00]; norm_num
  rw [← LinearMap.charpoly_toMatrix _ WeightedL2.onb.toBasis, ← WeightedDigraph.lapOutMatrix_def,
    htri.charpoly, himg, Fin.prod_univ_five, hb0, hb1, hb2, hb3, hb4]
  ring

/-- Spectral and multiplicity verification for Example `exa:ef_l_d_est`: `-1 ∉ σ(L⁺)`, while
`1 ∈ σ(L⁺)` with multiplicity `2` (differing from `-1` in `main.tex:1797`), and the
`0`-multiplicities equal `1` (number of sources) and `3` (number of sinks). -/
theorem efEstExa_spectrum_and_multiplicities :
    (-1 : ℂ) ∉ spectrum ℂ (ofCombinatorial efEstExa).lapIn ∧
    (1 : ℂ) ∈ spectrum ℂ (ofCombinatorial efEstExa).lapIn ∧
    (ofCombinatorial efEstExa).lapIn.charpoly.rootMultiplicity 1 = 2 ∧
    (ofCombinatorial efEstExa).lapIn.charpoly.rootMultiplicity 0 = 1 ∧
    (ofCombinatorial efEstExa).lapOut.charpoly.rootMultiplicity 0 = 3 := by
  have hnot : (-1 : ℂ) ∉ spectrum ℂ (ofCombinatorial efEstExa).lapIn := by
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, efEstExa_charpoly_lapIn, IsRoot.def]
    norm_num
  have hmem : (1 : ℂ) ∈ spectrum ℂ (ofCombinatorial efEstExa).lapIn := by
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, efEstExa_charpoly_lapIn, IsRoot.def]
    norm_num
  have hmult1 : (ofCombinatorial efEstExa).lapIn.charpoly.rootMultiplicity 1 = 2 := by
    rw [efEstExa_charpoly_lapIn]
    have hneX : (X : Polynomial ℂ) ≠ 0 := X_ne_zero
    have hne1 : ((X - 1 : Polynomial ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero 1)
    have hneQ : ((X ^ 2 - 3 * X + 1 : Polynomial ℂ) ^ 2) ≠ 0 := by
      intro h
      have h0 := congrArg (eval (0 : ℂ)) h
      simp at h0
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hneX hne1) hneQ),
      rootMultiplicity_mul (mul_ne_zero hneX hne1)]
    have hrx : (X : Polynomial ℂ).rootMultiplicity 1 = 0 :=
      rootMultiplicity_eq_zero (by simp)
    have hr1 : ((X - 1 : Polynomial ℂ) ^ 2).rootMultiplicity 1 = 2 := by
      simpa using rootMultiplicity_X_sub_C_pow (1 : ℂ) 2
    have hrq : ((X ^ 2 - 3 * X + 1 : Polynomial ℂ) ^ 2).rootMultiplicity 1 = 0 :=
      rootMultiplicity_eq_zero (by simp; norm_num)
    rw [hrx, hr1, hrq]
  have hmult0In : (ofCombinatorial efEstExa).lapIn.charpoly.rootMultiplicity 0 = 1 := by
    rw [WeightedDigraph.charpoly_rootMultiplicity_zero_lapIn]
    have hset : {F : Set (Fin 7) | (ofCombinatorial efEstExa).IsSourceSCC F} = {{0}} := by
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, efEstExa_isSourceSCC_iff]
    rw [hset, Set.ncard_singleton]
  have hmult0Out : (ofCombinatorial efEstExa).lapOut.charpoly.rootMultiplicity 0 = 3 := by
    rw [WeightedDigraph.charpoly_rootMultiplicity_zero_lapOut]
    have hset : {S : Set (Fin 7) | (ofCombinatorial efEstExa).IsSinkSCC S} =
        {{1}, {4}, {5, 6}} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        efEstExa_isSinkSCC_iff]
    have h14 : ({1} : Set (Fin 7)) ≠ {4} := fun h ↦ by
      have : (1 : Fin 7) ∈ ({4} : Set (Fin 7)) := by rw [← h]; simp
      simp at this
    have h156 : ({1} : Set (Fin 7)) ≠ {5, 6} := fun h ↦ by
      have : (1 : Fin 7) ∈ ({5, 6} : Set (Fin 7)) := by rw [← h]; simp
      simp at this
    have h456 : ({4} : Set (Fin 7)) ≠ {5, 6} := fun h ↦ by
      have : (4 : Fin 7) ∈ ({5, 6} : Set (Fin 7)) := by rw [← h]; simp
      simp at this
    rw [hset, Set.ncard_insert_of_notMem (by simp [h14, h156]), Set.ncard_pair h456]
  exact ⟨hnot, hmem, hmult1, hmult0In, hmult0Out⟩

end EfEstExa

end Papers.arxiv_2305_16773
