module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Bumpus, Xufeng Caesar Dai, Auguste
   H. Gezalyan, Sam Munoz, Renita Santhoshkumar, Songyu Ye, David M. Mount, "Analysis of Dynamic
   Voronoi Diagrams in the Hilbert Metric", arXiv:2304.02745, https://arxiv.org/abs/2304.02745.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02745.HilbertMetric

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polygonal Hilbert Metric Formulas and Sector Geometry (`arXiv:2304.02745`)

Formalizes Section 2.3 (`main.tex:142-157`) of Bumpus et al., *"Analysis of Dynamic Voronoi
Diagrams in the Hilbert Metric"* (`arXiv:2304.02745`) on compact convex polygons `ConvexPolygon`:

## Main results

- **Incidence and non-concurrency**: `ConvexPolygon.lines_ne_smul` (no two distinct edge lines are
  proportional) and `ConvexPolygon.det_triple_lines_ne_zero` (no three distinct edge lines are
  concurrent in $\mathbb{RP}^2$).
- **Polygonal Funk and Hilbert distance formulas**: `ConvexPolygon.funkDist_of_exit_edge`,
  `ConvexPolygon.exp_funkDist_eq_sup`, `ConvexPolygon.exp_two_hilbertDist_eq_sup`,
  `ConvexPolygon.pair_ratio_le_exp_two_hilbertDist`, and `ConvexPolygon.hilbertDist_of_exit_edges`.
- **Open-edge and open-sector characterizations**: `ConvexPolygon.rayExitPoint_mem_openEdge_iff`,
  `ConvexPolygon.isOpen_openSector`, and `ConvexPolygon.openSector_subset_sector`.
-/

public section

open scoped Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section PolygonHilbertTheory

/-- No two distinct edge lines of a `ConvexPolygon` are proportional. -/
theorem ConvexPolygon.lines_ne_smul (P : ConvexPolygon) {i j : Fin P.numEdges} (hij : i ≠ j)
    (c : ℝ) : P.lines j ≠ c • P.lines i := by
  intro heq
  obtain ⟨p, hpi, hpj⟩ := P.irredundant i
  have hpos : 0 < lineEval (P.lines j) p := hpj j hij.symm
  rw [heq, lineEval_smul, hpi, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- No three distinct edge lines of a `ConvexPolygon` are concurrent in $\mathbb{RP}^2$:
their $3 \times 3$ matrix of homogeneous line covectors has nonzero determinant. -/
theorem ConvexPolygon.det_triple_lines_ne_zero (P : ConvexPolygon)
    {i j k : Fin P.numEdges} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Matrix.det ![P.lines i, P.lines j, P.lines k] ≠ 0 := by
  intro hdet
  have hdetT : (Matrix.of ![P.lines i, P.lines j, P.lines k])ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hvec_all : v 0 • P.lines i + v 1 • P.lines j + v 2 • P.lines k = 0 := by
    ext r
    have hr := congrArg (fun f : Fin 3 → ℝ ↦ f r) hv_mul
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  have hcomb : ∀ p : EuclideanSpace ℝ (Fin 2),
      v 0 * lineEval (P.lines i) p + v 1 * lineEval (P.lines j) p +
        v 2 * lineEval (P.lines k) p = 0 := by
    intro p
    have h0 := congrArg (fun l ↦ lineEval l p) hvec_all
    rw [lineEval_add, lineEval_add, lineEval_smul, lineEval_smul, lineEval_smul, lineEval_zero]
      at h0
    exact h0
  have hv0 : v 0 ≠ 0 := by
    intro hv0
    by_cases hv1 : v 1 = 0
    · have hv2 : v 2 ≠ 0 := by
        intro hv2; apply hv_ne; ext r; fin_cases r <;> assumption
      obtain ⟨q, hq⟩ := P.strictInterior_nonempty
      have h0 := hcomb q
      rw [hv0, hv1, zero_mul, zero_mul, add_zero, zero_add] at h0
      exact (mul_ne_zero hv2 (hq k).ne') h0
    · apply P.lines_ne_smul hjk.symm (-v 2 / v 1)
      ext r
      have hr := congrFun hvec_all r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hv0, zero_mul,
        zero_add] at hr ⊢
      field_simp [hv1]
      linarith
  have hv1 : v 1 ≠ 0 := by
    intro hv1
    apply P.lines_ne_smul hik.symm (-v 2 / v 0)
    ext r
    have hr := congrFun hvec_all r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hv1, zero_mul,
      add_zero] at hr ⊢
    field_simp [hv0]
    linarith
  have hv2 : v 2 ≠ 0 := by
    intro hv2
    apply P.lines_ne_smul hij.symm (-v 1 / v 0)
    ext r
    have hr := congrFun hvec_all r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hv2, zero_mul,
      add_zero] at hr ⊢
    field_simp [hv0]
    linarith
  obtain ⟨q, hq⟩ := P.strictInterior_nonempty
  obtain ⟨pi, hpi0, hpij⟩ := P.irredundant i
  obtain ⟨pj, hpj0, hpji⟩ := P.irredundant j
  obtain ⟨pk, hpk0, hpki⟩ := P.irredundant k
  have hcq := hcomb q
  have hci := hcomb pi; rw [hpi0, mul_zero, zero_add] at hci
  have hcj := hcomb pj; rw [hpj0, mul_zero, add_zero] at hcj
  have hck := hcomb pk; rw [hpk0, mul_zero, add_zero] at hck
  have hqi := hq i; have hqj := hq j; have hqk := hq k
  have hpij' := hpij j hij.symm; have hpik' := hpij k hik.symm
  have hpji' := hpji i hij; have hpjk' := hpji k hjk.symm
  have hpki' := hpki i hik; have hpkj' := hpki j hjk
  rcases lt_or_gt_of_ne hv0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hv1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hv2 with h2 | h2 <;> nlinarith

/-- Every boundary point of `P` lies on at least one edge `P.edge i`. -/
theorem ConvexPolygon.exists_edge_of_mem_frontier (P : ConvexPolygon)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier P.carrier) :
    ∃ i : Fin P.numEdges, x ∈ P.edge i := by
  rw [frontier, P.isClosed_carrier.closure_eq, P.interior_carrier_eq_strictInt] at hx
  by_contra hnone
  push Not at hnone
  apply hx.2
  rw [ConvexPolygon.mem_strictInt_iff]
  intro i
  have hge := (ConvexPolygon.mem_carrier_iff.mp hx.1) i
  exact hge.lt_of_ne' (fun h0 ↦ hnone i (ConvexPolygon.mem_edge_iff.mpr ⟨hx.1, h0⟩))

/-- For distinct `s, p ∈ P.strictInt`, the exit point `r_Ω(s, p)` lies on some edge `P.edge i`. -/
theorem ConvexPolygon.exists_edge_rayExitPoint (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt) (hsp : s ≠ p) :
    ∃ i : Fin P.numEdges, rayExitPoint P.toFullConvexBody s p ∈ P.edge i := by
  have hs' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hp' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hfr := rayExitPoint_mem_frontier P.toFullConvexBody hs' hp' hsp
  rw [P.toFullConvexBody_toSet] at hfr
  exact P.exists_edge_of_mem_frontier hfr

/-- If `rayExitPoint s p ∈ P.edge i`, then `L_i(p) < L_i(s)`,
`rayExitTime s p = L_i(s) / (L_i(s) - L_i(p))`, and `F_Ω(s, p) = log (L_i(s) / L_i(p))`. -/
theorem ConvexPolygon.funkDist_of_exit_edge (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt) (hsp : s ≠ p)
    {i : Fin P.numEdges} (hi : rayExitPoint P.toFullConvexBody s p ∈ P.edge i) :
    lineEval (P.lines i) p < lineEval (P.lines i) s ∧
    rayExitTime P.toFullConvexBody s p =
      lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p) ∧
    funkDist P.toFullConvexBody s p =
      Real.log (lineEval (P.lines i) s / lineEval (P.lines i) p) := by
  have hp' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  set r := rayExitTime P.toFullConvexBody s p
  have hr : 1 < r := one_lt_rayExitTime P.toFullConvexBody hp' hsp
  have h0 : (1 - r) * lineEval (P.lines i) s + r * lineEval (P.lines i) p = 0 := by
    have hli := (ConvexPolygon.mem_edge_iff.mp hi).2
    rw [rayExitPoint_eq_add_smul, lineEval_ray] at hli
    exact hli
  have hLs : 0 < lineEval (P.lines i) s := ConvexPolygon.mem_strictInt_iff.mp hs i
  have hLp : 0 < lineEval (P.lines i) p := ConvexPolygon.mem_strictInt_iff.mp hp i
  have hlt : lineEval (P.lines i) p < lineEval (P.lines i) s := by nlinarith
  have hr_eq : r = lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p) := by
    rw [eq_div_iff (by linarith)]
    linarith
  have hfunk : funkDist P.toFullConvexBody s p =
      Real.log (lineEval (P.lines i) s / lineEval (P.lines i) p) := by
    rw [funkDist_eq_log_rayExitTime P.toFullConvexBody hp' hsp]
    congr 1
    change r / (r - 1) = _
    rw [hr_eq]
    have hdiff : lineEval (P.lines i) s - lineEval (P.lines i) p ≠ 0 := by linarith
    field_simp [hLp.ne', hdiff]
    ring
  exact ⟨hlt, hr_eq, hfunk⟩

/-- Universal polygonal upper bound: for every edge `i` and `s, p ∈ P.strictInt`,
`L_i(s) / L_i(p) ≤ exp (F_Ω(s, p))`. -/
theorem ConvexPolygon.ratio_le_exp_funkDist (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt)
    (i : Fin P.numEdges) :
    lineEval (P.lines i) s / lineEval (P.lines i) p ≤
      Real.exp (funkDist P.toFullConvexBody s p) := by
  have hLs : 0 < lineEval (P.lines i) s := ConvexPolygon.mem_strictInt_iff.mp hs i
  have hLp : 0 < lineEval (P.lines i) p := ConvexPolygon.mem_strictInt_iff.mp hp i
  by_cases hsp : s = p
  · subst hsp
    simp [div_self hLs.ne']
  have hs' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hp' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  rw [funkDist_eq_log_rayExitTime P.toFullConvexBody hp' hsp]
  set r := rayExitTime P.toFullConvexBody s p
  have hr : 1 < r := one_lt_rayExitTime P.toFullConvexBody hp' hsp
  rw [Real.exp_log (div_pos (by linarith) (by linarith))]
  have hmem_car : rayExitPoint P.toFullConvexBody s p ∈ P.carrier := by
    simpa [P.toFullConvexBody_toSet] using rayExitPoint_mem P.toFullConvexBody hs' hsp
  have hmem : 0 ≤ lineEval (P.lines i) (rayExitPoint P.toFullConvexBody s p) :=
    ConvexPolygon.mem_carrier_iff.mp hmem_car i
  rw [rayExitPoint_eq_add_smul, lineEval_ray] at hmem
  rw [div_le_div_iff₀ hLp (by linarith)]
  nlinarith

/-- Closed-form polygonal Funk formula: for `s, p ∈ P.strictInt`,
`exp (F_Ω(s, p)) = max_i (L_i(s) / L_i(p))`. -/
theorem ConvexPolygon.exp_funkDist_eq_sup (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt) :
    Real.exp (funkDist P.toFullConvexBody s p) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := P.three_le; omega⟩⟩)
        (fun i : Fin P.numEdges ↦ lineEval (P.lines i) s / lineEval (P.lines i) p) := by
  have h0_lt : 0 < P.numEdges := by have := P.three_le; omega
  have hne : (Finset.univ : Finset (Fin P.numEdges)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, h0_lt⟩⟩
  apply le_antisymm
  · by_cases hsp : s = p
    · subst hsp
      simp only [funkDist_self, Real.exp_zero]
      have h0 := Finset.le_sup' (f := fun i : Fin P.numEdges ↦
        lineEval (P.lines i) s / lineEval (P.lines i) s)
        (Finset.mem_univ ⟨0, h0_lt⟩)
      have hpos := ConvexPolygon.mem_strictInt_iff.mp hs ⟨0, h0_lt⟩
      rw [div_self hpos.ne'] at h0
      exact h0
    · obtain ⟨i, hi⟩ := P.exists_edge_rayExitPoint hs hp hsp
      have hfi := (P.funkDist_of_exit_edge hs hp hsp hi).2.2
      have hLs := ConvexPolygon.mem_strictInt_iff.mp hs i
      have hLp := ConvexPolygon.mem_strictInt_iff.mp hp i
      rw [hfi, Real.exp_log (div_pos hLs hLp)]
      exact Finset.le_sup' (f := fun j : Fin P.numEdges ↦
        lineEval (P.lines j) s / lineEval (P.lines j) p) (Finset.mem_univ i)
  · exact Finset.sup'_le hne _ fun i _ ↦ P.ratio_le_exp_funkDist hs hp i

/-- Closed-form polygonal Hilbert distance formula: for `s, p ∈ P.strictInt`,
`exp (2 * H_Ω(s, p)) = (max_i L_i(s) / L_i(p)) * (max_j L_j(p) / L_j(s))`. -/
theorem ConvexPolygon.exp_two_hilbertDist_eq_sup (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt) :
    Real.exp (2 * hilbertDist P.toFullConvexBody s p) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := P.three_le; omega⟩⟩)
        (fun i : Fin P.numEdges ↦ lineEval (P.lines i) s / lineEval (P.lines i) p) *
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := P.three_le; omega⟩⟩)
        (fun j : Fin P.numEdges ↦ lineEval (P.lines j) p / lineEval (P.lines j) s) := by
  have hs' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hp' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  rw [hilbertDist_eq_half_funk P.toFullConvexBody hs' hp',
    show 2 * ((1 / 2 : ℝ) * (funkDist P.toFullConvexBody s p + funkDist P.toFullConvexBody p s)) =
      funkDist P.toFullConvexBody s p + funkDist P.toFullConvexBody p s by ring,
    Real.exp_add, P.exp_funkDist_eq_sup hs hp, P.exp_funkDist_eq_sup hp hs]

/-- Pairwise ratio upper bound for polygonal Hilbert distance: for all edges `i, j` and
`s, p ∈ P.strictInt`, `(L_i(s) * L_j(p)) / (L_i(p) * L_j(s)) ≤ exp (2 * H_Ω(s, p))`. -/
theorem ConvexPolygon.pair_ratio_le_exp_two_hilbertDist (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt)
    (i j : Fin P.numEdges) :
    (lineEval (P.lines i) s * lineEval (P.lines j) p) /
        (lineEval (P.lines i) p * lineEval (P.lines j) s) ≤
      Real.exp (2 * hilbertDist P.toFullConvexBody s p) := by
  have hLs := ConvexPolygon.mem_strictInt_iff.mp hs
  have hLp := ConvexPolygon.mem_strictInt_iff.mp hp
  rw [P.exp_two_hilbertDist_eq_sup hs hp, ← div_mul_div_comm]
  exact mul_le_mul
    (Finset.le_sup' (f := fun k : Fin P.numEdges ↦
      lineEval (P.lines k) s / lineEval (P.lines k) p) (Finset.mem_univ i))
    (Finset.le_sup' (f := fun k : Fin P.numEdges ↦
      lineEval (P.lines k) p / lineEval (P.lines k) s) (Finset.mem_univ j))
    (div_nonneg (hLp j).le (hLs j).le)
    (le_trans (div_nonneg (hLs i).le (hLp i).le)
      (Finset.le_sup' (f := fun k : Fin P.numEdges ↦
        lineEval (P.lines k) s / lineEval (P.lines k) p) (Finset.mem_univ i)))

/-- Exact Hilbert distance formula when the chord `χ(s, p)` exits through edges `E_A` behind `s`
and `E_B` beyond `p` (`main.tex:172-182`). -/
theorem ConvexPolygon.hilbertDist_of_exit_edges (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt) (hsp : s ≠ p)
    {iA iB : Fin P.numEdges}
    (hA : rayExitPoint P.toFullConvexBody p s ∈ P.edge iA)
    (hB : rayExitPoint P.toFullConvexBody s p ∈ P.edge iB) :
    hilbertDist P.toFullConvexBody s p =
      (1 / 2 : ℝ) * Real.log ((lineEval (P.lines iA) p * lineEval (P.lines iB) s) /
        (lineEval (P.lines iA) s * lineEval (P.lines iB) p)) := by
  have hs' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hp' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hLs := ConvexPolygon.mem_strictInt_iff.mp hs
  have hLp := ConvexPolygon.mem_strictInt_iff.mp hp
  rw [hilbertDist_eq_half_funk P.toFullConvexBody hs' hp',
    (P.funkDist_of_exit_edge hs hp hsp hB).2.2,
    (P.funkDist_of_exit_edge hp hs (Ne.symm hsp) hA).2.2,
    ← Real.log_mul (div_pos (hLs iB) (hLp iB)).ne' (div_pos (hLp iA) (hLs iA)).ne']
  congr 2
  ring

/-- Algebraic characterization of open-edge exit: for `s, p ∈ P.strictInt`,
`rayExitPoint s p ∈ P.openEdge i` iff `L_i(p) < L_i(s)` and `L_j(s) * L_i(p) < L_i(s) * L_j(p)`
for every `j ≠ i`. -/
theorem ConvexPolygon.rayExitPoint_mem_openEdge_iff (P : ConvexPolygon)
    {s p : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (hp : p ∈ P.strictInt) (hsp : s ≠ p)
    (i : Fin P.numEdges) :
    rayExitPoint P.toFullConvexBody s p ∈ P.openEdge i ↔
      lineEval (P.lines i) p < lineEval (P.lines i) s ∧
      ∀ j : Fin P.numEdges, j ≠ i →
        lineEval (P.lines j) s * lineEval (P.lines i) p <
          lineEval (P.lines i) s * lineEval (P.lines j) p := by
  have hs' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hp' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  constructor
  · intro hopen
    obtain ⟨hopen1, hopen2⟩ := ConvexPolygon.mem_openEdge_iff.mp hopen
    have hedge : rayExitPoint P.toFullConvexBody s p ∈ P.edge i :=
      ConvexPolygon.mem_edge_iff.mpr ⟨ConvexPolygon.mem_carrier_iff.mpr fun j ↦
        if hji : j = i then hji ▸ hopen1.ge else (hopen2 j hji).le, hopen1⟩
    obtain ⟨hlt, hr_eq, _⟩ := P.funkDist_of_exit_edge hs hp hsp hedge
    refine ⟨hlt, fun j hji ↦ ?_⟩
    have hj_pos : 0 < lineEval (P.lines j) (rayExitPoint P.toFullConvexBody s p) := hopen2 j hji
    rw [rayExitPoint_eq_add_smul, lineEval_ray, hr_eq] at hj_pos
    have hdiff : 0 < lineEval (P.lines i) s - lineEval (P.lines i) p := by linarith
    have hrew : (1 - lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p)) *
          lineEval (P.lines j) s +
        (lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p)) *
          lineEval (P.lines j) p =
        (lineEval (P.lines i) s * lineEval (P.lines j) p -
          lineEval (P.lines j) s * lineEval (P.lines i) p) /
        (lineEval (P.lines i) s - lineEval (P.lines i) p) := by
      field_simp [hdiff.ne']
      ring
    rw [hrew, div_pos_iff_of_pos_right hdiff] at hj_pos
    linarith
  · rintro ⟨hlt, hstrict⟩
    have hdiff : 0 < lineEval (P.lines i) s - lineEval (P.lines i) p := by linarith
    have hLp : 0 < lineEval (P.lines i) p := ConvexPolygon.mem_strictInt_iff.mp hp i
    let r : ℝ := lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p)
    have hr : 1 < r := (one_lt_div hdiff).mpr (by linarith)
    let q : EuclideanSpace ℝ (Fin 2) := s + r • (p - s)
    have hq_i : lineEval (P.lines i) q = 0 := by
      simp only [q, r, lineEval_ray]
      field_simp [hdiff.ne']
      ring
    have hq_j : ∀ j : Fin P.numEdges, j ≠ i → 0 < lineEval (P.lines j) q := by
      intro j hji
      simp only [q, r, lineEval_ray]
      have hrew : (1 - lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p)) *
            lineEval (P.lines j) s +
          (lineEval (P.lines i) s / (lineEval (P.lines i) s - lineEval (P.lines i) p)) *
            lineEval (P.lines j) p =
          (lineEval (P.lines i) s * lineEval (P.lines j) p -
            lineEval (P.lines j) s * lineEval (P.lines i) p) /
          (lineEval (P.lines i) s - lineEval (P.lines i) p) := by
        field_simp [hdiff.ne']
        ring
      rw [hrew]
      exact div_pos (by linarith [hstrict j hji]) hdiff
    have hq_mem : q ∈ P.carrier := ConvexPolygon.mem_carrier_iff.mpr fun j ↦
      if hji : j = i then hji ▸ hq_i.ge else (hq_j j hji).le
    have hq_fr : q ∈ frontier P.toFullConvexBody.toSet := by
      rw [P.toFullConvexBody_toSet, frontier, P.isClosed_carrier.closure_eq,
        P.interior_carrier_eq_strictInt]
      exact ⟨hq_mem, fun hint ↦ (ConvexPolygon.mem_strictInt_iff.mp hint i).ne' hq_i⟩
    have hr_eq : rayExitTime P.toFullConvexBody s p = r :=
      rayExitTime_eq_of_frontier P.toFullConvexBody hs' hsp (by linarith) hq_fr
    have hpt_eq : rayExitPoint P.toFullConvexBody s p = q := by
      rw [rayExitPoint_eq_add_smul, hr_eq]
    rw [hpt_eq, ConvexPolygon.mem_openEdge_iff]
    exact ⟨hq_i, hq_j⟩

/-- Every open sector `P.openSector s t iA iB iC iD` is an open subset of $\mathbb{R}^2$. -/
theorem ConvexPolygon.isOpen_openSector (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    (iA iB iC iD : Fin P.numEdges) :
    IsOpen (P.openSector s t iA iB iC iD) := by
  have heq : P.openSector s t iA iB iC iD =
      P.strictInt ∩ {p | p ≠ s} ∩ {p | p ≠ t} ∩
      {p | lineEval (P.lines iA) s < lineEval (P.lines iA) p ∧
        ∀ j ≠ iA, lineEval (P.lines j) p * lineEval (P.lines iA) s <
          lineEval (P.lines iA) p * lineEval (P.lines j) s} ∩
      {p | lineEval (P.lines iB) p < lineEval (P.lines iB) s ∧
        ∀ j ≠ iB, lineEval (P.lines j) s * lineEval (P.lines iB) p <
          lineEval (P.lines iB) s * lineEval (P.lines j) p} ∩
      {p | lineEval (P.lines iC) t < lineEval (P.lines iC) p ∧
        ∀ j ≠ iC, lineEval (P.lines j) p * lineEval (P.lines iC) t <
          lineEval (P.lines iC) p * lineEval (P.lines j) t} ∩
      {p | lineEval (P.lines iD) p < lineEval (P.lines iD) t ∧
        ∀ j ≠ iD, lineEval (P.lines j) t * lineEval (P.lines iD) p <
          lineEval (P.lines iD) t * lineEval (P.lines j) p} := by
    ext p
    rw [ConvexPolygon.mem_openSector_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hps, hpt, hA, hB, hC, hD⟩
      exact ⟨⟨⟨⟨⟨⟨hp, hps⟩, hpt⟩,
        (P.rayExitPoint_mem_openEdge_iff hp hs hps iA).mp hA⟩,
        (P.rayExitPoint_mem_openEdge_iff hs hp hps.symm iB).mp hB⟩,
        (P.rayExitPoint_mem_openEdge_iff hp ht hpt iC).mp hC⟩,
        (P.rayExitPoint_mem_openEdge_iff ht hp hpt.symm iD).mp hD⟩
    · rintro ⟨⟨⟨⟨⟨⟨hp, hps⟩, hpt⟩, hA⟩, hB⟩, hC⟩, hD⟩
      exact ⟨hp, hps, hpt,
        (P.rayExitPoint_mem_openEdge_iff hp hs hps iA).mpr hA,
        (P.rayExitPoint_mem_openEdge_iff hs hp hps.symm iB).mpr hB,
        (P.rayExitPoint_mem_openEdge_iff hp ht hpt iC).mpr hC,
        (P.rayExitPoint_mem_openEdge_iff ht hp hpt.symm iD).mpr hD⟩
  rw [heq]
  have hopen_back : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin P.numEdges),
      IsOpen {p : EuclideanSpace ℝ (Fin 2) |
        lineEval (P.lines i) u < lineEval (P.lines i) p ∧
        ∀ j ≠ i, lineEval (P.lines j) p * lineEval (P.lines i) u <
          lineEval (P.lines i) p * lineEval (P.lines j) u} := by
    intro u i
    have hset : {p : EuclideanSpace ℝ (Fin 2) |
        lineEval (P.lines i) u < lineEval (P.lines i) p ∧
        ∀ j ≠ i, lineEval (P.lines j) p * lineEval (P.lines i) u <
          lineEval (P.lines i) p * lineEval (P.lines j) u} =
        {p | lineEval (P.lines i) u < lineEval (P.lines i) p} ∩
          ⋂ (j : Fin P.numEdges), ⋂ (_ : j ≠ i),
            {p | lineEval (P.lines j) p * lineEval (P.lines i) u <
              lineEval (P.lines i) p * lineEval (P.lines j) u} := by
      ext p; simp
    rw [hset]
    refine (isOpen_lt continuous_const (continuous_lineEval _)).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt ((continuous_lineEval _).mul continuous_const)
          ((continuous_lineEval _).mul continuous_const))
  have hopen_fwd : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin P.numEdges),
      IsOpen {p : EuclideanSpace ℝ (Fin 2) |
        lineEval (P.lines i) p < lineEval (P.lines i) u ∧
        ∀ j ≠ i, lineEval (P.lines j) u * lineEval (P.lines i) p <
          lineEval (P.lines i) u * lineEval (P.lines j) p} := by
    intro u i
    have hset : {p : EuclideanSpace ℝ (Fin 2) |
        lineEval (P.lines i) p < lineEval (P.lines i) u ∧
        ∀ j ≠ i, lineEval (P.lines j) u * lineEval (P.lines i) p <
          lineEval (P.lines i) u * lineEval (P.lines j) p} =
        {p | lineEval (P.lines i) p < lineEval (P.lines i) u} ∩
          ⋂ (j : Fin P.numEdges), ⋂ (_ : j ≠ i),
            {p | lineEval (P.lines j) u * lineEval (P.lines i) p <
              lineEval (P.lines i) u * lineEval (P.lines j) p} := by
      ext p; simp
    rw [hset]
    refine (isOpen_lt (continuous_lineEval _) continuous_const).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_const.mul (continuous_lineEval _))
          (continuous_const.mul (continuous_lineEval _)))
  exact (((((P.isOpen_strictInt.inter isOpen_ne).inter isOpen_ne).inter
    (hopen_back s iA)).inter (hopen_fwd s iB)).inter (hopen_back t iC)).inter (hopen_fwd t iD)

/-- Open sector is contained in closed sector. -/
theorem ConvexPolygon.openSector_subset_sector (P : ConvexPolygon)
    (s t : EuclideanSpace ℝ (Fin 2)) (iA iB iC iD : Fin P.numEdges) :
    P.openSector s t iA iB iC iD ⊆ P.sector s t iA iB iC iD := by
  intro p hp
  obtain ⟨hp_int, hps, hpt, hA, hB, hC, hD⟩ := ConvexPolygon.mem_openSector_iff.mp hp
  have hsub : ∀ {i : Fin P.numEdges} {q : EuclideanSpace ℝ (Fin 2)},
      q ∈ P.openEdge i → q ∈ P.edge i := fun {i} {q} hq ↦ by
    obtain ⟨h1, h2⟩ := ConvexPolygon.mem_openEdge_iff.mp hq
    exact ConvexPolygon.mem_edge_iff.mpr
      ⟨ConvexPolygon.mem_carrier_iff.mpr fun j ↦ if hji : j = i then hji ▸ h1.ge else (h2 j hji).le,
       h1⟩
  exact ConvexPolygon.mem_sector_iff.mpr
    ⟨hp_int, hps, hpt, hsub hA, hsub hB, hsub hC, hsub hD⟩

end PolygonHilbertTheory

end Papers.arxiv_2304_02745
