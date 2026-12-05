module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.Defs
public import Papers.arxiv_2308_10600.RealFeasibilityEnc

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-≤ 2 Real-Algebraic Polynomial Encoding of Straight-Line RAC Drawings

Constructs an explicit, polynomial-time computable sparse sum-of-squares integer polynomial
`racPoly n edges` of degree at most `4` in `racNumVars n edges.length = O((n + m)^2)` variables
whose real zero set is nonempty if and only if the canonical graph `canonGraph n edges` on `Fin n`
admits a straight-line right-angle crossing (RAC) drawing (`HasStraightLineRACDrawing`).

Corresponds to the existential theory of the reals encoding of straight-line RAC drawings inside
Section 3 (`main.tex:308-315`) of arXiv:2308.10600.

## Main definitions

* `canonGraph`, `ValidCanonEdges`: canonical finite simple graph on `Fin n` from an ordered edge
  list `edges : List (ℕ × ℕ)`.
* `racNumVars`, `racBits`, `racEqs`, `racPoly`: explicit degree-`≤ 2` equation system and
  degree-`≤ 4` sum-of-squares sparse integer polynomial for straight-line RAC drawability.

## Main results

* `not_onOpenSeg_iff_sign`, `disjoint_rac_iff_sign`: exact quadratic sign characterizations of
  open-segment avoidance and straight-line RAC crossing conditions.
* `exists_real_zero_racPoly_iff`: `racPoly n edges` has a real zero in `ℝ ^ (racNumVars n m)` if
  and only if `HasStraightLineRACDrawing (canonGraph n edges)`.
* `racPoly_valid_bounds`: degree `≤ 4`, variable bounds `< racNumVars n m`, and `ℓ₁` coefficient
  bound `≤ 2 ^ racBits n m`.
* `racPoly_polyTime`: `racPoly` is computable in polynomial time on multi-tape Turing machines.
-/

public section

namespace Papers.arxiv_2308_10600

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Canonical Graphs and Sign Characterizations -/

/-- Canonical simple graph on `Fin n` induced by a list of index pairs `edges`. -/
def canonGraph (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ edges

/-- Adjacency characterization for `canonGraph`. -/
theorem canonGraph_adj_iff (n : ℕ) (edges : List (ℕ × ℕ)) (i j : Fin n) :
    (canonGraph n edges).Adj i j ↔
      i ≠ j ∧ ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges) :=
  SimpleGraph.fromRel_adj _ i j

/-- Edge list validity: every listed edge `(u, v)` satisfies `u < v < n`. -/
def ValidCanonEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n

/-- Characterization of `ValidCanonEdges`. -/
theorem validCanonEdges_iff (n : ℕ) (edges : List (ℕ × ℕ)) :
    ValidCanonEdges n edges ↔ ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n := by rfl

/-- Exact quadratic sign characterization of open-segment avoidance for distinct endpoints. -/
theorem not_onOpenSeg_iff_sign {p q z : ℂ} (hpq : p ≠ q) :
    ¬ OnOpenSeg p q z ↔ cross2 (q - p) (z - p) ≠ 0 ∨ 0 ≤ dot2 (z - p) (z - q) := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hpos : 0 < dot2 (q - p) (q - p) := dot2_self_pos hne
  constructor
  · intro hno
    by_cases hc : cross2 (q - p) (z - p) = 0
    · right
      obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne hc
      have hzq : z - q = (t - 1) • (q - p) := by
        have hz : z = p + t • (q - p) := eq_add_of_sub_eq' ht
        rw [hz, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [ht, hzq, dot2_smul_left, dot2_smul_right]
      have ht_out : t ≤ 0 ∨ 1 ≤ t := by
        by_contra h
        push Not at h
        exact hno ((onOpenSeg_iff p q z).mpr ⟨t, ⟨h.1, h.2⟩, by rw [segPt_eq, ← ht]; ring⟩)
      have hprod : 0 ≤ t * (t - 1) := by
        rcases ht_out with h0 | h1 <;> nlinarith
      nlinarith
    · exact Or.inl hc
  · intro h hor
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (onOpenSeg_iff p q z).mp hor
    have hzp : segPt p q t - p = t • (q - p) := by rw [segPt_eq]; ring
    have hzq : segPt p q t - q = (t - 1) • (q - p) := by
      rw [segPt_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rcases h with hc | hd
    · apply hc
      rw [hzp, cross2_smul_right, cross2_self, mul_zero]
    · rw [hzp, hzq, dot2_smul_left, dot2_smul_right] at hd
      have hneg : t * (t - 1) < 0 := by nlinarith
      nlinarith

/-- Two edges sharing an endpoint cannot properly cross if all endpoints are distinct and no
endpoint lies in the open interior of the other segment. -/
theorem not_segProperCrosses_of_shared_endpoint {p q r : ℂ} (hqr : q ≠ r)
    (h1 : ¬ OnOpenSeg p q r) (h2 : ¬ OnOpenSeg p r q) :
    ¬ SegProperCrosses p q p r := by
  intro hcr
  obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, heq⟩ := (segProperCrosses_iff p q p r).mp hcr
  rw [segPt_eq, segPt_eq] at heq
  have hvec : s • (q - p) = t • (r - p) := add_left_cancel heq
  rcases lt_trichotomy s t with hst | rfl | hts
  · apply h1
    refine (onOpenSeg_iff p q r).mpr ⟨s / t, ⟨div_pos hs0 ht0, (div_lt_one ht0).mpr hst⟩, ?_⟩
    rw [segPt_eq]
    have hts' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hvec' : (s : ℂ) * (q - p) = (t : ℂ) * (r - p) := by
      simpa [Complex.real_smul] using hvec
    have hrp : r - p = ((s / t : ℝ) : ℂ) * (q - p) := by
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff hts']
      linear_combination -hvec'
    simpa [Complex.real_smul] using (eq_add_of_sub_eq' hrp).symm
  · have hqeq : q - p = r - p := by
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
      have hvec' : (s : ℂ) * (q - p) = (s : ℂ) * (r - p) := by
        simpa [Complex.real_smul] using hvec
      exact mul_left_cancel₀ hs' hvec'
    exact hqr (sub_left_inj.mp hqeq)
  · apply h2
    refine (onOpenSeg_iff p r q).mpr ⟨t / s, ⟨div_pos ht0 hs0, (div_lt_one hs0).mpr hts⟩, ?_⟩
    rw [segPt_eq]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hvec' : (s : ℂ) * (q - p) = (t : ℂ) * (r - p) := by
      simpa [Complex.real_smul] using hvec
    have hqp : q - p = ((t / s : ℝ) : ℂ) * (r - p) := by
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff hs']
      linear_combination hvec'
    simpa [Complex.real_smul] using (eq_add_of_sub_eq' hqp).symm

/-- Exact sign characterization of the RAC crossing condition for vertex-disjoint segments when
all four endpoints are distinct and no endpoint lies on the other open segment. -/
theorem disjoint_rac_iff_sign {a b c d : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : ¬ OnOpenSeg a b c) (h2 : ¬ OnOpenSeg a b d)
    (h3 : ¬ OnOpenSeg c d a) :
    (SegProperCrosses a b c d → Orthogonal (b - a) (d - c)) ↔
      0 ≤ cross2 (b - a) (c - a) * cross2 (b - a) (d - a) ∨
      0 ≤ cross2 (d - c) (a - c) * cross2 (d - c) (b - c) ∨
      dot2 (b - a) (d - c) = 0 := by
  constructor
  · intro hrac
    by_contra h
    push Not at h
    rcases h with ⟨hc, hd, horth⟩
    have hdet : cross2 (b - a) (d - c) ≠ 0 := by
      intro h0
      have hdiff : cross2 (b - a) (d - a) - cross2 (b - a) (c - a) = cross2 (b - a) (d - c) := by
        simp only [cross2_eq, Complex.sub_re, Complex.sub_im]; ring
      have heq : cross2 (b - a) (d - a) = cross2 (b - a) (c - a) := by linarith
      rw [heq] at hc
      nlinarith [sq_nonneg (cross2 (b - a) (c - a))]
    have hcross : SegProperCrosses a b c d :=
      (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr ⟨hc, hd⟩
    exact horth ((orthogonal_iff _ _).mp (hrac hcross))
  · intro h hcross
    have hdet : cross2 (b - a) (d - c) ≠ 0 := by
      intro h0
      obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, heq⟩ := (segProperCrosses_iff a b c d).mp hcross
      have hne1 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      obtain ⟨lam, hlam⟩ := exists_smul_eq_of_cross2_eq_zero hne1 h0
      have hca : c - a = (s - t * lam) • (b - a) := by
        rw [segPt_eq, segPt_eq, hlam] at heq
        have heq' : a + (s : ℂ) * (b - a) = c + (t : ℂ) * ((lam : ℂ) * (b - a)) := by
          simpa [Complex.real_smul] using heq
        rw [Complex.real_smul]; push_cast
        linear_combination -heq'
      have hda : d - a = (s + (1 - t) * lam) • (b - a) := by
        have h1' : d - a = (c - a) + (d - c) := by ring
        rw [h1', hca, hlam, Complex.real_smul, Complex.real_smul, Complex.real_smul]
        push_cast; ring
      set α := s - t * lam
      set β := s + (1 - t) * lam
      have hαne0 : α ≠ 0 := by
        intro hα0; rw [hα0, zero_smul] at hca; exact hac (sub_eq_zero.mp hca).symm
      have hαne1 : α ≠ 1 := by
        intro hα1; rw [hα1, one_smul] at hca
        exact hbc (by linear_combination -hca)
      have hβne0 : β ≠ 0 := by
        intro hβ0; rw [hβ0, zero_smul] at hda; exact had (sub_eq_zero.mp hda).symm
      have hβne1 : β ≠ 1 := by
        intro hβ1; rw [hβ1, one_smul] at hda
        exact hbd (by linear_combination -hda)
      have hαout : α < 0 ∨ 1 < α := by
        by_contra hno; push Not at hno
        have : 0 < α ∧ α < 1 := ⟨lt_of_le_of_ne hno.1 hαne0.symm, lt_of_le_of_ne hno.2 hαne1⟩
        exact h1 ((onOpenSeg_iff a b c).mpr ⟨α, this, by rw [segPt_eq, ← hca]; ring⟩)
      have hβout : β < 0 ∨ 1 < β := by
        by_contra hno; push Not at hno
        have : 0 < β ∧ β < 1 := ⟨lt_of_le_of_ne hno.1 hβne0.symm, lt_of_le_of_ne hno.2 hβne1⟩
        exact h2 ((onOpenSeg_iff a b d).mpr ⟨β, this, by rw [segPt_eq, ← hda]; ring⟩)
      have hcomb : (1 - t) * α + t * β = s := by dsimp only [α, β]; ring
      rcases hαout with hα0 | hα1 <;> rcases hβout with hβ0 | hβ1
      · nlinarith
      · apply h3
        refine (onOpenSeg_iff c d a).mpr ⟨-α / (β - α), ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq]
        have hba : d - c = (β - α) • (b - a) := by
          have : d - c = (d - a) - (c - a) := by ring
          rw [this, hda, hca, Complex.real_smul, Complex.real_smul, Complex.real_smul]
          push_cast; ring
        have hc_eq : c = a + α • (b - a) := eq_add_of_sub_eq' hca
        rw [hba, hc_eq]
        simp only [Complex.real_smul]
        have hne_ba : (β : ℂ) - (α : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
        push_cast
        field_simp [hne_ba]
        ring
      · apply h3
        refine (onOpenSeg_iff c d a).mpr ⟨α / (α - β), ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq]
        have hba : d - c = (β - α) • (b - a) := by
          have : d - c = (d - a) - (c - a) := by ring
          rw [this, hda, hca, Complex.real_smul, Complex.real_smul, Complex.real_smul]
          push_cast; ring
        have hc_eq : c = a + α • (b - a) := eq_add_of_sub_eq' hca
        rw [hba, hc_eq]
        simp only [Complex.real_smul]
        have hne_ab : (α : ℂ) - (β : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
        push_cast
        field_simp [hne_ab]
        ring
      · nlinarith
    obtain ⟨hc, hd⟩ := (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mp hcross
    rcases h with h1' | h2' | h3'
    · linarith
    · linarith
    · exact (orthogonal_iff _ _).mpr h3'

/-! ### 2. Sparse Polynomial Variable Layout and Equation Builders -/

/-- Total number of real variables in the straight-line RAC polynomial system. -/
@[expose] def racNumVars (n m : ℕ) : ℕ :=
  2 * n + 2 * n * n + 6 * n * m + 10 * m * m

/-- Closed-form formula for `racNumVars`. -/
theorem racNumVars_eq (n m : ℕ) :
    racNumVars n m = 2 * n + 2 * n * n + 6 * n * m + 10 * m * m := by rfl

/-- Coefficient-norm bit bound for `racPoly n edges`. -/
@[expose] def racBits (n m : ℕ) : ℕ :=
  2 * (n + m) + 12

/-- Index of the `x`-coordinate variable for vertex `u`. -/
@[expose] def xVar (u : ℕ) : ℕ := 2 * u

/-- Index of the `y`-coordinate variable for vertex `u`. -/
@[expose] def yVar (u : ℕ) : ℕ := 2 * u + 1

/-- Index of the `r`-th (`r < 2`) auxiliary variable for vertex pair `(u, v)`. -/
@[expose] def distVar (n u v r : ℕ) : ℕ :=
  2 * n + 2 * (u * n + v) + r

/-- Index of the `r`-th (`r < 6`) auxiliary variable for vertex-edge pair `(w, idx)`. -/
@[expose] def vtxEdgeVar (n m w idx r : ℕ) : ℕ :=
  2 * n + 2 * n * n + 6 * (w * m + idx) + r

/-- Index of the `r`-th (`r < 10`) auxiliary variable for edge pair `(i, j)`. -/
@[expose] def edgePairVar (n m i j r : ℕ) : ℕ :=
  2 * n + 2 * n * n + 6 * n * m + 10 * (i * m + j) + r

/-- Sparse degree-2 polynomial encoding `t - cross2 (p_b - p_a) (p_c - p_a) = 0`. -/
@[expose] def crossPoly (a b c t : ℕ) : SparsePoly :=
  [ (1, [t]),
    (-1, [xVar b, yVar c]), (1, [xVar b, yVar a]), (1, [xVar a, yVar c]),
    (1, [yVar b, xVar c]), (-1, [yVar b, xVar a]), (-1, [yVar a, xVar c]) ]

/-- Sparse degree-2 polynomial encoding `t - dot2 (p_b - p_a) (p_d - p_c) = 0`. -/
@[expose] def dotDiffPoly (a b c d t : ℕ) : SparsePoly :=
  [ (1, [t]),
    (-1, [xVar b, xVar d]), (1, [xVar b, xVar c]),
    (1, [xVar a, xVar d]), (-1, [xVar a, xVar c]),
    (-1, [yVar b, yVar d]), (1, [yVar b, yVar c]),
    (1, [yVar a, yVar d]), (-1, [yVar a, yVar c]) ]

/-- Sparse degree-2 polynomial encoding `g - (a * s - 1) = 0`. -/
@[expose] def mulSubOnePoly (a s g : ℕ) : SparsePoly :=
  [(1, [g]), (-1, [a, s]), (1, [])]

/-- Sparse degree-2 polynomial encoding `w * z - 1 = 0`. -/
@[expose] def mulSubOneZeroPoly (w z : ℕ) : SparsePoly :=
  [(1, [w, z]), (-1, [])]

/-- Sparse degree-2 polynomial encoding `d - (b - t ^ 2) = 0`. -/
@[expose] def subSqPoly (b t d : ℕ) : SparsePoly :=
  [(1, [d]), (-1, [b]), (1, [t, t])]

/-- Sparse degree-2 polynomial encoding `e - (c1 * c2 - r ^ 2) = 0`. -/
@[expose] def prodSubSqPoly (c1 c2 r e : ℕ) : SparsePoly :=
  [(1, [e]), (-1, [c1, c2]), (1, [r, r])]

/-- Sparse degree-2 polynomial encoding `q - a * b = 0`. -/
@[expose] def prodEqPoly (a b q : ℕ) : SparsePoly :=
  [(1, [q]), (-1, [a, b])]

/-- Sparse degree-2 polynomial encoding `a * b = 0`. -/
@[expose] def prodZeroPoly (a b : ℕ) : SparsePoly :=
  [(1, [a, b])]

/-- Pairwise vertex distinctness equations for `u < v < n`. -/
@[expose] def distEqs (n : ℕ) : List SparsePoly :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => decide (u < v)).flatMap fun v =>
      [ dotDiffPoly v u v u (distVar n u v 0),
        mulSubOneZeroPoly (distVar n u v 0) (distVar n u v 1) ]

/-- Non-incident vertex-off-open-edge equations for `w < n` and `idx < edges.length`. -/
@[expose] def vtxEdgeEqs (n : ℕ) (edges : List (ℕ × ℕ)) : List SparsePoly :=
  let m := edges.length
  (List.range n).flatMap fun w =>
    ((List.range m).filter fun idx =>
      let e := edges.getD idx (0, 0)
      decide (w ≠ e.1) && decide (w ≠ e.2)).flatMap fun idx =>
      let e := edges.getD idx (0, 0)
      let va := vtxEdgeVar n m w idx 0
      let vb := vtxEdgeVar n m w idx 1
      let vs := vtxEdgeVar n m w idx 2
      let vt := vtxEdgeVar n m w idx 3
      let vg := vtxEdgeVar n m w idx 4
      let vd := vtxEdgeVar n m w idx 5
      [ crossPoly e.1 e.2 w va,
        dotDiffPoly e.1 w e.2 w vb,
        mulSubOnePoly va vs vg,
        subSqPoly vb vt vd,
        prodZeroPoly vg vd ]

/-- Disjoint edge-pair RAC equations for `i < j < edges.length`. -/
@[expose] def edgePairEqs (n : ℕ) (edges : List (ℕ × ℕ)) : List SparsePoly :=
  let m := edges.length
  (List.range m).flatMap fun i =>
    ((List.range m).filter fun j =>
      let e1 := edges.getD i (0, 0)
      let e2 := edges.getD j (0, 0)
      decide (i < j) && decide (e1.1 ≠ e2.1) && decide (e1.1 ≠ e2.2) &&
        decide (e1.2 ≠ e2.1) && decide (e1.2 ≠ e2.2)).flatMap fun j =>
      let e1 := edges.getD i (0, 0)
      let e2 := edges.getD j (0, 0)
      let c1 := edgePairVar n m i j 0
      let c2 := edgePairVar n m i j 1
      let d1 := edgePairVar n m i j 2
      let d2 := edgePairVar n m i j 3
      let ev1 := edgePairVar n m i j 4
      let ev2 := edgePairVar n m i j 5
      let r1 := edgePairVar n m i j 6
      let r2 := edgePairVar n m i j 7
      let vp := edgePairVar n m i j 8
      let vq := edgePairVar n m i j 9
      [ crossPoly e1.1 e1.2 e2.1 c1,
        crossPoly e1.1 e1.2 e2.2 c2,
        crossPoly e2.1 e2.2 e1.1 d1,
        crossPoly e2.1 e2.2 e1.2 d2,
        prodSubSqPoly c1 c2 r1 ev1,
        prodSubSqPoly d1 d2 r2 ev2,
        dotDiffPoly e1.1 e1.2 e2.1 e2.2 vp,
        prodEqPoly ev1 ev2 vq,
        prodZeroPoly vq vp ]

/-- Full degree-`≤ 2` equations for straight-line RAC drawability of `canonGraph n edges`. -/
@[expose] def racEqs (n : ℕ) (edges : List (ℕ × ℕ)) : List SparsePoly :=
  distEqs n ++ vtxEdgeEqs n edges ++ edgePairEqs n edges

/-- Degree-`≤ 4` sum-of-squares sparse integer polynomial for straight-line RAC drawability. -/
@[expose] def racPoly (n : ℕ) (edges : List (ℕ × ℕ)) : SparsePoly :=
  sparseSumSquares (racEqs n edges)

/-- `racPoly` as the sparse sum of squares of `racEqs`. -/
theorem racPoly_eq (n : ℕ) (edges : List (ℕ × ℕ)) :
    racPoly n edges = sparseSumSquares (racEqs n edges) := by rfl

/-! ### 3. Evaluation Lemmas for Primitive Equation Builders -/

private noncomputable def evalSparse (N : ℕ) (x : Fin N → ℝ) (P : SparsePoly) : ℝ :=
  MvPolynomial.eval x ((sparseToMvPoly N P).map (Int.castRingHom ℝ))

private def ptOfVec {N n : ℕ} (hn : 2 * n ≤ N) (x : Fin N → ℝ) (u : Fin n) : ℂ :=
  ⟨x ⟨xVar u.val, by unfold xVar; omega⟩, x ⟨yVar u.val, by unfold yVar; omega⟩⟩

private theorem evalSparse_term {N : ℕ} (x : Fin N → ℝ) (c : ℤ) (vs : List ℕ) :
    MvPolynomial.eval x ((termToMvPoly N (c, vs)).map (Int.castRingHom ℝ)) =
      (c : ℝ) * (vs.map fun v => if h : v < N then x ⟨v, h⟩ else 0).prod := by
  rw [termToMvPoly_mk, map_mul, MvPolynomial.map_C, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  congr 1
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]; congr 1; split_ifs <;> simp

private theorem evalSparse_cons {N : ℕ} (x : Fin N → ℝ) (t : SparseTerm) (P : SparsePoly) :
    evalSparse N x (t :: P) =
      MvPolynomial.eval x ((termToMvPoly N t).map (Int.castRingHom ℝ)) + evalSparse N x P := by
  simp [evalSparse, sparseToMvPoly_cons]

private theorem evalSparse_nil {N : ℕ} (x : Fin N → ℝ) : evalSparse N x [] = 0 := by
  simp [evalSparse, sparseToMvPoly_nil]

private theorem evalSparse_crossPoly {N n : ℕ} (hn : 2 * n ≤ N) (x : Fin N → ℝ)
    (a b c : Fin n) {t : ℕ} (ht : t < N) :
    evalSparse N x (crossPoly a.val b.val c.val t) =
      x ⟨t, ht⟩ - cross2 (ptOfVec hn x b - ptOfVec hn x a) (ptOfVec hn x c - ptOfVec hn x a) := by
  have hx : ∀ u : Fin n, xVar u.val < N ∧ yVar u.val < N := fun u => by unfold xVar yVar; omega
  unfold crossPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ht, (hx a).1, (hx a).2, (hx b).1, (hx b).2, (hx c).1, (hx c).2,
    ↓reduceDIte]
  rw [cross2_eq]; unfold ptOfVec; simp only [Complex.sub_re, Complex.sub_im]; push_cast; ring

private theorem evalSparse_dotDiffPoly {N n : ℕ} (hn : 2 * n ≤ N) (x : Fin N → ℝ)
    (a b c d : Fin n) {t : ℕ} (ht : t < N) :
    evalSparse N x (dotDiffPoly a.val b.val c.val d.val t) =
      x ⟨t, ht⟩ - dot2 (ptOfVec hn x b - ptOfVec hn x a) (ptOfVec hn x d - ptOfVec hn x c) := by
  have hx : ∀ u : Fin n, xVar u.val < N ∧ yVar u.val < N := fun u => by unfold xVar yVar; omega
  unfold dotDiffPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ht, (hx a).1, (hx a).2, (hx b).1, (hx b).2, (hx c).1, (hx c).2,
    (hx d).1, (hx d).2, ↓reduceDIte]
  rw [dot2_eq]; unfold ptOfVec; simp only [Complex.sub_re, Complex.sub_im]; push_cast; ring

private theorem evalSparse_mulSubOnePoly {N a s g : ℕ} (x : Fin N → ℝ)
    (ha : a < N) (hs : s < N) (hg : g < N) :
    evalSparse N x (mulSubOnePoly a s g) = x ⟨g, hg⟩ - (x ⟨a, ha⟩ * x ⟨s, hs⟩ - 1) := by
  unfold mulSubOnePoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ha, hs, hg, ↓reduceDIte]
  push_cast; ring

private theorem evalSparse_mulSubOneZeroPoly {N w z : ℕ} (x : Fin N → ℝ)
    (hw : w < N) (hz : z < N) :
    evalSparse N x (mulSubOneZeroPoly w z) = x ⟨w, hw⟩ * x ⟨z, hz⟩ - 1 := by
  unfold mulSubOneZeroPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, hw, hz, ↓reduceDIte]
  push_cast; ring

private theorem evalSparse_subSqPoly {N b t d : ℕ} (x : Fin N → ℝ)
    (hb : b < N) (ht : t < N) (hd : d < N) :
    evalSparse N x (subSqPoly b t d) = x ⟨d, hd⟩ - (x ⟨b, hb⟩ - x ⟨t, ht⟩ ^ 2) := by
  unfold subSqPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, hb, ht, hd, ↓reduceDIte]
  push_cast; ring

private theorem evalSparse_prodSubSqPoly {N c1 c2 r e : ℕ} (x : Fin N → ℝ)
    (hc1 : c1 < N) (hc2 : c2 < N) (hr : r < N) (he : e < N) :
    evalSparse N x (prodSubSqPoly c1 c2 r e) =
      x ⟨e, he⟩ - (x ⟨c1, hc1⟩ * x ⟨c2, hc2⟩ - x ⟨r, hr⟩ ^ 2) := by
  unfold prodSubSqPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, hc1, hc2, hr, he, ↓reduceDIte]
  push_cast; ring

private theorem evalSparse_prodEqPoly {N a b q : ℕ} (x : Fin N → ℝ)
    (ha : a < N) (hb : b < N) (hq : q < N) :
    evalSparse N x (prodEqPoly a b q) = x ⟨q, hq⟩ - x ⟨a, ha⟩ * x ⟨b, hb⟩ := by
  unfold prodEqPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ha, hb, hq, ↓reduceDIte]
  push_cast; ring

private theorem evalSparse_prodZeroPoly {N a b : ℕ} (x : Fin N → ℝ)
    (ha : a < N) (hb : b < N) :
    evalSparse N x (prodZeroPoly a b) = x ⟨a, ha⟩ * x ⟨b, hb⟩ := by
  unfold prodZeroPoly
  simp only [evalSparse_cons, evalSparse_nil, evalSparse_term, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ha, hb, ↓reduceDIte]
  push_cast; ring

/-! ### 4. Variable Index Bounds and Exact Real-Zero Equivalence -/

private theorem distVar_lt {n m u v r : ℕ} (hu : u < n) (hv : v < n) (hr : r < 2) :
    distVar n u v r < racNumVars n m := by
  unfold distVar racNumVars
  have h1 : u * n + v + 1 ≤ n * n := by
    have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
    nlinarith
  nlinarith

private theorem vtxEdgeVar_lt {n m w idx r : ℕ} (hw : w < n) (hidx : idx < m) (hr : r < 6) :
    vtxEdgeVar n m w idx r < racNumVars n m := by
  unfold vtxEdgeVar racNumVars
  have h1 : w * m + idx + 1 ≤ n * m := by
    have : (w + 1) * m ≤ n * m := Nat.mul_le_mul_right m hw
    nlinarith
  nlinarith

private theorem edgePairVar_lt {n m i j r : ℕ} (hi : i < m) (hj : j < m) (hr : r < 10) :
    edgePairVar n m i j r < racNumVars n m := by
  unfold edgePairVar racNumVars
  have h1 : i * m + j + 1 ≤ m * m := by
    have : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi
    nlinarith
  nlinarith

/-- Every real zero of `racPoly n edges` induces a straight-line RAC drawing of
`canonGraph n edges`, and conversely every straight-line RAC drawing lifts to a real zero. -/
theorem exists_real_zero_racPoly_iff (n : ℕ) (edges : List (ℕ × ℕ))
    (hvalid : ValidCanonEdges n edges) :
    (∃ x : Fin (racNumVars n edges.length) → ℝ,
      MvPolynomial.eval x
        ((sparseToMvPoly (racNumVars n edges.length) (racPoly n edges)).map
          (Int.castRingHom ℝ)) = 0) ↔
      HasStraightLineRACDrawing (canonGraph n edges) := by
  set m := edges.length
  set N := racNumVars n m
  have hnN : 2 * n ≤ N := by unfold N racNumVars; omega
  constructor
  · rintro ⟨x, hx⟩
    have hall : ∀ P ∈ racEqs n edges, evalSparse N x P = 0 :=
      (eval_sparseSumSquares_eq_zero_iff N (racEqs n edges) x).mp hx
    have hdist_all : ∀ P ∈ distEqs n, evalSparse N x P = 0 := fun P hP =>
      hall P (List.mem_append_left _ (List.mem_append_left _ hP))
    have hve_all : ∀ P ∈ vtxEdgeEqs n edges, evalSparse N x P = 0 := fun P hP =>
      hall P (List.mem_append_left _ (List.mem_append_right _ hP))
    have hep_all : ∀ P ∈ edgePairEqs n edges, evalSparse N x P = 0 := fun P hP =>
      hall P (List.mem_append_right _ hP)
    let pts : Fin n → ℂ := ptOfVec hnN x
    have hinj : Function.Injective pts := by
      intro u v huv
      by_contra hne
      have hlt_or : u.val < v.val ∨ v.val < u.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      suffices hlt : ∀ a b : Fin n, a.val < b.val → pts a ≠ pts b by
        rcases hlt_or with h | h
        · exact hlt u v h huv
        · exact hlt v u h huv.symm
      intro a b hab heq
      have hmem1 : dotDiffPoly b.val a.val b.val a.val (distVar n a.val b.val 0) ∈ distEqs n := by
        simp only [distEqs, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨a.val, a.isLt, b.val, ⟨b.isLt, hab⟩, by simp⟩
      have hmem2 : mulSubOneZeroPoly (distVar n a.val b.val 0) (distVar n a.val b.val 1) ∈
          distEqs n := by
        simp only [distEqs, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨a.val, a.isLt, b.val, ⟨b.isLt, hab⟩, by simp⟩
      have he1 := hdist_all _ hmem1
      have he2 := hdist_all _ hmem2
      rw [evalSparse_dotDiffPoly hnN x b a b a (distVar_lt a.isLt b.isLt (by omega))] at he1
      rw [evalSparse_mulSubOneZeroPoly x (distVar_lt a.isLt b.isLt (by omega))
        (distVar_lt a.isLt b.isLt (by omega))] at he2
      have hdot0 : dot2 (pts a - pts b) (pts a - pts b) = 0 := by
        rw [heq, sub_self, dot2_self_eq_zero]
      have hw0 : x ⟨distVar n a.val b.val 0, distVar_lt a.isLt b.isLt (by omega)⟩ = 0 := by
        dsimp only [pts] at hdot0; linarith
      rw [hw0, zero_mul] at he2
      norm_num at he2
    have hnot_open_idx : ∀ (idx : ℕ) (hidx : idx < m) (w : Fin n),
        let e := edges.getD idx (0, 0)
        have hev : e.1 < e.2 ∧ e.2 < n := by
          have hmem : e ∈ edges := by
            dsimp only [e]; rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          exact hvalid e hmem
        ¬ OnOpenSeg (pts ⟨e.1, by omega⟩) (pts ⟨e.2, hev.2⟩) (pts w) := by
      intro idx hidx w e hev
      have hpq : pts ⟨e.1, by omega⟩ ≠ pts ⟨e.2, hev.2⟩ :=
        fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val (hinj h))
      by_cases hwe1 : w.val = e.1
      · have : w = ⟨e.1, by omega⟩ := Fin.ext hwe1
        rw [this]; exact left_not_onOpenSeg hpq
      · by_cases hwe2 : w.val = e.2
        · have : w = ⟨e.2, hev.2⟩ := Fin.ext hwe2
          rw [this]; exact right_not_onOpenSeg hpq
        · have hcond : w.val ≠ e.1 ∧ w.val ≠ e.2 := ⟨hwe1, hwe2⟩
          have hmem : ∀ P ∈ [ crossPoly e.1 e.2 w.val (vtxEdgeVar n m w.val idx 0),
              dotDiffPoly e.1 w.val e.2 w.val (vtxEdgeVar n m w.val idx 1),
              mulSubOnePoly (vtxEdgeVar n m w.val idx 0) (vtxEdgeVar n m w.val idx 2)
                (vtxEdgeVar n m w.val idx 4),
              subSqPoly (vtxEdgeVar n m w.val idx 1) (vtxEdgeVar n m w.val idx 3)
                (vtxEdgeVar n m w.val idx 5),
              prodZeroPoly (vtxEdgeVar n m w.val idx 4) (vtxEdgeVar n m w.val idx 5) ],
              evalSparse N x P = 0 := fun P hP => by
            apply hve_all
            simp only [vtxEdgeEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨w.val, w.isLt, idx, ⟨hidx, hcond⟩, by simpa [m, e] using hP⟩
          have ha := hmem _ List.mem_cons_self
          have hb := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hg := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hd := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hp := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          rw [evalSparse_crossPoly hnN x ⟨e.1, by omega⟩ ⟨e.2, hev.2⟩ w
            (vtxEdgeVar_lt w.isLt hidx (by omega))] at ha
          rw [evalSparse_dotDiffPoly hnN x ⟨e.1, by omega⟩ w ⟨e.2, hev.2⟩ w
            (vtxEdgeVar_lt w.isLt hidx (by omega))] at hb
          rw [evalSparse_mulSubOnePoly x (vtxEdgeVar_lt w.isLt hidx (by omega))
            (vtxEdgeVar_lt w.isLt hidx (by omega))
            (vtxEdgeVar_lt w.isLt hidx (by omega))] at hg
          rw [evalSparse_subSqPoly x (vtxEdgeVar_lt w.isLt hidx (by omega))
            (vtxEdgeVar_lt w.isLt hidx (by omega))
            (vtxEdgeVar_lt w.isLt hidx (by omega))] at hd
          rw [evalSparse_prodZeroPoly x (vtxEdgeVar_lt w.isLt hidx (by omega))
            (vtxEdgeVar_lt w.isLt hidx (by omega))] at hp
          rw [not_onOpenSeg_iff_sign hpq]
          rcases mul_eq_zero.mp hp with hg0 | hd0
          · left
            intro hc0
            dsimp only [pts] at hc0
            have hx0 : x ⟨vtxEdgeVar n m w.val idx 0,
                vtxEdgeVar_lt w.isLt hidx (by omega)⟩ = 0 := by linarith
            rw [hg0, hx0, zero_mul] at hg
            linarith
          · right
            dsimp only [pts]
            have : 0 ≤ x ⟨vtxEdgeVar n m w.val idx 3,
                vtxEdgeVar_lt w.isLt hidx (by omega)⟩ ^ 2 := sq_nonneg _
            linarith
    have hnot_open : ∀ ⦃u v : Fin n⦄, (canonGraph n edges).Adj u v →
        ∀ w : Fin n, ¬ OnOpenSeg (pts u) (pts v) (pts w) := by
      intro u v huv w
      rcases ((canonGraph_adj_iff n edges u v).mp huv).2 with h | h
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
        have h' := hnot_open_idx idx hidx w
        have heq : edges.getD idx (0, 0) = (u.val, v.val) := by
          rw [List.getD_eq_getElem _ _ hidx, hget]
        dsimp only at h'
        convert h' using 3
        · exact (Fin.ext (congrArg Prod.fst heq)).symm
        · exact (Fin.ext (congrArg Prod.snd heq)).symm
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
        have h' := hnot_open_idx idx hidx w
        have heq : edges.getD idx (0, 0) = (v.val, u.val) := by
          rw [List.getD_eq_getElem _ _ hidx, hget]
        rw [onOpenSeg_comm]
        dsimp only at h'
        convert h' using 3
        · exact (Fin.ext (congrArg Prod.fst heq)).symm
        · exact (Fin.ext (congrArg Prod.snd heq)).symm
    let D : StraightLineDrawing (canonGraph n edges) :=
      { vertex := pts
        vertex_injective := hinj
        vertex_notMem_openSeg := hnot_open }
    refine (hasStraightLineRACDrawing_iff _).mpr ⟨D, (D.isRAC_iff).mpr ?_⟩
    intro u v u' v' huv huv' hne hcross
    have hgetIdx : ∀ {a b : Fin n}, (canonGraph n edges).Adj a b →
        ∃ idx, ∃ hidx : idx < m,
          (edges.getD idx (0, 0) = (a.val, b.val) ∨ edges.getD idx (0, 0) = (b.val, a.val)) := by
      intro a b hab
      rcases ((canonGraph_adj_iff n edges a b).mp hab).2 with h | h
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
        exact ⟨idx, hidx, Or.inl (by rw [List.getD_eq_getElem _ _ hidx, hget])⟩
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
        exact ⟨idx, hidx, Or.inr (by rw [List.getD_eq_getElem _ _ hidx, hget])⟩
    obtain ⟨i, hi, hei⟩ := hgetIdx huv
    obtain ⟨j, hj, hej⟩ := hgetIdx huv'
    -- First handle shared-endpoint pairs (impossible to properly cross).
    by_cases hshare : u = u' ∨ u = v' ∨ v = u' ∨ v = v'
    · exfalso
      rcases hshare with rfl | rfl | rfl | rfl
      · have hvv' : v ≠ v' := fun h => hne (by subst h; rfl)
        exact not_segProperCrosses_of_shared_endpoint (fun h => hvv' (hinj h))
          (hnot_open huv v') (hnot_open huv' v) hcross
      · have hvu' : v ≠ u' := fun h => hne (by subst h; exact Sym2.eq_swap)
        have hcross' : SegProperCrosses (pts u) (pts v) (pts u) (pts u') := by
          obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
          exact (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, 1 - t,
            ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact heq⟩
        exact not_segProperCrosses_of_shared_endpoint (fun h => hvu' (hinj h))
          (hnot_open huv u') (hnot_open huv'.symm v) hcross'
      · have huv'2 : u ≠ v' := fun h => hne (by subst h; exact Sym2.eq_swap)
        have hcross' : SegProperCrosses (pts v) (pts u) (pts v) (pts v') := by
          obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
          exact (segProperCrosses_iff _ _ _ _).mpr ⟨1 - s,
            ⟨by linarith [hs.2], by linarith [hs.1]⟩, t, ht, by rw [segPt_one_sub]; exact heq⟩
        exact not_segProperCrosses_of_shared_endpoint (fun h => huv'2 (hinj h))
          (hnot_open huv.symm v') (hnot_open huv' u) hcross'
      · have huu' : u ≠ u' := fun h => hne (by subst h; rfl)
        have hcross' : SegProperCrosses (pts v) (pts u) (pts v) (pts u') := by
          obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
          exact (segProperCrosses_iff _ _ _ _).mpr ⟨1 - s,
            ⟨by linarith [hs.2], by linarith [hs.1]⟩,
            1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
            by rw [segPt_one_sub, segPt_one_sub]; exact heq⟩
        exact not_segProperCrosses_of_shared_endpoint (fun h => huu' (hinj h))
          (hnot_open huv.symm u') (hnot_open huv'.symm u) hcross'
    · push Not at hshare
      rcases hshare with ⟨huu', huv'ne, hvu', hvv'⟩
      have hij : i ≠ j := by
        intro hEq; subst hEq
        rcases hei with h1 | h1 <;> rcases hej with h2 | h2
        · rw [h1] at h2; exact huu' (Fin.ext (Prod.mk.inj h2).1)
        · rw [h1] at h2; exact huv'ne (Fin.ext (Prod.mk.inj h2).1)
        · rw [h1] at h2; exact hvu' (Fin.ext (Prod.mk.inj h2).1)
        · rw [h1] at h2; exact hvv' (Fin.ext (Prod.mk.inj h2).1)
      -- Reduce to the ordered pair `(i₀, j₀)` with `i₀ < j₀`.
      suffices hpair : ∀ (i₀ j₀ : ℕ) (hi₀ : i₀ < m) (hj₀ : j₀ < m), i₀ < j₀ →
          let e1 := edges.getD i₀ (0, 0)
          let e2 := edges.getD j₀ (0, 0)
          e1.1 ≠ e2.1 → e1.1 ≠ e2.2 → e1.2 ≠ e2.1 → e1.2 ≠ e2.2 →
          ∀ (ha1 : e1.1 < n) (ha2 : e1.2 < n) (hb1 : e2.1 < n) (hb2 : e2.2 < n),
          SegProperCrosses (pts ⟨e1.1, ha1⟩) (pts ⟨e1.2, ha2⟩)
            (pts ⟨e2.1, hb1⟩) (pts ⟨e2.2, hb2⟩) →
          Orthogonal (pts ⟨e1.2, ha2⟩ - pts ⟨e1.1, ha1⟩)
            (pts ⟨e2.2, hb2⟩ - pts ⟨e2.1, hb1⟩) by
        have hcross_symm : ∀ {p q r w : ℂ}, SegProperCrosses p q r w →
            SegProperCrosses r w p q := fun h => by
          obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
          exact (segProperCrosses_iff _ _ _ _).mpr ⟨t, ht, s, hs, heq.symm⟩
        have hcross_flip1 : ∀ {p q r w : ℂ}, SegProperCrosses p q r w →
            SegProperCrosses q p r w := fun h => by
          obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
          exact (segProperCrosses_iff _ _ _ _).mpr ⟨1 - s,
            ⟨by linarith [hs.2], by linarith [hs.1]⟩, t, ht, by rw [segPt_one_sub]; exact heq⟩
        have hcross_flip2 : ∀ {p q r w : ℂ}, SegProperCrosses p q r w →
            SegProperCrosses p q w r := fun h => by
          obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
          exact (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, 1 - t,
            ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact heq⟩
        have horth_flip1 : ∀ {p q r w : ℂ}, Orthogonal (p - q) (w - r) →
            Orthogonal (q - p) (w - r) := fun {p q r w} h => by
          rw [show q - p = -(p - q) by ring]; exact h.neg_left
        have horth_flip2 : ∀ {p q r w : ℂ}, Orthogonal (q - p) (r - w) →
            Orthogonal (q - p) (w - r) := fun {p q r w} h => by
          rw [show w - r = -(r - w) by ring]; exact h.neg_right
        have hpair_unord : ∀ (i₀ j₀ : ℕ) (hi₀ : i₀ < m) (hj₀ : j₀ < m), i₀ < j₀ →
            ∀ (a b c d : Fin n),
            (edges.getD i₀ (0, 0) = (a.val, b.val) ∨ edges.getD i₀ (0, 0) = (b.val, a.val)) →
            (edges.getD j₀ (0, 0) = (c.val, d.val) ∨ edges.getD j₀ (0, 0) = (d.val, c.val)) →
            a ≠ c → a ≠ d → b ≠ c → b ≠ d →
            SegProperCrosses (pts a) (pts b) (pts c) (pts d) →
            Orthogonal (pts b - pts a) (pts d - pts c) := by
          intro i₀ j₀ hi₀ hj₀ hlt a b c d ha_or hc_or hac had hbc hbd hcr
          have hpair_fin : ∀ (p1 p2 q1 q2 : Fin n),
              edges.getD i₀ (0, 0) = (p1.val, p2.val) →
              edges.getD j₀ (0, 0) = (q1.val, q2.val) →
              p1 ≠ q1 → p1 ≠ q2 → p2 ≠ q1 → p2 ≠ q2 →
              SegProperCrosses (pts p1) (pts p2) (pts q1) (pts q2) →
              Orthogonal (pts p2 - pts p1) (pts q2 - pts q1) := by
            intro p1 p2 q1 q2 hp hq h1 h2 h3 h4 hcr'
            have hp1 : (⟨(edges.getD i₀ (0, 0)).1, by rw [hp]; exact p1.isLt⟩ : Fin n) = p1 :=
              Fin.ext (congrArg Prod.fst hp)
            have hp2 : (⟨(edges.getD i₀ (0, 0)).2, by rw [hp]; exact p2.isLt⟩ : Fin n) = p2 :=
              Fin.ext (congrArg Prod.snd hp)
            have hq1 : (⟨(edges.getD j₀ (0, 0)).1, by rw [hq]; exact q1.isLt⟩ : Fin n) = q1 :=
              Fin.ext (congrArg Prod.fst hq)
            have hq2 : (⟨(edges.getD j₀ (0, 0)).2, by rw [hq]; exact q2.isLt⟩ : Fin n) = q2 :=
              Fin.ext (congrArg Prod.snd hq)
            have hres := hpair i₀ j₀ hi₀ hj₀ hlt
              (by rw [hp, hq]; exact Fin.val_ne_of_ne h1)
              (by rw [hp, hq]; exact Fin.val_ne_of_ne h2)
              (by rw [hp, hq]; exact Fin.val_ne_of_ne h3)
              (by rw [hp, hq]; exact Fin.val_ne_of_ne h4)
              (by rw [hp]; exact p1.isLt) (by rw [hp]; exact p2.isLt)
              (by rw [hq]; exact q1.isLt) (by rw [hq]; exact q2.isLt)
            rw [hp1, hp2, hq1, hq2] at hres
            exact hres hcr'
          rcases ha_or with ha | ha <;> rcases hc_or with hc | hc
          · exact hpair_fin a b c d ha hc hac had hbc hbd hcr
          · exact horth_flip2 (hpair_fin a b d c ha hc had hac hbd hbc (hcross_flip2 hcr))
          · exact horth_flip1 (hpair_fin b a c d ha hc hbc hbd hac had (hcross_flip1 hcr))
          · exact horth_flip1 (horth_flip2
              (hpair_fin b a d c ha hc hbd hbc had hac (hcross_flip1 (hcross_flip2 hcr))))
        rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
        · exact hpair_unord i j hi hj hlt u v u' v' hei hej huu' huv'ne hvu' hvv' hcross
        · exact (hpair_unord j i hj hi hlt u' v' u v hej hei huu'.symm hvu'.symm
            huv'ne.symm hvv'.symm (hcross_symm hcross)).symm
      intro i₀ j₀ hi₀ hj₀ hlt e1 e2 hd1 hd2 hd3 hd4 ha1 ha2 hb1 hb2 hcr
      have hev1 : e1.1 < e1.2 ∧ e1.2 < n := hvalid e1 (by
        dsimp only [e1]; rw [List.getD_eq_getElem _ _ hi₀]; exact List.getElem_mem hi₀)
      have hev2 : e2.1 < e2.2 ∧ e2.2 < n := hvalid e2 (by
        dsimp only [e2]; rw [List.getD_eq_getElem _ _ hj₀]; exact List.getElem_mem hj₀)
      let a : Fin n := ⟨e1.1, ha1⟩
      let b : Fin n := ⟨e1.2, ha2⟩
      let c : Fin n := ⟨e2.1, hb1⟩
      let d : Fin n := ⟨e2.2, hb2⟩
      have hcond : i₀ < j₀ ∧ e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 :=
        ⟨hlt, hd1, hd2, hd3, hd4⟩
      have hmem : ∀ P ∈ [ crossPoly e1.1 e1.2 e2.1 (edgePairVar n m i₀ j₀ 0),
          crossPoly e1.1 e1.2 e2.2 (edgePairVar n m i₀ j₀ 1),
          crossPoly e2.1 e2.2 e1.1 (edgePairVar n m i₀ j₀ 2),
          crossPoly e2.1 e2.2 e1.2 (edgePairVar n m i₀ j₀ 3),
          prodSubSqPoly (edgePairVar n m i₀ j₀ 0) (edgePairVar n m i₀ j₀ 1)
            (edgePairVar n m i₀ j₀ 6) (edgePairVar n m i₀ j₀ 4),
          prodSubSqPoly (edgePairVar n m i₀ j₀ 2) (edgePairVar n m i₀ j₀ 3)
            (edgePairVar n m i₀ j₀ 7) (edgePairVar n m i₀ j₀ 5),
          dotDiffPoly e1.1 e1.2 e2.1 e2.2 (edgePairVar n m i₀ j₀ 8),
          prodEqPoly (edgePairVar n m i₀ j₀ 4) (edgePairVar n m i₀ j₀ 5)
            (edgePairVar n m i₀ j₀ 9),
          prodZeroPoly (edgePairVar n m i₀ j₀ 9) (edgePairVar n m i₀ j₀ 8) ],
          evalSparse N x P = 0 := fun P hP => by
        apply hep_all
        simp only [edgePairEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨i₀, hi₀, j₀, ⟨hj₀, ⟨⟨⟨⟨hlt, hd1⟩, hd2⟩, hd3⟩, hd4⟩⟩, by simpa [m, e1, e2] using hP⟩
      have hc1 := hmem _ List.mem_cons_self
      have hc2 := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hd1' := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hd2' := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      have he1' := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have he2' := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hp' := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))
      have hq' := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      have hqp := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      rw [evalSparse_crossPoly hnN x a b c (edgePairVar_lt hi₀ hj₀ (by omega))] at hc1
      rw [evalSparse_crossPoly hnN x a b d (edgePairVar_lt hi₀ hj₀ (by omega))] at hc2
      rw [evalSparse_crossPoly hnN x c d a (edgePairVar_lt hi₀ hj₀ (by omega))] at hd1'
      rw [evalSparse_crossPoly hnN x c d b (edgePairVar_lt hi₀ hj₀ (by omega))] at hd2'
      rw [evalSparse_prodSubSqPoly x (edgePairVar_lt hi₀ hj₀ (by omega))
        (edgePairVar_lt hi₀ hj₀ (by omega)) (edgePairVar_lt hi₀ hj₀ (by omega))
        (edgePairVar_lt hi₀ hj₀ (by omega))] at he1'
      rw [evalSparse_prodSubSqPoly x (edgePairVar_lt hi₀ hj₀ (by omega))
        (edgePairVar_lt hi₀ hj₀ (by omega)) (edgePairVar_lt hi₀ hj₀ (by omega))
        (edgePairVar_lt hi₀ hj₀ (by omega))] at he2'
      rw [evalSparse_dotDiffPoly hnN x a b c d (edgePairVar_lt hi₀ hj₀ (by omega))] at hp'
      rw [evalSparse_prodEqPoly x (edgePairVar_lt hi₀ hj₀ (by omega))
        (edgePairVar_lt hi₀ hj₀ (by omega)) (edgePairVar_lt hi₀ hj₀ (by omega))] at hq'
      rw [evalSparse_prodZeroPoly x (edgePairVar_lt hi₀ hj₀ (by omega))
        (edgePairVar_lt hi₀ hj₀ (by omega))] at hqp
      have hsign : 0 ≤ cross2 (pts b - pts a) (pts c - pts a) *
            cross2 (pts b - pts a) (pts d - pts a) ∨
          0 ≤ cross2 (pts d - pts c) (pts a - pts c) *
            cross2 (pts d - pts c) (pts b - pts c) ∨
          dot2 (pts b - pts a) (pts d - pts c) = 0 := by
        rcases mul_eq_zero.mp hqp with hq0 | hp0
        · rw [hq0] at hq'
          have hprod0 : x ⟨edgePairVar n m i₀ j₀ 4, edgePairVar_lt hi₀ hj₀ (by omega)⟩ *
              x ⟨edgePairVar n m i₀ j₀ 5, edgePairVar_lt hi₀ hj₀ (by omega)⟩ = 0 := by linarith
          rcases mul_eq_zero.mp hprod0 with he10 | he20
          · left
            dsimp only [pts]
            have h1 : cross2 (ptOfVec hnN x b - ptOfVec hnN x a)
                (ptOfVec hnN x c - ptOfVec hnN x a) =
                x ⟨edgePairVar n m i₀ j₀ 0, edgePairVar_lt hi₀ hj₀ (by omega)⟩ := by linarith
            have h2 : cross2 (ptOfVec hnN x b - ptOfVec hnN x a)
                (ptOfVec hnN x d - ptOfVec hnN x a) =
                x ⟨edgePairVar n m i₀ j₀ 1, edgePairVar_lt hi₀ hj₀ (by omega)⟩ := by linarith
            rw [h1, h2]
            linarith [he1', he10,
              sq_nonneg (x ⟨edgePairVar n m i₀ j₀ 6, edgePairVar_lt hi₀ hj₀ (by omega)⟩)]
          · right; left
            dsimp only [pts]
            have h1 : cross2 (ptOfVec hnN x d - ptOfVec hnN x c)
                (ptOfVec hnN x a - ptOfVec hnN x c) =
                x ⟨edgePairVar n m i₀ j₀ 2, edgePairVar_lt hi₀ hj₀ (by omega)⟩ := by linarith
            have h2 : cross2 (ptOfVec hnN x d - ptOfVec hnN x c)
                (ptOfVec hnN x b - ptOfVec hnN x c) =
                x ⟨edgePairVar n m i₀ j₀ 3, edgePairVar_lt hi₀ hj₀ (by omega)⟩ := by linarith
            rw [h1, h2]
            linarith [he2', he20,
              sq_nonneg (x ⟨edgePairVar n m i₀ j₀ 7, edgePairVar_lt hi₀ hj₀ (by omega)⟩)]
        · right; right
          dsimp only [pts]; linarith
      exact (disjoint_rac_iff_sign
        (fun h => Nat.ne_of_lt hev1.1 (congrArg Fin.val (hinj h)))
        (fun h => hd1 (congrArg Fin.val (hinj h)))
        (fun h => hd2 (congrArg Fin.val (hinj h)))
        (fun h => hd3 (congrArg Fin.val (hinj h)))
        (fun h => hd4 (congrArg Fin.val (hinj h)))
        (hnot_open_idx i₀ hi₀ c) (hnot_open_idx i₀ hi₀ d)
        (hnot_open_idx j₀ hj₀ a)).mpr hsign hcr
  · -- Reverse direction: lift a straight-line RAC drawing `D` to a real zero `x : Fin N → ℝ`.
    intro hdraw
    obtain ⟨D, hRAC⟩ := (hasStraightLineRACDrawing_iff _).mp hdraw
    have hRAC' := (D.isRAC_iff).mp hRAC
    classical
    let pt : ℕ → ℂ := fun u => if h : u < n then D.vertex ⟨u, h⟩ else 0
    have hpt_val : ∀ {u : ℕ} (hu : u < n), pt u = D.vertex ⟨u, hu⟩ := fun hu => by simp [pt, hu]
    let distVal : ℕ → ℕ → ℕ → ℝ := fun u v r =>
      let w := dot2 (pt u - pt v) (pt u - pt v)
      if r = 0 then w else w⁻¹
    let veVal : ℕ → ℕ → ℕ → ℝ := fun w idx r =>
      let e := edges.getD idx (0, 0)
      let a := cross2 (pt e.2 - pt e.1) (pt w - pt e.1)
      let b := dot2 (pt w - pt e.1) (pt w - pt e.2)
      let s := if a = 0 then 0 else a⁻¹
      let t := if 0 ≤ b then Real.sqrt b else 0
      if r = 0 then a
      else if r = 1 then b
      else if r = 2 then s
      else if r = 3 then t
      else if r = 4 then a * s - 1
      else b - t ^ 2
    let epVal : ℕ → ℕ → ℕ → ℝ := fun i j r =>
      let e1 := edges.getD i (0, 0)
      let e2 := edges.getD j (0, 0)
      let c1 := cross2 (pt e1.2 - pt e1.1) (pt e2.1 - pt e1.1)
      let c2 := cross2 (pt e1.2 - pt e1.1) (pt e2.2 - pt e1.1)
      let d1 := cross2 (pt e2.2 - pt e2.1) (pt e1.1 - pt e2.1)
      let d2 := cross2 (pt e2.2 - pt e2.1) (pt e1.2 - pt e2.1)
      let r1 := if 0 ≤ c1 * c2 then Real.sqrt (c1 * c2) else 0
      let r2 := if 0 ≤ d1 * d2 then Real.sqrt (d1 * d2) else 0
      let ev1 := c1 * c2 - r1 ^ 2
      let ev2 := d1 * d2 - r2 ^ 2
      let vp := dot2 (pt e1.2 - pt e1.1) (pt e2.2 - pt e2.1)
      if r = 0 then c1
      else if r = 1 then c2
      else if r = 2 then d1
      else if r = 3 then d2
      else if r = 4 then ev1
      else if r = 5 then ev2
      else if r = 6 then r1
      else if r = 7 then r2
      else if r = 8 then vp
      else ev1 * ev2
    let x : Fin N → ℝ := fun k =>
      if k.val < 2 * n then
        if k.val % 2 = 0 then (pt (k.val / 2)).re else (pt (k.val / 2)).im
      else if k.val < 2 * n + 2 * n * n then
        let off := k.val - 2 * n
        let p := off / 2
        distVal (p / n) (p % n) (off % 2)
      else if k.val < 2 * n + 2 * n * n + 6 * n * m then
        let off := k.val - (2 * n + 2 * n * n)
        let p := off / 6
        veVal (p / m) (p % m) (off % 6)
      else
        let off := k.val - (2 * n + 2 * n * n + 6 * n * m)
        let p := off / 10
        epVal (p / m) (p % m) (off % 10)
    have hpt_eq : ∀ u : Fin n, ptOfVec hnN x u = D.vertex u := by
      intro u
      apply Complex.ext
      · change x ⟨2 * u.val, _⟩ = (D.vertex u).re
        dsimp only [x]
        have h1 : 2 * u.val < 2 * n := by omega
        simp only [h1, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
          pt, u.isLt, ↓reduceDIte]
      · change x ⟨2 * u.val + 1, _⟩ = (D.vertex u).im
        dsimp only [x]
        have h1 : 2 * u.val + 1 < 2 * n := by omega
        have h2 : (2 * u.val + 1) % 2 ≠ 0 := by omega
        have h3 : (2 * u.val + 1) / 2 = u.val := by omega
        simp only [h1, h2, h3, ↓reduceIte, pt, u.isLt, ↓reduceDIte]
    have hdm : ∀ {a b B : ℕ}, b < B → (a * B + b) / B = a ∧ (a * B + b) % B = b := fun hb =>
      ⟨by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hb, Nat.zero_add],
       by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩
    have hx_dist : ∀ {u v r : ℕ} (hu : u < n) (hv : v < n) (hr : r < 2),
        x ⟨distVar n u v r, distVar_lt hu hv hr⟩ = distVal u v r := by
      intro u v r hu hv hr
      have hlt2 : distVar n u v r < 2 * n + 2 * n * n := by
        unfold distVar; have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu; nlinarith
      have hge1 : ¬ distVar n u v r < 2 * n := by unfold distVar; omega
      have hoff : distVar n u v r - 2 * n = 2 * (u * n + v) + r := by unfold distVar; omega
      dsimp only [x]
      simp only [hge1, hlt2, ↓reduceIte, hoff, show (2 * (u * n + v) + r) / 2 = u * n + v by omega,
        show (2 * (u * n + v) + r) % 2 = r by omega, (hdm hv).1, (hdm hv).2]
    have hx_ve : ∀ {w idx r : ℕ} (hw : w < n) (hidx : idx < m) (hr : r < 6),
        x ⟨vtxEdgeVar n m w idx r, vtxEdgeVar_lt hw hidx hr⟩ = veVal w idx r := by
      intro w idx r hw hidx hr
      have hlt3 : vtxEdgeVar n m w idx r < 2 * n + 2 * n * n + 6 * n * m := by
        unfold vtxEdgeVar; have : (w + 1) * m ≤ n * m := Nat.mul_le_mul_right m hw; nlinarith
      have hge1 : ¬ vtxEdgeVar n m w idx r < 2 * n := by unfold vtxEdgeVar; omega
      have hge2 : ¬ vtxEdgeVar n m w idx r < 2 * n + 2 * n * n := by unfold vtxEdgeVar; omega
      have hoff : vtxEdgeVar n m w idx r - (2 * n + 2 * n * n) = 6 * (w * m + idx) + r := by
        unfold vtxEdgeVar; omega
      dsimp only [x]
      simp only [hge1, hge2, hlt3, ↓reduceIte, hoff,
        show (6 * (w * m + idx) + r) / 6 = w * m + idx by omega,
        show (6 * (w * m + idx) + r) % 6 = r by omega, (hdm hidx).1, (hdm hidx).2]
    have hx_ep : ∀ {i j r : ℕ} (hi : i < m) (hj : j < m) (hr : r < 10),
        x ⟨edgePairVar n m i j r, edgePairVar_lt hi hj hr⟩ = epVal i j r := by
      intro i j r hi hj hr
      have hge1 : ¬ edgePairVar n m i j r < 2 * n := by unfold edgePairVar; omega
      have hge2 : ¬ edgePairVar n m i j r < 2 * n + 2 * n * n := by unfold edgePairVar; omega
      have hge3 : ¬ edgePairVar n m i j r < 2 * n + 2 * n * n + 6 * n * m := by
        unfold edgePairVar; omega
      have hoff : edgePairVar n m i j r - (2 * n + 2 * n * n + 6 * n * m) =
          10 * (i * m + j) + r := by unfold edgePairVar; omega
      dsimp only [x]
      simp only [hge1, hge2, hge3, ↓reduceIte, hoff,
        show (10 * (i * m + j) + r) / 10 = i * m + j by omega,
        show (10 * (i * m + j) + r) % 10 = r by omega, (hdm hj).1, (hdm hj).2]
    refine ⟨x, (eval_sparseSumSquares_eq_zero_iff N (racEqs n edges) x).mpr fun P hP => ?_⟩
    simp only [racEqs, List.mem_append] at hP
    rcases hP with (hP | hP) | hP
    · -- Block 2: pairwise vertex distinctness
      simp only [distEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hP
      obtain ⟨u, hu, v, ⟨hv, huv⟩, hP⟩ := hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · change evalSparse N x (dotDiffPoly v u v u (distVar n u v 0)) = 0
        rw [evalSparse_dotDiffPoly hnN x ⟨v, hv⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨u, hu⟩
          (distVar_lt hu hv (by omega)), hpt_eq, hpt_eq, hx_dist hu hv (by omega)]
        simp [distVal, pt, hu, hv]
      · change evalSparse N x (mulSubOneZeroPoly (distVar n u v 0) (distVar n u v 1)) = 0
        rw [evalSparse_mulSubOneZeroPoly x (distVar_lt hu hv (by omega))
          (distVar_lt hu hv (by omega)), hx_dist hu hv (by omega), hx_dist hu hv (by omega)]
        have hne : D.vertex ⟨u, hu⟩ - D.vertex ⟨v, hv⟩ ≠ 0 :=
          sub_ne_zero.mpr (fun h => Nat.ne_of_lt huv (congrArg Fin.val (D.vertex_injective h)))
        have hpos := dot2_self_pos hne
        simp [distVal, pt, hu, hv, mul_inv_cancel₀ hpos.ne']
    · -- Block 3: vertex not on open edge
      simp only [vtxEdgeEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨w, hw, idx, ⟨hidx, _hcond⟩, hP⟩ := hP
      set e := edges.getD idx (0, 0)
      have hev : e.1 < e.2 ∧ e.2 < n := hvalid e (by
        dsimp only [e]; rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx)
      have he1 : e.1 < n := by omega
      have he2 : e.2 < n := hev.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl
      · change evalSparse N x (crossPoly e.1 e.2 w (vtxEdgeVar n m w idx 0)) = 0
        rw [evalSparse_crossPoly hnN x ⟨e.1, he1⟩ ⟨e.2, he2⟩ ⟨w, hw⟩
          (vtxEdgeVar_lt hw hidx (by omega)), hpt_eq, hpt_eq, hpt_eq, hx_ve hw hidx (by omega)]
        dsimp only [veVal]; change cross2 (pt e.2 - pt e.1) (pt w - pt e.1) - _ = 0
        rw [hpt_val he1, hpt_val he2, hpt_val hw, sub_self]
      · change evalSparse N x (dotDiffPoly e.1 w e.2 w (vtxEdgeVar n m w idx 1)) = 0
        rw [evalSparse_dotDiffPoly hnN x ⟨e.1, he1⟩ ⟨w, hw⟩ ⟨e.2, he2⟩ ⟨w, hw⟩
          (vtxEdgeVar_lt hw hidx (by omega)), hpt_eq, hpt_eq, hpt_eq, hx_ve hw hidx (by omega)]
        dsimp only [veVal]; change dot2 (pt w - pt e.1) (pt w - pt e.2) - _ = 0
        rw [hpt_val he1, hpt_val he2, hpt_val hw, sub_self]
      · change evalSparse N x (mulSubOnePoly _ _ _) = 0
        rw [evalSparse_mulSubOnePoly x (vtxEdgeVar_lt hw hidx (by omega))
          (vtxEdgeVar_lt hw hidx (by omega)) (vtxEdgeVar_lt hw hidx (by omega)),
          hx_ve hw hidx (by omega), hx_ve hw hidx (by omega), hx_ve hw hidx (by omega)]
        simp [veVal]
      · change evalSparse N x (subSqPoly _ _ _) = 0
        rw [evalSparse_subSqPoly x (vtxEdgeVar_lt hw hidx (by omega))
          (vtxEdgeVar_lt hw hidx (by omega)) (vtxEdgeVar_lt hw hidx (by omega)),
          hx_ve hw hidx (by omega), hx_ve hw hidx (by omega), hx_ve hw hidx (by omega)]
        simp [veVal]
      · change evalSparse N x (prodZeroPoly _ _) = 0
        rw [evalSparse_prodZeroPoly x (vtxEdgeVar_lt hw hidx (by omega))
          (vtxEdgeVar_lt hw hidx (by omega)),
          hx_ve hw hidx (by omega), hx_ve hw hidx (by omega)]
        have hadj : (canonGraph n edges).Adj ⟨e.1, he1⟩ ⟨e.2, he2⟩ :=
          (canonGraph_adj_iff n edges _ _).mpr
            ⟨fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val h),
              Or.inl (by
                dsimp only [e]
                rw [List.getD_eq_getElem _ _ hidx]
                exact List.getElem_mem hidx)⟩
        have hno := D.vertex_notMem_openSeg hadj ⟨w, hw⟩
        have hpq : D.vertex ⟨e.1, he1⟩ ≠ D.vertex ⟨e.2, he2⟩ :=
          fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val (D.vertex_injective h))
        have hsign := (not_onOpenSeg_iff_sign hpq).mp hno
        dsimp only [veVal]
        simp only [show ¬ (4 = 0) by decide, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide,
          show ¬ (4 = 3) by decide, show ¬ (5 = 0) by decide, show ¬ (5 = 1) by decide,
          show ¬ (5 = 2) by decide, show ¬ (5 = 3) by decide, show ¬ (5 = 4) by decide,
          ↓reduceIte]
        change (cross2 (pt e.2 - pt e.1) (pt w - pt e.1) * _ - 1) * _ = 0
        rw [hpt_val he1, hpt_val he2, hpt_val hw]
        rcases hsign with hc | hb
        · simp only [hc, ↓reduceIte, mul_inv_cancel₀ hc, sub_self, zero_mul]
        · simp only [hb, ↓reduceIte, Real.sq_sqrt hb, sub_self, mul_zero]
    · -- Block 4: disjoint edge-pair RAC conditions
      simp only [edgePairEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨i, hi, j, ⟨hj, hcond⟩, hP⟩ := hP
      set e1 := edges.getD i (0, 0)
      set e2 := edges.getD j (0, 0)
      have hev1 : e1.1 < e1.2 ∧ e1.2 < n := hvalid e1 (by
        dsimp only [e1]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      have hev2 : e2.1 < e2.2 ∧ e2.2 < n := hvalid e2 (by
        dsimp only [e2]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      have ha1 : e1.1 < n := by omega
      have ha2 : e1.2 < n := hev1.2
      have hb1 : e2.1 < n := by omega
      have hb2 : e2.2 < n := hev2.2
      have hep_lt : ∀ r < 10, edgePairVar n m i j r < N := fun r hr => edgePairVar_lt hi hj hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change evalSparse N x (crossPoly e1.1 e1.2 e2.1 (edgePairVar n m i j 0)) = 0
        rw [evalSparse_crossPoly hnN x ⟨e1.1, ha1⟩ ⟨e1.2, ha2⟩ ⟨e2.1, hb1⟩ (hep_lt 0 (by omega)),
          hpt_eq, hpt_eq, hpt_eq, hx_ep hi hj (by omega)]
        dsimp only [epVal]; change cross2 (pt e1.2 - pt e1.1) (pt e2.1 - pt e1.1) - _ = 0
        rw [hpt_val ha1, hpt_val ha2, hpt_val hb1, sub_self]
      · change evalSparse N x (crossPoly e1.1 e1.2 e2.2 (edgePairVar n m i j 1)) = 0
        rw [evalSparse_crossPoly hnN x ⟨e1.1, ha1⟩ ⟨e1.2, ha2⟩ ⟨e2.2, hb2⟩ (hep_lt 1 (by omega)),
          hpt_eq, hpt_eq, hpt_eq, hx_ep hi hj (by omega)]
        dsimp only [epVal]; change cross2 (pt e1.2 - pt e1.1) (pt e2.2 - pt e1.1) - _ = 0
        rw [hpt_val ha1, hpt_val ha2, hpt_val hb2, sub_self]
      · change evalSparse N x (crossPoly e2.1 e2.2 e1.1 (edgePairVar n m i j 2)) = 0
        rw [evalSparse_crossPoly hnN x ⟨e2.1, hb1⟩ ⟨e2.2, hb2⟩ ⟨e1.1, ha1⟩ (hep_lt 2 (by omega)),
          hpt_eq, hpt_eq, hpt_eq, hx_ep hi hj (by omega)]
        dsimp only [epVal]; change cross2 (pt e2.2 - pt e2.1) (pt e1.1 - pt e2.1) - _ = 0
        rw [hpt_val ha1, hpt_val hb1, hpt_val hb2, sub_self]
      · change evalSparse N x (crossPoly e2.1 e2.2 e1.2 (edgePairVar n m i j 3)) = 0
        rw [evalSparse_crossPoly hnN x ⟨e2.1, hb1⟩ ⟨e2.2, hb2⟩ ⟨e1.2, ha2⟩ (hep_lt 3 (by omega)),
          hpt_eq, hpt_eq, hpt_eq, hx_ep hi hj (by omega)]
        dsimp only [epVal]; change cross2 (pt e2.2 - pt e2.1) (pt e1.2 - pt e2.1) - _ = 0
        rw [hpt_val ha2, hpt_val hb1, hpt_val hb2, sub_self]
      · change evalSparse N x (prodSubSqPoly _ _ _ _) = 0
        rw [evalSparse_prodSubSqPoly x (hep_lt 0 (by omega)) (hep_lt 1 (by omega))
            (hep_lt 6 (by omega)) (hep_lt 4 (by omega)), hx_ep hi hj (by omega),
          hx_ep hi hj (by omega), hx_ep hi hj (by omega), hx_ep hi hj (by omega)]
        simp [epVal]
      · change evalSparse N x (prodSubSqPoly _ _ _ _) = 0
        rw [evalSparse_prodSubSqPoly x (hep_lt 2 (by omega)) (hep_lt 3 (by omega))
            (hep_lt 7 (by omega)) (hep_lt 5 (by omega)), hx_ep hi hj (by omega),
          hx_ep hi hj (by omega), hx_ep hi hj (by omega), hx_ep hi hj (by omega)]
        simp [epVal]
      · change evalSparse N x (dotDiffPoly e1.1 e1.2 e2.1 e2.2 (edgePairVar n m i j 8)) = 0
        rw [evalSparse_dotDiffPoly hnN x ⟨e1.1, ha1⟩ ⟨e1.2, ha2⟩ ⟨e2.1, hb1⟩ ⟨e2.2, hb2⟩
          (hep_lt 8 (by omega)), hpt_eq, hpt_eq, hpt_eq, hpt_eq, hx_ep hi hj (by omega)]
        dsimp only [epVal]; change dot2 (pt e1.2 - pt e1.1) (pt e2.2 - pt e2.1) - _ = 0
        rw [hpt_val ha1, hpt_val ha2, hpt_val hb1, hpt_val hb2, sub_self]
      · change evalSparse N x (prodEqPoly _ _ _) = 0
        rw [evalSparse_prodEqPoly x (hep_lt 4 (by omega)) (hep_lt 5 (by omega))
            (hep_lt 9 (by omega)), hx_ep hi hj (by omega), hx_ep hi hj (by omega),
          hx_ep hi hj (by omega)]
        simp [epVal]
      · change evalSparse N x (prodZeroPoly _ _) = 0
        rw [evalSparse_prodZeroPoly x (edgePairVar_lt hi hj (by omega))
          (edgePairVar_lt hi hj (by omega)),
          hx_ep hi hj (by omega), hx_ep hi hj (by omega)]
        have hadj1 : (canonGraph n edges).Adj ⟨e1.1, ha1⟩ ⟨e1.2, ha2⟩ :=
          (canonGraph_adj_iff n edges _ _).mpr
            ⟨fun h => Nat.ne_of_lt hev1.1 (congrArg Fin.val h),
              Or.inl (by
                dsimp only [e1]
                rw [List.getD_eq_getElem _ _ hi]
                exact List.getElem_mem hi)⟩
        have hadj2 : (canonGraph n edges).Adj ⟨e2.1, hb1⟩ ⟨e2.2, hb2⟩ :=
          (canonGraph_adj_iff n edges _ _).mpr
            ⟨fun h => Nat.ne_of_lt hev2.1 (congrArg Fin.val h),
              Or.inl (by
                dsimp only [e2]
                rw [List.getD_eq_getElem _ _ hj]
                exact List.getElem_mem hj)⟩
        have hne_sym : s((⟨e1.1, ha1⟩ : Fin n), ⟨e1.2, ha2⟩) ≠ s(⟨e2.1, hb1⟩, ⟨e2.2, hb2⟩) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hcond.1.1.1.2 (congrArg Fin.val h1)
          · exact hcond.1.1.2 (congrArg Fin.val h1)
        have hsign := (disjoint_rac_iff_sign
          (fun h => Nat.ne_of_lt hev1.1 (congrArg Fin.val (D.vertex_injective h)))
          (fun h => hcond.1.1.1.2 (congrArg Fin.val (D.vertex_injective h)))
          (fun h => hcond.1.1.2 (congrArg Fin.val (D.vertex_injective h)))
          (fun h => hcond.1.2 (congrArg Fin.val (D.vertex_injective h)))
          (fun h => hcond.2 (congrArg Fin.val (D.vertex_injective h)))
          (D.vertex_notMem_openSeg hadj1 ⟨e2.1, hb1⟩)
          (D.vertex_notMem_openSeg hadj1 ⟨e2.2, hb2⟩)
          (D.vertex_notMem_openSeg hadj2 ⟨e1.1, ha1⟩)).mp (hRAC' hadj1 hadj2 hne_sym)
        dsimp only [epVal]
        simp only [show ¬ (9 = 0) by decide, show ¬ (9 = 1) by decide, show ¬ (9 = 2) by decide,
          show ¬ (9 = 3) by decide, show ¬ (9 = 4) by decide, show ¬ (9 = 5) by decide,
          show ¬ (9 = 6) by decide, show ¬ (9 = 7) by decide, show ¬ (9 = 8) by decide,
          show ¬ (8 = 0) by decide, show ¬ (8 = 1) by decide, show ¬ (8 = 2) by decide,
          show ¬ (8 = 3) by decide, show ¬ (8 = 4) by decide, show ¬ (8 = 5) by decide,
          show ¬ (8 = 6) by decide, show ¬ (8 = 7) by decide, ↓reduceIte]
        change ((cross2 (pt e1.2 - pt e1.1) (pt e2.1 - pt e1.1) *
            cross2 (pt e1.2 - pt e1.1) (pt e2.2 - pt e1.1) - _) *
          (cross2 (pt e2.2 - pt e2.1) (pt e1.1 - pt e2.1) *
            cross2 (pt e2.2 - pt e2.1) (pt e1.2 - pt e2.1) - _)) *
          dot2 (pt e1.2 - pt e1.1) (pt e2.2 - pt e2.1) = 0
        rw [hpt_val ha1, hpt_val ha2, hpt_val hb1, hpt_val hb2]
        rcases hsign with hc | hd | hp
        · simp only [hc, ↓reduceIte, Real.sq_sqrt hc, sub_self, zero_mul]
        · simp only [hd, ↓reduceIte, Real.sq_sqrt hd, sub_self, mul_zero, zero_mul]
        · rw [hp, mul_zero]

/-! ### 5. Degree, Variable-Index, and Coefficient-Norm Bounds -/

private theorem list_sum_map_flatMap_le {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

private theorem sparseMul_term_bounds {P Q : SparsePoly} {N d₁ d₂ : ℕ}
    (hP : ∀ t ∈ P, t.2.length ≤ d₁ ∧ ∀ v ∈ t.2, v < N)
    (hQ : ∀ t ∈ Q, t.2.length ≤ d₂ ∧ ∀ v ∈ t.2, v < N) :
    (∀ t ∈ sparseMul P Q, t.2.length ≤ d₁ + d₂ ∧ ∀ v ∈ t.2, v < N) ∧
      ((sparseMul P Q).map fun t => t.1.natAbs).sum ≤
        (P.map fun t => t.1.natAbs).sum * (Q.map fun t => t.1.natAbs).sum := by
  constructor
  · intro t ht
    rw [mem_sparseMul_iff] at ht
    obtain ⟨t1, ht1, t2, ht2, rfl⟩ := ht
    have h1 := hP t1 ht1; have h2 := hQ t2 ht2
    refine ⟨by simp; omega, fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact h1.2 v hv1
    · exact h2.2 v hv2
  · induction P with
    | nil => simp [sparseMul_nil]
    | cons t1 P ih =>
      have ih' := ih (fun t ht => hP t (List.mem_cons_of_mem t1 ht))
      simp only [sparseMul_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        Nat.add_mul]
      refine Nat.add_le_add ?_ ih'
      clear ih ih' hP hQ
      induction Q with
      | nil => simp
      | cons t2 Q ihQ =>
        simp only [List.map_cons, List.sum_cons, Int.natAbs_mul, Nat.mul_add]
        exact Nat.add_le_add_left ihQ _

/-- Validity bounds for `racPoly n edges`: degree `≤ 4`, all variables `< racNumVars n m`, and
sum of absolute coefficients `≤ 2 ^ racBits n m`. -/
theorem racPoly_valid_bounds (n : ℕ) (edges : List (ℕ × ℕ)) (hvalid : ValidCanonEdges n edges) :
    (∀ t ∈ racPoly n edges, t.2.length ≤ 4 ∧ ∀ v ∈ t.2, v < racNumVars n edges.length) ∧
      ((racPoly n edges).map fun t => t.1.natAbs).sum ≤ 2 ^ racBits n edges.length := by
  set m := edges.length
  set N := racNumVars n m
  have hnN : 2 * n ≤ N := by unfold N racNumVars; omega
  have hdot_ok : ∀ {a b c d t : ℕ}, xVar a < N → yVar a < N → xVar b < N → yVar b < N →
      xVar c < N → yVar c < N → xVar d < N → yVar d < N → t < N →
      (∀ s ∈ dotDiffPoly a b c d t, s.2.length ≤ 2 ∧ ∀ v ∈ s.2, v < N) ∧
        ((dotDiffPoly a b c d t).map fun s => s.1.natAbs).sum ≤ 9 := by
    intro a b c d t ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 ht
    refine ⟨fun s hs => ?_, by simp [dotDiffPoly]⟩
    simp only [dotDiffPoly, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption⟩
  have hcross_ok : ∀ {a b c t : ℕ}, xVar a < N → yVar a < N → xVar b < N → yVar b < N →
      xVar c < N → yVar c < N → t < N →
      (∀ s ∈ crossPoly a b c t, s.2.length ≤ 2 ∧ ∀ v ∈ s.2, v < N) ∧
        ((crossPoly a b c t).map fun s => s.1.natAbs).sum ≤ 9 := by
    intro a b c t ha1 ha2 hb1 hb2 hc1 hc2 ht
    refine ⟨fun s hs => ?_, by simp [crossPoly]⟩
    simp only [crossPoly, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption⟩
  have hsmall_ok : ∀ (P : SparsePoly), (P.map fun s => s.1.natAbs).sum ≤ 9 →
      (∀ s ∈ P, s.2.length ≤ 2 ∧ ∀ v ∈ s.2, v < N) →
      (∀ s ∈ P, s.2.length ≤ 2 ∧ ∀ v ∈ s.2, v < N) ∧ (P.map fun s => s.1.natAbs).sum ≤ 9 :=
    fun _ h1 h2 => ⟨h2, h1⟩
  have heq_ok : ∀ P ∈ racEqs n edges,
      (∀ t ∈ P, t.2.length ≤ 2 ∧ ∀ v ∈ t.2, v < N) ∧
        (P.map fun t => t.1.natAbs).sum ≤ 9 := by
    intro P hP
    have hxlt : ∀ u < n, xVar u < N ∧ yVar u < N := fun u hu => by
      unfold xVar yVar; omega
    have hmem1 : ∀ {a : ℕ}, a < N → ∀ z ∈ ([a] : List ℕ), z < N := fun ha _ hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact ha
    have hmem2 : ∀ {a b : ℕ}, a < N → b < N → ∀ z ∈ ([a, b] : List ℕ), z < N := by
      intro a b ha hb z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    simp only [racEqs, List.mem_append] at hP
    rcases hP with (hP | hP) | hP
    · simp only [distEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hP
      obtain ⟨u, hu, v, ⟨hv, _⟩, hP⟩ := hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      have hdv0 := distVar_lt (m := m) hu hv (by omega : 0 < 2)
      have hdv1 := distVar_lt (m := m) hu hv (by omega : 1 < 2)
      have hxu := hxlt u hu; have hxv := hxlt v hv
      rcases hP with rfl | rfl
      · exact hdot_ok hxv.1 hxv.2 hxu.1 hxu.2 hxv.1 hxv.2 hxu.1 hxu.2 hdv0
      · exact hsmall_ok _ (by simp [mulSubOneZeroPoly]) fun t ht => by
          simp only [mulSubOneZeroPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨by simp, hmem2 hdv0 hdv1⟩
          · exact ⟨by simp, fun _ hz => by simp at hz⟩
    · simp only [vtxEdgeEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨w, hw, idx, ⟨hidx, _⟩, hP⟩ := hP
      set e := edges.getD idx (0, 0)
      have hev : e.1 < e.2 ∧ e.2 < n := hvalid e (by
        dsimp only [e]; rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx)
      have he1 : e.1 < n := by omega
      have he2 : e.2 < n := hev.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      have hve : ∀ r < 6, vtxEdgeVar n m w idx r < N := fun r hr => vtxEdgeVar_lt hw hidx hr
      have hxw := hxlt w hw; have hx1 := hxlt e.1 he1; have hx2 := hxlt e.2 he2
      rcases hP with rfl | rfl | rfl | rfl | rfl
      · exact hcross_ok hx1.1 hx1.2 hx2.1 hx2.2 hxw.1 hxw.2 (hve 0 (by omega))
      · exact hdot_ok hx1.1 hx1.2 hxw.1 hxw.2 hx2.1 hx2.2 hxw.1 hxw.2 (hve 1 (by omega))
      · exact hsmall_ok _ (by simp [mulSubOnePoly]) fun t ht => by
          simp only [mulSubOnePoly, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨by simp, hmem1 (hve 4 (by omega))⟩
          · exact ⟨by simp, hmem2 (hve 0 (by omega)) (hve 2 (by omega))⟩
          · exact ⟨by simp, fun _ hz => by simp at hz⟩
      · exact hsmall_ok _ (by simp [subSqPoly]) fun t ht => by
          simp only [subSqPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨by simp, hmem1 (hve 5 (by omega))⟩
          · exact ⟨by simp, hmem1 (hve 1 (by omega))⟩
          · exact ⟨by simp, hmem2 (hve 3 (by omega)) (hve 3 (by omega))⟩
      · exact hsmall_ok _ (by simp [prodZeroPoly]) fun t ht => by
          simp only [prodZeroPoly, List.mem_singleton] at ht; subst ht
          exact ⟨by simp, hmem2 (hve 4 (by omega)) (hve 5 (by omega))⟩
    · simp only [edgePairEqs, List.mem_flatMap, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨i, hi, j, ⟨hj, _⟩, hP⟩ := hP
      set e1 := edges.getD i (0, 0)
      set e2 := edges.getD j (0, 0)
      have hev1 : e1.1 < e1.2 ∧ e1.2 < n := hvalid e1 (by
        dsimp only [e1]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      have hev2 : e2.1 < e2.2 ∧ e2.2 < n := hvalid e2 (by
        dsimp only [e2]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      have ha1 : e1.1 < n := by omega
      have ha2 : e1.2 < n := hev1.2
      have hb1 : e2.1 < n := by omega
      have hb2 : e2.2 < n := hev2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      have hep : ∀ r < 10, edgePairVar n m i j r < N := fun r hr => edgePairVar_lt hi hj hr
      have hxa1 := hxlt e1.1 ha1; have hxa2 := hxlt e1.2 ha2
      have hxb1 := hxlt e2.1 hb1; have hxb2 := hxlt e2.2 hb2
      have hpss_ok : ∀ {a b c d : ℕ}, a < N → b < N → c < N → d < N →
          (∀ t ∈ prodSubSqPoly a b c d, t.2.length ≤ 2 ∧ ∀ v ∈ t.2, v < N) ∧
            ((prodSubSqPoly a b c d).map fun t => t.1.natAbs).sum ≤ 9 := fun ha hb hc hd =>
        hsmall_ok _ (by simp [prodSubSqPoly]) fun t ht => by
          simp only [prodSubSqPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨by simp, hmem1 hd⟩
          · exact ⟨by simp, hmem2 ha hb⟩
          · exact ⟨by simp, hmem2 hc hc⟩
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcross_ok hxa1.1 hxa1.2 hxa2.1 hxa2.2 hxb1.1 hxb1.2 (hep 0 (by omega))
      · exact hcross_ok hxa1.1 hxa1.2 hxa2.1 hxa2.2 hxb2.1 hxb2.2 (hep 1 (by omega))
      · exact hcross_ok hxb1.1 hxb1.2 hxb2.1 hxb2.2 hxa1.1 hxa1.2 (hep 2 (by omega))
      · exact hcross_ok hxb1.1 hxb1.2 hxb2.1 hxb2.2 hxa2.1 hxa2.2 (hep 3 (by omega))
      · exact hpss_ok (hep 0 (by omega)) (hep 1 (by omega)) (hep 6 (by omega)) (hep 4 (by omega))
      · exact hpss_ok (hep 2 (by omega)) (hep 3 (by omega)) (hep 7 (by omega)) (hep 5 (by omega))
      · exact hdot_ok hxa1.1 hxa1.2 hxa2.1 hxa2.2 hxb1.1 hxb1.2 hxb2.1 hxb2.2 (hep 8 (by omega))
      · exact hsmall_ok _ (by simp [prodEqPoly]) fun t ht => by
          simp only [prodEqPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨by simp, hmem1 (hep 9 (by omega))⟩
          · exact ⟨by simp, hmem2 (hep 4 (by omega)) (hep 5 (by omega))⟩
      · exact hsmall_ok _ (by simp [prodZeroPoly]) fun t ht => by
          simp only [prodZeroPoly, List.mem_singleton] at ht; subst ht
          exact ⟨by simp, hmem2 (hep 9 (by omega)) (hep 8 (by omega))⟩
  have hlen_dist : (distEqs n).length ≤ n * (n * 2) := by
    dsimp only [distEqs]
    refine (list_sum_map_flatMap_le _ _ (n * 2) fun _ _ => ?_).trans (by simp)
    exact (list_sum_map_flatMap_le _ _ 2 fun _ _ => by simp).trans
      (Nat.mul_le_mul_right 2 ((List.length_filter_le _ _).trans (by simp)))
  have hlen_ve : (vtxEdgeEqs n edges).length ≤ n * (m * 5) := by
    dsimp only [vtxEdgeEqs]
    refine (list_sum_map_flatMap_le _ _ (m * 5) fun _ _ => ?_).trans (by simp)
    exact (list_sum_map_flatMap_le _ _ 5 fun _ _ => by simp).trans
      (Nat.mul_le_mul_right 5 ((List.length_filter_le _ _).trans (by simp [m])))
  have hlen_ep : (edgePairEqs n edges).length ≤ m * (m * 9) := by
    dsimp only [edgePairEqs]
    refine (list_sum_map_flatMap_le _ _ (m * 9) fun _ _ => ?_).trans (by simp [m])
    exact (list_sum_map_flatMap_le _ _ 9 fun _ _ => by simp).trans
      (Nat.mul_le_mul_right 9 ((List.length_filter_le _ _).trans (by simp [m])))
  have hlen_eqs : (racEqs n edges).length ≤ 9 * (n + m) ^ 2 := by
    simp only [racEqs, List.length_append]
    nlinarith
  have hss : ∀ (L : List SparsePoly),
      (∀ P ∈ L, (∀ t ∈ P, t.2.length ≤ 2 ∧ ∀ v ∈ t.2, v < N) ∧
        (P.map fun t => t.1.natAbs).sum ≤ 9) →
      (∀ t ∈ sparseSumSquares L, t.2.length ≤ 4 ∧ ∀ v ∈ t.2, v < N) ∧
        ((sparseSumSquares L).map fun t => t.1.natAbs).sum ≤ 81 * L.length := by
    intro L hL
    induction L with
    | nil => simp [sparseSumSquares_nil]
    | cons P L ih =>
      have hP := hL P List.mem_cons_self
      have htail := ih fun Q hQ => hL Q (List.mem_cons_of_mem P hQ)
      have hmul := sparseMul_term_bounds hP.1 hP.1
      simp only [sparseSumSquares_cons, List.mem_append, List.map_append, List.sum_append,
        List.length_cons]
      refine ⟨fun t ht => ht.elim (hmul.1 t) (htail.1 t), ?_⟩
      have h81 : ((sparseMul P P).map fun t => t.1.natAbs).sum ≤ 81 :=
        hmul.2.trans (Nat.mul_le_mul hP.2 hP.2)
      omega
  have hres := hss (racEqs n edges) heq_ok
  refine ⟨hres.1, hres.2.trans ?_⟩
  have hsq_pow : ∀ k : ℕ, k ^ 2 ≤ 2 ^ (2 * k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      rcases k with _ | k
      · norm_num
      · nlinarith [Nat.one_le_two_pow (n := 2 * (k + 1))]
  have hbound : 81 * (9 * (n + m) ^ 2) ≤ 2 ^ (2 * (n + m) + 12) := by
    rw [pow_add]
    have h4096 : (2 : ℕ) ^ 12 = 4096 := by decide
    rw [h4096]
    have := hsq_pow (n + m)
    nlinarith
  exact (Nat.mul_le_mul_left 81 hlen_eqs).trans hbound

/-! ### 6. Polynomial-Time Computability of `racPoly` -/

section PolyTimeRAC

attribute [local fun_prop] listGetElem?_getD_comp listGetD_comp sparseSumSquares_polyTime

/-- `racNumVars` is computable in unary in polynomial time. -/
theorem racNumVars_polyTime {γ : Type} {enc : γ ↪ List Bool} {n m : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => racNumVars (n x) (m x)) enc encUnary := by
  polytime [racNumVars]

/-- `racBits` is computable in unary in polynomial time. -/
theorem racBits_polyTime {γ : Type} {enc : γ ↪ List Bool} {n m : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => racBits (n x) (m x)) enc encUnary := by
  polytime [racBits]

private theorem crossPoly_polyTime {γ : Type} {enc : γ ↪ List Bool} {a b c t : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => crossPoly (a x) (b x) (c x) (t x)) enc encSparsePoly := by
  polytime [crossPoly, xVar, yVar]

private theorem dotDiffPoly_polyTime {γ : Type} {enc : γ ↪ List Bool} {a b c d t : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => dotDiffPoly (a x) (b x) (c x) (d x) (t x)) enc
      encSparsePoly := by
  polytime [dotDiffPoly, xVar, yVar]

attribute [local fun_prop] crossPoly_polyTime dotDiffPoly_polyTime

private theorem distEqs_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => distEqs (n x)) enc (encList encSparsePoly) := by
  unfold distEqs
  refine flatMapWithInput (range.comp hn) ?_
  refine flatMapWithInput (by polytime) ?_
  polytime [mulSubOneZeroPoly, distVar]

private theorem vtxEdgeEqs_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {edges : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hedges : ComputableInPolyTime edges enc (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x => vtxEdgeEqs (n x) (edges x)) enc (encList encSparsePoly) := by
  unfold vtxEdgeEqs
  refine flatMapWithInput (range.comp hn) ?_
  refine flatMapWithInput (by polytime) ?_
  polytime [mulSubOnePoly, subSqPoly, prodZeroPoly, vtxEdgeVar]

private theorem edgePairEqs_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {edges : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hedges : ComputableInPolyTime edges enc (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x => edgePairEqs (n x) (edges x)) enc (encList encSparsePoly) := by
  unfold edgePairEqs
  refine flatMapWithInput (by fun_prop) ?_
  refine flatMapWithInput (by polytime) ?_
  polytime [prodSubSqPoly, prodEqPoly, prodZeroPoly, edgePairVar]

attribute [local fun_prop] distEqs_polyTime vtxEdgeEqs_polyTime edgePairEqs_polyTime

/-- `racEqs` is computable in polynomial time. -/
theorem racEqs_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {edges : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hedges : ComputableInPolyTime edges enc (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x => racEqs (n x) (edges x)) enc (encList encSparsePoly) := by
  polytime [racEqs]

attribute [local fun_prop] racEqs_polyTime

/-- `racPoly` is computable in polynomial time. -/
theorem racPoly_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {edges : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hedges : ComputableInPolyTime edges enc (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x => racPoly (n x) (edges x)) enc encSparsePoly := by
  polytime [racPoly]

end PolyTimeRAC

end Papers.arxiv_2308_10600
