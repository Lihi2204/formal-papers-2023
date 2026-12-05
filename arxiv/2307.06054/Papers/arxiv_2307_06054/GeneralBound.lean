module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06054.RandomWalk

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# General Transit Bound, Cycle Colourings, and Disjoint Four-Cycles

Universal bounds on $2$-step transit probability pairs $P_2(R, B) \in D_d$ for balanced
$2$-colourings of $d$-regular graphs, connectedness rigidity at positive extreme points,
explicit and joined colourings on cycle graphs achieving $\mathcal{P}((C_n)) = D_2$, and the
exact region $\mathrm{SymConv}\{(0, 0), (1 / 2, 2 / 3), (1, 1)\}$ for disjoint unions of
$4$-cycles, proved under standard Lean axioms.

## Main declarations

* **Universal $D_d$ bound and rigidity**: `normalizedInternalDegree`,
  `normalizedInternalDegree_eq_one_sub_boundary`, `stayProb_two_le_normalizedInternalDegree`,
  `sq_normalizedInternalDegree_le_stayProb_two`, `sq_stayProb_two_le_of_isBalancedColoring`,
  `piecewiseLinear_le_stayProb_two`, `mem_symConvexHull_of_alpha_bounds`,
  `stayProbPair_mem_transitBoundRegion`, `asymptoticTransitSet_subset_transitBoundRegion`,
  `stayProbPair_ne_extreme_of_connected`.
* **Cycle colourings and joining**: `transitBoundRegion_two`, `cycleConsecutiveRed`,
  `stayProbPair_cycleConsecutiveRed`, `cycleAlternatingRed`, `stayProbPair_cycleAlternatingRed`,
  `cycleAsymmetricRed`, `stayProbPair_cycleAsymmetricRed`, `joinCycleSet`,
  `abs_stayProb_two_joinCycleSet_sub_le`, `asymptoticTransitSet_cycleSeq`,
  `asymptoticTransitSet_torusSeq_one`.
* **Disjoint copies and $4$-cycles**: `disjointCopies`, `copySlice`, `disjointCopiesSet`,
  `inducedDegree_disjointCopies`, `isRegularOfDegree_disjointCopies`,
  `stayProb_two_disjointCopies`, `convex_asymptoticTransitSet_disjointCopies`,
  `stayProbPair_disjointCopies_cycleGraph_four_mem`,
  `asymptoticTransitSet_disjointCopies_cycleGraph_four`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Section 3, Theorem 3 `\label{main:thm}` (lines 148--189): `normalizedInternalDegree`,
  `stayProb_two_le_normalizedInternalDegree`, `sq_normalizedInternalDegree_le_stayProb_two`,
  `sq_stayProb_two_le_of_isBalancedColoring`, `piecewiseLinear_le_stayProb_two`,
  `stayProbPair_mem_transitBoundRegion`, `stayProbPair_ne_extreme_of_connected`.
* Section 4 (lines 190--230) and Section 6 (line 545): `transitBoundRegion_two`,
  `stayProbPair_cycleConsecutiveRed`, `stayProbPair_cycleAlternatingRed`,
  `stayProbPair_cycleAsymmetricRed`, `abs_stayProb_two_joinCycleSet_sub_le`,
  `asymptoticTransitSet_cycleSeq`, `disjointCopies`, `convex_asymptoticTransitSet_disjointCopies`,
  `asymptoticTransitSet_disjointCopies_cycleGraph_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph
open scoped Finset BigOperators

/-! ### 1. Normalized Internal Degree, Universal Bound $D_d$, and Connectedness Rigidity -/

section GeneralBound

private lemma combo3_mem {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {p₁ p₂ p₃ q : ℝ × ℝ}
    (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C) (hp₃ : p₃ ∈ C) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hq : q = w₁ • p₁ + w₂ • p₂ + w₃ • p₃) : q ∈ C := by
  subst hq; by_cases h12 : w₁ + w₂ = 0
  · simpa [show w₁ = 0 by linarith, show w₂ = 0 by linarith, show w₃ = 1 by linarith] using hp₃
  · have hpos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm h12)
    have hsub := hC hp₁ hp₂ (div_nonneg hw₁ hpos.le) (div_nonneg hw₂ hpos.le)
      (by rw [← add_div, div_self h12])
    have htot := hC hsub hp₃ hpos.le hw₃ hsum
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12] at htot

/-- The normalized internal degree $\alpha(S) = I(S) / (|S| d)$ of a vertex subset `S`. -/
noncomputable def normalizedInternalDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) : ℝ :=
  (internalDegreeSum G S : ℝ) / (#S * (d : ℝ))

lemma normalizedInternalDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) :
    normalizedInternalDegree G d S = (internalDegreeSum G S : ℝ) / (#S * (d : ℝ)) := by rfl

section FixedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma mul_normalizedInternalDegree {d : ℕ} (hd : 0 < d) {S : Finset V} (hS : S.Nonempty) :
    (#S : ℝ) * (d : ℝ) * normalizedInternalDegree G d S = internalDegreeSum G S := by
  rw [normalizedInternalDegree_def, mul_div_cancel₀ _
    (mul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne') (Nat.cast_ne_zero.mpr hd.ne'))]

lemma normalizedInternalDegree_nonneg {d : ℕ} (hd : 0 < d) {S : Finset V} (hS : S.Nonempty) :
    0 ≤ normalizedInternalDegree G d S :=
  normalizedInternalDegree_def G d S ▸ div_nonneg (Nat.cast_nonneg _)
    (mul_pos (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr hd)).le

lemma normalizedInternalDegree_le_one {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hS : S.Nonempty) : normalizedInternalDegree G d S ≤ 1 := by
  rw [normalizedInternalDegree_def, div_le_one
    (mul_pos (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr hd))]
  have h := internalDegreeSum_add_card_edgeBoundaryFinset hreg S
  rw [Nat.mul_comm] at h; exact_mod_cast (by omega : internalDegreeSum G S ≤ #S * d)

/-- On a nonempty `d`-regular graph (`0 < d`), balanced `(R, B)` satisfies
`α(R) = 1 - 2 |∂(R)| / (|V| d)`. -/
theorem normalizedInternalDegree_eq_one_sub_boundary [Nonempty V] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    normalizedInternalDegree G d R =
      1 - (2 * #(G.edgeBoundaryFinset R) : ℝ) / (Fintype.card V * (d : ℝ)) := by
  have hsum : (internalDegreeSum G R : ℝ) + #(G.edgeBoundaryFinset R) = d * #R := by
    exact_mod_cast internalDegreeSum_add_card_edgeBoundaryFinset hreg R
  have hcard : (Fintype.card V : ℝ) = 2 * #R := by exact_mod_cast hbal.two_mul_card_left.symm
  have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbal.nonempty_left.card_pos.ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [normalizedInternalDegree_def, hcard]; field_simp; linarith

/-- On a `d`-regular graph, balanced colour classes have equal normalized internal degree. -/
theorem normalizedInternalDegree_eq_of_isBalancedColoring {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    normalizedInternalDegree G d B = normalizedInternalDegree G d R := by
  rw [normalizedInternalDegree_def, normalizedInternalDegree_def,
    internalDegreeSum_eq_of_isBalancedColoring hreg hbal, hbal.card_eq]

private lemma sum_sq_and_deg {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hS : S.Nonempty) :
    (#S : ℝ) * (d : ℝ) ^ 2 * stayProb G 2 S = ∑ v ∈ S, (inducedDegree G S v : ℝ) ^ 2 ∧
      (∑ v ∈ S, (inducedDegree G S v : ℝ)) =
        (#S : ℝ) * (d : ℝ) * normalizedInternalDegree G d S := by
  refine ⟨?_, by rw [mul_normalizedInternalDegree hd hS, internalDegreeSum_def]; push_cast; rfl⟩
  rw [stayProb_two_eq_sum_sq_div hreg hd hS, mul_div_cancel₀ _ (mul_ne_zero
    (Nat.cast_ne_zero.mpr hS.card_pos.ne') (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd.ne')))]

/-- Exact identity `∑_{v ∈ S} d_S(v) (d - d_S(v)) = |S| d^2 (α(S) - P_2(S))`. -/
theorem sum_inducedDegree_mul_sub {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hS : S.Nonempty) :
    ∑ v ∈ S, (inducedDegree G S v : ℝ) * ((d : ℝ) - inducedDegree G S v) =
      (#S : ℝ) * (d : ℝ) ^ 2 * (normalizedInternalDegree G d S - stayProb G 2 S) := by
  obtain ⟨hprob, hdeg⟩ := sum_sq_and_deg hd hreg hS
  have hexp : (∑ v ∈ S, (inducedDegree G S v : ℝ) * ((d : ℝ) - inducedDegree G S v)) =
      (d : ℝ) * (∑ v ∈ S, (inducedDegree G S v : ℝ)) -
        ∑ v ∈ S, (inducedDegree G S v : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hdeg, mul_sub, hprob]; ring

/-- Upper bound `P_2(S) ≤ α(S)` on any nonempty subset of a `d`-regular graph (`0 < d`). -/
theorem stayProb_two_le_normalizedInternalDegree {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) {S : Finset V} (hS : S.Nonempty) :
    stayProb G 2 S ≤ normalizedInternalDegree G d S := by
  have hnonneg : 0 ≤ ∑ v ∈ S, (inducedDegree G S v : ℝ) * ((d : ℝ) - inducedDegree G S v) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (by
      have hle : (inducedDegree G S v : ℝ) ≤ d := by
        exact_mod_cast inducedDegree_le_of_isRegularOfDegree hreg S v
      linarith)
  rw [sum_inducedDegree_mul_sub hd hreg hS] at hnonneg
  linarith [nonneg_of_mul_nonneg_right hnonneg
    (mul_pos (Nat.cast_pos.mpr hS.card_pos) (pow_pos (Nat.cast_pos.mpr hd) 2))]

/-- Parabola lower bound `α(S)^2 ≤ P_2(S)` on any nonempty subset of a `d`-regular graph. -/
theorem sq_normalizedInternalDegree_le_stayProb_two {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) {S : Finset V} (hS : S.Nonempty) :
    normalizedInternalDegree G d S ^ 2 ≤ stayProb G 2 S := by
  obtain ⟨hprob, hdeg⟩ := sum_sq_and_deg hd hreg hS
  let α := normalizedInternalDegree G d S
  have hnonneg : 0 ≤ ∑ v ∈ S, ((inducedDegree G S v : ℝ) - α * d) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsplit : ∀ v : V, ((inducedDegree G S v : ℝ) - α * d) ^ 2 =
      ((inducedDegree G S v : ℝ) ^ 2 - 2 * (α * d) * inducedDegree G S v) + (α * d) ^ 2 :=
    fun _ ↦ by ring
  simp_rw [hsplit] at hnonneg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, ← hprob, hdeg] at hnonneg
  have hid : ((#S : ℝ) * (d : ℝ) ^ 2 * stayProb G 2 S - 2 * (α * d) * ((#S : ℝ) * d * α)) +
      (#S : ℝ) * (α * d) ^ 2 = (#S : ℝ) * (d : ℝ) ^ 2 * (stayProb G 2 S - α ^ 2) := by ring
  rw [hid] at hnonneg
  linarith [nonneg_of_mul_nonneg_right hnonneg
    (mul_pos (Nat.cast_pos.mpr hS.card_pos) (pow_pos (Nat.cast_pos.mpr hd) 2))]

/-- Parabolic mutual bounds `P_2(R)^2 ≤ P_2(B)` and `P_2(B)^2 ≤ P_2(R)` for balanced `(R, B)`. -/
theorem sq_stayProb_two_le_of_isBalancedColoring [Nonempty V] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    stayProb G 2 R ^ 2 ≤ stayProb G 2 B ∧ stayProb G 2 B ^ 2 ≤ stayProb G 2 R := by
  have hrec : ∀ {X Y : Finset V}, IsBalancedColoring X Y →
      stayProb G 2 X ^ 2 ≤ stayProb G 2 Y := by
    intro X Y hXY
    have hsq : stayProb G 2 X ^ 2 ≤ normalizedInternalDegree G d X ^ 2 := by
      nlinarith [stayProb_two_le_normalizedInternalDegree hd hreg hXY.nonempty_left,
        stayProb_nonneg G 2 X]
    rw [← normalizedInternalDegree_eq_of_isBalancedColoring hreg hXY] at hsq
    exact hsq.trans (sq_normalizedInternalDegree_le_stayProb_two hd hreg hXY.nonempty_right)
  exact ⟨hrec hbal, hrec hbal.symm⟩

/-- Integrality piecewise-linear lower bound `((α(S) d (2 l + 1) - l (l + 1)) / d^2) ≤ P_2(S)`. -/
theorem piecewiseLinear_le_stayProb_two {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hS : S.Nonempty) (l : ℕ) :
    (normalizedInternalDegree G d S * d * (2 * (l : ℝ) + 1) - (l : ℝ) * (l + 1)) / (d : ℝ) ^ 2 ≤
      stayProb G 2 S := by
  have hint : ∀ k : ℕ, (2 * (l : ℝ) + 1) * k - (l : ℝ) * (l + 1) ≤ (k : ℝ) ^ 2 := fun k ↦ by
    have hprod : 0 ≤ ((k : ℝ) - l) * ((k : ℝ) - (l + 1)) := by
      rcases le_or_gt k l with hkl | hlk
      · have hk_le : (k : ℝ) ≤ l := Nat.cast_le.mpr hkl
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hk1 : (l : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlk
        exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ S) ↦ hint (inducedDegree G S v)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    (sum_sq_and_deg hd hreg hS).2] at hsum
  have hd2pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd) 2
  rw [stayProb_two_eq_sum_sq_div hreg hd hS,
    div_le_div_iff₀ hd2pos (mul_pos (Nat.cast_pos.mpr hS.card_pos) hd2pos)]; nlinarith

end FixedGraph

/-- Planar box-to-hull principle: if `(0, 0)`, `(1, 1)`, and `(α, g)` lie in `symConvexHull S`
with `0 ≤ g ≤ α ≤ 1`, then `[g, α] × [g, α] ⊆ symConvexHull S`. -/
theorem mem_symConvexHull_of_alpha_bounds {S : Set (ℝ × ℝ)} {α g x y : ℝ}
    (h0 : (0, 0) ∈ symConvexHull S) (h1 : (1, 1) ∈ symConvexHull S)
    (hag : (α, g) ∈ symConvexHull S) (hg0 : 0 ≤ g) (hga : g ≤ α) (ha1 : α ≤ 1)
    (hx_lo : g ≤ x) (hx_hi : x ≤ α) (hy_lo : g ≤ y) (hy_hi : y ≤ α) :
    (x, y) ∈ symConvexHull S := by
  have hconv := convex_symConvexHull S
  have hdiag : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t, t) ∈ symConvexHull S := fun t ht0 ht1 ↦ by
    simpa using hconv h0 h1 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hord : ∀ u v : ℝ, g ≤ v → v ≤ u → u ≤ α → (u, v) ∈ symConvexHull S := by
    intro u v hgv hvu hua; rcases eq_or_lt_of_le hga with rfl | hlt
    · rw [le_antisymm hua (hgv.trans hvu), le_antisymm (hvu.trans hua) hgv]; exact hdiag g hg0 ha1
    · have hsub : 0 < α - g := sub_pos.mpr hlt
      let s := (u - g) / (α - g); let t := (v - g) / (α - g)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hgv) hsub.le
      have hts : t ≤ s := div_le_div_of_nonneg_right (by linarith) hsub.le
      have hs1 : s ≤ 1 := (div_le_one hsub).mpr (by linarith)
      refine combo3_mem hconv (hdiag g hg0 (hga.trans ha1)) hag (hdiag α (hg0.trans hga) ha1)
        (w₁ := 1 - s) (w₂ := s - t) (w₃ := t) (by linarith) (by linarith) ht0 (by ring) ?_
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, s, t] <;> field_simp <;> ring
  rcases le_total y x with hyx | hxy
  · exact hord x y hy_lo hyx hx_hi
  · exact swap_mem_symConvexHull (hord y x hx_lo hxy hy_hi)

/-- Every balanced $2$-colouring `(R, B)` of a nonempty `d`-regular graph (`0 < d`) satisfies
`stayProbPair G 2 R B ∈ transitBoundRegion d`. -/
theorem stayProbPair_mem_transitBoundRegion {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 0 < d) {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d)
    {R B : Finset V} (hbal : IsBalancedColoring R B) :
    stayProbPair G 2 R B ∈ transitBoundRegion d := by
  let α := normalizedInternalDegree G d R
  have hαB := normalizedInternalDegree_eq_of_isBalancedColoring hreg hbal
  have hα0 := normalizedInternalDegree_nonneg (G := G) hd hbal.nonempty_left
  have hα1 := normalizedInternalDegree_le_one hd hreg hbal.nonempty_left
  have hx_hi := stayProb_two_le_normalizedInternalDegree hd hreg hbal.nonempty_left
  have hy_hi := hαB ▸ stayProb_two_le_normalizedInternalDegree hd hreg hbal.nonempty_right
  rcases eq_or_lt_of_le hα1 with hα_eq | hα_lt
  · have hx_lo := sq_normalizedInternalDegree_le_stayProb_two hd hreg hbal.nonempty_left
    have hy_lo := hαB ▸ sq_normalizedInternalDegree_le_stayProb_two hd hreg hbal.nonempty_right
    exact (show stayProbPair G 2 R B = (1, 1) by
      rw [stayProbPair_def]; ext <;> simp <;> nlinarith) ▸ one_mem_transitBoundRegion hd
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    let l : ℕ := ⌊α * d⌋₊
    have hl_lt : l < d := (Nat.floor_lt (mul_nonneg hα0 hd_pos.le)).mpr (by nlinarith)
    have hl_le : (l : ℝ) ≤ α * d := Nat.floor_le (mul_nonneg hα0 hd_pos.le)
    have hlt_succ : α * d < (l : ℝ) + 1 := Nat.lt_floor_add_one (α * d)
    let t : ℝ := α * d - l
    let g : ℝ := (α * d * (2 * (l : ℝ) + 1) - (l : ℝ) * (l + 1)) / (d : ℝ) ^ 2
    have hconv_eq : (1 - t) • ((l : ℝ) / d, ((l : ℝ) / d) ^ 2) +
        t • (((l + 1 : ℕ) : ℝ) / d, (((l + 1 : ℕ) : ℝ) / d) ^ 2) = (α, g) := by
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Nat.cast_add,
        Nat.cast_one, t, g] <;> field_simp <;> ring
    have hag : (α, g) ∈ transitBoundRegion d :=
      hconv_eq ▸ (convex_transitBoundRegion d) (mem_transitBoundRegion_of_le hl_lt.le)
        (mem_transitBoundRegion_of_le (Nat.succ_le_of_lt hl_lt))
        (by simp [t]; linarith) (by simp [t]; linarith) (by ring)
    have hga : g ≤ α := by
      have hfst := congrArg Prod.fst hconv_eq; have hsnd := congrArg Prod.snd hconv_eq
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hfst hsnd
      have hu0 : ((l : ℝ) / d) ^ 2 ≤ (l : ℝ) / d := by
        nlinarith [div_nonneg (Nat.cast_nonneg l) hd_pos.le,
          (div_le_one hd_pos).mpr (Nat.cast_le.mpr hl_lt.le)]
      have hu1 : (((l + 1 : ℕ) : ℝ) / d) ^ 2 ≤ ((l + 1 : ℕ) : ℝ) / d := by
        nlinarith [div_nonneg (Nat.cast_nonneg (l + 1)) hd_pos.le,
          (div_le_one hd_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hl_lt))]
      nlinarith [show 0 ≤ t by simp [t]; linarith, show 0 ≤ 1 - t by simp [t]; linarith]
    have hg0 : 0 ≤ g := (transitBoundRegion_subset_unitSquare d hag).2.1
    have hy_lo : g ≤ stayProb G 2 B := by
      simpa [g, hαB] using piecewiseLinear_le_stayProb_two hd hreg hbal.nonempty_right l
    rw [transitBoundRegion_def] at hag ⊢; rw [stayProbPair_def]
    exact mem_symConvexHull_of_alpha_bounds
      (transitBoundRegion_def d ▸ zero_mem_transitBoundRegion d)
      (transitBoundRegion_def d ▸ one_mem_transitBoundRegion hd) hag hg0 hga hα1
      (piecewiseLinear_le_stayProb_two hd hreg hbal.nonempty_left l) hx_hi hy_lo hy_hi

/-- For any family of nonempty `d`-regular graphs (`0 < d`),
`asymptoticTransitSet G ⊆ transitBoundRegion d`. -/
theorem asymptoticTransitSet_subset_transitBoundRegion {ι : Type*} {V : ι → Type*}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] [∀ k, Nonempty (V k)] {d : ℕ} (hd : 0 < d)
    {G : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (G k).Adj]
    (hreg : ∀ k, (G k).IsRegularOfDegree d) : asymptoticTransitSet G ⊆ transitBoundRegion d :=
  asymptoticTransitSet_subset_of_forall (isClosed_transitBoundRegion d) fun k _ _ hbal ↦
    stayProbPair_mem_transitBoundRegion hd (hreg k) hbal

/-- Connectedness rigidity: on any finite connected `d`-regular graph (`0 < d`), no balanced
$2$-colouring achieves a positive extreme point `((l : ℝ) / d, ((l : ℝ) / d) ^ 2)` (`0 < l`). -/
theorem stayProbPair_ne_extreme_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {d l : ℕ} (hd : 0 < d) (hl0 : 0 < l) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (hconn : G.Connected) {R B : Finset V}
    (hbal : IsBalancedColoring R B) :
    stayProbPair G 2 R B ≠ ((l : ℝ) / d, ((l : ℝ) / d) ^ 2) := by
  have _ : Nonempty V := hconn.nonempty
  intro heq; rw [stayProbPair_def, Prod.mk.injEq] at heq; obtain ⟨hR, hB⟩ := heq
  have hle1 := hR ▸ stayProb_two_le_normalizedInternalDegree hd hreg hbal.nonempty_left
  have hle2 : normalizedInternalDegree G d R ^ 2 ≤ ((l : ℝ) / d) ^ 2 := by
    have h := sq_normalizedInternalDegree_le_stayProb_two hd hreg hbal.nonempty_right
    rwa [normalizedInternalDegree_eq_of_isBalancedColoring hreg hbal, hB] at h
  have hld0 : 0 < (l : ℝ) / d := div_pos (Nat.cast_pos.mpr hl0) (Nat.cast_pos.mpr hd)
  have hα_eq : normalizedInternalDegree G d R = (l : ℝ) / d := by
    nlinarith [normalizedInternalDegree_nonneg (G := G) hd hbal.nonempty_left]
  have hsum0 : ∑ v ∈ R, (inducedDegree G R v : ℝ) * ((d : ℝ) - inducedDegree G R v) = 0 := by
    rw [sum_inducedDegree_mul_sub hd hreg hbal.nonempty_left, hα_eq, hR, sub_self, mul_zero]
  have hterm0 : ∀ v ∈ R, inducedDegree G R v = 0 ∨ inducedDegree G R v = d := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (by
      have hle : (inducedDegree G R v : ℝ) ≤ d := by
        exact_mod_cast inducedDegree_le_of_isRegularOfDegree hreg R v
      linarith)).mp hsum0
    exact fun v hv ↦ (mul_eq_zero.mp (hall v hv)).imp Nat.cast_eq_zero.mp
      fun h ↦ by exact_mod_cast (sub_eq_zero.mp h).symm
  have hpos_sum : 0 < internalDegreeSum G R := by
    have hpos : 0 < (#R : ℝ) * (d : ℝ) * normalizedInternalDegree G d R :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hbal.nonempty_left.card_pos) (Nat.cast_pos.mpr hd))
        (hα_eq ▸ hld0)
    rw [mul_normalizedInternalDegree hd hbal.nonempty_left] at hpos; exact_mod_cast hpos
  obtain ⟨v₀, hv₀R, hv₀_pos⟩ : ∃ v₀ ∈ R, 0 < inducedDegree G R v₀ := by
    rw [internalDegreeSum_def] at hpos_sum; by_contra! hall0
    have := Finset.sum_eq_zero fun v (hv : v ∈ R) ↦ Nat.le_zero.mp (hall0 v hv); omega
  have hstep : ∀ {u w : V}, u ∈ R → inducedDegree G R u = d → G.Adj u w →
      w ∈ R ∧ inducedDegree G R w = d := fun hu hud hadj ↦ by
    have hwR := (inducedDegree_eq_degree_iff (G := G)).mp (hud.trans (hreg.degree_eq _).symm)
      ((G.mem_neighborFinset _ _).mpr hadj)
    exact ⟨hwR, (hterm0 _ hwR).resolve_left (pos_inducedDegree_iff.mpr ⟨_, hu, hadj.symm⟩).ne'⟩
  have hallR : ∀ x : V, x ∈ R := fun x ↦ by
    obtain ⟨p⟩ := hconn v₀ x
    suffices ∀ {y z : V} (q : G.Walk y z), y ∈ R → inducedDegree G R y = d →
        z ∈ R ∧ inducedDegree G R z = d from
      (this p hv₀R ((hterm0 v₀ hv₀R).resolve_left hv₀_pos.ne')).1
    intro y z q; induction q with
    | nil => exact fun hy hyd ↦ ⟨hy, hyd⟩
    | cons hadj _ ih => exact fun hy hyd ↦ let ⟨hwR, hwd⟩ := hstep hy hyd hadj; ih hwR hwd
  have hcard1 : #R = Fintype.card V := by
    rw [Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ hallR x⟩, Finset.card_univ]
  have := hbal.two_mul_card_left; have := Fintype.card_pos (α := V); omega

end GeneralBound

/-! ### 2. Simple $2$-Regular Examples on $C_{4k}$ -/

section FourCycleExamples

/-- Explicit generator characterization of `transitBoundRegion 2`. -/
theorem transitBoundRegion_two :
    transitBoundRegion 2 = symConvexHull {(0, 0), (1 / 2, 1 / 4), (1, 1)} := by
  rw [transitBoundRegion_def]; congr 1; ext p
  simp only [Set.mem_image, Set.mem_Icc, Nat.zero_le, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨l, hl, rfl⟩; interval_cases l <;> norm_num,
    by rintro (rfl | rfl | rfl); exacts [⟨0, by decide, by norm_num⟩,
      ⟨1, by decide, by norm_num⟩, ⟨2, by decide, by norm_num⟩]⟩

private def cyclePrev {n : ℕ} (hn : 1 ≤ n) (v : Fin n) : Fin n :=
  ⟨if v.val = 0 then n - 1 else v.val - 1, by split_ifs <;> omega⟩

private def cycleNext {n : ℕ} (hn : 1 ≤ n) (v : Fin n) : Fin n :=
  ⟨if v.val + 1 = n then 0 else v.val + 1, by split_ifs <;> omega⟩

@[simp] private lemma cyclePrev_val {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    (cyclePrev hn v).val = if v.val = 0 then n - 1 else v.val - 1 := rfl

@[simp] private lemma cycleNext_val {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    (cycleNext hn v).val = if v.val + 1 = n then 0 else v.val + 1 := rfl

private lemma isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; exact fun _ ↦ cycleGraph_degree_three_le

private lemma inducedDegree_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (v : Fin n) :
    inducedDegree (cycleGraph n) S v = (if cyclePrev (by omega) v ∈ S then 1 else 0) +
      (if cycleNext (by omega) v ∈ S then 1 else 0) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hne : cyclePrev hn1 v ≠ cycleNext hn1 v := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [cyclePrev_val, cycleNext_val] at hv
    split_ifs at hv <;> omega
  have hnbhd : (cycleGraph n).neighborFinset v = {cyclePrev hn1 v, cycleNext hn1 v} := by
    subst hm; rw [cycleGraph_neighborFinset]
    have hp : v - 1 = cyclePrev hn1 v := by
      ext; rcases Nat.eq_zero_or_pos v.val with hv0 | hvp
      · have hvz : v = 0 := Fin.ext hv0; subst hvz; simp [cyclePrev]
      · have h1v : (1 : Fin (m + 3)) ≤ v := Fin.le_def.mpr (show 1 ≤ v.val from hvp)
        rw [Fin.sub_val_of_le h1v, cyclePrev_val, ite_eq_right hvp.ne']; rfl
    have hn' : v + 1 = cycleNext hn1 v := by
      ext; rw [Fin.val_add, cycleNext_val, show (1 : Fin (m + 3)).val = 1 from rfl]
      split_ifs with h; exacts [by simp [h], Nat.mod_eq_of_lt (by omega)]
    rw [hp, hn']
  rw [inducedDegree_eq_card_neighborFinset_filter, hnbhd]
  by_cases h1 : cyclePrev hn1 v ∈ S <;> by_cases h2 : cycleNext hn1 v ∈ S
  · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]
  · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
  · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
  · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]

private lemma inducedDegree_cycleGraph_filter (n : ℕ) (hn : 3 ≤ n) (P : ℕ → Prop)
    [DecidablePred P] (v : Fin n) :
    inducedDegree (cycleGraph n) (Finset.univ.filter fun i : Fin n ↦ P i.val) v =
      (if P (if v.val = 0 then n - 1 else v.val - 1) then 1 else 0) +
        (if P (if v.val + 1 = n then 0 else v.val + 1) then 1 else 0) := by
  rw [inducedDegree_cycleGraph_eq hn]; simp

private def cycleGraphCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) : cycleGraph m₁ ≃g cycleGraph m₂ :=
  h ▸ SimpleGraph.Iso.refl

/-- The consecutive half `{i : Fin (4 * k) | i.val < 2 * k}` on `cycleGraph (4 * k)`. -/
def cycleConsecutiveRed (k : ℕ) : Finset (Fin (4 * k)) := Finset.univ.filter (·.val < 2 * k)

lemma cycleConsecutiveRed_def (k : ℕ) :
    cycleConsecutiveRed k = Finset.univ.filter (·.val < 2 * k) := by rfl

@[simp, grind =] lemma mem_cycleConsecutiveRed {k : ℕ} {i : Fin (4 * k)} :
    i ∈ cycleConsecutiveRed k ↔ i.val < 2 * k := by simp [cycleConsecutiveRed_def]

private lemma stayProb_cycleArc_eq {k : ℕ} (hk : 1 ≤ k) {S : Finset (Fin (4 * k))}
    (hc : #S = 2 * k) {a b : Fin (4 * k)} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hdeg : ∀ i ∈ S, inducedDegree (cycleGraph (4 * k)) S i =
      if i ∈ ({a, b} : Finset (Fin (4 * k))) then 1 else 2) :
    stayProb (cycleGraph (4 * k)) 2 S = 1 - 3 / (4 * (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEsub : ({a, b} : Finset (Fin (4 * k))) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [ha, Finset.mem_singleton.mp hx' ▸ hb]
  have hsq : ∀ i ∈ S, (inducedDegree (cycleGraph (4 * k)) S i : ℝ) ^ 2 =
      4 - if i ∈ ({a, b} : Finset (Fin (4 * k))) then 3 else 0 := fun i hi ↦ by
    rw [hdeg i hi]; split_ifs <;> norm_num
  rw [stayProb_two_eq_sum_sq_div (isRegularOfDegree_cycleGraph (by omega)) (by decide)
      (Finset.card_pos.mp (by omega)), Finset.sum_congr rfl hsq, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hEsub,
    Finset.sum_const, nsmul_eq_mul, hc, Finset.card_pair hab]; push_cast; field_simp; ring

/-- For `1 ≤ k`, `cycleConsecutiveRed k` and its complement form a balanced colouring of
`cycleGraph (4 * k)` with `stayProbPair = (1 - 3 / (4 * k), 1 - 3 / (4 * k))`. -/
theorem stayProbPair_cycleConsecutiveRed {k : ℕ} (hk : 1 ≤ k) :
    IsBalancedColoring (cycleConsecutiveRed k) (cycleConsecutiveRed k)ᶜ ∧
      stayProbPair (cycleGraph (4 * k)) 2 (cycleConsecutiveRed k) (cycleConsecutiveRed k)ᶜ =
        (1 - 3 / (4 * (k : ℝ)), 1 - 3 / (4 * (k : ℝ))) := by
  have hcardR : #(cycleConsecutiveRed k) = 2 * k :=
    (Finset.card_bij (fun (i : Fin (2 * k)) _ ↦ (⟨i.val, by omega⟩ : Fin (4 * k)))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, mem_cycleConsecutiveRed.mp hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
      |>.trans (by simp)
  have hbal := isBalancedColoring_compl (V := Fin (4 * k))
    (by rw [Fintype.card_fin, hcardR]; omega)
  have hprobR := stayProb_cycleArc_eq hk hcardR (a := ⟨0, by omega⟩) (b := ⟨2 * k - 1, by omega⟩)
    (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega) (by simp; omega)
    (by simp; omega) fun i hi ↦ by
      have := mem_cycleConsecutiveRed.mp hi
      rw [cycleConsecutiveRed_def,
        inducedDegree_cycleGraph_filter (4 * k) (by omega) (· < 2 * k)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega
  have hcompl : (cycleConsecutiveRed k)ᶜ = Finset.univ.filter fun i ↦ ¬i.val < 2 * k := by
    ext; simp
  have hprobB := stayProb_cycleArc_eq hk (hbal.card_eq.symm.trans hcardR)
    (a := ⟨2 * k, by omega⟩) (b := ⟨4 * k - 1, by omega⟩)
    (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega) (by simp) (by simp; omega)
    fun i hi ↦ by
      have : ¬i.val < 2 * k := by simpa using hi
      rw [hcompl, inducedDegree_cycleGraph_filter (4 * k) (by omega) (fun x ↦ ¬x < 2 * k)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega
  exact ⟨hbal, by rw [stayProbPair_def, hprobR, hprobB]⟩

/-- The alternating even-index colour class `{i : Fin (4 * k) | i.val % 2 = 0}`. -/
def cycleAlternatingRed (k : ℕ) : Finset (Fin (4 * k)) := Finset.univ.filter (·.val % 2 = 0)

lemma cycleAlternatingRed_def (k : ℕ) :
    cycleAlternatingRed k = Finset.univ.filter (·.val % 2 = 0) := by rfl

@[simp, grind =] lemma mem_cycleAlternatingRed {k : ℕ} {i : Fin (4 * k)} :
    i ∈ cycleAlternatingRed k ↔ i.val % 2 = 0 := by simp [cycleAlternatingRed_def]

/-- For `1 ≤ k`, `cycleAlternatingRed k` and its complement form a balanced colouring of
`cycleGraph (4 * k)` with `stayProbPair = (0, 0)`. -/
theorem stayProbPair_cycleAlternatingRed {k : ℕ} (hk : 1 ≤ k) :
    IsBalancedColoring (cycleAlternatingRed k) (cycleAlternatingRed k)ᶜ ∧
      stayProbPair (cycleGraph (4 * k)) 2 (cycleAlternatingRed k) (cycleAlternatingRed k)ᶜ =
        (0, 0) := by
  have _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  have hcardR : #(cycleAlternatingRed k) = 2 * k :=
    (Finset.card_bij (fun (i : Fin (2 * k)) _ ↦ (⟨2 * i.val, by omega⟩ : Fin (4 * k)))
      (fun _ _ ↦ by simp) (fun i₁ _ i₂ _ h ↦ Fin.ext (by
        have hv : 2 * i₁.val = 2 * i₂.val := by simpa using congrArg Fin.val h
        omega))
      (fun j hj ↦ ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by
        have := mem_cycleAlternatingRed.mp hj; simp; omega)⟩)).symm.trans (by simp)
  have hbal := isBalancedColoring_compl (V := Fin (4 * k))
    (by rw [Fintype.card_fin, hcardR]; omega)
  have hzero : ∀ {S : Finset (Fin (4 * k))}, S.Nonempty →
      (∀ i ∈ S, inducedDegree (cycleGraph (4 * k)) S i = 0) →
      stayProb (cycleGraph (4 * k)) 2 S = 0 := fun hne hd ↦ by
    rw [stayProb_two_eq_sum_sq_div (isRegularOfDegree_cycleGraph (by omega)) (by decide) hne,
      Finset.sum_eq_zero fun i hi ↦ by simp [hd i hi], zero_div]
  have hcompl : (cycleAlternatingRed k)ᶜ = Finset.univ.filter fun i ↦ ¬i.val % 2 = 0 := by
    ext; simp
  have hR : stayProb (cycleGraph (4 * k)) 2 (cycleAlternatingRed k) = 0 :=
    hzero hbal.nonempty_left fun i hi ↦ by
      have := mem_cycleAlternatingRed.mp hi
      rw [cycleAlternatingRed_def,
        inducedDegree_cycleGraph_filter (4 * k) (by omega) (· % 2 = 0)]; split_ifs <;> omega
  have hB : stayProb (cycleGraph (4 * k)) 2 (cycleAlternatingRed k)ᶜ = 0 :=
    hzero hbal.nonempty_right fun i hi ↦ by
      have : ¬i.val % 2 = 0 := by simpa using hi
      rw [hcompl, inducedDegree_cycleGraph_filter (4 * k) (by omega) (fun x ↦ ¬x % 2 = 0)]
      split_ifs <;> omega
  exact ⟨hbal, by rw [stayProbPair_def, hR, hB]⟩

/-- The asymmetric colour class `{i : Fin (4 * k) | i.val < 3 * k ∧ (i.val + 1) % 3 ≠ 0}`. -/
def cycleAsymmetricRed (k : ℕ) : Finset (Fin (4 * k)) :=
  Finset.univ.filter fun i ↦ i.val < 3 * k ∧ (i.val + 1) % 3 ≠ 0

lemma cycleAsymmetricRed_def (k : ℕ) : cycleAsymmetricRed k =
    Finset.univ.filter fun i ↦ i.val < 3 * k ∧ (i.val + 1) % 3 ≠ 0 := by rfl

@[simp, grind =] lemma mem_cycleAsymmetricRed {k : ℕ} {i : Fin (4 * k)} :
    i ∈ cycleAsymmetricRed k ↔ i.val < 3 * k ∧ (i.val + 1) % 3 ≠ 0 := by
  simp [cycleAsymmetricRed_def]

/-- For `1 ≤ k`, `cycleAsymmetricRed k` and its complement form a balanced colouring of
`cycleGraph (4 * k)` with `stayProbPair = (1 / 4, 1 / 2 - 1 / (4 * k))`. -/
theorem stayProbPair_cycleAsymmetricRed {k : ℕ} (hk : 1 ≤ k) :
    IsBalancedColoring (cycleAsymmetricRed k) (cycleAsymmetricRed k)ᶜ ∧
      stayProbPair (cycleGraph (4 * k)) 2 (cycleAsymmetricRed k) (cycleAsymmetricRed k)ᶜ =
        (1 / 4, 1 / 2 - 1 / (4 * (k : ℝ))) := by
  have _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  have hcardR : #(cycleAsymmetricRed k) = 2 * k :=
    (Finset.card_bij (s := Finset.univ)
      (fun (p : Fin 2 × Fin k) _ ↦ (⟨3 * p.2.val + p.1.val, by omega⟩ : Fin (4 * k)))
      (fun p _ ↦ by have := p.1.isLt; have := p.2.isLt; simp only [mem_cycleAsymmetricRed]; omega)
      (fun p₁ _ p₂ _ h ↦ by
        have := p₁.1.isLt; have := p₁.2.isLt; have := p₂.1.isLt; have := p₂.2.isLt
        have hv : 3 * p₁.2.val + p₁.1.val = 3 * p₂.2.val + p₂.1.val := by
          simpa using congrArg Fin.val h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun i hi ↦ by
        obtain ⟨_, _⟩ := mem_cycleAsymmetricRed.mp hi
        exact ⟨(⟨i.val % 3, by omega⟩, ⟨i.val / 3, by omega⟩), Finset.mem_univ _,
          Fin.ext (by simp; omega)⟩)).symm.trans (by simp)
  have hbal := isBalancedColoring_compl (V := Fin (4 * k))
    (by rw [Fintype.card_fin, hcardR]; omega)
  have hreg := isRegularOfDegree_cycleGraph (n := 4 * k) (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprobR : stayProb (cycleGraph (4 * k)) 2 (cycleAsymmetricRed k) = 1 / 4 := by
    have hsum1 : ∑ i ∈ cycleAsymmetricRed k,
        (inducedDegree (cycleGraph (4 * k)) (cycleAsymmetricRed k) i : ℝ) ^ 2 =
        ∑ _ ∈ cycleAsymmetricRed k, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨_, _⟩ := mem_cycleAsymmetricRed.mp hi
      have hd : inducedDegree (cycleGraph (4 * k)) (cycleAsymmetricRed k) i = 1 := by
        rw [cycleAsymmetricRed_def, inducedDegree_cycleGraph_filter (4 * k) (by omega)
          (fun x ↦ x < 3 * k ∧ (x + 1) % 3 ≠ 0)]; split_ifs <;> omega
      simp [hd]
    rw [stayProb_two_eq_sum_sq_div hreg (by decide) hbal.nonempty_left, hsum1, Finset.sum_const,
      nsmul_eq_mul, hcardR]; push_cast; field_simp; ring
  have hprobB : stayProb (cycleGraph (4 * k)) 2 (cycleAsymmetricRed k)ᶜ =
      1 / 2 - 1 / (4 * (k : ℝ)) := by
    let B := (cycleAsymmetricRed k)ᶜ
    have hcardB : #B = 2 * k := hbal.card_eq.symm.trans hcardR
    have hB_flt : B = Finset.univ.filter fun i ↦ ¬(i.val < 3 * k ∧ (i.val + 1) % 3 ≠ 0) := by
      ext i; simp [B]
    let f₁ : Fin k ↪ Fin (4 * k) := ⟨fun j ↦ ⟨3 * j.val + 2, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have hv : 3 * j₁.val + 2 = 3 * j₂.val + 2 := by simpa using congrArg Fin.val h
      omega)⟩
    let f₂ : Fin k ↪ Fin (4 * k) := ⟨fun j ↦ ⟨3 * k + j.val, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have hv : 3 * k + j₁.val = 3 * k + j₂.val := by simpa using congrArg Fin.val h
      omega)⟩
    have hf₁ : ∀ j, (f₁ j).val = 3 * j.val + 2 := fun _ ↦ rfl
    have hf₂ : ∀ j, (f₂ j).val = 3 * k + j.val := fun _ ↦ rfl
    have hdisj : Disjoint (Finset.univ.map f₁) (Finset.univ.map f₂) :=
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨j₂, _, h₂⟩ := Finset.mem_map.mp hx₂
        have hv := congrArg Fin.val h₂; rw [hf₂, hf₁] at hv; omega
    have hB_eq : B = Finset.univ.map f₁ ∪ Finset.univ.map f₂ := by
      ext i; simp only [B, Finset.mem_compl, mem_cycleAsymmetricRed, Finset.mem_union,
        Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun hi ↦ ?_, fun h ↦ ?_⟩
      · by_cases hlt : i.val < 3 * k
        · exact Or.inl ⟨⟨i.val / 3, by omega⟩, Fin.ext (by rw [hf₁]; simp; omega)⟩
        · exact Or.inr ⟨⟨i.val - 3 * k, by omega⟩, Fin.ext (by rw [hf₂]; simp; omega)⟩
      · rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> [rw [hf₁]; rw [hf₂]] <;> (have := j.isLt; omega)
    let gB : Fin (4 * k) → ℝ := fun v ↦ (inducedDegree (cycleGraph (4 * k)) B v : ℝ) ^ 2
    have hcomb : ∀ j : Fin k, gB (f₁ j) + gB (f₂ j) =
        4 - if j = (⟨k - 1, by omega⟩ : Fin k) then 2 else 0 := fun j ↦ by
      have hj_lt : j.val < k := j.isLt
      have hd₁ : inducedDegree (cycleGraph (4 * k)) B (f₁ j) =
          if j.val + 1 = k then 1 else 0 := by
        rw [hB_flt, inducedDegree_cycleGraph_filter (4 * k) (by omega)
          (fun x ↦ ¬(x < 3 * k ∧ (x + 1) % 3 ≠ 0)), hf₁,
          ite_eq_right (by omega : 3 * j.val + 2 ≠ 0),
          ite_eq_right (by omega : 3 * j.val + 2 + 1 ≠ 4 * k)]; split_ifs <;> omega
      have hd₂ : inducedDegree (cycleGraph (4 * k)) B (f₂ j) =
          if j.val + 1 = k then 1 else 2 := by
        rw [hB_flt, inducedDegree_cycleGraph_filter (4 * k) (by omega)
          (fun x ↦ ¬(x < 3 * k ∧ (x + 1) % 3 ≠ 0)), hf₂,
          ite_eq_right (by omega : 3 * k + j.val ≠ 0)]
        by_cases hlast : j.val + 1 = k
        · rw [ite_eq_left (by omega : 3 * k + j.val + 1 = 4 * k), ite_eq_left hlast]
          split_ifs <;> omega
        · rw [ite_eq_right (by omega : 3 * k + j.val + 1 ≠ 4 * k), ite_eq_right hlast]
          split_ifs <;> omega
      have hj_iff : j.val + 1 = k ↔ j = ⟨k - 1, by omega⟩ :=
        ⟨fun h ↦ Fin.ext (by simp; omega), fun h ↦ by rw [h]; simp; omega⟩
      dsimp only [gB]; rw [hd₁, hd₂]; simp only [hj_iff]; split_ifs <;> norm_num
    have hsumB : ∑ v ∈ B, gB v =
        ∑ j : Fin k, (4 - if j = (⟨k - 1, by omega⟩ : Fin k) then (2 : ℝ) else 0) := by
      rw [hB_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hcomb j
    have hite : (∑ j : Fin k, if j = (⟨k - 1, by omega⟩ : Fin k) then (2 : ℝ) else 0) = 2 := by
      simp
    rw [stayProb_two_eq_sum_sq_div hreg (by decide) hbal.nonempty_right,
      show (cycleAsymmetricRed k)ᶜ = B from rfl, hcardB]
    change (∑ v ∈ B, gB v) / _ = _
    rw [hsumB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hite]; push_cast; field_simp; ring
  exact ⟨hbal, by rw [stayProbPair_def, hprobR, hprobB]⟩

/-- Swapped asymmetric balanced colouring on `cycleGraph (4 * k)`. -/
theorem stayProbPair_cycleAsymmetricRed_swap {k : ℕ} (hk : 1 ≤ k) :
    IsBalancedColoring (cycleAsymmetricRed k)ᶜ (cycleAsymmetricRed k) ∧
      stayProbPair (cycleGraph (4 * k)) 2 (cycleAsymmetricRed k)ᶜ (cycleAsymmetricRed k) =
        (1 / 2 - 1 / (4 * (k : ℝ)), 1 / 4) := by
  obtain ⟨hbal, hp⟩ := stayProbPair_cycleAsymmetricRed hk
  exact ⟨hbal.symm, by rw [← stayProbPair_swap, hp]; rfl⟩

end FourCycleExamples

/-! ### 3. Joining Cycle Colourings and $\mathcal{P}((C_n)) = D_2$ -/

section CycleJoining

private lemma pos_right_of_fin_mul {m n : ℕ} (i : Fin (m * n)) : 0 < n := by
  by_contra! h; have := i.isLt; simp [Nat.le_zero.mp h] at this

private def blockOffsetEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun i := (⟨i.val / n, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
    ⟨i.val % n, Nat.mod_lt _ (pos_right_of_fin_mul i)⟩)
  left_inv := fun ⟨q, r⟩ ↦ by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 r
    ext <;> dsimp <;> [rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero];
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]]
  right_inv i := Fin.ext (by simp [Nat.div_add_mod'])

private lemma sum_fin_ite_lt {M : Type*} [AddCommMonoid M] (a b : ℕ) (c₁ c₂ : M) :
    (∑ q : Fin (a + b), if q.val < a then c₁ else c₂) = a • c₁ + b • c₂ := by
  rw [Fin.sum_univ_add]; simp

private lemma exists_nat_weights_approx {w₁ w₂ δ : ℝ} (hw₁ : 0 ≤ w₁) (_hw₂ : 0 ≤ w₂)
    (_hsum : w₁ + w₂ = 1) (hδ : 0 < δ) :
    ∃ a b : ℕ, 0 < a + b ∧ |(a : ℝ) / (a + b) - w₁| < δ := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / δ)
  have hQ_pos : (0 : ℝ) < Q := (div_pos zero_lt_one hδ).trans hQ
  have hinv_lt : 1 / (Q : ℝ) < δ := (div_lt_iff₀ hQ_pos).mpr (by
    have := (div_lt_iff₀ hδ).mp hQ; linarith)
  let a : ℕ := ⌊w₁ * Q⌋₊
  have hab : a + (Q - a) = Q := Nat.add_sub_of_le (Nat.floor_le_of_le (by nlinarith))
  have herr : |(a : ℝ) / (a + (Q - a : ℕ)) - w₁| ≤ 1 / (Q : ℝ) := by
    have hab_c : (a : ℝ) + (Q - a : ℕ) = Q := by exact_mod_cast hab
    have hsub : (a : ℝ) / Q - w₁ = ((a : ℝ) - w₁ * Q) / Q := by field_simp
    rw [hab_c, hsub, abs_div, abs_of_pos hQ_pos, div_le_div_iff_of_pos_right hQ_pos, abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one (w₁ * Q)],
      by linarith [Nat.floor_le (mul_nonneg hw₁ hQ_pos.le)]⟩
  exact ⟨a, Q - a, Nat.pos_of_ne_zero (by have := Nat.cast_pos.mp hQ_pos; omega),
    herr.trans_lt hinv_lt⟩

private lemma approx_convex_combo {a b : ℕ} (hab : 0 < a + b) {w₁ w₂ x₁ x₂ u₁ u₂ X δ₁ δ₂ δ₃ : ℝ}
    (hw : w₁ + w₂ = 1) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1)
    (hX : |X - ((a : ℝ) / (a + b) * x₁ + (b : ℝ) / (a + b) * x₂)| ≤ δ₁)
    (hwa : |(a : ℝ) / (a + b) - w₁| < δ₂) (hu₁ : |x₁ - u₁| < δ₃) (hu₂ : |x₂ - u₂| < δ₃) :
    |X - (w₁ * u₁ + w₂ * u₂)| < δ₁ + δ₂ + δ₃ := by
  let w₁' := (a : ℝ) / (a + b); let w₂' := (b : ℝ) / (a + b)
  have hw' : w₁' + w₂' = 1 := by
    have hne : (a : ℝ) + b ≠ 0 := by exact_mod_cast hab.ne'
    dsimp [w₁', w₂']; rw [← add_div, div_self hne]
  have hid : (w₁' * x₁ + w₂' * x₂) - (w₁ * u₁ + w₂ * u₂) =
      (w₁' - w₁) * (x₁ - x₂) + (w₁ * (x₁ - u₁) + w₂ * (x₂ - u₂)) := by
    rw [show w₂' = 1 - w₁' by linarith, show w₂ = 1 - w₁ by linarith]; ring
  have h1 := hid ▸ abs_add_le ((w₁' - w₁) * (x₁ - x₂)) (w₁ * (x₁ - u₁) + w₂ * (x₂ - u₂))
  have h2 : |(w₁' - w₁) * (x₁ - x₂)| ≤ |w₁' - w₁| := by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |x₁ - x₂| ≤ 1) (abs_nonneg (w₁' - w₁))
  have h3 := abs_add_le (w₁ * (x₁ - u₁)) (w₂ * (x₂ - u₂))
  rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂] at h3
  have h4 : w₁ * |x₁ - u₁| + w₂ * |x₂ - u₂| ≤ δ₃ := by
    have := mul_le_mul_of_nonneg_left (le_of_lt hu₁) hw₁
    have := mul_le_mul_of_nonneg_left (le_of_lt hu₂) hw₂
    have : w₁ * δ₃ + w₂ * δ₃ = δ₃ := by rw [← add_mul, hw, one_mul]
    linarith
  linarith [abs_sub_le X (w₁' * x₁ + w₂' * x₂) (w₁ * u₁ + w₂ * u₂)]

/-- Joining `a` blocks of `S₁` and `b` blocks of `S₂` on `Fin ((a + b) * n)`. -/
def joinCycleSet (a b : ℕ) {n : ℕ} (S₁ S₂ : Finset (Fin n)) : Finset (Fin ((a + b) * n)) :=
  Finset.univ.filter fun i ↦
    if i.val / n < a then ∃ r ∈ S₁, r.val = i.val % n else ∃ r ∈ S₂, r.val = i.val % n

lemma joinCycleSet_def (a b : ℕ) {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    joinCycleSet a b S₁ S₂ = Finset.univ.filter fun i ↦
      if i.val / n < a then ∃ r ∈ S₁, r.val = i.val % n else ∃ r ∈ S₂, r.val = i.val % n := by rfl

@[simp, grind =] lemma mem_joinCycleSet {a b n : ℕ} {S₁ S₂ : Finset (Fin n)}
    {i : Fin ((a + b) * n)} : i ∈ joinCycleSet a b S₁ S₂ ↔
      if i.val / n < a then ∃ r ∈ S₁, r.val = i.val % n else ∃ r ∈ S₂, r.val = i.val % n := by
  simp [joinCycleSet_def]

private lemma blockOffsetEquiv_mem_joinCycleSet {a b n : ℕ} (S₁ S₂ : Finset (Fin n))
    (q : Fin (a + b)) (r : Fin n) :
    blockOffsetEquiv (a + b) n (q, r) ∈ joinCycleSet a b S₁ S₂ ↔
      r ∈ (if q.val < a then S₁ else S₂) := by
  have h1 := (blockOffsetEquiv (a + b) n).left_inv (q, r)
  have hq : (blockOffsetEquiv (a + b) n (q, r)).val / n = q.val := congrArg (fun p ↦ p.1.val) h1
  have hr : (blockOffsetEquiv (a + b) n (q, r)).val % n = r.val := congrArg (fun p ↦ p.2.val) h1
  rw [mem_joinCycleSet, hq, hr]
  have hex : ∀ S : Finset (Fin n), (∃ r' ∈ S, r'.val = r.val) ↔ r ∈ S := fun S ↦
    ⟨fun ⟨_, hr', heq⟩ ↦ Fin.ext heq ▸ hr', fun hrS ↦ ⟨r, hrS, rfl⟩⟩
  split_ifs <;> exact hex _

lemma card_joinCycleSet (a b : ℕ) {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    #(joinCycleSet a b S₁ S₂) = a * #S₁ + b * #S₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have hJ : joinCycleSet a b S₁ S₂ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ by have := i.isLt; simp at this
    rw [hJ, Finset.eq_empty_of_isEmpty S₁, Finset.eq_empty_of_isEmpty S₂]; simp
  · have hsum : #(joinCycleSet a b S₁ S₂) =
        ∑ i : Fin ((a + b) * n), if i ∈ joinCycleSet a b S₁ S₂ then 1 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum, ← (blockOffsetEquiv (a + b) n).sum_comp, Fintype.sum_prod_type]
    simp_rw [blockOffsetEquiv_mem_joinCycleSet]
    have hinner : ∀ q : Fin (a + b),
        (∑ r : Fin n, if r ∈ (if q.val < a then S₁ else S₂) then 1 else 0) =
          if q.val < a then #S₁ else #S₂ := fun _ ↦ by
      split_ifs <;> rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        mul_one]
    simp_rw [hinner]; simpa [smul_eq_mul] using sum_fin_ite_lt a b #S₁ #S₂

/-- Joining balanced colourings `(R₁, B₁)` and `(R₂, B₂)` of `Fin n` produces a balanced
colouring of `Fin ((a + b) * n)`. -/
theorem isBalancedColoring_joinCycleSet (a b : ℕ) {n : ℕ}
    {R₁ B₁ R₂ B₂ : Finset (Fin n)} (hbal₁ : IsBalancedColoring R₁ B₁)
    (hbal₂ : IsBalancedColoring R₂ B₂) :
    IsBalancedColoring (joinCycleSet a b R₁ R₂) (joinCycleSet a b B₁ B₂) := by
  refine isBalancedColoring_iff.mpr ⟨Finset.disjoint_left.mpr fun i hR hB ↦ ?_,
    Finset.ext fun i ↦ ?_, by rw [card_joinCycleSet, card_joinCycleSet, hbal₁.card_eq,
      hbal₂.card_eq]⟩
  · rw [mem_joinCycleSet] at hR hB; split_ifs at hR hB <;>
      obtain ⟨r₁, hr₁, heq₁⟩ := hR <;> obtain ⟨r₂, hr₂, heq₂⟩ := hB
    · exact hbal₁.not_mem_of_mem_left hr₁ (Fin.ext (heq₂.trans heq₁.symm) ▸ hr₂)
    · exact hbal₂.not_mem_of_mem_left hr₁ (Fin.ext (heq₂.trans heq₁.symm) ▸ hr₂)
  · simp only [Finset.mem_union, mem_joinCycleSet, Finset.mem_univ, iff_true]
    let r₀ : Fin n := ⟨i.val % n, Nat.mod_lt _ (pos_right_of_fin_mul i)⟩
    split_ifs
    · exact (hbal₁.mem_or_mem r₀).imp (fun h ↦ ⟨r₀, h, rfl⟩) (fun h ↦ ⟨r₀, h, rfl⟩)
    · exact (hbal₂.mem_or_mem r₀).imp (fun h ↦ ⟨r₀, h, rfl⟩) (fun h ↦ ⟨r₀, h, rfl⟩)

/-- Joining `a` blocks of `(R₁, B₁)` and `b` blocks of `(R₂, B₂)` (`0 < a + b`, `4 ≤ n`)
approximates `(a / (a + b)) P_2(R₁) + (b / (a + b)) P_2(R₂)` within `4 / n`. -/
theorem abs_stayProb_two_joinCycleSet_sub_le {a b n : ℕ} (hab : 0 < a + b) (hn : 4 ≤ n)
    {R₁ B₁ R₂ B₂ : Finset (Fin n)} (hbal₁ : IsBalancedColoring R₁ B₁)
    (hbal₂ : IsBalancedColoring R₂ B₂) :
    |stayProb (cycleGraph ((a + b) * n)) 2 (joinCycleSet a b R₁ R₂) -
      ((a : ℝ) / (a + b) * stayProb (cycleGraph n) 2 R₁ +
        (b : ℝ) / (a + b) * stayProb (cycleGraph n) 2 R₂)| ≤ 4 / (n : ℝ) := by
  have hN : 4 ≤ (a + b) * n := by nlinarith
  let R := joinCycleSet a b R₁ R₂
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin ((a + b) * n)) := ⟨⟨0, by omega⟩⟩
  have hbnd_aux : ∀ {m : ℕ} (hm : 3 ≤ m) (S : Finset (Fin m)) (v : Fin m),
      0 ≤ (if v ∈ S then (inducedDegree (cycleGraph m) S v : ℝ) ^ 2 else 0) ∧
        (if v ∈ S then (inducedDegree (cycleGraph m) S v : ℝ) ^ 2 else 0) ≤ 4 :=
    fun {m} hm S v ↦ by
      split_ifs
      · have hle : (inducedDegree (cycleGraph m) S v : ℝ) ≤ 2 := by
          exact_mod_cast
            inducedDegree_le_of_isRegularOfDegree (isRegularOfDegree_cycleGraph hm) S v
        have h0 : (0 : ℝ) ≤ inducedDegree (cycleGraph m) S v := Nat.cast_nonneg _
        exact ⟨sq_nonneg _, by nlinarith⟩
      · norm_num
  let gBig : Fin ((a + b) * n) → ℝ := fun v ↦
    if v ∈ R then (inducedDegree (cycleGraph ((a + b) * n)) R v : ℝ) ^ 2 else 0
  let gSmall : Fin n → Finset (Fin n) → ℝ := fun r S ↦
    if r ∈ S then (inducedDegree (cycleGraph n) S r : ℝ) ^ 2 else 0
  have hblock_err : ∀ q : Fin (a + b),
      |(∑ r : Fin n, gBig (blockOffsetEquiv (a + b) n (q, r))) -
        ∑ r : Fin n, gSmall r (if q.val < a then R₁ else R₂)| ≤ 8 := fun q ↦ by
    let Sq := if q.val < a then R₁ else R₂
    have hint : ∀ r : Fin n, r ≠ ⟨0, by omega⟩ → r ≠ ⟨n - 1, by omega⟩ →
        gBig (blockOffsetEquiv (a + b) n (q, r)) = gSmall r Sq := fun r hr0 hrn ↦ by
      have hr0_val : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hr_lt : r.val + 1 < n := by
        have := r.isLt; have : r.val ≠ n - 1 := fun h ↦ hrn (Fin.ext h); omega
      let v := blockOffsetEquiv (a + b) n (q, r)
      have hmem : v ∈ R ↔ r ∈ Sq := blockOffsetEquiv_mem_joinCycleSet R₁ R₂ q r
      have hprev : cyclePrev (by omega) v =
          blockOffsetEquiv (a + b) n (q, cyclePrev (by omega) r) := by
        ext; simp only [cyclePrev_val, v, blockOffsetEquiv, Equiv.coe_fn_mk]
        rw [ite_eq_right (by omega : q.val * n + r.val ≠ 0), ite_eq_right hr0_val]; omega
      have hnext : cycleNext (by omega) v =
          blockOffsetEquiv (a + b) n (q, cycleNext (by omega) r) := by
        ext; simp only [cycleNext_val, v, blockOffsetEquiv, Equiv.coe_fn_mk]
        rw [ite_eq_right (by have := q.isLt; nlinarith : q.val * n + r.val + 1 ≠ (a + b) * n),
          ite_eq_right (by omega)]; omega
      have hdeg_eq : inducedDegree (cycleGraph ((a + b) * n)) R v =
          inducedDegree (cycleGraph n) Sq r := by
        rw [inducedDegree_cycleGraph_eq (by omega), inducedDegree_cycleGraph_eq (by omega)]
        simp only [hprev, hnext, R, Sq, blockOffsetEquiv_mem_joinCycleSet]
      dsimp only [gBig, gSmall]; rw [hdeg_eq]
      by_cases hrS : r ∈ Sq <;> [rw [ite_eq_left (hmem.mpr hrS), ite_eq_left hrS];
        rw [ite_eq_right (mt hmem.mp hrS), ite_eq_right hrS]]
    let Bnd : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 1, by omega⟩}
    have hBnd_card : #Bnd = 2 := Finset.card_pair fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ Bnd) (fun r _ hr ↦ by
      simp only [Bnd, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hint r hr.1 hr.2, sub_self, abs_zero])]
    refine (Finset.sum_le_sum fun r (_ : r ∈ Bnd) ↦ (show |_ - _| ≤ (4 : ℝ) by
      obtain ⟨_, _⟩ := hbnd_aux (by omega) R (blockOffsetEquiv (a + b) n (q, r))
      obtain ⟨_, _⟩ := hbnd_aux (by omega) Sq r
      exact abs_le.mpr ⟨by dsimp [gBig, gSmall]; linarith,
        by dsimp [gBig, gSmall]; linarith⟩)).trans
      (by rw [Finset.sum_const, hBnd_card, nsmul_eq_mul]; norm_num)
  let sBig := ∑ v ∈ R, (inducedDegree (cycleGraph ((a + b) * n)) R v : ℝ) ^ 2
  let s₁ := ∑ r ∈ R₁, (inducedDegree (cycleGraph n) R₁ r : ℝ) ^ 2
  let s₂ := ∑ r ∈ R₂, (inducedDegree (cycleGraph n) R₂ r : ℝ) ^ 2
  have hsumR : sBig =
      ∑ q : Fin (a + b), ∑ r : Fin n, gBig (blockOffsetEquiv (a + b) n (q, r)) := by
    have hL : sBig = ∑ v : Fin ((a + b) * n), gBig v := by
      dsimp only [sBig, gBig]; rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hL.trans (((blockOffsetEquiv (a + b) n).sum_comp gBig).symm.trans
      (Fintype.sum_prod_type _))
  have hmodel : (∑ q : Fin (a + b), ∑ r : Fin n, gSmall r (if q.val < a then R₁ else R₂)) =
      (a : ℝ) * s₁ + (b : ℝ) * s₂ := by
    have hite : ∀ q : Fin (a + b), (∑ r : Fin n, gSmall r (if q.val < a then R₁ else R₂)) =
        if q.val < a then ∑ r : Fin n, gSmall r R₁ else ∑ r : Fin n, gSmall r R₂ := fun _ ↦ by
      split_ifs <;> rfl
    simp_rw [hite]; rw [sum_fin_ite_lt, nsmul_eq_mul, nsmul_eq_mul]
    simp only [gSmall, s₁, s₂, Finset.sum_ite_mem, Finset.univ_inter]
  have htot_err : |sBig - ((a : ℝ) * s₁ + (b : ℝ) * s₂)| ≤ 8 * ((a : ℝ) + b) := by
    rw [hsumR, ← hmodel, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun q _ ↦ hblock_err q).trans (by simp [mul_comm]))
  rw [stayProb_two_eq_sum_sq (isRegularOfDegree_cycleGraph (by omega)) (by decide)
      (isBalancedColoring_joinCycleSet a b hbal₁ hbal₂),
    stayProb_two_eq_sum_sq (isRegularOfDegree_cycleGraph (by omega)) (by decide) hbal₁,
    stayProb_two_eq_sum_sq (isRegularOfDegree_cycleGraph (by omega)) (by decide) hbal₂]
  change |2 / (Fintype.card (Fin ((a + b) * n)) * (2 : ℝ) ^ 2) * sBig -
    ((a : ℝ) / (a + b) * (2 / (Fintype.card (Fin n) * (2 : ℝ) ^ 2) * s₁) +
      (b : ℝ) / (a + b) * (2 / (Fintype.card (Fin n) * (2 : ℝ) ^ 2) * s₂))| ≤ 4 / (n : ℝ)
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add]
  have hab_pos : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast hab
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hden : (0 : ℝ) < 2 * ((a : ℝ) + b) * n := by positivity
  have hrew : 2 / (((a : ℝ) + b) * n * 2 ^ 2) * sBig -
      ((a : ℝ) / (a + b) * (2 / ((n : ℝ) * 2 ^ 2) * s₁) +
        (b : ℝ) / (a + b) * (2 / ((n : ℝ) * 2 ^ 2) * s₂)) =
      (sBig - ((a : ℝ) * s₁ + (b : ℝ) * s₂)) / (2 * ((a : ℝ) + b) * n) := by field_simp
  rw [hrew, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hn_pos]; nlinarith

private def multCycleTransitSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ ε > 0, ∃ m ≥ 1, ∃ K ≥ 1, ∀ k ≥ K, ∃ R B : Finset (Fin (m * (4 * k))),
    IsBalancedColoring R B ∧ |stayProb (cycleGraph (m * (4 * k))) 2 R - p.1| < ε ∧
      |stayProb (cycleGraph (m * (4 * k))) 2 B - p.2| < ε}

private lemma convex_multCycleTransitSet : Convex ℝ multCycleTransitSet := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ w₁ w₂ hw₁ hw₂ hsum ε hε
  obtain ⟨m₁, hm₁, K₁, _, h₁⟩ := hp₁ (ε / 3) (by linarith)
  obtain ⟨m₂, hm₂, K₂, _, h₂⟩ := hp₂ (ε / 3) (by linarith)
  obtain ⟨a, b, hab, hwa⟩ := exists_nat_weights_approx hw₁ hw₂ hsum (by linarith : 0 < ε / 3)
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (1 / (ε / 3))
  refine ⟨(a + b) * (m₁ * m₂), Nat.mul_pos hab (Nat.mul_pos hm₁ hm₂),
    max (max K₁ K₂) (max 1 K₃), le_trans (le_max_left 1 K₃) (le_max_right _ _), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_trans (le_max_left 1 K₃) (le_max_right _ _)) hk
  have hkK₃ : K₃ ≤ k := le_trans (le_trans (le_max_right 1 K₃) (le_max_right _ _)) hk
  obtain ⟨R₁₀, B₁₀, hbal₁₀, hR₁₀, hB₁₀⟩ := h₁ (m₂ * k)
    (le_trans (le_trans (le_max_left K₁ K₂) (le_max_left _ _))
      (hk.trans (Nat.le_mul_of_pos_left k hm₂)))
  obtain ⟨R₂₀, B₂₀, hbal₂₀, hR₂₀, hB₂₀⟩ := h₂ (m₁ * k)
    (le_trans (le_trans (le_max_right K₁ K₂) (le_max_left _ _))
      (hk.trans (Nat.le_mul_of_pos_left k hm₁)))
  let N := m₁ * m₂ * (4 * k)
  let e₁ := cycleGraphCongr (by ring : m₁ * (4 * (m₂ * k)) = N)
  let e₂ := cycleGraphCongr (by ring : m₂ * (4 * (m₁ * k)) = N)
  let R₁ := R₁₀.map e₁.toEquiv.toEmbedding; let B₁ := B₁₀.map e₁.toEquiv.toEmbedding
  let R₂ := R₂₀.map e₂.toEquiv.toEmbedding; let B₂ := B₂₀.map e₂.toEquiv.toEmbedding
  have hbal₁ := hbal₁₀.map e₁.toEquiv; have hbal₂ := hbal₂₀.map e₂.toEquiv
  have hN4 : 4 ≤ N := by dsimp [N]; nlinarith [Nat.mul_pos hm₁ hm₂]
  have h4N : 4 / (N : ℝ) < ε / 3 := by
    have h4k_le : 4 * (k : ℝ) ≤ N := by
      exact_mod_cast (show 4 * k ≤ N by dsimp [N]; nlinarith [Nat.mul_pos hm₁ hm₂])
    have hk_eps : 4 < (4 * (k : ℝ)) * (ε / 3) := by
      have := (div_lt_iff₀ (by linarith : 0 < ε / 3)).mp (hK₃.trans_le (Nat.cast_le.mpr hkK₃))
      linarith
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by nlinarith)
  let eJ := cycleGraphCongr (by ring : (a + b) * N = (a + b) * (m₁ * m₂) * (4 * k))
  refine ⟨(joinCycleSet a b R₁ R₂).map eJ.toEquiv.toEmbedding,
    (joinCycleSet a b B₁ B₂).map eJ.toEquiv.toEmbedding,
    (isBalancedColoring_joinCycleSet a b hbal₁ hbal₂).map eJ.toEquiv, ?_, ?_⟩
  · rw [stayProb_map_iso]; dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact (approx_convex_combo hab hsum hw₁ hw₂ (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (abs_stayProb_two_joinCycleSet_sub_le hab hN4 hbal₁ hbal₂) hwa
      (by rwa [stayProb_map_iso]) (by rwa [stayProb_map_iso])).trans (by linarith)
  · rw [stayProb_map_iso]; dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact (approx_convex_combo hab hsum hw₁ hw₂ (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (abs_stayProb_two_joinCycleSet_sub_le hab hN4 hbal₁.symm hbal₂.symm) hwa
      (by rwa [stayProb_map_iso]) (by rwa [stayProb_map_iso])).trans (by linarith)

private lemma mem_multCycleTransitSet_of_bound {x y C : ℝ}
    (hwit : ∀ k ≥ 1, ∃ R B : Finset (Fin (4 * k)), IsBalancedColoring R B ∧
      |stayProb (cycleGraph (4 * k)) 2 R - x| ≤ C / (4 * (k : ℝ)) ∧
      |stayProb (cycleGraph (4 * k)) 2 B - y| ≤ C / (4 * (k : ℝ))) :
    (x, y) ∈ multCycleTransitSet := fun ε hε ↦ by
  obtain ⟨K, hK⟩ := exists_nat_gt ((C + 1) / (4 * ε))
  refine ⟨1, le_rfl, max 1 K, le_max_left 1 K, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 K).trans hk
  have hk_pos : (0 : ℝ) < 4 * k := by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; positivity
  have herr : C / (4 * (k : ℝ)) < ε := (div_lt_iff₀ hk_pos).mpr (by
    have := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp
      (hK.trans_le (Nat.cast_le.mpr ((le_max_right 1 K).trans hk))); linarith)
  obtain ⟨R, B, hbal, hR, hB⟩ := hwit k hk1
  let e1 := cycleGraphCongr (Nat.one_mul (4 * k)).symm
  exact ⟨R.map e1.toEquiv.toEmbedding, B.map e1.toEquiv.toEmbedding, hbal.map e1.toEquiv,
    by rw [stayProb_map_iso]; exact hR.trans_lt herr,
    by rw [stayProb_map_iso]; exact hB.trans_lt herr⟩

private lemma transitBoundRegion_two_subset_multCycleTransitSet :
    transitBoundRegion 2 ⊆ multCycleTransitSet := by
  have h00 : (0, 0) ∈ multCycleTransitSet :=
    mem_multCycleTransitSet_of_bound (C := 0) fun k hk ↦ by
      obtain ⟨hbal, hp⟩ := stayProbPair_cycleAlternatingRed hk
      rw [stayProbPair_def, Prod.mk.injEq] at hp
      exact ⟨_, _, hbal, by simp [hp.1], by simp [hp.2]⟩
  have h11 : (1, 1) ∈ multCycleTransitSet :=
    mem_multCycleTransitSet_of_bound (C := 3) fun k hk ↦ by
      obtain ⟨hbal, hp⟩ := stayProbPair_cycleConsecutiveRed hk
      rw [stayProbPair_def, Prod.mk.injEq] at hp
      refine ⟨_, _, hbal, ?_, ?_⟩ <;> [rw [hp.1]; rw [hp.2]] <;>
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have h14_12 : (1 / 4, 1 / 2) ∈ multCycleTransitSet :=
    mem_multCycleTransitSet_of_bound (C := 1) fun k hk ↦ by
      obtain ⟨hbal, hp⟩ := stayProbPair_cycleAsymmetricRed hk
      rw [stayProbPair_def, Prod.mk.injEq] at hp
      exact ⟨_, _, hbal, by rw [hp.1, sub_self, abs_zero]; positivity,
        by rw [hp.2, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]⟩
  have hswap : ∀ {p : ℝ × ℝ}, p ∈ multCycleTransitSet → p.swap ∈ multCycleTransitSet :=
    fun hp ε hε ↦ let ⟨m, hm, K, hK, h⟩ := hp ε hε
      ⟨m, hm, K, hK, fun k hk ↦ let ⟨R, B, hb, hR, hB⟩ := h k hk; ⟨B, R, hb.symm, hB, hR⟩⟩
  rw [transitBoundRegion_two]; refine symConvexHull_minimal convex_multCycleTransitSet ?_ ?_
  · rintro _ (rfl | rfl | rfl); exacts [h00, hswap h14_12, h11]
  · rintro _ (rfl | rfl | rfl); exacts [h00, h14_12, h11]

/-- The $2$-step asymptotic transit set of `(cycleGraph (k + 2))_{k ≥ 1}` equals
`transitBoundRegion 2`. -/
theorem asymptoticTransitSet_cycleSeq :
    asymptoticTransitSet (fun k : ℕ+ ↦ cycleGraph ((k : ℕ) + 2)) = transitBoundRegion 2 := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ mem_asymptoticTransitSet_iff.mpr fun ε hε ↦ ?_
  · have _ : ∀ k : ℕ+, Nonempty (Fin ((k : ℕ) + 2)) := fun _ ↦ ⟨⟨0, by omega⟩⟩
    exact asymptoticTransitSet_subset_transitBoundRegion (by decide) fun k ↦
      isRegularOfDegree_cycleGraph (by have := k.pos; omega)
  · obtain ⟨m, hm, K, hK, h⟩ := transitBoundRegion_two_subset_multCycleTransitSet hp ε hε
    obtain ⟨R, B, hbal, hR, hB⟩ := h K le_rfl
    have hN : 4 ≤ m * (4 * K) := by nlinarith
    let k : ℕ+ := ⟨m * (4 * K) - 2, by omega⟩
    let e : cycleGraph (m * (4 * K)) ≃g cycleGraph ((k : ℕ) + 2) :=
      cycleGraphCongr (show m * (4 * K) = (k : ℕ) + 2 by change _ = _ - 2 + 2; omega)
    exact ⟨k, R.map e.toEquiv.toEmbedding, B.map e.toEquiv.toEmbedding, hbal.map e.toEquiv,
      by rwa [stayProb_map_iso], by rwa [stayProb_map_iso]⟩

/-- The $2$-step asymptotic transit set of `torusSeq 1` equals `transitBoundRegion 2`. -/
theorem asymptoticTransitSet_torusSeq_one :
    asymptoticTransitSet (torusSeq 1) = transitBoundRegion 2 := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ mem_asymptoticTransitSet_iff.mpr fun ε hε ↦ ?_
  · refine asymptoticTransitSet_subset_of_forall (isClosed_transitBoundRegion 2)
      fun k R B hbal ↦ ?_
    rcases lt_trichotomy (k : ℕ) 2 with hk1 | hk2 | hk3
    · have hk_eq : (k : ℕ) = 1 := by have := k.pos; omega
      have hcard : Fintype.card (Fin 1 → Fin k) = 1 := by simp [hk_eq]
      obtain ⟨_, _⟩ := hbal.even_card; omega
    · have hk_eq : k = 2 := Subtype.ext hk2; subst hk_eq
      let e : torusSeq 1 2 ≃g cycleGraph 2 := boxPowerOneIso (cycleGraph 2)
      have hreg1 : (cycleGraph 2).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
      rw [← stayProbPair_map_iso e 2 R B]
      exact transitBoundRegion_subset_mul_left (c := 2) (by decide)
        (stayProbPair_mem_transitBoundRegion (by decide) hreg1 (hbal.map e.toEquiv))
    · let e : torusSeq 1 k ≃g cycleGraph k := boxPowerOneIso (cycleGraph k)
      have _ : Nonempty (Fin k) := ⟨⟨0, k.pos⟩⟩
      rw [← stayProbPair_map_iso e 2 R B]
      exact stayProbPair_mem_transitBoundRegion (by decide)
        (isRegularOfDegree_cycleGraph (by omega)) (hbal.map e.toEquiv)
  · obtain ⟨m, hm, K, hK, h⟩ := transitBoundRegion_two_subset_multCycleTransitSet hp ε hε
    obtain ⟨R, B, hbal, hR, hB⟩ := h K le_rfl
    let k : ℕ+ := ⟨m * (4 * K), by nlinarith⟩
    let e : cycleGraph (m * (4 * K)) ≃g torusSeq 1 k := (boxPowerOneIso _).symm
    exact ⟨k, R.map e.toEquiv.toEmbedding, B.map e.toEquiv.toEmbedding, hbal.map e.toEquiv,
      by rwa [stayProb_map_iso], by rwa [stayProb_map_iso]⟩

end CycleJoining

/-! ### 4. Disjoint Copies of Regular Graphs and $k \cdot C_4$ -/

section DisjointCopies

/-- The disjoint union of `k` copies of a simple graph `G`, on vertex set `Fin k × V`. -/
def disjointCopies (k : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin k × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm.symm _ _ := fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
  loopless.irrefl _ := fun ⟨_, h2⟩ ↦ G.loopless.irrefl _ h2

@[simp, grind =] lemma disjointCopies_adj {k : ℕ} {V : Type*} {G : SimpleGraph V}
    {p q : Fin k × V} : (disjointCopies k G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 := by rfl

/-- Decidable adjacency relation on `disjointCopies k G`. -/
instance instDecidableRelDisjointCopiesAdj (k : ℕ) {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (disjointCopies k G).Adj :=
  fun p q ↦ decidable_of_iff' (p.1 = q.1 ∧ G.Adj p.2 q.2) disjointCopies_adj

/-- The `j`-th fiber slice `{v : V | (j, v) ∈ S}` of `S ⊆ Fin k × V`. -/
def copySlice {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Fin k × V)) (j : Fin k) : Finset V := Finset.univ.filter fun v ↦ (j, v) ∈ S

lemma copySlice_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (Fin k × V))
    (j : Fin k) : copySlice S j = Finset.univ.filter fun v ↦ (j, v) ∈ S := by rfl

@[simp, grind =] lemma mem_copySlice {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Fin k × V)} {j : Fin k} {v : V} : v ∈ copySlice S j ↔ (j, v) ∈ S := by
  simp [copySlice_def]

@[simp] lemma copySlice_compl {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Fin k × V)) (j : Fin k) : copySlice Sᶜ j = (copySlice S j)ᶜ := by ext; simp

/-- Vertex subset `{p : Fin k × V | p.2 ∈ F p.1}` assembled from per-copy subsets `F j ⊆ V`. -/
def disjointCopiesSet {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin k → Finset V) : Finset (Fin k × V) := Finset.univ.filter fun p ↦ p.2 ∈ F p.1

lemma disjointCopiesSet_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin k → Finset V) :
    disjointCopiesSet F = Finset.univ.filter fun p ↦ p.2 ∈ F p.1 := by rfl

@[simp, grind =] lemma mem_disjointCopiesSet {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {F : Fin k → Finset V} {p : Fin k × V} : p ∈ disjointCopiesSet F ↔ p.2 ∈ F p.1 := by
  simp [disjointCopiesSet_def]

@[simp] lemma copySlice_disjointCopiesSet {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin k → Finset V) (j : Fin k) : copySlice (disjointCopiesSet F) j = F j := by ext; simp

lemma sum_disjointCopies_eq {k : ℕ} {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (S : Finset (Fin k × V)) (f : Fin k × V → M) :
    ∑ p ∈ S, f p = ∑ j : Fin k, ∑ v ∈ copySlice S j, f (j, v) := by
  have hL : ∑ p ∈ S, f p = ∑ p : Fin k × V, if p ∈ S then f p else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hL, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hR : ∑ v ∈ copySlice S j, f (j, v) =
      ∑ v : V, if v ∈ copySlice S j then f (j, v) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR]; simp

lemma card_eq_sum_card_copySlice {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Fin k × V)) : #S = ∑ j : Fin k, #(copySlice S j) := by
  simpa using sum_disjointCopies_eq S (fun _ ↦ (1 : ℕ))

@[simp] lemma card_disjointCopiesSet {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin k → Finset V) : #(disjointCopiesSet F) = ∑ j : Fin k, #(F j) := by
  rw [card_eq_sum_card_copySlice]; simp

/-- Induced degree in `disjointCopies k G` restricts to the fiber slice `copySlice S j`. -/
theorem inducedDegree_disjointCopies {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Fin k × V)) (j : Fin k) (v : V) :
    inducedDegree (disjointCopies k G) S (j, v) = inducedDegree G (copySlice S j) v := by
  rw [inducedDegree_eq_card_filter_adj, inducedDegree_eq_card_filter_adj]
  refine (Finset.card_bij (fun u _ ↦ (j, u)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_).symm
  · intro u hu; simp only [Finset.mem_filter, mem_copySlice] at hu
    exact Finset.mem_filter.mpr ⟨hu.1, disjointCopies_adj.mpr ⟨rfl, hu.2⟩⟩
  · rintro ⟨j', u⟩ hp; simp only [Finset.mem_filter, disjointCopies_adj] at hp
    obtain ⟨hpS, rfl, hadj⟩ := hp
    exact ⟨u, Finset.mem_filter.mpr ⟨mem_copySlice.mpr hpS, hadj⟩, rfl⟩

/-- If `G` is `d`-regular, then `disjointCopies k G` is `d`-regular for every `k`. -/
theorem isRegularOfDegree_disjointCopies (k : ℕ) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (disjointCopies k G).IsRegularOfDegree d := by
  classical
  intro ⟨j, v⟩; rw [← inducedDegree_univ, inducedDegree_disjointCopies,
    show copySlice (Finset.univ : Finset (Fin k × V)) j = Finset.univ by ext; simp,
    inducedDegree_univ]; exact hreg v

/-- Fiberwise formula for `P_2(S)` on `disjointCopies k G`. -/
theorem stayProb_two_disjointCopies {k d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {S : Finset (Fin k × V)} (hS : S.Nonempty) :
    stayProb (disjointCopies k G) 2 S =
      (∑ j : Fin k, ∑ v ∈ copySlice S j, (inducedDegree G (copySlice S j) v : ℝ) ^ 2) /
        (#S * (d : ℝ) ^ 2) := by
  rw [stayProb_two_eq_sum_sq_div (isRegularOfDegree_disjointCopies k hreg) hd hS,
    sum_disjointCopies_eq]; simp_rw [inducedDegree_disjointCopies]

private lemma exists_disjointCopies_convex_combo {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {d : ℕ} (hd : 0 < d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) {k₁ k₂ a b : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hab : 0 < a + b) {R₁ B₁ : Finset (Fin k₁ × V)} {R₂ B₂ : Finset (Fin k₂ × V)}
    (hbal₁ : IsBalancedColoring R₁ B₁) (hbal₂ : IsBalancedColoring R₂ B₂) :
    ∃ R B : Finset (Fin ((a + b) * (k₁ * k₂)) × V), IsBalancedColoring R B ∧
      stayProb (disjointCopies ((a + b) * (k₁ * k₂)) G) 2 R =
        (a : ℝ) / (a + b) * stayProb (disjointCopies k₁ G) 2 R₁ +
          (b : ℝ) / (a + b) * stayProb (disjointCopies k₂ G) 2 R₂ ∧
      stayProb (disjointCopies ((a + b) * (k₁ * k₂)) G) 2 B =
        (a : ℝ) / (a + b) * stayProb (disjointCopies k₁ G) 2 B₁ +
          (b : ℝ) / (a + b) * stayProb (disjointCopies k₂ G) 2 B₂ := by
  let K := (a + b) * (k₁ * k₂)
  let e : (Fin (a + b) × Fin k₁ × Fin k₂) ≃ Fin K :=
    (Equiv.prodCongrRight fun _ ↦ blockOffsetEquiv k₁ k₂).trans
      (blockOffsetEquiv (a + b) (k₁ * k₂))
  let FR : Fin K → Finset V := fun j ↦
    if (e.symm j).1.val < a then copySlice R₁ (e.symm j).2.1 else copySlice R₂ (e.symm j).2.2
  let FB : Fin K → Finset V := fun j ↦
    if (e.symm j).1.val < a then copySlice B₁ (e.symm j).2.1 else copySlice B₂ (e.symm j).2.2
  have hsum_F : ∀ {M : Type} [AddCommMonoid M] (g : Finset V → M)
      (S₁ : Finset (Fin k₁ × V)) (S₂ : Finset (Fin k₂ × V)),
      (∑ j : Fin K, g (if (e.symm j).1.val < a then copySlice S₁ (e.symm j).2.1
        else copySlice S₂ (e.symm j).2.2)) =
        (a * k₂) • (∑ i₁ : Fin k₁, g (copySlice S₁ i₁)) +
          (b * k₁) • (∑ i₂ : Fin k₂, g (copySlice S₂ i₂)) := fun g S₁ S₂ ↦ by
    rw [← e.sum_comp]; simp_rw [Equiv.symm_apply_apply]; rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Fin (a + b),
        (∑ r : Fin k₁ × Fin k₂, g (if q.val < a then copySlice S₁ r.1 else copySlice S₂ r.2)) =
          if q.val < a then k₂ • ∑ i₁ : Fin k₁, g (copySlice S₁ i₁)
          else k₁ • ∑ i₂ : Fin k₂, g (copySlice S₂ i₂) := fun _ ↦ by
      split_ifs <;> [rw [Fintype.sum_prod_type_right]; rw [Fintype.sum_prod_type]] <;> simp
    simp_rw [hinner]; rw [sum_fin_ite_lt, mul_smul, mul_smul]
  let R := disjointCopiesSet FR; let B := disjointCopiesSet FB
  have hbal : IsBalancedColoring R B := by
    refine isBalancedColoring_iff.mpr ⟨Finset.disjoint_left.mpr fun p hpR hpB ↦ ?_,
      Finset.ext fun p ↦ ?_, ?_⟩
    · rw [mem_disjointCopiesSet] at hpR hpB; dsimp only [FR, FB] at hpR hpB; split_ifs at hpR hpB
      · exact hbal₁.not_mem_of_mem_left (mem_copySlice.mp hpR) (mem_copySlice.mp hpB)
      · exact hbal₂.not_mem_of_mem_left (mem_copySlice.mp hpR) (mem_copySlice.mp hpB)
    · simp only [Finset.mem_union, Finset.mem_univ, iff_true, R, B, mem_disjointCopiesSet]
      dsimp only [FR, FB]; split_ifs
      · simpa using hbal₁.mem_or_mem ((e.symm p.1).2.1, p.2)
      · simpa using hbal₂.mem_or_mem ((e.symm p.1).2.2, p.2)
    · rw [card_disjointCopiesSet, card_disjointCopiesSet]; dsimp only [FR, FB]
      rw [hsum_F Finset.card R₁ R₂, hsum_F Finset.card B₁ B₂,
        ← card_eq_sum_card_copySlice R₁, ← card_eq_sum_card_copySlice R₂,
        ← card_eq_sum_card_copySlice B₁, ← card_eq_sum_card_copySlice B₂,
        hbal₁.card_eq, hbal₂.card_eq]
  have _ : Nonempty (Fin K × V) := ⟨(⟨0, Nat.mul_pos hab (Nat.mul_pos hk₁ hk₂)⟩,
    Classical.arbitrary V)⟩
  have _ : Nonempty (Fin k₁ × V) := ⟨(⟨0, hk₁⟩, Classical.arbitrary V)⟩
  have _ : Nonempty (Fin k₂ × V) := ⟨(⟨0, hk₂⟩, Classical.arbitrary V)⟩
  have hcalc : ∀ {S B' : Finset (Fin K × V)} {S₁ B₁' : Finset (Fin k₁ × V)}
      {S₂ B₂' : Finset (Fin k₂ × V)},
      IsBalancedColoring S B' → IsBalancedColoring S₁ B₁' → IsBalancedColoring S₂ B₂' →
      (∀ j, copySlice S j = if (e.symm j).1.val < a then copySlice S₁ (e.symm j).2.1
        else copySlice S₂ (e.symm j).2.2) →
      stayProb (disjointCopies K G) 2 S =
        (a : ℝ) / (a + b) * stayProb (disjointCopies k₁ G) 2 S₁ +
          (b : ℝ) / (a + b) * stayProb (disjointCopies k₂ G) 2 S₂ := by
    intro S B' S₁ B₁' S₂ B₂' hb hb₁ hb₂ hslice
    rw [stayProb_two_eq_sum_sq (isRegularOfDegree_disjointCopies K hreg) hd hb,
      stayProb_two_eq_sum_sq (isRegularOfDegree_disjointCopies k₁ hreg) hd hb₁,
      stayProb_two_eq_sum_sq (isRegularOfDegree_disjointCopies k₂ hreg) hd hb₂,
      sum_disjointCopies_eq, sum_disjointCopies_eq, sum_disjointCopies_eq]
    simp_rw [inducedDegree_disjointCopies]
    let gSq : Finset V → ℝ := fun T ↦ ∑ v ∈ T, (inducedDegree G T v : ℝ) ^ 2
    have hnum : (∑ j : Fin K, gSq (copySlice S j)) =
        ((a : ℝ) * k₂) * (∑ i₁ : Fin k₁, gSq (copySlice S₁ i₁)) +
          ((b : ℝ) * k₁) * (∑ i₂ : Fin k₂, gSq (copySlice S₂ i₂)) := by
      simp_rw [hslice]; simpa [nsmul_eq_mul, Nat.cast_mul] using hsum_F gSq S₁ S₂
    change (2 / (Fintype.card (Fin K × V) * (d : ℝ) ^ 2)) * (∑ j : Fin K, gSq (copySlice S j)) =
      (a : ℝ) / (a + b) * ((2 / (Fintype.card (Fin k₁ × V) * (d : ℝ) ^ 2)) *
        ∑ i₁ : Fin k₁, gSq (copySlice S₁ i₁)) +
      (b : ℝ) / (a + b) * ((2 / (Fintype.card (Fin k₂ × V) * (d : ℝ) ^ 2)) *
        ∑ i₂ : Fin k₂, gSq (copySlice S₂ i₂))
    simp only [Fintype.card_prod, Fintype.card_fin, K, Nat.cast_mul, Nat.cast_add]
    have hab_ne : (a : ℝ) + b ≠ 0 := by exact_mod_cast hab.ne'
    have hk₁_ne : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
    have hk₂_ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂.ne'
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := V)).ne'
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [hnum]; field_simp
  exact ⟨R, B, hbal, hcalc hbal hbal₁ hbal₂ (copySlice_disjointCopiesSet FR),
    hcalc hbal.symm hbal₁.symm hbal₂.symm (copySlice_disjointCopiesSet FB)⟩

/-- For any finite nonempty `d`-regular graph `G` (`0 < d`),
`asymptoticTransitSet (fun k : ℕ+ ↦ disjointCopies k G)` is convex. -/
theorem convex_asymptoticTransitSet_disjointCopies {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {d : ℕ} (hd : 0 < d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) :
    Convex ℝ (asymptoticTransitSet (fun k : ℕ+ ↦ disjointCopies k G)) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ w₁ w₂ hw₁ hw₂ hsum
  rw [mem_asymptoticTransitSet_iff] at hp₁ hp₂ ⊢; intro ε hε
  obtain ⟨k₁, R₁, B₁, hbal₁, hR₁, hB₁⟩ := hp₁ (ε / 2) (half_pos hε)
  obtain ⟨k₂, R₂, B₂, hbal₂, hR₂, hB₂⟩ := hp₂ (ε / 2) (half_pos hε)
  obtain ⟨a, b, hab, hwa⟩ := exists_nat_weights_approx hw₁ hw₂ hsum (half_pos hε)
  obtain ⟨R, B, hbal, hprobR, hprobB⟩ :=
    exists_disjointCopies_convex_combo hd hreg k₁.pos k₂.pos hab hbal₁ hbal₂
  refine ⟨⟨(a + b) * ((k₁ : ℕ) * k₂), Nat.mul_pos hab (Nat.mul_pos k₁.pos k₂.pos)⟩, R, B,
    hbal, ?_, ?_⟩
  · change |stayProb (disjointCopies ((a + b) * ((k₁ : ℕ) * k₂)) G) 2 R - _| < ε
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact (approx_convex_combo hab hsum hw₁ hw₂ (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (δ₁ := 0) (by rw [hprobR, sub_self, abs_zero]) hwa hR₁ hR₂).trans_eq (by ring)
  · change |stayProb (disjointCopies ((a + b) * ((k₁ : ℕ) * k₂)) G) 2 B - _| < ε
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact (approx_convex_combo hab hsum hw₁ hw₂ (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (stayProb_nonneg _ 2 _) (stayProb_le_one _ 2 _)
      (δ₁ := 0) (by rw [hprobB, sub_self, abs_zero]) hwa hB₁ hB₂).trans_eq (by ring)

private lemma cycleGraph_four_subset_bounds :
    ∀ T : Finset (Fin 4),
      3 * (∑ v ∈ T, (#((cycleGraph 4).neighborFinset v ∩ T) : ℤ) ^ 2) -
          4 * (∑ v ∈ Tᶜ, (#((cycleGraph 4).neighborFinset v ∩ Tᶜ) : ℤ) ^ 2) ≤
        24 * ((#T : ℤ) - 2) ∧
      3 * (∑ v ∈ T, (#((cycleGraph 4).neighborFinset v ∩ T) : ℤ) ^ 2) -
          2 * (∑ v ∈ Tᶜ, (#((cycleGraph 4).neighborFinset v ∩ Tᶜ) : ℤ) ^ 2) ≤
        8 + 20 * ((#T : ℤ) - 2) := by decide

private lemma disjointCopies_cycleGraph_four_halfplane {k : ℕ} (hk : 1 ≤ k)
    {R B : Finset (Fin k × Fin 4)} (hbal : IsBalancedColoring R B) :
    3 * stayProb (disjointCopies k (cycleGraph 4)) 2 R ≤
        4 * stayProb (disjointCopies k (cycleGraph 4)) 2 B ∧
      3 * stayProb (disjointCopies k (cycleGraph 4)) 2 R -
          2 * stayProb (disjointCopies k (cycleGraph 4)) 2 B ≤ 1 := by
  have hreg4 : (cycleGraph 4).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph (by decide)
  have hcR : #R = 2 * k := by
    have h := hbal.two_mul_card_left
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h; omega
  rw [stayProb_two_disjointCopies hreg4 (by decide) (Finset.card_pos.mp (by omega)),
    stayProb_two_disjointCopies hreg4 (by decide)
      (Finset.card_pos.mp (by have := hbal.card_eq; omega)), hcR, hbal.card_eq.symm.trans hcR]
  have hsliceB : ∀ j : Fin k, copySlice B j = (copySlice R j)ᶜ := fun j ↦ by
    rw [← hbal.compl_left, copySlice_compl]
  simp_rw [hsliceB]
  let fS : Finset (Fin 4) → ℝ := fun T ↦ ∑ v ∈ T, (inducedDegree (cycleGraph 4) T v : ℝ) ^ 2
  change 3 * ((∑ j : Fin k, fS (copySlice R j)) / (↑(2 * k) * (2 : ℝ) ^ 2)) ≤
      4 * ((∑ j : Fin k, fS (copySlice R j)ᶜ) / (↑(2 * k) * (2 : ℝ) ^ 2)) ∧
    3 * ((∑ j : Fin k, fS (copySlice R j)) / (↑(2 * k) * (2 : ℝ) ^ 2)) -
      2 * ((∑ j : Fin k, fS (copySlice R j)ᶜ) / (↑(2 * k) * (2 : ℝ) ^ 2)) ≤ 1
  have hcard_sum : (∑ j : Fin k, ((#(copySlice R j) : ℝ) - 2)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum_r : (∑ j : Fin k, (#(copySlice R j) : ℝ)) = 2 * k := by
      exact_mod_cast (card_eq_sum_card_copySlice R).symm.trans hcR
    rw [hsum_r]; ring
  have hpt1 : ∀ j : Fin k, 3 * fS (copySlice R j) - 4 * fS (copySlice R j)ᶜ ≤
      24 * ((#(copySlice R j) : ℝ) - 2) := fun j ↦ by
    dsimp only [fS]; simp_rw [inducedDegree_def]
    exact_mod_cast (cycleGraph_four_subset_bounds (copySlice R j)).1
  have hpt2 : ∀ j : Fin k, 3 * fS (copySlice R j) - 2 * fS (copySlice R j)ᶜ ≤
      8 + 20 * ((#(copySlice R j) : ℝ) - 2) := fun j ↦ by
    dsimp only [fS]; simp_rw [inducedDegree_def]
    exact_mod_cast (cycleGraph_four_subset_bounds (copySlice R j)).2
  have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt1 j
  have hsum2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt2 j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hcard_sum, mul_zero] at hsum1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    hcard_sum, mul_zero, add_zero] at hsum2
  push_cast at hsum2 ⊢
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) * 2 ^ 2 := by positivity
  refine ⟨?_, by rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_le_one hden_pos]; linarith⟩
  have := div_nonpos_of_nonpos_of_nonneg hsum1 hden_pos.le
  rw [sub_div, mul_div_assoc, mul_div_assoc] at this; linarith

/-- Every balanced colouring `(R, B)` of `disjointCopies k (cycleGraph 4)` (`1 ≤ k`) has $2$-step
stay probability pair inside `symConvexHull {(0, 0), (1 / 2, 2 / 3), (1, 1)}`. -/
theorem stayProbPair_disjointCopies_cycleGraph_four_mem {k : ℕ} (hk : 1 ≤ k)
    {R B : Finset (Fin k × Fin 4)} (hbal : IsBalancedColoring R B) :
    stayProbPair (disjointCopies k (cycleGraph 4)) 2 R B ∈
      symConvexHull {(0, 0), (1 / 2, 2 / 3), (1, 1)} := by
  obtain ⟨h1R, h2R⟩ := disjointCopies_cycleGraph_four_halfplane hk hbal
  obtain ⟨h1B, h2B⟩ := disjointCopies_cycleGraph_four_halfplane hk hbal.symm
  let S₄ : Set (ℝ × ℝ) := {(0, 0), (1 / 2, 2 / 3), (1, 1)}
  have hord : ∀ x y : ℝ, x ≤ y → 3 * y ≤ 4 * x → 3 * y - 2 * x ≤ 1 →
      (x, y) ∈ symConvexHull S₄ := fun x y hxy h34 h32 ↦
    combo3_mem (convex_symConvexHull S₄) (mem_symConvexHull_of_mem (Or.inl rfl))
      (mem_symConvexHull_of_mem (Or.inr (Or.inl rfl)))
      (mem_symConvexHull_of_mem (Or.inr (Or.inr rfl)))
      (w₁ := 1 + 2 * x - 3 * y) (w₂ := 6 * y - 6 * x) (w₃ := 4 * x - 3 * y)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> linarith)
  rw [stayProbPair_def]
  rcases le_total (stayProb (disjointCopies k (cycleGraph 4)) 2 R)
    (stayProb (disjointCopies k (cycleGraph 4)) 2 B) with hle | hge
  · exact hord _ _ hle h1B h2B
  · exact swap_mem_symConvexHull (hord _ _ hge h1R h2R)

/-- On `disjointCopies k (cycleGraph 4)` (`1 ≤ k`), no balanced colouring achieves
`(1 / 2, 1 / 4)`. -/
theorem stayProbPair_disjointCopies_cycleGraph_four_ne_half_quarter {k : ℕ} (hk : 1 ≤ k)
    {R B : Finset (Fin k × Fin 4)} (hbal : IsBalancedColoring R B) :
    stayProbPair (disjointCopies k (cycleGraph 4)) 2 R B ≠ (1 / 2, 1 / 4) := by
  intro h; rw [stayProbPair_def, Prod.mk.injEq] at h
  linarith [(disjointCopies_cycleGraph_four_halfplane hk hbal).1, h.1, h.2]

/-- The $2$-step asymptotic transit set of `(disjointCopies k (cycleGraph 4))_{k ≥ 1}` is
`symConvexHull {(0, 0), (1 / 2, 2 / 3), (1, 1)}`. -/
theorem asymptoticTransitSet_disjointCopies_cycleGraph_four :
    asymptoticTransitSet (fun k : ℕ+ ↦ disjointCopies k (cycleGraph 4)) =
      symConvexHull {(0, 0), (1 / 2, 2 / 3), (1, 1)} := by
  refine Set.Subset.antisymm
    (asymptoticTransitSet_subset_of_forall (isClosed_symConvexHull (by simp))
      fun k _ _ hbal ↦ stayProbPair_disjointCopies_cycleGraph_four_mem k.pos hbal) ?_
  have hreg4 : (cycleGraph 4).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph (by decide)
  have hwit : ∀ (k : ℕ) (hk : 0 < k) (F : Fin k → Finset (Fin 4)) (c sR sB : ℕ) (x y : ℝ),
      ∑ j : Fin k, #(F j) = c → 2 * c = k * 4 →
      ∑ j : Fin k, ∑ v ∈ F j, #((cycleGraph 4).neighborFinset v ∩ F j) ^ 2 = sR →
      ∑ j : Fin k, ∑ v ∈ (F j)ᶜ, #((cycleGraph 4).neighborFinset v ∩ (F j)ᶜ) ^ 2 = sB →
      (sR : ℝ) / (c * 4) = x → (sB : ℝ) / (c * 4) = y →
      (x, y) ∈ asymptoticTransitSet (fun m : ℕ+ ↦ disjointCopies m (cycleGraph 4)) := by
    intro k hk F c sR sB x y hc h2c hsR hsB hx hy
    have _ : Nonempty (Fin k × Fin 4) := ⟨(⟨0, hk⟩, 0)⟩
    have hbal := isBalancedColoring_compl (R := disjointCopiesSet F)
      (by rw [card_disjointCopiesSet, hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          exact h2c)
    have hmem := stayProbPair_mem_asymptoticTransitSet
      (fun m : ℕ+ ↦ disjointCopies m (cycleGraph 4)) ⟨k, hk⟩ hbal
    change stayProbPair (disjointCopies k (cycleGraph 4)) 2
      (disjointCopiesSet F) (disjointCopiesSet F)ᶜ ∈ _ at hmem
    have hR : stayProb (disjointCopies k (cycleGraph 4)) 2 (disjointCopiesSet F) = x := by
      rw [stayProb_two_disjointCopies hreg4 (by decide) hbal.nonempty_left,
        card_disjointCopiesSet, hc]; simp_rw [copySlice_disjointCopiesSet, inducedDegree_def]
      rw [show (∑ j : Fin k, ∑ v ∈ F j, (#((cycleGraph 4).neighborFinset v ∩ F j) : ℝ) ^ 2) = sR
        by exact_mod_cast hsR]; norm_num at hx ⊢; exact hx
    have hB : stayProb (disjointCopies k (cycleGraph 4)) 2 (disjointCopiesSet F)ᶜ = y := by
      rw [stayProb_two_disjointCopies hreg4 (by decide) hbal.nonempty_right, ← hbal.card_eq,
        card_disjointCopiesSet, hc]
      simp_rw [copySlice_compl, copySlice_disjointCopiesSet, inducedDegree_def]
      rw [show (∑ j : Fin k, ∑ v ∈ (F j)ᶜ,
        (#((cycleGraph 4).neighborFinset v ∩ (F j)ᶜ) : ℝ) ^ 2) = sB by exact_mod_cast hsB]
      norm_num at hy ⊢; exact hy
    rwa [stayProbPair_def, hR, hB] at hmem
  have h00 := hwit 1 (by decide) ![{0, 2}] 2 0 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have h11 := hwit 2 (by decide) ![Finset.univ, ∅] 4 16 16 1 1
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have h23 := hwit 3 (by decide) ![∅, {0, 1, 2}, {0, 1, 2}] 6 12 16 (1 / 2) (2 / 3)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  refine symConvexHull_minimal
    (convex_asymptoticTransitSet_disjointCopies (by decide) hreg4) ?_ ?_
  · rintro _ (rfl | rfl | rfl); exacts [h00, h23, h11]
  · rintro _ (rfl | rfl | rfl) <;> exact swap_mem_asymptoticTransitSet ‹_›

end DisjointCopies

end Papers.arxiv_2307_06054
