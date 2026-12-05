module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Georgios Korpas,
   Vyacheslav Kungurtsev, Jakub Marecek, "Parallel variational quantum algorithms with
   gradient-informed restart to speed up optimisation in the presence of barren plateaus",
   arXiv:2311.18090 (v3), https://arxiv.org/abs/2311.18090, DOI:
   https://doi.org/10.1109/TQE.2026.3663507. Original paper copyright (c) 2024 the author(s);
   Copyright HSBC Group 2023, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or HSBC
   is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmark Metrics, Synthetic Grid Synthesis, and QAOA Max-Cut

This module formalizes the mathematical definitions and structural properties underlying the
numerical experiments in Section 4 and Appendix B of Mastropietro, Korpas, Kungurtsev, and
Marecek, *Parallel variational quantum algorithms with gradient-informed restart to speed up
optimisation in the presence of barren plateaus* (`arXiv:2311.18090` v3), under standard Lean
axioms.

## Main declarations

- **Benchmark metrics (Section 4.3, Footnote 2)**:
  `relativeOptError`, `fvAdvantage`, `fvAdvantage_eq_sub_relativeOptError`,
  `relativeOptError_mem_Icc`, `fvAdvantage_pos_iff`, and `fvAdvantage_le_one`.
- **Synthetic 2D barren-plateau grid synthesis (Appendix B)**:
  `gridCoord`, `inBorderMargin`, `inPlateauSquare`, `not_inBorderMargin_of_inPlateauSquare`,
  `insertPlateauVal`, `seqPlateauVal`, `seqPlateauVal_preserves_prior`, `barrenGridSet`,
  `barrenGridSet_mono`, `barrenGridSet_disjoint_borderMargin`, and `barrenCoverageRatio`.
- **Canonical QAOA and weighted Max-Cut (Section 4.2)** on
  `QuantumInformation.QubitSpace n` and `SimpleGraph.cutEdgeCount`:
  `cutWeight`, `cutSet`, `isBipartition_cutSet`, `cutWeight_unweighted_eq_cutEdgeCount`,
  `cutWeight_nonneg_of_nonneg`, `cutWeight_le_totalEdgeWeight`, `cutWeight_exists_int`,
  `cutWeight_top_const_eq_card`, `plusState`, `isNormalizedState_plusState`,
  `isNormalizedState_qaoaState_plusState`, `pauliXRotOp_add_pi`, `qaoaMixerUnitary_add_pi`,
  `qaoaState_update_beta`, `qaoaEnergy_periodic_beta`, `qaoaEnergy_maxCut_periodic_beta`,
  `diagPhaseUnitary_add_two_pi_of_int`, `qaoaState_update_gamma_of_int`,
  `qaoaEnergy_periodic_gamma_of_int`, `qaoaEnergy_maxCut_periodic_gamma_of_int`,
  `qaoaEnergy_K2_eq`, `qaoaEnergy_K2_half_weight_not_two_pi_periodic`,
  `qaoaEnergy_top_const_singleEdge_sub_neg`, and `qaoaEnergy_K8_half_weight_not_two_pi_periodic`.

## Source correspondence

Anchored to `IEEETQE.tex` (`arXiv:2311.18090` v3):

- Section 4.3 (Experimental results, Footnote 2):
  relative optimization error and Fleming-Viot (FV) advantage over simulated annealing (SA).
- Appendix B (Procedure to generate 2D smooth synthetic functions): 2D `[0, 1] × [0, 1]` grid
  discretization, border-margin exclusion (Steps 1–2), overlap-preserving plateau merging
  (Steps 3–5), and barren-area coverage ratio (Step 6).
- Section 4.2 (QAOA Experiments on the Max-Cut problem): `L`-layer QAOA circuit on
  `QuantumInformation.QubitSpace n` for weighted Max-Cut on `K_8` with uniform `(0, 1)` weights,
  parameter hypercube `[0, π]^L × [0, 2π]^L`, unconditional `π`-periodicity in `β_l`,
  `2π`-periodicity in `γ_l` for integer edge weights, and breakdown of `2π`-periodicity in `γ_l`
  for `(0, 1)` edge weights (see `README.md` under `Formalization Notes`).
-/

public section

namespace Papers.arxiv_2311_18090

open scoped InnerProductSpace

/-! ### Part A: Relative Optimization Error and FV Advantage Metric -/

section BenchmarkMetrics

/-- Relative optimization error of an estimate `est` of the global minimum `fMin`, normalized by
the worst-case error `fMax - fMin` obtained by estimating the global minimum with `fMax`. -/
noncomputable def relativeOptError (fMin fMax est : ℝ) : ℝ := (est - fMin) / (fMax - fMin)

/-- Unfolding lemma for `relativeOptError`. -/
theorem relativeOptError_def (fMin fMax est : ℝ) :
    relativeOptError fMin fMax est = (est - fMin) / (fMax - fMin) := by rfl

/-- Advantage of the Fleming-Viot (FV) optimizer over simulated annealing (SA), defined as the
difference between the paired SA and FV medians normalized by the worst-case error `fMax - fMin`.
-/
noncomputable def fvAdvantage (fMin fMax medSA medFV : ℝ) : ℝ :=
  (medSA - medFV) / (fMax - fMin)

/-- Unfolding lemma for `fvAdvantage`. -/
theorem fvAdvantage_def (fMin fMax medSA medFV : ℝ) :
    fvAdvantage fMin fMax medSA medFV = (medSA - medFV) / (fMax - fMin) := by rfl

/-- The FV advantage equals the difference between the relative optimization error of the SA
median and that of the FV median. -/
theorem fvAdvantage_eq_sub_relativeOptError (fMin fMax medSA medFV : ℝ) :
    fvAdvantage fMin fMax medSA medFV =
      relativeOptError fMin fMax medSA - relativeOptError fMin fMax medFV := by
  simp only [fvAdvantage_def, relativeOptError_def]; ring

/-- When `fMin < fMax`, any estimate `est ∈ [fMin, fMax]` has relative optimization error in
`[0, 1]`. -/
theorem relativeOptError_mem_Icc {fMin fMax est : ℝ}
    (hlt : fMin < fMax) (hest : est ∈ Set.Icc fMin fMax) :
    relativeOptError fMin fMax est ∈ Set.Icc 0 1 := by
  rcases hest with ⟨hlo, hhi⟩
  have hpos : 0 < fMax - fMin := sub_pos.mpr hlt
  rw [relativeOptError_def, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith

/-- When `fMin < fMax`, the FV advantage is strictly positive if and only if the FV median is
strictly smaller than the SA median. -/
theorem fvAdvantage_pos_iff {fMin fMax medSA medFV : ℝ} (hlt : fMin < fMax) :
    0 < fvAdvantage fMin fMax medSA medFV ↔ medFV < medSA := by
  rw [fvAdvantage_def, div_pos_iff_of_pos_right (sub_pos.mpr hlt), sub_pos]

/-- When `fMin < fMax`, `medSA ≤ fMax`, and `fMin ≤ medFV`, the FV advantage is at most `1`. -/
theorem fvAdvantage_le_one {fMin fMax medSA medFV : ℝ}
    (hlt : fMin < fMax) (hSA : medSA ≤ fMax) (hFV : fMin ≤ medFV) :
    fvAdvantage fMin fMax medSA medFV ≤ 1 := by
  rw [fvAdvantage_def, div_le_one (sub_pos.mpr hlt)]; linarith

end BenchmarkMetrics

/-! ### Part B: Synthetic 2D Benchmark Grid and Barren Plateau Synthesis -/

section SyntheticGrid

/-- Normalized grid coordinate in `[0, 1]` corresponding to index `i : Fin M` on an `M`-point
uniform discretization. -/
noncomputable def gridCoord (M : ℕ) (i : Fin M) : ℝ := (i : ℝ) / ((M : ℝ) - 1)

/-- Unfolding lemma for `gridCoord`. -/
theorem gridCoord_def (M : ℕ) (i : Fin M) : gridCoord M i = (i : ℝ) / ((M : ℝ) - 1) := by rfl

/-- For `1 < M`, every grid coordinate `gridCoord M i` lies in `[0, 1]`. -/
theorem gridCoord_mem_Icc {M : ℕ} (hM : 1 < M) (i : Fin M) :
    gridCoord M i ∈ Set.Icc 0 1 := by
  have hpos : 0 < (M : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hM)
  have hi_le : (i : ℝ) ≤ (M : ℝ) - 1 := by
    have : (i : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
    linarith
  rw [gridCoord_def, Set.mem_Icc]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hi_le⟩

/-- The initial grid index `0` maps to coordinate `0`. -/
@[simp]
theorem gridCoord_zero (M : ℕ) [NeZero M] : gridCoord M 0 = 0 := by simp [gridCoord_def]

/-- For `1 < M`, the final grid index `M - 1` maps to coordinate `1`. -/
theorem gridCoord_last {M : ℕ} (hM : 1 < M) :
    gridCoord M ⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt hM) Nat.one_pos⟩ = 1 := by
  have hne : (M : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hM).ne'
  rw [gridCoord_def]
  simp only [Nat.cast_sub (Nat.one_le_of_lt hM), Nat.cast_one]
  exact div_self hne

/-- A grid point `p : Fin M × Fin M` lies in the border margin of width `w` when at least one
coordinate lies within the first `w` indices (`i < w`) or the last `w` indices (`M ≤ i + w`). -/
abbrev inBorderMargin (M w : ℕ) (p : Fin M × Fin M) : Prop :=
  p.1.1 < w ∨ M ≤ p.1.1 + w ∨ p.2.1 < w ∨ M ≤ p.2.1 + w

/-- A grid point `p : Fin M × Fin M` lies in the axis-aligned square centered at `(cx, cy)` with
Chebyshev half-width `r`. -/
abbrev inPlateauSquare {M : ℕ} (cx cy r : ℕ) (p : Fin M × Fin M) : Prop :=
  Int.natAbs ((p.1.1 : ℤ) - cx) ≤ r ∧ Int.natAbs ((p.2.1 : ℤ) - cy) ≤ r

/-- Margin-exclusion guarantee: if the center `(cx, cy)` and half-width `r` satisfy `w + r ≤ cx`,
`cx + r + w < M`, `w + r ≤ cy`, and `cy + r + w < M`, then no grid point in the plateau square
`inPlateauSquare cx cy r` belongs to `inBorderMargin M w`. -/
theorem not_inBorderMargin_of_inPlateauSquare {M w cx cy r : ℕ}
    (hwx : w + r ≤ cx) (hMx : cx + r + w < M)
    (hwy : w + r ≤ cy) (hMy : cy + r + w < M)
    {p : Fin M × Fin M} (hp : inPlateauSquare cx cy r p) :
    ¬ inBorderMargin M w p := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hp.1 :
    |(p.1.1 : ℤ) - cx| ≤ r)
  obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hp.2 :
    |(p.2.1 : ℤ) - cy| ≤ r)
  rintro (h | h | h | h) <;> omega

/-- Inserts a new plateau square centered at `(cx, cy)` with Chebyshev half-width `r` and
constant value `v` into an existing partial grid assignment `cur`, preserving previously assigned
values. -/
def insertPlateauVal {M : ℕ} (cur : Fin M × Fin M → Option ℝ)
    (cx cy r : ℕ) (v : ℝ) (p : Fin M × Fin M) : Option ℝ :=
  match cur p with
  | some val => some val
  | none => if inPlateauSquare cx cy r p then some v else none

/-- Unfolding lemma for `insertPlateauVal`. -/
theorem insertPlateauVal_def {M : ℕ} (cur : Fin M × Fin M → Option ℝ)
    (cx cy r : ℕ) (v : ℝ) (p : Fin M × Fin M) :
    insertPlateauVal cur cx cy r v p =
      match cur p with
      | some val => some val
      | none => if inPlateauSquare cx cy r p then some v else none := by rfl

/-- Inserting a plateau never overwrites a previously assigned grid value. -/
theorem insertPlateauVal_of_some {M : ℕ} (cur : Fin M × Fin M → Option ℝ)
    (cx cy r : ℕ) (v : ℝ) {p : Fin M × Fin M} {val : ℝ} (h : cur p = some val) :
    insertPlateauVal cur cx cy r v p = some val := by simp [insertPlateauVal_def, h]

/-- Sequential partial assignment obtained by inserting `k` plateau squares with centers
`(cx j, cy j)`, half-widths `r j`, and constant values `v j` for `j = 0, ..., k - 1`. -/
def seqPlateauVal (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) :
    ℕ → Fin M × Fin M → Option ℝ
  | 0, _ => none
  | k + 1, p =>
    insertPlateauVal (seqPlateauVal M cx cy r v k) (cx k) (cy k) (r k) (v k) p

/-- Base case of `seqPlateauVal`. -/
@[simp]
theorem seqPlateauVal_zero (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) (p : Fin M × Fin M) :
    seqPlateauVal M cx cy r v 0 p = none := by rfl

/-- Inductive step of `seqPlateauVal`. -/
theorem seqPlateauVal_succ (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ)
    (k : ℕ) (p : Fin M × Fin M) :
    seqPlateauVal M cx cy r v (k + 1) p =
      insertPlateauVal (seqPlateauVal M cx cy r v k) (cx k) (cy k) (r k) (v k) p := by rfl

/-- Earlier assigned plateau values are preserved across subsequent plateau insertions and
overlap merges (`k₁ ≤ k₂`). -/
theorem seqPlateauVal_preserves_prior (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : Fin M × Fin M) {val : ℝ}
    (h : seqPlateauVal M cx cy r v k₁ p = some val) :
    seqPlateauVal M cx cy r v k₂ p = some val := by
  induction hk with
  | refl => exact h
  | @step m _ ih => rw [seqPlateauVal_succ]; exact insertPlateauVal_of_some _ _ _ _ _ ih

/-- Finite set of grid points covered by the union of the first `k` synthesized plateaus. -/
def barrenGridSet (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) (k : ℕ) :
    Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p ↦ (seqPlateauVal M cx cy r v k p).isSome

/-- Unfolding lemma for `barrenGridSet`. -/
theorem barrenGridSet_def (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) (k : ℕ) :
    barrenGridSet M cx cy r v k =
      Finset.univ.filter fun p ↦ (seqPlateauVal M cx cy r v k p).isSome := by rfl

/-- The covered barren grid set grows monotonically with the number of inserted plateaus `k`. -/
theorem barrenGridSet_mono (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    barrenGridSet M cx cy r v k₁ ⊆ barrenGridSet M cx cy r v k₂ := by
  intro p hp
  simp only [barrenGridSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hp
  exact Option.isSome_iff_exists.mpr ⟨val, seqPlateauVal_preserves_prior M cx cy r v hk p hval⟩

/-- If every inserted plateau `j < k` satisfies the margin-exclusion bounds `w + r j ≤ cx j`,
`cx j + r j + w < M`, `w + r j ≤ cy j`, and `cy j + r j + w < M`, then the cumulative barren
grid set `barrenGridSet M cx cy r v k` is disjoint from `inBorderMargin M w`. -/
theorem barrenGridSet_disjoint_borderMargin (M w : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ)
    (k : ℕ)
    (hmargin : ∀ j < k,
      w + r j ≤ cx j ∧ cx j + r j + w < M ∧ w + r j ≤ cy j ∧ cy j + r j + w < M)
    {p : Fin M × Fin M} (hp : p ∈ barrenGridSet M cx cy r v k) :
    ¬ inBorderMargin M w p := by
  induction k with
  | zero => simp [barrenGridSet_def, seqPlateauVal_zero] at hp
  | succ m ih =>
    rw [barrenGridSet_def, Finset.mem_filter] at hp
    rcases hp with ⟨_, hp⟩
    simp only [seqPlateauVal_succ, insertPlateauVal_def] at hp
    cases hprev : seqPlateauVal M cx cy r v m p with
    | some _ =>
      exact ih (fun j hj ↦ hmargin j (Nat.lt_succ_of_lt hj)) (by simp [barrenGridSet_def, hprev])
    | none =>
      rw [hprev] at hp
      split_ifs at hp with hsq
      · have hm := hmargin m (Nat.lt_succ_self m)
        exact not_inBorderMargin_of_inPlateauSquare hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hsq
      · simp at hp

/-- Fraction of `M × M` grid points lying in the union of the first `k` synthesized plateaus. -/
noncomputable def barrenCoverageRatio (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((barrenGridSet M cx cy r v k).card : ℝ) / ((M * M : ℕ) : ℝ)

/-- Unfolding lemma for `barrenCoverageRatio`. -/
theorem barrenCoverageRatio_def (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) (k : ℕ) :
    barrenCoverageRatio M cx cy r v k =
      ((barrenGridSet M cx cy r v k).card : ℝ) / ((M * M : ℕ) : ℝ) := by rfl

/-- The barren grid coverage ratio always lies in `[0, 1]`. -/
theorem barrenCoverageRatio_mem_Icc (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ) (k : ℕ) :
    barrenCoverageRatio M cx cy r v k ∈ Set.Icc 0 1 := by
  rw [barrenCoverageRatio_def, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [div_le_one (by positivity)]
    have hcard : (barrenGridSet M cx cy r v k).card ≤ M * M :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast hcard

/-- The barren grid coverage ratio is monotone nondecreasing in the number of inserted
plateaus `k`. -/
theorem barrenCoverageRatio_mono (M : ℕ) (cx cy r : ℕ → ℕ) (v : ℕ → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    barrenCoverageRatio M cx cy r v k₁ ≤ barrenCoverageRatio M cx cy r v k₂ := by
  rw [barrenCoverageRatio_def, barrenCoverageRatio_def]
  gcongr
  exact barrenGridSet_mono M cx cy r v hk

end SyntheticGrid

/-! ### Part C: Canonical QAOA and Weighted Max-Cut -/

section MaxCutCost

/-- Weighted Max-Cut objective `C(z)` for a graph `G : SimpleGraph (Fin n)` with edge weights
`w : Fin n → Fin n → ℝ` on computational basis bitstring `z : Fin n → Bool`. -/
noncomputable def cutWeight {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) (z : Fin n → Bool) : ℝ :=
  let _instDec := Classical.propDecidable
  ∑ u : Fin n, ∑ v : Fin n,
    if G.Adj u v ∧ u < v ∧ z u ≠ z v then w u v else 0

/-- Unfolding lemma for `cutWeight` when `G.Adj` is decidable. -/
theorem cutWeight_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℝ) (z : Fin n → Bool) :
    cutWeight G w z = ∑ u : Fin n, ∑ v : Fin n,
      if G.Adj u v ∧ u < v ∧ z u ≠ z v then w u v else 0 := by
  dsimp only [cutWeight]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Vertex subset `S(z) = {u | z u = true}` induced by a computational basis bitstring `z`. -/
def cutSet {n : ℕ} (z : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ z u = true

/-- Unfolding lemma for `cutSet`. -/
theorem cutSet_def {n : ℕ} (z : Fin n → Bool) :
    cutSet z = Finset.univ.filter fun u ↦ z u = true := by rfl

/-- Membership characterization for `cutSet`. -/
@[simp, grind =]
theorem mem_cutSet {n : ℕ} (z : Fin n → Bool) (u : Fin n) :
    u ∈ cutSet z ↔ z u = true := by simp [cutSet_def]

/-- Every computational basis bitstring `z` induces a vertex bipartition
`(cutSet z, (cutSet z)ᶜ)`. -/
theorem isBipartition_cutSet {n : ℕ} (z : Fin n → Bool) :
    SimpleGraph.IsBipartition (cutSet z) (cutSet z)ᶜ :=
  SimpleGraph.isBipartition_compl (cutSet z)

/-- For unit edge weights, `cutWeight G (fun _ _ ↦ 1) z` coincides with the canonical graph
cut count `G.cutEdgeCount (cutSet z) (cutSet z)ᶜ`. -/
theorem cutWeight_unweighted_eq_cutEdgeCount {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (z : Fin n → Bool) :
    cutWeight G (fun _ _ ↦ 1) z = (G.cutEdgeCount (cutSet z) (cutSet z)ᶜ : ℝ) := by
  rw [cutWeight_def, SimpleGraph.cutEdgeCount_def, ← Fintype.sum_prod_type', Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun p _ ↦ if z p.1 then p else (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hadj, _, hne⟩
    rw [SimpleGraph.mem_interedges_iff]
    cases hz1 : z p.1 <;> cases hz2 : z p.2
    · exact absurd (hz1.trans hz2.symm) hne
    · simp [hz1, hz2, hadj.symm]
    · simp [hz1, hz2, hadj]
    · exact absurd (hz1.trans hz2.symm) hne
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, hlt₁, _⟩
    rcases hp₂ with ⟨_, _, hlt₂, _⟩
    cases hz₁ : z p₁.1 <;> cases hz₂ : z p₂.1 <;> simp only [hz₁, hz₂, ↓reduceIte] at heq <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    · exact Prod.ext h2 h1
    · omega
    · omega
    · exact Prod.ext h1 h2
  · intro q hq
    rw [SimpleGraph.mem_interedges_iff] at hq
    rcases hq with ⟨hq1, hq2, hadj⟩
    simp only [mem_cutSet, Finset.mem_compl, Bool.not_eq_true] at hq1 hq2
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hlt
    · refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt, ?_⟩, ?_⟩ <;>
        simp [hq1, hq2]
    · refine ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt, ?_⟩, ?_⟩ <;>
        simp [hq1, hq2]

/-- Weighted Max-Cut objective is nonnegative whenever all edge weights are nonnegative. -/
theorem cutWeight_nonneg_of_nonneg {n : ℕ} (G : SimpleGraph (Fin n))
    {w : Fin n → Fin n → ℝ} (hw : ∀ u v, 0 ≤ w u v) (z : Fin n → Bool) :
    0 ≤ cutWeight G w z := by
  classical
  rw [cutWeight_def]
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
    split_ifs <;> [exact hw u v; exact le_rfl]

/-- Weighted Max-Cut objective is bounded above by the total weight of all edges when weights
are nonnegative. -/
theorem cutWeight_le_totalEdgeWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {w : Fin n → Fin n → ℝ} (hw : ∀ u v, 0 ≤ w u v) (z : Fin n → Bool) :
    cutWeight G w z ≤
      ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ u < v then w u v else 0 := by
  rw [cutWeight_def]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · exact hw u v
  · exact le_rfl

/-- Integer edge weights produce integer-valued weighted Max-Cut objectives. -/
theorem cutWeight_exists_int {n : ℕ} (G : SimpleGraph (Fin n))
    {w : Fin n → Fin n → ℝ} (hw : ∀ u v, ∃ k : ℤ, w u v = k) (z : Fin n → Bool) :
    ∃ m : ℤ, cutWeight G w z = m := by
  classical
  rw [cutWeight_def]
  refine Finset.sum_induction _ (fun x : ℝ ↦ ∃ m : ℤ, x = m)
    (fun _ _ ⟨ma, ha⟩ ⟨mb, hb⟩ ↦ ⟨ma + mb, by rw [ha, hb, Int.cast_add]⟩) ⟨0, by simp⟩
    fun u _ ↦ Finset.sum_induction _ (fun x : ℝ ↦ ∃ m : ℤ, x = m)
      (fun _ _ ⟨ma, ha⟩ ⟨mb, hb⟩ ↦ ⟨ma + mb, by rw [ha, hb, Int.cast_add]⟩) ⟨0, by simp⟩
      fun v _ ↦ ?_
  split_ifs
  · exact hw u v
  · exact ⟨0, by simp⟩

end MaxCutCost

section PlusState

/-- Uniform `n`-qubit superposition state `|+⟩ = 2^{-n/2} ∑_z |z⟩` in
`QuantumInformation.QubitSpace n`. -/
noncomputable def plusState (n : ℕ) : QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 fun _ ↦ ((1 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ)

/-- Unfolding lemma for `plusState`. -/
theorem plusState_def (n : ℕ) :
    plusState n = WithLp.toLp 2 fun _ ↦ ((1 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) := by rfl

/-- Computational-basis coordinate formula for `plusState`. -/
@[simp, grind =]
theorem plusState_apply (n : ℕ) (z : Fin n → Bool) :
    (plusState n).ofLp z = ((1 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) := by rfl

/-- The uniform superposition state `|+⟩` has unit `L²` norm. -/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [plusState_apply, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (2 ^ n : ℝ))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsq : (1 / Real.sqrt (2 ^ n : ℝ)) ^ 2 = 1 / (2 ^ n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [nsmul_eq_mul, hsq, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp [hne]

/-- The uniform superposition state `plusState n` is a normalized quantum state. -/
theorem isNormalizedState_plusState (n : ℕ) :
    QuantumInformation.IsNormalizedState (plusState n) :=
  (QuantumInformation.isNormalizedState_iff _).mpr (norm_plusState n)

/-- Every `L`-layer QAOA state prepared from `plusState n` for weighted Max-Cut is normalized. -/
theorem isNormalizedState_qaoaState_plusState {n L : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) (γ β : Fin L → ℝ) :
    QuantumInformation.IsNormalizedState
      (QuantumInformation.qaoaState (cutWeight G w) γ β (plusState n)) :=
  (isNormalizedState_plusState n).qaoaState (cutWeight G w) γ β

end PlusState

section Periodicity

/-- Shifting `β` by `π` negates the canonical single-qubit Pauli-`X` rotation
`QuantumInformation.pauliXRotOp β i`. -/
theorem pauliXRotOp_add_pi {n : ℕ} (β : ℝ) (i : Fin n) :
    QuantumInformation.pauliXRotOp (β + Real.pi) i = -QuantumInformation.pauliXRotOp β i := by
  ext ψ x
  simp only [QuantumInformation.pauliXRotOp_apply, LinearMap.neg_apply, PiLp.neg_apply,
    Complex.ofReal_add, Complex.cos_add_pi, Complex.sin_add_pi]
  ring

private noncomputable def mixerListOp {n : ℕ} (β : ℝ) (l : List (Fin n)) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (l.map (fun i ↦ QuantumInformation.pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id

private lemma mixerListOp_cons {n : ℕ} (β : ℝ) (i : Fin n) (l : List (Fin n)) :
    mixerListOp β (i :: l) = QuantumInformation.pauliXRotOp β i ∘ₗ mixerListOp β l := rfl

private lemma mixerListOp_add_pi {n : ℕ} (β : ℝ) (l : List (Fin n)) :
    mixerListOp (β + Real.pi) l = ((-1 : ℂ) ^ l.length) • mixerListOp β l := by
  induction l with
  | nil => simp [mixerListOp]
  | cons i l ih =>
    rw [mixerListOp_cons, mixerListOp_cons, pauliXRotOp_add_pi, ih, List.length_cons,
      LinearMap.neg_comp, LinearMap.comp_smul, ← neg_smul, pow_succ']
    congr 1; ring

/-- Shifting `β` by `π` multiplies the canonical QAOA mixer unitary by `(-1)^n`. -/
theorem qaoaMixerUnitary_add_pi {n : ℕ} (β : ℝ) :
    QuantumInformation.qaoaMixerUnitary (n := n) (β + Real.pi) =
      ((-1 : ℂ) ^ n) • QuantumInformation.qaoaMixerUnitary (n := n) β := by
  simpa [QuantumInformation.qaoaMixerUnitary_def, mixerListOp] using
    mixerListOp_add_pi β (List.finRange n)

private lemma qaoaUnitary_update_beta {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∀ {L : ℕ} (γ β : Fin L → ℝ) (j : Fin L),
      QuantumInformation.qaoaUnitary f γ (Function.update β j (β j + Real.pi)) =
        ((-1 : ℂ) ^ n) • QuantumInformation.qaoaUnitary f γ β
  | 0, _, _, j => Fin.elim0 j
  | k + 1, γ, β, j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [QuantumInformation.qaoaUnitary_succ, QuantumInformation.qaoaUnitary_succ,
        Function.update_self]
      have hsub : (Function.update β (Fin.last k) (β (Fin.last k) + Real.pi)) ∘
          Fin.castSucc = β ∘ Fin.castSucc := by
        ext i; exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [hsub, QuantumInformation.qaoaLayer_def, QuantumInformation.qaoaLayer_def,
        qaoaMixerUnitary_add_pi, LinearMap.comp_assoc, LinearMap.smul_comp, LinearMap.comp_assoc]
    · intro j'
      rw [QuantumInformation.qaoaUnitary_succ, QuantumInformation.qaoaUnitary_succ]
      have hlast : Function.update β j'.castSucc (β j'.castSucc + Real.pi) (Fin.last k) =
          β (Fin.last k) := Function.update_of_ne (Fin.castSucc_ne_last j').symm _ _
      have hsub : (Function.update β j'.castSucc (β j'.castSucc + Real.pi)) ∘ Fin.castSucc =
          Function.update (β ∘ Fin.castSucc) j' ((β ∘ Fin.castSucc) j' + Real.pi) := by
        ext i; by_cases hi : i = j' <;> simp [hi, Fin.castSucc_inj]
      rw [hlast, hsub, qaoaUnitary_update_beta f (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) j',
        LinearMap.comp_smul]

/-- Shifting any mixer angle `β j` by `π` multiplies `QuantumInformation.qaoaState` by
`(-1)^n`. -/
theorem qaoaState_update_beta {n L : ℕ} (f : (Fin n → Bool) → ℝ)
    (γ β : Fin L → ℝ) (j : Fin L) (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaState f γ (Function.update β j (β j + Real.pi)) ψ₀ =
      ((-1 : ℂ) ^ n) • QuantumInformation.qaoaState f γ β ψ₀ := by
  rw [QuantumInformation.qaoaState_def, QuantumInformation.qaoaState_def,
    qaoaUnitary_update_beta]
  rfl

/-- Unconditional `π`-periodicity of `QuantumInformation.qaoaEnergy` in every mixer parameter
`β j` for any diagonal cost function `f`. -/
theorem qaoaEnergy_periodic_beta {n L : ℕ} (f : (Fin n → Bool) → ℝ)
    (γ β : Fin L → ℝ) (j : Fin L) (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaEnergy f γ (Function.update β j (β j + Real.pi)) ψ₀ =
      QuantumInformation.qaoaEnergy f γ β ψ₀ := by
  rw [QuantumInformation.qaoaEnergy_def, QuantumInformation.qaoaEnergy_def,
    qaoaState_update_beta, QuantumInformation.expectationValue_diagBasisOp_eq_sum,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [QuantumInformation.bornProb_apply, QuantumInformation.bornProb_apply, PiLp.smul_apply,
    smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Unconditional `π`-periodicity of QAOA Max-Cut energy in every mixer parameter `β j`. -/
theorem qaoaEnergy_maxCut_periodic_beta {n L : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) (γ β : Fin L → ℝ) (j : Fin L)
    (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaEnergy (cutWeight G w) γ
        (Function.update β j (β j + Real.pi)) ψ₀ =
      QuantumInformation.qaoaEnergy (cutWeight G w) γ β ψ₀ :=
  qaoaEnergy_periodic_beta (cutWeight G w) γ β j ψ₀

/-- When `f` is integer-valued, `QuantumInformation.diagPhaseUnitary` is `2π`-periodic in `γ`. -/
theorem diagPhaseUnitary_add_two_pi_of_int {n : ℕ} (γ : ℝ) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, ∃ m : ℤ, f z = m) :
    QuantumInformation.diagPhaseUnitary (γ + 2 * Real.pi) f =
      QuantumInformation.diagPhaseUnitary γ f := by
  ext ψ z
  simp only [QuantumInformation.diagPhaseUnitary_apply]
  obtain ⟨m, hm⟩ := hf z
  rw [hm, Complex.ofReal_intCast]
  have hexp :
      -Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) * (m : ℂ) =
        -Complex.I * (γ : ℂ) * (m : ℂ) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma qaoaUnitary_update_gamma_of_int {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, ∃ m : ℤ, f z = m) :
    ∀ {L : ℕ} (γ β : Fin L → ℝ) (j : Fin L),
      QuantumInformation.qaoaUnitary f (Function.update γ j (γ j + 2 * Real.pi)) β =
        QuantumInformation.qaoaUnitary f γ β
  | 0, _, _, j => Fin.elim0 j
  | k + 1, γ, β, j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [QuantumInformation.qaoaUnitary_succ, QuantumInformation.qaoaUnitary_succ,
        Function.update_self]
      have hsub : (Function.update γ (Fin.last k) (γ (Fin.last k) + 2 * Real.pi)) ∘
          Fin.castSucc = γ ∘ Fin.castSucc := by
        ext i; exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [hsub, QuantumInformation.qaoaLayer_def, QuantumInformation.qaoaLayer_def,
        diagPhaseUnitary_add_two_pi_of_int _ hf]
    · intro j'
      rw [QuantumInformation.qaoaUnitary_succ, QuantumInformation.qaoaUnitary_succ]
      have hlast : Function.update γ j'.castSucc (γ j'.castSucc + 2 * Real.pi) (Fin.last k) =
          γ (Fin.last k) := Function.update_of_ne (Fin.castSucc_ne_last j').symm _ _
      have hsub : (Function.update γ j'.castSucc (γ j'.castSucc + 2 * Real.pi)) ∘ Fin.castSucc =
          Function.update (γ ∘ Fin.castSucc) j' ((γ ∘ Fin.castSucc) j' + 2 * Real.pi) := by
        ext i; by_cases hi : i = j' <;> simp [hi, Fin.castSucc_inj]
      rw [hlast, hsub, qaoaUnitary_update_gamma_of_int hf (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) j']

/-- When `f` is integer-valued, shifting any cost angle `γ j` by `2π` leaves
`QuantumInformation.qaoaState` invariant. -/
theorem qaoaState_update_gamma_of_int {n L : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, ∃ m : ℤ, f z = m) (γ β : Fin L → ℝ) (j : Fin L)
    (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaState f (Function.update γ j (γ j + 2 * Real.pi)) β ψ₀ =
      QuantumInformation.qaoaState f γ β ψ₀ := by
  rw [QuantumInformation.qaoaState_def, QuantumInformation.qaoaState_def,
    qaoaUnitary_update_gamma_of_int hf]

/-- For integer-valued `f`, `QuantumInformation.qaoaEnergy` is `2π`-periodic in every `γ j`. -/
theorem qaoaEnergy_periodic_gamma_of_int {n L : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, ∃ m : ℤ, f z = m) (γ β : Fin L → ℝ) (j : Fin L)
    (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaEnergy f (Function.update γ j (γ j + 2 * Real.pi)) β ψ₀ =
      QuantumInformation.qaoaEnergy f γ β ψ₀ := by
  rw [QuantumInformation.qaoaEnergy_def, QuantumInformation.qaoaEnergy_def,
    qaoaState_update_gamma_of_int hf]

/-- For integer-weighted graphs, `QuantumInformation.qaoaEnergy` for Max-Cut is `2π`-periodic
in every cost parameter `γ j`. -/
theorem qaoaEnergy_maxCut_periodic_gamma_of_int {n L : ℕ} (G : SimpleGraph (Fin n))
    {w : Fin n → Fin n → ℝ} (hw : ∀ u v, ∃ k : ℤ, w u v = k)
    (γ β : Fin L → ℝ) (j : Fin L) (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaEnergy (cutWeight G w)
        (Function.update γ j (γ j + 2 * Real.pi)) β ψ₀ =
      QuantumInformation.qaoaEnergy (cutWeight G w) γ β ψ₀ :=
  qaoaEnergy_periodic_gamma_of_int (cutWeight_exists_int G hw) γ β j ψ₀

end Periodicity

section K2AndK8Counterexamples

private lemma qaoaState_one_layer {n : ℕ} (f : (Fin n → Bool) → ℝ) (γ β : ℝ)
    (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.qaoaState f (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) ψ₀ =
      QuantumInformation.qaoaMixerUnitary β (QuantumInformation.diagPhaseUnitary γ f ψ₀) := by
  rw [QuantumInformation.qaoaState_def, QuantumInformation.qaoaUnitary_succ,
    QuantumInformation.qaoaUnitary_zero, LinearMap.comp_id, QuantumInformation.qaoaLayer_apply]

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun z := (z 0, z 1)
  invFun p := ![p.1, p.2]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma cutWeight_K2 (w : Fin 2 → Fin 2 → ℝ) (z : Fin 2 → Bool) :
    cutWeight (⊤ : SimpleGraph (Fin 2)) w z = if z 0 ≠ z 1 then w 0 1 else 0 := by
  rw [cutWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp [Fin.lt_def]

private lemma norm_sq_K2_cut_amp (c γ β : ℝ) :
    ‖((1 / 2 : ℝ) : ℂ) *
        (Complex.cos ((2 * β : ℝ) : ℂ) * Complex.exp (-Complex.I * c * γ) -
          Complex.I * Complex.sin ((2 * β : ℝ) : ℂ))‖ ^ 2 =
      (1 / 4 : ℝ) * (1 + Real.sin (4 * β) * Real.sin (c * γ)) := by
  have hexp : Complex.exp (-Complex.I * c * γ) =
      (Real.cos (c * γ) : ℂ) - Complex.I * (Real.sin (c * γ) : ℂ) := by
    have harg : -Complex.I * (c : ℂ) * (γ : ℂ) = ((-(c * γ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
  have htrig1 : Real.cos (c * γ) ^ 2 + Real.sin (c * γ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (c * γ)
  have htrig2 : Real.cos (2 * β) ^ 2 + Real.sin (2 * β) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * β)
  have hsin4 : Real.sin (4 * β) = 2 * Real.sin (2 * β) * Real.cos (2 * β) := by
    rw [show (4 : ℝ) * β = 2 * (2 * β) by ring, Real.sin_two_mul]
  rw [hsin4]
  linear_combination (1 / 4 : ℝ) * Real.cos (2 * β) ^ 2 * htrig1 + (1 / 4 : ℝ) * htrig2

private lemma qaoaState_K2_cut_amps {w : Fin 2 → Fin 2 → ℝ} {c : ℝ}
    (hw : w 0 1 = c) (γ β : ℝ) :
    let ψ := QuantumInformation.qaoaState
      (cutWeight (⊤ : SimpleGraph (Fin 2)) w) (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β)
      (plusState 2)
    let amp : ℂ := ((1 / 2 : ℝ) : ℂ) *
      (Complex.cos ((2 * β : ℝ) : ℂ) * Complex.exp (-Complex.I * c * γ) -
        Complex.I * Complex.sin ((2 * β : ℝ) : ℂ))
    ψ.ofLp ![false, true] = amp ∧ ψ.ofLp ![true, false] = amp := by
  intro ψ amp
  have hψ : ψ = QuantumInformation.pauliXRotOp β 0
      (QuantumInformation.pauliXRotOp β 1
        (QuantumInformation.diagPhaseUnitary γ
          (cutWeight (⊤ : SimpleGraph (Fin 2)) w) (plusState 2))) := by
    simp [ψ, qaoaState_one_layer, QuantumInformation.qaoaMixerUnitary_def, List.finRange_succ]
  have hbf0 (a b : Bool) : QuantumInformation.bitFlip 0 ![a, b] = ![!a, b] := by
    ext i; fin_cases i <;> rfl
  have hbf1 (a b : Bool) : QuantumInformation.bitFlip 1 ![a, b] = ![a, !b] := by
    ext i; fin_cases i <;> rfl
  have hc (a b : Bool) :
      cutWeight (⊤ : SimpleGraph (Fin 2)) w ![a, b] = if a ≠ b then c else 0 := by
    rw [cutWeight_K2]; simp [hw]
  have hplus : (1 / Real.sqrt (2 ^ 2 : ℝ) : ℝ) = 1 / 2 := by
    rw [show (2 ^ 2 : ℝ) = 2 ^ 2 by rfl, Real.sqrt_sq (by norm_num)]
  have h2cos : Complex.cos ((2 * β : ℝ) : ℂ) =
      Complex.cos (β : ℂ) * Complex.cos (β : ℂ) - Complex.sin (β : ℂ) * Complex.sin (β : ℂ) := by
    push_cast; rw [show (2 : ℂ) * β = β + β by ring, Complex.cos_add]
  have h2sin : Complex.sin ((2 * β : ℝ) : ℂ) =
      2 * Complex.sin (β : ℂ) * Complex.cos (β : ℂ) := by
    push_cast; rw [show (2 : ℂ) * β = β + β by ring, Complex.sin_add]; ring
  constructor <;>
  · rw [hψ]
    simp only [QuantumInformation.pauliXRotOp_apply, hbf0, hbf1, Bool.not_false, Bool.not_true,
      QuantumInformation.diagPhaseUnitary_apply, plusState_apply, hplus, hc, ne_eq,
      not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, Bool.true_eq_false,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, amp, h2cos, h2sin]
    rw [show -Complex.I * (γ : ℂ) * (c : ℂ) = -Complex.I * (c : ℂ) * (γ : ℂ) by ring]
    ring_nf; simp [Complex.I_sq]; ring

/-- Exact closed-form expectation value of single-layer QAOA (`L = 1`) for weighted Max-Cut on
the 2-qubit complete graph `K_2` with edge weight `w 0 1 = c`. -/
theorem qaoaEnergy_K2_eq {w : Fin 2 → Fin 2 → ℝ} {c : ℝ}
    (hw : w 0 1 = c) (γ β : ℝ) :
    QuantumInformation.qaoaEnergy (cutWeight (⊤ : SimpleGraph (Fin 2)) w)
        (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) (plusState 2) =
      (c / 2) * (1 + Real.sin (4 * β) * Real.sin (c * γ)) := by
  rw [QuantumInformation.qaoaEnergy_def, QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  have hsum :
      (∑ z : Fin 2 → Bool,
        cutWeight (⊤ : SimpleGraph (Fin 2)) w z *
          QuantumInformation.bornProb
            (QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin 2)) w)
              (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) (plusState 2)) z) =
      ∑ p : Bool × Bool,
        cutWeight (⊤ : SimpleGraph (Fin 2)) w ![p.1, p.2] *
          ‖(QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin 2)) w)
            (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) (plusState 2)).ofLp ![p.1, p.2]‖ ^ 2 := by
    simp only [QuantumInformation.bornProb_apply]
    exact (Equiv.sum_comp fin2BoolEquiv.symm _).symm
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hc (a b : Bool) :
      cutWeight (⊤ : SimpleGraph (Fin 2)) w ![a, b] = if a ≠ b then c else 0 := by
    rw [cutWeight_K2]; simp [hw]
  obtain ⟨hamp_ft, hamp_tf⟩ := qaoaState_K2_cut_amps hw γ β
  simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false, not_false_eq_true,
    Bool.false_eq_true, hamp_ft, hamp_tf, norm_sq_K2_cut_amp]
  ring

/-- Counterexample showing that for edge weight `w 0 1 = 1 / 2 ∈ (0, 1)` on `K_2`, the QAOA
energy is not `2π`-periodic in `γ`. -/
theorem qaoaEnergy_K2_half_weight_not_two_pi_periodic
    {w : Fin 2 → Fin 2 → ℝ} (hw : w 0 1 = 1 / 2) :
    QuantumInformation.qaoaEnergy (cutWeight (⊤ : SimpleGraph (Fin 2)) w)
        (fun _ : Fin 1 ↦ Real.pi + 2 * Real.pi) (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 2) ≠
      QuantumInformation.qaoaEnergy (cutWeight (⊤ : SimpleGraph (Fin 2)) w)
        (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 2) := by
  rw [qaoaEnergy_K2_eq hw, qaoaEnergy_K2_eq hw]
  have hsin_beta : Real.sin (4 * (Real.pi / 8)) = 1 := by
    rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin_g1 : Real.sin ((1 / 2 : ℝ) * (Real.pi + 2 * Real.pi)) = -1 := by
    rw [show (1 / 2 : ℝ) * (Real.pi + 2 * Real.pi) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hsin_g2 : Real.sin ((1 / 2 : ℝ) * Real.pi) = 1 := by
    rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin_beta, hsin_g1, hsin_g2]; norm_num

/-- Closed-form cut weight of a bitstring `z` on the complete graph `K_n` with uniform edge
weight `c`: `cutWeight ⊤ (fun _ _ ↦ c) z = c * ((cutSet z).card * (n - (cutSet z).card))`. -/
theorem cutWeight_top_const_eq_card {n : ℕ} (c : ℝ) (z : Fin n → Bool) :
    cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ c) z =
      c * ((cutSet z).card * (n - (cutSet z).card) : ℕ) := by
  classical
  have hscale :
      cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ c) z =
        c * cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ 1) z := by
    rw [cutWeight_def, cutWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [hscale, cutWeight_unweighted_eq_cutEdgeCount, SimpleGraph.cutEdgeCount_def]
  have hinter : (⊤ : SimpleGraph (Fin n)).interedges (cutSet z) (cutSet z)ᶜ =
      (cutSet z) ×ˢ (cutSet z)ᶜ := by
    ext ⟨u, v⟩
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_product]
    exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩,
      fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun huv ↦ Finset.mem_compl.mp hv (huv ▸ hu)⟩⟩
  rw [hinter, Finset.card_product, Finset.card_compl, Fintype.card_fin]

private lemma cutWeight_top_const_eq_sum {n : ℕ} (c : ℝ) (z : Fin n → Bool) :
    cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ c) z =
      c * ∑ u : Fin n, ∑ v : Fin n,
        if u < v then (if z u ≠ z v then (1 : ℝ) else 0) else 0 := by
  classical
  rw [cutWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u < v
  · have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := ne_of_lt huv
    by_cases hz : z u ≠ z v <;> simp [huv, hadj, hz]
  · simp [huv]

private def paritySign {n : ℕ} (z : Fin n → Bool) : ℝ :=
  ∏ q : Fin n, QuantumInformation.bitSpin (z q)

private lemma paritySign_bitFlip {n : ℕ} (q : Fin n) (z : Fin n → Bool) :
    paritySign (QuantumInformation.bitFlip q z) = -paritySign z := by
  rw [paritySign, paritySign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
    ← Finset.mul_prod_erase Finset.univ (fun r ↦ QuantumInformation.bitSpin (z r))
      (Finset.mem_univ q)]
  have hprod :
      (∏ r ∈ Finset.univ.erase q,
        QuantumInformation.bitSpin (QuantumInformation.bitFlip q z r)) =
        ∏ r ∈ Finset.univ.erase q, QuantumInformation.bitSpin (z r) :=
    Finset.prod_congr rfl fun r hr ↦ by
      rw [QuantumInformation.bitFlip_ne z (Finset.ne_of_mem_erase hr)]
  rw [QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not, hprod, neg_mul]

private lemma paritySign_eq_neg_one_pow {n : ℕ} (z : Fin n → Bool) :
    (paritySign z : ℂ) = (-1 : ℂ) ^ (cutSet z).card := by
  rw [paritySign, Complex.ofReal_prod]
  have hterm : (∏ q : Fin n, (QuantumInformation.bitSpin (z q) : ℂ)) =
      ∏ q : Fin n, if q ∈ cutSet z then (-1 : ℂ) else 1 :=
    Finset.prod_congr rfl fun q _ ↦ by cases hq : z q <;> simp [hq]
  rw [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private noncomputable def parityOp (n : ℕ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.diagBasisOp paritySign

private lemma parityOp_comp_pauliXRotOp {n : ℕ} (β : ℝ) (q : Fin n) :
    QuantumInformation.pauliXRotOp β q ∘ₗ parityOp n =
      parityOp n ∘ₗ QuantumInformation.pauliXRotOp (-β) q := by
  ext ψ z
  simp only [LinearMap.comp_apply, parityOp, QuantumInformation.diagBasisOp_apply,
    QuantumInformation.pauliXRotOp_apply, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    paritySign_bitFlip, Complex.ofReal_neg]
  ring

private lemma parityOp_comp_mixerListOp {n : ℕ} (β : ℝ) (l : List (Fin n)) :
    mixerListOp β l ∘ₗ parityOp n = parityOp n ∘ₗ mixerListOp (-β) l := by
  induction l with
  | nil => simp [mixerListOp]
  | cons q l ih =>
    rw [mixerListOp_cons, mixerListOp_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
      parityOp_comp_pauliXRotOp, LinearMap.comp_assoc]

private lemma parityOp_comp_qaoaMixerUnitary {n : ℕ} (β : ℝ) :
    QuantumInformation.qaoaMixerUnitary β ∘ₗ parityOp n =
      parityOp n ∘ₗ QuantumInformation.qaoaMixerUnitary (-β) := by
  simpa [QuantumInformation.qaoaMixerUnitary_def, mixerListOp] using
    parityOp_comp_mixerListOp β (List.finRange n)

private lemma exp_neg_nat_mul_pi_mul_I (k : ℕ) :
    Complex.exp (-(k : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : -((k + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) =
        -(k : ℂ) * (Real.pi * Complex.I) + -(Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, ih, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      pow_succ]

private lemma diagPhaseUnitary_K8_half_add_two_pi (γ : ℝ) :
    QuantumInformation.diagPhaseUnitary (γ + 2 * Real.pi)
        (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2)) =
      parityOp 8 ∘ₗ QuantumInformation.diagPhaseUnitary γ
        (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2)) := by
  ext ψ z
  simp only [LinearMap.comp_apply, QuantumInformation.diagPhaseUnitary_apply, parityOp,
    QuantumInformation.diagBasisOp_apply, paritySign_eq_neg_one_pow]
  set k : ℕ := (cutSet z).card
  set m : ℕ := k * (8 - k)
  have hk : k ≤ 8 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
  have heven : (m + k) % 2 = 0 := by
    have h : ∀ j : Fin 9, (j.1 * (8 - j.1) + j.1) % 2 = 0 := by decide
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (m : ℤ) = (k : ℤ) + 2 * t := ⟨((m : ℤ) - k) / 2, by omega⟩
  have hmR : (m : ℝ) = (k : ℝ) + 2 * (t : ℝ) := by exact_mod_cast ht
  have hf : cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2) z = (1 / 2 : ℝ) * m :=
    cutWeight_top_const_eq_card (1 / 2) z
  have hexp :
      -Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) *
          ((cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2) z : ℝ) : ℂ) =
        (-Complex.I * (γ : ℂ) *
          ((cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2) z : ℝ) : ℂ)) +
          (-(k : ℂ) * (Real.pi * Complex.I) + ((-t : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    rw [hf, hmR]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, exp_neg_nat_mul_pi_mul_I,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  ring

private lemma qaoaEnergy_K8_half_add_two_pi (γ β : ℝ) :
    QuantumInformation.qaoaEnergy (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
        (fun _ : Fin 1 ↦ γ + 2 * Real.pi) (fun _ : Fin 1 ↦ β) (plusState 8) =
      QuantumInformation.qaoaEnergy (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
        (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ -β) (plusState 8) := by
  have hst :
      QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
          (fun _ : Fin 1 ↦ γ + 2 * Real.pi) (fun _ : Fin 1 ↦ β) (plusState 8) =
        parityOp 8 (QuantumInformation.qaoaState
          (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
          (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ -β) (plusState 8)) := by
    rw [qaoaState_one_layer, qaoaState_one_layer, diagPhaseUnitary_K8_half_add_two_pi,
      LinearMap.comp_apply]
    exact LinearMap.congr_fun (parityOp_comp_qaoaMixerUnitary (n := 8) β)
      (QuantumInformation.diagPhaseUnitary γ
        (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2)) (plusState 8))
  rw [QuantumInformation.qaoaEnergy_def, QuantumInformation.qaoaEnergy_def,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsign : |paritySign z| = 1 := by
    rw [paritySign, Finset.abs_prod]
    exact Finset.prod_eq_one fun q _ ↦ QuantumInformation.abs_bitSpin (z q)
  have hnorm :
      ‖(QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
          (fun _ : Fin 1 ↦ γ + 2 * Real.pi) (fun _ : Fin 1 ↦ β) (plusState 8)).ofLp z‖ =
        ‖(QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
          (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ -β) (plusState 8)).ofLp z‖ := by
    rw [hst]
    simp [parityOp, Complex.norm_real, hsign]
  simp only [QuantumInformation.bornProb_apply, hnorm]

private def cutInd {n : ℕ} (u v : Fin n) (z : Fin n → Bool) : ℝ :=
  if z u ≠ z v then 1 else 0

private lemma mixerListOp_perm {n : ℕ} (β : ℝ) {l₁ l₂ : List (Fin n)} (h : l₁.Perm l₂) :
    mixerListOp β l₁ = mixerListOp β l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [mixerListOp_cons, mixerListOp_cons, ih]
  | swap x y l =>
    simp only [mixerListOp_cons, ← LinearMap.comp_assoc,
      QuantumInformation.pauliXRotOp_comm β β x y]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma mixerListOp_comm_pauliXRotOp {n : ℕ} (β₁ β₂ : ℝ) (l : List (Fin n)) (j : Fin n) :
    mixerListOp β₁ l ∘ₗ QuantumInformation.pauliXRotOp β₂ j =
      QuantumInformation.pauliXRotOp β₂ j ∘ₗ mixerListOp β₁ l := by
  induction l with
  | nil => simp [mixerListOp]
  | cons i l ih =>
    rw [mixerListOp_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
      QuantumInformation.pauliXRotOp_comm, LinearMap.comp_assoc]

private lemma pauliXRotOp_comm_diagBasisOp {n : ℕ} (β : ℝ) (q : Fin n)
    {g : (Fin n → Bool) → ℝ} (hg : ∀ z, g (QuantumInformation.bitFlip q z) = g z) :
    QuantumInformation.pauliXRotOp β q ∘ₗ QuantumInformation.diagBasisOp g =
      QuantumInformation.diagBasisOp g ∘ₗ QuantumInformation.pauliXRotOp β q := by
  ext ψ z
  simp only [LinearMap.comp_apply, QuantumInformation.pauliXRotOp_apply,
    QuantumInformation.diagBasisOp_apply, hg z]
  ring

private lemma mixerListOp_comm_diagBasisOp {n : ℕ} (β : ℝ) (l : List (Fin n))
    {g : (Fin n → Bool) → ℝ} (hg : ∀ q ∈ l, ∀ z, g (QuantumInformation.bitFlip q z) = g z) :
    mixerListOp β l ∘ₗ QuantumInformation.diagBasisOp g =
      QuantumInformation.diagBasisOp g ∘ₗ mixerListOp β l := by
  induction l with
  | nil => simp [mixerListOp]
  | cons q l ih =>
    rw [mixerListOp_cons, LinearMap.comp_assoc,
      ih (fun r hr z ↦ hg r (List.mem_cons_of_mem q hr) z), ← LinearMap.comp_assoc,
      pauliXRotOp_comm_diagBasisOp β q (hg q List.mem_cons_self), LinearMap.comp_assoc]

private lemma inner_mixerListOp {n : ℕ} (β : ℝ) (l : List (Fin n))
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪mixerListOp β l ψ, mixerListOp β l φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction l with
  | nil => simp [mixerListOp]
  | cons q l ih =>
    rw [mixerListOp_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      QuantumInformation.inner_pauliXRotOp, ih]

private lemma expectationValue_cutInd_qaoaMixerUnitary {n : ℕ} (β : ℝ)
    {u v : Fin n} (huv : u < v) (φ : QuantumInformation.QubitSpace n) :
    QuantumInformation.expectationValue (QuantumInformation.diagBasisOp (cutInd u v))
        (QuantumInformation.qaoaMixerUnitary β φ) =
      QuantumInformation.expectationValue (QuantumInformation.diagBasisOp (cutInd u v))
        (QuantumInformation.pauliXRotOp β u (QuantumInformation.pauliXRotOp β v φ)) := by
  let l₁ := (List.finRange n).erase u
  let rest := l₁.erase v
  have hu : u ∈ List.finRange n := List.mem_finRange u
  have hv : v ∈ l₁ := (List.mem_erase_of_ne huv.ne.symm).mpr (List.mem_finRange v)
  have hperm : (List.finRange n).Perm (u :: v :: rest) :=
    (List.perm_cons_erase hu).trans ((List.perm_cons_erase hv).cons u)
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hu_not : u ∉ rest := fun h ↦ ((hnodup.mem_erase_iff).mp (List.mem_of_mem_erase h)).1 rfl
  have hv_not : v ∉ rest := fun h ↦ ((hnodup.erase u).mem_erase_iff.mp h).1 rfl
  have hcut : ∀ q ∈ rest, ∀ z, cutInd u v (QuantumInformation.bitFlip q z) = cutInd u v z := by
    intro q hq z
    rw [cutInd, cutInd, QuantumInformation.bitFlip_ne z (fun h ↦ hu_not (by subst h; exact hq)),
      QuantumInformation.bitFlip_ne z (fun h ↦ hv_not (by subst h; exact hq))]
  have hmix : QuantumInformation.qaoaMixerUnitary β =
      mixerListOp β rest ∘ₗ
        (QuantumInformation.pauliXRotOp β u ∘ₗ QuantumInformation.pauliXRotOp β v) := by
    rw [QuantumInformation.qaoaMixerUnitary_def]
    change mixerListOp β (List.finRange n) = _
    rw [mixerListOp_perm β hperm, mixerListOp_cons, mixerListOp_cons,
      ← mixerListOp_comm_pauliXRotOp, ← LinearMap.comp_assoc, ← mixerListOp_comm_pauliXRotOp,
      LinearMap.comp_assoc]
  rw [hmix, LinearMap.comp_apply, LinearMap.comp_apply,
    QuantumInformation.expectationValue_apply, QuantumInformation.expectationValue_apply]
  have hcomm := LinearMap.congr_fun (mixerListOp_comm_diagBasisOp β rest hcut)
    (QuantumInformation.pauliXRotOp β u (QuantumInformation.pauliXRotOp β v φ))
  simp only [LinearMap.comp_apply] at hcomm
  rw [← hcomm, inner_mixerListOp]

private lemma sum_cutInd_eq_sum_S00 {n : ℕ} {u v : Fin n} (huv : u < v)
    (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, cutInd u v x * g x) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ z u = false ∧ z v = false),
        (g (QuantumInformation.bitFlip v z) + g (QuantumInformation.bitFlip u z)) := by
  let S00 := Finset.univ.filter (fun z : Fin n → Bool ↦ z u = false ∧ z v = false)
  let S01 := Finset.univ.filter (fun x : Fin n → Bool ↦ x u = false ∧ x v = true)
  let S10 := Finset.univ.filter (fun x : Fin n → Bool ↦ x u = true ∧ x v = false)
  have hpart :
      (∑ x : Fin n → Bool, cutInd u v x * g x) = (∑ x ∈ S01, g x) + (∑ x ∈ S10, g x) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [cutInd]
    cases hx1 : x u <;> cases hx2 : x v <;> simp
  have hS01 : ∑ x ∈ S01, g x = ∑ z ∈ S00, g (QuantumInformation.bitFlip v z) := by
    refine (Finset.sum_bij (fun z _ ↦ QuantumInformation.bitFlip v z) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro z hz; rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, by rw [QuantumInformation.bitFlip_ne z huv.ne]; exact hz.2.1,
        by rw [QuantumInformation.bitFlip_same, hz.2.2]; rfl⟩
    · intro _ _ _ _ heq; simpa using congrArg (QuantumInformation.bitFlip v) heq
    · intro x hx; rw [Finset.mem_filter] at hx
      refine ⟨QuantumInformation.bitFlip v x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [QuantumInformation.bitFlip_ne x huv.ne]; exact hx.2.1,
        by rw [QuantumInformation.bitFlip_same, hx.2.2]; rfl⟩, by simp⟩
  have hS10 : ∑ x ∈ S10, g x = ∑ z ∈ S00, g (QuantumInformation.bitFlip u z) := by
    refine (Finset.sum_bij (fun z _ ↦ QuantumInformation.bitFlip u z) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro z hz; rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, by rw [QuantumInformation.bitFlip_same, hz.2.1]; rfl,
        by rw [QuantumInformation.bitFlip_ne z huv.ne.symm]; exact hz.2.2⟩
    · intro _ _ _ _ heq; simpa using congrArg (QuantumInformation.bitFlip u) heq
    · intro x hx; rw [Finset.mem_filter] at hx
      refine ⟨QuantumInformation.bitFlip u x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [QuantumInformation.bitFlip_same, hx.2.1]; rfl,
        by rw [QuantumInformation.bitFlip_ne x huv.ne.symm]; exact hx.2.2⟩, by simp⟩
  rw [hpart, hS01, hS10, Finset.sum_add_distrib]

private lemma norm_sq_sub_neg_angle (β : ℝ) (a b d : ℂ) :
    ‖Complex.cos ((2 * β : ℝ) : ℂ) * b -
        (Complex.I / 2) * Complex.sin ((2 * β : ℝ) : ℂ) * (a + d)‖ ^ 2 -
      ‖Complex.cos ((2 * (-β) : ℝ) : ℂ) * b -
        (Complex.I / 2) * Complex.sin ((2 * (-β) : ℝ) : ℂ) * (a + d)‖ ^ 2 =
      -(Real.sin (4 * β)) * (b * starRingEnd ℂ (a + d)).im := by
  let A : ℂ := Complex.cos ((2 * β : ℝ) : ℂ) * b
  let B : ℂ := (Complex.I / 2) * Complex.sin ((2 * β : ℝ) : ℂ) * (a + d)
  have hneg : Complex.cos ((2 * (-β) : ℝ) : ℂ) * b -
      (Complex.I / 2) * Complex.sin ((2 * (-β) : ℝ) : ℂ) * (a + d) = A + B := by
    simp only [A, B, show (2 * (-β) : ℝ) = -(2 * β) by ring, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg]
    ring
  change ‖A - B‖ ^ 2 - ‖_‖ ^ 2 = _
  rw [hneg, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_add]
  have hconjB : starRingEnd ℂ B =
      (-Complex.I / 2) * (Real.sin (2 * β) : ℂ) * starRingEnd ℂ (a + d) := by
    simp only [B, map_mul, map_div₀, Complex.conj_I, map_ofNat, ← Complex.ofReal_sin,
      Complex.conj_ofReal]
  have hsin4 : Real.sin (4 * β) = 2 * Real.sin (2 * β) * Real.cos (2 * β) := by
    rw [show (4 : ℝ) * β = 2 * (2 * β) by ring, Real.sin_two_mul]
  have hprod : A * starRingEnd ℂ B =
      ((-(Real.sin (4 * β) / 4 : ℝ) : ℂ)) * (Complex.I * (b * starRingEnd ℂ (a + d))) := by
    rw [hconjB]; simp only [A, ← Complex.ofReal_cos, hsin4]; push_cast; ring
  have hre :
      (A * starRingEnd ℂ B).re = (Real.sin (4 * β) / 4) * (b * starRingEnd ℂ (a + d)).im := by
    rw [hprod, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    ring
  linarith

private lemma neg_im_phase_mul (n : ℕ) (γ α₁ α₂ : ℝ) :
    let a : ℂ := ((1 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ);
    -((Complex.exp (-Complex.I * (γ : ℂ) * (α₁ : ℂ)) * a) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (α₂ : ℂ)) * a)).im =
      (1 / (2 : ℝ) ^ n) * Real.sin (γ * (α₁ - α₂)) := by
  intro a
  have ha2 : a * starRingEnd ℂ a = ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) := by
    dsimp only [a]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
  have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (α₂ : ℂ))) =
      Complex.exp (Complex.I * (γ : ℂ) * (α₂ : ℂ)) := by
    rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hmul : (Complex.exp (-Complex.I * (γ : ℂ) * (α₁ : ℂ)) * a) *
      starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (α₂ : ℂ)) * a) =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        Complex.exp ((-(γ * (α₁ - α₂)) : ℝ) * Complex.I) := by
    rw [map_mul, hconj]
    calc _ = (a * starRingEnd ℂ a) * (Complex.exp (-Complex.I * (γ : ℂ) * (α₁ : ℂ)) *
          Complex.exp (Complex.I * (γ : ℂ) * (α₂ : ℂ))) := by ring
      _ = ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.exp ((-(γ * (α₁ - α₂)) : ℝ) * Complex.I) := by
          rw [ha2, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hmul, Complex.exp_mul_I, Complex.im_ofReal_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.sin_neg]
  ring

private lemma sum_filter_prod_exp_bitSpin {n : ℕ} (S : Finset (Fin n)) (θ : ℝ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ ∀ q ∉ S, z q = false),
      ∏ q ∈ S, Complex.exp (Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (z q) : ℂ))) =
      ((2 : ℂ) * Complex.cos (θ : ℂ)) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hset : Finset.univ.filter (fun z : Fin n → Bool ↦ ∀ q ∉ (∅ : Finset (Fin n)),
        z q = false) = {fun _ ↦ false} := by ext z; simp [funext_iff]
    rw [hset, Finset.sum_singleton, Finset.prod_empty, Finset.card_empty, pow_zero]
  | @insert a S ha ih =>
    let F : Finset (Fin n) → Finset (Fin n → Bool) :=
      fun T ↦ Finset.univ.filter (fun z : Fin n → Bool ↦ ∀ q ∉ T, z q = false)
    have hpart : F (insert a S) =
        (F (insert a S)).filter (fun z ↦ z a = false) ∪
          (F (insert a S)).filter (fun z ↦ z a = true) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]; cases hz : z a <;> tauto
    have hdisj : Disjoint ((F (insert a S)).filter (fun z ↦ z a = false))
        ((F (insert a S)).filter (fun z ↦ z a = true)) := by
      rw [Finset.disjoint_left]; intro z h0 h1
      simp only [Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact Bool.false_ne_true h1.2
    have hF0 : (F (insert a S)).filter (fun z ↦ z a = false) = F S := by
      ext z; simp only [F, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, not_or, true_and]
      exact ⟨fun ⟨h, ha0⟩ q hq ↦ if hqa : q = a then hqa ▸ ha0 else h q ⟨hqa, hq⟩,
        fun h ↦ ⟨fun q hq ↦ h q hq.2, h a ha⟩⟩
    have hsum0 :
        (∑ z ∈ F S, ∏ q ∈ insert a S,
          Complex.exp (Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (z q) : ℂ))) =
          Complex.exp ((θ : ℂ) * Complex.I) * ∑ z ∈ F S, ∏ q ∈ S,
            Complex.exp (Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (z q) : ℂ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Finset.mem_filter] at hz
      rw [Finset.prod_insert ha, hz.2 a ha, QuantumInformation.bitSpin_false]; push_cast; ring_nf
    have hsum1 :
        (∑ z ∈ (F (insert a S)).filter (fun z ↦ z a = true), ∏ q ∈ insert a S,
          Complex.exp (Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (z q) : ℂ))) =
          Complex.exp (-(θ : ℂ) * Complex.I) * ∑ z ∈ F S, ∏ q ∈ S,
            Complex.exp (Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (z q) : ℂ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun z _ ↦ QuantumInformation.bitFlip a z) ?_ ?_ ?_ ?_).symm
      · intro z hz; rw [Finset.mem_filter] at hz
        simp only [F, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, not_or, true_and]
        exact ⟨fun q ⟨hqa, hqS⟩ ↦ by rw [QuantumInformation.bitFlip_ne z hqa]; exact hz.2 q hqS,
          by rw [QuantumInformation.bitFlip_same, hz.2 a ha]; rfl⟩
      · intro _ _ _ _ heq; simpa using congrArg (QuantumInformation.bitFlip a) heq
      · intro z hz
        simp only [F, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, not_or, true_and] at hz
        refine ⟨QuantumInformation.bitFlip a z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun q hq ↦ if hqa : q = a then by rw [hqa, QuantumInformation.bitFlip_same, hz.2]; rfl
            else by rw [QuantumInformation.bitFlip_ne z hqa]; exact hz.1 q ⟨hqa, hq⟩⟩, by simp⟩
      · intro z hz; rw [Finset.mem_filter] at hz
        rw [Finset.prod_insert ha, QuantumInformation.bitFlip_same, hz.2 a ha, Bool.not_false,
          QuantumInformation.bitSpin_true]
        have hprod :
            (∏ q ∈ S, Complex.exp (Complex.I * (θ : ℂ) *
              (QuantumInformation.bitSpin (QuantumInformation.bitFlip a z q) : ℂ))) =
              ∏ q ∈ S, Complex.exp (Complex.I * (θ : ℂ) *
                (QuantumInformation.bitSpin (z q) : ℂ)) :=
          Finset.prod_congr rfl fun q hq ↦ by
            rw [QuantumInformation.bitFlip_ne z (fun h ↦ ha (by subst h; exact hq))]
        rw [hprod]; push_cast; ring_nf
    change (∑ z ∈ F (insert a S), _) = _
    rw [hpart, Finset.sum_union hdisj, hF0, hsum0, hsum1, ← add_mul, ← Complex.two_cos,
      ih, Finset.card_insert_of_notMem ha, pow_succ']

private lemma cutSet_bitFlip_of_false {n : ℕ} {i : Fin n} {z : Fin n → Bool}
    (hz : z i = false) :
    cutSet (QuantumInformation.bitFlip i z) = insert i (cutSet z) := by
  ext q; by_cases hq : q = i <;> simp [hq, hz, QuantumInformation.bitFlip_ne]

/-- Exact odd-in-`β` single-edge expectation difference for single-layer QAOA (`L = 1`) on `K_n`
with uniform edge weight `c`: for every edge `u < v`,
`⟨f_{u,v}⟩_{γ,β} - ⟨f_{u,v}⟩_{γ,-β} = sin(4β) * sin(c γ) * cos(c γ)^(n - 2)`. -/
theorem qaoaEnergy_top_const_singleEdge_sub_neg {n : ℕ} (c γ β : ℝ) {u v : Fin n} (huv : u < v) :
    QuantumInformation.expectationValue
        (QuantumInformation.diagBasisOp (fun z ↦ if z u ≠ z v then (1 : ℝ) else 0))
        (QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ c))
          (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) (plusState n)) -
      QuantumInformation.expectationValue
        (QuantumInformation.diagBasisOp (fun z ↦ if z u ≠ z v then (1 : ℝ) else 0))
        (QuantumInformation.qaoaState (cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ c))
          (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ -β) (plusState n)) =
      Real.sin (4 * β) * Real.sin (c * γ) * Real.cos (c * γ) ^ (n - 2) := by
  change QuantumInformation.expectationValue (QuantumInformation.diagBasisOp (cutInd u v)) _ -
    QuantumInformation.expectationValue (QuantumInformation.diagBasisOp (cutInd u v)) _ = _
  let f := cutWeight (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ c)
  let φ := QuantumInformation.diagPhaseUnitary γ f (plusState n)
  let S_rest : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hn2 : 2 ≤ n := by
    have hcard : ({u, v} : Finset (Fin n)).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rwa [Finset.card_pair huv.ne] at hcard
  have hS_card : S_rest.card = n - 2 := by
    rw [Finset.card_erase_of_mem ((Finset.mem_erase).mpr ⟨huv.ne.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  rw [qaoaState_one_layer, qaoaState_one_layer,
    expectationValue_cutInd_qaoaMixerUnitary β huv φ,
    expectationValue_cutInd_qaoaMixerUnitary (-β) huv φ,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  simp only [QuantumInformation.bornProb_apply]
  rw [sum_cutInd_eq_sum_S00 huv, sum_cutInd_eq_sum_S00 huv, ← Finset.sum_sub_distrib]
  let S00 := Finset.univ.filter (fun z : Fin n → Bool ↦ z u = false ∧ z v = false)
  have hterm :
      (∑ z ∈ S00,
        ((‖(QuantumInformation.pauliXRotOp β u (QuantumInformation.pauliXRotOp β v φ)).ofLp
              (QuantumInformation.bitFlip v z)‖ ^ 2 +
            ‖(QuantumInformation.pauliXRotOp β u (QuantumInformation.pauliXRotOp β v φ)).ofLp
              (QuantumInformation.bitFlip u z)‖ ^ 2) -
          (‖(QuantumInformation.pauliXRotOp (-β) u (QuantumInformation.pauliXRotOp (-β) v φ)).ofLp
              (QuantumInformation.bitFlip v z)‖ ^ 2 +
            ‖(QuantumInformation.pauliXRotOp (-β) u (QuantumInformation.pauliXRotOp (-β) v φ)).ofLp
              (QuantumInformation.bitFlip u z)‖ ^ 2))) =
      ((1 / (2 : ℝ) ^ (n - 2)) * Real.sin (4 * β) * Real.sin (c * γ)) *
        ∑ z ∈ S00, Real.cos (c * γ * ∑ q ∈ S_rest, QuantumInformation.bitSpin (z q)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_filter] at hz; rcases hz with ⟨_, hzu, hzv⟩
    have hu_not : u ∉ cutSet z := by simp [hzu]
    have hv_not : v ∉ cutSet z := by simp [hzv]
    have hcs_v : cutSet (QuantumInformation.bitFlip v z) = insert v (cutSet z) :=
      cutSet_bitFlip_of_false hzv
    have hcs_u : cutSet (QuantumInformation.bitFlip u z) = insert u (cutSet z) :=
      cutSet_bitFlip_of_false hzu
    have hcs_uv : cutSet (QuantumInformation.bitFlip u (QuantumInformation.bitFlip v z)) =
        insert u (insert v (cutSet z)) := by
      rw [cutSet_bitFlip_of_false (by rw [QuantumInformation.bitFlip_ne z huv.ne]; exact hzu),
        hcs_v]
    set k₀ : ℕ := (cutSet z).card
    have hk_v : (cutSet (QuantumInformation.bitFlip v z)).card = k₀ + 1 := by
      rw [hcs_v, Finset.card_insert_of_notMem hv_not]
    have hk_u : (cutSet (QuantumInformation.bitFlip u z)).card = k₀ + 1 := by
      rw [hcs_u, Finset.card_insert_of_notMem hu_not]
    have hk_uv : (cutSet (QuantumInformation.bitFlip u (QuantumInformation.bitFlip v z))).card =
        k₀ + 2 := by
      rw [hcs_uv, Finset.card_insert_of_notMem (by simp [huv.ne, hu_not]),
        Finset.card_insert_of_notMem hv_not]
    have hk2 : k₀ + 2 ≤ n := by
      rw [← hk_uv]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hf_00 : f z = c * (k₀ * (n - k₀) : ℕ) := cutWeight_top_const_eq_card c z
    have hf_01 : f (QuantumInformation.bitFlip v z) = c * ((k₀ + 1) * (n - (k₀ + 1)) : ℕ) := by
      simpa [hk_v] using cutWeight_top_const_eq_card c (QuantumInformation.bitFlip v z)
    have hf_10 : f (QuantumInformation.bitFlip u z) = c * ((k₀ + 1) * (n - (k₀ + 1)) : ℕ) := by
      simpa [hk_u] using cutWeight_top_const_eq_card c (QuantumInformation.bitFlip u z)
    have hf_11 : f (QuantumInformation.bitFlip u (QuantumInformation.bitFlip v z)) =
        c * ((k₀ + 2) * (n - (k₀ + 2)) : ℕ) := by
      simpa [hk_uv] using cutWeight_top_const_eq_card c
        (QuantumInformation.bitFlip u (QuantumInformation.bitFlip v z))
    let a := φ.ofLp z
    let b := φ.ofLp (QuantumInformation.bitFlip v z)
    let d := φ.ofLp (QuantumInformation.bitFlip u (QuantumInformation.bitFlip v z))
    have hφ_10_eq_01 : φ.ofLp (QuantumInformation.bitFlip u z) = b := by
      simp only [b, φ, QuantumInformation.diagPhaseUnitary_apply, plusState_apply, hf_10, hf_01]
    have hamp_eval : ∀ (θ : ℝ),
        (QuantumInformation.pauliXRotOp θ u (QuantumInformation.pauliXRotOp θ v φ)).ofLp
            (QuantumInformation.bitFlip v z) =
          Complex.cos ((2 * θ : ℝ) : ℂ) * b -
            (Complex.I / 2) * Complex.sin ((2 * θ : ℝ) : ℂ) * (a + d) ∧
        (QuantumInformation.pauliXRotOp θ u (QuantumInformation.pauliXRotOp θ v φ)).ofLp
            (QuantumInformation.bitFlip u z) =
          Complex.cos ((2 * θ : ℝ) : ℂ) * b -
            (Complex.I / 2) * Complex.sin ((2 * θ : ℝ) : ℂ) * (a + d) := by
      intro θ
      have h2cos : Complex.cos ((2 * θ : ℝ) : ℂ) = Complex.cos (θ : ℂ) * Complex.cos (θ : ℂ) -
          Complex.sin (θ : ℂ) * Complex.sin (θ : ℂ) := by
        push_cast; rw [show (2 : ℂ) * θ = θ + θ by ring, Complex.cos_add]
      have h2sin : Complex.sin ((2 * θ : ℝ) : ℂ) =
          2 * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ) := by
        push_cast; rw [show (2 : ℂ) * θ = θ + θ by ring, Complex.sin_add]; ring
      have hvuv : QuantumInformation.bitFlip v
          (QuantumInformation.bitFlip u (QuantumInformation.bitFlip v z)) =
          QuantumInformation.bitFlip u z := by
        rw [QuantumInformation.bitFlip_comm, QuantumInformation.bitFlip_bitFlip]
      constructor
      · simp only [a, b, d, QuantumInformation.pauliXRotOp_apply,
          QuantumInformation.bitFlip_bitFlip, hvuv, hφ_10_eq_01, h2cos, h2sin]
        ring_nf; simp [Complex.I_sq]; ring
      · simp only [a, d, QuantumInformation.pauliXRotOp_apply, QuantumInformation.bitFlip_bitFlip,
          QuantumInformation.bitFlip_comm u v z, hφ_10_eq_01, h2cos, h2sin]
        ring_nf; simp [Complex.I_sq]; ring
    obtain ⟨h01_p, h10_p⟩ := hamp_eval β
    obtain ⟨h01_m, h10_m⟩ := hamp_eval (-β)
    rw [h01_p, h10_p, h01_m, h10_m,
      show ∀ x y : ℝ, (x + x) - (y + y) = 2 * (x - y) by intros; ring,
      norm_sq_sub_neg_angle, map_add, mul_add, Complex.add_im]
    have hcast0 : ((n - k₀ : ℕ) : ℝ) = (n : ℝ) - k₀ := by rw [Nat.cast_sub (by omega)]
    have hcast1 : ((n - (k₀ + 1) : ℕ) : ℝ) = (n : ℝ) - (k₀ + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast2 : ((n - (k₀ + 2) : ℕ) : ℝ) = (n : ℝ) - (k₀ + 2) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hba := neg_im_phase_mul n γ (c * ((k₀ + 1) * (n - (k₀ + 1)) : ℕ)) (c * (k₀ * (n - k₀) : ℕ))
    have hbd := neg_im_phase_mul n γ (c * ((k₀ + 1) * (n - (k₀ + 1)) : ℕ))
      (c * ((k₀ + 2) * (n - (k₀ + 2)) : ℕ))
    have hba' : -(b * starRingEnd ℂ a).im =
        (1 / (2 : ℝ) ^ n) * Real.sin (c * γ * ((n : ℝ) - 2 * k₀ - 1)) := by
      have hdiff : γ * (c * ((k₀ + 1) * (n - (k₀ + 1)) : ℕ) - c * (k₀ * (n - k₀) : ℕ)) =
          c * γ * ((n : ℝ) - 2 * k₀ - 1) := by push_cast; rw [hcast1, hcast0]; ring
      simpa only [a, b, φ, QuantumInformation.diagPhaseUnitary_apply, plusState_apply, hf_01, hf_00,
        hdiff] using hba
    have hbd' : -(b * starRingEnd ℂ d).im =
        (1 / (2 : ℝ) ^ n) * Real.sin (c * γ * (2 * k₀ + 3 - (n : ℝ))) := by
      have hdiff : γ * (c * ((k₀ + 1) * (n - (k₀ + 1)) : ℕ) - c * ((k₀ + 2) * (n - (k₀ + 2)) : ℕ)) =
          c * γ * (2 * k₀ + 3 - (n : ℝ)) := by push_cast; rw [hcast1, hcast2]; ring
      simpa only [b, d, φ, QuantumInformation.diagPhaseUnitary_apply, plusState_apply, hf_01, hf_11,
        hdiff] using hbd
    have hspin : (∑ q ∈ S_rest, QuantumInformation.bitSpin (z q)) = (n : ℝ) - 2 - 2 * k₀ := by
      have hsub : cutSet z ⊆ S_rest := fun q hq ↦ by
        rw [mem_cutSet] at hq
        exact Finset.mem_erase.mpr ⟨fun hqv ↦ by simp [hqv, hzv] at hq,
          Finset.mem_erase.mpr ⟨fun hqu ↦ by simp [hqu, hzu] at hq, Finset.mem_univ q⟩⟩
      have hflt : S_rest.filter (fun q ↦ z q = true) = cutSet z := by
        ext q; simp only [Finset.mem_filter, mem_cutSet]
        exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨hsub ((mem_cutSet z q).mpr hq), hq⟩⟩
      have hsum_ite : (∑ q ∈ S_rest, if z q = true then (1 : ℝ) else 0) = (k₀ : ℝ) := by
        rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ∑ q ∈ S_rest, QuantumInformation.bitSpin (z q)
          = ∑ q ∈ S_rest, (1 - 2 * (if z q then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun q _ ↦ QuantumInformation.bitSpin_eq_one_sub_two_ite (z q)
        _ = (S_rest.card : ℝ) - 2 * ∑ q ∈ S_rest, (if z q = true then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ = (n : ℝ) - 2 - 2 * k₀ := by rw [hS_card, hsum_ite, Nat.cast_sub hn2]; push_cast; ring
    have hsin_sum :
        Real.sin (c * γ * ((n : ℝ) - 2 * k₀ - 1)) + Real.sin (c * γ * (2 * k₀ + 3 - (n : ℝ))) =
          2 * Real.sin (c * γ) * Real.cos (c * γ * ((n : ℝ) - 2 - 2 * k₀)) := by
      rw [Real.sin_add_sin]
      congr 1
      · congr 2; ring
      · congr 1; ring
    have hpow2 : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn2, pow_add]
      ring
    have hneg_im : 2 * (-Real.sin (4 * β) * ((b * starRingEnd ℂ a).im + (b * starRingEnd ℂ d).im)) =
        2 * Real.sin (4 * β) * (-(b * starRingEnd ℂ a).im + -(b * starRingEnd ℂ d).im) := by ring
    rw [hneg_im, hba', hbd', ← mul_add, hsin_sum, hspin, hpow2]; ring
  have hcos_sum :
      (∑ z ∈ S00, Real.cos (c * γ * ∑ q ∈ S_rest, QuantumInformation.bitSpin (z q))) =
        (2 * Real.cos (c * γ)) ^ (n - 2) := by
    have hF : S00 = Finset.univ.filter (fun z : Fin n → Bool ↦ ∀ q ∉ S_rest, z q = false) := by
      ext z
      simp only [S00, S_rest, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and]
      refine ⟨fun ⟨hzu, hzv⟩ q hq ↦ ?_, fun h ↦ ⟨h u (by simp), h v (by simp [huv.ne.symm])⟩⟩
      by_cases hqv : q = v
      · exact hqv ▸ hzv
      · by_cases hqu : q = u
        · exact hqu ▸ hzu
        · exact absurd ⟨hqv, hqu, trivial⟩ hq
    have hexp := congrArg Complex.re (sum_filter_prod_exp_bitSpin S_rest (c * γ))
    rw [← hF, Complex.re_sum, hS_card] at hexp
    have hre_lhs :
        (∑ z ∈ S00, (∏ q ∈ S_rest, Complex.exp (Complex.I * ((c * γ : ℝ) : ℂ) *
          (QuantumInformation.bitSpin (z q) : ℂ))).re) =
        ∑ z ∈ S00, Real.cos (c * γ * ∑ q ∈ S_rest, QuantumInformation.bitSpin (z q)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hprod :
          (∏ q ∈ S_rest, Complex.exp (Complex.I * ((c * γ : ℝ) : ℂ) *
            (QuantumInformation.bitSpin (z q) : ℂ))) =
          Complex.exp (((c * γ * ∑ q ∈ S_rest, QuantumInformation.bitSpin (z q) : ℝ) : ℂ) *
            Complex.I) := by
        rw [← Complex.exp_sum]; congr 1; rw [← Finset.mul_sum]; push_cast; ring
      rw [hprod, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hre_rhs :
        (((2 : ℂ) * Complex.cos ((c * γ : ℝ) : ℂ)) ^ (n - 2)).re =
          (2 * Real.cos (c * γ)) ^ (n - 2) := by
      rw [← Complex.ofReal_cos, show (2 : ℂ) * (Real.cos (c * γ) : ℂ) =
        ((2 * Real.cos (c * γ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rwa [hre_lhs, hre_rhs] at hexp
  rw [hterm, hcos_sum, mul_pow]
  have h2pow : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  field_simp [h2pow]

/-- Counterexample on the 8-node complete graph `K_8` of Section 4.2: with uniform edge weights
`w u v = 1 / 2` strictly in `(0, 1)`, single-layer QAOA energy is not `2π`-periodic in `γ`. -/
theorem qaoaEnergy_K8_half_weight_not_two_pi_periodic :
    QuantumInformation.qaoaEnergy
        (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
        (fun _ : Fin 1 ↦ Real.pi / 2 + 2 * Real.pi) (fun _ : Fin 1 ↦ Real.pi / 8)
        (plusState 8) ≠
      QuantumInformation.qaoaEnergy
        (cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ 1 / 2))
        (fun _ : Fin 1 ↦ Real.pi / 2) (fun _ : Fin 1 ↦ Real.pi / 8)
        (plusState 8) := by
  let f := cutWeight (⊤ : SimpleGraph (Fin 8)) (fun _ _ ↦ (1 / 2 : ℝ))
  let ψp := QuantumInformation.qaoaState f (fun _ : Fin 1 ↦ Real.pi / 2)
    (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 8)
  let ψm := QuantumInformation.qaoaState f (fun _ : Fin 1 ↦ Real.pi / 2)
    (fun _ : Fin 1 ↦ -(Real.pi / 8)) (plusState 8)
  have hE : ∀ ψ : QuantumInformation.QubitSpace 8,
      QuantumInformation.expectationValue (QuantumInformation.diagBasisOp f) ψ =
        (1 / 2 : ℝ) * ∑ u : Fin 8, ∑ v : Fin 8,
          if u < v then
            QuantumInformation.expectationValue (QuantumInformation.diagBasisOp (cutInd u v)) ψ
          else 0 := by
    intro ψ
    rw [QuantumInformation.expectationValue_diagBasisOp_eq_sum]
    simp_rw [f, cutWeight_top_const_eq_sum, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u < v
    · rw [QuantumInformation.expectationValue_diagBasisOp_eq_sum]
      simp [huv, QuantumInformation.bornProb_apply, cutInd]
    · simp [huv]
  have hdiff :
      QuantumInformation.qaoaEnergy f (fun _ : Fin 1 ↦ Real.pi / 2)
          (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 8) -
        QuantumInformation.qaoaEnergy f (fun _ : Fin 1 ↦ Real.pi / 2 + 2 * Real.pi)
          (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 8) =
        (1 / 2 : ℝ) * ∑ u : Fin 8, ∑ v : Fin 8,
          if u < v then
            Real.sin (4 * (Real.pi / 8)) * Real.sin ((1 / 2) * (Real.pi / 2)) *
              Real.cos ((1 / 2) * (Real.pi / 2)) ^ (8 - 2)
          else 0 := by
    rw [qaoaEnergy_K8_half_add_two_pi, QuantumInformation.qaoaEnergy_def,
      QuantumInformation.qaoaEnergy_def]
    change QuantumInformation.expectationValue (QuantumInformation.diagBasisOp f) ψp -
      QuantumInformation.expectationValue (QuantumInformation.diagBasisOp f) ψm = _
    rw [hE ψp, hE ψm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte]
      exact qaoaEnergy_top_const_singleEdge_sub_neg (1 / 2) (Real.pi / 2) (Real.pi / 8) huv
    · simp [huv]
  let term : ℝ := Real.sin (4 * (Real.pi / 8)) * Real.sin ((1 / 2) * (Real.pi / 2)) *
    Real.cos ((1 / 2) * (Real.pi / 2)) ^ (8 - 2)
  have hsin_b : 0 < Real.sin (4 * (Real.pi / 8)) := by
    rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact zero_lt_one
  have hsin_g : 0 < Real.sin ((1 / 2) * (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_g : 0 < Real.cos ((1 / 2) * (Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hterm_pos : 0 < term := by positivity
  have hle_v : term ≤ ∑ v : Fin 8, if (0 : Fin 8) < v then term else 0 := by
    have h := Finset.single_le_sum (f := fun v : Fin 8 ↦ if (0 : Fin 8) < v then term else 0)
      (fun v _ ↦ by split_ifs <;> linarith) (Finset.mem_univ (1 : Fin 8))
    simpa [show (0 : Fin 8) < 1 by decide] using h
  have hle_u : (∑ v : Fin 8, if (0 : Fin 8) < v then term else 0) ≤
      ∑ u : Fin 8, ∑ v : Fin 8, if u < v then term else 0 :=
    Finset.single_le_sum (f := fun u : Fin 8 ↦ ∑ v : Fin 8, if u < v then term else 0)
      (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by split_ifs <;> linarith)
      (Finset.mem_univ (0 : Fin 8))
  have hpos :
      0 < QuantumInformation.qaoaEnergy f (fun _ : Fin 1 ↦ Real.pi / 2)
          (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 8) -
        QuantumInformation.qaoaEnergy f (fun _ : Fin 1 ↦ Real.pi / 2 + 2 * Real.pi)
          (fun _ : Fin 1 ↦ Real.pi / 8) (plusState 8) := by
    rw [hdiff]; exact mul_pos (by norm_num) (lt_of_lt_of_le hterm_pos (hle_v.trans hle_u))
  exact (sub_pos.mp hpos).ne

end K2AndK8Counterexamples

end Papers.arxiv_2311_18090

end
