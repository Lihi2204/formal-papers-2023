module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_09253.Defs
public import Papers.arxiv_2306_09253.ConstrainedStep
public import Papers.arxiv_2306_09253.MinMaxSpectral
public import Papers.arxiv_2306_09253.MinMaxNetwork
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Examples and Counterexamples for MinMax Networks

Formalizes Examples 1.1 (`\label{ex:20}`, Fig. 1), 3.1 (`\label{fig:learningex}`, Fig. 2), 3.2
(`\label{ex:1dex}`, Fig. 3), 3.3 (`\label{ex:fff}`, Fig. 4), and 3.4 (`\label{fig:corner}`,
Fig. 5), together with the step-size remark counterexample (line 486), from Lohmiller, Gassert,
and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.unitPyramid`, `unitPyramidDepth2ReLU`, `unitPyramid_eq_depth2_relu`,
  `unitPyramidMinMaxCorrected`, `unitPyramid_eq_minmax_corrected`,
  `unitPyramid_printed_signs_ne_at_zero`, `unitPyramid_printed_signs_networkEval_eq_two`, and
  `unitPyramid_networkEval_eq`: Example 1.1 (`\label{ex:20}`, Fig. 1) 2D unit pyramid realizations
  and printed-sign counterexample.
- `Papers.arxiv_2306_09253.edgeLearning_convex_and_concave_side`: Example 3.1
  (`\label{fig:learningex}`, Fig. 2) convex-side active-constraint vs. concave-side
  unconstrained single-measurement edge learning.
- `Papers.arxiv_2306_09253.polygon1DTarget`, `polygon1DMinMax`, `polygon1DMinMax_eq_target`,
  `polygon1DMinMax_vertices`, and `polygon1D_networkEval_eq`: Example 3.2 (`\label{ex:1dex}`,
  Fig. 3) 1D piecewise-linear polygon realization with 5 basic neurons.
- `Papers.arxiv_2306_09253.example3_3_2D_architecture`: Example 3.3 (`\label{ex:fff}`,
  Fig. 4(d)–(f)) 2-neuron 2D MinMax decomposition (`K = ![3, 6]`, 27 parameters).
- `Papers.arxiv_2306_09253.linfty8D_eq_minmax` and `linfty8D_networkEval_eq`: Example 3.4
  (`\label{fig:corner}`, Fig. 5) 8D $\ell^\infty$ norm realization with 16 basic neurons.
- `Papers.arxiv_2306_09253.stepSize_without_sqrtM_counterexample`: counterexample to the
  per-measurement step-size remark (line 486) on `measurementGramMatrix`.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section UnitPyramidExample

/-- Unit pyramid on $\mathbb{R}^2$ (Example 1.1). -/
noncomputable def unitPyramid (x₁ x₂ : ℝ) : ℝ :=
  max 0 (min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)))

/-- Depth-2 ReLU representation of the unit pyramid (`\label{ex:20}`, lines 248–254). -/
noncomputable def unitPyramidDepth2ReLU (x₁ x₂ : ℝ) : ℝ :=
  let y₂₁ := max 0 (-x₁ - x₂)
  let y₂₂ := max 0 (x₁ - x₂)
  let y₂₃ := max 0 (x₁ + x₂)
  let y₂₄ := max 0 (-x₁ + x₂)
  max 0 (1 - (1 / 2 : ℝ) * (y₂₁ + y₂₂ + y₂₃ + y₂₄))

private lemma max_zero_neg_add_max_zero (a : ℝ) : max 0 (-a) + max 0 a = |a| := by
  simp only [max_def, abs]; split_ifs <;> linarith

private lemma half_abs_sum_diff (x₁ x₂ : ℝ) :
    (1 / 2 : ℝ) * (|x₁ + x₂| + |x₁ - x₂|) = max |x₁| |x₂| := by
  simp only [max_def, abs]; split_ifs <;> linarith

private lemma one_sub_max_abs_eq_min (x₁ x₂ : ℝ) :
    1 - max |x₁| |x₂| = min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)) := by
  simp only [max_def, min_def, abs]; split_ifs <;> linarith

/-- Exact equivalence between `unitPyramidDepth2ReLU` and `unitPyramid`. -/
theorem unitPyramid_eq_depth2_relu (x₁ x₂ : ℝ) :
    unitPyramidDepth2ReLU x₁ x₂ = unitPyramid x₁ x₂ := by
  simp only [unitPyramidDepth2ReLU, unitPyramid]
  congr 1
  have hsum :
      max 0 (-x₁ - x₂) + max 0 (x₁ - x₂) + max 0 (x₁ + x₂) + max 0 (-x₁ + x₂) =
        |x₁ + x₂| + |x₁ - x₂| := by
    rw [show -x₁ - x₂ = -(x₁ + x₂) by ring, show -x₁ + x₂ = -(x₁ - x₂) by ring]
    linarith [max_zero_neg_add_max_zero (x₁ + x₂), max_zero_neg_add_max_zero (x₁ - x₂)]
  rw [hsum, half_abs_sum_diff, one_sub_max_abs_eq_min]

/-- Sign-corrected 2-neuron MinMax representation of the unit pyramid matching Figure 1(c)–(d). -/
noncomputable def unitPyramidMinMaxCorrected (x₁ x₂ : ℝ) : ℝ :=
  max 0 (max (max (x₁ - 1) (x₂ - 1)) (max (-x₁ - 1) (-x₂ - 1))) +
    min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1))

private lemma max_four_sub_one_eq (x₁ x₂ : ℝ) :
    max (max (x₁ - 1) (x₂ - 1)) (max (-x₁ - 1) (-x₂ - 1)) = max |x₁| |x₂| - 1 := by
  simp only [max_def, abs]; split_ifs <;> linarith

/-- Exact equivalence between `unitPyramidMinMaxCorrected` and `unitPyramid`. -/
theorem unitPyramid_eq_minmax_corrected (x₁ x₂ : ℝ) :
    unitPyramidMinMaxCorrected x₁ x₂ = unitPyramid x₁ x₂ := by
  simp only [unitPyramidMinMaxCorrected, unitPyramid]
  rw [max_four_sub_one_eq, ← one_sub_max_abs_eq_min]
  simp only [max_def]; split_ifs <;> linarith

/-- Counterexample to the printed signs in Example 1.1 (lines 268–271) at `(0, 0)`. -/
theorem unitPyramid_printed_signs_ne_at_zero :
    let y₁maxPrinted := max (0 : ℝ) (max (max (0 + 1) (0 + 1)) (max (-0 + 1) (-0 + 1)))
    let y₂minPrinted := min (min ((0 : ℝ) + 1) (0 + 1)) (min (-0 + 1) (-0 + 1))
    y₁maxPrinted + y₂minPrinted = 2 ∧ unitPyramid 0 0 = 1 := by
  simp [unitPyramid]; norm_num

/-- Exact `networkEval` instantiation using the printed signs from `MinMaxNetworks.tex`
(lines 268–271) evaluates identically to `2` for all `(x₁, x₂)` and differs from
`unitPyramid 0 0 = 1`. -/
theorem unitPyramid_printed_signs_networkEval_eq_two :
    let K : Fin 2 → ℕ := ![5, 4]
    let kind : Fin 2 → NeuronKind := ![.maxNeuron, .minNeuron]
    let W : (j : Fin 2) → Fin (K j) → EuclideanSpace ℝ (Fin 3) := fun j ↦
      match j with
      | 0 => ![0, WithLp.toLp 2 ![(1 : ℝ), 1, 0], WithLp.toLp 2 ![(1 : ℝ), 0, 1],
               WithLp.toLp 2 ![(1 : ℝ), -1, 0], WithLp.toLp 2 ![(1 : ℝ), 0, -1]]
      | 1 => ![WithLp.toLp 2 ![(1 : ℝ), 1, 0], WithLp.toLp 2 ![(1 : ℝ), 0, 1],
               WithLp.toLp 2 ![(1 : ℝ), -1, 0], WithLp.toLp 2 ![(1 : ℝ), 0, -1]]
    (by
      have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
      exact (∀ x₁ x₂ : ℝ,
        networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), x₁, x₂]) = 2) ∧
        unitPyramid 0 0 = 1 ∧
        networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ≠ unitPyramid 0 0) := by
  intro K kind W
  have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
  have heval : ∀ x₁ x₂ : ℝ,
      networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), x₁, x₂]) = 2 := by
    intro x₁ x₂
    rw [networkEval_apply, Fin.sum_univ_two]
    dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [neuronEval_maxNeuron, neuronEval_minNeuron]
    have hmax : (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (K 0) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) =
        1 + max |x₁| |x₂| := by
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) ?_
      · intro k _; clear ‹_›; dsimp only [K] at k ⊢; fin_cases k
        · simp [W]; linarith [abs_nonneg x₁, le_max_left |x₁| |x₂|]
        · refine (add_le_add_right ((le_abs_self x₁).trans (le_max_left _ _)) 1).trans_eq' ?_
          simp [W, PiLp.inner_apply, Fin.sum_univ_three]
        · refine (add_le_add_right ((le_abs_self x₂).trans (le_max_right _ _)) 1).trans_eq' ?_
          simp [W, PiLp.inner_apply, Fin.sum_univ_three]
        · refine (add_le_add_right ((neg_le_abs x₁).trans (le_max_left _ _)) 1).trans_eq' ?_
          simp [W, PiLp.inner_apply, Fin.sum_univ_three]
        · refine (add_le_add_right ((neg_le_abs x₂).trans (le_max_right _ _)) 1).trans_eq' ?_
          simp [W, PiLp.inner_apply, Fin.sum_univ_three]
      · have hle_max : 1 + max |x₁| |x₂| ≤
            max (max (x₁ + 1) (x₂ + 1)) (max (-x₁ + 1) (-x₂ + 1)) := by
          simp only [max_def, abs]; split_ifs <;> linarith
        refine hle_max.trans (max_le (max_le ?_ ?_) (max_le ?_ ?_))
        · exact (Finset.le_sup' (fun k : Fin (K 0) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) (Finset.mem_univ 1)).trans_eq'
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · exact (Finset.le_sup' (fun k : Fin (K 0) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) (Finset.mem_univ 2)).trans_eq'
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · exact (Finset.le_sup' (fun k : Fin (K 0) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) (Finset.mem_univ 3)).trans_eq'
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · exact (Finset.le_sup' (fun k : Fin (K 0) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) (Finset.mem_univ 4)).trans_eq'
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
    have hmin : (Finset.univ.inf' Finset.univ_nonempty
        fun k : Fin (K 1) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) =
        1 - max |x₁| |x₂| := by
      rw [one_sub_max_abs_eq_min]
      refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_)
      · simp only [le_min_iff]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact (Finset.inf'_le (fun k : Fin (K 1) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) (Finset.mem_univ 0)).trans_eq
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · exact (Finset.inf'_le (fun k : Fin (K 1) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) (Finset.mem_univ 1)).trans_eq
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · exact (Finset.inf'_le (fun k : Fin (K 1) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) (Finset.mem_univ 2)).trans_eq
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · exact (Finset.inf'_le (fun k : Fin (K 1) ↦
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) (Finset.mem_univ 3)).trans_eq
              (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
      · fin_cases k
        · change _ ≤ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 0⟫
          have hle : min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)) ≤ x₁ + 1 :=
            (min_le_left _ _).trans (min_le_left _ _)
          exact hle.trans_eq (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · change _ ≤ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 1⟫
          have hle : min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)) ≤ x₂ + 1 :=
            (min_le_left _ _).trans (min_le_right _ _)
          exact hle.trans_eq (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · change _ ≤ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 2⟫
          have hle : min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)) ≤ -x₁ + 1 :=
            (min_le_right _ _).trans (min_le_left _ _)
          exact hle.trans_eq (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
        · change _ ≤ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 3⟫
          have hle : min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)) ≤ -x₂ + 1 :=
            (min_le_right _ _).trans (min_le_right _ _)
          exact hle.trans_eq (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
    rw [hmax, hmin]; ring
  have hpyr0 : unitPyramid 0 0 = 1 := by simp [unitPyramid]
  refine ⟨heval, hpyr0, ?_⟩
  rw [heval 0 0, hpyr0]
  norm_num

/-- Exact `networkEval` realization of `unitPyramid` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem unitPyramid_networkEval_eq (x₁ x₂ : ℝ) :
    let K : Fin 2 → ℕ := ![5, 4]
    let kind : Fin 2 → NeuronKind := ![.maxNeuron, .minNeuron]
    let W : (j : Fin 2) → Fin (K j) → EuclideanSpace ℝ (Fin 3) := fun j ↦
      match j with
      | 0 => ![WithLp.toLp 2 ![(0 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1, 0],
               WithLp.toLp 2 ![(-1 : ℝ), 0, 1], WithLp.toLp 2 ![(-1 : ℝ), -1, 0],
               WithLp.toLp 2 ![(-1 : ℝ), 0, -1]]
      | 1 => ![WithLp.toLp 2 ![(1 : ℝ), 1, 0], WithLp.toLp 2 ![(1 : ℝ), 0, 1],
               WithLp.toLp 2 ![(1 : ℝ), -1, 0], WithLp.toLp 2 ![(1 : ℝ), 0, -1]]
    (by
      have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
      exact networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), x₁, x₂]) = unitPyramid x₁ x₂) := by
  intro K kind W
  have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
  change networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), x₁, x₂]) = unitPyramid x₁ x₂
  rw [← unitPyramid_eq_minmax_corrected, networkEval_apply, Fin.sum_univ_two]
  dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [neuronEval_maxNeuron, neuronEval_minNeuron]
  have hmax : (Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin (K 0) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) =
      max 0 (max (max (x₁ - 1) (x₂ - 1)) (max (-x₁ - 1) (-x₂ - 1))) := by
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) ?_
    · intro k _; clear ‹_›; dsimp only [K] at k ⊢
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · simp [W, PiLp.inner_apply, Fin.sum_univ_three]
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 (0 : Fin 4).succ⟫ = x₁ - 1 := by
            simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
          rw [h]; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
        · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
          · have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 (0 : Fin 3).succ.succ⟫ = x₂ - 1 := by
              simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
            rw [h]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
          · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
            · have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 (0 : Fin 2).succ.succ.succ⟫ =
                  -x₁ - 1 := by
                simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
              rw [h]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
            · obtain rfl : k = 0 := Subsingleton.elim k 0
              have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂],
                  W 0 (0 : Fin 1).succ.succ.succ.succ⟫ = -x₂ - 1 := by
                simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
              rw [h]; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    · have hmem : ∀ i : Fin 5,
          ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 i⟫ ≤
            Finset.univ.sup' Finset.univ_nonempty
              (fun k : Fin (K 0) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) :=
        fun i ↦ Finset.le_sup' (fun k : Fin (K 0) ↦
          ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 0 k⟫) (Finset.mem_univ i)
      simp only [max_le_iff]
      refine ⟨(hmem 0).trans_eq' (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]),
        ⟨⟨(hmem 1).trans_eq' (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring),
          (hmem (0 : Fin 3).succ.succ).trans_eq'
            (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)⟩,
         ⟨(hmem (0 : Fin 2).succ.succ.succ).trans_eq'
            (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring),
          (hmem (0 : Fin 1).succ.succ.succ.succ).trans_eq'
            (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)⟩⟩⟩
  have hmin : (Finset.univ.inf' Finset.univ_nonempty
      fun k : Fin (K 1) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) =
      min (min (x₁ + 1) (x₂ + 1)) (min (-x₁ + 1) (-x₂ + 1)) := by
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr ?_)
    · have hmem : ∀ i : Fin 4,
          Finset.univ.inf' Finset.univ_nonempty
            (fun k : Fin (K 1) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) ≤
            ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 i⟫ :=
        fun i ↦ Finset.inf'_le (fun k : Fin (K 1) ↦
          ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 k⟫) (Finset.mem_univ i)
      simp only [le_min_iff]
      refine ⟨⟨(hmem 0).trans_eq (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring),
          (hmem 1).trans_eq (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)⟩,
        ⟨(hmem (0 : Fin 2).succ.succ).trans_eq
            (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring),
          (hmem (0 : Fin 1).succ.succ.succ).trans_eq
            (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)⟩⟩
    · intro k _; clear ‹_›; dsimp only [K] at k ⊢
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · exact (min_le_of_left_le (min_le_left _ _)).trans_eq
          (by simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring)
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 (0 : Fin 3).succ⟫ = x₂ + 1 := by
            simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
          rw [h]; exact min_le_of_left_le (min_le_right _ _)
        · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
          · have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 (0 : Fin 2).succ.succ⟫ =
                -x₁ + 1 := by
              simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
            rw [h]; exact min_le_of_right_le (min_le_left _ _)
          · obtain rfl : k = 0 := Subsingleton.elim k 0
            have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x₁, x₂], W 1 (0 : Fin 1).succ.succ.succ⟫ =
                -x₂ + 1 := by
              simp [W, PiLp.inner_apply, Fin.sum_univ_three]; ring
            rw [h]; exact min_le_of_right_le (min_le_right _ _)
  rw [hmax, hmin]; rfl

end UnitPyramidExample

section EdgeLearningAndDimensionExamples

/-- Example 3.1 (`\label{fig:learningex}`, Figure 2): convex-side (`y = 1`, active constraint
`lam = -1/2 < 0`) vs. concave-side (`y = -1`, `A = ∅, lam = 0`) single-measurement edge learning
wired directly to `networkEval`, `unconstrainedGradStep`, `EdgeStayFeasible`,
`edgeConstraintNormal`, `IsConstrainedStep`, and `IsAdmissibleMultiplier`. -/
theorem edgeLearning_convex_and_concave_side :
    let K : Fin 1 → ℕ := ![2]
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let xMeas : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x0
    let xMeasSeq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xMeas
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let αSeq : ℕ → Fin 1 → ℝ := fun _ ↦ α
    let kStar : Fin 1 → (j : Fin 1) → Fin (K j) :=
      fun _ j ↦ ⟨0, by fin_cases j; dsimp [K]; omega⟩
    let W₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let yConvex : Fin 1 → ℝ := fun _ ↦ 1
    let yConvexSeq : ℕ → Fin 1 → ℝ := fun _ ↦ yConvex
    let WConConvex : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    let lamConvex : EdgeConstraintIdx K 1 kStar → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    let yConcave : Fin 1 → ℝ := fun _ ↦ -1
    let yConcaveSeq : ℕ → Fin 1 → ℝ := fun _ ↦ yConcave
    let fConvex : EuclideanSpace ℝ (ParamIdx K 1) → ℕ → EuclideanSpace ℝ (ParamIdx K 1) :=
      fun v t ↦ fixedPieceUnconstrainedStep K (xMeasSeq t) (yConvexSeq t) (αSeq t) kStar v
    let fConcave : EuclideanSpace ℝ (ParamIdx K 1) → ℕ → EuclideanSpace ℝ (ParamIdx K 1) :=
      fun v t ↦ fixedPieceUnconstrainedStep K (xMeasSeq t) (yConcaveSeq t) (αSeq t) kStar v
    let gEdge : ℕ → EdgeConstraintIdx K 1 kStar → EuclideanSpace ℝ (ParamIdx K 1) :=
      edgeConstraintNormal K kind xMeasSeq kStar
    let l₀ : EdgeConstraintIdx K 1 kStar := ⟨(0, ⟨0, ⟨1, by dsimp [K]; omega⟩⟩), by decide⟩
    (by
      have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j; dsimp [K]; infer_instance
      exact networkEval K kind W₀ x0 = 0 ∧
        ¬ EdgeStayFeasible (kind 0)
            ((unconstrainedGradStep K kind xMeas yConvex α kStar W₀) 0) x0 0 ∧
        lamConvex l₀ < 0 ∧
        IsConstrainedStep fConvex gEdge (fun _ _ ↦ 0) 0
          (paramPack W₀) (paramPack WConConvex) Finset.univ lamConvex ∧
        IsAdmissibleMultiplier fConvex gEdge (fun _ _ ↦ 0) 0
          (paramPack W₀) Finset.univ lamConvex ∧
        EdgeStayFeasible (kind 0)
          ((unconstrainedGradStep K kind xMeas yConcave α kStar W₀) 0) x0 0 ∧
        IsConstrainedStep fConcave gEdge (fun _ _ ↦ 0) 0
          (paramPack W₀) (paramPack (unconstrainedGradStep K kind xMeas yConcave α kStar W₀))
          ∅ (fun _ ↦ 0)) := by
  intro K kind x0 xMeas xMeasSeq α αSeq kStar W₀ yConvex yConvexSeq WConConvex lamConvex
    yConcave yConcaveSeq fConvex fConcave gEdge l₀
  have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j; dsimp [K]; infer_instance
  have hnet0 : networkEval K kind W₀ x0 = 0 := by
    rw [networkEval_apply, Fin.sum_univ_one]
    dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_fin_one]; rw [neuronEval_minNeuron]
    exact le_antisymm ((Finset.inf'_le (fun k : Fin (K 0) ↦ ⟪x0, W₀ 0 k⟫)
      (Finset.mem_univ 0)).trans_eq (by simp [W₀]))
      ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ by simp [W₀])
  have hact0 : ∀ m : Fin 1, ∀ j : Fin 1,
      IsActiveBasicIndex (kind j) (W₀ j) (xMeas m) (kStar m j) := by
    intro m j; fin_cases m; fin_cases j
    rw [isActiveBasicIndex_iff]
    change ⟪xMeas 0, W₀ 0 (kStar 0 0)⟫ = neuronEval .minNeuron (W₀ 0) (xMeas 0)
    rw [neuronEval_minNeuron]
    refine le_antisymm ?_ ?_
    · exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦ by simp [W₀]
    · exact (Finset.inf'_le (fun k : Fin (K 0) ↦ ⟪xMeas 0, W₀ 0 k⟫)
        (Finset.mem_univ (kStar 0 0))).trans_eq (by simp [W₀])
  have hidx_eq : ∀ l : EdgeConstraintIdx K 1 kStar, l = l₀ := by
    intro ⟨⟨m, j, k⟩, hk⟩; fin_cases m; fin_cases j; fin_cases k
    · exact absurd rfl hk
    · exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
  have huniv_sing : (Finset.univ : Finset (EdgeConstraintIdx K 1 kStar)) = {l₀} := by
    ext l; simp [hidx_eq l]
  have hstepConvex : IsConstrainedStep fConvex gEdge (fun _ _ ↦ 0) 0
      (paramPack W₀) (paramPack WConConvex) Finset.univ lamConvex := by
    rw [isConstrainedStep_iff]
    refine ⟨?_, ?_, ?_, fun _ _ ↦ by dsimp [lamConvex]; norm_num,
      fun l hl ↦ absurd (Finset.mem_univ l) hl⟩
    · rw [show fConvex (paramPack W₀) 0 =
        paramPack (unconstrainedGradStep K kind xMeas yConvex α kStar W₀) from
        (paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yConvex α kStar W₀
          hact0).symm, huniv_sing, Finset.sum_singleton]
      let diff := paramPack WConConvex -
        (paramPack (unconstrainedGradStep K kind xMeas yConvex α kStar W₀) +
          lamConvex l₀ • gEdge 1 l₀)
      suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx K 1), ⟪v, diff⟫ = 0 from
        sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
      intro v
      rw [inner_sub_right, inner_add_right, inner_smul_right, real_inner_comm (gEdge 1 l₀) v,
        inner_edgeConstraintNormal, inner_paramUnpack_eq_sum, inner_paramUnpack_eq_sum,
        Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      have hpair : (Finset.univ : Finset (Fin (K 0))) = {0, ⟨1, by dsimp [K]; omega⟩} := by
        ext k; fin_cases k <;> simp
      have hsum2 : ∀ f : Fin (K 0) → ℝ,
          (∑ k : Fin (K 0), f k) = f 0 + f ⟨1, by dsimp [K]; omega⟩ := fun f ↦ by
        rw [hpair, Finset.sum_pair (Fin.ne_of_val_ne (by simp))]
      rw [hsum2, hsum2]
      simp [WConConvex, unconstrainedGradStep_apply, xMeas, xMeasSeq,
        α, yConvex, W₀, lamConvex, l₀, x0, kStar, PiLp.inner_apply, Fin.sum_univ_two]; ring
    · rw [isFeasibleState_iff]; intro l; rw [hidx_eq l, add_zero,
      inner_edgeConstraintNormal_paramPack]
      simp [kind, WConConvex, xMeasSeq, xMeas, x0, kStar, l₀]
    · intro l _; rw [hidx_eq l, mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      simp [kind, WConConvex, xMeasSeq, xMeas, x0, kStar, l₀]
  have hkind0 : kind 0 = .minNeuron := rfl
  have hWstep0 : ∀ y : Fin 1 → ℝ,
      unconstrainedGradStep K kind xMeas y α kStar W₀ 0 0 = (y 0) • x0 := by
    intro y
    simp only [unconstrainedGradStep_apply, activationVec_apply, hnet0, xMeas, α, W₀, kStar,
      Fin.sum_univ_one]
    split_ifs with h
    · simp
    · exact absurd (Fin.ext rfl) h
  have hWstep1 : ∀ y : Fin 1 → ℝ,
      unconstrainedGradStep K kind xMeas y α kStar W₀ 0 ⟨1, by dsimp [K]; omega⟩ = 0 := by
    intro y
    simp only [unconstrainedGradStep_apply, activationVec_apply, hnet0, xMeas, α, W₀, kStar,
      Fin.sum_univ_one]
    rw [ite_eq_right (Fin.ne_of_val_ne (by simp))]
    simp
  refine ⟨hnet0, ?_, by dsimp [lamConvex]; norm_num, hstepConvex, ?_, ?_, ?_⟩
  · rw [hkind0, edgeStayFeasible_min_iff, not_forall]
    refine ⟨⟨1, by dsimp [K]; omega⟩, ?_⟩
    rw [hWstep0 yConvex, hWstep1 yConvex]
    simp [yConvex, x0]
  · rw [huniv_sing] at hstepConvex ⊢
    refine isConstrainedStep_implies_isAdmissibleMultiplier_of_single ?_ hstepConvex
    intro hg_zero
    let Wtest : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ k ↦ if k = 0 then x0 else 0
    have hin := congr_arg (fun u ↦ ⟪u, paramPack Wtest⟫) hg_zero
    rw [inner_zero_left, inner_edgeConstraintNormal_paramPack] at hin
    dsimp only [kind, l₀, kStar, xMeasSeq, xMeas, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one] at hin
    have hW0 : Wtest 0 ⟨0, by dsimp [K]; omega⟩ = x0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext rfl) h
    have hW1 : Wtest 0 ⟨1, by dsimp [K]; omega⟩ = 0 :=
      ite_eq_right (Fin.ne_of_val_ne (by simp))
    rw [hW0, hW1, inner_zero_right, sub_zero] at hin
    have hx0_ne : x0 ≠ 0 := by
      intro h0
      have h00 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
      simp [x0] at h00
    exact hx0_ne (inner_self_eq_zero.mp hin)
  · rw [hkind0, edgeStayFeasible_min_iff]; intro k
    have hk : k = 0 ∨ k = ⟨1, by dsimp [K]; omega⟩ := by
      have hkval : k.val = 0 ∨ k.val = 1 := by
        have hlt : k.val < 2 := k.isLt
        omega
      rcases hkval with hk0 | hk1
      · exact Or.inl (Fin.ext hk0)
      · exact Or.inr (Fin.ext hk1)
    rcases hk with rfl | rfl
    · rw [hWstep0 yConcave]; simp
    · rw [hWstep0 yConcave, hWstep1 yConcave]
      simp [yConcave, x0]
  · rw [isConstrainedStep_iff]
    refine ⟨?_, ?_, fun _ hl ↦ absurd hl (Finset.notMem_empty _),
      fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
    · simp only [Finset.sum_empty, add_zero]
      exact paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yConcave α kStar W₀ hact0
    · rw [isFeasibleState_iff]; intro l; rw [hidx_eq l, add_zero,
      inner_edgeConstraintNormal_paramPack]
      simp [unconstrainedGradStep_apply, kind, xMeasSeq, xMeas, α, yConcave,
        W₀, l₀, x0, kStar]

/-- 1D piecewise-linear target polygon from Example 3.2 (`\label{ex:1dex}`, Figure 3(a)). -/
noncomputable def polygon1DTarget (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then x else if x ≤ 2 then -x + 2 else x - 2

/-- 5-basic-neuron MinMax representation of the 1D polygon from Example 3.2 (Figure 3(e)–(g)). -/
noncomputable def polygon1DMinMax (x : ℝ) : ℝ :=
  min x (-x + 2) + max (-x) (max 0 (2 * x - 4))

/-- Exact pointwise equality `polygon1DMinMax x = polygon1DTarget x` for all `x : ℝ`. -/
theorem polygon1DMinMax_eq_target (x : ℝ) :
    polygon1DMinMax x = polygon1DTarget x := by
  simp only [polygon1DMinMax, polygon1DTarget, min_def, max_def]; split_ifs <;> linarith

/-- Vertex evaluations of `polygon1DMinMax` at `x ∈ {-1, 0, 1, 2, 3}` (Example 3.2). -/
theorem polygon1DMinMax_vertices :
    polygon1DMinMax (-1) = 0 ∧ polygon1DMinMax 0 = 0 ∧ polygon1DMinMax 1 = 1 ∧
    polygon1DMinMax 2 = 0 ∧ polygon1DMinMax 3 = 1 := by
  simp only [polygon1DMinMax_eq_target, polygon1DTarget]; norm_num

/-- Exact `networkEval` realization of `polygon1DMinMax` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem polygon1D_networkEval_eq (x : ℝ) :
    let K : Fin 2 → ℕ := ![2, 3]
    let kind : Fin 2 → NeuronKind := ![.minNeuron, .maxNeuron]
    let W : (j : Fin 2) → Fin (K j) → EuclideanSpace ℝ (Fin 2) := fun j ↦
      match j with
      | 0 => ![WithLp.toLp 2 ![(0 : ℝ), 1], WithLp.toLp 2 ![(2 : ℝ), -1]]
      | 1 => ![WithLp.toLp 2 ![(0 : ℝ), -1], WithLp.toLp 2 ![(0 : ℝ), 0],
               WithLp.toLp 2 ![(-4 : ℝ), 2]]
    (by
      have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
      exact networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), x]) = polygon1DMinMax x) := by
  intro K kind W
  have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
  change networkEval K kind W (WithLp.toLp 2 ![(1 : ℝ), x]) = polygon1DMinMax x
  rw [networkEval_apply, Fin.sum_univ_two, polygon1DMinMax]
  dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [neuronEval_minNeuron, neuronEval_maxNeuron]
  have hmin : (Finset.univ.inf' Finset.univ_nonempty
      fun k : Fin (K 0) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 0 k⟫) = min x (-x + 2) := by
    refine le_antisymm (le_min ?_ ?_) ((Finset.le_inf'_iff _ _).mpr ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (K 0)))).trans_eq
        (by simp [W, PiLp.inner_apply, Fin.sum_univ_two])
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin (K 0)))).trans_eq
        (by simp [W, PiLp.inner_apply, Fin.sum_univ_two]; ring)
    · intro k _; clear ‹_›; dsimp only [K] at k ⊢
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · simp [W, PiLp.inner_apply, Fin.sum_univ_two]
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 0 (0 : Fin 1).succ⟫ = -x + 2 := by
          simp [W, PiLp.inner_apply, Fin.sum_univ_two]; ring
        rw [h]; exact min_le_right _ _
  have hmax : (Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin (K 1) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 1 k⟫) = max (-x) (max 0 (2 * x - 4)) := by
    have hmem : ∀ i : Fin 3,
        ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 1 i⟫ ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin (K 1) ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 1 k⟫) :=
      fun i ↦ Finset.le_sup' (fun k : Fin (K 1) ↦
        ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 1 k⟫) (Finset.mem_univ i)
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_)
      (max_le ((hmem 0).trans_eq' (by simp [W, PiLp.inner_apply, Fin.sum_univ_two]))
        (max_le ((hmem 1).trans_eq' (by simp [W, PiLp.inner_apply, Fin.sum_univ_two]))
          ((hmem (0 : Fin 1).succ.succ).trans_eq'
            (by simp [W, PiLp.inner_apply, Fin.sum_univ_two]; ring))))
    intro k _; clear ‹_›; dsimp only [K] at k ⊢
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · simp [W, PiLp.inner_apply, Fin.sum_univ_two]
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · simp [W, PiLp.inner_apply, Fin.sum_univ_two]
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        have h : ⟪WithLp.toLp 2 ![(1 : ℝ), x], W 1 (0 : Fin 1).succ.succ⟫ = 2 * x - 4 := by
          simp [W, PiLp.inner_apply, Fin.sum_univ_two]; ring
        rw [h]; exact le_max_of_le_right (le_max_right _ _)
  rw [hmin, hmax]

/-- Example 3.3 (`\label{ex:fff}`, Figure 4(d)–(f)): 2-neuron MinMax architecture on
`EuclideanSpace ℝ (Fin 3)` (`N = 2` with augmented input `(1, x₁, x₂)`) having `J = 2`,
`K = ![3, 6]` (3 basic neurons in the concave `max` neuron `j = 0` matching Fig. 4(e) and 6 basic
neurons in the convex `min` neuron `j = 1` matching Fig. 4(f), correcting the `y_{2 max}` text
typo at line 580). Shows that `networkEval_split_min_max` decomposes `networkEval K kind W x` into
`neuronEval .maxNeuron (W 0) x + neuronEval .minNeuron (W 1) x` and that
`Fintype.card (ParamIdx K 2) = 27`. -/
theorem example3_3_2D_architecture
    (W : (j : Fin 2) → Fin ((![3, 6] : Fin 2 → ℕ) j) → EuclideanSpace ℝ (Fin 3))
    (x₁ x₂ : ℝ) :
    let K : Fin 2 → ℕ := ![3, 6]
    let kind : Fin 2 → NeuronKind := ![.maxNeuron, .minNeuron]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j <;> dsimp [K] <;> infer_instance
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), x₁, x₂]
    networkEval K kind W x =
      neuronEval .maxNeuron (W 0) x + neuronEval .minNeuron (W 1) x ∧
      Fintype.card (ParamIdx K 2) = 27 := by
  intro K kind _inst x
  refine ⟨?_, ?_⟩
  · rw [networkEval_split_min_max K kind W x]
    have hmin : (Finset.univ.filter (fun j : Fin 2 ↦ kind j = .minNeuron)) = {1} := by
      ext j; fin_cases j <;> simp [kind]
    have hmax : (Finset.univ.filter (fun j : Fin 2 ↦ kind j = .maxNeuron)) = {0} := by
      ext j; fin_cases j <;> simp [kind]
    rw [hmin, hmax, Finset.sum_singleton, Finset.sum_singleton, add_comm]
  · rw [Fintype.card_sigma, Fin.sum_univ_two]
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num [K]

/-- Example 3.4 (Fig. 5): 8D $\ell^\infty$ norm as a 16-piece `max` neuron. -/
theorem linfty8D_eq_minmax (x : Fin 8 → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 8 ↦ |x n|) =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 16 ↦
        if h : k.val < 8 then x ⟨k.val, h⟩ else -x ⟨k.val - 8, by omega⟩ := by
  let g : Fin 16 → ℝ := fun k ↦
    if h : k.val < 8 then x ⟨k.val, h⟩ else -x ⟨k.val - 8, by omega⟩
  change (Finset.univ.sup' Finset.univ_nonempty fun n : Fin 8 ↦ |x n|) =
    Finset.univ.sup' Finset.univ_nonempty g
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun n _ ↦ ?_)
    ((Finset.sup'_le_iff _ _).mpr fun k _ ↦ ?_)
  · rcases le_total 0 (x n) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact (Finset.le_sup' g (Finset.mem_univ (⟨n.val, by omega⟩ : Fin 16))).trans_eq'
        (by simp [g, n.isLt])
    · rw [abs_of_nonpos hneg]
      have hnotlt : ¬ (n.val + 8 < 8) := by omega
      exact (Finset.le_sup' g (Finset.mem_univ (⟨n.val + 8, by omega⟩ : Fin 16))).trans_eq'
        (by simp [g, hnotlt])
  · dsimp only [g]; split_ifs with hk
    · exact (le_abs_self _).trans
        (Finset.le_sup' (fun n : Fin 8 ↦ |x n|) (Finset.mem_univ ⟨k.val, hk⟩))
    · exact (neg_le_abs _).trans
        (Finset.le_sup' (fun n : Fin 8 ↦ |x n|) (Finset.mem_univ ⟨k.val - 8, by omega⟩))

/-- Exact `networkEval` realization of the 8D $\ell^\infty$ norm on `EuclideanSpace ℝ (Fin 9)`. -/
theorem linfty8D_networkEval_eq (x : Fin 8 → ℝ) :
    let K : Fin 1 → ℕ := ![16]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ ⟨by fin_cases j; decide⟩
    let kind : Fin 1 → NeuronKind := ![.maxNeuron]
    let W : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 9) := fun j k ↦
      have hk16 : k.val < 16 := by fin_cases j; exact k.isLt
      if h : k.val < 8 then EuclideanSpace.single (⟨k.val, h⟩ : Fin 8).succ (1 : ℝ)
      else EuclideanSpace.single (⟨k.val - 8, by omega⟩ : Fin 8).succ (-1 : ℝ)
    networkEval K kind W (WithLp.toLp 2 (Fin.cases (1 : ℝ) x)) =
      Finset.univ.sup' Finset.univ_nonempty fun n : Fin 8 ↦ |x n| := by
  intro K _inst kind W
  rw [linfty8D_eq_minmax, networkEval_apply, Fin.sum_univ_one]
  dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_fin_one]; rw [neuronEval_maxNeuron]
  congr 1; ext k; dsimp only [W]; split_ifs <;> rw [EuclideanSpace.inner_single_right] <;> simp

/-- Counterexample to the step-size remark on line 486 on `measurementGramMatrix` with `N = 1`
and distinct augmented inputs `(1, 0)`, `(1, 3 / 4)`, and `(1, -3 / 4)`. -/
theorem stepSize_without_sqrtM_counterexample :
    let K : Fin 1 → ℕ := ![1]
    let xMeas : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 3 / 4],
        WithLp.toLp 2 ![(1 : ℝ), -3 / 4]]
    let α : Fin 3 → ℝ := ![1, 4 / 5, 4 / 5]
    let kStar : Fin 3 → (j : Fin 1) → Fin (K j) :=
      fun _ j ↦ ⟨0, by fin_cases j; dsimp [K]; omega⟩
    let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (Matrix.toEuclideanLin
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap
    (∀ m : Fin 3, 0 < α m ∧ α m ≤ 1 / (((1 : ℕ) : ℝ) * ‖xMeas m‖)) ∧
    1 < ‖T‖ ∧ (32 / 25 : ℝ) ≤ ‖T‖ := by
  intro K xMeas α kStar T
  have hxnorm0 : ‖xMeas 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
    simp [xMeas, Fin.sum_univ_two]
  have hxnorm1 : ‖xMeas 1‖ = 5 / 4 := by
    rw [EuclideanSpace.norm_eq,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
    simp [xMeas, Fin.sum_univ_two]; norm_num
  have hxnorm2 : ‖xMeas 2‖ = 5 / 4 := by
    rw [EuclideanSpace.norm_eq,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
    simp [xMeas, Fin.sum_univ_two]; norm_num
  refine ⟨fun m ↦ by
      fin_cases m
      · change 0 < α 0 ∧ α 0 ≤ 1 / (((1 : ℕ) : ℝ) * ‖xMeas 0‖)
        rw [hxnorm0]; norm_num [α]
      · change 0 < α 1 ∧ α 1 ≤ 1 / (((1 : ℕ) : ℝ) * ‖xMeas 1‖)
        rw [hxnorm1]; norm_num [α]
      · change 0 < α 2 ∧ α 2 ≤ 1 / (((1 : ℕ) : ℝ) * ‖xMeas 2‖)
        rw [hxnorm2]; norm_num [α],
    ?_⟩
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(5 : ℝ), 4, 4]
  have hv_pos : 0 < ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hgram_entry : ∀ n m : Fin 3,
      measurementGramMatrix xMeas α kStar n m = α n * ⟪xMeas n, xMeas m⟫ * α m := by
    intro n m
    rw [measurementGramMatrix_apply, Fin.sum_univ_one]
    have hk_eq : kStar n 0 = kStar 0 0 := Fin.ext (by simp [kStar])
    have hk_eq' : kStar m 0 = kStar 0 0 := Fin.ext (by simp [kStar])
    rw [hk_eq, hk_eq', Finset.sum_eq_single_of_mem (kStar 0 0) (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [activationVec_of_ne hk]), activationVec_self, activationVec_self]
  have hTv : T v = (-32 / 25 : ℝ) • v := by
    ext n
    change (((1 : Matrix (Fin 3) (Fin 3) ℝ) -
      measurementGramMatrix xMeas α kStar).mulVec v.ofLp) n = (-32 / 25 : ℝ) * v.ofLp n
    fin_cases n <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hgram_entry,
      PiLp.inner_apply, Fin.sum_univ_two, xMeas, α, v] <;> norm_num
  have hle := ContinuousLinearMap.le_opNorm T v
  rw [hTv, norm_smul, Real.norm_eq_abs] at hle
  norm_num at hle
  have hbound : (32 / 25 : ℝ) ≤ ‖T‖ := (mul_le_mul_iff_of_pos_right hv_pos).mp hle
  exact ⟨lt_of_lt_of_le (by norm_num) hbound, hbound⟩

end EdgeLearningAndDimensionExamples

end Papers.arxiv_2306_09253
