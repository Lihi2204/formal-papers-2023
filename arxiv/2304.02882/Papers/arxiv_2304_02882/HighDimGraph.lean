module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882v1 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.EuclideanGraph

import PaperLib.Probability.StochasticProcess.FractionalGraph

/-!
# High-Dimensional Graphs: Besicovitch–Ursell–Kahane Realizations and Localized Slices

This module formalizes the Hölder norm on `[0, 1]`, the uniform `EuclideanSpace ℝ (Fin d)` graph
embedding for `1 ≤ d`, the deterministic high-dimensional Hölder graph realization of prescribed
Hausdorff dimension `s ∈ [1, d)`, the small-diameter compact slice preserving Hausdorff dimension,
and concrete `[Nontrivial]` positive and negative witnesses.

## Main declarations

* **Hölder norm on `[0, 1]`**:
  * `holderNormIcc`, `holderNormIcc_def`,
    `holderNormIcc_zero`, `holderNormIcc_lt_top_iff`,
    `norm_le_toReal_holderNormIcc`,
    `norm_sub_le_toReal_holderNormIcc_mul`.
* **Ambient `EuclideanSpace ℝ (Fin d)` graph embedding (`1 ≤ d`)**:
  * `euclideanSplitEquiv`, `euclideanSplitEquiv_def`,
    `euclideanSplitEquiv_apply`, `euclideanSplitEquiv_symm_apply`.
  * `euclideanGraphFinPt`, `euclideanGraphFinPt_def`,
    `euclideanGraphFinPt_zero`, `euclideanGraphFinPt_succ`.
  * `euclideanTailProj`, `euclideanTailProj_def`,
    `euclideanTailProj_apply`,
    `euclideanTailProj_euclideanGraphFinPt`,
    `norm_sq_eq_sq_add_norm_sq_euclideanTailProj`.
  * `euclideanGraphFinSet`, `euclideanGraphFinSet_def`,
    `mem_euclideanGraphFinSet_iff`,
    `euclideanGraphFinSet_eq_image`,
    `isCompact_euclideanGraphFinSet_Icc`,
    `measurableSet_euclideanGraphFinSet_Icc`,
    `dimH_euclideanGraphFinSet`.
* **High-dimensional graph realization and small-diameter slice**:
  * `exists_holder_graph_dimH_eq`,
    `exists_isCompact_inter_diam_le_dimH_eq`,
    `exists_isCompact_subset_cle_image_euclideanGraphFinSet`,
    `exists_holder_graph_cle_slice`.
* **Concrete `[Nontrivial]` witnesses**:
  * `dimH_euclideanGraphFinSet_zero_Icc`,
    `exists_holderNormIcc_eq_top`,
    `exists_holder_graph_not_lipschitzOnWith`.

## Source correspondence

All anchors refer to `main.tex`:

* Hölder norm `‖·‖_{C^{0, α}}` on `[0, 1]` (Section 3, lines 560–561):
  `holderNormIcc`, `holderNormIcc_lt_top_iff`,
  `norm_sub_le_toReal_holderNormIcc_mul`.
* High-dimensional Hölder graph realization (Proposition 3.1, Section 3, lines
  553–593):
  `exists_holder_graph_dimH_eq`.
* Small-diameter cube slice preserving Hausdorff dimension (Section 4.1, lines 638–641,
  and lines 640–655):
  `exists_isCompact_inter_diam_le_dimH_eq`,
  `exists_isCompact_subset_cle_image_euclideanGraphFinSet`,
  `exists_holder_graph_cle_slice`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2304_02882

/-! ### 1. Hölder Norm on `[0, 1]` -/

section HolderNormIcc

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The `C^{0, α}` Hölder norm on `[0, 1]` valued in `ℝ≥0∞`, defined as the sum of the uniform
enorm supremum and the supremum of `α`-Hölder difference quotients over distinct pairs in `[0, 1]`.
Valued in `ℝ≥0∞` so unbounded maps evaluate to `⊤` rather than real `sSup` default `0`. -/
@[expose] noncomputable def holderNormIcc (α : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  (⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ₑ) +
    ⨆ (t ∈ Set.Icc (0 : ℝ) 1) (t' ∈ Set.Icc (0 : ℝ) 1) (_ : t ≠ t'),
      ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α)

/-- Definitional unfolding of `holderNormIcc`. -/
theorem holderNormIcc_def (α : ℝ) (f : ℝ → E) :
    holderNormIcc α f =
      (⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ₑ) +
        ⨆ (t ∈ Set.Icc (0 : ℝ) 1) (t' ∈ Set.Icc (0 : ℝ) 1) (_ : t ≠ t'),
          ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α) := rfl

@[simp, grind =]
theorem holderNormIcc_zero (α : ℝ) :
    holderNormIcc α (0 : ℝ → E) = 0 := by
  simp [holderNormIcc_def]

/-- Finiteness of `holderNormIcc α f` for `0 < α` is equivalent to `HolderOnWith C ⟨α, hα.le⟩ f`
on `[0, 1]` for some `C : ℝ≥0`. -/
theorem holderNormIcc_lt_top_iff {α : ℝ} (hα : 0 < α) {f : ℝ → E} :
    holderNormIcc α f < ⊤ ↔ ∃ C : ℝ≥0, HolderOnWith C ⟨α, hα.le⟩ f (Set.Icc 0 1) := by
  constructor
  · intro hf
    set S₂ : ℝ≥0∞ :=
      ⨆ (t ∈ Set.Icc (0 : ℝ) 1) (t' ∈ Set.Icc (0 : ℝ) 1) (_ : t ≠ t'),
        ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α)
    have hS₂_lt : S₂ < ⊤ := le_add_self.trans_lt (holderNormIcc_def α f ▸ hf)
    refine ⟨S₂.toNNReal, fun t ht t' ht' ↦ ?_⟩
    rcases eq_or_ne t t' with rfl | hne
    · simp
    · have hdiv : ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α) ≤ (S₂.toNNReal : ℝ≥0∞) := by
        rw [ENNReal.coe_toNNReal hS₂_lt.ne]
        exact le_iSup₂_of_le t ht (le_iSup₂_of_le t' ht'
          (le_iSup (fun (_ : t ≠ t') ↦ ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α)) hne))
      have hpow_pos : 0 < |t - t'| ^ α :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α
      have hden_ne_zero : ENNReal.ofReal (|t - t'| ^ α) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hpow_pos).ne'
      have hle := (ENNReal.div_le_iff hden_ne_zero ENNReal.ofReal_ne_top).mp hdiv
      change edist (f t) (f t') ≤ (S₂.toNNReal : ℝ≥0∞) * edist t t' ^ α
      rwa [eDist_eq_eNorm_sub, edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (t - t')) hα.le]
  · rintro ⟨C, hC⟩
    rw [holderNormIcc_def]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hle_sup : (⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ₑ) ≤ (C : ℝ≥0∞) + ‖f 0‖ₑ := by
        refine iSup₂_le fun t ht ↦ ?_
        have htri : ‖f t‖ₑ ≤ edist (f t) (f 0) + ‖f 0‖ₑ := by
          simpa only [edist_zero_right] using edist_triangle (f t) (f 0) 0
        have hed : edist (f t) (f 0) ≤ (C : ℝ≥0∞) := by
          have hed_t0 : edist t 0 ≤ 1 := by
            rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal ht.2
          calc edist (f t) (f 0)
              ≤ (C : ℝ≥0∞) * edist t 0 ^ α := hC t ht 0 h0_mem
            _ ≤ (C : ℝ≥0∞) * (1 : ℝ≥0∞) ^ α :=
                mul_le_mul_right (ENNReal.rpow_le_rpow hed_t0 hα.le) _
            _ = (C : ℝ≥0∞) := by simp
        exact htri.trans (add_le_add_left hed _)
      exact hle_sup.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, eNorm_lt_top⟩)
    · have hle_sup :
          (⨆ (t ∈ Set.Icc (0 : ℝ) 1) (t' ∈ Set.Icc (0 : ℝ) 1) (_ : t ≠ t'),
            ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α)) ≤ (C : ℝ≥0∞) := by
        refine iSup₂_le fun t ht ↦ iSup₂_le fun t' ht' ↦ iSup_le fun hne ↦ ?_
        have hpow_pos : 0 < |t - t'| ^ α :=
          Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α
        refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpow_pos).ne'
          ENNReal.ofReal_ne_top).mpr ?_
        have hed : edist (f t) (f t') ≤ (C : ℝ≥0∞) * edist t t' ^ α := hC t ht t' ht'
        rwa [eDist_eq_eNorm_sub, edist_dist, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (t - t')) hα.le] at hed
      exact hle_sup.trans_lt ENNReal.coe_lt_top

/-- Pointwise norm bound on `[0, 1]` by `(holderNormIcc α f).toReal` when
`holderNormIcc α f < ⊤`. -/
theorem norm_le_toReal_holderNormIcc {α : ℝ} {f : ℝ → E}
    (hf : holderNormIcc α f < ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖f t‖ ≤ (holderNormIcc α f).toReal := by
  have hle : ‖f t‖ₑ ≤ holderNormIcc α f := by
    rw [holderNormIcc_def]
    calc ‖f t‖ₑ
        ≤ ⨆ u ∈ Set.Icc (0 : ℝ) 1, ‖f u‖ₑ := le_iSup₂_of_le t ht le_rfl
      _ ≤ _ := le_self_add
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hf.ne hle

/-- Pointwise `α`-Hölder difference bound on `[0, 1]` with constant
`(holderNormIcc α f).toReal`. -/
theorem norm_sub_le_toReal_holderNormIcc_mul {α : ℝ} {f : ℝ → E}
    (hf : holderNormIcc α f < ⊤)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) :
    ‖f t - f t'‖ ≤ (holderNormIcc α f).toReal * |t - t'| ^ α := by
  rcases eq_or_ne t t' with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  · have hpow_pos : 0 < |t - t'| ^ α :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α
    have hdiv : ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α) ≤ holderNormIcc α f := by
      rw [holderNormIcc_def]
      calc ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α)
          ≤ ⨆ (u ∈ Set.Icc (0 : ℝ) 1) (u' ∈ Set.Icc (0 : ℝ) 1) (_ : u ≠ u'),
              ‖f u - f u'‖ₑ / ENNReal.ofReal (|u - u'| ^ α) :=
            le_iSup₂_of_le t ht (le_iSup₂_of_le t' ht'
              (le_iSup (fun (_ : t ≠ t') ↦ ‖f t - f t'‖ₑ / ENNReal.ofReal (|t - t'| ^ α)) hne))
        _ ≤ _ := le_add_self
    have hmul : ‖f t - f t'‖ₑ ≤ holderNormIcc α f * ENNReal.ofReal (|t - t'| ^ α) :=
      (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpow_pos).ne' ENNReal.ofReal_ne_top).mp hdiv
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne ENNReal.ofReal_ne_top) hmul
    rwa [toReal_eNorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) α)] at htoReal

end HolderNormIcc

/-! ### 2. Ambient `EuclideanSpace ℝ (Fin d)` Graph Embedding (`1 ≤ d`) -/

section FinGraphEmbedding

/-- Linear isometric reindexing
`EuclideanSpace ℝ (Fin ((d - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` for `1 ≤ d`, placing graphs
of `ℝ → EuclideanSpace ℝ (Fin (d - 1))` directly in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def euclideanSplitEquiv {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin ((d - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))

/-- Definitional unfolding of `euclideanSplitEquiv`. -/
theorem euclideanSplitEquiv_def {d : ℕ} (hd : 1 ≤ d) :
    euclideanSplitEquiv hd = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega)) := rfl

@[simp, grind =]
theorem euclideanSplitEquiv_apply {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin ((d - 1) + 1))) (j : Fin d) :
    euclideanSplitEquiv hd v j = v ⟨j.1, by omega⟩ := rfl

@[simp, grind =]
theorem euclideanSplitEquiv_symm_apply {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin ((d - 1) + 1)) :
    (euclideanSplitEquiv hd).symm x k = x ⟨k.1, by omega⟩ := rfl

/-- Graph point `(t, f t)` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) for a map
`f : ℝ → EuclideanSpace ℝ (Fin (d - 1))`. -/
@[expose] noncomputable def euclideanGraphFinPt {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  euclideanSplitEquiv hd (euclideanGraphPt t (f t))

/-- Definitional unfolding of `euclideanGraphFinPt`. -/
theorem euclideanGraphFinPt_def {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    euclideanGraphFinPt hd f t = euclideanSplitEquiv hd (euclideanGraphPt t (f t)) := rfl

@[simp, grind =]
theorem euclideanGraphFinPt_zero {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    euclideanGraphFinPt hd f t ⟨0, hd⟩ = t := rfl

@[simp, grind =]
theorem euclideanGraphFinPt_succ {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) (i : Fin (d - 1)) :
    euclideanGraphFinPt hd f t ⟨i.1 + 1, by omega⟩ = f t i := rfl

/-- Tail coordinate projection `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1))`
dropping the `0`-th coordinate for `1 ≤ d`. -/
@[expose] noncomputable def euclideanTailProj {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d - 1) ↦ ℝ)).symm :
    (Fin (d - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1))).comp
    (ContinuousLinearMap.pi fun i : Fin (d - 1) ↦ EuclideanSpace.proj ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `euclideanTailProj`. -/
theorem euclideanTailProj_def {d : ℕ} (hd : 1 ≤ d) :
    euclideanTailProj hd =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d - 1) ↦ ℝ)).symm :
        (Fin (d - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1))).comp
        (ContinuousLinearMap.pi fun i : Fin (d - 1) ↦ EuclideanSpace.proj ⟨i.1 + 1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem euclideanTailProj_apply {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) :
    euclideanTailProj hd x i = x ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem euclideanTailProj_euclideanGraphFinPt {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    euclideanTailProj hd (euclideanGraphFinPt hd f t) = f t := by
  ext i
  simp

/-- Orthogonal norm-squared decomposition of `x : EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) into its
`0`-th coordinate and its tail projection `euclideanTailProj hd x`. -/
theorem norm_sq_eq_sq_add_norm_sq_euclideanTailProj {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = (x ⟨0, hd⟩) ^ 2 + ‖euclideanTailProj hd x‖ ^ 2 := by
  have hx :
      x = euclideanSplitEquiv hd (euclideanGraphPt (x ⟨0, hd⟩) (euclideanTailProj hd x)) := by
    ext j
    rw [euclideanSplitEquiv_apply]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have h0 : (⟨j.1, by omega⟩ : Fin ((d - 1) + 1)) = 0 := Fin.ext hj0
      rw [h0, euclideanGraphPt_zero]
      exact congrArg (fun k ↦ x k) (Fin.ext hj0)
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      have hi : (⟨j.1, by omega⟩ : Fin ((d - 1) + 1)) = i.succ :=
        Fin.ext (by dsimp [i]; omega)
      rw [hi, euclideanGraphPt_succ, euclideanTailProj_apply]
      exact congrArg (fun k ↦ x k) (Fin.ext (by dsimp [i]; omega))
  have h0 : euclideanGraphPt (0 : ℝ) (0 : EuclideanSpace ℝ (Fin (d - 1))) = 0 := by
    ext k
    refine Fin.cases rfl (fun _ ↦ rfl) k
  calc ‖x‖ ^ 2
      = dist (euclideanSplitEquiv hd (euclideanGraphPt (x ⟨0, hd⟩) (euclideanTailProj hd x)))
          (euclideanSplitEquiv hd (euclideanGraphPt 0 0)) ^ 2 := by
          rw [← hx, h0, map_zero, dist_zero_right]
    _ = dist (euclideanGraphPt (x ⟨0, hd⟩) (euclideanTailProj hd x))
          (euclideanGraphPt 0 0) ^ 2 := by
          rw [(euclideanSplitEquiv hd).isometry.dist_eq]
    _ = (x ⟨0, hd⟩) ^ 2 + ‖euclideanTailProj hd x‖ ^ 2 := by
          rw [dist_sq_euclideanGraphPt, sub_zero, dist_zero_right]

/-- The graph set `{(t, f t) : t ∈ s} ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) for a map
`f : ℝ → EuclideanSpace ℝ (Fin (d - 1))`. -/
@[expose] noncomputable def euclideanGraphFinSet {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (s : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun t ↦ euclideanGraphFinPt hd f t) '' s

/-- Definitional unfolding of `euclideanGraphFinSet`. -/
theorem euclideanGraphFinSet_def {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (s : Set ℝ) :
    euclideanGraphFinSet hd f s = (fun t ↦ euclideanGraphFinPt hd f t) '' s := rfl

@[simp, grind =]
theorem mem_euclideanGraphFinSet_iff {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} {s : Set ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ euclideanGraphFinSet hd f s ↔ ∃ t ∈ s, euclideanGraphFinPt hd f t = z := Iff.rfl

/-- `euclideanGraphFinSet hd f s` is the isometric image of `euclideanGraphSet f s` under
`euclideanSplitEquiv hd`. -/
theorem euclideanGraphFinSet_eq_image {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (s : Set ℝ) :
    euclideanGraphFinSet hd f s = euclideanSplitEquiv hd '' euclideanGraphSet f s := by
  ext z
  simp only [mem_euclideanGraphFinSet_iff, Set.mem_image, mem_euclideanGraphSet_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨euclideanGraphPt t (f t), ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

/-- Compactness of `euclideanGraphFinSet hd f (Set.Icc a b)` for continuous `f` on `[a, b]`. -/
theorem isCompact_euclideanGraphFinSet_Icc {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    IsCompact (euclideanGraphFinSet hd f (Set.Icc a b)) := by
  rw [euclideanGraphFinSet_def]
  refine isCompact_Icc.image_of_continuousOn ?_
  have hcont : ContinuousOn (fun t ↦ euclideanGraphPt t (f t)) (Set.Icc a b) :=
    continuous_euclideanGraphPt.comp_continuousOn (continuousOn_id.prodMk hf)
  exact (euclideanSplitEquiv hd).continuous.comp_continuousOn hcont

/-- Borel measurability of `euclideanGraphFinSet hd f (Set.Icc a b)` for continuous `f` on
`[a, b]`. -/
theorem measurableSet_euclideanGraphFinSet_Icc {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    MeasurableSet (euclideanGraphFinSet hd f (Set.Icc a b)) :=
  (isCompact_euclideanGraphFinSet_Icc hd hf).measurableSet

/-- Hausdorff dimension invariance between `euclideanGraphFinSet` and `euclideanGraphSet`. -/
theorem dimH_euclideanGraphFinSet {d : ℕ} (hd : 1 ≤ d)
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (s : Set ℝ) :
    dimH (euclideanGraphFinSet hd f s) = dimH (euclideanGraphSet f s) := by
  rw [euclideanGraphFinSet_eq_image]
  exact (euclideanSplitEquiv hd).toIsometryEquiv.dimH_image (euclideanGraphSet f s)

end FinGraphEmbedding

/-! ### 3. High-Dimensional Hölder Graph Realization -/

section HighDimGraphRealization

private lemma min_fbm_dim_eq_of_bounds {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) (hsd : s < d) :
    min (1 / min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1)))
      (((d - 1 : ℕ) : ℝ) + 1 - ((d - 1 : ℕ) : ℝ) *
        min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1))) = s := by
  set H : ℝ := min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1))
  have hs0 : 0 < s := by linarith
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hm_real : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hm1_real : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by linarith
  have hH0 : 0 < H := lt_min (one_div_pos.mpr hs0) (div_pos (sub_pos.mpr hsd) hd1)
  have hdiff : ((d : ℝ) - s) * s - ((d : ℝ) - 1) = (s - 1) * ((d : ℝ) - 1 - s) := by ring
  rcases le_or_gt s ((d : ℝ) - 1) with hle | hgt
  · have hprod : 0 ≤ (s - 1) * ((d : ℝ) - 1 - s) :=
      mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hle)
    have hdiv : 1 / s ≤ ((d : ℝ) - s) / ((d : ℝ) - 1) :=
      (div_le_div_iff₀ hs0 hd1).mpr (by linarith)
    have hH_eq : H = 1 / s := min_eq_left hdiv
    rw [hH_eq, one_div_one_div, hm1_real, hm_real]
    refine min_eq_left ?_
    have hdiv2 : ((d : ℝ) - 1) / s ≤ (d : ℝ) - s := (div_le_iff₀ hs0).mpr (by nlinarith)
    rw [mul_one_div]
    linarith
  · have hprod : (s - 1) * ((d : ℝ) - 1 - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (by linarith)
    have hdiv : ((d : ℝ) - s) / ((d : ℝ) - 1) ≤ 1 / s :=
      (div_le_div_iff₀ hd1 hs0).mpr (by linarith)
    have hH_eq : H = ((d : ℝ) - s) / ((d : ℝ) - 1) := min_eq_right hdiv
    have hright : ((d - 1 : ℕ) : ℝ) + 1 - ((d - 1 : ℕ) : ℝ) * H = s := by
      rw [hm1_real, hm_real, hH_eq]
      field_simp [hd1.ne']
      ring
    rw [hright]
    refine min_eq_right ?_
    rw [le_div_iff₀ hH0, hH_eq, mul_div_assoc', div_le_one hd1]
    linarith

/-- For every `d ≥ 2` and `s ∈ [1, d)`, there exists a continuous function
`F : ℝ → EuclideanSpace ℝ (Fin (d - 1))` having finite `C^{0, α}` Hölder norm on `[0, 1]` for all
`0 < α < min (1 / s) ((d - s) / (d - 1))` and graph Hausdorff dimension `s` over `[0, 1]`. -/
theorem exists_holder_graph_dimH_eq {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) (hsd : s < d) :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin (d - 1)),
      Continuous F ∧
      (∀ α : ℝ, 0 < α → α < min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1)) →
        holderNormIcc α F < ⊤) ∧
      dimH (euclideanGraphSet F (Set.Icc 0 1)) = ENNReal.ofReal s ∧
      dimH (euclideanGraphFinSet (by omega) F (Set.Icc 0 1)) = ENNReal.ofReal s := by
  set H : ℝ := min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1))
  have hs0 : 0 < s := by linarith
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH0 : 0 < H := lt_min (one_div_pos.mpr hs0) (div_pos (sub_pos.mpr hsd) (by linarith))
  have hH1 : H ≤ 1 := (min_le_left _ _).trans ((div_le_one hs0).mpr hs1)
  obtain ⟨P, _, X, hX, hX_cont⟩ :=
    ProbabilityTheory.exists_continuous_isFractionalBrownianMotionVec (d - 1) hH0 hH1
  obtain ⟨ω, hω_hold, hω_dim⟩ :=
    ((hX.ae_memHolderOn_Icc hH0).and
      (hX.dimH_euclideanGraphSet_ae hH0 hH1 (le_refl (0 : ℝ)) zero_lt_one)).exists
  let F : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun t ↦ X t.toNNReal ω
  refine ⟨F, (hX_cont ω).comp continuous_real_toNNReal, ?_, ?_, ?_⟩
  · intro α hα0 hαH
    obtain ⟨C, hC⟩ := hω_hold ⟨α, hα0.le⟩ hα0 hαH 1
    refine (holderNormIcc_lt_top_iff hα0).mpr ⟨C, fun t ht t' ht' ↦ ?_⟩
    have ht_nn : t.toNNReal ∈ Set.Icc (0 : ℝ≥0) 1 :=
      ⟨bot_le, Real.toNNReal_one ▸ Real.toNNReal_mono ht.2⟩
    have ht'_nn : t'.toNNReal ∈ Set.Icc (0 : ℝ≥0) 1 :=
      ⟨bot_le, Real.toNNReal_one ▸ Real.toNNReal_mono ht'.2⟩
    have hed_eq : edist t.toNNReal t'.toNNReal = edist t t' := by
      rw [edist_dist, edist_dist, NNReal.dist_eq, Real.dist_eq,
        Real.coe_toNNReal t ht.1, Real.coe_toNNReal t' ht'.1]
    simpa only [F, hed_eq] using hC t.toNNReal ht_nn t'.toNNReal ht'_nn
  · rw [hω_dim, min_fbm_dim_eq_of_bounds hd hs1 hsd]
  · rw [dimH_euclideanGraphFinSet, hω_dim, min_fbm_dim_eq_of_bounds hd hs1 hsd]

end HighDimGraphRealization

/-! ### 4. Small-Diameter Compact Slice Preserving Hausdorff Dimension -/

section CompactSlice

/-- For any bounded set `G : Set (EuclideanSpace ℝ (Fin d))` and `r > 0`, there exists a compact
(hence measurable) set `Q` of diameter at most `r` such that `dimH (G ∩ Q) = dimH G`. -/
theorem exists_isCompact_inter_diam_le_dimH_eq {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : Bornology.IsBounded G) {r : ℝ} (hr : 0 < r) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact Q ∧ MeasurableSet Q ∧ Metric.diam Q ≤ r ∧ dimH (G ∩ Q) = dimH G := by
  obtain ⟨R, hR⟩ := hG.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).elim_finite_subcover
    (fun c ↦ Metric.ball c (r / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr)⟩)
  have hG_cov : G ⊆ ⋃ c ∈ t, Metric.closedBall c (r / 2) := by
    intro x hx
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht (hR hx))
    exact Set.mem_iUnion₂.mpr ⟨c, hct, Metric.ball_subset_closedBall hxc⟩
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · have hG_empty : G = ∅ := by simpa using hG_cov
    refine ⟨Metric.closedBall 0 (r / 2), isCompact_closedBall 0 (r / 2), measurableSet_closedBall,
      (Metric.diam_closedBall (half_pos hr).le).trans_eq (by ring), by simp [hG_empty]⟩
  · have hG_eq : G = ⋃ c ∈ t, (G ∩ Metric.closedBall c (r / 2)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (hG_cov hx)
      exact ⟨c, hct, hx, hxc⟩
    have hdim_sup : dimH G = t.sup fun c ↦ dimH (G ∩ Metric.closedBall c (r / 2)) := by
      conv_lhs => rw [hG_eq]
      simp_rw [← Finset.mem_coe]
      rw [dimH_bUnion t.countable_toSet, Finset.sup_eq_iSup]
      simp_rw [Finset.mem_coe]
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup t ht_ne
      fun c ↦ dimH (G ∩ Metric.closedBall c (r / 2))
    refine ⟨Metric.closedBall c₀ (r / 2), isCompact_closedBall c₀ (r / 2), measurableSet_closedBall,
      (Metric.diam_closedBall (half_pos hr).le).trans_eq (by ring), (hdim_sup.trans hc₀).symm⟩

/-- Localized small-diameter compact slice of a continuous linear image of `euclideanGraphFinSet`
preserving Hausdorff dimension. -/
theorem exists_isCompact_subset_cle_image_euclideanGraphFinSet {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} (hf : ContinuousOn f (Set.Icc 0 1))
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ MeasurableSet K ∧
        K ⊆ L '' euclideanGraphFinSet hd f (Set.Icc 0 1) ∧
        Metric.diam K ≤ r ∧
        dimH K = dimH (euclideanGraphFinSet hd f (Set.Icc 0 1)) := by
  let G : Set (EuclideanSpace ℝ (Fin d)) := L '' euclideanGraphFinSet hd f (Set.Icc 0 1)
  have hG_comp : IsCompact G :=
    (isCompact_euclideanGraphFinSet_Icc hd hf).image L.continuous
  obtain ⟨Q, hQ_comp, _, hQ_diam, hQ_dim⟩ :=
    exists_isCompact_inter_diam_le_dimH_eq hG_comp.isBounded hr
  refine ⟨G ∩ Q, hG_comp.inter_right hQ_comp.isClosed,
    (hG_comp.inter_right hQ_comp.isClosed).measurableSet, Set.inter_subset_left,
    (Metric.diam_mono Set.inter_subset_right hQ_comp.isBounded).trans hQ_diam, ?_⟩
  rw [hQ_dim]
  exact L.dimH_image (euclideanGraphFinSet hd f (Set.Icc 0 1))

/-- Combined high-dimensional graph realization and small-diameter compact slice under any
continuous linear equivalence `L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem exists_holder_graph_cle_slice {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) (hsd : s < d)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin (d - 1)),
      Continuous F ∧
      (∀ α : ℝ, 0 < α → α < min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1)) →
        holderNormIcc α F < ⊤) ∧
      (∀ r : ℝ, 0 < r → ∃ K : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K ∧ MeasurableSet K ∧
          K ⊆ L '' euclideanGraphFinSet (by omega) F (Set.Icc 0 1) ∧
          Metric.diam K ≤ r ∧ dimH K = ENNReal.ofReal s) := by
  obtain ⟨F, hF_cont, hF_hold, _, hF_dim⟩ := exists_holder_graph_dimH_eq hd hs1 hsd
  refine ⟨F, hF_cont, hF_hold, fun r hr ↦ ?_⟩
  obtain ⟨K, hK_comp, hK_meas, hK_sub, hK_diam, hK_dim⟩ :=
    exists_isCompact_subset_cle_image_euclideanGraphFinSet (by omega) hF_cont.continuousOn L hr
  exact ⟨K, hK_comp, hK_meas, hK_sub, hK_diam, hK_dim.trans hF_dim⟩

end CompactSlice

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive Lipschitz baseline witness in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`): the zero map
has `holderNormIcc α 0 = 0 < ⊤` (`holderNormIcc_zero`) and graph Hausdorff dimension `1`. -/
theorem dimH_euclideanGraphFinSet_zero_Icc {d : ℕ} (hd : 1 ≤ d) :
    dimH (euclideanGraphFinSet hd (0 : ℝ → EuclideanSpace ℝ (Fin (d - 1)))
      (Set.Icc 0 1)) = 1 := by
  rw [dimH_euclideanGraphFinSet]
  exact dimH_euclideanGraphSet_Icc_of_lipschitzOnWith zero_lt_one
    (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin (d - 1)))).lipschitzOnWith

/-- Negative witness for `holderNormIcc`: for any `α > 0`, the jump map on
`ℝ → EuclideanSpace ℝ (Fin 1)` has infinite `C^{0, α}` norm on `[0, 1]`. -/
theorem exists_holderNormIcc_eq_top {α : ℝ} (hα : 0 < α) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 1), holderNormIcc α f = ⊤ := by
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
  refine ⟨f, top_unique (le_of_not_gt fun hlt ↦ ?_)⟩
  obtain ⟨C, hC⟩ := (holderNormIcc_lt_top_iff hα).mp hlt
  have hcont : ContinuousWithinAt f (Set.Icc 0 1) 0 :=
    (hC.continuousOn hα) 0 ⟨le_rfl, zero_le_one⟩
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Set.Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ⟨by positivity, ?_⟩⟩
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hlim := hcont.tendsto.comp htend
  have hf0 : f 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hf0] at hlim
  have hlim' : Tendsto (fun _ : ℕ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) atTop (𝓝 0) :=
    hlim.congr fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp [f, hpos.ne']
  have h01 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp hlim'
  have hval : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 := by simp [h01]
  simp at hval

/-- Negative Lipschitz witness (`d = 2`, `s = 3 / 2`): the function `F` from the high-dimensional
graph realization for `d = 2, s = 3 / 2` satisfies `holderNormIcc α F < ⊤` for all `0 < α < 1 / 2`
yet fails to be Lipschitz on `[0, 1]`. -/
theorem exists_holder_graph_not_lipschitzOnWith :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin 1),
      Continuous F ∧
      (∀ α : ℝ, 0 < α → α < 1 / 2 → holderNormIcc α F < ⊤) ∧
      dimH (euclideanGraphFinSet (by omega : 1 ≤ 2) F (Set.Icc 0 1)) = ENNReal.ofReal (3 / 2) ∧
      (∀ K : ℝ≥0, ¬ LipschitzOnWith K F (Set.Icc 0 1)) := by
  obtain ⟨F, hF_cont, hF_hold, hF_dim, hF_fin_dim⟩ :=
    exists_holder_graph_dimH_eq (d := 2) le_rfl (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2)
  have hmin : min (1 / (3 / 2 : ℝ)) (((2 : ℕ) - (3 / 2 : ℝ)) / ((2 : ℕ) - 1)) = 1 / 2 := by
    norm_num
  refine ⟨F, hF_cont, fun α hα0 hα ↦ hF_hold α hα0 (hmin ▸ hα), hF_fin_dim, fun K hK ↦ ?_⟩
  have h1 : dimH (euclideanGraphSet F (Set.Icc 0 1)) = 1 :=
    dimH_euclideanGraphSet_Icc_of_lipschitzOnWith zero_lt_one hK
  rw [h1, ← ENNReal.ofReal_one] at hF_dim
  have hreal := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).mp hF_dim
  norm_num at hreal

end Witnesses

end Papers.arxiv_2304_02882
