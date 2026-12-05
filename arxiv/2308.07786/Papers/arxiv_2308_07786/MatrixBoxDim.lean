module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs
public import Papers.arxiv_2308_07786.FIFExistence
public import Papers.arxiv_2308_07786.BoxDimOsc
public import Papers.arxiv_2308_07786.SumFuncDim
public import Papers.arxiv_2308_07786.MatrixMonotonicity
public import Papers.arxiv_2308_07786.MatrixPrimitivity
public import Papers.arxiv_2308_07786.GiantSCC

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Box Dimension of Generalized Affine FIFs via Vertical Scaling Matrices

This module formalizes Subsection 4.2 (`lem:2-3`), Subsection 4.3 (`th:upper-Bdim`,
`th:lower-Bdim`, Remark 4.8, `thm-bdim`, `cor:5-7`), and Theorems 2.1–2.2 (`thm:Main-Results-1`,
`thm:Main-Results-2`) of Jiang and Ruan (`arXiv:2308.07786v2`). In particular, `thm-bdim`
(`hasBoxDim_graphSet_fif_of_rhoInf_eq_rhoSup`) is proved without requiring
$\mathcal{ZM}(\mathbf{S}) \le N - 2$ or $\gamma_* \ge 1$ by combining the giant primitive
communicating class decomposition of `GiantSCC` with a local Neumann-series resolvent bound proved
via `Matrix.exists_norm_pow_le_of_perronRoot_lt` from
`PaperLib.LinearAlgebra.Matrix.PerronReducible`. All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2308_07786.GenAffineFIF.oscSum_LMap_subIcc_le`,
  `Papers.arxiv_2308_07786.GenAffineFIF.oscSum_LMap_subIcc_ge`,
  `Papers.arxiv_2308_07786.GenAffineFIF.oscVec_fif_succ_le`,
  `Papers.arxiv_2308_07786.GenAffineFIF.oscVec_fif_succ_ge`: `lem:2-3` and vector recurrence
  (4.3) (with error vector (4.2)).
- `Papers.arxiv_2308_07786.GenAffineFIF.upperBoxDim_graphSet_fif_le_rhoSup`: `th:upper-Bdim`.
- `Papers.arxiv_2308_07786.GenAffineFIF.lowerBoxDim_graphSet_fif_ge_rhoInf`,
  `Papers.arxiv_2308_07786.GenAffineFIF.lowerBoxDim_graphSet_fif_ge_rhoInf_of_gammaInf`:
  `th:lower-Bdim` and its $\gamma_* \ge 1$ corollary.
- `Papers.arxiv_2308_07786.GenAffineFIF.eVariationOn_fif_subIcc_eq_top`: infinite variation on
  all level-$k$ subintervals.
- `Papers.arxiv_2308_07786.GenAffineFIF.hasBoxDim_graphSet_fif_of_rhoInf_eq_rhoSup`: `thm-bdim`.
- `Papers.arxiv_2308_07786.GenAffineFIF.hasBoxDim_graphSet_fif_of_pos_S`: `cor:5-7`.
- `Papers.arxiv_2308_07786.GenAffineFIF.theorem_2_1`: Theorem 2.1 (`thm:Main-Results-1`).
- `Papers.arxiv_2308_07786.GenAffineFIF.theorem_2_2`: Theorem 2.2 (`thm:Main-Results-2`).
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2308_07786

namespace GenAffineFIF

variable (G : GenAffineFIF)

/-! ### Lemma 4.5: Oscillation Matrix Recurrences (`lem:2-3`) -/

private lemma mul_pow_pred_add_lt {k : ℕ} (hk : 1 ≤ k) (i : Fin G.N)
    (ℓ : Fin (G.N ^ (k - 1))) : i.1 * G.N ^ (k - 1) + ℓ.1 < G.N ^ k :=
  calc i.1 * G.N ^ (k - 1) + ℓ.1
      < i.1 * G.N ^ (k - 1) + G.N ^ (k - 1) := Nat.add_lt_add_left ℓ.isLt _
    _ = (i.1 + 1) * G.N ^ (k - 1) := by ring
    _ ≤ G.N * G.N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
    _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']

private lemma mul_N_add_lt {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (G.N ^ (k - 1))) (d : Fin G.N) :
    ℓ.1 * G.N + d.1 < G.N ^ k :=
  calc ℓ.1 * G.N + d.1
      < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
    _ = (ℓ.1 + 1) * G.N := by ring
    _ ≤ G.N ^ (k - 1) * G.N := Nat.mul_le_mul_right _ ℓ.isLt
    _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]

private lemma LMap_subIccLeft_interval (i : Fin G.N) (c d : ℝ) (p : ℕ) (m : Fin (G.N ^ p)) :
    G.LMap i (subIccLeft G.N c d p m) =
      subIccLeft G.N (G.LMap i c) (G.LMap i d) p m := by
  rw [LMap_apply, LMap_apply, LMap_apply, subIccLeft_def, subIccLeft_def]
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  field_simp [hN]
  ring

private lemma LMap_subIccRight_interval (i : Fin G.N) (c d : ℝ) (p : ℕ) (m : Fin (G.N ^ p)) :
    G.LMap i (subIccRight G.N c d p m) =
      subIccRight G.N (G.LMap i c) (G.LMap i d) p m := by
  rw [LMap_apply, LMap_apply, LMap_apply, subIccRight_def, subIccRight_def]
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  field_simp [hN]
  ring

private lemma image_LMap_Icc (i : Fin G.N) (c d : ℝ) :
    G.LMap i '' Icc c d = Icc (G.LMap i c) (G.LMap i d) := by
  have hN : (0 : ℝ) < G.N := G.N_cast_pos
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hcx, hxd⟩, rfl⟩
    refine ⟨?_, ?_⟩ <;> rw [LMap_apply, LMap_apply]
    · linarith [div_le_div_of_nonneg_right (sub_le_sub_right hcx G.x₀) hN.le]
    · linarith [div_le_div_of_nonneg_right (sub_le_sub_right hxd G.x₀) hN.le]
  · rintro y ⟨hy1, hy2⟩
    refine ⟨G.LInv i y, ⟨?_, ?_⟩, G.LMap_LInv i y⟩
    · rw [LMap_apply] at hy1
      rw [LInv_apply]
      have hsub : (c - G.x₀) / G.N ≤ y - G.knot i.castSucc := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hN.le
      rw [mul_div_cancel₀ _ hN.ne'] at hmul
      linarith
    · rw [LMap_apply] at hy2
      rw [LInv_apply]
      have hsub : y - G.knot i.castSucc ≤ (d - G.x₀) / G.N := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hN.le
      rw [mul_div_cancel₀ _ hN.ne'] at hmul
      linarith

private lemma image_LMap_subIcc_interval (i : Fin G.N) (c d : ℝ) (p : ℕ)
    (m : Fin (G.N ^ p)) :
    G.LMap i '' subIcc G.N c d p m = subIcc G.N (G.LMap i c) (G.LMap i d) p m := by
  rw [subIcc_eq_Icc, subIcc_eq_Icc, G.image_LMap_Icc i,
    G.LMap_subIccLeft_interval, G.LMap_subIccRight_interval]

private lemma LMap_subIccLeft_eq {k : ℕ} (hk : 1 ≤ k) (i : Fin G.N) (ℓ : Fin (G.N ^ (k - 1))) :
    G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) =
      subIccLeft G.N G.x₀ G.xN k
        ⟨i.1 * G.N ^ (k - 1) + ℓ.1, G.mul_pow_pred_add_lt hk i ℓ⟩ := by
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  have hNk1 : (G.N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hN
  have hpow : (G.N : ℝ) ^ k = (G.N : ℝ) * (G.N : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [LMap_apply, subIccLeft_def, subIccLeft_def, knot_def, Fin.val_castSucc]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hpow]
  field_simp [hN, hNk1]
  ring

private lemma LMap_subIccRight_eq {k : ℕ} (hk : 1 ≤ k) (i : Fin G.N) (ℓ : Fin (G.N ^ (k - 1))) :
    G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) =
      subIccRight G.N G.x₀ G.xN k
        ⟨i.1 * G.N ^ (k - 1) + ℓ.1, G.mul_pow_pred_add_lt hk i ℓ⟩ := by
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  have hNk1 : (G.N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hN
  have hpow : (G.N : ℝ) ^ k = (G.N : ℝ) * (G.N : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [LMap_apply, subIccRight_def, subIccRight_def, knot_def, Fin.val_castSucc]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hpow]
  field_simp [hN, hNk1]
  ring

private lemma subIccLeft_subIcc_one {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (G.N ^ (k - 1))) (d : Fin G.N) :
    subIccLeft G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
        (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm) =
      subIccLeft G.N G.x₀ G.xN k ⟨ℓ.1 * G.N + d.1, G.mul_N_add_lt hk ℓ d⟩ := by
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  have hNk1 : (G.N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hN
  have hpow : (G.N : ℝ) ^ k = (G.N : ℝ) ^ (k - 1) * (G.N : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [subIccLeft_def, subIccRight_sub_subIccLeft G.N_pos, subIccLeft_def, subIccLeft_def]
  simp only [Fin.val_cast, pow_one, Nat.cast_add, Nat.cast_mul, hpow]
  field_simp [hN, hNk1]
  ring

private lemma subIccRight_subIcc_one {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (G.N ^ (k - 1))) (d : Fin G.N) :
    subIccRight G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
        (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm) =
      subIccRight G.N G.x₀ G.xN k ⟨ℓ.1 * G.N + d.1, G.mul_N_add_lt hk ℓ d⟩ := by
  have hN : (G.N : ℝ) ≠ 0 := G.N_cast_pos.ne'
  have hNk1 : (G.N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hN
  have hpow : (G.N : ℝ) ^ k = (G.N : ℝ) ^ (k - 1) * (G.N : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [subIccRight_def, subIccRight_sub_subIccLeft G.N_pos, subIccLeft_def, subIccRight_def]
  simp only [Fin.val_cast, pow_one, Nat.cast_add, Nat.cast_mul, hpow]
  field_simp [hN, hNk1]
  ring

private lemma oscSum_LMap_subIcc_single_le
    (i : Fin G.N) (k : ℕ) (j : Fin (G.N ^ k)) (p : ℕ) :
    oscSum G.N G.fif (G.LMap i (subIccLeft G.N G.x₀ G.xN k j))
        (G.LMap i (subIccRight G.N G.x₀ G.xN k j)) p ≤
      G.sBar k i j * G.oscVec G.fif k p j +
        G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN k j)
          (subIccRight G.N G.x₀ G.xN k j) p +
        oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN k j)
          (subIccRight G.N G.x₀ G.xN k j) p := by
  set a := subIccLeft G.N G.x₀ G.xN k j
  set b := subIccRight G.N G.x₀ G.xN k j
  have hab : a ≤ b := subIccLeft_le_subIccRight G.hx.le k j
  have hjk : subIcc G.N G.x₀ G.xN k j ⊆ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j
  have hterm : ∀ m : Fin (G.N ^ p),
      osc G.fif (subIcc G.N (G.LMap i a) (G.LMap i b) p m) ≤
        G.sBar k i j * osc G.fif (subIcc G.N a b p m) +
          G.maxAbsF * osc (G.S i) (subIcc G.N a b p m) +
          osc (G.q i) (subIcc G.N a b p m) := by
    intro m
    set D := subIcc G.N a b p m
    have hD_sub : D ⊆ subIcc G.N G.x₀ G.xN k j := by
      rw [subIcc_eq_Icc]; exact subIcc_subset_Icc G.N_pos hab p m
    have hD_ne : ((fun x ↦ |G.S i x|) '' D).Nonempty := (subIcc_nonempty hab p m).image _
    have hS : sSup ((fun x ↦ |G.S i x|) '' D) ≤ G.sBar k i j :=
      csSup_le hD_ne (by rintro _ ⟨x, hx, rfl⟩; exact G.abs_S_le_sBar (hD_sub hx))
    have hmul : sSup ((fun x ↦ |G.S i x|) '' D) * osc G.fif D ≤ G.sBar k i j * osc G.fif D :=
      mul_le_mul_of_nonneg_right hS (osc_nonneg G.fif D)
    have h1 := G.osc_LMap_le i (hD_sub.trans hjk)
    rw [← G.image_LMap_subIcc_interval i a b p m]
    linarith
  calc oscSum G.N G.fif (G.LMap i a) (G.LMap i b) p
      = ∑ m : Fin (G.N ^ p), osc G.fif (subIcc G.N (G.LMap i a) (G.LMap i b) p m) :=
        oscSum_def _ _ _ _ _
    _ ≤ ∑ m : Fin (G.N ^ p), (G.sBar k i j * osc G.fif (subIcc G.N a b p m) +
          G.maxAbsF * osc (G.S i) (subIcc G.N a b p m) +
          osc (G.q i) (subIcc G.N a b p m)) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = G.sBar k i j * G.oscVec G.fif k p j + G.maxAbsF * oscSum G.N (G.S i) a b p +
          oscSum G.N (G.q i) a b p := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, oscSum_def, oscVec_apply, a, b]

private lemma oscSum_LMap_subIcc_single_ge
    (i : Fin G.N) (k : ℕ) (j : Fin (G.N ^ k)) (p : ℕ) :
    G.sUnder k i j * G.oscVec G.fif k p j -
        G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN k j)
          (subIccRight G.N G.x₀ G.xN k j) p -
        oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN k j)
          (subIccRight G.N G.x₀ G.xN k j) p ≤
      oscSum G.N G.fif (G.LMap i (subIccLeft G.N G.x₀ G.xN k j))
        (G.LMap i (subIccRight G.N G.x₀ G.xN k j)) p := by
  set a := subIccLeft G.N G.x₀ G.xN k j
  set b := subIccRight G.N G.x₀ G.xN k j
  have hab : a ≤ b := subIccLeft_le_subIccRight G.hx.le k j
  have hjk : subIcc G.N G.x₀ G.xN k j ⊆ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j
  have hterm : ∀ m : Fin (G.N ^ p),
      G.sUnder k i j * osc G.fif (subIcc G.N a b p m) -
          G.maxAbsF * osc (G.S i) (subIcc G.N a b p m) -
          osc (G.q i) (subIcc G.N a b p m) ≤
        osc G.fif (subIcc G.N (G.LMap i a) (G.LMap i b) p m) := by
    intro m
    set D := subIcc G.N a b p m
    have hD_sub : D ⊆ subIcc G.N G.x₀ G.xN k j := by
      rw [subIcc_eq_Icc]; exact subIcc_subset_Icc G.N_pos hab p m
    have hD_ne : ((fun x ↦ |G.S i x|) '' D).Nonempty := (subIcc_nonempty hab p m).image _
    have hS : G.sUnder k i j ≤ sInf ((fun x ↦ |G.S i x|) '' D) :=
      le_csInf hD_ne (by rintro _ ⟨x, hx, rfl⟩; exact G.sUnder_le_abs_S (hD_sub hx))
    have hmul : G.sUnder k i j * osc G.fif D ≤ sInf ((fun x ↦ |G.S i x|) '' D) * osc G.fif D :=
      mul_le_mul_of_nonneg_right hS (osc_nonneg G.fif D)
    have h1 := G.osc_LMap_ge i (hD_sub.trans hjk)
    rw [← G.image_LMap_subIcc_interval i a b p m]
    linarith
  calc G.sUnder k i j * G.oscVec G.fif k p j - G.maxAbsF * oscSum G.N (G.S i) a b p -
          oscSum G.N (G.q i) a b p
      = ∑ m : Fin (G.N ^ p), (G.sUnder k i j * osc G.fif (subIcc G.N a b p m) -
          G.maxAbsF * osc (G.S i) (subIcc G.N a b p m) -
          osc (G.q i) (subIcc G.N a b p m)) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, oscSum_def, oscVec_apply, a, b]
    _ ≤ ∑ m : Fin (G.N ^ p), osc G.fif (subIcc G.N (G.LMap i a) (G.LMap i b) p m) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = oscSum G.N G.fif (G.LMap i a) (G.LMap i b) p := (oscSum_def _ _ _ _ _).symm

/-- Upper subinterval oscillation recurrence:
$O_{p+1}(f, L_i(I_\ell^{k-1})) \le M_f O_{p+1}(S_i, I_\ell^{k-1}) + O_{p+1}(q_i, I_\ell^{k-1}) +
\sum_{d=0}^{N-1} \overline{s}_{i, \ell N + d}^k O_p(f, I_{\ell N + d}^k)$. -/
theorem oscSum_LMap_subIcc_le
    (i : Fin G.N) {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (G.N ^ (k - 1))) (p : ℕ) :
    oscSum G.N G.fif
        (subIccLeft G.N G.x₀ G.xN k ⟨i.1 * G.N ^ (k - 1) + ℓ.1, by
          calc i.1 * G.N ^ (k - 1) + ℓ.1
              < i.1 * G.N ^ (k - 1) + G.N ^ (k - 1) := Nat.add_lt_add_left ℓ.isLt _
            _ = (i.1 + 1) * G.N ^ (k - 1) := by ring
            _ ≤ G.N * G.N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
            _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']⟩)
        (subIccRight G.N G.x₀ G.xN k ⟨i.1 * G.N ^ (k - 1) + ℓ.1, by
          calc i.1 * G.N ^ (k - 1) + ℓ.1
              < i.1 * G.N ^ (k - 1) + G.N ^ (k - 1) := Nat.add_lt_add_left ℓ.isLt _
            _ = (i.1 + 1) * G.N ^ (k - 1) := by ring
            _ ≤ G.N * G.N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
            _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']⟩)
        (p + 1) ≤
      G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
          (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) +
        oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
          (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) +
        ∑ d : Fin G.N,
          G.sBar k i ⟨ℓ.1 * G.N + d.1, by
            calc ℓ.1 * G.N + d.1
                < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
              _ = (ℓ.1 + 1) * G.N := by ring
              _ ≤ G.N ^ (k - 1) * G.N := Nat.mul_le_mul_right _ ℓ.isLt
              _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]⟩ *
            G.oscVec G.fif k p ⟨ℓ.1 * G.N + d.1, by
              calc ℓ.1 * G.N + d.1
                  < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
                _ = (ℓ.1 + 1) * G.N := by ring
                _ ≤ G.N ^ (k - 1) * G.N := Nat.mul_le_mul_right _ ℓ.isLt
                _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]⟩ := by
  let child : Fin G.N → Fin (G.N ^ k) := fun d ↦ ⟨ℓ.1 * G.N + d.1, G.mul_N_add_lt hk ℓ d⟩
  rw [← G.LMap_subIccLeft_eq hk i ℓ, ← G.LMap_subIccRight_eq hk i ℓ, Nat.add_comm p 1,
    oscSum_add_eq G.N_pos G.fif _ _ 1 p, oscSum_add_eq G.N_pos (G.S i) _ _ 1 p,
    oscSum_add_eq G.N_pos (G.q i) _ _ 1 p,
    ← Equiv.sum_comp (finCongr (pow_one G.N)).symm,
    ← Equiv.sum_comp (finCongr (pow_one G.N)).symm,
    ← Equiv.sum_comp (finCongr (pow_one G.N)).symm]
  have hsum_step : ∑ d : Fin G.N,
      oscSum G.N G.fif
        (subIccLeft G.N (G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ))
          (G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) 1 (d.cast (pow_one G.N).symm))
        (subIccRight G.N (G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ))
          (G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) 1 (d.cast (pow_one G.N).symm)) p ≤
      ∑ d : Fin G.N,
        (G.sBar k i (child d) * G.oscVec G.fif k p (child d) +
          G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN k (child d))
            (subIccRight G.N G.x₀ G.xN k (child d)) p +
          oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN k (child d))
            (subIccRight G.N G.x₀ G.xN k (child d)) p) := by
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [← G.LMap_subIccLeft_interval, ← G.LMap_subIccRight_interval,
      G.subIccLeft_subIcc_one hk ℓ d, G.subIccRight_subIcc_one hk ℓ d]
    exact G.oscSum_LMap_subIcc_single_le i k (child d) p
  calc ∑ d : Fin G.N,
        oscSum G.N G.fif
          (subIccLeft G.N (G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ))
            (G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) 1 (d.cast (pow_one G.N).symm))
          (subIccRight G.N (G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ))
            (G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) 1 (d.cast (pow_one G.N).symm)) p
      ≤ ∑ d : Fin G.N,
          (G.sBar k i (child d) * G.oscVec G.fif k p (child d) +
            G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN k (child d))
              (subIccRight G.N G.x₀ G.xN k (child d)) p +
            oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN k (child d))
              (subIccRight G.N G.x₀ G.xN k (child d)) p) := hsum_step
    _ = G.maxAbsF * ∑ d : Fin G.N, oscSum G.N (G.S i)
            (subIccLeft G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
              (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm))
            (subIccRight G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
              (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm)) p +
          ∑ d : Fin G.N, oscSum G.N (G.q i)
            (subIccLeft G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
              (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm))
            (subIccRight G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
              (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm)) p +
          ∑ d : Fin G.N, G.sBar k i (child d) * G.oscVec G.fif k p (child d) := by
        simp only [child, Finset.sum_add_distrib, ← Finset.mul_sum,
          G.subIccLeft_subIcc_one hk ℓ, G.subIccRight_subIcc_one hk ℓ]
        ring

/-- Lower subinterval oscillation recurrence:
$-M_f O_{p+1}(S_i, I_\ell^{k-1}) - O_{p+1}(q_i, I_\ell^{k-1}) +
\sum_{d=0}^{N-1} \underline{s}_{i, \ell N + d}^k O_p(f, I_{\ell N + d}^k) \le
O_{p+1}(f, L_i(I_\ell^{k-1}))$. -/
theorem oscSum_LMap_subIcc_ge
    (i : Fin G.N) {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (G.N ^ (k - 1))) (p : ℕ) :
    -(G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
          (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1)) -
        oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
          (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) +
        ∑ d : Fin G.N,
          G.sUnder k i ⟨ℓ.1 * G.N + d.1, by
            calc ℓ.1 * G.N + d.1
                < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
              _ = (ℓ.1 + 1) * G.N := by ring
              _ ≤ G.N ^ (k - 1) * G.N := Nat.mul_le_mul_right _ ℓ.isLt
              _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]⟩ *
            G.oscVec G.fif k p ⟨ℓ.1 * G.N + d.1, by
              calc ℓ.1 * G.N + d.1
                  < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
                _ = (ℓ.1 + 1) * G.N := by ring
                _ ≤ G.N ^ (k - 1) * G.N := Nat.mul_le_mul_right _ ℓ.isLt
                _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]⟩ ≤
      oscSum G.N G.fif
        (subIccLeft G.N G.x₀ G.xN k ⟨i.1 * G.N ^ (k - 1) + ℓ.1, by
          calc i.1 * G.N ^ (k - 1) + ℓ.1
              < i.1 * G.N ^ (k - 1) + G.N ^ (k - 1) := Nat.add_lt_add_left ℓ.isLt _
            _ = (i.1 + 1) * G.N ^ (k - 1) := by ring
            _ ≤ G.N * G.N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
            _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']⟩)
        (subIccRight G.N G.x₀ G.xN k ⟨i.1 * G.N ^ (k - 1) + ℓ.1, by
          calc i.1 * G.N ^ (k - 1) + ℓ.1
              < i.1 * G.N ^ (k - 1) + G.N ^ (k - 1) := Nat.add_lt_add_left ℓ.isLt _
            _ = (i.1 + 1) * G.N ^ (k - 1) := by ring
            _ ≤ G.N * G.N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
            _ = G.N ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']⟩)
        (p + 1) := by
  let child : Fin G.N → Fin (G.N ^ k) := fun d ↦ ⟨ℓ.1 * G.N + d.1, G.mul_N_add_lt hk ℓ d⟩
  rw [← G.LMap_subIccLeft_eq hk i ℓ, ← G.LMap_subIccRight_eq hk i ℓ, Nat.add_comm p 1,
    oscSum_add_eq G.N_pos G.fif _ _ 1 p, oscSum_add_eq G.N_pos (G.S i) _ _ 1 p,
    oscSum_add_eq G.N_pos (G.q i) _ _ 1 p,
    ← Equiv.sum_comp (finCongr (pow_one G.N)).symm,
    ← Equiv.sum_comp (finCongr (pow_one G.N)).symm,
    ← Equiv.sum_comp (finCongr (pow_one G.N)).symm]
  have hsum_step : ∑ d : Fin G.N,
      (G.sUnder k i (child d) * G.oscVec G.fif k p (child d) -
        G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN k (child d))
          (subIccRight G.N G.x₀ G.xN k (child d)) p -
        oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN k (child d))
          (subIccRight G.N G.x₀ G.xN k (child d)) p) ≤
      ∑ d : Fin G.N,
        oscSum G.N G.fif
          (subIccLeft G.N (G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ))
            (G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) 1 (d.cast (pow_one G.N).symm))
          (subIccRight G.N (G.LMap i (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ))
            (G.LMap i (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) 1 (d.cast (pow_one G.N).symm)) p := by
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [← G.LMap_subIccLeft_interval, ← G.LMap_subIccRight_interval,
      G.subIccLeft_subIcc_one hk ℓ d, G.subIccRight_subIcc_one hk ℓ d]
    exact G.oscSum_LMap_subIcc_single_ge i k (child d) p
  calc -(G.maxAbsF * ∑ d : Fin G.N, oscSum G.N (G.S i)
            (subIccLeft G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
              (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm))
            (subIccRight G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
              (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm)) p) -
        ∑ d : Fin G.N, oscSum G.N (G.q i)
          (subIccLeft G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
            (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm))
          (subIccRight G.N (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
            (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) 1 (d.cast (pow_one G.N).symm)) p +
        ∑ d : Fin G.N, G.sUnder k i (child d) * G.oscVec G.fif k p (child d)
      = ∑ d : Fin G.N,
          (G.sUnder k i (child d) * G.oscVec G.fif k p (child d) -
            G.maxAbsF * oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN k (child d))
              (subIccRight G.N G.x₀ G.xN k (child d)) p -
            oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN k (child d))
              (subIccRight G.N G.x₀ G.xN k (child d)) p) := by
        simp only [child, Finset.sum_sub_distrib, ← Finset.mul_sum,
          G.subIccLeft_subIcc_one hk ℓ, G.subIccRight_subIcc_one hk ℓ]
        ring
    _ ≤ _ := hsum_step

private lemma div_pow_pred_lt {k : ℕ} (hk : 1 ≤ k) (r : Fin (G.N ^ k)) :
    r.1 / G.N ^ (k - 1) < G.N := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1))]
  have : G.N * G.N ^ (k - 1) = G.N ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  omega

private lemma mod_mul_N_add_lt {k : ℕ} (hk : 1 ≤ k) (r : Fin (G.N ^ k)) (d : Fin G.N) :
    (r.1 % G.N ^ (k - 1)) * G.N + d.1 < G.N ^ k := by
  have hℓ : r.1 % G.N ^ (k - 1) < G.N ^ (k - 1) := Nat.mod_lt _ (pow_pos G.N_pos (k - 1))
  exact G.mul_N_add_lt hk ⟨r.1 % G.N ^ (k - 1), hℓ⟩ d

private lemma blockMat_mulVec_apply {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin (G.N ^ k)) (Fin (G.N ^ k)) ℝ) (w : Fin G.N → Fin (G.N ^ k) → ℝ)
    (hM : ∀ r j, M r j = if j.1 / G.N = r.1 % G.N ^ (k - 1) then
      w ⟨r.1 / G.N ^ (k - 1), G.div_pow_pred_lt hk r⟩ j else 0)
    (v : Fin (G.N ^ k) → ℝ) (r : Fin (G.N ^ k)) :
    (M *ᵥ v) r =
      ∑ d : Fin G.N,
        w ⟨r.1 / G.N ^ (k - 1), G.div_pow_pred_lt hk r⟩
          ⟨(r.1 % G.N ^ (k - 1)) * G.N + d.1, G.mod_mul_N_add_lt hk r d⟩ *
          v ⟨(r.1 % G.N ^ (k - 1)) * G.N + d.1, G.mod_mul_N_add_lt hk r d⟩ := by
  simp only [Matrix.mulVec, dotProduct, hM, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun (d : Fin G.N) _ ↦ ⟨(r.1 % G.N ^ (k - 1)) * G.N + d.1, G.mod_mul_N_add_lt hk r d⟩)
    ?_ ?_ ?_ ?_
  · intro d _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm _ G.N, Nat.mul_add_div G.N_pos, Nat.div_eq_of_lt d.isLt, add_zero]
  · intro d₁ _ d₂ _ h
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp only at hv; omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1 % G.N, Nat.mod_lt _ G.N_pos⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only; rw [← hj, Nat.div_add_mod']
  · intro _ _; rfl

/-- Vector upper oscillation recurrence:
$V(f, k, p + 1) \le \xi_k + \overline{M}_k V(f, k, p)$. -/
theorem oscVec_fif_succ_le (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (r : Fin (G.N ^ k)) :
    G.oscVec G.fif k (p + 1) r ≤
      G.errVec G.maxAbsF k hk r + (G.upperMat k hk *ᵥ G.oscVec G.fif k p) r := by
  let i : Fin G.N := ⟨r.1 / G.N ^ (k - 1), G.div_pow_pred_lt hk r⟩
  let ℓ : Fin (G.N ^ (k - 1)) := ⟨r.1 % G.N ^ (k - 1), Nat.mod_lt _ (pow_pos G.N_pos (k - 1))⟩
  have hr_eq : (⟨i.1 * G.N ^ (k - 1) + ℓ.1, G.mul_pow_pred_add_lt hk i ℓ⟩ :
      Fin (G.N ^ k)) = r := Fin.ext (Nat.div_add_mod' r.1 (G.N ^ (k - 1)))
  have hrec := G.oscSum_LMap_subIcc_le i hk ℓ p
  simp only [hr_eq] at hrec
  have hS_le : oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
      (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) ≤
      (eVariationOn (G.S i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal := by
    have hcont : ContinuousOn (G.S i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hS_cont i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    have hbv : BoundedVariationOn (G.S i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hS_bv i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    rw [subIcc_eq_Icc]
    exact oscSum_le_toReal_eVariationOn G.N_pos (subIccLeft_le_subIccRight G.hx.le (k - 1) ℓ)
      hcont hbv (p + 1)
  have hMS_le := mul_le_mul_of_nonneg_left hS_le G.maxAbsF_nonneg
  have hq_le : oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
      (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) ≤
      (eVariationOn (G.q i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal := by
    have hcont : ContinuousOn (G.q i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hq_cont i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    have hbv : BoundedVariationOn (G.q i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hq_bv i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    rw [subIcc_eq_Icc]
    exact oscSum_le_toReal_eVariationOn G.N_pos (subIccLeft_le_subIccRight G.hx.le (k - 1) ℓ)
      hcont hbv (p + 1)
  rw [G.oscVec_apply, G.errVec_apply,
    G.blockMat_mulVec_apply hk (G.upperMat k hk) (G.sBar k) (fun _ _ ↦ upperMat_apply G k hk _ _)]
  linarith

/-- Vector lower oscillation recurrence:
$-\xi_k + \underline{M}_k V(f, k, p) \le V(f, k, p + 1)$. -/
theorem oscVec_fif_succ_ge (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (r : Fin (G.N ^ k)) :
    -(G.errVec G.maxAbsF k hk r) + (G.lowerMat k hk *ᵥ G.oscVec G.fif k p) r ≤
      G.oscVec G.fif k (p + 1) r := by
  let i : Fin G.N := ⟨r.1 / G.N ^ (k - 1), G.div_pow_pred_lt hk r⟩
  let ℓ : Fin (G.N ^ (k - 1)) := ⟨r.1 % G.N ^ (k - 1), Nat.mod_lt _ (pow_pos G.N_pos (k - 1))⟩
  have hr_eq : (⟨i.1 * G.N ^ (k - 1) + ℓ.1, G.mul_pow_pred_add_lt hk i ℓ⟩ :
      Fin (G.N ^ k)) = r := Fin.ext (Nat.div_add_mod' r.1 (G.N ^ (k - 1)))
  have hrec := G.oscSum_LMap_subIcc_ge i hk ℓ p
  simp only [hr_eq] at hrec
  have hS_le : oscSum G.N (G.S i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
      (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) ≤
      (eVariationOn (G.S i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal := by
    have hcont : ContinuousOn (G.S i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hS_cont i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    have hbv : BoundedVariationOn (G.S i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hS_bv i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    rw [subIcc_eq_Icc]
    exact oscSum_le_toReal_eVariationOn G.N_pos (subIccLeft_le_subIccRight G.hx.le (k - 1) ℓ)
      hcont hbv (p + 1)
  have hMS_le := mul_le_mul_of_nonneg_left hS_le G.maxAbsF_nonneg
  have hq_le : oscSum G.N (G.q i) (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ)
      (subIccRight G.N G.x₀ G.xN (k - 1) ℓ) (p + 1) ≤
      (eVariationOn (G.q i) (subIcc G.N G.x₀ G.xN (k - 1) ℓ)).toReal := by
    have hcont : ContinuousOn (G.q i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hq_cont i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    have hbv : BoundedVariationOn (G.q i)
        (Icc (subIccLeft G.N G.x₀ G.xN (k - 1) ℓ) (subIccRight G.N G.x₀ G.xN (k - 1) ℓ)) := by
      rw [← subIcc_eq_Icc]
      exact (G.hq_bv i).mono (subIcc_subset_Icc G.N_pos G.hx.le (k - 1) ℓ)
    rw [subIcc_eq_Icc]
    exact oscSum_le_toReal_eVariationOn G.N_pos (subIccLeft_le_subIccRight G.hx.le (k - 1) ℓ)
      hcont hbv (p + 1)
  rw [G.oscVec_apply, G.errVec_apply,
    G.blockMat_mulVec_apply hk (G.lowerMat k hk) (G.sUnder k) (fun _ _ ↦ lowerMat_apply G k hk _ _)]
  linarith

/-! ### Upper Box Dimension via $\rho^*$ (`th:upper-Bdim`) -/

private lemma upperBoxDim_graphSet_fif_le_perronRoot
    (hS : ∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN →
      ∃ x ∈ Icc a b, G.S i x ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    Metric.upperBoxDim (graphSet G.fif G.x₀ G.xN) ≤
      ENNReal.ofReal
        (max 1 (1 + Real.log (Matrix.perronRoot (G.upperMat k hk)) / Real.log G.N)) := by
  have : Nonempty (Fin (G.N ^ k)) := ⟨⟨0, pow_pos G.N_pos k⟩⟩
  have hprim : (G.upperMat k hk).IsPrimitive := G.isPrimitive_upperMat hS k hk
  obtain ⟨hρ_pos, ⟨w₀, hw₀_pos, hw₀_eig⟩, _⟩ :=
    perron_frobenius_irreducible hprim.isIrreducible
  set ρ := Matrix.perronRoot (G.upperMat k hk)
  set M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty
    fun r ↦ max (G.errVec G.maxAbsF k hk r) (G.oscVec G.fif k 0 r) / w₀ r)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let w : Fin (G.N ^ k) → ℝ := M • w₀
  have hw_pos : ∀ r, 0 < w r := fun r ↦ mul_pos hM_pos (hw₀_pos r)
  have hw_eig : G.upperMat k hk *ᵥ w = ρ • w := by
    change G.upperMat k hk *ᵥ (M • w₀) = ρ • (M • w₀)
    rw [Matrix.mulVec_smul, hw₀_eig, smul_comm]
  have herr_le : ∀ r, G.errVec G.maxAbsF k hk r ≤ w r := fun r ↦ by
    have h1 : G.errVec G.maxAbsF k hk r / w₀ r ≤ M :=
      (le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (hw₀_pos r).le)
        (Finset.le_sup' (fun j ↦ max (G.errVec G.maxAbsF k hk j) (G.oscVec G.fif k 0 j) / w₀ j)
          (Finset.mem_univ r))).trans (le_max_right _ _)
    exact (div_le_iff₀ (hw₀_pos r)).mp h1
  have h0_le : ∀ r, G.oscVec G.fif k 0 r ≤ w r := fun r ↦ by
    have h1 : G.oscVec G.fif k 0 r / w₀ r ≤ M :=
      (le_trans (div_le_div_of_nonneg_right (le_max_right _ _) (hw₀_pos r).le)
        (Finset.le_sup' (fun j ↦ max (G.errVec G.maxAbsF k hk j) (G.oscVec G.fif k 0 j) / w₀ j)
          (Finset.mem_univ r))).trans (le_max_right _ _)
    exact (div_le_iff₀ (hw₀_pos r)).mp h1
  have hind : ∀ (p : ℕ) (r : Fin (G.N ^ k)),
      G.oscVec G.fif k p r ≤ (∑ n ∈ Finset.range (p + 1), ρ ^ n) * w r := by
    intro p
    induction p with
    | zero =>
      intro r
      simpa using h0_le r
    | succ p ih =>
      intro r
      have hmul : (G.upperMat k hk *ᵥ G.oscVec G.fif k p) r ≤
          (G.upperMat k hk *ᵥ ((∑ n ∈ Finset.range (p + 1), ρ ^ n) • w)) r :=
        Matrix.mulVec_mono (G.upperMat_nonneg k hk) ih r
      rw [Matrix.mulVec_smul, hw_eig, smul_smul, Pi.smul_apply, smul_eq_mul] at hmul
      have hsum : 1 + (∑ n ∈ Finset.range (p + 1), ρ ^ n) * ρ =
          ∑ n ∈ Finset.range (p + 2), ρ ^ n := by
        rw [Finset.sum_mul, add_comm]
        conv_rhs => rw [Finset.sum_range_succ', pow_zero]
        congr 1
      have hstep := G.oscVec_fif_succ_le k hk p r
      linarith [herr_le r, show (1 + (∑ n ∈ Finset.range (p + 1), ρ ^ n) * ρ) * w r =
        (∑ n ∈ Finset.range (p + 2), ρ ^ n) * w r by rw [hsum]]
  set W : ℝ := ∑ r : Fin (G.N ^ k), w r
  have hW_pos : 0 < W := Finset.sum_pos (fun r _ ↦ hw_pos r) Finset.univ_nonempty
  have hosc_bound : ∀ m : ℕ,
      oscSum G.N G.fif G.x₀ G.xN m ≤ (∑ n ∈ Finset.range (m + 1), ρ ^ n) * W := by
    intro m
    calc oscSum G.N G.fif G.x₀ G.xN m
        ≤ oscSum G.N G.fif G.x₀ G.xN (k + m) :=
          oscSum_mono G.N_pos G.hx.le G.continuousOn_fif (Nat.le_add_left m k)
      _ = ∑ r : Fin (G.N ^ k), G.oscVec G.fif k m r := G.oscSum_add_eq_sum_oscVec G.fif k m
      _ ≤ ∑ r : Fin (G.N ^ k), (∑ n ∈ Finset.range (m + 1), ρ ^ n) * w r :=
          Finset.sum_le_sum fun r _ ↦ hind m r
      _ = (∑ n ∈ Finset.range (m + 1), ρ ^ n) * W := (Finset.mul_sum _ _ _).symm
  by_cases hρ1 : ρ ≤ 1
  · have hlog : Real.log ρ ≤ 0 := Real.log_nonpos hρ_pos.le hρ1
    have hmax : max 1 (1 + Real.log ρ / Real.log G.N) = 1 :=
      max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg hlog G.log_N_pos.le])
    rw [hmax, ENNReal.ofReal_one]
    refine upperBoxDim_graphSet_le_one_of_oscSum_le_linear G.hN G.hx G.continuousOn_fif
      hW_pos.le hW_pos.le fun m _ ↦ ?_
    have hsum_le : ∑ n ∈ Finset.range (m + 1), ρ ^ n ≤ (m : ℝ) + 1 := by
      calc ∑ n ∈ Finset.range (m + 1), ρ ^ n
          ≤ ∑ _n ∈ Finset.range (m + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ pow_le_one₀ hρ_pos.le hρ1
        _ = (m : ℝ) + 1 := by simp
    calc oscSum G.N G.fif G.x₀ G.xN m
        ≤ (∑ n ∈ Finset.range (m + 1), ρ ^ n) * W := hosc_bound m
      _ ≤ ((m : ℝ) + 1) * W := mul_le_mul_of_nonneg_right hsum_le hW_pos.le
      _ = W * (m : ℝ) + W := by ring
  · push Not at hρ1
    have hlog : 0 < Real.log ρ := Real.log_pos hρ1
    have hmax : max 1 (1 + Real.log ρ / Real.log G.N) = 1 + Real.log ρ / Real.log G.N :=
      max_eq_right (by linarith [div_pos hlog G.log_N_pos])
    rw [hmax]
    set C : ℝ := W * (ρ / (ρ - 1))
    have hC_pos : 0 < C := mul_pos hW_pos (div_pos hρ_pos (sub_pos.mpr hρ1))
    refine upperBoxDim_graphSet_le_of_oscSum_le_pow G.hN G.hx G.continuousOn_fif hρ1.le
      hC_pos.le fun m _ ↦ ?_
    have hsum_le : ∑ n ∈ Finset.range (m + 1), ρ ^ n ≤ ρ / (ρ - 1) * ρ ^ m := by
      have hgeom : (∑ n ∈ Finset.range (m + 1), ρ ^ n) * (ρ - 1) = ρ ^ (m + 1) - 1 :=
        geom_sum_mul ρ (m + 1)
      have hmul_le : (∑ n ∈ Finset.range (m + 1), ρ ^ n) * (ρ - 1) ≤
          (ρ / (ρ - 1) * ρ ^ m) * (ρ - 1) := by
        rw [hgeom, show (ρ / (ρ - 1) * ρ ^ m) * (ρ - 1) = ρ ^ (m + 1) by
          rw [pow_succ']; field_simp [(sub_pos.mpr hρ1).ne']]
        linarith
      exact le_of_mul_le_mul_right hmul_le (sub_pos.mpr hρ1)
    calc oscSum G.N G.fif G.x₀ G.xN m
        ≤ (∑ n ∈ Finset.range (m + 1), ρ ^ n) * W := hosc_bound m
      _ ≤ (ρ / (ρ - 1) * ρ ^ m) * W := mul_le_mul_of_nonneg_right hsum_le hW_pos.le
      _ = C * ρ ^ m := by dsimp [C]; ring

/-- If no $S_i$ vanishes identically on any non-degenerate subinterval of $I$, then
$\overline{\dim}_B(\Gamma f) \le \max\{1, 1 + \log \rho^* / \log N\}$. -/
theorem upperBoxDim_graphSet_fif_le_rhoSup
    (hS : ∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN →
      ∃ x ∈ Icc a b, G.S i x ≠ 0) :
    Metric.upperBoxDim (graphSet G.fif G.x₀ G.xN) ≤
      ENNReal.ofReal (max 1 (1 + Real.log G.rhoSup / Real.log G.N)) := by
  by_cases hlt1 : G.rhoSup < 1
  · have hlog : Real.log G.rhoSup ≤ 0 := Real.log_nonpos G.rhoSup_nonneg hlt1.le
    have hmax : max 1 (1 + Real.log G.rhoSup / Real.log G.N) = 1 :=
      max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg hlog G.log_N_pos.le])
    rw [hmax, ENNReal.ofReal_one]
    obtain ⟨n, hn⟩ := (G.tendsto_perronRoot_upperMat.eventually (gt_mem_nhds hlt1)).exists
    have hbound := G.upperBoxDim_graphSet_fif_le_perronRoot hS (n + 1) (Nat.succ_pos n)
    have hlog_n : Real.log (Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))) ≤ 0 :=
      Real.log_nonpos (Matrix.perronRoot_nonneg _) hn.le
    have hmax_n : max 1 (1 + Real.log
        (Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))) / Real.log G.N) = 1 :=
      max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg hlog_n G.log_N_pos.le])
    rwa [hmax_n, ENNReal.ofReal_one] at hbound
  · push Not at hlt1
    have hne0 : G.rhoSup ≠ 0 := by linarith
    have hlim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (max 1 (1 + Real.log
          (Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))) / Real.log G.N)))
        atTop (𝓝 (ENNReal.ofReal (max 1 (1 + Real.log G.rhoSup / Real.log G.N)))) := by
      have hlog_t : Tendsto (fun n : ℕ ↦
          Real.log (Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))))
          atTop (𝓝 (Real.log G.rhoSup)) :=
        (Real.continuousAt_log hne0).tendsto.comp G.tendsto_perronRoot_upperMat
      have hreal : Tendsto (fun n : ℕ ↦ max 1 (1 + Real.log
          (Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))) / Real.log G.N))
          atTop (𝓝 (max 1 (1 + Real.log G.rhoSup / Real.log G.N))) :=
        tendsto_const_nhds.max
          (tendsto_const_nhds.add (hlog_t.div_const (Real.log G.N)))
      exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦
      G.upperBoxDim_graphSet_fif_le_perronRoot hS (n + 1) (Nat.succ_pos n)

/-! ### Shared Primitive-Submatrix Lower-Bound Engine, `th:lower-Bdim`, and Variation Remark -/

private lemma oscVec_submatrix_iter {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin (G.N ^ k))) :
    let S : Set (Fin (G.N ^ k)) := C
    let A : Matrix S S ℝ := Matrix.submatrixClass (G.lowerMat k hk) S
    let v : ℕ → S → ℝ := fun p j ↦ G.oscVec G.fif k p j.1
    let ξ : S → ℝ := fun j ↦ G.errVec G.maxAbsF k hk j.1
    ∀ (m p : ℕ) (j : S),
      (A ^ m *ᵥ v p) j - (∑ ℓ ∈ Finset.range m, (A ^ ℓ *ᵥ ξ) j) ≤ v (p + m) j := by
  classical
  intro S A v ξ m p
  have hA_nn : ∀ i j : S, 0 ≤ A i j := fun i j ↦ G.lowerMat_nonneg k hk i.1 j.1
  have hstep : ∀ q (j : S), (A *ᵥ v q) j - ξ j ≤ v (q + 1) j := by
    intro q j
    have hrec := G.oscVec_fif_succ_ge k hk q j.1
    have hsum_le : (A *ᵥ v q) j ≤ (G.lowerMat k hk *ᵥ G.oscVec G.fif k q) j.1 := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      dsimp only [A, v]
      simp_rw [Matrix.submatrixClass_apply]
      calc ∑ l : S, G.lowerMat k hk j.1 l.1 * G.oscVec G.fif k q l.1
          = ∑ l ∈ C, G.lowerMat k hk j.1 l * G.oscVec G.fif k q l :=
            (Finset.sum_subtype C (fun _ ↦ Finset.mem_coe)
              (fun l ↦ G.lowerMat k hk j.1 l * G.oscVec G.fif k q l)).symm
        _ ≤ ∑ l : Fin (G.N ^ k), G.lowerMat k hk j.1 l * G.oscVec G.fif k q l :=
            Finset.sum_le_univ_sum_of_nonneg fun l ↦
              mul_nonneg (G.lowerMat_nonneg k hk j.1 l) (G.oscVec_nonneg G.fif k q l)
    dsimp only [v, ξ]
    linarith
  induction m with
  | zero =>
    intro j
    simp
  | succ m ih =>
    intro j
    have hmono : (A *ᵥ fun x ↦ (A ^ m *ᵥ v p) x - ∑ ℓ ∈ Finset.range m, (A ^ ℓ *ᵥ ξ) x) j ≤
        (A *ᵥ v (p + m)) j :=
      Matrix.mulVec_mono hA_nn ih j
    have hlin : (A *ᵥ fun x ↦ (A ^ m *ᵥ v p) x - ∑ ℓ ∈ Finset.range m, (A ^ ℓ *ᵥ ξ) x) j =
        (A ^ (m + 1) *ᵥ v p) j - ∑ ℓ ∈ Finset.range m, (A ^ (ℓ + 1) *ᵥ ξ) j := by
      change (A *ᵥ (A ^ m *ᵥ v p - fun x ↦ ∑ ℓ ∈ Finset.range m, (A ^ ℓ *ᵥ ξ) x)) j = _
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, ← pow_succ']
      congr 1
      conv_lhs => rw [Matrix.mulVec, dotProduct]
      calc ∑ x : S, A j x * ∑ ℓ ∈ Finset.range m, (A ^ ℓ *ᵥ ξ) x
          = ∑ x : S, ∑ ℓ ∈ Finset.range m, A j x * (A ^ ℓ *ᵥ ξ) x :=
            Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
        _ = ∑ ℓ ∈ Finset.range m, ∑ x : S, A j x * (A ^ ℓ *ᵥ ξ) x := Finset.sum_comm
        _ = ∑ ℓ ∈ Finset.range m, (A *ᵥ (A ^ ℓ *ᵥ ξ)) j := by rfl
        _ = ∑ ℓ ∈ Finset.range m, (A ^ (ℓ + 1) *ᵥ ξ) j :=
            Finset.sum_congr rfl fun ℓ _ ↦ by rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hrange : (∑ ℓ ∈ Finset.range m, (A ^ (ℓ + 1) *ᵥ ξ) j) + ξ j =
        ∑ ℓ ∈ Finset.range (m + 1), (A ^ ℓ *ᵥ ξ) j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mulVec]
    have h1 := hstep (p + m) j
    rw [show p + m + 1 = p + (m + 1) by omega] at h1
    linarith [hmono, hlin, hrange]

private lemma tendsto_oscVec_atTop_of_isPrimitive {k : ℕ} (hk : 1 ≤ k)
    {C : Finset (Fin (G.N ^ k))} (hC : C.Nonempty)
    (hprim : (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))).IsPrimitive)
    (hdiv : Tendsto (fun p : ℕ ↦ ∑ j ∈ C, G.oscVec G.fif k p j) atTop atTop) :
    ∀ j ∈ C, Tendsto (fun p : ℕ ↦ G.oscVec G.fif k p j) atTop atTop := by
  classical
  set S : Set (Fin (G.N ^ k)) := (C : Set (Fin (G.N ^ k)))
  have : Nonempty S := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  set A : Matrix S S ℝ := Matrix.submatrixClass (G.lowerMat k hk) S
  let v : ℕ → S → ℝ := fun p j ↦ G.oscVec G.fif k p j.1
  let ξ : S → ℝ := fun j ↦ G.errVec G.maxAbsF k hk j.1
  obtain ⟨nk, hnk_pos, hnk_all⟩ := hprim.exists_pos_pow
  set α : ℝ := Finset.univ.inf' Finset.univ_nonempty fun q : S × S ↦ (A ^ nk) q.1 q.2
  have hα_pos : 0 < α := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hnk_all q.1 q.2
  let E : S → ℝ := fun j ↦ ∑ ℓ ∈ Finset.range nk, (A ^ ℓ *ᵥ ξ) j
  have hlower : ∀ (p : ℕ) (j : S),
      α * (∑ l ∈ C, G.oscVec G.fif k p l) - E j ≤ G.oscVec G.fif k (p + nk) j.1 := by
    intro p j
    have hiter := G.oscVec_submatrix_iter hk C nk p j
    have hmul : α * (∑ l ∈ C, G.oscVec G.fif k p l) ≤ (A ^ nk *ᵥ v p) j := by
      have hsum_sub : (∑ l ∈ C, G.oscVec G.fif k p l) = ∑ l : S, v p l :=
        Finset.sum_subtype C (fun _ ↦ Finset.mem_coe) (fun l ↦ G.oscVec G.fif k p l)
      rw [hsum_sub, Finset.mul_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hα_le : α ≤ (A ^ nk) j l :=
        Finset.inf'_le (fun q : S × S ↦ (A ^ nk) q.1 q.2) (Finset.mem_univ (j, l))
      exact mul_le_mul_of_nonneg_right hα_le (G.oscVec_nonneg G.fif k p l.1)
    dsimp only [E]
    linarith
  intro j hj
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set M₀ : ℝ := (M + E ⟨j, hj⟩) / α
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp (hdiv.eventually_ge_atTop M₀)
  refine ⟨p₀ + nk, fun q hq ↦ ?_⟩
  have hp_ge : p₀ ≤ q - nk := by omega
  have hq_eq : q - nk + nk = q := Nat.sub_add_cancel (by omega)
  have h1 := hlower (q - nk) ⟨j, hj⟩
  rw [hq_eq] at h1
  have h2 : M₀ ≤ ∑ l ∈ C, G.oscVec G.fif k (q - nk) l := hp₀ (q - nk) hp_ge
  have h3 : α * M₀ = M + E ⟨j, hj⟩ := mul_div_cancel₀ _ hα_pos.ne'
  nlinarith [mul_le_mul_of_nonneg_left h2 hα_pos.le]

private lemma lowerBoxDim_graphSet_fif_ge_perronRoot_submatrix {k : ℕ} (hk : 1 ≤ k)
    {C : Finset (Fin (G.N ^ k))} (hC : C.Nonempty)
    (hprim : (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k)))).IsPrimitive)
    (hdiv : Tendsto (fun p : ℕ ↦ ∑ j ∈ C, G.oscVec G.fif k p j) atTop atTop) :
    ENNReal.ofReal (1 + Real.log (Matrix.perronRoot
        (Matrix.submatrixClass (G.lowerMat k hk) (C : Set (Fin (G.N ^ k))))) / Real.log G.N) ≤
      Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
  classical
  set S : Set (Fin (G.N ^ k)) := (C : Set (Fin (G.N ^ k)))
  have : Nonempty S := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  set A : Matrix S S ℝ := Matrix.submatrixClass (G.lowerMat k hk) S
  set ρ := Matrix.perronRoot A
  by_cases hρ1 : ρ ≤ 1
  · have hlog : Real.log ρ ≤ 0 := Real.log_nonpos (Matrix.perronRoot_nonneg _) hρ1
    have hle1 : 1 + Real.log ρ / Real.log G.N ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg hlog G.log_N_pos.le]
    exact (ENNReal.ofReal_le_ofReal hle1).trans (by
      simpa only [ENNReal.ofReal_one] using lowerBoxDim_graphSet_ge_one G.hx (g := G.fif))
  · push Not at hρ1
    have hA_nn : ∀ i j : S, 0 ≤ A i j := fun i j ↦ G.lowerMat_nonneg k hk i.1 j.1
    have hirr : A.IsIrreducible := hprim.isIrreducible
    obtain ⟨_, ⟨w₀, hw₀_pos, hw₀_eig⟩, _⟩ := perron_frobenius_irreducible hirr
    have hcoord := G.tendsto_oscVec_atTop_of_isPrimitive hk hC hprim hdiv
    have htau : ∀ τ : ℝ, 1 ≤ τ → τ < ρ →
        ENNReal.ofReal (1 + Real.log τ / Real.log G.N) ≤
          Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
      intro τ hτ1 hτρ
      set M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty
        fun j : S ↦ G.errVec G.maxAbsF k hk j.1 / w₀ j)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let w : S → ℝ := (M / (ρ - τ)) • w₀
      have hρτ : 0 < ρ - τ := sub_pos.mpr hτρ
      have hw_pos : ∀ j : S, 0 < w j := fun j ↦ mul_pos (div_pos hM_pos hρτ) (hw₀_pos j)
      have hw_eig : A *ᵥ w = ρ • w := by
        change A *ᵥ ((M / (ρ - τ)) • w₀) = ρ • ((M / (ρ - τ)) • w₀)
        rw [Matrix.mulVec_smul, hw₀_eig, smul_comm]
      have hξ_le : ∀ j : S, G.errVec G.maxAbsF k hk j.1 ≤ (ρ - τ) * w j := fun j ↦ by
        have h1 : G.errVec G.maxAbsF k hk j.1 / w₀ j ≤ M :=
          (Finset.le_sup' (fun l : S ↦ G.errVec G.maxAbsF k hk l.1 / w₀ l)
            (Finset.mem_univ j)).trans (le_max_right _ _)
        have h2 : G.errVec G.maxAbsF k hk j.1 ≤ M * w₀ j := (div_le_iff₀ (hw₀_pos j)).mp h1
        have h3 : (ρ - τ) * w j = M * w₀ j := by
          dsimp only [w, Pi.smul_apply, smul_eq_mul]
          field_simp [hρτ.ne']
        linarith
      have hpk_ex : ∀ j : S, ∃ p₀ : ℕ, ∀ p ≥ p₀, w j ≤ G.oscVec G.fif k p j.1 := fun j ↦
        Filter.eventually_atTop.mp ((hcoord j.1 j.2).eventually_ge_atTop (w j))
      choose p₀ hp₀ using hpk_ex
      set pk : ℕ := Finset.univ.sup p₀
      have hbase : ∀ j : S, w j ≤ G.oscVec G.fif k pk j.1 := fun j ↦
        hp₀ j pk (Finset.le_sup (f := p₀) (Finset.mem_univ j))
      have hind : ∀ (n : ℕ) (j : S), τ ^ n * w j ≤ G.oscVec G.fif k (pk + n) j.1 := by
        intro n
        induction n with
        | zero => intro j; simpa using hbase j
        | succ n ih =>
          intro j
          have hrec := G.oscVec_fif_succ_ge k hk (pk + n) j.1
          have hsub_le : (A *ᵥ (fun l : S ↦ G.oscVec G.fif k (pk + n) l.1)) j ≤
              (G.lowerMat k hk *ᵥ G.oscVec G.fif k (pk + n)) j.1 := by
            rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
            dsimp only [A]
            simp_rw [Matrix.submatrixClass_apply]
            calc ∑ l : S, G.lowerMat k hk j.1 l.1 * G.oscVec G.fif k (pk + n) l.1
                = ∑ l ∈ C, G.lowerMat k hk j.1 l * G.oscVec G.fif k (pk + n) l :=
                  (Finset.sum_subtype C (fun _ ↦ Finset.mem_coe)
                    (fun l ↦ G.lowerMat k hk j.1 l * G.oscVec G.fif k (pk + n) l)).symm
              _ ≤ ∑ l : Fin (G.N ^ k), G.lowerMat k hk j.1 l * G.oscVec G.fif k (pk + n) l :=
                  Finset.sum_le_univ_sum_of_nonneg fun l ↦
                    mul_nonneg (G.lowerMat_nonneg k hk j.1 l)
                      (G.oscVec_nonneg G.fif k (pk + n) l)
          have hmul_tau : (A *ᵥ (τ ^ n • w)) j ≤
              (A *ᵥ (fun l : S ↦ G.oscVec G.fif k (pk + n) l.1)) j :=
            Matrix.mulVec_mono hA_nn (fun l ↦ ih l) j
          rw [Matrix.mulVec_smul, hw_eig, smul_smul, Pi.smul_apply, smul_eq_mul] at hmul_tau
          have hτn : 0 ≤ τ ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ hτ1)
          have hineq : τ ^ (n + 1) * w j ≤ (τ ^ n * ρ) * w j - (ρ - τ) * w j := by
            have hstep1 : τ * (τ ^ n - 1) * w j ≤ ρ * (τ ^ n - 1) * w j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτρ.le hτn) (hw_pos j).le
            have hl : τ ^ (n + 1) * w j = (τ * (τ ^ n - 1) + τ) * w j := by
              rw [pow_succ']; ring
            have hr : (τ ^ n * ρ) * w j - (ρ - τ) * w j = (ρ * (τ ^ n - 1) + τ) * w j := by
              ring
            rw [hl, hr]
            linarith
          have hpk1 : pk + (n + 1) = pk + n + 1 := by omega
          rw [hpk1]
          linarith [hξ_le j]
      set c : ℝ := ∑ j : S, w j
      have hc_pos : 0 < c := Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
      have hosc_ge : ∀ n : ℕ, c * τ ^ n ≤ oscSum G.N G.fif G.x₀ G.xN (k + pk + n) := by
        intro n
        rw [Nat.add_assoc, G.oscSum_add_eq_sum_oscVec G.fif k (pk + n)]
        calc c * τ ^ n = ∑ j : S, τ ^ n * w j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ j : S, G.oscVec G.fif k (pk + n) j.1 :=
              Finset.sum_le_sum fun j _ ↦ hind n j
          _ = ∑ j ∈ C, G.oscVec G.fif k (pk + n) j :=
              (Finset.sum_subtype C (fun _ ↦ Finset.mem_coe)
                (fun j ↦ G.oscVec G.fif k (pk + n) j)).symm
          _ ≤ ∑ j : Fin (G.N ^ k), G.oscVec G.fif k (pk + n) j :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ G.oscVec_nonneg G.fif k (pk + n) j
      exact lowerBoxDim_graphSet_ge_of_oscSum_ge_pow G.hN G.hx G.continuousOn_fif hτ1 hc_pos
        (k + pk) hosc_ge
    let seq : ℕ → ℝ := fun m ↦ ρ - (ρ - 1) / ((m : ℝ) + 2)
    have hseq_lim : Tendsto seq atTop (𝓝 ρ) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (ρ - 1) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub hdiv
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 + Real.log (seq m) / Real.log G.N))
        atTop (𝓝 (ENNReal.ofReal (1 + Real.log ρ / Real.log G.N))) := by
      have hlog_t : Tendsto (fun m : ℕ ↦ Real.log (seq m)) atTop (𝓝 (Real.log ρ)) :=
        (Real.continuousAt_log (by linarith)).tendsto.comp hseq_lim
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add (hlog_t.div_const (Real.log G.N)))
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun m ↦ htau (seq m) ?_ ?_
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdiv_le : (ρ - 1) / ((m : ℝ) + 2) ≤ ρ - 1 :=
        div_le_self (sub_pos.mpr hρ1).le (by linarith)
      dsimp only [seq]; linarith
    · have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < (ρ - 1) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hρ1) hm2
      dsimp only [seq]; linarith

private lemma isPrimitive_submatrixClass_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) :
    (Matrix.submatrixClass A ((Finset.univ : Finset ι) : Set ι)).IsPrimitive := by
  classical
  set S : Set ι := ((Finset.univ : Finset ι) : Set ι)
  let e : S ≃ ι := ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨fun i j ↦ hA.nonneg i.1 j.1, ?_⟩
  obtain ⟨m, hm_pos, hm_all⟩ := hA.exists_pos_pow
  refine ⟨m, hm_pos, fun i j ↦ ?_⟩
  have hpow : ∀ n (a b : S), ((Matrix.submatrixClass A S) ^ n) a b = (A ^ n) a.1 b.1 := by
    intro n
    induction n with
    | zero =>
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        simp [hab, hab']
    | succ n ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ x : S, ((Matrix.submatrixClass A S) ^ n) a x * Matrix.submatrixClass A S x b
          = ∑ x : S, (A ^ n) a.1 x.1 * A x.1 b.1 :=
            Finset.sum_congr rfl fun x _ ↦ by rw [ih a x, Matrix.submatrixClass_apply]
        _ = ∑ x : ι, (A ^ n) a.1 x * A x b.1 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hpow m i j]
  exact hm_all i.1 j.1

private lemma perronRoot_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (A : Matrix ι ι ℝ) : Matrix.perronRoot A = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have h0 : A.map Complex.ofReal = 0 := Subsingleton.elim _ 0
  rw [Matrix.perronRoot_eq_gelfandRadius A, h0, gelfandRadius_zero]

private lemma perronRoot_submatrixClass_univ {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.perronRoot (Matrix.submatrixClass A ((Finset.univ : Finset ι) : Set ι)) =
      Matrix.perronRoot A := by
  classical
  set S : Set ι := ((Finset.univ : Finset ι) : Set ι)
  let e : S ≃ ι := ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply le_antisymm
  · exact Matrix.perronRoot_submatrixClass_le hA S
  · rcases isEmpty_or_nonempty ι with _ | _
    · rw [perronRoot_eq_zero_of_isEmpty]
      exact Matrix.perronRoot_nonneg _
    · obtain ⟨v, hv_nn, hv_ne, hAv⟩ := perron_frobenius_nonneg hA
      let v' : S → ℝ := fun x ↦ v x.1
      have hv'_nn : ∀ x : S, 0 ≤ v' x := fun x ↦ hv_nn x.1
      have hv'_ne : v' ≠ 0 :=
        fun h ↦ hv_ne (funext fun x ↦ congrFun h ⟨x, Finset.mem_univ x⟩)
      have hAv' : Matrix.submatrixClass A S *ᵥ v' = Matrix.perronRoot A • v' := by
        ext x
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        have heq : ∑ y : S, Matrix.submatrixClass A S x y * v' y = ∑ y : ι, A x.1 y * v y :=
          Fintype.sum_equiv e _ _ fun _ ↦ by rw [Matrix.submatrixClass_apply]; rfl
        rw [heq]
        have hx := congrFun hAv x.1
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hx
      have hSub_nn : ∀ i j : S, 0 ≤ Matrix.submatrixClass A S i j := fun i j ↦ hA i.1 j.1
      exact le_perronRoot_of_nonneg_mulVec_eq_smul hSub_nn hv'_nn hv'_ne hAv'

/-- If $\mathrm{Var}(f, I) = \infty$, $\mathcal{ZM}(\mathbf{S}) \le N - 2$, and each $S_i$ has
finitely many zeros on $I$, then
$\underline{\dim}_B(\Gamma f) \ge 1 + \log \rho_* / \log N$. -/
theorem lowerBoxDim_graphSet_fif_ge_rhoInf
    (hvar : eVariationOn G.fif G.domainI = ⊤) (hzm : G.zeroMult ≤ G.N - 2)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ENNReal.ofReal (1 + Real.log G.rhoInf / Real.log G.N) ≤
      Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
  by_cases hρ1 : G.rhoInf ≤ 1
  · have hlog : Real.log G.rhoInf ≤ 0 := Real.log_nonpos G.rhoInf_nonneg hρ1
    have hle1 : 1 + Real.log G.rhoInf / Real.log G.N ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg hlog G.log_N_pos.le]
    exact (ENNReal.ofReal_le_ofReal hle1).trans (by
      simpa only [ENNReal.ofReal_one] using lowerBoxDim_graphSet_ge_one G.hx (g := G.fif))
  · push Not at hρ1
    obtain ⟨k₀, _, hk₀⟩ := G.exists_isPrimitive_lowerMat hzm hfin
    have hlow_k : ∀ k : ℕ, k₀ < k → ∀ (hk : 1 ≤ k),
        ENNReal.ofReal (1 + Real.log (Matrix.perronRoot (G.lowerMat k hk)) / Real.log G.N) ≤
          Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
      intro k hk_gt hk
      have hprim_univ := isPrimitive_submatrixClass_univ (hk₀ k hk_gt hk)
      have hne : (Finset.univ : Finset (Fin (G.N ^ k))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos G.N_pos k⟩⟩
      have hdiv : Tendsto (fun p : ℕ ↦ ∑ j ∈ Finset.univ, G.oscVec G.fif k p j) atTop atTop := by
        have ht := (tendsto_oscSum_atTop_of_eVariationOn_eq_top
          G.hN G.hx G.continuousOn_fif hvar).comp (tendsto_add_atTop_nat k)
        exact ht.congr fun p ↦ by
          dsimp only [Function.comp_apply]
          rw [Nat.add_comm p k, G.oscSum_add_eq_sum_oscVec G.fif k p]
      have hbound := G.lowerBoxDim_graphSet_fif_ge_perronRoot_submatrix hk hne hprim_univ hdiv
      have hpeq := perronRoot_submatrixClass_univ (G.lowerMat_nonneg k hk)
      rwa [hpeq] at hbound
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + Real.log
        (Matrix.perronRoot (G.lowerMat (n + 1) (Nat.succ_pos n))) / Real.log G.N))
        atTop (𝓝 (ENNReal.ofReal (1 + Real.log G.rhoInf / Real.log G.N))) := by
      have hlog_t : Tendsto (fun n : ℕ ↦
          Real.log (Matrix.perronRoot (G.lowerMat (n + 1) (Nat.succ_pos n))))
          atTop (𝓝 (Real.log G.rhoInf)) :=
        (Real.continuousAt_log (by linarith)).tendsto.comp G.tendsto_perronRoot_lowerMat
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add (hlog_t.div_const (Real.log G.N)))
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop k₀] with n hn
    exact hlow_k (n + 1) (by omega) (Nat.succ_pos n)

/-- If $\mathrm{Var}(f, I) = \infty$, $\gamma_* \ge 1$, and each $S_i$ has finitely many zeros on
$I$, then $\underline{\dim}_B(\Gamma f) \ge 1 + \log \rho_* / \log N$. -/
theorem lowerBoxDim_graphSet_fif_ge_rhoInf_of_gammaInf
    (hvar : eVariationOn G.fif G.domainI = ⊤) (hγ : 1 ≤ G.gammaInf)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ENNReal.ofReal (1 + Real.log G.rhoInf / Real.log G.N) ≤
      Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) :=
  G.lowerBoxDim_graphSet_fif_ge_rhoInf hvar (G.zeroMult_le_sub_two_of_one_le_gammaInf hγ) hfin

/-- If $\mathrm{Var}(f, I) = \infty$, $\mathcal{ZM}(\mathbf{S}) \le N - 2$, and each $S_i$ has
finitely many zeros on $I$, then `G.fif` has infinite total variation on every level-$k$
subinterval $I_j^k$ ($k \ge 0$). -/
theorem eVariationOn_fif_subIcc_eq_top
    (hvar : eVariationOn G.fif G.domainI = ⊤) (hzm : G.zeroMult ≤ G.N - 2)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite)
    (k : ℕ) (j : Fin (G.N ^ k)) :
    eVariationOn G.fif (subIcc G.N G.x₀ G.xN k j) = ⊤ := by
  obtain ⟨k₀, _, hk₀⟩ := G.exists_isPrimitive_lowerMat hzm hfin
  set K : ℕ := max (k + 1) (k₀ + 1)
  have hK_gt : k₀ < K := by omega
  have hK1 : 1 ≤ K := by omega
  have hkK : k ≤ K := by omega
  let j' : Fin (G.N ^ K) := ⟨j.1 * G.N ^ (K - k), by
    have hpow : G.N ^ k * G.N ^ (K - k) = G.N ^ K := by rw [← pow_add, Nat.add_sub_cancel' hkK]
    calc j.1 * G.N ^ (K - k)
        < G.N ^ k * G.N ^ (K - k) := Nat.mul_lt_mul_of_pos_right j.isLt (pow_pos G.N_pos _)
      _ = G.N ^ K := hpow⟩
  have hsub : subIcc G.N G.x₀ G.xN K j' ⊆ subIcc G.N G.x₀ G.xN k j := by
    have hNk : (0 : ℝ) < (G.N : ℝ) ^ k := pow_pos G.N_cast_pos k
    have hNK_eq : (G.N : ℝ) ^ K = (G.N : ℝ) ^ k * (G.N : ℝ) ^ (K - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkK]
    have hNKk_pos : (0 : ℝ) < (G.N : ℝ) ^ (K - k) := pow_pos G.N_cast_pos (K - k)
    have h1_le : (1 : ℝ) ≤ (G.N : ℝ) ^ (K - k) := one_le_pow₀ G.N_cast_gt_one.le
    rw [subIcc_eq_Icc, subIcc_eq_Icc]
    refine Icc_subset_Icc ?_ ?_
    · rw [subIccLeft_def, subIccLeft_def]
      have hdiv : (j.1 : ℝ) / (G.N : ℝ) ^ k = (j'.1 : ℝ) / (G.N : ℝ) ^ K := by
        change (j.1 : ℝ) / (G.N : ℝ) ^ k = ((j.1 * G.N ^ (K - k) : ℕ) : ℝ) / (G.N : ℝ) ^ K
        push_cast
        rw [hNK_eq]
        field_simp [hNk.ne', hNKk_pos.ne']
      rw [hdiv]
    · rw [subIccRight_def, subIccRight_def]
      have hdiv : ((j'.1 : ℝ) + 1) / (G.N : ℝ) ^ K ≤ ((j.1 : ℝ) + 1) / (G.N : ℝ) ^ k := by
        change (((j.1 * G.N ^ (K - k) : ℕ) : ℝ) + 1) / (G.N : ℝ) ^ K ≤
          ((j.1 : ℝ) + 1) / (G.N : ℝ) ^ k
        push_cast
        rw [hNK_eq, div_le_div_iff₀ (mul_pos hNk hNKk_pos) hNk]
        nlinarith [hNk]
      linarith [mul_le_mul_of_nonneg_right hdiv G.length_pos.le]
  have hprim_univ := isPrimitive_submatrixClass_univ (hk₀ K hK_gt hK1)
  have hne : (Finset.univ : Finset (Fin (G.N ^ K))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos G.N_pos K⟩⟩
  have hdiv : Tendsto (fun p : ℕ ↦ ∑ l ∈ Finset.univ, G.oscVec G.fif K p l) atTop atTop := by
    have ht := (tendsto_oscSum_atTop_of_eVariationOn_eq_top
      G.hN G.hx G.continuousOn_fif hvar).comp (tendsto_add_atTop_nat K)
    exact ht.congr fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [Nat.add_comm p K, G.oscSum_add_eq_sum_oscVec G.fif K p]
  have hj'_div : Tendsto (fun p : ℕ ↦ G.oscVec G.fif K p j') atTop atTop :=
    G.tendsto_oscVec_atTop_of_isPrimitive hK1 hne hprim_univ hdiv j' (Finset.mem_univ j')
  have hvar_j' : eVariationOn G.fif (subIcc G.N G.x₀ G.xN K j') = ⊤ := by
    by_contra hnot_top
    obtain ⟨p, hp⟩ := (hj'_div.eventually_gt_atTop (eVariationOn G.fif
      (subIcc G.N G.x₀ G.xN K j')).toReal).exists
    have hcont_j' : ContinuousOn G.fif
        (Icc (subIccLeft G.N G.x₀ G.xN K j') (subIccRight G.N G.x₀ G.xN K j')) := by
      rw [← subIcc_eq_Icc]
      exact G.continuousOn_fif.mono (subIcc_subset_Icc G.N_pos G.hx.le K j')
    have hle := oscSum_le_eVariationOn G.N_pos (subIccLeft_le_subIccRight G.hx.le K j')
      hcont_j' p
    rw [← subIcc_eq_Icc, ← G.oscVec_apply] at hle
    have hp' : G.oscVec G.fif K p j' ≤
        (eVariationOn G.fif (subIcc G.N G.x₀ G.xN K j')).toReal := by
      have hto := ENNReal.toReal_mono hnot_top hle
      rwa [ENNReal.toReal_ofReal (G.oscVec_nonneg G.fif K p j')] at hto
    linarith
  exact eq_top_iff.mpr (hvar_j' ▸ eVariationOn.mono G.fif hsub)

/-! ### Giant-SCC Exact Box Dimension (`thm-bdim`, `cor:5-7`) and Main Theorems 2.1–2.2 -/

private lemma hasSum_pow_inv_one_sub_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Matrix.perronRoot B < 1) :
    HasSum (fun t : ℕ ↦ B ^ t) ((1 : Matrix ι ι ℝ) - B)⁻¹ := by
  obtain ⟨C, _hC, ρ, hρ, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt (θ := 1) hB
  have hgeom : Summable (fun t : ℕ ↦ C * ρ ^ t) :=
    (summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left C
  have hsumm : ∀ i j : ι, Summable (fun t : ℕ ↦ (B ^ t) i j) := fun i j ↦
    Summable.of_norm_bounded hgeom fun t ↦ by rw [Real.norm_eq_abs]; exact hpow t i j
  let R : Matrix ι ι ℝ := fun i j ↦ ∑' t : ℕ, (B ^ t) i j
  have hBR : ((1 : Matrix ι ι ℝ) - B) * R = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hsub : ∑ k : ι, ((1 : Matrix ι ι ℝ) - B) i k * R k j =
        R i j - ∑ k : ι, B i k * R k j := by
      have h1R : ∑ k : ι, (1 : Matrix ι ι ℝ) i k * R k j = R i j := by
        rw [← Matrix.mul_apply, Matrix.one_mul]
      calc ∑ k : ι, ((1 : Matrix ι ι ℝ) - B) i k * R k j
          = ∑ k : ι, ((1 : Matrix ι ι ℝ) i k * R k j - B i k * R k j) :=
            Finset.sum_congr rfl fun k _ ↦ sub_mul _ _ _
        _ = (∑ k : ι, (1 : Matrix ι ι ℝ) i k * R k j) - ∑ k : ι, B i k * R k j := by
            rw [Finset.sum_sub_distrib]
        _ = R i j - ∑ k : ι, B i k * R k j := by rw [h1R]
    have hR_split : R i j = (1 : Matrix ι ι ℝ) i j + ∑ k : ι, B i k * R k j := by
      dsimp only [R]
      rw [(hsumm i j).tsum_eq_zero_add, pow_zero]
      congr 1
      have hswap : ∑' t : ℕ, (B ^ (t + 1)) i j =
          ∑' t : ℕ, ∑ k : ι, B i k * (B ^ t) k j :=
        tsum_congr fun t ↦ by rw [pow_succ', Matrix.mul_apply]
      rw [hswap, Summable.tsum_finsetSum fun k _ ↦ (hsumm k j).mul_left (B i k)]
      exact Finset.sum_congr rfl fun k _ ↦ tsum_mul_left
    linarith
  have hR_inv : ((1 : Matrix ι ι ℝ) - B)⁻¹ = R := Matrix.inv_eq_right_inv hBR
  rw [hR_inv]
  exact Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ (hsumm i j).hasSum

private lemma not_identically_zero_of_finite_zeros
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN →
      ∃ x ∈ Icc a b, G.S i x ≠ 0 := by
  intro i a b ha hab hb
  have hdiff : ((Icc a b) \ {x ∈ G.domainI | G.S i x = 0}).Infinite :=
    (Set.Icc_infinite hab).sdiff (hfin i)
  obtain ⟨x, hxIcc, hxnot⟩ := hdiff.nonempty
  refine ⟨x, hxIcc, fun h0 ↦ hxnot ⟨Icc_subset_Icc ha hb hxIcc, h0⟩⟩

private lemma tendsto_sum_scc_oscVec_atTop {k : ℕ} (hk : 1 ≤ k)
    (hvar : eVariationOn G.fif G.domainI = ⊤) (C : Finset (Fin (G.N ^ k)))
    (hCc_lt : Matrix.perronRoot (Matrix.submatrixClass (G.upperMat k hk)
      ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))) < 1) :
    Tendsto (fun p : ℕ ↦ ∑ j ∈ C, G.oscVec G.fif k p j) atTop atTop := by
  classical
  have hmono_coord : ∀ j : Fin (G.N ^ k), Monotone (fun p : ℕ ↦ G.oscVec G.fif k p j) := by
    intro j a b hab
    dsimp only
    rw [G.oscVec_apply, G.oscVec_apply]
    have hcont : ContinuousOn G.fif
        (Icc (subIccLeft G.N G.x₀ G.xN k j) (subIccRight G.N G.x₀ G.xN k j)) := by
      rw [← subIcc_eq_Icc]
      exact G.continuousOn_fif.mono (subIcc_subset_Icc G.N_pos G.hx.le k j)
    exact oscSum_mono G.N_pos (subIccLeft_le_subIccRight G.hx.le k j) hcont hab
  have hmono : Monotone (fun p : ℕ ↦ ∑ j ∈ C, G.oscVec G.fif k p j) :=
    fun a b hab ↦ Finset.sum_le_sum fun j _ ↦ hmono_coord j hab
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M₀', hM₀'⟩ := hnot
  set M₀ : ℝ := max M₀' 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
  have hC_bdd : ∀ (p : ℕ) (j : Fin (G.N ^ k)), j ∈ C → G.oscVec G.fif k p j ≤ M₀ := by
    intro p j hj
    obtain ⟨n, hnp, hnlt⟩ := hM₀' p
    have hsum_le : ∑ l ∈ C, G.oscVec G.fif k p l ≤ M₀ := by
      calc ∑ l ∈ C, G.oscVec G.fif k p l
          ≤ ∑ l ∈ C, G.oscVec G.fif k n l := hmono hnp
        _ ≤ M₀' := hnlt.le
        _ ≤ M₀ := le_max_left _ _
    have hsingle : G.oscVec G.fif k p j ≤ ∑ l ∈ C, G.oscVec G.fif k p l :=
      Finset.single_le_sum (fun l _ ↦ G.oscVec_nonneg G.fif k p l) hj
    exact hsingle.trans hsum_le
  set ιC := ((Cᶜ : Finset (Fin (G.N ^ k))) : Set (Fin (G.N ^ k)))
  set B : Matrix ιC ιC ℝ := Matrix.submatrixClass (G.upperMat k hk) ιC
  have hB_nn : ∀ i j : ιC, 0 ≤ B i j := fun i j ↦ G.upperMat_nonneg k hk i.1 j.1
  let vC : ℕ → ιC → ℝ := fun p i ↦ G.oscVec G.fif k p i.1
  let K₀ : ιC → ℝ := fun i ↦
    G.errVec G.maxAbsF k hk i.1 + ∑ j ∈ C, G.upperMat k hk i.1 j * M₀
  have hrec_compl : ∀ (p : ℕ) (i : ιC), vC (p + 1) i ≤ (B *ᵥ vC p) i + K₀ i := by
    intro p i
    have h1 := G.oscVec_fif_succ_le k hk p i.1
    have hsplit : (G.upperMat k hk *ᵥ G.oscVec G.fif k p) i.1 =
        (B *ᵥ vC p) i + ∑ j ∈ C, G.upperMat k hk i.1 j * G.oscVec G.fif k p j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl C, add_comm]
      congr 1
      rw [Matrix.mulVec, dotProduct]
      dsimp only [B, vC]
      simp_rw [Matrix.submatrixClass_apply]
      exact Finset.sum_subtype Cᶜ (fun _ ↦ Finset.mem_coe)
        (fun j ↦ G.upperMat k hk i.1 j * G.oscVec G.fif k p j)
    have hC_part : ∑ j ∈ C, G.upperMat k hk i.1 j * G.oscVec G.fif k p j ≤
        ∑ j ∈ C, G.upperMat k hk i.1 j * M₀ :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hC_bdd p j hj) (G.upperMat_nonneg k hk i.1 j)
    dsimp only [vC, K₀]
    linarith
  have hiter_compl : ∀ (p : ℕ) (i : ιC),
      vC p i ≤ (∑ t ∈ Finset.range p, (B ^ t *ᵥ K₀) i) + (B ^ p *ᵥ vC 0) i := by
    intro p
    induction p with
    | zero => intro i; simp
    | succ p ih =>
      intro i
      have hmonoB : (B *ᵥ vC p) i ≤
          (B *ᵥ fun x ↦ (∑ t ∈ Finset.range p, (B ^ t *ᵥ K₀) x) + (B ^ p *ᵥ vC 0) x) i :=
        Matrix.mulVec_mono hB_nn ih i
      have hlin :
          (B *ᵥ fun x ↦ (∑ t ∈ Finset.range p, (B ^ t *ᵥ K₀) x) + (B ^ p *ᵥ vC 0) x) i =
            (∑ t ∈ Finset.range p, (B ^ (t + 1) *ᵥ K₀) i) + (B ^ (p + 1) *ᵥ vC 0) i := by
        conv_lhs => rw [Matrix.mulVec, dotProduct]
        have hdist : ∀ x : ιC,
            B i x * ((∑ t ∈ Finset.range p, (B ^ t *ᵥ K₀) x) + (B ^ p *ᵥ vC 0) x) =
              (∑ t ∈ Finset.range p, B i x * (B ^ t *ᵥ K₀) x) + B i x * (B ^ p *ᵥ vC 0) x :=
          fun x ↦ by rw [mul_add, Finset.mul_sum]
        simp_rw [hdist, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          change (B *ᵥ (B ^ t *ᵥ K₀)) i = (B ^ (t + 1) *ᵥ K₀) i
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        · change (B *ᵥ (B ^ p *ᵥ vC 0)) i = (B ^ (p + 1) *ᵥ vC 0) i
          rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hrange : (∑ t ∈ Finset.range p, (B ^ (t + 1) *ᵥ K₀) i) + K₀ i =
          ∑ t ∈ Finset.range (p + 1), (B ^ t *ᵥ K₀) i := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Matrix.one_mulVec]
      linarith [hrec_compl p i, hmonoB, hlin]
  have hhas : HasSum (fun t : ℕ ↦ B ^ t) ((1 : Matrix ιC ιC ℝ) - B)⁻¹ :=
    hasSum_pow_inv_one_sub_of_perronRoot_lt_one hCc_lt
  have hpow_nn : ∀ (t : ℕ) (i j : ιC), 0 ≤ (B ^ t) i j := by
    intro t
    induction t with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ t ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hB_nn l j)
  have hsum_le_inv : ∀ (n : ℕ) (i j : ιC),
      ∑ t ∈ Finset.range n, (B ^ t) i j ≤ ((1 : Matrix ιC ιC ℝ) - B)⁻¹ i j := fun n i j ↦
    sum_le_hasSum (Finset.range n) (fun t _ ↦ hpow_nn t i j)
      (Pi.hasSum.mp (Pi.hasSum.mp hhas i) j)
  have hpow_le_inv : ∀ (p : ℕ) (i j : ιC),
      (B ^ p) i j ≤ ((1 : Matrix ιC ιC ℝ) - B)⁻¹ i j := fun p i j ↦
    (Finset.single_le_sum (fun t _ ↦ hpow_nn t i j)
      (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans (hsum_le_inv (p + 1) i j)
  have hK₀_nn : ∀ i : ιC, 0 ≤ K₀ i := fun i ↦
    add_nonneg (G.errVec_nonneg G.maxAbsF_nonneg k hk i.1)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (G.upperMat_nonneg k hk i.1 j) hM₀_nonneg)
  have hv0_nn : ∀ i : ιC, 0 ≤ vC 0 i := fun i ↦ G.oscVec_nonneg G.fif k 0 i.1
  set R := ((1 : Matrix ιC ιC ℝ) - B)⁻¹
  set M₁ : ℝ := ∑ i : ιC, ((R *ᵥ K₀) i + (R *ᵥ vC 0) i)
  have hcompl_bdd : ∀ p : ℕ, ∑ i : ιC, vC p i ≤ M₁ := fun p ↦ by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ∑ t ∈ Finset.range p, (B ^ t *ᵥ K₀) i ≤ (R *ᵥ K₀) i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum_le_inv p i j) (hK₀_nn j)
    have h2 : (B ^ p *ᵥ vC 0) i ≤ (R *ᵥ vC 0) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hpow_le_inv p i j) (hv0_nn j)
    exact (hiter_compl p i).trans (add_le_add h1 h2)
  have hosc_bdd : ∀ p : ℕ, oscSum G.N G.fif G.x₀ G.xN (k + p) ≤ M₀ + M₁ := fun p ↦ by
    rw [G.oscSum_add_eq_sum_oscVec G.fif k p, ← Finset.sum_add_sum_compl C]
    have h1 : ∑ j ∈ C, G.oscVec G.fif k p j ≤ M₀ := by
      obtain ⟨n, hnp, hnlt⟩ := hM₀' p
      calc ∑ j ∈ C, G.oscVec G.fif k p j
          ≤ ∑ j ∈ C, G.oscVec G.fif k n j := hmono hnp
        _ ≤ M₀' := hnlt.le
        _ ≤ M₀ := le_max_left _ _
    have h2 : ∑ j ∈ Cᶜ, G.oscVec G.fif k p j ≤ M₁ := by
      have heq : ∑ j ∈ Cᶜ, G.oscVec G.fif k p j = ∑ i : ιC, vC p i :=
        Finset.sum_subtype Cᶜ (fun _ ↦ Finset.mem_coe) (fun j ↦ G.oscVec G.fif k p j)
      rw [heq]
      exact hcompl_bdd p
    exact add_le_add h1 h2
  have ht := (tendsto_oscSum_atTop_of_eVariationOn_eq_top
    G.hN G.hx G.continuousOn_fif hvar).comp (tendsto_add_atTop_nat k)
  obtain ⟨p, hp⟩ := (ht.eventually_gt_atTop (M₀ + M₁)).exists
  rw [Function.comp_apply, Nat.add_comm p k] at hp
  exact absurd (hosc_bdd p) (not_le.mpr hp)

/-- If $\rho_* = \rho^*$ and each $S_i$ has finitely many zeros on $I$ (without assuming
$\mathcal{ZM}(\mathbf{S}) \le N - 2$ or $\gamma_* \ge 1$), then
$\dim_B(\Gamma f) = 1 + \log \rho_{\mathbf{S}} / \log N$ when
$\mathrm{Var}(f, I) = \infty$ and $\rho_{\mathbf{S}} > 1$, and $\dim_B(\Gamma f) = 1$
otherwise. -/
theorem hasBoxDim_graphSet_fif_of_rhoInf_eq_rhoSup
    (heq : G.rhoInf = G.rhoSup)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    HasBoxDim (graphSet G.fif G.x₀ G.xN)
      (if eVariationOn G.fif G.domainI = ⊤ ∧ 1 < G.rhoSup then
        ENNReal.ofReal (1 + Real.log G.rhoSup / Real.log G.N)
      else 1) := by
  have hS : ∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN →
      ∃ x ∈ Icc a b, G.S i x ≠ 0 := G.not_identically_zero_of_finite_zeros hfin
  split_ifs with hcase
  · rcases hcase with ⟨hvar, hρ_sup⟩
    have hρ_inf : 1 < G.rhoInf := heq ▸ hρ_sup
    have hup := G.upperBoxDim_graphSet_fif_le_rhoSup hS
    have hlog_pos : 0 < Real.log G.rhoSup := Real.log_pos hρ_sup
    have hmax : max 1 (1 + Real.log G.rhoSup / Real.log G.N) =
        1 + Real.log G.rhoSup / Real.log G.N :=
      max_eq_right (by linarith [div_pos hlog_pos G.log_N_pos])
    rw [hmax] at hup
    obtain ⟨k₀, _, hk₀⟩ := G.exists_giant_primitive_scc_lowerMat hfin hρ_inf
    have hlow_k : ∀ k : ℕ, k₀ < k → ∀ (hk : 1 ≤ k),
        ENNReal.ofReal (1 + Real.log (Matrix.perronRoot (G.lowerMat k hk)) / Real.log G.N) ≤
          Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
      intro k hk_gt hk
      obtain ⟨C, hC_ne, _, hC_prim, hC_eq, hCc_lt⟩ := hk₀ k hk_gt hk
      have hdiv := G.tendsto_sum_scc_oscVec_atTop hk hvar C hCc_lt
      have hbound := G.lowerBoxDim_graphSet_fif_ge_perronRoot_submatrix hk hC_ne hC_prim hdiv
      rwa [hC_eq] at hbound
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + Real.log
        (Matrix.perronRoot (G.lowerMat (n + 1) (Nat.succ_pos n))) / Real.log G.N))
        atTop (𝓝 (ENNReal.ofReal (1 + Real.log G.rhoInf / Real.log G.N))) := by
      have hlog_t : Tendsto (fun n : ℕ ↦
          Real.log (Matrix.perronRoot (G.lowerMat (n + 1) (Nat.succ_pos n))))
          atTop (𝓝 (Real.log G.rhoInf)) :=
        (Real.continuousAt_log (by linarith)).tendsto.comp G.tendsto_perronRoot_lowerMat
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add (hlog_t.div_const (Real.log G.N)))
    have hlo : ENNReal.ofReal (1 + Real.log G.rhoSup / Real.log G.N) ≤
        Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
      rw [← heq]
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop k₀] with n hn
      exact hlow_k (n + 1) (by omega) (Nat.succ_pos n)
    rw [hasBoxDim_iff]
    exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hup) hlo,
      le_antisymm hup (hlo.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩
  · by_cases hvar : eVariationOn G.fif G.domainI = ⊤
    · have hρ_le : G.rhoSup ≤ 1 := by
        by_contra hgt
        exact hcase ⟨hvar, not_le.mp hgt⟩
      have hlog : Real.log G.rhoSup ≤ 0 := Real.log_nonpos G.rhoSup_nonneg hρ_le
      have hup := G.upperBoxDim_graphSet_fif_le_rhoSup hS
      have hmax : max 1 (1 + Real.log G.rhoSup / Real.log G.N) = 1 :=
        max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg hlog G.log_N_pos.le])
      rw [hmax, ENNReal.ofReal_one] at hup
      have hlo : (1 : ℝ≥0∞) ≤ Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) :=
        lowerBoxDim_graphSet_ge_one G.hx
      rw [hasBoxDim_iff]
      exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hup) hlo,
        le_antisymm hup (hlo.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩
    · exact hasBoxDim_one_of_boundedVariationOn G.hx G.continuousOn_fif hvar

/-- If $|S_i(x)| > 0$ for all $i$ and $x \in I$, then $\rho_* = \rho^*$ and
$\dim_B(\Gamma f) = 1 + \log \rho_{\mathbf{S}} / \log N$ when $\mathrm{Var}(f, I) = \infty$ and
$\rho_{\mathbf{S}} > 1$, and $\dim_B(\Gamma f) = 1$ otherwise. -/
theorem hasBoxDim_graphSet_fif_of_pos_S
    (hpos : ∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 < |G.S i x|) :
    G.rhoInf = G.rhoSup ∧
      HasBoxDim (graphSet G.fif G.x₀ G.xN)
        (if eVariationOn G.fif G.domainI = ⊤ ∧ 1 < G.rhoSup then
          ENNReal.ofReal (1 + Real.log G.rhoSup / Real.log G.N)
        else 1) := by
  have heq : G.rhoInf = G.rhoSup := G.rhoInf_eq_rhoSup_of_pos_S hpos
  have hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite := fun i ↦ by
    have hempty : {x ∈ G.domainI | G.S i x = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx h0
      have h0' := hpos i x hx
      rw [h0, abs_zero] at h0'
      exact lt_irrefl 0 h0'
    rw [hempty]
    exact Set.finite_empty
  exact ⟨heq, G.hasBoxDim_graphSet_fif_of_rhoInf_eq_rhoSup heq hfin⟩

/-- Spectral monotonicity, existence of $\rho^*$ and $\rho_*$, equality $\rho_* = \rho^*$ for
non-vanishing scaling functions, and eventual primitivity of $\underline{M}_k$ when
$\gamma_* \ge 1$ and each $S_i$ has finitely many zeros on $I$. -/
theorem theorem_2_1 :
    (Antitone (fun k : ℕ ↦ Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k))) ∧
      Tendsto (fun k : ℕ ↦ Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k)))
        atTop (𝓝 G.rhoSup)) ∧
    (Monotone (fun k : ℕ ↦ Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k))) ∧
      Tendsto (fun k : ℕ ↦ Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)))
        atTop (𝓝 G.rhoInf)) ∧
    ((∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 < |G.S i x|) → G.rhoInf = G.rhoSup) ∧
    (1 ≤ G.gammaInf → (∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) →
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ < k → ∀ (hk : 1 ≤ k),
        (G.lowerMat k hk).IsPrimitive) :=
  ⟨⟨antitone_nat_of_succ_le fun k ↦ G.perronRoot_upperMat_antitone (k + 1) (Nat.succ_pos k),
      G.tendsto_perronRoot_upperMat⟩,
    ⟨monotone_nat_of_le_succ fun k ↦ G.perronRoot_lowerMat_monotone (k + 1) (Nat.succ_pos k),
      G.tendsto_perronRoot_lowerMat⟩,
    fun hpos ↦ G.rhoInf_eq_rhoSup_of_pos_S hpos,
    fun hγ hfin ↦ G.exists_isPrimitive_lowerMat_of_gammaInf hγ hfin⟩

/-- Combined upper, lower, and exact box-dimension estimates for generalized affine FIFs via the
vertical scaling matrix spectral radius limits $\rho^*$ and $\rho_*$. -/
theorem theorem_2_2 :
    ((∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN →
        ∃ x ∈ Icc a b, G.S i x ≠ 0) →
        Metric.upperBoxDim (graphSet G.fif G.x₀ G.xN) ≤
          ENNReal.ofReal (max 1 (1 + Real.log G.rhoSup / Real.log G.N))) ∧
      (1 ≤ G.gammaInf →
        (∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) →
        eVariationOn G.fif G.domainI = ⊤ →
        ENNReal.ofReal (1 + Real.log G.rhoInf / Real.log G.N) ≤
          Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN)) ∧
      (G.rhoInf = G.rhoSup →
        (∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) →
        HasBoxDim (graphSet G.fif G.x₀ G.xN)
          (if eVariationOn G.fif G.domainI = ⊤ ∧ 1 < G.rhoSup then
            ENNReal.ofReal (1 + Real.log G.rhoSup / Real.log G.N)
          else 1)) :=
  ⟨fun hS ↦ G.upperBoxDim_graphSet_fif_le_rhoSup hS,
    fun hγ hfin hvar ↦ G.lowerBoxDim_graphSet_fif_ge_rhoInf_of_gammaInf hvar hγ hfin,
    fun heq hfin ↦ G.hasBoxDim_graphSet_fif_of_rhoInf_eq_rhoSup heq hfin⟩

end GenAffineFIF

end Papers.arxiv_2308_07786
