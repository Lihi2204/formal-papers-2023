module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2306_12534.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic

/-!
# Robust Linear Independence and Orthonormal Subspace Extraction (Appendix A.4)

This module proves Lemma A.4 (`lem:rli`, Lemma 34 of Marsden et al. 2022, `main.tex:1627-1638`)
and the Footnote 3 bridge from `γ`-RLI (`IsRLI`) to projection bounds (`rli_to_projection_bound`),
unconditionally under standard Lean axioms via Gram–Schmidt triangular factorization, ordered
singular value decomposition (`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`), and AM–GM.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2306_12534

/-- Bridge from `γ`-RLI (`main.tex:1182-1189`) to the projection upper bound of Lemma \ref{lem:rli}
(Footnote 3 & `main.tex:1499`): for `0 ≤ γ ≤ 1`, if `IsRLI γ y`, then for every `j : Fin L`,
`‖proj_{span(y_0, ..., y_{j-1})}(y_j)‖ ≤ 1 - γ^2 / 2`. -/
theorem rli_to_projection_bound {d L : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {y : Fin L → EuclideanSpace ℝ (Fin d)} (hRLI : IsRLI γ y) (j : Fin L) :
    ‖(prefixSpan y j).starProjection (y j)‖ ≤ 1 - γ ^ 2 / 2 := by
  rw [isRLI_iff] at hRLI
  set p := (prefixSpan y j).starProjection (y j)
  set r := y j - p
  have hpyth : ‖p‖ ^ 2 + ‖r‖ ^ 2 = ‖y j‖ ^ 2 := by
    have hmem : p ∈ prefixSpan y j := Submodule.coe_mem _
    have horth : r ∈ (prefixSpan y j)ᗮ := Submodule.sub_starProjection_mem_orthogonal (y j)
    have hinner : ⟪p, r⟫_ℝ = 0 := horth p hmem
    have hsum : p + r = y j := add_sub_cancel p (y j)
    rw [← hsum, norm_add_sq_real, hinner, mul_zero, add_zero]
  have hy1 : ‖y j‖ = 1 := hRLI.1 j
  have hr : γ ≤ ‖r‖ := hRLI.2 j
  have hr2 : γ ^ 2 ≤ ‖r‖ ^ 2 := pow_le_pow_left₀ hγ0 hr 2
  have hp2 : ‖p‖ ^ 2 ≤ (1 - γ ^ 2 / 2) ^ 2 := by
    have h1 : ‖p‖ ^ 2 ≤ 1 - γ ^ 2 := by rw [hy1, one_pow] at hpyth; linarith
    nlinarith [sq_nonneg (γ ^ 2)]
  have hnn : 0 ≤ 1 - γ ^ 2 / 2 := by nlinarith
  nlinarith [norm_nonneg p]

/-- Auxiliary Gram–Schmidt triangular factorization for a sequence of vectors whose residuals
`g j = x j - proj_{prefixSpan x j}(x j)` are nonzero. -/
private lemma gramSchmidt_triangular_factorization {d L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin d))
    (hg_pos : ∀ j : Fin L, 0 < ‖x j - (prefixSpan x j).starProjection (x j)‖) :
    ∃ (Q : Matrix (Fin d) (Fin L) ℝ) (R : Matrix (Fin L) (Fin L) ℝ),
      Qᵀ * Q = 1 ∧
      R.IsUpperTriangular ∧
      (∀ j : Fin L, R j j = ‖x j - (prefixSpan x j).starProjection (x j)‖) ∧
      Matrix.of (fun (a : Fin d) (j : Fin L) => x j a) = Q * R := by
  let g : Fin L → EuclideanSpace ℝ (Fin d) := fun j => x j - (prefixSpan x j).starProjection (x j)
  let q : Fin L → EuclideanSpace ℝ (Fin d) := fun j => (‖g j‖)⁻¹ • g j
  have hq_norm : ∀ j : Fin L, ‖q j‖ = 1 := fun j => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hg_pos j).ne']
  have hq_orth_prefix : ∀ j : Fin L, q j ∈ (prefixSpan x j)ᗮ := fun j =>
    Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal (x j))
  have hx_mem_prefix : ∀ {i j : Fin L}, i < j → x i ∈ prefixSpan x j := fun {i j} hij => by
    rw [prefixSpan_eq_span]
    exact Submodule.subset_span ⟨⟨i, hij⟩, rfl⟩
  have hq_mem_span : ∀ (j : Fin L), q j ∈ Submodule.span ℝ
      (Set.range fun i : {i : Fin L // i.1 ≤ j.1} => x i.1) := by
    intro j
    have hle : prefixSpan x j ≤ Submodule.span ℝ
        (Set.range fun i : {i : Fin L // i.1 ≤ j.1} => x i.1) := by
      rw [prefixSpan_eq_span]
      apply Submodule.span_mono
      rintro _ ⟨⟨k, hkj⟩, rfl⟩
      exact ⟨⟨k, hkj.le⟩, rfl⟩
    have hxmem : x j ∈ Submodule.span ℝ
        (Set.range fun i : {i : Fin L // i.1 ≤ j.1} => x i.1) :=
      Submodule.subset_span ⟨⟨j, le_rfl⟩, rfl⟩
    have hpmem : ((prefixSpan x j).starProjection (x j) : EuclideanSpace ℝ (Fin d)) ∈
        Submodule.span ℝ (Set.range fun i : {i : Fin L // i.1 ≤ j.1} => x i.1) :=
      hle (Submodule.coe_mem _)
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hxmem hpmem)
  have hq_orth : ∀ i j : Fin L, ⟪q i, q j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte]
      have hqi : q i ∈ prefixSpan x j := by
        have hle : Submodule.span ℝ (Set.range fun k : {k : Fin L // k.1 ≤ i.1} => x k.1) ≤
            prefixSpan x j := by
          rw [prefixSpan_eq_span]
          apply Submodule.span_mono
          rintro _ ⟨⟨k, hki⟩, rfl⟩
          exact ⟨⟨k, lt_of_le_of_lt hki hij⟩, rfl⟩
        exact hle (hq_mem_span i)
      exact real_inner_comm (q j) (q i) ▸ hq_orth_prefix j (q i) hqi
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, hq_norm i, one_pow]
    · simp only [hji.ne', ↓reduceIte]
      have hqj : q j ∈ prefixSpan x i := by
        have hle : Submodule.span ℝ (Set.range fun k : {k : Fin L // k.1 ≤ j.1} => x k.1) ≤
            prefixSpan x i := by
          rw [prefixSpan_eq_span]
          apply Submodule.span_mono
          rintro _ ⟨⟨k, hkj⟩, rfl⟩
          exact ⟨⟨k, lt_of_le_of_lt hkj hji⟩, rfl⟩
        exact hle (hq_mem_span j)
      exact real_inner_comm (q j) (q i) ▸ hq_orth_prefix i (q j) hqj
  have hx_expand : ∀ k : ℕ, ∀ j : Fin L, j.1 = k →
      x j = ∑ i : Fin L, ⟪q i, x j⟫_ℝ • q i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro j hjk
        have hprefix_sub : prefixSpan x j ≤
            Submodule.span ℝ (Set.range fun i : {i : Fin L // i.1 < j.1} => q i.1) := by
          rw [prefixSpan_eq_span, Submodule.span_le]
          rintro _ ⟨⟨i, hij⟩, rfl⟩
          dsimp only
          rw [ih i.1 (hjk ▸ hij) i rfl]
          refine Submodule.sum_mem _ fun m _ => ?_
          by_cases hm : m.1 < i.1 + 1
          · exact Submodule.smul_mem _ _
              (Submodule.subset_span ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hm) hij⟩, rfl⟩)
          · have hlt : i < m := Fin.lt_def.mpr (by omega)
            have h0 : ⟪q m, x i⟫_ℝ = 0 :=
              real_inner_comm (x i) (q m) ▸ hq_orth_prefix m (x i) (hx_mem_prefix hlt)
            rw [h0, zero_smul]; exact Submodule.zero_mem _
        have hpmem : ((prefixSpan x j).starProjection (x j) : EuclideanSpace ℝ (Fin d)) ∈
            Submodule.span ℝ (Set.range fun i : {i : Fin L // i.1 < j.1} => q i.1) :=
          hprefix_sub (Submodule.coe_mem _)
        have hxj_mem : x j ∈ Submodule.span ℝ (Set.range q) := by
          have hle : Submodule.span ℝ (Set.range fun i : {i : Fin L // i.1 < j.1} => q i.1) ≤
              Submodule.span ℝ (Set.range q) := by
            apply Submodule.span_mono
            rintro _ ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩
          have hdecomp : x j = (prefixSpan x j).starProjection (x j) + ‖g j‖ • q j := by
            simp only [q, smul_smul, mul_inv_cancel₀ (hg_pos j).ne', one_smul, g, add_sub_cancel]
          rw [hdecomp]
          exact Submodule.add_mem _ (hle hpmem)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        have hortho_expand : ∀ v ∈ Submodule.span ℝ (Set.range q),
            v = ∑ i : Fin L, ⟪q i, v⟫_ℝ • q i := by
          intro v hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨m, rfl⟩
            simp_rw [hq_orth]
            simp
          · simp
          · intro u w _ _ hu hw
            simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
            rw [← hu, ← hw]
          · intro c u _ hu
            simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum]
            rw [← hu]
        exact hortho_expand (x j) hxj_mem
  let Q : Matrix (Fin d) (Fin L) ℝ := Matrix.of fun a j => q j a
  let R : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j => ⟪q i, x j⟫_ℝ
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin d, q i k * q j k = ⟪q i, q j⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hdot, hq_orth i j]
  · intro i j hij
    simp only [R, Matrix.of_apply]
    exact real_inner_comm (x j) (q i) ▸ hq_orth_prefix i (x j) (hx_mem_prefix hij)
  · intro j
    simp only [R, Matrix.of_apply]
    have hdecomp : x j = (prefixSpan x j).starProjection (x j) + g j :=
      (add_sub_cancel _ _).symm
    conv_lhs => rw [hdecomp]
    have horth0 : ⟪q j, (prefixSpan x j).starProjection (x j)⟫_ℝ = 0 :=
      real_inner_comm ((prefixSpan x j).starProjection (x j)) (q j) ▸
        hq_orth_prefix j ((prefixSpan x j).starProjection (x j)) (Submodule.coe_mem _)
    rw [inner_add_right, horth0, zero_add]
    simp only [q, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    have hgn : ‖g j‖ ≠ 0 := (hg_pos j).ne'
    change ‖g j‖⁻¹ * ‖g j‖ ^ 2 = ‖g j‖
    field_simp [hgn]
  · ext a j
    simp only [Matrix.mul_apply, Matrix.of_apply, Q, R]
    have hsum_apply : ∀ (s : Finset (Fin L)) (f : Fin L → EuclideanSpace ℝ (Fin d)),
        (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b s hb ih => simp
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v a) (hx_expand j.1 j rfl)
    rw [hx, hsum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_comm _ _

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- **Lemma A.4 (`lem:rli`, Lemma 34 of Marsden et al. 2022, `main.tex:1627-1638`)**:
given `1 ≤ L ≤ d`, `0 < δ ≤ 1`, and unit vectors `x_1, ..., x_L ∈ ℝ^d` satisfying
`‖proj_{span(x_1, ..., x_{i-1})}(x_i)‖₂ ≤ 1 - δ` for every `i`, there exists an orthonormal
matrix `U ∈ ℝ^{d × ⌊L/2⌋}` (`Uᵀ * U = 1`) such that for every `a ∈ ℝ^d` and `j : Fin (L / 2)`,
`|(Uᵀ a)_j| ≤ (d / δ) * max_{i < L} |⟨x_i, a⟩|`. -/
theorem rli_orthonormal_subspace {d L : ℕ} (hL : 1 ≤ L) (hLd : L ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (x : Fin L → EuclideanSpace ℝ (Fin d))
    (hunit : ∀ i : Fin L, ‖x i‖ = 1)
    (hproj : ∀ i : Fin L, ‖(prefixSpan x i).starProjection (x i)‖ ≤ 1 - δ) :
    ∃ U : Matrix (Fin d) (Fin (L / 2)) ℝ, Uᵀ * U = 1 ∧
      ∀ a : EuclideanSpace ℝ (Fin d), ∀ j : Fin (L / 2),
        |(Uᵀ *ᵥ a.ofLp) j| ≤
          ((d : ℝ) / δ) *
            Finset.univ.sup'
              (⟨⟨0, hL⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin L)).Nonempty)
              (fun i : Fin L => |⟪x i, a⟫_ℝ|) := by
  by_cases hr0 : L / 2 = 0
  · refine ⟨Matrix.of fun _ j => (Nat.not_lt_zero j.1 (hr0 ▸ j.2)).elim, ?_, ?_⟩
    · ext i; exact (Nat.not_lt_zero i.1 (hr0 ▸ i.2)).elim
    · intro _ j; exact (Nat.not_lt_zero j.1 (hr0 ▸ j.2)).elim
  · have hr_pos : 1 ≤ L / 2 := Nat.pos_of_ne_zero hr0
    set r := L / 2
    have hres_sq : ∀ j : Fin L, δ ≤ ‖x j - (prefixSpan x j).starProjection (x j)‖ ^ 2 := by
      intro j
      set p := (prefixSpan x j).starProjection (x j)
      set g := x j - p
      have hpyth : ‖p‖ ^ 2 + ‖g‖ ^ 2 = ‖x j‖ ^ 2 := by
        have hinner : ⟪p, g⟫_ℝ = 0 :=
          Submodule.sub_starProjection_mem_orthogonal (x j) p (Submodule.coe_mem _)
        have hsum : p + g = x j := add_sub_cancel p (x j)
        rw [← hsum, norm_add_sq_real, hinner, mul_zero, add_zero]
      have hp2 : ‖p‖ ^ 2 ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg p) (hproj j) 2
      rw [hunit j, one_pow] at hpyth
      nlinarith [sq_nonneg δ]
    have hres_pos : ∀ j : Fin L, 0 < ‖x j - (prefixSpan x j).starProjection (x j)‖ := fun j =>
      lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm (sq_pos_iff.mp (lt_of_lt_of_le hδ0 (hres_sq j))))
    obtain ⟨Q, R, hQ, hR_tri, hR_diag, hX_QR⟩ := gramSchmidt_triangular_factorization x hres_pos
    let X : Matrix (Fin d) (Fin L) ℝ := Matrix.of fun a j => x j a
    have hX_eq : X = Q * R := hX_QR
    have hdet_ge : δ ^ L ≤ (Xᵀ * X).det := by
      have hXX : Xᵀ * X = Rᵀ * R := by
        calc
          Xᵀ * X = (Q * R)ᵀ * (Q * R) := by rw [hX_eq]
          _ = Rᵀ * (Qᵀ * Q) * R := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Rᵀ * R := by rw [hQ, Matrix.mul_one]
      rw [hXX, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_of_isUpperTriangular hR_tri,
        ← Finset.prod_pow]
      calc
        δ ^ L = ∏ _j : Fin L, δ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ j : Fin L, R j j ^ 2 :=
          finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => hδ0.le)
            (fun j _ => by rw [hR_diag j]; exact hres_sq j)
    obtain ⟨Ufull, Vfull, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization (𝕜 := ℝ) X
    have hmin : min d L = L := Nat.min_eq_right hLd
    let σ : Fin L → ℝ := fun k => Matrix.OrderedSVD.singVal X (Fin.cast hmin.symm k)
    have hσ_nn : ∀ k : Fin L, 0 ≤ σ k := fun k => Matrix.OrderedSVD.singVal_nonneg X _
    have hσ_anti : Antitone σ := fun _ _ hab => Matrix.OrderedSVD.singVal_antitone X hab
    let Um : Matrix (Fin d) (Fin d) ℝ := Ufull
    let Vm : Matrix (Fin L) (Fin L) ℝ := Vfull
    have hUm_orth : Umᵀ * Um = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp Ufull.property
      simpa [Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hVm_orth : Vmᵀ * Vm = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp Vfull.property
      simpa [Vm, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    let D : Matrix (Fin d) (Fin L) ℝ :=
      Matrix.OrderedSVD.rectDiag d L (fun k => Matrix.OrderedSVD.singVal X k)
    have hX_svd : X = Um * D * Vmᵀ := by
      simpa [Um, Vm, D, Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
    have hD_gram : Dᵀ * D = Matrix.diagonal (fun k : Fin L => σ k ^ 2) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hi_lt : i.1 < d := Nat.lt_of_lt_of_le i.2 hLd
        rw [Finset.sum_eq_single (⟨i.1, hi_lt⟩ : Fin d)]
        · have hdiag_entry : D ⟨i.1, hi_lt⟩ i = σ i := by
            dsimp only [D, σ]
            rw [Matrix.OrderedSVD.rectDiag_apply_of_eq d L _ (i := ⟨i.1, hi_lt⟩) (j := i) rfl]
            rfl
          rw [hdiag_entry, sq]
        · intro a _ ha
          have hne : (a : ℕ) ≠ (i : ℕ) := fun h => ha (Fin.ext h)
          dsimp only [D]
          rw [Matrix.OrderedSVD.rectDiag_apply_of_ne d L _ hne, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro a _
        by_cases ha : (a : ℕ) = (i : ℕ)
        · have hne : (a : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext (ha.symm.trans h))
          dsimp only [D]
          rw [Matrix.OrderedSVD.rectDiag_apply_of_ne d L _ hne, mul_zero]
        · dsimp only [D]
          rw [Matrix.OrderedSVD.rectDiag_apply_of_ne d L _ ha, zero_mul]
    have hXX_svd : Xᵀ * X = Vm * Matrix.diagonal (fun k : Fin L => σ k ^ 2) * Vmᵀ := by
      calc
        Xᵀ * X = (Um * D * Vmᵀ)ᵀ * (Um * D * Vmᵀ) := by rw [hX_svd]
        _ = Vm * Dᵀ * (Umᵀ * Um) * D * Vmᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Vm * (Dᵀ * D) * Vmᵀ := by
              rw [hUm_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vm * Matrix.diagonal (fun k : Fin L => σ k ^ 2) * Vmᵀ := by rw [hD_gram]
    have hdet_eq : (Xᵀ * X).det = ∏ k : Fin L, σ k ^ 2 := by
      rw [hXX_svd, Matrix.det_mul, Matrix.det_mul, mul_comm (Vm.det * _), ← mul_assoc,
        ← Matrix.det_mul, hVm_orth, Matrix.det_one, one_mul, Matrix.det_diagonal]
    have htr_eq : ∑ k : Fin L, σ k ^ 2 = (L : ℝ) := by
      have h1 : Matrix.trace (Xᵀ * X) = ∑ k : Fin L, σ k ^ 2 := by
        rw [hXX_svd, Matrix.trace_mul_cycle, hVm_orth, Matrix.one_mul, Matrix.trace_diagonal]
      have h2 : Matrix.trace (Xᵀ * X) = (L : ℝ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          X, Matrix.of_apply]
        have hcol : ∀ j : Fin L, ∑ a : Fin d, x j a * x j a = 1 := fun j => by
          have hsq := hunit j
          have := EuclideanSpace.norm_sq_eq (x j)
          rw [hsq, one_pow] at this
          simpa [sq] using this.symm
        simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    have hr_lt_L : r - 1 < L := by omega
    let idx_r : Fin L := ⟨r - 1, hr_lt_L⟩
    let S₁ : Finset (Fin L) := Finset.univ.filter fun k : Fin L => k.1 < r
    let S₂ : Finset (Fin L) := Finset.univ.filter fun k : Fin L => r ≤ k.1
    have hS₁_card : S₁.card = r := by
      let emb : Fin r → Fin L := fun j => ⟨j.1, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Fin.ext (congrArg (Fin.val (n := L)) h)
      have hbij : S₁ = (Finset.univ : Finset (Fin r)).image emb := by
        ext k
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        exact ⟨fun hk => ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
      rw [hbij, Finset.card_image_of_injective _ hemb_inj]
      simp
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext k
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [lt_or_ge]
    have hS₂_card : S₂.card = L - r := by
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hS₁_card] at hadd
      omega
    have hprod_split : ∏ k : Fin L, σ k ^ 2 = (∏ k ∈ S₁, σ k ^ 2) * (∏ k ∈ S₂, σ k ^ 2) := by
      rw [← hunion, Finset.prod_union hdisj]
    have hS₁_prod : ∏ k ∈ S₁, σ k ^ 2 ≤ ((L : ℝ) / (r : ℝ)) ^ r := by
      have hr_real : (0 : ℝ) < r := by exact_mod_cast hr_pos
      have hamgm := Real.geom_mean_le_arith_mean_weighted S₁ (fun _ => (r : ℝ)⁻¹)
        (fun k => σ k ^ 2) (fun _ _ => inv_nonneg.mpr hr_real.le)
        (by rw [Finset.sum_const, hS₁_card, nsmul_eq_mul, mul_inv_cancel₀ hr_real.ne'])
        (fun k _ => sq_nonneg (σ k))
      rw [Real.finsetProd_rpow S₁ (fun k => σ k ^ 2) (fun k _ => sq_nonneg _) (r : ℝ)⁻¹] at hamgm
      have hsum_le : ∑ k ∈ S₁, (r : ℝ)⁻¹ * σ k ^ 2 ≤ (L : ℝ) / (r : ℝ) := by
        rw [← Finset.mul_sum, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hr_real.le
        calc
          ∑ k ∈ S₁, σ k ^ 2 ≤ ∑ k : Fin L, σ k ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg (σ k)
          _ = (L : ℝ) := htr_eq
      have hbase := hamgm.trans hsum_le
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.prod_nonneg fun k _ => sq_nonneg _) _) hbase hr_real.le
      rw [← Real.rpow_mul (Finset.prod_nonneg fun k _ => sq_nonneg _),
        inv_mul_cancel₀ hr_real.ne', Real.rpow_one, Real.rpow_natCast] at hpow
      exact hpow
    have hS₂_prod : ∏ k ∈ S₂, σ k ^ 2 ≤ (σ idx_r ^ 2) ^ (L - r) := by
      calc
        ∏ k ∈ S₂, σ k ^ 2 ≤ ∏ _k ∈ S₂, σ idx_r ^ 2 :=
          finset_prod_le_prod_of_nonneg S₂ (fun k _ => sq_nonneg (σ k)) fun k hk => by
            have hk' : r ≤ k.1 := (Finset.mem_filter.mp hk).2
            have hge : idx_r ≤ k := by change r - 1 ≤ k.1; omega
            exact pow_le_pow_left₀ (hσ_nn k) (hσ_anti hge) 2
        _ = (σ idx_r ^ 2) ^ (L - r) := by rw [Finset.prod_const, hS₂_card]
    have hkey : δ ^ L ≤ ((L : ℝ) / (r : ℝ)) ^ r * (σ idx_r ^ 2) ^ (L - r) := by
      calc
        δ ^ L ≤ (Xᵀ * X).det := hdet_ge
        _ = (∏ k ∈ S₁, σ k ^ 2) * (∏ k ∈ S₂, σ k ^ 2) := by rw [hdet_eq, hprod_split]
        _ ≤ ((L : ℝ) / (r : ℝ)) ^ r * (σ idx_r ^ 2) ^ (L - r) :=
          mul_le_mul hS₁_prod hS₂_prod (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hσ_lb : Real.sqrt L / ((d : ℝ) / δ) ≤ σ idx_r ∧ 0 < σ idx_r := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < L) hLd)
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
      by_cases hL2 : L = 2
      · have hr1 : r = 1 := by omega
        rw [hL2, hr1] at hkey
        norm_num at hkey
        have hσ_pos : 0 < σ idx_r := by
          by_contra h0
          have heq : σ idx_r = 0 := le_antisymm (not_lt.mp h0) (hσ_nn idx_r)
          rw [heq] at hkey; nlinarith [sq_pos_of_pos hδ0]
        refine ⟨?_, hσ_pos⟩
        have h2d : (2 : ℝ) ≤ d := by exact_mod_cast (hL2 ▸ hLd)
        have h1 : Real.sqrt L / ((d : ℝ) / δ) = Real.sqrt 2 * δ / d := by
          rw [hL2, Nat.cast_ofNat]; field_simp [hδ0.ne', hd_pos.ne']
        rw [h1]
        have hsq_le : (Real.sqrt 2 * δ / d) ^ 2 ≤ σ idx_r ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have h4 : (2 : ℝ) * δ ^ 2 / d ^ 2 ≤ δ ^ 2 / 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by norm_num : (0 : ℝ) < 2)]
            have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [h2d]
            nlinarith [sq_pos_of_pos hδ0, hd2]
          linarith
        nlinarith [hσ_nn idx_r, show (0 : ℝ) ≤ Real.sqrt 2 * δ / d by positivity]
      · have hL3 : 3 ≤ L := by omega
        have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (le_trans hL3 hLd)
        have hLr_pos : 1 ≤ L - r := by omega
        have hL_le_2Lr : L ≤ 2 * (L - r) := by omega
        have hr_le_Lr : r ≤ L - r := by omega
        have hLr_ratio : (L : ℝ) / (r : ℝ) ≤ 3 := by
          have hr_real : (0 : ℝ) < r := by exact_mod_cast hr_pos
          rw [div_le_iff₀ hr_real]
          have : L ≤ 3 * r := by omega
          exact_mod_cast this
        have hδ_pow : (δ ^ 2) ^ (L - r) ≤ δ ^ L := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hδ0.le hδ1 hL_le_2Lr
        have h3_pow : ((L : ℝ) / (r : ℝ)) ^ r ≤ 3 ^ (L - r) := by
          calc
            ((L : ℝ) / (r : ℝ)) ^ r ≤ (3 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hLr_ratio r
            _ ≤ (3 : ℝ) ^ (L - r) := pow_le_pow_right₀ (by norm_num) hr_le_Lr
        have hpow_le : (δ ^ 2) ^ (L - r) ≤ (3 * σ idx_r ^ 2) ^ (L - r) := by
          rw [mul_pow]
          exact hδ_pow.trans (hkey.trans (mul_le_mul_of_nonneg_right h3_pow (by positivity)))
        have hbase_le : δ ^ 2 ≤ 3 * σ idx_r ^ 2 := by
          by_contra hlt
          push Not at hlt
          have := pow_lt_pow_left₀ hlt (by positivity) (Nat.pos_iff_ne_zero.mp hLr_pos)
          linarith
        have hσ_pos : 0 < σ idx_r := by
          by_contra h0
          have heq : σ idx_r = 0 := le_antisymm (not_lt.mp h0) (hσ_nn idx_r)
          rw [heq] at hbase_le; nlinarith [sq_pos_of_pos hδ0]
        refine ⟨?_, hσ_pos⟩
        have hsq_le : (Real.sqrt L / ((d : ℝ) / δ)) ^ 2 ≤ σ idx_r ^ 2 := by
          have hrew : (Real.sqrt L / ((d : ℝ) / δ)) ^ 2 = (L : ℝ) * δ ^ 2 / (d : ℝ) ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt hL_pos.le]
            field_simp [hδ0.ne', hd_pos.ne']
          rw [hrew]
          have h3L_le : 3 * (L : ℝ) ≤ (d : ℝ) ^ 2 := by
            have hLd_r : (L : ℝ) ≤ d := by exact_mod_cast hLd
            nlinarith [hd3, hLd_r]
          have hfrac : (L : ℝ) * δ ^ 2 / (d : ℝ) ^ 2 ≤ δ ^ 2 / 3 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by norm_num : (0 : ℝ) < 3)]
            have hmul := mul_le_mul_of_nonneg_right h3L_le (sq_nonneg δ)
            linarith
          linarith
        exact (sq_le_sq₀ (by positivity) (hσ_nn idx_r)).mp hsq_le
    let U : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => Um i ⟨j.1, by omega⟩
    refine ⟨U, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ =>
        M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) hUm_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.mk.injEq] at h
      simpa [Fin.ext_iff] using h
    · intro a j
      let jL : Fin L := ⟨j.1, by omega⟩
      have hj_le : jL ≤ idx_r := by change j.1 ≤ r - 1; omega
      have hσj_ge : σ idx_r ≤ σ jL := hσ_anti hj_le
      have hσj_pos : 0 < σ jL := lt_of_lt_of_le hσ_lb.2 hσj_ge
      let vcol : EuclideanSpace ℝ (Fin L) :=
        (EuclideanSpace.equiv (Fin L) ℝ).symm (fun k => Vm k jL)
      have hvcol_norm : ‖vcol‖ = 1 := by
        have hsq : ‖vcol‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h := congrArg (fun M : Matrix (Fin L) (Fin L) ℝ => M jL jL) hVm_orth
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
          simpa [vcol, sq] using h
        nlinarith [norm_nonneg vcol]
      have hXv : ∀ i : Fin d, (X *ᵥ fun k => Vm k jL) i = σ jL * U i j := by
        intro i
        have hmul : X * Vm = Um * D := by
          rw [hX_svd, Matrix.mul_assoc, hVm_orth, Matrix.mul_one]
        have hentry := congrArg (fun M : Matrix (Fin d) (Fin L) ℝ => M i jL) hmul
        simp only [Matrix.mul_apply] at hentry
        change ∑ k : Fin L, X i k * Vm k jL = σ jL * U i j
        rw [hentry]
        have hj_lt_d : jL.1 < d := by omega
        rw [Finset.sum_eq_single (⟨jL.1, hj_lt_d⟩ : Fin d)]
        · have hdiag : D ⟨jL.1, hj_lt_d⟩ jL = σ jL := by
            dsimp only [D, σ]
            rw [Matrix.OrderedSVD.rectDiag_apply_of_eq d L _ (i := ⟨jL.1, hj_lt_d⟩) (j := jL) rfl]
            rfl
          rw [hdiag, mul_comm]
          rfl
        · intro k _ hk
          have hne : (k : ℕ) ≠ (jL : ℕ) := fun h => hk (Fin.ext h)
          dsimp only [D]
          rw [Matrix.OrderedSVD.rectDiag_apply_of_ne d L _ hne, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hinner_eq : σ jL * (Uᵀ *ᵥ a.ofLp) j =
          ⟪vcol, (EuclideanSpace.equiv (Fin L) ℝ).symm (Xᵀ *ᵥ a.ofLp)⟫_ℝ := by
        have h1 : σ jL * (Uᵀ *ᵥ a.ofLp) j =
            ∑ i : Fin d, (X *ᵥ fun k => Vm k jL) i * a.ofLp i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := hXv i
          simp only [Matrix.mulVec, dotProduct] at hi
          rw [hi]; ring
        rw [h1]
        have h2 : ∑ i : Fin d, (X *ᵥ fun k => Vm k jL) i * a.ofLp i =
            ∑ k : Fin L, Vm k jL * (Xᵀ *ᵥ a.ofLp) k := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        rw [h2]
        simp only [vcol, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hcs : |σ jL * (Uᵀ *ᵥ a.ofLp) j| ≤
          ‖(EuclideanSpace.equiv (Fin L) ℝ).symm (Xᵀ *ᵥ a.ofLp)‖ := by
        rw [hinner_eq]
        have h := abs_real_inner_le_norm vcol
          ((EuclideanSpace.equiv (Fin L) ℝ).symm (Xᵀ *ᵥ a.ofLp))
        rwa [hvcol_norm, one_mul] at h
      set M : ℝ := Finset.univ.sup'
        (⟨⟨0, hL⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin L)).Nonempty)
        (fun i : Fin L => |⟪x i, a⟫_ℝ|)
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin L => |⟪x i, a⟫_ℝ|) (Finset.mem_univ ⟨0, hL⟩))
      have hXTa_le : ‖(EuclideanSpace.equiv (Fin L) ℝ).symm (Xᵀ *ᵥ a.ofLp)‖ ≤
          Real.sqrt L * M := by
        have hsq : ‖(EuclideanSpace.equiv (Fin L) ℝ).symm (Xᵀ *ᵥ a.ofLp)‖ ^ 2 ≤
            (Real.sqrt L * M) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
          have hentry : ∀ k : Fin L, ‖(Xᵀ *ᵥ a.ofLp) k‖ ^ 2 ≤ M ^ 2 := fun k => by
            rw [Real.norm_eq_abs]
            have heq : (Xᵀ *ᵥ a.ofLp) k = ⟪x k, a⟫_ℝ := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, Matrix.of_apply,
                PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [heq]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (Finset.le_sup' (fun i : Fin L => |⟪x i, a⟫_ℝ|) (Finset.mem_univ k)) 2
          calc
            ∑ k : Fin L, ‖(Xᵀ *ᵥ a.ofLp) k‖ ^ 2 ≤ ∑ _k : Fin L, M ^ 2 :=
              Finset.sum_le_sum fun k _ => hentry k
            _ = (L : ℝ) * M ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg L) hM_nn)).mp hsq
      rw [abs_mul, abs_of_pos hσj_pos] at hcs
      have hstep : |(Uᵀ *ᵥ a.ofLp) j| ≤ (Real.sqrt L / σ jL) * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσj_pos, mul_comm]
        exact hcs.trans hXTa_le
      have hratio : Real.sqrt L / σ jL ≤ (d : ℝ) / δ := by
        have h1 : Real.sqrt L / σ jL ≤ Real.sqrt L / σ idx_r :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg L) hσ_lb.2 hσj_ge
        have hdδ_pos : 0 < (d : ℝ) / δ := div_pos
          (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < L) hLd)) hδ0
        have h2 : Real.sqrt L / σ idx_r ≤ (d : ℝ) / δ := by
          rw [div_le_iff₀ hσ_lb.2]
          have := (div_le_iff₀ hdδ_pos).mp hσ_lb.1
          linarith
        exact h1.trans h2
      exact hstep.trans (mul_le_mul_of_nonneg_right hratio hM_nn)

end Papers.arxiv_2306_12534
