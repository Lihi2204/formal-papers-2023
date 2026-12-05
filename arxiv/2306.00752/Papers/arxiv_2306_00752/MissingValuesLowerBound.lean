module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Grassmannian.MetricEntropy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2306_00752.ContaminatedLowerBound
public import Papers.arxiv_2306_00752.Defs
public import Papers.arxiv_2306_00752.TechnicalLemmas

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Missing-Values and Cell-Wise Contaminated Covariance Estimation Minimax Lower Bounds

This module formalizes the missing-values and combined cell-wise contamination minimax lower bounds
of Lounici and Pacreau (`arXiv:2306.00752v1`) under standard Lean axioms:

1. **Proposition 2 (`\label{prop:entropy}`)**: paper-facing wrappers around Pajor's local
   Grassmannian packing theorem (`grassmannian_local_packing`) and the volumetric impossibility
   counterexample (`not_grassmannian_bounded_diam_unbounded_card`).
2. **Appendix H.2 (`\label{proof:determinant}`)**: two-sided Cauchy eigenvalue-interlacing
   determinant bounds for principal submatrices of spiked covariances `1 + γ • P`
   (`spiked_submatrix_det_bounds`) and the expected log-determinant bound under independent
   Bernoulli missingness (`expected_neg_log_det_spiked_submatrix_le`).
3. **Appendix G.2 (`main.tex:1187-1259`)**: centered Gaussian observation laws under MAR and MCAR
   missingness (`marGaussianLaw`, `marGaussianSampleLaw`, `mcarGaussianSampleLaw`), exact
   mask-averaged KL decomposition via joint convexity and multivariate Gaussian relative entropy
   (`klDiv_marGaussianSampleLaw_le`), and finite-hypothesis Fano (`fano_exists_max_prob_ge`).

## Main declarations

* `Papers.«arxiv-2306.00752».grassmannian_local_packing`
* `Papers.«arxiv-2306.00752».not_grassmannian_bounded_diam_unbounded_card`
* `Papers.«arxiv-2306.00752».spiked_submatrix_det_bounds`
* `Papers.«arxiv-2306.00752».maskWeight`, `maskFinset`, `maskVec`
* `Papers.«arxiv-2306.00752».expected_neg_log_det_spiked_submatrix_le`
* `Papers.«arxiv-2306.00752».marGaussianLaw`, `marGaussianSampleLaw`, `mcarGaussianSampleLaw`
* `Papers.«arxiv-2306.00752».klDiv_marGaussianSampleLaw_le`, `fano_exists_max_prob_ge`

## Source correspondence

From `main.tex`:
* `\label{prop:entropy}`: `grassmannian_local_packing`,
  `not_grassmannian_bounded_diam_unbounded_card`.
* Appendix H.2 (`\label{proof:determinant}`): `spiked_submatrix_det_bounds`,
  `expected_neg_log_det_spiked_submatrix_le`.
* Appendix G.2 (`main.tex:1187-1259`): `marGaussianLaw`, `marGaussianSampleLaw`,
  `mcarGaussianSampleLaw`, `klDiv_marGaussianSampleLaw_le`, `fano_exists_max_prob_ge`.

## Formalization notes

* **Proposition 2 (`\label{prop:entropy}`)**: Pajor's local Grassmannian packing has fixed
  cardinality `2 ^ (r * (p - r))` at scale `ε ∈ (0, 1]` (`grassmannian_local_packing`);
  simultaneous unbounded cardinality `⌊c̄ / ε⌋` and diameter `ε / c̄` is impossible
  (`not_grassmannian_bounded_diam_unbounded_card`).
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Grassmannian packing wrappers (Proposition 2) -/

section GrassmannianPacking

/-- **Proposition 2 (`\label{prop:entropy}`, repaired local form)**: Pajor's local Grassmannian
packing on `G_r(ℝ^p)` for `1 ≤ r`, `2 * r ≤ p`, and `ε ∈ (0, 1]`, yielding a finite set `U` of
rank-`r` orthogonal projections containing `Matrix.graphProj hrp 0` with `2 ^ (r * (p - r)) ≤ |U|`
and two-sided Frobenius separation `c₁ * ε * √r ≤ ‖P - Q‖_F ≤ c₂ * ε * √r`. -/
theorem grassmannian_local_packing :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (r p : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ p) (ε : ℝ),
        ε ∈ Set.Ioc (0 : ℝ) 1 →
        ∃ U : Finset (Matrix (Fin p) (Fin p) ℝ),
          Matrix.graphProj (by omega : r ≤ p) 0 ∈ U ∧
          (∀ P ∈ U, Matrix.IsRankROrthProj r P) ∧
          2 ^ (r * (p - r)) ≤ U.card ∧
          (∀ P ∈ U, ∀ Q ∈ U, P ≠ Q →
            open scoped Matrix.Norms.Frobenius in
            c₁ * ε * √(r : ℝ) ≤ ‖P - Q‖ ∧ ‖P - Q‖ ≤ c₂ * ε * √(r : ℝ)) :=
  Matrix.exists_grassmannian_local_packing

/-- **Volumetric impossibility counterexample for Proposition 2**: for every `c_bar > 0`, no family
on `M_2(ℝ)` can simultaneously satisfy `⌊c_bar / ε⌋ ≤ |U|` and
`c_bar * ε ≤ ‖P - Q‖_F ≤ ε / c_bar` for all `ε > 0`. -/
theorem not_grassmannian_bounded_diam_unbounded_card (c_bar : ℝ) (hc : 0 < c_bar) :
    ¬ (∀ ε : ℝ, 0 < ε →
      ∃ U : Finset (Matrix (Fin 2) (Fin 2) ℝ),
        ⌊c_bar / ε⌋₊ ≤ U.card ∧
        (∀ P ∈ U, ∀ Q ∈ U, P ≠ Q →
          open scoped Matrix.Norms.Frobenius in
          c_bar * ε ≤ ‖P - Q‖ ∧ ‖P - Q‖ ≤ ε / c_bar)) :=
  Matrix.not_exists_grassmannian_bounded_diam_unbounded_card c_bar hc

end GrassmannianPacking

/-! ### Section 2: Principal-minor determinant interlacing bounds (Appendix E.2) -/

section DeterminantInterlacing

private lemma det_eq_prod_eigenvaluesInc {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    A.det = ∏ i : Fin (Fintype.card m), hA.eigenvaluesInc i := by
  have hdet := hA.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hms : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h3 := hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h3
  have heq : (∏ i : m, hA.eigenvalues i) = ∏ i : Fin (Fintype.card m), hA.eigenvalues₀ i := by
    change (Multiset.map hA.eigenvalues Finset.univ.val).prod =
      (Multiset.map hA.eigenvalues₀ Finset.univ.val).prod
    rw [hms]
  rw [hdet, heq]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by
    simp [Matrix.IsHermitian.eigenvaluesInc_def]

private lemma sum_eigenvaluesInc_eq_trace {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card m), hA.eigenvaluesInc i = A.trace := by
  have htr := hA.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  have hms : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h3 := hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h3
  have heq : (∑ i : Fin (Fintype.card m), hA.eigenvalues₀ i) = ∑ i : m, hA.eigenvalues i := by
    change (Multiset.map hA.eigenvalues₀ Finset.univ.val).sum =
      (Multiset.map hA.eigenvalues Finset.univ.val).sum
    rw [hms]
  rw [htr, ← heq]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [Matrix.IsHermitian.eigenvaluesInc_def]

private lemma isHermitian_one_add_smul_of_isRankROrthProj {p r : ℕ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : Matrix.IsRankROrthProj r P) (γ : ℝ) :
    (1 + γ • P).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact Matrix.isSymm_one.add (hP.1.smul γ)

private lemma posDef_one_add_smul_of_isRankROrthProj {p r : ℕ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : Matrix.IsRankROrthProj r P) {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 + γ • P).PosDef := by
  have hP_psd : P.PosSemidef := by
    have hPP : Pᴴ * P = P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1.eq, hP.2.1]
    rw [← hPP]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  exact Matrix.PosDef.one.add_posSemidef (hP_psd.smul hγ)

private lemma eigenvaluesInc_one_add_smul_proj {p r : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : Matrix.IsRankROrthProj r P) {γ : ℝ} (hγ : 0 < γ)
    (hS : (1 + γ • P).IsHermitian) (i : Fin (Fintype.card (Fin p))) :
    hS.eigenvaluesInc i = if i.1 < p - r then 1 else 1 + γ := by
  have hPH : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP.1
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hPH
  set w := (hT.eigenvectorBasis finrank_euclideanSpace)
  have heig_bool : ∀ j : Fin (Fintype.card (Fin p)),
      hPH.eigenvaluesInc j = 0 ∨ hPH.eigenvaluesInc j = 1 := by
    intro j
    have hPk : P.toEuclideanLin (w j.rev) = hPH.eigenvalues₀ j.rev • w j.rev :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace j.rev
    have hsq : P.toEuclideanLin (P.toEuclideanLin (w j.rev)) = P.toEuclideanLin (w j.rev) := by
      ext k
      change (P *ᵥ (P *ᵥ (w j.rev : Fin p → ℝ))) k = (P *ᵥ (w j.rev : Fin p → ℝ)) k
      rw [Matrix.mulVec_mulVec, hP.2.1]
    rw [hPk, map_smul, hPk, smul_smul] at hsq
    have hne : w j.rev ≠ 0 := by
      intro h0
      have hnorm := w.orthonormal.1 j.rev
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hlam : hPH.eigenvalues₀ j.rev * hPH.eigenvalues₀ j.rev = hPH.eigenvalues₀ j.rev := by
      by_contra hneq
      apply hne
      have hsub : (hPH.eigenvalues₀ j.rev * hPH.eigenvalues₀ j.rev -
          hPH.eigenvalues₀ j.rev) • w j.rev = 0 := by
        rw [sub_smul, hsq, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hneq)
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    rcases mul_eq_zero.mp (show hPH.eigenvalues₀ j.rev * (hPH.eigenvalues₀ j.rev - 1) = 0 by
        linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsum_P : ∑ j : Fin (Fintype.card (Fin p)), hPH.eigenvaluesInc j = r := by
    rw [sum_eigenvaluesInc_eq_trace hPH, hP.2.2]
  have hcount : #{j : Fin (Fintype.card (Fin p)) | hPH.eigenvaluesInc j = 1} = r := by
    have hsum1 : ∑ j : Fin (Fintype.card (Fin p)), hPH.eigenvaluesInc j =
        (#{j : Fin (Fintype.card (Fin p)) | hPH.eigenvaluesInc j = 1} : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (Fintype.card (Fin p)) ↦ hPH.eigenvaluesInc j = 1)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ hPH.eigenvaluesInc j = 1),
          hPH.eigenvaluesInc j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ (heig_bool j).resolve_right (Finset.mem_filter.mp hj).2
      rw [hz, add_zero]
      calc ∑ j ∈ Finset.univ.filter (fun j ↦ hPH.eigenvaluesInc j = 1), hPH.eigenvaluesInc j
          = ∑ _j ∈ Finset.univ.filter (fun j ↦ hPH.eigenvaluesInc j = 1), (1 : ℝ) :=
            Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ = _ := by simp
    exact_mod_cast (hsum1.symm.trans hsum_P)
  have hrp : r ≤ p := by
    have hle := Finset.card_filter_le Finset.univ
      (fun j : Fin (Fintype.card (Fin p)) ↦ hPH.eigenvaluesInc j = 1)
    rw [hcount, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  have hP_eig : ∀ j : Fin (Fintype.card (Fin p)),
      hPH.eigenvaluesInc j = if j.1 < p - r then 0 else 1 := by
    intro j
    by_cases hj : j.1 < p - r
    · simp only [hj, ↓reduceIte]
      by_contra hne0
      have h1 : hPH.eigenvaluesInc j = 1 := (heig_bool j).resolve_left hne0
      have hsub : Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ hPH.eigenvaluesInc k = 1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hle := hPH.eigenvaluesInc_mono (show j ≤ k from hk)
        rcases heig_bool k with h0 | h1k
        · linarith
        · exact h1k
      have hcard_le := Finset.card_le_card hsub
      rw [hcount] at hcard_le
      have hcard_ge : p - j.1 ≤
          #(Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ j.1 ≤ k.1)) := by
        have hbij : Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ j.1 ≤ k.1) =
            (Finset.Ico j.1 p).attach.image
              (fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; simp [this]⟩) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          constructor
          · intro hjk; exact ⟨k.1, ⟨hjk, by simpa using k.2⟩, rfl⟩
          · rintro ⟨a, ⟨hja, _⟩, rfl⟩; exact hja
        rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Ico]
      omega
    · simp only [hj, ↓reduceIte]
      by_contra hne1
      have h0 : hPH.eigenvaluesInc j = 0 := (heig_bool j).resolve_right hne1
      have hsub : Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ hPH.eigenvaluesInc k = 1)
          ⊆ Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ j.1 < k.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hkj
        have hle := hPH.eigenvaluesInc_mono (show k ≤ j from Nat.le_of_not_lt hkj)
        linarith
      have hcard_le := Finset.card_le_card hsub
      rw [hcount] at hcard_le
      have hcard_ub : #(Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ j.1 < k.1)) ≤
          p - (j.1 + 1) := by
        have hbij : Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ j.1 < k.1) =
            (Finset.Ico (j.1 + 1) p).attach.image
              (fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; simp [this]⟩) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          constructor
          · intro hjk; exact ⟨k.1, ⟨by omega, by simpa using k.2⟩, rfl⟩
          · rintro ⟨a, ⟨hja, _⟩, rfl⟩; change j.1 < a; omega
        rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Ico]
      have hjlt : j.1 < p := by simpa using j.2
      omega
  set μ : Fin (Fintype.card (Fin p)) → ℝ := fun k ↦ 1 + γ * hPH.eigenvalues₀ k
  have hw : ∀ k : Fin (Fintype.card (Fin p)),
      (1 + γ • P).toEuclideanLin (w k) = (μ k : ℝ) • w k := fun k ↦ by
    have hPk : P.toEuclideanLin (w k) = hPH.eigenvalues₀ k • w k :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace k
    have h1k : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (w k) = w k := by
      ext j; simp
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1k, hPk, smul_smul,
      add_smul, one_smul]
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    dsimp only [μ]
    linarith [mul_le_mul_of_nonneg_left (hPH.eigenvalues₀_antitone hab) hγ.le]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS) finrank_euclideanSpace w hμ_anti hw
  have hSi : hS.eigenvaluesInc i = 1 + γ * hPH.eigenvaluesInc i := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    simpa [Matrix.IsHermitian.eigenvalues₀, μ] using congrFun heq i.rev
  rw [hSi, hP_eig i]
  split_ifs <;> ring

/-- **Appendix H.2 two-sided principal-minor determinant bounds** (`\label{proof:determinant}`,
`main.tex:1394`): for any rank-`r` orthogonal projection `P`, `γ > 0`, and coordinate subset
`J : Finset (Fin p)`, Cauchy interlacing gives
`(1 + γ) ^ (r + J.card - p) ≤ det ((1 + γ • P)_J) ≤ (1 + γ) ^ min r J.card`. -/
theorem spiked_submatrix_det_bounds {p r : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : Matrix.IsRankROrthProj r P) {γ : ℝ} (hγ : 0 < γ) (J : Finset (Fin p)) :
    (1 + γ) ^ (r + J.card - p) ≤
        ((1 + γ • P).submatrix (fun i : J ↦ (i : Fin p)) (fun i : J ↦ (i : Fin p))).det ∧
      ((1 + γ • P).submatrix (fun i : J ↦ (i : Fin p)) (fun i : J ↦ (i : Fin p))).det ≤
        (1 + γ) ^ min r J.card := by
  have hS : (1 + γ • P).IsHermitian := isHermitian_one_add_smul_of_isRankROrthProj hP γ
  let f : J ↪ Fin p := ⟨Subtype.val, Subtype.val_injective⟩
  have hSJ : ((1 + γ • P).submatrix f f).IsHermitian := hS.submatrix f
  have hint := Matrix.Interlaces.submatrix hS f
  have h1γ_ge : (1 : ℝ) ≤ 1 + γ := by linarith
  have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
  have hcardp : Fintype.card (Fin p) = p := Fintype.card_fin p
  have hJlep : J.card ≤ p := by simpa [hcardJ, hcardp] using hint.card_le
  have hdet_eq : ((1 + γ • P).submatrix f f).det =
      ∏ i : Fin (Fintype.card J), hSJ.eigenvaluesInc i := det_eq_prod_eigenvaluesInc hSJ
  rw [show ((1 + γ • P).submatrix (fun i : J ↦ (i : Fin p)) (fun i : J ↦ (i : Fin p))) =
    (1 + γ • P).submatrix f f by rfl, hdet_eq]
  have heig_lo : ∀ i : Fin (Fintype.card J),
      (if i.1 < p - r then (1 : ℝ) else 1 + γ) ≤ hSJ.eigenvaluesInc i := fun i ↦ by
    have h1 := hint.le_eigenvaluesInc i
    rw [eigenvaluesInc_one_add_smul_proj hP hγ hS] at h1
    simpa only [Fin.val_castLE] using h1
  have heig_hi : ∀ i : Fin (Fintype.card J),
      hSJ.eigenvaluesInc i ≤ (if i.1 + (p - J.card) < p - r then (1 : ℝ) else 1 + γ) := fun i ↦ by
    have h2 := hint.eigenvaluesInc_le i
    rw [eigenvaluesInc_one_add_smul_proj hP hγ hS] at h2
    simpa only [hcardp, hcardJ] using h2
  have heig_nonneg : ∀ i : Fin (Fintype.card J), 0 ≤ hSJ.eigenvaluesInc i := fun i ↦
    (by split_ifs <;> linarith : (0 : ℝ) ≤ if i.1 < p - r then 1 else 1 + γ).trans (heig_lo i)
  constructor
  · have hprod_lo : (∏ i : Fin (Fintype.card J), (if i.1 < p - r then (1 : ℝ) else 1 + γ)) ≤
        ∏ i : Fin (Fintype.card J), hSJ.eigenvaluesInc i :=
      Finset.prod_le_prod₀ (fun i _ ↦ by split_ifs <;> linarith) fun i _ ↦ heig_lo i
    refine le_trans ?_ hprod_lo
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcard_eq : #{i : Fin (Fintype.card J) | ¬ i.1 < p - r} = r + J.card - p := by
      have hbij : Finset.univ.filter (fun i : Fin (Fintype.card J) ↦ ¬ i.1 < p - r) =
          (Finset.Ico (p - r) J.card).attach.image
            (fun x ↦ ⟨x.1, by rw [hcardJ]; exact (Finset.mem_Ico.mp x.2).2⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hi; exact ⟨i.1, ⟨Nat.le_of_not_lt hi, hcardJ ▸ i.2⟩, rfl⟩
        · rintro ⟨a, ⟨ha, _⟩, rfl⟩; change ¬ a < p - r; omega
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
      have hrp : r ≤ p := by
        have hpos : ∀ i : Fin (Fintype.card (Fin p)), hS.eigenvaluesInc i ≤ 1 + γ := fun i ↦ by
          rw [eigenvaluesInc_one_add_smul_proj hP hγ hS]; split_ifs <;> linarith
        have htrS : (1 + γ • P).trace = p + γ * r := by
          rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, hP.2.2,
            smul_eq_mul]
        have htr_le : (1 + γ • P).trace ≤ (p : ℝ) * (1 + γ) := by
          rw [← sum_eigenvaluesInc_eq_trace hS]
          exact (Finset.sum_le_sum fun i _ ↦ hpos i).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul])
        have hle_real : (r : ℝ) ≤ p := by nlinarith
        exact_mod_cast hle_real
      omega
    rw [hcard_eq]
  · have hprod_hi : (∏ i : Fin (Fintype.card J), hSJ.eigenvaluesInc i) ≤
        ∏ i : Fin (Fintype.card J), (if i.1 + (p - J.card) < p - r then (1 : ℝ) else 1 + γ) :=
      Finset.prod_le_prod₀ (fun i _ ↦ heig_nonneg i) fun i _ ↦ heig_hi i
    refine hprod_hi.trans ?_
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcard_le : #{i : Fin (Fintype.card J) | ¬ i.1 + (p - J.card) < p - r} ≤ min r J.card := by
      have hbij : Finset.univ.filter
            (fun i : Fin (Fintype.card J) ↦ ¬ i.1 + (p - J.card) < p - r) =
          (Finset.Ico (J.card - r) J.card).attach.image
            (fun x ↦ ⟨x.1, by rw [hcardJ]; exact (Finset.mem_Ico.mp x.2).2⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hi; exact ⟨i.1, ⟨by omega, hcardJ ▸ i.2⟩, rfl⟩
        · rintro ⟨a, ⟨ha, haJ⟩, rfl⟩; change ¬ a + (p - J.card) < p - r; omega
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
      omega
    exact pow_le_pow_right₀ h1γ_ge hcard_le

/-- Probability mass weight of a coordinate mask `b : Fin p → Bool` under independent Bernoulli
observation probabilities `δ : Fin p → ℝ`. -/
def maskWeight {p : ℕ} (δ : Fin p → ℝ) (b : Fin p → Bool) : ℝ :=
  ∏ j : Fin p, if b j then δ j else 1 - δ j

lemma maskWeight_def {p : ℕ} (δ : Fin p → ℝ) (b : Fin p → Bool) :
    maskWeight δ b = ∏ j : Fin p, if b j then δ j else 1 - δ j := by rfl

/-- Kept coordinate subset `J(b) = {j | b j = true}` associated with a boolean mask `b`. -/
def maskFinset {p : ℕ} (b : Fin p → Bool) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ b j = true

lemma maskFinset_def {p : ℕ} (b : Fin p → Bool) :
    maskFinset b = Finset.univ.filter fun j ↦ b j = true := by rfl

@[simp, grind =] lemma mem_maskFinset {p : ℕ} (b : Fin p → Bool) (j : Fin p) :
    j ∈ maskFinset b ↔ b j = true := by simp [maskFinset_def]

lemma maskWeight_nonneg {p : ℕ} {δ : Fin p → ℝ} (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin p → Bool) : 0 ≤ maskWeight δ b := by
  rw [maskWeight_def]
  exact Finset.prod_nonneg fun j _ ↦ by
    cases b j <;> simp [(hδ j).1, sub_nonneg.mpr (hδ j).2]

lemma sum_maskWeight {p : ℕ} (δ : Fin p → ℝ) :
    ∑ b : Fin p → Bool, maskWeight δ b = 1 := by
  simp_rw [maskWeight_def]
  rw [← Fintype.prod_sum fun j : Fin p ↦ fun t : Bool ↦ if t then δ j else 1 - δ j]
  exact Finset.prod_eq_one fun j _ ↦ by simp

private lemma sum_maskWeight_indicator {p : ℕ} (δ : Fin p → ℝ) (j : Fin p) :
    ∑ b : Fin p → Bool, maskWeight δ b * (if b j then (1 : ℝ) else 0) = δ j := by
  have hterm : ∀ b : Fin p → Bool,
      maskWeight δ b * (if b j then (1 : ℝ) else 0) =
        ∏ k : Fin p, if k = j then (if b k then δ k else 0)
          else (if b k then δ k else 1 - δ k) := fun b ↦ by
    rw [maskWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hprod : ∏ k ∈ Finset.univ.erase j,
        (if k = j then (if b k then δ k else 0) else (if b k then δ k else 1 - δ k)) =
        ∏ k ∈ Finset.univ.erase j, (if b k then δ k else 1 - δ k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [hprod]
    cases b j <;> simp [mul_comm, mul_left_comm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun k : Fin p ↦ fun t : Bool ↦
    if k = j then (if t then δ k else 0) else (if t then δ k else 1 - δ k)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ k ∈ Finset.univ.erase j,
      ∑ t : Bool, (if k = j then (if t then δ k else 0) else (if t then δ k else 1 - δ k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hrest, mul_one]; simp

private lemma sum_maskWeight_indicator_mul {p : ℕ} (δ : Fin p → ℝ) {j k : Fin p} (hjk : j ≠ k) :
    ∑ b : Fin p → Bool,
        maskWeight δ b * ((if b j then (1 : ℝ) else 0) * (if b k then 1 else 0)) =
      δ j * δ k := by
  have hterm : ∀ b : Fin p → Bool,
      maskWeight δ b * ((if b j then (1 : ℝ) else 0) * (if b k then 1 else 0)) =
        ∏ m : Fin p, if m = j ∨ m = k then (if b m then δ m else 0)
          else (if b m then δ m else 1 - δ m) := fun b ↦ by
    rw [maskWeight_def]
    have h1 := (Finset.mul_prod_erase Finset.univ (fun m ↦ if b m then δ m else 1 - δ m)
      (Finset.mem_univ j)).symm
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    have h2 := (Finset.mul_prod_erase (Finset.univ.erase j) (fun m ↦ if b m then δ m else 1 - δ m)
      hk_mem).symm
    rw [h1, h2]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    have hprod : ∏ m ∈ (Finset.univ.erase j).erase k,
        (if m = j ∨ m = k then (if b m then δ m else 0) else (if b m then δ m else 1 - δ m)) =
        ∏ m ∈ (Finset.univ.erase j).erase k, (if b m then δ m else 1 - δ m) :=
      Finset.prod_congr rfl fun m hm ↦ by
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [hmj, hmk]
    rw [hprod]
    cases b j <;> cases b k <;> simp [hjk.symm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun m : Fin p ↦ fun t : Bool ↦
    if m = j ∨ m = k then (if t then δ m else 0) else (if t then δ m else 1 - δ m))]
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
  have hrest : ∏ m ∈ (Finset.univ.erase j).erase k,
      ∑ t : Bool, (if m = j ∨ m = k then (if t then δ m else 0)
        else (if t then δ m else 1 - δ m)) = 1 :=
    Finset.prod_eq_one fun m hm ↦ by
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      simp [hmj, hmk]
  rw [hrest, mul_one]; simp [hjk.symm]

/-- **Expected log-determinant bound (Appendix H.2, `main.tex:1404-1409`)**: for a rank-`r`
orthogonal projection `P`, reference top-left projection `P₀ = Matrix.graphProj hrp 0`, `γ > 0`,
and independent `Bernoulli(δ)` mask (`δ ∈ (0, 1]`),
`- E_b[log (det (Σ_P^(b)) / det (Σ_{P₀}^(b)))] ≤ r * δ * log (1 + γ) ≤ r * δ * γ`. -/
theorem expected_neg_log_det_spiked_submatrix_le {p r : ℕ} (hrp : r ≤ p)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : Matrix.IsRankROrthProj r P) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    let P₀ := Matrix.graphProj hrp 0
    (-(∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
        Real.log (((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p))).det /
          ((1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p))).det)) ≤
        (r : ℝ) * δ * Real.log (1 + γ)) ∧
      (r : ℝ) * δ * Real.log (1 + γ) ≤ (r : ℝ) * δ * γ := by
  intro P₀
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith)
  have hP₀ : Matrix.IsRankROrthProj r P₀ := Matrix.isRankROrthProj_graphProj hrp 0
  have hP₀_diag : P₀ = Matrix.diagonal (fun i : Fin p ↦ if i.1 < r then (1 : ℝ) else 0) :=
    Matrix.graphProj_zero hrp
  have hdet_P₀ : ∀ b : Fin p → Bool,
      ((1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).det =
      ∏ i : maskFinset b, (if (i : Fin p).1 < r then 1 + γ else 1) := fun b ↦ by
    have hsub : (1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p)) =
        Matrix.diagonal fun i : maskFinset b ↦ if (i : Fin p).1 < r then 1 + γ else 1 := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP₀_diag]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]; split_ifs <;> ring
      · have hne : (i : Fin p) ≠ (j : Fin p) := fun h ↦ hij (Subtype.ext h)
        simp [Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne,
          Matrix.diagonal_apply_ne _ hij]
    rw [hsub, Matrix.det_diagonal]
  have hterm_le : ∀ b : Fin p → Bool,
      -Real.log (((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p))).det /
        ((1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p))).det) ≤
      (∑ j : Fin p, if j.1 < r then (if b j then (1 : ℝ) else 0) else 0) * Real.log (1 + γ) := by
    intro b
    have hdetP_ge : (1 : ℝ) ≤ ((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).det :=
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + γ)).trans
        (spiked_submatrix_det_bounds hP hγ (maskFinset b)).1
    have hdetP_pos : 0 < ((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).det := by linarith
    have hdetP₀_pos : 0 < ((1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).det := by
      rw [hdet_P₀ b]
      exact Finset.prod_pos fun i _ ↦ by split_ifs <;> linarith
    rw [Real.log_div hdetP_pos.ne' hdetP₀_pos.ne', neg_sub]
    have hlogP_nn : 0 ≤ Real.log ((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).det := Real.log_nonneg hdetP_ge
    have hlogP₀ : Real.log ((1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).det =
        (∑ j : Fin p, if j.1 < r then (if b j then (1 : ℝ) else 0) else 0) * Real.log (1 + γ) := by
      rw [hdet_P₀ b, Real.log_prod fun i _ ↦ by split_ifs <;> linarith]
      have hite : ∀ i : maskFinset b,
          Real.log (if (i : Fin p).1 < r then 1 + γ else 1) =
            (if (i : Fin p).1 < r then (1 : ℝ) else 0) * Real.log (1 + γ) := fun i ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_coe_sort (maskFinset b) (fun j : Fin p ↦ if j.1 < r then (1 : ℝ) else 0),
        maskFinset_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by cases b j <;> split_ifs <;> simp
    linarith
  constructor
  · rw [← Finset.sum_neg_distrib]
    calc ∑ b : Fin p → Bool, -(maskWeight (fun _ ↦ δ) b *
            Real.log (((1 + γ • P).submatrix (fun i : maskFinset b ↦ (i : Fin p))
                (fun i : maskFinset b ↦ (i : Fin p))).det /
              ((1 + γ • P₀).submatrix (fun i : maskFinset b ↦ (i : Fin p))
                (fun i : maskFinset b ↦ (i : Fin p))).det))
        ≤ ∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b *
            ((∑ j : Fin p, if j.1 < r then (if b j then (1 : ℝ) else 0) else 0) *
              Real.log (1 + γ)) :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (hterm_le b)
              (maskWeight_nonneg (fun _ ↦ ⟨hδ.1.le, hδ.2⟩) b)
      _ = (∑ j : Fin p, if j.1 < r then
            (∑ b : Fin p → Bool, maskWeight (fun _ ↦ δ) b * (if b j then (1 : ℝ) else 0))
            else 0) * Real.log (1 + γ) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = (∑ j : Fin p, if j.1 < r then δ else 0) * Real.log (1 + γ) := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by
            split_ifs
            · exact sum_maskWeight_indicator (fun _ ↦ δ) j
            · rfl
      _ = (r : ℝ) * δ * Real.log (1 + γ) := by
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : #(Finset.univ.filter (fun j : Fin p ↦ j.1 < r)) = r := by
            let emb : Fin r → Fin p := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hrp⟩
            have hemb : Function.Injective emb := fun a b h ↦
              Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
            have hbij : Finset.univ.filter (fun j : Fin p ↦ j.1 < r) = Finset.univ.image emb := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
              · rintro ⟨k, rfl⟩; exact k.2
            rw [hbij, Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast hcard
  · have hlog_le : Real.log (1 + γ) ≤ γ := by
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos h1γ_pos
    exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (Nat.cast_nonneg r) hδ.1.le)

end DeterminantInterlacing

/-! ### Section 3: MAR/MCAR Gaussian observation laws, KL bounds, and Fano lemma -/

section MARGaussianLaw

/-- Coordinate-masking map `x ↦ (if b j then x j else 0)` on `EuclideanSpace ℝ (Fin p)`. -/
def maskVec {p : ℕ} (b : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ if b j then x j else 0

lemma maskVec_def {p : ℕ} (b : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p)) :
    maskVec b x = WithLp.toLp 2 fun j ↦ if b j then x j else 0 := by rfl

@[simp, grind =] lemma maskVec_apply {p : ℕ} (b : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p))
    (j : Fin p) : maskVec b x j = if b j then x j else 0 := by rfl

private lemma measurable_maskVec {p : ℕ} (b : Fin p → Bool) :
    Measurable (maskVec b : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) := by
  have hpi : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ fun j : Fin p ↦
      if b j then x j else 0) :=
    Measurable.of_eval fun j ↦ by
      cases b j
      · exact measurable_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hpi

/-- Single-observation centered Gaussian law on `EuclideanSpace ℝ (Fin p)` under MAR missingness
with independent coordinate observation probabilities `δ : Fin p → ℝ` and covariance `S`: the
mixture over all boolean masks `b : Fin p → Bool` of
`maskWeight δ b • (N(0, S).map (maskVec b))`. -/
def marGaussianLaw {p : ℕ} (δ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  ∑ b : Fin p → Bool,
    Real.toNNReal (maskWeight δ b) •
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (maskVec b))

lemma marGaussianLaw_def {p : ℕ} (δ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    marGaussianLaw δ S =
      ∑ b : Fin p → Bool,
        Real.toNNReal (maskWeight δ b) •
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (maskVec b)) := by rfl

/-- The `n`-sample i.i.d. MAR centered Gaussian observation law on
`Fin n → EuclideanSpace ℝ (Fin p)`. -/
def marGaussianSampleLaw {p : ℕ} (n : ℕ) (δ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun _ : Fin n ↦ marGaussianLaw δ S

lemma marGaussianSampleLaw_def {p : ℕ} (n : ℕ) (δ : Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    marGaussianSampleLaw n δ S = Measure.pi fun _ : Fin n ↦ marGaussianLaw δ S := by rfl

/-- The `n`-sample i.i.d. MCAR centered Gaussian observation law with homogeneous probability
`δ`. -/
def mcarGaussianSampleLaw {p : ℕ} (n : ℕ) (δ : ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
  marGaussianSampleLaw n (fun _ ↦ δ) S

lemma mcarGaussianSampleLaw_def {p : ℕ} (n : ℕ) (δ : ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    mcarGaussianSampleLaw n δ S = marGaussianSampleLaw n (fun _ ↦ δ) S := by rfl

theorem isProbabilityMeasure_marGaussianLaw {p : ℕ} {δ : Fin p → ℝ}
    (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (marGaussianLaw δ S) := by
  refine ⟨?_⟩
  rw [marGaussianLaw_def]
  have hsum_apply : ∀ (s : Finset (Fin p → Bool))
      (f : (Fin p → Bool) → Measure (EuclideanSpace ℝ (Fin p))),
      (∑ b ∈ s, f b) Set.univ = ∑ b ∈ s, f b Set.univ := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum_apply]
  have hterm : ∀ b : Fin p → Bool,
      (Real.toNNReal (maskWeight δ b) •
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (maskVec b)) Set.univ =
      (Real.toNNReal (maskWeight δ b) : ℝ≥0∞) := fun b ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply,
      Measure.map_apply (measurable_maskVec b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  simp_rw [hterm]
  have hsum : ∑ b : Fin p → Bool, Real.toNNReal (maskWeight δ b) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    have hnn : ∀ b : Fin p → Bool, (Real.toNNReal (maskWeight δ b) : ℝ) = maskWeight δ b :=
      fun b ↦ Real.coe_toNNReal _ (maskWeight_nonneg hδ b)
    simp_rw [hnn]
    exact sum_maskWeight δ
  exact_mod_cast hsum

theorem isProbabilityMeasure_marGaussianSampleLaw {p : ℕ} (n : ℕ) {δ : Fin p → ℝ}
    (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (marGaussianSampleLaw n δ S) := by
  have := isProbabilityMeasure_marGaussianLaw hδ S
  rw [marGaussianSampleLaw_def]
  infer_instance

theorem isProbabilityMeasure_mcarGaussianSampleLaw {p : ℕ} (n : ℕ) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (mcarGaussianSampleLaw n δ S) :=
  isProbabilityMeasure_marGaussianSampleLaw n (fun _ ↦ hδ) S

/-- Zero-padding embedding `ℝ^{J(b)} → ℝ^p` for a boolean mask `b : Fin p → Bool`. -/
private def padFromMask {p : ℕ} (b : Fin p → Bool)
    (z : EuclideanSpace ℝ (maskFinset b)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ if hj : j ∈ maskFinset b then z ⟨j, hj⟩ else 0

private lemma measurable_padFromMask {p : ℕ} (b : Fin p → Bool) :
    Measurable (padFromMask b) := by
  have hpi : Measurable (fun z : EuclideanSpace ℝ (maskFinset b) ↦ fun j : Fin p ↦
      if hj : j ∈ maskFinset b then z ⟨j, hj⟩ else 0) :=
    Measurable.of_eval fun j ↦ by
      by_cases hj : j ∈ maskFinset b
      · simpa [hj] using
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨j, hj⟩ : maskFinset b)).continuous.measurable
      · simp [hj]
  exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hpi

private lemma map_maskVec_multivariateGaussian {p : ℕ} (b : Fin p → Bool)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (maskVec b) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (maskFinset b))
        (S.submatrix (fun i : maskFinset b ↦ (i : Fin p))
          (fun i : maskFinset b ↦ (i : Fin p)))).map (padFromMask b) := by
  have hproj := TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
    hS (fun i : maskFinset b ↦ (i : Fin p))
  have h0 : WithLp.toLp 2 (fun i : maskFinset b ↦ (0 : EuclideanSpace ℝ (Fin p)) (i : Fin p)) =
      (0 : EuclideanSpace ℝ (maskFinset b)) := by ext i; rfl
  rw [h0] at hproj
  rw [← hproj, Measure.map_map (measurable_padFromMask b)]
  · congr 1
    ext x j
    simp only [Function.comp_apply, maskVec_apply, padFromMask, mem_maskFinset]
    by_cases hbj : b j = true <;> simp [hbj]
  · exact (WithLp.measurable_toLp 2 (maskFinset b → ℝ)).comp
      (Measurable.of_eval fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin p)).continuous.measurable)

/-- **KL divergence upper bound for MAR centered Gaussian samples**: for any `n`, mask
probabilities `δ : Fin p → ℝ` in `[0, 1]`, and positive-definite covariance matrices `S₁, S₂`,
`klDiv (marGaussianSampleLaw n δ S₁) (marGaussianSampleLaw n δ S₂) ≤
  ENNReal.ofReal (n * ∑ b, maskWeight δ b *
    (2⁻¹ * (log (det S₂^(b) / det S₁^(b)) - |J(b)| + tr ((S₂^(b))⁻¹ S₁^(b)))))`. -/
theorem klDiv_marGaussianSampleLaw_le {p : ℕ} (n : ℕ) {δ : Fin p → ℝ}
    (hδ : ∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    klDiv (marGaussianSampleLaw n δ S₁) (marGaussianSampleLaw n δ S₂) ≤
      ENNReal.ofReal ((n : ℝ) * ∑ b : Fin p → Bool, maskWeight δ b *
        (2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p))).det /
            (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p))).det) -
          ((maskFinset b).card : ℝ) +
          ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
            (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p)))).trace))) := by
  have _ := isProbabilityMeasure_marGaussianLaw hδ S₁
  have _ := isProbabilityMeasure_marGaussianLaw hδ S₂
  rw [marGaussianSampleLaw_def, marGaussianSampleLaw_def, klDiv_pi_const, Fintype.card_fin]
  have hsum_w : ∑ b : Fin p → Bool, Real.toNNReal (maskWeight δ b) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    have hnn : ∀ b : Fin p → Bool, (Real.toNNReal (maskWeight δ b) : ℝ) = maskWeight δ b :=
      fun b ↦ Real.coe_toNNReal _ (maskWeight_nonneg hδ b)
    simp_rw [hnn]
    exact sum_maskWeight δ
  have hprob_b (S : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → Bool) :
      IsFiniteMeasure
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (maskVec b)) := by
    have : IsProbabilityMeasure
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (maskVec b)) :=
      ⟨by rw [Measure.map_apply (measurable_maskVec b) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    infer_instance
  have h1 : klDiv (marGaussianLaw δ S₁) (marGaussianLaw δ S₂) ≤
      ∑ b : Fin p → Bool, (Real.toNNReal (maskWeight δ b) : ℝ≥0∞) *
        klDiv ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₁).map (maskVec b))
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₂).map (maskVec b)) := by
    rw [marGaussianLaw_def, marGaussianLaw_def]
    exact klDiv_finset_sum_le hsum_w
  have h2 : ∀ b : Fin p → Bool,
      klDiv ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₁).map (maskVec b))
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₂).map (maskVec b)) ≤
      ENNReal.ofReal (2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p))).det /
          (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p))).det) -
        ((maskFinset b).card : ℝ) +
        ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
          (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p)))).trace)) := fun b ↦ by
    rw [map_maskVec_multivariateGaussian b hS₁.posSemidef,
      map_maskVec_multivariateGaussian b hS₂.posSemidef]
    have hS₁b : (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).PosDef := hS₁.submatrix Subtype.val_injective
    have hS₂b : (S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
        (fun i : maskFinset b ↦ (i : Fin p))).PosDef := hS₂.submatrix Subtype.val_injective
    refine (klDiv_map_le _ _ (measurable_padFromMask b)).trans_eq ?_
    rw [klDiv_multivariateGaussian_same_mean 0 hS₁b hS₂b, Fintype.card_coe]
  have hterm_nn : ∀ b : Fin p → Bool,
      0 ≤ 2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p))).det /
          (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p))).det) -
        ((maskFinset b).card : ℝ) +
        ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
          (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
            (fun i : maskFinset b ↦ (i : Fin p)))).trace) := fun b ↦ by
    have hS₁b := hS₁.submatrix (e := fun i : maskFinset b ↦ (i : Fin p)) Subtype.val_injective
    have hS₂b := hS₂.submatrix (e := fun i : maskFinset b ↦ (i : Fin p)) Subtype.val_injective
    have h := toReal_klDiv_multivariateGaussian_same_mean (0 : EuclideanSpace ℝ (maskFinset b))
      hS₁b hS₂b
    rw [Fintype.card_coe] at h
    rw [← h]
    exact ENNReal.toReal_nonneg
  have hsingle : klDiv (marGaussianLaw δ S₁) (marGaussianLaw δ S₂) ≤
      ENNReal.ofReal (∑ b : Fin p → Bool, maskWeight δ b *
        (2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p))).det /
            (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p))).det) -
          ((maskFinset b).card : ℝ) +
          ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
            (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
              (fun i : maskFinset b ↦ (i : Fin p)))).trace))) := by
    refine h1.trans ?_
    calc ∑ b : Fin p → Bool, (Real.toNNReal (maskWeight δ b) : ℝ≥0∞) *
            klDiv ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₁).map (maskVec b))
              ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S₂).map (maskVec b))
        ≤ ∑ b : Fin p → Bool, ENNReal.ofReal (maskWeight δ b) *
            ENNReal.ofReal (2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p))).det /
                (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p))).det) -
              ((maskFinset b).card : ℝ) +
              ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
                (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p)))).trace)) :=
          Finset.sum_le_sum fun b _ ↦ by
            have hof : (Real.toNNReal (maskWeight δ b) : ℝ≥0∞) = ENNReal.ofReal (maskWeight δ b) :=
              rfl
            rw [hof]
            exact mul_le_mul_right (h2 b) _
      _ = ENNReal.ofReal (∑ b : Fin p → Bool, maskWeight δ b *
            (2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p))).det /
                (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p))).det) -
              ((maskFinset b).card : ℝ) +
              ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
                (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                  (fun i : maskFinset b ↦ (i : Fin p)))).trace))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
            mul_nonneg (maskWeight_nonneg hδ b) (hterm_nn b)]
          exact Finset.sum_congr rfl fun b _ ↦
            (ENNReal.ofReal_mul (maskWeight_nonneg hδ b)).symm
  calc (n : ℝ≥0∞) * klDiv (marGaussianLaw δ S₁) (marGaussianLaw δ S₂)
      ≤ ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (∑ b : Fin p → Bool, maskWeight δ b *
          (2⁻¹ * (Real.log ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                (fun i : maskFinset b ↦ (i : Fin p))).det /
              (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                (fun i : maskFinset b ↦ (i : Fin p))).det) -
            ((maskFinset b).card : ℝ) +
            ((S₂.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                (fun i : maskFinset b ↦ (i : Fin p)))⁻¹ *
              (S₁.submatrix (fun i : maskFinset b ↦ (i : Fin p))
                (fun i : maskFinset b ↦ (i : Fin p)))).trace))) := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul_right hsingle _
    _ = _ := (ENNReal.ofReal_mul (Nat.cast_nonneg n)).symm

/-- **Finite-hypothesis Fano lower bound**: given `M ≥ 2` probability measures `μ i` (`i ∈ I`)
and a reference probability measure `ν` with `klDiv (μ i) ν ≤ ENNReal.ofReal B`, for any
pairwise disjoint measurable decision regions `A i`, some `i ∈ I` has error probability
`1 - (B + log 2) / log M ≤ (μ i).real (A i)ᶜ`. -/
theorem fano_exists_max_prob_ge {ι X : Type*} [MeasurableSpace X]
    {I : Finset ι} (hI : 2 ≤ I.card) {μ : ι → Measure X}
    (hμ : ∀ i ∈ I, IsProbabilityMeasure (μ i)) (ν : Measure X) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) (hkl : ∀ i ∈ I, klDiv (μ i) ν ≤ ENNReal.ofReal B)
    {A : ι → Set X} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) :
    ∃ i ∈ I, 1 - (B + Real.log 2) / Real.log I.card ≤ (μ i).real (A i)ᶜ := by
  classical
  have hM_pos : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hM2 : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  have hlog_pos : 0 < Real.log I.card := Real.log_pos (by linarith)
  set pBar : ℝ := (∑ i ∈ I, (μ i).real (A i)) / I.card
  set qBar : ℝ := (∑ i ∈ I, ν.real (A i)) / I.card
  have hpBar_nn : 0 ≤ pBar := div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hM_pos.le
  have hpBar_le1 : pBar ≤ 1 := (div_le_one hM_pos).mpr <|
    (Finset.sum_le_sum fun i hi ↦ by
      have _ := hμ i hi
      exact (measureReal_mono (Set.subset_univ (A i))).trans_eq probReal_univ).trans_eq (by simp)
  have hqBar_nn : 0 ≤ qBar := div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hM_pos.le
  have hsum_ν : ∑ i ∈ I, ν.real (A i) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj hmeas]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hqBar_leM : qBar ≤ (I.card : ℝ)⁻¹ := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hsum_ν hM_pos.le
  have hqBar_lt1 : qBar < 1 :=
    hqBar_leM.trans_lt (inv_lt_one_iff₀.mpr (Or.inr (by linarith : (1 : ℝ) < I.card)))
  have hbin_avg : binaryKL ⟨pBar, ⟨hpBar_nn, hpBar_le1⟩⟩ ⟨qBar, ⟨hqBar_nn, hqBar_lt1.le⟩⟩ ≤
      ENNReal.ofReal B := by
    let w : ι → ℝ≥0 := fun _ ↦ ⟨(I.card : ℝ)⁻¹, by positivity⟩
    have hw : ∑ _i ∈ I, w _i = 1 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sum, NNReal.coe_one]
      change ∑ _i ∈ I, (I.card : ℝ)⁻¹ = 1
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hM_pos.ne'
    let pI : ι → unitInterval := fun i ↦
      if hi : i ∈ I then
        ⟨(μ i).real (A i), ⟨measureReal_nonneg, by
          have _ := hμ i hi
          exact (measureReal_mono (Set.subset_univ (A i))).trans_eq probReal_univ⟩⟩
      else 0
    let qI : ι → unitInterval := fun i ↦
      ⟨ν.real (A i), ⟨measureReal_nonneg,
        (measureReal_mono (Set.subset_univ (A i))).trans_eq probReal_univ⟩⟩
    have hsum_bern : ∀ (r : ι → unitInterval) (rBar : unitInterval),
        (rBar : ℝ) = (∑ i ∈ I, (r i : ℝ)) / I.card →
        ∑ i ∈ I, w i • bernoulliMeasure true false (r i) = bernoulliMeasure true false rBar := by
      intro r rBar hrBar
      have h_true : ∑ i ∈ I, w i * unitInterval.toNNReal (r i) = unitInterval.toNNReal rBar := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sum]
        simp_rw [NNReal.coe_mul, unitInterval.coe_toNNReal]
        change ∑ i ∈ I, (I.card : ℝ)⁻¹ * (r i : ℝ) = (rBar : ℝ)
        rw [← Finset.mul_sum, hrBar, div_eq_inv_mul]
      have h_false : ∑ i ∈ I, w i * unitInterval.toNNReal (unitInterval.symm (r i)) =
          unitInterval.toNNReal (unitInterval.symm rBar) := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sum]
        simp_rw [NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
        change ∑ i ∈ I, (I.card : ℝ)⁻¹ * (1 - (r i : ℝ)) = 1 - (rBar : ℝ)
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          mul_sub, inv_mul_cancel₀ hM_pos.ne', hrBar, div_eq_inv_mul]
      simp_rw [bernoulliMeasure_def, smul_add, smul_smul]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, h_true, h_false]
    have hP_eq := hsum_bern pI ⟨pBar, ⟨hpBar_nn, hpBar_le1⟩⟩ (by
      change (∑ i ∈ I, (μ i).real (A i)) / I.card = (∑ i ∈ I, (pI i : ℝ)) / I.card
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [pI, hi])
    have hQ_eq := hsum_bern qI ⟨qBar, ⟨hqBar_nn, hqBar_lt1.le⟩⟩ rfl
    rw [binaryKL_def, ← hP_eq, ← hQ_eq]
    calc klDiv (∑ i ∈ I, w i • bernoulliMeasure true false (pI i))
          (∑ i ∈ I, w i • bernoulliMeasure true false (qI i))
        ≤ ∑ i ∈ I, (w i : ℝ≥0∞) *
            klDiv (bernoulliMeasure true false (pI i)) (bernoulliMeasure true false (qI i)) :=
          klDiv_finset_sum_le hw
      _ ≤ ∑ i ∈ I, (w i : ℝ≥0∞) * ENNReal.ofReal B :=
          Finset.sum_le_sum fun i hi ↦ by
            refine mul_le_mul_right ?_ _
            have _ := hμ i hi
            have hle := binaryKL_measureReal_le_klDiv (μ i) ν (hmeas i hi)
            have hpi : pI i = ⟨(μ i).real (A i), by simp⟩ := by simp [pI, hi]
            have hqi : qI i = ⟨ν.real (A i), by simp⟩ := rfl
            rw [← binaryKL_def, hpi, hqi]
            exact hle.trans (hkl i hi)
      _ = ENNReal.ofReal B := by
          rw [← Finset.sum_mul]
          have hw_enn : (∑ i ∈ I, (w i : ℝ≥0∞)) = 1 := by exact_mod_cast hw
          rw [hw_enn, one_mul]
  have hpBar_bound : pBar * Real.log (I.card : ℝ) - Real.log 2 ≤ B := by
    rcases hqBar_nn.eq_or_lt with hq0 | hq_pos
    · have hp0 : pBar = 0 := by
        by_contra hpne
        have htop :
            binaryKL ⟨pBar, ⟨hpBar_nn, hpBar_le1⟩⟩ ⟨qBar, ⟨hqBar_nn, hqBar_lt1.le⟩⟩ = ∞ := by
          rw [show (⟨qBar, ⟨hqBar_nn, hqBar_lt1.le⟩⟩ : unitInterval) = 0 from
              Subtype.ext hq0.symm, binaryKL_zero_right]
          simp [Subtype.ext_iff, hpne]
        rw [htop] at hbin_avg
        exact ENNReal.ofReal_ne_top (top_unique hbin_avg)
      rw [hp0, zero_mul, zero_sub]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · rw [binaryKL_of_pos_of_lt_one _ hq_pos hqBar_lt1] at hbin_avg
      have hreal : pBar * Real.log (pBar / qBar) +
          (1 - pBar) * Real.log ((1 - pBar) / (1 - qBar)) ≤ B := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbin_avg
        rw [ENNReal.toReal_ofReal hB] at h
        by_cases hnn : 0 ≤ pBar * Real.log (pBar / qBar) +
            (1 - pBar) * Real.log ((1 - pBar) / (1 - qBar))
        · rwa [ENNReal.toReal_ofReal hnn] at h
        · linarith
      have hsplit : pBar * Real.log (pBar / qBar) +
          (1 - pBar) * Real.log ((1 - pBar) / (1 - qBar)) =
          -Real.binEntropy pBar - pBar * Real.log qBar - (1 - pBar) * Real.log (1 - qBar) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
        dsimp only
        rcases hpBar_nn.eq_or_lt with hp0 | hp_pos
        · simp [← hp0]
        · rcases hpBar_le1.lt_or_eq with hp_lt1 | hp1
          · rw [Real.log_div hp_pos.ne' hq_pos.ne',
              Real.log_div (sub_pos.mpr hp_lt1).ne' (sub_pos.mpr hqBar_lt1).ne']
            ring
          · simp [hp1]
      have hlogq : Real.log qBar ≤ -Real.log (I.card : ℝ) := by
        rw [← Real.log_inv]
        exact Real.log_le_log hq_pos hqBar_leM
      have h1q : 0 ≤ -(1 - pBar) * Real.log (1 - qBar) := by
        have hlog1q : Real.log (1 - qBar) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        nlinarith
      have hbin : Real.binEntropy pBar ≤ Real.log 2 := Real.binEntropy_le_log_two
      have hpmul : pBar * Real.log (I.card : ℝ) ≤ -pBar * Real.log qBar := by nlinarith
      linarith
  have havg_miss : 1 - (B + Real.log 2) / Real.log I.card ≤
      (∑ i ∈ I, (μ i).real (A i)ᶜ) / I.card := by
    have hcompl : (∑ i ∈ I, (μ i).real (A i)ᶜ) / I.card = 1 - pBar := by
      have hsum : ∑ i ∈ I, (μ i).real (A i)ᶜ = (I.card : ℝ) - ∑ i ∈ I, (μ i).real (A i) := by
        calc ∑ i ∈ I, (μ i).real (A i)ᶜ
            = ∑ i ∈ I, (1 - (μ i).real (A i)) := Finset.sum_congr rfl fun i hi ↦ by
              have _ := hμ i hi
              rw [measureReal_compl (hmeas i hi), probReal_univ]
          _ = (I.card : ℝ) - ∑ i ∈ I, (μ i).real (A i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, sub_div, div_self hM_pos.ne']
    rw [hcompl]
    have hp_le : pBar ≤ (B + Real.log 2) / Real.log I.card := by
      rw [le_div_iff₀ hlog_pos]; linarith
    linarith
  by_contra hall
  push Not at hall
  have hlt : ∑ i ∈ I, (μ i).real (A i)ᶜ <
      ∑ _i ∈ I, (1 - (B + Real.log 2) / Real.log I.card) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
  have hdiv_lt : (∑ i ∈ I, (μ i).real (A i)ᶜ) / I.card <
      1 - (B + Real.log 2) / Real.log I.card := (div_lt_iff₀ hM_pos).mpr hlt
  linarith

end MARGaussianLaw

end Papers.arxiv_2306_00752
