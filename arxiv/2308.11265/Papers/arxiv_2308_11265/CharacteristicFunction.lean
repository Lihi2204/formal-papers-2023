module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11265.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Characteristic Function and Gaussian Distribution of Residual Blocks

This module formalizes the characteristic function of the $T$-dimensional residual block
$\mathbf{R}_n = [R_{nT+1}, \dots, R_{(n+1)T}]$ for a finite-variance periodic autoregressive
model $\mathrm{PAR}(p)$ with additive noise, the resulting multivariate Gaussian law and density
when innovations and additive noise are Gaussian, and the bivariate $\mathrm{PAR}(1)$ specialization
with period $T = 2$.

## Main declarations

- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.charFun_residualVec_eq_matrix_prod`: matrix-form
  characteristic function factorization
  $\Phi_{\mathbf{R}_n}(\mathbf{t}) = \prod_{l=0}^{T-1} \Phi_{\xi}(t_l)
  \prod_{k=0}^{p+T-1} \Phi_{Z}((\mathbf{A}\mathbf{t})_k)$.
- `Papers.arxiv_2308_11265.blockCoord1Based`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.charFun_residualVec_eq_paper`: totalized $1$-based
  coordinate lookup and exact $1$-based product formula for $\Phi_{\mathbf{R}_n}(t_1, \dots, t_T)$
  matching Eq. (11) of the source.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.hasLaw_residualVec_multivariateGaussian`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.hasPDF_residualVec_gaussian`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.pdf_residualVec_gaussian_eq`,
  `Papers.arxiv_2308_11265.multivariateGaussianPDFReal_zero_eq`: multivariate Gaussian law
  $\mathcal{N}_T(\mathbf{0}, \mathbf{\Gamma}^R)$ and Lebesgue density of $\mathbf{R}_n$ under
  Gaussian innovations and Gaussian additive noise.
- `IsNoiseCorruptedPAR.charFun_residualVec_example1_eq_exp`,
  `IsNoiseCorruptedPAR.charFun_residualVec_example1_eq_multivariateGaussian`:
  explicit characteristic function of $\mathbf{R}_n = [R_{2n+1}, R_{2n+2}]$ for $T = 2, p = 1$
  with Gaussian innovations and noise.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Section 4, Theorem 1, Eq. (11):
  `IsNoiseCorruptedPAR.charFun_residualVec_eq_matrix_prod`,
  `IsNoiseCorruptedPAR.charFun_residualVec_eq_paper`.
- Section 2, Eq. (8):
  `IsNoiseCorruptedPAR.hasLaw_residualVec_multivariateGaussian`,
  `IsNoiseCorruptedPAR.hasPDF_residualVec_gaussian`,
  `IsNoiseCorruptedPAR.pdf_residualVec_gaussian_eq`, `multivariateGaussianPDFReal_zero_eq`.
- Section 4, Example 1, Eq. (12):
  `IsNoiseCorruptedPAR.charFun_residualVec_example1_eq_exp`,
  `IsNoiseCorruptedPAR.charFun_residualVec_example1_eq_multivariateGaussian`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Internal matrix-representation and independence helpers -/

section Helpers

private lemma iIndepFun_sumElim_of_indepFun {Ω ι₁ ι₂ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {ξ : ι₁ → Ω → E} {Z : ι₂ → Ω → E} {P : Measure Ω}
    (hξ : iIndepFun ξ P) (hZ : iIndepFun Z P)
    (hξZ : IndepFun (fun ω t ↦ ξ t ω) (fun ω t ↦ Z t ω) P) :
    iIndepFun (Sum.elim ξ Z) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ι₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let A : Set (ι₁ → E) := ⋂ i ∈ S₁, (fun f : ι₁ → E ↦ f i) ⁻¹' sets (Sum.inl i)
  let B : Set (ι₂ → E) := ⋂ j ∈ S₂, (fun g : ι₂ → E ↦ g j) ⁻¹' sets (Sum.inr j)
  have hA_meas : MeasurableSet A :=
    Finset.measurableSet_biInter S₁ fun i hi ↦
      (measurable_pi_apply i) (hsets _ (Finset.mem_preimage.mp hi))
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biInter S₂ fun j hj ↦
      (measurable_pi_apply j) (hsets _ (Finset.mem_preimage.mp hj))
  have hinter :
      (⋂ x ∈ S, Sum.elim ξ Z x ⁻¹' sets x) =
        ((fun ω t ↦ ξ t ω) ⁻¹' A) ∩ ((fun ω t ↦ Z t ω) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, A, B, S₁, S₂,
      Finset.mem_preimage, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  have hinter₁ : (fun ω t ↦ ξ t ω) ⁻¹' A = ⋂ i ∈ S₁, ξ i ⁻¹' sets (Sum.inl i) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, A]
  have hinter₂ : (fun ω t ↦ Z t ω) ⁻¹' B = ⋂ j ∈ S₂, Z j ⁻¹' sets (Sum.inr j) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, B]
  have hS_eq :
      S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x with
    | inl i =>
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right, S₁, Finset.mem_preimage, reduceCtorEq]
      tauto
    | inr j =>
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, Sum.inr.injEq, exists_eq_right, S₂, Finset.mem_preimage]
      tauto
  have hdisj :
      Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩) (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨i, _, rfl⟩
    rcases hx2 with ⟨j, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hξ hZ
  rw [hinter, hξZ.measure_inter_preimage_eq_mul A B hA_meas hB_meas, hinter₁, hinter₂,
    hξ S₁ (sets := fun i ↦ sets (Sum.inl i)) (fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)),
    hZ S₂ (sets := fun j ↦ sets (Sum.inr j)) (fun j hj ↦ hsets _ (Finset.mem_preimage.mp hj))]
  conv_rhs => rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  rfl

private lemma IsNoiseCorruptedPAR.residual_eq_innov_sub_extCoeff {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) (ω : Ω) :
    residual p φ Y t ω =
      ξ t ω - ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω := by
  rw [residual_apply, h.add_eq t ω]
  have hsum :
      ∑ j ∈ Finset.Icc 1 p, φ j t * Y (t - (j : ℤ)) ω =
        (∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω) +
          ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h.add_eq (t - (j : ℤ)) ω]
    ring
  rw [hsum]
  have hX : X t ω = ξ t ω + ∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω :=
    sub_eq_iff_eq_add.mp (h.par.eq t ω)
  have hres :
      X t ω + Z t ω -
          (∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω +
            ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω) =
        ξ t ω + Z t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω := by
    rw [hX]
    ring
  rw [hres]
  have hsplit : Finset.Icc (0 : ℤ) (p : ℤ) = insert 0 (Finset.Icc (1 : ℤ) (p : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (p : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hpos :
      ∑ j ∈ Finset.Icc (1 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω =
        ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω := by
    symm
    refine Finset.sum_bij (fun j _ ↦ (j : ℤ)) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ by omega) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hj
      exact ⟨j.natAbs, Finset.mem_Icc.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Icc] at hj
      rw [extCoeff_natCast p φ hj.1 hj.2 t]
  rw [hsplit, Finset.sum_insert hnot, extCoeff_zero, sub_zero, hpos]
  ring

private lemma IsNoiseCorruptedPAR.aemeasurable_residualVec_aux {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) :
    AEMeasurable (residualVec T (residual p φ Y) n) P := by
  have hR : ∀ t : ℤ, AEMeasurable (residual p φ Y t) P := by
    intro t
    have heq :
        residual p φ Y t =
          (fun ω ↦ ξ t ω - ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω) :=
      funext (h.residual_eq_innov_sub_extCoeff t)
    rw [heq]
    refine (h.par.innov_iid.memLp t).aemeasurable.sub ?_
    have hsum :
        (fun ω ↦ ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω) =
          ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), fun ω ↦ extCoeff p φ j t * Z (t - j) ω := by
      ext ω
      simp only [Finset.sum_apply]
    rw [hsum]
    exact memLp_finsetSum' (Finset.Icc (0 : ℤ) (p : ℤ)) (fun j _ ↦
      (h.noise_iid.memLp (t - j)).const_mul (extCoeff p φ j t)) |>.aemeasurable
  have hpi : AEMeasurable (fun ω (l : Fin T) ↦ residual p φ Y (n * (T : ℤ) + (l : ℤ) + 1) ω) P :=
    AEMeasurable.of_eval fun l ↦ hR (n * (T : ℤ) + (l : ℤ) + 1)
  exact (WithLp.measurable_toLp 2 (Fin T → ℝ)).comp_aemeasurable hpi

private lemma sum_noiseBlockVec_mul_residualMatrix_aux (p T : ℕ) (φ : ℕ → ℤ → ℝ) (z : ℤ → ℝ)
    (n : ℤ) (l : Fin T) :
    ((fun k : Fin (p + T) ↦ z (n * (T : ℤ) + (T : ℤ) - (k : ℤ))) ᵥ* residualMatrix p T φ) l =
      -∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        extCoeff p φ j ((l : ℤ) + 1) * z (n * (T : ℤ) + (l : ℤ) + 1 - j) := by
  classical
  change (∑ k : Fin (p + T),
      z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) *
        (-extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1))) =
    -∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
      extCoeff p φ j ((l : ℤ) + 1) * z (n * (T : ℤ) + (l : ℤ) + 1 - j)
  let P_pred : Fin (p + T) → Prop := fun k ↦
    (0 : ℤ) ≤ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) ∧ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) ≤ (p : ℤ)
  let F : Finset (Fin (p + T)) := (Finset.univ : Finset (Fin (p + T))).filter P_pred
  have hsub :
      (∑ k : Fin (p + T),
          z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) *
            (-extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1))) =
        ∑ k ∈ F,
          -(extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1) *
            z (n * (T : ℤ) + (T : ℤ) - (k : ℤ))) := by
    rw [← Finset.sum_filter_of_ne (p := P_pred)]
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · intro k _ hne
      by_cases hcond : P_pred k
      · exact hcond
      · dsimp only [P_pred] at hcond
        have hlt_or_gt : (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) < 0 ∨
            (p : ℤ) < (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact False.elim (hne (by rw [extCoeff_of_lt_zero p φ hlt, neg_zero, mul_zero]))
        · exact False.elim (hne (by rw [extCoeff_of_gt p φ hgt, neg_zero, mul_zero]))
  rw [hsub, Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ((Finset.mem_filter (p := P_pred)).mp hk).2)
    (fun a _ b _ hab ↦ Fin.ext (by omega)) (fun j hj ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_Icc] at hj
    have hl_lt : l.1 < T := l.isLt
    let kNat : ℕ := (T - 1 - l.1) + j.natAbs
    have hk_lt : kNat < p + T := by omega
    refine ⟨⟨kNat, hk_lt⟩, ?_, ?_⟩
    · refine (Finset.mem_filter (p := P_pred)).mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [P_pred, kNat]
      omega
    · change (kNat : ℤ) + (l : ℤ) + 1 - (T : ℤ) = j
      have hj_eq : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj.1
      dsimp only [kNat]
      omega
  · have hidx : n * (T : ℤ) + (T : ℤ) - (k : ℤ) =
        n * (T : ℤ) + (l : ℤ) + 1 - ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) := by ring
    rw [hidx]

private lemma IsNoiseCorruptedPAR.residualVec_coord_eq_aux {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (ω : Ω) (l : Fin T) :
    residualVec T (residual p φ Y) n ω l =
      innovBlockVec T ξ n ω l + (noiseBlockVec p T Z n ω ᵥ* residualMatrix p T φ) l := by
  rw [residualVec_apply, innovBlockVec_apply,
    h.residual_eq_innov_sub_extCoeff (n * (T : ℤ) + (l : ℤ) + 1) ω]
  change ξ (n * (T : ℤ) + (l : ℤ) + 1) ω -
      ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        extCoeff p φ j (n * (T : ℤ) + (l : ℤ) + 1) * Z (n * (T : ℤ) + (l : ℤ) + 1 - j) ω =
    ξ (n * (T : ℤ) + (l : ℤ) + 1) ω +
      ((fun k : Fin (p + T) ↦ Z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω) ᵥ*
        residualMatrix p T φ) l
  rw [sum_noiseBlockVec_mul_residualMatrix_aux p T φ (fun t ↦ Z t ω) n l, ← sub_eq_add_neg]
  refine congrArg (fun s ↦ ξ (n * (T : ℤ) + (l : ℤ) + 1) ω - s)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have heq : n * (T : ℤ) + (l : ℤ) + 1 = ((l : ℤ) + 1) + n * (T : ℤ) := by ring
  rw [heq, h.par.isPeriodicCoeff.extCoeff_add_zsmul j n ((l : ℤ) + 1)]

private lemma posSemidef_residualCovMatrix_aux (p T : ℕ) (φ : ℕ → ℤ → ℝ) {σξSq σZSq : ℝ}
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq) :
    (residualCovMatrix p T φ σξSq σZSq).PosSemidef := by
  rw [residualCovMatrix_def]
  have h1 : (σξSq • (1 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσξ
  have h2 : ((residualMatrix p T φ).transpose * residualMatrix p T φ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (residualMatrix p T φ)
  exact h1.add (h2.smul hσZ)

end Helpers

/-! ### Theorem 1: Characteristic function of $T$-dimensional residual blocks -/

section CharacteristicFunction

/-- Matrix-form characteristic function of the $T$-dimensional residual block
$\mathbf{R}_n = [R_{nT+1}, \dots, R_{(n+1)T}]$ of a finite-variance noise-corrupted
$\mathrm{PAR}(p)$ model:
$\Phi_{\mathbf{R}_n}(\mathbf{t}) = \prod_{l=0}^{T-1} \Phi_{\xi}(t_l)
\prod_{k=0}^{p+T-1} \Phi_{Z}((\mathbf{A}\mathbf{t})_k)$. -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_eq_matrix_prod {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ)
    (t : EuclideanSpace ℝ (Fin T)) :
    charFun (P.map (residualVec T (residual p φ Y) n)) t =
      (∏ l : Fin T, charFun (P.map (ξ 0)) (t l)) *
        (∏ k : Fin (p + T), charFun (P.map (Z 0)) (((residualMatrix p T φ) *ᵥ t) k)) := by
  let A := residualMatrix p T φ
  let c : Fin T ⊕ Fin (p + T) → ℝ := Sum.elim (fun l ↦ t l) (fun k ↦ (A *ᵥ t) k)
  let idx : Fin T ⊕ Fin (p + T) → ℤ ⊕ ℤ :=
    Sum.elim (fun l : Fin T ↦ Sum.inl (n * (T : ℤ) + (l : ℤ) + 1))
      (fun k : Fin (p + T) ↦ Sum.inr (n * (T : ℤ) + (T : ℤ) - (k : ℤ)))
  let W : Fin T ⊕ Fin (p + T) → Ω → ℝ := fun u ω ↦ c u * Sum.elim ξ Z (idx u) ω
  have hinner :
      (fun ω ↦ inner ℝ (residualVec T (residual p φ Y) n ω) t) = fun ω ↦ ∑ u, W u ω := by
    ext ω
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have hsum1 :
        (∑ l : Fin T, inner ℝ (residualVec T (residual p φ Y) n ω l) (t l)) =
          (∑ l : Fin T, t l * ξ (n * (T : ℤ) + (l : ℤ) + 1) ω) +
            ∑ l : Fin T, (noiseBlockVec p T Z n ω ᵥ* A) l * t l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      rw [h.residualVec_coord_eq_aux n ω l, innovBlockVec_apply]
      ring
    have hsum2 :
        (∑ l : Fin T, (noiseBlockVec p T Z n ω ᵥ* A) l * t l) =
          ∑ k : Fin (p + T), (A *ᵥ t) k * Z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω := by
      simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [noiseBlockVec_apply]
      ring
    rw [hsum1, hsum2]
    rfl
  have hind_all : iIndepFun (Sum.elim ξ Z) P :=
    iIndepFun_sumElim_of_indepFun h.par.innov_iid.iIndepFun h.noise_iid.iIndepFun
      h.indep_innov_noise
  have hidx_inj : Function.Injective idx := by
    intro u v huv
    cases u with
    | inl l₁ =>
      cases v with
      | inl l₂ =>
        simp only [idx, Sum.elim_inl, Sum.inl.injEq] at huv
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr k₂ => simp only [idx, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at huv
    | inr k₁ =>
      cases v with
      | inl l₂ => simp only [idx, Sum.elim_inr, Sum.elim_inl, reduceCtorEq] at huv
      | inr k₂ =>
        simp only [idx, Sum.elim_inr, Sum.inr.injEq] at huv
        exact congrArg Sum.inr (Fin.ext (by omega))
  have hW_indep : iIndepFun W P :=
    (hind_all.precomp hidx_inj).comp (fun u x ↦ c u * x) (fun u ↦ measurable_const_mul (c u))
  have hW_meas : ∀ u, AEMeasurable (W u) P := by
    intro u
    cases u with
    | inl l => exact ((h.par.innov_iid.memLp _).aemeasurable.const_mul _)
    | inr k => exact ((h.noise_iid.memLp _).aemeasurable.const_mul _)
  rw [charFun_map_eq_charFun_map_inner_one (h.aemeasurable_residualVec_aux n) t, hinner,
    congrFun (hW_indep.charFun_map_fun_sum_eq_prod hW_meas) 1, Fintype.prod_sum_type,
    Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    change charFun (P.map (fun ω ↦ t l * ξ (n * (T : ℤ) + (l : ℤ) + 1) ω)) 1 =
      charFun (P.map (ξ 0)) (t l)
    rw [charFun_map_mul_comp (h.par.innov_iid.memLp _).aemeasurable (t l) 1, mul_one,
      (h.par.innov_iid.identDistrib (n * (T : ℤ) + (l : ℤ) + 1)).map_eq]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    change charFun (P.map (fun ω ↦ (A *ᵥ t) k * Z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω)) 1 =
      charFun (P.map (Z 0)) ((A *ᵥ t) k)
    rw [charFun_map_mul_comp (h.noise_iid.memLp _).aemeasurable ((A *ᵥ t) k) 1, mul_one,
      (h.noise_iid.identDistrib (n * (T : ℤ) + (T : ℤ) - (k : ℤ))).map_eq]

/-- Totalized $1$-based coordinate lookup for a $T$-dimensional vector `t`, returning $t_i$ for
$1 \le i \le T$ and $0$ otherwise. -/
@[expose] noncomputable def blockCoord1Based {T : ℕ} (t : EuclideanSpace ℝ (Fin T)) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ T then t ⟨i - 1, by omega⟩ else 0

/-- Definitional equality for `blockCoord1Based`. -/
lemma blockCoord1Based_def {T : ℕ} (t : EuclideanSpace ℝ (Fin T)) (i : ℕ) :
    blockCoord1Based t i = if hi : 1 ≤ i ∧ i ≤ T then t ⟨i - 1, by omega⟩ else 0 :=
  rfl

/-- Evaluation of `blockCoord1Based` on an in-range $1$-based index $1 \le i \le T$. -/
@[simp]
lemma blockCoord1Based_apply {T : ℕ} (t : EuclideanSpace ℝ (Fin T)) {i : ℕ}
    (hi1 : 1 ≤ i) (hiT : i ≤ T) :
    blockCoord1Based t i = t ⟨i - 1, by omega⟩ :=
  dite_eq_left ⟨hi1, hiT⟩

private lemma residualMatrix_mulVec_eq_paper_sum (p T : ℕ) (φ : ℕ → ℤ → ℝ)
    (t : EuclideanSpace ℝ (Fin T)) (k : Fin (p + T)) :
    ((residualMatrix p T φ) *ᵥ t) k =
      -∑ i ∈ Finset.Icc (max 1 (p + T - k.1 - p)) (min (p + T - k.1) T),
        blockCoord1Based t i *
          extCoeff p φ ((p : ℤ) - (((p + T - k.1 : ℕ) : ℤ) - (i : ℤ))) (i : ℤ) := by
  let j : ℕ := p + T - k.1
  have hk_lt : k.1 < p + T := k.isLt
  rw [Matrix.mulVec, dotProduct]
  have hfull :
      (∑ l : Fin T, residualMatrix p T φ k l * t l) =
        -∑ i ∈ Finset.Icc 1 T,
          blockCoord1Based t i * extCoeff p φ ((p : ℤ) - ((j : ℤ) - (i : ℤ))) (i : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun l _ ↦ l.1 + 1)
      (fun l _ ↦ Finset.mem_Icc.mpr ⟨by omega, l.isLt⟩)
      (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun i hi ↦ ?_)
      (fun l _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · have hl_lt : l.1 < T := l.isLt
      have hfin : (⟨l.1 + 1 - 1, by omega⟩ : Fin T) = l := by
        ext
        dsimp
      rw [blockCoord1Based_apply t (by omega) hl_lt, hfin, residualMatrix_apply]
      have hlag :
          (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) = (p : ℤ) - ((j : ℤ) - ((l.1 + 1 : ℕ) : ℤ)) := by
        change (k.1 : ℤ) + (l.1 : ℤ) + 1 - (T : ℤ) =
          (p : ℤ) - (((p + T - k.1 : ℕ) : ℤ) - ((l.1 + 1 : ℕ) : ℤ))
        omega
      rw [hlag, Nat.cast_add, Nat.cast_one]
      ring
  rw [hfull, neg_inj]
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
  · simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨le_trans (le_max_left 1 (j - p)) hi.1, le_trans hi.2 (min_le_right j T)⟩
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hi hnot
    rcases hnot with hlt | hgt
    · have hlt2 : i < j - p := by
        have h1 : 1 ≤ i := hi.1
        change i < max 1 (j - p) at hlt
        omega
      have hlag : (p : ℤ) - ((j : ℤ) - (i : ℤ)) < 0 := by omega
      rw [extCoeff_of_lt_zero p φ hlag, mul_zero]
    · have hgt2 : j < i := by
        have h2 : i ≤ T := hi.2
        change min j T < i at hgt
        omega
      have hlag : (p : ℤ) < (p : ℤ) - ((j : ℤ) - (i : ℤ)) := by omega
      rw [extCoeff_of_gt p φ hlag, mul_zero]

/-- Exact $1$-based characteristic function formula for the $T$-dimensional residual block
$\mathbf{R}_n = [R_{nT+1}, \dots, R_{(n+1)T}]$ (Theorem 1, Eq. (11) of the source):
$\Phi_{\mathbf{R}_n}(t_1, \dots, t_T) = \prod_{j=1}^T \Phi_{\xi}(t_j)
\prod_{j=1}^{p+T} \Phi_Z(-\sum_{i=\max\{1, j-p\}}^{\min\{j, T\}} t_i \phi_{p-(j-i)}(i))$. -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_eq_paper {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ)
    (t : EuclideanSpace ℝ (Fin T)) :
    charFun (P.map (residualVec T (residual p φ Y) n)) t =
      (∏ j ∈ Finset.Icc 1 T, charFun (P.map (ξ 0)) (blockCoord1Based t j)) *
      (∏ j ∈ Finset.Icc 1 (p + T),
        charFun (P.map (Z 0))
          (-∑ i ∈ Finset.Icc (max 1 (j - p)) (min j T),
            blockCoord1Based t i *
              extCoeff p φ ((p : ℤ) - ((j : ℤ) - (i : ℤ))) (i : ℤ))) := by
  rw [h.charFun_residualVec_eq_matrix_prod n t]
  congr 1
  · refine Finset.prod_bij (fun l _ ↦ l.1 + 1)
      (fun l _ ↦ Finset.mem_Icc.mpr ⟨by omega, l.isLt⟩)
      (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_)
      (fun l _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · have hl_lt : l.1 < T := l.isLt
      have hfin : (⟨l.1 + 1 - 1, by omega⟩ : Fin T) = l := by
        ext
        dsimp
      rw [blockCoord1Based_apply t (by omega) hl_lt, hfin]
  · refine Finset.prod_bij (fun k _ ↦ p + T - k.1)
      (fun k _ ↦ ?_)
      (fun a _ b _ hab ↦ ?_)
      (fun j hj ↦ ?_)
      (fun k _ ↦ ?_)
    · have hk := k.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have ha := a.isLt
      have hb := b.isLt
      exact Fin.ext (by omega)
    · simp only [Finset.mem_Icc] at hj
      refine ⟨⟨p + T - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · rw [residualMatrix_mulVec_eq_paper_sum p T φ t k]

end CharacteristicFunction

/-! ### Multivariate Gaussian law and density under Gaussian innovations and noise -/

section GaussianResiduals

/-- When innovations $\{\xi_t\}$ and additive noise $\{Z_t\}$ are i.i.d. centered Gaussian with
variances $\sigma_\xi^2$ and $\sigma_Z^2$, each $T$-dimensional residual block $\mathbf{R}_n$ has
the $T$-dimensional centered multivariate Gaussian law
$\mathcal{N}_T(\mathbf{0}, \mathbf{\Gamma}^R)$. -/
theorem IsNoiseCorruptedPAR.hasLaw_residualVec_multivariateGaussian {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianReal 0 (NNReal.mk σZSq hσZ)) P) (n : ℤ) :
    HasLaw (residualVec T (residual p φ Y) n)
      (multivariateGaussian 0 (residualCovMatrix p T φ σξSq σZSq)) P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hae : AEMeasurable (residualVec T (residual p φ Y) n) P :=
    h.aemeasurable_residualVec_aux n
  have _ : IsProbabilityMeasure (P.map (residualVec T (residual p φ Y) n)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hΓ_psd : (residualCovMatrix p T φ σξSq σZSq).PosSemidef :=
    posSemidef_residualCovMatrix_aux p T φ hσξ hσZ
  refine ⟨hae, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [h.charFun_residualVec_eq_matrix_prod n t, hξ_law.map_eq, hZ_law.map_eq,
    charFun_multivariateGaussian hΓ_psd t]
  simp_rw [charFun_gaussianReal]
  simp only [NNReal.coe_mk, Complex.ofReal_zero, mul_zero, inner_zero_right]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  let A := residualMatrix p T φ
  have hquad :
      (t ⬝ᵥ (residualCovMatrix p T φ σξSq σZSq) *ᵥ t) =
        (∑ l : Fin T, σξSq * (t l) ^ 2) + ∑ k : Fin (p + T), σZSq * ((A *ᵥ t) k) ^ 2 := by
    rw [residualCovMatrix_def, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq, Finset.mul_sum]
    ring
  push_cast [hquad]
  simp only [zero_mul, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

/-- When the residual covariance matrix $\mathbf{\Gamma}^R$ is positive definite and innovations and
noise are Gaussian, each $T$-dimensional residual block $\mathbf{R}_n$ admits a Lebesgue density. -/
theorem IsNoiseCorruptedPAR.hasPDF_residualVec_gaussian {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq)
    (hΓ_pd : (residualCovMatrix p T φ σξSq σZSq).PosDef)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianReal 0 (NNReal.mk σZSq hσZ)) P) (n : ℤ) :
    HasPDF (residualVec T (residual p φ Y) n) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian hΓ_pd
    (h.hasLaw_residualVec_multivariateGaussian hσξ hσZ hξ_law hZ_law n)

/-- When $\mathbf{\Gamma}^R$ is positive definite and innovations and noise are Gaussian, the
Lebesgue PDF of $\mathbf{R}_n$ agrees a.e. with `TauCeti.Probability.multivariateGaussianPDF 0
(residualCovMatrix p T φ σξSq σZSq)` (Eq. (8) of the source). -/
theorem IsNoiseCorruptedPAR.pdf_residualVec_gaussian_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq)
    (hΓ_pd : (residualCovMatrix p T φ σξSq σZSq).PosDef)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianReal 0 (NNReal.mk σZSq hσZ)) P) (n : ℤ) :
    pdf (residualVec T (residual p φ Y) n) P volume =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDF 0 (residualCovMatrix p T φ σξSq σZSq) :=
  TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hΓ_pd
    (h.hasLaw_residualVec_multivariateGaussian hσξ hσZ hξ_law hZ_law n)

/-- Explicit formula for the centered multivariate Gaussian density on `EuclideanSpace ℝ (Fin T)`
matching Eq. (8) of the source:
$f_{\mathbf{R}_n}(\mathbf{r}) = (2\pi)^{-T/2} |\mathbf{\Gamma}|^{-1/2}
\exp(-\frac{1}{2} \mathbf{r}^\top \mathbf{\Gamma}^{-1} \mathbf{r})$. -/
theorem multivariateGaussianPDFReal_zero_eq {T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (r : EuclideanSpace ℝ (Fin T)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 Γ r =
      (2 * Real.pi) ^ (-(T : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(r ⬝ᵥ (Γ⁻¹ *ᵥ r)) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, PiLp.inner_apply, RCLike.inner_apply, dotProduct]
  refine congrArg
    (fun s ↦ (2 * Real.pi) ^ (-(T : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) * Real.exp (-s / 2))
    (Finset.sum_congr rfl fun (i : Fin T) _ ↦ ?_)
  change starRingEnd ℝ ((Γ⁻¹ *ᵥ r.ofLp) i) * r.ofLp i = r.ofLp i * (Γ⁻¹ *ᵥ r.ofLp) i
  rw [conj_trivial]
  ring

end GaussianResiduals

/-! ### Example 1: Bivariate residual characteristic function for $T = 2, p = 1$ -/

section Example1

private lemma residualMatrix_1_2_mulVec (φ : ℕ → ℤ → ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    ((residualMatrix 1 2 φ) *ᵥ t) 0 = t 1 ∧
      ((residualMatrix 1 2 φ) *ᵥ t) 1 = t 0 - φ 1 2 * t 1 ∧
      ((residualMatrix 1 2 φ) *ᵥ t) 2 = -φ 1 1 * t 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualMatrix_apply]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualMatrix_apply,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, Nat.one_mod, Nat.cast_one]
    norm_num
    have h12 : extCoeff 1 φ 1 2 = φ 1 2 := extCoeff_natCast 1 φ le_rfl le_rfl 2
    rw [h12]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualMatrix_apply,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one]
    norm_num
    have h11 : extCoeff 1 φ 1 1 = φ 1 1 := extCoeff_natCast 1 φ le_rfl le_rfl 1
    rw [h11]
    exact Or.inl rfl

/-- Explicit characteristic function of $\mathbf{R}_n = [R_{2n+1}, R_{2n+2}]$ for a
noise-corrupted $\mathrm{PAR}(1)$ model with period $T = 2$ and Gaussian innovations and additive
noise (Example 1, Eq. (12) of the source). -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_example1_eq_exp {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianReal 0 (NNReal.mk σZSq hσZ)) P) (n : ℤ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (residualVec 2 (residual 1 φ Y) n)) t =
      Complex.exp (-(1 / 2 : ℂ) *
        ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σZSq : ℂ) + (σZSq : ℂ)) -
          2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σZSq : ℂ) +
          (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σZSq : ℂ) + (σZSq : ℂ)))) := by
  rw [h.charFun_residualVec_eq_matrix_prod n t, hξ_law.map_eq, hZ_law.map_eq,
    Fin.prod_univ_two, Fin.prod_univ_three]
  obtain ⟨hu0, hu1, hu2⟩ := residualMatrix_1_2_mulVec φ t
  rw [hu0, hu1, hu2]
  simp_rw [charFun_gaussianReal]
  simp only [NNReal.coe_mk, Complex.ofReal_zero, mul_zero, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Identification of the Example 1 ($T = 2, p = 1$) residual characteristic function with the
bivariate centered Gaussian characteristic function $\mathcal{N}_2(\mathbf{0}, \mathbf{\Gamma}^R)$
(Example 1 of the source). -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_example1_eq_multivariateGaussian {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianReal 0 (NNReal.mk σZSq hσZ)) P) (n : ℤ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (residualVec 2 (residual 1 φ Y) n)) t =
      charFun (multivariateGaussian 0 (residualCovMatrix 1 2 φ σξSq σZSq)) t := by
  rw [(h.hasLaw_residualVec_multivariateGaussian hσξ hσZ hξ_law hZ_law n).map_eq]

end Example1

end Papers.arxiv_2308_11265
