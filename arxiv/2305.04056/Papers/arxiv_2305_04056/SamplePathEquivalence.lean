module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, "A
   new approach to simulating stochastic delayed systems", arXiv:2305.04056 (v1),
   https://arxiv.org/abs/2305.04056v1, DOI: https://doi.org/10.1016/j.mbs.2020.108327. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04056.Defs
public import PaperLib.Analysis.Matrix.CovarianceFactorization
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.ProductExtension

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Associativity
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.MultiDimensional

/-!
# Sample-Path Equivalence of Multidimensional Itô SDDEs

Formalization of sample-path equivalence between multidimensional Itô stochastic delay
differential equations (SDDEs) sharing the same diffusion covariance matrix `V = G * Gᵀ` under
standard Lean axioms:

1. **Matrix Frobenius-trace and square-root integrability bridges**:
   `trace_mul_transpose_eq_sum_sq`, `matrix_entry_sq_le_trace_mul_transpose`,
   `posSemidef_cfc_sqrt_mul_transpose`, `transpose_cfc_sqrt_mul_transpose`,
   `cfc_sqrt_mul_transpose_self`, `isStronglyPredictable_diffCoeff_of_measurable`,
   `locallyBrownianIntegrable_of_mul_transpose_eq`, and
   `locallyBrownianIntegrable_cfc_sqrt_of_diff`.
2. **Forward and backward sample-path equivalence**:
   `samplePathEquivalence_forward` constructs `N` independent filtered Brownian motions
   `Wstar = (covSqrtLeftFactor G) dW + (covSqrtLeftNullProj G) dW**` on the product Wiener
   enlargement `(Ω × MultiWienerSpace (Fin N))` relative to which `(t, p) ↦ Y t p.1` solves the
   `B`-SDDE (`B = CFC.sqrt (G * Gᵀ)`). Conversely, `samplePathEquivalence_backward` constructs
   `M` independent filtered Brownian motions
   `W = (covSqrtRightFactor G) dWstar + (covSqrtRightNullProj G) dW***` on
   `(Ω × MultiWienerSpace (Fin M))` recovering the `G`-SDDE sample path from a `B`-SDDE
   solution.
3. **General equal-covariance SDDE equivalence**:
   `samplePathEquivalence_of_mul_transpose_eq`, `samplePathEquivalence_of_mul_transpose_eq_symm`,
   and `samplePathEquivalence_of_mul_transpose_eq_of_measurable` establish sample-path equivalence
   between any two `N × M` and `N × K` diffusion matrices `G` and `Q` satisfying
   `G * Gᵀ = Q * Qᵀ`.
4. **SVD formula identification and rank-deficient witness**:
   `svd_formula_eq_cfc_sqrt`, `svd_formula_eq_covSqrtLeftFactor`,
   `svd_formula_eq_covSqrtLeftNullProj`, `svd_formula_eq_covSqrtRightFactor`, and
   `svd_formula_eq_covSqrtRightNullProj` connect the Moore–Penrose covariance factors to unitary
   SVD formulas, and `exists_nontrivial_rankDeficient_samplePathEquivalence_witness` exhibits a
   nontrivial rank-`1`, `2 × 3` SDDE equivalence and dimension-`1` noise-reduction witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04056

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder

/-! ### 1. Matrix Frobenius-Trace and Square-Root Integrability Bridges -/

section MatrixTraceAndIntegrability

private lemma delayedEval_prod_fst {N q : ℕ} {Ω₁ Ω₂ : Type*} (τ : Fin q → ℝ≥0)
    (φ : ℝ → EuclideanSpace ℝ (Fin N)) (Y : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin N))
    (s : ℝ≥0) (p : Ω₁ × Ω₂) :
    delayedEval τ φ (fun t p' ↦ Y t p'.1) s p = delayedEval τ φ Y s p.1 := by
  funext k
  simp only [delayedEval_def]

/-- The trace of `A * Aᵀ` equals the sum of squares of all entries of `A`. -/
theorem trace_mul_transpose_eq_sum_sq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) : (A * Aᵀ).trace = ∑ i : n, ∑ j : m, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]

/-- Each squared entry of a real matrix `A` is bounded by `(A * Aᵀ).trace`. -/
theorem matrix_entry_sq_le_trace_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (i : n) (j : m) : (A i j) ^ 2 ≤ (A * Aᵀ).trace := by
  rw [trace_mul_transpose_eq_sum_sq]
  have hi : (A i j) ^ 2 ≤ ∑ k : m, (A i k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (A i k)) (Finset.mem_univ j)
  have hsum : ∑ k : m, (A i k) ^ 2 ≤ ∑ r : n, ∑ k : m, (A r k) ^ 2 :=
    Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (A r k))
      (Finset.mem_univ i)
  exact hi.trans hsum

/-- `CFC.sqrt (G * Gᵀ)` is positive semidefinite for any rectangular real matrix `G`. -/
theorem posSemidef_cfc_sqrt_mul_transpose {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) :
    (CFC.sqrt (G * Gᵀ)).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- `CFC.sqrt (G * Gᵀ)` is symmetric for any rectangular real matrix `G`. -/
theorem transpose_cfc_sqrt_mul_transpose {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) :
    (CFC.sqrt (G * Gᵀ))ᵀ = CFC.sqrt (G * Gᵀ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_cfc_sqrt_mul_transpose G).isHermitian.eq

/-- The symmetric matrix square root `B = CFC.sqrt (G * Gᵀ)` satisfies `B * Bᵀ = G * Gᵀ`. -/
theorem cfc_sqrt_mul_transpose_self {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) :
    CFC.sqrt (G * Gᵀ) * (CFC.sqrt (G * Gᵀ))ᵀ = G * Gᵀ := by
  have hV_psd : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  rw [transpose_cfc_sqrt_mul_transpose, CFC.sqrt_mul_sqrt_self (G * Gᵀ) hV_psd.nonneg]

private lemma isStronglyPredictable_matrix_comp {n m p r : Type*}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : ℝ≥0 → Ω → Matrix n m ℝ}
    (hA : ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ A s ω i j))
    {F : Matrix n m ℝ → Matrix p r ℝ} (hF : Measurable F) :
    ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ F (A s ω) i j) := by
  intro i j
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable (Function.uncurry A) :=
    Measurable.of_eval_matrix _ fun i' j' ↦ (hA i' j').measurable
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp (hF.comp hm)).stronglyMeasurable

private lemma isStronglyPredictable_cfc_sqrt_mul_transpose {n m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : ℝ≥0 → Ω → Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ A s ω i j)) :
    ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ CFC.sqrt (A s ω * (A s ω)ᵀ) i j) := by
  have hF : Measurable (fun G : Matrix (Fin n) (Fin m) ℝ ↦ CFC.sqrt (G * Gᵀ)) := by
    have hmul : Measurable (fun G : Matrix (Fin n) (Fin m) ℝ ↦ G * Gᵀ) := by
      refine Measurable.of_eval_matrix _ fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        ((Matrix.measurable_apply (i := i) (j := k)).mul
          (Matrix.measurable_apply (i := j) (j := k)))
    exact Matrix.measurable_cfc_sqrt.comp hmul
  exact isStronglyPredictable_matrix_comp hA hF

private lemma isStronglyPredictable_covSqrtLeftFactor {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : ℝ≥0 → Ω → Matrix n m ℝ} (hA : ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ A s ω i j)) :
    ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ Matrix.covSqrtLeftFactor (A s ω) i j) :=
  isStronglyPredictable_matrix_comp hA Matrix.measurable_covSqrtLeftFactor

private lemma isStronglyPredictable_covSqrtLeftNullProj {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : ℝ≥0 → Ω → Matrix n m ℝ} (hA : ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ A s ω i j)) :
    ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ Matrix.covSqrtLeftNullProj (A s ω) i j) :=
  isStronglyPredictable_matrix_comp hA Matrix.measurable_covSqrtLeftNullProj

private lemma isStronglyPredictable_covSqrtRightFactor {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : ℝ≥0 → Ω → Matrix n m ℝ} (hA : ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ A s ω i j)) :
    ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ Matrix.covSqrtRightFactor (A s ω) i j) :=
  isStronglyPredictable_matrix_comp hA Matrix.measurable_covSqrtRightFactor

private lemma isStronglyPredictable_covSqrtRightNullProj {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : ℝ≥0 → Ω → Matrix n m ℝ} (hA : ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ A s ω i j)) :
    ∀ i j, IsStronglyPredictable ℱ (fun s ω ↦ Matrix.covSqrtRightNullProj (A s ω) i j) :=
  isStronglyPredictable_matrix_comp hA Matrix.measurable_covSqrtRightNullProj

/-- Borel measurability of a diffusion coefficient `Q` lifts to strong predictability along any
adapted process `Y` with everywhere continuous sample paths matching `φ 0` at `t = 0`. -/
theorem isStronglyPredictable_diffCoeff_of_measurable {N K q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (τ : Fin q → ℝ≥0)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    {Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hQ : Measurable fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ Q p.1 p.2.1 p.2.2) :
    ∀ i k, IsStronglyPredictable ℱ (fun s ω ↦ Q (Y s ω) (delayedEval τ φ Y s ω) s i k) := by
  intro i k
  have hY_pred : IsStronglyPredictable ℱ Y :=
    hY_ad.stronglyAdapted.isStronglyPredictable_of_continuous hY_cont
  have hD_pred : IsStronglyPredictable ℱ (delayedEval τ φ Y) :=
    delayedEval_stronglyPredictable τ hY_ad hY_cont hφ hY0
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have ht_meas : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := ℱ.measurable_fst_predictable
  have hQik : Measurable fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
      Q p.1 p.2.1 p.2.2 i k :=
    (Matrix.measurable_apply (i := i) (j := k)).comp hQ
  exact (hQik.comp (hY_pred.measurable.prodMk
    (hD_pred.measurable.prodMk ht_meas))).stronglyMeasurable

/-- If two strongly predictable matrix-valued processes `A` and `C` satisfy
`C s ω * (C s ω)ᵀ = A s ω * (A s ω)ᵀ` `P`-almost surely for all `s`, then coordinatewise
`LocallyBrownianIntegrable` for `A` implies coordinatewise `LocallyBrownianIntegrable` for `C`. -/
theorem locallyBrownianIntegrable_of_mul_transpose_eq {n m k : Type*} [Finite n] [Fintype m]
    [Fintype k] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {A : ℝ≥0 → Ω → Matrix n m ℝ} {C : ℝ≥0 → Ω → Matrix n k ℝ}
    (hA : ∀ i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ A s ω i j))
    (hC_pred : ∀ i l, IsStronglyPredictable ℱ (fun s ω ↦ C s ω i l))
    (h_eq : ∀ᵐ ω ∂P, ∀ s, C s ω * (C s ω)ᵀ = A s ω * (A s ω)ᵀ) :
    ∀ i l, LocallyBrownianIntegrable ℱ P (fun s ω ↦ C s ω i l) := by
  have := Fintype.ofFinite n
  intro i l
  refine ⟨hC_pred i l, ?_⟩
  have hA_all : ∀ᵐ ω ∂P, ∀ r j, ∀ T : ℝ≥0, MemLp (fun s ↦ A s ω r j) 2
      ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j ↦ (hA r j).ae_memLp
  filter_upwards [hA_all, h_eq] with ω hω hω_eq T
  let μT := (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hC_meas : Measurable (fun s : ℝ≥0 ↦ C s ω i l) :=
    ((hC_pred i l).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)
  have hsum_int : Integrable (fun s ↦ ∑ r : n, ∑ j : m, (A s ω r j) ^ 2) μT :=
    integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hω r j T).integrable_sq
  have hC_sq_int : Integrable (fun s ↦ (C s ω i l) ^ 2) μT := by
    refine hsum_int.mono' ((hC_meas.pow_const 2).aestronglyMeasurable) (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (C s ω i l) ^ 2 ≤ (C s ω * (C s ω)ᵀ).trace :=
          matrix_entry_sq_le_trace_mul_transpose (C s ω) i l
      _ = (A s ω * (A s ω)ᵀ).trace := by rw [hω_eq s]
      _ = ∑ r : n, ∑ j : m, (A s ω r j) ^ 2 := trace_mul_transpose_eq_sum_sq (A s ω)
  exact (memLp_two_iff_integrable_sq hC_meas.aestronglyMeasurable).mpr hC_sq_int

/-- Coordinatewise `LocallyBrownianIntegrable` for a diffusion matrix process `A` automatically
transfers to `CFC.sqrt (A * Aᵀ)`. -/
theorem locallyBrownianIntegrable_cfc_sqrt_of_diff {n m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {A : ℝ≥0 → Ω → Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ A s ω i j)) :
    ∀ i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ CFC.sqrt (A s ω * (A s ω)ᵀ) i j) :=
  locallyBrownianIntegrable_of_mul_transpose_eq hA
    (isStronglyPredictable_cfc_sqrt_mul_transpose fun i j ↦ (hA i j).isStronglyPredictable)
    (.of_forall fun ω s ↦ cfc_sqrt_mul_transpose_self (A s ω))

end MatrixTraceAndIntegrability

/-! ### 2. Forward and Backward Sample-Path Equivalence (Theorem 2.2) -/

section SamplePathEquivalence

private lemma multiLocalItoIntegral_prod_multiWiener_elim_zero_indist {ι₁ ι₂ Ω : Type*}
    [Fintype ι₁] [Fintype ι₂] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ι₁ → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {H₁ : ι₁ → ℝ≥0 → Ω → ℝ} (hH₁ : ∀ k, LocallyBrownianIntegrable ℱ P (H₁ k)) :
    multiLocalItoIntegral (hW.prod_multiWiener ι₂)
        (Sum.elim (fun k s p ↦ H₁ k s p.1) (fun (_ : ι₂) (_ : ℝ≥0) _ ↦ (0 : ℝ)))
        ≡ᵐ[P.prod (multiWienerMeasure ι₂)]
      fun t p ↦ multiLocalItoIntegral hW H₁ t p.1 := by
  have := hW.isProbabilityMeasure
  let ℱ₂ := multiWienerFiltration ι₂
  let P₂ := multiWienerMeasure ι₂
  let hW₂ := isFilteredIndepPreBrownian_multiWiener ι₂
  have hcW₂ (l : ι₂) : ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ multiWienerCoord l t ω₂) :=
    .of_forall (continuous_multiWienerCoord l)
  have h0_lbi (l : ι₂) :
      LocallyBrownianIntegrable ℱ₂ P₂ (fun (_ : ℝ≥0) (_ : MultiWienerSpace ι₂) ↦ (0 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := P₂)).mpr stronglyMeasurable_const
  have hsum :
      multiLocalItoIntegral (hW.prod_multiWiener ι₂)
          (Sum.elim (fun k s p ↦ H₁ k s p.1) (fun (_ : ι₂) (_ : ℝ≥0) _ ↦ (0 : ℝ)))
          ≡ᵐ[P.prod P₂]
        fun t p ↦ multiLocalItoIntegral hW H₁ t p.1 +
          multiLocalItoIntegral hW₂ (fun (_ : ι₂) (_ : ℝ≥0) _ ↦ (0 : ℝ)) t p.2 :=
    multiLocalItoIntegral_prod_sumElim_indist hW hW₂ hcW hcW₂ hH₁ h0_lbi
  have hz : multiLocalItoIntegral hW₂ (fun (_ : ι₂) (_ : ℝ≥0) _ ↦ (0 : ℝ)) ≡ᵐ[P₂] 0 := by
    have hcoord (l : ι₂) :
        (hW₂.coord_isFilteredPreBrownianReal l).localItoIntegral 0 ≡ᵐ[P₂] 0 :=
      (hW₂.coord_isFilteredPreBrownianReal l).localItoIntegral_zero_indist (hcW₂ l)
    filter_upwards [ae_all_iff.mpr hcoord] with ω₂ hω₂ t
    simp only [multiLocalItoIntegral_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ hω₂ l t
  refine hsum.trans ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp t
  simp only [Pi.zero_apply] at hp
  rw [hp, add_zero]

/-- **Forward sample-path equivalence**: given a solution `Y` of the `N × M` Itô SDDE with
diffusion matrix `G` driven by `M` independent filtered Brownian motions `W` on `(Ω, ℱ, P)`, on
the product enlargement `(Ω × MultiWienerSpace (Fin N), ℱ.prod ..., P.prod ...)` there exist `N`
independent filtered Brownian motions `Wstar` (`(covSqrtLeftFactor G) dW + (covSqrtLeftNullProj G)
dW**`) relative to which `(t, p) ↦ Y t p.1` solves the `N × N` symmetric square-root SDDE with
diffusion matrix `B = CFC.sqrt (G * Gᵀ)`. -/
theorem samplePathEquivalence_forward {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY : IsItoSDDESolution hW τ φ f G Y T) :
    ∃ (Wstar : Fin N → ℝ≥0 → Ω × MultiWienerSpace (Fin N) → ℝ)
      (hWstar : IsFilteredIndepPreBrownian (ℱ.prod (multiWienerFiltration (Fin N))) Wstar
        (P.prod (multiWienerMeasure (Fin N)))),
      (∀ i, ∀ᵐ p ∂(P.prod (multiWienerMeasure (Fin N))), Continuous (fun t ↦ Wstar i t p)) ∧
      (∀ i, Wstar i = indepMultiIto (hW.prod_multiWiener (Fin N))
        (Sum.elim
          (fun k s p ↦ Matrix.covSqrtLeftFactor
            (G (Y s p.1) (delayedEval τ φ Y s p.1) s) i k)
          (fun j s p ↦ Matrix.covSqrtLeftNullProj
            (G (Y s p.1) (delayedEval τ φ Y s p.1) s) i j))) ∧
      IsItoSDDESolution hWstar τ φ f (fun y yD s ↦ CFC.sqrt (G y yD s * (G y yD s)ᵀ))
        (fun t p ↦ Y t p.1) T := by
  have := hW.isProbabilityMeasure
  rw [isItoSDDESolution_iff] at hY
  let Ω' := Ω × MultiWienerSpace (Fin N)
  let ℱ' := ℱ.prod (multiWienerFiltration (Fin N))
  let P' := P.prod (multiWienerMeasure (Fin N))
  let G_eval (s : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin M) ℝ :=
    G (Y s ω) (delayedEval τ φ Y s ω) s
  let B_eval (s : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
    CFC.sqrt (G_eval s ω * (G_eval s ω)ᵀ)
  have hG_lbi : ∀ i k, LocallyBrownianIntegrable ℱ P (fun s ω ↦ G_eval s ω i k) := hY.2.2.2.1
  have hG_pred : ∀ i k, IsStronglyPredictable ℱ (fun s ω ↦ G_eval s ω i k) := fun i k ↦
    (hG_lbi i k).isStronglyPredictable
  have hB_lbi : ∀ i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ B_eval s ω i j) :=
    locallyBrownianIntegrable_cfc_sqrt_of_diff hG_lbi
  let hW' := hW.prod_multiWiener (Fin N)
  let hcW' := hW.prod_multiWiener_ae_continuous (Fin N) hcW
  let M_block (i : Fin N) : Fin M ⊕ Fin N → ℝ≥0 → Ω' → ℝ :=
    Sum.elim (fun k s p ↦ Matrix.covSqrtLeftFactor (G_eval s p.1) i k)
      (fun j s p ↦ Matrix.covSqrtLeftNullProj (G_eval s p.1) i j)
  have hM_pred : ∀ i x, IsStronglyPredictable ℱ' (M_block i x) := by
    intro i x
    cases x with
    | inl k =>
      exact (isStronglyPredictable_covSqrtLeftFactor hG_pred i k).prod_fst
        (multiWienerFiltration (Fin N))
    | inr j =>
      exact (isStronglyPredictable_covSqrtLeftNullProj hG_pred i j).prod_fst
        (multiWienerFiltration (Fin N))
  have hM_bdd : ∀ i x s p, |M_block i x s p| ≤ 1 := by
    intro i x s p
    cases x with
    | inl k => exact Matrix.norm_covSqrtLeftFactor_entry_le_one (G_eval s p.1) i k
    | inr j => exact Matrix.norm_covSqrtLeftNullProj_entry_le_one (G_eval s p.1) i j
  have hM_orth : ∀ i j s p, ∑ x : Fin M ⊕ Fin N, M_block i x s p * M_block j x s p =
      if i = j then 1 else 0 := by
    intro i j s p
    simp only [Fintype.sum_sum_type, M_block, Sum.elim_inl, Sum.elim_inr]
    have hcomp := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
      (Matrix.covSqrtLeftFactor_mul_transpose_add (G_eval s p.1))
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply] using hcomp
  let Wstar : Fin N → ℝ≥0 → Ω' → ℝ := fun i ↦ indepMultiIto hW' (M_block i)
  have hWstar_pair := isFilteredIndepPreBrownian_of_rowOrthonormal_itoIntegral
    hW' hcW' M_block hM_pred hM_orth
  have hWstar_eq :
      (fun i t p ↦ ∑ x : Fin M ⊕ Fin N,
        (hW'.coord_isFilteredPreBrownianReal x).itoIntegral (M_block i x) t p) = Wstar :=
    funext fun i ↦ (indepMultiIto_def hW' (M_block i)).symm
  have hWstar : IsFilteredIndepPreBrownian ℱ' Wstar P' := hWstar_eq ▸ hWstar_pair.1
  have hcWstar : ∀ i, ∀ᵐ p ∂P', Continuous (fun t ↦ Wstar i t p) := hWstar_eq ▸ hWstar_pair.2
  have hB_lbi' (i j : Fin N) :
      LocallyBrownianIntegrable ℱ' P' (fun s p ↦ B_eval s p.1 i j) :=
    (hB_lbi i j).prod_fst (multiWienerFiltration (Fin N))
  have hIto_eq (i : Fin N) :
      multiLocalItoIntegral hWstar (fun j s p ↦ B_eval s p.1 i j) ≡ᵐ[P']
        fun t p ↦ multiLocalItoIntegral hW (fun k s ω ↦ G_eval s ω i k) t p.1 := by
    have hassoc := multiLocalItoIntegral_sum_itoIntegral_indist hW' hcW' hM_pred hM_bdd
      hWstar hcWstar (fun _ ↦ .rfl) (hB_lbi' i)
    have hprod_eq :
        (fun x s (p : Ω') ↦ ∑ j : Fin N, B_eval s p.1 i j * M_block j x s p) =
          Sum.elim (fun k s p ↦ G_eval s p.1 i k) (fun (_ : Fin N) (_ : ℝ≥0) _ ↦ (0 : ℝ)) := by
      ext x s p
      cases x with
      | inl k =>
        have hfac := congrArg (fun M : Matrix (Fin N) (Fin M) ℝ ↦ M i k)
          (Matrix.cfc_sqrt_mul_transpose_covSqrtLeftFactor (G_eval s p.1))
        simpa [M_block, B_eval, Matrix.mul_apply] using hfac
      | inr l =>
        have hnull := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i l)
          (Matrix.cfc_sqrt_mul_transpose_covSqrtLeftNullProj (G_eval s p.1))
        simpa [M_block, B_eval, Matrix.mul_apply] using hnull
    rw [hprod_eq] at hassoc
    exact hassoc.trans (multiLocalItoIntegral_prod_multiWiener_elim_zero_indist hW hcW (hG_lbi i))
  refine ⟨Wstar, hWstar, hcWstar, fun _ ↦ rfl, ?_⟩
  rw [isItoSDDESolution_iff]
  simp_rw [delayedEval_prod_fst]
  refine ⟨hY.1.prod_fst (multiWienerFiltration (Fin N)),
    Measure.quasiMeasurePreserving_fst.ae hY.2.1,
    Measure.quasiMeasurePreserving_fst.ae hY.2.2.1,
    fun i j ↦ hB_lbi' i j,
    fun i ↦ ae_integrableOn_Iic_prod_fst (hY.2.2.2.2.1 i), fun i ↦ ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hY.2.2.2.2.2 i), hIto_eq i]
    with p hp hIto t ht
  have h1 := hp t ht
  rw [hIto t]
  exact h1

/-- **Backward sample-path equivalence**: given a solution `Ystar` of the symmetric `N × N`
square-root Itô SDDE with diffusion matrix `B = CFC.sqrt (G * Gᵀ)` driven by `N` independent
filtered Brownian motions `Wstar` on `(Ω, ℱ, P)` such that `G` is strongly predictable along
`(Ystar, delayedEval τ φ Ystar)`, on `(Ω × MultiWienerSpace (Fin M), ℱ.prod ..., P.prod ...)`
there exist `M` independent filtered Brownian motions `W` (`(covSqrtRightFactor G) dWstar +
(covSqrtRightNullProj G) dW***`) relative to which `(t, p) ↦ Ystar t p.1` solves the `N × M`
Itô SDDE with diffusion matrix `G`. -/
theorem samplePathEquivalence_backward {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Wstar : Fin N → ℝ≥0 → Ω → ℝ}
    (hWstar : IsFilteredIndepPreBrownian ℱ Wstar P)
    (hcWstar : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ Wstar i t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Ystar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hYstar : IsItoSDDESolution hWstar τ φ f
      (fun y yD s ↦ CFC.sqrt (G y yD s * (G y yD s)ᵀ)) Ystar T)
    (hG_pred : ∀ i k,
      IsStronglyPredictable ℱ (fun s ω ↦ G (Ystar s ω) (delayedEval τ φ Ystar s ω) s i k)) :
    ∃ (W : Fin M → ℝ≥0 → Ω × MultiWienerSpace (Fin M) → ℝ)
      (hW : IsFilteredIndepPreBrownian (ℱ.prod (multiWienerFiltration (Fin M))) W
        (P.prod (multiWienerMeasure (Fin M)))),
      (∀ k, ∀ᵐ p ∂(P.prod (multiWienerMeasure (Fin M))), Continuous (fun t ↦ W k t p)) ∧
      (∀ k, W k = indepMultiIto (hWstar.prod_multiWiener (Fin M))
        (Sum.elim
          (fun i s p ↦ Matrix.covSqrtRightFactor
            (G (Ystar s p.1) (delayedEval τ φ Ystar s p.1) s) k i)
          (fun l s p ↦ Matrix.covSqrtRightNullProj
            (G (Ystar s p.1) (delayedEval τ φ Ystar s p.1) s) k l))) ∧
      IsItoSDDESolution hW τ φ f G (fun t p ↦ Ystar t p.1) T := by
  have := hWstar.isProbabilityMeasure
  rw [isItoSDDESolution_iff] at hYstar
  let Ω' := Ω × MultiWienerSpace (Fin M)
  let ℱ' := ℱ.prod (multiWienerFiltration (Fin M))
  let P' := P.prod (multiWienerMeasure (Fin M))
  let G_eval (s : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin M) ℝ :=
    G (Ystar s ω) (delayedEval τ φ Ystar s ω) s
  let B_eval (s : ℝ≥0) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
    CFC.sqrt (G_eval s ω * (G_eval s ω)ᵀ)
  have hB_lbi : ∀ i j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ B_eval s ω i j) :=
    hYstar.2.2.2.1
  have hG_lbi : ∀ i k, LocallyBrownianIntegrable ℱ P (fun s ω ↦ G_eval s ω i k) :=
    locallyBrownianIntegrable_of_mul_transpose_eq hB_lbi hG_pred
      (.of_forall fun ω s ↦ (cfc_sqrt_mul_transpose_self (G_eval s ω)).symm)
  let hWstar' := hWstar.prod_multiWiener (Fin M)
  let hcWstar' := hWstar.prod_multiWiener_ae_continuous (Fin M) hcWstar
  let M_back (k : Fin M) : Fin N ⊕ Fin M → ℝ≥0 → Ω' → ℝ :=
    Sum.elim (fun i s p ↦ Matrix.covSqrtRightFactor (G_eval s p.1) k i)
      (fun l s p ↦ Matrix.covSqrtRightNullProj (G_eval s p.1) k l)
  have hM_pred : ∀ k x, IsStronglyPredictable ℱ' (M_back k x) := by
    intro k x
    cases x with
    | inl i =>
      exact (isStronglyPredictable_covSqrtRightFactor hG_pred k i).prod_fst
        (multiWienerFiltration (Fin M))
    | inr l =>
      exact (isStronglyPredictable_covSqrtRightNullProj hG_pred k l).prod_fst
        (multiWienerFiltration (Fin M))
  have hM_bdd : ∀ k x s p, |M_back k x s p| ≤ 1 := by
    intro k x s p
    cases x with
    | inl i => exact Matrix.norm_covSqrtRightFactor_entry_le_one (G_eval s p.1) k i
    | inr l => exact Matrix.norm_covSqrtRightNullProj_entry_le_one (G_eval s p.1) k l
  have hM_orth : ∀ k₁ k₂ s p, ∑ x : Fin N ⊕ Fin M, M_back k₁ x s p * M_back k₂ x s p =
      if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂ s p
    simp only [Fintype.sum_sum_type, M_back, Sum.elim_inl, Sum.elim_inr]
    have hcomp := congrArg (fun M : Matrix (Fin M) (Fin M) ℝ ↦ M k₁ k₂)
      (Matrix.covSqrtRightFactor_mul_transpose_add (G_eval s p.1))
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply] using hcomp
  let W : Fin M → ℝ≥0 → Ω' → ℝ := fun k ↦ indepMultiIto hWstar' (M_back k)
  have hW_pair := isFilteredIndepPreBrownian_of_rowOrthonormal_itoIntegral
    hWstar' hcWstar' M_back hM_pred hM_orth
  have hW_eq :
      (fun k t p ↦ ∑ x : Fin N ⊕ Fin M,
        (hWstar'.coord_isFilteredPreBrownianReal x).itoIntegral (M_back k x) t p) = W :=
    funext fun k ↦ (indepMultiIto_def hWstar' (M_back k)).symm
  have hW : IsFilteredIndepPreBrownian ℱ' W P' := hW_eq ▸ hW_pair.1
  have hcW : ∀ k, ∀ᵐ p ∂P', Continuous (fun t ↦ W k t p) := hW_eq ▸ hW_pair.2
  have hG_lbi' (i : Fin N) (k : Fin M) :
      LocallyBrownianIntegrable ℱ' P' (fun s p ↦ G_eval s p.1 i k) :=
    (hG_lbi i k).prod_fst (multiWienerFiltration (Fin M))
  have hIto_eq (i : Fin N) :
      multiLocalItoIntegral hW (fun k s p ↦ G_eval s p.1 i k) ≡ᵐ[P']
        fun t p ↦ multiLocalItoIntegral hWstar (fun j s ω ↦ B_eval s ω i j) t p.1 := by
    have hassoc := multiLocalItoIntegral_sum_itoIntegral_indist hWstar' hcWstar' hM_pred hM_bdd
      hW hcW (fun _ ↦ .rfl) (hG_lbi' i)
    have hprod_eq :
        (fun x s (p : Ω') ↦ ∑ k : Fin M, G_eval s p.1 i k * M_back k x s p) =
          Sum.elim (fun j s p ↦ B_eval s p.1 i j) (fun (_ : Fin M) (_ : ℝ≥0) _ ↦ (0 : ℝ)) := by
      ext x s p
      cases x with
      | inl j =>
        have hfac := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
          (Matrix.mul_covSqrtRightFactor_transpose (G_eval s p.1))
        simpa [M_back, B_eval, Matrix.mul_apply] using hfac
      | inr l =>
        have hnull := congrArg (fun M : Matrix (Fin N) (Fin M) ℝ ↦ M i l)
          (Matrix.mul_covSqrtRightNullProj (G_eval s p.1))
        simpa [M_back, Matrix.mul_apply] using hnull
    rw [hprod_eq] at hassoc
    exact hassoc.trans
      (multiLocalItoIntegral_prod_multiWiener_elim_zero_indist hWstar hcWstar (hB_lbi i))
  refine ⟨W, hW, hcW, fun _ ↦ rfl, ?_⟩
  rw [isItoSDDESolution_iff]
  simp_rw [delayedEval_prod_fst]
  refine ⟨hYstar.1.prod_fst (multiWienerFiltration (Fin M)),
    Measure.quasiMeasurePreserving_fst.ae hYstar.2.1,
    Measure.quasiMeasurePreserving_fst.ae hYstar.2.2.1,
    fun i k ↦ hG_lbi' i k,
    fun i ↦ ae_integrableOn_Iic_prod_fst (hYstar.2.2.2.2.1 i), fun i ↦ ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hYstar.2.2.2.2.2 i), hIto_eq i]
    with p hp hIto t ht
  have h1 := hp t ht
  rw [hIto t]
  exact h1

end SamplePathEquivalence

/-! ### 3. General `G * Gᵀ = Q * Qᵀ` Sample-Path Equivalence Corollary -/

section EqualCovarianceCorollary

/-- **General equal-covariance sample-path equivalence**: if `G` and `Q` have identical
diffusion covariance `G * Gᵀ = Q * Qᵀ` and `Q` is strongly predictable along `(Y, delayedEval τ φ
Y)`, then any solution `Y` of the `G`-SDDE on `(Ω, ℱ, P)` is also a sample-path solution `(t, p)
↦ Y t p.1.1` of the `Q`-SDDE on the doubly enlarged product Wiener space `((Ω × MultiWienerSpace
(Fin N)) × MultiWienerSpace (Fin K))`. -/
theorem samplePathEquivalence_of_mul_transpose_eq {N M K q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY : IsItoSDDESolution hW τ φ f G Y T)
    (hGQ : ∀ y yD s, G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ)
    (hQ_pred : ∀ i k,
      IsStronglyPredictable ℱ (fun s ω ↦ Q (Y s ω) (delayedEval τ φ Y s ω) s i k)) :
    ∃ (WQ : Fin K → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin K))) WQ
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ τ φ f Q (fun t p ↦ Y t p.1.1) T := by
  obtain ⟨Wstar, hWstar, hcWstar, -, hYstar⟩ :=
    samplePathEquivalence_forward hW hcW τ φ f G Y T hY
  have hB_eq : (fun y yD s ↦ CFC.sqrt (G y yD s * (G y yD s)ᵀ)) =
      fun y yD s ↦ CFC.sqrt (Q y yD s * (Q y yD s)ᵀ) := by
    funext y yD s
    rw [hGQ y yD s]
  rw [hB_eq] at hYstar
  have hQ_pred₁ : ∀ i k, IsStronglyPredictable (ℱ.prod (multiWienerFiltration (Fin N)))
      (fun s p ↦ Q (Y s p.1) (delayedEval τ φ (fun t p' ↦ Y t p'.1) s p) s i k) :=
    fun i k ↦ by
      simpa only [delayedEval_prod_fst] using
        (hQ_pred i k).prod_fst (multiWienerFiltration (Fin N))
  obtain ⟨WQ, hWQ, hcWQ, -, hYQ⟩ :=
    samplePathEquivalence_backward hWstar hcWstar τ φ f Q (fun t p ↦ Y t p.1) T hYstar hQ_pred₁
  exact ⟨WQ, hWQ, hcWQ, hYQ⟩

/-- Symmetric converse of `samplePathEquivalence_of_mul_transpose_eq`: under `G * Gᵀ = Q * Qᵀ`,
any solution of the `Q`-SDDE induces a sample-path solution of the `G`-SDDE on an enlarged
product Wiener space whenever `G` is strongly predictable along the solution. -/
theorem samplePathEquivalence_of_mul_transpose_eq_symm {N M K q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {WQ : Fin K → ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredIndepPreBrownian ℱ WQ P)
    (hcWQ : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ WQ k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY : IsItoSDDESolution hWQ τ φ f Q Y T)
    (hGQ : ∀ y yD s, G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ)
    (hG_pred : ∀ i m,
      IsStronglyPredictable ℱ (fun s ω ↦ G (Y s ω) (delayedEval τ φ Y s ω) s i m)) :
    ∃ (WG : Fin M → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin M) → ℝ)
      (hWG : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin M))) WG
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin M)))),
      (∀ m, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin M))),
        Continuous (fun t ↦ WG m t p)) ∧
      IsItoSDDESolution hWG τ φ f G (fun t p ↦ Y t p.1.1) T :=
  samplePathEquivalence_of_mul_transpose_eq hWQ hcWQ τ φ f Q G Y T hY
    (fun y yD s ↦ (hGQ y yD s).symm) hG_pred

/-- Equal-covariance sample-path equivalence from Borel measurability of `Q` when the solution
`Y` has everywhere continuous sample paths matching a continuous initial history `φ` on
`(-∞, 0]`. -/
theorem samplePathEquivalence_of_mul_transpose_eq_of_measurable {N M K q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY : IsItoSDDESolution hW τ φ f G Y T)
    (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hGQ : ∀ y yD s, G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ)
    (hQ_meas : Measurable fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ Q p.1 p.2.1 p.2.2) :
    ∃ (WQ : Fin K → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin K))) WQ
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ τ φ f Q (fun t p ↦ Y t p.1.1) T :=
  samplePathEquivalence_of_mul_transpose_eq hW hcW τ φ f G Q Y T hY hGQ
    (isStronglyPredictable_diffCoeff_of_measurable τ ((isItoSDDESolution_iff ..).mp hY).1
      hY_cont hφ hY0 hQ_meas)

end EqualCovarianceCorollary

/-! ### 4. Exact SVD Formula Identification and Rank-Deficient Witness -/

section SVDAndWitness

private lemma hermitianPseudoInverse_eq_pinv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : A.hermitianPseudoInverse = A.pinv :=
  (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨Matrix.mul_hermitianPseudoInverse_mul hA,
      Matrix.hermitianPseudoInverse_mul_self_mul A,
      Matrix.isHermitian_mul_hermitianPseudoInverse A,
      Matrix.isHermitian_hermitianPseudoInverse_mul A⟩).symm

/-- Real SVD representation of `CFC.sqrt (G * Gᵀ)` as `P * (C * Cᵀ)^{1/2} * Pᵀ`. -/
theorem svd_formula_eq_cfc_sqrt {n m : ℕ} {G : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.UnitarySVD ℝ n m} (hD : D.IsUnitarySVD G) :
    D.U * CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ = CFC.sqrt (G * Gᵀ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.cfc_sqrt_mul_conjTranspose_eq.symm

/-- Real SVD identification for the left covariance square-root factor:
`P * [(C * Cᵀ)^{1/2}]^+ * C * Q = Matrix.covSqrtLeftFactor G` (where `P = D.U`,
`C = D.sigmaMatrix`, and `Q = D.Vᵀ`). -/
theorem svd_formula_eq_covSqrtLeftFactor {n m : ℕ} {G : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.UnitarySVD ℝ n m} (hD : D.IsUnitarySVD G) :
    D.U * (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ)).pinv * D.sigmaMatrix * D.Vᵀ =
      Matrix.covSqrtLeftFactor G := by
  have hQ_herm : (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ)).IsHermitian :=
    (posSemidef_cfc_sqrt_mul_transpose D.sigmaMatrix).isHermitian
  rw [← hermitianPseudoInverse_eq_pinv hQ_herm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.covSqrtLeftFactor_eq.symm

/-- Real SVD identification for the left nullspace orthogonal projector:
`P * (1 - (C * Cᵀ)^{1/2} * [(C * Cᵀ)^{1/2}]^+) * Pᵀ = Matrix.covSqrtLeftNullProj G`. -/
theorem svd_formula_eq_covSqrtLeftNullProj {n m : ℕ} {G : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.UnitarySVD ℝ n m} (hD : D.IsUnitarySVD G) :
    D.U * (1 - CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ) *
        (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ)).pinv) * D.Uᵀ =
      Matrix.covSqrtLeftNullProj G := by
  have hQ_herm : (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ)).IsHermitian :=
    (posSemidef_cfc_sqrt_mul_transpose D.sigmaMatrix).isHermitian
  rw [← hermitianPseudoInverse_eq_pinv hQ_herm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.covSqrtLeftNullProj_eq.symm

/-- Real SVD identification for the right covariance square-root factor:
`Qᵀ * C^+ * (C * Cᵀ)^{1/2} * Pᵀ = Matrix.covSqrtRightFactor G` (where `P = D.U`,
`C = D.sigmaMatrix`, and `Q = D.Vᵀ`). -/
theorem svd_formula_eq_covSqrtRightFactor {n m : ℕ} {G : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.UnitarySVD ℝ n m} (hD : D.IsUnitarySVD G) :
    D.V * D.sigmaMatrix.pinv * CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ =
      Matrix.covSqrtRightFactor G := by
  rw [D.pinv_sigmaMatrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.covSqrtRightFactor_eq.symm

/-- Real SVD identification for the right nullspace orthogonal projector:
`Qᵀ * (1 - C^+ * C) * Q = Matrix.covSqrtRightNullProj G`. -/
theorem svd_formula_eq_covSqrtRightNullProj {n m : ℕ} {G : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.UnitarySVD ℝ n m} (hD : D.IsUnitarySVD G) :
    D.V * (1 - D.sigmaMatrix.pinv * D.sigmaMatrix) * D.Vᵀ = Matrix.covSqrtRightNullProj G := by
  rw [D.pinv_sigmaMatrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.covSqrtRightNullProj_eq.symm

/-- Non-vacuous rank-deficient (`N = 2, M = 3`, rank `1`) SDDE sample-path equivalence witness on
`MultiWienerSpace (Fin 3)` demonstrating nonzero left and right nullspace projectors, forward
sample-path equivalence to the `2 × 2` symmetric square-root SDDE, and `2 × 1` equal-covariance
dimension reduction. -/
theorem exists_nontrivial_rankDeficient_samplePathEquivalence_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (φ : ℝ → EuclideanSpace ℝ (Fin 2))
      (G₀ : Matrix (Fin 2) (Fin 3) ℝ) (Q₀ : Matrix (Fin 2) (Fin 1) ℝ)
      (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧ G₀.rank = 1 ∧
      Matrix.covSqrtLeftNullProj G₀ ≠ 0 ∧ Matrix.covSqrtRightNullProj G₀ ≠ 0 ∧
      G₀ * G₀ᵀ = Q₀ * Q₀ᵀ ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) ∧
      IsItoSDDESolution hW (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ (fun _ yτ _ ↦ yτ 0)
        (fun _ _ _ ↦ G₀) Y (1 / 2) ∧
      (∃ (Wstar : Fin 2 → ℝ≥0 → Ω × MultiWienerSpace (Fin 2) → ℝ)
        (hWstar : IsFilteredIndepPreBrownian (ℱ.prod (multiWienerFiltration (Fin 2))) Wstar
          (P.prod (multiWienerMeasure (Fin 2)))),
        (∀ i, ∀ᵐ p ∂(P.prod (multiWienerMeasure (Fin 2))), Continuous (fun t ↦ Wstar i t p)) ∧
        IsItoSDDESolution hWstar (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ (fun _ yτ _ ↦ yτ 0)
          (fun _ _ _ ↦ CFC.sqrt (G₀ * G₀ᵀ)) (fun t p ↦ Y t p.1) (1 / 2)) ∧
      (∃ (WQ : Fin 1 → ℝ≥0 → (Ω × MultiWienerSpace (Fin 2)) × MultiWienerSpace (Fin 1) → ℝ)
        (hWQ : IsFilteredIndepPreBrownian
          ((ℱ.prod (multiWienerFiltration (Fin 2))).prod (multiWienerFiltration (Fin 1))) WQ
          ((P.prod (multiWienerMeasure (Fin 2))).prod (multiWienerMeasure (Fin 1)))),
        (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin 2))).prod (multiWienerMeasure (Fin 1))),
          Continuous (fun t ↦ WQ k t p)) ∧
        IsItoSDDESolution hWQ (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ (fun _ yτ _ ↦ yτ 0)
          (fun _ _ _ ↦ Q₀) (fun t p ↦ Y t p.1.1) (1 / 2)) := by
  let Ω := MultiWienerSpace (Fin 3)
  let P := multiWienerMeasure (Fin 3)
  let ℱ := multiWienerFiltration (Fin 3)
  let W : Fin 3 → ℝ≥0 → Ω → ℝ := multiWienerCoord
  have hW : IsFilteredIndepPreBrownian ℱ W P := isFilteredIndepPreBrownian_multiWiener (Fin 3)
  have hW_cont (k : Fin 3) : ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun ω : Ω ↦ (ω 0 0 : C(unitInterval, ℝ)) 0) h)⟩
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ c₀
  let G₀ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else if j = 2 then 4 else 0) else 0
  let Q₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 5 else 0
  have hwit := Matrix.covSqrt_real_two_three_rank_one_witness
  have hG₀_rank : G₀.rank = 1 := hwit.1
  have hLNull_ne : Matrix.covSqrtLeftNullProj G₀ ≠ 0 := by
    rw [hwit.2.2.2.1]
    exact hwit.2.2.2.2.2.2.1
  have hRNull_ne : Matrix.covSqrtRightNullProj G₀ ≠ 0 := by
    rw [hwit.2.2.2.2.2.1]
    exact hwit.2.2.2.2.2.2.2.1
  have hGQ : G₀ * G₀ᵀ = Q₀ * Q₀ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G₀, Q₀, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    WithLp.toLp 2 ![1 + (3 * W 0 t ω + 4 * W 2 t ω) + (t : ℝ), 2 + (t : ℝ) * 2]
  have hY_ad : Adapted ℱ Y := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact (measurable_const.add
        ((measurable_const.mul (adapted_multiWienerCoord 0 t)).add
          (measurable_const.mul (adapted_multiWienerCoord 2 t)))).add measurable_const
    · exact measurable_const
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := .of_forall fun ω ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_const.add
          ((continuous_const.mul (continuous_multiWienerCoord 0 ω)).add
            (continuous_const.mul (continuous_multiWienerCoord 2 ω)))).add NNReal.continuous_coe
      · exact continuous_const.add (NNReal.continuous_coe.mul continuous_const))
  have hY0 : Y 0 =ᵐ[P] fun _ ↦ φ 0 := .of_forall fun ω ↦ by
    ext i; fin_cases i <;> simp [Y, φ, c₀, W, multiWienerCoord_zero]
  have h_delay {s : ℝ≥0} (hs : s ≤ 1 / 2) (ω : Ω) :
      delayedEval (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ Y s ω 0 = c₀ :=
    delayedEval_of_lt _ φ Y (lt_of_le_of_lt hs (by norm_num))
  have hIto (i : Fin 2) : multiLocalItoIntegral hW
      (fun k (_ : ℝ≥0) (_ : Ω) ↦ G₀ i k) ≡ᵐ[P] fun t ω ↦
        if i = 0 then 3 * W 0 t ω + 4 * W 2 t ω else 0 := by
    have hc (k : Fin 3) : (hW.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun _ _ ↦ G₀ i k) ≡ᵐ[P] fun t ω ↦ G₀ i k * W k t ω := by
      refine ((hW.coord_isFilteredPreBrownianReal k).localItoIntegral_const_indist (hW_cont k)
        stronglyMeasurable_const).trans ?_
      exact .of_forall fun ω t ↦ by simp [W, multiWienerCoord_zero]
    filter_upwards [hc 0, hc 1, hc 2] with ω h0 h1 h2 t
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_three, h0 t, h1 t, h2 t]
    fin_cases i <;> simp [G₀]
  have hY_sol : IsItoSDDESolution hW (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ (fun _ yτ _ ↦ yτ 0)
      (fun _ _ _ ↦ G₀) Y (1 / 2) := by
    rw [isItoSDDESolution_iff]
    refine ⟨hY_ad, hY_cont, hY0,
      fun _ _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
      fun i ↦ .of_forall fun ω ↦ (integrableOn_const (C := c₀.ofLp i)
        (by simp [nnvolume_Iic])).congr_fun (fun s hs ↦ by dsimp; rw [h_delay hs ω])
        measurableSet_Iic, fun i ↦ ?_⟩
    filter_upwards [hIto i] with ω hω t ht
    rw [hω t, setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ c₀.ofLp i)
      fun s hs ↦ by rw [h_delay (hs.trans ht) ω], setIntegral_const, Measure.real_def,
      nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul]
    fin_cases i <;> simp [Y, c₀, W, multiWienerCoord_zero]
  obtain ⟨Wstar, hWstar, hcWstar, -, hYstar⟩ :=
    samplePathEquivalence_forward hW hW_cont (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ
      (fun _ yτ _ ↦ yτ 0) (fun _ _ _ ↦ G₀) Y (1 / 2) hY_sol
  obtain ⟨WQ, hWQ, hcWQ, hYQ⟩ :=
    samplePathEquivalence_of_mul_transpose_eq hW hW_cont (fun _ : Fin 1 ↦ (1 : ℝ≥0)) φ
      (fun _ yτ _ ↦ yτ 0) (fun _ _ _ ↦ G₀) (fun _ _ _ ↦ Q₀) Y (1 / 2) hY_sol
      (fun _ _ _ ↦ hGQ) (fun _ _ ↦ stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, φ, G₀, Q₀, Y, hnt, hG₀_rank,
    hLNull_ne, hRNull_ne, hGQ, hW_cont, hY_sol, ⟨Wstar, hWstar, hcWstar, hYstar⟩,
    ⟨WQ, hWQ, hcWQ, hYQ⟩⟩

end SVDAndWitness

end Papers.arxiv_2305_04056

end
