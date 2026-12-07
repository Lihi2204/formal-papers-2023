module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v4),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_09470.Defs
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrixUniversality.RectGaussianNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Neumann Decomposition and Gaussian Remainder Concentration for Block Feasibility

Formalization of the linear fixed-point candidate `(I - B)⁻¹ 1` and its second-order Neumann
expansion `1 + B 1 + B² (I - B)⁻¹ 1` for block-structured Lotka-Volterra interaction matrices:
mutual independence and exact Gaussian laws of the row-sum vector `B 1`, together with uniform
high-probability control of `‖B_m‖` and the remainder vector `B_m² (I - B_m)⁻¹ 1` via Gaussian
product log-Sobolev Lipschitz concentration and within-community swap symmetry.

## Main declarations
* `Papers.arxiv_2311_09470.feasibilityEquilibriumCandidate`,
  `Papers.arxiv_2311_09470.fixedPoint_iff_eq_feasibilityEquilibriumCandidate`,
  `Papers.arxiv_2311_09470.pos_feasibilityEquilibriumCandidate_iff_isFeasibleLVEquilibrium`,
  `Papers.arxiv_2311_09470.feasibilityEquilibriumCandidate_eq_neumann_two`
* `Papers.arxiv_2311_09470.iIndepFun_blockInteractionMatrix_mulVec_one`,
  `Papers.arxiv_2311_09470.hasLaw_blockInteractionMatrix_mulVec_one`,
  `Papers.arxiv_2311_09470.maxAbsStrength`,
  `Papers.arxiv_2311_09470.eventually_measureReal_neumann_remainder_bound`

## Source correspondence
* `arXiv:2311.09470v4` (`Review2_main_maths.tex`): Section 4.1, Appendix D
  (`\label{app:proof_feasibility_2b}`, L1340–1362), and
  Appendix E.5 (`\label{eq:mat_int_extended_fea}`, L1511–1523).

## Formalization Notes
None.

All definitions and theorems in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_09470

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Neumann Decomposition and Linear Feasibility Candidate -/

/-- Candidate equilibrium vector `x^* = (I - B)⁻¹ *ᵥ 1` for the linear fixed-point equation
`x^* = 1 + B *ᵥ x^*`. -/
def feasibilityEquilibriumCandidate {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  (1 - B)⁻¹ *ᵥ 1

theorem feasibilityEquilibriumCandidate_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    feasibilityEquilibriumCandidate B = (1 - B)⁻¹ *ᵥ 1 := by rfl

@[simp] theorem feasibilityEquilibriumCandidate_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : feasibilityEquilibriumCandidate B k = ((1 - B)⁻¹ *ᵥ 1) k := by rfl

/-- When `‖B‖ < 1` in Euclidean operator norm, `1 - B` is invertible. -/
theorem isUnit_one_sub_of_l2_opNorm_lt_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ‖B‖ < 1) : IsUnit (1 - B) :=
  isUnit_one_sub_of_norm_lt_one hB

/-- Resolvent Euclidean operator-norm bound `‖(1 - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹` for `‖B‖ < 1`. -/
theorem l2_opNorm_one_sub_inv_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : ‖B‖ < 1) :
    ‖(1 - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹ := by
  have hdet : IsUnit (1 - B).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - B)).mp (isUnit_one_sub_of_l2_opNorm_lt_one hB)
  have hmul : (1 - B) * (1 - B)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - B) hdet
  have hpos : 0 < 1 - ‖B‖ := sub_pos.mpr hB
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := ((1 - B)⁻¹).toEuclideanLin v
  have hw_eq : v = w - B.toEuclideanLin w := by
    ext k
    have h1 := congrFun (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ v.ofLp) hmul) k
    simpa [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_mul, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, Matrix.one_mulVec] using h1.symm
  have h1 : ‖w‖ - ‖B.toEuclideanLin w‖ ≤ ‖w - B.toEuclideanLin w‖ := norm_sub_norm_le _ _
  have h2 : ‖B.toEuclideanLin w‖ ≤ ‖B‖ * ‖w‖ := B.l2_opNorm_mulVec w
  have hsub : (1 - ‖B‖) * ‖w‖ ≤ ‖v‖ := by rw [hw_eq]; linarith
  exact (le_inv_mul_iff₀ hpos).mpr hsub

/-- When `1 - B` is invertible, `feasibilityEquilibriumCandidate B` is the unique solution of the
linear fixed-point equation `x = 1 + B *ᵥ x`. -/
theorem fixedPoint_iff_eq_feasibilityEquilibriumCandidate {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (1 - B)) (x : Fin n → ℝ) :
    x = 1 + B *ᵥ x ↔ x = feasibilityEquilibriumCandidate B := by
  have hdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det (1 - B)).mp h
  constructor
  · intro hx
    have hsub : (1 - B) *ᵥ x = 1 := by
      ext k; have hk := congrFun hx k
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
        Pi.one_apply] at hk ⊢; linarith
    rw [feasibilityEquilibriumCandidate_def, ← hsub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (1 - B) hdet, Matrix.one_mulVec]
  · rintro rfl
    have hsub : (1 - B) *ᵥ feasibilityEquilibriumCandidate B = 1 := by
      rw [feasibilityEquilibriumCandidate_def, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (1 - B) hdet, Matrix.one_mulVec]
    ext k; have hk := congrFun hsub k
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.one_apply] at hk ⊢; linarith

/-- Existence and uniqueness of the solution to `x = 1 + B *ᵥ x` when `‖B‖ < 1`. -/
theorem existsUnique_fixedPoint_of_l2_opNorm_lt_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ‖B‖ < 1) : ∃! x : Fin n → ℝ, x = 1 + B *ᵥ x :=
  ⟨feasibilityEquilibriumCandidate B,
    (fixedPoint_iff_eq_feasibilityEquilibriumCandidate
      (isUnit_one_sub_of_l2_opNorm_lt_one hB) _).mpr rfl,
    fun _ hx ↦ (fixedPoint_iff_eq_feasibilityEquilibriumCandidate
      (isUnit_one_sub_of_l2_opNorm_lt_one hB) _).mp hx⟩

/-- When `1 - B` is invertible, strict positivity of `feasibilityEquilibriumCandidate B` is
equivalent to `IsFeasibleLVEquilibrium 1 B (feasibilityEquilibriumCandidate B)`. -/
theorem pos_feasibilityEquilibriumCandidate_iff_isFeasibleLVEquilibrium {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit (1 - B)) :
    (∀ k, 0 < feasibilityEquilibriumCandidate B k) ↔
      IsFeasibleLVEquilibrium 1 B (feasibilityEquilibriumCandidate B) := by
  rw [isFeasibleLVEquilibrium_iff_linear]
  exact ⟨fun hpos ↦ ⟨hpos, (fixedPoint_iff_eq_feasibilityEquilibriumCandidate h _).mpr rfl⟩,
    fun hfeas ↦ hfeas.1⟩

/-- Second-order Neumann decomposition
`((1 - B)⁻¹ *ᵥ 1)_k = 1 + (B *ᵥ 1)_k + ((B^2 * (1 - B)⁻¹) *ᵥ 1)_k` whenever `IsUnit (1 - B)`. -/
theorem feasibilityEquilibriumCandidate_eq_neumann_two {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (1 - B)) (k : Fin n) :
    feasibilityEquilibriumCandidate B k =
      1 + (B *ᵥ 1) k + ((B ^ 2 * (1 - B)⁻¹) *ᵥ 1) k := by
  have hdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det (1 - B)).mp h
  have hid : (1 - B)⁻¹ = 1 + B + B ^ 2 * (1 - B)⁻¹ := by
    have h1 : ((1 + B) * (1 - B) + B ^ 2) * (1 - B)⁻¹ = (1 - B)⁻¹ := by
      rw [show (1 + B) * (1 - B) + B ^ 2 = (1 : Matrix (Fin n) (Fin n) ℝ) by noncomm_ring, one_mul]
    rw [add_mul, mul_assoc, Matrix.mul_nonsing_inv (1 - B) hdet, mul_one] at h1
    exact h1.symm
  rw [feasibilityEquilibriumCandidate_apply]; nth_rw 1 [hid]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]; rfl

/-! ### 2. Gaussian Row-Sum Vector and Uniform Remainder Concentration -/

private lemma map_curry_pi_eq {n : ℕ} (ν : Fin n × Fin n → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] :
    (Measure.pi ν).map (fun (g : Fin n × Fin n → ℝ) (k ℓ : Fin n) ↦ g (k, ℓ)) =
      Measure.pi (fun k : Fin n ↦ Measure.pi (fun ℓ : Fin n ↦ ν (k, ℓ))) := by
  let curryFn : (Fin n × Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun g k ℓ ↦ g (k, ℓ)
  let uncurryFn : (Fin n → Fin n → ℝ) → (Fin n × Fin n → ℝ) := fun h p ↦ h p.1 p.2
  let M₂ : Measure (Fin n → Fin n → ℝ) :=
    Measure.pi (fun k : Fin n ↦ Measure.pi (fun ℓ : Fin n ↦ ν (k, ℓ)))
  have hmeas_c : Measurable curryFn :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun ℓ ↦ measurable_pi_apply (k, ℓ)
  have hmeas_u : Measurable uncurryFn :=
    Measurable.of_eval fun p : Fin n × Fin n ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hpi : Measure.pi ν = M₂.map uncurryFn := by
    refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply hmeas_u (MeasurableSet.univ_pi ht)]
    have hpre : uncurryFn ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun k : Fin n ↦ Set.univ.pi (fun ℓ : Fin n ↦ t (k, ℓ))) := by
      ext h; simp [uncurryFn, Prod.forall]
    rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin n ↦ ν p (t p))).symm
  calc (Measure.pi ν).map curryFn = (M₂.map uncurryFn).map curryFn := by rw [hpi]
    _ = M₂.map (curryFn ∘ uncurryFn) := Measure.map_map hmeas_c hmeas_u
    _ = M₂ := by simp [Function.comp_def, curryFn, uncurryFn]

/-- For an `n × n` matrix `A` of mutually independent standard Gaussian entries, the row-sum
coordinates `Z_k = (B *ᵥ 1)_k` of `B = blockInteractionMatrix blockSize s A` are mutually
independent across `k : Fin (totalSpecies blockSize)`. -/
theorem iIndepFun_blockInteractionMatrix_mulVec_one {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    {A : Ω → Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    (hA_indep : iIndepFun
      (fun p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize) ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_law : ∀ p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize),
      HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) P) :
    iIndepFun (fun k : Fin (totalSpecies blockSize) ↦
      fun ω ↦ (blockInteractionMatrix blockSize s (A ω) *ᵥ 1) k) P := by
  let n := totalSpecies blockSize
  let curryFn : (Fin n × Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun g k ℓ ↦ g (k, ℓ)
  have hmeas_c : Measurable curryFn :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun ℓ ↦ measurable_pi_apply (k, ℓ)
  have hflat_ae : AEMeasurable (fun ω (p : Fin n × Fin n) ↦ A ω p.1 p.2) P :=
    aemeasurable_pi_iff.mpr fun p ↦ (hA_law p).aemeasurable
  have hrow_ae : ∀ k : Fin n, AEMeasurable (fun ω (ℓ : Fin n) ↦ A ω k ℓ) P :=
    fun k ↦ aemeasurable_pi_iff.mpr fun ℓ ↦ (hA_law (k, ℓ)).aemeasurable
  have hrow_map : ∀ k : Fin n,
      P.map (fun ω (ℓ : Fin n) ↦ A ω k ℓ) = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) :=
    fun k ↦ ((hA_indep.precomp (g := fun ℓ : Fin n ↦ (k, ℓ))
      (fun _ _ h ↦ (Prod.mk.inj h).2)).hasLaw_pi fun ℓ ↦ hA_law (k, ℓ)).map_eq
  have hrows_indep : iIndepFun (fun k : Fin n ↦ fun ω (ℓ : Fin n) ↦ A ω k ℓ) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hrow_ae]
    have hcomp : (fun ω (k ℓ : Fin n) ↦ A ω k ℓ) =
        curryFn ∘ (fun ω (p : Fin n × Fin n) ↦ A ω p.1 p.2) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_c.aemeasurable hflat_ae,
      (hA_indep.hasLaw_pi hA_law).map_eq, map_curry_pi_eq]
    simp_rw [hrow_map]
  let rowLin : Fin n → (Fin n → ℝ) → ℝ := fun k r ↦
    ∑ ℓ : Fin n, (Real.sqrt (n : ℝ))⁻¹ * s (communityOf blockSize k) (communityOf blockSize ℓ) * r ℓ
  have hmeas_lin : ∀ k : Fin n, Measurable (rowLin k) := fun k ↦
    Finset.measurable_sum _ fun ℓ _ ↦ (measurable_pi_apply ℓ).const_mul _
  simpa [rowLin, n, Function.comp_def, Matrix.mulVec, dotProduct, mul_assoc] using
    hrows_indep.comp rowLin hmeas_lin

private lemma hasLaw_sum_const_mul_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (c : ι → ℝ) (S : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ S, c i * X i ω)
      (gaussianReal 0 (∑ i ∈ S, ((c i) ^ 2).toNNReal)) P := by
  classical
  have hterm_indep : iIndepFun (fun i ↦ fun ω ↦ c i * X i ω) P :=
    hX_indep.comp (fun i x ↦ c i * x) (fun i ↦ measurable_const_mul (c i))
  have hterm_law : ∀ i,
      HasLaw (fun ω ↦ c i * X i ω) (gaussianReal 0 ((c i) ^ 2).toNNReal) P := fun i ↦ by
    have hv : NNReal.mk ((c i) ^ 2) (sq_nonneg (c i)) * 1 = ((c i) ^ 2).toNNReal := by
      ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
    simpa [hv] using gaussianReal_const_mul (hX_law i) (c i)
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hsum_fn : (∑ j ∈ S, fun ω ↦ c j * X j ω) = fun ω ↦ ∑ i ∈ S, c i * X i ω := by
        ext ω; simp
      have hind : IndepFun (fun ω ↦ c a * X a ω) (fun ω ↦ ∑ i ∈ S, c i * X i ω) P := by
        rw [← hsum_fn]
        exact (hterm_indep.indepFun_finsetSum_of_notMem₀
          (fun i ↦ (hterm_law i).aemeasurable) ha).symm
      exact ⟨(hterm_law a).aemeasurable.add ih.aemeasurable,
        by simpa [Pi.add_def, zero_add] using
          gaussianReal_add_gaussianReal_of_indepFun hind (hterm_law a) ih⟩

/-- Exact centered Gaussian law `N(0, ∑_j β_j s_{i j}^2)` of `(B *ᵥ 1)_k` for species `k` in
community `i = communityOf blockSize k`. -/
theorem hasLaw_blockInteractionMatrix_mulVec_one {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    {A : Ω → Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    (hA_indep : iIndepFun
      (fun p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize) ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_law : ∀ p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize),
      HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) P)
    (k : Fin (totalSpecies blockSize)) :
    HasLaw (fun ω ↦ (blockInteractionMatrix blockSize s (A ω) *ᵥ 1) k)
      (gaussianReal 0 (∑ j : Fin b,
        communityProportions blockSize j * (s (communityOf blockSize k) j) ^ 2).toNNReal) P := by
  let n := totalSpecies blockSize
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hind_row : iIndepFun (fun ℓ : Fin n ↦ fun ω ↦ A ω k ℓ) P :=
    hA_indep.precomp (g := fun ℓ : Fin n ↦ (k, ℓ)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  let c : Fin n → ℝ := fun ℓ ↦
    (Real.sqrt (n : ℝ))⁻¹ * s (communityOf blockSize k) (communityOf blockSize ℓ)
  have hlaw := hasLaw_sum_const_mul_gaussianReal hind_row (fun ℓ ↦ hA_law (k, ℓ)) c Finset.univ
  have hfun : (fun ω ↦ ∑ ℓ : Fin n, c ℓ * A ω k ℓ) =
      fun ω ↦ (blockInteractionMatrix blockSize s (A ω) *ᵥ 1) k := by
    ext ω; simp [c, n, Matrix.mulVec, dotProduct, mul_assoc]
  have hvar : (∑ ℓ : Fin n, ((c ℓ) ^ 2).toNNReal) =
      (∑ j : Fin b, communityProportions blockSize j *
        (s (communityOf blockSize k) j) ^ 2).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_sum, Real.coe_toNNReal _
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (communityProportions_nonneg _ _) (sq_nonneg _))]
    simp_rw [Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [c]; rw [sum_univ_eq_sum_communityFinset blockSize]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ ℓ ∈ communityFinset blockSize j,
        ((Real.sqrt (n : ℝ))⁻¹ * s (communityOf blockSize k) (communityOf blockSize ℓ)) ^ 2 =
          (n : ℝ)⁻¹ * (s (communityOf blockSize k) j) ^ 2 := fun ℓ hℓ ↦ by
      rw [mem_communityFinset_iff.mp hℓ, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_communityFinset, nsmul_eq_mul,
      communityProportions_apply]; ring
  rw [hfun, hvar] at hlaw; exact hlaw

/-- Maximum absolute interaction strength `s̄ = max_{i, j} |s_{i j}|` on a nonempty block set. -/
def maxAbsStrength {b : ℕ} [NeZero b] (s : Matrix (Fin b) (Fin b) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin b × Fin b ↦ |s p.1 p.2|)

theorem maxAbsStrength_def {b : ℕ} [NeZero b] (s : Matrix (Fin b) (Fin b) ℝ) :
    maxAbsStrength s =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin b × Fin b ↦ |s p.1 p.2|) := by rfl

/-- Every entry magnitude `|s i j|` is bounded by `maxAbsStrength s`. -/
theorem abs_entry_le_maxAbsStrength {b : ℕ} [NeZero b] (s : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) : |s i j| ≤ maxAbsStrength s :=
  Finset.le_sup' (fun p : Fin b × Fin b ↦ |s p.1 p.2|) (Finset.mem_univ (i, j))

/-- The maximum absolute interaction strength `maxAbsStrength s` is nonnegative. -/
theorem maxAbsStrength_nonneg {b : ℕ} [NeZero b] (s : Matrix (Fin b) (Fin b) ℝ) :
    0 ≤ maxAbsStrength s :=
  (abs_nonneg (s 0 0)).trans (abs_entry_le_maxAbsStrength s 0 0)

/-- `maxAbsStrength s ≤ r` iff every entry satisfies `|s i j| ≤ r`. -/
theorem maxAbsStrength_le_iff {b : ℕ} [NeZero b] {s : Matrix (Fin b) (Fin b) ℝ} {r : ℝ} :
    maxAbsStrength s ≤ r ↔ ∀ i j : Fin b, |s i j| ≤ r := by
  rw [maxAbsStrength_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

private def cutoffPsi (δ t : ℝ) : ℝ := max 0 (min 1 (2 - t / δ))

private lemma cutoffPsi_nonneg (δ t : ℝ) : 0 ≤ cutoffPsi δ t := le_max_left 0 _

private lemma cutoffPsi_le_one (δ t : ℝ) : cutoffPsi δ t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma cutoffPsi_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : cutoffPsi δ t = 1 := by
  have h1 : 1 ≤ 2 - t / δ := by have := (div_le_one hδ).mpr ht; linarith
  simp [cutoffPsi, min_eq_left h1]

private lemma cutoffPsi_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) : cutoffPsi δ t = 0 := by
  have h1 : 2 - t / δ ≤ 0 := by have := (le_div_iff₀ hδ).mpr ht; linarith
  simp [cutoffPsi, min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma abs_cutoffPsi_sub_le {δ : ℝ} (hδ : 0 < δ) (t₁ t₂ : ℝ) :
    |cutoffPsi δ t₁ - cutoffPsi δ t₂| ≤ δ⁻¹ * |t₁ - t₂| := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> rw [abs_le] <;> constructor <;>
      cases abs_cases (a - b) <;> linarith
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;>
      cases abs_cases (a - b) <;> linarith
  calc |cutoffPsi δ t₁ - cutoffPsi δ t₂|
      ≤ |min 1 (2 - t₁ / δ) - min 1 (2 - t₂ / δ)| := hmax _ _
    _ ≤ |(2 - t₁ / δ) - (2 - t₂ / δ)| := hmin _ _
    _ = |(t₂ - t₁) / δ| := by ring_nf
    _ = δ⁻¹ * |t₁ - t₂| := by rw [abs_div, abs_of_pos hδ, abs_sub_comm, div_eq_inv_mul]

private def matOfFlat {n : ℕ} (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k ℓ ↦ g (k, ℓ)

private def remVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  (M ^ 2 * (1 - M)⁻¹) *ᵥ 1

private lemma norm_toLp_one (n : ℕ) :
    ‖(WithLp.toLp 2 (1 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.norm_eq]; simp

private lemma l2_opNorm_one_sub_inv_le_two {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ‖B‖ ≤ 1 / 2) : ‖(1 - B)⁻¹‖ ≤ 2 := by
  calc ‖(1 - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹ := l2_opNorm_one_sub_inv_le (by linarith)
    _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by linarith) (by linarith)
    _ = 2 := by norm_num

private lemma abs_mulVec_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |(M *ᵥ v.ofLp) k| ≤ ‖M‖ * ‖v‖ := by
  let w : EuclideanSpace ℝ (Fin n) := M.toEuclideanLin v
  have hw : (M *ᵥ v.ofLp) k = w.ofLp k := rfl
  have hcoord : |w.ofLp k| ≤ ‖w‖ := by
    rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun i : Fin n ↦ ‖w.ofLp i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [hw]
  exact hcoord.trans (M.l2_opNorm_mulVec v)

private lemma entry_sub_sq_le {b : ℕ} [NeZero b] (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ)
    (x y : EuclideanSpace ℝ (Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize)))
    (k ℓ : Fin (totalSpecies blockSize)) :
    ((blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
      blockInteractionMatrix blockSize s (matOfFlat y.ofLp)) k ℓ) ^ 2 ≤
      (maxAbsStrength s / Real.sqrt (totalSpecies blockSize : ℝ)) ^ 2 *
        ‖(x - y).ofLp (k, ℓ)‖ ^ 2 := by
  let n := totalSpecies blockSize
  have hdiff : (blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
      blockInteractionMatrix blockSize s (matOfFlat y.ofLp)) k ℓ =
      (Real.sqrt (n : ℝ))⁻¹ * s (communityOf blockSize k) (communityOf blockSize ℓ) *
        (x.ofLp (k, ℓ) - y.ofLp (k, ℓ)) := by simp [matOfFlat, n]; ring
  have habs : |(blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
      blockInteractionMatrix blockSize s (matOfFlat y.ofLp)) k ℓ| ≤
      (maxAbsStrength s / Real.sqrt (n : ℝ)) * |x.ofLp (k, ℓ) - y.ofLp (k, ℓ)| := by
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_entry_le_maxAbsStrength s _ _) (by positivity))
      (abs_nonneg _)
  have hmul := mul_self_le_mul_self (abs_nonneg _) habs
  simpa [sq, abs_mul_abs_self, Real.norm_eq_abs, n, mul_comm, mul_left_comm, mul_assoc] using hmul

private lemma row_mulVec_sub_le {b : ℕ} [NeZero b] (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ)
    (x y : EuclideanSpace ℝ (Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize)))
    (v : EuclideanSpace ℝ (Fin (totalSpecies blockSize)))
    (k : Fin (totalSpecies blockSize)) :
    |((blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
        blockInteractionMatrix blockSize s (matOfFlat y.ofLp)) *ᵥ v.ofLp) k| ≤
      (maxAbsStrength s / Real.sqrt (totalSpecies blockSize : ℝ)) * ‖x - y‖ * ‖v‖ := by
  let n := totalSpecies blockSize
  let ΔB := blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
    blockInteractionMatrix blockSize s (matOfFlat y.ofLp)
  have hrow_sq : ∑ ℓ : Fin n, (ΔB k ℓ) ^ 2 ≤
      (maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ‖x - y‖ ^ 2 := by
    calc ∑ ℓ : Fin n, (ΔB k ℓ) ^ 2
        ≤ ∑ ℓ : Fin n, (maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ‖(x - y).ofLp (k, ℓ)‖ ^ 2 :=
          Finset.sum_le_sum fun ℓ _ ↦ entry_sub_sq_le blockSize s x y k ℓ
      _ = (maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ∑ ℓ : Fin n, ‖(x - y).ofLp (k, ℓ)‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ‖x - y‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun i : Fin n ↦ ∑ ℓ : Fin n, ‖(x - y).ofLp (i, ℓ)‖ ^ 2)
            (fun i _ ↦ Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have htot : ((ΔB *ᵥ v.ofLp) k) ^ 2 ≤
      ((maxAbsStrength s / Real.sqrt (n : ℝ)) * ‖x - y‖ * ‖v‖) ^ 2 := by
    calc ((ΔB *ᵥ v.ofLp) k) ^ 2 ≤ (∑ ℓ : Fin n, (ΔB k ℓ) ^ 2) * ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Matrix.mulVec, dotProduct, Real.norm_eq_abs] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ℓ : Fin n ↦ ΔB k ℓ) (fun ℓ ↦ v.ofLp ℓ)
      _ ≤ ((maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ‖x - y‖ ^ 2) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hrow_sq (sq_nonneg _)
      _ = ((maxAbsStrength s / Real.sqrt (n : ℝ)) * ‖x - y‖ * ‖v‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (maxAbsStrength s / Real.sqrt (n : ℝ)) * ‖x - y‖ * ‖v‖ :=
    mul_nonneg (mul_nonneg (div_nonneg (maxAbsStrength_nonneg s) (Real.sqrt_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' htot hrhs_nn)

private lemma l2_opNorm_blockInteractionMatrix_sub_le {b : ℕ} [NeZero b] (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ)
    (x y : EuclideanSpace ℝ (Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize))) :
    ‖blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
        blockInteractionMatrix blockSize s (matOfFlat y.ofLp)‖ ≤
      (maxAbsStrength s / Real.sqrt (totalSpecies blockSize : ℝ)) * ‖x - y‖ := by
  let n := totalSpecies blockSize
  let ΔB := blockInteractionMatrix blockSize s (matOfFlat x.ofLp) -
    blockInteractionMatrix blockSize s (matOfFlat y.ofLp)
  have hc_nn : 0 ≤ (maxAbsStrength s / Real.sqrt (n : ℝ)) * ‖x - y‖ :=
    mul_nonneg (div_nonneg (maxAbsStrength_nonneg s) (Real.sqrt_nonneg _)) (norm_nonneg _)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun v ↦ ?_
  have hfrob : ∑ k : Fin n, ∑ ℓ : Fin n, (ΔB k ℓ) ^ 2 ≤
      (maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ _ ↦ entry_sub_sq_le blockSize s x y k ℓ
  have hsum_sq : ‖ΔB.toEuclideanLin v‖ ^ 2 ≤
      ((maxAbsStrength s / Real.sqrt (n : ℝ)) * ‖x - y‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin n, ‖(ΔB.toEuclideanLin v).ofLp k‖ ^ 2
        ≤ ∑ k : Fin n, (∑ ℓ : Fin n, (ΔB k ℓ) ^ 2) * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Real.norm_eq_abs] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ℓ ↦ ΔB k ℓ) (fun ℓ ↦ v.ofLp ℓ)
      _ = (∑ k : Fin n, ∑ ℓ : Fin n, (ΔB k ℓ) ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ((maxAbsStrength s / Real.sqrt (n : ℝ)) ^ 2 * ‖x - y‖ ^ 2) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)
      _ = ((maxAbsStrength s / Real.sqrt (n : ℝ)) * ‖x - y‖ * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_nn (norm_nonneg _))).mp hsum_sq

private def cutoffRemFun {b : ℕ} [NeZero b] (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    (k : Fin (totalSpecies blockSize)) (g : Fin (totalSpecies blockSize) ×
      Fin (totalSpecies blockSize) → ℝ) : ℝ :=
  let B := blockInteractionMatrix blockSize s (matOfFlat g)
  cutoffPsi (4 * maxAbsStrength s) ‖B‖ * remVec B k

private lemma abs_remVec_le_of_norm_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr_half : r ≤ 1 / 2) (hB : ‖B‖ ≤ r) (k : Fin n) :
    |remVec B k| ≤ 2 * r ^ 2 * Real.sqrt (n : ℝ) := by
  have hinv : ‖(1 - B)⁻¹‖ ≤ 2 := l2_opNorm_one_sub_inv_le_two (hB.trans hr_half)
  have hprod : ‖B ^ 2 * (1 - B)⁻¹‖ ≤ 2 * r ^ 2 := by
    calc ‖B ^ 2 * (1 - B)⁻¹‖ ≤ ‖B ^ 2‖ * ‖(1 - B)⁻¹‖ := norm_mul_le _ _
      _ = ‖B * B‖ * ‖(1 - B)⁻¹‖ := by rw [sq]
      _ ≤ (‖B‖ * ‖B‖) * 2 := mul_le_mul (norm_mul_le B B) hinv (norm_nonneg _) (by positivity)
      _ ≤ (r * r) * 2 := by gcongr
      _ = 2 * r ^ 2 := by ring
  let oneLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Fin n → ℝ)
  exact (abs_mulVec_entry_le (B ^ 2 * (1 - B)⁻¹) oneLp k).trans
    (by rw [norm_toLp_one]; exact mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _))

private lemma lipschitzWith_cutoffRemFun {b : ℕ} [NeZero b] (blockSize : Fin b → ℕ)
    {s : Matrix (Fin b) (Fin b) ℝ} (hs_pos : 0 < maxAbsStrength s)
    (hs_le : maxAbsStrength s ≤ 1 / 16) (k : Fin (totalSpecies blockSize)) :
    LipschitzWith ⟨80 * (maxAbsStrength s) ^ 2, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize)) ↦
        cutoffRemFun blockSize s k x.ofLp) := by
  let n := totalSpecies blockSize
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  let sBar := maxAbsStrength s
  let δ := 4 * sBar
  have hδ_pos : 0 < δ := by positivity
  have h2δ_half : 2 * δ ≤ 1 / 2 := by dsimp [δ, sBar]; linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  let B := blockInteractionMatrix blockSize s (matOfFlat x.ofLp)
  let B' := blockInteractionMatrix blockSize s (matOfFlat y.ofLp)
  change |cutoffPsi δ ‖B‖ * remVec B k - cutoffPsi δ ‖B'‖ * remVec B' k| ≤
    80 * sBar ^ 2 * ‖x - y‖
  have hΔB_norm : ‖B - B'‖ ≤ (sBar / Real.sqrt (n : ℝ)) * ‖x - y‖ :=
    l2_opNorm_blockInteractionMatrix_sub_le blockSize s x y
  have hψ_diff : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ},
      ‖M₁ - M₂‖ ≤ (sBar / Real.sqrt (n : ℝ)) * ‖x - y‖ → ‖M₁‖ ≤ 2 * δ →
      |(cutoffPsi δ ‖M₁‖ - cutoffPsi δ ‖M₂‖) * remVec M₁ k| ≤ 32 * sBar ^ 2 * ‖x - y‖ := by
    intro M₁ M₂ hnorm hM₁
    rw [abs_mul]
    have h1 : |cutoffPsi δ ‖M₁‖ - cutoffPsi δ ‖M₂‖| ≤
        δ⁻¹ * ((sBar / Real.sqrt (n : ℝ)) * ‖x - y‖) :=
      (abs_cutoffPsi_sub_le hδ_pos _ _).trans
        ((mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le M₁ M₂) (inv_nonneg.mpr hδ_pos.le)).trans
          (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hδ_pos.le)))
    calc |cutoffPsi δ ‖M₁‖ - cutoffPsi δ ‖M₂‖| * |remVec M₁ k|
        ≤ (δ⁻¹ * ((sBar / Real.sqrt (n : ℝ)) * ‖x - y‖)) * (2 * (2 * δ) ^ 2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul h1 (abs_remVec_le_of_norm_le (by positivity) h2δ_half hM₁ k)
            (abs_nonneg _) (by positivity)
      _ = 32 * sBar ^ 2 * ‖x - y‖ := by dsimp [δ]; field_simp [hsqrt_ne, hs_pos.ne']; ring
  rcases le_or_gt (2 * δ) ‖B‖ with hB_big | hB_small
  · rcases le_or_gt (2 * δ) ‖B'‖ with hB'_big | hB'_small
    · rw [cutoffPsi_eq_zero hδ_pos hB_big, cutoffPsi_eq_zero hδ_pos hB'_big]
      simp only [zero_mul, sub_self, abs_zero]; positivity
    · rw [cutoffPsi_eq_zero hδ_pos hB_big, zero_mul, zero_sub, abs_neg]
      have hzero : cutoffPsi δ ‖B'‖ * remVec B' k =
          (cutoffPsi δ ‖B'‖ - cutoffPsi δ ‖B‖) * remVec B' k := by
        rw [cutoffPsi_eq_zero hδ_pos hB_big, sub_zero]
      rw [hzero]
      exact (hψ_diff (by rwa [norm_sub_rev]) hB'_small.le).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  · rcases le_or_gt (2 * δ) ‖B'‖ with hB'_big | hB'_small
    · rw [cutoffPsi_eq_zero hδ_pos hB'_big, zero_mul, sub_zero]
      have hzero : cutoffPsi δ ‖B‖ * remVec B k =
          (cutoffPsi δ ‖B‖ - cutoffPsi δ ‖B'‖) * remVec B k := by
        rw [cutoffPsi_eq_zero hδ_pos hB'_big, sub_zero]
      rw [hzero]
      exact (hψ_diff hΔB_norm hB_small.le).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
    · have hinvB : ‖(1 - B)⁻¹‖ ≤ 2 := l2_opNorm_one_sub_inv_le_two (hB_small.le.trans h2δ_half)
      have hinvB' : ‖(1 - B')⁻¹‖ ≤ 2 := l2_opNorm_one_sub_inv_le_two (hB'_small.le.trans h2δ_half)
      have hdetB : IsUnit (1 - B).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_l2_opNorm_lt_one (by linarith))
      have hdetB' : IsUnit (1 - B').det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_l2_opNorm_lt_one (by linarith))
      have hres_diff : (1 - B)⁻¹ - (1 - B')⁻¹ = (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹ := by
        have hmid : (1 - B)⁻¹ * ((1 - B') - (1 - B)) * (1 - B')⁻¹ = (1 - B)⁻¹ - (1 - B')⁻¹ := by
          rw [mul_sub, sub_mul, mul_assoc, Matrix.mul_nonsing_inv (1 - B') hdetB', mul_one,
            Matrix.nonsing_inv_mul (1 - B) hdetB, one_mul]
        rw [← hmid]; congr 2; noncomm_ring
      have hmat_diff : B ^ 2 * (1 - B)⁻¹ - B' ^ 2 * (1 - B')⁻¹ =
          (B - B') * (B * (1 - B)⁻¹) + B' * (B - B') * (1 - B)⁻¹ +
            B' ^ 2 * (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹ := by
        have hsq : B ^ 2 - B' ^ 2 = (B - B') * B + B' * (B - B') := by noncomm_ring
        calc B ^ 2 * (1 - B)⁻¹ - B' ^ 2 * (1 - B')⁻¹
            = (B ^ 2 - B' ^ 2) * (1 - B)⁻¹ + B' ^ 2 * ((1 - B)⁻¹ - (1 - B')⁻¹) := by noncomm_ring
          _ = (B - B') * (B * (1 - B)⁻¹) + B' * (B - B') * (1 - B)⁻¹ +
                B' ^ 2 * (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹ := by rw [hsq, hres_diff]; noncomm_ring
      let oneLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Fin n → ℝ)
      have ht1 : |(((B - B') * (B * (1 - B)⁻¹)) *ᵥ 1) k| ≤ 16 * sBar ^ 2 * ‖x - y‖ := by
        let w : EuclideanSpace ℝ (Fin n) := (B * (1 - B)⁻¹).toEuclideanLin oneLp
        have hw_eq : (((B - B') * (B * (1 - B)⁻¹)) *ᵥ 1) k = ((B - B') *ᵥ w.ofLp) k := by
          rw [← Matrix.mulVec_mulVec]; rfl
        have hw_norm : ‖w‖ ≤ 4 * δ * Real.sqrt (n : ℝ) := by
          calc ‖w‖ ≤ ‖B * (1 - B)⁻¹‖ * ‖oneLp‖ := (B * (1 - B)⁻¹).l2_opNorm_mulVec oneLp
            _ ≤ (‖B‖ * ‖(1 - B)⁻¹‖) * Real.sqrt (n : ℝ) := by
                rw [norm_toLp_one]
                exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (Real.sqrt_nonneg _)
            _ ≤ (2 * δ * 2) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hB_small.le hinvB (norm_nonneg _) (by positivity))
                  (Real.sqrt_nonneg _)
            _ = 4 * δ * Real.sqrt (n : ℝ) := by ring
        rw [hw_eq]
        exact (row_mulVec_sub_le blockSize s x y w k).trans
          ((mul_le_mul_of_nonneg_left hw_norm (by positivity)).trans_eq
            (by dsimp [δ, sBar, n] at hsqrt_ne ⊢; field_simp [hsqrt_ne]; ring))
      have ht2 : |((B' * (B - B') * (1 - B)⁻¹) *ᵥ 1) k| ≤ 16 * sBar ^ 2 * ‖x - y‖ := by
        calc |((B' * (B - B') * (1 - B)⁻¹) *ᵥ oneLp.ofLp) k|
            ≤ ‖B' * (B - B') * (1 - B)⁻¹‖ * ‖oneLp‖ := abs_mulVec_entry_le _ oneLp k
          _ ≤ ((‖B'‖ * ‖B - B'‖) * ‖(1 - B)⁻¹‖) * Real.sqrt (n : ℝ) := by
              rw [norm_toLp_one]
              exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (Real.sqrt_nonneg _)
          _ ≤ ((2 * δ * ((sBar / Real.sqrt (n : ℝ)) * ‖x - y‖)) * 2) * Real.sqrt (n : ℝ) := by
              gcongr
          _ = 16 * sBar ^ 2 * ‖x - y‖ := by dsimp [δ]; field_simp [hsqrt_ne]; ring
      have ht3 : |((B' ^ 2 * (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹) *ᵥ 1) k| ≤
          16 * sBar ^ 2 * ‖x - y‖ := by
        have hB'sq : ‖B' ^ 2‖ ≤ (2 * δ) ^ 2 := by
          rw [sq]; exact (norm_mul_le B' B').trans (by nlinarith [norm_nonneg B'])
        calc |((B' ^ 2 * (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹) *ᵥ oneLp.ofLp) k|
            ≤ ‖B' ^ 2 * (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹‖ * ‖oneLp‖ :=
              abs_mulVec_entry_le _ oneLp k
          _ ≤ (((‖B' ^ 2‖ * ‖(1 - B)⁻¹‖) * ‖B - B'‖) * ‖(1 - B')⁻¹‖) * Real.sqrt (n : ℝ) := by
              rw [norm_toLp_one]; refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
          _ ≤ ((((2 * δ) ^ 2 * 2) * ((sBar / Real.sqrt (n : ℝ)) * ‖x - y‖)) * 2) *
                Real.sqrt (n : ℝ) := by gcongr
          _ = 16 * δ ^ 2 * sBar * ‖x - y‖ := by field_simp [hsqrt_ne]; ring
          _ ≤ 16 * sBar ^ 2 * ‖x - y‖ := by
              have hδ_le : δ ^ 2 ≤ sBar := by dsimp [δ]; nlinarith [hs_pos, hs_le]
              exact mul_le_mul_of_nonneg_right (by nlinarith [hs_pos]) (norm_nonneg _)
      have hrem_diff : |remVec B k - remVec B' k| ≤ 48 * sBar ^ 2 * ‖x - y‖ := by
        have hexp : remVec B k - remVec B' k =
            (((B - B') * (B * (1 - B)⁻¹)) *ᵥ 1) k + ((B' * (B - B') * (1 - B)⁻¹) *ᵥ 1) k +
              ((B' ^ 2 * (1 - B)⁻¹ * (B - B') * (1 - B')⁻¹) *ᵥ 1) k := by
          have h1 := congrFun (congrArg (fun M ↦ M *ᵥ (1 : Fin n → ℝ)) hmat_diff) k
          simpa [remVec, Matrix.sub_mulVec, Matrix.add_mulVec] using h1
        rw [hexp]
        exact (abs_add_three _ _ _).trans (by linarith)
      have hsplit : cutoffPsi δ ‖B‖ * remVec B k - cutoffPsi δ ‖B'‖ * remVec B' k =
          (cutoffPsi δ ‖B‖ - cutoffPsi δ ‖B'‖) * remVec B k +
            cutoffPsi δ ‖B'‖ * (remVec B k - remVec B' k) := by ring
      rw [hsplit]
      calc |(cutoffPsi δ ‖B‖ - cutoffPsi δ ‖B'‖) * remVec B k +
              cutoffPsi δ ‖B'‖ * (remVec B k - remVec B' k)|
          ≤ |(cutoffPsi δ ‖B‖ - cutoffPsi δ ‖B'‖) * remVec B k| +
              |cutoffPsi δ ‖B'‖| * |remVec B k - remVec B' k| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 32 * sBar ^ 2 * ‖x - y‖ + 1 * (48 * sBar ^ 2 * ‖x - y‖) :=
            add_le_add (hψ_diff hΔB_norm hB_small.le)
              (mul_le_mul (by rw [abs_of_nonneg (cutoffPsi_nonneg _ _)]; exact cutoffPsi_le_one _ _)
                hrem_diff (abs_nonneg _) zero_le_one)
        _ = 80 * sBar ^ 2 * ‖x - y‖ := by ring

private lemma l2_opNorm_submatrix_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) : ‖M.submatrix σ σ‖ = ‖M‖ := by
  have hle : ∀ (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ),
      ‖X.submatrix τ τ‖ ≤ ‖X‖ := fun τ X ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x ↦ ?_
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ x.ofLp (τ.symm j))
    have hy : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv τ.symm _ _ fun _ ↦ rfl)
    have hmul : ‖(X.submatrix τ τ).toEuclideanLin x‖ = ‖X.toEuclideanLin y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
        congr 2
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, y]
        exact Fintype.sum_equiv τ _ _ fun j ↦ by simp)
    exact hmul.le.trans ((X.l2_opNorm_mulVec y).trans_eq (by rw [hy]))
  refine le_antisymm (hle σ M) ?_
  have hinv : (M.submatrix σ σ).submatrix σ.symm σ.symm = M := by ext u w; simp
  simpa [hinv] using hle σ.symm (M.submatrix σ σ)

private lemma abs_integral_cutoffRemFun_le {b : ℕ} [NeZero b] {blockSize : Fin b → ℕ}
    {s : Matrix (Fin b) (Fin b) ℝ} (hs_pos : 0 < maxAbsStrength s)
    (hs_le : maxAbsStrength s ≤ 1 / 16) {i : Fin b} (hbi : 0 < blockSize i)
    {k : Fin (totalSpecies blockSize)} (hk : k ∈ communityFinset blockSize i) :
    |∫ g, cutoffRemFun blockSize s k g ∂Measure.pi
        (fun _ : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize) ↦ gaussianReal 0 1)| ≤
      128 * (maxAbsStrength s) ^ 2 / Real.sqrt (communityProportions blockSize i) := by
  let n := totalSpecies blockSize
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  let sBar := maxAbsStrength s
  let δ := 4 * sBar
  have hδ_pos : 0 < δ := by positivity
  have h2δ_half : 2 * δ ≤ 1 / 2 := by dsimp [δ, sBar]; linarith
  let μ := Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
  have hcont : ∀ k' : Fin n, Continuous (cutoffRemFun blockSize s k') := fun k' ↦
    (lipschitzWith_cutoffRemFun blockSize hs_pos hs_le k').continuous.comp
      (PiLp.continuous_toLp 2 _)
  have hbdd : ∀ (k' : Fin n) (g : Fin n × Fin n → ℝ),
      ‖cutoffRemFun blockSize s k' g‖ ≤ 2 * (2 * δ) ^ 2 * Real.sqrt (n : ℝ) := fun k' g ↦ by
    let B := blockInteractionMatrix blockSize s (matOfFlat g)
    rw [Real.norm_eq_abs]
    rcases le_or_gt (2 * δ) ‖B‖ with hbig | hsmall
    · simp only [cutoffRemFun, B, cutoffPsi_eq_zero hδ_pos hbig, zero_mul, abs_zero, δ, sBar]
      positivity
    · calc |cutoffPsi δ ‖B‖ * remVec B k'| = |cutoffPsi δ ‖B‖| * |remVec B k'| := abs_mul _ _
        _ ≤ 1 * (2 * (2 * δ) ^ 2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul (by rw [abs_of_nonneg (cutoffPsi_nonneg _ _)]; exact cutoffPsi_le_one _ _)
              (abs_remVec_le_of_norm_le (by positivity) h2δ_half hsmall.le k')
              (abs_nonneg _) zero_le_one
        _ = 2 * (2 * δ) ^ 2 * Real.sqrt (n : ℝ) := one_mul _
  have hint : ∀ k' : Fin n, Integrable (cutoffRemFun blockSize s k') μ := fun k' ↦
    Integrable.of_bound (hcont k').aestronglyMeasurable _ (Filter.Eventually.of_forall (hbdd k'))
  have hswap : ∀ k' ∈ communityFinset blockSize i,
      (∫ g, cutoffRemFun blockSize s k g ∂μ) = ∫ g, cutoffRemFun blockSize s k' g ∂μ := by
    intro k' hk'
    let σ : Equiv.Perm (Fin n) := Equiv.swap k k'
    let e : Equiv.Perm (Fin n × Fin n) := σ.prodCongr σ
    have hσ_symm : σ.symm = σ := Equiv.symm_swap k k'
    have hcomm : ∀ ℓ : Fin n, communityOf blockSize (σ ℓ) = communityOf blockSize ℓ := fun ℓ ↦ by
      by_cases h1 : ℓ = k
      · subst h1; simp [σ, mem_communityFinset_iff.mp hk, mem_communityFinset_iff.mp hk']
      by_cases h2 : ℓ = k'
      · subst h2; simp [σ, mem_communityFinset_iff.mp hk, mem_communityFinset_iff.mp hk']
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hmp := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
      e).integral_comp' (cutoffRemFun blockSize s k)
    rw [← hmp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    let g' : Fin n × Fin n → ℝ := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n ↦ ℝ) e g
    let B := blockInteractionMatrix blockSize s (matOfFlat g)
    have hB' : blockInteractionMatrix blockSize s (matOfFlat g') = B.submatrix σ σ := by
      ext u w
      have hg' : g' (u, w) = g (σ u, σ w) := by
        simp [g', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e, hσ_symm]
      simp [B, matOfFlat, hg', hcomm u, hcomm w]
    have hnorm : ‖B.submatrix σ σ‖ = ‖B‖ := l2_opNorm_submatrix_perm σ B
    change cutoffPsi δ ‖blockInteractionMatrix blockSize s (matOfFlat g')‖ *
        remVec (blockInteractionMatrix blockSize s (matOfFlat g')) k =
      cutoffPsi δ ‖B‖ * remVec B k'
    rw [hB', hnorm]
    rcases le_or_gt 1 ‖B‖ with hB1 | hB1
    · rw [cutoffPsi_eq_zero hδ_pos (by linarith : 2 * δ ≤ ‖B‖)]; simp
    · have hdet : IsUnit (1 - B).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_l2_opNorm_lt_one hB1)
      have hdet' : IsUnit (1 - B.submatrix σ σ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_one_sub_of_l2_opNorm_lt_one (by rwa [hnorm]))
      have hinv_sub : (1 - B.submatrix σ σ)⁻¹ = ((1 - B)⁻¹).submatrix σ σ := by
        have hmul : (1 - B.submatrix σ σ) * ((1 - B)⁻¹).submatrix σ σ = 1 := by
          have h1 : 1 - B.submatrix σ σ = (1 - B).submatrix σ σ := by
            ext u w; simp [Matrix.one_apply, σ.injective.eq_iff]
          rw [h1, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv (1 - B) hdet]
          ext u w; simp [Matrix.one_apply, σ.injective.eq_iff]
        have hleft := congrArg ((1 - B.submatrix σ σ)⁻¹ * ·) hmul
        change (1 - B.submatrix σ σ)⁻¹ * ((1 - B.submatrix σ σ) * ((1 - B)⁻¹).submatrix σ σ) =
          (1 - B.submatrix σ σ)⁻¹ * 1 at hleft
        rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet', one_mul, mul_one] at hleft
        exact hleft.symm
      have hrem_eq : remVec (B.submatrix σ σ) k = remVec B k' := by
        have hprod : (B.submatrix σ σ) ^ 2 * (1 - B.submatrix σ σ)⁻¹ =
            (B ^ 2 * (1 - B)⁻¹).submatrix σ σ := by
          rw [hinv_sub, sq, Matrix.submatrix_mul_equiv, ← sq, Matrix.submatrix_mul_equiv]
        simp only [remVec, hprod, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
          Matrix.submatrix_apply]
        rw [Equiv.swap_apply_left k k']
        exact Equiv.sum_comp σ (fun ℓ ↦ (B ^ 2 * (1 - B)⁻¹) k' ℓ)
      rw [hrem_eq]
  have hbi_pos : 0 < (blockSize i : ℝ) := Nat.cast_pos.mpr hbi
  have hsum_eq : (blockSize i : ℝ) * (∫ g, cutoffRemFun blockSize s k g ∂μ) =
      ∫ g, (∑ k' ∈ communityFinset blockSize i, cutoffRemFun blockSize s k' g) ∂μ := by
    rw [integral_finsetSum (communityFinset blockSize i) fun k' _ ↦ hint k',
      Finset.sum_congr rfl fun k' hk' ↦ (hswap k' hk').symm,
      Finset.sum_const, card_communityFinset, nsmul_eq_mul]
  have hpt : ∀ g : Fin n × Fin n → ℝ,
      |∑ k' ∈ communityFinset blockSize i, cutoffRemFun blockSize s k' g| ≤
        Real.sqrt (blockSize i : ℝ) * (128 * sBar ^ 2 * Real.sqrt (n : ℝ)) := fun g ↦ by
    let B := blockInteractionMatrix blockSize s (matOfFlat g)
    rcases le_or_gt (2 * δ) ‖B‖ with hbig | hsmall
    · have h0 : ∀ k' ∈ communityFinset blockSize i, cutoffRemFun blockSize s k' g = 0 :=
        fun k' _ ↦ by simp [cutoffRemFun, B, cutoffPsi_eq_zero hδ_pos hbig, δ, sBar]
      rw [Finset.sum_eq_zero h0, abs_zero]; positivity
    · have hinv : ‖(1 - B)⁻¹‖ ≤ 2 := l2_opNorm_one_sub_inv_le_two (hsmall.le.trans h2δ_half)
      let oneLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Fin n → ℝ)
      let w : EuclideanSpace ℝ (Fin n) := (B ^ 2 * (1 - B)⁻¹).toEuclideanLin oneLp
      have hw_norm : ‖w‖ ≤ 128 * sBar ^ 2 * Real.sqrt (n : ℝ) := by
        calc ‖w‖ ≤ ‖B ^ 2 * (1 - B)⁻¹‖ * ‖oneLp‖ := (B ^ 2 * (1 - B)⁻¹).l2_opNorm_mulVec oneLp
          _ ≤ ((‖B‖ * ‖B‖) * ‖(1 - B)⁻¹‖) * Real.sqrt (n : ℝ) := by
              rw [norm_toLp_one, sq]
              exact mul_le_mul_of_nonneg_right
                ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le B B)
                  (norm_nonneg _))) (Real.sqrt_nonneg _)
          _ ≤ ((2 * δ * (2 * δ)) * 2) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul hsmall.le hsmall.le (norm_nonneg _) (by positivity))
                  hinv (by positivity) (by positivity)) (Real.sqrt_nonneg _)
          _ = 128 * sBar ^ 2 * Real.sqrt (n : ℝ) := by dsimp [δ]; ring
      have hcs : (∑ k' ∈ communityFinset blockSize i, w.ofLp k') ^ 2 ≤
          (Real.sqrt (blockSize i : ℝ) * ‖w‖) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (communityFinset blockSize i)
          (fun _ ↦ (1 : ℝ)) (fun k' ↦ w.ofLp k')
        have hsub : ∑ k' ∈ communityFinset blockSize i, (w.ofLp k') ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Real.norm_eq_abs] using Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (communityFinset blockSize i)) (fun _ _ _ ↦ sq_nonneg _)
        calc (∑ k' ∈ communityFinset blockSize i, w.ofLp k') ^ 2
            ≤ (blockSize i : ℝ) * ∑ k' ∈ communityFinset blockSize i, (w.ofLp k') ^ 2 := by
              simpa [card_communityFinset] using h1
          _ ≤ (blockSize i : ℝ) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hsub hbi_pos.le
          _ = (Real.sqrt (blockSize i : ℝ) * ‖w‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hbi_pos.le]
      have habs_w : |∑ k' ∈ communityFinset blockSize i, w.ofLp k'| ≤
          Real.sqrt (blockSize i : ℝ) * (128 * sBar ^ 2 * Real.sqrt (n : ℝ)) :=
        (abs_le.mpr (abs_le_of_sq_le_sq' hcs (by positivity))).trans
          (mul_le_mul_of_nonneg_left hw_norm (Real.sqrt_nonneg _))
      have hfac : (∑ k' ∈ communityFinset blockSize i, cutoffRemFun blockSize s k' g) =
          cutoffPsi δ ‖B‖ * ∑ k' ∈ communityFinset blockSize i, w.ofLp k' := by
        rw [Finset.mul_sum]; rfl
      rw [hfac, abs_mul]
      calc |cutoffPsi δ ‖B‖| * |∑ k' ∈ communityFinset blockSize i, w.ofLp k'|
          ≤ 1 * (Real.sqrt (blockSize i : ℝ) * (128 * sBar ^ 2 * Real.sqrt (n : ℝ))) :=
            mul_le_mul (by rw [abs_of_nonneg (cutoffPsi_nonneg _ _)]; exact cutoffPsi_le_one _ _)
              habs_w (abs_nonneg _) zero_le_one
        _ = Real.sqrt (blockSize i : ℝ) * (128 * sBar ^ 2 * Real.sqrt (n : ℝ)) := one_mul _
  have hint_sum : Integrable
      (fun g ↦ ∑ k' ∈ communityFinset blockSize i, cutoffRemFun blockSize s k' g) μ :=
    Integrable.of_bound ((by fun_prop : Continuous
        (fun g ↦ ∑ k' ∈ communityFinset blockSize i,
          cutoffRemFun blockSize s k' g)).aestronglyMeasurable) _
      (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hpt g)
  have hbd_int : (blockSize i : ℝ) * |∫ g, cutoffRemFun blockSize s k g ∂μ| ≤
      Real.sqrt (blockSize i : ℝ) * (128 * sBar ^ 2 * Real.sqrt (n : ℝ)) := by
    have h1 : |(blockSize i : ℝ) * (∫ g, cutoffRemFun blockSize s k g ∂μ)| ≤
        Real.sqrt (blockSize i : ℝ) * (128 * sBar ^ 2 * Real.sqrt (n : ℝ)) := by
      rw [hsum_eq]
      have hnorm_int := norm_integral_le_integral_norm
        (μ := μ) (fun g ↦ ∑ k' ∈ communityFinset blockSize i, cutoffRemFun blockSize s k' g)
      simp only [Real.norm_eq_abs] at hnorm_int
      exact hnorm_int.trans ((integral_mono hint_sum.abs (integrable_const _) hpt).trans_eq
        (by simp))
    rwa [abs_mul, abs_of_pos hbi_pos] at h1
  change |∫ g, cutoffRemFun blockSize s k g ∂μ| ≤
    128 * sBar ^ 2 / Real.sqrt (communityProportions blockSize i)
  rw [communityProportions_apply, Real.sqrt_div hbi_pos.le,
    le_div_iff₀ (div_pos (Real.sqrt_pos.mpr hbi_pos) (Real.sqrt_pos.mpr hn_pos))]
  have hbi_sqrt_ne : Real.sqrt (blockSize i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbi_pos).ne'
  have hn_sqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hrew : |∫ g, cutoffRemFun blockSize s k g ∂μ| *
      (Real.sqrt (blockSize i : ℝ) / Real.sqrt (n : ℝ)) =
      ((blockSize i : ℝ) * |∫ g, cutoffRemFun blockSize s k g ∂μ|) /
        (Real.sqrt (blockSize i : ℝ) * Real.sqrt (n : ℝ)) := by
    field_simp [hbi_sqrt_ne, hn_sqrt_ne]
    rw [Real.sq_sqrt hbi_pos.le]
  rw [hrew, div_le_iff₀ (by positivity)]
  exact hbd_int.trans_eq (by ring)

private def scaledFlatMat {N : ℕ} (c : Fin N → Fin N → ℝ) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u w ↦ (Real.sqrt (N : ℝ))⁻¹ * c u w * g (u, w)

private lemma eventually_pi_l2_opNorm_scaledFlatMat_all (c : ∀ N : ℕ, Fin N → Fin N → ℝ)
    (hc : ∀ N u w, |c N u w| ≤ 1) :
    ∀ᶠ N : ℕ in atTop,
      (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
        {g | 4 < ‖scaledFlatMat (c N) g‖} ≤ ENNReal.ofReal ((N : ℝ)⁻¹ ^ 2) := by
  let P : ∀ N : ℕ, Measure (Fin N × Fin N → ℝ) :=
    fun N ↦ Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1
  let v : (N : ℕ) → Fin N → Fin N → ℝ := fun N u w ↦ (c N u w) ^ 2 / (N : ℝ)
  have hcsq : ∀ N u w, (c N u w) ^ 2 ≤ 1 := fun N u w ↦ by
    simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg _) (hc N u w)
  have hnn : ∀ N u w, 0 ≤ v N u w := fun N u w ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)
  have hmax : ∀ N u w, v N u w ≤ 1 / (N : ℝ) := fun N u w ↦
    div_le_div_of_nonneg_right (hcsq N u w) (Nat.cast_nonneg N)
  have hrow : ∀ N u, ∑ w : Fin N, v N u w ≤ 1 + 0 / (N : ℝ) := fun N u ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt u.isLt)
    calc ∑ w : Fin N, v N u w ≤ ∑ _ : Fin N, (1 / (N : ℝ)) := Finset.sum_le_sum fun w _ ↦ hmax N u w
      _ = 1 + 0 / (N : ℝ) := by simp [mul_inv_cancel₀ hN_pos.ne']
  have hcol : ∀ N w, ∑ u : Fin N, v N u w ≤ 1 + 0 / (N : ℝ) := fun N w ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt w.isLt)
    calc ∑ u : Fin N, v N u w ≤ ∑ _ : Fin N, (1 / (N : ℝ)) := Finset.sum_le_sum fun u _ ↦ hmax N u w
      _ = 1 + 0 / (N : ℝ) := by simp [mul_inv_cancel₀ hN_pos.ne']
  have hind : ∀ N,
      iIndepFun (fun p : Fin N × Fin N ↦ fun g ↦ scaledFlatMat (c N) g p.1 p.2) (P N) :=
    fun N ↦ by
      have hpi : iIndepFun (fun (p : Fin N × Fin N) (g : Fin N × Fin N → ℝ) ↦ g p) (P N) :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      simpa [scaledFlatMat, Function.comp_def, mul_assoc] using
        hpi.comp (fun p x ↦ ((Real.sqrt (N : ℝ))⁻¹ * c N p.1 p.2) * x)
          (fun _ ↦ measurable_const_mul _)
  have hlaw : ∀ N (u w : Fin N),
      HasLaw (fun g ↦ scaledFlatMat (c N) g u w) (gaussianReal 0 (v N u w).toNNReal) (P N) := by
    intro N u w
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt u.isLt)
    have heval : HasLaw (fun g : Fin N × Fin N → ℝ ↦ g (u, w)) (gaussianReal 0 1) (P N) :=
      ⟨(measurable_pi_apply (u, w)).aemeasurable,
        (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) (u, w)).map_eq⟩
    have hmul := gaussianReal_const_mul heval ((Real.sqrt (N : ℝ))⁻¹ * c N u w)
    have hvar : NNReal.mk (((Real.sqrt (N : ℝ))⁻¹ * c N u w) ^ 2) (sq_nonneg _) * 1 =
        (v N u w).toNNReal := by
      ext
      rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk, Real.coe_toNNReal _ (hnn N u w)]
      simp [v, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le, div_eq_inv_mul, mul_comm]
    simpa [scaledFlatMat, mul_assoc, hvar] using hmul
  have h := measure_l2_opNorm_gt_le_inv_pow_rectGaussianProfile
    (P := P) zero_le_one zero_le_one (show (0 : ℝ) < 2 by norm_num) v hnn hrow hcol hmax
    (fun N g ↦ scaledFlatMat (c N) g) hind hlaw 2
  filter_upwards [h] with N hN
  have h4 : (2 : ℝ) * Real.sqrt 1 + 2 = 4 := by norm_num
  rw [h4] at hN
  exact hN

private lemma eventually_pi_l2_opNorm_scaledFlatMat_seq {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (c : ∀ m : ℕ, Fin (n m) → Fin (n m) → ℝ) (hc : ∀ m u w, |c m u w| ≤ 1) :
    ∀ᶠ m : ℕ in atTop,
      (Measure.pi fun _ : Fin (n m) × Fin (n m) ↦ gaussianReal 0 1)
        {g | 4 < ‖scaledFlatMat (c m) g‖} ≤ ENNReal.ofReal ((n m : ℝ)⁻¹ ^ 2) := by
  classical
  by_contra hnot
  let Bad (m : ℕ) : Prop := ¬ (Measure.pi fun _ : Fin (n m) × Fin (n m) ↦ gaussianReal 0 1)
    {g | 4 < ‖scaledFlatMat (c m) g‖} ≤ ENNReal.ofReal ((n m : ℝ)⁻¹ ^ 2)
  have hfreq : ∃ᶠ m in atTop, Bad m := Filter.not_eventually.mp hnot
  have hex : ∀ B : ℕ, ∃ m, Bad m ∧ B ≤ n m := fun B ↦
    (hfreq.and_eventually (hn.eventually_ge_atTop B)).exists
  let seq : ℕ → ℕ := fun r ↦ Nat.recOn r (Classical.choose (hex 0))
    (fun _ prev ↦ Classical.choose (hex (n prev + 1)))
  have hbad_seq : ∀ r, Bad (seq r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hex 0)).1
    | succ r => exact (Classical.choose_spec (hex (n (seq r) + 1))).1
  have hmono : StrictMono (fun r ↦ n (seq r)) :=
    strictMono_nat_of_lt_succ fun r ↦ (Classical.choose_spec (hex (n (seq r) + 1))).2
  let c' : ∀ N : ℕ, Fin N → Fin N → ℝ := fun N u w ↦
    if h : ∃ r, n (seq r) = N then
      c (seq (Classical.choose h)) (finCongr (Classical.choose_spec h).symm u)
        (finCongr (Classical.choose_spec h).symm w)
    else 0
  have hc' : ∀ N u w, |c' N u w| ≤ 1 := fun N u w ↦ by
    dsimp only [c']; split_ifs with h
    · exact hc _ _ _
    · simp
  obtain ⟨r, hr⟩ :=
    (hmono.tendsto_atTop.eventually (eventually_pi_l2_opNorm_scaledFlatMat_all c' hc')).exists
  have hex_r : ∃ r', n (seq r') = n (seq r) := ⟨r, rfl⟩
  have hchoose : Classical.choose hex_r = r := hmono.injective (Classical.choose_spec hex_r)
  have hc'_eq : c' (n (seq r)) = c (seq r) := by
    ext u w; dsimp only [c']; rw [dite_eq_left_of_eq_true (eq_true hex_r)]
    have hcast : ∀ (r' : ℕ) (_ : r' = r) (hN : n (seq r') = n (seq r)),
        c (seq r') (finCongr hN.symm u) (finCongr hN.symm w) = c (seq r) u w := by
      rintro _ rfl _; rfl
    exact hcast _ hchoose (Classical.choose_spec hex_r)
  rw [hc'_eq] at hr; exact hbad_seq r hr

/-- Uniform high-probability bound on `‖B_m‖` and the second-order Neumann remainder vector
`((B_m^2 * (1 - B_m)⁻¹) *ᵥ 1)` for block-structured Gaussian interaction matrices with `s_m → 0`,
proved via Gaussian product Lipschitz concentration and within-community swap symmetry. -/
theorem eventually_measureReal_neumann_remainder_bound {b : ℕ} [NeZero b]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    {blockSize : ℕ → Fin b → ℕ}
    (hn : Tendsto (fun m ↦ totalSpecies (blockSize m)) atTop atTop)
    (hpos : ∀ᶠ m in atTop, ∀ i, 0 < blockSize m i)
    {s : ℕ → Matrix (Fin b) (Fin b) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (blockSize m)) × Fin (totalSpecies (blockSize m))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m)) :
    ∀ᶠ m in atTop, ∃ G : Set (Ω m), MeasurableSet G ∧
      (P m) Gᶜ ≤ ENNReal.ofReal (3 / (totalSpecies (blockSize m) : ℝ) ^ 2) ∧
      ∀ ω ∈ G,
        let B := blockInteractionMatrix (blockSize m) (s m) (A m ω)
        let sBar := maxAbsStrength (s m)
        ‖B‖ ≤ 1 / 4 ∧ ∀ k : Fin (totalSpecies (blockSize m)),
          |((B ^ 2 * (1 - B)⁻¹) *ᵥ 1) k| ≤
            128 * sBar ^ 2 / Real.sqrt (communityProportions (blockSize m)
              (communityOf (blockSize m) k)) +
              200 * sBar ^ 2 * Real.sqrt (Real.log (totalSpecies (blockSize m) : ℝ)) := by
  have hsBar_tendsto : Tendsto (fun m ↦ maxAbsStrength (s m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hall : ∀ᶠ m in atTop, ∀ p : Fin b × Fin b, |s m p.1 p.2| < ε :=
      eventually_all.mpr fun p ↦ by
        have hcont_ij : Continuous (fun M : Matrix (Fin b) (Fin b) ℝ ↦ M p.1 p.2) :=
          (continuous_apply p.2).comp (continuous_apply p.1)
        have hij : Tendsto (fun m ↦ s m p.1 p.2) atTop (𝓝 0) :=
          (hcont_ij.tendsto 0).comp hs
        simpa using (Metric.tendsto_nhds.mp hij) ε hε
    filter_upwards [hall] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxAbsStrength_nonneg (s m)),
      maxAbsStrength_def, Finset.sup'_lt_iff]
    exact fun p _ ↦ hm p
  let c : ∀ m : ℕ, Fin (totalSpecies (blockSize m)) → Fin (totalSpecies (blockSize m)) → ℝ :=
    fun m u w ↦ if maxAbsStrength (s m) = 0 then 0
      else s m (communityOf (blockSize m) u) (communityOf (blockSize m) w) / maxAbsStrength (s m)
  have hc : ∀ m u w, |c m u w| ≤ 1 := fun m u w ↦ by
    dsimp only [c]; split_ifs with h0
    · simp
    · have hs_pos : 0 < maxAbsStrength (s m) :=
        lt_of_le_of_ne (maxAbsStrength_nonneg (s m)) (Ne.symm h0)
      rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
      exact abs_entry_le_maxAbsStrength (s m) _ _
  have hop := eventually_pi_l2_opNorm_scaledFlatMat_seq hn c hc
  have hs_small : ∀ᶠ m in atTop, maxAbsStrength (s m) ≤ 1 / 16 :=
    hsBar_tendsto.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hn.eventually_ge_atTop 3, hpos, hs_small, hop] with m hm3 hm_pos hm_s hm_op
  let n := totalSpecies (blockSize m)
  let sBar := maxAbsStrength (s m)
  rcases eq_or_lt_of_le (maxAbsStrength_nonneg (s m)) with hs0 | hs_pos
  · refine ⟨Set.univ, MeasurableSet.univ, by simp, fun ω _ ↦ ?_⟩
    have hs_eq_zero : s m = 0 := by
      ext i j
      exact abs_eq_zero.mp (le_antisymm ((abs_entry_le_maxAbsStrength (s m) i j).trans hs0.symm.le)
        (abs_nonneg _))
    have hB0 : blockInteractionMatrix (blockSize m) (s m) (A m ω) = 0 := by
      ext u w; simp [hs_eq_zero]
    refine ⟨by rw [hB0, norm_zero]; norm_num, fun k ↦ ?_⟩
    rw [hB0, zero_pow two_ne_zero, zero_mul, Matrix.zero_mulVec, Pi.zero_apply, abs_zero]
    positivity
  · let μ := Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
    let flatA : Ω m → (Fin n × Fin n → ℝ) := fun ω p ↦ A m ω p.1 p.2
    have hflat_ae : AEMeasurable flatA (P m) :=
      aemeasurable_pi_iff.mpr fun p ↦ (hA_law m p).aemeasurable
    let flatM : Ω m → (Fin n × Fin n → ℝ) := hflat_ae.mk flatA
    have hflatM_meas : Measurable flatM := hflat_ae.measurable_mk
    have hae_eq : flatA =ᵐ[P m] flatM := hflat_ae.ae_eq_mk
    have hflatM_map : (P m).map flatM = μ := by
      rw [← Measure.map_congr hae_eq, ((hA_indep m).hasLaw_pi (hA_law m)).map_eq]
    let ε_conc : ℝ := 200 * sBar ^ 2 * Real.sqrt (Real.log (n : ℝ))
    have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hm3
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hlog_gt1 : 1 < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt hn_pos).mpr (Real.exp_one_lt_d9.trans_le (by linarith))
    have hε_nn : 0 ≤ ε_conc := by positivity
    let S₀ : Set (Fin n × Fin n → ℝ) := {g | 4 < ‖scaledFlatMat (c m) g‖}
    let S_k : Fin n → Set (Fin n × Fin n → ℝ) := fun k ↦
      {g | ε_conc ≤ |cutoffRemFun (blockSize m) (s m) k g -
        ∫ y, cutoffRemFun (blockSize m) (s m) k y ∂μ|}
    let S_bad : Set (Fin n × Fin n → ℝ) := S₀ ∪ ⋃ k : Fin n, S_k k
    have hS₀_meas : MeasurableSet S₀ := by
      have hcont_M : Continuous (fun g : Fin n × Fin n → ℝ ↦ ‖scaledFlatMat (c m) g‖) :=
        continuous_norm.comp (continuous_pi fun u ↦ continuous_pi fun w ↦ by
          dsimp [scaledFlatMat]; exact (continuous_apply (u, w)).const_mul _)
      exact measurableSet_lt measurable_const hcont_M.measurable
    have hSk_meas : ∀ k : Fin n, MeasurableSet (S_k k) := fun k ↦ by
      have hcont_f : Continuous (cutoffRemFun (blockSize m) (s m) k) :=
        (lipschitzWith_cutoffRemFun (blockSize m) hs_pos hm_s k).continuous.comp
          (PiLp.continuous_toLp 2 _)
      exact measurableSet_le measurable_const
        (continuous_abs.comp (hcont_f.sub continuous_const)).measurable
    have hSbad_meas : MeasurableSet S_bad := hS₀_meas.union (MeasurableSet.iUnion hSk_meas)
    have hμ_Sk : ∀ k : Fin n, μ (S_k k) ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 3) := fun k ↦ by
      have hlip := lipschitzWith_cutoffRemFun (blockSize m) hs_pos hm_s k
      have htail := measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith hlip hε_nn
      have hs_ne : sBar ≠ 0 := hs_pos.ne'
      have hquot : -ε_conc ^ 2 /
          (2 * ((⟨80 * maxAbsStrength (s m) ^ 2, by positivity⟩ : ℝ≥0) : ℝ) ^ 2) ≤
          -3 * Real.log (n : ℝ) := by
        change -(200 * sBar ^ 2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 /
          (2 * (80 * sBar ^ 2) ^ 2) ≤ -3 * Real.log (n : ℝ)
        have h1 : -(200 * sBar ^ 2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 /
            (2 * (80 * sBar ^ 2) ^ 2) = -(25 / 8 : ℝ) * Real.log (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; field_simp [hs_ne]; ring
        rw [h1]; linarith
      have hexp3 : Real.exp (-3 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 3 := by
        rw [show -3 * Real.log (n : ℝ) = -Real.log ((n : ℝ) ^ 3) by
          rw [Real.log_pow]; ring, Real.exp_neg, Real.exp_log (pow_pos hn_pos 3), one_div]
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
      calc 2 * Real.exp (-ε_conc ^ 2 /
              (2 * ((⟨80 * maxAbsStrength (s m) ^ 2, by positivity⟩ : ℝ≥0) : ℝ) ^ 2))
          ≤ 2 * Real.exp (-3 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquot) zero_le_two
        _ = 2 / (n : ℝ) ^ 3 := by rw [hexp3]; ring
    have hμ_bad : μ S_bad ≤ ENNReal.ofReal (3 / (n : ℝ) ^ 2) := by
      calc μ S_bad ≤ μ S₀ + μ (⋃ k : Fin n, S_k k) := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) + ∑ k : Fin n, μ (S_k k) :=
            add_le_add hm_op (measure_iUnion_fintype_le μ S_k)
        _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) + ∑ _ : Fin n, ENNReal.ofReal (2 / (n : ℝ) ^ 3) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hμ_Sk k)
        _ = ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) + (n : ℝ≥0∞) * ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
            simp
        _ = ENNReal.ofReal (3 / (n : ℝ) ^ 2) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp [hn_pos.ne']; ring
    obtain ⟨N_meas, hN_sub, hN_m, hN_zero⟩ := exists_measurable_superset_of_null hae_eq
    let G : Set (Ω m) := (flatM ⁻¹' S_bad)ᶜ \ N_meas
    have hG_meas : MeasurableSet G := (hSbad_meas.preimage hflatM_meas).compl.diff hN_m
    have hGc_le : (P m) Gᶜ ≤ ENNReal.ofReal (3 / (n : ℝ) ^ 2) := by
      have hGc_sub : Gᶜ ⊆ flatM ⁻¹' S_bad ∪ N_meas := fun ω hω ↦ by
        by_cases h1 : ω ∈ flatM ⁻¹' S_bad
        · exact Or.inl h1
        · exact Or.inr (by_contra fun h2 ↦ hω ⟨h1, h2⟩)
      calc (P m) Gᶜ ≤ (P m) (flatM ⁻¹' S_bad) + (P m) N_meas :=
            (measure_mono hGc_sub).trans (measure_union_le _ _)
        _ = μ S_bad + 0 := by rw [← Measure.map_apply hflatM_meas hSbad_meas, hflatM_map, hN_zero]
        _ ≤ ENNReal.ofReal (3 / (n : ℝ) ^ 2) := by simp [hμ_bad]
    refine ⟨G, hG_meas, hGc_le, fun ω hω ↦ ?_⟩
    have h_eq : flatA ω = flatM ω := by_contra fun hne ↦ hω.2 (hN_sub hne)
    have hnot_bad : flatA ω ∉ S_bad := by rw [h_eq]; exact hω.1
    have hnot_S0 : ¬ 4 < ‖scaledFlatMat (c m) (flatA ω)‖ := fun h ↦ hnot_bad (Or.inl h)
    have hB_scale : blockInteractionMatrix (blockSize m) (s m) (A m ω) =
        sBar • scaledFlatMat (c m) (flatA ω) := by
      ext u w
      simp only [blockInteractionMatrix_apply, Matrix.smul_apply, smul_eq_mul, scaledFlatMat,
        Matrix.of_apply, c, hs_pos.ne', ↓reduceIte, flatA]
      field_simp [hs_pos.ne']; ring
    have hB_le : ‖blockInteractionMatrix (blockSize m) (s m) (A m ω)‖ ≤ 4 * sBar := by
      rw [hB_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have h4 := not_lt.mp hnot_S0; nlinarith
    refine ⟨hB_le.trans (by dsimp [sBar]; linarith), fun k ↦ ?_⟩
    have hnot_Sk : ¬ ε_conc ≤ |cutoffRemFun (blockSize m) (s m) k (flatA ω) -
        ∫ y, cutoffRemFun (blockSize m) (s m) k y ∂μ| :=
      fun h ↦ hnot_bad (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
    have hψ_one : cutoffRemFun (blockSize m) (s m) k (flatA ω) =
        ((blockInteractionMatrix (blockSize m) (s m) (A m ω) ^ 2 *
          (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω))⁻¹) *ᵥ 1) k := by
      have hmat : matOfFlat (flatA ω) = A m ω := by ext u w; rfl
      simp only [cutoffRemFun, hmat, remVec]
      rw [cutoffPsi_eq_one (by positivity) hB_le, one_mul]
    have hmean := abs_integral_cutoffRemFun_le hs_pos hm_s (hm_pos (communityOf (blockSize m) k))
      (mem_communityFinset_iff.mpr rfl)
    rw [← hψ_one]
    calc |cutoffRemFun (blockSize m) (s m) k (flatA ω)|
        ≤ |∫ y, cutoffRemFun (blockSize m) (s m) k y ∂μ| +
            |cutoffRemFun (blockSize m) (s m) k (flatA ω) -
              ∫ y, cutoffRemFun (blockSize m) (s m) k y ∂μ| := by
          simpa using abs_add_le (∫ y, cutoffRemFun (blockSize m) (s m) k y ∂μ)
            (cutoffRemFun (blockSize m) (s m) k (flatA ω) -
              ∫ y, cutoffRemFun (blockSize m) (s m) k y ∂μ)
      _ ≤ 128 * sBar ^ 2 / Real.sqrt (communityProportions (blockSize m)
            (communityOf (blockSize m) k)) + ε_conc := add_le_add hmean (not_le.mp hnot_Sk).le

end

end Papers.arxiv_2311_09470

end
