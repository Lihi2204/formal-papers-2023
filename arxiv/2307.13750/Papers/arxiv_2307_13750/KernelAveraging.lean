module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13750.DiscreteMRF
public import Papers.arxiv_2307_13750.GaussianMRF
public import Papers.arxiv_2307_13750.KernelConcentration

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Kernel-Averaged Sample Complexity for Gaussian and Discrete MRFs

Formalizes Propositions 5 and 6 (`prop_gmrf_sample_ker`, `prop_dmrf_sample_ker`) from Section 6.3
of Salar Fattahi and Andrés Gómez, *"Solution Path of Time-varying Markov Random Fields with
Discrete Regularization"* (`arXiv:2307.13750v1`), together with intended-domain joint non-vacuity
witnesses.

## Main declarations

- `gmrfKernelCov`, `gmrfKernelMeanConst`, `gmrfKernelErrorConst`,
  `gmrf_kernel_sample_complexity`: Proposition 5 (1-sample-per-time GMRF kernel sample complexity).
- `dmrfKernelMeanConst`, `dmrfKernelRadius`, `dmrf_kernel_sample_complexity`: Proposition 6
  (1-sample-per-time DMRF kernel sample complexity).
- `gmrf_sample_complexity_nonvacuous`, `gmrf_kernel_sample_complexity_nonvacuous`,
  `dmrf_kernel_sample_complexity_nonvacuous`: intended-domain joint non-vacuity witnesses for
  Theorem 3, Proposition 5, and Proposition 6.

## Source correspondence

- Proposition `prop_gmrf_sample_ker` (`main_arXiv.tex:1162-1182`) ->
  `gmrf_kernel_sample_complexity`.
- Proposition `prop_dmrf_sample_ker` (`main_arXiv.tex:1200-1220`) ->
  `dmrf_kernel_sample_complexity`.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open MeasureTheory ProbabilityTheory Real Set
open Function (uncurry curry support mem_support)
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace

/-! ### Propositions 5 & 6: Kernel-averaged `(ProxGL)` sample complexity for GMRFs and DMRFs -/

/-- Kernel-averaged empirical covariance matrix $\widehat{\Sigma}^{\mathrm{ker}}_t$ for 1-sample
time-varying GMRFs. -/
noncomputable def gmrfKernelCov {n : Type*} (K : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (t : Fin (T + 1)) : Matrix n n ℝ :=
  Matrix.of (curry (kernelEmpiricalMean K h gmrfSuffStat x t))
@[simp] lemma gmrfKernelCov_apply {n : Type*} (K : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (t : Fin (T + 1)) (i j : n) :
    gmrfKernelCov K h x t i j = ∑ s : Fin (T + 1), kernelWeight K T h s t * (x s i * x s j) := rfl
theorem gmrfKernelCov_isSymm {n : Type*} (K : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (t : Fin (T + 1)) : (gmrfKernelCov K h x t).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gmrfKernelCov_apply, mul_comm (x _ j)]
@[simp] theorem uncurry_gmrfKernelCov {n : Type*} (K : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (t : Fin (T + 1)) :
    uncurry (gmrfKernelCov K h x t) = kernelEmpiricalMean K h gmrfSuffStat x t := by ext ⟨_, _⟩; rfl
/-- Mean-error numerator $\mathcal{A}_{\mathrm{g}} = \mathcal{C}^{\mathrm{ker}} +
4 \kappa_3 K_u \sqrt{17 \log |n|}$ for 1-sample GMRF kernel averaging ($\tau = 15 / 2$). -/
noncomputable def gmrfKernelMeanConst (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ : ℝ) (d : ℕ) : ℝ :=
  kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + 4 * κ₃ * K_u * sqrt (17 * log d)
lemma gmrfKernelMeanConst_def (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ : ℝ) (d : ℕ) :
    gmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ d =
      kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + 4 * κ₃ * K_u * sqrt (17 * log d) := rfl
/-- Precision-error prefactor $\mathcal{E}_{\mathrm{g}}^{\mathrm{ker}} =
\frac{4 (\kappa_1 + 1)}{\kappa_2^2} \mathcal{A}_{\mathrm{g}}$ for Proposition 5. -/
noncomputable def gmrfKernelErrorConst (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₁ κ₂ κ₃ : ℝ) (d : ℕ) : ℝ :=
  (4 * (κ₁ + 1) / κ₂ ^ 2) * gmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ d
lemma gmrfKernelErrorConst_def (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₁ κ₂ κ₃ : ℝ) (d : ℕ) :
    gmrfKernelErrorConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₁ κ₂ κ₃ d =
      (4 * (κ₁ + 1) / κ₂ ^ 2) * gmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ d := rfl

section GMRFSubGamma
open TauCeti.Probability
open scoped MatrixOrder Matrix.Norms.L2Operator
private lemma gmrfSuffStat_subGamma {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosDef)
    {κ₃ : ℝ} (hκ₃ : 1 ≤ κ₃) (hSi : ‖uncurry S‖ ≤ κ₃) {Y : Ω → EuclideanSpace ℝ n}
    (hLaw : HasLaw Y (multivariateGaussian 0 S) P) (p : n × n) :
    HasTwoSidedSubGammaMGF (fun ω ↦ gmrfSuffStat (Y ω) p - uncurry S p)
      (2 * toNNReal κ₃ ^ 2) (2 * toNNReal κ₃) P := by
  rcases p with ⟨i, j⟩; set K3 : ℝ≥0 := toNNReal κ₃
  have hK3 : (K3 : ℝ) = κ₃ := coe_toNNReal κ₃ (by linarith)
  have hSym : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let E : n → n → Matrix n n ℝ := fun a₀ b₀ ↦
    Matrix.of fun a b ↦ if a = a₀ then if b = b₀ then 1 else 0 else 0
  have hEM : ∀ (a₀ b₀ : n) (M : Matrix n n ℝ), E a₀ b₀ * M =
      Matrix.of fun a b ↦ if a = a₀ then M b₀ b else 0 := fun a₀ b₀ M ↦ by
    ext a b; by_cases ha : a = a₀ <;> simp [E, Matrix.mul_apply, ha]
  have htr1 : ∀ a₀ b₀ : n, (E a₀ b₀ * S).trace = S b₀ a₀ := fun a₀ b₀ ↦ by
    simp [hEM, Matrix.trace, Matrix.diag_apply]
  have htr2 : ∀ a₀ b₀ c₀ d₀ : n, ((E a₀ b₀ * S) * (E c₀ d₀ * S)).trace = S b₀ c₀ * S d₀ a₀ :=
    fun a₀ b₀ c₀ d₀ ↦ by simp [hEM, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  let Θ : Matrix n n ℝ := (1 / 2 : ℝ) • (E i j + E j i)
  have hΘ : Θ.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    ext a b
    simp only [Matrix.transpose_apply, Θ, E, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
    · by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp [hai, haj, hbi, hbj, hij, Ne.symm hij, add_comm])
  set B := CFC.sqrt S * Θ * CFC.sqrt S
  have hSq : (CFC.sqrt S).IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hB : B.IsHermitian := by
    change Bᴴ = B; simp only [B, Matrix.conjTranspose_mul, hSq.eq, hΘ.eq, Matrix.mul_assoc]
  have hent : ∀ a b : n, |S a b| ≤ κ₃ := fun a b ↦ (norm_le_pi_norm (uncurry S) (a, b)).trans hSi
  have htrS : (Θ * S).trace = S i j := by
    simp only [Θ, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, htr1,
      hSym.apply j i, smul_eq_mul]; ring
  have hBB : (B * B).trace ≤ κ₃ ^ 2 := by
    rw [hS.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self Θ, Matrix.mul_assoc (Θ * S) Θ S]
    have hexp : Θ * S * (Θ * S) = (1 / 4 : ℝ) • ((E i j * S) * (E i j * S) +
        (E i j * S) * (E j i * S) + (E j i * S) * (E i j * S) + (E j i * S) * (E j i * S)) := by
      simp only [Θ, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add,
        smul_smul]
      norm_num; abel
    rw [hexp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      htr2, htr2, htr2, htr2, smul_eq_mul]
    have hd : S i i * S j j ≤ κ₃ ^ 2 := (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul (hent i i) (hent j j) (abs_nonneg _) (by linarith)).trans_eq (sq κ₃).symm))
    have hsij2 : S i j ^ 2 ≤ κ₃ ^ 2 := sq_abs (S i j) ▸ pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
    have hsji2 : S j i ^ 2 ≤ κ₃ ^ 2 := sq_abs (S j i) ▸ pow_le_pow_left₀ (abs_nonneg _) (hent j i) 2
    nlinarith
  have hopB : ‖B‖ ≤ κ₃ := by
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun k ↦ ?_
    have hle : hB.eigenvalues k ^ 2 ≤ κ₃ ^ 2 := (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)).trans (Matrix.IsHermitian.trace_mul_self_eq_sum_eigenvalues_sq hB ▸ hBB)
    simpa only [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < κ₃)] using sq_le_sq.mp hle
  have hbase : HasTwoSidedSubGammaMGF (fun z : EuclideanSpace ℝ n ↦ ⟪z, B.toEuclideanLin z⟫ -
      B.trace) (2 * K3 ^ 2) (2 * K3) (stdGaussian (EuclideanSpace ℝ n)) :=
    (hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hB).mono
      (mul_le_mul_of_nonneg_left (toNNReal_le_iff_le_coe.mpr (by push_cast [hK3]; exact hBB))
        zero_le_two)
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mp (by push_cast [hK3]; exact hopB))
        zero_le_two)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let f : EuclideanSpace ℝ n → ℝ := fun y ↦ ⟪y, Θ.toEuclideanLin y⟫ - (Θ * S).trace
  have hf : Measurable f := ((Continuous.inner continuous_id
    Θ.toEuclideanLin.toContinuousLinearMap.continuous).sub continuous_const).measurable
  have hcomp : (fun z ↦ ⟪z, B.toEuclideanLin z⟫ - B.trace) = f ∘ T := funext fun z ↦ by
    dsimp [f, T, B]; rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin,
      hS.posSemidef.trace_sqrt_mul_mul_sqrt Θ]
  rw [hcomp] at hbase
  have hid := (HasTwoSidedSubGammaMGF.id_map_iff (hf.comp T.continuous.measurable).aemeasurable).mpr
    hbase
  rw [← Measure.map_map hf T.continuous.measurable,
    ← multivariateGaussian_zero_eq_map_stdGaussian_sqrt, ← hLaw.map_eq] at hid
  refine (HasTwoSidedSubGammaMGF.of_map (X := f) hLaw.aemeasurable
    ((HasTwoSidedSubGammaMGF.id_map_iff hf.aemeasurable).mp hid)).congr (.of_forall fun ω ↦ ?_)
  have he : ∀ a₀ b₀ : n, (∑ a, (∑ b, E a₀ b₀ a b * Y ω b) * Y ω a) = Y ω a₀ * Y ω b₀ :=
    fun a₀ b₀ ↦ by simp [E, mul_comm]
  dsimp [f, gmrfSuffStat_apply, Function.uncurry]; rw [htrS]
  simp only [Θ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hlin : (∑ a, (∑ b, 1 / 2 * (E i j a b + E j i a b) * Y ω b) * Y ω a) =
      (1 / 2 : ℝ) * ((∑ a, (∑ b, E i j a b * Y ω b) * Y ω a) +
        (∑ a, (∑ b, E j i a b * Y ω b) * Y ω a)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← add_mul, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
    exact congrArg (· * Y ω a) (Finset.sum_congr rfl fun b _ ↦ by ring)
  linarith [hlin, he i j, he j i]
end GMRFSubGamma

private lemma minNonzeroMag_pos {ι : Type*} [Finite ι] (f : ι → ℝ) : 0 < minNonzeroMag f := by
  rw [← ENNReal.ofReal_zero, ofReal_lt_minNonzeroMag_iff]; exact fun _ hp ↦ abs_pos.mpr hp
private lemma minSparsistencySignal_pos {T : ℕ} {ι : Type*} [Finite ι] (θ : Fin (T + 1) → ι → ℝ)
    (t : Fin (T + 1)) : 0 < minSparsistencySignal θ t := by
  let f : Fin T → ENNReal := fun s ↦ minNonzeroMag (θ s.succ - θ s.castSucc) / 2
  have hiInf : 0 < ⨅ s : Fin T, f s := by
    rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact (ENNReal.div_pos (minNonzeroMag_pos _).ne' ENNReal.ofNat_ne_top).trans_le
      (le_iInf fun s ↦ hs₀ s (Finset.mem_univ s))
  rw [minSparsistencySignal_def]; exact lt_min (minNonzeroMag_pos _)
    (lt_min (hiInf.trans_le (iInf_mono fun _ ↦ le_iInf fun _ ↦ le_rfl))
      (hiInf.trans_le (iInf_mono fun _ ↦ le_iInf fun _ ↦ le_rfl)))
private lemma measureReal_iInter_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} {E : Fin (M + 1) → Set Ω} {b : ℝ}
    (hEn : ∀ j, NullMeasurableSet (E j) P) (hEp : ∀ j, 1 - b ≤ P.real (E j)) :
    1 - ((M : ℝ) + 1) * b ≤ P.real (⋂ j, E j) := by
  have hc : ∀ S : Set Ω, NullMeasurableSet S P → P.real Sᶜ = 1 - P.real S := fun S hS ↦ by
    rw [measureReal_compl₀ hS, probReal_univ]
  have hu : P.real (⋃ j, (E j)ᶜ) ≤ ((M : ℝ) + 1) * b :=
    ((measureReal_iUnion_fintype_le fun j ↦ (E j)ᶜ).trans (Finset.sum_le_sum
      (g := fun _ : Fin (M + 1) ↦ b) fun j _ ↦ by linarith [hc (E j) (hEn j), hEp j])).trans_eq
      (by simp)
  rw [show (⋂ j, E j) = (⋃ j, (E j)ᶜ)ᶜ by ext; simp, hc _ (.iUnion fun j ↦ (hEn j).compl)]
  linarith
private lemma ofReal_two_div_rpow_quarter_lt {E T : ℝ} {m : ENNReal} (hTp : 0 < T) (hmp : 0 < m)
    (hT : (2 * E / m.toReal) ^ 4 < T) : ENNReal.ofReal (2 * (E / T ^ (1 / 4 : ℝ))) < m := by
  rcases eq_or_ne m ⊤ with rfl | hmt; · exact ENNReal.ofReal_lt_top
  have hm : 0 < m.toReal := ENNReal.toReal_pos hmp.ne' hmt
  have hT4 : (T ^ (1 / 4 : ℝ)) ^ 4 = T := by rw [← rpow_natCast, ← rpow_mul hTp.le]; norm_num
  have hlt : 2 * E / m.toReal < T ^ (1 / 4 : ℝ) := by
    by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ (by positivity) hge 4, hT4]
  rw [← ENNReal.ofReal_toReal hmt, show 2 * (E / T ^ (1 / 4 : ℝ)) = (2 * E) / T ^ (1 / 4 : ℝ) by
    ring]
  exact (ENNReal.ofReal_lt_ofReal_iff hm).mpr
    ((div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hm).mp hlt]))

/-- Proposition 5 (`prop_gmrf_sample_ker`, repaired): single-sample-per-time `(ProxGL)` estimation
error and smooth/sparse-change sparsistency for time-varying GMRFs with kernel averaging on any
interior sub-horizon $t_0, \dots, t_0 + M$. -/
theorem gmrf_kernel_sample_complexity {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {μ μ' μ'' : ℝ → n × n → ℝ} {Γ₀ Γ₁ Γ₂ : ℝ} {K K' K'' : ℝ → ℝ} {K_u K₁ K₂ : ℝ}
    (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) {T t₀ M : ℕ} (hT : 1 ≤ T) (htM : t₀ + M ≤ T)
    (hh_lo : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t₀ : ℝ) / T)
    (hh_hi : ((t₀ + M : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ))
    {κ₁ κ₂ κ₃ sp r : ℝ} {ΘStar SStar : Fin (T + 1) → Matrix n n ℝ}
    (hMean : ∀ s, uncurry (SStar s) = μ ((s : ℝ) / T))
    (hBound : ∀ s, HasGMRFBoundedNorm κ₁ κ₂ κ₃ (ΘStar s) (SStar s))
    (hSparse : ∀ s, IsWeaklySparse sp r (SStar s)) {X : Fin (T + 1) → Ω → EuclideanSpace ℝ n}
    (hIndep : iIndepFun X P) (hLaw : ∀ s, HasLaw (X s) (multivariateGaussian 0 (SStar s)) P)
    (hT_sub : 68 * log (Fintype.card n) ≤ (T : ℝ))
    (hT_sp : (2 * gmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ (Fintype.card n) /
      (κ₂ / (20 * sp)) ^ (1 / (1 - r))) ^ 4 ≤ (T : ℝ)) :
    let h := (T : ℝ) ^ (-1 / 4 : ℝ)
    let idx : Fin (M + 1) → Fin (T + 1) := fun j ↦ ⟨t₀ + j.1, by omega⟩
    let errC := gmrfKernelErrorConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₁ κ₂ κ₃ (Fintype.card n)
    let ν := 2 * gmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ (Fintype.card n) / (T : ℝ) ^ (1 / 4 : ℝ)
    let lam : Fin (M + 1) → ℝ := fun _ ↦ errC / (T : ℝ) ^ (1 / 4 : ℝ)
    let center : Ω → Fin (M + 1) → n × n → ℝ := fun ω j ↦
      uncurry (gmrfApproxBackward ν (gmrfKernelCov K h (fun s ↦ X s ω) (idx j)))
    let ΘSub : Fin (M + 1) → Matrix n n ℝ := fun j ↦ ΘStar (idx j)
    let goodEvent : Set Ω := {ω | (∀ j, IsUnit (matrixSoftThreshold ν
        (gmrfKernelCov K h (fun s ↦ X s ω) (idx j)))) ∧
      IsProxGLFeasible (center ω) lam (fun j ↦ uncurry (ΘSub j))}
    1 - 2 * ((M : ℝ) + 1) * (Fintype.card n : ℝ) ^ (-15 : ℝ) ≤ P.real goodEvent ∧
    ∀ ω ∈ goodEvent,
      (∀ (γ q : ℝ) (ΘHat : Fin (M + 1) → Matrix n n ℝ),
        IsProxGLOptimal γ q (center ω) lam (fun j ↦ uncurry (ΘHat j)) →
          ∀ j, ‖uncurry (ΘHat j - ΘSub j)‖ ≤ 2 * lam j) ∧
      (∀ (γ q D : ℝ) (ΘHat : Fin (M + 1) → Matrix n n ℝ),
        IsProxGLOptimal γ q (center ω) lam (fun j ↦ uncurry (ΘHat j)) →
        IsSmoothlyChanging q D (fun j ↦ uncurry (ΘSub j)) → 1 ≤ q → D / (1 + D) < γ → γ ≤ 1 →
        (∀ j, (2 * errC / (minNonzeroMag (uncurry (ΘSub j))).toReal) ^ 4 < (T : ℝ)) →
          ∀ j, support (uncurry (ΘHat j)) = support (uncurry (ΘSub j))) ∧
      (∀ (γ : ℝ) (ΘHat : Fin (M + 1) → Matrix n n ℝ),
        IsProxGLOptimal γ 0 (center ω) lam (fun j ↦ uncurry (ΘHat j)) → 0 < γ → γ < 1 →
        (∀ j, (2 * errC / (minSparsistencySignal (fun u ↦ uncurry (ΘSub u)) j).toReal) ^ 4 <
          (T : ℝ)) → (∀ j, support (uncurry (ΘHat j)) = support (uncurry (ΘSub j))) ∧
          ∀ u : Fin M, support (uncurry (ΘHat u.succ - ΘHat u.castSucc)) =
            support (uncurry (ΘSub u.succ - ΘSub u.castSucc))) := by
  intro h idx errC ν lam center ΘSub goodEvent
  have hn_ne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let k₀ : n := Classical.choice hn_ne
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have ⟨hΘ₀, hS₀, hκ₁, hκ₂, _, hκ₃, _, _, _⟩ := hBound 0
  have ⟨hΓ₀, hΓ₁, hΓ₂, _, _⟩ := hDer; have ⟨hKu, hK₁, hK₂, _, _, _, _, _, _, _, _, _⟩ := hKer
  have ⟨_, hr₀, hr₁, hrow₀⟩ := hSparse 0
  have hsp_pos : 0 < sp := by
    have hd : SStar 0 k₀ k₀ ≠ 0 := (hS₀ ▸ hΘ₀.inv).diag_pos.ne'
    have htp : 0 < temporalPenalty r (SStar 0 k₀ k₀) := by
      rcases hr₀.eq_or_lt with rfl | hr
      · simp [temporalPenalty_zero_left_of_ne_zero hd]
      · rw [temporalPenalty_of_pos hr]; exact rpow_pos_of_pos (abs_pos.mpr hd) r
    exact htp.trans_le ((Finset.single_le_sum (fun _ _ ↦ temporalPenalty_nonneg hr₀ _)
      (Finset.mem_univ k₀)).trans (hrow₀ k₀))
  set d : ℝ := (Fintype.card n : ℝ)
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hn; have hld : 0 < log d := log_pos (by linarith)
  set Ag := gmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ κ₃ (Fintype.card n)
  have hAg : 0 < Ag := by
    dsimp [Ag]; rw [gmrfKernelMeanConst_def, kernelMeanBiasConst_def]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hT4 : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = T := by
    rw [← rpow_natCast, ← rpow_mul hTp.le]; norm_num
  have hν_hi : ν ≤ (κ₂ / (20 * sp)) ^ (1 / (1 - r)) := by
    set b := (κ₂ / (20 * sp)) ^ (1 / (1 - r)); have hb : 0 < b := by dsimp [b]; positivity
    exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' hb).mp
      (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) (hT_sp.trans_eq hT4.symm)))
  have hpc : 2 ≤ Fintype.card (n × n) := by rw [Fintype.card_prod]; nlinarith
  have hp2 : (Fintype.card (n × n) : ℝ) = d ^ 2 := by rw [Fintype.card_prod]; push_cast; ring
  have hlp : log (Fintype.card (n × n)) = 2 * log d := by rw [hp2, log_pow]; push_cast; ring
  set K3 : ℝ≥0 := toNNReal κ₃; have hK3 : (K3 : ℝ) = κ₃ := coe_toNNReal κ₃ (by linarith)
  set v₀ : ℝ≥0 := 2 * K3 ^ 2; set c₀ : ℝ≥0 := 2 * K3
  have hv₀_coe : (v₀ : ℝ) = 2 * κ₃ ^ 2 := by dsimp [v₀]; push_cast [hK3]; ring
  have hc₀_coe : (c₀ : ℝ) = 2 * κ₃ := by dsimp [c₀]; push_cast [hK3]; ring
  have hv₀ : 0 < v₀ := NNReal.coe_pos.mp (by rw [hv₀_coe]; positivity)
  have hSub : ∀ s p, HasTwoSidedSubGammaMGF
      (fun ω ↦ gmrfSuffStat (X s ω) p - μ ((s : ℝ) / T) p) v₀ c₀ P := fun s p ↦ by
    obtain ⟨hΘs, hSs, _, _, _, _, _, _, hSis⟩ := hBound s
    rw [← hMean s]; exact gmrfSuffStat_subGamma (hSs ▸ hΘs.inv) hκ₃ hSis (hLaw s) p
  have hϕ : ∀ p : n × n, Measurable (fun z : EuclideanSpace ℝ n ↦ gmrfSuffStat z p) := fun p ↦
    ((EuclideanSpace.proj p.1).continuous.measurable).mul
      ((EuclideanSpace.proj p.2).continuous.measurable)
  have hAg_eq : kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + kernelDevConst (v₀ : ℝ) * K_u *
      sqrt (((15 / 2 : ℝ) + 1) * log (Fintype.card (n × n))) = Ag := by
    rw [hv₀_coe, kernelDevConst_def, show 8 * (2 * κ₃ ^ 2) = (4 * κ₃) ^ 2 by ring,
      sqrt_sq (by positivity), hlp, show ((15 / 2 : ℝ) + 1) * (2 * log d) = 17 * log d by ring]; rfl
  have hT_sg : 2 * ((c₀ : ℝ) ^ 2 / (v₀ : ℝ)) * ((15 / 2 : ℝ) + 1) * log (Fintype.card (n × n)) ≤
      (T : ℝ) := by
    rw [hv₀_coe, hc₀_coe, hlp]
    linarith [show 2 * ((2 * κ₃) ^ 2 / (2 * κ₃ ^ 2)) * ((15 / 2 : ℝ) + 1) * (2 * log d) =
      68 * log d by field_simp [show κ₃ ≠ 0 by linarith]; ring]
  have hstep : ∀ j : Fin (M + 1), ∃ E : Set Ω, NullMeasurableSet E P ∧
      1 - 2 * d ^ (-15 : ℝ) ≤ P.real E ∧ E ⊆ {ω |
        IsUnit (matrixSoftThreshold ν (gmrfKernelCov K h (fun s ↦ X s ω) (idx j))) ∧
        ‖uncurry (ΘSub j) - center ω j‖ ≤ lam j} := fun j ↦ by
    set t := idx j
    have ht_lo : h ≤ (t : ℝ) / T := hh_lo.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.le_add_right t₀ j.1)) hTp.le)
    have ht_hi : (t : ℝ) / T ≤ 1 - h := (div_le_div_of_nonneg_right
      (by exact_mod_cast (show t₀ + j.1 ≤ t₀ + M by omega)) hTp.le).trans hh_hi
    obtain ⟨hinv, hbias, hlip⟩ := gmrfApproxBackward_bias_and_lip (hBound t) (hSparse t) hν hν_hi
    set α := min (κ₂ * ν ^ r / (24 * sp)) (ν / 2)
    have hα_eq : α = ν / 2 := min_eq_right (by
      have hrp : ν ^ (1 - r) ≤ κ₂ / (20 * sp) := by
        simpa [← rpow_mul (by positivity : 0 ≤ κ₂ / (20 * sp)),
          inv_mul_cancel₀ (sub_pos.mpr hr₁).ne'] using rpow_le_rpow hν.le hν_hi (sub_pos.mpr hr₁).le
      have hm := mul_le_mul_of_nonneg_right hrp (rpow_nonneg hν.le r)
      rw [← rpow_add hν, sub_add_cancel, rpow_one] at hm
      linarith [show (5 / 6 : ℝ) * (κ₂ / (20 * sp) * ν ^ r) = κ₂ * ν ^ r / (24 * sp) by ring])
    have hT_lip : ((kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + kernelDevConst (v₀ : ℝ) * K_u *
        sqrt (((15 / 2 : ℝ) + 1) * log (Fintype.card (n × n)))) / α) ^ 4 ≤ (T : ℝ) := by
      have hν_eq : ν = 2 * Ag / (T : ℝ) ^ (1 / 4 : ℝ) := rfl
      rw [hAg_eq, hα_eq, hν_eq, show Ag / ((2 * Ag / (T : ℝ) ^ (1 / 4 : ℝ)) / 2) =
        (T : ℝ) ^ (1 / 4 : ℝ) by field_simp [hAg.ne'], hT4]
    obtain ⟨hΘt, hSt, _, _, _, _, _, _, _⟩ := hBound t
    have hSymS : (SStar t).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hSt ▸ hΘt.inv).isHermitian
    have hμR : μ ((t : ℝ) / T) ∈ {z : n × n → ℝ | (Matrix.of (curry z)).IsSymm} := by
      rw [← hMean t]; simpa [show Matrix.of (curry (uncurry (SStar t))) = SStar t by ext; rfl]
    rw [hMean t] at hlip
    obtain ⟨E, hEn, hEp, hEs⟩ := kernel_back_step (θStar := uncurry (ΘSub j)) hpc hDer hKer hT t
      ht_lo ht_hi hϕ hIndep hv₀ hSub hlip hμR
      (.of_forall fun ω ↦ gmrfKernelCov_isSymm K h (fun s ↦ X s ω) t)
      (by norm_num : (0 : ℝ) ≤ 15 / 2) hT_sg hT_lip
    rw [show (Fintype.card (n × n) : ℝ) ^ (-(15 / 2 : ℝ)) = d ^ (-15 : ℝ) by
      rw [hp2, show d ^ 2 = d ^ (2 : ℝ) by norm_num, ← rpow_mul (by positivity)]; congr 1; norm_num]
      at hEp
    refine ⟨E, hEn, hEp, fun ω hω ↦ ?_⟩; obtain ⟨_, hαb, hbk⟩ := hEs hω
    let Sk := gmrfKernelCov K h (fun s ↦ X s ω) t
    have hSk_sub : uncurry (Sk - SStar t) = uncurry Sk - μ ((t : ℝ) / T) := by
      rw [← hMean t]; ext ⟨_, _⟩; rfl
    refine ⟨(hinv Sk (gmrfKernelCov_isSymm K h (fun s ↦ X s ω) t)
      (by rwa [hSk_sub, uncurry_gmrfKernelCov])).1, ?_⟩
    rw [hAg_eq] at hbk
    have hbias' : backwardApproxBias (uncurry (ΘSub j))
        (fun z ↦ uncurry (gmrfApproxBackward ν (Matrix.of (curry z)))) (μ ((t : ℝ) / T)) ≤
        (2 * κ₁ / κ₂ ^ 2) * ν := by
      rw [backwardApproxBias_def, ← hMean t,
        show Matrix.of (curry (uncurry (SStar t))) = SStar t by ext; rfl,
        show uncurry (ΘSub j) - uncurry (gmrfApproxBackward ν (SStar t)) =
          uncurry (ΘStar t - gmrfApproxBackward ν (SStar t)) by ext ⟨_, _⟩; rfl]
      exact hbias.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)) hν.le)
    exact hbk.trans ((add_le_add hbias' le_rfl).trans_eq
      (by dsimp [lam, errC, ν]; rw [gmrfKernelErrorConst_def]; ring))
  choose E hEn hEp hEs using hstep; refine ⟨?_, fun ω ⟨_, hA1⟩ ↦ ?_⟩
  · refine (by ring_nf : 1 - 2 * ((M : ℝ) + 1) * d ^ (-15 : ℝ) =
      1 - ((M : ℝ) + 1) * (2 * d ^ (-15 : ℝ))).trans_le ((measureReal_iInter_ge hEn hEp).trans
        (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)))
    simp only [mem_iInter] at hω
    exact ⟨fun j ↦ (hEs j (hω j)).1, isProxGLFeasible_iff.mpr fun j ↦ (hEs j (hω j)).2⟩
  · have hsub_u : ∀ A B : Matrix n n ℝ, uncurry (A - B) = uncurry A - uncurry B := fun _ _ ↦ by
      ext ⟨_, _⟩; rfl
    refine ⟨fun γ q ΘHat hOpt j ↦ (hsub_u _ _).symm ▸ estimation_error_of_proxGLOptimal hA1 hOpt j,
      fun γ q D ΘHat hOpt hSm hq hγ₀ hγ₁ hTs ↦
        sparsistency_smooth_of_proxGLOptimal hA1 hOpt hSm hq hγ₀ hγ₁ fun j ↦
          ofReal_lt_minNonzeroMag_iff.mp (ofReal_two_div_rpow_quarter_lt hTp
            (minNonzeroMag_pos _) (hTs j)),
      fun γ ΘHat hOpt hγ₀ hγ₁ hTs ↦ ?_⟩
    obtain ⟨hs1, hs2⟩ := signal_bounds_of_lt_minSparsistencySignal fun j ↦
      ofReal_two_div_rpow_quarter_lt hTp (minSparsistencySignal_pos _ j) (hTs j)
    have hrec := sparsistency_sparse_of_proxGLOptimal hA1 hOpt hγ₀ hγ₁ hs1 hs2
    exact ⟨hrec.1, fun u ↦ by rw [hsub_u, hsub_u]; exact hrec.2 u⟩

/-- Mean-error numerator $\mathcal{A}_{\mathrm{d}} = \mathcal{C}^{\mathrm{ker}} +
\sqrt{2} K_u \sqrt{9 \log p}$ for 1-sample DMRF kernel averaging ($v_0 = 1 / 4$, $c_0 = 0$,
$\tau = 8$). -/
noncomputable def dmrfKernelMeanConst (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ) (p : ℕ) : ℝ :=
  kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + sqrt 2 * K_u * sqrt (9 * log p)
lemma dmrfKernelMeanConst_def (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ) (p : ℕ) :
    dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ p =
      kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + sqrt 2 * K_u * sqrt (9 * log p) := rfl

section DMRFKernel
variable {V K_set : Type*} [Fintype V] [DecidableEq V] [Fintype K_set] [Nonempty K_set]
  [MeasurableSpace (V → K_set)]
/-- Box radius $\lambda^{\mathrm{ker}}_t = \Delta_t + \frac{6 \mathcal{A}_{\mathrm{d}}}{\mu_{\min}
T^{1/4}}$ for 1-sample DMRF kernel averaging (Proposition 6). -/
noncomputable def dmrfKernelRadius (θStar : DMRFIndex V K_set → ℝ) (ρ : DMRFEdge V → ℝ)
    (μMin Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ) (T : ℕ) : ℝ :=
  backwardApproxBias θStar (dmrfTRWBackward ρ) (meanParam (dmrfMeasure θStar) dmrfStat) +
    (6 / μMin) * dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ (Fintype.card (DMRFIndex V K_set)) /
      (T : ℝ) ^ (1 / 4 : ℝ)
lemma dmrfKernelRadius_def (θStar : DMRFIndex V K_set → ℝ) (ρ : DMRFEdge V → ℝ)
    (μMin Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ) (T : ℕ) : dmrfKernelRadius θStar ρ μMin Γ₀ Γ₁ Γ₂ K_u K₁ K₂ T =
      backwardApproxBias θStar (dmrfTRWBackward ρ) (meanParam (dmrfMeasure θStar) dmrfStat) +
        (6 / μMin) * dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ (Fintype.card (DMRFIndex V K_set)) /
          (T : ℝ) ^ (1 / 4 : ℝ) := rfl
private lemma ofReal_two_mul_dmrfKernelRadius_lt {θStar : DMRFIndex V K_set → ℝ}
    {ρ : DMRFEdge V → ℝ} {μMin Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ} (hm : 0 < μMin) {T : ℕ}
    (hTp : 0 < (T : ℝ)) {m : ENNReal} (hmp : 0 < m)
    (hΔ : ENNReal.ofReal (backwardApproxBias θStar (dmrfTRWBackward ρ)
      (meanParam (dmrfMeasure θStar) dmrfStat)) ≤ m / 4)
    (hTs : (24 * dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ (Fintype.card (DMRFIndex V K_set)) /
      (μMin * m.toReal)) ^ 4 < (T : ℝ)) :
    ENNReal.ofReal (2 * dmrfKernelRadius θStar ρ μMin Γ₀ Γ₁ Γ₂ K_u K₁ K₂ T) < m := by
  rcases eq_or_ne m ⊤ with rfl | hmt; · exact ENNReal.ofReal_lt_top
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hmp.ne' hmt
  have hm_eq : ENNReal.ofReal m.toReal = m := ENNReal.ofReal_toReal hmt
  have hΔ' : backwardApproxBias θStar (dmrfTRWBackward ρ)
      (meanParam (dmrfMeasure θStar) dmrfStat) ≤ m.toReal / 4 := by
    rw [← hm_eq, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at hΔ
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hΔ
  set Ad := dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ (Fintype.card (DMRFIndex V K_set))
  have hT4 : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = T := by rw [← rpow_natCast, ← rpow_mul hTp.le]; norm_num
  have hlt : 24 * Ad / (μMin * m.toReal) < (T : ℝ) ^ (1 / 4 : ℝ) := by
    by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ (by positivity) hge 4, hT4]
  have hdev : (6 / μMin) * Ad / (T : ℝ) ^ (1 / 4 : ℝ) < m.toReal / 4 := by
    rw [div_lt_iff₀ (by positivity : 0 < (T : ℝ) ^ (1 / 4 : ℝ))]
    exact (by field_simp [hm.ne']; ring : (6 / μMin) * Ad = 24 * Ad / (4 * μMin)).trans_lt
      ((div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ (mul_pos hm hmr)).mp hlt]))
  exact hm_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hmr).mpr (by rw [dmrfKernelRadius_def]; linarith)
/-- Proposition 6 (`prop_dmrf_sample_ker`, repaired): single-sample-per-time `(ProxGL)` estimation
error and smooth/sparse-change sparsistency for time-varying DMRFs with kernel averaging on any
interior sub-horizon $t_0, \dots, t_0 + M$. -/
theorem dmrf_kernel_sample_complexity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSingletonClass (V → K_set)]
    (hp : 2 ≤ Fintype.card (DMRFIndex V K_set)) {μ μ' μ'' : ℝ → DMRFIndex V K_set → ℝ}
    {Γ₀ Γ₁ Γ₂ : ℝ} {K K' K'' : ℝ → ℝ} {K_u K₁ K₂ : ℝ}
    (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) {T t₀ M : ℕ} (hT : 1 ≤ T) (htM : t₀ + M ≤ T)
    (hh_lo : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t₀ : ℝ) / T)
    (hh_hi : ((t₀ + M : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ))
    {θStar : Fin (T + 1) → DMRFIndex V K_set → ℝ} {ρ : Fin (T + 1) → DMRFEdge V → ℝ} {μMin : ℝ}
    (hMean : ∀ s, meanParam (dmrfMeasure (θStar s)) dmrfStat = μ ((s : ℝ) / T))
    (hLB : ∀ s, HasDMRFMarginalLowerBound μMin (meanParam (dmrfMeasure (θStar s)) dmrfStat))
    (hρ : ∀ s e, 0 ≤ ρ s e ∧ ρ s e ≤ 1) {X : Fin (T + 1) → Ω → (V → K_set)} (hIndep : iIndepFun X P)
    (hLaw : ∀ s, HasLaw (X s) (dmrfMeasure (θStar s)) P)
    (hT_lip : (2 * dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ (Fintype.card (DMRFIndex V K_set)) /
      μMin) ^ 4 ≤ (T : ℝ)) :
    let h := (T : ℝ) ^ (-1 / 4 : ℝ)
    let idx : Fin (M + 1) → Fin (T + 1) := fun j ↦ ⟨t₀ + j.1, by omega⟩
    let meanC := dmrfKernelMeanConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ (Fintype.card (DMRFIndex V K_set))
    let lam : Fin (M + 1) → ℝ := fun j ↦
      dmrfKernelRadius (θStar (idx j)) (ρ (idx j)) μMin Γ₀ Γ₁ Γ₂ K_u K₁ K₂ T
    let center : Ω → Fin (M + 1) → DMRFIndex V K_set → ℝ := fun ω j ↦
      dmrfTRWBackward (ρ (idx j)) (kernelEmpiricalMean K h dmrfStat (fun s ↦ X s ω) (idx j))
    let θSub : Fin (M + 1) → DMRFIndex V K_set → ℝ := fun j ↦ θStar (idx j)
    let goodEvent : Set Ω := {ω | (∀ j ϕ, 0 < kernelEmpiricalMean K h dmrfStat (fun s ↦ X s ω)
        (idx j) ϕ) ∧ IsProxGLFeasible (center ω) lam θSub}
    1 - 2 * ((M : ℝ) + 1) * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤ P.real goodEvent ∧
    ∀ ω ∈ goodEvent,
      (∀ (γ q : ℝ) (θHat : Fin (M + 1) → DMRFIndex V K_set → ℝ),
        IsProxGLOptimal γ q (center ω) lam θHat → ∀ j, ‖θHat j - θSub j‖ ≤ 2 * lam j) ∧
      (∀ (γ q D : ℝ) (θHat : Fin (M + 1) → DMRFIndex V K_set → ℝ),
        IsProxGLOptimal γ q (center ω) lam θHat → IsSmoothlyChanging q D θSub → 1 ≤ q →
        D / (1 + D) < γ → γ ≤ 1 → (∀ j, ENNReal.ofReal (backwardApproxBias (θSub j)
          (dmrfTRWBackward (ρ (idx j))) (meanParam (dmrfMeasure (θSub j)) dmrfStat)) ≤
            minNonzeroMag (θSub j) / 4) →
        (∀ j, (24 * meanC / (μMin * (minNonzeroMag (θSub j)).toReal)) ^ 4 < (T : ℝ)) →
          ∀ j, support (θHat j) = support (θSub j)) ∧
      (∀ (γ : ℝ) (θHat : Fin (M + 1) → DMRFIndex V K_set → ℝ),
        IsProxGLOptimal γ 0 (center ω) lam θHat → 0 < γ → γ < 1 →
        (∀ j, ENNReal.ofReal (backwardApproxBias (θSub j) (dmrfTRWBackward (ρ (idx j)))
          (meanParam (dmrfMeasure (θSub j)) dmrfStat)) ≤ minSparsistencySignal θSub j / 4) →
        (∀ j, (24 * meanC / (μMin * (minSparsistencySignal θSub j).toReal)) ^ 4 < (T : ℝ)) →
          (∀ j, support (θHat j) = support (θSub j)) ∧
          ∀ u : Fin M, support (θHat u.succ - θHat u.castSucc) =
            support (θSub u.succ - θSub u.castSucc)) := by
  intro h idx meanC lam center θSub goodEvent
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT; have hm : 0 < μMin := (hLB 0).1
  have hϕ : ∀ ϕ : DMRFIndex V K_set, Measurable (fun z : V → K_set ↦ dmrfStat z ϕ) :=
    fun ϕ ↦ measurable_of_finite (dmrfStat · ϕ)
  have hSub : ∀ s ϕ, HasTwoSidedSubGammaMGF
      (fun ω ↦ dmrfStat (X s ω) ϕ - μ ((s : ℝ) / T) ϕ) (1 / 4 : ℝ≥0) 0 P := fun s ϕ ↦ by
    have hexp : ∫ ω, dmrfStat (X s ω) ϕ ∂P = μ ((s : ℝ) / T) ϕ := by
      rw [← hMean s, meanParam_apply]
      simpa [Function.comp_def] using (hLaw s).integral_comp (hϕ ϕ).aestronglyMeasurable
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
    have hsg : HasSubgaussianMGF (fun ω ↦ dmrfStat (X s ω) ϕ - μ ((s : ℝ) / T) ϕ)
        (1 / 4 : ℝ≥0) P := by
      simpa only [Function.comp_apply, hexp, hc] using hasSubgaussianMGF_of_mem_Icc (μ := P)
        (a := 0) (b := 1) ((hϕ ϕ).comp_aemeasurable (hLaw s).aemeasurable)
        (ae_of_all P fun ω ↦ dmrfStat_mem_Icc (X s ω) ϕ)
    exact hsg.hasTwoSidedSubGammaMGF
  have hAd_eq : kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + kernelDevConst ((1 / 4 : ℝ≥0) : ℝ) * K_u *
      sqrt (((8 : ℝ) + 1) * log (Fintype.card (DMRFIndex V K_set))) = meanC := by
    dsimp [meanC]; rw [kernelDevConst_def, dmrfKernelMeanConst_def]
    congr 2; · congr 1; norm_num
    · congr 1; ring
  have hstep : ∀ j : Fin (M + 1), ∃ E : Set Ω, NullMeasurableSet E P ∧
      1 - 2 * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤ P.real E ∧ E ⊆ {ω |
        (∀ ϕ, 0 < kernelEmpiricalMean K h dmrfStat (fun s ↦ X s ω) (idx j) ϕ) ∧
        ‖θSub j - center ω j‖ ≤ lam j} := fun j ↦ by
    set t := idx j
    have ht_lo : h ≤ (t : ℝ) / T := hh_lo.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.le_add_right t₀ j.1)) hTp.le)
    have ht_hi : (t : ℝ) / T ≤ 1 - h := (div_le_div_of_nonneg_right
      (by exact_mod_cast (show t₀ + j.1 ≤ t₀ + M by omega)) hTp.le).trans hh_hi
    have hLBt : HasDMRFMarginalLowerBound μMin (μ ((t : ℝ) / T)) := hMean t ▸ hLB t
    have hTl : ((kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ + kernelDevConst ((1 / 4 : ℝ≥0) : ℝ) *
        K_u * sqrt (((8 : ℝ) + 1) * log (Fintype.card (DMRFIndex V K_set)))) /
        (μMin / 2)) ^ 4 ≤ (T : ℝ) := by
      rw [hAd_eq, show meanC / (μMin / 2) = 2 * meanC / μMin by ring]; exact hT_lip
    obtain ⟨E, hEn, hEp, hEs⟩ := kernel_back_step (θStar := θSub j) hp hDer hKer hT t ht_lo ht_hi
      hϕ hIndep (by norm_num : (0 : ℝ≥0) < 1 / 4) hSub
      (dmrfTRWBackward_isLocallyLipschitz hLBt (hρ t)) (mem_univ _) (.of_forall fun _ ↦ mem_univ _)
      (by norm_num : (0 : ℝ) ≤ 8) (by simp) hTl
    refine ⟨E, hEn, hEp, fun ω hω ↦ ?_⟩; obtain ⟨_, hαb, hbk⟩ := hEs hω
    rw [hAd_eq, ← hMean t] at hbk
    exact ⟨fun ϕ ↦ (dmrf_half_le_of_norm_sub_le hLBt hαb ϕ).1.trans_le
      (dmrf_half_le_of_norm_sub_le hLBt hαb ϕ).2, hbk.trans_eq (by dsimp [lam, dmrfKernelRadius])⟩
  choose E hEn hEp hEs using hstep; refine ⟨?_, fun ω ⟨_, hA1⟩ ↦ ?_⟩
  · refine (by ring_nf :
      1 - 2 * ((M : ℝ) + 1) * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) =
        1 - ((M : ℝ) + 1) * (2 * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ))).trans_le
      ((measureReal_iInter_ge hEn hEp).trans
        (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)))
    simp only [mem_iInter] at hω
    exact ⟨fun j ↦ (hEs j (hω j)).1, isProxGLFeasible_iff.mpr fun j ↦ (hEs j (hω j)).2⟩
  · refine ⟨fun γ q θHat hOpt j ↦ estimation_error_of_proxGLOptimal hA1 hOpt j,
      fun γ q D θHat hOpt hSm hq hγ₀ hγ₁ hΔ hTs ↦
        sparsistency_smooth_of_proxGLOptimal hA1 hOpt hSm hq hγ₀ hγ₁ fun j ↦
          ofReal_lt_minNonzeroMag_iff.mp (ofReal_two_mul_dmrfKernelRadius_lt hm hTp
            (minNonzeroMag_pos _) (hΔ j) (hTs j)),
      fun γ θHat hOpt hγ₀ hγ₁ hΔ hTs ↦ ?_⟩
    obtain ⟨hs1, hs2⟩ := signal_bounds_of_lt_minSparsistencySignal fun j ↦
      ofReal_two_mul_dmrfKernelRadius_lt hm hTp (minSparsistencySignal_pos _ j) (hΔ j) (hTs j)
    exact sparsistency_sparse_of_proxGLOptimal hA1 hOpt hγ₀ hγ₁ hs1 hs2
end DMRFKernel

/-! ### Intended-domain joint non-vacuity witnesses -/
private lemma hasBoundedMeanDerivatives_const {ι : Type*} [Fintype ι] {μ₀ : ι → ℝ} {Γ₀ : ℝ}
    (hΓ₀ : 0 ≤ Γ₀) (hμ₀ : ‖μ₀‖ ≤ Γ₀) : HasBoundedMeanDerivatives (fun _ ↦ μ₀) 0 0 Γ₀ 0 0 :=
  hasBoundedMeanDerivatives_iff.mpr ⟨hΓ₀, le_rfl, le_rfl, fun _ ↦ continuousOn_const,
    fun x _ ↦ ⟨fun i ↦ ⟨hasDerivAt_const x (μ₀ i), hasDerivAt_const x 0⟩, hμ₀, by simp, by simp⟩⟩
private lemma pi_indep_and_law {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] : iIndepFun (fun s (ω : ∀ _ : ι, α) ↦ ω s) (Measure.pi μ) ∧
      ∀ s, HasLaw (fun (ω : ∀ _ : ι, α) ↦ ω s) (μ s) (Measure.pi μ) :=
  ⟨iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable,
    fun s ↦ (measurePreserving_eval μ s).hasLaw⟩
private lemma exists_even_horizon_gt (B : ℝ) : ∃ T : ℕ, B < (T : ℝ) ∧ 1 ≤ T ∧ T / 2 + 1 ≤ T ∧
    (T : ℝ) ^ (-1 / 4 : ℝ) ≤ ((T / 2 : ℕ) : ℝ) / T ∧
    ((T / 2 + 1 : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ) := by
  let k : ℕ := max 128 (Nat.ceil B + 1); let T : ℕ := 2 * k
  have hk : (128 : ℝ) ≤ k := by exact_mod_cast le_max_left 128 (Nat.ceil B + 1)
  have hTR : (T : ℝ) = 2 * k := by dsimp [T]; push_cast; ring
  have h4 : (4 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
    (by positivity) (by rw [← rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 4, ← rpow_mul (by linarith),
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, rpow_one]; linarith)
  have hh : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 4 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, rpow_neg (by linarith)]
    exact (inv_anti₀ (by norm_num) h4).trans_eq (by norm_num)
  have hkT : ((T / 2 : ℕ) : ℝ) = k := by exact_mod_cast (show T / 2 = k by omega)
  have hkT1 : ((T / 2 + 1 : ℕ) : ℝ) = k + 1 := by exact_mod_cast (show T / 2 + 1 = k + 1 by omega)
  have hBk : B < k := lt_of_lt_of_le (by push_cast; linarith [Nat.le_ceil B])
    (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨T, by linarith, by omega, by omega, (le_div_iff₀ (by linarith)).mpr (by nlinarith),
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩
private lemma exists_proxGLOptimal_of_or {T : ℕ} {ι : Type*} [Fintype ι] {γ q : ℝ}
    (hγq : γ = 1 ∨ q = 0) (center : Fin (T + 1) → ι → ℝ) {lam : Fin (T + 1) → ℝ}
    (hlam : ∀ t, 0 ≤ lam t) : ∃ θHat, IsProxGLOptimal γ q center lam θHat := by
  classical
  have hp0 (x : ℝ) : temporalPenalty 0 x = if x ≠ 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [hx, temporalPenalty_zero_left_of_ne_zero]
  have hq0 (x : ℝ) : (1 - γ) * temporalPenalty q x = (1 - γ) * if x ≠ 0 then 1 else 0 := by
    rcases hγq with rfl | rfl <;> simp [hp0]
  have hcoord (i : ι) : ∃ θ, IsCoordProxGLOptimal γ q (center · i) lam θ := by
    have hfin : (coordProxGLObjective γ q '' {θ | IsCoordProxGLFeasible (center · i) lam θ}).Finite
        := (Set.finite_range fun p : Finset (Fin (T + 1)) × Finset (Fin T) ↦
          γ * (p.1.card : ℝ) + (1 - γ) * p.2.card).subset (by
        rintro _ ⟨θ, -, rfl⟩; refine ⟨(Finset.univ.filter (θ · ≠ 0),
          Finset.univ.filter fun s : Fin T ↦ θ s.succ - θ s.castSucc ≠ 0), ?_⟩
        rw [coordProxGLObjective_def, Finset.mul_sum, Finset.mul_sum]
        simp_rw [hp0, hq0, ← Finset.mul_sum, Finset.sum_boole])
    obtain ⟨_, hm, hmin⟩ := Finset.exists_min_image hfin.toFinset id ⟨_, hfin.mem_toFinset.mpr
      ⟨(center · i), isCoordProxGLFeasible_iff.mpr fun t ↦ by simp [hlam t], rfl⟩⟩
    rcases hfin.mem_toFinset.mp hm with ⟨θ₀, hθ₀, rfl⟩
    exact ⟨θ₀, isCoordProxGLOptimal_iff.mpr ⟨hθ₀, fun θ hθ ↦ hmin _ (hfin.mem_toFinset.mpr
      ⟨θ, hθ, rfl⟩)⟩⟩
  choose θHat hθHat using hcoord
  exact ⟨fun t i ↦ θHat i t, (isProxGLOptimal_iff_forall_coord hlam).mpr hθHat⟩
private lemma exists_matrix_proxGLOptimal_of_or {T : ℕ} {n : Type*} [Fintype n] {γ q : ℝ}
    (hγq : γ = 1 ∨ q = 0) (center : Fin (T + 1) → n × n → ℝ) {lam : Fin (T + 1) → ℝ}
    (hlam : ∀ t, 0 ≤ lam t) : ∃ ΘHat : Fin (T + 1) → Matrix n n ℝ,
      IsProxGLOptimal γ q center lam (fun t ↦ uncurry (ΘHat t)) := by
  obtain ⟨θ, hθ⟩ := exists_proxGLOptimal_of_or hγq center hlam
  exact ⟨fun t ↦ Matrix.of (curry (θ t)),
    (show (fun t ↦ uncurry (Matrix.of (curry (θ t)))) = θ by ext t ⟨_, _⟩; rfl).symm ▸ hθ⟩
/-- Joint non-vacuity witness for `gmrf_sample_complexity` on a $2 \times 2$ time-varying GMRF. -/
theorem gmrf_sample_complexity_nonvacuous : ∃ (ΘStar SStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (N₀ : ℕ), let Ω := (Fin 2 × Fin N₀) → EuclideanSpace ℝ (Fin 2)
    ∃ (P : Measure Ω) (ΘHatSmooth ΘHatSparse : Ω → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let X : Fin 2 → Fin N₀ → Ω → EuclideanSpace ℝ (Fin 2) := fun t k ω ↦ ω (t, k)
      let ν : Fin 2 → ℝ := fun _ ↦ 480 * (1 : ℝ) * sqrt (log (Fintype.card (Fin 2)) / (N₀ : ℝ))
      let lam := fun _ : Fin 2 ↦ gmrfErrorConst 3 (1 / 3) 1 * sqrt (log (Fintype.card (Fin 2)) / N₀)
      let center := fun ω t ↦ uncurry (gmrfApproxBackward (ν t) (gmrfSampleCov (fun k ↦ X t k ω)))
      let goodEvent := {ω | (∀ t, IsUnit (matrixSoftThreshold (ν t) (gmrfSampleCov (fun k ↦
        X t k ω)))) ∧ IsProxGLFeasible (center ω) lam (fun t ↦ uncurry (ΘStar t))}
      P = Measure.pi (fun ts : Fin 2 × Fin N₀ ↦ multivariateGaussian 0 (SStar ts.1)) ∧
      IsProbabilityMeasure P ∧ 2 ≤ Fintype.card (Fin 2) ∧ ΘStar 1 0 1 ≠ 0 ∧ ΘStar 1 ≠ ΘStar 0 ∧
      (∀ t, HasGMRFBoundedNorm 3 (1 / 3) 1 (ΘStar t) (SStar t)) ∧ (∀ t, IsWeaklySparse 2 (1 / 2)
        (SStar t)) ∧ IsSmoothlyChanging 1 1 (fun t ↦ uncurry (ΘStar t)) ∧ IsSparselyChanging 2
        (fun t ↦ uncurry (ΘStar t)) ∧ (∀ t, iIndepFun (X t) P) ∧ (∀ t k, HasLaw (X t k)
        (multivariateGaussian 0 (SStar t)) P) ∧ gmrfSampleThreshold (1 / 3) 1 2 (1 / 2) *
        log (Fintype.card (Fin 2)) ≤ (N₀ : ℝ) ∧ (∀ t, 4 * (gmrfErrorConst 3 (1 / 3) 1 /
        (minNonzeroMag (uncurry (ΘStar t))).toReal) ^ 2 * log (Fintype.card (Fin 2)) < (N₀ : ℝ)) ∧
      (∀ t, 4 * (gmrfErrorConst 3 (1 / 3) 1 / (minSparsistencySignal (fun u ↦ uncurry (ΘStar u))
        t).toReal) ^ 2 * log (Fintype.card (Fin 2)) < (N₀ : ℝ)) ∧ (∀ ω, IsProxGLOptimal 1 1
        (center ω) lam (fun t ↦ uncurry (ΘHatSmooth ω t))) ∧ (∀ ω, IsProxGLOptimal (1 / 2) 0
        (center ω) lam (fun t ↦ uncurry (ΘHatSparse ω t))) ∧ 0 < 1 - 4 * ((1 : ℝ) + 1) *
        (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) ∧ 1 - 4 * ((1 : ℝ) + 1) *
        (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) ≤ P.real goodEvent := by
  obtain ⟨ΘStar, SStar, hOff, hNe, hB, hSp, hSm, hSc⟩ := exists_twoByTwo_timeVarying_gmrf_witness
  let ld := log (Fintype.card (Fin 2)); let E := gmrfErrorConst 3 (1 / 3) 1
  let θS u := uncurry (ΘStar u); let smThr t := 4 * (E / (minNonzeroMag (θS t)).toReal) ^ 2 * ld
  let spThr (t : Fin 2) := 4 * (E / (minSparsistencySignal θS t).toReal) ^ 2 * ld
  let B₀ := max (gmrfSampleThreshold (1 / 3) 1 2 (1 / 2) * ld) (max
    (Finset.univ.sup' Finset.univ_nonempty smThr) (Finset.univ.sup' Finset.univ_nonempty spThr))
  let N₀ : ℕ := Nat.ceil B₀ + 1; have hB₀ : B₀ < (N₀ : ℝ) := by
    change B₀ < ((Nat.ceil B₀ + 1 : ℕ) : ℝ); push_cast; linarith [Nat.le_ceil B₀]
  refine ⟨ΘStar, SStar, N₀, ?_⟩; intro Ω; obtain ⟨_, hPiLaw⟩ := pi_indep_and_law
    fun ts : Fin 2 × Fin N₀ ↦ multivariateGaussian 0 (SStar ts.1)
  have hlam (_ : Fin 2) : 0 ≤ E * sqrt (ld / (N₀ : ℝ)) := by
    dsimp [E]; rw [gmrfErrorConst_def]; positivity
  let cF (ω : Ω) (t : Fin 2) := uncurry (gmrfApproxBackward (480 * (1 : ℝ) * sqrt (ld / (N₀ : ℝ)))
    (gmrfSampleCov (fun k ↦ ω (t, k))))
  choose ΘHatSmooth hSmOpt using fun ω ↦ exists_matrix_proxGLOptimal_of_or (.inl rfl) (cF ω) hlam
  choose ΘHatSparse hSpOpt using fun ω ↦ exists_matrix_proxGLOptimal_of_or (.inr rfl) (cF ω) hlam
  have hIndep (t : Fin 2) : iIndepFun (fun k (ω : Ω) ↦ ω (t, k)) (Measure.pi
      fun ts : Fin 2 × Fin N₀ ↦ multivariateGaussian 0 (SStar ts.1)) := (iIndepFun_pi
    (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable).precomp fun _ _ h ↦ (Prod.mk.inj h).2
  have hN_thr := (le_max_left (gmrfSampleThreshold (1 / 3) 1 2 (1 / 2) * ld) _).trans hB₀.le
  have hEv := (gmrf_sample_complexity (T := 1) (N := fun _ ↦ N₀) (by decide) hB hSp
    (fun _ ↦ hN_thr) hIndep fun t k ↦ hPiLaw (t, k)).1; rw [Nat.cast_one] at hEv
  refine ⟨_, ΘHatSmooth, ΘHatSparse, rfl, inferInstance, by decide, hOff, hNe, hB, hSp, hSm, hSc,
    hIndep, fun t k ↦ hPiLaw (t, k), hN_thr, fun t ↦ lt_of_le_of_lt ((Finset.le_sup' smThr
      (Finset.mem_univ t)).trans ((le_max_left _ _).trans (le_max_right _ _))) hB₀,
    fun t ↦ lt_of_le_of_lt ((Finset.le_sup' spThr (Finset.mem_univ t)).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hB₀, hSmOpt, hSpOpt, ?_, hEv⟩
  rw [Fintype.card_fin, show (-15 : ℝ) = (-15 : ℤ) by norm_num, rpow_intCast]; norm_num
/-- Joint non-vacuity witness for `gmrf_kernel_sample_complexity` on an interior sub-horizon. -/
theorem gmrf_kernel_sample_complexity_nonvacuous :
    let meanC := gmrfKernelMeanConst 1 0 0 (35 / 32) (105 / 16) (105 / 4) 1 (Fintype.card (Fin 2))
    let errC := gmrfKernelErrorConst 1 0 0 (35 / 32) (105 / 16) (105 / 4) 3 (1 / 3) 1
      (Fintype.card (Fin 2))
    ∃ (T : ℕ) (htM : T / 2 + 1 ≤ T) (μ : ℝ → Fin 2 × Fin 2 → ℝ) (ΘStar SStar : Fin (T + 1) →
      Matrix (Fin 2) (Fin 2) ℝ), let Ω := Fin (T + 1) → EuclideanSpace ℝ (Fin 2)
      ∃ (P : Measure Ω) (ΘHatSmooth ΘHatSparse : Ω → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
        let idx : Fin 2 → Fin (T + 1) := fun j ↦ ⟨T / 2 + j.1, by omega⟩
        let X := fun (s : Fin (T + 1)) (ω : Ω) ↦ ω s; let ΘSub := fun j ↦ ΘStar (idx j)
        let h := (T : ℝ) ^ (-1 / 4 : ℝ); let ν := 2 * meanC / (T : ℝ) ^ (1 / 4 : ℝ)
        let lam : Fin 2 → ℝ := fun _ ↦ errC / (T : ℝ) ^ (1 / 4 : ℝ)
        let center := fun ω j ↦ uncurry (gmrfApproxBackward ν
          (gmrfKernelCov triweightKernel h (fun s ↦ X s ω) (idx j)))
        let goodEvent := {ω | (∀ j, IsUnit (matrixSoftThreshold ν (gmrfKernelCov triweightKernel h
          (fun s ↦ X s ω) (idx j)))) ∧ IsProxGLFeasible (center ω) lam (fun j ↦ uncurry (ΘSub j))}
        P = Measure.pi (fun s : Fin (T + 1) ↦ multivariateGaussian 0 (SStar s)) ∧
        IsProbabilityMeasure P ∧ 2 ≤ Fintype.card (Fin 2) ∧ 1 ≤ T ∧ (T : ℝ) ^ (-1 / 4 : ℝ) ≤
          ((T / 2 : ℕ) : ℝ) / T ∧ ((T / 2 + 1 : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ) ∧
        HasBoundedMeanDerivatives μ 0 0 1 0 0 ∧ IsSmoothingKernel triweightKernel triweightKernel'
          triweightKernel'' (35 / 32) (105 / 16) (105 / 4) ∧ (∀ s, ΘStar s 0 1 ≠ 0) ∧
        (∀ s, uncurry (SStar s) = μ ((s : ℝ) / T)) ∧ (∀ s, HasGMRFBoundedNorm 3 (1 / 3) 1 (ΘStar s)
          (SStar s)) ∧ (∀ s, IsWeaklySparse 2 (1 / 2) (SStar s)) ∧ IsSmoothlyChanging 2 0
          (fun j ↦ uncurry (ΘSub j)) ∧ IsSparselyChanging 0 (fun j ↦ uncurry (ΘSub j)) ∧
        iIndepFun X P ∧ (∀ s, HasLaw (X s) (multivariateGaussian 0 (SStar s)) P) ∧
        68 * log (Fintype.card (Fin 2)) ≤ (T : ℝ) ∧ (2 * meanC / ((1 / 3 : ℝ) / (20 * 2)) ^
          (1 / (1 - (1 / 2 : ℝ)))) ^ 4 ≤ (T : ℝ) ∧ (∀ j, (2 * errC / (minNonzeroMag (uncurry
          (ΘSub j))).toReal) ^ 4 < (T : ℝ)) ∧ (∀ j, (2 * errC / (minSparsistencySignal
          (fun u ↦ uncurry (ΘSub u)) j).toReal) ^ 4 < (T : ℝ)) ∧ (∀ ω, IsProxGLOptimal 1 2
          (center ω) lam (fun j ↦ uncurry (ΘHatSmooth ω j))) ∧ (∀ ω, IsProxGLOptimal (1 / 2) 0
          (center ω) lam (fun j ↦ uncurry (ΘHatSparse ω j))) ∧ 0 < 1 - 2 * ((1 : ℝ) + 1) *
          (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) ∧ 1 - 2 * ((1 : ℝ) + 1) *
          (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) ≤ P.real goodEvent := by
  intro meanC errC; obtain ⟨ΘW, SW, hOff, _, hBW, hSpW, _, _⟩ :=
    exists_twoByTwo_timeVarying_gmrf_witness
  let spThr (j : Fin 2) :=
    (2 * errC / (minSparsistencySignal (fun _ ↦ uncurry (ΘW 1)) j).toReal) ^ 4
  let B := max (max (68 * log (Fintype.card (Fin 2))) ((2 * meanC / ((1 / 3 : ℝ) / (20 * 2)) ^
    (1 / (1 - (1 / 2 : ℝ)))) ^ 4)) (max ((2 * errC / (minNonzeroMag (uncurry (ΘW 1))).toReal) ^ 4)
    (Finset.univ.sup' Finset.univ_nonempty spThr))
  obtain ⟨T, hBT, hT, htM, hh_lo, hh_hi⟩ := exists_even_horizon_gt B
  refine ⟨T, htM, fun _ ↦ uncurry (SW 1), fun _ ↦ ΘW 1, fun _ ↦ SW 1, ?_⟩; intro Ω
  obtain ⟨hIndep, hLaw⟩ := pi_indep_and_law fun _ : Fin (T + 1) ↦ multivariateGaussian 0 (SW 1)
  have hlam (_ : Fin 2) : 0 ≤ errC / (T : ℝ) ^ (1 / 4 : ℝ) := by dsimp [errC]; rw [
    gmrfKernelErrorConst_def, gmrfKernelMeanConst_def, kernelMeanBiasConst_def]; positivity
  let cF (ω : Ω) (j : Fin 2) := uncurry (gmrfApproxBackward (2 * meanC / (T : ℝ) ^ (1 / 4 : ℝ))
    (gmrfKernelCov triweightKernel ((T : ℝ) ^ (-1 / 4 : ℝ)) ω ⟨T / 2 + j.1, by omega⟩))
  choose ΘHatSmooth hSmOpt using fun ω ↦ exists_matrix_proxGLOptimal_of_or (.inl rfl) (cF ω) hlam
  choose ΘHatSparse hSpOpt using fun ω ↦ exists_matrix_proxGLOptimal_of_or (.inr rfl) (cF ω) hlam
  have hDer := hasBoundedMeanDerivatives_const zero_le_one (hBW 1).2.2.2.2.2.2.2.2
  have hT_sub := ((le_max_left _ _).trans (le_max_left _ _)).trans hBT.le
  have hT_sp := ((le_max_right _ _).trans (le_max_left _ _)).trans hBT.le
  have hEv := (gmrf_kernel_sample_complexity (M := 1) (by decide) hDer
    triweightKernel_isSmoothingKernel hT htM hh_lo hh_hi (fun _ ↦ rfl) (fun _ ↦ hBW 1)
    (fun _ ↦ hSpW 1) hIndep hLaw hT_sub hT_sp).1; rw [Nat.cast_one] at hEv
  refine ⟨_, ΘHatSmooth, ΘHatSparse, rfl, inferInstance, by decide, hT, hh_lo, hh_hi, hDer,
    triweightKernel_isSmoothingKernel, fun _ ↦ hOff, fun _ ↦ rfl, fun _ ↦ hBW 1, fun _ ↦ hSpW 1,
    isSmoothlyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp⟩, isSparselyChanging_iff.mpr ⟨le_rfl,
      fun _ ↦ by simp⟩, hIndep, hLaw, hT_sub, hT_sp, fun _ ↦ lt_of_le_of_lt ((le_max_left _
      _).trans (le_max_right _ _)) hBT, fun j ↦ lt_of_le_of_lt ((Finset.le_sup' spThr
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))) hBT, hSmOpt,
    hSpOpt, ?_, hEv⟩
  rw [Fintype.card_fin, show (-15 : ℝ) = (-15 : ℤ) by norm_num, rpow_intCast]; norm_num
/-- Joint non-vacuity witness for `dmrf_kernel_sample_complexity` on `Fin 2` and `Bool`. -/
theorem dmrf_kernel_sample_complexity_nonvacuous :
    let p := Fintype.card (DMRFIndex (Fin 2) Bool)
    let μ := fun _ : ℝ ↦ meanParam (dmrfMeasure uniformDMRFParam) dmrfStat
    let meanC := dmrfKernelMeanConst 1 0 0 (35 / 32) (105 / 16) (105 / 4) p
    ∃ (T : ℕ) (htM : T / 2 + 1 ≤ T), let Ω := Fin (T + 1) → (Fin 2 → Bool)
      ∃ (P : Measure Ω) (θHatSmooth θHatSparse : Ω → Fin 2 → DMRFIndex (Fin 2) Bool → ℝ),
        let idx : Fin 2 → Fin (T + 1) := fun j ↦ ⟨T / 2 + j.1, by omega⟩
        let X := fun (s : Fin (T + 1)) (ω : Ω) ↦ ω s; let h := (T : ℝ) ^ (-1 / 4 : ℝ)
        let θStar := fun _ : Fin (T + 1) ↦ uniformDMRFParam; let θSub := fun j ↦ θStar (idx j)
        let ρ : Fin (T + 1) → DMRFEdge (Fin 2) → ℝ := fun _ _ ↦ 1
        let lam : Fin 2 → ℝ := fun j ↦ dmrfKernelRadius (θStar (idx j)) (ρ (idx j)) (1 / 4) 1 0 0
          (35 / 32) (105 / 16) (105 / 4) T
        let center := fun ω j ↦ dmrfTRWBackward (ρ (idx j))
          (kernelEmpiricalMean triweightKernel h dmrfStat (fun s ↦ X s ω) (idx j))
        let goodEvent := {ω | (∀ j ϕ, 0 < kernelEmpiricalMean triweightKernel h dmrfStat
          (fun s ↦ X s ω) (idx j) ϕ) ∧ IsProxGLFeasible (center ω) lam θSub}
        P = Measure.pi (fun _ : Fin (T + 1) ↦ dmrfMeasure uniformDMRFParam) ∧
        IsProbabilityMeasure P ∧ 2 ≤ p ∧ 1 ≤ T ∧ (T : ℝ) ^ (-1 / 4 : ℝ) ≤ ((T / 2 : ℕ) : ℝ) / T ∧
        ((T / 2 + 1 : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ) ∧ HasBoundedMeanDerivatives μ 0 0 1
          0 0 ∧ IsSmoothingKernel triweightKernel triweightKernel' triweightKernel'' (35 / 32)
          (105 / 16) (105 / 4) ∧ (∀ s, (support (θStar s)).Nonempty) ∧ (∀ s, meanParam (dmrfMeasure
          (θStar s)) dmrfStat = μ ((s : ℝ) / T)) ∧ (∀ s, HasDMRFMarginalLowerBound (1 / 4)
          (meanParam (dmrfMeasure (θStar s)) dmrfStat)) ∧ (∀ s e, 0 ≤ ρ s e ∧ ρ s e ≤ 1) ∧
        (∀ j, backwardApproxBias (θSub j) (dmrfTRWBackward (ρ (idx j))) (meanParam (dmrfMeasure
          (θSub j)) dmrfStat) = 0) ∧ IsSmoothlyChanging 2 0 θSub ∧ IsSparselyChanging 0 θSub ∧
        iIndepFun X P ∧ (∀ s, HasLaw (X s) (dmrfMeasure (θStar s)) P) ∧ (2 * meanC / (1 / 4 : ℝ)) ^
          4 ≤ (T : ℝ) ∧ (∀ j, (24 * meanC / ((1 / 4 : ℝ) * (minNonzeroMag (θSub j)).toReal)) ^ 4 <
          (T : ℝ)) ∧ (∀ j, (24 * meanC / ((1 / 4 : ℝ) * (minSparsistencySignal θSub j).toReal)) ^ 4
          < (T : ℝ)) ∧ (∀ ω, IsProxGLOptimal 1 2 (center ω) lam (θHatSmooth ω)) ∧
        (∀ ω, IsProxGLOptimal (1 / 2) 0 (center ω) lam (θHatSparse ω)) ∧ 0 < 1 - 2 * ((1 : ℝ) + 1)
          * (p : ℝ) ^ (-8 : ℝ) ∧ 1 - 2 * ((1 : ℝ) + 1) * (p : ℝ) ^ (-8 : ℝ) ≤ P.real goodEvent := by
  intro p μ meanC; obtain ⟨_, _, _, _, _, hp, hSupp0, hLB0, hBias0, _, _, _, _, _, _, _, _, hProb0⟩
    := dmrf_sample_complexity_nonvacuous
  let spThr (j : Fin 2) := (24 * meanC / ((1 / 4 : ℝ) * (minSparsistencySignal
    (fun _ : Fin 2 ↦ uniformDMRFParam) j).toReal)) ^ 4
  let B := max ((2 * meanC / (1 / 4 : ℝ)) ^ 4) (max ((24 * meanC / ((1 / 4 : ℝ) *
    (minNonzeroMag uniformDMRFParam).toReal)) ^ 4) (Finset.univ.sup' Finset.univ_nonempty spThr))
  obtain ⟨T, hBT, hT, htM, hh_lo, hh_hi⟩ := exists_even_horizon_gt B; refine ⟨T, htM, ?_⟩; intro Ω
  obtain ⟨hIndep, hLaw⟩ := pi_indep_and_law fun _ : Fin (T + 1) ↦ dmrfMeasure uniformDMRFParam
  have hlam (_ : Fin 2) : 0 ≤ dmrfKernelRadius uniformDMRFParam (fun _ ↦ 1) (1 / 4) 1 0 0 (35 / 32)
      (105 / 16) (105 / 4) T := by
    rw [dmrfKernelRadius_def, dmrfKernelMeanConst_def, kernelMeanBiasConst_def]
    exact add_nonneg (backwardApproxBias_nonneg _ _ _) (by positivity)
  let cF (ω : Ω) (j : Fin 2) := dmrfTRWBackward (fun _ ↦ 1) (kernelEmpiricalMean triweightKernel
    ((T : ℝ) ^ (-1 / 4 : ℝ)) dmrfStat ω ⟨T / 2 + j.1, by omega⟩)
  choose θHatSmooth hSmOpt using fun ω ↦ exists_proxGLOptimal_of_or (.inl rfl) (cF ω) hlam
  choose θHatSparse hSpOpt using fun ω ↦ exists_proxGLOptimal_of_or (.inr rfl) (cF ω) hlam
  have hDer := hasBoundedMeanDerivatives_const (μ₀ := μ 0) zero_le_one ((pi_norm_le_iff_of_nonneg
    zero_le_one).mpr fun ϕ ↦ by
      rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩ <;> rw [Real.norm_eq_abs]
      · rw [show μ 0 (Sum.inl (i, k)) = 1 / 2 from uniformDMRFParam_marginals.1 i k]; norm_num
      · rw [show μ 0 (Sum.inr (e, k, l)) = 1 / 4 from uniformDMRFParam_marginals.2 e k l]; norm_num)
  have hρ (_ : Fin (T + 1)) (_ : DMRFEdge (Fin 2)) : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by norm_num
  have hT_lip : (2 * meanC / (1 / 4 : ℝ)) ^ 4 ≤ (T : ℝ) := (le_max_left _ _).trans hBT.le
  have hEv := (dmrf_kernel_sample_complexity (M := 1) hp hDer triweightKernel_isSmoothingKernel
    hT htM hh_lo hh_hi (fun _ ↦ rfl) (fun _ ↦ hLB0 0) hρ hIndep hLaw hT_lip).1
  rw [Nat.cast_one] at hEv; rw [Nat.cast_add, Nat.cast_one] at hProb0
  refine ⟨_, θHatSmooth, θHatSparse, rfl, inferInstance, hp, hT, hh_lo, hh_hi, hDer,
    triweightKernel_isSmoothingKernel, fun _ ↦ hSupp0 0, fun _ ↦ rfl, fun _ ↦ hLB0 0, hρ,
    fun _ ↦ hBias0 0, isSmoothlyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp⟩,
    isSparselyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp⟩, hIndep, hLaw, hT_lip, fun _ ↦
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBT, fun j ↦ lt_of_le_of_lt
    ((Finset.le_sup' spThr (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    hBT, hSmOpt, hSpOpt, hProb0, hEv⟩
end Papers.arxiv_2307_13750
