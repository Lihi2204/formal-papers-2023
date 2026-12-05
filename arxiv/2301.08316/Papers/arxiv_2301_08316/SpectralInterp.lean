module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.NormsAndCarriers
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Spectral Interpolation, Aliasing, and Operator Commutation

Restriction $\mathcal{R}_N$, trigonometric and Fourier interpolation $\mathcal{T}_N$,
$\mathcal{I}_N$, discrete-continuous $C$-isometry, aliasing formulas, Sobolev interpolation
bounds, and $L$/$L_N$ operator commutators.

## Main declarations

* `gridRestrict`, `stateRestrict`, `trigInterp`, `stateTrigInterp`: discrete restriction
  $\mathcal{R}_N$ and trigonometric interpolation $\mathcal{T}_N$.
* `fourierInterp`, `stateFourierInterp`, `stateKssStepCont`: Fourier-Sobolev projection
  $\mathcal{I}_N$ and lifted single-step KSS propagator $\tilde{S}_N(\Delta t)$.
* `cContNorm_stateTrigInterp`, `cContNorm_toEnergyState_sub_stateFourierInterp_le`,
  `norm_fourierInterp_waveOp_sub_trigInterp_discWaveOp_le`: $C$-isometry, $H^s$ projection error,
  and discrete/continuous operator commutator estimates.

## Source correspondence

Corresponds to Section 3.2 (`eqfreg`, `eqsolreg`, `thmconsist`, `thmconv`, lines 1008--1037) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2301_08316
open Complex Matrix Real
open TauCeti (CircleSobolev)
open TauCeti.CircleSobolev (toContinuousMap inclusion derivative weight mulFourierSeries
  weight_nonneg toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff)
local instance instFactTwoPiPosSpectral : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Restriction, Trigonometric Interpolation, and Orthogonal Projection -/
/-- Grid restriction operator $\mathcal{R}_N f = (f(x_j))_{j=0}^{N-1}$. -/
def gridRestrict (M : ℕ) (f : C(AddCircle (2 * π), ℂ)) :
    EuclideanSpace ℂ (Fin (gridSize M)) := WithLp.toLp 2 fun j ↦ f (gridPoint M j)
@[simp] lemma gridRestrict_apply (M : ℕ) (f : C(AddCircle (2 * π), ℂ)) (j : Fin (gridSize M)) :
    gridRestrict M f j = f (gridPoint M j) := by rfl
/-- State restriction operator $\mathcal{R}_N$ on `WaveState m` for $m > 1/2$. -/
def stateRestrict (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (w : WaveState m) :
    EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) := WithLp.toLp 2 <| Sum.elim
  (gridRestrict M (toContinuousMap (2 * π) (by linarith) w.1)).ofLp
  (gridRestrict M (toContinuousMap (2 * π) hm w.2)).ofLp
@[simp] lemma stateRestrict_apply_inl (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (w : WaveState m)
    (j : Fin (gridSize M)) : stateRestrict M hm w (Sum.inl j) =
      toContinuousMap (2 * π) (by linarith) w.1 (gridPoint M j) := by rfl
@[simp] lemma stateRestrict_apply_inr (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (w : WaveState m)
    (j : Fin (gridSize M)) : stateRestrict M hm w (Sum.inr j) =
      toContinuousMap (2 * π) hm w.2 (gridPoint M j) := by rfl

/-- Trigonometric interpolation operator $\mathcal{T}_N g \in H_p^m$. -/
def trigInterp (M : ℕ) (m : ℝ) (g : EuclideanSpace ℂ (Fin (gridSize M))) : CircleSobolev m ℂ :=
  ∑ i : Fin (gridSize M), ((coeffDftMatrix M *ᵥ g.ofLp) i) •
    CircleSobolev.single (s := m) (waveFreq M i) 1
lemma trigInterp_def (M : ℕ) (m : ℝ) (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    trigInterp M m g = ∑ i : Fin (gridSize M),
      ((coeffDftMatrix M *ᵥ g.ofLp) i) • CircleSobolev.single (waveFreq M i) 1 := by rfl
@[simp] lemma coeff_trigInterp_waveFreq (M : ℕ) (m : ℝ)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) (i : Fin (gridSize M)) :
    (trigInterp M m g).coeff (waveFreq M i) = (coeffDftMatrix M *ᵥ g.ofLp) i := by
  simp [trigInterp_def, CircleSobolev.coeff_single, Pi.single_apply, (waveFreq_inj M).eq_iff]
@[simp] lemma coeff_trigInterp_of_not_mem (M : ℕ) (m : ℝ)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) {ω : ℤ} (hω : ω ∉ freqWindow M) :
    (trigInterp M m g).coeff ω = 0 := by simp [trigInterp_def, CircleSobolev.coeff_single,
  show ∀ i, ω ≠ waveFreq M i from fun i h ↦ hω (h ▸ freqWindow_def M ▸ mem_Icc_waveFreq M i)]
@[simp] lemma trigInterp_add (M : ℕ) (m : ℝ) (g₁ g₂ : EuclideanSpace ℂ (Fin (gridSize M))) :
    trigInterp M m (g₁ + g₂) = trigInterp M m g₁ + trigInterp M m g₂ := by
  simp [trigInterp_def, Matrix.mulVec_add, add_smul, Finset.sum_add_distrib]
@[simp] lemma trigInterp_sub (M : ℕ) (m : ℝ) (g₁ g₂ : EuclideanSpace ℂ (Fin (gridSize M))) :
    trigInterp M m (g₁ - g₂) = trigInterp M m g₁ - trigInterp M m g₂ := by
  simp [trigInterp_def, Matrix.mulVec_sub, sub_smul, Finset.sum_sub_distrib]
@[simp] lemma trigInterp_smul (M : ℕ) (m : ℝ) (c : ℂ) (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    trigInterp M m (c • g) = c • trigInterp M m g := by
  simp [trigInterp_def, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
@[simp] lemma inclusion_trigInterp {r s : ℝ} (hrs : r ≤ s) (M : ℕ)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    inclusion hrs (trigInterp M s g) = trigInterp M r g := by
  ext ω; by_cases hω : ω ∈ freqWindow M
  · have hi : waveFreq M ((waveFreqEquiv M).symm ⟨ω, hω⟩) = ω := by simp
    rw [← hi, CircleSobolev.coeff_inclusion]; simp_rw [coeff_trigInterp_waveFreq]
  · simp [hω]
/-- Fourier interpolation operator $\mathcal{I}_N = \mathcal{T}_N \mathcal{R}_N$. -/
def fourierInterp (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (u : CircleSobolev m ℂ) :
    CircleSobolev r ℂ :=
  trigInterp M r (gridRestrict M (toContinuousMap (2 * π) hm u))
lemma fourierInterp_def (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (u : CircleSobolev m ℂ) :
    fourierInterp M hm r u =
      trigInterp M r (gridRestrict M (toContinuousMap (2 * π) hm u)) := by rfl
@[simp] lemma fourierInterp_add (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (u v : CircleSobolev m ℂ) :
    fourierInterp M hm r (u + v) = fourierInterp M hm r u + fourierInterp M hm r v := by
  simp only [fourierInterp_def, ← trigInterp_add]; congr 1; ext j; simp
@[simp] lemma fourierInterp_sub (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (u v : CircleSobolev m ℂ) :
    fourierInterp M hm r (u - v) = fourierInterp M hm r u - fourierInterp M hm r v := by
  simp only [fourierInterp_def, ← trigInterp_sub]; congr 1; ext j; simp
@[simp] lemma fourierInterp_smul (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (c : ℂ)
    (u : CircleSobolev m ℂ) : fourierInterp M hm r (c • u) = c • fourierInterp M hm r u := by
  simp only [fourierInterp_def, ← trigInterp_smul]; congr 1; ext j; simp
@[simp] lemma coeff_fourierInterp_of_not_mem (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (u : CircleSobolev m ℂ) {ω : ℤ} (hω : ω ∉ freqWindow M) :
    (fourierInterp M hm r u).coeff ω = 0 := coeff_trigInterp_of_not_mem M r _ hω
/-- Orthogonal projection $\mathcal{P}_N$ onto the Nyquist frequency window $\hat{I}_N$. -/
def trigProj (M : ℕ) (m : ℝ) (u : CircleSobolev m ℂ) : CircleSobolev m ℂ :=
  ∑ i : Fin (gridSize M),
    u.coeff (waveFreq M i) • CircleSobolev.single (s := m) (waveFreq M i) 1
lemma trigProj_def (M : ℕ) (m : ℝ) (u : CircleSobolev m ℂ) : trigProj M m u = ∑ i,
    u.coeff (waveFreq M i) • CircleSobolev.single (waveFreq M i) 1 := by rfl
@[simp] lemma coeff_trigProj_waveFreq (M : ℕ) (m : ℝ) (u : CircleSobolev m ℂ)
    (i : Fin (gridSize M)) : (trigProj M m u).coeff (waveFreq M i) = u.coeff (waveFreq M i) := by
  simp [trigProj_def, CircleSobolev.coeff_single, Pi.single_apply, (waveFreq_inj M).eq_iff]
@[simp] lemma coeff_trigProj_of_not_mem (M : ℕ) (m : ℝ) (u : CircleSobolev m ℂ) {ω : ℤ}
    (hω : ω ∉ freqWindow M) : (trigProj M m u).coeff ω = 0 := by simp [trigProj_def,
  CircleSobolev.coeff_single,
  show ∀ i, ω ≠ waveFreq M i from fun i h ↦ hω (h ▸ freqWindow_def M ▸ mem_Icc_waveFreq M i)]
/-- Pair trigonometric interpolation operator $\mathcal{T}_N$ on $2N$-vectors. -/
def stateTrigInterp (M : ℕ) (m : ℝ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) : WaveState m :=
  (trigInterp M (m + 1) (WithLp.toLp 2 (w.ofLp ∘ Sum.inl)),
    trigInterp M m (WithLp.toLp 2 (w.ofLp ∘ Sum.inr)))
@[simp] lemma stateTrigInterp_fst (M : ℕ) (m : ℝ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    (stateTrigInterp M m w).1 = trigInterp M (m + 1) (WithLp.toLp 2 (w.ofLp ∘ Sum.inl)) := by rfl
@[simp] lemma stateTrigInterp_snd (M : ℕ) (m : ℝ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    (stateTrigInterp M m w).2 = trigInterp M m (WithLp.toLp 2 (w.ofLp ∘ Sum.inr)) := by rfl
@[simp] lemma toEnergyState_stateTrigInterp (M : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    toEnergyState hm (stateTrigInterp M m w) = stateTrigInterp M 0 w := by ext ω <;> simp
/-- State Fourier interpolation operator $\mathcal{I}_N = \mathcal{T}_N \mathcal{R}_N$. -/
def stateFourierInterp (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) :
    WaveState r := stateTrigInterp M r (stateRestrict M hm w)
lemma stateFourierInterp_def (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) :
    stateFourierInterp M hm r w = stateTrigInterp M r (stateRestrict M hm w) := by rfl
@[simp] lemma stateFourierInterp_fst (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) :
    (stateFourierInterp M hm r w).1 = fourierInterp M (by linarith) (r + 1) w.1 := by rfl
@[simp] lemma stateFourierInterp_snd (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) :
    (stateFourierInterp M hm r w).2 = fourierInterp M hm r w.2 := by rfl
@[simp] lemma stateFourierInterp_add (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (w₁ w₂ : WaveState m) : stateFourierInterp M hm r (w₁ + w₂) =
      stateFourierInterp M hm r w₁ + stateFourierInterp M hm r w₂ := by ext ω <;> simp
@[simp] lemma stateFourierInterp_sub (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (w₁ w₂ : WaveState m) : stateFourierInterp M hm r (w₁ - w₂) =
      stateFourierInterp M hm r w₁ - stateFourierInterp M hm r w₂ := by ext ω <;> simp
@[simp] lemma stateFourierInterp_smul (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (c : ℂ)
    (w : WaveState m) : stateFourierInterp M hm r (c • w) = c • stateFourierInterp M hm r w := by
  ext ω <;> simp
/-- Continuous approximate KSS step $\tilde{S}_N(\Delta t) = \mathcal{T}_N S_N(\Delta t)
\mathcal{R}_N$. -/
def stateKssStepCont (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ)
    {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) : WaveState r := stateTrigInterp M r
  (WithLp.toLp 2 ((kssBlockMatrix p q pbar qbar M dt) *ᵥ (stateRestrict M hm w).ofLp))
lemma stateKssStepCont_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ)
    {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) :
    stateKssStepCont p q pbar qbar M dt hm r w = stateTrigInterp M r (WithLp.toLp 2
      ((kssBlockMatrix p q pbar qbar M dt) *ᵥ (stateRestrict M hm w).ofLp)) := by rfl

/-! ### 2. Exact Identities and Discrete-Continuous $C$-Isometry -/
private lemma invCoeffDftMatrix_apply_eq_fourier (M : ℕ) [NeZero M] (j i : Fin (gridSize M)) :
    invCoeffDftMatrix M j i = fourier (T := 2 * π) (waveFreq M i) (gridPoint M j) := by
  rw [invCoeffDftMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    dftModeMatrix_apply_eq_fourier, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← mul_assoc, mul_inv_cancel₀, one_mul, fourier_neg, starRingEnd_self_apply]
  exact_mod_cast (Real.sqrt_pos.mpr <| Nat.cast_pos.mpr (neZero_gridSize M).pos).ne'
/-- $\mathcal{R}_N \mathcal{T}_N = \mathrm{id}$ on grid vectors. -/
lemma gridRestrict_trigInterp (M : ℕ) [NeZero M] {r : ℝ} (hr : 1 / 2 < r)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    gridRestrict M (toContinuousMap (2 * π) hr (trigInterp M r g)) = g := by
  ext j; simp only [gridRestrict_apply, trigInterp_def, map_sum, ContinuousMap.sum_apply,
    map_smul, ContinuousMap.smul_apply, CircleSobolev.toContinuousMap_single, smul_eq_mul,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, mul_one,
    ← invCoeffDftMatrix_apply_eq_fourier, mul_comm _ (invCoeffDftMatrix M j _)]
  change (invCoeffDftMatrix M *ᵥ (coeffDftMatrix M *ᵥ g.ofLp)) j = _
  rw [Matrix.mulVec_mulVec, invCoeffDftMatrix_mul_coeffDftMatrix, Matrix.one_mulVec]
@[simp] lemma fourierInterp_trigInterp (M : ℕ) [NeZero M] {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    fourierInterp M hm r (trigInterp M m g) = trigInterp M r g := by
  rw [fourierInterp_def, gridRestrict_trigInterp]
/-- $\mathcal{R}_N \mathcal{T}_N = \mathrm{id}$ on $2N$ state vectors. -/
lemma stateRestrict_stateTrigInterp (M : ℕ) [NeZero M] {r : ℝ} (hr : 1 / 2 < r)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    stateRestrict M hr (stateTrigInterp M r w) = w := by
  ext x; rcases x with j | j <;>
    exact congr_fun (congrArg WithLp.ofLp (gridRestrict_trigInterp M (by linarith) _)) j
lemma stateTrigInterp_stateRestrict_stateTrigInterp (M : ℕ) [NeZero M] {r : ℝ} (hr : 1 / 2 < r)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    stateFourierInterp M hr r (stateTrigInterp M r w) = stateTrigInterp M r w := by
  rw [stateFourierInterp_def, stateRestrict_stateTrigInterp]
lemma stateKssStepCont_stateFourierInterp (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ)
    (M : ℕ) [NeZero M] (dt : ℝ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (w : WaveState m) :
    stateKssStepCont p q pbar qbar M dt hm r (stateFourierInterp M hm m w) =
      stateKssStepCont p q pbar qbar M dt hm r w := by
  simp only [stateKssStepCont_def, stateFourierInterp_def, stateRestrict_stateTrigInterp]
/-- Squared $C$-isometry: $\|\mathcal{T}_N w\|_C^2 = \Delta x \|w\|_{C_N}^2$. -/
lemma cContNormSq_stateTrigInterp {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar)
    (M : ℕ) [NeZero M] (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cContNormSq pbar qbar (stateTrigInterp M 0 w) = gridStep M * cDiscNormSq pbar qbar M w := by
  have hkss (i) : 0 ≤ kssNode pbar qbar (waveFreq M i) := by rw [kssNode_def]; positivity
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨blockDftModeMatrix M, blockDftModeMatrix_mem_unitaryGroup M⟩
  set D := diagonal fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)
  have hU : (U ((blockConstWaveOpSqrt pbar qbar M).toEuclideanLin w)).ofLp = Sum.elim
      (D *ᵥ (dftModeMatrix M *ᵥ (w.ofLp ∘ Sum.inl)))
      (dftModeMatrix M *ᵥ (w.ofLp ∘ Sum.inr)) := by simp [U, blockDftModeMatrix_def,
    blockConstWaveOpSqrt_def, D, constWaveOpSqrt_def, Matrix.fromBlocks_mulVec,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [cContNormSq_eq_tsum, stateTrigInterp_fst, stateTrigInterp_snd,
    tsum_eq_sum (s := freqWindow M) (fun k hk ↦ by simp [hk]), ← Finset.sum_coe_sort,
    cDiscNormSq_def, ← U.norm_map, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, gridStep_def, div_eq_mul_inv, mul_assoc (2 * π)]
  congr 1; rw [Finset.mul_sum]; refine (Fintype.sum_equiv (waveFreqEquiv M) _ _ fun i ↦ ?_).symm
  change (gridSize M : ℝ)⁻¹ * (‖(U _).ofLp (Sum.inl i)‖ ^ 2 + ‖(U _).ofLp (Sum.inr i)‖ ^ 2) = _
  rw [congr_fun hU (Sum.inl i), congr_fun hU (Sum.inr i), Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec_diagonal, waveFreqEquiv_apply]
  simp_rw [coeff_trigInterp_waveFreq, coeffDftMatrix_def, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hkss _)]; ring
/-- Exact $C$-isometry: $\|\mathcal{T}_N w\|_C = \sqrt{\Delta x}\|w\|_{C_N}$. -/
lemma cContNorm_stateTrigInterp {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar)
    (M : ℕ) [NeZero M] (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cContNorm pbar qbar (stateTrigInterp M 0 w) =
      Real.sqrt (gridStep M) * cDiscNorm pbar qbar M w := by
  rw [cContNorm_def, cContNormSq_stateTrigInterp hp hq M w, ← cDiscNorm_sq,
    Real.sqrt_mul (gridStep_pos M).le, Real.sqrt_sq (cDiscNorm_nonneg _ _ _ _)]
/-- Discrete $C_N$-operator stability lifted to $\tilde{S}_N(\Delta t)$ in the $C$-norm. -/
lemma cContNorm_stateKssStepCont_le (p q : AddCircle (2 * π) → ℝ) {pbar qbar : ℝ}
    (hp : 0 ≤ pbar) (hq : 0 < qbar) (M : ℕ) [NeZero M] (dt : ℝ) {m : ℝ} (hm : 1 / 2 < m)
    (e : WaveState m) (z : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)))
    (he : e = stateTrigInterp M m z) :
    cContNorm pbar qbar (stateKssStepCont p q pbar qbar M dt hm 0 e) ≤
      cDiscOpNorm p q pbar qbar M dt * cContNorm pbar qbar (toEnergyState (by linarith) e) := by
  subst he; simp_rw [stateKssStepCont_def, stateRestrict_stateTrigInterp,
    toEnergyState_stateTrigInterp M (by linarith), cContNorm_stateTrigInterp hp hq.le M]
  exact (mul_le_mul_of_nonneg_left (cDiscNorm_kssBlockMatrix_mulVec_le p q hp hq M dt z)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-! ### 3. Aliasing Formula and Sobolev Interpolation Error Estimates -/
private lemma gridStep_div_pi (M : ℕ) : gridStep M / π = (M : ℝ)⁻¹ := by
  rw [gridStep_def, gridSize_eq]; push_cast
  by_cases h : (M : ℝ) = 0 <;> [simp [h]; field_simp [Real.pi_ne_zero]]
private lemma sum_fourier_gridPoint_eq (M : ℕ) [NeZero M] (k : ℤ) :
    ∑ j : Fin (gridSize M), fourier (T := 2 * π) k (gridPoint M j) =
      if (gridSize M : ℤ) ∣ k then (gridSize M : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * (k : ℂ) / (gridSize M : ℂ))
  have hN0 : (gridSize M : ℂ) ≠ 0 := by exact_mod_cast (neZero_gridSize M).ne
  simp_rw [fun j : Fin (gridSize M) ↦ show fourier (T := 2 * π) k (gridPoint M j) = ζ ^ (j : ℕ)
    by rw [fourier_gridPoint, ← Complex.exp_nat_mul]; congr 1; ring, Fin.sum_univ_eq_sum_range]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      simp only [ζ, Int.cast_mul, Int.cast_natCast]
      rw [show 2 * (π : ℂ) * Complex.I * ((gridSize M : ℂ) * q) / gridSize M =
        q * (2 * π * Complex.I) by field_simp [hN0], Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ : ζ ≠ 1 := fun h1 ↦ hdiv <| by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      refine ⟨q, Int.cast_injective (α := ℂ) <| mul_left_cancel₀
        (by simp [Real.pi_ne_zero] : 2 * (π : ℂ) * Complex.I ≠ 0) ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast]; linear_combination (div_eq_iff hN0).mp hq
    rw [geom_sum_eq hζ, show ζ ^ gridSize M = 1 by dsimp [ζ]; rw [← Complex.exp_nat_mul,
      mul_div_cancel₀ _ hN0, mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I],
      sub_self, zero_div]

/-- Aliasing formula for the Fourier interpolant:
$\widehat{(\mathcal{I}_N u)}(\omega_i) = \sum_{q \in \mathbb{Z}} \hat{u}(\omega_i + q N)$. -/
lemma coeff_fourierInterp_waveFreq (M : ℕ) [NeZero M] {m : ℝ} (hm : 1 / 2 < m) (r : ℝ)
    (u : CircleSobolev m ℂ) (i : Fin (gridSize M)) :
    (fourierInterp M hm r u).coeff (waveFreq M i) =
      ∑' q : ℤ, u.coeff (waveFreq M i + q * (gridSize M : ℤ)) := by
  rw [fourierInterp_def, coeff_trigInterp_waveFreq]
  have hN0 : (gridSize M : ℂ) ≠ 0 := by exact_mod_cast (neZero_gridSize M).ne
  have hsum_j (j : Fin (gridSize M)) : HasSum
      (fun n : ℤ ↦ coeffDftMatrix M i j * (fourier n (gridPoint M j) * u.coeff n))
      (coeffDftMatrix M i j * (toContinuousMap (2 * π) hm u) (gridPoint M j)) := by
    have hs : Summable fun n : ℤ ↦ fourier (T := 2 * π) n (gridPoint M j) * u.coeff n :=
      Summable.of_norm <| by simpa [fourier_apply] using CircleSobolev.summable_norm_coeff hm u
    simpa only [CircleSobolev.toContinuousMap_apply, smul_eq_mul] using hs.hasSum.mul_left _
  have hcoeff_eq (n : ℤ) : (∑ j, coeffDftMatrix M i j * fourier (T := 2 * π) n (gridPoint M j))
      = if (gridSize M : ℤ) ∣ (n - waveFreq M i) then (1 : ℂ) else 0 := by
    simp_rw [coeffDftMatrix_def, Matrix.smul_apply, smul_eq_mul, dftModeMatrix_apply_eq_fourier,
      show ∀ a b c d : ℂ, a * (b * c) * d = (a * b) * (c * d) from fun _ _ _ _ ↦ by ring,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast, ← fourier_add, neg_add_eq_sub, ← Finset.mul_sum,
      sum_fourier_gridPoint_eq]; split_ifs <;> [exact inv_mul_cancel₀ hN0; exact mul_zero _]
  have hφ : Function.Injective fun q : ℤ ↦ waveFreq M i + q * (gridSize M : ℤ) := fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr (neZero_gridSize M).ne) (add_left_cancel h)
  change ∑ j, coeffDftMatrix M i j * (toContinuousMap (2 * π) hm u) _ = _
  rw [(hasSum_sum (s := Finset.univ) fun j _ ↦ hsum_j j).tsum_eq.symm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hcoeff_eq, ite_mul, one_mul, zero_mul]
  refine (hφ.tsum_eq (f := fun n ↦ if (gridSize M : ℤ) ∣ (n - waveFreq M i) then u.coeff n
    else 0) fun n hn ↦ ?_).symm.trans (tsum_congr fun q ↦ by simp [dvd_mul_left])
  by_contra hne; exact hn (ite_eq_right_iff.mpr fun ⟨q, hq⟩ ↦ absurd ⟨q, by linarith⟩ hne)
lemma coset_tail_summable {m : ℝ} (hm : 1 / 2 < m) (u : CircleSobolev m ℂ)
    (M : ℕ) [NeZero M] (i : Fin (gridSize M)) :
    Summable fun q : {q : ℤ // q ≠ 0} ↦ u.coeff (waveFreq M i + q.1 * (gridSize M : ℤ)) :=
  ((CircleSobolev.summable_norm_coeff hm u).comp_injective fun _ _ hab ↦ Subtype.ext <|
    mul_right_cancel₀ (by exact_mod_cast (neZero_gridSize M).ne) (add_left_cancel hab)).of_norm
lemma weight_le_weight_coset {s m : ℝ} (hs : 0 ≤ s) (hsm : s ≤ m) (M : ℕ) [NeZero M]
    (i : Fin (gridSize M)) {q : ℤ} (hq : q ≠ 0) :
    weight s (waveFreq M i) ≤ 2 ^ s * (gridStep M / π) ^ (m - s) *
      |(q : ℝ)| ^ (-m) * weight m (waveFreq M i + q * (gridSize M : ℤ)) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (NeZero.pos M)
  have hMpos : (0 : ℝ) < M := by linarith
  have hk : |(waveFreq M i : ℝ)| ≤ M := by exact_mod_cast abs_waveFreq_le M i
  have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hden' : |(q : ℝ)| * M ≤ |((waveFreq M i + q * (gridSize M : ℤ) : ℤ) : ℝ)| := by
    have htri := abs_sub_abs_le_abs_sub ((q : ℝ) * (2 * M)) (-(waveFreq M i : ℝ))
    rw [sub_neg_eq_add, add_comm, abs_mul, abs_neg, abs_of_nonneg
      (by positivity : (0 : ℝ) ≤ 2 * M)] at htri; push_cast [gridSize_eq]; nlinarith
  have := gridStep_pos M
  calc weight s (waveFreq M i) ≤ (2 * (M : ℝ)) ^ s :=
        CircleSobolev.weight_def s _ ▸ Real.rpow_le_rpow (by positivity) (by linarith) hs
    _ = 2 ^ s * (gridStep M / π) ^ (m - s) * |(q : ℝ)| ^ (-m) * (|(q : ℝ)| * M) ^ m := by
      rw [Real.mul_rpow (by positivity) hMpos.le, Real.mul_rpow (by positivity) hMpos.le,
        gridStep_div_pi, Real.inv_rpow hMpos.le, ← Real.rpow_neg hMpos.le,
        Real.rpow_neg (abs_nonneg _), mul_assoc (2 ^ s * (M : ℝ) ^ (-(m - s))),
        inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (by linarith) _).ne',
        mul_assoc (2 ^ s), ← Real.rpow_add hMpos, show -(m - s) + m = s by ring]
    _ ≤ _ := CircleSobolev.weight_def m _ ▸ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by positivity)
lemma weight_sub_fourierInterp_tail {s m : ℝ} (hsm : s ≤ m) (hm : 1 / 2 < m)
    (u : CircleSobolev m ℂ) (M : ℕ) [NeZero M] :
    ∑' ω : {ω : ℤ // ω ∉ freqWindow M}, weight (2 * s) ω.1 *
        ‖(inclusion hsm u - fourierInterp M hm s u).coeff ω.1‖ ^ 2 ≤
      (gridStep M / π) ^ (2 * (m - s)) * ‖u‖ ^ 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum_u := (CircleSobolev.hasSum_norm_sq u).summable
  have hterm (ω : {ω : ℤ // ω ∉ freqWindow M}) : weight (2 * s) ω.1 *
      ‖(inclusion hsm u - fourierInterp M hm s u).coeff ω.1‖ ^ 2 ≤
      (gridStep M / π) ^ (2 * (m - s)) * (weight (2 * m) ω.1 * ‖u.coeff ω.1‖ ^ 2) := by
    have hωM : (M : ℝ) ≤ |(ω.1 : ℝ)| := by
      have := mem_freqWindow.not.mp ω.2; exact_mod_cast le_abs.mpr (by omega)
    rw [CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_inclusion,
      coeff_fourierInterp_of_not_mem M hm s u ω.2, sub_zero,
      show weight (2 * s) ω.1 = weight (2 * (s - m)) ω.1 * weight (2 * m) ω.1 by
        rw [← CircleSobolev.weight_add]; ring_nf, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
    rw [CircleSobolev.weight_def, gridStep_div_pi, Real.inv_rpow hMpos.le,
      ← Real.rpow_neg hMpos.le, show 2 * (s - m) = -(2 * (m - s)) by ring]
    exact Real.rpow_le_rpow_of_nonpos hMpos (by linarith) (by linarith)
  exact ((Summable.tsum_le_tsum hterm ((CircleSobolev.hasSum_norm_sq _).summable.comp_injective
    Subtype.val_injective) ((hsum_u.comp_injective Subtype.val_injective).mul_left _)).trans_eq
    tsum_mul_left).trans (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj hsum_u (fun _ ↦
      mul_nonneg (weight_nonneg _ _) (sq_nonneg _)) Subtype.val_injective).trans_eq
    (CircleSobolev.norm_sq_eq_tsum u).symm) (by have := gridStep_pos M; positivity))
private lemma summable_abs_sub_rpow_coset (m : ℝ) (hm : 1 / 2 < m) :
    Summable fun q : {q : ℤ // q ≠ 0} ↦ |(q.1 : ℝ)| ^ (-2 * m) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
    (((CircleSobolev.summable_weight (r := -(2 * m)) (by linarith)).comp_injective
      Subtype.val_injective).mul_left (2 ^ (2 * m)))
  have hq1 : (1 : ℝ) ≤ |(q.1 : ℝ)| := by exact_mod_cast Int.one_le_abs q.2
  dsimp; rw [CircleSobolev.weight_def, neg_mul, ← div_le_iff₀' (by positivity), div_eq_inv_mul,
    ← Real.rpow_neg (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
private lemma coset_inj (M : ℕ) :
    Function.Injective (fun p : Fin (gridSize M) × {q : ℤ // q ≠ 0} ↦
      waveFreq M p.1 + p.2.1 * (gridSize M : ℤ)) := fun ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ heq ↦ by
  have hdiff : waveFreq M i₁ - waveFreq M i₂ = (q₂.1 - q₁.1) * (gridSize M : ℤ) := by
    linear_combination heq
  rw [gridSize_eq] at hdiff; push_cast at hdiff
  have h1 := mem_Icc_waveFreq M i₁; have h2 := mem_Icc_waveFreq M i₂
  have hqeq : q₁.1 = q₂.1 := by by_contra hne; rw [Finset.mem_Icc] at h1 h2; rcases
    (by omega : q₂.1 - q₁.1 ≤ -1 ∨ 1 ≤ q₂.1 - q₁.1) <;> nlinarith
  rw [hqeq, sub_self, zero_mul, sub_eq_zero] at hdiff
  exact Prod.ext (waveFreq_inj M hdiff) (Subtype.ext hqeq)
private lemma coeff_fourierInterp_sub_trigProj_eq {s m : ℝ} (hsm : s ≤ m) (hm : 1 / 2 < m)
    (u : CircleSobolev m ℂ) (M : ℕ) [NeZero M] (i : Fin (gridSize M)) :
    (fourierInterp M hm s u - inclusion hsm (trigProj M m u)).coeff (waveFreq M i) =
      ∑' q : {q : ℤ // q ≠ 0}, u.coeff (waveFreq M i + q.1 * (gridSize M : ℤ)) := by
  rw [CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_inclusion,
    coeff_trigProj_waveFreq, coeff_fourierInterp_waveFreq]
  have h0 : Summable fun q : ℤ ↦ u.coeff (waveFreq M i + q * (gridSize M : ℤ)) :=
    ((CircleSobolev.summable_norm_coeff hm u).comp_injective fun _ _ h ↦ mul_right_cancel₀
      (Int.natCast_ne_zero.mpr (neZero_gridSize M).ne) (add_left_cancel h)).of_norm
  have hsplit := h0.sum_add_tsum_compl (s := ({0} : Finset ℤ))
  rw [Finset.sum_singleton, zero_mul, add_zero] at hsplit; rw [sub_eq_of_eq_add' hsplit.symm]
  exact (Equiv.subtypeEquivRight (by simp) : {q : ℤ // q ∉ (({0} : Finset ℤ) : Set ℤ)} ≃
    {q : ℤ // q ≠ 0}).tsum_eq fun q ↦ u.coeff (waveFreq M i + q.1 * (gridSize M : ℤ))
private lemma coset_tail_cs_sq {s m : ℝ} (hs : 0 ≤ s) (hsm : s ≤ m) (hm : 1 / 2 < m)
    (u : CircleSobolev m ℂ) (M : ℕ) [NeZero M] (i : Fin (gridSize M)) :
    weight (2 * s) (waveFreq M i) *
        ‖∑' q : {q : ℤ // q ≠ 0}, u.coeff (waveFreq M i + q.1 * (gridSize M : ℤ))‖ ^ 2 ≤
      2 ^ (2 * s) * (gridStep M / π) ^ (2 * (m - s)) *
        (∑' q : {q : ℤ // q ≠ 0}, |(q.1 : ℝ)| ^ (-2 * m)) * ∑' q : {q : ℤ // q ≠ 0},
          (weight m (waveFreq M i + q.1 * (gridSize M : ℤ)) *
            ‖u.coeff (waveFreq M i + q.1 * (gridSize M : ℤ))‖) ^ 2 := by
  let φ : {q : ℤ // q ≠ 0} → ℤ := fun q ↦ waveFreq M i + q.1 * (gridSize M : ℤ)
  let a : {q : ℤ // q ≠ 0} → ℝ := fun q ↦ |(q.1 : ℝ)| ^ (-m)
  let b : {q : ℤ // q ≠ 0} → ℝ := fun q ↦ weight m (φ q) * ‖u.coeff (φ q)‖
  set Q := ∑' q : {q : ℤ // q ≠ 0}, |(q.1 : ℝ)| ^ (-2 * m)
  change weight (2 * s) (waveFreq M i) * ‖∑' q, u.coeff (φ q)‖ ^ 2 ≤
    2 ^ (2 * s) * (gridStep M / π) ^ (2 * (m - s)) * Q * ∑' q, b q ^ 2
  have hsq_a (q : {q : ℤ // q ≠ 0}) : a q ^ 2 = |(q.1 : ℝ)| ^ (-2 * m) := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
  have ha2 := (summable_abs_sub_rpow_coset m hm).congr fun q ↦ (hsq_a q).symm
  have hb2 : Summable fun q ↦ b q ^ 2 := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff u)
    |>.summable.comp_injective ((coset_inj M).comp (Prod.mk_right_injective i))
  have hab_nn (q) : 0 ≤ a q * b q := by have := weight_nonneg m (φ q); dsimp [a, b]; positivity
  have hsum_le (S : Finset {q : ℤ // q ≠ 0}) :
      ∑ q ∈ S, a q * b q ≤ Real.sqrt (Q * ∑' q, b q ^ 2) :=
    Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq S a b).trans <| mul_le_mul
      ((ha2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (tsum_congr hsq_a))
      (hb2.sum_le_tsum S fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ by positivity)
  have htail := coset_tail_summable hm u M i
  have hgp : 0 ≤ gridStep M / π := div_nonneg (gridStep_pos M).le Real.pi_pos.le
  have hnorm_le : weight s (waveFreq M i) * ‖∑' q, u.coeff (φ q)‖ ≤
      2 ^ s * (gridStep M / π) ^ (m - s) * Real.sqrt (Q * ∑' q, b q ^ 2) :=
    ((mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail.norm) (weight_nonneg _ _)).trans_eq
      tsum_mul_left.symm).trans <|
    (Summable.tsum_le_tsum (fun q ↦ (mul_le_mul_of_nonneg_right
      (weight_le_weight_coset hs hsm M i q.2) (norm_nonneg _)).trans_eq (by ring))
      (htail.norm.mul_left _) ((summable_of_sum_le hab_nn hsum_le).mul_left _)).trans <|
    tsum_mul_left.le.trans <| mul_le_mul_of_nonneg_left
      (Real.tsum_le_of_sum_le hab_nn hsum_le) (by positivity)
  nth_rw 1 [two_mul s]; rw [CircleSobolev.weight_add, ← sq, ← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (weight_nonneg s _) (norm_nonneg _))
    hnorm_le 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (2 ^ s),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((gridStep M / π) ^ (m - s)),
    ← Real.rpow_mul hgp, Nat.cast_ofNat, mul_comm s 2, mul_comm (m - s) 2, ← mul_assoc]
lemma weight_fourierInterp_sub_trigProj {s m : ℝ} (hs : 0 ≤ s) (hsm : s ≤ m) (hm : 1 / 2 < m)
    (u : CircleSobolev m ℂ) (M : ℕ) [NeZero M] :
    ∑ i : Fin (gridSize M), weight (2 * s) (waveFreq M i) *
        ‖(fourierInterp M hm s u - inclusion hsm (trigProj M m u)).coeff (waveFreq M i)‖ ^ 2 ≤
      (2 ^ (2 * s) * ∑' q : {q : ℤ // q ≠ 0}, |(q.1 : ℝ)| ^ (-2 * m)) *
        (gridStep M / π) ^ (2 * (m - s)) * ‖u‖ ^ 2 := by
  let φ (p : Fin (gridSize M) × {q : ℤ // q ≠ 0}) := waveFreq M p.1 + p.2.1 * (gridSize M : ℤ)
  have hu := CircleSobolev.hasSum_sq_weight_mul_norm_coeff u
  have hsum_all : Summable fun p ↦ (weight m (φ p) * ‖u.coeff (φ p)‖) ^ 2 :=
    hu.summable.comp_injective (coset_inj M)
  have hdouble : ∑ i : Fin (gridSize M), ∑' q : {q : ℤ // q ≠ 0},
      (weight m (φ (i, q)) * ‖u.coeff (φ (i, q))‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← (hasSum_fintype _).tsum_eq, ← hsum_all.tsum_prod' fun i ↦
      hsum_all.comp_injective (Prod.mk_right_injective i), ← hu.tsum_eq]
    exact tsum_comp_le_tsum_of_inj hu.summable (fun _ ↦ sq_nonneg _) (coset_inj M)
  simp_rw [coeff_fourierInterp_sub_trigProj_eq hsm hm u M]
  refine (Finset.sum_le_sum fun i _ ↦ coset_tail_cs_sq hs hsm hm u M i).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hdouble (mul_nonneg (by have := gridStep_pos M; positivity)
    (tsum_nonneg fun _ ↦ by positivity))).trans_eq (by ring)
/-- Sobolev interpolation error estimate (`s ≤ m`, `m > 1/2`):
$\|u - \mathcal{I}_N u\|_{H^s} \le C \Delta x^{m-s} \|u\|_{H^m}$. -/
lemma norm_inclusion_sub_fourierInterp_le {s m : ℝ} (hs : 0 ≤ s) (hsm : s ≤ m) (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (u : CircleSobolev m ℂ),
      ‖inclusion hsm u - fourierInterp M hm s u‖ ≤ C * (gridStep M) ^ (m - s) * ‖u‖ := by
  set Q := ∑' q : {q : ℤ // q ≠ 0}, |(q.1 : ℝ)| ^ (-2 * m)
  refine ⟨Real.sqrt (1 + 2 ^ (2 * s) * Q) * π ^ (-(m - s)), by positivity, fun M _ u ↦ ?_⟩
  set e := inclusion hsm u - fourierInterp M hm s u
  set f : ℤ → ℝ := fun ω ↦ weight (2 * s) ω * ‖e.coeff ω‖ ^ 2
  have hsplit := (CircleSobolev.hasSum_norm_sq e).summable.sum_add_tsum_compl (s := freqWindow M)
  have hwin_eq : ∑ ω ∈ freqWindow M, f ω = ∑ i : Fin (gridSize M), weight (2 * s) (waveFreq M i)
      * ‖(fourierInterp M hm s u - inclusion hsm (trigProj M m u)).coeff (waveFreq M i)‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (freqWindow M)]
    refine Fintype.sum_equiv (waveFreqEquiv M).symm _ _ fun k ↦ ?_
    rw [← waveFreq_waveFreqEquiv_symm M k]; dsimp [f]; congr 2; rw [← norm_neg]; congr 1
    simp [e, -waveFreq_waveFreqEquiv_symm]
  have hcompl : ∑' ω : ↥(freqWindow M : Set ℤ)ᶜ, f ω.1 =
      ∑' ω : {ω : ℤ // ω ∉ freqWindow M}, f ω.1 := (Equiv.subtypeEquivRight fun _ ↦ by simp :
    ↥(freqWindow M : Set ℤ)ᶜ ≃ {ω : ℤ // ω ∉ freqWindow M}).tsum_eq fun ω ↦ f ω.1
  have hsq : ‖e‖ ^ 2 ≤ (1 + 2 ^ (2 * s) * Q) * (gridStep M / π) ^ (2 * (m - s)) * ‖u‖ ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, ← hsplit, hwin_eq, hcompl]
    exact (add_le_add (weight_fourierInterp_sub_trigProj hs hsm hm u M)
      (weight_sub_fourierInterp_tail hsm hm u M)).trans_eq (by ring)
  have hgp : 0 ≤ gridStep M / π := div_nonneg (gridStep_pos M).le Real.pi_pos.le
  have hpow : Real.sqrt ((gridStep M / π) ^ (2 * (m - s))) =
      π ^ (-(m - s)) * (gridStep M) ^ (m - s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hgp, show 2 * (m - s) * (1 / 2 : ℝ) = m - s by ring,
      div_eq_mul_inv, Real.mul_rpow (gridStep_pos M).le (inv_nonneg.mpr Real.pi_pos.le),
      Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le, mul_comm]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), hpow] at hsqrt
  exact hsqrt.trans_eq (by ring)
/-- Uniform $H^s$-boundedness of the Fourier interpolant $\mathcal{I}_N$ for $s > 1/2$. -/
lemma norm_fourierInterp_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (u : CircleSobolev s ℂ),
      ‖fourierInterp M hs s u‖ ≤ C * ‖u‖ := by
  obtain ⟨C₀, _, hle⟩ := norm_inclusion_sub_fourierInterp_le (by linarith) le_rfl hs
  refine ⟨1 + C₀, by linarith, fun M _ u ↦ ?_⟩
  have h1 := hle M u; rw [CircleSobolev.inclusion_refl, sub_self, Real.rpow_zero, mul_one] at h1
  have h2 := norm_sub_le u (u - fourierInterp M hs s u)
  rw [sub_sub_cancel] at h2; linarith
private lemma norm_derivative_two_pi_le {s t : ℝ} (hst : s + 1 ≤ t) (u : CircleSobolev t ℂ) :
    ‖derivative (2 * π) hst u‖ ≤ ‖u‖ := by
  simpa [Real.two_pi_pos.ne'] using CircleSobolev.norm_derivative_le (2 * π) hst u
/-- State interpolation error in the $C$-norm:
$\|w - \mathcal{I}_N w\|_C \le C \Delta x^m (\|w_1\|_{H^{m+1}} + \|w_2\|_{H^m})$. -/
lemma cContNorm_toEnergyState_sub_stateFourierInterp_le {pbar qbar m : ℝ} (hp : 0 ≤ pbar)
    (hq : 0 ≤ qbar) (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (w : WaveState m),
      cContNorm pbar qbar (toEnergyState (by linarith) w - stateFourierInterp M hm 0 w) ≤
        C * (gridStep M) ^ m * (‖w.1‖ + ‖w.2‖) := by
  obtain ⟨C₁, _, hle1⟩ := norm_inclusion_sub_fourierInterp_le (by norm_num : (0 : ℝ) ≤ 0 + 1)
    (by linarith : (0 : ℝ) + 1 ≤ m + 1) (by linarith)
  obtain ⟨C₂, _, hle2⟩ := norm_inclusion_sub_fourierInterp_le le_rfl (by linarith : 0 ≤ m) hm
  set Mmax := max ((Real.sqrt pbar + Real.sqrt qbar) * C₁) C₂
  refine ⟨Real.sqrt (2 * π) * Mmax, by positivity, fun M _ w ↦ ?_⟩
  set e := toEnergyState (by linarith) w - stateFourierInterp M hm 0 w
  have he1 : ‖e.1‖ ≤ C₁ * (gridStep M) ^ m * ‖w.1‖ :=
    (hle1 M w.1).trans_eq (by rw [show m + 1 - (0 + 1) = m by ring])
  have he2 : ‖e.2‖ ≤ C₂ * (gridStep M) ^ m * ‖w.2‖ := (hle2 M w.2).trans_eq (by rw [sub_zero])
  have hc : cContNorm pbar qbar e ≤
      Real.sqrt (2 * π) * ((Real.sqrt pbar + Real.sqrt qbar) * ‖e.1‖ + ‖e.2‖) := by
    rw [cContNorm_def]; refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    rw [cContNormSq_def, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
    refine mul_le_mul_of_nonneg_left (le_trans
      (b := pbar * ‖e.1‖ ^ 2 + qbar * ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2) ?_ ?_) Real.two_pi_pos.le
    · gcongr; exacts [norm_derivative_two_pi_le _ _, CircleSobolev.norm_inclusion_le _ _]
    · nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq,
        mul_nonneg (Real.sqrt_nonneg pbar) (norm_nonneg e.1),
        mul_nonneg (Real.sqrt_nonneg qbar) (norm_nonneg e.1), norm_nonneg e.2]
  have hgm : 0 ≤ (gridStep M) ^ m := Real.rpow_nonneg (gridStep_pos M).le _
  have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ Real.sqrt pbar + Real.sqrt qbar)
  exact (hc.trans (mul_le_mul_of_nonneg_left (c := Mmax * ((gridStep M) ^ m * (‖w.1‖ + ‖w.2‖)))
    (by nlinarith [le_max_left ((Real.sqrt pbar + Real.sqrt qbar) * C₁) C₂,
      le_max_right ((Real.sqrt pbar + Real.sqrt qbar) * C₁) C₂,
      mul_nonneg hgm (norm_nonneg w.1), mul_nonneg hgm (norm_nonneg w.2)])
    (by positivity))).trans_eq (by ring)

/-! ### 4. Discrete-Continuous Differential Operator Commutation -/
open scoped ContDiff
private lemma trigInterp_zero_grid (m : ℝ) (g : EuclideanSpace ℂ (Fin (gridSize 0))) :
    trigInterp 0 m g = 0 := by
  rw [trigInterp_def]; exact Finset.sum_eq_zero fun i _ ↦ (Fin.cast (gridSize_eq 0) i).elim0
private lemma toContinuousMap_trigInterp_gridPoint (M : ℕ) [NeZero M] {r : ℝ} (hr : 1 / 2 < r)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) (j : Fin (gridSize M)) :
    CircleSobolev.toContinuousMap (2 * π) hr (trigInterp M r g) (gridPoint M j) = g j :=
  congr_arg (· j) (gridRestrict_trigInterp M hr g)
/-- Every continuous bandlimited periodic function is smooth (`ContDiff ℝ ∞`). -/
lemma contDiff_ofReal_of_isBandLimited {ωmax : ℕ} {q : AddCircle (2 * π) → ℝ}
    (hq_cont : Continuous q) (hq_bl : IsBandLimited ωmax q) :
    ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ) := by
  let qC : C(AddCircle (2 * π), ℂ) := ⟨fun x ↦ (q x : ℂ), Complex.continuous_ofReal.comp hq_cont⟩
  have hsupp : ∀ k ∉ Finset.Icc (-(ωmax : ℤ)) ωmax, fourierCoeff qC k = 0 := fun k hk ↦
    (isBandLimited_def ωmax q).mp hq_bl k <| by
      rw [Finset.mem_Icc] at hk; exact_mod_cast (lt_abs.mpr (by omega) : (ωmax : ℤ) < |k|)
  have heq : (fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ)) = fun x : ℝ ↦ ∑ k ∈ Finset.Icc
      (-(ωmax : ℤ)) ωmax, fourierCoeff qC k * Complex.exp (Complex.I * k * x) := by
    ext x; change qC (x : AddCircle (2 * π)) = _
    rw [← (has_pointwise_sum_fourier_series_of_summable (summable_of_ne_finset_zero hsupp)
        (x : AddCircle (2 * π))).tsum_eq, tsum_eq_sum (s := Finset.Icc (-(ωmax : ℤ)) ωmax)
        fun k hk ↦ by simp [hsupp k hk]]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast; field_simp [Real.two_pi_pos.ne']
  rw [heq]; exact ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const (Complex.contDiff_exp.comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).restrict_scalars ℝ))
private lemma derivative_trigInterp_of_le {r s : ℝ} (hrs : r + 1 ≤ s) (M : ℕ)
    (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    CircleSobolev.derivative (2 * π) hrs (trigInterp M s g) =
      trigInterp M r (WithLp.toLp 2 (derivMatrix M *ᵥ g.ofLp)) := by
  by_cases hM : M = 0; · subst hM; simp [trigInterp_zero_grid]
  have : NeZero M := ⟨hM⟩
  ext k; by_cases hk : k ∈ freqWindow M
  · have hi : waveFreq M ((waveFreqEquiv M).symm ⟨k, hk⟩) = k := by simp
    rw [← hi, CircleSobolev.coeff_derivative, coeff_trigInterp_waveFreq,
      coeff_trigInterp_waveFreq, smul_eq_mul, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      show coeffDftMatrix M * derivMatrix M = diagonal (fun j ↦ Complex.I * waveFreq M j) *
        coeffDftMatrix M by rw [coeffDftMatrix_def, derivMatrix_def, Matrix.smul_mul,
          Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          dftModeMatrix_mul_conjTranspose, Matrix.one_mul], ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal]; push_cast; field_simp [Real.two_pi_pos.ne']
  · simp [hk]
/-- Derivative commutation: $\partial_x \mathcal{T}_N g = \mathcal{T}_N (D_N g)$. -/
lemma derivative_trigInterp (M : ℕ) (m : ℝ) (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    CircleSobolev.derivative (2 * π) le_rfl (trigInterp M (m + 1) g) =
      trigInterp M m (WithLp.toLp 2 (derivMatrix M *ᵥ g.ofLp)) :=
  derivative_trigInterp_of_le le_rfl M g
lemma derivative_fourierInterp (M : ℕ) {m : ℝ} (hm : 1 / 2 < m) (s : ℝ) (u : CircleSobolev m ℂ) :
    derivative (2 * π) le_rfl (fourierInterp M hm (s + 1) u) = trigInterp M s (WithLp.toLp 2
      (derivMatrix M *ᵥ (gridRestrict M (toContinuousMap (2 * π) hm u)).ofLp)) := by
  rw [fourierInterp_def, derivative_trigInterp]
/-- Action of $L_N$ on $\mathcal{T}_N g$ ($p \equiv \bar{p}$): $\mathcal{T}_N(L_N g) =$
$-\bar{p}\partial_{xx}\mathcal{T}_N g + \mathcal{I}_N(q \mathcal{T}_N g)$. -/
lemma trigInterp_discWaveOp_constP (pbar : ℝ) {q : AddCircle (2 * π) → ℝ}
    (hq : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (M : ℕ) (g : EuclideanSpace ℂ (Fin (gridSize M))) :
    trigInterp M 0 (WithLp.toLp 2 (discWaveOp (fun _ ↦ pbar) q M *ᵥ g.ofLp)) =
      (-(pbar : ℂ)) • derivative (2 * π) le_rfl (derivative (2 * π)
          (by norm_num : (0 : ℝ) + 1 + 1 ≤ 2) (trigInterp M 2 g)) + fourierInterp M
        (by norm_num) 0 (mulFourierSeries (fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ))
          (trigInterp M 1 g)) := by
  by_cases hM : M = 0; · subst hM; simp [trigInterp_zero_grid, fourierInterp_def]
  have : NeZero M := ⟨hM⟩
  have hdiagP : diagGridMatrix (fun _ ↦ pbar) M = (pbar : ℂ) • 1 := by
    rw [diagGridMatrix_def]; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [show WithLp.toLp 2 (discWaveOp (fun _ ↦ pbar) q M *ᵥ g.ofLp) = (-(pbar : ℂ)) •
      WithLp.toLp 2 (derivMatrix M *ᵥ (derivMatrix M *ᵥ g.ofLp)) +
      WithLp.toLp 2 (diagGridMatrix q M *ᵥ g.ofLp) from by
    ext j; simp [discWaveOp_eq_neg_mul, hdiagP, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec], trigInterp_add, trigInterp_smul]; congr 1
  · rw [derivative_trigInterp_of_le (by norm_num : (0 : ℝ) + 1 + 1 ≤ 2) M g,
      derivative_trigInterp_of_le le_rfl M _]
  · rw [fourierInterp_def]; congr 1; ext j
    rw [gridRestrict_apply, toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff
      (by norm_num) hq, smul_eq_mul, toContinuousMap_trigInterp_gridPoint M (r := 1)
      (by norm_num) g j, diagGridMatrix_def]; simp [Matrix.mulVec_diagonal]
/-- Commutator bound ($p \equiv \bar{p}$, smooth $q$, $m \ge 2$): $\|\mathcal{I}_N(Lu) -$
$\mathcal{T}_N(L_N \mathcal{R}_N u)\|_{H^0} \le C \Delta x^{m-1} \|u\|_{H^{m+1}}$. -/
lemma norm_fourierInterp_waveOp_sub_trigInterp_discWaveOp_le (pbar : ℝ)
    {q : AddCircle (2 * π) → ℝ}
    (hq : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ)) {m : ℝ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (u : CircleSobolev (m + 1) ℂ),
      ‖fourierInterp M (by linarith : 1 / 2 < m - 1) 0 ((-(pbar : ℂ)) • derivative (2 * π)
          (by linarith : m - 1 + 1 ≤ m) (derivative (2 * π) le_rfl u) + mulFourierSeries
          (fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ))
          (inclusion (by linarith : m - 1 ≤ m + 1) u)) -
        trigInterp M 0 (WithLp.toLp 2 (discWaveOp (fun _ ↦ pbar) q M *ᵥ (gridRestrict M
          (toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) u)).ofLp))‖ ≤
        C * (gridStep M) ^ (m - 1) * ‖u‖ := by
  obtain ⟨C₁, hC₁, hle1⟩ := norm_inclusion_sub_fourierInterp_le
    le_rfl (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : 1 / 2 < m - 1)
  obtain ⟨C₂, hC₂, hle2⟩ := norm_inclusion_sub_fourierInterp_le
    (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ m + 1) (by linarith : 1 / 2 < m + 1)
  refine ⟨|pbar| * (C₁ + C₂), by positivity, fun M _ u ↦ ?_⟩
  set g := gridRestrict M (toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) u)
  set d2u := derivative (2 * π) (by linarith : m - 1 + 1 ≤ m) (derivative (2 * π) le_rfl u)
  set qf := fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ)
  have hq_eq : fourierInterp M (by linarith : 1 / 2 < m - 1) 0 (mulFourierSeries qf
      (inclusion (by linarith : m - 1 ≤ m + 1) u)) =
      fourierInterp M (by norm_num) 0 (mulFourierSeries qf (trigInterp M 1 g)) := by
    rw [fourierInterp_def, fourierInterp_def]; congr 1; ext j; rw [gridRestrict_apply,
      gridRestrict_apply, toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff (by linarith)
      hq, toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff (by norm_num) hq,
      smul_eq_mul, smul_eq_mul, CircleSobolev.toContinuousMap_inclusion,
      toContinuousMap_trigInterp_gridPoint M (r := 1) (by norm_num) g j]; rfl
  rw [fourierInterp_add, fourierInterp_smul, trigInterp_discWaveOp_constP pbar hq M g, hq_eq,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, show trigInterp M 2 g = fourierInterp M (by linarith) 2 u from rfl]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _
    (inclusion (by linarith : (0 : ℝ) ≤ m - 1) d2u) _).trans (add_le_add
    (b := C₁ * (gridStep M) ^ (m - 1) * ‖u‖) (d := C₂ * (gridStep M) ^ (m - 1) * ‖u‖) ?_ ?_))
    (abs_nonneg _)).trans_eq (by ring)
  · rw [norm_sub_rev]
    exact ((hle1 M d2u).trans_eq (by rw [sub_zero])).trans (mul_le_mul_of_nonneg_left
      ((norm_derivative_two_pi_le _ _).trans (norm_derivative_two_pi_le _ u))
      (mul_nonneg hC₁ (Real.rpow_nonneg (gridStep_pos M).le _)))
  · rw [show inclusion (by linarith : (0 : ℝ) ≤ m - 1) d2u = derivative (2 * π) le_rfl
        (derivative (2 * π) (by norm_num : (0 : ℝ) + 1 + 1 ≤ 2)
          (inclusion (by linarith) u)) from by ext k; simp [d2u], ← map_sub, ← map_sub]
    exact (norm_derivative_two_pi_le _ _).trans ((norm_derivative_two_pi_le _ _).trans
      ((hle2 M u).trans_eq (by rw [show m + 1 - 2 = m - 1 by ring])))
end Papers.arxiv_2301_08316
