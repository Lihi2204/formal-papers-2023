module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic

/-!
# Near-Field Polarized XL-MIMO System Model

This module formalizes the physical and electromagnetic system model (Section II) and channel
Gramian setup (Section III) of Agustin and Mestre, *Near-Field Beamfocusing with Polarized
Antennas* (`arXiv:2311.18334v1`, 2023).

## Main declarations

* `Papers.«arxiv-2311.18334».ulaIndexSet`: symmetric integer index set $\{-M, \dots, M\}$ of the
  $(2M + 1)$-element transmit ULA.
* `Papers.«arxiv-2311.18334».posVec`, `Papers.«arxiv-2311.18334».elemDistSq`,
  `Papers.«arxiv-2311.18334».elemDist`, `Papers.«arxiv-2311.18334».elemDist_eq_euclideanNorm`,
  `Papers.«arxiv-2311.18334».unitPropVec`: relative position vector $\mathbf{r}_m$, squared
  distance $r_m^2$, Euclidean norm distance $r_m = \|\mathbf{r}_m\|_2$, and unit propagation
  vector $\hat{\mathbf{r}}_m$.
* `Papers.«arxiv-2311.18334».reactiveFactor`, `Papers.«arxiv-2311.18334».reactiveMatrix`,
  `Papers.«arxiv-2311.18334».norm_reactiveMatrix_le`,
  `Papers.«arxiv-2311.18334».tendsto_reactiveMatrix_atTop`: near-field reactive term
  $\mathbf{\Psi}_m$, quantitative $O(1/r_m)$ inverse-distance decay bound, and limit as
  $D \to \infty$.
* `Papers.«arxiv-2311.18334».projMatrixReal`, `Papers.«arxiv-2311.18334».projMatrix`,
  `Papers.«arxiv-2311.18334».fullProjMatrix`: orthogonal transverse projection matrix
  $\mathbf{P}_m = \mathbf{I} - \hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^H$ and full polarization
  matrix $\mathbf{I} - \hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^H + \mathbf{\Psi}_m$.
* `Papers.«arxiv-2311.18334».elemChannelMatrix`, `Papers.«arxiv-2311.18334».subChannelMatrix`,
  `Papers.«arxiv-2311.18334».equivChannelMatrix`, `Papers.«arxiv-2311.18334».receivedSignal`:
  Green-function dipole channel matrix $\mathbf{H}_m$, polarization-restricted submatrix
  $\bar{\mathbf{H}}_m$, stacked ULA channel matrix $\mathbf{H}_{\mathrm{eq}}$, and baseband
  received signal $\mathbf{y}$.
* `Papers.«arxiv-2311.18334».channelGramian`, `Papers.«arxiv-2311.18334».channelGramianReal`,
  `Papers.«arxiv-2311.18334».channelGramian_eq_sum`,
  `Papers.«arxiv-2311.18334».channelGramian_eq_map_real`: channel Gramian
  $\mathbf{W} = \mathbf{H}_{\mathrm{eq}} \mathbf{H}_{\mathrm{eq}}^H$ and its elementwise sum.
* `Papers.«arxiv-2311.18334».beta0`–`Papers.«arxiv-2311.18334».beta4`,
  `Papers.«arxiv-2311.18334».apertureRatio`: discrete distance-power sums $\beta_0, \dots, \beta_4$
  and normalized half-aperture ratio $\epsilon = M \Delta_T / D$.

## Source correspondence

* `eq:distance` -> `posVec`, `posVec_eq_sub`, `elemDist`, `elemDist_eq_euclideanNorm`, `unitPropVec`
* `eq:channel_matrix_dipole` -> `elemChannelMatrix`, `fullElemChannelMatrix`, `projMatrix`,
  `fullProjMatrix`, `reactiveMatrix`, `norm_reactiveMatrix_le`
* `eq:signal_model` -> `receivedSignal`
* `eq:W_matrix` -> `channelGramian`, `channelGramian_eq_sum`, `channelGramian_eq_map_real`
* `eq:beta_0`–`eq:beta_4` -> `beta0`, `beta1`, `beta2`, `beta3`, `beta4`
-/

public section

namespace Papers.arxiv_2311_18334

open scoped BigOperators Matrix

/-! ### ULA index set -/

/-- The symmetric integer index set $\{-M, \dots, M\}$ for a uniform linear array with $2M + 1$
antenna elements. -/
def ulaIndexSet (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(M : ℤ)) (M : ℤ)

lemma ulaIndexSet_def (M : ℕ) :
    ulaIndexSet M = Finset.Icc (-(M : ℤ)) (M : ℤ) := by rfl

@[simp, grind =]
lemma mem_ulaIndexSet {M : ℕ} {m : ℤ} :
    m ∈ ulaIndexSet M ↔ -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) :=
  Finset.mem_Icc

lemma zero_mem_ulaIndexSet (M : ℕ) : (0 : ℤ) ∈ ulaIndexSet M := by
  rw [mem_ulaIndexSet]
  constructor <;> omega

lemma neg_mem_ulaIndexSet {M : ℕ} {m : ℤ} :
    -m ∈ ulaIndexSet M ↔ m ∈ ulaIndexSet M := by
  simp only [mem_ulaIndexSet]
  omega

@[simp]
lemma card_ulaIndexSet (M : ℕ) : (ulaIndexSet M).card = 2 * M + 1 := by
  rw [ulaIndexSet_def, Int.card_Icc]
  omega

/-- The sum of an odd function $f(-m) = -f(m)$ over the symmetric ULA index set $\{-M, \dots, M\}$
vanishes in any torsion-free additive commutative group. -/
lemma sum_ulaIndexSet_odd (M : ℕ) {α : Type*} [AddCommGroup α] [NoZeroSMulDivisors ℕ α]
    (f : ℤ → α) (hf : ∀ m, f (-m) = -f m) :
    ∑ m ∈ ulaIndexSet M, f m = 0 := by
  have hsum : ∑ m ∈ ulaIndexSet M, f m = -(∑ m ∈ ulaIndexSet M, f m) := by
    calc ∑ m ∈ ulaIndexSet M, f m
        = ∑ m ∈ ulaIndexSet M, f (-m) := by
          refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ ?_) (fun a _ b _ h ↦ neg_inj.mp h)
            (fun b hb ↦ ⟨-b, ?_, neg_neg b⟩) (fun m _ ↦ by simp)
          · exact neg_mem_ulaIndexSet.mpr hm
          · exact neg_mem_ulaIndexSet.mpr hb
      _ = ∑ m ∈ ulaIndexSet M, -f m := Finset.sum_congr rfl (fun m _ ↦ hf m)
      _ = -(∑ m ∈ ulaIndexSet M, f m) := by rw [Finset.sum_neg_distrib]
  have htwo : (2 : ℕ) • (∑ m ∈ ulaIndexSet M, f m) = 0 := by
    rw [two_nsmul]
    exact add_eq_zero_iff_eq_neg.mpr hsum
  exact (smul_eq_zero.mp htwo).resolve_left (by decide)

/-! ### Position vector, distance, and unit propagation vector -/

/-- Relative position vector $\mathbf{r}_m = (0, m \Delta_T, -D)^T \in \mathbb{R}^3$ of the $m$-th
ULA element located at $(0, m \Delta_T, 0)$ as seen from the user equipment at $(0, 0, D)$. -/
def posVec (Δ_T D : ℝ) (m : ℤ) : Fin 3 → ℝ :=
  ![0, (m : ℝ) * Δ_T, -D]

lemma posVec_def (Δ_T D : ℝ) (m : ℤ) :
    posVec Δ_T D m = ![0, (m : ℝ) * Δ_T, -D] := by rfl

@[simp, grind =]
lemma posVec_zero (Δ_T D : ℝ) (m : ℤ) : posVec Δ_T D m 0 = 0 := by rfl

@[simp, grind =]
lemma posVec_one (Δ_T D : ℝ) (m : ℤ) : posVec Δ_T D m 1 = (m : ℝ) * Δ_T := by rfl

@[simp, grind =]
lemma posVec_two (Δ_T D : ℝ) (m : ℤ) : posVec Δ_T D m 2 = -D := by rfl

/-- Decomposition of the relative position vector $\mathbf{r}_m$ as the difference between the
$m$-th ULA element coordinates $(0, m \Delta_T, 0)^T$ and the UE coordinates $(0, 0, D)^T$. -/
lemma posVec_eq_sub (Δ_T D : ℝ) (m : ℤ) :
    posVec Δ_T D m = ![0, (m : ℝ) * Δ_T, 0] - ![0, 0, D] := by
  ext i
  fin_cases i <;> simp

/-- Squared Euclidean distance $r_m^2 = D^2 + m^2 \Delta_T^2$ between the $m$-th ULA element and
the user equipment. -/
def elemDistSq (Δ_T D : ℝ) (m : ℤ) : ℝ :=
  D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2

/-- Euclidean distance $r_m = \sqrt{D^2 + m^2 \Delta_T^2}$ between the $m$-th ULA element and the
user equipment. -/
noncomputable def elemDist (Δ_T D : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (elemDistSq Δ_T D m)

lemma elemDistSq_def (Δ_T D : ℝ) (m : ℤ) :
    elemDistSq Δ_T D m = D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2 := by rfl

lemma elemDist_def (Δ_T D : ℝ) (m : ℤ) :
    elemDist Δ_T D m = Real.sqrt (elemDistSq Δ_T D m) := by rfl

@[simp]
lemma elemDistSq_neg (Δ_T D : ℝ) (m : ℤ) :
    elemDistSq Δ_T D (-m) = elemDistSq Δ_T D m := by
  simp [elemDistSq]

@[simp]
lemma elemDist_neg (Δ_T D : ℝ) (m : ℤ) :
    elemDist Δ_T D (-m) = elemDist Δ_T D m := by
  simp [elemDist]

/-- The squared distance $r_m^2$ equals the sum of squared coordinates of $\mathbf{r}_m$. -/
lemma elemDistSq_eq_sum_sq (Δ_T D : ℝ) (m : ℤ) :
    elemDistSq Δ_T D m = ∑ i : Fin 3, (posVec Δ_T D m i) ^ 2 := by
  simp [Fin.sum_univ_three, elemDistSq]
  ring

/-- The element distance $r_m$ equals the canonical `EuclideanSpace ℝ (Fin 3)` norm
$\|\mathbf{r}_m\|_2$ (`eq:distance`, line 131). -/
lemma elemDist_eq_euclideanNorm (Δ_T D : ℝ) (m : ℤ) :
    elemDist Δ_T D m = ‖(WithLp.toLp 2 (posVec Δ_T D m) : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq, elemDist_def, elemDistSq_eq_sum_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma elemDistSq_nonneg (Δ_T D : ℝ) (m : ℤ) : 0 ≤ elemDistSq Δ_T D m := by
  rw [elemDistSq_def]
  positivity

lemma elemDistSq_pos (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    0 < elemDistSq Δ_T D m := by
  rw [elemDistSq_def]
  positivity

lemma elemDist_pos (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    0 < elemDist Δ_T D m :=
  Real.sqrt_pos.mpr (elemDistSq_pos Δ_T hD m)

@[simp]
lemma sq_elemDist (Δ_T D : ℝ) (m : ℤ) :
    (elemDist Δ_T D m) ^ 2 = elemDistSq Δ_T D m :=
  Real.sq_sqrt (elemDistSq_nonneg Δ_T D m)

/-- Unit propagation vector $\hat{\mathbf{r}}_m = \mathbf{r}_m / r_m \in \mathbb{R}^3$ from the
user equipment toward the $m$-th ULA element. -/
noncomputable def unitPropVec (Δ_T D : ℝ) (m : ℤ) : Fin 3 → ℝ :=
  fun i ↦ posVec Δ_T D m i / elemDist Δ_T D m

lemma unitPropVec_def (Δ_T D : ℝ) (m : ℤ) :
    unitPropVec Δ_T D m = fun i ↦ posVec Δ_T D m i / elemDist Δ_T D m := by rfl

@[simp, grind =]
lemma unitPropVec_zero (Δ_T D : ℝ) (m : ℤ) :
    unitPropVec Δ_T D m 0 = 0 := by
  simp [unitPropVec]

@[simp, grind =]
lemma unitPropVec_one (Δ_T D : ℝ) (m : ℤ) :
    unitPropVec Δ_T D m 1 = (m : ℝ) * Δ_T / elemDist Δ_T D m := by rfl

@[simp, grind =]
lemma unitPropVec_two (Δ_T D : ℝ) (m : ℤ) :
    unitPropVec Δ_T D m 2 = -D / elemDist Δ_T D m := by rfl

/-- When $D > 0$, the unit propagation vector $\hat{\mathbf{r}}_m$ has unit Euclidean norm. -/
lemma sum_sq_unitPropVec (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    ∑ i : Fin 3, (unitPropVec Δ_T D m i) ^ 2 = 1 := by
  have hpos : elemDistSq Δ_T D m ≠ 0 := (elemDistSq_pos Δ_T hD m).ne'
  calc ∑ i : Fin 3, (unitPropVec Δ_T D m i) ^ 2
      = (∑ i : Fin 3, (posVec Δ_T D m i) ^ 2) / (elemDist Δ_T D m) ^ 2 := by
        simp only [Fin.sum_univ_three, unitPropVec_def]
        ring
    _ = elemDistSq Δ_T D m / elemDistSq Δ_T D m := by
        rw [← elemDistSq_eq_sum_sq, sq_elemDist]
    _ = 1 := div_self hpos

/-! ### Outer product, reactive matrix, and orthogonal projection matrix -/

/-- Real rank-one outer product matrix $\hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^T \in
\mathbb{R}^{3 \times 3}$. -/
noncomputable def unitOuterReal (Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ unitPropVec Δ_T D m i * unitPropVec Δ_T D m j

/-- Complexified outer product matrix $\hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^H \in
\mathbb{C}^{3 \times 3}$. -/
noncomputable def unitOuter (Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (unitOuterReal Δ_T D m).map Complex.ofReal

lemma unitOuterReal_def (Δ_T D : ℝ) (m : ℤ) :
    unitOuterReal Δ_T D m = Matrix.of fun i j ↦ unitPropVec Δ_T D m i * unitPropVec Δ_T D m j :=
  by rfl

lemma unitOuter_def (Δ_T D : ℝ) (m : ℤ) :
    unitOuter Δ_T D m = (unitOuterReal Δ_T D m).map Complex.ofReal := by rfl

@[simp, grind =]
lemma unitOuterReal_apply (Δ_T D : ℝ) (m : ℤ) (i j : Fin 3) :
    unitOuterReal Δ_T D m i j = unitPropVec Δ_T D m i * unitPropVec Δ_T D m j := by rfl

@[simp, grind =]
lemma unitOuter_apply (Δ_T D : ℝ) (m : ℤ) (i j : Fin 3) :
    unitOuter Δ_T D m i j = (unitPropVec Δ_T D m i : ℂ) * (unitPropVec Δ_T D m j : ℂ) := by
  simp [unitOuter]

@[simp]
lemma transpose_unitOuterReal (Δ_T D : ℝ) (m : ℤ) :
    (unitOuterReal Δ_T D m).transpose = unitOuterReal Δ_T D m := by
  ext i j
  simp [mul_comm]

@[simp]
lemma conjTranspose_unitOuter (Δ_T D : ℝ) (m : ℤ) :
    (unitOuter Δ_T D m).conjTranspose = unitOuter Δ_T D m := by
  ext i j
  simp [mul_comm]

/-- For $D > 0$, the rank-one matrix $\hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^T$ is idempotent. -/
lemma unitOuterReal_mul_unitOuterReal (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    unitOuterReal Δ_T D m * unitOuterReal Δ_T D m = unitOuterReal Δ_T D m := by
  ext i j
  rw [Matrix.mul_apply, unitOuterReal_apply]
  calc ∑ k : Fin 3, unitOuterReal Δ_T D m i k * unitOuterReal Δ_T D m k j
      = (unitPropVec Δ_T D m i * unitPropVec Δ_T D m j) *
          ∑ k : Fin 3, (unitPropVec Δ_T D m k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [unitOuterReal_apply]
        ring
    _ = unitPropVec Δ_T D m i * unitPropVec Δ_T D m j := by
        rw [sum_sq_unitPropVec Δ_T hD m, mul_one]

/-- Scalar reactive coefficient $\frac{\lambda (\mathrm{j} 2\pi r - \lambda)}{(2\pi r)^2}$ in the
Green-function expansion of an infinitesimal dipole at distance $r$ and wavelength $\lambda$. -/
noncomputable def reactiveFactor (lam r : ℝ) : ℂ :=
  ((lam : ℂ) * (Complex.I * (2 * Real.pi * r : ℂ) - (lam : ℂ))) / ((2 * Real.pi * r : ℂ) ^ 2)

/-- Near-field reactive polarization matrix
$\mathbf{\Psi}_m = \frac{\lambda(\mathrm{j} 2\pi r_m - \lambda)}{(2\pi r_m)^2}
(\mathbf{I} - 3 \hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^H) \in \mathbb{C}^{3 \times 3}$. -/
noncomputable def reactiveMatrix (lam Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  reactiveFactor lam (elemDist Δ_T D m) •
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) - (3 : ℂ) • unitOuter Δ_T D m)

lemma reactiveFactor_def (lam r : ℝ) :
    reactiveFactor lam r =
      ((lam : ℂ) * (Complex.I * (2 * Real.pi * r : ℂ) - (lam : ℂ))) /
        ((2 * Real.pi * r : ℂ) ^ 2) := by rfl

lemma reactiveMatrix_def (lam Δ_T D : ℝ) (m : ℤ) :
    reactiveMatrix lam Δ_T D m =
      reactiveFactor lam (elemDist Δ_T D m) •
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) - (3 : ℂ) • unitOuter Δ_T D m) := by rfl

/-- Quantitative inverse-distance bound on the scalar reactive factor: for $r > 0$,
$\|\mathrm{reactiveFactor}(\lambda, r)\| \le \frac{|\lambda|}{2\pi r} +
\frac{\lambda^2}{(2\pi r)^2}$. -/
lemma norm_reactiveFactor_le (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖reactiveFactor lam r‖ ≤ |lam| / (2 * Real.pi * r) + lam ^ 2 / (2 * Real.pi * r) ^ 2 := by
  have h2pir_pos : 0 < 2 * Real.pi * r := by positivity
  have h2pir_c : (2 * Real.pi * r : ℂ) ≠ 0 := by
    exact_mod_cast h2pir_pos.ne'
  have hsplit :
      reactiveFactor lam r =
        Complex.I * ((lam / (2 * Real.pi * r) : ℝ) : ℂ) -
          ((lam ^ 2 / (2 * Real.pi * r) ^ 2 : ℝ) : ℂ) := by
    rw [reactiveFactor_def]
    push_cast
    field_simp [h2pir_c]
  rw [hsplit]
  calc ‖Complex.I * ((lam / (2 * Real.pi * r) : ℝ) : ℂ) -
          ((lam ^ 2 / (2 * Real.pi * r) ^ 2 : ℝ) : ℂ)‖
      ≤ ‖Complex.I * ((lam / (2 * Real.pi * r) : ℝ) : ℂ)‖ +
          ‖((lam ^ 2 / (2 * Real.pi * r) ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ = |lam / (2 * Real.pi * r)| + |lam ^ 2 / (2 * Real.pi * r) ^ 2| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |lam| / (2 * Real.pi * r) + lam ^ 2 / (2 * Real.pi * r) ^ 2 := by
        rw [abs_div, abs_of_pos h2pir_pos, abs_div, abs_of_nonneg (sq_nonneg lam),
          abs_of_nonneg (sq_nonneg (2 * Real.pi * r))]

/-- The scalar reactive coefficient decays to zero as the propagation distance $r \to \infty$. -/
lemma tendsto_reactiveFactor_atTop (lam : ℝ) :
    Filter.Tendsto (reactiveFactor lam) Filter.atTop (nhds 0) := by
  have h_c : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ)⁻¹) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h_term1 :
      Filter.Tendsto
        (fun r : ℝ ↦ (Complex.I * ((lam : ℂ) / (2 * Real.pi))) * (r : ℂ)⁻¹)
        Filter.atTop (nhds 0) := by
    simpa using h_c.const_mul (Complex.I * ((lam : ℂ) / (2 * Real.pi)))
  have h_term2 :
      Filter.Tendsto
        (fun r : ℝ ↦ ((lam : ℂ) / (2 * Real.pi)) ^ 2 * ((r : ℂ)⁻¹ * (r : ℂ)⁻¹))
        Filter.atTop (nhds 0) := by
    simpa using (h_c.mul h_c).const_mul (((lam : ℂ) / (2 * Real.pi)) ^ 2)
  have h_diff :
      Filter.Tendsto
        (fun r : ℝ ↦
          (Complex.I * ((lam : ℂ) / (2 * Real.pi))) * (r : ℂ)⁻¹ -
            ((lam : ℂ) / (2 * Real.pi)) ^ 2 * ((r : ℂ)⁻¹ * (r : ℂ)⁻¹))
        Filter.atTop (nhds 0) := by
    simpa using h_term1.sub h_term2
  refine h_diff.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [reactiveFactor_def]
  field_simp [hr0, hpi0]

private lemma tendsto_elemDist_atTop (Δ_T : ℝ) (m : ℤ) :
    Filter.Tendsto (fun D : ℝ ↦ elemDist Δ_T D m) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with D hD
  calc D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD).symm
    _ ≤ Real.sqrt (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) := by
      apply Real.sqrt_le_sqrt
      linarith [sq_nonneg ((m : ℝ) * Δ_T),
        show (m : ℝ) ^ 2 * Δ_T ^ 2 = ((m : ℝ) * Δ_T) ^ 2 by ring]

private lemma abs_unitPropVec_le_one (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) (i : Fin 3) :
    |unitPropVec Δ_T D m i| ≤ 1 := by
  have hsq : (unitPropVec Δ_T D m i) ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← sum_sq_unitPropVec Δ_T hD m]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (unitPropVec Δ_T D m k)) (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-- Quantitative inverse-distance decay bound on the entries of the reactive matrix
$\mathbf{\Psi}_m$ (Section II, line 150): for $D > 0$ and $r_m \ge |\lambda|$,
$\|\mathbf{\Psi}_m(i, j)\| \le \frac{4|\lambda|}{\pi r_m}$. -/
lemma norm_reactiveMatrix_le (lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ)
    (hr_ge : |lam| ≤ elemDist Δ_T D m) (i j : Fin 3) :
    ‖reactiveMatrix lam Δ_T D m i j‖ ≤ 4 * |lam| / (Real.pi * elemDist Δ_T D m) := by
  have hr : 0 < elemDist Δ_T D m := elemDist_pos Δ_T hD m
  have hmat : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j - (3 : ℂ) * unitOuter Δ_T D m i j‖ ≤ 4 := by
    have h_one : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h_out : ‖(3 : ℂ) * unitOuter Δ_T D m i j‖ ≤ 3 := by
      rw [unitOuter_apply, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hi := abs_unitPropVec_le_one Δ_T hD m i
      have hj := abs_unitPropVec_le_one Δ_T hD m j
      nlinarith [abs_nonneg (unitPropVec Δ_T D m i), abs_nonneg (unitPropVec Δ_T D m j)]
    calc ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j - (3 : ℂ) * unitOuter Δ_T D m i j‖
        ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ + ‖(3 : ℂ) * unitOuter Δ_T D m i j‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 3 := add_le_add h_one h_out
      _ = 4 := by norm_num
  have hfac :
      ‖reactiveFactor lam (elemDist Δ_T D m)‖ ≤ |lam| / (Real.pi * elemDist Δ_T D m) := by
    have h1 := norm_reactiveFactor_le lam hr
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h2 :
        lam ^ 2 / (2 * Real.pi * elemDist Δ_T D m) ^ 2 ≤
          |lam| / (2 * Real.pi * elemDist Δ_T D m) := by
      have h2pir_pos : 0 < 2 * Real.pi * elemDist Δ_T D m := by positivity
      have hnum : lam ^ 2 ≤ |lam| * (2 * Real.pi * elemDist Δ_T D m) := by
        calc lam ^ 2 = |lam| * |lam| := by rw [← sq_abs, sq]
          _ ≤ |lam| * elemDist Δ_T D m := mul_le_mul_of_nonneg_left hr_ge (abs_nonneg lam)
          _ ≤ |lam| * (2 * Real.pi * elemDist Δ_T D m) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
              nlinarith
      rw [div_le_div_iff₀ (by positivity) h2pir_pos]
      have hmul := mul_le_mul_of_nonneg_right hnum h2pir_pos.le
      nlinarith
    have hsum :
        |lam| / (2 * Real.pi * elemDist Δ_T D m) + |lam| / (2 * Real.pi * elemDist Δ_T D m) =
          |lam| / (Real.pi * elemDist Δ_T D m) := by
      have hne : Real.pi * elemDist Δ_T D m ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  simp only [reactiveMatrix_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, norm_mul]
  calc ‖reactiveFactor lam (elemDist Δ_T D m)‖ *
          ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j - (3 : ℂ) * unitOuter Δ_T D m i j‖
      ≤ (|lam| / (Real.pi * elemDist Δ_T D m)) * 4 :=
        mul_le_mul hfac hmat (norm_nonneg _) (by positivity)
    _ = 4 * |lam| / (Real.pi * elemDist Δ_T D m) := by ring

/-- Every entry of the reactive matrix $\mathbf{\Psi}_m$ decays to zero as the array-to-UE
distance $D \to \infty$. -/
lemma tendsto_reactiveMatrix_atTop (lam Δ_T : ℝ) (m : ℤ) (i j : Fin 3) :
    Filter.Tendsto (fun D : ℝ ↦ reactiveMatrix lam Δ_T D m i j) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_fac :
      Filter.Tendsto (fun D : ℝ ↦ ‖reactiveFactor lam (elemDist Δ_T D m)‖ * 4)
        Filter.atTop (nhds 0) := by
    have h1 := (tendsto_reactiveFactor_atTop lam).comp (tendsto_elemDist_atTop Δ_T m)
    simpa using h1.norm.mul_const 4
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_fac
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  simp only [reactiveMatrix_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h_one : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h_out : ‖(3 : ℂ) * unitOuter Δ_T D m i j‖ ≤ 3 := by
    rw [unitOuter_apply, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hi := abs_unitPropVec_le_one Δ_T hD m i
    have hj := abs_unitPropVec_le_one Δ_T hD m j
    nlinarith [abs_nonneg (unitPropVec Δ_T D m i), abs_nonneg (unitPropVec Δ_T D m j)]
  calc ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j - (3 : ℂ) * unitOuter Δ_T D m i j‖
      ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ + ‖(3 : ℂ) * unitOuter Δ_T D m i j‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 3 := add_le_add h_one h_out
    _ = 4 := by norm_num

/-- Real transverse projection matrix
$\mathbf{P}_m = \mathbf{I} - \hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^T \in \mathbb{R}^{3 \times 3}$
onto the plane orthogonal to $\hat{\mathbf{r}}_m$. -/
noncomputable def projMatrixReal (Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - unitOuterReal Δ_T D m

/-- Complex transverse projection matrix
$\mathbf{P}_m = \mathbf{I} - \hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^H \in \mathbb{C}^{3 \times 3}$
obtained after dropping the negligible reactive field term $\mathbf{\Psi}_m$. -/
noncomputable def projMatrix (Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (projMatrixReal Δ_T D m).map Complex.ofReal

/-- Full dipole polarization matrix
$\mathbf{I} - \hat{\mathbf{r}}_m \hat{\mathbf{r}}_m^H + \mathbf{\Psi}_m \in
\mathbb{C}^{3 \times 3}$ including the near-field reactive term $\mathbf{\Psi}_m$. -/
noncomputable def fullProjMatrix (lam Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  projMatrix Δ_T D m + reactiveMatrix lam Δ_T D m

lemma projMatrixReal_def (Δ_T D : ℝ) (m : ℤ) :
    projMatrixReal Δ_T D m = 1 - unitOuterReal Δ_T D m := by rfl

lemma projMatrix_def (Δ_T D : ℝ) (m : ℤ) :
    projMatrix Δ_T D m = (projMatrixReal Δ_T D m).map Complex.ofReal := by rfl

lemma fullProjMatrix_def (lam Δ_T D : ℝ) (m : ℤ) :
    fullProjMatrix lam Δ_T D m = projMatrix Δ_T D m + reactiveMatrix lam Δ_T D m := by rfl

@[simp, grind =]
lemma projMatrixReal_apply (Δ_T D : ℝ) (m : ℤ) (i j : Fin 3) :
    projMatrixReal Δ_T D m i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - unitPropVec Δ_T D m i * unitPropVec Δ_T D m j := by rfl

@[simp, grind =]
lemma projMatrix_apply (Δ_T D : ℝ) (m : ℤ) (i j : Fin 3) :
    projMatrix Δ_T D m i j = (projMatrixReal Δ_T D m i j : ℂ) := by rfl

/-- The complex projection matrix $\mathbf{P}_m$ equals $\mathbf{I} - \hat{\mathbf{r}}_m
\hat{\mathbf{r}}_m^H$. -/
lemma projMatrix_eq_one_sub_unitOuter (Δ_T D : ℝ) (m : ℤ) :
    projMatrix Δ_T D m = 1 - unitOuter Δ_T D m := by
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp

@[simp]
lemma transpose_projMatrixReal (Δ_T D : ℝ) (m : ℤ) :
    (projMatrixReal Δ_T D m).transpose = projMatrixReal Δ_T D m := by
  rw [projMatrixReal_def, Matrix.transpose_sub, Matrix.transpose_one, transpose_unitOuterReal]

@[simp]
lemma conjTranspose_projMatrix (Δ_T D : ℝ) (m : ℤ) :
    (projMatrix Δ_T D m).conjTranspose = projMatrix Δ_T D m := by
  rw [projMatrix_eq_one_sub_unitOuter, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    conjTranspose_unitOuter]

/-- For $D > 0$, the real transverse projection matrix $\mathbf{P}_m$ is idempotent. -/
lemma projMatrixReal_mul_projMatrixReal (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    projMatrixReal Δ_T D m * projMatrixReal Δ_T D m = projMatrixReal Δ_T D m := by
  simp only [projMatrixReal_def, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    unitOuterReal_mul_unitOuterReal Δ_T hD m, sub_self, sub_zero]

/-- For $D > 0$, the complex transverse projection matrix $\mathbf{P}_m$ is idempotent. -/
lemma projMatrix_mul_projMatrix (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    projMatrix Δ_T D m * projMatrix Δ_T D m = projMatrix Δ_T D m := by
  ext i j
  have h := congr_fun (congr_fun (projMatrixReal_mul_projMatrixReal Δ_T hD m) i) j
  simp only [Matrix.mul_apply, projMatrix_apply] at h ⊢
  exact_mod_cast h

/-- For $D > 0$, the transverse projection matrix satisfies $\mathbf{P}_m \mathbf{P}_m^H =
\mathbf{P}_m$. -/
lemma projMatrix_mul_conjTranspose (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    projMatrix Δ_T D m * (projMatrix Δ_T D m).conjTranspose = projMatrix Δ_T D m := by
  rw [conjTranspose_projMatrix, projMatrix_mul_projMatrix Δ_T hD m]

/-- For $D > 0$, the projection matrix $\mathbf{P}_m$ annihilates the longitudinal propagation
direction $\hat{\mathbf{r}}_m$. -/
lemma projMatrixReal_mulVec_unitPropVec (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    (projMatrixReal Δ_T D m).mulVec (unitPropVec Δ_T D m) = 0 := by
  ext i
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  calc ∑ j : Fin 3, projMatrixReal Δ_T D m i j * unitPropVec Δ_T D m j
      = unitPropVec Δ_T D m i -
          unitPropVec Δ_T D m i * ∑ j : Fin 3, (unitPropVec Δ_T D m j) ^ 2 := by
        simp only [projMatrixReal_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = 0 := by
        rw [sum_sq_unitPropVec Δ_T hD m, mul_one, sub_self]

/-! ### Dipole channel matrix, polarization restriction, signal model, and Gramian -/

/-- Scalar spherical-wave propagation factor
$\mathrm{j} \frac{\eta}{2\lambda} \frac{\exp(-\mathrm{j} \frac{2\pi}{\lambda} r_m)}{r_m}$ for the
$m$-th ULA element. -/
noncomputable def channelScalar (η lam Δ_T D : ℝ) (m : ℤ) : ℂ :=
  Complex.I * ((η / (2 * lam) : ℝ) : ℂ) *
    (Complex.exp (-Complex.I * ((2 * Real.pi / lam * elemDist Δ_T D m : ℝ) : ℂ)) /
      ((elemDist Δ_T D m : ℝ) : ℂ))

lemma channelScalar_def (η lam Δ_T D : ℝ) (m : ℤ) :
    channelScalar η lam Δ_T D m =
      Complex.I * ((η / (2 * lam) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((2 * Real.pi / lam * elemDist Δ_T D m : ℝ) : ℂ)) /
          ((elemDist Δ_T D m : ℝ) : ℂ)) := by rfl

/-- Squared modulus identity for the spherical-wave channel scalar: multiplying by its complex
conjugate cancels the phase factor and yields $(\eta / (2\lambda))^2 / r_m^2$. -/
lemma channelScalar_mul_star (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (m : ℤ) :
    channelScalar η lam Δ_T D m * star (channelScalar η lam Δ_T D m) =
      (((η / (2 * lam)) ^ 2 / elemDistSq Δ_T D m : ℝ) : ℂ) := by
  have hr : 0 < elemDist Δ_T D m := elemDist_pos Δ_T hD m
  have hrc : ((elemDist Δ_T D m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set θ : ℝ := 2 * Real.pi / lam * elemDist Δ_T D m
  have hexp :
      Complex.exp (-Complex.I * (θ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (-Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal, ← Complex.exp_add]
    simp [neg_mul]
  rw [channelScalar_def]
  simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  calc Complex.I * ((η / (2 * lam) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (θ : ℂ)) / ((elemDist Δ_T D m : ℝ) : ℂ)) *
        ((starRingEnd ℂ) (Complex.exp (-Complex.I * (θ : ℂ))) / ((elemDist Δ_T D m : ℝ) : ℂ) *
          (((η / (2 * lam) : ℝ) : ℂ) * -Complex.I))
      = (-(Complex.I * Complex.I)) * (((η / (2 * lam) : ℝ) : ℂ) ^ 2) *
          ((Complex.exp (-Complex.I * (θ : ℂ)) *
              (starRingEnd ℂ) (Complex.exp (-Complex.I * (θ : ℂ)))) /
            (((elemDist Δ_T D m : ℝ) : ℂ) ^ 2)) := by
        ring
    _ = (((η / (2 * lam)) ^ 2 / elemDistSq Δ_T D m : ℝ) : ℂ) := by
        rw [Complex.I_mul_I, neg_neg, one_mul, hexp, ← sq_elemDist Δ_T D m]
        push_cast
        field_simp [hrc]

/-- Radiative $3 \times 3$ dipole channel matrix
$\mathbf{H}_m = \mathrm{j} \frac{\eta}{2\lambda}
\frac{\exp(-\mathrm{j}\frac{2\pi}{\lambda}r_m)}{r_m} \mathbf{P}_m \in \mathbb{C}^{3 \times 3}$
associated with the $m$-th ULA element under the standard transverse projection model
($\mathbf{\Psi}_m \approx \mathbf{0}$). -/
noncomputable def elemChannelMatrix (η lam Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  channelScalar η lam Δ_T D m • projMatrix Δ_T D m

/-- Full $3 \times 3$ dipole channel matrix including the near-field reactive term
$\mathbf{\Psi}_m$. -/
noncomputable def fullElemChannelMatrix (η lam Δ_T D : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  channelScalar η lam Δ_T D m • fullProjMatrix lam Δ_T D m

lemma elemChannelMatrix_def (η lam Δ_T D : ℝ) (m : ℤ) :
    elemChannelMatrix η lam Δ_T D m = channelScalar η lam Δ_T D m • projMatrix Δ_T D m := by rfl

lemma fullElemChannelMatrix_def (η lam Δ_T D : ℝ) (m : ℤ) :
    fullElemChannelMatrix η lam Δ_T D m =
      channelScalar η lam Δ_T D m • fullProjMatrix lam Δ_T D m := by rfl

/-- Real $r_{\mathrm{pol}} \times t_{\mathrm{pol}}$ upper-left submatrix of the transverse
projection matrix $\mathbf{P}_m$ when the receiver and transmitter employ the first
$r_{\mathrm{pol}}$ and $t_{\mathrm{pol}}$ orthogonal polarizations. -/
noncomputable def subProjMatrixReal (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (Δ_T D : ℝ) (m : ℤ) : Matrix (Fin r_pol) (Fin t_pol) ℝ :=
  (projMatrixReal Δ_T D m).submatrix (Fin.castLE hr) (Fin.castLE ht)

/-- Complex $r_{\mathrm{pol}} \times t_{\mathrm{pol}}$ upper-left submatrix of the transverse
projection matrix $\mathbf{P}_m$. -/
noncomputable def subProjMatrix (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (Δ_T D : ℝ) (m : ℤ) : Matrix (Fin r_pol) (Fin t_pol) ℂ :=
  (projMatrix Δ_T D m).submatrix (Fin.castLE hr) (Fin.castLE ht)

/-- Polarization-restricted $r_{\mathrm{pol}} \times t_{\mathrm{pol}}$ channel matrix
$\bar{\mathbf{H}}_m = \mathbf{H}_m(1:r_{\mathrm{pol}}, 1:t_{\mathrm{pol}})$ for the $m$-th ULA
element. -/
noncomputable def subChannelMatrix (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) (m : ℤ) : Matrix (Fin r_pol) (Fin t_pol) ℂ :=
  (elemChannelMatrix η lam Δ_T D m).submatrix (Fin.castLE hr) (Fin.castLE ht)

lemma subProjMatrixReal_def (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (Δ_T D : ℝ) (m : ℤ) :
    subProjMatrixReal r_pol t_pol hr ht Δ_T D m =
      (projMatrixReal Δ_T D m).submatrix (Fin.castLE hr) (Fin.castLE ht) := by rfl

lemma subProjMatrix_def (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (Δ_T D : ℝ) (m : ℤ) :
    subProjMatrix r_pol t_pol hr ht Δ_T D m =
      (projMatrix Δ_T D m).submatrix (Fin.castLE hr) (Fin.castLE ht) := by rfl

lemma subChannelMatrix_def (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) (m : ℤ) :
    subChannelMatrix r_pol t_pol hr ht η lam Δ_T D m =
      (elemChannelMatrix η lam Δ_T D m).submatrix (Fin.castLE hr) (Fin.castLE ht) := by rfl

@[simp, grind =]
lemma subProjMatrixReal_apply (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (Δ_T D : ℝ) (m : ℤ) (i : Fin r_pol) (j : Fin t_pol) :
    subProjMatrixReal r_pol t_pol hr ht Δ_T D m i j =
      projMatrixReal Δ_T D m (Fin.castLE hr i) (Fin.castLE ht j) := by rfl

@[simp, grind =]
lemma subProjMatrix_apply (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (Δ_T D : ℝ) (m : ℤ) (i : Fin r_pol) (j : Fin t_pol) :
    subProjMatrix r_pol t_pol hr ht Δ_T D m i j =
      projMatrix Δ_T D m (Fin.castLE hr i) (Fin.castLE ht j) := by rfl

@[simp, grind =]
lemma subChannelMatrix_apply (r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) (m : ℤ) (i : Fin r_pol) (j : Fin t_pol) :
    subChannelMatrix r_pol t_pol hr ht η lam Δ_T D m i j =
      channelScalar η lam Δ_T D m * subProjMatrix r_pol t_pol hr ht Δ_T D m i j := by rfl

/-- Equivalent XL-MIMO channel matrix
$\mathbf{H}_{\mathrm{eq}} = [\bar{\mathbf{H}}_{-M}, \dots, \bar{\mathbf{H}}_M] \in
\mathbb{C}^{r_{\mathrm{pol}} \times (2M + 1) t_{\mathrm{pol}}}$ indexed over the ULA elements and
active transmit polarizations. -/
noncomputable def equivChannelMatrix (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) : Matrix (Fin r_pol) (ulaIndexSet M × Fin t_pol) ℂ :=
  Matrix.of fun i mj ↦ subChannelMatrix r_pol t_pol hr ht η lam Δ_T D mj.1.1 i mj.2

lemma equivChannelMatrix_def (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) :
    equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D =
      Matrix.of fun i mj ↦ subChannelMatrix r_pol t_pol hr ht η lam Δ_T D mj.1.1 i mj.2 := by rfl

@[simp, grind =]
lemma equivChannelMatrix_apply (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) (i : Fin r_pol) (mj : ulaIndexSet M × Fin t_pol) :
    equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D i mj =
      subChannelMatrix r_pol t_pol hr ht η lam Δ_T D mj.1.1 i mj.2 := by rfl

/-- Received baseband signal vector $\mathbf{y} = \sqrt{\rho} \mathbf{H}_{\mathrm{eq}} \mathbf{F}
\mathbf{x} + \mathbf{w} \in \mathbb{C}^{r_{\mathrm{pol}}}$ for signal-to-noise ratio $\rho$,
precoding matrix $\mathbf{F}$, transmitted symbol stream vector $\mathbf{x}$, and additive noise
vector $\mathbf{w}$. -/
noncomputable def receivedSignal {M r_pol t_pol n_s : ℕ} (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D ρ : ℝ) (F : Matrix (ulaIndexSet M × Fin t_pol) (Fin n_s) ℂ)
    (x : Fin n_s → ℂ) (w : Fin r_pol → ℂ) : Fin r_pol → ℂ :=
  ((Real.sqrt ρ : ℝ) : ℂ) •
    (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F).mulVec x + w

lemma receivedSignal_def {M r_pol t_pol n_s : ℕ} (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D ρ : ℝ) (F : Matrix (ulaIndexSet M × Fin t_pol) (Fin n_s) ℂ)
    (x : Fin n_s → ℂ) (w : Fin r_pol → ℂ) :
    receivedSignal hr ht η lam Δ_T D ρ F x w =
      ((Real.sqrt ρ : ℝ) : ℂ) •
        (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F).mulVec x + w := by rfl

/-- Complex channel Gramian matrix
$\mathbf{W} = \mathbf{H}_{\mathrm{eq}} \mathbf{H}_{\mathrm{eq}}^H \in
\mathbb{C}^{r_{\mathrm{pol}} \times r_{\mathrm{pol}}}$. -/
noncomputable def channelGramian (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) : Matrix (Fin r_pol) (Fin r_pol) ℂ :=
  equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D *
    (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D).conjTranspose

/-- Real channel Gramian matrix
$\mathbf{W}_{\mathbb{R}} = \left(\frac{\eta}{2\lambda}\right)^2 \sum_{m=-M}^M
\frac{1}{r_m^2} \bar{\mathbf{P}}_m \bar{\mathbf{P}}_m^T \in
\mathbb{R}^{r_{\mathrm{pol}} \times r_{\mathrm{pol}}}$. -/
noncomputable def channelGramianReal (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) : Matrix (Fin r_pol) (Fin r_pol) ℝ :=
  (η / (2 * lam)) ^ 2 •
    ∑ m ∈ ulaIndexSet M,
      (1 / elemDistSq Δ_T D m) •
        (subProjMatrixReal r_pol t_pol hr ht Δ_T D m *
          (subProjMatrixReal r_pol t_pol hr ht Δ_T D m).transpose)

lemma channelGramian_def (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) :
    channelGramian M r_pol t_pol hr ht η lam Δ_T D =
      equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D *
        (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D).conjTranspose := by rfl

lemma channelGramianReal_def (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) :
    channelGramianReal M r_pol t_pol hr ht η lam Δ_T D =
      (η / (2 * lam)) ^ 2 •
        ∑ m ∈ ulaIndexSet M,
          (1 / elemDistSq Δ_T D m) •
            (subProjMatrixReal r_pol t_pol hr ht Δ_T D m *
              (subProjMatrixReal r_pol t_pol hr ht Δ_T D m).transpose) := by rfl

/-- Sum decomposition of the channel Gramian $\mathbf{W} = \mathbf{H}_{\mathrm{eq}}
\mathbf{H}_{\mathrm{eq}}^H$ over the $(2M + 1)$ ULA elements:
$\mathbf{W} = \left(\frac{\eta}{2\lambda}\right)^2 \sum_{m=-M}^M
\frac{1}{r_m^2} \bar{\mathbf{P}}_m \bar{\mathbf{P}}_m^H$. -/
theorem channelGramian_eq_sum (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramian M r_pol t_pol hr ht η lam Δ_T D =
      (((η / (2 * lam)) ^ 2 : ℝ) : ℂ) •
        ∑ m ∈ ulaIndexSet M,
          ((1 / elemDistSq Δ_T D m : ℝ) : ℂ) •
            (subProjMatrix r_pol t_pol hr ht Δ_T D m *
              (subProjMatrix r_pol t_pol hr ht Δ_T D m).conjTranspose) := by
  ext i k
  rw [channelGramian_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_coe_sort (ulaIndexSet M)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc ∑ j : Fin t_pol,
        equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D i (m, j) *
          (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D).conjTranspose (m, j) k
      = ∑ j : Fin t_pol,
          (channelScalar η lam Δ_T D m.1 * star (channelScalar η lam Δ_T D m.1)) *
            (subProjMatrix r_pol t_pol hr ht Δ_T D m.1 i j *
              star (subProjMatrix r_pol t_pol hr ht Δ_T D m.1 k j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [equivChannelMatrix_apply, Matrix.conjTranspose_apply, subChannelMatrix_apply,
          star_mul]
        ring
    _ = (channelScalar η lam Δ_T D m.1 * star (channelScalar η lam Δ_T D m.1)) *
          (subProjMatrix r_pol t_pol hr ht Δ_T D m.1 *
            (subProjMatrix r_pol t_pol hr ht Δ_T D m.1).conjTranspose) i k := by
        rw [← Finset.mul_sum, Matrix.mul_apply]
        rfl
    _ = (((η / (2 * lam)) ^ 2 : ℝ) : ℂ) *
          (((1 / elemDistSq Δ_T D m.1 : ℝ) : ℂ) *
            (subProjMatrix r_pol t_pol hr ht Δ_T D m.1 *
              (subProjMatrix r_pol t_pol hr ht Δ_T D m.1).conjTranspose) i k) := by
        rw [channelScalar_mul_star η lam Δ_T hD m.1]
        push_cast
        ring

/-- The complex channel Gramian $\mathbf{W}$ is the complexification of the real symmetric matrix
`channelGramianReal`. -/
theorem channelGramian_eq_map_real (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    channelGramian M r_pol t_pol hr ht η lam Δ_T D =
      (channelGramianReal M r_pol t_pol hr ht η lam Δ_T D).map Complex.ofReal := by
  rw [channelGramian_eq_sum M r_pol t_pol hr ht η lam Δ_T hD]
  ext i k
  simp [channelGramianReal, Matrix.sum_apply, Matrix.mul_apply]

/-! ### Discrete distance-power sums and normalized half-aperture ratio -/

/-- Discrete fourth-power inverse distance sum
$\beta_0 = \sum_{m=-M}^M \frac{1}{(D^2 + m^2 \Delta_T^2)^2}$ (`eq:beta_0`). -/
noncomputable def beta0 (M : ℕ) (Δ_T D : ℝ) : ℝ :=
  ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2

/-- Discrete weighted fourth-power inverse distance sum
$\beta_1 = \sum_{m=-M}^M \frac{m^2}{(D^2 + m^2 \Delta_T^2)^2}$ (`eq:beta_1`). -/
noncomputable def beta1 (M : ℕ) (Δ_T D : ℝ) : ℝ :=
  ∑ m ∈ ulaIndexSet M, (m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2

/-- Discrete second-power inverse distance sum
$\beta_2 = \sum_{m=-M}^M \frac{1}{D^2 + m^2 \Delta_T^2}$ (`eq:beta_2`). -/
noncomputable def beta2 (M : ℕ) (Δ_T D : ℝ) : ℝ :=
  ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2)

/-- Discrete sixth-power inverse distance sum
$\beta_3 = \sum_{m=-M}^M \frac{1}{(D^2 + m^2 \Delta_T^2)^3}$ (`eq:beta_3`). -/
noncomputable def beta3 (M : ℕ) (Δ_T D : ℝ) : ℝ :=
  ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 3

/-- Discrete weighted sixth-power inverse distance sum
$\beta_4 = \sum_{m=-M}^M \frac{m^2}{(D^2 + m^2 \Delta_T^2)^3}$ (`eq:beta_4`). -/
noncomputable def beta4 (M : ℕ) (Δ_T D : ℝ) : ℝ :=
  ∑ m ∈ ulaIndexSet M, (m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 3

lemma beta0_def (M : ℕ) (Δ_T D : ℝ) :
    beta0 M Δ_T D = ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2 := by rfl

lemma beta1_def (M : ℕ) (Δ_T D : ℝ) :
    beta1 M Δ_T D = ∑ m ∈ ulaIndexSet M, (m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 2 := by
  rfl

lemma beta2_def (M : ℕ) (Δ_T D : ℝ) :
    beta2 M Δ_T D = ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) := by rfl

lemma beta3_def (M : ℕ) (Δ_T D : ℝ) :
    beta3 M Δ_T D = ∑ m ∈ ulaIndexSet M, 1 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 3 := by rfl

lemma beta4_def (M : ℕ) (Δ_T D : ℝ) :
    beta4 M Δ_T D = ∑ m ∈ ulaIndexSet M, (m : ℝ) ^ 2 / (D ^ 2 + (m : ℝ) ^ 2 * Δ_T ^ 2) ^ 3 := by
  rfl

/-- Normalized half-aperture ratio $\epsilon = \frac{M \Delta_T}{D}$. -/
noncomputable def apertureRatio (M : ℕ) (Δ_T D : ℝ) : ℝ :=
  (M : ℝ) * Δ_T / D

lemma apertureRatio_def (M : ℕ) (Δ_T D : ℝ) :
    apertureRatio M Δ_T D = (M : ℝ) * Δ_T / D := by rfl

end Papers.arxiv_2311_18334

end
