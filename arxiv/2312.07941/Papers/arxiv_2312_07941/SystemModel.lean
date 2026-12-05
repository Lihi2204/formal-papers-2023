module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Qiang Li, Ju Liu,
   "An efficient algorithm for multiuser sum-rate maximization of large-scale active RIS-aided
   MIMO system", arXiv:2312.07941 (v1), https://arxiv.org/abs/2312.07941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_07941/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Section 2: Active RIS-Aided Multiuser MISO Downlink System Model

This module formalizes Section 2 ("System Model", Equations (1)–(3)) of Qian Zhang, Mingjie Shao,
Qiang Li, and Ju Liu, *"An efficient algorithm for multiuser sum-rate maximization of large-scale
active RIS-aided MIMO system"* (`arXiv:2312.07941v1`).

## Main declarations

* `Papers.arxiv_2312_07941.l2Norm`, `Papers.arxiv_2312_07941.l2NormSq`: Euclidean `ℓ₂` norm and
  squared `ℓ₂` norm of complex vectors via `EuclideanSpace ℂ (Fin d)`.
* `Papers.arxiv_2312_07941.effectiveChannel`: Combined downlink channel
  `h_k = \bar{h}_k + G^H Φ^H f_k` satisfying `h_k^H = \bar{h}_k^H + f_k^H Φ G`.
* `Papers.arxiv_2312_07941.signalPower`, `Papers.arxiv_2312_07941.interferencePlusNoise`,
  `Papers.arxiv_2312_07941.totalReceivedPower`, `Papers.arxiv_2312_07941.sinr`: Desired signal
  power, interference-plus-noise power, total received power, and `SINR_k` at user `k`.
* `Papers.arxiv_2312_07941.userRate`, `Papers.arxiv_2312_07941.negSumRateObjective`:
  Achievable user rate `R_k(w, ϕ) = log₂(1 + SINR_k)` (Equation (1)) and negative sum-rate
  minimization objective `f(w, ϕ) = -∑_{k=1}^K R_k(w, ϕ)` (Equation (2a)).
* `Papers.arxiv_2312_07941.bsConstraintSet`, `Papers.arxiv_2312_07941.perAntennaConstraintSet`,
  `Papers.arxiv_2312_07941.risConstraintSet`, `Papers.arxiv_2312_07941.brConstraintSet`,
  `Papers.arxiv_2312_07941.feasibleSet`: Feasibility sets `C_BS` (Equation (2b)), per-antenna
  power constraint (Equation (3)), `C_RIS` (Equation (2c)), `C_BR` (Equation (2d)), and their joint
  feasible region.
-/

@[expose] public section

namespace Papers.arxiv_2312_07941

open Matrix Complex
open scoped BigOperators Matrix

/-! ## Euclidean norm and Hermitian inner product on complex vectors -/

/-- The Euclidean `ℓ₂` norm `‖v‖₂` of a complex vector `v ∈ ℂ^d`, defined via the canonical
`EuclideanSpace ℂ (Fin d)` carrier. -/
noncomputable def l2Norm {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖

/-- The squared Euclidean `ℓ₂` norm `‖v‖₂² = ∑ i, ‖v i‖²` of a complex vector `v ∈ ℂ^d`. -/
noncomputable def l2NormSq {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ ^ 2

theorem l2Norm_def {d : ℕ} (v : Fin d → ℂ) :
    l2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ := rfl

theorem l2NormSq_def {d : ℕ} (v : Fin d → ℂ) :
    l2NormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ ^ 2 := rfl

@[simp, grind =]
theorem l2Norm_sq {d : ℕ} (v : Fin d → ℂ) : (l2Norm v) ^ 2 = l2NormSq v := rfl

@[grind =]
theorem l2NormSq_eq_sum {d : ℕ} (v : Fin d → ℂ) :
    l2NormSq v = ∑ i : Fin d, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)

@[simp]
theorem l2Norm_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ l2Norm v :=
  norm_nonneg _

@[simp]
theorem l2NormSq_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ l2NormSq v :=
  sq_nonneg _

@[grind =]
theorem l2Norm_eq_sqrt_l2NormSq {d : ℕ} (v : Fin d → ℂ) :
    l2Norm v = √(l2NormSq v) := by
  rw [l2Norm_def, l2NormSq_eq_sum]
  exact EuclideanSpace.norm_eq (WithLp.toLp 2 v)

@[simp, grind =]
theorem l2Norm_zero {d : ℕ} : l2Norm (0 : Fin d → ℂ) = 0 := by
  simp [l2Norm]

@[simp, grind =]
theorem l2NormSq_zero {d : ℕ} : l2NormSq (0 : Fin d → ℂ) = 0 := by
  simp [l2NormSq]

@[simp]
theorem l2NormSq_neg {d : ℕ} (v : Fin d → ℂ) : l2NormSq (-v) = l2NormSq v := by
  simp [l2NormSq_eq_sum]

@[simp]
theorem l2Norm_neg {d : ℕ} (v : Fin d → ℂ) : l2Norm (-v) = l2Norm v := by
  rw [l2Norm_eq_sqrt_l2NormSq, l2Norm_eq_sqrt_l2NormSq, l2NormSq_neg]

theorem l2Norm_sub_comm {d : ℕ} (x y : Fin d → ℂ) :
    l2Norm (x - y) = l2Norm (y - x) := by
  rw [← neg_sub, l2Norm_neg]

theorem l2NormSq_sub_comm {d : ℕ} (x y : Fin d → ℂ) :
    l2NormSq (x - y) = l2NormSq (y - x) := by
  rw [← neg_sub, l2NormSq_neg]

@[simp]
theorem l2Norm_eq_zero_iff {d : ℕ} {v : Fin d → ℂ} :
    l2Norm v = 0 ↔ v = 0 := by
  simp [l2Norm]

@[simp]
theorem l2NormSq_eq_zero_iff {d : ℕ} {v : Fin d → ℂ} :
    l2NormSq v = 0 ↔ v = 0 := by
  simp [l2NormSq]

@[simp]
theorem l2NormSq_star {d : ℕ} (v : Fin d → ℂ) :
    l2NormSq (star v) = l2NormSq v := by
  simp [l2NormSq_eq_sum]

/-- For a complex vector `v`, `v^H v = (‖v‖₂² : ℂ)`. -/
theorem dotProduct_star_self_eq_ofReal {d : ℕ} (v : Fin d → ℂ) :
    star v ⬝ᵥ v = (l2NormSq v : ℂ) := by
  rw [l2NormSq_eq_sum, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [Complex.star_def] using Complex.conj_mul' (v i)

/-- For a complex vector `v`, the Hermitian self-inner product `v^H v` has real part `‖v‖₂²`. -/
theorem dotProduct_star_self_re {d : ℕ} (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = l2NormSq v := by
  rw [dotProduct_star_self_eq_ofReal, Complex.ofReal_re]

/-- For a complex vector `v`, the Hermitian self-inner product `v^H v` has zero imaginary part. -/
private theorem dotProduct_star_self_im {d : ℕ} (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).im = 0 := by
  rw [dotProduct_star_self_eq_ofReal, Complex.ofReal_im]

/-- Complex polarization identity for a single complex scalar:
`‖z - w‖² = ‖z‖² - 2 Re(z^* w) + ‖w‖²`. -/
theorem norm_sub_sq_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star z * w).re + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Vector polarization identity:
`‖x - y‖₂² = ‖x‖₂² - 2 Re(x^H y) + ‖y‖₂²`. -/
theorem l2NormSq_sub {d : ℕ} (x y : Fin d → ℂ) :
    l2NormSq (x - y) = l2NormSq x - 2 * (star x ⬝ᵥ y).re + l2NormSq y := by
  simp only [l2NormSq_eq_sum, Pi.sub_apply, dotProduct, Pi.star_apply, Complex.re_sum,
    Finset.mul_sum]
  calc
    ∑ i : Fin d, ‖x i - y i‖ ^ 2
      = ∑ i : Fin d, (‖x i‖ ^ 2 - 2 * (star (x i) * y i).re + ‖y i‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact norm_sub_sq_complex (x i) (y i)
    _ = (∑ i : Fin d, ‖x i‖ ^ 2) - (∑ i : Fin d, 2 * (star (x i) * y i).re) +
          (∑ i : Fin d, ‖y i‖ ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ## Section 2: Active RIS-aided multiuser MISO downlink system model -/

/-- The effective downlink channel `h_k ∈ ℂ^M` from the BS to user `k`:
`h_k = \bar{h}_k + G^H Φ^H f_k`, where `Φ = Diag(ϕ)` (Section 2, line 108). -/
def effectiveChannel {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) : Fin M → ℂ :=
  hbar_k + Gᴴ *ᵥ ((Matrix.diagonal ϕ)ᴴ *ᵥ f_k)

theorem effectiveChannel_def {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) :
    effectiveChannel hbar_k f_k G ϕ = hbar_k + Gᴴ *ᵥ ((Matrix.diagonal ϕ)ᴴ *ᵥ f_k) := rfl

/-- The conjugate transpose row vector `h_k^H = \bar{h}_k^H + f_k^H Φ G` (Section 2, line 108). -/
@[simp, grind =]
theorem star_effectiveChannel {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) :
    star (effectiveChannel hbar_k f_k G ϕ) =
      star hbar_k + (star f_k ᵥ* Matrix.diagonal ϕ) ᵥ* G := by
  simp [effectiveChannel, Matrix.star_mulVec]

/-- Inner product of the effective channel with a precoding vector `w_i`:
`h_k^H w_i = \bar{h}_k^H w_i + (f_k^H Φ) (G w_i)`. -/
theorem effectiveChannel_inner {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) (w_i : Fin M → ℂ) :
    star (effectiveChannel hbar_k f_k G ϕ) ⬝ᵥ w_i =
      star hbar_k ⬝ᵥ w_i + (star f_k ᵥ* Matrix.diagonal ϕ) ⬝ᵥ (G *ᵥ w_i) := by
  rw [star_effectiveChannel, add_dotProduct, ← Matrix.dotProduct_mulVec]

/-- Useful desired signal power `|h_k^H w_k|²` at user `k`. -/
noncomputable def signalPower {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w_k : Fin M → ℂ) (ϕ : Fin N → ℂ) : ℝ :=
  ‖star (effectiveChannel hbar_k f_k G ϕ) ⬝ᵥ w_k‖ ^ 2

theorem signalPower_def {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w_k : Fin M → ℂ) (ϕ : Fin N → ℂ) :
    signalPower hbar_k f_k G w_k ϕ = ‖star (effectiveChannel hbar_k f_k G ϕ) ⬝ᵥ w_k‖ ^ 2 := rfl

@[simp]
theorem signalPower_nonneg {M N : ℕ} (hbar_k : Fin M → ℂ) (f_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w_k : Fin M → ℂ) (ϕ : Fin N → ℂ) :
    0 ≤ signalPower hbar_k f_k G w_k ϕ :=
  sq_nonneg _

/-- Multiuser interference plus active-RIS amplified noise and user thermal noise at user `k`:
`∑_{i ≠ k} |h_k^H w_i|² + ‖f_k^H Φ‖₂² σ_v² + σ_k²` (denominator of `SINR_k`, line 106). -/
noncomputable def interferencePlusNoise {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2) +
    l2NormSq (star (f k) ᵥ* Matrix.diagonal ϕ) * σv ^ 2 + (σ k) ^ 2

theorem interferencePlusNoise_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    interferencePlusNoise hbar f G σv σ w ϕ k =
      (∑ i ∈ Finset.univ.erase k, ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2) +
        l2NormSq (star (f k) ᵥ* Matrix.diagonal ϕ) * σv ^ 2 + (σ k) ^ 2 := rfl

@[simp]
theorem interferencePlusNoise_nonneg {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    0 ≤ interferencePlusNoise hbar f G σv σ w ϕ k := by
  unfold interferencePlusNoise
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ l2NormSq (star (f k) ᵥ* Matrix.diagonal ϕ) * σv ^ 2 :=
    mul_nonneg (l2NormSq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ (σ k) ^ 2 := sq_nonneg _
  linarith

theorem interferencePlusNoise_pos {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    0 < interferencePlusNoise hbar f G σv σ w ϕ k := by
  unfold interferencePlusNoise
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ l2NormSq (star (f k) ᵥ* Matrix.diagonal ϕ) * σv ^ 2 :=
    mul_nonneg (l2NormSq_nonneg _) (sq_nonneg _)
  have h3 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
  linarith

/-- Total received power plus noise at user `k`:
`∑_{i=1}^K |h_k^H w_i|² + ‖f_k^H Φ‖₂² σ_v² + σ_k²` (lines 168–169 and 195). -/
noncomputable def totalReceivedPower {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) : ℝ :=
  (∑ i : Fin K, ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2) +
    l2NormSq (star (f k) ᵥ* Matrix.diagonal ϕ) * σv ^ 2 + (σ k) ^ 2

theorem totalReceivedPower_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    totalReceivedPower hbar f G σv σ w ϕ k =
      (∑ i : Fin K, ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2) +
        l2NormSq (star (f k) ᵥ* Matrix.diagonal ϕ) * σv ^ 2 + (σ k) ^ 2 := rfl

/-- Decomposition of total received power into desired signal power plus interference-and-noise. -/
theorem totalReceivedPower_eq_signalPower_add_interferencePlusNoise {M N K : ℕ}
    (hbar : Fin K → Fin M → ℂ) (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σv : ℝ) (σ : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    totalReceivedPower hbar f G σv σ w ϕ k =
      signalPower (hbar k) (f k) G (w k) ϕ + interferencePlusNoise hbar f G σv σ w ϕ k := by
  unfold totalReceivedPower signalPower interferencePlusNoise
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  ring

@[simp]
theorem totalReceivedPower_nonneg {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    0 ≤ totalReceivedPower hbar f G σv σ w ϕ k := by
  rw [totalReceivedPower_eq_signalPower_add_interferencePlusNoise]
  exact add_nonneg (signalPower_nonneg _ _ _ _ _) (interferencePlusNoise_nonneg _ _ _ _ _ _ _ _)

theorem totalReceivedPower_pos {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    0 < totalReceivedPower hbar f G σv σ w ϕ k := by
  rw [totalReceivedPower_eq_signalPower_add_interferencePlusNoise]
  have h1 := signalPower_nonneg (hbar k) (f k) G (w k) ϕ
  have h2 := interferencePlusNoise_pos hbar f G σv σ w ϕ k hσ
  linarith

/-- Signal-to-interference-plus-noise ratio `SINR_k` of user `k` (Section 2, line 106). -/
noncomputable def sinr {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) : ℝ :=
  signalPower (hbar k) (f k) G (w k) ϕ / interferencePlusNoise hbar f G σv σ w ϕ k

theorem sinr_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    sinr hbar f G σv σ w ϕ k =
      signalPower (hbar k) (f k) G (w k) ϕ / interferencePlusNoise hbar f G σv σ w ϕ k := rfl

@[simp]
theorem sinr_nonneg {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    0 ≤ sinr hbar f G σv σ w ϕ k :=
  div_nonneg (signalPower_nonneg _ _ _ _ _) (interferencePlusNoise_nonneg _ _ _ _ _ _ _ _)

theorem one_add_sinr_pos {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    0 < 1 + sinr hbar f G σv σ w ϕ k := by
  have h := sinr_nonneg hbar f G σv σ w ϕ k
  linarith

theorem one_add_sinr_eq_div {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    1 + sinr hbar f G σv σ w ϕ k =
      totalReceivedPower hbar f G σv σ w ϕ k / interferencePlusNoise hbar f G σv σ w ϕ k := by
  have hI : interferencePlusNoise hbar f G σv σ w ϕ k ≠ 0 :=
    (interferencePlusNoise_pos hbar f G σv σ w ϕ k hσ).ne'
  rw [sinr_def, totalReceivedPower_eq_signalPower_add_interferencePlusNoise,
    one_add_div hI, add_comm]

/-- Achievable downlink rate `R_k(w, ϕ) = log₂(1 + SINR_k)` of user `k` (Equation (1)). -/
noncomputable def userRate {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sinr hbar f G σv σ w ϕ k)

theorem userRate_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    userRate hbar f G σv σ w ϕ k = Real.logb 2 (1 + sinr hbar f G σv σ w ϕ k) := rfl

@[simp]
theorem userRate_nonneg {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    0 ≤ userRate hbar f G σv σ w ϕ k := by
  unfold userRate
  exact Real.logb_nonneg (by norm_num) (by linarith [sinr_nonneg hbar f G σv σ w ϕ k])

/-- The negative multiuser sum-rate minimization objective `f(w, ϕ) = -∑_{k=1}^K R_k(w, ϕ)`
(Equation (2a)). -/
noncomputable def negSumRateObjective {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) : ℝ :=
  - ∑ k : Fin K, userRate hbar f G σv σ w ϕ k

theorem negSumRateObjective_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) :
    negSumRateObjective hbar f G σv σ w ϕ =
      - ∑ k : Fin K, userRate hbar f G σv σ w ϕ k := rfl

/-! ## Feasibility constraint sets `C_BS`, `C_RIS`, and `C_BR` (Equations (2b)–(2d) and (3)) -/

/-- The base-station total transmission power constraint set
`C_BS = {w | ∑_{k=1}^K ‖w_k‖₂² ≤ P_B}` (Equation (2b)). -/
def bsConstraintSet {M K : ℕ} (PB : ℝ) : Set (Fin K → Fin M → ℂ) :=
  {w | ∑ k : Fin K, l2NormSq (w k) ≤ PB}

@[simp, grind =]
theorem mem_bsConstraintSet_iff {M K : ℕ} {PB : ℝ} {w : Fin K → Fin M → ℂ} :
    w ∈ bsConstraintSet PB ↔ ∑ k : Fin K, l2NormSq (w k) ≤ PB := Iff.rfl

/-- The `m`-th row `\bar{w}_m = (w_{1,m}, …, w_{K,m})` of `(w_1, …, w_K)` corresponding to
antenna `m` across all `K` users (Section 2, line 126). -/
def perAntennaRow {M K : ℕ} (w : Fin K → Fin M → ℂ) (m : Fin M) : Fin K → ℂ :=
  fun k => w k m

@[simp, grind =]
theorem perAntennaRow_apply {M K : ℕ} (w : Fin K → Fin M → ℂ) (m : Fin M) (k : Fin K) :
    perAntennaRow w m k = w k m := rfl

/-- Total power across users equals total power across antennas:
`∑_{m=1}^M ‖\bar{w}_m‖₂² = ∑_{k=1}^K ‖w_k‖₂²`. -/
theorem sum_l2NormSq_perAntennaRow {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    ∑ m : Fin M, l2NormSq (perAntennaRow w m) = ∑ k : Fin K, l2NormSq (w k) := by
  simp only [l2NormSq_eq_sum, perAntennaRow_apply]
  exact Finset.sum_comm

/-- The per-antenna BS power constraint set
`{w | ∀ m, ‖\bar{w}_m‖₂² ≤ P_B / M}` (Equation (3)). -/
def perAntennaConstraintSet {M K : ℕ} (PB : ℝ) : Set (Fin K → Fin M → ℂ) :=
  {w | ∀ m : Fin M, l2NormSq (perAntennaRow w m) ≤ PB / (M : ℝ)}

@[simp, grind =]
theorem mem_perAntennaConstraintSet_iff {M K : ℕ} {PB : ℝ} {w : Fin K → Fin M → ℂ} :
    w ∈ perAntennaConstraintSet PB ↔
      ∀ m : Fin M, l2NormSq (perAntennaRow w m) ≤ PB / (M : ℝ) := Iff.rfl

/-- When `M > 0`, any precoder satisfying the per-antenna power constraint (Equation (3)) also
satisfies the total BS power constraint `C_BS` (Equation (2b)). -/
theorem perAntennaConstraintSet_subset_bsConstraintSet {M K : ℕ} (PB : ℝ) (hM : 0 < M) :
    perAntennaConstraintSet (K := K) PB ⊆ bsConstraintSet (M := M) PB := by
  intro w hw
  rw [mem_bsConstraintSet_iff, ← sum_l2NormSq_perAntennaRow]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  calc
    ∑ m : Fin M, l2NormSq (perAntennaRow w m)
      ≤ ∑ _m : Fin M, (PB / (M : ℝ)) := Finset.sum_le_sum fun m _ => hw m
    _ = (M : ℝ) * (PB / (M : ℝ)) := by simp
    _ = PB := mul_div_cancel₀ PB hM_ne

/-- The elementwise active-RIS reflection gain constraint set
`C_RIS = {ϕ | ∀ n, |ϕ_n| ≤ η_n}` (Equation (2c)). -/
def risConstraintSet {N : ℕ} (η : Fin N → ℝ) : Set (Fin N → ℂ) :=
  {ϕ | ∀ n : Fin N, ‖ϕ n‖ ≤ η n}

@[simp, grind =]
theorem mem_risConstraintSet_iff {N : ℕ} {η : Fin N → ℝ} {ϕ : Fin N → ℂ} :
    ϕ ∈ risConstraintSet η ↔ ∀ n : Fin N, ‖ϕ n‖ ≤ η n := Iff.rfl

/-- The active-RIS reflected power budget constraint set
`C_BR = {(w, ϕ) | ∑_{k=1}^K ‖Φ G w_k‖₂² + ‖ϕ‖₂² σ_v² ≤ P_A}` (Equation (2d)). -/
def brConstraintSet {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv PA : ℝ) :
    Set ((Fin K → Fin M → ℂ) × (Fin N → ℂ)) :=
  {p | (∑ k : Fin K, l2NormSq (Matrix.diagonal p.2 *ᵥ (G *ᵥ p.1 k))) +
    l2NormSq p.2 * σv ^ 2 ≤ PA}

@[simp, grind =]
theorem mem_brConstraintSet_iff {M N K : ℕ} {G : Matrix (Fin N) (Fin M) ℂ}
    {σv PA : ℝ} {w : Fin K → Fin M → ℂ} {ϕ : Fin N → ℂ} :
    (w, ϕ) ∈ brConstraintSet G σv PA ↔
      (∑ k : Fin K, l2NormSq (Matrix.diagonal ϕ *ᵥ (G *ᵥ w k))) +
        l2NormSq ϕ * σv ^ 2 ≤ PA := Iff.rfl

/-- The joint feasible set `{(w, ϕ) | w ∈ C_BS ∧ ϕ ∈ C_RIS ∧ (w, ϕ) ∈ C_BR}` of Problem (2). -/
def feasibleSet {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv PB PA : ℝ)
    (η : Fin N → ℝ) : Set ((Fin K → Fin M → ℂ) × (Fin N → ℂ)) :=
  {p | p.1 ∈ bsConstraintSet PB ∧ p.2 ∈ risConstraintSet η ∧ p ∈ brConstraintSet G σv PA}

@[simp, grind =]
theorem mem_feasibleSet_iff {M N K : ℕ} {G : Matrix (Fin N) (Fin M) ℂ}
    {σv PB PA : ℝ} {η : Fin N → ℝ} {w : Fin K → Fin M → ℂ} {ϕ : Fin N → ℂ} :
    (w, ϕ) ∈ feasibleSet G σv PB PA η ↔
      w ∈ bsConstraintSet PB ∧ ϕ ∈ risConstraintSet η ∧ (w, ϕ) ∈ brConstraintSet G σv PA := Iff.rfl

end Papers.arxiv_2312_07941
