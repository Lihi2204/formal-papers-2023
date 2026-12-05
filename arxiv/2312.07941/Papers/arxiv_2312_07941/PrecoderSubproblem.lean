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

public import Papers.arxiv_2312_07941.RisSubproblem

/-!
# Section 3.2: The Precoding `w`-Subproblem and Projections `Π_{C_BS}` & `Π_{C_BR}`

This module formalizes the BS precoding `w`-subproblem (Equation (9), lines 265–277) and the
projections `\tilde{w}_BS = Π_{C_BS}(w)` and `\tilde{w}_BR = Π_{C_BR}(w)` (Equation (11),
lines 286–305) of Qian Zhang, Mingjie Shao, Qiang Li, and Ju Liu, *"An efficient algorithm for
multiuser sum-rate maximization of large-scale active RIS-aided MIMO system"*
(`arXiv:2312.07941v1`).

## Main declarations

* `Papers.arxiv_2312_07941.precoderNormSq`, `Papers.arxiv_2312_07941.precoderNorm`:
  Squared Euclidean norm `‖w‖₂² = ∑_{k=1}^K ‖w_k‖₂²` and norm `‖w‖₂` on `(ℂ^M)^K`.
* `Papers.arxiv_2312_07941.precoderAMatrix`, `Papers.arxiv_2312_07941.precoderPsiMatrix`,
  `Papers.arxiv_2312_07941.residualRisPower`, `Papers.arxiv_2312_07941.precoderBVec`,
  `Papers.arxiv_2312_07941.precoderBVecPrinted`: Matrices `A`, `Ψ`, residual power `P`, and
  linear vectors `b_k` of Equation (9) (lines 275–276).
* `Papers.arxiv_2312_07941.mem_brConstraintSet_iff_sum_quadForm_precoderPsiMatrix`,
  `Papers.arxiv_2312_07941.wmmseObjective_sub_zero_w_eq_precoderQuadObjective`,
  `Papers.arxiv_2312_07941.errata_precoderBVecPrinted_counterexample`: Exact reformulation of
  the `w`-subproblem (Equation (9)) and counterexample for the conjugate typo in `b_k`.
* `Papers.arxiv_2312_07941.projBs`, `Papers.arxiv_2312_07941.projBs_mem_bsConstraintSet`,
  `Papers.arxiv_2312_07941.isMinOn_projBs`, `Papers.arxiv_2312_07941.projBs_unique`:
  Closed-form projection onto the BS power ball `C_BS` (lines 294–297) and strict uniqueness.
* `Papers.arxiv_2312_07941.projBrWWithNu`, `Papers.arxiv_2312_07941.projBrWEnergy`,
  `Papers.arxiv_2312_07941.continuousOn_projBrWEnergy`,
  `Papers.arxiv_2312_07941.existsUnique_projBrWNu_of_gt`,
  `Papers.arxiv_2312_07941.projBrWNu`, `Papers.arxiv_2312_07941.projBrW`,
  `Papers.arxiv_2312_07941.projBrW_mem`,
  `Papers.arxiv_2312_07941.precoderNormSq_sub_projBrW_le`,
  `Papers.arxiv_2312_07941.isMinOn_projBrW`, `Papers.arxiv_2312_07941.projBrW_unique`:
  Semi-closed-form projection onto the active-RIS ellipsoid `C_BR` (lines 298–304), existence
  and uniqueness of the Lagrange multiplier `ν > 0`, global optimality, and strict uniqueness.
-/

@[expose] public section

namespace Papers.arxiv_2312_07941

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ## Stacked precoder norm on `(ℂ^M)^K` -/

/-- Squared Euclidean norm `‖w‖₂² = ∑_{k=1}^K ‖w_k‖₂²` of a multiuser precoder
`w = (w_1, …, w_K) ∈ (ℂ^M)^K`. -/
noncomputable def precoderNormSq {M K : ℕ} (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, l2NormSq (w k)

/-- Euclidean norm `‖w‖₂ = √(∑_{k=1}^K ‖w_k‖₂²)` of a multiuser precoder `w`. -/
noncomputable def precoderNorm {M K : ℕ} (w : Fin K → Fin M → ℂ) : ℝ :=
  √(precoderNormSq w)

theorem precoderNormSq_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    precoderNormSq w = ∑ k : Fin K, l2NormSq (w k) := rfl

theorem precoderNorm_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    precoderNorm w = √(precoderNormSq w) := rfl

@[simp, grind =]
theorem precoderNormSq_zero {M K : ℕ} : precoderNormSq (0 : Fin K → Fin M → ℂ) = 0 := by
  simp [precoderNormSq]

@[simp]
theorem precoderNormSq_nonneg {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    0 ≤ precoderNormSq w :=
  Finset.sum_nonneg fun k _ => l2NormSq_nonneg (w k)

@[simp]
theorem precoderNorm_nonneg {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    0 ≤ precoderNorm w :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem precoderNorm_sq {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    (precoderNorm w) ^ 2 = precoderNormSq w :=
  Real.sq_sqrt (precoderNormSq_nonneg w)

@[simp]
theorem precoderNormSq_eq_zero_iff {M K : ℕ} {w : Fin K → Fin M → ℂ} :
    precoderNormSq w = 0 ↔ w = 0 := by
  rw [precoderNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => l2NormSq_nonneg (w k))]
  simp only [Finset.mem_univ, true_implies, l2NormSq_eq_zero_iff]
  exact ⟨fun h => funext h, fun h k => by rw [h]; rfl⟩

theorem precoderNormSq_smul {M K : ℕ} (c : ℝ) (w : Fin K → Fin M → ℂ) :
    precoderNormSq (fun k => (c : ℂ) • w k) = c ^ 2 * precoderNormSq w := by
  simp only [precoderNormSq_def, l2NormSq_eq_sum, Pi.smul_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-! ## Matrices `A`, `Ψ`, residual power `P`, and linear vectors `b_k` (Equation (9)) -/

/-- The matrix `A = ∑_{k=1}^K ρ_k |u_k|² h_k h_k^H` of the `w`-subproblem
(Section 3.2, line 275). -/
noncomputable def precoderAMatrix {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K, ((ρ k * ‖u k‖ ^ 2 : ℝ) : ℂ) •
    Matrix.vecMulVec (effectiveChannel (hbar k) (f k) G ϕ)
      (star (effectiveChannel (hbar k) (f k) G ϕ))

theorem precoderAMatrix_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    precoderAMatrix hbar f G ϕ u ρ =
      ∑ k : Fin K, ((ρ k * ‖u k‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (effectiveChannel (hbar k) (f k) G ϕ)
          (star (effectiveChannel (hbar k) (f k) G ϕ)) := rfl

theorem posSemidef_precoderAMatrix {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 ≤ ρ k) :
    (precoderAMatrix hbar f G ϕ u ρ).PosSemidef := by
  rw [precoderAMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul
    (ofReal_nonneg_complex (mul_nonneg (hρ k) (sq_nonneg _)))

theorem isHermitian_precoderAMatrix {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 ≤ ρ k) :
    (precoderAMatrix hbar f G ϕ u ρ).IsHermitian :=
  (posSemidef_precoderAMatrix hbar f G ϕ u ρ hρ).isHermitian

/-- The active-RIS reflection coupling matrix `Ψ = G^H Φ^H Φ G` (Section 3.2, line 276). -/
def precoderPsiMatrix {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Gᴴ * (Matrix.diagonal ϕ)ᴴ * Matrix.diagonal ϕ * G

theorem precoderPsiMatrix_def {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) :
    precoderPsiMatrix G ϕ = Gᴴ * (Matrix.diagonal ϕ)ᴴ * Matrix.diagonal ϕ * G := rfl

theorem precoderPsiMatrix_eq_conjTranspose_mul_self {M N : ℕ}
    (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ) :
    precoderPsiMatrix G ϕ = (Matrix.diagonal ϕ * G)ᴴ * (Matrix.diagonal ϕ * G) := by
  rw [precoderPsiMatrix_def, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem posSemidef_precoderPsiMatrix {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (ϕ : Fin N → ℂ) :
    (precoderPsiMatrix G ϕ).PosSemidef := by
  rw [precoderPsiMatrix_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal ϕ * G)

theorem isHermitian_precoderPsiMatrix {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (ϕ : Fin N → ℂ) :
    (precoderPsiMatrix G ϕ).IsHermitian :=
  (posSemidef_precoderPsiMatrix G ϕ).isHermitian

/-- For any vector `v ∈ ℂ^M`, `v^H Ψ v = ‖Φ G v‖₂²`. -/
@[simp, grind =]
theorem quadForm_precoderPsiMatrix_re {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (ϕ : Fin N → ℂ) (v : Fin M → ℂ) :
    (star v ⬝ᵥ (precoderPsiMatrix G ϕ *ᵥ v)).re =
      l2NormSq (Matrix.diagonal ϕ *ᵥ (G *ᵥ v)) := by
  rw [precoderPsiMatrix_eq_conjTranspose_mul_self, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.mulVec_mulVec,
    dotProduct_star_self_re]

/-- The residual active-RIS power budget `P = P_A - ‖ϕ‖₂² σ_v²` (Section 3.2, line 275). -/
noncomputable def residualRisPower {N : ℕ} (PA σv : ℝ) (ϕ : Fin N → ℂ) : ℝ :=
  PA - l2NormSq ϕ * σv ^ 2

theorem residualRisPower_def {N : ℕ} (PA σv : ℝ) (ϕ : Fin N → ℂ) :
    residualRisPower PA σv ϕ = PA - l2NormSq ϕ * σv ^ 2 := rfl

/-- Equivalence of the active-RIS reflected power constraint `C_BR` (Equation (2d)) with
`∑_{k=1}^K w_k^H Ψ w_k ≤ P` (Equation (9), line 272). -/
theorem mem_brConstraintSet_iff_sum_quadForm_precoderPsiMatrix {M N K : ℕ}
    {G : Matrix (Fin N) (Fin M) ℂ} {σv PA : ℝ}
    {w : Fin K → Fin M → ℂ} {ϕ : Fin N → ℂ} :
    (w, ϕ) ∈ brConstraintSet G σv PA ↔
      ∑ k : Fin K, (star (w k) ⬝ᵥ (precoderPsiMatrix G ϕ *ᵥ w k)).re ≤
        residualRisPower PA σv ϕ := by
  rw [mem_brConstraintSet_iff, residualRisPower_def]
  simp only [quadForm_precoderPsiMatrix_re]
  exact le_sub_iff_add_le.symm

/-- The linear vector `b_k = ρ_k u_k h_k` for user `k` in Equation (9), satisfying
`b_k^H w_k = ρ_k u_k^* h_k^H w_k` (repairing the extra conjugate star printed in line 275). -/
def precoderBVec {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (k : Fin K) : Fin M → ℂ :=
  ((ρ k : ℂ) * u k) • effectiveChannel (hbar k) (f k) G ϕ

theorem precoderBVec_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (k : Fin K) :
    precoderBVec hbar f G ϕ u ρ k =
      ((ρ k : ℂ) * u k) • effectiveChannel (hbar k) (f k) G ϕ := rfl

/-- The literal printed expression `b_k = ρ_k u_k^* h_k` from line 275 of `arXiv:2312.07941v1`,
whose conjugate transpose is `b_k^H = ρ_k u_k h_k^H` rather than `ρ_k u_k^* h_k^H`. -/
def precoderBVecPrinted {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (k : Fin K) : Fin M → ℂ :=
  ((ρ k : ℂ) * star (u k)) • effectiveChannel (hbar k) (f k) G ϕ

/-- The quadratic objective `∑_{k=1}^K w_k^H A w_k - ∑_{k=1}^K Re(2 b_k^H w_k)` of the
`w`-subproblem (Equation (9), line 270). -/
noncomputable def precoderQuadObjective {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b w : Fin K → Fin M → ℂ) : ℝ :=
  (∑ k : Fin K, (star (w k) ⬝ᵥ (A *ᵥ w k)).re) -
    ∑ k : Fin K, (2 * (star (b k) ⬝ᵥ w k)).re

theorem precoderQuadObjective_def {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b w : Fin K → Fin M → ℂ) :
    precoderQuadObjective A b w =
      (∑ k : Fin K, (star (w k) ⬝ᵥ (A *ᵥ w k)).re) -
        ∑ k : Fin K, (2 * (star (b k) ⬝ᵥ w k)).re := rfl

/-- Exact algebraic equivalence between the `w`-dependent variation of the WMMSE objective
`g(w, ϕ, u, ρ) - g(0, ϕ, u, ρ)` and the quadratic objective of Equation (9) (line 270) when
`b_k = precoderBVec hbar f G ϕ u ρ k = ρ_k u_k h_k`. -/
theorem wmmseObjective_sub_zero_w_eq_precoderQuadObjective {M N K : ℕ}
    (hbar : Fin K → Fin M → ℂ) (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σv : ℝ) (σ : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    wmmseObjective hbar f G σv σ w ϕ u ρ -
        wmmseObjective hbar f G σv σ 0 ϕ u ρ =
      precoderQuadObjective (precoderAMatrix hbar f G ϕ u ρ)
        (precoderBVec hbar f G ϕ u ρ) w := by
  have hA_quad : ∑ i : Fin K, (star (w i) ⬝ᵥ
      (precoderAMatrix hbar f G ϕ u ρ *ᵥ w i)).re =
      ∑ k : Fin K, ρ k * ‖u k‖ ^ 2 *
        ∑ i : Fin K, ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2 := by
    calc
      ∑ i : Fin K, (star (w i) ⬝ᵥ (precoderAMatrix hbar f G ϕ u ρ *ᵥ w i)).re
        = ∑ i : Fin K, ∑ k : Fin K,
            ρ k * ‖u k‖ ^ 2 *
              ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [precoderAMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ofReal_mul_re_complex,
            vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
            star_dotProduct_star (w i) (effectiveChannel (hbar k) (f k) G ϕ),
            Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      _ = ∑ k : Fin K, ρ k * ‖u k‖ ^ 2 *
            ∑ i : Fin K, ‖star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w i‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have hb_lin : ∀ k : Fin K,
      (2 * (star (precoderBVec hbar f G ϕ u ρ k) ⬝ᵥ w k)).re =
        2 * ρ k * (star (u k) * (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re := by
    intro k
    rw [precoderBVec_def, star_smul, smul_dotProduct, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [wmmseObjective_def, wmmseObjective_def, ← Finset.sum_sub_distrib,
    precoderQuadObjective_def, hA_quad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb_lin k, wmmseAuxF_def, wmmseAuxF_def, totalReceivedPower_def, totalReceivedPower_def]
  simp only [Pi.zero_apply, dotProduct_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, mul_zero,
    Complex.zero_re, sub_zero]
  ring

/-- Concrete counterexample on genuine system parameters (`M = N = K = 1`, `\bar{h}_1 = 1`,
`f_1 = 0`, `G = 0`, `w_1 = i`, `ϕ_1 = 0`, `u_1 = i / 2`, `ρ_1 = 1`, `σ_v = 1`, `σ_1 = 1`)
showing that with `b_k = ρ_k u_k^* h_k` as printed in line 275, `b_k^H w_k = ρ_k u_k h_k^H w_k`
has the opposite sign in its real part compared to `ρ_k u_k^* h_k^H w_k`. -/
theorem errata_precoderBVecPrinted_counterexample :
    let hbar : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ => 0
    let G : Matrix (Fin 1) (Fin 1) ℂ := 0
    let w : Fin 1 → Fin 1 → ℂ := fun _ _ => Complex.I
    let ϕ : Fin 1 → ℂ := fun _ => 0
    let u : Fin 1 → ℂ := fun _ => Complex.I / 2
    let ρ : Fin 1 → ℝ := fun _ => 1
    wmmseObjective hbar f G 1 (fun _ => 1) w ϕ u ρ -
        wmmseObjective hbar f G 1 (fun _ => 1) 0 ϕ u ρ ≠
      precoderQuadObjective (precoderAMatrix hbar f G ϕ u ρ)
        (precoderBVecPrinted hbar f G ϕ u ρ) w := by
  intro hbar f G w ϕ u ρ
  rw [wmmseObjective_sub_zero_w_eq_precoderQuadObjective]
  intro heq
  have hdiff : precoderQuadObjective (precoderAMatrix hbar f G ϕ u ρ)
        (precoderBVec hbar f G ϕ u ρ) w -
      precoderQuadObjective (precoderAMatrix hbar f G ϕ u ρ)
        (precoderBVecPrinted hbar f G ϕ u ρ) w = -2 := by
    simp [precoderQuadObjective, precoderBVec, precoderBVecPrinted, effectiveChannel_def,
      dotProduct, hbar, f, G, w, ϕ, u, ρ]
    norm_num
  linarith

/-! ## Projection `\tilde{w}_BS = Π_{C_BS}(w)` onto the BS power ball (lines 294–297) -/

/-- Closed-form projection `\tilde{w}_BS = Π_{C_BS}(w)` onto the BS total power ball
`C_BS = {w | ∑_{k=1}^K ‖w_k‖₂² ≤ P_B}` (Section 3.2, lines 294–297):
`[\tilde{w}_BS]_k = w_k` if `‖w‖₂² ≤ P_B`, and `(√P_B / ‖w‖₂) w_k` otherwise. -/
noncomputable def projBs {M K : ℕ} (w : Fin K → Fin M → ℂ) (PB : ℝ) :
    Fin K → Fin M → ℂ :=
  if precoderNormSq w ≤ PB then w
  else fun k => ((√PB / precoderNorm w : ℝ) : ℂ) • w k

theorem projBs_of_le {M K : ℕ} (w : Fin K → Fin M → ℂ) (PB : ℝ)
    (hle : precoderNormSq w ≤ PB) :
    projBs w PB = w := by
  unfold projBs
  simp [hle]

theorem projBs_of_gt {M K : ℕ} (w : Fin K → Fin M → ℂ) (PB : ℝ)
    (hgt : PB < precoderNormSq w) (k : Fin K) :
    projBs w PB k = ((√PB / precoderNorm w : ℝ) : ℂ) • w k := by
  unfold projBs
  simp [not_le.mpr hgt]

/-- In the active branch `‖w‖₂² > P_B ≥ 0`, `‖\tilde{w}_BS‖₂² = P_B`. -/
theorem precoderNormSq_projBs_of_gt {M K : ℕ} (w : Fin K → Fin M → ℂ) {PB : ℝ}
    (hPB : 0 ≤ PB) (hgt : PB < precoderNormSq w) :
    precoderNormSq (projBs w PB) = PB := by
  have h1 : projBs w PB = fun k => ((√PB / precoderNorm w : ℝ) : ℂ) • w k := by
    ext k m
    rw [projBs_of_gt w PB hgt k]
  rw [h1, precoderNormSq_smul, div_pow, Real.sq_sqrt hPB,
    precoderNorm_sq, div_mul_cancel₀ _ (lt_of_le_of_lt hPB hgt).ne']

/-- When `P_B ≥ 0`, `\tilde{w}_BS = projBs w PB` belongs to `C_BS`. -/
theorem projBs_mem_bsConstraintSet {M K : ℕ} (w : Fin K → Fin M → ℂ) {PB : ℝ}
    (hPB : 0 ≤ PB) :
    projBs w PB ∈ bsConstraintSet PB := by
  rw [mem_bsConstraintSet_iff, ← precoderNormSq_def]
  by_cases hle : precoderNormSq w ≤ PB
  · rw [projBs_of_le w PB hle]
    exact hle
  · rw [precoderNormSq_projBs_of_gt w hPB (lt_of_not_ge hle)]

/-- Variational optimality of `projBs`: for every `v ∈ C_BS` (with `P_B ≥ 0`),
`‖\tilde{w}_BS - w‖₂² + ‖v - \tilde{w}_BS‖₂² ≤ ‖v - w‖₂²`. -/
theorem precoderNormSq_sub_projBs_le {M K : ℕ} (w : Fin K → Fin M → ℂ) {PB : ℝ}
    (hPB : 0 ≤ PB) {v : Fin K → Fin M → ℂ} (hv : v ∈ bsConstraintSet PB) :
    precoderNormSq (projBs w PB - w) + precoderNormSq (v - projBs w PB) ≤
      precoderNormSq (v - w) := by
  by_cases hle : precoderNormSq w ≤ PB
  · rw [projBs_of_le w PB hle, sub_self, precoderNormSq_zero, zero_add]
  · have hgt : PB < precoderNormSq w := lt_of_not_ge hle
    have hnorm_pos : 0 < precoderNorm w := Real.sqrt_pos.mpr (lt_of_le_of_lt hPB hgt)
    have hPB_lt_norm : √PB < precoderNorm w :=
      Real.sqrt_lt_sqrt hPB hgt
    by_cases hPB0 : PB = 0
    · subst hPB0
      have hv0 : v = 0 := by
        have hv_le : precoderNormSq v ≤ 0 := hv
        have hv_eq : precoderNormSq v = 0 :=
          le_antisymm hv_le (precoderNormSq_nonneg v)
        exact precoderNormSq_eq_zero_iff.mp hv_eq
      have hproj0 : projBs w 0 = 0 := by
        ext k m
        rw [projBs_of_gt w 0 hgt k]
        simp
      rw [hv0, hproj0, sub_zero, precoderNormSq_zero, add_zero]
    · have hPB_pos : 0 < PB := lt_of_le_of_ne hPB (Ne.symm hPB0)
      have hsqrt_pos : 0 < √PB := Real.sqrt_pos.mpr hPB_pos
      set γ : ℝ := (precoderNorm w - √PB) / √PB
      have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hPB_lt_norm) hsqrt_pos
      set w_hat := projBs w PB
      have hw_eq : ∀ k : Fin K, w k - w_hat k = (γ : ℂ) • w_hat k := by
        intro k
        have hhat : w_hat k = ((√PB / precoderNorm w : ℝ) : ℂ) • w k :=
          projBs_of_gt w PB hgt k
        ext m
        rw [Pi.sub_apply, Pi.smul_apply, hhat, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        dsimp [γ]
        have h1 : precoderNorm w ≠ 0 := hnorm_pos.ne'
        have h2 : √PB ≠ 0 := hsqrt_pos.ne'
        push_cast
        field_simp [h1, h2]
      have hhat_norm : precoderNormSq w_hat = PB :=
        precoderNormSq_projBs_of_gt w hPB hgt
      have hv_norm : precoderNormSq v ≤ PB := hv
      rw [precoderNormSq_def (v - w)]
      have hsum : ∑ k : Fin K, l2NormSq ((v - w) k) =
          precoderNormSq (w_hat - w) + precoderNormSq (v - w_hat) +
            ∑ k : Fin K, (-2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re) := by
        simp only [precoderNormSq_def, Pi.sub_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdecomp : v k - w k = (v k - w_hat k) - (w k - w_hat k) := by abel
        rw [hdecomp, l2NormSq_sub (v k - w_hat k) (w k - w_hat k),
          l2NormSq_sub_comm (w_hat k) (w k)]
        ring
      rw [hsum]
      suffices hinner : 0 ≤ ∑ k : Fin K,
          (-2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re) by linarith
      have hinner_ge : γ * (precoderNormSq w_hat - precoderNormSq v) ≤
          ∑ k : Fin K, (-2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re) := by
        rw [precoderNormSq_def, precoderNormSq_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hw_eq k, dotProduct_smul, smul_eq_mul, ofReal_mul_re_complex]
        have hpol := l2NormSq_sub (v k) (w_hat k)
        have hsub : (star (v k - w_hat k) ⬝ᵥ w_hat k).re =
            (star (v k) ⬝ᵥ w_hat k).re - l2NormSq (w_hat k) := by
          rw [star_sub, sub_dotProduct, Complex.sub_re, dotProduct_star_self_re]
        have hsq : 0 ≤ l2NormSq (v k - w_hat k) := l2NormSq_nonneg _
        nlinarith
      have hdiff_nonneg : 0 ≤ γ * (precoderNormSq w_hat - precoderNormSq v) :=
        mul_nonneg hγ_pos.le (by linarith)
      linarith

/-- Global metric projection optimality of `\tilde{w}_BS = projBs w PB` onto `C_BS`
(lines 291–297). -/
theorem isMinOn_projBs {M K : ℕ} (w : Fin K → Fin M → ℂ) {PB : ℝ} (hPB : 0 ≤ PB) :
    IsMinOn (fun v => precoderNormSq (v - w)) (bsConstraintSet PB) (projBs w PB) := by
  rw [isMinOn_iff]
  intro v hv
  have h1 := precoderNormSq_sub_projBs_le w hPB hv
  have h2 := precoderNormSq_nonneg (v - projBs w PB)
  linarith

/-- Strict uniqueness of the BS power-ball projection `projBs w PB` (lines 291–297). -/
theorem projBs_unique {M K : ℕ} (w : Fin K → Fin M → ℂ) {PB : ℝ} (hPB : 0 ≤ PB)
    {v : Fin K → Fin M → ℂ} (hv : v ∈ bsConstraintSet PB) :
    precoderNormSq (v - w) ≤ precoderNormSq (projBs w PB - w) ↔ v = projBs w PB := by
  constructor
  · intro hle
    have h1 := precoderNormSq_sub_projBs_le w hPB hv
    have hnn := precoderNormSq_nonneg (v - projBs w PB)
    have h0 : precoderNormSq (v - projBs w PB) = 0 := by linarith
    exact sub_eq_zero.mp (precoderNormSq_eq_zero_iff.mp h0)
  · rintro rfl
    exact le_rfl

/-! ## Projection `\tilde{w}_BR = Π_{C_BR}(w)` onto the active-RIS ellipsoid (lines 298–304) -/

/-- The resolvent precoder candidate `[\tilde{w}_BR(ν)]_k = (I_M + 2 ν Ψ)⁻¹ w_k`
(Section 3.2, line 300). -/
noncomputable def projBrWWithNu {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (ν : ℝ) (k : Fin K) : Fin M → ℂ :=
  ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ)⁻¹ *ᵥ w k

theorem projBrWWithNu_def {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (ν : ℝ) (k : Fin K) :
    projBrWWithNu Ψ w ν k =
      ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ)⁻¹ *ᵥ w k := rfl

@[simp]
theorem projBrWWithNu_zero {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (k : Fin K) :
    projBrWWithNu Ψ w 0 k = w k := by
  simp [projBrWWithNu]

theorem posDef_one_add_two_smul {M : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ).PosDef := by
  have h2ν : (0 : ℂ) ≤ ((2 * ν : ℝ) : ℂ) := ofReal_nonneg_complex (by linarith)
  exact Matrix.PosDef.one.add_posSemidef (hΨ.smul h2ν)

theorem mulVec_projBrWWithNu {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {ν : ℝ} (hν : 0 ≤ ν) (k : Fin K) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ) *ᵥ
      projBrWWithNu Ψ w ν k = w k := by
  rw [projBrWWithNu_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      (isUnit_iff_isUnit_det _ |>.mp (posDef_one_add_two_smul hΨ hν).isUnit),
    Matrix.one_mulVec]

/-- The quadratic ellipsoid energy `∑_{k=1}^K [\tilde{w}_BR(ν)]_k^H Ψ [\tilde{w}_BR(ν)]_k`
(Section 3.2, line 304). -/
noncomputable def projBrWEnergy {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (ν : ℝ) : ℝ :=
  ∑ k : Fin K, (star (projBrWWithNu Ψ w ν k) ⬝ᵥ
    (Ψ *ᵥ projBrWWithNu Ψ w ν k)).re

@[simp]
theorem projBrWEnergy_zero {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    projBrWEnergy Ψ w 0 = ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re := by
  simp [projBrWEnergy]

private theorem continuousOn_sum_complex {ι : Type*} (s : Finset ι) (S : Set ℝ)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun ν => ∑ i ∈ s, f i ν) S := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem continuousOn_prod_complex {ι : Type*} (s : Finset ι) (S : Set ℝ)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun ν => ∏ i ∈ s, f i ν) S := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem continuousOn_sum_real {ι : Type*} (s : Finset ι) (S : Set ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun ν => ∑ i ∈ s, f i ν) S := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem continuousOn_matrix_det {M : ℕ} (S : Set ℝ)
    (F : ℝ → Matrix (Fin M) (Fin M) ℂ)
    (hF : ∀ i j, ContinuousOn (fun ν => F ν i j) S) :
    ContinuousOn (fun ν => (F ν).det) S := by
  have heq : (fun ν => (F ν).det) =
      fun ν => ∑ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin M, F ν (σ i) i := by
    ext ν
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuousOn_sum_complex Finset.univ S _ fun σ _ => ?_
  exact continuousOn_const.mul
    (continuousOn_prod_complex Finset.univ S (fun i ν => F ν (σ i) i) fun i _ => hF (σ i) i)

private theorem continuousOn_matrix_inv_entry {M : ℕ} (S : Set ℝ)
    (A : ℝ → Matrix (Fin M) (Fin M) ℂ)
    (hA : ∀ i j, ContinuousOn (fun ν => A ν i j) S)
    (hdet : ∀ ν ∈ S, (A ν).det ≠ 0) (i j : Fin M) :
    ContinuousOn (fun ν => (A ν)⁻¹ i j) S := by
  have hdet_inv : ContinuousOn (fun ν => ((A ν).det)⁻¹) S :=
    (continuousOn_matrix_det S A hA).inv₀ hdet
  have hadj : ContinuousOn (fun ν => (A ν).adjugate i j) S := by
    have heq : (fun ν => (A ν).adjugate i j) =
        fun ν => ((A ν).updateRow j (Pi.single i 1)).det := by
      ext ν
      exact Matrix.adjugate_apply (A ν) i j
    rw [heq]
    refine continuousOn_matrix_det S (fun ν => (A ν).updateRow j (Pi.single i 1)) fun a b => ?_
    by_cases haj : a = j
    · subst haj
      simpa [Matrix.updateRow_self] using continuousOn_const
    · simpa [Matrix.updateRow_ne haj] using hA a b
  have heq : (fun ν => (A ν)⁻¹ i j) =
      fun ν => ((A ν).det)⁻¹ * (A ν).adjugate i j := by
    ext ν
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact hdet_inv.mul hadj

/-- Continuity of the ellipsoid energy `ν ↦ projBrWEnergy Ψ w ν` on `[0, ∞)` whenever `Ψ ≽ 0`. -/
theorem continuousOn_projBrWEnergy {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) :
    ContinuousOn (projBrWEnergy Ψ w) (Set.Ici 0) := by
  have hinv_entry : ∀ i j : Fin M,
      ContinuousOn (fun ν : ℝ =>
        ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ)⁻¹ i j) (Set.Ici 0) := by
    refine continuousOn_matrix_inv_entry (Set.Ici 0)
      (fun ν => (1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ) ?_ ?_
    · intro a b
      have hcoeff : ContinuousOn (fun ν : ℝ => ((2 * ν : ℝ) : ℂ)) (Set.Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
      have h1 : (fun ν : ℝ =>
          ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ) a b) =
          fun ν : ℝ => (1 : Matrix (Fin M) (Fin M) ℂ) a b + ((2 * ν : ℝ) : ℂ) * Ψ a b := by
        ext ν
        simp
      rw [h1]
      exact continuousOn_const.add (hcoeff.mul continuousOn_const)
    · intro ν hν
      exact ((isUnit_iff_isUnit_det _).mp (posDef_one_add_two_smul hΨ hν).isUnit).ne_zero
  have hw_entry : ∀ (k : Fin K) (i : Fin M),
      ContinuousOn (fun ν : ℝ => projBrWWithNu Ψ w ν k i) (Set.Ici 0) := by
    intro k i
    have hproj_eq : (fun ν : ℝ => projBrWWithNu Ψ w ν k i) =
        fun ν : ℝ => ∑ j : Fin M,
          ((1 : Matrix (Fin M) (Fin M) ℂ) + ((2 * ν : ℝ) : ℂ) • Ψ)⁻¹ i j * w k j := by
      ext ν
      rw [projBrWWithNu_def, Matrix.mulVec, dotProduct]
    rw [hproj_eq]
    exact continuousOn_sum_complex Finset.univ (Set.Ici 0) _ fun j _ =>
      (hinv_entry i j).mul continuousOn_const
  unfold projBrWEnergy
  refine continuousOn_sum_real Finset.univ (Set.Ici 0) _ fun k _ => ?_
  refine Complex.continuous_re.comp_continuousOn ?_
  have hdot_eq : (fun ν : ℝ => star (projBrWWithNu Ψ w ν k) ⬝ᵥ (Ψ *ᵥ projBrWWithNu Ψ w ν k)) =
      fun ν : ℝ => ∑ i : Fin M,
        star (projBrWWithNu Ψ w ν k i) * ∑ j : Fin M, Ψ i j * projBrWWithNu Ψ w ν k j := by
    ext ν
    simp [dotProduct, Matrix.mulVec]
  rw [hdot_eq]
  refine continuousOn_sum_complex Finset.univ (Set.Ici 0) _ fun i _ => ?_
  refine (continuous_star.comp_continuousOn (hw_entry k i)).mul ?_
  exact continuousOn_sum_complex Finset.univ (Set.Ici 0) _ fun j _ =>
    continuousOn_const.mul (hw_entry k j)

/-- Exact energy drop identity for `projBrWEnergy`: for `0 ≤ ν₁ < ν₂`,
`(ν₂ - ν₁) (E(ν₁) - E(ν₂)) = ∑_k ((ν₁ + ν₂) u_k^H Ψ u_k + ‖u_k‖₂²)` where
`u_k = \tilde{w}_BR(ν₁)_k - \tilde{w}_BR(ν₂)_k`. -/
theorem projBrWEnergy_sub_mul_eq {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {ν₁ ν₂ : ℝ}
    (hν₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂) :
    (ν₂ - ν₁) * (projBrWEnergy Ψ w ν₁ - projBrWEnergy Ψ w ν₂) =
      ∑ k : Fin K, ((ν₁ + ν₂) *
        (star (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) ⬝ᵥ
          (Ψ *ᵥ (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k))).re +
        l2NormSq (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k)) := by
  have hν₂ : 0 ≤ ν₂ := le_trans hν₁ hlt.le
  rw [projBrWEnergy, projBrWEnergy, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set x₁ := projBrWWithNu Ψ w ν₁ k
  set x₂ := projBrWWithNu Ψ w ν₂ k
  set u := x₁ - x₂
  have h1 : x₁ + ((2 * ν₁ : ℝ) : ℂ) • (Ψ *ᵥ x₁) = w k := by
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using mulVec_projBrWWithNu hΨ w hν₁ k
  have h2 : x₂ + ((2 * ν₂ : ℝ) : ℂ) • (Ψ *ᵥ x₂) = w k := by
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using mulVec_projBrWWithNu hΨ w hν₂ k
  have hdiff : u + ((2 * ν₁ : ℝ) : ℂ) • (Ψ *ᵥ u) =
      ((2 * (ν₂ - ν₁) : ℝ) : ℂ) • (Ψ *ᵥ x₂) := by
    ext m
    have hm1 := congrFun h1 m
    have hm2 := congrFun h2 m
    have hmul : (Ψ *ᵥ u) m = (Ψ *ᵥ x₁) m - (Ψ *ᵥ x₂) m := by
      simp [u, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_ofNat] at hm1 hm2 ⊢
    rw [hmul]
    simp only [u, Pi.sub_apply]
    linear_combination hm1 - hm2
  have hdot : l2NormSq u + 2 * ν₁ * (star u ⬝ᵥ (Ψ *ᵥ u)).re =
      2 * (ν₂ - ν₁) * (star u ⬝ᵥ (Ψ *ᵥ x₂)).re := by
    have hd := congrArg (fun v => (star u ⬝ᵥ v).re) hdiff
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, dotProduct_star_self_re, ofReal_mul_re_complex, ofReal_mul_re_complex] at hd
    exact hd
  have hquad := isHermitian_quadForm_sub_re hΨ.isHermitian x₁ x₂
  have hu_dot : (star u ⬝ᵥ (Ψ *ᵥ x₂)).re =
      (star x₁ ⬝ᵥ (Ψ *ᵥ x₂)).re - (star x₂ ⬝ᵥ (Ψ *ᵥ x₂)).re := by
    rw [star_sub, sub_dotProduct, Complex.sub_re]
  nlinarith

/-- Whenever `0 ≤ ν₁ < ν₂` and `0 < projBrWEnergy Ψ w ν₂`, the ellipsoid energy strictly
decreases: `projBrWEnergy Ψ w ν₂ < projBrWEnergy Ψ w ν₁`. -/
theorem projBrWEnergy_lt_of_lt_of_pos {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {ν₁ ν₂ : ℝ}
    (hν₁ : 0 ≤ ν₁) (hlt : ν₁ < ν₂) (hpos : 0 < projBrWEnergy Ψ w ν₂) :
    projBrWEnergy Ψ w ν₂ < projBrWEnergy Ψ w ν₁ := by
  have hν₂ : 0 ≤ ν₂ := le_trans hν₁ hlt.le
  have hsub := projBrWEnergy_sub_mul_eq hΨ w hν₁ hlt
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      0 ≤ (ν₁ + ν₂) *
        (star (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) ⬝ᵥ
          (Ψ *ᵥ (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k))).re +
        l2NormSq (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) := fun k _ =>
    add_nonneg (mul_nonneg (by linarith) (hΨ.re_dotProduct_nonneg _)) (l2NormSq_nonneg _)
  have hle : projBrWEnergy Ψ w ν₂ ≤ projBrWEnergy Ψ w ν₁ := by
    have hsum_nn := Finset.sum_nonneg hterm_nn
    nlinarith
  rcases lt_or_eq_of_le hle with hstrict | heq
  · exact hstrict
  · exfalso
    have hsum0 : ∑ k : Fin K, ((ν₁ + ν₂) *
        (star (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) ⬝ᵥ
          (Ψ *ᵥ (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k))).re +
        l2NormSq (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k)) = 0 := by
      rw [← hsub, heq, sub_self, mul_zero]
    have hzero_k : ∀ k : Fin K, projBrWWithNu Ψ w ν₁ k = projBrWWithNu Ψ w ν₂ k := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
      have h1 : 0 ≤ (ν₁ + ν₂) *
          (star (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) ⬝ᵥ
            (Ψ *ᵥ (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k))).re :=
        mul_nonneg (by linarith) (hΨ.re_dotProduct_nonneg _)
      have h2 : 0 ≤ l2NormSq (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) :=
        l2NormSq_nonneg _
      have hnorm0 : l2NormSq (projBrWWithNu Ψ w ν₁ k - projBrWWithNu Ψ w ν₂ k) = 0 := by linarith
      exact sub_eq_zero.mp (l2NormSq_eq_zero_iff.mp hnorm0)
    have hΨ0 : ∀ k : Fin K, Ψ *ᵥ projBrWWithNu Ψ w ν₂ k = 0 := by
      intro k
      have h1 : projBrWWithNu Ψ w ν₁ k +
          ((2 * ν₁ : ℝ) : ℂ) • (Ψ *ᵥ projBrWWithNu Ψ w ν₁ k) = w k := by
        simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using mulVec_projBrWWithNu hΨ w hν₁ k
      have h2 : projBrWWithNu Ψ w ν₂ k +
          ((2 * ν₂ : ℝ) : ℂ) • (Ψ *ᵥ projBrWWithNu Ψ w ν₂ k) = w k := by
        simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using mulVec_projBrWWithNu hΨ w hν₂ k
      rw [hzero_k k] at h1
      have hsc : ((2 * (ν₂ - ν₁) : ℝ) : ℂ) • (Ψ *ᵥ projBrWWithNu Ψ w ν₂ k) = 0 := by
        ext m
        have hm1 := congrFun h1 m
        have hm2 := congrFun h2 m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] at hm1 hm2 ⊢
        linear_combination hm2 - hm1
      have hne : ((2 * (ν₂ - ν₁) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith)
      exact (smul_eq_zero.mp hsc).resolve_left hne
    have hE0 : projBrWEnergy Ψ w ν₂ = 0 := by
      unfold projBrWEnergy
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hΨ0 k, dotProduct_zero, Complex.zero_re]
    linarith

/-- Decay bound `projBrWEnergy Ψ w ν ≤ ‖w‖₂² / (8 ν)` for `ν > 0`, ensuring the bisection search
of line 304 brackets any positive residual budget `P > 0`. -/
theorem projBrWEnergy_le_div {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {ν : ℝ} (hν : 0 < ν) :
    projBrWEnergy Ψ w ν ≤ precoderNormSq w / (8 * ν) := by
  rw [le_div_iff₀ (by linarith), projBrWEnergy, precoderNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  set wk_hat := projBrWWithNu Ψ w ν k
  have hstat := mulVec_projBrWWithNu hΨ w hν.le k
  have h1 : wk_hat + ((2 * ν : ℝ) : ℂ) • (Ψ *ᵥ wk_hat) = w k := by
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hstat
  have hre : l2NormSq wk_hat + 2 * ν * (star wk_hat ⬝ᵥ (Ψ *ᵥ wk_hat)).re =
      (star wk_hat ⬝ᵥ w k).re := by
    have hdot := congrArg (fun x => (star wk_hat ⬝ᵥ x).re) h1
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      dotProduct_star_self_re, ofReal_mul_re_complex] at hdot
    exact hdot
  have hsq : 0 ≤ l2NormSq (w k - (2 : ℂ) • wk_hat) := l2NormSq_nonneg _
  rw [l2NormSq_sub] at hsq
  have h2norm : l2NormSq ((2 : ℂ) • wk_hat) = 4 * l2NormSq wk_hat := by
    simp only [l2NormSq_eq_sum, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
    ring
  have h2dot : (star (w k) ⬝ᵥ ((2 : ℂ) • wk_hat)).re = 2 * (star wk_hat ⬝ᵥ w k).re := by
    have hconj : (star (w k) ⬝ᵥ wk_hat).re = (star wk_hat ⬝ᵥ w k).re := by
      rw [star_dotProduct_star (w k) wk_hat, Complex.star_def, Complex.conj_re]
    rw [dotProduct_smul, smul_eq_mul, ← hconj]
    simp [Complex.mul_re]
  nlinarith

/-- Existence of a positive Lagrange multiplier `ν > 0` satisfying `projBrWEnergy Ψ w ν = P`
whenever `Ψ ≽ 0`, `P > 0`, and `∑_k w_k^H Ψ w_k > P` (Section 3.2, lines 298–304). -/
theorem exists_projBrWNu_of_gt {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P)
    (hgt : P < ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re) :
    ∃ ν : ℝ, 0 < ν ∧ projBrWEnergy Ψ w ν = P := by
  let ν_max : ℝ := (precoderNormSq w + 8 * P) / (8 * P)
  have hν_max_pos : 0 < ν_max :=
    div_pos (by linarith [precoderNormSq_nonneg w]) (by linarith)
  have hupper : projBrWEnergy Ψ w ν_max ≤ P := by
    have hdec := projBrWEnergy_le_div hΨ w hν_max_pos
    have hbound : precoderNormSq w / (8 * ν_max) ≤ P := by
      rw [div_le_iff₀ (by linarith)]
      have h8 : 8 * ν_max = (precoderNormSq w + 8 * P) / P := by
        dsimp [ν_max]
        field_simp [hP.ne']
      rw [h8, mul_div_cancel₀ _ hP.ne']
      linarith
    exact le_trans hdec hbound
  have hcont : ContinuousOn (projBrWEnergy Ψ w) (Set.Icc 0 ν_max) :=
    (continuousOn_projBrWEnergy hΨ w).mono fun x hx => hx.1
  have hP_mem : P ∈ Set.Icc (projBrWEnergy Ψ w ν_max) (projBrWEnergy Ψ w 0) := by
    rw [projBrWEnergy_zero]
    exact ⟨hupper, hgt.le⟩
  rcases intermediate_value_Icc' hν_max_pos.le hcont hP_mem with ⟨ν, hν_mem, hν_eq⟩
  have hν_pos : 0 < ν := by
    rcases lt_or_eq_of_le hν_mem.1 with hlt | rfl
    · exact hlt
    · rw [projBrWEnergy_zero] at hν_eq
      linarith
  exact ⟨ν, hν_pos, hν_eq⟩

/-- Existence and uniqueness of the positive Lagrange multiplier `ν > 0` satisfying
`projBrWEnergy Ψ w ν = P` (Section 3.2, lines 298–304). -/
theorem existsUnique_projBrWNu_of_gt {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P)
    (hgt : P < ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re) :
    ∃! ν : ℝ, 0 < ν ∧ projBrWEnergy Ψ w ν = P := by
  rcases exists_projBrWNu_of_gt hΨ w hP hgt with ⟨ν, hν_pos, hν_eq⟩
  refine ⟨ν, ⟨hν_pos, hν_eq⟩, ?_⟩
  rintro ν' ⟨hν'_pos, hν'_eq⟩
  rcases lt_trichotomy ν' ν with hlt | rfl | hgt'
  · have := projBrWEnergy_lt_of_lt_of_pos hΨ w hν'_pos.le hlt (by linarith)
    linarith
  · rfl
  · have := projBrWEnergy_lt_of_lt_of_pos hΨ w hν_pos.le hgt' (by linarith)
    linarith

/-- The canonical positive Lagrange multiplier `ν > 0` solving `projBrWEnergy Ψ w ν = P`
in the active branch of `Π_{C_BR}(w)` (Section 3.2, line 304), or `0` otherwise. -/
noncomputable def projBrWNu {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (P : ℝ) : ℝ := by
  classical
  exact if h : ∃ ν : ℝ, 0 < ν ∧ projBrWEnergy Ψ w ν = P then Classical.choose h else 0

theorem projBrWNu_spec {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P)
    (hgt : P < ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re) :
    0 < projBrWNu Ψ w P ∧ projBrWEnergy Ψ w (projBrWNu Ψ w P) = P := by
  classical
  have hex : ∃ ν : ℝ, 0 < ν ∧ projBrWEnergy Ψ w ν = P :=
    exists_projBrWNu_of_gt hΨ w hP hgt
  unfold projBrWNu
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Characterization of `projBrWNu`: any `ν > 0` satisfying `projBrWEnergy Ψ w ν = P` equals
`projBrWNu Ψ w P`. -/
theorem projBrWNu_eq_of_eq {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {P ν : ℝ} (hP : 0 < P)
    (hν_pos : 0 < ν) (hν_eq : projBrWEnergy Ψ w ν = P) :
    projBrWNu Ψ w P = ν := by
  have hgt : P < ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re := by
    have hlt := projBrWEnergy_lt_of_lt_of_pos hΨ w le_rfl hν_pos (by linarith)
    rw [projBrWEnergy_zero] at hlt
    linarith
  rcases existsUnique_projBrWNu_of_gt hΨ w hP hgt with ⟨ν0, _, huniq⟩
  have h1 := huniq (projBrWNu Ψ w P) (projBrWNu_spec hΨ w hP hgt)
  have h2 := huniq ν ⟨hν_pos, hν_eq⟩
  exact h1.trans h2.symm

/-- Strong variational optimality of `projBrWWithNu Ψ w ν`:
whenever `ν ≥ 0` and `ν (projBrWEnergy Ψ w ν - P) = 0`, for every `v` satisfying the
ellipsoid constraint `∑_{k=1}^K v_k^H Ψ v_k ≤ P`,
`‖\tilde{w}_BR(ν) - w‖₂² + ‖v - \tilde{w}_BR(ν)‖₂² ≤ ‖v - w‖₂²`. -/
theorem precoderNormSq_sub_projBrWWithNu_le {M K : ℕ}
    {Ψ : Matrix (Fin M) (Fin M) ℂ} (hΨ : Ψ.PosSemidef)
    (w : Fin K → Fin M → ℂ) {P ν : ℝ} (hν : 0 ≤ ν)
    (hcs : ν * (projBrWEnergy Ψ w ν - P) = 0)
    {v : Fin K → Fin M → ℂ}
    (hv : ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P) :
    precoderNormSq (projBrWWithNu Ψ w ν - w) +
        precoderNormSq (v - projBrWWithNu Ψ w ν) ≤
      precoderNormSq (v - w) := by
  set w_hat := projBrWWithNu Ψ w ν
  have hw_diff : ∀ k : Fin K, w k - w_hat k = ((2 * ν : ℝ) : ℂ) • (Ψ *ᵥ w_hat k) := by
    intro k
    have hstat := mulVec_projBrWWithNu hΨ w hν k
    have h1 : w_hat k + ((2 * ν : ℝ) : ℂ) • (Ψ *ᵥ w_hat k) = w k := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hstat
    exact (eq_sub_iff_add_eq'.mpr h1).symm
  have hsum : precoderNormSq (v - w) =
      precoderNormSq (w_hat - w) + precoderNormSq (v - w_hat) +
        ∑ k : Fin K, (-2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re) := by
    simp only [precoderNormSq_def, Pi.sub_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdecomp : v k - w k = (v k - w_hat k) - (w k - w_hat k) := by abel
    rw [hdecomp, l2NormSq_sub (v k - w_hat k) (w k - w_hat k),
      l2NormSq_sub_comm (w_hat k) (w k)]
    ring
  rw [hsum]
  suffices hinner : 0 ≤ ∑ k : Fin K,
      (-2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re) by linarith
  have hpointwise : ∀ k : Fin K,
      2 * ν * ((star (w_hat k) ⬝ᵥ (Ψ *ᵥ w_hat k)).re -
        (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re) ≤
        -2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re := by
    intro k
    rw [hw_diff k, dotProduct_smul, smul_eq_mul, ofReal_mul_re_complex]
    have hquad := isHermitian_quadForm_sub_re hΨ.isHermitian (v k) (w_hat k)
    have hpsd : 0 ≤ (star (v k - w_hat k) ⬝ᵥ (Ψ *ᵥ (v k - w_hat k))).re :=
      hΨ.re_dotProduct_nonneg _
    have hsub : (star (v k - w_hat k) ⬝ᵥ (Ψ *ᵥ w_hat k)).re =
        (star (v k) ⬝ᵥ (Ψ *ᵥ w_hat k)).re - (star (w_hat k) ⬝ᵥ (Ψ *ᵥ w_hat k)).re := by
      rw [star_sub, sub_dotProduct, Complex.sub_re]
    nlinarith
  have hsum_ge : 2 * ν * (projBrWEnergy Ψ w ν -
      ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re) ≤
      ∑ k : Fin K, (-2 * (star (v k - w_hat k) ⬝ᵥ (w k - w_hat k)).re) := by
    rw [projBrWEnergy, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpointwise k
  have hrew : 2 * ν * (projBrWEnergy Ψ w ν -
      ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re) =
      2 * (ν * (projBrWEnergy Ψ w ν - P)) +
        2 * ν * (P - ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re) := by ring
  rw [hrew, hcs, mul_zero, zero_add] at hsum_ge
  have hnonneg : 0 ≤ 2 * ν * (P - ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re) := by
    have : 0 ≤ P - ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re := sub_nonneg.mpr hv
    nlinarith
  linarith

/-- The canonical projection `\tilde{w}_BR = Π_{C_BR}(w)` onto the active-RIS ellipsoid
`{w | ∑_{k=1}^K w_k^H Ψ w_k ≤ P}` (Section 3.2, lines 298–304):
`[\tilde{w}_BR]_k = w_k` if `∑_{k=1}^K w_k^H Ψ w_k ≤ P`, and `(I_M + 2 ν Ψ)⁻¹ w_k` with
`ν = projBrWNu Ψ w P > 0` otherwise. -/
noncomputable def projBrW {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (P : ℝ) : Fin K → Fin M → ℂ :=
  if ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re ≤ P then w
  else projBrWWithNu Ψ w (projBrWNu Ψ w P)

theorem projBrW_of_le {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) {P : ℝ}
    (hle : ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re ≤ P) :
    projBrW Ψ w P = w := by
  unfold projBrW
  simp [hle]

theorem projBrW_of_gt {M K : ℕ} (Ψ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) {P : ℝ}
    (hgt : P < ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re) :
    projBrW Ψ w P = projBrWWithNu Ψ w (projBrWNu Ψ w P) := by
  unfold projBrW
  simp [not_le.mpr hgt]

/-- Ellipsoid feasibility of `\tilde{w}_BR = projBrW Ψ w P` whenever `Ψ ≽ 0` and `P > 0`
(lines 298–304). -/
theorem projBrW_mem {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ} (hΨ : Ψ.PosSemidef)
    (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P) :
    projBrW Ψ w P ∈
      {v : Fin K → Fin M → ℂ | ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P} := by
  by_cases hle : ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re ≤ P
  · rw [projBrW_of_le Ψ w hle]
    exact hle
  · rw [projBrW_of_gt Ψ w (lt_of_not_ge hle)]
    exact (projBrWNu_spec hΨ w hP (lt_of_not_ge hle)).2.le

/-- Strong variational inequality for `projBrW Ψ w P`: whenever `Ψ ≽ 0` and `P > 0`, for every
`v` satisfying `∑_{k=1}^K v_k^H Ψ v_k ≤ P`,
`‖\tilde{w}_BR - w‖₂² + ‖v - \tilde{w}_BR‖₂² ≤ ‖v - w‖₂²`. -/
theorem precoderNormSq_sub_projBrW_le {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P)
    {v : Fin K → Fin M → ℂ}
    (hv : ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P) :
    precoderNormSq (projBrW Ψ w P - w) + precoderNormSq (v - projBrW Ψ w P) ≤
      precoderNormSq (v - w) := by
  by_cases hle : ∑ k : Fin K, (star (w k) ⬝ᵥ (Ψ *ᵥ w k)).re ≤ P
  · rw [projBrW_of_le Ψ w hle, sub_self, precoderNormSq_zero, zero_add]
  · rw [projBrW_of_gt Ψ w (lt_of_not_ge hle)]
    rcases projBrWNu_spec hΨ w hP (lt_of_not_ge hle) with ⟨hν_pos, hν_eq⟩
    have hcs : projBrWNu Ψ w P * (projBrWEnergy Ψ w (projBrWNu Ψ w P) - P) = 0 := by
      rw [hν_eq, sub_self, mul_zero]
    exact precoderNormSq_sub_projBrWWithNu_le hΨ w hν_pos.le hcs hv

/-- Global metric projection optimality of `\tilde{w}_BR = projBrW Ψ w P` onto the active-RIS
ellipsoid `{v | ∑_{k=1}^K v_k^H Ψ v_k ≤ P}` whenever `Ψ ≽ 0` and `P > 0` (lines 298–304). -/
theorem isMinOn_projBrW {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ} (hΨ : Ψ.PosSemidef)
    (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P) :
    IsMinOn (fun v => precoderNormSq (v - w))
      {v | ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P}
      (projBrW Ψ w P) := by
  rw [isMinOn_iff]
  intro v hv
  have h1 := precoderNormSq_sub_projBrW_le hΨ w hP hv
  have h2 := precoderNormSq_nonneg (v - projBrW Ψ w P)
  linarith

/-- Strict uniqueness of the active-RIS ellipsoid projection `projBrW Ψ w P` (lines 298–304). -/
theorem projBrW_unique {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ} (hΨ : Ψ.PosSemidef)
    (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P)
    {v : Fin K → Fin M → ℂ}
    (hv : ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P) :
    precoderNormSq (v - w) ≤ precoderNormSq (projBrW Ψ w P - w) ↔ v = projBrW Ψ w P := by
  constructor
  · intro hle
    have h1 := precoderNormSq_sub_projBrW_le hΨ w hP hv
    have hnn := precoderNormSq_nonneg (v - projBrW Ψ w P)
    have h0 : precoderNormSq (v - projBrW Ψ w P) = 0 := by linarith
    exact sub_eq_zero.mp (precoderNormSq_eq_zero_iff.mp h0)
  · rintro rfl
    exact le_rfl

end Papers.arxiv_2312_07941
