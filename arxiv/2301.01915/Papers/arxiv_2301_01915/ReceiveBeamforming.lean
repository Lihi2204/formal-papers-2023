module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Jiang, Bin Lyu, Pengcheng Chen, Zhen
   Yang, "Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN", arXiv:2301.01915
   (v1), https://arxiv.org/abs/2301.01915. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2301_01915.SystemModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear MMSE Receive Beamforming Optimization (Section IV.A)

Formalizes the closed-form linear minimum mean squared error (MMSE) receive beamforming solution
and its global signal-to-noise ratio (SNR) and sum-rate optimality for problem **(P1)** from
Section IV.A of Jiang, Lyu, Chen, and Yang (`arXiv:2301.01915v1`).

## Main declarations

- `noiseCovWIT`, `noiseCovWIT_posDef`: total uplink noise covariance matrix
  `Σ_k = σ_v^2 (G_r Φ_k)(G_r Φ_k)^H + σ_r^2 I_L` at the receiving station (RS) during user `k`'s
  WIT slot and its positive definiteness.
- `re_dotProduct_noiseCovWIT_eq`: identity equating `Re(w^H Σ_k w)` to the real noise denominator
  of `snr sys u k`.
- `mmseMatrix`, `mmseMatrix_posDef`: the MMSE matrix
  `M_k = g_k g_k^H + (σ_v^2 / p_k)(G_r Φ_k)(G_r Φ_k)^H + (σ_r^2 / p_k) I_L` (`\eqref{MMSE}`) and
  its positive definiteness for `p_k > 0`.
- `mmseBeamformer`, `mmseBeamformer_proportional_inv_noiseCov`: closed-form linear MMSE receive
  beamformer `w_k^* = M_k⁻¹ g_k` (`\eqref{MMSE}`) and its Sherman–Morrison proportionality
  `w_k^* = c Σ_k⁻¹ g_k` (`c > 0`) to the MVDR / max-SNR filter.
- `snr_le_max`, `snr_mmseBeamformer_eq_max`: Hermitian positive-definite Cauchy–Schwarz upper
  bound `γ_k(w) ≤ p_k g_k^H Σ_k⁻¹ g_k` for all `w ∈ ℂ^L` and attainment by `w_k^*`.
- `mmseUpdate`, `mmseUpdate_isFeasibleP1`, `sumRate_le_sumRate_mmseUpdate`: block coordinate
  update of `w_rx` preserving **(P1)** feasibility and monotonically increasing `sumRate`.

## Source correspondence

- `final_main.tex`: Section IV.A (`\label{MMSESection}`, Eq.
  `\eqref{MMSE}`) and Section IV.D (`\label{al:ao}`, step 3).
-/

@[expose] public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate Matrix

section BeamformingDefinitions

variable {M N L K : ℕ}

/-- Total uplink noise covariance matrix
`Σ_k = σ_v^2 (G_r Φ_k)(G_r Φ_k)^H + σ_r^2 I_L ∈ ℂ^{L × L}` at the RS during user `k`'s WIT slot,
combining RIS-amplified thermal noise and RS receiver AWGN. -/
noncomputable def noiseCovWIT (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Matrix (Fin L) (Fin L) ℂ :=
  (sys.σ_v_sq : ℂ) • ((sys.G_r * risMatWIT u k) * (sys.G_r * risMatWIT u k)ᴴ) +
    (sys.σ_r_sq : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)

lemma noiseCovWIT_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    noiseCovWIT sys u k =
      (sys.σ_v_sq : ℂ) • ((sys.G_r * risMatWIT u k) * (sys.G_r * risMatWIT u k)ᴴ) +
        (sys.σ_r_sq : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := rfl

/-- Linear MMSE receive beamforming matrix
`M_k = g_k g_k^H + (σ_v^2 / p_k)(G_r Φ_k)(G_r Φ_k)^H + (σ_r^2 / p_k) I_L ∈ ℂ^{L × L}`
from `\eqref{MMSE}`. -/
noncomputable def mmseMatrix (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec (equivUplink sys u k) (star (equivUplink sys u k)) +
    ((sys.σ_v_sq / u.p k : ℝ) : ℂ) •
      ((sys.G_r * risMatWIT u k) * (sys.G_r * risMatWIT u k)ᴴ) +
    ((sys.σ_r_sq / u.p k : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)

lemma mmseMatrix_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    mmseMatrix sys u k =
      Matrix.vecMulVec (equivUplink sys u k) (star (equivUplink sys u k)) +
        ((sys.σ_v_sq / u.p k : ℝ) : ℂ) •
          ((sys.G_r * risMatWIT u k) * (sys.G_r * risMatWIT u k)ᴴ) +
        ((sys.σ_r_sq / u.p k : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := rfl

/-- Closed-form linear MMSE receive beamforming vector `w_k^* = M_k⁻¹ g_k ∈ ℂ^L` at the RS
during user `k`'s WIT slot (`\eqref{MMSE}`). -/
noncomputable def mmseBeamformer (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Fin L → ℂ :=
  (mmseMatrix sys u k)⁻¹ *ᵥ equivUplink sys u k

lemma mmseBeamformer_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    mmseBeamformer sys u k = (mmseMatrix sys u k)⁻¹ *ᵥ equivUplink sys u k := rfl

/-- Block coordinate update replacing each active user's (`p_k > 0`) receive beamformer `w_k`
with the closed-form linear MMSE beamformer `mmseBeamformer sys u k` (Algorithm 3, step 3). -/
noncomputable def mmseUpdate (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) :
    WpcnControl M N L K :=
  { u with w_rx := fun k ↦ if 0 < u.p k then mmseBeamformer sys u k else u.w_rx k }

lemma mmseUpdate_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) :
    mmseUpdate sys u =
      { u with w_rx := fun k ↦ if 0 < u.p k then mmseBeamformer sys u k else u.w_rx k } := rfl

end BeamformingDefinitions

end Papers.arxiv_2301_01915

public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate ComplexOrder Matrix

section LinearAlgebraHelpers

private lemma re_star_dotProduct_self {n : ℕ} (x : Fin n → ℂ) :
    (star x ⬝ᵥ x).re = vecNormSq x := by
  change (star x ⬝ᵥ x).re = ∑ i : Fin n, ‖x i‖ ^ 2
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma conjTranspose_mulVec_eq_star_vecMul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (w : Fin m → ℂ) :
    Aᴴ *ᵥ w = star (star w ᵥ* A) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
    Matrix.vecMul, star_sum, star_mul, star_star]

private lemma star_mulVec_of_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : Fin n → ℂ) :
    star (A *ᵥ x) = star x ᵥ* A := by
  have hconj := conjTranspose_mulVec_eq_star_vecMul Aᴴ x
  rw [Matrix.conjTranspose_conjTranspose, hA.eq] at hconj
  calc star (A *ᵥ x) = star (star (star x ᵥ* A)) := by rw [← hconj]
    _ = star x ᵥ* A := star_star _

private lemma posDef_mulVec_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (x : Fin n → ℂ) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    Matrix.one_mulVec]

private lemma vecMulVec_mulVec {n : ℕ} (x y g : Fin n → ℂ) :
    (Matrix.vecMulVec x y) *ᵥ g = (y ⬝ᵥ g) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc]
  rw [← Finset.mul_sum, mul_comm]

private lemma hermitian_dotProduct_mulVec_eq_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : Fin n → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = ((star x ⬝ᵥ (A *ᵥ x)).re : ℂ) := by
  apply Complex.ext
  · simp
  · have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
      calc star (star x ⬝ᵥ (A *ᵥ x))
          = x ⬝ᵥ star (A *ᵥ x) := by
              simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
        _ = (star x ᵥ* A) ⬝ᵥ x := by rw [star_mulVec_of_hermitian hA, dotProduct_comm]
        _ = star x ⬝ᵥ (A *ᵥ x) := (Matrix.dotProduct_mulVec (star x) A x).symm
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith

end LinearAlgebraHelpers

section ReceiveBeamformingOptimality

variable {M N L K : ℕ}

/-- The uplink noise covariance matrix `Σ_k` is Hermitian positive definite whenever `σ_r^2 > 0`
and `σ_v^2 ≥ 0`. -/
theorem noiseCovWIT_posDef (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : (noiseCovWIT sys u k).PosDef := by
  rw [noiseCovWIT_def, add_comm]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).PosSemidef := Matrix.PosDef.one.posSemidef
  have h := h1.posDef_smul_one_add_smul_mul_conjTranspose sys.hσ_r sys.hσ_v
    (sys.G_r * risMatWIT u k)
  rw [Matrix.mul_one] at h
  exact ⟨h.1, h.2⟩

/-- The real part of the quadratic form `w^H Σ_k w` equals the total noise power
`‖w^H G_r Φ_k‖^2 σ_v^2 + ‖w‖^2 σ_r^2` in the denominator of `snr`. -/
theorem re_dotProduct_noiseCovWIT_eq (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (w : Fin L → ℂ) :
    (star w ⬝ᵥ (noiseCovWIT sys u k).mulVec w).re =
      vecNormSq (star w ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
        vecNormSq w * sys.σ_r_sq := by
  set A := sys.G_r * risMatWIT u k
  have hAA : star w ⬝ᵥ ((A * Aᴴ).mulVec w) = star (star w ᵥ* A) ⬝ᵥ (star w ᵥ* A) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, conjTranspose_mulVec_eq_star_vecMul,
      dotProduct_comm]
  rw [noiseCovWIT_def]
  change (star w ⬝ᵥ (((sys.σ_v_sq : ℂ) • (A * Aᴴ) +
    (sys.σ_r_sq : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) *ᵥ w)).re = _
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hAA,
    re_star_dotProduct_self, re_star_dotProduct_self]
  ring

/-- Strict positivity of `Re(w^H Σ_k w)` for every nonzero receive beamformer `w ≠ 0`. -/
theorem re_dotProduct_noiseCovWIT_pos (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) {w : Fin L → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (noiseCovWIT sys u k).mulVec w).re := by
  rw [re_dotProduct_noiseCovWIT_eq]
  have hnorm : 0 < vecNormSq w := by
    by_contra hle; push Not at hle
    refine hw (funext fun i ↦ ?_)
    have hi : ‖w i‖ ^ 2 ≤ 0 := le_trans
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖w j‖)) (Finset.mem_univ i)) hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  have h1 : 0 ≤ vecNormSq (star w ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq :=
    mul_nonneg (vecNormSq_nonneg _) sys.hσ_v
  have h2 : 0 < vecNormSq w * sys.σ_r_sq := mul_pos hnorm sys.hσ_r
  linarith

/-- Rewrites user `k`'s SNR after updating `w_rx k` to `w` in terms of
`Σ_k = noiseCovWIT sys u k`. -/
lemma snr_update_w_rx_eq (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) (w : Fin L → ℂ) :
    snr sys { u with w_rx := Function.update u.w_rx k w } k =
      (u.p k * ‖star w ⬝ᵥ equivUplink sys u k‖ ^ 2) /
        (star w ⬝ᵥ (noiseCovWIT sys u k).mulVec w).re := by
  rw [snr_def, re_dotProduct_noiseCovWIT_eq]
  have hris : risMatWIT { u with w_rx := Function.update u.w_rx k w } k = risMatWIT u k := rfl
  have heq : equivUplink sys { u with w_rx := Function.update u.w_rx k w } k =
      equivUplink sys u k := rfl
  simp [hris, heq]

/-- Decomposition `M_k = p_k⁻¹ Σ_k + g_k g_k^H` relating the MMSE matrix to `noiseCovWIT`. -/
lemma mmseMatrix_eq_smul_noiseCovWIT_add (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    mmseMatrix sys u k =
      ((1 / u.p k : ℝ) : ℂ) • noiseCovWIT sys u k +
        Matrix.vecMulVec (equivUplink sys u k) (star (equivUplink sys u k)) := by
  rw [mmseMatrix_def, noiseCovWIT_def, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, one_div_mul_eq_div, one_div_mul_eq_div]
  abel

/-- The linear MMSE matrix `M_k` is Hermitian positive definite whenever `p_k > 0`. -/
theorem mmseMatrix_posDef (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    {k : Fin K} (hp : 0 < u.p k) : (mmseMatrix sys u k).PosDef := by
  rw [mmseMatrix_eq_smul_noiseCovWIT_add]
  have hpos : (0 : ℂ) < ((1 / u.p k : ℝ) : ℂ) := by
    rw [RCLike.pos_iff]; exact ⟨by simpa using one_div_pos.mpr hp, by simp⟩
  exact ((noiseCovWIT_posDef sys u k).smul hpos).add_vecMulVec_self_star _

/-- **Sherman–Morrison proportionality to the MVDR / max-SNR filter**: for `p_k > 0`, the linear
MMSE beamformer `w_k^* = M_k⁻¹ g_k` equals a positive real scalar multiple `c • (Σ_k⁻¹ g_k)`
with `c = p_k / (1 + p_k g_k^H Σ_k⁻¹ g_k) > 0`. -/
theorem mmseBeamformer_proportional_inv_noiseCov (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) {k : Fin K} (hp : 0 < u.p k) :
    ∃ c : ℝ, 0 < c ∧
      c = u.p k / (1 + u.p k * (star (equivUplink sys u k) ⬝ᵥ
        (noiseCovWIT sys u k)⁻¹ *ᵥ equivUplink sys u k).re) ∧
      mmseBeamformer sys u k =
        (c : ℂ) • ((noiseCovWIT sys u k)⁻¹ *ᵥ equivUplink sys u k) := by
  set cov := noiseCovWIT sys u k
  set g := equivUplink sys u k
  have hcov : cov.PosDef := noiseCovWIT_posDef sys u k
  set P : Matrix (Fin L) (Fin L) ℂ := ((1 / u.p k : ℝ) : ℂ) • cov
  have hpos : (0 : ℂ) < ((1 / u.p k : ℝ) : ℂ) := by
    rw [RCLike.pos_iff]; exact ⟨by simpa using one_div_pos.mpr hp, by simp⟩
  have hP : P.PosDef := hcov.smul hpos
  have hPinv : P⁻¹ = (u.p k : ℂ) • cov⁻¹ := by
    apply Matrix.inv_eq_right_inv; dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_cancel hp.ne', one_smul,
      Matrix.mul_nonsing_inv cov ((Matrix.isUnit_iff_isUnit_det cov).mp hcov.isUnit)]
  set q : ℝ := (star g ⬝ᵥ (cov⁻¹ *ᵥ g)).re
  have hq_nonneg : 0 ≤ q :=
    (RCLike.nonneg_iff.mp (hcov.inv.posSemidef.dotProduct_mulVec_nonneg g)).1
  have hq_eq : star g ⬝ᵥ (cov⁻¹ *ᵥ g) = (q : ℂ) :=
    hermitian_dotProduct_mulVec_eq_re hcov.inv.isHermitian g
  set denom : ℝ := 1 + u.p k * q
  have hdenom_pos : 0 < denom := by nlinarith
  set s : ℂ := star g ⬝ᵥ (P⁻¹ *ᵥ g)
  have hs_eq : s = ((u.p k * q : ℝ) : ℂ) := by
    dsimp [s]; rw [hPinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hq_eq,
      Complex.ofReal_mul]
  have h1s_eq : 1 + s = (denom : ℂ) := by rw [hs_eq]; dsimp [denom]; push_cast; ring
  have h1s_ne : 1 + s ≠ 0 := by rw [h1s_eq]; exact Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  refine ⟨u.p k / denom, div_pos hp hdenom_pos, rfl, ?_⟩
  have hSM := hP.inv_add_vecMulVec_self_star g
  have hdot : (star g ᵥ* P⁻¹) ⬝ᵥ g = s := (Matrix.dotProduct_mulVec (star g) P⁻¹ g).symm
  rw [mmseBeamformer_def, mmseMatrix_eq_smul_noiseCovWIT_add, hSM, Matrix.sub_mulVec,
    Matrix.smul_mulVec, vecMulVec_mulVec]
  change P⁻¹ *ᵥ g - (1 + s)⁻¹ • (((star g ᵥ* P⁻¹) ⬝ᵥ g) • (P⁻¹ *ᵥ g)) = _
  rw [hdot, smul_smul]
  have hcoeff : P⁻¹ *ᵥ g - ((1 + s)⁻¹ * s) • (P⁻¹ *ᵥ g) = (1 + s)⁻¹ • (P⁻¹ *ᵥ g) := by
    calc P⁻¹ *ᵥ g - ((1 + s)⁻¹ * s) • (P⁻¹ *ᵥ g)
        = (1 : ℂ) • (P⁻¹ *ᵥ g) - ((1 + s)⁻¹ * s) • (P⁻¹ *ᵥ g) := by rw [one_smul]
      _ = (1 - (1 + s)⁻¹ * s) • (P⁻¹ *ᵥ g) := (sub_smul _ _ _).symm
      _ = (1 + s)⁻¹ • (P⁻¹ *ᵥ g) := by congr 1; field_simp [h1s_ne]; ring
  rw [hcoeff, h1s_eq, hPinv, Matrix.smul_mulVec, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, inv_mul_eq_div]

/-- **Hermitian positive-definite Cauchy–Schwarz inequality** for `Σ_k = noiseCovWIT sys u k`:
`|w^H g|^2 ≤ (w^H Σ_k w) (g^H Σ_k⁻¹ g)` for all `w, g ∈ ℂ^L`. -/
theorem norm_star_dotProduct_sq_le_noiseCovWIT (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (w g : Fin L → ℂ) :
    ‖star w ⬝ᵥ g‖ ^ 2 ≤
      (star w ⬝ᵥ (noiseCovWIT sys u k).mulVec w).re *
        (star g ⬝ᵥ (noiseCovWIT sys u k)⁻¹.mulVec g).re := by
  by_cases hg : g = 0
  · subst hg; simp
  · set cov := noiseCovWIT sys u k
    have hcov : cov.PosDef := noiseCovWIT_posDef sys u k
    set q : ℝ := (star g ⬝ᵥ (cov⁻¹ *ᵥ g)).re
    have hq_pos : 0 < q := (RCLike.pos_iff.mp (hcov.inv.dotProduct_mulVec_pos hg)).1
    have hq_eq : star g ⬝ᵥ (cov⁻¹ *ᵥ g) = (q : ℂ) :=
      hermitian_dotProduct_mulVec_eq_re hcov.inv.isHermitian g
    set z : ℂ := star g ⬝ᵥ w
    set α : ℂ := z / (q : ℂ)
    set y : Fin L → ℂ := cov⁻¹ *ᵥ g
    set v : Fin L → ℂ := w - α • y
    have hstar_z : star w ⬝ᵥ g = star z := by
      simp only [z, dotProduct, Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
    have hstar_y : star y = star g ᵥ* cov⁻¹ := star_mulVec_of_hermitian hcov.inv.isHermitian g
    have hycovw : star y ⬝ᵥ (cov *ᵥ w) = z := by
      rw [hstar_y, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul cov ((Matrix.isUnit_iff_isUnit_det cov).mp hcov.isUnit),
        Matrix.vecMul_one]
    have hy_g : star y ⬝ᵥ g = (q : ℂ) := by rw [hstar_y, ← Matrix.dotProduct_mulVec]; exact hq_eq
    have hexp : star v ⬝ᵥ (cov *ᵥ v) =
        star w ⬝ᵥ (cov *ᵥ w) - α * star z - star α * z + (star α * α) * (q : ℂ) := by
      have hsv : star v = star w - star α • star y := by
        dsimp [v]; rw [star_sub, star_smul, ← Complex.star_def]
      have hcov_v : cov *ᵥ v = cov *ᵥ w - α • g := by
        dsimp [v]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hcov]
      rw [hsv, hcov_v, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hstar_z, hycovw, hy_g]
      ring
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    have hcancel :
        star w ⬝ᵥ (cov *ᵥ w) - α * star z - star α * z + (star α * α) * (q : ℂ) =
          star w ⬝ᵥ (cov *ᵥ w) - ((‖z‖ ^ 2 / q : ℝ) : ℂ) := by
      have hstar_α : star α = star z / (q : ℂ) := by simp [α]
      have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h3 : α * star z + star α * z - (star α * α) * (q : ℂ) =
          ((‖z‖ ^ 2 / q : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, ← hzz, hstar_α]; dsimp [α]; field_simp [hqC]; ring
      linear_combination -h3
    have hquad_nonneg : 0 ≤ (star v ⬝ᵥ (cov *ᵥ v)).re :=
      (RCLike.nonneg_iff.mp (hcov.posSemidef.dotProduct_mulVec_nonneg v)).1
    rw [hexp, hcancel, Complex.sub_re, Complex.ofReal_re] at hquad_nonneg
    have hdiv : ‖z‖ ^ 2 / q ≤ (star w ⬝ᵥ (cov *ᵥ w)).re := by linarith
    rw [hstar_z, norm_star]
    exact (div_le_iff₀ hq_pos).mp hdiv

/-- **Global SNR upper bound over all linear receive beamformers**: for every `w ∈ ℂ^L` and
`p_k ≥ 0`, user `k`'s SNR is bounded above by `p_k g_k^H Σ_k⁻¹ g_k`. -/
theorem snr_le_max (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    {k : Fin K} (hp : 0 ≤ u.p k) (w : Fin L → ℂ) :
    snr sys { u with w_rx := Function.update u.w_rx k w } k ≤
      u.p k * (star (equivUplink sys u k) ⬝ᵥ
        (noiseCovWIT sys u k)⁻¹ *ᵥ equivUplink sys u k).re := by
  rw [snr_update_w_rx_eq]
  set cov := noiseCovWIT sys u k
  set g := equivUplink sys u k
  have hq_nonneg : 0 ≤ (star g ⬝ᵥ (cov⁻¹ *ᵥ g)).re :=
    (RCLike.nonneg_iff.mp
      ((noiseCovWIT_posDef sys u k).inv.posSemidef.dotProduct_mulVec_nonneg g)).1
  by_cases hw : w = 0
  · subst hw
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div]
    exact mul_nonneg hp hq_nonneg
  · have hden : 0 < (star w ⬝ᵥ cov.mulVec w).re := re_dotProduct_noiseCovWIT_pos sys u k hw
    rw [div_le_iff₀ hden]
    calc u.p k * ‖star w ⬝ᵥ g‖ ^ 2
        ≤ u.p k * ((star w ⬝ᵥ cov.mulVec w).re * (star g ⬝ᵥ (cov⁻¹ *ᵥ g)).re) :=
          mul_le_mul_of_nonneg_left (norm_star_dotProduct_sq_le_noiseCovWIT sys u k w g) hp
      _ = u.p k * (star g ⬝ᵥ (cov⁻¹ *ᵥ g)).re * (star w ⬝ᵥ cov.mulVec w).re := by ring

/-- **Global SNR optimality of the linear MMSE receive beamformer**: when `p_k > 0` and
`g_k ≠ 0`, `w_k^* = mmseBeamformer sys u k` achieves the global maximum SNR
`p_k g_k^H Σ_k⁻¹ g_k`. -/
theorem snr_mmseBeamformer_eq_max (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    {k : Fin K} (hp : 0 < u.p k) (hg : equivUplink sys u k ≠ 0) :
    snr sys { u with w_rx := Function.update u.w_rx k (mmseBeamformer sys u k) } k =
      u.p k * (star (equivUplink sys u k) ⬝ᵥ
        (noiseCovWIT sys u k)⁻¹ *ᵥ equivUplink sys u k).re := by
  obtain ⟨c, hc, _, hw⟩ := mmseBeamformer_proportional_inv_noiseCov sys u hp
  set cov := noiseCovWIT sys u k
  set g := equivUplink sys u k
  set v : Fin L → ℂ := cov⁻¹ *ᵥ g
  have hcov : cov.PosDef := noiseCovWIT_posDef sys u k
  set q : ℝ := (star g ⬝ᵥ v).re
  have hq_pos : 0 < q := (RCLike.pos_iff.mp (hcov.inv.dotProduct_mulVec_pos hg)).1
  have hq_eq : star g ⬝ᵥ v = (q : ℂ) := hermitian_dotProduct_mulVec_eq_re hcov.inv.isHermitian g
  have hstar_v_g : star v ⬝ᵥ g = (q : ℂ) := by
    rw [star_mulVec_of_hermitian hcov.inv.isHermitian, ← Matrix.dotProduct_mulVec]; exact hq_eq
  rw [snr_update_w_rx_eq, hw]
  change (u.p k * ‖star ((c : ℂ) • v) ⬝ᵥ g‖ ^ 2) /
    (star ((c : ℂ) • v) ⬝ᵥ (cov *ᵥ ((c : ℂ) • v))).re = u.p k * q
  have hnum : ‖star ((c : ℂ) • v) ⬝ᵥ g‖ ^ 2 = (c * q) ^ 2 := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
      hstar_v_g, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden : (star ((c : ℂ) • v) ⬝ᵥ (cov *ᵥ ((c : ℂ) • v))).re = c ^ 2 * q := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
      posDef_mulVec_inv_mulVec hcov, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hstar_v_g, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hnum, hden]
  have hc_ne : c ≠ 0 := hc.ne'
  have hq_ne : q ≠ 0 := hq_pos.ne'
  field_simp [hc_ne, hq_ne]

/-- Updating `w_rx` via `mmseUpdate` preserves feasibility for problem **(P1)**, since none of
the constraints of **(P1)** depend on the RS receive beamformers. -/
theorem mmseUpdate_isFeasibleP1 (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) :
    IsFeasibleP1 sys (mmseUpdate sys u) :=
  hu

/-- Each user's SNR is non-decreasing under `mmseUpdate` whenever `p_k ≥ 0`. -/
theorem snr_le_snr_mmseUpdate (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (hp : 0 ≤ u.p k) :
    snr sys u k ≤ snr sys (mmseUpdate sys u) k := by
  have hupd : ∀ w : Fin L → ℂ, ∀ u' : WpcnControl M N L K,
      u'.p = u.p → u'.a_wit = u.a_wit → u'.θ_wit = u.θ_wit → u'.w_rx k = w →
      snr sys u' k = snr sys { u with w_rx := Function.update u.w_rx k w } k := by
    intro w u' hp' ha' hθ' hw'
    rw [snr_def, snr_def]
    have hris : risMatWIT u' k =
        risMatWIT { u with w_rx := Function.update u.w_rx k w } k := by
      simp [risMatWIT_def, phiWIT_def, ha', hθ']
    have heq : equivUplink sys u' k =
        equivUplink sys { u with w_rx := Function.update u.w_rx k w } k := by
      simp [equivUplink_def, hris]
    simp [hris, heq, hp', hw']
  rw [hupd ((mmseUpdate sys u).w_rx k) (mmseUpdate sys u) rfl rfl rfl rfl]
  by_cases hp_pos : 0 < u.p k
  · have hw_eq : (mmseUpdate sys u).w_rx k = mmseBeamformer sys u k := by
      simp [mmseUpdate_def, hp_pos]
    rw [hw_eq]
    by_cases hg : equivUplink sys u k = 0
    · have heq :
          equivUplink sys { u with w_rx := Function.update u.w_rx k (mmseBeamformer sys u k) } k =
            equivUplink sys u k := rfl
      rw [snr_def, snr_def, heq, hg]; simp
    · rw [hupd (u.w_rx k) u rfl rfl rfl rfl]
      exact le_trans (snr_le_max sys u hp (u.w_rx k))
        (snr_mmseBeamformer_eq_max sys u hp_pos hg).ge
  · have hw_eq : (mmseUpdate sys u).w_rx k = u.w_rx k := by
      simp [mmseUpdate_def, hp_pos]
    rw [hw_eq, ← hupd (u.w_rx k) u rfl rfl rfl rfl]

/-- Each user's achievable rate is non-decreasing under `mmseUpdate` whenever `τ_k ≥ 0` and
`p_k ≥ 0`. -/
theorem userRate_le_userRate_mmseUpdate (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (hτ : 0 ≤ u.τ k) (hp : 0 ≤ u.p k) :
    userRate sys u k ≤ userRate sys (mmseUpdate sys u) k := by
  rw [userRate_def, userRate_def]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hτ
  · linarith [snr_nonneg sys hp]
  · linarith [snr_le_snr_mmseUpdate sys hp]

/-- **Sum-rate monotonicity of the linear MMSE receive beamformer update**: for every feasible
control `u` of **(P1)**, `sumRate sys u ≤ sumRate sys (mmseUpdate sys u)`. -/
theorem sumRate_le_sumRate_mmseUpdate (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) :
    sumRate sys u ≤ sumRate sys (mmseUpdate sys u) := by
  rcases hu with ⟨_, hτ, _, _, _, _, hp, _, _⟩
  rw [sumRate_def, sumRate_def]
  exact Finset.sum_le_sum fun k _ ↦ userRate_le_userRate_mmseUpdate sys (hτ k) (hp k).1

end ReceiveBeamformingOptimality

end Papers.arxiv_2301_01915
