module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Revealing the Impact of SIC in NOMA-ISAC", arXiv:2302.03656 (v1),
   https://arxiv.org/abs/2302.03656. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_03656/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Uplink NOMA-ISAC Signal Model, Two-Stage SIC, and MMSE-SIC Sum Rates

Formalizes the uplink NOMA-ISAC baseband signal model, two-stage successive interference
cancellation (C-SIC and S-SIC) decompositions, MMSE-SIC SINR and sum-rate chain rule under
arbitrary decoding orders, S-SIC per-slot and block-averaged communication sum rates, and
Formalization Note 1 for Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang, "Revealing the Impact of
SIC in NOMA-ISAC", `arXiv:2302.03656` (v1).

## Main declarations

* `Papers.arxiv_2302_03656.uplinkReceivedSignal`,
  `Papers.arxiv_2302_03656.targetResponseMatrix`,
  `Papers.arxiv_2302_03656.postCSICSignal`,
  `Papers.arxiv_2302_03656.postSSICSignal`: baseband received signal, multi-target response
  matrix, and post-outer-SIC residual signals.
* `Papers.arxiv_2302_03656.mmseSicSinrCSIC`,
  `Papers.arxiv_2302_03656.sumCommRateCSIC`,
  `Papers.arxiv_2302_03656.sum_logb_one_add_mmseSicSinrCSIC_eq`,
  `Papers.arxiv_2302_03656.mmseSicSinrCSICPerm`,
  `Papers.arxiv_2302_03656.sum_logb_one_add_mmseSicSinrCSIC_perm_eq`: C-SIC MMSE-SIC SINR,
  sum-rate chain rule, and decoding-order permutation invariance.
* `Papers.arxiv_2302_03656.unscaledPaperSinrCSIC`,
  `Papers.arxiv_2302_03656.unscaledPaperSinrCSIC_counterexample`: counterexample to the
  unscaled printed SINR expression in Section III-A.2 (Formalization Note 1).
* `Papers.arxiv_2302_03656.ssicSlotNoiseVar`,
  `Papers.arxiv_2302_03656.sumCommRateSSICSlot`,
  `Papers.arxiv_2302_03656.sumCommRateSSIC`: S-SIC effective slot noise variance and per-slot /
  block-averaged communication sum rates.
* `Papers.arxiv_2302_03656.csicInterfNoiseVar`,
  `Papers.arxiv_2302_03656.sensingRateCSIC`: C-SIC interference-plus-noise variance and
  sensing mutual information rate.
* `Papers.arxiv_2302_03656.im_det_one_add_posSemidef`: vanishing imaginary part of
  `det (1 + B)` for positive semidefinite complex matrices `B`.

## Source correspondence

* Section II-A & II-B in
  `SIC_ISAC.tex`: `uplinkReceivedSignal`,
  `uplinkReceivedSignal_eq_sum`, `targetResponseMatrix`, `postCSICSignal`, `postSSICSignal`.
* Section III-A.1: `csicInterfNoiseVar`, `sensingRateCSIC`.
* Section III-A.2: `mmseSicSinrCSIC`, `sumCommRateCSIC`, `sum_logb_one_add_mmseSicSinrCSIC_eq`,
  `mmseSicSinrCSICPerm`, `sum_logb_one_add_mmseSicSinrCSIC_perm_eq`.
* Section III-B.1: `ssicSlotNoiseVar`, `sumCommRateSSICSlot`,
  `sumCommRateSSIC`.

## Formalization notes

* Section III-A.2 (SINR expression preceding Eq. (7)) in `SIC_ISAC.tex`
  prints $\gamma_k^{\mathrm{c}} = \mathbf{h}_k^{\mathsf{H}}(\mathbf{I} + \sum_{i=1}^{k-1}
  p_{\mathrm{c}}\mathbf{h}_i\mathbf{h}_i^{\mathsf{H}})^{-1}\mathbf{h}_k$ without the leading
  transmit power factor $p_{\mathrm{c}}$. Without $p_{\mathrm{c}}$, the MMSE-SIC chain rule
  $\sum_{k=1}^K \log_2(1 + \gamma_k^{\mathrm{c}}) = \log_2\det(\mathbf{I} + p_{\mathrm{c}}
  \mathbf{H}\mathbf{H}^{\mathsf{H}})$ fails (`unscaledPaperSinrCSIC_counterexample`); restoring
  the leading $p_{\mathrm{c}}$ (`mmseSicSinrCSIC`) makes the identity hold unconditionally for all
  $p_{\mathrm{c}} \ge 0$ (`sum_logb_one_add_mmseSicSinrCSIC_eq`).
-/

public section

noncomputable section

open Real Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2302_03656

/-! ### Helper Spectral and Determinant Lemmas -/

private lemma posSemidef_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin n) (Fin n) ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Nonnegative real scalar multiplication preserves `Matrix.PosSemidef`. -/
lemma posSemidef_ofReal_smul {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ((r : ℂ) • A).PosSemidef := by
  have hsmul : ((r : ℂ) • A) = r • A := by ext i j; simp [Complex.real_smul]
  rw [hsmul]; exact hA.smul hr

/-- Congruence `Sᴴ * R * S` of a positive semidefinite matrix `R` is positive semidefinite. -/
lemma posSemidef_conjTranspose_mul_mul {n l : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosSemidef) (S : Matrix (Fin n) (Fin l) ℂ) :
    (Sᴴ * R * S).PosSemidef := by
  let U := (hR.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D_sqrt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i ↦ ((Real.sqrt (hR.isHermitian.eigenvalues i) : ℝ) : ℂ)
  let C : Matrix (Fin n) (Fin n) ℂ := D_sqrt * star U
  have hspec : R = U * Matrix.diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hR.isHermitian.spectral_theorem
  have hCC : Cᴴ * C = R := by
    have hD_conj : D_sqrtᴴ = D_sqrt := by
      ext i j; by_cases hij : i = j <;> simp [D_sqrt, hij, Matrix.conjTranspose_apply, eq_comm]
    have hDD : D_sqrt * D_sqrt = Matrix.diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp [D_sqrt, ← Complex.ofReal_mul, Real.mul_self_sqrt (hR.eigenvalues_nonneg i)]
      · simp [D_sqrt, hij]
    calc Cᴴ * C = (star U)ᴴ * D_sqrtᴴ * (D_sqrt * star U) := by
          simp only [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (D_sqrt * D_sqrt) * star U := by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hD_conj,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = R := by rw [hDD, ← hspec]
  have hCS : (C * S)ᴴ * (C * S) = Sᴴ * R * S := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ C S, hCC,
      ← Matrix.mul_assoc]
  rw [← hCS]
  exact Matrix.posSemidef_conjTranspose_mul_self (C * S)

private lemma posSemidef_vecMulVec_star {M : ℕ} (u : Fin M → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  let B : Matrix (Fin M) Unit ℂ := Matrix.replicateCol Unit u
  have hB : Matrix.vecMulVec u (star u) = B * Bᴴ := by
    ext i j; simp [B, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hB]; exact Matrix.posSemidef_self_mul_conjTranspose B

/-- A Hermitian quadratic form `uᴴ A u` has zero imaginary part. -/
lemma im_star_dotProduct_mulVec_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (u : Fin n → ℂ) :
    (star u ⬝ᵥ (A *ᵥ u)).im = 0 := by
  have hconj : star (star u ⬝ᵥ (A *ᵥ u)) = star u ⬝ᵥ (A *ᵥ u) := by
    calc star (star u ⬝ᵥ (A *ᵥ u))
        = ∑ i, ∑ j, u i * star (A i j) * star (u j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, star (u j) * (A j i * u i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hA.apply j i]; ring
      _ = star u ⬝ᵥ (A *ᵥ u) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma posDef_one_add_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.add hB.isHermitian) fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
  have h1 : (0 : ℂ) < star x ⬝ᵥ x := by
    rw [RCLike.pos_iff]
    refine ⟨?_, by simp [dotProduct, mul_comm]⟩
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.re_to_complex, map_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    simp only [Pi.zero_apply] at hi₀
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h1 := mul_self_nonneg (x i).re
      have h2 := mul_self_nonneg (x i).im
      linarith
    · have hne : (x i₀).re ≠ 0 ∨ (x i₀).im ≠ 0 := by
        contrapose! hi₀; exact Complex.ext hi₀.1 hi₀.2
      rcases hne with hre | him
      · have h1 := mul_self_pos.mpr hre
        have h2 := mul_self_nonneg (x i₀).im
        linarith
      · have h1 := mul_self_nonneg (x i₀).re
        have h2 := mul_self_pos.mpr him
        linarith
  exact add_pos_of_pos_of_nonneg h1 (hB.dotProduct_mulVec_nonneg x)

private lemma det_one_add_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + B).det =
      ((∏ i : Fin n, (1 + hB.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  let U := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hspec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have h1B : (1 : Matrix (Fin n) (Fin n) ℂ) + B =
      U * Matrix.diagonal (fun i ↦ ((1 + hB.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
    calc (1 : Matrix (Fin n) (Fin n) ℂ) + B
        = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues)) * star U := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul, ← hspec]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + hB.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1B, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
    Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]

/-- For positive semidefinite `B`, `1 ≤ Re det (1 + B)`. -/
lemma one_le_re_det_one_add_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) :
    1 ≤ ((1 : Matrix (Fin n) (Fin n) ℂ) + B).det.re := by
  rw [det_one_add_posSemidef hB, Complex.ofReal_re]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (by linarith [hB.eigenvalues_nonneg a]) ih

/-- For positive semidefinite `B`, `Im det (1 + B) = 0`. -/
lemma im_det_one_add_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + B).det.im = 0 := by
  rw [det_one_add_posSemidef hB, Complex.ofReal_im]

private lemma det_add_smul_vecMulVec_star {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) (c : ℝ) (u : Fin M → ℂ) :
    (A + (c : ℂ) • Matrix.vecMulVec u (star u)).det =
      A.det * ((1 + c * (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re : ℝ) : ℂ) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hrank1 : (c : ℂ) • Matrix.vecMulVec u (star u) =
      Matrix.replicateCol Unit ((c : ℂ) • u) * Matrix.replicateRow Unit (star u) := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  have him : (star u ⬝ᵥ (A⁻¹ *ᵥ u)).im = 0 :=
    im_star_dotProduct_mulVec_eq_zero hA.inv.isHermitian u
  have hquad :
      (Matrix.replicateRow Unit (star u) * A⁻¹ * Matrix.replicateCol Unit ((c : ℂ) • u)) () () =
        (c : ℂ) * (star u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrank1, Matrix.det_add_replicateCol_mul_replicateRow hunit ((c : ℂ) • u) (star u)]
  simp only [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, hquad]
  congr 1; apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im, him]

/-! ### 1. Baseband Uplink NOMA-ISAC Signal Model and Outer-Stage SIC -/

section BasebandModel

/-- Superposed baseband signal matrix $\mathbf{Y} = \mathbf{H}\mathbf{X}^{\mathsf{H}} +
\mathbf{G}^{\mathsf{H}}\mathbf{S} + \mathbf{N}^{\mathsf{H}} \in \mathbb{C}^{M \times L}$. -/
def uplinkReceivedSignal {M K L N : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    Matrix (Fin M) (Fin L) ℂ :=
  H * Xᴴ + Gᴴ * S + Noiseᴴ

/-- Definitional unfolding of `uplinkReceivedSignal`. -/
theorem uplinkReceivedSignal_def {M K L N : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    uplinkReceivedSignal H X G S Noise = H * Xᴴ + Gᴴ * S + Noiseᴴ := (rfl)

/-- Rank-one user superposition form $\mathbf{Y} = \sum_{k=1}^K \mathbf{h}_k
\mathbf{x}_k^{\mathsf{H}} + \mathbf{G}^{\mathsf{H}}\mathbf{S} + \mathbf{N}^{\mathsf{H}}$. -/
theorem uplinkReceivedSignal_eq_sum {M K L N : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    uplinkReceivedSignal H X G S Noise =
      (∑ k : Fin K, Matrix.vecMulVec (fun m ↦ H m k) (star fun l ↦ X l k)) +
        Gᴴ * S + Noiseᴴ := by
  have hsum : H * Xᴴ = ∑ k : Fin K, Matrix.vecMulVec (fun m ↦ H m k) (star fun l ↦ X l k) := by
    ext m l; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec]
  rw [uplinkReceivedSignal_def, hsum]

/-- Column-wise received vector at time slot `l`. -/
theorem uplinkReceivedSignal_col_eq {M K L N : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) (l : Fin L) :
    (fun m ↦ uplinkReceivedSignal H X G S Noise m l) =
      (∑ k : Fin K, star (X l k) • fun m ↦ H m k) +
        Gᴴ *ᵥ (fun n ↦ S n l) + (fun m ↦ star (Noise l m)) := by
  ext m; simp [uplinkReceivedSignal_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Target response matrix $\mathbf{G} = \sum_{q=1}^Q \beta_q \mathbf{a}(\theta_q)
\mathbf{b}^{\mathsf{H}}(\theta_q) \in \mathbb{C}^{N \times M}$. -/
def targetResponseMatrix {Q N M : ℕ} (β : Fin Q → ℂ) (a : Fin Q → Fin N → ℂ)
    (b : Fin Q → Fin M → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  ∑ q : Fin Q, β q • Matrix.vecMulVec (a q) (star (b q))

/-- Definitional unfolding of `targetResponseMatrix`. -/
theorem targetResponseMatrix_def {Q N M : ℕ} (β : Fin Q → ℂ) (a : Fin Q → Fin N → ℂ)
    (b : Fin Q → Fin M → ℂ) :
    targetResponseMatrix β a b = ∑ q : Fin Q, β q • Matrix.vecMulVec (a q) (star (b q)) := (rfl)

/-- Entrywise expansion of `targetResponseMatrix`. -/
@[simp, grind =]
theorem targetResponseMatrix_apply {Q N M : ℕ} (β : Fin Q → ℂ) (a : Fin Q → Fin N → ℂ)
    (b : Fin Q → Fin M → ℂ) (n : Fin N) (m : Fin M) :
    targetResponseMatrix β a b n m = ∑ q : Fin Q, β q * a q n * star (b q m) := by
  simp [targetResponseMatrix_def, Matrix.sum_apply, Matrix.vecMulVec, mul_assoc]

/-- Residual signal matrix $\mathbf{Y}_{\mathrm{c}} = \mathbf{H}\mathbf{X}^{\mathsf{H}} +
\mathbf{N}^{\mathsf{H}}$ after outer-stage sensing echo cancellation under C-SIC. -/
def postCSICSignal {M K L : ℕ} (H : Matrix (Fin M) (Fin K) ℂ) (X : Matrix (Fin L) (Fin K) ℂ)
    (Noise : Matrix (Fin L) (Fin M) ℂ) : Matrix (Fin M) (Fin L) ℂ :=
  H * Xᴴ + Noiseᴴ

/-- Definitional unfolding of `postCSICSignal`. -/
theorem postCSICSignal_def {M K L : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    postCSICSignal H X Noise = H * Xᴴ + Noiseᴴ := (rfl)

/-- Subtracting $\mathbf{G}^{\mathsf{H}}\mathbf{S}$ from `uplinkReceivedSignal` yields
`postCSICSignal`. -/
@[simp, grind =]
theorem uplinkReceivedSignal_sub_sensing {M K L N : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    uplinkReceivedSignal H X G S Noise - Gᴴ * S = postCSICSignal H X Noise := by
  simp only [uplinkReceivedSignal_def, postCSICSignal_def]; abel

/-- Residual signal matrix $\mathbf{Y}_{\mathrm{s}} = \mathbf{G}^{\mathsf{H}}\mathbf{S} +
\mathbf{N}^{\mathsf{H}}$ after outer-stage communication cancellation under S-SIC. -/
def postSSICSignal {M N L : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin N) (Fin L) ℂ)
    (Noise : Matrix (Fin L) (Fin M) ℂ) : Matrix (Fin M) (Fin L) ℂ :=
  Gᴴ * S + Noiseᴴ

/-- Definitional unfolding of `postSSICSignal`. -/
theorem postSSICSignal_def {M N L : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    postSSICSignal G S Noise = Gᴴ * S + Noiseᴴ := (rfl)

/-- Subtracting $\mathbf{H}\mathbf{X}^{\mathsf{H}}$ from `uplinkReceivedSignal` yields
`postSSICSignal`. -/
@[simp, grind =]
theorem uplinkReceivedSignal_sub_comm {M K L N : ℕ} (H : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin L) (Fin K) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) (Noise : Matrix (Fin L) (Fin M) ℂ) :
    uplinkReceivedSignal H X G S Noise - H * Xᴴ = postSSICSignal G S Noise := by
  simp only [uplinkReceivedSignal_def, postSSICSignal_def]; abel

end BasebandModel

/-! ### 2. MMSE-SIC Sum-Rate Chain Rule, Decoding-Order Invariance, and Formalization Note 1 -/

section MMSESIC

/-- Corrected MMSE-SIC SINR of communication user `k` under C-SIC:
$\gamma_k^{\mathrm{c}} = p_{\mathrm{c}} \mathbf{h}_k^{\mathsf{H}}
(\mathbf{I}_M + \sum_{i < k} p_{\mathrm{c}} \mathbf{h}_i \mathbf{h}_i^{\mathsf{H}})^{-1}
\mathbf{h}_k$. -/
noncomputable def mmseSicSinrCSIC {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    ℝ :=
  p_c * (star (fun m ↦ H m k) ⬝ᵥ
    (((1 : Matrix (Fin M) (Fin M) ℂ) + ∑ i ∈ Finset.univ.filter (· < k),
      (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i))⁻¹ *ᵥ
      fun m ↦ H m k)).re

/-- Definitional unfolding of `mmseSicSinrCSIC`. -/
theorem mmseSicSinrCSIC_def {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    mmseSicSinrCSIC p_c H k =
      p_c * (star (fun m ↦ H m k) ⬝ᵥ
        (((1 : Matrix (Fin M) (Fin M) ℂ) + ∑ i ∈ Finset.univ.filter (· < k),
          (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i))⁻¹ *ᵥ
          fun m ↦ H m k)).re := (rfl)

/-- Nonnegativity of `mmseSicSinrCSIC` for `0 ≤ p_c`. -/
theorem mmseSicSinrCSIC_nonneg {M K : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (H : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) : 0 ≤ mmseSicSinrCSIC p_c H k := by
  rw [mmseSicSinrCSIC_def]
  have hsum_psd : (∑ i ∈ Finset.univ.filter (· < k),
      (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i)).PosSemidef :=
    posSemidef_finset_sum _ fun i _ ↦ posSemidef_ofReal_smul hp (posSemidef_vecMulVec_star _)
  exact mul_nonneg hp
    ((posDef_one_add_posSemidef hsum_psd).inv.posSemidef.re_dotProduct_nonneg (fun m ↦ H m k))

/-- Instantaneous communication sum rate under C-SIC:
$\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{c}} = \log_2\det(\mathbf{I}_M +
p_{\mathrm{c}}\mathbf{H}\mathbf{H}^{\mathsf{H}})$. -/
noncomputable def sumCommRateCSIC {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re)

/-- Definitional unfolding of `sumCommRateCSIC`. -/
theorem sumCommRateCSIC_def {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) :
    sumCommRateCSIC p_c H =
      Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re) := (rfl)

/-- Zero transmit power yields zero C-SIC communication sum rate. -/
@[simp, grind =]
theorem sumCommRateCSIC_zero_power {M K : ℕ} (H : Matrix (Fin M) (Fin K) ℂ) :
    sumCommRateCSIC 0 H = 0 := by simp [sumCommRateCSIC_def]

/-- Zero channel matrix yields zero C-SIC communication sum rate. -/
@[simp, grind =]
theorem sumCommRateCSIC_zero_channel {M K : ℕ} (p_c : ℝ) :
    sumCommRateCSIC p_c (0 : Matrix (Fin M) (Fin K) ℂ) = 0 := by simp [sumCommRateCSIC_def]

/-- Nonnegativity of `sumCommRateCSIC` for `0 ≤ p_c`. -/
theorem sumCommRateCSIC_nonneg {M K : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (H : Matrix (Fin M) (Fin K) ℂ) : 0 ≤ sumCommRateCSIC p_c H := by
  rw [sumCommRateCSIC_def]
  exact Real.logb_nonneg (by norm_num) (one_le_re_det_one_add_posSemidef
    (posSemidef_ofReal_smul hp (Matrix.posSemidef_self_mul_conjTranspose H)))

/-- **MMSE-SIC Sum-Rate Chain Rule**: for `0 ≤ p_c`,
$\sum_{k=1}^K \log_2(1 + \gamma_k^{\mathrm{c}}) = \log_2\det(\mathbf{I}_M +
p_{\mathrm{c}}\mathbf{H}\mathbf{H}^{\mathsf{H}})$. -/
theorem sum_logb_one_add_mmseSicSinrCSIC_eq {M K : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (H : Matrix (Fin M) (Fin K) ℂ) :
    ∑ k : Fin K, Real.logb 2 (1 + mmseSicSinrCSIC p_c H k) = sumCommRateCSIC p_c H := by
  let partialCov (r : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
    (1 : Matrix (Fin M) (Fin M) ℂ) + ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < r),
      (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i)
  have hstep : ∀ r ≤ K, (partialCov r).det =
      ((∏ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < r),
        (1 + mmseSicSinrCSIC p_c H i) : ℝ) : ℂ) := by
    intro r
    induction r with
    | zero => intro _; simp [partialCov]
    | succ r ih =>
      intro hr
      let k : Fin K := ⟨r, Nat.lt_of_succ_le hr⟩
      have hk_not_mem : k ∉ Finset.univ.filter (fun i : Fin K ↦ i.1 < r) := by simp [k]
      have hfilter_succ : Finset.univ.filter (fun i : Fin K ↦ i.1 < r + 1) =
          insert k (Finset.univ.filter (fun i : Fin K ↦ i.1 < r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k]; omega
      have hfilter_lt : Finset.univ.filter (· < k) =
          Finset.univ.filter (fun i : Fin K ↦ i.1 < r) := by ext i; simp [Fin.lt_def, k]
      have hcov_succ : partialCov (r + 1) =
          partialCov r + (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m k) (star fun m ↦ H m k) := by
        simp only [partialCov, hfilter_succ, Finset.sum_insert hk_not_mem]; abel
      have hsum_psd : (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < r),
          (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i)).PosSemidef :=
        posSemidef_finset_sum _ fun i _ ↦ posSemidef_ofReal_smul hp (posSemidef_vecMulVec_star _)
      rw [hcov_succ, det_add_smul_vecMulVec_star (posDef_one_add_posSemidef hsum_psd) p_c _,
        ih (Nat.le_of_succ_le hr), hfilter_succ, Finset.prod_insert hk_not_mem,
        Complex.ofReal_mul, mul_comm]
      simp [mmseSicSinrCSIC_def, hfilter_lt]
  have hfull_filter : Finset.univ.filter (fun i : Fin K ↦ i.1 < K) = Finset.univ := by ext i; simp
  have hfull_cov : partialCov K = (1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ) := by
    simp only [partialCov, hfull_filter]; congr 1; ext m m'
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Finset.mul_sum]
  have hdet_full : ((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re =
      ∏ k : Fin K, (1 + mmseSicSinrCSIC p_c H k) := by
    rw [← hfull_cov, hstep K le_rfl, hfull_filter, Complex.ofReal_re]
  rw [sumCommRateCSIC_def, hdet_full, Real.logb_prod]
  intro k _; linarith [mmseSicSinrCSIC_nonneg hp H k]

/-- MMSE-SIC SINR at decoding step `k` under an arbitrary decoding order `σ : Equiv.Perm (Fin K)`,
where user `σ k` is decoded after users `σ i` (`i < k`):
$\gamma_{\sigma(k)}^{\mathrm{c}} = p_{\mathrm{c}} \mathbf{h}_{\sigma(k)}^{\mathsf{H}}
(\mathbf{I}_M + \sum_{i < k} p_{\mathrm{c}} \mathbf{h}_{\sigma(i)}
\mathbf{h}_{\sigma(i)}^{\mathsf{H}})^{-1} \mathbf{h}_{\sigma(k)}$. -/
noncomputable def mmseSicSinrCSICPerm {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ)
    (σ : Equiv.Perm (Fin K)) (k : Fin K) : ℝ :=
  mmseSicSinrCSIC p_c (H.submatrix id σ) k

/-- Definitional unfolding of `mmseSicSinrCSICPerm`. -/
theorem mmseSicSinrCSICPerm_def {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ)
    (σ : Equiv.Perm (Fin K)) (k : Fin K) :
    mmseSicSinrCSICPerm p_c H σ k =
      p_c * (star (fun m ↦ H m (σ k)) ⬝ᵥ
        (((1 : Matrix (Fin M) (Fin M) ℂ) + ∑ i ∈ Finset.univ.filter (· < k),
          (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m (σ i)) (star fun m ↦ H m (σ i)))⁻¹ *ᵥ
          fun m ↦ H m (σ k))).re := (rfl)

/-- Nonnegativity of `mmseSicSinrCSICPerm` for `0 ≤ p_c`. -/
theorem mmseSicSinrCSICPerm_nonneg {M K : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (H : Matrix (Fin M) (Fin K) ℂ) (σ : Equiv.Perm (Fin K)) (k : Fin K) :
    0 ≤ mmseSicSinrCSICPerm p_c H σ k :=
  mmseSicSinrCSIC_nonneg hp (H.submatrix id σ) k

/-- **MMSE-SIC Decoding-Order Invariance (Section III-A.2)**: for `0 ≤ p_c` and any decoding
permutation `σ : Equiv.Perm (Fin K)`,
$\sum_{k=1}^K \log_2(1 + \gamma_{\sigma(k)}^{\mathrm{c}}) =
\log_2\det(\mathbf{I}_M + p_{\mathrm{c}}\mathbf{H}\mathbf{H}^{\mathsf{H}})$. -/
theorem sum_logb_one_add_mmseSicSinrCSIC_perm_eq {M K : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (H : Matrix (Fin M) (Fin K) ℂ) (σ : Equiv.Perm (Fin K)) :
    ∑ k : Fin K, Real.logb 2 (1 + mmseSicSinrCSICPerm p_c H σ k) = sumCommRateCSIC p_c H := by
  have hgram : (H.submatrix id σ) * (H.submatrix id σ)ᴴ = H * Hᴴ := by
    ext m m'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp σ fun k ↦ H m k * star (H m' k)
  change ∑ k : Fin K, Real.logb 2 (1 + mmseSicSinrCSIC p_c (H.submatrix id σ) k) =
    sumCommRateCSIC p_c H
  rw [sum_logb_one_add_mmseSicSinrCSIC_eq hp (H.submatrix id σ),
    sumCommRateCSIC_def, sumCommRateCSIC_def, hgram]

/-- Unscaled SINR expression
$\gamma_k^{\mathrm{c,print}} = \mathbf{h}_k^{\mathsf{H}}(\mathbf{I}_M +
\sum_{i < k} p_{\mathrm{c}}\mathbf{h}_i\mathbf{h}_i^{\mathsf{H}})^{-1}\mathbf{h}_k$
as printed in `SIC_ISAC.tex` without the leading transmit power factor $p_{\mathrm{c}}$. -/
noncomputable def unscaledPaperSinrCSIC {M K : ℕ} (p_c : ℝ)
    (H : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) : ℝ :=
  (star (fun m ↦ H m k) ⬝ᵥ
    (((1 : Matrix (Fin M) (Fin M) ℂ) + ∑ i ∈ Finset.univ.filter (· < k),
      (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i))⁻¹ *ᵥ
      fun m ↦ H m k)).re

/-- Definitional unfolding of `unscaledPaperSinrCSIC`. -/
theorem unscaledPaperSinrCSIC_def {M K : ℕ} (p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    unscaledPaperSinrCSIC p_c H k =
      (star (fun m ↦ H m k) ⬝ᵥ
        (((1 : Matrix (Fin M) (Fin M) ℂ) + ∑ i ∈ Finset.univ.filter (· < k),
          (p_c : ℂ) • Matrix.vecMulVec (fun m ↦ H m i) (star fun m ↦ H m i))⁻¹ *ᵥ
          fun m ↦ H m k)).re := (rfl)

/-- **Formalization Note 1 Counterexample**: at $M = 1$, $K = 1$, $\mathbf{H} = \mathbf{I}_1$, and
$p_{\mathrm{c}} = 2$, the unscaled printed SINR formula gives
$\sum_{k=1}^1 \log_2(1 + \gamma_k^{\mathrm{c,print}}) = 1 \ne \log_2 3$. -/
theorem unscaledPaperSinrCSIC_counterexample :
    (∑ k : Fin 1, Real.logb 2 (1 + unscaledPaperSinrCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) k)) = 1 ∧
      sumCommRateCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) = Real.logb 2 3 ∧
      (∑ k : Fin 1, Real.logb 2 (1 + unscaledPaperSinrCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) k)) ≠
        sumCommRateCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h1 : (∑ k : Fin 1,
      Real.logb 2 (1 + unscaledPaperSinrCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) k)) = 1 := by
    have hsinr : unscaledPaperSinrCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = 1 := by
      simp [unscaledPaperSinrCSIC_def, dotProduct]
    simp [hsinr]; norm_num
  have h2 : sumCommRateCSIC 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) = Real.logb 2 3 := by
    rw [sumCommRateCSIC_def]; congr 1; simp [Matrix.det_unique]; norm_num
  have hne : (1 : ℝ) ≠ Real.logb 2 3 := by
    intro heq
    have hpow := congrArg (fun x : ℝ ↦ (2 : ℝ) ^ x) heq
    rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at hpow
    norm_num at hpow
  exact ⟨h1, h2, by rw [h1, h2]; exact hne⟩

end MMSESIC

/-! ### 3. S-SIC Interference Covariance and Achievable Communication Rates -/

section SSICComm

/-- Effective S-SIC interference-plus-noise variance at a slot with waveform $\mathbf{s}$:
$\varrho^2 = 1 + \lvert \mathbf{s}^{\mathsf{H}}\mathbf{R}\mathbf{s} \rvert$. -/
def ssicSlotNoiseVar {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℂ) : ℝ :=
  1 + ‖star s ⬝ᵥ (R *ᵥ s)‖

/-- Definitional unfolding of `ssicSlotNoiseVar`. -/
theorem ssicSlotNoiseVar_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℂ) :
    ssicSlotNoiseVar R s = 1 + ‖star s ⬝ᵥ (R *ᵥ s)‖ := (rfl)

/-- A zero sensing waveform leaves unit thermal noise variance `1`. -/
@[simp, grind =]
theorem ssicSlotNoiseVar_zero {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    ssicSlotNoiseVar R 0 = 1 := by simp [ssicSlotNoiseVar_def]

/-- `ssicSlotNoiseVar` is always at least `1`. -/
theorem one_le_ssicSlotNoiseVar {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℂ) :
    1 ≤ ssicSlotNoiseVar R s := by
  rw [ssicSlotNoiseVar_def]; linarith [norm_nonneg (star s ⬝ᵥ (R *ᵥ s))]

/-- Strict positivity of `ssicSlotNoiseVar`. -/
theorem ssicSlotNoiseVar_pos {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℂ) :
    0 < ssicSlotNoiseVar R s :=
  lt_of_lt_of_le zero_lt_one (one_le_ssicSlotNoiseVar R s)

/-- For Hermitian positive semidefinite `R`, `ssicSlotNoiseVar R s = 1 + Re (sᴴ R s)`. -/
theorem ssicSlotNoiseVar_eq_one_add_re {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) (s : Fin N → ℂ) :
    ssicSlotNoiseVar R s = 1 + (star s ⬝ᵥ (R *ᵥ s)).re := by
  have him : (star s ⬝ᵥ (R *ᵥ s)).im = 0 := im_star_dotProduct_mulVec_eq_zero hR.isHermitian s
  have hre : 0 ≤ (star s ⬝ᵥ (R *ᵥ s)).re := hR.re_dotProduct_nonneg s
  have hcz : star s ⬝ᵥ (R *ᵥ s) = ((star s ⬝ᵥ (R *ᵥ s)).re : ℂ) := Complex.ext rfl him
  rw [ssicSlotNoiseVar_def]
  conv_lhs => rw [hcz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]

/-- Per-slot communication sum rate under S-SIC:
$\overline{\mathcal{R}}_{\mathrm{c},l}^{\mathrm{s}} = \log_2\det(\mathbf{I}_M +
p_{\mathrm{c}} \varrho_l^{-2} \mathbf{H}\mathbf{H}^{\mathsf{H}})$. -/
noncomputable def sumCommRateSSICSlot {M N K : ℕ} (p_c : ℝ) (R : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin K) ℂ) (s : Fin N → ℂ) : ℝ :=
  Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
    ((p_c * (ssicSlotNoiseVar R s)⁻¹ : ℝ) : ℂ) • (H * Hᴴ)).det.re)

/-- Definitional unfolding of `sumCommRateSSICSlot`. -/
theorem sumCommRateSSICSlot_def {M N K : ℕ} (p_c : ℝ) (R : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin K) ℂ) (s : Fin N → ℂ) :
    sumCommRateSSICSlot p_c R H s =
      Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
        ((p_c * (ssicSlotNoiseVar R s)⁻¹ : ℝ) : ℂ) • (H * Hᴴ)).det.re) := (rfl)

/-- `sumCommRateSSICSlot` equals `sumCommRateCSIC` at SNR $p_{\mathrm{c}} / \varrho_l^2$. -/
theorem sumCommRateSSICSlot_eq_sumCommRateCSIC {M N K : ℕ} (p_c : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin M) (Fin K) ℂ) (s : Fin N → ℂ) :
    sumCommRateSSICSlot p_c R H s = sumCommRateCSIC (p_c * (ssicSlotNoiseVar R s)⁻¹) H := (rfl)

/-- Nonnegativity of `sumCommRateSSICSlot` for `0 ≤ p_c`. -/
theorem sumCommRateSSICSlot_nonneg {M N K : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (R : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin M) (Fin K) ℂ) (s : Fin N → ℂ) :
    0 ≤ sumCommRateSSICSlot p_c R H s :=
  sumCommRateCSIC_nonneg (mul_nonneg hp (inv_nonneg.mpr (ssicSlotNoiseVar_pos R s).le)) H

/-- Block-averaged communication sum rate under S-SIC:
$\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{s}} = \frac{1}{L}\sum_{l=1}^L
\overline{\mathcal{R}}_{\mathrm{c},l}^{\mathrm{s}}$. -/
noncomputable def sumCommRateSSIC {M N K L : ℕ} (p_c : ℝ) (R : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin K) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l : Fin L, sumCommRateSSICSlot p_c R H (fun n ↦ S n l)

/-- Definitional unfolding of `sumCommRateSSIC`. -/
theorem sumCommRateSSIC_def {M N K L : ℕ} (p_c : ℝ) (R : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin K) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) :
    sumCommRateSSIC p_c R H S =
      (L : ℝ)⁻¹ * ∑ l : Fin L, sumCommRateSSICSlot p_c R H (fun n ↦ S n l) := (rfl)

/-- Nonnegativity of `sumCommRateSSIC` for `0 ≤ p_c`. -/
theorem sumCommRateSSIC_nonneg {M N K L : ℕ} {p_c : ℝ} (hp : 0 ≤ p_c)
    (R : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin M) (Fin K) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) : 0 ≤ sumCommRateSSIC p_c R H S := by
  rw [sumCommRateSSIC_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun l _ ↦ sumCommRateSSICSlot_nonneg hp R H _)

end SSICComm

/-! ### 4. C-SIC Effective Noise Variance and Sensing Rate -/

section CSICSensingRate

/-- Effective C-SIC interference-plus-noise variance
$\sigma_{\mathrm{c}}^2 = 1 + p_{\mathrm{c}} \sum_{k=1}^K \alpha_k$. -/
def csicInterfNoiseVar {K : ℕ} (p_c : ℝ) (α : Fin K → ℝ) : ℝ :=
  1 + p_c * ∑ k : Fin K, α k

/-- Definitional unfolding of `csicInterfNoiseVar`. -/
theorem csicInterfNoiseVar_def {K : ℕ} (p_c : ℝ) (α : Fin K → ℝ) :
    csicInterfNoiseVar p_c α = 1 + p_c * ∑ k : Fin K, α k := (rfl)

/-- At zero communication power, `csicInterfNoiseVar` equals `1`. -/
@[simp, grind =]
theorem csicInterfNoiseVar_zero_power {K : ℕ} (α : Fin K → ℝ) :
    csicInterfNoiseVar 0 α = 1 := by simp [csicInterfNoiseVar_def]

/-- `csicInterfNoiseVar` is at least `1` when `0 ≤ p_c` and `∀ k, 0 ≤ α k`. -/
theorem one_le_csicInterfNoiseVar {K : ℕ} {p_c : ℝ} {α : Fin K → ℝ}
    (hp : 0 ≤ p_c) (hα : ∀ k, 0 ≤ α k) : 1 ≤ csicInterfNoiseVar p_c α := by
  rw [csicInterfNoiseVar_def]
  linarith [mul_nonneg hp (Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hα k)]

/-- Positivity of `csicInterfNoiseVar` for nonnegative power and path-loss gains. -/
theorem csicInterfNoiseVar_pos {K : ℕ} {p_c : ℝ} {α : Fin K → ℝ}
    (hp : 0 ≤ p_c) (hα : ∀ k, 0 ≤ α k) : 0 < csicInterfNoiseVar p_c α :=
  lt_of_lt_of_le zero_lt_one (one_le_csicInterfNoiseVar hp hα)

/-- Monotonicity of `csicInterfNoiseVar` in communication transmit power `p_c`. -/
theorem csicInterfNoiseVar_mono_power {K : ℕ} {p₁ p₂ : ℝ} {α : Fin K → ℝ}
    (hp : p₁ ≤ p₂) (hα : ∀ k, 0 ≤ α k) :
    csicInterfNoiseVar p₁ α ≤ csicInterfNoiseVar p₂ α := by
  rw [csicInterfNoiseVar_def, csicInterfNoiseVar_def]
  have hsum : 0 ≤ ∑ k : Fin K, α k := Finset.sum_nonneg fun k _ ↦ hα k
  nlinarith

/-- Achievable sensing rate (in bits per channel use) under C-SIC:
$\mathcal{R}_{\mathrm{s}}^{\mathrm{c}}(\mathbf{S}) = \frac{M}{L}\log_2\det(\mathbf{I}_L +
\sigma_{\mathrm{c}}^{-2}\mathbf{S}^{\mathsf{H}}\mathbf{R}\mathbf{S})$. -/
noncomputable def sensingRateCSIC {N L : ℕ} (M : ℕ) (σ_c_sq : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) : ℝ :=
  (M : ℝ) / (L : ℝ) *
    Real.logb 2 (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_c_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det.re)

/-- Definitional unfolding of `sensingRateCSIC`. -/
theorem sensingRateCSIC_def {N L : ℕ} (M : ℕ) (σ_c_sq : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) :
    sensingRateCSIC M σ_c_sq R S = (M : ℝ) / (L : ℝ) *
      Real.logb 2 (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_c_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det.re) := (rfl)

/-- A zero sensing waveform achieves zero sensing rate. -/
@[simp, grind =]
theorem sensingRateCSIC_zero {N L : ℕ} (M : ℕ) (σ_c_sq : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    sensingRateCSIC M σ_c_sq R (0 : Matrix (Fin N) (Fin L) ℂ) = 0 := by simp [sensingRateCSIC_def]

/-- Nonnegativity of `sensingRateCSIC` for `R.PosSemidef` and `0 < σ_c_sq`. -/
theorem sensingRateCSIC_nonneg {N L : ℕ} (M : ℕ) {σ_c_sq : ℝ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hσ : 0 < σ_c_sq)
    (S : Matrix (Fin N) (Fin L) ℂ) : 0 ≤ sensingRateCSIC M σ_c_sq R S := by
  rw [sensingRateCSIC_def, ← Complex.ofReal_inv]
  have hB : (((σ_c_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R * S)).PosSemidef :=
    posSemidef_ofReal_smul (inv_nonneg.mpr hσ.le) (posSemidef_conjTranspose_mul_mul hR S)
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg L))
    (Real.logb_nonneg (by norm_num) (one_le_re_det_one_add_posSemidef hB))

end CSICSensingRate

end Papers.arxiv_2302_03656
