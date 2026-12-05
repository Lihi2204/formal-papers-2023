module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v1), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02398.BoundedTransmit

import TauCeti.Analysis.Matrix.Spectrum

/-!
# KKT Stationarity and Rank-One Beamforming Tightness for Bounded-CSI Transmit SDP

Formalization of the Lagrangian/Karush–Kuhn–Tucker (KKT) analysis of Problem **P3** (`Appendix A`,
equations `(36)`–`(37)`, `\eqref{Partial}`–`\eqref{RankOne}`) and the rank-one transmit beamforming
theorem (`Section 3.1`, Theorem 1) from Bin Lyu, Chao Zhou, Shimin Gong,
Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS Enabled Symbiotic
Radio Multicast Communications*, `arXiv:2304.02398v1` (`FINAL_VERSION.tex`), formalized under
standard Lean axioms.

## Main declarations

- **Complementary-slackness nullity bound and LMI derivative factors**:
  `rank_le_finrank_ker_of_hermTraceInner_eq_zero`, `wHatDerivLeft₁`, `wHatDerivLeft₁_def`,
  `wHatDerivLeft₂`, `wHatDerivLeft₂_def`, `trace_mul_wHatMat_derivative_sign`,
  `wHatDerivPaper`, `wHatDerivPaper_def`.
- **Lagrangian, KKT stationarity, and spectral case analysis**:
  `lagrangianP3`, `lagrangianP3_def`, `kktMatrixB`, `kktMatrixB_def`, `kktMatrixB_isHermitian`,
  `lagrangianP3_eq_const_add_hermTraceInner`, `KktStationaryP3`, `kktStationaryP3_def`,
  `eigenvalues_le_one_of_one_sub_posSemidef`, `kkt_eq_zero_of_largest_eigenvalue_lt_one`,
  `feasibleP3_ne_zero_of_pos_snr`, `kkt_rank_one_of_nullity_one`,
  `theoremOne_rank_one_of_kkt_nullity_one`.
- **Joint non-vacuity and multicast erratum witnesses**:
  `exists_theoremOne_nontrivial`, `exists_p3_unique_optimal_rank_two`.

## Source correspondence

- Section 3.1, Theorem 1 (`\label{TheoremRankOne}`, `FINAL_VERSION.tex` lines 398–407):
  `theoremOne_rank_one_of_kkt_nullity_one`, `exists_theoremOne_nontrivial`,
  `exists_p3_unique_optimal_rank_two`.
- Appendix A (`FINAL_VERSION.tex` lines 969–992, `(36)`–`(37)` `\eqref{Partial}`–`\eqref{RankOne}`):
  `rank_le_finrank_ker_of_hermTraceInner_eq_zero`, `wHatDerivLeft₁`, `wHatDerivLeft₂`,
  `trace_mul_wHatMat_derivative_sign`, `wHatDerivPaper`, `lagrangianP3`, `kktMatrixB`,
  `kktMatrixB_isHermitian`, `lagrangianP3_eq_const_add_hermTraceInner`, `KktStationaryP3`,
  `eigenvalues_le_one_of_one_sub_posSemidef`, `kkt_eq_zero_of_largest_eigenvalue_lt_one`,
  `feasibleP3_ne_zero_of_pos_snr`, `kkt_rank_one_of_nullity_one`.

## Formalization Notes

- **Section 3.1 Theorem 1 (`\label{TheoremRankOne}`, `FINAL_VERSION.tex` lines 398–401) and
  Appendix A (`FINAL_VERSION.tex` lines 973–990)**: Appendix A subtracts
  $\sum_q \mathrm{Tr}(\bm{M}_q \hat{\bm{W}}_q)$ in $\mathcal{L}$ and defines
  $\hat{\bm{M}}_q = \partial \mathrm{Tr}(\bm{M}_q \hat{\bm{W}}_q)/\partial \bm{W} =
  -(\bm{L}_{1,q}^H \bm{M}_q \bm{L}_{1,q} + \bm{L}_{2,q}^H \bm{M}_q \bm{L}_{2,q}) \preceq \bm{0}$
  (`wHatDerivPaper`), so $-\sum_q \mathrm{Tr}(\bm{M}_q \hat{\bm{W}}_q)$ contributes
  $-\sum_q \hat{\bm{M}}_q$ to $\partial\mathcal{L}/\partial\bm{W} = \bm{I}_N - \bm{B} -
  \bm{\Omega}^* = \bm{0}$ and enters $\bm{B}$ with a $+$ sign (`+ wHatDerivPaper`, matching
  line 985 and `lagrangianP3_eq_const_add_hermTraceInner`). Appendix A then rules out
  $\vartheta_{\max} > 1$ (`eigenvalues_le_one_of_one_sub_posSemidef`) and $\vartheta_{\max} < 1$
  (`kkt_eq_zero_of_largest_eigenvalue_lt_one`, `feasibleP3_ne_zero_of_pos_snr`) for the largest
  eigenvalue $\vartheta_{\max}$ of $\bm{B}$, and concludes from $\vartheta_{\max} = 1$ that
  $\ker(\bm{I}_N - \bm{B})$ is one-dimensional. This step tacitly assumes unit multiplicity
  (`dim_ℂ ker Ω* = 1`), under which `theoremOne_rank_one_of_kkt_nullity_one` proves that $\bm{W}^*$
  has rank one and solves **P2** (`exists_theoremOne_nontrivial`). For multicast ($K \ge 2$),
  $\vartheta_{\max} = 1$ can have multiplicity $\ge 2$: `exists_p3_unique_optimal_rank_two` gives a
  non-degenerate instance ($N = 2, M = 2, K = 6, Q = 1$) where **P2** is feasible yet $\bm{I}_2$ of
  rank $2$ is the unique optimal matrix of **P3**.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ComplexConjugate Matrix MatrixOrder

namespace Papers.arxiv_2304_02398

/-! ### 1. KKT Lagrangian, Spectral Case Analysis, and Rank-One Optimality under Nullity One -/

/-- Zero trace inner product `hermTraceInner Ω W = 0` for positive semidefinite complex matrices
`Ω` and `W` implies `W.rank ≤ finrank ℂ (ker Ω.mulVecLin)`. -/
theorem rank_le_finrank_ker_of_hermTraceInner_eq_zero {N : ℕ} {Ω W : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ω.PosSemidef) (hW : W.PosSemidef) (hcomp : Matrix.hermTraceInner Ω W = 0) :
    W.rank ≤ Module.finrank ℂ (LinearMap.ker Ω.mulVecLin) := by
  have hmul := (hΩ.hermTraceInner_eq_zero_iff_mul_eq_zero hW).mp hcomp
  have hle : LinearMap.range W.mulVecLin ≤ LinearMap.ker Ω.mulVecLin := by
    rintro _ ⟨x, rfl⟩; change Ω *ᵥ (W *ᵥ x) = 0; rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  rw [Matrix.rank]; exact Submodule.finrank_mono hle

/-- Cascaded RIS-link factor matrix lifting `W` into the linear part of `wHatMat`. -/
def wHatDerivLeft₁ {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (v : Fin M → ℂ) (q : Fin Q) :
    Matrix ((Fin M ⊕ Fin N) ⊕ Unit) (Fin N) ℂ :=
  let A := reflectionDiag v * ch.G
  Matrix.of <| Sum.elim (Sum.elim (fun m k ↦ A m k) (fun _ _ ↦ 0))
    (fun _ k ↦ (star (ch.gEveHat q) ᵥ* A) k)
/-- Definitional formula for `wHatDerivLeft₁`. -/
theorem wHatDerivLeft₁_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (v : Fin M → ℂ)
    (q : Fin Q) : wHatDerivLeft₁ ch v q =
      let A := reflectionDiag v * ch.G
      Matrix.of <| Sum.elim (Sum.elim (fun m k ↦ A m k) (fun _ _ ↦ 0))
        (fun _ k ↦ (star (ch.gEveHat q) ᵥ* A) k) := rfl

/-- Direct-link factor matrix lifting `W` into the linear part of `wHatMat`. -/
def wHatDerivLeft₂ {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (q : Fin Q) :
    Matrix ((Fin M ⊕ Fin N) ⊕ Unit) (Fin N) ℂ :=
  Matrix.of <| Sum.elim (Sum.elim (fun _ _ ↦ 0) (fun n k ↦ (1 : Matrix (Fin N) (Fin N) ℂ) n k))
    (fun _ k ↦ star (ch.hEveHat q k))
/-- Definitional formula for `wHatDerivLeft₂`. -/
theorem wHatDerivLeft₂_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (q : Fin Q) :
    wHatDerivLeft₂ ch q = Matrix.of (Sum.elim
      (Sum.elim (fun _ _ ↦ 0) (fun n k ↦ (1 : Matrix (Fin N) (Fin N) ℂ) n k))
      (fun _ k ↦ star (ch.hEveHat q k))) := rfl

private lemma eveLmiBlock_zero_sub {N M : ℕ} (J₀ J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq ξh ξg varpi : ℝ) :
    eveLmiBlock J₀ 0 gHat hHat γe σeSq ξh ξg varpi -
        eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi =
      let D := tildeBlockMat J W - tildeBlockMat J₀ 0; let xHat := Sum.elim gHat hHat
      Matrix.fromBlocks D (Matrix.of fun i _ ↦ (D *ᵥ xHat) i)
        (Matrix.of fun _ j ↦ (star xHat ᵥ* D) j)
        (Matrix.of fun _ _ ↦ star xHat ⬝ᵥ (D *ᵥ xHat)) := by
  ext p r; rcases p with i | ⟨⟩ <;> rcases r with j | ⟨⟩
  · simp only [eveLmiBlock_def, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁]; ring
  · simp only [eveLmiBlock_def, Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.sub_mulVec, Pi.sub_apply]; ring
  · simp only [eveLmiBlock_def, Matrix.sub_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
      Matrix.vecMul_sub, Pi.sub_apply]; ring
  · simp only [eveLmiBlock_def, Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.sub_mulVec, dotProduct_sub]; ring

private lemma sum3_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma lifted_block_outer {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (g : Fin M → ℂ) (h : Fin N → ℂ) :
    let D := tildeBlockMat (A * W * Aᴴ) W; let xHat := Sum.elim g h
    let L₁ : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) (Fin N) ℂ :=
      Matrix.of <| Sum.elim (Sum.elim (fun m k ↦ A m k) (fun _ _ ↦ 0)) (fun _ k ↦ (star g ᵥ* A) k)
    let L₂ : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) (Fin N) ℂ :=
      Matrix.of <| Sum.elim (Sum.elim (fun _ _ ↦ 0)
        (fun n k ↦ (1 : Matrix (Fin N) (Fin N) ℂ) n k)) (fun _ k ↦ star (h k))
    Matrix.fromBlocks D (Matrix.of fun i _ ↦ (D *ᵥ xHat) i)
        (Matrix.of fun _ j ↦ (star xHat ᵥ* D) j)
        (Matrix.of fun _ _ ↦ star xHat ⬝ᵥ (D *ᵥ xHat)) = L₁ * W * L₁ᴴ + L₂ * W * L₂ᴴ := by
  have hstar_vm (k : Fin N) : star ((star g ᵥ* A) k) = (Aᴴ *ᵥ g) k := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply]
  have hmv (i : Fin M) : ((A * W * Aᴴ) *ᵥ g) i =
      ∑ k₁ : Fin N, (∑ k₂ : Fin N, A i k₂ * W k₂ k₁) * star ((star g ᵥ* A) k₁) := by
    simp only [Matrix.mulVec, dotProduct, hstar_vm, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvmg (j : Fin M) : (star g ᵥ* (A * W * Aᴴ)) j =
      ∑ k₁ : Fin N, (∑ k₂ : Fin N, (star g ᵥ* A) k₂ * W k₂ k₁) * star (A j k₁) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [sum3_swap]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.star_apply]; ring
  have hqg : star g ⬝ᵥ ((A * W * Aᴴ) *ᵥ g) =
      ∑ k₁ : Fin N, (∑ k₂ : Fin N, (star g ᵥ* A) k₂ * W k₂ k₁) * star ((star g ᵥ* A) k₁) := by
    simp only [dotProduct, hmv, Matrix.vecMul, Finset.sum_mul, Finset.mul_sum]
    rw [sum3_swap]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hwh : star h ⬝ᵥ (W *ᵥ h) =
      ∑ k₁ : Fin N, (∑ k₂ : Fin N, star (h k₂) * W k₂ k₁) * h k₁ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Pi.star_apply]; ring
  ext p r; rcases p with (i | i) | ⟨⟩ <;> rcases r with (j | j) | ⟨⟩
  · simp [tildeBlockMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [tildeBlockMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [tildeBlockMat_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hmv]
  · simp [tildeBlockMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [tildeBlockMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  · simp [tildeBlockMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.mulVec, dotProduct]
  · simp [tildeBlockMat_def, Function.star_sumElim, Matrix.vecMul_fromBlocks, Matrix.vecMul_zero,
      Matrix.mul_apply, Matrix.conjTranspose_apply, hvmg]
  · simp [tildeBlockMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct]
  · simp [tildeBlockMat_def, Function.star_sumElim, Matrix.fromBlocks_mulVec,
      sumElim_dotProduct_sumElim, Matrix.zero_mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hqg, hwh]

private lemma wHatMat_zero_sub_wHatMat {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ)
    (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) (q : Fin Q) (varpiq : ℝ) :
    wHatMat ch nc pt ξh ξg v 0 q varpiq - wHatMat ch nc pt ξh ξg v W q varpiq =
      wHatDerivLeft₁ ch v q * W * (wHatDerivLeft₁ ch v q)ᴴ +
        wHatDerivLeft₂ ch q * W * (wHatDerivLeft₂ ch q)ᴴ := by
  have hTdiff : tildeBlockMat (jwMat ch.G v W pt.γe nc.σISq) W -
      tildeBlockMat (jwMat ch.G v 0 pt.γe nc.σISq) 0 =
      tildeBlockMat ((reflectionDiag v * ch.G) * W * (reflectionDiag v * ch.G)ᴴ) W := by
    ext (i | i) (j | j) <;>
      simp [tildeBlockMat_def, jwMat_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc]
  rw [wHatMat_def, wHatMat_def, eveLmiBlock_zero_sub, hTdiff, wHatDerivLeft₁_def,
    wHatDerivLeft₂_def]
  exact lifted_block_outer (reflectionDiag v * ch.G) W (ch.gEveHat q) (ch.hEveHat q)

private lemma hermTraceInner_conj_sandwich {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m m ℂ) (L : Matrix m n ℂ) (W : Matrix n n ℂ) :
    Matrix.hermTraceInner M (L * W * Lᴴ) = Matrix.hermTraceInner (Lᴴ * M * L) W := by
  rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def,
    Matrix.trace_mul_comm M (L * W * Lᴴ), Matrix.mul_assoc (L * W) Lᴴ M,
    Matrix.trace_mul_comm (L * W), ← Matrix.mul_assoc (Lᴴ * M) L W]

/-- Affine expansion and positive semidefinite sign for `-hermTraceInner Mq (wHatMat ... W)`: the
pairing equals its `W = 0` value plus `hermTraceInner (L₁ᴴ * Mq * L₁ + L₂ᴴ * Mq * L₂) W`, and
`L₁ᴴ * Mq * L₁ + L₂ᴴ * Mq * L₂` is positive semidefinite whenever `Mq.PosSemidef`. -/
theorem trace_mul_wHatMat_derivative_sign {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ)
    (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) (q : Fin Q) (varpiq : ℝ)
    (Mq : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ) :
    (-Matrix.hermTraceInner Mq (wHatMat ch nc pt ξh ξg v W q varpiq) =
        -Matrix.hermTraceInner Mq (wHatMat ch nc pt ξh ξg v 0 q varpiq) +
          Matrix.hermTraceInner
            ((wHatDerivLeft₁ ch v q)ᴴ * Mq * wHatDerivLeft₁ ch v q +
              (wHatDerivLeft₂ ch q)ᴴ * Mq * wHatDerivLeft₂ ch q) W) ∧
      (Mq.PosSemidef → ((wHatDerivLeft₁ ch v q)ᴴ * Mq * wHatDerivLeft₁ ch v q +
        (wHatDerivLeft₂ ch q)ᴴ * Mq * wHatDerivLeft₂ ch q).PosSemidef) := by
  refine ⟨?_, fun hM ↦ (hM.conjTranspose_mul_mul_same _).add (hM.conjTranspose_mul_mul_same _)⟩
  have hsub := (Matrix.hermTraceInner_sub_right Mq
    (wHatMat ch nc pt ξh ξg v 0 q varpiq) (wHatMat ch nc pt ξh ξg v W q varpiq)).symm
  rw [wHatMat_zero_sub_wHatMat, Matrix.hermTraceInner_add_right, hermTraceInner_conj_sandwich,
    hermTraceInner_conj_sandwich, ← Matrix.hermTraceInner_add_left] at hsub
  linarith

/-- Exact $W$-derivative $\hat{\bm{M}}_q = \partial \mathrm{Tr}(\bm{M}_q \hat{\bm{W}}_q) /
\partial \bm{W} = -(\bm{L}_{1,q}^H \bm{M}_q \bm{L}_{1,q} + \bm{L}_{2,q}^H \bm{M}_q \bm{L}_{2,q})$
of the `q`-th eavesdropper LMI pairing; because $\mathcal{L}$ subtracts
$\mathrm{Tr}(\bm{M}_q \hat{\bm{W}}_q)$, its contribution $-\hat{\bm{M}}_q$ to $\partial\mathcal{L}
/ \partial\bm{W} = \bm{I}_N - \bm{B} - \bm{\Omega}^* = \bm{0}$ enters $\bm{B}$ with a $+$ sign
(`+ wHatDerivPaper`, which is NSD when $\bm{M}_q \succeq \bm{0}$). -/
def wHatDerivPaper {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (v : Fin M → ℂ) (q : Fin Q)
    (Mq : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  -((wHatDerivLeft₁ ch v q)ᴴ * Mq * wHatDerivLeft₁ ch v q +
    (wHatDerivLeft₂ ch q)ᴴ * Mq * wHatDerivLeft₂ ch q)
/-- Definitional formula for `wHatDerivPaper`. -/
theorem wHatDerivPaper_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (v : Fin M → ℂ)
    (q : Fin Q) (Mq : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ) :
    wHatDerivPaper ch v q Mq = -((wHatDerivLeft₁ ch v q)ᴴ * Mq * wHatDerivLeft₁ ch v q +
      (wHatDerivLeft₂ ch q)ᴴ * Mq * wHatDerivLeft₂ ch q) := rfl

section KktStationarity

variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q)

section LagrangianDefs

variable (nc : NoiseVariances K Q) (pt : PowerThresholds) (ξh ξg : Fin Q → ℝ)
  (v : Fin M → ℂ) (varpi : Fin Q → ℝ) (lam : Fin K → ℝ) (mu xi : ℝ)
  (Mq : Fin Q → Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ)

/-- Partial Lagrangian function $\mathcal{L}(\bm{W})$ of Problem **P3** with respect to `W`, with
multipliers `lam`, `mu`, `xi`, `Mq`, `Ω` and `W`-independent scalar term `ηConst`. -/
def lagrangianP3 (Ω : Matrix (Fin N) (Fin N) ℂ) (ηConst : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (W.trace).re + Matrix.hermTraceInner (upsilonMat ch.G v) W -
    ∑ k : Fin K, lam k * (Matrix.hermTraceInner (hMat (ch.hPU k)) W +
      Matrix.hermTraceInner (gMat (ch.gPU k) ch.G v) W) -
    mu * (Matrix.hermTraceInner (hMat ch.hSU) W + Matrix.hermTraceInner (gMat ch.gSU ch.G v) W) -
    xi * (pt.L : ℝ) * Matrix.hermTraceInner (gMat ch.gSU ch.G v) W -
    Matrix.hermTraceInner Ω W -
    ∑ q : Fin Q, Matrix.hermTraceInner (Mq q) (wHatMat ch nc pt ξh ξg v W q (varpi q)) + ηConst
/-- Definitional formula for `lagrangianP3`. -/
theorem lagrangianP3_def (Ω : Matrix (Fin N) (Fin N) ℂ) (ηConst : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) :
    lagrangianP3 ch nc pt ξh ξg v varpi lam mu xi Mq Ω ηConst W =
      (W.trace).re + Matrix.hermTraceInner (upsilonMat ch.G v) W -
        ∑ k : Fin K, lam k * (Matrix.hermTraceInner (hMat (ch.hPU k)) W +
          Matrix.hermTraceInner (gMat (ch.gPU k) ch.G v) W) -
        mu * (Matrix.hermTraceInner (hMat ch.hSU) W +
          Matrix.hermTraceInner (gMat ch.gSU ch.G v) W) -
        xi * (pt.L : ℝ) * Matrix.hermTraceInner (gMat ch.gSU ch.G v) W -
        Matrix.hermTraceInner Ω W -
        ∑ q : Fin Q, Matrix.hermTraceInner (Mq q) (wHatMat ch nc pt ξh ξg v W q (varpi q)) +
        ηConst := rfl

end LagrangianDefs

variable (pt : PowerThresholds) (v : Fin M → ℂ) (lam : Fin K → ℝ) (mu xi : ℝ)
  (Mq : Fin Q → Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ)

/-- Auxiliary Hermitian matrix $\bm{B}$ in the KKT stationarity identity
$\bm{I}_N - \bm{B} - \bm{\Omega}^* = \bm{0}$ for Problem **P3**, where $\hat{\bm{M}}_q =
\mathrm{wHatDerivPaper}$ enters with a $+$ sign because $\mathcal{L}$ subtracts
$\sum_q \mathrm{Tr}(\bm{M}_q \hat{\bm{W}}_q)$. -/
def kktMatrixB : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, lam k • (hMat (ch.hPU k) + gMat (ch.gPU k) ch.G v) +
    mu • (hMat ch.hSU + gMat ch.gSU ch.G v) + (xi * (pt.L : ℝ)) • gMat ch.gSU ch.G v +
    ∑ q : Fin Q, wHatDerivPaper ch v q (Mq q) - upsilonMat ch.G v
/-- Definitional formula for `kktMatrixB`. -/
theorem kktMatrixB_def : kktMatrixB ch pt v lam mu xi Mq =
    ∑ k : Fin K, lam k • (hMat (ch.hPU k) + gMat (ch.gPU k) ch.G v) +
      mu • (hMat ch.hSU + gMat ch.gSU ch.G v) + (xi * (pt.L : ℝ)) • gMat ch.gSU ch.G v +
      ∑ q : Fin Q, wHatDerivPaper ch v q (Mq q) - upsilonMat ch.G v := rfl

/-- `kktMatrixB` is Hermitian whenever all LMI multipliers `Mq q` are Hermitian. -/
theorem kktMatrixB_isHermitian (hMq : ∀ q : Fin Q, (Mq q).IsHermitian) :
    (kktMatrixB ch pt v lam mu xi Mq).IsHermitian := by
  rw [kktMatrixB_def]
  refine (((isSelfAdjoint_sum Finset.univ fun k _ ↦
    ((hMat_isHermitian _).add (gMat_isHermitian _ _ _)).smul (IsSelfAdjoint.all (lam k))).add
    (((hMat_isHermitian _).add (gMat_isHermitian _ _ _)).smul (IsSelfAdjoint.all mu))).add
    ((gMat_isHermitian _ _ _).smul (IsSelfAdjoint.all (xi * (pt.L : ℝ))))).add ?_ |>.sub
    (upsilonMat_isHermitian _ _)
  exact isSelfAdjoint_sum Finset.univ fun q _ ↦
    ((Matrix.isHermitian_conjTranspose_mul_mul _ (hMq q)).add
      (Matrix.isHermitian_conjTranspose_mul_mul _ (hMq q))).neg

/-- Affine decomposition of `lagrangianP3` exhibiting its exact `W`-gradient
`1 - kktMatrixB - Ω` with respect to `hermTraceInner`. -/
theorem lagrangianP3_eq_const_add_hermTraceInner (nc : NoiseVariances K Q) (ξh ξg : Fin Q → ℝ)
    (varpi : Fin Q → ℝ) (Ω : Matrix (Fin N) (Fin N) ℂ) (ηConst : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) :
    lagrangianP3 ch nc pt ξh ξg v varpi lam mu xi Mq Ω ηConst W =
      lagrangianP3 ch nc pt ξh ξg v varpi lam mu xi Mq Ω ηConst 0 +
        Matrix.hermTraceInner (1 - kktMatrixB ch pt v lam mu xi Mq - Ω) W := by
  have h1 : (W.trace).re = Matrix.hermTraceInner 1 W := by
    rw [Matrix.hermTraceInner_def, Matrix.one_mul]
  have h0 : lagrangianP3 ch nc pt ξh ξg v varpi lam mu xi Mq Ω ηConst 0 =
      -∑ q : Fin Q, Matrix.hermTraceInner (Mq q) (wHatMat ch nc pt ξh ξg v 0 q (varpi q)) +
        ηConst := by
    rw [lagrangianP3_def]; simp [Matrix.trace_zero, Matrix.hermTraceInner_zero_right]
  have hsum_q :
      -∑ q : Fin Q, Matrix.hermTraceInner (Mq q) (wHatMat ch nc pt ξh ξg v W q (varpi q)) =
        -∑ q : Fin Q, Matrix.hermTraceInner (Mq q) (wHatMat ch nc pt ξh ξg v 0 q (varpi q)) -
          Matrix.hermTraceInner (∑ q : Fin Q, wHatDerivPaper ch v q (Mq q)) W := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Matrix.hermTraceInner_sum_left,
      sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq := (trace_mul_wHatMat_derivative_sign ch nc pt ξh ξg v W q (varpi q) (Mq q)).1
    rw [hq, wHatDerivPaper_def, Matrix.hermTraceInner_neg_left, neg_neg]
  rw [lagrangianP3_def, h0, h1, kktMatrixB_def, Matrix.hermTraceInner_sub_left,
    Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_sub_left,
    Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_add_left,
    Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_sum_left]
  simp only [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_add_left]; linarith [hsum_q]

/-- Dual nonnegativity/semidefiniteness, KKT stationarity `Ω = 1 - kktMatrixB`, and `Ω`–`W`
complementary slackness `hermTraceInner Ω W = 0` for Problem **P3**. -/
def KktStationaryP3 (W : Matrix (Fin N) (Fin N) ℂ) (Ω : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ mu ∧ 0 ≤ xi ∧
    (∀ q : Fin Q, (Mq q).PosSemidef) ∧ Ω.PosSemidef ∧
    Ω = 1 - kktMatrixB ch pt v lam mu xi Mq ∧ Matrix.hermTraceInner Ω W = 0
/-- Definitional equivalence for `KktStationaryP3`. -/
theorem kktStationaryP3_def (W : Matrix (Fin N) (Fin N) ℂ) (Ω : Matrix (Fin N) (Fin N) ℂ) :
    KktStationaryP3 ch pt v lam mu xi Mq W Ω ↔ (∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ mu ∧ 0 ≤ xi ∧
      (∀ q : Fin Q, (Mq q).PosSemidef) ∧ Ω.PosSemidef ∧
      Ω = 1 - kktMatrixB ch pt v lam mu xi Mq ∧ Matrix.hermTraceInner Ω W = 0 := Iff.rfl

end KktStationarity

/-- If `1 - B` is positive semidefinite for a Hermitian matrix `B`, then every eigenvalue of `B`
is at most `1`. -/
theorem eigenvalues_le_one_of_one_sub_posSemidef {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) (hΩ : (1 - B).PosSemidef) (i : Fin N) : hB.eigenvalues i ≤ 1 := by
  let u : Fin N → ℂ := ⇑(hB.eigenvectorBasis i)
  have hnonneg : 0 ≤ (star u ⬝ᵥ (1 - B) *ᵥ u).re := hΩ.re_dotProduct_nonneg u
  have h1 : (star u ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ u).re = 1 := by
    rw [Matrix.one_mulVec, ← l2NormSq_eq_re_dotProduct, l2NormSq_def]
    simp [u, hB.eigenvectorBasis.orthonormal.norm_eq_one i]
  have h2 : (star u ⬝ᵥ (B *ᵥ u)).re = hB.eigenvalues i := (hB.eigenvalues_eq i).symm
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, h2] at hnonneg; linarith

/-- If all eigenvalues of Hermitian `B` are strictly less than `1`, then `1 - B` is positive
definite and complementary slackness `hermTraceInner (1 - B) W = 0` for positive semidefinite `W`
forces `W = 0`. -/
theorem kkt_eq_zero_of_largest_eigenvalue_lt_one {N : ℕ} {B W : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) (hW : W.PosSemidef) (hcomp : Matrix.hermTraceInner (1 - B) W = 0)
    (hlt : ∀ i : Fin N, hB.eigenvalues i < 1) : W = 0 := by
  have hpd : (1 - B).PosDef := by
    rw [← one_smul ℝ B]; exact (hB.posDef_one_sub_smul_iff 1).mpr fun i ↦ by simpa using hlt i
  have hmul := (hpd.posSemidef.hermTraceInner_eq_zero_iff_mul_eq_zero hW).mp hcomp
  have hdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  calc W = (1 - B)⁻¹ * ((1 - B) * W) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = 0 := by rw [hmul, Matrix.mul_zero]

/-- Any `P3`-feasible matrix `W` is nonzero whenever `0 ≤ pt.γs`, `0 ≤ nc.σISq`, and
`0 < pt.γs * nc.σsSq`. -/
theorem feasibleP3_ne_zero_of_pos_snr {N M K Q : ℕ} {ch : ChannelWeights N M K Q}
    {nc : NoiseVariances K Q} {pt : PowerThresholds} {ξh ξg : Fin Q → ℝ} {v : Fin M → ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} {varpi : Fin Q → ℝ} (hP3 : FeasibleP3 ch nc pt ξh ξg v W varpi)
    (hγs : 0 ≤ pt.γs) (hσI : 0 ≤ nc.σISq) (hpos : 0 < pt.γs * nc.σsSq) : W ≠ 0 := by
  intro hzero; have hC7 := hP3.2.1
  rw [constraintC7_def, hzero, Matrix.hermTraceInner_zero_right,
    Matrix.hermTraceInner_zero_right, add_zero, kappaTerm_def] at hC7
  linarith [mul_nonneg hγs (mul_nonneg hσI (l2NormSq_nonneg (star ch.gSU ᵥ* reflectionDiag v)))]

/-- If `Ω` and `W` are positive semidefinite with `W ≠ 0`, `hermTraceInner Ω W = 0`, and
`finrank ℂ (ker Ω.mulVecLin) = 1`, then `W` has rank `1` and factors as `outerProd w` for a
nonzero vector `w`. -/
theorem kkt_rank_one_of_nullity_one {N : ℕ} {Ω W : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ω.PosSemidef) (hW : W.PosSemidef) (hWne : W ≠ 0) (hcomp : Matrix.hermTraceInner Ω W = 0)
    (hnull : Module.finrank ℂ (LinearMap.ker Ω.mulVecLin) = 1) :
    W.rank = 1 ∧ ∃ w : Fin N → ℂ, w ≠ 0 ∧ W = outerProd w := by
  have hle : W.rank ≤ 1 :=
    (rank_le_finrank_ker_of_hermTraceInner_eq_zero hΩ hW hcomp).trans_eq hnull
  have hge : 1 ≤ W.rank := by
    by_contra hlt; have hr0 : W.rank = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hbot : LinearMap.range W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hWne; ext i j
    have hmem : W.mulVecLin (Pi.single j 1) ∈ LinearMap.range W.mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single_one] using congrFun hmem i
  obtain ⟨w, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hW hle
  have hwne : w ≠ 0 := by intro hw; apply hWne; subst hw; ext i j; simp [outerProd_apply]
  exact ⟨le_antisymm hle hge, w, hwne, rfl⟩

/-- Under KKT stationarity for Problem **P3** with `0 ≤ pt.γs`, `0 ≤ nc.σISq`,
`0 < pt.γs * nc.σsSq`, and one-dimensional kernel `finrank ℂ (ker Ω.mulVecLin) = 1`, the
**P3**-optimal matrix `WStar` has rank `1`, factors as `outerProd w` with `w ≠ 0`, and is globally
optimal for Problem **P2**. -/
theorem theoremOne_rank_one_of_kkt_nullity_one {N M K Q : ℕ}
    {ch : ChannelWeights N M K Q} {nc : NoiseVariances K Q} {pt : PowerThresholds}
    {ξh ξg : Fin Q → ℝ} {v : Fin M → ℂ} {WStar : Matrix (Fin N) (Fin N) ℂ}
    {varpiStar : Fin Q → ℝ} {lam : Fin K → ℝ} {mu xi : ℝ}
    {Mq : Fin Q → Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ}
    {Ω : Matrix (Fin N) (Fin N) ℂ}
    (hopt : IsOptimalP3 ch nc pt ξh ξg v WStar varpiStar)
    (hγs : 0 ≤ pt.γs) (hσI : 0 ≤ nc.σISq) (hpos : 0 < pt.γs * nc.σsSq)
    (hkkt : KktStationaryP3 ch pt v lam mu xi Mq WStar Ω)
    (hnull : Module.finrank ℂ (LinearMap.ker Ω.mulVecLin) = 1) :
    WStar.rank = 1 ∧ (∃ w : Fin N → ℂ, w ≠ 0 ∧ WStar = outerProd w) ∧
      IsOptimalP2 ch nc pt ξh ξg v WStar varpiStar := by
  have hWne := feasibleP3_ne_zero_of_pos_snr hopt.1 hγs hσI hpos
  obtain ⟨_, _, _, _, hΩ, _, hcomp⟩ := hkkt
  obtain ⟨hrank, w, hwne, rfl⟩ := kkt_rank_one_of_nullity_one hΩ hopt.1.2.2.2.2 hWne hcomp hnull
  exact ⟨hrank, ⟨w, hwne, rfl⟩,
    ⟨hopt.1.1, hopt.1.2.1, hopt.1.2.2.1, hopt.1.2.2.2.1, hrank, hopt.1.2.2.2.2⟩,
    fun W varpi hP2 ↦ hopt.2 W varpi ⟨hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2.1, hP2.2.2.2.2.2⟩⟩

/-! ### 2. Shared Block-PSD Helpers and Joint Non-Vacuity Witness -/

private lemma posSemidef_of_isHermitian_re_nonneg {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hre : ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ RCLike.nonneg_iff.mpr
    ⟨hre x, Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm x x)⟩

private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  cases nonempty_fintype α; cases nonempty_fintype β
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq, hB.isHermitian.eq]
  refine posSemidef_of_isHermitian_re_nonneg hH fun x ↦ ?_
  have hsp : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (_ | _) <;> rfl
  rw [hsp, Matrix.fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  have h1 : A *ᵥ ((Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) ∘ Sum.inl) +
      (0 : Matrix α β ℂ) *ᵥ ((Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) ∘ Sum.inr) =
      A *ᵥ (x ∘ Sum.inl) := by ext i; simp [Matrix.zero_mulVec]
  have h2 : (0 : Matrix β α ℂ) *ᵥ ((Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) ∘ Sum.inl) +
      B *ᵥ ((Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) ∘ Sum.inr) =
      B *ᵥ (x ∘ Sum.inr) := by ext j; simp [Matrix.zero_mulVec]
  rw [h1, h2, Complex.add_re]
  exact add_nonneg (hA.re_dotProduct_nonneg _) (hB.re_dotProduct_nonneg _)

private lemma eveLmiBlock_zero_hat_posSemidef {N M : ℕ}
    {J : Matrix (Fin M) (Fin M) ℂ} {W : Matrix (Fin N) (Fin N) ℂ} {γe σeSq ξh ξg varpi : ℝ}
    (hJ : ((varpi : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - J).PosSemidef)
    (hW : ((varpi : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - W).PosSemidef)
    (hscal : varpi * (ξh ^ 2 + ξg ^ 2) ≤ γe * σeSq) :
    (eveLmiBlock J W 0 0 γe σeSq ξh ξg varpi).PosSemidef := by
  have htop : ((varpi : ℂ) • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) -
      tildeBlockMat J W).PosSemidef := by
    have heq : (varpi : ℂ) • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) - tildeBlockMat J W =
        Matrix.fromBlocks ((varpi : ℂ) • 1 - J) 0 0 ((varpi : ℂ) • 1 - W) := by
      ext (i | i) (j | j) <;> simp [tildeBlockMat_def, Matrix.one_apply]
    rw [heq]; exact posSemidef_fromBlocks_diag hJ hW
  have hbot : (Matrix.diagonal fun _ : Unit ↦
      ((γe * σeSq - varpi * (ξh ^ 2 + ξg ^ 2) : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ RCLike.nonneg_iff.mpr ⟨sub_nonneg.mpr hscal, rfl⟩
  have hblock : eveLmiBlock J W 0 0 γe σeSq ξh ξg varpi =
      Matrix.fromBlocks ((varpi : ℂ) • 1 - tildeBlockMat J W) 0 0
        (Matrix.diagonal fun _ : Unit ↦ ((γe * σeSq - varpi * (ξh ^ 2 + ξg ^ 2) : ℝ) : ℂ)) := by
    have hx0 : (Sum.elim (0 : Fin M → ℂ) (0 : Fin N → ℂ)) = 0 := by ext (_ | _) <;> rfl
    rw [eveLmiBlock_def]; dsimp only
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
      Matrix.diagonal_apply, ↓reduceIte, hx0, star_zero, Matrix.mulVec_zero, Matrix.zero_vecMul,
      Pi.zero_apply, neg_zero, dotProduct_zero, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_pow]; ring
  rw [hblock]; exact posSemidef_fromBlocks_diag htop hbot

private lemma posSemidef_smul_one_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have hd : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal fun _ ↦ (c : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hd]; exact Matrix.PosSemidef.diagonal fun _ ↦ RCLike.nonneg_iff.mpr ⟨hc, rfl⟩

private lemma smul_one_sub_outerProd_posSemidef {w : Fin 2 → ℂ} {c : ℝ} (hc : l2NormSq w ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - outerProd w).PosSemidef := by
  have hH : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - outerProd w).IsHermitian :=
    (posSemidef_smul_one_of_nonneg ((l2NormSq_nonneg w).trans hc)).isHermitian.sub
      (outerProd_isHermitian w)
  refine posSemidef_of_isHermitian_re_nonneg hH fun x ↦ ?_
  have hquad : (star x ⬝ᵥ (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - outerProd w) *ᵥ x)).re =
      c * l2NormSq x - ‖star w ⬝ᵥ x‖ ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, re_dotProduct_outerProd_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, ← l2NormSq_eq_re_dotProduct]
  have htri : ‖star w ⬝ᵥ x‖ ≤ ‖w 0‖ * ‖x 0‖ + ‖w 1‖ * ‖x 1‖ := by
    rw [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply]
    simpa only [norm_mul, norm_star] using norm_add_le (star (w 0) * x 0) (star (w 1) * x 1)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (‖w 0‖ * ‖x 0‖ + ‖w 1‖ * ‖x 1‖) ^ 2 ≤ l2NormSq w * l2NormSq x := by
    rw [l2NormSq_eq_sum, l2NormSq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖w 0‖ * ‖x 1‖ - ‖w 1‖ * ‖x 0‖)]
  linarith [hquad, mul_le_mul_of_nonneg_right hc (l2NormSq_nonneg x)]

private abbrev vecE0 : Fin 2 → ℂ := ![1, 0]
private lemma vecE0_ne_zero : vecE0 ≠ 0 := by intro h; simpa [vecE0] using congrFun h 0

private lemma constraintC5_two_vecE0 : ConstraintC5 2 vecE0 := by
  rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [vecE0]

private lemma hermTraceInner_outerProd_vecE0 (W : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.hermTraceInner (outerProd vecE0) W = (W 0 0).re := by
  rw [Matrix.hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, outerProd_apply, vecE0]

private lemma kappaTerm_vecE0 : kappaTerm vecE0 vecE0 1 1 = 2 := by
  rw [kappaTerm_eq, Fin.sum_univ_two]; simp [vecE0]; norm_num

private lemma vecE0_channel_identities {K Q : ℕ} (ch : ChannelWeights 2 2 K Q)
    (hG : reflectionDiag vecE0 * ch.G = outerProd vecE0) :
    gMat vecE0 ch.G vecE0 = outerProd vecE0 ∧ upsilonMat ch.G vecE0 = outerProd vecE0 ∧
      ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
        objectiveP2 ch vecE0 W = 2 * (W 0 0).re + (W 1 1).re := by
  have hg : gMat vecE0 ch.G vecE0 = outerProd vecE0 := by
    rw [gMat_def]; congr 1
    have hmul : ch.Gᴴ *ᵥ ((reflectionDiag vecE0)ᴴ *ᵥ vecE0) =
        (reflectionDiag vecE0 * ch.G)ᴴ *ᵥ vecE0 := by
      rw [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]
    rw [hmul, hG]; ext i; fin_cases i <;>
      simp [vecE0, outerProd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu : upsilonMat ch.G vecE0 = outerProd vecE0 := by
    have hmul : upsilonMat ch.G vecE0 =
        (reflectionDiag vecE0 * ch.G)ᴴ * (reflectionDiag vecE0 * ch.G) := by
      rw [upsilonMat_def]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, hG]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [vecE0, outerProd_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hg, hu, fun W ↦ ?_⟩
  rw [objectiveP2_def, hu, hermTraceInner_outerProd_vecE0, Matrix.trace, Fin.sum_univ_two,
    Complex.add_re]; simp only [Matrix.diag_apply]; ring

private lemma su_constraints_vecE0_iff {K Q : ℕ} (ch : ChannelWeights 2 2 K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (hhSU : ch.hSU = vecE0) (hgSU : ch.gSU = vecE0)
    (hgMat : gMat vecE0 ch.G vecE0 = outerProd vecE0) (hσs : nc.σsSq = 1) (hσI : nc.σISq = 1)
    (hγs : pt.γs = 1) (hγc : pt.γc = 1) (hL : pt.L = 2) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    (ConstraintC7 ch nc pt vecE0 W ↔ 1 ≤ (W 0 0).re) ∧
      (ConstraintC8 ch nc pt vecE0 W ↔ 1 ≤ (W 0 0).re) := by
  constructor
  · rw [constraintC7_def, hhSU, hgSU, hMat_def, hgMat, hσs, hσI, hγs, kappaTerm_vecE0,
      hermTraceInner_outerProd_vecE0]; constructor <;> intro h <;> linarith
  · rw [constraintC8_def, hgSU, hgMat, hσs, hσI, hγc, hL, kappaTerm_vecE0,
      hermTraceInner_outerProd_vecE0]; push_cast; constructor <;> intro h <;> linarith

/-- Non-degenerate active-RIS configuration (`N = 2, M = 2, K = 1, Q = 1`, strictly positive noise
variances, SNR thresholds, and CSI error radii, `1 < pt.η`, `0 < pt.L`, `v ≠ 0`, and
`ConstraintC5 pt.η v`) admitting primal/dual variables `(WStar, varpiStar, lam, mu, xi, Mq, Ω)`
that jointly satisfy `IsOptimalP3`, `KktStationaryP3`, and `finrank ℂ (ker Ω.mulVecLin) = 1`. -/
theorem exists_theoremOne_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (v : Fin 2 → ℂ) (WStar : Matrix (Fin 2) (Fin 2) ℂ)
      (varpiStar : Fin 1 → ℝ) (lam : Fin 1 → ℝ) (mu xi : ℝ)
      (Mq : Fin 1 → Matrix ((Fin 2 ⊕ Fin 2) ⊕ Unit) ((Fin 2 ⊕ Fin 2) ⊕ Unit) ℂ)
      (Ω : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.L ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ v ≠ 0 ∧ ConstraintC5 pt.η v ∧
        IsOptimalP3 ch nc pt ξh ξg v WStar varpiStar ∧
        KktStationaryP3 ch pt v lam mu xi Mq WStar Ω ∧
        Module.finrank ℂ (LinearMap.ker Ω.mulVecLin) = 1 := by
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ vecE0, hSU := vecE0, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ vecE0, gSU := vecE0, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 100, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 1, η := 2, PSW := 1, PDC := 1, L := 2 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let WStar : Matrix (Fin 2) (Fin 2) ℂ := outerProd vecE0
  let Ω : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  have hG : reflectionDiag vecE0 * ch.G = outerProd vecE0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ch, vecE0, reflectionDiag_def, outerProd_apply]
  obtain ⟨hgMat, hups, hobj⟩ := vecE0_channel_identities ch hG
  have hsu (W) := su_constraints_vecE0_iff ch nc pt rfl rfl hgMat rfl rfl rfl rfl rfl W
  have hjw0 : jwMat ch.G vecE0 WStar pt.γe nc.σISq = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jwMat_def, ch, vecE0, WStar, pt, nc, reflectionDiag_def, outerProd_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hfeas : FeasibleP3 ch nc pt ξh ξh vecE0 WStar (fun _ ↦ 2) := by
    refine ⟨?_, (hsu WStar).1.mpr (by simp [WStar, vecE0]),
      (hsu WStar).2.mpr (by simp [WStar, vecE0]), ?_, outerProd_posSemidef vecE0⟩
    · intro k; obtain rfl := Subsingleton.elim k 0
      rw [hMat_def, show ch.hPU 0 = vecE0 from rfl, show ch.gPU 0 = vecE0 from rfl, hgMat,
        hermTraceInner_outerProd_vecE0]
      change pt.γs * kappaTerm vecE0 vecE0 1 1 ≤ _; rw [kappaTerm_vecE0]
      simp [WStar, vecE0, pt]; norm_num
    · intro q; obtain rfl := Subsingleton.elim q 0; rw [wHatMat_def, hjw0]
      exact eveLmiBlock_zero_hat_posSemidef
        (by simpa using posSemidef_smul_one_of_nonneg (by norm_num : (0 : ℝ) ≤ 2))
        (smul_one_sub_outerProd_posSemidef (by
          rw [l2NormSq_eq_sum, Fin.sum_univ_two]; simp [vecE0]))
        (by simp [ξh, pt, nc]; norm_num)
  have hopt : IsOptimalP3 ch nc pt ξh ξh vecE0 WStar (fun _ ↦ 2) := by
    refine ⟨hfeas, fun W varpi hW ↦ ?_⟩
    have h00 : 1 ≤ (W 0 0).re := (hsu W).1.mp hW.2.1
    have h11 : 0 ≤ (W 1 1).re := (RCLike.nonneg_iff.mp (hW.2.2.2.2.diag_nonneg (i := 1))).1
    rw [hobj WStar, hobj W]; simp only [WStar, vecE0, outerProd_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, mul_one, star_zero, mul_zero, Complex.one_re,
      Complex.zero_re]; linarith
  have hkkt : KktStationaryP3 ch pt vecE0 (fun _ ↦ 1) 0 0 (fun _ ↦ 0) WStar Ω := by
    refine ⟨fun _ ↦ zero_le_one, le_rfl, le_rfl, fun _ ↦ Matrix.PosSemidef.zero,
      Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [kktMatrixB_def, Ω, hMat_def, hgMat, hups, wHatDerivPaper_def, ch, vecE0,
          outerProd_apply]
    · rw [Matrix.hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]
      simp [Ω, WStar, vecE0, outerProd_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hker : LinearMap.ker Ω.mulVecLin = Submodule.span ℂ {vecE0} := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x 0, ?_⟩, ?_⟩
    · have hx1 : x 1 = 0 := by
        simpa [Ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
      ext i; fin_cases i <;> simp [vecE0, hx1]
    · rintro ⟨c, rfl⟩; ext i; fin_cases i <;>
        simp [Ω, vecE0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨ch, nc, pt, ξh, ξh, vecE0, WStar, fun _ ↦ 2, fun _ ↦ 1, 0, 0, fun _ ↦ 0, Ω,
    fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ by norm_num, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, by norm_num, by decide, by norm_num, by norm_num, vecE0_ne_zero,
    constraintC5_two_vecE0, hopt, hkkt, by rw [hker, finrank_span_singleton vecE0_ne_zero]⟩

/-! ### 3. Multicast Counterexample: Unique Optimal Solution of `P3` Having Rank Two -/

private def puVec6 : Fin 6 → Fin 2 → ℂ
  | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![1, 1] | 3 => ![1, -1]
  | 4 => ![1, Complex.I] | 5 => ![1, -Complex.I]

private def puNoise6 : Fin 6 → ℝ | 0 => 1 | 1 => 1 | _ => 2

private lemma hermTraceInner_hMat_fin2 (u : Fin 2 → ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.hermTraceInner (hMat u) W =
      (u 0 * star (u 0) * W 0 0 + u 0 * star (u 1) * W 1 0 +
        u 1 * star (u 0) * W 0 1 + u 1 * star (u 1) * W 1 1).re := by
  rw [hMat_def, Matrix.hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, outerProd_apply]; congr 1; ring

/-- Non-degenerate multicast active-RIS configuration (`N = 2, M = 2, K = 6, Q = 1`, strictly
positive noise variances, SNR thresholds, and CSI error radii, `1 < pt.η`, `0 < pt.L`, `v ≠ 0`,
and `ConstraintC5 pt.η v`) for which Problem **P2** is feasible, the rank-two identity matrix `1`
is globally optimal for Problem **P3**, and every optimal matrix `W` of Problem **P3** equals `1`
(hence has rank `2` and fails `ConstraintC10`). -/
theorem exists_p3_unique_optimal_rank_two :
    ∃ (ch : ChannelWeights 2 2 6 1) (nc : NoiseVariances 6 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (v : Fin 2 → ℂ),
      (∀ k : Fin 6, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ 0 < nc.σeSq 0 ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.L ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ v ≠ 0 ∧ ConstraintC5 pt.η v ∧
        (∃ W₂ varpi₂, FeasibleP2 ch nc pt ξh ξg v W₂ varpi₂) ∧
        (∃ varpiStar, IsOptimalP3 ch nc pt ξh ξg v (1 : Matrix (Fin 2) (Fin 2) ℂ) varpiStar) ∧
        ∀ W varpi, IsOptimalP3 ch nc pt ξh ξg v W varpi →
          W = 1 ∧ W.rank = 2 ∧ ¬ ConstraintC10 W := by
  let ch : ChannelWeights 2 2 6 1 :=
    { G := Matrix.diagonal ![1, 0], hPU := puVec6, hSU := vecE0, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ 0, gSU := vecE0, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 6 1 := { σpSq := puNoise6, σsSq := 1, σeSq := fun _ ↦ 1000, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 1, η := 2, PSW := 1, PDC := 1, L := 2 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hG : reflectionDiag vecE0 * ch.G = outerProd vecE0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ch, vecE0, reflectionDiag_def, outerProd_apply, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hgSU, _, hobj⟩ := vecE0_channel_identities ch hG
  have hsu (W) := su_constraints_vecE0_iff ch nc pt rfl rfl hgSU rfl rfl rfl rfl rfl W
  have hgPU0 (k : Fin 6) : gMat (ch.gPU k) ch.G vecE0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gMat_def, ch, outerProd_apply]
  have hkapPU (k : Fin 6) : kappaTerm (ch.gPU k) vecE0 (nc.σpSq k) nc.σISq = nc.σpSq k := by
    rw [kappaTerm_eq, Fin.sum_univ_two]; simp [ch, nc]
  have hfeas1 : FeasibleP3 ch nc pt ξh ξh vecE0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ ↦ 2) := by
    refine ⟨?_, (hsu 1).1.mpr (by simp), (hsu 1).2.mpr (by simp), ?_, Matrix.PosSemidef.one⟩
    · intro k
      rw [hgPU0, Matrix.hermTraceInner_zero_left, add_zero, hkapPU, hermTraceInner_hMat_fin2]
      fin_cases k <;> simp [ch, nc, pt, puVec6, puNoise6] <;> norm_num
    · intro q; obtain rfl := Subsingleton.elim q 0; rw [wHatMat_def]
      have hjw1 : jwMat ch.G vecE0 (1 : Matrix (Fin 2) (Fin 2) ℂ) pt.γe nc.σISq = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [jwMat_def, ch, vecE0, pt, nc,
          reflectionDiag_def]
      rw [hjw1]
      exact eveLmiBlock_zero_hat_posSemidef
        (by simpa using posSemidef_smul_one_of_nonneg (by norm_num : (0 : ℝ) ≤ 2))
        (by simpa [two_smul] using posSemidef_smul_one_of_nonneg (n := 2) zero_le_one)
        (by simp [ξh, pt, nc]; norm_num)
  have hlower_and_eq (W : Matrix (Fin 2) (Fin 2) ℂ) (varpi : Fin 1 → ℝ)
      (hW : FeasibleP3 ch nc pt ξh ξh vecE0 W varpi) :
      3 ≤ objectiveP2 ch vecE0 W ∧ (objectiveP2 ch vecE0 W ≤ 3 → W = 1) := by
    have hpu (k : Fin 6) : puNoise6 k ≤ Matrix.hermTraceInner (hMat (puVec6 k)) W := by
      have hk := hW.1 k; rw [hgPU0, Matrix.hermTraceInner_zero_left, add_zero, hkapPU] at hk
      simpa [ch, nc, pt] using hk
    have h0 := hpu 0; rw [hermTraceInner_hMat_fin2] at h0; simp [puVec6, puNoise6] at h0
    have h1 := hpu 1; rw [hermTraceInner_hMat_fin2] at h1; simp [puVec6, puNoise6] at h1
    refine ⟨by rw [hobj]; linarith, fun hle ↦ ?_⟩; rw [hobj] at hle
    have hre00 : (W 0 0).re = 1 := by linarith
    have hre11 : (W 1 1).re = 1 := by linarith
    have hH : W.IsHermitian := hW.2.2.2.2.isHermitian
    have him00 : (W 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hH.apply 0 0)
    have him11 : (W 1 1).im = 0 := Complex.conj_eq_iff_im.mp (hH.apply 1 1)
    have h10 : W 1 0 = star (W 0 1) := (hH.apply 1 0).symm
    have h2 := hpu 2; rw [hermTraceInner_hMat_fin2, h10] at h2
    have h3 := hpu 3; rw [hermTraceInner_hMat_fin2, h10] at h3
    have h4 := hpu 4; rw [hermTraceInner_hMat_fin2, h10] at h4
    have h5 := hpu 5; rw [hermTraceInner_hMat_fin2, h10] at h5
    simp [puVec6, puNoise6, hre00, hre11] at h2 h3 h4 h5
    have hw01 : W 0 1 = 0 :=
      Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)
    ext i j; fin_cases i <;> fin_cases j
    · exact Complex.ext hre00 him00
    · exact hw01
    · change W 1 0 = 0; rw [h10, hw01, star_zero]
    · exact Complex.ext hre11 him11
  have hval1 : objectiveP2 ch vecE0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 3 := by
    rw [hobj]; simp; norm_num
  have hfeasP2 : ∃ W₂ varpi₂, FeasibleP2 ch nc pt ξh ξh vecE0 W₂ varpi₂ := by
    let w₂ : Fin 2 → ℂ := ![3, 2 + Complex.I]
    have hw₂_ne : w₂ ≠ 0 := by intro h; simpa [w₂] using congrFun h 0
    have hw₂_norm : l2NormSq w₂ = 14 := by
      rw [l2NormSq_eq_sum, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]; simp [w₂]; norm_num
    refine ⟨outerProd w₂, fun _ ↦ 50, ?_,
      (hsu (outerProd w₂)).1.mpr (by simp [w₂, outerProd_apply]; norm_num),
      (hsu (outerProd w₂)).2.mpr (by simp [w₂, outerProd_apply]; norm_num), ?_,
      outerProd_rank_eq_one hw₂_ne, outerProd_posSemidef w₂⟩
    · intro k
      rw [hgPU0, Matrix.hermTraceInner_zero_left, add_zero, hkapPU, hermTraceInner_hMat_fin2]
      fin_cases k <;> simp [ch, nc, pt, puVec6, puNoise6, w₂, outerProd_apply] <;> norm_num
    · intro q; obtain rfl := Subsingleton.elim q 0; rw [wHatMat_def]
      refine eveLmiBlock_zero_hat_posSemidef ?_
        (smul_one_sub_outerProd_posSemidef (by linarith [hw₂_norm]))
        (by simp [ξh, pt, nc]; norm_num)
      have hjw2 : ((50 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          jwMat ch.G vecE0 (outerProd w₂) pt.γe nc.σISq = Matrix.diagonal ![42, 50] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [jwMat_def, ch, vecE0, w₂, pt, nc, reflectionDiag_def, outerProd_apply,
            Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
      dsimp only; rw [hjw2]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hrank1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by simp [Matrix.rank_one]
  refine ⟨ch, nc, pt, ξh, ξh, vecE0, fun k ↦ by fin_cases k <;> simp [nc, puNoise6],
    zero_lt_one, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, by decide, by norm_num, by norm_num, vecE0_ne_zero, constraintC5_two_vecE0,
    hfeasP2, ⟨fun _ ↦ 2, hfeas1, fun W varpi hW ↦ ?_⟩, fun W varpi hoptW ↦ ?_⟩
  · rw [hval1]; exact (hlower_and_eq W varpi hW).1
  · have hWeq : W = 1 :=
      (hlower_and_eq W varpi hoptW.1).2 (by linarith [hoptW.2 _ _ hfeas1, hval1])
    refine ⟨hWeq, hWeq ▸ hrank1, ?_⟩
    rw [constraintC10_def, hWeq, hrank1]; decide

end Papers.arxiv_2304_02398
