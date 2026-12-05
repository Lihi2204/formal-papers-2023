module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodan Shao, Rui Zhang, "Target-Mounted
   Intelligent Reflecting Surface for Secure Wireless Sensing", arXiv:2308.02676 (v1),
   https://arxiv.org/abs/2308.02676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Channel and Signal Models for Target-Mounted IRS Secure Wireless Sensing

Formalizes Section II (Channel Model and Signal Model) of Xiaodan Shao and Rui Zhang,
"Target-Mounted Intelligent Reflecting Surface for Secure Wireless Sensing" (`arXiv:2308.02676v1`).

## Main declarations

- `steeringVec`: one-dimensional uniform array steering vector `\eqref{anz}`.
- `irsSteerLrsInc`, `irsSteerLrsRef`, `irsSteerUrsInc`, `irsSteerUrsRef`, `lrsSteerTx`,
  `lrsSteerRx`, `ursSteerTx`, `ursSteerRx`: two-dimensional Kronecker-product UPA steering
  vectors `\eqref{abb1}`–`\eqref{nu}`.
- `channelIrsToLrs`, `channelLrsToIrs`, `channelIrsToUrs`, `channelUrsToIrs`: rank-one line-of-sight
  channel matrices `\eqref{LL}`.
- `vecU`, `vecV`, `vecR`, `vecG`: effective cascaded IRS channel vectors `\eqref{uo}`, `\eqref{vo}`,
  `\eqref{ro}`, `\eqref{go}` and their Hadamard/Kronecker identities.
- `qLL`, `qLU`, `qUL`, `qUU`, `qOL`, `qOU`: instantaneous received signal powers in Cases 1 and 2
  (`\eqref{qll}`, `\eqref{qlu}`, `\eqref{qul}`, `\eqref{quu}`) and phase-averaged received signal
  powers in Case 3 (`\eqref{oll}`–`\eqref{3qOL}`).

## Source correspondence

- Compiled equations `(1)`–`(9)` (`\eqref{anz}`–`\eqref{nu}`, Section II.A,
  `ISAC_Mag_1.tex:149-188`).
- Compiled equations `(10)`–`(40)` (`\eqref{LL}`–`\eqref{3qOL}`, Section II.A–II.B,
  `ISAC_Mag_1.tex:189-370`).

## Formalization notes

- In Eq. (25) `\eqref{vo}` (`ISAC_Mag_1.tex:288`), the intermediate Hadamard product omits complex
  conjugation on $\mathbf{a}_l(\phi_L, \eta_L)$; `vecV` uses the conjugated Hadamard product so
  that both expressions agree with the cascaded link identity Eq. (23) `\eqref{qlu}`.
-/

public section

namespace Papers.arxiv_2308_02676

open Matrix Complex Real MeasureTheory intervalIntegral
open scoped Kronecker Matrix

/-! ### 1D and 2D Steering Vectors -/

/-- One-dimensional steering vector of size `B`, element spacing `d`, wavelength `lam`, and
directional cosine `zeta` (`\eqref{anz}`): entry `n` is $\exp(j \frac{2\pi d}{\lambda} n \zeta)$. -/
@[expose] noncomputable def steeringVec (B : ℕ) (d lam zeta : ℝ) : Matrix (Fin B) (Fin 1) ℂ :=
  fun (n : Fin B) (_ : Fin 1) ↦
    Complex.exp (Complex.I * (2 * Real.pi * d / lam * ((n : ℕ) : ℝ) * zeta))

lemma steeringVec_def (B : ℕ) (d lam zeta : ℝ) :
    steeringVec B d lam zeta =
      fun (n : Fin B) (_ : Fin 1) ↦
        Complex.exp (Complex.I * (2 * Real.pi * d / lam * ((n : ℕ) : ℝ) * zeta)) :=
  rfl

@[simp]
lemma steeringVec_apply (B : ℕ) (d lam zeta : ℝ) (n : Fin B) (j : Fin 1) :
    steeringVec B d lam zeta n j =
      Complex.exp (Complex.I * (2 * Real.pi * d / lam * ((n : ℕ) : ℝ) * zeta)) :=
  rfl

/-- Each entry of `steeringVec` has unit modulus. -/
lemma norm_steeringVec_apply (B : ℕ) (d lam zeta : ℝ) (n : Fin B) :
    ‖steeringVec B d lam zeta n 0‖ = 1 := by
  simp only [steeringVec_apply]
  have h : Complex.I * (2 * Real.pi * d / lam * ((n : ℕ) : ℝ) * zeta) =
      ((2 * Real.pi * d / lam * ((n : ℕ) : ℝ) * zeta : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Entrywise complex conjugation negates the directional cosine in `steeringVec`. -/
lemma map_star_steeringVec (B : ℕ) (d lam zeta : ℝ) :
    Matrix.map (steeringVec B d lam zeta) star = steeringVec B d lam (-zeta) := by
  ext n j
  simp only [Matrix.map_apply, steeringVec_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The Hadamard product of two 1D steering vectors adds their directional cosines. -/
lemma steeringVec_hadamard_steeringVec (B : ℕ) (d lam zeta₁ zeta₂ : ℝ) :
    steeringVec B d lam zeta₁ ⊙ steeringVec B d lam zeta₂ =
      steeringVec B d lam (zeta₁ + zeta₂) := by
  ext n j
  simp only [Matrix.hadamard_apply, steeringVec_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Mixed-product property for the Hadamard product and Kronecker product of matrices. -/
lemma kronecker_hadamard_kronecker {l m n p : Type*} (A₁ A₂ : Matrix l m ℂ)
    (B₁ B₂ : Matrix n p ℂ) :
    (A₁ ⊗ₖ B₁) ⊙ (A₂ ⊗ₖ B₂) = (A₁ ⊙ A₂) ⊗ₖ (B₁ ⊙ B₂) := by
  ext ⟨i, k⟩ ⟨j, r⟩
  simp only [Matrix.hadamard_apply, Matrix.kroneckerMap_apply]
  ring

/-- Quadratic form identity $\mathbf{x}^H \mathrm{diag}(\boldsymbol{\theta}) \mathbf{y} =
(\mathbf{x} \odot \mathbf{y}^*)^H \boldsymbol{\theta}$ for column vectors. -/
lemma conjTranspose_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y θ : Matrix ι (Fin 1) ℂ) :
    xᴴ * Matrix.diagonal (fun i ↦ θ i 0) * y =
      (x ⊙ Matrix.map y star)ᴴ * θ := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.of_apply,
    Matrix.hadamard_apply, Matrix.map_apply, Complex.star_def, Finset.sum_mul, Fin.zero_eta]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, map_mul, starRingEnd_self_apply]
    ring
  · intro b _ hb
    simp [hb]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-! ### Directional Cosines and 2D UPA Steering Vectors -/

/-- Incident azimuth directional cosine $\zeta_l^a = \sin\phi_L \cos\eta_L$ at the IRS
w.r.t. LRS. -/
@[expose] noncomputable def zetaLA (phiL etaL : ℝ) : ℝ := Real.sin phiL * Real.cos etaL

/-- Incident elevation directional cosine $\zeta_l^e = \sin\phi_L \sin\eta_L$ at the IRS
w.r.t. LRS. -/
@[expose] noncomputable def zetaLE (phiL etaL : ℝ) : ℝ := Real.sin phiL * Real.sin etaL

/-- Reflected azimuth directional cosine $\zeta_l^{\bar{a}} = \sin(\pi-\phi_L)\cos(\pi+\eta_L)$
at the IRS w.r.t. LRS (`\eqref{abb1}`). -/
@[expose] noncomputable def zetaLBarA (phiL etaL : ℝ) : ℝ :=
  Real.sin (Real.pi - phiL) * Real.cos (Real.pi + etaL)

/-- Reflected elevation directional cosine $\zeta_l^{\bar{e}} = \sin(\pi-\phi_L)\sin(\pi+\eta_L)$
at the IRS w.r.t. LRS (`\eqref{abb1}`). -/
@[expose] noncomputable def zetaLBarE (phiL etaL : ℝ) : ℝ :=
  Real.sin (Real.pi - phiL) * Real.sin (Real.pi + etaL)

/-- Incident azimuth directional cosine $\zeta_u^a = \sin\phi_U \cos\eta_U$ at the IRS
w.r.t. URS. -/
@[expose] noncomputable def zetaUA (phiU etaU : ℝ) : ℝ := Real.sin phiU * Real.cos etaU

/-- Incident elevation directional cosine $\zeta_u^e = \sin\phi_U \sin\eta_U$ at the IRS
w.r.t. URS. -/
@[expose] noncomputable def zetaUE (phiU etaU : ℝ) : ℝ := Real.sin phiU * Real.sin etaU

/-- Reflected azimuth directional cosine $\zeta_u^{\bar{a}} = \sin(\pi-\phi_U)\cos(\pi+\eta_U)$
at the IRS w.r.t. URS (`\eqref{abbb1}`). -/
@[expose] noncomputable def zetaUBarA (phiU etaU : ℝ) : ℝ :=
  Real.sin (Real.pi - phiU) * Real.cos (Real.pi + etaU)

/-- Reflected elevation directional cosine $\zeta_u^{\bar{e}} = -\sin\phi_U \sin\eta_U$
at the IRS w.r.t. URS (`\eqref{abbb1}`). -/
@[expose] noncomputable def zetaUBarE (phiU etaU : ℝ) : ℝ := -(Real.sin phiU * Real.sin etaU)

lemma zetaLBarA_eq_neg (phiL etaL : ℝ) : zetaLBarA phiL etaL = -zetaLA phiL etaL := by
  simp only [zetaLBarA, zetaLA, Real.sin_pi_sub, add_comm Real.pi etaL, Real.cos_add_pi]
  ring

lemma zetaLBarE_eq_neg (phiL etaL : ℝ) : zetaLBarE phiL etaL = -zetaLE phiL etaL := by
  simp only [zetaLBarE, zetaLE, Real.sin_pi_sub, add_comm Real.pi etaL, Real.sin_add_pi]
  ring

lemma zetaUBarA_eq_neg (phiU etaU : ℝ) : zetaUBarA phiU etaU = -zetaUA phiU etaU := by
  simp only [zetaUBarA, zetaUA, Real.sin_pi_sub, add_comm Real.pi etaU, Real.cos_add_pi]
  ring

lemma zetaUBarE_eq_neg (phiU etaU : ℝ) : zetaUBarE phiU etaU = -zetaUE phiU etaU := rfl

/-- LRS transmit azimuth directional cosine $\varphi_t^a = \sin\phi_L \sin\eta_L$
(`\eqref{ab1}`). -/
@[expose] noncomputable def varphiTA (phiL etaL : ℝ) : ℝ := Real.sin phiL * Real.sin etaL

/-- LRS transmit elevation directional cosine $\varphi_t^e = \cos\phi_L$ (`\eqref{ab1}`). -/
@[expose] noncomputable def varphiTE (phiL : ℝ) : ℝ := Real.cos phiL

/-- LRS receive azimuth directional cosine $\varphi_r^a = \sin(\pi-\phi_L)\sin(\pi+\eta_L)$
(`\eqref{ab1}`). -/
@[expose] noncomputable def varphiRA (phiL etaL : ℝ) : ℝ :=
  Real.sin (Real.pi - phiL) * Real.sin (Real.pi + etaL)

/-- LRS receive elevation directional cosine $\varphi_r^e = \cos(\pi-\phi_L)$ (`\eqref{ab1}`). -/
@[expose] noncomputable def varphiRE (phiL : ℝ) : ℝ := Real.cos (Real.pi - phiL)

/-- URS transmit azimuth directional cosine $\upsilon_t^a = \sin\phi_U \sin\eta_U$
(`\eqref{nu}`). -/
@[expose] noncomputable def upsilonTA (phiU etaU : ℝ) : ℝ := Real.sin phiU * Real.sin etaU

/-- URS transmit elevation directional cosine $\upsilon_t^e = \cos\phi_U$ (`\eqref{nu}`). -/
@[expose] noncomputable def upsilonTE (phiU : ℝ) : ℝ := Real.cos phiU

/-- URS receive azimuth directional cosine $\upsilon_r^a = \sin(\pi-\phi_U)\sin(\pi+\eta_U)$
(`\eqref{nu}`). -/
@[expose] noncomputable def upsilonRA (phiU etaU : ℝ) : ℝ :=
  Real.sin (Real.pi - phiU) * Real.sin (Real.pi + etaU)

/-- URS receive elevation directional cosine $\upsilon_r^e = \cos(\pi-\phi_U)$ (`\eqref{nu}`). -/
@[expose] noncomputable def upsilonRE (phiU : ℝ) : ℝ := Real.cos (Real.pi - phiU)

lemma varphiRA_eq_neg (phiL etaL : ℝ) : varphiRA phiL etaL = -varphiTA phiL etaL := by
  simp only [varphiRA, varphiTA, Real.sin_pi_sub, add_comm Real.pi etaL, Real.sin_add_pi]
  ring

lemma varphiRE_eq_neg (phiL : ℝ) : varphiRE phiL = -varphiTE phiL := by
  simp only [varphiRE, varphiTE, Real.cos_pi_sub]

lemma upsilonRA_eq_neg (phiU etaU : ℝ) : upsilonRA phiU etaU = -upsilonTA phiU etaU := by
  simp only [upsilonRA, upsilonTA, Real.sin_pi_sub, add_comm Real.pi etaU, Real.sin_add_pi]
  ring

lemma upsilonRE_eq_neg (phiU : ℝ) : upsilonRE phiU = -upsilonTE phiU := by
  simp only [upsilonRE, upsilonTE, Real.cos_pi_sub]

/-- 2D incident steering vector $\mathbf{a}_l(\phi_L, \eta_L)$ at the IRS w.r.t. LRS
(`\eqref{abb1}`). -/
noncomputable def irsSteerLrsInc (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  steeringVec Nx d lam (zetaLA phiL etaL) ⊗ₖ steeringVec Ny d lam (zetaLE phiL etaL)

lemma irsSteerLrsInc_def (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    irsSteerLrsInc Nx Ny d lam phiL etaL =
      steeringVec Nx d lam (zetaLA phiL etaL) ⊗ₖ steeringVec Ny d lam (zetaLE phiL etaL) := by
  delta irsSteerLrsInc; rfl

/-- 2D reflected steering vector $\mathbf{a}_l(\pi-\phi_L, \pi+\eta_L)$ at the IRS w.r.t. LRS
(`\eqref{abb1}`). -/
noncomputable def irsSteerLrsRef (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  steeringVec Nx d lam (zetaLBarA phiL etaL) ⊗ₖ steeringVec Ny d lam (zetaLBarE phiL etaL)

lemma irsSteerLrsRef_def (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    irsSteerLrsRef Nx Ny d lam phiL etaL =
      steeringVec Nx d lam (zetaLBarA phiL etaL) ⊗ₖ steeringVec Ny d lam (zetaLBarE phiL etaL) := by
  delta irsSteerLrsRef; rfl

/-- 2D incident steering vector $\mathbf{a}_u(\phi_U, \eta_U)$ at the IRS w.r.t. URS
(`\eqref{abbb1}`). -/
noncomputable def irsSteerUrsInc (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  steeringVec Nx d lam (zetaUA phiU etaU) ⊗ₖ steeringVec Ny d lam (zetaUE phiU etaU)

lemma irsSteerUrsInc_def (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    irsSteerUrsInc Nx Ny d lam phiU etaU =
      steeringVec Nx d lam (zetaUA phiU etaU) ⊗ₖ steeringVec Ny d lam (zetaUE phiU etaU) := by
  delta irsSteerUrsInc; rfl

/-- 2D reflected steering vector $\mathbf{a}_u(\pi-\phi_U, \pi+\eta_U)$ at the IRS w.r.t. URS
(`\eqref{abbb1}`). -/
noncomputable def irsSteerUrsRef (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  steeringVec Nx d lam (zetaUBarA phiU etaU) ⊗ₖ steeringVec Ny d lam (zetaUBarE phiU etaU)

lemma irsSteerUrsRef_def (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    irsSteerUrsRef Nx Ny d lam phiU etaU =
      steeringVec Nx d lam (zetaUBarA phiU etaU) ⊗ₖ steeringVec Ny d lam (zetaUBarE phiU etaU) := by
  delta irsSteerUrsRef; rfl

/-- 2D transmit steering vector $\mathbf{b}(\phi_L, \eta_L)$ at the LRS (`\eqref{ab1}`). -/
noncomputable def lrsSteerTx (My Mz : ℕ) (d lam phiL etaL : ℝ) :
    Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ :=
  steeringVec My d lam (varphiTA phiL etaL) ⊗ₖ steeringVec Mz d lam (varphiTE phiL)

lemma lrsSteerTx_def (My Mz : ℕ) (d lam phiL etaL : ℝ) :
    lrsSteerTx My Mz d lam phiL etaL =
      steeringVec My d lam (varphiTA phiL etaL) ⊗ₖ steeringVec Mz d lam (varphiTE phiL) := by
  delta lrsSteerTx; rfl

/-- 2D receive steering vector $\mathbf{b}(\pi-\phi_L, \pi+\eta_L)$ at the LRS
(`\eqref{ab1}`). -/
noncomputable def lrsSteerRx (My Mz : ℕ) (d lam phiL etaL : ℝ) :
    Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ :=
  steeringVec My d lam (varphiRA phiL etaL) ⊗ₖ steeringVec Mz d lam (varphiRE phiL)

lemma lrsSteerRx_def (My Mz : ℕ) (d lam phiL etaL : ℝ) :
    lrsSteerRx My Mz d lam phiL etaL =
      steeringVec My d lam (varphiRA phiL etaL) ⊗ₖ steeringVec Mz d lam (varphiRE phiL) := by
  delta lrsSteerRx; rfl

/-- 2D transmit steering vector $\mathbf{c}(\phi_U, \eta_U)$ at the URS (`\eqref{nu}`). -/
noncomputable def ursSteerTx (Dy Dz : ℕ) (d lam phiU etaU : ℝ) :
    Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ :=
  steeringVec Dy d lam (upsilonTA phiU etaU) ⊗ₖ steeringVec Dz d lam (upsilonTE phiU)

lemma ursSteerTx_def (Dy Dz : ℕ) (d lam phiU etaU : ℝ) :
    ursSteerTx Dy Dz d lam phiU etaU =
      steeringVec Dy d lam (upsilonTA phiU etaU) ⊗ₖ steeringVec Dz d lam (upsilonTE phiU) := by
  delta ursSteerTx; rfl

/-- 2D receive steering vector $\mathbf{c}(\pi-\phi_U, \pi+\eta_U)$ at the URS
(`\eqref{nu}`). -/
noncomputable def ursSteerRx (Dy Dz : ℕ) (d lam phiU etaU : ℝ) :
    Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ :=
  steeringVec Dy d lam (upsilonRA phiU etaU) ⊗ₖ steeringVec Dz d lam (upsilonRE phiU)

lemma ursSteerRx_def (Dy Dz : ℕ) (d lam phiU etaU : ℝ) :
    ursSteerRx Dy Dz d lam phiU etaU =
      steeringVec Dy d lam (upsilonRA phiU etaU) ⊗ₖ steeringVec Dz d lam (upsilonRE phiU) := by
  delta ursSteerRx; rfl

/-- Reciprocity of LRS receive and transmit steering vectors:
$\mathbf{b}(\pi-\phi_L, \pi+\eta_L) = \mathbf{b}^*(\phi_L, \eta_L)$. -/
lemma lrsSteerRx_eq_map_star (My Mz : ℕ) (d lam phiL etaL : ℝ) :
    lrsSteerRx My Mz d lam phiL etaL = Matrix.map (lrsSteerTx My Mz d lam phiL etaL) star := by
  ext ⟨i, k⟩ ⟨j, r⟩
  simp only [lrsSteerRx, lrsSteerTx, Matrix.kroneckerMap_apply, Matrix.map_apply,
    varphiRA_eq_neg, varphiRE_eq_neg, ← map_star_steeringVec, Complex.star_def, map_mul]

/-- Reciprocity of URS receive and transmit steering vectors:
$\mathbf{c}(\pi-\phi_U, \pi+\eta_U) = \mathbf{c}^*(\phi_U, \eta_U)$. -/
lemma ursSteerRx_eq_map_star (Dy Dz : ℕ) (d lam phiU etaU : ℝ) :
    ursSteerRx Dy Dz d lam phiU etaU = Matrix.map (ursSteerTx Dy Dz d lam phiU etaU) star := by
  ext ⟨i, k⟩ ⟨j, r⟩
  simp only [ursSteerRx, ursSteerTx, Matrix.kroneckerMap_apply, Matrix.map_apply,
    upsilonRA_eq_neg, upsilonRE_eq_neg, ← map_star_steeringVec, Complex.star_def, map_mul]

/-- For a mono-static LRS beamformer $\mathbf{w}_L$, $\mathbf{w}_L^T \mathbf{b}_{\mathrm{rx}} =
\mathbf{b}_{\mathrm{tx}}^H \mathbf{w}_L$. -/
lemma lrs_rx_beam_eq_tx_beam (My Mz : ℕ) (d lam phiL etaL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ) :
    (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) =
      ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) := by
  rw [lrsSteerRx_eq_map_star]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For a mono-static URS beamformer $\mathbf{w}_U$, $\mathbf{w}_U^T \mathbf{c}_{\mathrm{rx}} =
\mathbf{c}_{\mathrm{tx}}^H \mathbf{w}_U$. -/
lemma urs_rx_beam_eq_tx_beam (Dy Dz : ℕ) (d lam phiU etaU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ) :
    (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) =
      ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) := by
  rw [ursSteerRx_eq_map_star]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### LoS Channel Matrices and Cascaded IRS Channel Vectors -/

/-- Complex channel gain $\alpha = e^{j\nu}\bar{\alpha}$ (`\eqref{LL}`). -/
noncomputable def losComplexGain (alphaBar nu : ℝ) : ℂ :=
  Complex.exp (Complex.I * nu) * (alphaBar : ℂ)

lemma losComplexGain_def (alphaBar nu : ℝ) :
    losComplexGain alphaBar nu = Complex.exp (Complex.I * nu) * (alphaBar : ℂ) := by
  delta losComplexGain; rfl

/-- IRS$\rightarrow$LRS LoS channel matrix $\mathbf{H}_{LI}$ (`\eqref{LL}`). -/
noncomputable def channelIrsToLrs (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL : ℝ) :
    Matrix (Fin My × Fin Mz) (Fin Nx × Fin Ny) ℂ :=
  losComplexGain alphaBarL nuL •
    (lrsSteerRx My Mz d lam phiL etaL * (irsSteerLrsRef Nx Ny d lam phiL etaL)ᴴ)

lemma channelIrsToLrs_def (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL : ℝ) :
    channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL =
      losComplexGain alphaBarL nuL •
        (lrsSteerRx My Mz d lam phiL etaL * (irsSteerLrsRef Nx Ny d lam phiL etaL)ᴴ) := by
  delta channelIrsToLrs; rfl

/-- LRS$\rightarrow$IRS LoS channel matrix $\mathbf{H}_{IL}$ (`\eqref{LL}`). -/
noncomputable def channelLrsToIrs (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin My × Fin Mz) ℂ :=
  losComplexGain alphaBarL nuL •
    (irsSteerLrsInc Nx Ny d lam phiL etaL * (lrsSteerTx My Mz d lam phiL etaL)ᴴ)

lemma channelLrsToIrs_def (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL : ℝ) :
    channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL =
      losComplexGain alphaBarL nuL •
        (irsSteerLrsInc Nx Ny d lam phiL etaL * (lrsSteerTx My Mz d lam phiL etaL)ᴴ) := by
  delta channelLrsToIrs; rfl

/-- IRS$\rightarrow$URS LoS channel matrix $\mathbf{H}_{UI}$ (`\eqref{LL}`). -/
noncomputable def channelIrsToUrs (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU : ℝ) :
    Matrix (Fin Dy × Fin Dz) (Fin Nx × Fin Ny) ℂ :=
  losComplexGain alphaBarU nuU •
    (ursSteerRx Dy Dz d lam phiU etaU * (irsSteerUrsRef Nx Ny d lam phiU etaU)ᴴ)

lemma channelIrsToUrs_def (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU : ℝ) :
    channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU =
      losComplexGain alphaBarU nuU •
        (ursSteerRx Dy Dz d lam phiU etaU * (irsSteerUrsRef Nx Ny d lam phiU etaU)ᴴ) := by
  delta channelIrsToUrs; rfl

/-- URS$\rightarrow$IRS LoS channel matrix $\mathbf{H}_{IU}$ (`\eqref{LL}`). -/
noncomputable def channelUrsToIrs (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Dy × Fin Dz) ℂ :=
  losComplexGain alphaBarU nuU •
    (irsSteerUrsInc Nx Ny d lam phiU etaU * (ursSteerTx Dy Dz d lam phiU etaU)ᴴ)

lemma channelUrsToIrs_def (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU : ℝ) :
    channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU =
      losComplexGain alphaBarU nuU •
        (irsSteerUrsInc Nx Ny d lam phiU etaU * (ursSteerTx Dy Dz d lam phiU etaU)ᴴ) := by
  delta channelUrsToIrs; rfl

/-- Effective IRS channel vector $\mathbf{u}$ for LRS$\rightarrow$IRS$\rightarrow$LRS
(`\eqref{uo}`). -/
noncomputable def vecU (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  irsSteerLrsRef Nx Ny d lam phiL etaL ⊙ Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star

lemma vecU_def (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    vecU Nx Ny d lam phiL etaL =
      irsSteerLrsRef Nx Ny d lam phiL etaL ⊙
        Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star := by
  delta vecU; rfl

/-- Effective IRS channel vector $\mathbf{v}$ for LRS$\rightarrow$IRS$\rightarrow$URS
(`\eqref{vo}`, repaired with conjugation on $\mathbf{a}_l(\phi_L, \eta_L)$). -/
noncomputable def vecV (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  irsSteerUrsRef Nx Ny d lam phiU etaU ⊙ Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star

lemma vecV_def (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    vecV Nx Ny d lam phiL etaL phiU etaU =
      irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
        Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star := by
  delta vecV; rfl

/-- Effective IRS channel vector $\mathbf{r}$ for URS$\rightarrow$IRS$\rightarrow$LRS
(`\eqref{ro}`). -/
noncomputable def vecR (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  irsSteerLrsRef Nx Ny d lam phiL etaL ⊙ Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star

lemma vecR_def (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    vecR Nx Ny d lam phiL etaL phiU etaU =
      irsSteerLrsRef Nx Ny d lam phiL etaL ⊙
        Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star := by
  delta vecR; rfl

/-- Effective IRS channel vector $\mathbf{g}$ for URS$\rightarrow$IRS$\rightarrow$URS
(`\eqref{go}`). -/
noncomputable def vecG (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  irsSteerUrsRef Nx Ny d lam phiU etaU ⊙ Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star

lemma vecG_def (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    vecG Nx Ny d lam phiU etaU =
      irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
        Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star := by
  delta vecG; rfl

private lemma map_star_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    Matrix.map (A ⊗ₖ B) star = Matrix.map A star ⊗ₖ Matrix.map B star := by
  ext ⟨i, k⟩ ⟨j, r⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Complex.star_def, map_mul]

/-- Kronecker-product expansion of $\mathbf{u}$ (`\eqref{uo}`). -/
theorem vecU_eq_kronecker (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    vecU Nx Ny d lam phiL etaL =
      steeringVec Nx d lam (zetaLBarA phiL etaL - zetaLA phiL etaL) ⊗ₖ
        steeringVec Ny d lam (zetaLBarE phiL etaL - zetaLE phiL etaL) := by
  simp only [vecU, irsSteerLrsRef, irsSteerLrsInc, map_star_kronecker, map_star_steeringVec,
    kronecker_hadamard_kronecker, steeringVec_hadamard_steeringVec, sub_eq_add_neg]

/-- Kronecker-product expansion of $\mathbf{v}$ (`\eqref{vo}`). -/
theorem vecV_eq_kronecker (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    vecV Nx Ny d lam phiL etaL phiU etaU =
      steeringVec Nx d lam (zetaUBarA phiU etaU - zetaLA phiL etaL) ⊗ₖ
        steeringVec Ny d lam (zetaUBarE phiU etaU - zetaLE phiL etaL) := by
  simp only [vecV, irsSteerUrsRef, irsSteerLrsInc, map_star_kronecker, map_star_steeringVec,
    kronecker_hadamard_kronecker, steeringVec_hadamard_steeringVec, sub_eq_add_neg]

/-- Kronecker-product expansion of $\mathbf{r}$ (`\eqref{ro}`). -/
theorem vecR_eq_kronecker (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    vecR Nx Ny d lam phiL etaL phiU etaU =
      steeringVec Nx d lam (zetaLBarA phiL etaL - zetaUA phiU etaU) ⊗ₖ
        steeringVec Ny d lam (zetaLBarE phiL etaL - zetaUE phiU etaU) := by
  simp only [vecR, irsSteerLrsRef, irsSteerUrsInc, map_star_kronecker, map_star_steeringVec,
    kronecker_hadamard_kronecker, steeringVec_hadamard_steeringVec, sub_eq_add_neg]

/-- Kronecker-product expansion of $\mathbf{g}$ (`\eqref{go}`). -/
theorem vecG_eq_kronecker (Nx Ny : ℕ) (d lam phiU etaU : ℝ) :
    vecG Nx Ny d lam phiU etaU =
      steeringVec Nx d lam (zetaUBarA phiU etaU - zetaUA phiU etaU) ⊗ₖ
        steeringVec Ny d lam (zetaUBarE phiU etaU - zetaUE phiU etaU) := by
  simp only [vecG, irsSteerUrsRef, irsSteerUrsInc, map_star_kronecker, map_star_steeringVec,
    kronecker_hadamard_kronecker, steeringVec_hadamard_steeringVec, sub_eq_add_neg]

/-- Every entry of `vecU` has unit modulus. -/
lemma norm_vecU_apply (Nx Ny : ℕ) (d lam phiL etaL : ℝ) (n : Fin Nx × Fin Ny) :
    ‖vecU Nx Ny d lam phiL etaL n (0, 0)‖ = 1 := by
  rw [vecU_eq_kronecker]
  simp only [Matrix.kroneckerMap_apply, norm_mul, norm_steeringVec_apply, mul_one]

/-- Every entry of `vecG` has unit modulus. -/
lemma norm_vecG_apply (Nx Ny : ℕ) (d lam phiU etaU : ℝ) (n : Fin Nx × Fin Ny) :
    ‖vecG Nx Ny d lam phiU etaU n (0, 0)‖ = 1 := by
  rw [vecG_eq_kronecker]
  simp only [Matrix.kroneckerMap_apply, norm_mul, norm_steeringVec_apply, mul_one]

/-! ### Received Signal Powers in Cases 1, 2, and 3 -/

/-- Received signal power $Q_{LS}$ at the IRS from the LRS (`\eqref{PLI}`). -/
noncomputable def qLS (My Mz : ℕ) (d lam phiL etaL alphaBarL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ) (xt : ℂ) : ℝ :=
  ‖(alphaBarL : ℂ) * ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt‖ ^ 2

lemma qLS_def (My Mz : ℕ) (d lam phiL etaL alphaBarL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ) (xt : ℂ) :
    qLS My Mz d lam phiL etaL alphaBarL wL xt =
      ‖(alphaBarL : ℂ) * ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt‖ ^ 2 := by
  delta qLS; rfl

/-- Received signal power $Q_{US}$ at the IRS from the URS (`\eqref{PUI}`). -/
noncomputable def qUS (Dy Dz : ℕ) (d lam phiU etaU alphaBarU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ) (st : ℂ) : ℝ :=
  ‖(alphaBarU : ℂ) * (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) * st‖ ^ 2

lemma qUS_def (Dy Dz : ℕ) (d lam phiU etaU alphaBarU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ) (st : ℂ) :
    qUS Dy Dz d lam phiU etaU alphaBarU wU st =
      ‖(alphaBarU : ℂ) * (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) * st‖ ^ 2 := by
  delta qUS; rfl

/-- Cascaded LRS$\rightarrow$IRS$\rightarrow$LRS received signal power $Q_{LL}$ (`\eqref{qll}`). -/
noncomputable def qLL (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ) : ℝ :=
  ‖((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
      Matrix.diagonal (fun n ↦ theta n (0, 0)) *
      channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) * xt‖ ^ 2

lemma qLL_def (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ) :
    qLL Nx Ny My Mz d lam phiL etaL alphaBarL nuL wL theta xt =
      ‖((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) *
        xt‖ ^ 2 := by
  delta qLL; rfl

/-- Cascaded LRS$\rightarrow$IRS$\rightarrow$URS received signal power $Q_{LU}$ (`\eqref{qlu}`). -/
noncomputable def qLU (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU
    nuL nuU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ) : ℝ :=
  ‖((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
      Matrix.diagonal (fun n ↦ theta n (0, 0)) *
      channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) * xt‖ ^ 2

lemma qLU_def (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU
    nuL nuU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ) :
    qLU Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU nuL nuU wL wU theta xt =
      ‖((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) *
        xt‖ ^ 2 := by
  delta qLU; rfl

/-- Cascaded URS$\rightarrow$IRS$\rightarrow$LRS received signal power $Q_{UL}$ (`\eqref{qul}`). -/
noncomputable def qUL (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU
    nuL nuU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ) : ℝ :=
  ‖((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
      Matrix.diagonal (fun n ↦ theta n (0, 0)) *
      channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) * st‖ ^ 2

lemma qUL_def (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU
    nuL nuU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ) :
    qUL Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU nuL nuU wL wU theta st =
      ‖((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) *
        st‖ ^ 2 := by
  delta qUL; rfl

/-- Cascaded URS$\rightarrow$IRS$\rightarrow$URS received signal power $Q_{UU}$ (`\eqref{quu}`). -/
noncomputable def qUU (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ) : ℝ :=
  ‖((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
      Matrix.diagonal (fun n ↦ theta n (0, 0)) *
      channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) * st‖ ^ 2

lemma qUU_def (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ) :
    qUU Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU wU theta st =
      ‖((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) *
        st‖ ^ 2 := by
  delta qUU; rfl

private lemma rankOne_cascade_entry {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₂] (w₁ : Matrix ι₁ (Fin 1 × Fin 1) ℂ) (b₁ : Matrix ι₁ (Fin 1 × Fin 1) ℂ)
    (a₁ a₂ : Matrix ι₂ (Fin 1 × Fin 1) ℂ) (b₂ w₂ : Matrix ι₃ (Fin 1 × Fin 1) ℂ)
    (theta : Matrix ι₂ (Fin 1 × Fin 1) ℂ) (α₁ α₂ : ℂ) :
    ((w₁ᵀ * (α₁ • (b₁ * a₁ᴴ)) * Matrix.diagonal (fun n ↦ theta n (0, 0)) *
        (α₂ • (a₂ * b₂ᴴ)) * w₂) (0, 0) (0, 0)) =
      α₁ * α₂ * (w₁ᵀ * b₁) (0, 0) (0, 0) *
        ((a₁ ⊙ Matrix.map a₂ star)ᴴ * theta) (0, 0) (0, 0) *
        (b₂ᴴ * w₂) (0, 0) (0, 0) := by
  have hdiag : a₁ᴴ * Matrix.diagonal (fun n ↦ theta n (0, 0)) * a₂ =
      (a₁ ⊙ Matrix.map a₂ star)ᴴ * theta := by
    ext i j
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.of_apply,
      Matrix.hadamard_apply, Matrix.map_apply, Complex.star_def, Finset.sum_mul, Fin.zero_eta]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, map_mul, starRingEnd_self_apply]
      ring
    · intro b _ hb
      simp [hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hassoc :
      w₁ᵀ * (α₁ • (b₁ * a₁ᴴ)) * Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          (α₂ • (a₂ * b₂ᴴ)) * w₂ =
        (α₁ * α₂) • ((w₁ᵀ * b₁) * (a₁ᴴ * Matrix.diagonal (fun n ↦ theta n (0, 0)) * a₂) *
          (b₂ᴴ * w₂)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm α₂ α₁]
  rw [hassoc, hdiag]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul]
  ring

private lemma norm_losComplexGain (alphaBar nu : ℝ) :
    ‖losComplexGain alphaBar nu‖ = |alphaBar| := by
  simp only [losComplexGain, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h : Complex.I * (nu : ℂ) = (nu : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Closed-form received power $Q_{LL}$ at LRS in Case 1 (`\eqref{qll}`). -/
theorem qLL_eq (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL nuL PL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ)
    (hPL : PL ≠ 0) (hx : ‖xt‖ ^ 2 = PL) :
    qLL Nx Ny My Mz d lam phiL etaL alphaBarL nuL wL theta xt =
      (qLS My Mz d lam phiL etaL alphaBarL wL xt ^ 2 / PL) *
        ‖((vecU Nx Ny d lam phiL etaL)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  simp only [qLL, qLS, channelIrsToLrs, channelLrsToIrs, vecU]
  rw [rankOne_cascade_entry, lrs_rx_beam_eq_tx_beam]
  simp only [norm_mul, norm_losComplexGain, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [hx, sq_abs alphaBarL]
  field_simp [hPL]

/-- Closed-form received power $Q_{LU}$ at URS in Case 1 (`\eqref{qlu}`). -/
theorem qLU_eq (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU
    nuL nuU PU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt st : ℂ)
    (hPU : PU ≠ 0) (hs : ‖st‖ ^ 2 = PU) :
    qLU Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU nuL nuU wL wU theta xt =
      (qLS My Mz d lam phiL etaL alphaBarL wL xt *
        qUS Dy Dz d lam phiU etaU alphaBarU wU st / PU) *
        ‖((vecV Nx Ny d lam phiL etaL phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  simp only [qLU, qLS, qUS, channelIrsToUrs, channelLrsToIrs, vecV]
  rw [rankOne_cascade_entry]
  simp only [norm_mul, norm_losComplexGain, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [hs, sq_abs alphaBarL, sq_abs alphaBarU]
  field_simp [hPU]

/-- Closed-form received power $Q_{UL}$ at LRS in Case 2 (`\eqref{qul}`). -/
theorem qUL_eq (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU
    nuL nuU PL : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt st : ℂ)
    (hPL : PL ≠ 0) (hx : ‖xt‖ ^ 2 = PL) :
    qUL Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU nuL nuU wL wU theta st =
      (qLS My Mz d lam phiL etaL alphaBarL wL xt *
        qUS Dy Dz d lam phiU etaU alphaBarU wU st / PL) *
        ‖((vecR Nx Ny d lam phiL etaL phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  simp only [qUL, qLS, qUS, channelIrsToLrs, channelUrsToIrs, vecR]
  rw [rankOne_cascade_entry, lrs_rx_beam_eq_tx_beam, ← urs_rx_beam_eq_tx_beam]
  simp only [norm_mul, norm_losComplexGain, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [hx, sq_abs alphaBarL, sq_abs alphaBarU]
  field_simp [hPL]

/-- Closed-form received power $Q_{UU}$ at URS in Case 2 (`\eqref{quu}`). -/
theorem qUU_eq (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU nuU PU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ)
    (hPU : PU ≠ 0) (hs : ‖st‖ ^ 2 = PU) :
    qUU Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU wU theta st =
      (qUS Dy Dz d lam phiU etaU alphaBarU wU st ^ 2 / PU) *
        ‖((vecG Nx Ny d lam phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  simp only [qUU, qUS, channelIrsToUrs, channelUrsToIrs, vecG]
  rw [rankOne_cascade_entry, ← urs_rx_beam_eq_tx_beam]
  simp only [norm_mul, norm_losComplexGain, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [hs, sq_abs alphaBarU]
  field_simp [hPU]

/-! ### Case 3: Phase-Averaged Received Powers under Uniform Random Perturbations -/

/-- Zero-mean property $\int_0^{2\pi} e^{j\nu}\,d\nu = 0$ for a uniform phase on $[0, 2\pi)$
(used in `\eqref{oll}` and `\eqref{3oll}`). -/
lemma integral_exp_I_mul_two_pi :
    (∫ nu in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * nu)) = 0 := by
  rw [integral_exp_mul_complex Complex.I_ne_zero]
  have h1 : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_two_pi_mul_I]
  simp

/-- Zero-mean property $\int_0^{2\pi} e^{-j\nu}\,d\nu = 0$ for a uniform phase on $[0, 2\pi)$. -/
lemma integral_exp_neg_I_mul_two_pi :
    (∫ nu in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * nu)) = 0 := by
  have hc : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have h1 : -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  simp

/-- Phase-averaging decoupling identity for independent uniform phases $\nu_l, \nu_u \in [0, 2\pi)$:
$\frac{1}{(2\pi)^2} \int_0^{2\pi}\!\!\int_0^{2\pi} \|e^{2j\nu_l} A + e^{j(\nu_l+\nu_u)} B\|^2
\,d\nu_u\,d\nu_l = \|A\|^2 + \|B\|^2$ (`\eqref{oll}`). -/
theorem phase_avg_norm_sq_add (A B : ℂ) :
    (1 / (2 * Real.pi)) ^ 2 *
      (∫ nuL in (0 : ℝ)..(2 * Real.pi),
        ∫ nuU in (0 : ℝ)..(2 * Real.pi),
          ‖Complex.exp (2 * Complex.I * nuL) * A +
            Complex.exp (Complex.I * (nuL + nuU)) * B‖ ^ 2) =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hexpand : ∀ nuL nuU : ℝ,
      ‖Complex.exp (2 * Complex.I * nuL) * A + Complex.exp (Complex.I * (nuL + nuU)) * B‖ ^ 2 =
        ‖A‖ ^ 2 + ‖B‖ ^ 2 +
          2 * ((Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) *
            (B * star A)).re) := by
    intro nuL nuU
    have hn1 : ‖Complex.exp (2 * Complex.I * nuL) * A‖ = ‖A‖ := by
      rw [norm_mul]
      have h : 2 * Complex.I * (nuL : ℂ) = ((2 * nuL : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hn2 : ‖Complex.exp (Complex.I * (nuL + nuU)) * B‖ = ‖B‖ := by
      rw [norm_mul]
      have h : Complex.I * ((nuL : ℂ) + nuU) = ((nuL + nuU : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [norm_add_sq_real, hn1, hn2]
    have hinner :
        @inner ℝ ℂ _ (Complex.exp (2 * Complex.I * nuL) * A)
            (Complex.exp (Complex.I * (nuL + nuU)) * B) =
          (Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A)).re := by
      rw [Complex.inner]
      congr 1
      have hconj : starRingEnd ℂ (Complex.exp (2 * Complex.I * nuL)) =
          Complex.exp (-2 * Complex.I * nuL) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        ring
      have hexp_eq : Complex.I * ((nuL : ℂ) + nuU) + -2 * Complex.I * nuL =
          -Complex.I * nuL + Complex.I * nuU := by ring
      calc
        Complex.exp (Complex.I * ((nuL : ℂ) + nuU)) * B *
            starRingEnd ℂ (Complex.exp (2 * Complex.I * nuL) * A)
          = (Complex.exp (Complex.I * ((nuL : ℂ) + nuU)) * Complex.exp (-2 * Complex.I * nuL)) *
              (B * star A) := by
            rw [map_mul, hconj, ← Complex.star_def]
            ring
        _ = Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A) := by
            rw [← Complex.exp_add, hexp_eq, Complex.exp_add]
    rw [hinner]
    ring
  simp_rw [hexpand]
  have hinner_int : ∀ nuL : ℝ,
      (∫ nuU in (0 : ℝ)..(2 * Real.pi),
        (‖A‖ ^ 2 + ‖B‖ ^ 2 +
          2 * ((Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) *
            (B * star A)).re))) =
      (2 * Real.pi) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    intro nuL
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ‖A‖ ^ 2 + ‖B‖ ^ 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hcont : Continuous (fun nuU : ℝ ↦
        2 * ((Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) *
          (B * star A)).re)) := by
      fun_prop
    have hint2 : IntervalIntegrable (fun nuU : ℝ ↦
        2 * ((Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) *
          (B * star A)).re)) volume 0 (2 * Real.pi) :=
      hcont.intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_const_mul]
    have hre : (∫ nuU in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A)).re) =
        (∫ nuU in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A)).re := by
      have hint3 : IntervalIntegrable (fun nuU : ℝ ↦
          Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A))
          volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous (fun nuU : ℝ ↦
          Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) *
            (B * star A))).intervalIntegrable 0 (2 * Real.pi)
      simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint3
    rw [hre]
    have hpull : (∫ nuU in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A)) =
        Complex.exp (-Complex.I * nuL) * (B * star A) *
          (∫ nuU in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * nuU)) := by
      have hfn : (fun nuU : ℝ ↦
          Complex.exp (-Complex.I * nuL) * Complex.exp (Complex.I * nuU) * (B * star A)) =
          (fun nuU : ℝ ↦
            (Complex.exp (-Complex.I * nuL) * (B * star A)) * Complex.exp (Complex.I * nuU)) := by
        ext nuU; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hpull, integral_exp_I_mul_two_pi, mul_zero, Complex.zero_re, mul_zero, add_zero]
  simp_rw [hinner_int]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [hpi]

/-- Symmetric phase-averaging decoupling identity with `nuU` as the dominant phase
(`\eqref{3oll}`). -/
theorem phase_avg_norm_sq_add_symm (A B : ℂ) :
    (1 / (2 * Real.pi)) ^ 2 *
      (∫ nuL in (0 : ℝ)..(2 * Real.pi),
        ∫ nuU in (0 : ℝ)..(2 * Real.pi),
          ‖Complex.exp (2 * Complex.I * nuU) * A +
            Complex.exp (Complex.I * (nuU + nuL)) * B‖ ^ 2) =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hexpand : ∀ nuL nuU : ℝ,
      ‖Complex.exp (2 * Complex.I * nuU) * A + Complex.exp (Complex.I * (nuU + nuL)) * B‖ ^ 2 =
        ‖A‖ ^ 2 + ‖B‖ ^ 2 +
          2 * ((Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) *
            (B * star A)).re) := by
    intro nuL nuU
    have hn1 : ‖Complex.exp (2 * Complex.I * nuU) * A‖ = ‖A‖ := by
      rw [norm_mul]
      have h : 2 * Complex.I * (nuU : ℂ) = ((2 * nuU : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hn2 : ‖Complex.exp (Complex.I * (nuU + nuL)) * B‖ = ‖B‖ := by
      rw [norm_mul]
      have h : Complex.I * ((nuU : ℂ) + nuL) = ((nuU + nuL : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [norm_add_sq_real, hn1, hn2]
    have hinner :
        @inner ℝ ℂ _ (Complex.exp (2 * Complex.I * nuU) * A)
            (Complex.exp (Complex.I * (nuU + nuL)) * B) =
          (Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A)).re := by
      rw [Complex.inner]
      congr 1
      have hconj : starRingEnd ℂ (Complex.exp (2 * Complex.I * nuU)) =
          Complex.exp (-2 * Complex.I * nuU) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        ring
      have hexp_eq : Complex.I * ((nuU : ℂ) + nuL) + -2 * Complex.I * nuU =
          -Complex.I * nuU + Complex.I * nuL := by ring
      calc
        Complex.exp (Complex.I * ((nuU : ℂ) + nuL)) * B *
            starRingEnd ℂ (Complex.exp (2 * Complex.I * nuU) * A)
          = (Complex.exp (Complex.I * ((nuU : ℂ) + nuL)) * Complex.exp (-2 * Complex.I * nuU)) *
              (B * star A) := by
            rw [map_mul, hconj, ← Complex.star_def]
            ring
        _ = Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A) := by
            rw [← Complex.exp_add, hexp_eq, Complex.exp_add]
    rw [hinner]
    ring
  simp_rw [hexpand]
  have hinner_int : ∀ nuL : ℝ,
      (∫ nuU in (0 : ℝ)..(2 * Real.pi),
        (‖A‖ ^ 2 + ‖B‖ ^ 2 +
          2 * ((Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) *
            (B * star A)).re))) =
      (2 * Real.pi) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    intro nuL
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ‖A‖ ^ 2 + ‖B‖ ^ 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hcont : Continuous (fun nuU : ℝ ↦
        2 * ((Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) *
          (B * star A)).re)) := by
      fun_prop
    have hint2 : IntervalIntegrable (fun nuU : ℝ ↦
        2 * ((Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) *
          (B * star A)).re)) volume 0 (2 * Real.pi) :=
      hcont.intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_const_mul]
    have hre : (∫ nuU in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A)).re) =
        (∫ nuU in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A)).re := by
      have hint3 : IntervalIntegrable (fun nuU : ℝ ↦
          Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A))
          volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous (fun nuU : ℝ ↦
          Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) *
            (B * star A))).intervalIntegrable 0 (2 * Real.pi)
      simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint3
    rw [hre]
    have hpull : (∫ nuU in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A)) =
        (Complex.exp (Complex.I * nuL) * (B * star A)) *
          (∫ nuU in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * nuU)) := by
      have hfn : (fun nuU : ℝ ↦
          Complex.exp (-Complex.I * nuU) * Complex.exp (Complex.I * nuL) * (B * star A)) =
          (fun nuU : ℝ ↦
            (Complex.exp (Complex.I * nuL) * (B * star A)) * Complex.exp (-Complex.I * nuU)) := by
        ext nuU; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hpull, integral_exp_neg_I_mul_two_pi, mul_zero, Complex.zero_re, mul_zero, add_zero]
  simp_rw [hinner_int]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [hpi]

/-- Deterministic amplitude $\mathbf{f}_0$ (without random phase $e^{2j\nu_l}$) in Case 3 at LRS
(`\eqref{oll}`). -/
noncomputable def detAmpOL1 (Nx Ny My Mz : ℕ) (d lam phiL etaL alphaBarL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ) : ℂ :=
  (alphaBarL : ℂ) ^ 2 * (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) *
    ((vecU Nx Ny d lam phiL etaL)ᴴ * theta) (0, 0) (0, 0) *
    ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt

/-- Deterministic amplitude $\bar{\mathbf{f}}_0$ (without random phase $e^{j(\nu_l+\nu_u)}$) in
Case 3 at LRS (`\eqref{oll}`). -/
noncomputable def detAmpOL2 (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL
    alphaBarU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ) : ℂ :=
  (alphaBarL : ℂ) * (alphaBarU : ℂ) *
    (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) *
    ((vecR Nx Ny d lam phiL etaL phiU etaU)ᴴ * theta) (0, 0) (0, 0) *
    ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) * st

/-- Average received signal power $Q_{OL}$ at LRS in Case 3 (`\eqref{qOL}`). -/
noncomputable def qOL (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt st : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) ^ 2 *
    (∫ nuL in (0 : ℝ)..(2 * Real.pi),
      ∫ nuU in (0 : ℝ)..(2 * Real.pi),
        ‖((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
            Matrix.diagonal (fun n ↦ theta n (0, 0)) *
            channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) * xt +
          ((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
            Matrix.diagonal (fun n ↦ theta n (0, 0)) *
            channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) *
            st‖ ^ 2)

/-- Closed-form average received power $Q_{OL}$ at LRS in Case 3 (`\eqref{qOL}`). -/
theorem qOL_eq (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU PL : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt st : ℂ)
    (hPL : PL ≠ 0) (hx : ‖xt‖ ^ 2 = PL) :
    qOL Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU wL wU theta xt st =
      (qLS My Mz d lam phiL etaL alphaBarL wL xt ^ 2 / PL) *
        ‖((vecU Nx Ny d lam phiL etaL)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
      (qLS My Mz d lam phiL etaL alphaBarL wL xt *
        qUS Dy Dz d lam phiU etaU alphaBarU wU st / PL) *
        ‖((vecR Nx Ny d lam phiL etaL phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  have hterm : ∀ nuL nuU : ℝ,
      ((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) * xt +
        ((wLᵀ * channelIrsToLrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) * st =
      Complex.exp (2 * Complex.I * nuL) *
          detAmpOL1 Nx Ny My Mz d lam phiL etaL alphaBarL wL theta xt +
        Complex.exp (Complex.I * (nuL + nuU)) *
          detAmpOL2 Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU wL wU theta
            st := by
    intro nuL nuU
    simp only [channelIrsToLrs, channelLrsToIrs, channelUrsToIrs, rankOne_cascade_entry,
      losComplexGain, detAmpOL1, detAmpOL2, vecU, vecR]
    have he1 : Complex.exp (Complex.I * nuL) * Complex.exp (Complex.I * nuL) =
        Complex.exp (2 * Complex.I * nuL) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (Complex.I * nuL) * Complex.exp (Complex.I * nuU) =
        Complex.exp (Complex.I * (nuL + nuU)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      Complex.exp (Complex.I * nuL) * ↑alphaBarL *
            (Complex.exp (Complex.I * nuL) * ↑alphaBarL) *
            (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) *
            ((irsSteerLrsRef Nx Ny d lam phiL etaL ⊙
              Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star)ᴴ * theta) (0, 0) (0, 0) *
            ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt +
          Complex.exp (Complex.I * nuL) * ↑alphaBarL *
            (Complex.exp (Complex.I * nuU) * ↑alphaBarU) *
            (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) *
            ((irsSteerLrsRef Nx Ny d lam phiL etaL ⊙
              Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star)ᴴ * theta) (0, 0) (0, 0) *
            ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) * st
        = (Complex.exp (Complex.I * nuL) * Complex.exp (Complex.I * nuL)) *
            (↑alphaBarL ^ 2 * (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) *
              ((irsSteerLrsRef Nx Ny d lam phiL etaL ⊙
                Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star)ᴴ * theta) (0, 0) (0, 0) *
              ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt) +
          (Complex.exp (Complex.I * nuL) * Complex.exp (Complex.I * nuU)) *
            (↑alphaBarL * ↑alphaBarU * (wLᵀ * lrsSteerRx My Mz d lam phiL etaL) (0, 0) (0, 0) *
              ((irsSteerLrsRef Nx Ny d lam phiL etaL ⊙
                Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star)ᴴ * theta) (0, 0) (0, 0) *
              ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) * st) := by ring
      _ = _ := by rw [he1, he2]
  simp only [qOL]
  simp_rw [hterm]
  rw [phase_avg_norm_sq_add]
  simp only [detAmpOL1, detAmpOL2, qLS, qUS, lrs_rx_beam_eq_tx_beam, urs_rx_beam_eq_tx_beam,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [hx, sq_abs alphaBarL, sq_abs alphaBarU]
  field_simp [hPL]

/-- Deterministic amplitude $\mathbf{e}_0$ (without random phase $e^{j(\nu_l+\nu_u)}$) in Case 3
at URS (`\eqref{3oll}`). -/
noncomputable def detAmpOU1 (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU
    alphaBarL alphaBarU : ℝ) (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt : ℂ) : ℂ :=
  (alphaBarU : ℂ) * (alphaBarL : ℂ) *
    (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) *
    ((vecV Nx Ny d lam phiL etaL phiU etaU)ᴴ * theta) (0, 0) (0, 0) *
    ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt

/-- Deterministic amplitude $\bar{\mathbf{e}}_0$ (without random phase $e^{2j\nu_u}$) in Case 3
at URS (`\eqref{3oll}`). -/
noncomputable def detAmpOU2 (Nx Ny Dy Dz : ℕ) (d lam phiU etaU alphaBarU : ℝ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (st : ℂ) : ℂ :=
  (alphaBarU : ℂ) ^ 2 * (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) *
    ((vecG Nx Ny d lam phiU etaU)ᴴ * theta) (0, 0) (0, 0) *
    ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) * st

/-- Average received signal power $Q_{OU}$ at URS in Case 3 (`\eqref{3qOL}`). -/
noncomputable def qOU (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt st : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) ^ 2 *
    (∫ nuL in (0 : ℝ)..(2 * Real.pi),
      ∫ nuU in (0 : ℝ)..(2 * Real.pi),
        ‖((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
            Matrix.diagonal (fun n ↦ theta n (0, 0)) *
            channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) * xt +
          ((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
            Matrix.diagonal (fun n ↦ theta n (0, 0)) *
            channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) *
            st‖ ^ 2)

/-- Closed-form average received power $Q_{OU}$ at URS in Case 3 (`\eqref{3qOL}`). -/
theorem qOU_eq (Nx Ny My Mz Dy Dz : ℕ) (d lam phiL etaL phiU etaU alphaBarL alphaBarU PU : ℝ)
    (wL : Matrix (Fin My × Fin Mz) (Fin 1 × Fin 1) ℂ)
    (wU : Matrix (Fin Dy × Fin Dz) (Fin 1 × Fin 1) ℂ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (xt st : ℂ)
    (hPU : PU ≠ 0) (hs : ‖st‖ ^ 2 = PU) :
    qOU Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU wL wU theta xt st =
      (qLS My Mz d lam phiL etaL alphaBarL wL xt *
        qUS Dy Dz d lam phiU etaU alphaBarU wU st / PU) *
        ‖((vecV Nx Ny d lam phiL etaL phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 +
      (qUS Dy Dz d lam phiU etaU alphaBarU wU st ^ 2 / PU) *
        ‖((vecG Nx Ny d lam phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  have hterm : ∀ nuL nuU : ℝ,
      ((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelLrsToIrs Nx Ny My Mz d lam phiL etaL alphaBarL nuL * wL) (0, 0) (0, 0)) * xt +
        ((wUᵀ * channelIrsToUrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU *
          Matrix.diagonal (fun n ↦ theta n (0, 0)) *
          channelUrsToIrs Nx Ny Dy Dz d lam phiU etaU alphaBarU nuU * wU) (0, 0) (0, 0)) * st =
      Complex.exp (2 * Complex.I * nuU) *
          detAmpOU2 Nx Ny Dy Dz d lam phiU etaU alphaBarU wU theta st +
        Complex.exp (Complex.I * (nuU + nuL)) *
          detAmpOU1 Nx Ny My Mz Dy Dz d lam phiL etaL phiU etaU alphaBarL alphaBarU wL wU
            theta xt := by
    intro nuL nuU
    simp only [channelIrsToUrs, channelLrsToIrs, channelUrsToIrs, rankOne_cascade_entry,
      losComplexGain, detAmpOU1, detAmpOU2, vecV, vecG]
    have he1 : Complex.exp (Complex.I * nuU) * Complex.exp (Complex.I * nuU) =
        Complex.exp (2 * Complex.I * nuU) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (Complex.I * nuU) * Complex.exp (Complex.I * nuL) =
        Complex.exp (Complex.I * (nuU + nuL)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      Complex.exp (Complex.I * nuU) * ↑alphaBarU *
            (Complex.exp (Complex.I * nuL) * ↑alphaBarL) *
            (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) *
            ((irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
              Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star)ᴴ * theta) (0, 0) (0, 0) *
            ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt +
          Complex.exp (Complex.I * nuU) * ↑alphaBarU *
            (Complex.exp (Complex.I * nuU) * ↑alphaBarU) *
            (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) *
            ((irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
              Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star)ᴴ * theta) (0, 0) (0, 0) *
            ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) * st
        = (Complex.exp (Complex.I * nuU) * Complex.exp (Complex.I * nuU)) *
            (↑alphaBarU ^ 2 * (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) *
              ((irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
                Matrix.map (irsSteerUrsInc Nx Ny d lam phiU etaU) star)ᴴ * theta) (0, 0) (0, 0) *
              ((ursSteerTx Dy Dz d lam phiU etaU)ᴴ * wU) (0, 0) (0, 0) * st) +
          (Complex.exp (Complex.I * nuU) * Complex.exp (Complex.I * nuL)) *
            (↑alphaBarU * ↑alphaBarL * (wUᵀ * ursSteerRx Dy Dz d lam phiU etaU) (0, 0) (0, 0) *
              ((irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
                Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star)ᴴ * theta) (0, 0) (0, 0) *
              ((lrsSteerTx My Mz d lam phiL etaL)ᴴ * wL) (0, 0) (0, 0) * xt) := by ring
      _ = _ := by rw [he1, he2]
  simp only [qOU]
  simp_rw [hterm]
  rw [phase_avg_norm_sq_add_symm]
  simp only [detAmpOU1, detAmpOU2, qLS, qUS, ← urs_rx_beam_eq_tx_beam, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [hs, sq_abs alphaBarL, sq_abs alphaBarU]
  field_simp [hPU]
  ring

end Papers.arxiv_2308_02676

end
