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

public import «Papers».arxiv_2308_02676.ChannelAndSignal
public import «Papers».arxiv_2308_02676.ReflectionDesign

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Special-Case Global Optimality and URS Nulling Design

Formalizes Section V.A (LRS Present Only), Section V.B and Appendix A (URS Present Only,
Proposition 1 and Proof of `\eqref{so}`), and the formal discrepancy analysis for Eq. (25)
`\eqref{vo}`
in Xiaodan Shao and Rui Zhang, "Target-Mounted Intelligent Reflecting Surface for Secure Wireless
Sensing" (`arXiv:2308.02676v1`).

## Main declarations

- `lrsOnly_array_gain_le` and `lrsOnly_optimal_solution`: proves that $\boldsymbol{\theta}_L^o =
  \mathbf{u}$ globally maximizes the LRS-only received power $Q_{LS}^2 |\mathbf{u}^H
  \boldsymbol{\theta}|^2$ over all unit-modulus $\boldsymbol{\theta}$, achieving $N^2 Q_{LS}^2$
  (Section V.A, `ISAC_Mag_1.tex:605-608`).
- `steeringVec_inner_eq_geom_sum`, `steeringVec_inner_sq_eq_dirichlet`, and
  `steeringVec_inner_eq_zero_of_dft_offset`: geometric-sum expansion, Dirichlet-kernel ratio
  formula `(55)`–`(56)`, and exact nulling at DFT offsets $\frac{\lambda}{B d} i$ for
  $1 \le i \le B - 1$.
- `kronecker_inner_sq_factorization`: product factorization `(54)` (`\eqref{hv}`) of
  $|\mathbf{g}^H (\boldsymbol{\theta}_x \otimes \boldsymbol{\theta}_y)|^2$.
- `ursOnlyOptimalVec`, `ursOnly_nulling_zero`, and `proposition1_ursOnly_optimal`: closed-form
  optimal solution `(53)` (`\eqref{so}`, Proposition 1 and Appendix A) globally minimizing
  $|\mathbf{g}^H \boldsymbol{\theta}|^2$ over unit-modulus $\boldsymbol{\theta}$ by achieving
  exact zero echo power towards the URS, plus a 2D UPA non-vacuity check `ursOnly_nondegenerate`.
- `errata_eq25_unconjugated_hadamard_counterexample` and `errata_eq25_conjugated_hadamard_repair`:
  counterexample and sharp repair for the missing complex conjugation in Eq. (25) `\eqref{vo}`.

## Source correspondence

- LRS-present-only optimality: Section V.A (`ISAC_Mag_1.tex:605-608`).
- URS-present-only problem `(52)` `\eqref{uro}`, Proposition 1 `(53)` `\eqref{so}`, and
  Appendix A proof `(54)`–`(56)` (`\eqref{hv}`–`\eqref{hi1}`, `ISAC_Mag_1.tex:640-671, 748-774`).

## Formalization notes

- Demonstrates that the unconjugated Hadamard product written in the intermediate step of Eq. (25)
  `\eqref{vo}` (`ISAC_Mag_1.tex:288`) differs from $\mathbf{d}(N_x, \zeta_u^{\bar{a}} - \zeta_l^a)
  \otimes \mathbf{d}(N_y, \zeta_u^{\bar{e}} - \zeta_l^e)$, whereas conjugating
  $\mathbf{a}_l(\phi_L, \eta_L)$ restores exact equality.
-/

public section

namespace Papers.arxiv_2308_02676

open Matrix Complex Real
open scoped Kronecker Matrix

/-! ### Section V.A: LRS-Present-Only Global Optimality -/

/-- Upper bound $|\mathbf{u}^H \boldsymbol{\theta}|^2 \le (N_x N_y)^2$ for every unit-modulus
reflection vector $\boldsymbol{\theta}$. -/
theorem lrsOnly_array_gain_le (Nx Ny : ℕ) (d lam phiL etaL : ℝ)
    (theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ) (ht : IsUnitModulus theta) :
    ‖((vecU Nx Ny d lam phiL etaL)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 ≤ ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
  have hnorm :
      ‖((vecU Nx Ny d lam phiL etaL)ᴴ * theta) (0, 0) (0, 0)‖ ≤ ((Nx * Ny : ℕ) : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc
      ‖∑ n : Fin Nx × Fin Ny,
          starRingEnd ℂ (vecU Nx Ny d lam phiL etaL n (0, 0)) * theta n (0, 0)‖
        ≤ ∑ n : Fin Nx × Fin Ny,
            ‖starRingEnd ℂ (vecU Nx Ny d lam phiL etaL n (0, 0)) * theta n (0, 0)‖ :=
          norm_sum_le _ _
      _ = ∑ _n : Fin Nx × Fin Ny, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_conj, norm_vecU_apply, ht n, mul_one]
      _ = ((Nx * Ny : ℕ) : ℝ) := by
          simp [Fintype.card_prod]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The aligned steering reflection $\boldsymbol{\theta}_L^o = \mathbf{u}$ achieves the maximum
array gain $(N_x N_y)^2$. -/
lemma lrsOnly_array_gain_self (Nx Ny : ℕ) (d lam phiL etaL : ℝ) :
    ‖((vecU Nx Ny d lam phiL etaL)ᴴ * vecU Nx Ny d lam phiL etaL) (0, 0) (0, 0)‖ ^ 2 =
      ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
  have hval : ((vecU Nx Ny d lam phiL etaL)ᴴ * vecU Nx Ny d lam phiL etaL) (0, 0) (0, 0) =
      (((Nx * Ny : ℕ) : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    have hterm : ∀ n : Fin Nx × Fin Ny,
        starRingEnd ℂ (vecU Nx Ny d lam phiL etaL n (0, 0)) *
          vecU Nx Ny d lam phiL etaL n (0, 0) = 1 := by
      intro n
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_vecU_apply]
      norm_num
    refine (Finset.sum_congr rfl fun n _ ↦ hterm n).trans ?_
    simp [Fintype.card_prod]
  rw [hval, Complex.norm_real, Real.norm_natCast]

/-- Global optimality of $\boldsymbol{\theta}_L^o = \mathbf{u}$ for LRS-present-only sensing. -/
theorem lrsOnly_optimal_solution (Nx Ny : ℕ) (d lam phiL etaL Q_LS : ℝ) :
    IsGlobalMax (fun theta ↦ IsUnitModulus theta)
      (objP1 Q_LS (vecU Nx Ny d lam phiL etaL))
      (vecU Nx Ny d lam phiL etaL) := by
  refine ⟨fun n ↦ norm_vecU_apply Nx Ny d lam phiL etaL n, fun theta ht ↦ ?_⟩
  simp only [objP1_def, lrsOnly_array_gain_self]
  exact mul_le_mul_of_nonneg_left (lrsOnly_array_gain_le Nx Ny d lam phiL etaL theta ht)
    (sq_nonneg Q_LS)

/-! ### Section V.B & Appendix A: URS-Only Nulling Optimality -/

/-- Inner product of two 1D steering vectors written as a finite geometric sum. -/
lemma steeringVec_inner_eq_geom_sum (B : ℕ) (d lam zeta₁ zeta₂ : ℝ) :
    ((steeringVec B d lam zeta₁)ᴴ * steeringVec B d lam zeta₂) 0 0 =
      ∑ n ∈ Finset.range B,
        (Complex.exp (Complex.I * (2 * Real.pi * d / lam * (zeta₂ - zeta₁)))) ^ n := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, steeringVec_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Dirichlet-kernel closed form for the squared inner product of two 1D steering vectors with
directional-cosine offset $\delta = \zeta_2 - \zeta_1$, whenever
$\sin(\frac{\pi d}{\lambda} \delta) \neq 0$. -/
theorem steeringVec_inner_sq_eq_dirichlet (B : ℕ) (d lam zeta₁ zeta₂ : ℝ)
    (hsin : Real.sin (2 * Real.pi * d / lam * (zeta₂ - zeta₁) / 2) ≠ 0) :
    ‖((steeringVec B d lam zeta₁)ᴴ * steeringVec B d lam zeta₂) 0 0‖ ^ 2 =
      Real.sin ((B : ℝ) * (2 * Real.pi * d / lam * (zeta₂ - zeta₁)) / 2) ^ 2 /
        Real.sin (2 * Real.pi * d / lam * (zeta₂ - zeta₁) / 2) ^ 2 := by
  rw [steeringVec_inner_eq_geom_sum]
  set a : ℝ := 2 * Real.pi * d / lam * (zeta₂ - zeta₁)
  have hgeom : (∑ n ∈ Finset.range B, (Complex.exp (Complex.I * a)) ^ n) *
      (Complex.exp (Complex.I * a) - 1) =
      Complex.exp (Complex.I * (((B : ℝ) * a : ℝ) : ℂ)) - 1 := by
    have hs := geom_sum_mul (Complex.exp (Complex.I * a)) B
    rw [← Complex.exp_nat_mul] at hs
    refine hs.trans ?_
    congr 2
    push_cast; ring
  have hfactor : ∀ (x : ℝ), Complex.exp (Complex.I * x) - 1 =
      Complex.exp (Complex.I * (x / 2)) * (2 * Complex.I * Complex.sin ((x / 2 : ℝ))) := by
    intro x
    have h2 := Complex.two_sin ((x / 2 : ℝ) : ℂ)
    have hsin_eq : 2 * Complex.I * Complex.sin ((x / 2 : ℝ) : ℂ) =
        Complex.exp (Complex.I * (x / 2)) - Complex.exp (-(Complex.I * (x / 2))) := by
      calc
        2 * Complex.I * Complex.sin ((x / 2 : ℝ) : ℂ)
          = Complex.I * (2 * Complex.sin ((x / 2 : ℝ) : ℂ)) := by ring
        _ = Complex.I * ((Complex.exp (-((x / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I) := by rw [h2]
        _ = (Complex.I * Complex.I) * (Complex.exp (-((x / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I)) := by ring
        _ = (-1) * (Complex.exp (-(Complex.I * (x / 2))) -
              Complex.exp (Complex.I * (x / 2))) := by
            rw [Complex.I_mul_I]
            push_cast
            have e1 : -(↑x / 2) * Complex.I = -(Complex.I * (↑x / 2)) := by ring
            have e2 : (↑x / 2) * Complex.I = Complex.I * (↑x / 2) := by ring
            rw [e1, e2]
        _ = Complex.exp (Complex.I * (x / 2)) - Complex.exp (-(Complex.I * (x / 2))) := by ring
    rw [hsin_eq, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha1 : Complex.I * ((x : ℂ) / 2) + Complex.I * ((x : ℂ) / 2) = Complex.I * x := by ring
    have ha2 : Complex.I * ((x : ℂ) / 2) + -(Complex.I * ((x : ℂ) / 2)) = 0 := by ring
    rw [ha1, ha2, Complex.exp_zero]
  have hnorm_factor : ∀ (x : ℝ), ‖Complex.exp (Complex.I * x) - 1‖ = 2 * |Real.sin (x / 2)| := by
    intro x
    rw [hfactor x, norm_mul]
    have hexp_norm : ‖Complex.exp (Complex.I * ((x : ℂ) / 2))‖ = 1 := by
      have hh : Complex.I * ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hh, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul, ← Complex.ofReal_sin, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_eq := congr_arg (fun z : ℂ ↦ ‖z‖) hgeom
  simp only [norm_mul, hnorm_factor] at hnorm_eq
  have hsq_eq : ‖∑ n ∈ Finset.range B, (Complex.exp (Complex.I * a)) ^ n‖ ^ 2 *
      Real.sin (a / 2) ^ 2 = Real.sin ((B : ℝ) * a / 2) ^ 2 := by
    have hs := congr_arg (fun t : ℝ ↦ t ^ 2) hnorm_eq
    simp only [mul_pow, sq_abs] at hs
    linarith
  have hcast : (a : ℂ) = 2 * ↑Real.pi * ↑d / ↑lam * (↑zeta₂ - ↑zeta₁) := by
    dsimp only [a]
    push_cast
    rfl
  rw [← hcast, eq_div_iff (pow_ne_zero 2 hsin)]
  exact hsq_eq

/-- Vanishing of the 1D steering inner product at a non-zero DFT grid offset
$\varsigma = \zeta_1 + \frac{\lambda}{B d} i$ with $1 \le i \le B - 1$. -/
theorem steeringVec_inner_eq_zero_of_dft_offset {B i : ℕ} {d lam zeta₁ : ℝ}
    (hd : d ≠ 0) (hlam : lam ≠ 0) (hi1 : 1 ≤ i) (hi2 : i ≤ B - 1) :
    ((steeringVec B d lam zeta₁)ᴴ *
      steeringVec B d lam (zeta₁ + lam / ((B : ℝ) * d) * (i : ℝ))) 0 0 = 0 := by
  rw [steeringVec_inner_eq_geom_sum]
  have hB2 : 2 ≤ B := by omega
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : 2 * Real.pi * d / lam * ((zeta₁ + lam / ((B : ℝ) * d) * (i : ℝ)) - zeta₁) =
      2 * Real.pi * (i : ℝ) / (B : ℝ) := by
    field_simp [hd, hlam, hBne]
    ring
  set r : ℂ := Complex.exp (((2 * Real.pi * (i : ℝ) / (B : ℝ) : ℝ) : ℂ) * Complex.I)
  have hr_eq : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) *
      (((zeta₁ + lam / ((B : ℝ) * d) * (i : ℝ) : ℝ) : ℂ) - (zeta₁ : ℂ)))) = r := by
    dsimp only [r]
    congr 1
    have hcast : 2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) *
        (((zeta₁ + lam / ((B : ℝ) * d) * (i : ℝ) : ℝ) : ℂ) - (zeta₁ : ℂ)) =
        ((2 * Real.pi * d / lam *
          ((zeta₁ + lam / ((B : ℝ) * d) * (i : ℝ)) - zeta₁) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, hreal]
    ring
  rw [hr_eq]
  have hrB : r ^ B = 1 := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    have hmul : (B : ℂ) * (((2 * Real.pi * (i : ℝ) / (B : ℝ) : ℝ) : ℂ) * Complex.I) =
        (i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hreal2 : (B : ℝ) * (2 * Real.pi * (i : ℝ) / (B : ℝ)) = (i : ℝ) * (2 * Real.pi) := by
        field_simp [hBne]
      calc
        (B : ℂ) * (((2 * Real.pi * (i : ℝ) / (B : ℝ) : ℝ) : ℂ) * Complex.I) =
            (((B : ℝ) * (2 * Real.pi * (i : ℝ) / (B : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        _ = (((i : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal2]
        _ = (i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    rw [Complex.exp_eq_one_iff] at hr1
    rcases hr1 with ⟨k, hk⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hcancel : (((2 * Real.pi * (i : ℝ) / (B : ℝ) : ℝ) : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_right_cancel₀ hI
      calc
        (((2 * Real.pi * (i : ℝ) / (B : ℝ) : ℝ) : ℂ)) * Complex.I =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
    have hreal2 : 2 * Real.pi * (i : ℝ) / (B : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hcancel
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hdiv : (i : ℝ) / (B : ℝ) = (k : ℝ) := by
      apply mul_left_cancel₀ hpi
      calc
        2 * Real.pi * ((i : ℝ) / (B : ℝ)) = 2 * Real.pi * (i : ℝ) / (B : ℝ) := by ring
        _ = (k : ℝ) * (2 * Real.pi) := hreal2
        _ = 2 * Real.pi * (k : ℝ) := by ring
    have hiB : (i : ℝ) = (k : ℝ) * (B : ℝ) := (div_eq_iff hBne).mp hdiv
    have hiB_int : (i : ℤ) = k * (B : ℤ) := by exact_mod_cast hiB
    have hk_pos : (0 : ℤ) < k := by
      by_contra hle
      push Not at hle
      have : k * (B : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg B)
      omega
    have hk_ge_one : 1 ≤ k := hk_pos
    have : (B : ℤ) ≤ k * (B : ℤ) := by nlinarith
    omega
  have hgeom := geom_sum_mul r B
  rw [hrB, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne_one)

/-- Kronecker decoupling of the squared array reflection gain. -/
theorem kronecker_inner_sq_factorization {Nx Ny : ℕ}
    (a₁ a₂ : Matrix (Fin Nx) (Fin 1) ℂ) (b₁ b₂ : Matrix (Fin Ny) (Fin 1) ℂ) :
    ‖((a₁ ⊗ₖ b₁)ᴴ * (a₂ ⊗ₖ b₂)) (0, 0) (0, 0)‖ ^ 2 =
      ‖(a₁ᴴ * a₂) 0 0‖ ^ 2 * ‖(b₁ᴴ * b₂) 0 0‖ ^ 2 := by
  have hprod : ((a₁ ⊗ₖ b₁)ᴴ * (a₂ ⊗ₖ b₂)) (0, 0) (0, 0) =
      (a₁ᴴ * a₂) 0 0 * (b₁ᴴ * b₂) 0 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun (nx : Fin Nx) _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (ny : Fin Ny) _ ↦ ?_
    simp only [star_mul]
    ring
  rw [hprod, norm_mul, mul_pow]

/-- Closed-form URS-only nulling reflection vector $\boldsymbol{\theta}_U^o =
\boldsymbol{\theta}_x^o \otimes \boldsymbol{\theta}_y^o$. -/
noncomputable def ursOnlyOptimalVec (Nx Ny ix iy : ℕ) (d lam phiU etaU : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ :=
  steeringVec Nx d lam ((zetaUBarA phiU etaU - zetaUA phiU etaU) +
      lam / ((Nx : ℝ) * d) * (ix : ℝ)) ⊗ₖ
    steeringVec Ny d lam ((zetaUBarE phiU etaU - zetaUE phiU etaU) +
      lam / ((Ny : ℝ) * d) * (iy : ℝ))

lemma ursOnlyOptimalVec_def (Nx Ny ix iy : ℕ) (d lam phiU etaU : ℝ) :
    ursOnlyOptimalVec Nx Ny ix iy d lam phiU etaU =
      steeringVec Nx d lam ((zetaUBarA phiU etaU - zetaUA phiU etaU) +
          lam / ((Nx : ℝ) * d) * (ix : ℝ)) ⊗ₖ
        steeringVec Ny d lam ((zetaUBarE phiU etaU - zetaUE phiU etaU) +
          lam / ((Ny : ℝ) * d) * (iy : ℝ)) := by
  delta ursOnlyOptimalVec; rfl

/-- The closed-form URS-only reflection vector $\boldsymbol{\theta}_U^o$ satisfies the
unit-modulus constraint $|\theta_{U,n}^o| = 1$. -/
lemma isUnitModulus_ursOnlyOptimalVec (Nx Ny ix iy : ℕ) (d lam phiU etaU : ℝ) :
    IsUnitModulus (ursOnlyOptimalVec Nx Ny ix iy d lam phiU etaU) := by
  intro ⟨nx, ny⟩
  simp only [ursOnlyOptimalVec, Matrix.kroneckerMap_apply, norm_mul, norm_steeringVec_apply,
    mul_one]

/-- Exact URS echo nulling: $|\mathbf{g}^H \boldsymbol{\theta}_U^o|^2 = 0$ whenever either the
$x$-axis DFT offset $1 \le i_x \le N_x - 1$ or the $y$-axis DFT offset $1 \le i_y \le N_y - 1$
holds. -/
theorem ursOnly_nulling_zero {Nx Ny ix iy : ℕ} {d lam phiU etaU : ℝ}
    (hd : d ≠ 0) (hlam : lam ≠ 0)
    (hoff : (1 ≤ ix ∧ ix ≤ Nx - 1) ∨ (1 ≤ iy ∧ iy ≤ Ny - 1)) :
    ‖((vecG Nx Ny d lam phiU etaU)ᴴ *
      ursOnlyOptimalVec Nx Ny ix iy d lam phiU etaU) (0, 0) (0, 0)‖ ^ 2 = 0 := by
  rw [vecG_eq_kronecker, ursOnlyOptimalVec, kronecker_inner_sq_factorization]
  rcases hoff with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
  · rw [steeringVec_inner_eq_zero_of_dft_offset hd hlam hx1 hx2]
    simp
  · rw [steeringVec_inner_eq_zero_of_dft_offset hd hlam hy1 hy2]
    simp

/-- Global optimality of the closed-form URS-only nulling vector $\boldsymbol{\theta}_U^o =
\boldsymbol{\theta}_x^o \otimes \boldsymbol{\theta}_y^o$ with $1 \le i_x \le N_x - 1$ and
$1 \le i_y \le N_y - 1$: it is unit-modulus and globally minimizes
$|\mathbf{g}^H \boldsymbol{\theta}|^2$ over all unit-modulus reflection vectors
$\boldsymbol{\theta}$. -/
theorem proposition1_ursOnly_optimal {Nx Ny ix iy : ℕ} {d lam phiU etaU : ℝ}
    (hd : d ≠ 0) (hlam : lam ≠ 0)
    (hx1 : 1 ≤ ix) (hx2 : ix ≤ Nx - 1) (hy1 : 1 ≤ iy) (hy2 : iy ≤ Ny - 1) :
    IsUnitModulus (ursOnlyOptimalVec Nx Ny ix iy d lam phiU etaU) ∧
      ∀ theta : Matrix (Fin Nx × Fin Ny) (Fin 1 × Fin 1) ℂ,
        IsUnitModulus theta →
          ‖((vecG Nx Ny d lam phiU etaU)ᴴ *
            ursOnlyOptimalVec Nx Ny ix iy d lam phiU etaU) (0, 0) (0, 0)‖ ^ 2 ≤
            ‖((vecG Nx Ny d lam phiU etaU)ᴴ * theta) (0, 0) (0, 0)‖ ^ 2 := by
  refine ⟨isUnitModulus_ursOnlyOptimalVec Nx Ny ix iy d lam phiU etaU, fun theta _ ↦ ?_⟩
  rw [vecG_eq_kronecker, ursOnlyOptimalVec, kronecker_inner_sq_factorization,
    steeringVec_inner_eq_zero_of_dft_offset hd hlam hx1 hx2,
    steeringVec_inner_eq_zero_of_dft_offset hd hlam hy1 hy2]
  simp

/-- Non-degenerate 2D planar array instantiation ($N_x = N_y = 4$) verifying joint satisfiability
of unit-modulus feasibility and exact URS nulling. -/
theorem ursOnly_nondegenerate :
    let thetaU := ursOnlyOptimalVec 4 4 1 2 0.02 0.2 (Real.pi / 3) (Real.pi / 6)
    IsUnitModulus thetaU ∧
      ‖((vecG 4 4 0.02 0.2 (Real.pi / 3) (Real.pi / 6))ᴴ * thetaU) (0, 0) (0, 0)‖ ^ 2 = 0 :=
  ⟨isUnitModulus_ursOnlyOptimalVec 4 4 1 2 0.02 0.2 (Real.pi / 3) (Real.pi / 6),
    ursOnly_nulling_zero (by norm_num) (by norm_num) (Or.inl ⟨by omega, by omega⟩)⟩

/-! ### Formalization Note Verification for Equation (25) (`\eqref{vo}`) -/

/-- Counterexample showing that the unconjugated Hadamard product
$\mathbf{a}_u(\pi-\phi_U,\pi+\eta_U) \odot \mathbf{a}_l(\phi_L,\eta_L)$ written in the
intermediate expression of Equation (25) (`\eqref{vo}`, `ISAC_Mag_1.tex:288`) does not equal
$\mathbf{d}(N_x, \zeta_u^{\bar{a}} - \zeta_l^a) \otimes \mathbf{d}(N_y, \zeta_u^{\bar{e}} -
\zeta_l^e)$. -/
theorem errata_eq25_unconjugated_hadamard_counterexample :
    ∃ (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ),
      (irsSteerUrsRef Nx Ny d lam phiU etaU ⊙ irsSteerLrsInc Nx Ny d lam phiL etaL) ≠
        steeringVec Nx d lam (zetaUBarA phiU etaU - zetaLA phiL etaL) ⊗ₖ
          steeringVec Ny d lam (zetaUBarE phiU etaU - zetaLE phiL etaL) := by
  refine ⟨2, 1, 1, 4, Real.pi / 2, 0, 0, 0, ?_⟩
  intro h
  have hentry := congr_fun (congr_fun h (⟨1, by omega⟩, ⟨0, by omega⟩)) (0, 0)
  simp only [irsSteerUrsRef_def, irsSteerLrsInc_def, Matrix.hadamard_apply,
    Matrix.kroneckerMap_apply, steeringVec_apply, zetaUBarA, zetaUBarE, zetaLA, zetaLE,
    Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two, Real.cos_zero, sub_zero, zero_mul, mul_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, Nat.cast_one, Nat.cast_zero] at hentry
  push_cast at hentry
  have harg1 : Complex.I * (2 * Real.pi * 1 / 4 * 1 * 1) = ((Real.pi : ℂ) / 2) * Complex.I := by
    ring
  have harg2 : Complex.I * (2 * Real.pi * 1 / 4 * 1 * (0 - 1)) =
      -(((Real.pi : ℂ) / 2) * Complex.I) := by
    ring
  rw [harg1, harg2, Complex.exp_pi_div_two_mul_I, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I] at hentry
  rw [one_mul] at hentry
  have hcontra : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I - Complex.I⁻¹ := by
        rw [Complex.inv_I]; ring
      _ = 0 := sub_eq_zero.mpr hentry
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero hcontra

/-- Sharp repair for Equation (25) (`\eqref{vo}`, `ISAC_Mag_1.tex:288`): conjugating
$\mathbf{a}_l(\phi_L, \eta_L)$ yields exact equality with the Kronecker-product difference
steering vector. -/
theorem errata_eq25_conjugated_hadamard_repair (Nx Ny : ℕ) (d lam phiL etaL phiU etaU : ℝ) :
    irsSteerUrsRef Nx Ny d lam phiU etaU ⊙
        Matrix.map (irsSteerLrsInc Nx Ny d lam phiL etaL) star =
      steeringVec Nx d lam (zetaUBarA phiU etaU - zetaLA phiL etaL) ⊗ₖ
        steeringVec Ny d lam (zetaUBarE phiU etaU - zetaLE phiL etaL) := by
  rw [← vecV_def]
  exact vecV_eq_kronecker Nx Ny d lam phiL etaL phiU etaU

end Papers.arxiv_2308_02676

end
