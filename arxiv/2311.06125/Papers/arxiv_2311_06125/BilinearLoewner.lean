module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pauline Kergus, Ion Victor Gosea, Mihaly
   Petreczky, "Loewner functions for bilinear systems", arXiv:2311.06125v2,
   https://arxiv.org/abs/2311.06125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06125.BilinearFramework
public import TauCeti.Analysis.Analytic.OfScalars

/-!
# Loewner Functions for Bilinear Systems

This file formalizes Section 3.1 of Kergus, Gosea, and Petreczky,
*Loewner functions for bilinear systems* (`arXiv:2311.06125v2`).

## Main declarations

- `Papers.arxiv_2311_06125.scalarLeftGenerator`,
  `Papers.arxiv_2311_06125.scalarRightGenerator`: $1 \times 1$ linear signal generators
  $(\lambda, R)$ and $(\mu, L)$.
- `Papers.arxiv_2311_06125.BilinearSystem.phiCoeff`: power-series coefficient vectors
  $\Phi_k \in \mathbb{k}^n$ (Eq. (24), and Remark 1).
- `Papers.arxiv_2311_06125.BilinearSystem.controllabilitySeries`,
  `Papers.arxiv_2311_06125.BilinearSystem.controllabilitySeries_solves_pde`: tangential
  generalized controllability series $X(\zeta_r) = \sum_{k=1}^\infty \Phi_k \zeta_r^k$
  (Eq. (23)) and Theorem 2.
- `Papers.arxiv_2311_06125.BilinearSystem.observabilityLinear`,
  `Papers.arxiv_2311_06125.BilinearSystem.observabilityLinear_solves_pde`: tangential
  observability function $Y(x) = L C(\mu I - A)^{-1} x$ (Eq. (25)).
- `Papers.arxiv_2311_06125.BilinearSystem.bilinearLoewnerFun`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearLoewnerV`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearLoewnerW`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearShiftedLoewnerFun`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearLeftLoewnerFun`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearRightLoewnerFun`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearLeftLoewnerFun_solves_pde`,
  `Papers.arxiv_2311_06125.BilinearSystem.bilinearEquivalentModel_eq_loewnerReducedSystem`:
  explicit power-series Loewner functions for bilinear systems
  (Eqs. (26)–(32), `\label{eq:loewner_function_bilinear}`–`\label{eq:eq_model}`) and equivalence
  with the Section 2.1 reduced-order model (`loewnerReducedSystem`, Eq. (11)).

## Source correspondence

- `main.tex`, lines 286–383 (`arXiv:2311.06125v2`).
- Equations (23)–(32) (`\label{eq:controllability_fun}`–`\label{eq:eq_model}`), Theorem 2, Remark 1.

## Formalization notes

In Section 3.1, Equation (30) (`\label{eq:left_Loewner_fun}`, `main.tex` line 345) omits a leading
minus sign, printing denominator $(k\lambda - \mu)$ instead of $(\mu - k\lambda) = -(k\lambda -
\mu)$ as required by Equation (8), whereas Equation (31)
(`\label{eq:right_Loewner_fun}`, `main.tex` lines 349–353) uses the repaired sign. Here
`psiLeftCoeff` and `bilinearLeftLoewnerFun` use the PDE-solving sign $(\mu - k\lambda)^{-1} =
-(k\lambda - \mu)^{-1}$, so `bilinearRightLoewnerFun` matches both $\mathcal{L} - \mathcal{L}^l$
and Equation (31). See `BilinearSystem.literalPrintedLeftLoewnerFun` and
`Counterexamples.lean` (`literalPrintedLeftLoewnerFun_sign_disproof`).
-/

public section

namespace Papers.arxiv_2311_06125

open Matrix Filter Topology FormalMultilinearSeries
open scoped Matrix ENNReal

/-! ### Section 3.1: Loewner functions for bilinear systems -/

section BilinearLoewnerFunctions

variable {𝕜 : Type*}
variable {n : Type*}

/-- The $1 \times 1$ left signal generator with frequency $\lambda \in \mathbb{k}$ and input
direction scalar $R_{\mathrm{val}} \in \mathbb{k}$ (`\label{eq:left_generator}` for $\rho = 1$,
$m = 1$). -/
def scalarLeftGenerator (lam R_val : 𝕜) : LeftGenerator 𝕜 (Fin 1) (Fin 1) where
  Λ := Matrix.of fun _ _ ↦ lam
  R := Matrix.of fun _ _ ↦ R_val

@[simp]
lemma scalarLeftGenerator_Λ_mulVec [CommRing 𝕜] (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    (scalarLeftGenerator lam R_val).Λ *ᵥ ζ_r = fun _ ↦ lam * ζ_r 0 := by
  ext i
  fin_cases i
  simp [scalarLeftGenerator, Matrix.mulVec, dotProduct]

@[simp]
lemma scalarLeftGenerator_R_mulVec [CommRing 𝕜] (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    (scalarLeftGenerator lam R_val).R *ᵥ ζ_r = fun _ ↦ R_val * ζ_r 0 := by
  ext i
  fin_cases i
  simp [scalarLeftGenerator, Matrix.mulVec, dotProduct]

/-- The $1 \times 1$ right signal generator with frequency $\mu \in \mathbb{k}$ and output
direction scalar $L_{\mathrm{val}} \in \mathbb{k}$ (`\label{eq:right_generator}` for $\nu = 1$,
$p = 1$). -/
def scalarRightGenerator (mu L_val : 𝕜) : RightGenerator 𝕜 (Fin 1) (Fin 1) where
  M := Matrix.of fun _ _ ↦ mu
  L := Matrix.of fun _ _ ↦ L_val

@[simp]
lemma scalarRightGenerator_M_mulVec [CommRing 𝕜] (mu L_val : 𝕜) (v : Fin 1 → 𝕜) :
    (scalarRightGenerator mu L_val).M *ᵥ v = fun _ ↦ mu * v 0 := by
  ext i
  fin_cases i
  simp [scalarRightGenerator, Matrix.mulVec, dotProduct]

@[simp]
lemma scalarRightGenerator_L_mulVec [CommRing 𝕜] (mu L_val : 𝕜) (v : Fin 1 → 𝕜) :
    (scalarRightGenerator mu L_val).L *ᵥ v = fun _ ↦ L_val * v 0 := by
  ext i
  fin_cases i
  simp [scalarRightGenerator, Matrix.mulVec, dotProduct]

/-- The recursive power-series coefficient vectors $\Phi_k \in \mathbb{k}^n$ (`\label{eq:Phik}`,
Remark 1, and `\label{eq:Phiki}`):
$\Phi_0 = 0$, $\Phi_1 = R_{\mathrm{val}} (\lambda I - A)^{-1} B$, and
$\Phi_{k+1} = R_{\mathrm{val}} ((k+1)\lambda I - A)^{-1} N \Phi_k$ for $k \ge 1$.
Setting $R_{\mathrm{val}} = 1$ gives equation (24). -/
noncomputable def BilinearSystem.phiCoeff [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) : ℕ → (n → 𝕜) :=
  Nat.rec 0 fun m ih ↦
    if m = 0 then
      R_val • ((lam • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ bil.B)
    else
      R_val • (((((m + 1 : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ (bil.N *ᵥ ih))

lemma BilinearSystem.phiCoeff_zero_def [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) :
    bil.phiCoeff lam R_val 0 = 0 := by
  rfl

@[simp]
lemma BilinearSystem.phiCoeff_zero [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) :
    bil.phiCoeff lam R_val 0 = 0 := by
  rw [BilinearSystem.phiCoeff_zero_def]

lemma BilinearSystem.phiCoeff_one_def [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) :
    bil.phiCoeff lam R_val 1 =
      R_val • ((lam • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ bil.B) := by
  rfl

@[simp]
lemma BilinearSystem.phiCoeff_one [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) :
    bil.phiCoeff lam R_val 1 =
      R_val • ((lam • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ bil.B) := by
  rw [BilinearSystem.phiCoeff_one_def]

lemma BilinearSystem.phiCoeff_succ_succ_def [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (k : ℕ) :
    bil.phiCoeff lam R_val (k + 2) =
      R_val • (((((k + 2 : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ
        (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1))) := by
  rfl

@[simp]
lemma BilinearSystem.phiCoeff_succ_succ [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (k : ℕ) :
    bil.phiCoeff lam R_val (k + 2) =
      R_val • (((((k + 2 : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ
        (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1))) := by
  rw [BilinearSystem.phiCoeff_succ_succ_def]

/-- Algebraic recurrence satisfied by $\Phi_1$: when $\lambda I - A$ is nonsingular,
$\lambda \Phi_1 = A \Phi_1 + R_{\mathrm{val}} B$ (line 307 of `main.tex`). -/
lemma BilinearSystem.phiCoeff_one_spec [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜)
    (h1 : IsUnit (lam • (1 : Matrix n n 𝕜) - bil.A).det) :
    lam • bil.phiCoeff lam R_val 1 =
      bil.A *ᵥ bil.phiCoeff lam R_val 1 + R_val • bil.B := by
  have hmul :
      (lam • (1 : Matrix n n 𝕜) - bil.A) *ᵥ bil.phiCoeff lam R_val 1 = R_val • bil.B := by
    rw [BilinearSystem.phiCoeff_one, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h1, Matrix.one_mulVec]
  have hsub :
      (lam • (1 : Matrix n n 𝕜) - bil.A) *ᵥ bil.phiCoeff lam R_val 1 =
        lam • bil.phiCoeff lam R_val 1 - bil.A *ᵥ bil.phiCoeff lam R_val 1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hsub] at hmul
  rw [← hmul, add_sub_cancel]

/-- Algebraic recurrence satisfied by $\Phi_{k+2}$ ($k \ge 0$): when $(k+2)\lambda I - A$ is
nonsingular, $(k+2)\lambda \Phi_{k+2} = A \Phi_{k+2} + R_{\mathrm{val}} N \Phi_{k+1}$
(line 307 of `main.tex`). -/
lemma BilinearSystem.phiCoeff_succ_succ_spec [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (k : ℕ)
    (hk : IsUnit (((((k + 2 : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A).det)) :
    (((k + 2 : ℕ) : 𝕜) * lam) • bil.phiCoeff lam R_val (k + 2) =
      bil.A *ᵥ bil.phiCoeff lam R_val (k + 2) +
        R_val • (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1)) := by
  set s := ((k + 2 : ℕ) : 𝕜) * lam
  have hmul :
      (s • (1 : Matrix n n 𝕜) - bil.A) *ᵥ bil.phiCoeff lam R_val (k + 2) =
        R_val • (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1)) := by
    rw [BilinearSystem.phiCoeff_succ_succ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hk, Matrix.one_mulVec]
  have hsub :
      (s • (1 : Matrix n n 𝕜) - bil.A) *ᵥ bil.phiCoeff lam R_val (k + 2) =
        s • bil.phiCoeff lam R_val (k + 2) - bil.A *ᵥ bil.phiCoeff lam R_val (k + 2) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hsub] at hmul
  rw [← hmul, add_sub_cancel]

/-- The tangential generalized controllability function
$X(\zeta_r) = \sum_{k=1}^\infty \Phi_k \zeta_r^k$, defined
coordinatewise via `FormalMultilinearSeries.ofScalarsSum`. -/
noncomputable def BilinearSystem.controllabilitySeries [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : n → 𝕜 :=
  fun i ↦ ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i) (ζ_r 0)

lemma BilinearSystem.controllabilitySeries_def [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.controllabilitySeries lam R_val ζ_r =
      fun i ↦ ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i) (ζ_r 0) := by
  rfl

@[simp]
lemma BilinearSystem.controllabilitySeries_apply [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) (i : n) :
    bil.controllabilitySeries lam R_val ζ_r i =
      ∑' k : ℕ, bil.phiCoeff lam R_val k i * (ζ_r 0) ^ k := by
  rw [BilinearSystem.controllabilitySeries_def]
  simpa [smul_eq_mul] using ofScalars_sum_eq (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i) (ζ_r 0)

@[simp]
lemma BilinearSystem.controllabilitySeries_zero [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) :
    bil.controllabilitySeries lam R_val 0 = 0 := by
  ext i
  rw [BilinearSystem.controllabilitySeries_def]
  simp

/-- Helper lemma: lifting coordinatewise 1D differentiability on $\mathbb{k}$ to Fréchet
differentiability on $\mathrm{Fin}\ 1 \to \mathbb{k}$. -/
private lemma hasFDerivAt_of_fin_one [NontriviallyNormedField 𝕜] [Finite n]
    {F : 𝕜 → (n → 𝕜)} {d : n → 𝕜} {ζ_r : Fin 1 → 𝕜}
    (hd : ∀ i : n, HasDerivAt (fun z : 𝕜 ↦ F z i) (d i) (ζ_r 0)) :
    HasFDerivAt (fun z : Fin 1 → 𝕜 ↦ F (z 0))
      (ContinuousLinearMap.pi fun i : n ↦
        d i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1))
      ζ_r := by
  have := Fintype.ofFinite n
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hproj : HasFDerivAt (fun z : Fin 1 → 𝕜 ↦ z 0)
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1)) ζ_r :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1)).hasFDerivAt
  have hcomp := (hd i).hasFDerivAt.comp ζ_r hproj
  have heq :
      (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (d i)).comp
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1)) =
        d i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1) := by
    ext v
    simp [mul_comm]
  rw [← heq]
  exact hcomp

/-- Helper lemma: inside the ball of convergence of a scalar series `c` with `c 0 = 0`, we have
four `HasSum` expansions for `ofScalarsSum c z`, its tail from $k = 2$, `ofScalarsSum c z * z`,
and `deriv (ofScalarsSum c) z * (lam * z)`. -/
private lemma hasSum_ofScalarsSum_tail [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {c : ℕ → 𝕜} (hc0 : c 0 = 0) {z : 𝕜} (hz : ‖z‖ₑ < (ofScalars 𝕜 c).radius) :
    HasSum (fun k : ℕ ↦ c k * z ^ k) (ofScalarsSum (E := 𝕜) c z) ∧
      HasSum (fun m : ℕ ↦ c (m + 2) * z ^ (m + 2)) (ofScalarsSum (E := 𝕜) c z - c 1 * z) ∧
      HasSum (fun m : ℕ ↦ c (m + 1) * z ^ (m + 2)) (ofScalarsSum (E := 𝕜) c z * z) ∧
      ∀ lam : 𝕜,
        HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : 𝕜) * lam * c (m + 2) * z ^ (m + 2))
          (deriv (ofScalarsSum (E := 𝕜) c) z * (lam * z) - lam * c 1 * z) := by
  have hrad : 0 < (ofScalars 𝕜 c).radius := zero_le.trans_lt hz
  have hf := (ofScalars 𝕜 c).hasFPowerSeriesOnBall hrad
  have hsum0 : HasSum (fun k : ℕ ↦ c k * z ^ k) (ofScalarsSum (E := 𝕜) c z) := by
    have hs := hf.hasSum (mem_eball_zero_iff.mpr hz)
    rw [zero_add] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [ofScalars_apply_eq, smul_eq_mul]
  have hsum1 : HasSum (fun l : ℕ ↦ c (l + 1) * z ^ (l + 1)) (ofScalarsSum (E := 𝕜) c z) := by
    simpa [Finset.sum_range_one, hc0] using (hasSum_nat_add_iff' 1).mpr hsum0
  have htail :
      HasSum (fun m : ℕ ↦ c (m + 2) * z ^ (m + 2)) (ofScalarsSum (E := 𝕜) c z - c 1 * z) := by
    simpa [Finset.sum_range_one, pow_one] using (hasSum_nat_add_iff' 1).mpr hsum1
  have hmul_z :
      HasSum (fun m : ℕ ↦ c (m + 1) * z ^ (m + 2)) (ofScalarsSum (E := 𝕜) c z * z) := by
    simpa [pow_succ, mul_assoc] using hsum1.mul_right z
  refine ⟨hsum0, htail, hmul_z, fun lam ↦ ?_⟩
  set p := ofScalars 𝕜 c
  have hderiv : deriv (ofScalarsSum (E := 𝕜) c) z = p.changeOrigin z 1 fun _ ↦ 1 := by
    have h1 := ((hf.changeOrigin hz).factorial_smul 1 1).symm
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one] at h1
    simpa [ofScalarsSum, zero_add] using h1
  have hsum_co := ContinuousMultilinearMap.hasSum_eval
    ((p.hasFPowerSeriesOnBall_changeOrigin 1 (hf.r_pos.trans_le hf.r_le)).hasSum
      (mem_eball_zero_iff.mpr (hz.trans_le hf.r_le))) fun _ ↦ (1 : 𝕜)
  rw [zero_add, ← hderiv] at hsum_co
  have hsum_d :
      HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : 𝕜) * c (l + 1) * z ^ l)
        (deriv (ofScalarsSum (E := 𝕜) c) z) := by
    refine hsum_co.congr_fun fun l ↦ ?_
    rw [changeOriginSeries_ofScalars_apply]
    simp [add_comm (1 : ℕ) l, smul_eq_mul, nsmul_eq_mul, mul_assoc]
  have hsum_d_lam :
      HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : 𝕜) * lam * c (l + 1) * z ^ (l + 1))
        (deriv (ofScalarsSum (E := 𝕜) c) z * (lam * z)) := by
    refine (hsum_d.mul_right (lam * z)).congr_fun fun l ↦ ?_
    rw [pow_succ]
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum_d_lam
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, pow_one] at hshift
  exact hshift

/-- Theorem 2 (`\label{thm:rho1}` and Remark 1): on any set $U \subseteq \mathbb{k}^1$ inside the
coordinatewise radius of convergence of $\sum_{k=1}^\infty \Phi_k \zeta_r^k$, the tangential
generalized controllability series $X(\zeta_r) = \sum_{k=1}^\infty \Phi_k \zeta_r^k$ solves the
tangential generalized controllability PDE for the
bilinear system $\dot{x} = Ax + (Nx + B)u$ interconnected with the left generator
$(\lambda, R_{\mathrm{val}})$. -/
theorem BilinearSystem.controllabilitySeries_solves_pde
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜)
    (h_inv : ∀ k : ℕ, k ≠ 0 → IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A).det)
    {U : Set (Fin 1 → 𝕜)}
    (hU : ∀ ζ_r ∈ U, ∀ i : n,
      ‖ζ_r 0‖ₑ < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).radius) :
    SolvesControllabilityPDE bil.toInputAffineSystem (scalarLeftGenerator lam R_val)
      (bil.controllabilitySeries lam R_val) U := by
  rw [solvesControllabilityPDE_iff]
  refine ⟨bil.controllabilitySeries_zero lam R_val, fun ζ_r hζ ↦ ?_⟩
  set z := ζ_r 0
  have hd_coord : ∀ i : n,
      HasDerivAt (fun w : 𝕜 ↦ ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i) w)
        (deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) z) z := by
    intro i
    have hzi := hU ζ_r hζ i
    have hrad : 0 < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).radius :=
      zero_le.trans_lt hzi
    exact (((ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).hasFPowerSeriesOnBall
      hrad).analyticAt_of_mem (mem_eball_zero_iff.mpr hzi)).differentiableAt.hasDerivAt
  have hcs :
      bil.controllabilitySeries lam R_val =
        fun w i ↦ ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i) (w 0) :=
    funext (bil.controllabilitySeries_def lam R_val)
  have hfd :
      HasFDerivAt (bil.controllabilitySeries lam R_val)
        (ContinuousLinearMap.pi fun i : n ↦
          deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) z •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1))
        ζ_r := by
    rw [hcs]
    exact hasFDerivAt_of_fin_one hd_coord
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  ext i
  simp only [ContinuousLinearMap.pi_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, scalarLeftGenerator_Λ_mulVec,
    scalarLeftGenerator_R_mulVec, smul_eq_mul, Pi.add_apply,
    BilinearSystem.toInputAffineSystem_f, BilinearSystem.toInputAffineSystem_g_mulVec,
    Pi.smul_apply]
  have h1_spec := congrFun (bil.phiCoeff_one_spec lam R_val (by simpa using h_inv 1 one_ne_zero)) i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1_spec
  obtain ⟨_, _, _, hsum_lhs⟩ :=
    hasSum_ofScalarsSum_tail (c := fun k ↦ bil.phiCoeff lam R_val k i)
      (by simp) (hU ζ_r hζ i)
  have hlhs := hsum_lhs lam
  have hsum_A :
      HasSum (fun m : ℕ ↦ (bil.A *ᵥ bil.phiCoeff lam R_val (m + 2)) i * z ^ (m + 2))
        ((bil.A *ᵥ bil.controllabilitySeries lam R_val ζ_r) i -
          (bil.A *ᵥ bil.phiCoeff lam R_val 1) i * z) := by
    have h_each : ∀ j : n,
        HasSum (fun m : ℕ ↦ bil.A i j * (bil.phiCoeff lam R_val (m + 2) j * z ^ (m + 2)))
          (bil.A i j * (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z -
            bil.phiCoeff lam R_val 1 j * z)) := fun j ↦
      (hasSum_ofScalarsSum_tail (c := fun k ↦ bil.phiCoeff lam R_val k j)
        (by simp) (hU ζ_r hζ j)).2.1.mul_left (bil.A i j)
    have hsum_j := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ h_each j
    have hT :
        (∑ j : n, bil.A i j * (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z -
          bil.phiCoeff lam R_val 1 j * z)) =
          (bil.A *ᵥ bil.controllabilitySeries lam R_val ζ_r) i -
            (bil.A *ᵥ bil.phiCoeff lam R_val 1) i * z := by
      simp only [BilinearSystem.controllabilitySeries_def, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
      rfl
    rw [← hT]
    refine hsum_j.congr_fun fun m ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have hsum_N :
      HasSum (fun m : ℕ ↦ R_val * (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1)) i * z ^ (m + 2))
        (R_val * (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r) i * z) := by
    have h_each : ∀ j : n,
        HasSum (fun m : ℕ ↦ R_val * bil.N i j * (bil.phiCoeff lam R_val (m + 1) j * z ^ (m + 2)))
          (R_val * bil.N i j *
            (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z * z)) := fun j ↦
      (hasSum_ofScalarsSum_tail (c := fun k ↦ bil.phiCoeff lam R_val k j)
        (by simp) (hU ζ_r hζ j)).2.2.1.mul_left (R_val * bil.N i j)
    have hsum_j := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ h_each j
    have hT :
        (∑ j : n, R_val * bil.N i j *
          (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z * z)) =
          R_val * (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r) i * z := by
      simp only [BilinearSystem.controllabilitySeries_def, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rfl
    rw [← hT]
    refine hsum_j.congr_fun fun m ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hrhs :
      HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : 𝕜) * lam * bil.phiCoeff lam R_val (m + 2) i * z ^ (m + 2))
        (((bil.A *ᵥ bil.controllabilitySeries lam R_val ζ_r) i -
          (bil.A *ᵥ bil.phiCoeff lam R_val 1) i * z) +
          R_val * (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r) i * z) := by
    refine (hsum_A.add hsum_N).congr_fun fun m ↦ ?_
    have hm := congrFun (bil.phiCoeff_succ_succ_spec lam R_val m
      (h_inv (m + 2) (Nat.succ_ne_zero _))) i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hm
    rw [← add_mul, ← hm]
  have heq := hlhs.unique hrhs
  linear_combination heq + z * h1_spec

/-- The tangential observability function $Y(x) = L_{\mathrm{val}} C (\mu I - A)^{-1} x$
(`\label{eq:observability_fun}` and Remark 1). Setting $L_{\mathrm{val}} = 1$ gives equation
(25). -/
noncomputable def BilinearSystem.observabilityLinear [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_val : 𝕜) (x : n → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x)

lemma BilinearSystem.observabilityLinear_def [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_val : 𝕜) (x : n → 𝕜) :
    bil.observabilityLinear mu L_val x =
      fun _ ↦ L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x) := by
  rfl

@[simp]
lemma BilinearSystem.observabilityLinear_apply [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_val : 𝕜) (x : n → 𝕜) (i : Fin 1) :
    bil.observabilityLinear mu L_val x i =
      L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x) := by
  rw [BilinearSystem.observabilityLinear_def]

@[simp]
lemma BilinearSystem.observabilityLinear_zero [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_val : 𝕜) :
    bil.observabilityLinear mu L_val 0 = 0 := by
  ext i
  simp

/-- Exact Fréchet derivative of the linear map $Y(x) = L_{\mathrm{val}} C (\mu I - A)^{-1} x$. -/
lemma BilinearSystem.hasFDerivAt_observabilityLinear [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_val : 𝕜) (x : n → 𝕜) :
    HasFDerivAt (bil.observabilityLinear mu L_val)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ∑ j : n, (L_val * (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) j) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ 𝕜) j) x := by
  set L_map : (n → 𝕜) →L[𝕜] (Fin 1 → 𝕜) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦
      ∑ j : n, (L_val * (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) j) •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ 𝕜) j
  have h_eq : bil.observabilityLinear mu L_val = L_map := by
    ext y i
    simp [L_map, sum_apply, _root_.smul_apply, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h_eq]
  exact L_map.hasFDerivAt

/-- Equation (25) (`\label{eq:observability_fun}`, lines 315–321, and Remark 1): when
$\mu I - A$ is nonsingular, $Y(x) = L_{\mathrm{val}} C(\mu I - A)^{-1} x$ solves the tangential
generalized observability PDE on the entire state space
$\mathbb{k}^n$. -/
theorem BilinearSystem.observabilityLinear_solves_pde [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_val : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det) :
    SolvesObservabilityPDE bil.toInputAffineSystem (scalarRightGenerator mu L_val)
      (bil.observabilityLinear mu L_val) Set.univ := by
  rw [solvesObservabilityPDE_iff]
  refine ⟨bil.observabilityLinear_zero mu L_val, fun x _ ↦ ?_⟩
  have hfd := bil.hasFDerivAt_observabilityLinear mu L_val x
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  ext i
  fin_cases i
  simp only [ContinuousLinearMap.pi_apply, sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, BilinearSystem.toInputAffineSystem_f,
    scalarRightGenerator_M_mulVec, scalarRightGenerator_L_mulVec,
    BilinearSystem.toInputAffineSystem_h, BilinearSystem.observabilityLinear_apply,
    Pi.sub_apply, smul_eq_mul]
  have hsum :
      ∑ j : n, L_val * (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) j * (bil.A *ᵥ x) j =
        L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ (bil.A *ᵥ x)) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsum]
  have hres :
      (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) =
        bil.C ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hmu,
      Matrix.vecMul_one]
  have hsplit :
      (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) =
        mu * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x) -
          (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ (bil.A *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hsplit] at hres
  linear_combination -L_val * hres

/-- Explicit bilinear Loewner function
$\mathcal{L}(\zeta_r) = -L_{\mathrm{val}} C(\mu I - A)^{-1} \sum_{k=1}^\infty \Phi_k \zeta_r^k$
(`\label{eq:loewner_function_bilinear}` and Remark 1). -/
noncomputable def BilinearSystem.bilinearLoewnerFun [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ -L_val *
    ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      bil.controllabilitySeries lam R_val ζ_r)

/-- Equation (26): `bilinearLoewnerFun` coincides with
the general Section 2.1 `loewnerFun`. -/
@[simp]
lemma BilinearSystem.bilinearLoewnerFun_eq_loewnerFun [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.bilinearLoewnerFun lam R_val mu L_val ζ_r =
      loewnerFun (bil.controllabilitySeries lam R_val)
        (bil.observabilityLinear mu L_val) ζ_r := by
  ext i
  fin_cases i
  simp [BilinearSystem.bilinearLoewnerFun]

/-- Explicit bilinear function
$\mathcal{V}(\zeta_r) = L_{\mathrm{val}} C(\mu I - A)^{-1}
(B + N \sum_{k=1}^\infty \Phi_k \zeta_r^k)$ (Eq. (27), and Remark 1). -/
noncomputable def BilinearSystem.bilinearLoewnerV [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    Matrix (Fin 1) (Fin 1) 𝕜 :=
  Matrix.of fun _ _ ↦
    L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      (bil.B + bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r))

/-- Equation (27): `bilinearLoewnerV` coincides with the general
Section 2.1 `loewnerV`. -/
@[simp]
lemma BilinearSystem.bilinearLoewnerV_eq_loewnerV [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.bilinearLoewnerV lam R_val mu L_val ζ_r =
      loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam R_val)
        (bil.observabilityLinear mu L_val) ζ_r := by
  ext i j
  fin_cases i
  fin_cases j
  change bil.bilinearLoewnerV lam R_val mu L_val ζ_r 0 0 =
    loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam R_val)
      (bil.observabilityLinear mu L_val) ζ_r 0 0
  have hv := congrFun (loewnerV_mulVec bil.toInputAffineSystem
    (bil.controllabilitySeries lam R_val) (bil.observabilityLinear mu L_val) ζ_r (fun _ ↦ 1)) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, mul_one,
    BilinearSystem.toInputAffineSystem_g_mulVec, one_smul] at hv
  rw [hv, (bil.hasFDerivAt_observabilityLinear mu L_val
    (bil.controllabilitySeries lam R_val ζ_r)).fderiv]
  simp only [BilinearSystem.bilinearLoewnerV, Matrix.of_apply, ContinuousLinearMap.pi_apply,
    sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Finset.mul_sum, Pi.add_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Explicit bilinear function $\mathcal{W}(\zeta_r) = C \sum_{k=1}^\infty \Phi_k \zeta_r^k$
(Eq. (28)). -/
noncomputable def BilinearSystem.bilinearLoewnerW [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ bil.C ⬝ᵥ bil.controllabilitySeries lam R_val ζ_r

/-- Equation (28): `bilinearLoewnerW` coincides with the general
Section 2.1 `loewnerW`. -/
@[simp]
lemma BilinearSystem.bilinearLoewnerW_eq_loewnerW [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.bilinearLoewnerW lam R_val ζ_r =
      loewnerW bil.toInputAffineSystem (bil.controllabilitySeries lam R_val) ζ_r := by
  ext i
  fin_cases i
  simp [BilinearSystem.bilinearLoewnerW]

/-- Explicit bilinear shifted Loewner function
$\mathcal{L}_s(\zeta_r) = -L_{\mathrm{val}} C(\mu I - A)^{-1} A
\sum_{k=1}^\infty \Phi_k \zeta_r^k$ (Eq. (29),
and Remark 1). -/
noncomputable def BilinearSystem.bilinearShiftedLoewnerFun [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ -L_val *
    ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      (bil.A *ᵥ bil.controllabilitySeries lam R_val ζ_r))

/-- Equation (29): when $\mu I - A$ is
nonsingular, `bilinearShiftedLoewnerFun` coincides with the general Section 2.1
`shiftedLoewnerFun` $\mu \mathcal{L}(\zeta_r) + L_{\mathrm{val}} \mathcal{W}(\zeta_r)$. -/
theorem BilinearSystem.bilinearShiftedLoewnerFun_eq_shiftedLoewnerFun
    [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det) (ζ_r : Fin 1 → 𝕜) :
    bil.bilinearShiftedLoewnerFun lam R_val mu L_val ζ_r =
      shiftedLoewnerFun (scalarRightGenerator mu L_val)
        (bil.bilinearLoewnerFun lam R_val mu L_val)
        (bil.bilinearLoewnerW lam R_val) ζ_r := by
  ext i
  fin_cases i
  simp only [BilinearSystem.bilinearShiftedLoewnerFun, shiftedLoewnerFun_apply,
    scalarRightGenerator_M_mulVec, scalarRightGenerator_L_mulVec,
    BilinearSystem.bilinearLoewnerFun, BilinearSystem.bilinearLoewnerW, Pi.add_apply]
  set x := bil.controllabilitySeries lam R_val ζ_r
  have hres :
      (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) =
        bil.C ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hmu,
      Matrix.vecMul_one]
  have hsplit :
      (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) =
        mu * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x) -
          (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ (bil.A *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hsplit] at hres
  linear_combination L_val * hres

/-- The $k$-th power-series scalar coefficient $\psi^l_k$ of the left Loewner function
$\mathcal{L}^l(\zeta_r)$ solving Eq. (8) (`\label{eq:left_loewner_function}`, repaired sign of
Eq. (30) `\label{eq:left_Loewner_fun}` and Remark 1): $\psi^l_0 = 0$,
$\psi^l_1 = -\frac{L_{\mathrm{val}} C(\mu I - A)^{-1} B R_{\mathrm{val}}}{\lambda - \mu}$, and
$\psi^l_{k+2} =
-\frac{L_{\mathrm{val}} C(\mu I - A)^{-1} N \Phi_{k+1} R_{\mathrm{val}}}{(k+2)\lambda - \mu}$. -/
noncomputable def BilinearSystem.psiLeftCoeff [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) : ℕ → 𝕜
  | 0 => 0
  | 1 =>
    -((lam - mu)⁻¹ * (L_val * R_val *
      ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.B)))
  | k + 2 =>
    -((((k + 2 : ℕ) : 𝕜) * lam - mu)⁻¹ * (L_val * R_val *
      ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1)))))

@[simp]
lemma BilinearSystem.psiLeftCoeff_zero [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) :
    bil.psiLeftCoeff lam R_val mu L_val 0 = 0 := by
  rfl

@[simp]
lemma BilinearSystem.psiLeftCoeff_one [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) :
    bil.psiLeftCoeff lam R_val mu L_val 1 =
      -((lam - mu)⁻¹ * (L_val * R_val *
        ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.B))) := by
  rfl

@[simp]
lemma BilinearSystem.psiLeftCoeff_succ_succ [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (k : ℕ) :
    bil.psiLeftCoeff lam R_val mu L_val (k + 2) =
      -((((k + 2 : ℕ) : 𝕜) * lam - mu)⁻¹ * (L_val * R_val *
        ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1))))) := by
  rfl

/-- The $k$-th power-series scalar coefficient $\psi^r_k$ of the right Loewner function
$\mathcal{L}^r(\zeta_r)$ (Eq. (31), and Remark 1):
$\psi^r_k = -L_{\mathrm{val}} C(\mu I - A)^{-1} \Phi_k - \psi^l_k$, matching
$-L_{\mathrm{val}} C(\mu I - A)^{-1} (\Phi_1 - R_{\mathrm{val}} B / (\lambda - \mu))$ for
$k = 1$ and $-L_{\mathrm{val}} C(\mu I - A)^{-1} (\Phi_k - R_{\mathrm{val}} N \Phi_{k-1} /
(k\lambda - \mu))$ for $k \ge 2$. -/
noncomputable def BilinearSystem.psiRightCoeff [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (k : ℕ) : 𝕜 :=
  -L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.phiCoeff lam R_val k) -
    bil.psiLeftCoeff lam R_val mu L_val k

lemma BilinearSystem.psiRightCoeff_def [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (k : ℕ) :
    bil.psiRightCoeff lam R_val mu L_val k =
      -L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.phiCoeff lam R_val k) -
        bil.psiLeftCoeff lam R_val mu L_val k := by
  rfl

@[simp]
lemma BilinearSystem.psiRightCoeff_zero [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) :
    bil.psiRightCoeff lam R_val mu L_val 0 = 0 := by
  simp [BilinearSystem.psiRightCoeff]

/-- Explicit Eq. (31) form of $\psi^r_1$ and $\psi^r_{k+2}$:
$\psi^r_1 = -L_{\mathrm{val}} C(\mu I - A)^{-1} (\Phi_1 - (\lambda - \mu)^{-1} R_{\mathrm{val}} B)$
and $\psi^r_{k+2} = -L_{\mathrm{val}} C(\mu I - A)^{-1}
(\Phi_{k+2} - ((k+2)\lambda - \mu)^{-1} R_{\mathrm{val}} N \Phi_{k+1})$. -/
lemma BilinearSystem.psiRightCoeff_eq_printed [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) :
    bil.psiRightCoeff lam R_val mu L_val 1 =
      -L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.phiCoeff lam R_val 1 - ((lam - mu)⁻¹ * R_val) • bil.B)) ∧
      ∀ k : ℕ,
        bil.psiRightCoeff lam R_val mu L_val (k + 2) =
          -L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
            (bil.phiCoeff lam R_val (k + 2) -
              ((((k + 2 : ℕ) : 𝕜) * lam - mu)⁻¹ * R_val) •
                (bil.N *ᵥ bil.phiCoeff lam R_val (k + 1)))) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [BilinearSystem.psiRightCoeff_def, BilinearSystem.psiLeftCoeff_one, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  · rw [BilinearSystem.psiRightCoeff_def, BilinearSystem.psiLeftCoeff_succ_succ, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring

/-- The left Loewner function $\mathcal{L}^l(\zeta_r) = \sum_{k=1}^\infty \psi^l_k \zeta_r^k$
solving Eq. (8) (`\label{eq:left_loewner_function}`, repaired sign of Eq. (30)
`\label{eq:left_Loewner_fun}`). -/
noncomputable def BilinearSystem.bilinearLeftLoewnerFun [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ ofScalarsSum (E := 𝕜) (bil.psiLeftCoeff lam R_val mu L_val) (ζ_r 0)

lemma BilinearSystem.bilinearLeftLoewnerFun_def [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.bilinearLeftLoewnerFun lam R_val mu L_val ζ_r =
      fun _ ↦ ofScalarsSum (E := 𝕜) (bil.psiLeftCoeff lam R_val mu L_val) (ζ_r 0) := by
  rfl

/-- The literal printed Eq. (30) left-Loewner series with
denominator $+(k\lambda - \mu)$ (missing the leading minus sign required by Eq. (8)), equal to
`-bil.bilinearLeftLoewnerFun lam R_val mu L_val`. -/
noncomputable def BilinearSystem.literalPrintedLeftLoewnerFun [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  -bil.bilinearLeftLoewnerFun lam R_val mu L_val ζ_r

lemma BilinearSystem.literalPrintedLeftLoewnerFun_def [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.literalPrintedLeftLoewnerFun lam R_val mu L_val ζ_r =
      -bil.bilinearLeftLoewnerFun lam R_val mu L_val ζ_r := by
  rfl

/-- The right Loewner function $\mathcal{L}^r(\zeta_r) = \sum_{k=1}^\infty \psi^r_k \zeta_r^k$
(Eq. (31)). -/
noncomputable def BilinearSystem.bilinearRightLoewnerFun [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ ofScalarsSum (E := 𝕜) (bil.psiRightCoeff lam R_val mu L_val) (ζ_r 0)

lemma BilinearSystem.bilinearRightLoewnerFun_def [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (ζ_r : Fin 1 → 𝕜) :
    bil.bilinearRightLoewnerFun lam R_val mu L_val ζ_r =
      fun _ ↦ ofScalarsSum (E := 𝕜) (bil.psiRightCoeff lam R_val mu L_val) (ζ_r 0) := by
  rfl

/-- Equation (30) repaired: with the repaired sign
$(\mu - k\lambda)^{-1} = -(k\lambda - \mu)^{-1}$, `bilinearLeftLoewnerFun` directly solves the
left-Loewner PDE `SolvesLeftLoewnerPDE` (Eq. (8)). -/
theorem BilinearSystem.bilinearLeftLoewnerFun_solves_pde
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜)
    (h_nonres : ∀ k : ℕ, k ≠ 0 → ((k : ℕ) : 𝕜) * lam - mu ≠ 0)
    {U : Set (Fin 1 → 𝕜)}
    (hU_X : ∀ ζ_r ∈ U, ∀ i : n,
      ‖ζ_r 0‖ₑ < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).radius)
    (hU_L : ∀ ζ_r ∈ U,
      ‖ζ_r 0‖ₑ < (ofScalars 𝕜 (bil.psiLeftCoeff lam R_val mu L_val)).radius) :
    SolvesLeftLoewnerPDE (scalarLeftGenerator lam R_val) (scalarRightGenerator mu L_val)
      (bil.bilinearLoewnerV lam R_val mu L_val)
      (bil.bilinearLeftLoewnerFun lam R_val mu L_val) U := by
  rw [solvesLeftLoewnerPDE_iff]
  refine ⟨by ext i; simp [BilinearSystem.bilinearLeftLoewnerFun], fun ζ_r hζ ↦ ?_⟩
  set z := ζ_r 0
  set c := bil.psiLeftCoeff lam R_val mu L_val
  have hzL := hU_L ζ_r hζ
  have hrad : 0 < (ofScalars 𝕜 c).radius := zero_le.trans_lt hzL
  have hd : HasDerivAt (ofScalarsSum (E := 𝕜) c) (deriv (ofScalarsSum (E := 𝕜) c) z) z :=
    (((ofScalars 𝕜 c).hasFPowerSeriesOnBall hrad).analyticAt_of_mem
      (mem_eball_zero_iff.mpr hzL)).differentiableAt.hasDerivAt
  have hfd :
      HasFDerivAt (bil.bilinearLeftLoewnerFun lam R_val mu L_val)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          deriv (ofScalarsSum (E := 𝕜) c) z •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1))
        ζ_r :=
    hasFDerivAt_of_fin_one (n := Fin 1) (F := fun w _ ↦ ofScalarsSum (E := 𝕜) c w)
      (d := fun _ ↦ deriv (ofScalarsSum (E := 𝕜) c) z) (ζ_r := ζ_r) (fun _ ↦ hd)
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  ext i
  fin_cases i
  have hV_mul :
      (bil.bilinearLoewnerV lam R_val mu L_val ζ_r *ᵥ
        ((scalarLeftGenerator lam R_val).R *ᵥ ζ_r)) 0 =
        L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          (bil.B + bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * (R_val * z) := by
    rw [scalarLeftGenerator_R_mulVec]
    change ∑ j : Fin 1, bil.bilinearLoewnerV lam R_val mu L_val ζ_r 0 j * (R_val * ζ_r 0) = _
    rw [Fin.sum_univ_one]
    rfl
  simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.pi_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, scalarLeftGenerator_Λ_mulVec,
    scalarRightGenerator_M_mulVec,
    BilinearSystem.bilinearLeftLoewnerFun, Pi.sub_apply, smul_eq_mul, hV_mul]
  change deriv (ofScalarsSum (E := 𝕜) c) z * (lam * z) =
    mu * ofScalarsSum (E := 𝕜) c z -
      L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.B + bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * (R_val * z)
  obtain ⟨_, htail_c, _, hderiv_c⟩ := hasSum_ofScalarsSum_tail (c := c) (by simp [c]) hzL
  have hlhs := hderiv_c lam
  set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
  have hsum_N :
      HasSum (fun m : ℕ ↦ -(L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1))) *
        z ^ (m + 2)))
        (-(L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * z)) := by
    have h_each : ∀ j : n,
        HasSum (fun m : ℕ ↦ L_val * R_val * (v ᵥ* bil.N) j *
          (bil.phiCoeff lam R_val (m + 1) j * z ^ (m + 2)))
          (L_val * R_val * (v ᵥ* bil.N) j *
            (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z * z)) := fun j ↦
      (hasSum_ofScalarsSum_tail (c := fun k ↦ bil.phiCoeff lam R_val k j)
        (by simp) (hU_X ζ_r hζ j)).2.2.1.mul_left (L_val * R_val * (v ᵥ* bil.N) j)
    have hsum_j := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ h_each j
    have hT :
        (∑ j : n, L_val * R_val * (v ᵥ* bil.N) j *
          (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z * z)) =
          L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * z := by
      rw [Matrix.dotProduct_mulVec v bil.N]
      simp only [BilinearSystem.controllabilitySeries_def, dotProduct, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      rfl
    rw [← hT]
    refine hsum_j.neg.congr_fun fun m ↦ ?_
    rw [Matrix.dotProduct_mulVec v bil.N]
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hrhs :
      HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : 𝕜) * lam * c (m + 2) * z ^ (m + 2))
        (mu * (ofScalarsSum (E := 𝕜) c z - c 1 * z) -
          L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * z) := by
    have hadd := (htail_c.mul_left mu).add hsum_N
    rw [← sub_eq_add_neg] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    have hne := h_nonres (m + 2) (Nat.succ_ne_zero _)
    have h_cm : (((m + 2 : ℕ) : 𝕜) * lam - mu) * c (m + 2) =
        -(L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1)))) := by
      dsimp [c, v]
      rw [BilinearSystem.psiLeftCoeff_succ_succ, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    linear_combination z ^ (m + 2) * h_cm
  have heq := hlhs.unique hrhs
  have h1_c : (lam - mu) * c 1 = -(L_val * R_val * (v ⬝ᵥ bil.B)) := by
    have hne1 : lam - mu ≠ 0 := by simpa using h_nonres 1 one_ne_zero
    dsimp [c, v]
    rw [BilinearSystem.psiLeftCoeff_one, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]
  have h_vb :
      L_val * (v ⬝ᵥ (bil.B + bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * (R_val * z) =
        (L_val * R_val * (v ⬝ᵥ bil.B)) * z +
          L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.controllabilitySeries lam R_val ζ_r)) * z := by
    rw [dotProduct_add]
    ring
  rw [h_vb]
  linear_combination heq + z * h1_c

/-- Equation (31): inside the joint disk of convergence of
$X(\zeta_r)$ and $\mathcal{L}^l(\zeta_r)$, `bilinearRightLoewnerFun` coincides with
$\mathcal{L}(\zeta_r) - \mathcal{L}^l(\zeta_r)$. -/
theorem BilinearSystem.bilinearRightLoewnerFun_eq_rightLoewnerFun
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜)
    {ζ_r : Fin 1 → 𝕜}
    (hX : ∀ i : n, ‖ζ_r 0‖ₑ < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).radius)
    (hL : ‖ζ_r 0‖ₑ < (ofScalars 𝕜 (bil.psiLeftCoeff lam R_val mu L_val)).radius) :
    bil.bilinearRightLoewnerFun lam R_val mu L_val ζ_r =
      rightLoewnerFun (bil.bilinearLoewnerFun lam R_val mu L_val)
        (bil.bilinearLeftLoewnerFun lam R_val mu L_val) ζ_r := by
  ext i
  fin_cases i
  change bil.bilinearRightLoewnerFun lam R_val mu L_val ζ_r 0 =
    rightLoewnerFun (bil.bilinearLoewnerFun lam R_val mu L_val)
      (bil.bilinearLeftLoewnerFun lam R_val mu L_val) ζ_r 0
  set z := ζ_r 0
  set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
  have hsum_X :
      HasSum (fun k : ℕ ↦ -L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k) * z ^ k)
        (bil.bilinearLoewnerFun lam R_val mu L_val ζ_r 0) := by
    have h_each : ∀ j : n,
        HasSum (fun k : ℕ ↦ -L_val * v j * (bil.phiCoeff lam R_val k j * z ^ k))
          (-L_val * v j * ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z) :=
      fun j ↦ (hasSum_ofScalarsSum_tail (c := fun k ↦ bil.phiCoeff lam R_val k j)
        (by simp) (hX j)).1.mul_left (-L_val * v j)
    have hsum_j := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ h_each j
    have hT :
        (∑ j : n, -L_val * v j * ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) z) =
          bil.bilinearLoewnerFun lam R_val mu L_val ζ_r 0 := by
      simp only [BilinearSystem.bilinearLoewnerFun, BilinearSystem.controllabilitySeries_def,
        v, dotProduct, Finset.mul_sum, mul_assoc]
      rfl
    rw [← hT]
    refine hsum_j.congr_fun fun k ↦ ?_
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hsum_L :
      HasSum (fun k : ℕ ↦ bil.psiLeftCoeff lam R_val mu L_val k * z ^ k)
        (bil.bilinearLeftLoewnerFun lam R_val mu L_val ζ_r 0) :=
    (hasSum_ofScalarsSum_tail (c := bil.psiLeftCoeff lam R_val mu L_val) (by simp) hL).1
  have hsum_R :
      HasSum (fun k : ℕ ↦ bil.psiRightCoeff lam R_val mu L_val k * z ^ k)
        (bil.bilinearLoewnerFun lam R_val mu L_val ζ_r 0 -
          bil.bilinearLeftLoewnerFun lam R_val mu L_val ζ_r 0) := by
    refine (hsum_X.sub hsum_L).congr_fun fun k ↦ ?_
    dsimp [BilinearSystem.psiRightCoeff, v]
    ring
  simpa [BilinearSystem.bilinearRightLoewnerFun, rightLoewnerFun_apply, ofScalars_sum_eq,
    smul_eq_mul] using hsum_R.tsum_eq

/-- Left-hand side $\sum_{k=1}^\infty k L_{\mathrm{val}} C(\mu I - A)^{-1} \Phi_k r^{k-1} \dot{r}$
of the Loewner equivalent model Eq. (32). -/
noncomputable def BilinearSystem.bilinearEquivalentModelLHS [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (r r_dot : 𝕜) : 𝕜 :=
  (∑' k : ℕ,
    (k : 𝕜) * (L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      bil.phiCoeff lam R_val k)) * r ^ (k - 1)) * r_dot

/-- Right-hand side $\sum_{k=1}^\infty L_{\mathrm{val}} C(\mu I - A)^{-1} A \Phi_k r^k +
\sum_{k=1}^\infty L_{\mathrm{val}} C(\mu I - A)^{-1} N \Phi_k r^k u_r +
L_{\mathrm{val}} C(\mu I - A)^{-1} B u_r$ of the Loewner equivalent model Eq. (32). -/
noncomputable def BilinearSystem.bilinearEquivalentModelRHS [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (r u_r : 𝕜) : 𝕜 :=
  (∑' k : ℕ,
    L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      (bil.A *ᵥ bil.phiCoeff lam R_val k)) * r ^ k) +
    (∑' k : ℕ,
      L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.N *ᵥ bil.phiCoeff lam R_val k)) * r ^ k) * u_r +
    L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.B) * u_r

/-- Equation (32): inside the coordinatewise disk of convergence of
$X(r)$, the explicit series LHS and RHS of Eq. (32) are the negation of the Section 2.1 reduced
model Eq. (11) (`loewnerReducedSystem`):
`LHS = -(fderiv 𝕜 L (fun _ ↦ r) (fun _ ↦ r_dot)) 0` and
`RHS = -(L_s (fun _ ↦ r) - V (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) 0`.
Consequently, when `fderiv 𝕜 L` is invertible with inverse `J_inv`, `LHS = RHS` is equivalent to
the `loewnerReducedSystem` state equation $\dot{r} = f_r(r) + g_r(r) u_r$. -/
theorem BilinearSystem.bilinearEquivalentModel_eq_loewnerReducedSystem
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val r r_dot u_r : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det)
    (hr : ∀ i : n, ‖r‖ₑ < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).radius) :
    let L_fun := bil.bilinearLoewnerFun lam R_val mu L_val
    let L_s := shiftedLoewnerFun (scalarRightGenerator mu L_val) L_fun
      (bil.bilinearLoewnerW lam R_val)
    let V_fun := bil.bilinearLoewnerV lam R_val mu L_val
    bil.bilinearEquivalentModelLHS lam R_val mu L_val r r_dot =
      -(fderiv 𝕜 L_fun (fun _ ↦ r) (fun _ ↦ r_dot)) 0 ∧
    bil.bilinearEquivalentModelRHS lam R_val mu L_val r u_r =
      -(L_s (fun _ ↦ r) - V_fun (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) 0 ∧
    ∀ (J_inv : (Fin 1 → 𝕜) → ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))),
      (J_inv (fun _ ↦ r)).comp (fderiv 𝕜 L_fun (fun _ ↦ r)) = .id 𝕜 (Fin 1 → 𝕜) →
      (fderiv 𝕜 L_fun (fun _ ↦ r)).comp (J_inv (fun _ ↦ r)) = .id 𝕜 (Fin 1 → 𝕜) →
      (bil.bilinearEquivalentModelLHS lam R_val mu L_val r r_dot =
          bil.bilinearEquivalentModelRHS lam R_val mu L_val r u_r ↔
        r_dot = (loewnerReducedSystem J_inv L_s V_fun
          (bil.bilinearLoewnerW lam R_val)).velocity (fun _ ↦ r) (fun _ ↦ u_r) 0) := by
  intro L_fun L_s V_fun
  set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
  have hd_coord : ∀ i : n,
      HasDerivAt (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i))
        (deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) r := by
    intro i
    have hrad : 0 < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).radius :=
      zero_le.trans_lt (hr i)
    exact (((ofScalars 𝕜 (fun k ↦ bil.phiCoeff lam R_val k i)).hasFPowerSeriesOnBall
      hrad).analyticAt_of_mem (mem_eball_zero_iff.mpr (hr i))).differentiableAt.hasDerivAt
  have hsum_deriv_coord : ∀ i : n,
      HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : 𝕜) * bil.phiCoeff lam R_val (l + 1) i * r ^ l)
        (deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) := by
    intro i
    set c := fun k ↦ bil.phiCoeff lam R_val k i
    have hrad : 0 < (ofScalars 𝕜 c).radius := zero_le.trans_lt (hr i)
    have hf := (ofScalars 𝕜 c).hasFPowerSeriesOnBall hrad
    have hderiv : deriv (ofScalarsSum (E := 𝕜) c) r =
        (ofScalars 𝕜 c).changeOrigin r 1 fun _ ↦ 1 := by
      have h1 := ((hf.changeOrigin (hr i)).factorial_smul 1 1).symm
      rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one] at h1
      simpa [ofScalarsSum, zero_add] using h1
    have hsum_co := ContinuousMultilinearMap.hasSum_eval
      (((ofScalars 𝕜 c).hasFPowerSeriesOnBall_changeOrigin 1
        (hf.r_pos.trans_le hf.r_le)).hasSum
        (mem_eball_zero_iff.mpr ((hr i).trans_le hf.r_le))) fun _ ↦ (1 : 𝕜)
    rw [zero_add, ← hderiv] at hsum_co
    refine hsum_co.congr_fun fun l ↦ ?_
    rw [changeOriginSeries_ofScalars_apply]
    simp [c, add_comm (1 : ℕ) l, smul_eq_mul, nsmul_eq_mul, mul_assoc]
  have hL_deriv :
      HasDerivAt (fun w : 𝕜 ↦ L_fun (fun _ ↦ w) 0)
        (∑ i : n, -L_val * v i *
          deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) r := by
    have hfun : (fun w : 𝕜 ↦ L_fun (fun _ ↦ w) 0) =
        fun w ↦ ∑ i : n, (-L_val * v i) *
          ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i) w := by
      ext w
      simp [L_fun, BilinearSystem.controllabilitySeries_def, v, dotProduct, Finset.mul_sum,
        mul_assoc]
    rw [hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ (hd_coord i).const_mul (-L_val * v i)
  have hfd_L :
      HasFDerivAt L_fun
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (∑ i : n, -L_val * v i *
            deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1))
        (fun _ ↦ r) :=
    hasFDerivAt_of_fin_one (n := Fin 1) (F := fun w _ ↦ L_fun (fun _ ↦ w) 0)
      (d := fun _ ↦ ∑ i : n, -L_val * v i *
        deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r)
      (ζ_r := fun _ ↦ r) (fun _ ↦ hL_deriv)
  have hLHS : bil.bilinearEquivalentModelLHS lam R_val mu L_val r r_dot =
      -(fderiv 𝕜 L_fun (fun _ ↦ r) (fun _ ↦ r_dot)) 0 := by
    rw [hfd_L.fderiv]
    simp only [BilinearSystem.bilinearEquivalentModelLHS, ContinuousLinearMap.pi_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hsum_all :
        HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : 𝕜) *
          (L_val * (v ⬝ᵥ bil.phiCoeff lam R_val (l + 1))) * r ^ l)
          (∑ i : n, L_val * v i *
            deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) := by
      have h_each : ∀ i : n,
          HasSum (fun l : ℕ ↦ L_val * v i *
            (((l + 1 : ℕ) : 𝕜) * bil.phiCoeff lam R_val (l + 1) i * r ^ l))
            (L_val * v i *
              deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) :=
        fun i ↦ (hsum_deriv_coord i).mul_left (L_val * v i)
      refine (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ h_each i).congr_fun fun l ↦ ?_
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum_0 :
        HasSum (fun k : ℕ ↦ (k : 𝕜) * (L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) * r ^ (k - 1))
          (∑ i : n, L_val * v i *
            deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one] using hsum_all
    rw [hsum_0.tsum_eq]
    have hneg : -(∑ i : n, -L_val * v i *
        deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r) =
        ∑ i : n, L_val * v i *
          deriv (ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k i)) r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [← neg_mul, hneg]
  have hsum_mat : ∀ M : Matrix n n 𝕜,
      HasSum (fun k : ℕ ↦ L_val * (v ⬝ᵥ (M *ᵥ bil.phiCoeff lam R_val k)) * r ^ k)
        (L_val * (v ⬝ᵥ (M *ᵥ bil.controllabilitySeries lam R_val (fun _ ↦ r)))) := by
    intro M
    have h_each : ∀ j : n,
        HasSum (fun k : ℕ ↦ L_val * (v ᵥ* M) j * (bil.phiCoeff lam R_val k j * r ^ k))
          (L_val * (v ᵥ* M) j *
            ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) r) := fun j ↦
      (hasSum_ofScalarsSum_tail (c := fun k ↦ bil.phiCoeff lam R_val k j)
        (by simp) (hr j)).1.mul_left (L_val * (v ᵥ* M) j)
    have hsum_j := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ h_each j
    have hT :
        (∑ j : n, L_val * (v ᵥ* M) j *
          ofScalarsSum (E := 𝕜) (fun k ↦ bil.phiCoeff lam R_val k j) r) =
          L_val * (v ⬝ᵥ (M *ᵥ bil.controllabilitySeries lam R_val (fun _ ↦ r))) := by
      rw [Matrix.dotProduct_mulVec v M]
      simp only [BilinearSystem.controllabilitySeries_def, dotProduct, Finset.mul_sum, mul_assoc]
    rw [← hT]
    refine hsum_j.congr_fun fun k ↦ ?_
    rw [Matrix.dotProduct_mulVec v M]
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hRHS : bil.bilinearEquivalentModelRHS lam R_val mu L_val r u_r =
      -(L_s (fun _ ↦ r) - V_fun (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) 0 := by
    rw [BilinearSystem.bilinearEquivalentModelRHS, (hsum_mat bil.A).tsum_eq,
      (hsum_mat bil.N).tsum_eq]
    have hLs_eq : L_s (fun _ ↦ r) = bil.bilinearShiftedLoewnerFun lam R_val mu L_val (fun _ ↦ r) :=
      (bil.bilinearShiftedLoewnerFun_eq_shiftedLoewnerFun lam R_val mu L_val hmu (fun _ ↦ r)).symm
    rw [hLs_eq]
    simp only [Pi.sub_apply, BilinearSystem.bilinearShiftedLoewnerFun, V_fun,
      BilinearSystem.bilinearLoewnerV, Matrix.mulVec, Matrix.of_apply, v]
    have hadd :
        (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          (bil.B + bil.N *ᵥ bil.controllabilitySeries lam R_val fun _ ↦ r) =
          (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.B +
            (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
              (bil.N *ᵥ bil.controllabilitySeries lam R_val fun _ ↦ r) :=
      dotProduct_add _ _ _
    simp only [dotProduct, Fin.sum_univ_one] at hadd ⊢
    rw [hadd]
    ring
  refine ⟨hLHS, hRHS, fun J_inv hJl hJr ↦ ?_⟩
  rw [hLHS, hRHS, neg_inj]
  have hvel :
      (loewnerReducedSystem J_inv L_s V_fun
        (bil.bilinearLoewnerW lam R_val)).velocity (fun _ ↦ r) (fun _ ↦ u_r) =
        J_inv (fun _ ↦ r) (L_s (fun _ ↦ r) - V_fun (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) := by
    rw [InputAffineSystem.velocity_def, loewnerReducedSystem_f, loewnerReducedSystem_g_mulVec,
      ← sub_eq_add_neg, ← map_sub]
  rw [hvel]
  constructor
  · intro heq
    have hvec : fderiv 𝕜 L_fun (fun _ ↦ r) (fun _ ↦ r_dot) =
        L_s (fun _ ↦ r) - V_fun (fun _ ↦ r) *ᵥ (fun _ ↦ u_r) := by
      ext i
      fin_cases i
      exact heq
    have happ := congrArg (J_inv (fun _ ↦ r)) hvec
    have hid := ContinuousLinearMap.ext_iff.mp hJl (fun _ ↦ r_dot)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid] at happ
    exact congrFun happ 0
  · intro heq
    have hvec : (fun _ : Fin 1 ↦ r_dot) =
        J_inv (fun _ ↦ r) (L_s (fun _ ↦ r) - V_fun (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) := by
      ext i
      fin_cases i
      exact heq
    have happ := congrArg (fderiv 𝕜 L_fun (fun _ ↦ r)) hvec
    have hid := ContinuousLinearMap.ext_iff.mp hJr
      (L_s (fun _ ↦ r) - V_fun (fun _ ↦ r) *ᵥ (fun _ ↦ u_r))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid] at happ
    exact congrFun happ 0

end BilinearLoewnerFunctions

end Papers.arxiv_2311_06125
