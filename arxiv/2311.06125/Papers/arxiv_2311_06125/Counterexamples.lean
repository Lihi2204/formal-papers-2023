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

public import Papers.arxiv_2311_06125.CanonicalBilinear

/-!
# Case-2 Theorem 5 Disproof and Standing-Hypothesis Counterexamples

This module establishes the Case-2 refutation of Theorem 5 and standing-hypothesis counterexamples
for literal printed signs, frequency orderings, and non-square pencils in Kergus, Gosea, and
Petreczky, *Loewner functions for bilinear systems* (`arXiv:2311.06125v2`).

All counterexamples use the canonical $2$-dimensional complex strictly Hurwitz bilinear system
`canonicalComplexBilinearSystem` ($E = I_2$, $A = \mathrm{diag}(-1, -2)$, $N \ne 0$ with $N^2 = 0$,
and distinct purely imaginary generator eigenvalues $\lambda = i, \mu = -i$ or
$\Lambda = \mathrm{diag}(i, 2i), M = \mathrm{diag}(-i, -2i)$). The system definition,
standing-hypothesis non-vacuity (`canonicalComplexBilinearSystem_joint_nonvacuity`,
`canonicalComplexBilinearSystem_multi_nonvacuity`), and theorem-level non-vacuity
(`canonicalComplexBilinearSystem_theorems_nonvacuity`) live in `CanonicalBilinear.lean` and
`TheoremsNonvacuity.lean`.

## Main declarations

- `Papers.arxiv_2311_06125.theorem5_decoupled_controllability_disproof`,
  `Papers.arxiv_2311_06125.theorem5_no_decoupled_solution`:
  Case-2 refutation of Theorem 5 (`main.tex:608-633`, `arXiv:2311.06125v2`) under all standing
  hypotheses, proving both that the decoupled column sum fails `SolvesControllabilityPDE` on every
  neighborhood of $0$ and that no decoupled ansatz $X(\zeta_1, \zeta_2) = f_0(\zeta_1) +
  f_1(\zeta_2)$ with $f_0(0) = f_1(0) = 0$ solves Eq. (4) on any neighborhood of $0$.
- `Papers.arxiv_2311_06125.literalPrintedLeftLoewnerFun_sign_disproof`:
  refutation of literal Eq. (30) (`\label{eq:left_Loewner_fun}`, `main.tex:345`) on every
  neighborhood of $0$ under all standing hypotheses.
- `Papers.arxiv_2311_06125.gtf_ascending_ne_descending_counterexample`:
  refutation of the ascending frequency ordering in Eq. (47) (`\label{eq:BLF_interpolation}`,
  `main.tex:595-596`) under all standing hypotheses.
- `Papers.arxiv_2311_06125.literal_eq43_sign_counterexample`,
  `Papers.arxiv_2311_06125.literal_eq44_kappa_one_sign_counterexample`,
  `Papers.arxiv_2311_06125.literal_eq45_sign_counterexample`,
  `Papers.arxiv_2311_06125.literal_eq44_eq46_nonsquare_obstruction`,
  `Papers.arxiv_2311_06125.literal_eq54_sign_counterexample`:
  standing-hypothesis counterexamples for the literal printed signs and non-square pencils in
  Eqs. (43)–(46) (`main.tex:521-589`) and Eq. (54) (`main.tex:670, 673`).

## Source correspondence

- `main.tex`, lines 345, 521–673 (`arXiv:2311.06125v2`).
-/

namespace Papers.arxiv_2311_06125

open Matrix FormalMultilinearSeries
open scoped Matrix ENNReal Topology

public section

/-! ### Case-2 Refutation of Theorem 5 (Section 3.4, `main.tex:608-633`) -/

private lemma canon_multi_fderiv_sum
    (lam R_vec : Fin 2 → ℂ)
    (h1 : ∀ j : Fin 2, lam j + 1 ≠ 0) (h2 : ∀ j : Fin 2, lam j + 2 ≠ 0)
    (h21 : ∀ j : Fin 2, 2 * lam j + 1 ≠ 0) (h22 : ∀ j : Fin 2, 2 * lam j + 2 ≠ 0)
    (ζ : Fin 2 → ℂ) :
    let bil := canonicalComplexBilinearSystem
    let X_sum : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
      fun w ↦ ∑ j : Fin 2, bil.multiControllabilityColumn lam R_vec j (fun _ ↦ w j)
    (fderiv ℂ X_sum ζ) ((diagonalLeftGenerator lam R_vec).Λ *ᵥ ζ) =
      ∑ j : Fin 2,
        (fderiv ℂ (bil.multiControllabilityColumn lam R_vec j) (fun _ ↦ ζ j))
          ((scalarLeftGenerator (lam j) (R_vec j)).Λ *ᵥ (fun _ ↦ ζ j)) := by
  intro bil X_sum
  have hcol_fd : ∀ j : Fin 2,
      HasFDerivAt (fun w : Fin 2 → ℂ ↦ bil.multiControllabilityColumn lam R_vec j (fun _ ↦ w j))
        ((fderiv ℂ (bil.multiControllabilityColumn lam R_vec j) (fun _ ↦ ζ j)).comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j)) ζ := by
    intro j
    have hpoly : bil.multiControllabilityColumn lam R_vec j =
        fun u : Fin 1 → ℂ ↦ fun i : Fin 2 ↦
          bil.phiCoeff (lam j) (R_vec j) 1 i * u 0 +
            bil.phiCoeff (lam j) (R_vec j) 2 i * (u 0) ^ 2 := by
      ext u i
      rw [BilinearSystem.multiControllabilityColumn_def]
      exact congrFun (canonicalComplexBilinearSystem_controllabilitySeries_eq_poly
        (lam j) (R_vec j) (h1 j) (h2 j) (h21 j) (h22 j) u) i
    have hdiff : DifferentiableAt ℂ (bil.multiControllabilityColumn lam R_vec j) (fun _ ↦ ζ j) := by
      rw [hpoly]
      refine differentiableAt_pi.mpr fun i ↦ ?_
      have h0 : DifferentiableAt ℂ (fun u : Fin 1 → ℂ ↦ u 0) (fun _ ↦ ζ j) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).differentiableAt
      simp only [sq]
      exact ((differentiableAt_const _).mul h0).add ((differentiableAt_const _).mul (h0.mul h0))
    have hlin : HasFDerivAt (fun w : Fin 2 → ℂ ↦ (fun _ : Fin 1 ↦ w j))
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j) ζ :=
      hasFDerivAt_pi.mpr fun _ ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt
    exact hdiff.hasFDerivAt.comp ζ hlin
  have hsum_fd : HasFDerivAt X_sum
      (∑ j : Fin 2,
        (fderiv ℂ (bil.multiControllabilityColumn lam R_vec j) (fun _ ↦ ζ j)).comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j)) ζ := by
    have hfun : X_sum = fun w : Fin 2 → ℂ ↦
        ∑ j ∈ (Finset.univ : Finset (Fin 2)),
          bil.multiControllabilityColumn lam R_vec j (fun _ ↦ w j) := rfl
    rw [hfun]
    exact HasFDerivAt.fun_sum fun j _ ↦ hcol_fd j
  rw [hsum_fd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  ext _
  simp [diagonalLeftGenerator_Λ_mulVec, scalarLeftGenerator_Λ_mulVec]

/-- **Case-2 Refutation of Theorem 5** (`main.tex:608-633`, `arXiv:2311.06125v2`):
Under all standing hypotheses of the paper ($\mathbb{C}^2$, $E = I$, strictly Hurwitz
$A = \mathrm{diag}(-1, -2)$, $N \ne 0$, $\rho = 2$, diagonal left generator
$\Lambda = \mathrm{diag}(i, 2i)$ with distinct purely imaginary eigenvalues and $R = [1, 1]$),
the decoupled column sum $X(\zeta_r) = \sum_{j=1}^2 X^{(j)}(\zeta_{r,j})$ constructed from
Eqs. (48)–(50) fails to solve the tangential generalized controllability PDE (Eq. (4)) on **every**
neighborhood $U \in \mathcal{N}(0)$ of the origin. -/
theorem theorem5_decoupled_controllability_disproof :
    let bil := canonicalComplexBilinearSystem
    let lam : Fin 2 → ℂ := ![Complex.I, 2 * Complex.I]
    let R_vec : Fin 2 → ℂ := ![1, 1]
    let X_sum : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
      fun ζ ↦ ∑ j : Fin 2, bil.multiControllabilityColumn lam R_vec j (fun _ ↦ ζ j)
    ∀ U : Set (Fin 2 → ℂ), U ∈ 𝓝 (0 : Fin 2 → ℂ) →
      ¬ SolvesControllabilityPDE bil.toInputAffineSystem
          (diagonalLeftGenerator lam R_vec) X_sum U := by
  intro bil lam R_vec X_sum U hU hPDE
  have h1 : ∀ j : Fin 2, lam j + 1 ≠ 0 := fun j ↦ by
    fin_cases j
    · simpa [lam] using canon_nat_mul_I_add_pos_ne_zero 1 1 one_pos
    · simpa [lam] using canon_nat_mul_I_add_pos_ne_zero 2 1 one_pos
  have h2 : ∀ j : Fin 2, lam j + 2 ≠ 0 := fun j ↦ by
    fin_cases j
    · simpa [lam] using canon_nat_mul_I_add_pos_ne_zero 1 2 two_pos
    · simpa [lam] using canon_nat_mul_I_add_pos_ne_zero 2 2 two_pos
  have h21 : ∀ j : Fin 2, 2 * lam j + 1 ≠ 0 := fun j ↦ by
    fin_cases j
    · simpa [lam] using canon_nat_mul_I_add_pos_ne_zero 2 1 one_pos
    · have h4 : (2 : ℂ) * lam ⟨1, by omega⟩ + 1 = ((4 : ℕ) : ℂ) * Complex.I + (1 : ℝ) := by
        simp [lam]; ring
      rw [h4]
      exact canon_nat_mul_I_add_pos_ne_zero 4 1 one_pos
  have h22 : ∀ j : Fin 2, 2 * lam j + 2 ≠ 0 := fun j ↦ by
    fin_cases j
    · simpa [lam] using canon_nat_mul_I_add_pos_ne_zero 2 2 two_pos
    · have h4 : (2 : ℂ) * lam ⟨1, by omega⟩ + 2 = ((4 : ℕ) : ℂ) * Complex.I + (2 : ℝ) := by
        simp [lam]; ring
      rw [h4]
      exact canon_nat_mul_I_add_pos_ne_zero 4 2 two_pos
  have h_inv_all : ∀ (j : Fin 2) (k : ℕ), k ≠ 0 →
      IsUnit ((((k : ℕ) : ℂ) * lam j) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det := by
    intro j k _
    fin_cases j
    · exact canonicalComplexBilinearSystem_pencil_isUnit _
        (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 1 one_pos)
        (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 2 two_pos)
    · have hcast : ((k : ℕ) : ℂ) * lam ⟨1, by omega⟩ = (((2 * k : ℕ) : ℂ) * Complex.I) := by
        simp [lam]; ring
      rw [hcast]
      exact canonicalComplexBilinearSystem_pencil_isUnit _
        (canon_nat_mul_I_add_pos_ne_zero (2 * k) 1 one_pos)
        (canon_nat_mul_I_add_pos_ne_zero (2 * k) 2 two_pos)
  -- Pick a small nonzero diagonal point ζ = (t, t) ∈ U
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℂ := ((ε / 2 : ℝ) : ℂ)
  have ht_ne : t ≠ 0 := by
    simp only [t, ne_eq, Complex.ofReal_eq_zero]
    linarith
  let ζ : Fin 2 → ℂ := fun _ ↦ t
  have hζU : ζ ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε_pos]
    intro i
    simp only [ζ, t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
    linarith
  -- Evaluate the claimed multi-generator PDE at ζ
  have h_lhs := ((solvesControllabilityPDE_iff _ _ _ _).mp hPDE).2 ζ hζU |>.2
  rw [canon_multi_fderiv_sum lam R_vec h1 h2 h21 h22 ζ] at h_lhs
  -- Substitute the 1D PDE for each column j (radius = ⊤, so every point is inside the open ball)
  have hcol_pde : ∀ j : Fin 2,
      (fderiv ℂ (canonicalComplexBilinearSystem.multiControllabilityColumn lam R_vec j)
          (fun _ ↦ ζ j))
        ((scalarLeftGenerator (lam j) (R_vec j)).Λ *ᵥ (fun _ ↦ ζ j)) =
      canonicalComplexBilinearSystem.A *ᵥ
          canonicalComplexBilinearSystem.multiControllabilityColumn lam R_vec j (fun _ ↦ ζ j) +
        ((scalarLeftGenerator (lam j) (R_vec j)).R *ᵥ (fun _ ↦ ζ j)) 0 •
          (canonicalComplexBilinearSystem.N *ᵥ
            canonicalComplexBilinearSystem.multiControllabilityColumn lam R_vec j (fun _ ↦ ζ j) +
            canonicalComplexBilinearSystem.B) := by
    intro j
    have hp := bil.multiControllabilityColumn_solves_pde lam R_vec j (h_inv_all j) (U := Set.univ)
      (fun w _ i ↦ by
        rw [canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) fun k hk ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          rw [canonicalComplexBilinearSystem_phiCoeff_ge_three (lam j) (R_vec j)
            (h1 j) (h2 j) (h21 j) (h22 j) m]
          rfl]
        exact ENNReal.coe_lt_top)
    have hpe := ((solvesControllabilityPDE_iff _ _ _ _).mp hp).2 (fun _ ↦ ζ j) (Set.mem_univ _) |>.2
    simpa [bil, BilinearSystem.toInputAffineSystem_f, BilinearSystem.toInputAffineSystem_g_mulVec]
      using hpe
  -- Evaluate coordinate 0 of h_lhs
  have h0 := congrFun h_lhs 0
  simp only [hcol_pde, Finset.sum_apply, Pi.add_apply, BilinearSystem.toInputAffineSystem_f,
    BilinearSystem.toInputAffineSystem_g_mulVec, diagonalLeftGenerator_R_mulVec,
    scalarLeftGenerator_R_mulVec, Fin.sum_univ_two, X_sum] at h0
  -- Simplify matrix-vector products on coordinate 0
  have hcol_val : ∀ j : Fin 2,
      (bil.multiControllabilityColumn lam R_vec j (fun _ ↦ t)) 1 =
        (lam j + 2)⁻¹ * t := by
    intro j
    rw [BilinearSystem.multiControllabilityColumn_def,
      canonicalComplexBilinearSystem_controllabilitySeries_eq_poly (lam j) (R_vec j)
        (h1 j) (h2 j) (h21 j) (h22 j),
      canonicalComplexBilinearSystem_phiCoeff_one (lam j) (R_vec j) (h1 j) (h2 j),
      canonicalComplexBilinearSystem_phiCoeff_two (lam j) (R_vec j) (h1 j) (h2 j) (h21 j) (h22 j)]
    have hRj : R_vec j = 1 := by fin_cases j <;> rfl
    simp [hRj]
  have hcross : ((lam 0 + 2)⁻¹ + (lam 1 + 2)⁻¹) * t ^ 2 = 0 := by
    have hR0 : R_vec 0 = 1 := rfl
    have hR1 : R_vec 1 = 1 := rfl
    have hc0 : canonicalComplexBilinearSystem.multiControllabilityColumn lam R_vec 0 (fun _ ↦ t) 1 =
        (lam 0 + 2)⁻¹ * t := hcol_val 0
    have hc1 : canonicalComplexBilinearSystem.multiControllabilityColumn lam R_vec 1 (fun _ ↦ t) 1 =
        (lam 1 + 2)⁻¹ * t := hcol_val 1
    dsimp only [bil, ζ] at h0
    rw [hR0, hR1] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, one_mul] at h0
    rw [hc0, hc1] at h0
    simp only [canonicalComplexBilinearSystem_A, canonicalComplexBilinearSystem_N,
      canonicalComplexBilinearSystem_B, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      ne_eq, Fin.zero_ne_one, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, zero_mul, add_zero,
      zero_add] at h0
    linear_combination -h0
  have hsum_ne : (lam 0 + 2)⁻¹ + (lam 1 + 2)⁻¹ ≠ 0 := by
    have ha : lam 0 + 2 ≠ 0 := h2 0
    have hb : lam 1 + 2 ≠ 0 := h2 1
    rw [inv_add_inv ha hb]
    refine div_ne_zero ?_ (mul_ne_zero ha hb)
    intro hnum
    have hre := congrArg Complex.re hnum
    norm_num [lam] at hre
  exact mul_ne_zero hsum_ne (pow_ne_zero 2 ht_ne) hcross

/-- Stronger Case-2 obstruction for Theorem 5 (`main.tex:608-633`): on
`canonicalComplexBilinearSystem` with $\Lambda = \mathrm{diag}(i, 2i)$ and $R = [1, 1]$, **no**
decoupled function $X(\zeta_1, \zeta_2) = f_0(\zeta_1) + f_1(\zeta_2)$ with $f_0(0) = f_1(0) = 0$
can solve `SolvesControllabilityPDE` on any neighborhood $U \in \mathcal{N}(0)$ of the origin. -/
theorem theorem5_no_decoupled_solution :
    let bil := canonicalComplexBilinearSystem
    let lam : Fin 2 → ℂ := ![Complex.I, 2 * Complex.I]
    let R_vec : Fin 2 → ℂ := ![1, 1]
    ∀ (f₀ f₁ : ℂ → Fin 2 → ℂ) (U : Set (Fin 2 → ℂ)),
      f₀ 0 = 0 → f₁ 0 = 0 → U ∈ 𝓝 (0 : Fin 2 → ℂ) →
      ¬ SolvesControllabilityPDE bil.toInputAffineSystem (diagonalLeftGenerator lam R_vec)
          (fun ζ ↦ f₀ (ζ 0) + f₁ (ζ 1)) U := by
  intro bil lam R_vec f₀ f₁ U hf₀ hf₁ hU hPDE
  have hPDE' := (solvesControllabilityPDE_iff _ _ _ _).mp hPDE
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  -- Helper: any point with coordinates of norm < ε belongs to U
  have hmemU : ∀ z w : ℂ, ‖z‖ < ε → ‖w‖ < ε → (![z, w] : Fin 2 → ℂ) ∈ U := by
    intro z w hz hw
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε_pos]
    intro i; fin_cases i <;> simpa
  -- Along the axes (z, 0) and (0, z), f₀ and f₁ are differentiable and satisfy the 1D PDEs
  have hf₀_diff : ∀ z : ℂ, ‖z‖ < ε → DifferentiableAt ℂ f₀ z := by
    intro z hz
    have hX := (hPDE'.2 ![z, 0] (hmemU z 0 hz (by simpa))).1
    have hinj : DifferentiableAt ℂ (fun s : ℂ ↦ (![s, 0] : Fin 2 → ℂ)) z :=
      differentiableAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact differentiableAt_id
        · exact differentiableAt_const 0
    have hcomp := hX.comp z hinj
    simpa [hf₁] using hcomp
  have hf₁_diff : ∀ z : ℂ, ‖z‖ < ε → DifferentiableAt ℂ f₁ z := by
    intro z hz
    have hX := (hPDE'.2 ![0, z] (hmemU 0 z (by simpa) hz)).1
    have hinj : DifferentiableAt ℂ (fun s : ℂ ↦ (![0, s] : Fin 2 → ℂ)) z :=
      differentiableAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact differentiableAt_const 0
        · exact differentiableAt_id
    have hcomp := hX.comp z hinj
    simpa [hf₀] using hcomp
  -- Compute fderiv of (ζ ↦ f₀ (ζ 0) + f₁ (ζ 1)) at any (z, w) with ‖z‖, ‖w‖ < ε
  have hfd_dec : ∀ z w : ℂ, ‖z‖ < ε → ‖w‖ < ε →
      ∀ v : Fin 2 → ℂ,
        (fderiv ℂ (fun ζ : Fin 2 → ℂ ↦ f₀ (ζ 0) + f₁ (ζ 1)) ![z, w]) v =
          v 0 • deriv f₀ z + v 1 • deriv f₁ w := by
    intro z w hz hw v
    have h0 := (hf₀_diff z hz).hasDerivAt.hasFDerivAt.comp (![z, w] : Fin 2 → ℂ)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).hasFDerivAt
    have h1 := (hf₁_diff w hw).hasDerivAt.hasFDerivAt.comp (![z, w] : Fin 2 → ℂ)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2)).hasFDerivAt
    have hadd : HasFDerivAt (fun ζ : Fin 2 → ℂ ↦ f₀ (ζ 0) + f₁ (ζ 1)) _ (![z, w] : Fin 2 → ℂ) :=
      h0.add h1
    rw [hadd.fderiv]
    simp
  -- Evaluate the PDE at (z, 0), (0, z), and (z, z) for ‖z‖ < ε
  have h_axis0 : ∀ z : ℂ, ‖z‖ < ε →
      (lam 0 * z) • deriv f₀ z = bil.A *ᵥ f₀ z + z • (bil.N *ᵥ f₀ z + bil.B) := by
    intro z hz
    have h := (hPDE'.2 ![z, 0] (hmemU z 0 hz (by simpa))).2
    rw [hfd_dec z 0 hz (by simpa)] at h
    simpa [diagonalLeftGenerator_Λ_mulVec, diagonalLeftGenerator_R_mulVec,
      BilinearSystem.toInputAffineSystem_f, BilinearSystem.toInputAffineSystem_g_mulVec,
      hf₁, R_vec] using h
  have h_axis1 : ∀ z : ℂ, ‖z‖ < ε →
      (lam 1 * z) • deriv f₁ z = bil.A *ᵥ f₁ z + z • (bil.N *ᵥ f₁ z + bil.B) := by
    intro z hz
    have h := (hPDE'.2 ![0, z] (hmemU 0 z (by simpa) hz)).2
    rw [hfd_dec 0 z (by simpa) hz] at h
    simpa [diagonalLeftGenerator_Λ_mulVec, diagonalLeftGenerator_R_mulVec,
      BilinearSystem.toInputAffineSystem_f, BilinearSystem.toInputAffineSystem_g_mulVec,
      hf₀, R_vec] using h
  have hne10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  -- Subtract axis PDEs from the diagonal (z, z) PDE to show f₀ z 1 + f₁ z 1 = 0 for 0 < ‖z‖ < ε
  have h_sum1_zero : ∀ z : ℂ, ‖z‖ < ε → f₀ z 1 + f₁ z 1 = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [hf₀, hf₁]
    · have hdiag := (hPDE'.2 ![z, z] (hmemU z z hz hz)).2
      rw [hfd_dec z z hz hz] at hdiag
      simp only [diagonalLeftGenerator_Λ_mulVec, diagonalLeftGenerator_R_mulVec] at hdiag
      have ha0 := congrFun (h_axis0 z hz) 0
      have ha1 := congrFun (h_axis1 z hz) 0
      have hd0 := congrFun hdiag 0
      simp only [BilinearSystem.toInputAffineSystem_f, BilinearSystem.toInputAffineSystem_g_mulVec,
        R_vec, bil, canonicalComplexBilinearSystem_A, canonicalComplexBilinearSystem_N,
        canonicalComplexBilinearSystem_B, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.zero_ne_one,
        not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        one_mul, zero_mul, add_zero, zero_add] at ha0 ha1 hd0
      have hprod : (f₀ z 1 + f₁ z 1) * z = 0 := by linear_combination ha0 + ha1 - hd0
      exact (mul_eq_zero.mp hprod).resolve_right hz0
  -- Substitute f₁ s 1 = -g s into the coordinate-1 axis ODEs to obtain an algebraic contradiction
  let g : ℂ → ℂ := fun s ↦ f₀ s 1
  have hg_eq : ∀ s : ℂ, ‖s‖ < ε → f₁ s 1 = -g s := fun s hs ↦
    eq_neg_of_add_eq_zero_right (h_sum1_zero s hs)
  have h_deriv_neg : ∀ s : ℂ, ‖s‖ < ε → deriv (fun u ↦ f₁ u 1) s = -deriv g s := by
    intro s hs
    have hev : (fun u ↦ f₁ u 1) =ᶠ[𝓝 s] (fun u ↦ -g u) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hs] with u hu
      exact hg_eq u hu
    rw [hev.deriv_eq, deriv.fun_neg]
  have h_ode0 : ∀ s : ℂ, ‖s‖ < ε → lam 0 * s * deriv g s = -2 * g s + s := by
    intro s hs
    have h1 := congrFun (h_axis0 s hs) 1
    have hd : deriv f₀ s 1 = deriv g s := by
      have hcomp := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
        (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hf₀_diff s hs).hasDerivAt).deriv
      exact hcomp.symm
    simp only [bil, canonicalComplexBilinearSystem_A, canonicalComplexBilinearSystem_N,
      canonicalComplexBilinearSystem_B, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, hne10, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul,
      add_zero, zero_add, hd] at h1
    linear_combination h1
  have h_ode1 : ∀ s : ℂ, ‖s‖ < ε → lam 1 * s * (-deriv g s) = -2 * (-g s) + s := by
    intro s hs
    have h1 := congrFun (h_axis1 s hs) 1
    have hd : deriv f₁ s 1 = -deriv g s := by
      have hcomp := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
        (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hf₁_diff s hs).hasDerivAt).deriv
      rw [← h_deriv_neg s hs]
      exact hcomp.symm
    simp only [bil, canonicalComplexBilinearSystem_A, canonicalComplexBilinearSystem_N,
      canonicalComplexBilinearSystem_B, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, hne10, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul,
      add_zero, zero_add, hd, hg_eq s hs] at h1
    linear_combination h1
  have h_const_deriv : ∀ s : ℂ, ‖s‖ < ε → s ≠ 0 → deriv g s = 2 * Complex.I := by
    intro s hs hs0
    have h0s := h_ode0 s hs
    have h1s := h_ode1 s hs
    have hcomb : ((lam 0 - lam 1) * deriv g s - 2) * s = 0 := by
      linear_combination h0s + h1s
    have hsub : (lam 0 - lam 1) * deriv g s = 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hs0)
    have hlam : lam 0 - lam 1 = -Complex.I := by simp [lam]; ring
    rw [hlam] at hsub
    have hI := congrArg (fun x ↦ Complex.I * x) hsub
    simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at hI
    linear_combination hI
  have h_g_lin : ∀ s : ℂ, ‖s‖ < ε → s ≠ 0 → g s = (3 / 2 : ℂ) * s := by
    intro s hs hs0
    have h0s := h_ode0 s hs
    rw [h_const_deriv s hs hs0] at h0s
    have hlam0 : lam 0 = Complex.I := rfl
    rw [hlam0] at h0s
    have hI2 : Complex.I * s * (2 * Complex.I) = -2 * s := by
      calc Complex.I * s * (2 * Complex.I) = 2 * (Complex.I * Complex.I) * s := by ring
      _ = 2 * (-1) * s := by rw [Complex.I_mul_I]
      _ = -2 * s := by ring
    rw [hI2] at h0s
    linear_combination h0s / 2
  let t : ℂ := ((ε / 2 : ℝ) : ℂ)
  have ht_norm : ‖t‖ < ε := by
    simp only [t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
    linarith
  have ht_ne : t ≠ 0 := by
    simp only [t, ne_eq, Complex.ofReal_eq_zero]
    linarith
  have hev_lin : g =ᶠ[𝓝 t] fun s : ℂ ↦ (3 / 2 : ℂ) * s := by
    have hopen : IsOpen ({s : ℂ | ‖s‖ < ε} ∩ {s : ℂ | s ≠ 0}) :=
      (isOpen_lt continuous_norm continuous_const).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨ht_norm, ht_ne⟩] with s ⟨hs1, hs2⟩
    exact h_g_lin s hs1 hs2
  have hd_three_half : deriv g t = (3 / 2 : ℂ) := by
    rw [hev_lin.deriv_eq]
    simp
  have hd_two_I : deriv g t = 2 * Complex.I := h_const_deriv t ht_norm ht_ne
  have heq : (3 / 2 : ℂ) = 2 * Complex.I := hd_three_half.symm.trans hd_two_I
  have hre := congrArg Complex.re heq
  norm_num at hre

/-! ### Standing-hypothesis counterexamples for repairable printed discrepancies -/

/-- Refutation of literal Equation (30) (`\label{eq:left_Loewner_fun}`, `main.tex:345`) under all
standing hypotheses of `arXiv:2311.06125v2`: on `canonicalComplexBilinearSystem` at
$(\lambda, R, \mu, L) = (i, 1, -i, 1)$, the literal printed left Loewner function
`literalPrintedLeftLoewnerFun` (with sign $+(k\lambda - \mu)^{-1}$) fails `SolvesLeftLoewnerPDE`
on every neighborhood $U \in \mathcal{N}(0)$. -/
theorem literalPrintedLeftLoewnerFun_sign_disproof :
    let bil := canonicalComplexBilinearSystem
    let lam : ℂ := Complex.I
    let mu : ℂ := -Complex.I
    ∀ U : Set (Fin 1 → ℂ), U ∈ 𝓝 (0 : Fin 1 → ℂ) →
      ¬ SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
          (loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam 1)
            (bil.observabilityLinear mu 1))
          (bil.literalPrintedLeftLoewnerFun lam 1 mu 1) U := by
  intro bil lam mu U hU hPDE
  obtain ⟨h1, h2, h21, h22, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have hrad_l : (ofScalars ℂ (bil.psiLeftCoeff lam 1 mu 1)).radius = ⊤ :=
    canon_ofScalars_radius_eq_top_of_eventually_zero (M := 4) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact canonicalComplexBilinearSystem_psiLeftCoeff_ge_four lam 1 mu 1 h1 h2 h21 h22 m
  have hrad_x : ∀ i : Fin 2, (ofScalars ℂ (fun k ↦ bil.phiCoeff lam 1 k i)).radius = ⊤ := fun i ↦
    canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [canonicalComplexBilinearSystem_phiCoeff_ge_three lam 1 h1 h2 h21 h22 m]
      rfl
  -- By bilinearLeftLoewnerFun_solves_pde, bilinearLeftLoewnerFun solves the PDE on Set.univ
  have hV_eq : bil.bilinearLoewnerV lam 1 mu 1 =
      loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam 1)
        (bil.observabilityLinear mu 1) := by
    ext w i j
    exact congrFun (congrFun (bil.bilinearLoewnerV_eq_loewnerV lam 1 mu 1 w) i) j
  have hrep : SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
      (loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam 1)
        (bil.observabilityLinear mu 1))
      (bil.bilinearLeftLoewnerFun lam 1 mu 1) Set.univ := by
    rw [← hV_eq]
    exact bil.bilinearLeftLoewnerFun_solves_pde lam 1 mu 1
      (fun k _ h ↦ by
        have him := congrArg Complex.im h
        simp [lam, mu] at him
        linarith [Nat.cast_nonneg (α := ℝ) k])
      (fun w _ i ↦ by rw [hrad_x i]; exact ENNReal.coe_lt_top)
      (fun w _ ↦ by rw [hrad_l]; exact ENNReal.coe_lt_top)
  -- Since literalPrintedLeftLoewnerFun = -bilinearLeftLoewnerFun, adding the two PDEs at a small
  -- nonzero point yields 2 * V(ζ) * R * ζ = 0, so V(0) = 0, contradicting C(μI - A)⁻¹ B ≠ 0!
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hV_zero : ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 →
      (loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam 1)
        (bil.observabilityLinear mu 1) (fun _ ↦ z) *ᵥ
          ((scalarLeftGenerator lam 1).R *ᵥ fun _ ↦ z)) 0 = 0 := by
    intro z hz _
    have hζU : (fun _ : Fin 1 ↦ z) ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε_pos]
      intro _; exact hz
    have he1 := ((solvesLeftLoewnerPDE_iff _ _ _ _ _).mp hPDE).2 (fun _ ↦ z) hζU
    have he2 := ((solvesLeftLoewnerPDE_iff _ _ _ _ _).mp hrep).2 (fun _ ↦ z) (Set.mem_univ _)
    have hneg : bil.literalPrintedLeftLoewnerFun lam 1 mu 1 =
        fun w ↦ -bil.bilinearLeftLoewnerFun lam 1 mu 1 w := by
      ext w
      exact congrFun (bil.literalPrintedLeftLoewnerFun_def lam 1 mu 1 w) _
    have hfd_neg : fderiv ℂ (bil.literalPrintedLeftLoewnerFun lam 1 mu 1) (fun _ ↦ z) =
        -fderiv ℂ (bil.bilinearLeftLoewnerFun lam 1 mu 1) (fun _ ↦ z) := by
      rw [hneg]
      exact he2.1.hasFDerivAt.neg.fderiv
    have h1_0 := congrFun he1.2 0
    have h2_0 := congrFun he2.2 0
    rw [hfd_neg, _root_.neg_apply, Pi.neg_apply, hneg] at h1_0
    simp only [scalarRightGenerator_M_mulVec, Pi.sub_apply, Pi.neg_apply, mul_neg] at h1_0 h2_0
    have h2v : (2 : ℂ) * (loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam 1)
        (bil.observabilityLinear mu 1) (fun _ ↦ z) *ᵥ
          ((scalarLeftGenerator lam 1).R *ᵥ fun _ ↦ z)) 0 = 0 := by
      linear_combination h1_0 + h2_0
    exact (mul_eq_zero.mp h2v).resolve_left two_ne_zero
  -- Compute V(z) * z explicitly: V(z) * z = (mu + 1)⁻¹ * (1 + (lam + 2)⁻¹ * z) * z
  have hVz : ∀ z : ℂ,
      (loewnerV bil.toInputAffineSystem (bil.controllabilitySeries lam 1)
        (bil.observabilityLinear mu 1) (fun _ ↦ z) *ᵥ
          ((scalarLeftGenerator lam 1).R *ᵥ fun _ ↦ z)) 0 =
        (mu + 1)⁻¹ * (1 + (lam + 2)⁻¹ * z) * z := by
    intro z
    dsimp only [bil]
    rw [loewnerV_mulVec, BilinearSystem.toInputAffineSystem_g_mulVec,
      (canonicalComplexBilinearSystem.hasFDerivAt_observabilityLinear mu 1 _).fderiv]
    simp only [scalarLeftGenerator_R_mulVec, ContinuousLinearMap.pi_apply, sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul,
      canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2,
      canonicalComplexBilinearSystem_controllabilitySeries_eq_poly lam 1 h1 h2 h21 h22,
      canonicalComplexBilinearSystem_phiCoeff_one lam 1 h1 h2,
      canonicalComplexBilinearSystem_phiCoeff_two lam 1 h1 h2 h21 h22]
    simp [canonicalComplexBilinearSystem_N, canonicalComplexBilinearSystem_B,
      canonicalComplexBilinearSystem_C, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  -- Pick small real t > 0 with ‖t‖ < ε and t ≠ -(lam + 2)
  let t : ℂ := ((min (ε / 2) (1 / 2) : ℝ) : ℂ)
  have ht_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε_pos) (by norm_num)
  have ht_norm : ‖t‖ < ε := by
    simp only [t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have ht_ne : t ≠ 0 := by
    simp only [t, ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt ht_pos
  have h0 := hV_zero t ht_norm ht_ne
  rw [hVz t] at h0
  have hfac : 1 + (lam + 2)⁻¹ * t ≠ 0 := by
    intro h
    have hmul : (lam + 2) * (1 + (lam + 2)⁻¹ * t) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ h2, one_mul] at hmul
    have him := congrArg Complex.im hmul
    simp [lam, t] at him
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hmu1) hfac) ht_ne h0

/-- Refutation of the ascending frequency ordering in Equation (47) (`\label{eq:BLF_interpolation}`,
`main.tex:595-596`) under all standing hypotheses of `arXiv:2311.06125v2`: on
`canonicalComplexBilinearSystem` with $\lambda = i$, the descending generalized transfer function
sample $H_2(2i, i)$ differs from the printed ascending sample $H_2(i, 2i)$. -/
theorem gtf_ascending_ne_descending_counterexample :
    canonicalComplexBilinearSystem.generalizedTransferFun [2 * Complex.I, Complex.I] ≠
      canonicalComplexBilinearSystem.generalizedTransferFun [Complex.I, 2 * Complex.I] := by
  obtain ⟨h1, h2, h21, h22, _, _⟩ := canon_imag_res_ne_zero
  have hdesc : canonicalComplexBilinearSystem.generalizedTransferFun [2 * Complex.I, Complex.I] =
      (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹ := by
    simp only [BilinearSystem.generalizedTransferFun_def, BilinearSystem.reachabilityVec_cons_cons,
      BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2,
      canonicalComplexBilinearSystem_pencil_inv (2 * Complex.I) h21 h22]
    simp [canonicalComplexBilinearSystem_N, canonicalComplexBilinearSystem_B,
      canonicalComplexBilinearSystem_C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hasc : canonicalComplexBilinearSystem.generalizedTransferFun [Complex.I, 2 * Complex.I] =
      (Complex.I + 1)⁻¹ * (2 * Complex.I + 2)⁻¹ := by
    simp only [BilinearSystem.generalizedTransferFun_def, BilinearSystem.reachabilityVec_cons_cons,
      BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2,
      canonicalComplexBilinearSystem_pencil_inv (2 * Complex.I) h21 h22]
    simp [canonicalComplexBilinearSystem_N, canonicalComplexBilinearSystem_B,
      canonicalComplexBilinearSystem_C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hdesc, hasc]
  intro h
  have hcross : (Complex.I + 1) * (2 * Complex.I + 2) = (2 * Complex.I + 1) * (Complex.I + 2) := by
    have hmul := congrArg
      (fun x ↦ x * ((2 * Complex.I + 1) * (Complex.I + 2) * (Complex.I + 1) * (2 * Complex.I + 2)))
      h
    have hL : (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹ *
        ((2 * Complex.I + 1) * (Complex.I + 2) * (Complex.I + 1) * (2 * Complex.I + 2)) =
        (Complex.I + 1) * (2 * Complex.I + 2) := by
      field_simp [h1, h2, h21, h22]
    have hR : (Complex.I + 1)⁻¹ * (2 * Complex.I + 2)⁻¹ *
        ((2 * Complex.I + 1) * (Complex.I + 2) * (Complex.I + 1) * (2 * Complex.I + 2)) =
        (2 * Complex.I + 1) * (Complex.I + 2) := by
      field_simp [h1, h2, h21, h22]
    exact hL.symm.trans (hmul.trans hR)
  have him := congrArg Complex.im hcross
  simp [Complex.mul_im, Complex.mul_re] at him
  norm_num at him

/-- Refutation of the literal minus sign in Equation (43) (`\label{eq:loewner_functions_BLF}`,
`main.tex:521`, $\mathcal{L}(\zeta_r) = -\mathbb{L}\mathbf{v}(\zeta_r)$) under all standing
hypotheses: because $\mathbb{L} = -\mathcal{O} E \mathcal{R}$ (Eq. (20)), the true identity is
$\mathcal{L}(\zeta_r) = +\mathbb{L}\mathbf{v}(\zeta_r) \ne -\mathbb{L}\mathbf{v}(\zeta_r)$. -/
theorem literal_eq43_sign_counterexample :
    let bil := canonicalComplexBilinearSystem
    let lam : ℂ := Complex.I
    let mu : ℂ := -Complex.I
    loewnerFun (bil.controllabilityTrunc lam 1 1) (bil.observabilityLinear mu 1) ![1] ≠
      -(bil.loewnerMatrix (momentMatchingLeftTuple mu) (momentMatchingRightTuple lam (κ := 1)) *ᵥ
        monomialVec (κ := 1) 1) := by
  intro bil lam mu h
  obtain ⟨h1, h2, _, _, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have hmu_unit := canonicalComplexBilinearSystem_pencil_isUnit mu hmu1 hmu2
  have hpos := (bil.momentMatching_loewner_identities canonicalComplexBilinearSystem_E_eq_one
    lam mu hmu_unit 1 ![1]).1
  have hzero : (2 : ℂ) * (bil.loewnerMatrix (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple lam (κ := 1)) *ᵥ monomialVec (κ := 1) 1) 0 = 0 := by
    have heq := congrFun (hpos.symm.trans h) 0
    simp only [Pi.neg_apply, Matrix.cons_val_zero] at heq
    linear_combination heq
  have hval : (bil.loewnerMatrix (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple lam (κ := 1)) *ᵥ monomialVec (κ := 1) 1) 0 =
      -((mu + 1)⁻¹ * (lam + 1)⁻¹) := by
    dsimp only [bil]
    rw [BilinearSystem.loewnerMatrix_def, canonicalComplexBilinearSystem_E_eq_one, Matrix.mul_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply, Matrix.mul_apply,
      BilinearSystem.observabilityMatrix_apply, BilinearSystem.reachabilityMatrix_apply,
      momentMatchingLeftTuple_apply, momentMatchingRightTuple_apply, Fin.val_zero, zero_add,
      descendingMultiples_one, monomialVec_apply, pow_one, mul_one,
      BilinearSystem.observabilityVec_singleton, BilinearSystem.reachabilityVec_singleton,
      BilinearSystem.resolvent_def, canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2,
      canonicalComplexBilinearSystem_pencil_inv lam h1 h2]
    simp [canonicalComplexBilinearSystem_B, canonicalComplexBilinearSystem_C,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hval] at hzero
  exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1)))
    hzero

/-- Refutation of the literal signs in Equation (44) (`\label{eq:model_BLF}`, `main.tex:533`,
$-\mathbb{L}\dot{x}_r = -\mathbb{L}_s x_r - \mathbf{T} x_r u - \mathbf{V} u$) at $\kappa = 1$
under all standing hypotheses: the literal Eq. (44) realization negates $B_{\mathrm{BLF}} =
+\mathbf{V}$ to $-\mathbf{V}$ (and $N_{\mathrm{BLF}} = +\mathbf{T}$ to $-\mathbf{T}$), which flips
the sign of the first generalized transfer function $H_1(\mu) \ne 0$ and fails to interpolate the
original system. -/
theorem literal_eq44_kappa_one_sign_counterexample :
    let bil := canonicalComplexBilinearSystem
    let lam : ℂ := Complex.I
    let mu : ℂ := -Complex.I
    let leftT := momentMatchingLeftTuple mu
    let rightT := momentMatchingRightTuple lam (κ := 1)
    let literalEq44 : BilinearSystem ℂ (Fin 1) :=
      { E := -bil.loewnerMatrix leftT rightT
        A := -bil.shiftedLoewnerMatrix leftT rightT
        N := -bil.blfT leftT rightT
        B := -bil.blfV leftT
        C := bil.blfW rightT }
    literalEq44.generalizedTransferFun [mu] ≠ bil.generalizedTransferFun [mu] := by
  intro bil lam mu leftT rightT literalEq44
  obtain ⟨h1, h2, _, _, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have h_orig : bil.generalizedTransferFun [mu] = (mu + 1)⁻¹ := by
    dsimp only [bil]
    rw [BilinearSystem.generalizedTransferFun_singleton, BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2]
    simp [canonicalComplexBilinearSystem_B, canonicalComplexBilinearSystem_C,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_blf_interp : (bil.blfReducedSystem leftT rightT).generalizedTransferFun [mu] =
      bil.generalizedTransferFun [mu] := by
    have hmat : ∀ t : ℂ,
        (t • (bil.blfReducedSystem leftT rightT).E -
          (bil.blfReducedSystem leftT rightT).A).det =
          (t + 1) * (mu + 1)⁻¹ * (lam + 1)⁻¹ := by
      intro t
      dsimp only [bil]
      rw [BilinearSystem.blfReducedSystem_E, BilinearSystem.blfReducedSystem_A,
        canonicalComplexBilinearSystem_E_eq_one, Matrix.mul_one, Matrix.det_unique,
        Fin.default_eq_zero]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        BilinearSystem.observabilityMatrix_apply, BilinearSystem.reachabilityMatrix_apply,
        leftT, rightT, momentMatchingLeftTuple_apply, momentMatchingRightTuple_apply, Fin.val_zero,
        zero_add, descendingMultiples_one, BilinearSystem.observabilityVec_singleton,
        BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
        canonicalComplexBilinearSystem_E_eq_one,
        canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2,
        canonicalComplexBilinearSystem_pencil_inv lam h1 h2, smul_eq_mul]
      simp [canonicalComplexBilinearSystem_A, canonicalComplexBilinearSystem_B,
        canonicalComplexBilinearSystem_C, Matrix.vecMul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    have h_l1 := bil.blfReducedSystem_interpolates_gtf leftT rightT
      (isPrefixClosed_momentMatchingLeftTuple mu)
      (isSuffixClosed_momentMatchingRightTuple (κ := 1) lam)
      (fun i s hs ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [leftT, momentMatchingLeftTuple_apply, List.mem_singleton] at hs
        subst hs
        simpa [bil, canonicalComplexBilinearSystem_E_eq_one] using
          canonicalComplexBilinearSystem_pencil_isUnit mu hmu1 hmu2)
      (fun j s hs ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp only [rightT, momentMatchingRightTuple_apply, Fin.val_zero, zero_add,
          descendingMultiples_one, List.mem_singleton] at hs
        subst hs
        simpa [bil, canonicalComplexBilinearSystem_E_eq_one] using
          canonicalComplexBilinearSystem_pencil_isUnit lam h1 h2)
      (fun i s hs ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [leftT, momentMatchingLeftTuple_apply, List.mem_singleton] at hs
        subst hs
        rw [hmat mu]
        exact (mul_ne_zero (mul_ne_zero hmu1 (inv_ne_zero hmu1)) (inv_ne_zero h1)).isUnit)
      (fun j s hs ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp only [rightT, momentMatchingRightTuple_apply, Fin.val_zero, zero_add,
          descendingMultiples_one, List.mem_singleton] at hs
        subst hs
        rw [hmat lam]
        exact (mul_ne_zero (mul_ne_zero h1 (inv_ne_zero hmu1)) (inv_ne_zero h1)).isUnit)
    simpa [leftT, momentMatchingLeftTuple_apply] using h_l1.2.2.2.1 0
  have h_lit_neg : literalEq44.generalizedTransferFun [mu] =
      -(bil.blfReducedSystem leftT rightT).generalizedTransferFun [mu] := by
    simp only [BilinearSystem.generalizedTransferFun_singleton, BilinearSystem.resolvent_def,
      literalEq44, BilinearSystem.blfReducedSystem_E, BilinearSystem.blfReducedSystem_A,
      BilinearSystem.blfReducedSystem_B, BilinearSystem.blfReducedSystem_C,
      BilinearSystem.loewnerMatrix_def, BilinearSystem.shiftedLoewnerMatrix_def, neg_neg,
      Matrix.mulVec_neg, dotProduct_neg]
  rw [h_lit_neg, h_blf_interp, h_orig]
  intro h
  have h2 : (2 : ℂ) * (mu + 1)⁻¹ = 0 := by linear_combination -h
  exact mul_ne_zero two_ne_zero (inv_ne_zero hmu1) h2

/-- Refutation of the literal RHS signs in Equation (45) (`\label{eq:loewner_eq_model_rho1}`,
`main.tex:541`, $-\mathbb{L}\frac{\partial \mathbf{v}}{\partial \zeta_r}(x_r)\dot{x}_r =
\mathbb{L}_s \mathbf{v}(x_r) - (\mathbf{T}\mathbf{v}(x_r) + \mathbf{V}) u$) under all standing
hypotheses: the true truncated model Eq. (36) has RHS
$-\mathbb{L}_s \mathbf{v}(x_r) + (\mathbf{T}\mathbf{v}(x_r) + \mathbf{V}) u$, which disagrees
with the literal printed RHS at $\kappa = 1, x_r = 0, u = 1$. -/
theorem literal_eq45_sign_counterexample :
    let bil := canonicalComplexBilinearSystem
    let lam : ℂ := Complex.I
    let mu : ℂ := -Complex.I
    let leftT := momentMatchingLeftTuple mu
    let rightT := momentMatchingRightTuple lam (κ := 1)
    bil.truncModelRHS lam 1 mu 1 1 0 1 ≠
      (bil.shiftedLoewnerMatrix leftT rightT *ᵥ monomialVec (κ := 1) 0 -
        (bil.blfT leftT rightT *ᵥ monomialVec (κ := 1) 0 + bil.blfV leftT)) 0 := by
  intro bil lam mu leftT rightT h
  obtain ⟨_, _, _, _, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have hmu_unit := canonicalComplexBilinearSystem_pencil_isUnit mu hmu1 hmu2
  have h_coinc := ((bil.kappa_one_models_coincide canonicalComplexBilinearSystem_E_eq_one
    lam mu hmu_unit).1 0 1 1).2.1
  rw [h_coinc] at h
  have hVval : bil.blfV leftT 0 = (mu + 1)⁻¹ := by
    dsimp only [bil, leftT]
    simp only [BilinearSystem.blfV_apply, momentMatchingLeftTuple_apply,
      BilinearSystem.observabilityVec_singleton, BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2]
    simp [canonicalComplexBilinearSystem_B, canonicalComplexBilinearSystem_C,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h0v : monomialVec (κ := 1) (0 : ℂ) = 0 := by
    ext j; simp [monomialVec_apply]
  have h2 : (2 : ℂ) * bil.blfV leftT 0 = 0 := by
    have hfun0 : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
    rw [hfun0] at h
    simp only [BilinearSystem.blfReducedSystem_B, h0v, Matrix.mulVec_zero, Pi.zero_apply,
      zero_add, one_smul, zero_sub, Pi.sub_apply, leftT] at h
    linear_combination h
  rw [hVval] at h2
  exact mul_ne_zero two_ne_zero (inv_ne_zero hmu1) h2

/-- Non-square pencil obstruction for literal Equations (44), (46), and Remark 2
(`main.tex:533-589`) at $\kappa = 2$ on `canonicalComplexBilinearSystem`: for every
$s \in \mathbb{C}$, the $1 \times 2$ BLF pencil $-s\mathbb{L} + \mathbb{L}_s$ constructed from
the moment-matching multi-tuples Eq. (38) has a nonzero kernel vector and admits no left
inverse. -/
theorem literal_eq44_eq46_nonsquare_obstruction (s : ℂ) :
    let bil := canonicalComplexBilinearSystem
    let leftT := momentMatchingLeftTuple (-Complex.I)
    let rightT := momentMatchingRightTuple Complex.I (κ := 2)
    let P := -(s • bil.loewnerMatrix leftT rightT) + bil.shiftedLoewnerMatrix leftT rightT
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ P *ᵥ v = 0) ∧
      (∀ Q : Matrix (Fin 2) (Fin 1) ℂ, Q * P ≠ 1) := by
  have h := canonicalComplexBilinearSystem.momentMatching_blf_pencil_nontrivial_ker
    Complex.I (-Complex.I) s (κ := 2) (by omega)
  exact ⟨h.1, fun Q hQ ↦ h.2 ⟨Q, hQ⟩⟩

/-- Refutation of the literal minus signs in Equation (54) (`\label{eq:loewner_functions_BLF_gen}`,
`main.tex:670, 673`, $\mathcal{L}(\zeta_r) = -\mathbb{L}\mathbf{w}(\zeta_r)$ and
$\mathcal{L}_s(\zeta_r) = -\mathbb{L}_s\mathbf{w}(\zeta_r)$) under all standing hypotheses: for
$\rho = 2, \kappa = 1$ on `canonicalComplexBilinearSystem` with $\Lambda = \mathrm{diag}(i, 2i)$ and
$M = \mathrm{diag}(-i, -2i)$, both $-\mathcal{O}\hat{X}(\zeta_r) \ne -\mathbb{L}\mathbf{w}(\zeta_r)$
and $-\mathcal{O}A\hat{X}(\zeta_r) \ne -\mathbb{L}_s\mathbf{w}(\zeta_r)$ at $\zeta_r = (1, 1)$. -/
theorem literal_eq54_sign_counterexample :
    let bil := canonicalComplexBilinearSystem
    let lam : Fin 2 → ℂ := ![Complex.I, 2 * Complex.I]
    let mu : Fin 2 → ℂ := ![-Complex.I, -2 * Complex.I]
    let leftT := multiMomentMatchingLeftTuple mu
    let rightT := multiMomentMatchingRightTuple (κ := 1) lam
    let ζ : Fin 2 → ℂ := ![1, 1]
    let X_mat := bil.multiControllabilityTruncMatrix lam (fun _ ↦ 1) 1 ζ
    let w := blockMonomialMatrix (κ := 1) ζ
    (-(bil.observabilityMatrix leftT * X_mat) ≠ -(bil.loewnerMatrix leftT rightT * w)) ∧
      (-(bil.observabilityMatrix leftT * bil.A * X_mat) ≠
        -(bil.shiftedLoewnerMatrix leftT rightT * w)) := by
  intro bil lam mu leftT rightT ζ X_mat w
  obtain ⟨h1, h2, _, _, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have hid := bil.multiGenerator_blf_identities canonicalComplexBilinearSystem_E_eq_one
    lam mu 1 ζ
  have hIL00 : (bil.loewnerMatrix leftT rightT * w) 0 0 = -((mu 0 + 1)⁻¹ * (lam 0 + 1)⁻¹) := by
    rw [← hid.2.1]
    dsimp only [bil, X_mat, leftT, ζ]
    simp only [Matrix.neg_apply, Matrix.mul_apply, BilinearSystem.observabilityMatrix_apply,
      BilinearSystem.multiControllabilityTruncMatrix_apply,
      BilinearSystem.controllabilityTrunc_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, BilinearSystem.phiCoeff_zero, Pi.zero_apply, zero_mul, pow_one,
      multiMomentMatchingLeftTuple_apply, BilinearSystem.observabilityVec_singleton,
      BilinearSystem.resolvent_def, canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv (mu 0) hmu1 hmu2,
      canonicalComplexBilinearSystem_phiCoeff_one (lam 0) 1 h1 h2]
    simp [canonicalComplexBilinearSystem_C, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hsIL00 : (bil.shiftedLoewnerMatrix leftT rightT * w) 0 0 =
      (mu 0 + 1)⁻¹ * (lam 0 + 1)⁻¹ := by
    rw [← hid.2.2.2.2]
    dsimp only [bil, X_mat, leftT, ζ]
    simp only [Matrix.neg_apply, Matrix.mul_apply, BilinearSystem.observabilityMatrix_apply,
      BilinearSystem.multiControllabilityTruncMatrix_apply,
      BilinearSystem.controllabilityTrunc_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, BilinearSystem.phiCoeff_zero, Pi.zero_apply, zero_mul, pow_one,
      multiMomentMatchingLeftTuple_apply, BilinearSystem.observabilityVec_singleton,
      BilinearSystem.resolvent_def, canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv (mu 0) hmu1 hmu2,
      canonicalComplexBilinearSystem_phiCoeff_one (lam 0) 1 h1 h2]
    simp [canonicalComplexBilinearSystem_A, canonicalComplexBilinearSystem_C,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    have h00 := congrFun (congrFun (hid.2.1.symm.trans h) 0) 0
    simp only [Matrix.neg_apply] at h00
    have h2z : (2 : ℂ) * (bil.loewnerMatrix leftT rightT * w) 0 0 = 0 := by linear_combination h00
    rw [hIL00] at h2z
    exact mul_ne_zero two_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1))) h2z
  · intro h
    have h00 := congrFun (congrFun (hid.2.2.2.2.symm.trans h) 0) 0
    simp only [Matrix.neg_apply] at h00
    have h2z : (2 : ℂ) * (bil.shiftedLoewnerMatrix leftT rightT * w) 0 0 = 0 := by
      linear_combination h00
    rw [hsIL00] at h2z
    exact mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1)) h2z

end

end Papers.arxiv_2311_06125
