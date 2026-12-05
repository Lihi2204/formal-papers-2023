module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.SelfDualIfQipmConvergence
public import Papers.arxiv_2312_11253.InfeasibleIRComplexity
public import Papers.arxiv_2312_11253.OssConditioningWitnesses

/-!
# Section 5.3: Coupled IR-IF-QIPM Convergence and Complexity (Theorems 6–7 & Table 2)

Formalizes the self-dual de-homogenization residual bridge, genuinely coupled IR-IF-QIPM
convergence (`irIfQipm_converges`, linking Algorithm 4 to infeasible-interior IR / Theorem 10),
repaired Theorem 6 Part 4 and Theorem 7 complexity bounds and literal QRAM / arithmetic / Table 2
refutations (`isSoftOCost_selfDualIfQipm_and_irIfQipm`), and the `Ω(η^4)` refining per-step QRAM
blowup witness (`selfDualIrIfQipm_refining_qram_blowup_fin_two`) from Section 5.3
(`sn-article.tex`, lines 1107–1173) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky
(`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*, under standard Lean axioms.

## Main declarations

- **Self-dual de-homogenization & coupled IR-IF-QIPM convergence (Theorem 7)**:
  `sdDehomogenize_residuals`, `isIrIiRefiningPrecise_of_selfDualFeasible`, `irIfQipm_converges`.
- **Asymptotic cost, AHO QRAM repairs & literal refutations (Theorem 6 Part 4, Theorem 7,
  Table 2)**: `isSoftOCost_selfDualIfQipm_and_irIfQipm`,
  `selfDualIrIfQipm_refining_qram_blowup_fin_two`.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

section CoupledIrIfQipm

/-- **De-homogenization identities for a self-dual feasible point (`sn-article.tex`,
Section 5.3)**: given `IsSelfDualFeasible A bHat CHat y X τ θ u S φ ρ` with `0 < τ`, the
de-homogenized iterate `(τ⁻¹ • X, τ⁻¹ • y, τ⁻¹ • S)` is PSD with exact dual residual
`(θ / τ) • sdCBar A CHat`, exact primal residual `(θ / τ) * sdBBar A bHat i - τ⁻¹ * u i`, and
complementarity `(τ⁻¹ ^ 2) * (X * S).trace`, bounded by the total self-dual complementarity. -/
theorem sdDehomogenize_residuals {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {bHat : m → ℝ} {CHat : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ : ℝ}
    (hfeas : IsSelfDualFeasible A bHat CHat y X τ θ u S φ ρ) (hτ : 0 < τ) :
    (τ⁻¹ • X).PosSemidef ∧ (τ⁻¹ • S).PosSemidef ∧
      infeasibleDualResidual A CHat (τ⁻¹ • y) (τ⁻¹ • S) = (θ / τ) • sdCBar A CHat ∧
      (∀ i : m, sdpPrimalResidual A bHat (τ⁻¹ • X) i = (θ / τ) * sdBBar A bHat i - τ⁻¹ * u i) ∧
      ((τ⁻¹ • X) * (τ⁻¹ • S)).trace = (X * S).trace / τ ^ 2 ∧
      (X * S).trace ≤ (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ := by
  rcases isSelfDualFeasible_iff.mp hfeas with
    ⟨hy, hX, _, hθ, hu, hS, hφ, hρ, hP_eq, hD_eq, _, _⟩
  have hτ_ne : τ ≠ 0 := hτ.ne'
  refine ⟨hX.smul (inv_nonneg.mpr hτ.le), hS.smul (inv_nonneg.mpr hτ.le), ?_, ?_, ?_, ?_⟩
  · ext i j
    have hD_ij := congrFun (congrFun hD_eq i) j
    simp only [infeasibleDualResidual_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hD_ij ⊢
    have hsum : ∑ k : m, τ⁻¹ * y k * A k i j = τ⁻¹ * ∑ k : m, y k * A k i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    field_simp [hτ_ne]
    linarith
  · intro i
    have hPi := hP_eq i
    rw [sdpPrimalResidual_apply, Matrix.mul_smul, trace_smul, smul_eq_mul]
    field_simp [hτ_ne]
    linarith
  · rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hτ_ne]
  · have hyu : 0 ≤ y ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hu i)
    have hτφ : 0 ≤ τ * φ := mul_nonneg hτ.le hφ
    have hθρ : 0 ≤ θ * ρ := mul_nonneg hθ hρ
    linarith

/-- **Refining-problem bridge from self-dual feasibility to infeasible-interior IR (`IR-II`)**:
solving the shifted refining problem `(A, η • b, η • sdoDualSlack A C yk)` via self-dual embedding
with `τ > 0` and bounded de-homogenized residuals produces an `εRef`-precise infeasible-interior
refining step `IsIrIiRefiningPrecise A b C Xk yk Sk η εRef`. -/
theorem isIrIiRefiningPrecise_of_selfDualFeasible {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C Xk Sk : Matrix (Fin n) (Fin n) ℝ}
    {yk : m → ℝ} {η εRef : ℝ}
    {y_sd u_sd : m → ℝ} {X_sd S_sd : Matrix (Fin n) (Fin n) ℝ} {τ_sd θ_sd φ_sd ρ_sd : ℝ}
    (hfeas : IsSelfDualFeasible A (η • b) (η • sdoDualSlack A C yk)
      y_sd X_sd τ_sd θ_sd u_sd S_sd φ_sd ρ_sd)
    (hτ : 0 < τ_sd)
    (hD_bd : (θ_sd / τ_sd) * matrixFrobNorm (sdCBar A (η • sdoDualSlack A C yk)) ≤ εRef)
    (hP_bd : ∀ i : m, |(θ_sd / τ_sd) * sdBBar A (η • b) i - τ_sd⁻¹ * u_sd i| ≤ εRef)
    (hC_bd : ((X_sd * S_sd).trace + y_sd ⬝ᵥ u_sd + τ_sd * φ_sd + θ_sd * ρ_sd) / τ_sd ^ 2 ≤ εRef) :
    IsIrIiRefiningPrecise A b C Xk yk Sk η εRef
      (τ_sd⁻¹ • X_sd - η • Xk) (τ_sd⁻¹ • y_sd) (τ_sd⁻¹ • S_sd - η • Sk) := by
  obtain ⟨hXhat, hShat, hD_res, hP_res, htr_eq, htr_le⟩ := sdDehomogenize_residuals hfeas hτ
  have hθ_nn : 0 ≤ θ_sd := (isSelfDualFeasible_iff.mp hfeas).2.2.2.1
  refine isIrIiRefiningPrecise_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel] using hXhat
  · simpa only [sub_add_cancel] using hShat
  · have hmat : η • infeasibleDualResidual A C yk Sk - ∑ i : m, (τ_sd⁻¹ • y_sd) i • A i -
        (τ_sd⁻¹ • S_sd - η • Sk) =
        infeasibleDualResidual A (η • sdoDualSlack A C yk) (τ_sd⁻¹ • y_sd) (τ_sd⁻¹ • S_sd) := by
      rw [infeasibleDualResidual_eq_sdoDualSlack_sub, infeasibleDualResidual_def, smul_sub]
      abel
    rw [hmat, hD_res, matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hθ_nn hτ.le)]
    exact hD_bd
  · intro i
    have hpi : η * sdpPrimalResidual A b Xk i - (A i * (τ_sd⁻¹ • X_sd - η • Xk)).trace =
        sdpPrimalResidual A (η • b) (τ_sd⁻¹ • X_sd) i := by
      simp only [sdpPrimalResidual_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_sub, trace_sub,
        Matrix.mul_smul, trace_smul]
      ring
    rw [hpi, hP_res i]
    exact hP_bd i
  · rw [sub_add_cancel, sub_add_cancel, htr_eq]
    exact (div_le_div_of_nonneg_right htr_le (sq_nonneg τ_sd)).trans hC_bd

/-- **Genuinely coupled IR-IF-QIPM convergence (Theorem 7, `sn-article.tex`, lines 1128–1136)**:
solving each active refining subproblem `(A, η (k + 1) • b, η (k + 1) • sdoDualSlack A C (y k))`
by Algorithm 4 (`IsSelfDualIfQipmRun`) for `J k ≥ selfDualIfQipmIterBound ...` iterations and
feeding the de-homogenized self-dual output directly into the outer `IR-II` update yields a genuine
`IsRepairedIrIiRun A b C εRef εTilde ρ X S y η` and, by Theorem 10 (`repairedIrIi_converges`),
converges to an `εTilde`-precise solution `IsSdpInfeasibleInteriorPrecise A b C εTilde` within
`irIterBound εRef εTilde ρ` outer iterations. -/
theorem irIfQipm_converges {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {εRef εTilde ρ γ δ β : ℝ}
    {X S : ℕ → Matrix (Fin n) (Fin n) ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    {ε_sd : ℕ → ℝ} {J : ℕ → ℕ}
    {y_sd u_sd : ℕ → ℕ → m → ℝ} {X_sd S_sd : ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ}
    {τ_sd θ_sd φ_sd ρ_sd μ_sd : ℕ → ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hεRef0 : 0 < εRef) (hεRef1 : εRef < 1) (hρ : 1 < ρ)
    (hη0 : η 0 = 1) (hinit : IsSdpInfeasibleInteriorPrecise A b C εRef (X 0) (y 0) (S 0))
    (hcoupled : ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
      0 < ε_sd k ∧
      η (k + 1) = irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
      IsSelfDualIfQipmRun A (η (k + 1) • b) (η (k + 1) • sdoDualSlack A C (y k))
        γ δ β (ε_sd k) (y_sd k) (X_sd k) (τ_sd k) (θ_sd k) (u_sd k) (S_sd k)
        (φ_sd k) (ρ_sd k) (μ_sd k) ∧
      selfDualIfQipmIterBound n (Fintype.card m) δ β (μ_sd k 0) (ε_sd k) ≤ J k ∧
      (θ_sd k (J k) / τ_sd k (J k)) *
        matrixFrobNorm (sdCBar A (η (k + 1) • sdoDualSlack A C (y k))) ≤ εRef ∧
      (∀ i : m, |(θ_sd k (J k) / τ_sd k (J k)) * sdBBar A (η (k + 1) • b) i -
        (τ_sd k (J k))⁻¹ * u_sd k (J k) i| ≤ εRef) ∧
      ε_sd k / (τ_sd k (J k)) ^ 2 ≤ εRef ∧
      X (k + 1) = X k + (η (k + 1))⁻¹ • ((τ_sd k (J k))⁻¹ • X_sd k (J k) - η (k + 1) • X k) ∧
      y (k + 1) = y k + (η (k + 1))⁻¹ • ((τ_sd k (J k))⁻¹ • y_sd k (J k)) ∧
      S (k + 1) = S k + (η (k + 1))⁻¹ • ((τ_sd k (J k))⁻¹ • S_sd k (J k) - η (k + 1) • S k))
    {K : ℕ} (hK : irIterBound εRef εTilde ρ ≤ K) :
    IsRepairedIrIiRun A b C εRef εTilde ρ X S y η ∧
      (∃ k ≤ K, IsSdpInfeasibleInteriorPrecise A b C εTilde (X k) (y k) (S k)) ∧
      ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
        (X_sd k (J k) * S_sd k (J k)).trace + y_sd k (J k) ⬝ᵥ u_sd k (J k) +
          τ_sd k (J k) * φ_sd k (J k) + θ_sd k (J k) * ρ_sd k (J k) ≤ ε_sd k := by
  have hinner : ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
      (X_sd k (J k) * S_sd k (J k)).trace + y_sd k (J k) ⬝ᵥ u_sd k (J k) +
        τ_sd k (J k) * φ_sd k (J k) + θ_sd k (J k) * ρ_sd k (J k) ≤ ε_sd k := fun k hact ↦ by
    obtain ⟨hεk, _, hSDk, hJk, -⟩ := hcoupled k hact
    exact selfDualIfQipm_converges hεk hSDk hJk
  have hrun : IsRepairedIrIiRun A b C εRef εTilde ρ X S y η := by
    refine isRepairedIrIiRun_iff.mpr ⟨hη0, hinit, fun k hact ↦ ?_⟩
    obtain ⟨hεk, hη_eq, hSDk, hJk, hD_bd, hP_bd, hC_bd, hX_eq, hy_eq, hS_eq⟩ := hcoupled k hact
    have hNF := (selfDualIfQipm_invariants hSDk).1 (J k)
    have hInt := (isSelfDualFrobeniusNeighborhood_iff.mp hNF.1).1
    have hτ_pos : 0 < τ_sd k (J k) := (isSelfDualInterior_iff.mp hInt).2.2.1
    have hconv := selfDualIfQipm_converges hεk hSDk hJk
    have hcomp_bd : ((X_sd k (J k) * S_sd k (J k)).trace + y_sd k (J k) ⬝ᵥ u_sd k (J k) +
        τ_sd k (J k) * φ_sd k (J k) + θ_sd k (J k) * ρ_sd k (J k)) / (τ_sd k (J k)) ^ 2 ≤ εRef :=
      (div_le_div_of_nonneg_right hconv (sq_nonneg _)).trans hC_bd
    exact ⟨(τ_sd k (J k))⁻¹ • X_sd k (J k) - η (k + 1) • X k,
      (τ_sd k (J k))⁻¹ • y_sd k (J k),
      (τ_sd k (J k))⁻¹ • S_sd k (J k) - η (k + 1) • S k,
      hη_eq,
      isIrIiRefiningPrecise_of_selfDualFeasible hInt.isSelfDualFeasible hτ_pos hD_bd hP_bd hcomp_bd,
      hX_eq, hy_eq, hS_eq⟩
  exact ⟨hrun, repairedIrIi_converges hεTilde hεRef0 hεRef1 hρ hrun hK, hinner⟩

private lemma isSoftOCost_mul {α : Type*} {D : Set α} {f₁ f₂ g₁ g₂ L : α → ℝ}
    (h₁ : IsSoftOCost D f₁ g₁ L) (h₂ : IsSoftOCost D f₂ g₂ L) :
    IsSoftOCost D (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) L := by
  obtain ⟨c₁, k₁, hc₁, hb₁⟩ := isSoftOCost_iff.mp h₁
  obtain ⟨c₂, k₂, hc₂, hb₂⟩ := isSoftOCost_iff.mp h₂
  refine isSoftOCost_iff.mpr ⟨c₁ * c₂, k₁ + k₂, mul_pos hc₁ hc₂, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ max 1 (Real.log (max 2 (L x))) := zero_le_one.trans (le_max_left _ _)
  rw [abs_mul, abs_mul]
  calc |f₁ x| * |f₂ x|
    _ ≤ (c₁ * |g₁ x| * max 1 (Real.log (max 2 (L x))) ^ k₁) *
          (c₂ * |g₂ x| * max 1 (Real.log (max 2 (L x))) ^ k₂) :=
        mul_le_mul (hb₁ x hx) (hb₂ x hx) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hc₁.le (abs_nonneg _)) (pow_nonneg hnn k₁))
    _ = (c₁ * c₂) * (|g₁ x| * |g₂ x|) * max 1 (Real.log (max 2 (L x))) ^ (k₁ + k₂) := by
        rw [pow_add]; ring

private lemma isSoftOCost_congr_g {α : Type*} {D : Set α} {f g₁ g₂ L : α → ℝ}
    (h : IsSoftOCost D f g₁ L) (heq : ∀ x ∈ D, g₁ x = g₂ x) : IsSoftOCost D f g₂ L := by
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp h
  exact isSoftOCost_iff.mpr ⟨c, k, hc, fun x hx ↦ by rw [← heq x hx]; exact hb x hx⟩

private lemma isSoftOCost_selfDualIterBound {c_m δ β μ₀ : ℝ}
    (hc_m : 0 ≤ c_m) (hβδ : β < δ) (hμ₀ : 0 < μ₀) :
    IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ))
      (fun p ↦ Real.sqrt p.1)
      (fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))) := by
  have hdiff : 0 < δ - β := sub_pos.mpr hβδ
  set C_m : ℝ := c_m + 3
  have hCm_pos : 0 < C_m := by dsimp [C_m]; linarith
  set A : ℝ := 2 + Real.log (max 1 (C_m * μ₀))
  have hA_pos : 0 < A := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (C_m * μ₀))]
  refine isSoftOCost_iff.mpr ⟨Real.sqrt C_m * A / (δ - β) + 1, 1, by positivity, fun p hp ↦ ?_⟩
  rcases hp with ⟨hn1, hm_le, _, _, hε0, _⟩
  have hn1' : (1 : ℝ) ≤ p.1 := Nat.one_le_cast.mpr hn1
  have hrt_ge1 : 1 ≤ Real.sqrt p.1 := Real.one_le_sqrt.mpr hn1'
  set M : ℝ := max 2 (max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2))))
  have hM_n : (p.1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_invε : 1 / p.2.2.2.2 ≤ M :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hN_le : (Nsd p.1 p.2.1 : ℝ) ≤ C_m * p.1 := by
    rw [Nsd_def]; push_cast; dsimp [C_m]; nlinarith
  have hN_pos : (0 : ℝ) < Nsd p.1 p.2.1 :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd p.1 p.2.1))
  have hrt_N_le : Real.sqrt (Nsd p.1 p.2.1) ≤ Real.sqrt C_m * Real.sqrt p.1 := by
    rw [← Real.sqrt_mul hCm_pos.le]; exact Real.sqrt_le_sqrt hN_le
  have harg_le : (Nsd p.1 p.2.1 : ℝ) * μ₀ / p.2.2.2.2 ≤ M ^ 2 * max 1 (C_m * μ₀) := by
    rw [div_eq_mul_one_div, mul_right_comm]
    have h1 := mul_le_mul (hN_le.trans (mul_le_mul_of_nonneg_left hM_n hCm_pos.le)) hM_invε
      (by positivity) (mul_nonneg hCm_pos.le hM_pos.le)
    calc (Nsd p.1 p.2.1 : ℝ) * (1 / p.2.2.2.2) * μ₀
      _ ≤ C_m * M * M * μ₀ := mul_le_mul_of_nonneg_right h1 hμ₀.le
      _ = M ^ 2 * (C_m * μ₀) := by ring
      _ ≤ M ^ 2 * max 1 (C_m * μ₀) := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  have hlog_le : Real.log ((Nsd p.1 p.2.1 : ℝ) * μ₀ / p.2.2.2.2) ≤ A * max 1 (Real.log M) := by
    have h1 := Real.log_le_log (by positivity : 0 < (Nsd p.1 p.2.1 : ℝ) * μ₀ / p.2.2.2.2) harg_le
    rw [Real.log_mul (pow_pos hM_pos 2).ne'
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne', Real.log_pow] at h1
    have hln_nn : 0 ≤ Real.log (max 1 (C_m * μ₀)) := Real.log_nonneg (le_max_left _ _)
    dsimp [A]
    nlinarith [le_max_right (1 : ℝ) (Real.log M),
      mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (Real.log M)) hln_nn]
  set x := (Real.sqrt (Nsd p.1 p.2.1) / (δ - β)) *
    Real.log ((Nsd p.1 p.2.1 : ℝ) * μ₀ / p.2.2.2.2)
  have hceil_le : (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) ≤ max 0 x + 1 := by
    rw [selfDualIfQipmIterBound_def]
    by_cases hx : x ≤ 0
    · rw [Nat.ceil_eq_zero.mpr hx]; simp only [CharP.cast_eq_zero]; positivity
    · push Not at hx; linarith [Nat.ceil_lt_add_one hx.le, max_eq_right hx.le]
  have hterm_le :
      max 0 x ≤ (Real.sqrt C_m * A / (δ - β)) * Real.sqrt p.1 * max 1 (Real.log M) := by
    refine max_le (by positivity) ?_
    by_cases hln : 0 ≤ Real.log ((Nsd p.1 p.2.1 : ℝ) * μ₀ / p.2.2.2.2)
    · exact (mul_le_mul (div_le_div_of_nonneg_right hrt_N_le hdiff.le) hlog_le hln
        (by positivity)).trans_eq (by ring)
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.sqrt_nonneg _) hdiff.le)
        (not_le.mp hln).le).trans (by positivity)
  have h1_le_prod : 1 ≤ Real.sqrt p.1 * max 1 (Real.log M) :=
    one_le_mul_of_one_le_of_one_le hrt_ge1 (le_max_left 1 _)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), pow_one]
  linarith

private lemma isSoftOCost_comp_p_ref {c_m : ℝ} {f g g_out : ℕ × ℕ × ℝ × ℝ × ℝ → ℝ} {C_g : ℝ}
    (hCg : 0 < C_g)
    (hf : IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      f g (fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))))
    (hg : ∀ p, 1 ≤ p.1 → (p.2.1 : ℝ) ≤ c_m * p.1 → 1 ≤ p.2.2.1 → 1 ≤ p.2.2.2.1 →
      0 < p.2.2.2.2 → p.2.2.2.2 ≤ 1 →
      |g (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 1 / 100)| ≤ C_g * |g_out p|) :
    IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      (fun p ↦ f (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 1 / 100)) g_out
      (fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))) := by
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hf
  refine isSoftOCost_iff.mpr ⟨c * C_g * (7 : ℝ) ^ k, k, by positivity, fun p hp ↦ ?_⟩
  rcases hp with ⟨hn1, hm, hω, hκ, hε0, hε1⟩
  have hb_ref := hb (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 1 / 100)
    ⟨hn1, hm, hω, hκ, by norm_num, by norm_num⟩
  set M : ℝ := max 2 (max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2))))
  set M' : ℝ := max 2 (max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / (1 / 100 : ℝ)))))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_le7 : M ≤ M ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith) (by norm_num : 1 ≤ 7)
  have h100_le7 : (100 : ℝ) ≤ M ^ 7 :=
    (by norm_num : (100 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ zero_le_two hM2 7)
  have hM'_le : M' ≤ M ^ 7 := by
    dsimp [M']; refine max_le (by linarith) (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le7
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM_le7
    · exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hM_le7
    · norm_num; exact h100_le7
  have hfac_le : max 1 (Real.log M') ≤ 7 * max 1 (Real.log M) := by
    refine max_le (by linarith [le_max_left (1 : ℝ) (Real.log M)]) ?_
    have hlog := Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 _)) hM'_le
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    exact hlog.trans (by linarith [le_max_right (1 : ℝ) (Real.log M)])
  have hpow_le : max 1 (Real.log M') ^ k ≤ (7 : ℝ) ^ k * max 1 (Real.log M) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hfac_le k
  calc |f (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 1 / 100)|
    _ ≤ c * |g (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 1 / 100)| * max 1 (Real.log M') ^ k := hb_ref
    _ ≤ c * (C_g * |g_out p|) * ((7 : ℝ) ^ k * max 1 (Real.log M) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hg p hn1 hm hω hκ hε0 hε1) hc.le) hpow_le
          (pow_nonneg (zero_le_one.trans (le_max_left _ _)) k) (by positivity)
    _ = (c * C_g * (7 : ℝ) ^ k) * |g_out p| * max 1 (Real.log M) ^ k := by ring

private lemma isSoftOCost_ir_const {c_m : ℝ} :
    IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      (fun p ↦ (feasibleIrIterBound (1 / 100) p.2.2.2.2 : ℝ))
      (fun _ ↦ 1)
      (fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog100_pos : 0 < Real.log 100 := Real.log_pos (by norm_num)
  refine isSoftOCost_iff.mpr ⟨1 / (Real.log 100 * Real.log 2) + 1, 1, by positivity, fun p hp ↦ ?_⟩
  rcases hp with ⟨_, _, _, _, hε0, hε1⟩
  set M : ℝ := max 2 (max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2))))
  have hM_invε : 1 / p.2.2.2.2 ≤ M :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  have hlog_invε : Real.log (1 / p.2.2.2.2) ≤ max 1 (Real.log M) :=
    (Real.log_le_log (one_div_pos.mpr hε0) hM_invε).trans (le_max_right _ _)
  have hlog_invε_nn : 0 ≤ Real.log (1 / p.2.2.2.2) := Real.log_nonneg (one_le_one_div hε0 hε1)
  have h100_eq : (1 / (1 / 100 : ℝ)) = 100 := by norm_num
  set R : ℝ := 1 + Real.log (1 / p.2.2.2.2) / Real.log 100
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (div_nonneg hlog_invε_nn hlog100_pos.le)
  have hlogR_le : Real.log R ≤ max 1 (Real.log M) / Real.log 100 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by
      dsimp [R]; rw [add_sub_cancel_left]
      exact div_le_div_of_nonneg_right hlog_invε hlog100_pos.le)
  have hq_nn : 0 ≤ Real.log R / Real.log 2 := div_nonneg (Real.log_nonneg hR1) hlog2_pos.le
  rw [feasibleIrIterBound_def, h100_eq, abs_of_nonneg (Nat.cast_nonneg _), abs_one, mul_one,
    pow_one]
  have hceil : (Nat.ceil (Real.log R / Real.log 2) : ℝ) ≤ Real.log R / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one hq_nn).le
  have hq_le :
      Real.log R / Real.log 2 ≤ (1 / (Real.log 100 * Real.log 2)) * max 1 (Real.log M) :=
    (div_le_div_of_nonneg_right hlogR_le hlog2_pos.le).trans_eq (by ring)
  linarith [le_max_left (1 : ℝ) (Real.log M)]

private lemma isSoftOCost_step_sub_aho {c_m cκ : ℝ} (hcκ : 1 ≤ cκ)
    {step g_step : ℕ × ℝ × ℝ → ℝ} {C_g : ℝ} (hCg : 0 < C_g)
    (hstep : IsSoftOCost
      {q : ℕ × ℝ × ℝ | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ 1}
      step g_step (fun q ↦ max (q.1 : ℝ) (max q.2.1 (1 / q.2.2))))
    {g_sd : ℕ × ℕ × ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ p : ℕ × ℕ × ℝ × ℝ × ℝ,
      1 ≤ p.1 → (p.2.1 : ℝ) ≤ c_m * p.1 → 1 ≤ p.2.2.1 → 1 ≤ p.2.2.2.1 →
      0 < p.2.2.2.2 → p.2.2.2.2 ≤ 1 →
      |g_step (p.1, cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2, p.2.2.2.2)| ≤
        C_g * |g_sd p|) :
    IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      (fun p ↦ step (p.1, cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2, p.2.2.2.2))
      g_sd
      (fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))) := by
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hstep
  set B : ℝ := 5 + Real.log (max 2 cκ)
  have hB_ge5 : 5 ≤ B := by linarith [Real.log_nonneg (one_le_two.trans (le_max_left 2 cκ))]
  refine isSoftOCost_iff.mpr ⟨c * C_g * B ^ k, k, by positivity, fun p hp ↦ ?_⟩
  rcases hp with ⟨hn1, hm, hω1, hκT1, hε0, hε1⟩
  have hκ_ge1 : 1 ≤ cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2 := by
    have h1 : 1 ≤ cκ * p.1 := one_le_mul_of_one_le_of_one_le hcκ (Nat.one_le_cast.mpr hn1)
    have h2 : 1 ≤ p.2.2.2.1 * (1 / p.2.2.2.2) :=
      one_le_mul_of_one_le_of_one_le hκT1 (one_le_one_div hε0 hε1)
    calc (1 : ℝ) ≤ (cκ * p.1 * p.2.2.1 ^ 2) * (p.2.2.2.1 * (1 / p.2.2.2.2)) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hω1)) h2
      _ = cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2 := by ring
  set M : ℝ := max 2 (max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2))))
  set M_step : ℝ := max 2 (max (p.1 : ℝ)
    (max (cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2) (1 / p.2.2.2.2)))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_n : (p.1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ω : p.2.2.1 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM_κT : p.2.2.2.1 ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM_invε : 1 / p.2.2.2.2 ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hM_le5 : M ≤ M ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith) (by norm_num : 1 ≤ 5)
  have hM_le_prod : M ≤ max 2 cκ * M ^ 5 :=
    hM_le5.trans (le_mul_of_one_le_left (by positivity) (one_le_two.trans (le_max_left 2 cκ)))
  have hκ_le : cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2 ≤ max 2 cκ * M ^ 5 := by
    rw [div_eq_mul_one_div]
    have h1 : (p.1 : ℝ) * p.2.2.1 ^ 2 * p.2.2.2.1 * (1 / p.2.2.2.2) ≤ M * M ^ 2 * M * M := by
      have hω2 : p.2.2.1 ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) hM_ω 2
      have ha : (p.1 : ℝ) * p.2.2.1 ^ 2 ≤ M * M ^ 2 :=
        mul_le_mul hM_n hω2 (sq_nonneg _) (by positivity)
      have hb' : (p.1 : ℝ) * p.2.2.1 ^ 2 * p.2.2.2.1 ≤ M * M ^ 2 * M :=
        mul_le_mul ha hM_κT (by linarith) (by positivity)
      exact mul_le_mul hb' hM_invε (by positivity) (by positivity)
    calc cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 * (1 / p.2.2.2.2)
      _ = cκ * ((p.1 : ℝ) * p.2.2.1 ^ 2 * p.2.2.2.1 * (1 / p.2.2.2.2)) := by ring
      _ ≤ max 2 cκ * (M * M ^ 2 * M * M) :=
          mul_le_mul (le_max_right 2 cκ) h1 (by positivity) (by positivity)
      _ = max 2 cκ * M ^ 5 := by ring
  have hMstep_le : M_step ≤ max 2 cκ * M ^ 5 :=
    max_le (hM2.trans hM_le_prod) (max_le (hM_n.trans hM_le_prod)
      (max_le hκ_le (hM_invε.trans hM_le_prod)))
  have hfac_le : max 1 (Real.log M_step) ≤ B * max 1 (Real.log M) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (by linarith) (le_max_left 1 _)) ?_
    have hlog := Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 _)) hMstep_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog
    have hln_c : 0 ≤ Real.log (max 2 cκ) := Real.log_nonneg (one_le_two.trans (le_max_left 2 cκ))
    have h1M := le_max_left (1 : ℝ) (Real.log M)
    have hlogM := le_max_right (1 : ℝ) (Real.log M)
    dsimp [B]; nlinarith
  have hpow_le : max 1 (Real.log M_step) ^ k ≤ B ^ k * max 1 (Real.log M) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hfac_le k
  have hstep_p := hb (p.1, cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2, p.2.2.2.2)
    ⟨hn1, hκ_ge1, hε0, hε1⟩
  calc |step (p.1, cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2, p.2.2.2.2)|
    _ ≤ c * |g_step (p.1, cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2, p.2.2.2.2)| *
          max 1 (Real.log M_step) ^ k := hstep_p
    _ ≤ c * (C_g * |g_sd p|) * (B ^ k * max 1 (Real.log M) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hg p hn1 hm hω1 hκT1 hε0 hε1) hc.le) hpow_le
          (pow_nonneg (zero_le_one.trans (le_max_left _ _)) k) (by positivity)
    _ = (c * C_g * B ^ k) * |g_sd p| * max 1 (Real.log M) ^ k := by ring

private lemma exists_nat_gt_mul_log_pow_sd (k : ℕ) (A M₀ : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ M₀ < (n : ℝ) ∧ A * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k < (n : ℝ) := by
  let F : ℝ := (Nat.factorial (k + 1) : ℝ) * Real.exp 1
  let t : ℝ := max 1 (max (Real.log (max 1 (M₀ + 1))) (max A 0 * F))
  have ht1 : 1 ≤ t := le_max_left _ _
  let n : ℕ := Nat.ceil (Real.exp t)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hn_ge_exp : Real.exp t ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : 2 ≤ n := by
    exact_mod_cast (lt_of_lt_of_le (he_gt2.trans_le (Real.exp_le_exp.mpr ht1)) hn_ge_exp).le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hM₀_lt : M₀ < (n : ℝ) := by
    have hexp_M : max 1 (M₀ + 1) ≤ Real.exp t := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (M₀ + 1)))]
      exact Real.exp_le_exp.mpr ((le_max_left _ (max A 0 * F)).trans (le_max_right 1 _))
    linarith [le_max_right 1 (M₀ + 1)]
  have hn_le_2exp : (n : ℝ) ≤ 2 * Real.exp t := by
    have hceil := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith [Real.one_le_exp (zero_le_one.trans ht1)]
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))])
  have hlog_le : max 1 (Real.log (max 2 (n : ℝ))) ≤ 1 + t := by
    rw [max_eq_right (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)]
    have h1 := Real.log_le_log hn_pos hn_le_2exp
    rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp] at h1
    exact max_le (by linarith) (by linarith)
  have hpow_fac : (1 + t) ^ (k + 1) ≤ F * (n : ℝ) := by
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))).mp
      (Real.pow_div_factorial_le_exp (1 + t) (by positivity) (k + 1))
    rw [Real.exp_add] at h1
    calc (1 + t) ^ (k + 1) ≤ F * Real.exp t := by dsimp [F]; linarith
      _ ≤ F * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_exp (by positivity)
  refine ⟨n, hn2, hM₀_lt, ?_⟩
  have hpos_1t : 0 < 1 + t := by positivity
  have hlog_nn : 0 ≤ max 1 (Real.log (max 2 (n : ℝ))) := le_trans zero_le_one (le_max_left _ _)
  have hA_le : A * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k * (1 + t) < (n : ℝ) * (1 + t) := by
    calc A * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k * (1 + t)
      _ ≤ max A 0 * (1 + t) ^ k * (1 + t) := mul_le_mul_of_nonneg_right (mul_le_mul
          (le_max_left A 0) (pow_le_pow_left₀ hlog_nn hlog_le k) (pow_nonneg hlog_nn k)
          (le_max_right A 0)) hpos_1t.le
      _ = max A 0 * (1 + t) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ max A 0 * (F * (n : ℝ)) := mul_le_mul_of_nonneg_left hpow_fac (le_max_right A 0)
      _ ≤ t * (n : ℝ) := by
          have : max A 0 * F ≤ t := (le_max_right _ _).trans (le_max_right _ _); nlinarith
      _ < (1 + t) * (n : ℝ) := mul_lt_mul_of_pos_right (by linarith) hn_pos
      _ = (n : ℝ) * (1 + t) := by ring
  exact lt_of_mul_lt_mul_right hA_le hpos_1t.le

private lemma not_isBigOCost_selfDualIfQipmIterBound_sq {δ β μ₀ : ℝ}
    (hβδ : β < δ) (hμ₀ : 0 < μ₀) :
    ¬ IsBigOCost (Set.Ici 1)
      (fun n ↦ (selfDualIfQipmIterBound n (n ^ 2) δ β μ₀ 1 : ℝ)) (fun n ↦ Real.sqrt n) := by
  intro hbad
  obtain ⟨c, hc, hb⟩ := isBigOCost_iff.mp hbad
  have hdiff : 0 < δ - β := sub_pos.mpr hβδ
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((c * (δ - β)) ^ 2) (Real.exp 1 / μ₀))
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right 1 N)
  have hbound := hb n (Set.mem_Ici.mpr hn1)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
  have hN_ge_n : (n : ℝ) ≤ Nsd n (n ^ 2) := by rw [Nsd_def]; push_cast; nlinarith
  have hN_ge_sq : (n : ℝ) ^ 2 ≤ Nsd n (n ^ 2) := by rw [Nsd_def]; push_cast; linarith
  have hrt_N : (n : ℝ) ≤ Real.sqrt (Nsd n (n ^ 2)) := by
    simpa only [Real.sqrt_sq hn_pos.le] using Real.sqrt_le_sqrt hN_ge_sq
  have hrt_gt : c * (δ - β) < Real.sqrt n :=
    Real.lt_sqrt_of_sq_lt ((lt_of_le_of_lt (le_max_left _ _) hN).trans_le hN_le)
  have hlog_gt : 1 < Real.log ((Nsd n (n ^ 2) : ℝ) * μ₀ / 1) := by
    rw [div_one, Real.lt_log_iff_exp_lt (mul_pos (by linarith) hμ₀)]
    exact ((div_lt_iff₀ hμ₀).mp ((lt_of_le_of_lt (le_max_right _ _) hN).trans_le hN_le)).trans_le
      (mul_le_mul_of_nonneg_right hN_ge_n hμ₀.le)
  have hlt1 : c * Real.sqrt n < (n : ℝ) / (δ - β) := by
    rw [lt_div_iff₀ hdiff]
    calc c * Real.sqrt n * (δ - β) = (c * (δ - β)) * Real.sqrt n := by ring
      _ < Real.sqrt n * Real.sqrt n := mul_lt_mul_of_pos_right hrt_gt (Real.sqrt_pos.mpr hn_pos)
      _ = n := Real.mul_self_sqrt hn_pos.le
  have hlt2 : (n : ℝ) / (δ - β) < (Real.sqrt (Nsd n (n ^ 2)) / (δ - β)) *
      Real.log ((Nsd n (n ^ 2) : ℝ) * μ₀ / 1) :=
    (div_le_div_of_nonneg_right hrt_N hdiff.le).trans_lt
      (lt_mul_of_one_lt_right (div_pos (by linarith) hdiff) hlog_gt)
  have hceil : (Real.sqrt (Nsd n (n ^ 2)) / (δ - β)) *
      Real.log ((Nsd n (n ^ 2) : ℝ) * μ₀ / 1) ≤
      (selfDualIfQipmIterBound n (n ^ 2) δ β μ₀ 1 : ℝ) := by
    rw [selfDualIfQipmIterBound_def]; exact Nat.le_ceil _
  linarith

private lemma not_isSoftOCost_sd_arith_lit {c_m δ β μ₀ : ℝ} (eps_test eps_inner : ℝ)
    (hc_m : 0 ≤ c_m) (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    (heps_t0 : 0 < eps_test) (heps_t1 : eps_test ≤ 1) (heps_i : 0 < eps_inner)
    {cost : ℕ × ℕ × ℝ × ℝ × ℝ → ℝ}
    (hcost_ge : ∀ n : ℕ, 1 ≤ n →
      (selfDualIfQipmIterBound n 0 δ β μ₀ eps_inner : ℝ) * (n : ℝ) ^ (4 : ℝ) ≤
        cost (n, 0, 1, 1, eps_test)) :
    ¬ IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      cost (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) (fun p ↦ max p.2.2.2.1 (1 / p.2.2.2.2)) := by
  intro hbad
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
  have hdiff : 0 < δ - β := sub_pos.mpr hβδ
  set F : ℝ := max 1 (Real.log (max 2 (max (1 : ℝ) (1 / eps_test)))) ^ k
  have hF_pos : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) k
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (c * F * (δ - β) + 1) * eps_inner / μ₀)
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hbound := hb (n, 0, 1, 1, eps_test)
    ⟨hn1, by simp [mul_nonneg hc_m hn_pos.le], le_rfl, le_rfl, heps_t0, heps_t1⟩
  have hN_ge : (n : ℝ) ≤ Nsd n 0 := by rw [Nsd_def]; push_cast; linarith
  have hN_pos : (0 : ℝ) < Nsd n 0 := by linarith
  have hlog_gt : c * F * (δ - β) + 1 < Real.log ((Nsd n 0 : ℝ) * μ₀ / eps_inner) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (mul_pos hN_pos hμ₀) heps_i)]
    have h1 : Real.exp (c * F * (δ - β) + 1) * eps_inner / μ₀ < n :=
      hN.trans_le (Nat.cast_le.mpr (le_max_right 1 N))
    have h2 : Real.exp (c * F * (δ - β) + 1) < (n : ℝ) * μ₀ / eps_inner := by
      rw [lt_div_iff₀ heps_i]; exact (div_lt_iff₀ hμ₀).mp h1
    exact h2.trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge hμ₀.le) heps_i.le)
  have hiter_gt : c * F * Real.sqrt n < (selfDualIfQipmIterBound n 0 δ β μ₀ eps_inner : ℝ) := by
    rw [selfDualIfQipmIterBound_def]
    calc c * F * Real.sqrt n
      _ = (Real.sqrt n / (δ - β)) * (c * F * (δ - β)) := by
          field_simp [hdiff.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      _ < (Real.sqrt n / (δ - β)) * Real.log ((Nsd n 0 : ℝ) * μ₀ / eps_inner) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos (Real.sqrt_pos.mpr hn_pos) hdiff)
      _ ≤ (Real.sqrt (Nsd n 0) / (δ - β)) * Real.log ((Nsd n 0 : ℝ) * μ₀ / eps_inner) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hN_ge) hdiff.le)
            (by linarith [mul_pos (mul_pos hc hF_pos) hdiff])
      _ ≤ _ := Nat.le_ceil _
  have hrpow : Real.sqrt n * (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hgt : c * (n : ℝ) ^ (9 / 2 : ℝ) * F < cost (n, 0, 1, 1, eps_test) := by
    calc c * (n : ℝ) ^ (9 / 2 : ℝ) * F = (c * F * Real.sqrt n) * (n : ℝ) ^ (4 : ℝ) := by
          rw [← hrpow]; ring
      _ < (selfDualIfQipmIterBound n 0 δ β μ₀ eps_inner : ℝ) * (n : ℝ) ^ (4 : ℝ) :=
          mul_lt_mul_of_pos_right hiter_gt (Real.rpow_pos_of_pos hn_pos 4)
      _ ≤ cost (n, 0, 1, 1, eps_test) := hcost_ge n hn1
  have hle_abs : cost (n, 0, 1, 1, eps_test) ≤ |cost (n, 0, 1, 1, eps_test)| := le_abs_self _
  dsimp only at hbound
  rw [abs_of_nonneg (Real.rpow_nonneg hn_pos.le (9 / 2 : ℝ))] at hbound
  change |cost (n, 0, 1, 1, eps_test)| ≤ c * (n : ℝ) ^ (9 / 2 : ℝ) * F at hbound
  linarith

private lemma sqrt_mul_rpow_eq {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ} (hsum : 1 / 2 + a = b) :
    Real.sqrt n * ((n : ℝ) ^ a * c) = (n : ℝ) ^ b * c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hn_pos, hsum]

private lemma not_isSoftOCost_sd_qram_lit {c_m cκ δ β μ₀ : ℝ}
    (eps_test eps_inner : ℝ) (hc_m : 0 ≤ c_m) (hcκ : 1 ≤ cκ) (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    (heps_t0 : 0 < eps_test) (heps_t1 : eps_test ≤ 1) (heps_i : 0 < eps_inner)
    {cost g_lit : ℕ × ℕ × ℝ × ℝ × ℝ → ℝ}
    (hg_eval : ∀ n : ℕ, 1 ≤ n → g_lit (n, 0, 1, 1, eps_test) = (n : ℝ) ^ (7 / 2 : ℝ))
    (hcost_ge : ∀ n : ℕ, 1 ≤ n →
      (selfDualIfQipmIterBound n 0 δ β μ₀ eps_inner : ℝ) *
        (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ)) ≤ cost (n, 0, 1, 1, eps_test)) :
    ¬ IsSoftOCost
      {p : ℕ × ℕ × ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧
        1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
      cost g_lit
      (fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))) := by
  intro hbad
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
  have hdiff : 0 < δ - β := sub_pos.mpr hβδ
  have hcκ2_pos : 0 < cκ ^ 2 := by positivity
  obtain ⟨n, hn2, hnM, hlog_lt⟩ := exists_nat_gt_mul_log_pow_sd k (c / cκ ^ 2)
    (max (1 / eps_test) (Real.exp (δ - β) * eps_inner / μ₀))
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hN_ge : (n : ℝ) ≤ Nsd n 0 := by rw [Nsd_def]; push_cast; linarith
  have hN_pos : (0 : ℝ) < Nsd n 0 := by linarith
  have hinv_lt : 1 / eps_test < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hnM
  have hexp_lt : Real.exp (δ - β) * eps_inner / μ₀ < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hnM
  have hlog_ge : δ - β ≤ Real.log ((Nsd n 0 : ℝ) * μ₀ / eps_inner) := by
    rw [Real.le_log_iff_exp_le (div_pos (mul_pos hN_pos hμ₀) heps_i)]
    have h1 : Real.exp (δ - β) < (n : ℝ) * μ₀ / eps_inner := by
      rw [lt_div_iff₀ heps_i]; exact (div_lt_iff₀ hμ₀).mp hexp_lt
    exact h1.le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge hμ₀.le) heps_i.le)
  have hiter_ge : Real.sqrt n ≤ (selfDualIfQipmIterBound n 0 δ β μ₀ eps_inner : ℝ) := by
    rw [selfDualIfQipmIterBound_def]
    calc Real.sqrt n = (Real.sqrt n / (δ - β)) * (δ - β) := by field_simp [hdiff.ne']
      _ ≤ (Real.sqrt (Nsd n 0) / (δ - β)) * Real.log ((Nsd n 0 : ℝ) * μ₀ / eps_inner) :=
          mul_le_mul (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hN_ge) hdiff.le)
            hlog_ge hdiff.le (by positivity)
      _ ≤ _ := Nat.le_ceil _
  have hL_eq : max (n : ℝ) (max (1 : ℝ) (max 1 (1 / eps_test))) = (n : ℝ) := by
    have h1_le : (1 : ℝ) ≤ 1 / eps_test := one_le_one_div heps_t0 heps_t1
    rw [max_eq_right h1_le, max_eq_right h1_le, max_eq_left hinv_lt.le]
  have hbound := hb (n, 0, 1, 1, eps_test)
    ⟨hn1, by simp [mul_nonneg hc_m hn_pos.le], le_rfl, le_rfl, heps_t0, heps_t1⟩
  dsimp only at hbound
  rw [hL_eq, hg_eval n hn1, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbound
  have hrpow11 : Real.sqrt n * (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ)) =
      cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ) * ((n : ℝ) * (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ (11 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (n : ℝ) ^ (7 / 2 : ℝ) * ((n : ℝ) * (n : ℝ)) = (n : ℝ) ^ (11 / 2 : ℝ) := by
      rw [← sq, show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add hn_pos]
      norm_num
    calc (n : ℝ) ^ (1 / 2 : ℝ) * (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ))
      _ = cκ ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 : ℝ)) := by ring
      _ = cκ ^ 2 * (n : ℝ) ^ (11 / 2 : ℝ) := by rw [h1]
      _ = cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ) * ((n : ℝ) * (n : ℝ)) := by rw [← h2]; ring
  have hge_low : cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ≤ cost (n, 0, 1, 1, eps_test) := by
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; nlinarith
    calc cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ)
      _ ≤ cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ) * ((n : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le_sq (by positivity)
      _ = Real.sqrt n * (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ)) := hrpow11.symm
      _ ≤ (selfDualIfQipmIterBound n 0 δ β μ₀ eps_inner : ℝ) *
            (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hiter_ge (by positivity)
      _ ≤ cost (n, 0, 1, 1, eps_test) := hcost_ge n hn1
  have hle_abs : cost (n, 0, 1, 1, eps_test) ≤ |cost (n, 0, 1, 1, eps_test)| := le_abs_self _
  have hmul : (cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ)) * (n : ℝ) ≤
      (cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ)) *
        ((c / cκ ^ 2) * max 1 (Real.log (max 2 (n : ℝ))) ^ k) := by
    calc (cκ ^ 2 * (n : ℝ) ^ (7 / 2 : ℝ)) * (n : ℝ)
      _ ≤ c * (n : ℝ) ^ (7 / 2 : ℝ) * max 1 (Real.log (max 2 (n : ℝ))) ^ k :=
          hge_low.trans (hle_abs.trans hbound)
      _ = _ := by field_simp [hcκ2_pos.ne']
  have hn_le := le_of_mul_le_mul_left hmul (mul_pos hcκ2_pos (Real.rpow_pos_of_pos hn_pos _))
  linarith

/-- **Repaired Theorem 6 Part 4, Theorem 7, and Table 2 complexity bounds (`sn-article.tex`,
lines 1107–1173)**: parametrizing per-step QRAM and arithmetic costs by Corollary 2's QLSA +
tomography model `qramStep(n, κ, ε) = Õ(n^3 κ^2 / ε)` and `arithStep(n, κ, ε) = Õ(n^4)` and
substituting Theorem 5's true AHO bound `κ_aho = cκ * n * ω^2 * κ_T / ε` (`1 ≤ cκ`, proved tight
in `ClassicalIFIPM.lean`):
1. For `m ≤ c_m * n`, `selfDualIfQipmIterBound` is $\widetilde{\mathcal{O}}(\sqrt{n})$;
2. Theorem 6 Part 4 repaired AHO QRAM complexity is $\widetilde{\mathcal{O}}(n^{5.5} \omega^4
   \kappa_T^2 / \epsilon^3)$ (not $n^{3.5}$);
3. Theorem 6 Part 4 repaired arithmetic complexity is $\widetilde{\mathcal{O}}(n^{4.5})$ with `n`
   in the polylog base;
4. Literal Theorem 6 Part 4 QRAM bound $\widetilde{\mathcal{O}}(n^{3.5} \omega^4 \kappa_T^2 /
   \epsilon^3)$ is refuted;
5. Conditional on bounded refining `(ω, κ_T)` at `εRef = 1 / 100`, Theorem 7 repaired AHO QRAM
   complexity is $\widetilde{\mathcal{O}}(n^{5.5} \omega^4 \kappa_T^2)$ (not $n^{3.5}$);
6. Theorem 7 repaired arithmetic complexity is $\widetilde{\mathcal{O}}(n^{4.5})$ with `n` in the
   polylog base;
7. Literal Theorem 7 QRAM bound $\widetilde{\mathcal{O}}(n^{3.5} \omega^4 \kappa_T^2)$ is refuted
   even at fixed `εRef = 1 / 100`;
8. Table 2's $m = n^2$ regime breaks $\mathcal{O}(\sqrt{n})$ iterations, and omitting `n` from
   the arithmetic $\mathrm{polylog}(\kappa_T, 1 / \epsilon)$ fails for both Theorems 6 and 7. -/
theorem isSoftOCost_selfDualIfQipm_and_irIfQipm {c_m cκ δ β μ₀ : ℝ}
    (hc_m : 0 ≤ c_m) (hcκ : 1 ≤ cκ) (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    {qramStep arithStep : ℕ × ℝ × ℝ → ℝ}
    (hqram : IsSoftOCost
      {q : ℕ × ℝ × ℝ | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ 1}
      qramStep (fun q ↦ (q.1 : ℝ) ^ (3 : ℝ) * q.2.1 ^ 2 / q.2.2)
      (fun q ↦ max (q.1 : ℝ) (max q.2.1 (1 / q.2.2))))
    (hqram_lb : ∀ q : ℕ × ℝ × ℝ, 1 ≤ q.1 → 1 ≤ q.2.1 → 0 < q.2.2 → q.2.2 ≤ 1 →
      (q.1 : ℝ) ^ (3 : ℝ) * q.2.1 ^ 2 / q.2.2 ≤ qramStep q)
    (harith : IsSoftOCost
      {q : ℕ × ℝ × ℝ | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ 1}
      arithStep (fun q ↦ (q.1 : ℝ) ^ (4 : ℝ))
      (fun q ↦ max (q.1 : ℝ) (max q.2.1 (1 / q.2.2))))
    (harith_lb : ∀ q : ℕ × ℝ × ℝ, 1 ≤ q.1 → 1 ≤ q.2.1 → 0 < q.2.2 → q.2.2 ≤ 1 →
      (q.1 : ℝ) ^ (4 : ℝ) ≤ arithStep q) :
    let D_sd : Set (ℕ × ℕ × ℝ × ℝ × ℝ) :=
      {p | 1 ≤ p.1 ∧ (p.2.1 : ℝ) ≤ c_m * p.1 ∧ 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧
        0 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1}
    let L_sd : ℕ × ℕ × ℝ × ℝ × ℝ → ℝ :=
      fun p ↦ max (p.1 : ℝ) (max p.2.2.1 (max p.2.2.2.1 (1 / p.2.2.2.2)))
    let L_arithLit : ℕ × ℕ × ℝ × ℝ × ℝ → ℝ := fun p ↦ max p.2.2.2.1 (1 / p.2.2.2.2)
    let q_aho : ℕ × ℕ × ℝ × ℝ × ℝ → ℕ × ℝ × ℝ :=
      fun p ↦ (p.1, cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2, p.2.2.2.2)
    let p_ref : ℕ × ℕ × ℝ × ℝ × ℝ → ℕ × ℕ × ℝ × ℝ × ℝ :=
      fun p ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 1 / 100)
    IsSoftOCost D_sd (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ))
      (fun p ↦ Real.sqrt p.1) L_sd ∧
    IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * qramStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) L_sd ∧
    IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * arithStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L_sd ∧
    ¬ IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * qramStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) L_sd ∧
    IsSoftOCost D_sd
      (fun p ↦ (feasibleIrIterBound (1 / 100) p.2.2.2.2 : ℝ) *
        ((selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) *
          qramStep (q_aho (p_ref p))))
      (fun p ↦ (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2) L_sd ∧
    IsSoftOCost D_sd
      (fun p ↦ (feasibleIrIterBound (1 / 100) p.2.2.2.2 : ℝ) *
        ((selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) *
          arithStep (q_aho (p_ref p))))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L_sd ∧
    ¬ IsSoftOCost D_sd
      (fun p ↦ (feasibleIrIterBound (1 / 100) p.2.2.2.2 : ℝ) *
        ((selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) *
          qramStep (q_aho (p_ref p))))
      (fun p ↦ (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2) L_sd ∧
    ¬ IsBigOCost (Set.Ici 1)
      (fun n ↦ (selfDualIfQipmIterBound n (n ^ 2) δ β μ₀ 1 : ℝ)) (fun n ↦ Real.sqrt n) ∧
    ¬ IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * arithStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L_arithLit ∧
    ¬ IsSoftOCost D_sd
      (fun p ↦ (feasibleIrIterBound (1 / 100) p.2.2.2.2 : ℝ) *
        ((selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) *
          arithStep (q_aho (p_ref p))))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L_arithLit := by
  intro D_sd L_sd L_arithLit q_aho p_ref
  have hiter := isSoftOCost_selfDualIterBound hc_m hβδ hμ₀
  have hqram_sd : IsSoftOCost D_sd (fun p ↦ qramStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (5 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) L_sd :=
    isSoftOCost_step_sub_aho hcκ (C_g := cκ ^ 2) (by positivity) hqram
      fun p hn1 _ hω1 hκT1 hε0 _ ↦ by
      have hn_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hr5 : (p.1 : ℝ) ^ (3 : ℝ) * (p.1 : ℝ) ^ 2 = (p.1 : ℝ) ^ (5 : ℝ) := by
        rw [show ((p.1 : ℝ) ^ 2) = (p.1 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add hn_pos]
        norm_num
      have heq : (p.1 : ℝ) ^ (3 : ℝ) * (cκ * p.1 * p.2.2.1 ^ 2 * p.2.2.2.1 / p.2.2.2.2) ^ 2 /
          p.2.2.2.2 =
          cκ ^ 2 * ((p.1 : ℝ) ^ (5 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) := by
        rw [← hr5]; field_simp [hε0.ne']
      rw [heq, abs_mul, abs_of_pos (by positivity)]
  have harith_sd : IsSoftOCost D_sd (fun p ↦ arithStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (4 : ℝ)) L_sd :=
    isSoftOCost_step_sub_aho hcκ (C_g := 1) zero_lt_one harith fun _ _ _ _ _ _ _ ↦ by rw [one_mul]
  have hthm6_qram : IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * qramStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) L_sd :=
    isSoftOCost_congr_g (isSoftOCost_mul hiter hqram_sd) fun p hp ↦ by
      have h := sqrt_mul_rpow_eq hp.1 (a := 5) (b := 11 / 2)
        (c := p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) (by norm_num)
      calc Real.sqrt p.1 * ((p.1 : ℝ) ^ (5 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3)
        _ = Real.sqrt p.1 * ((p.1 : ℝ) ^ (5 : ℝ) * (p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 /
              p.2.2.2.2 ^ 3)) := by ring
        _ = (p.1 : ℝ) ^ (11 / 2 : ℝ) * (p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3) := h
        _ = (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3 := by ring
  have hthm6_arith : IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * arithStep (q_aho p))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L_sd :=
    isSoftOCost_congr_g (isSoftOCost_mul hiter harith_sd) fun p hp ↦ by
      simpa only [mul_one] using sqrt_mul_rpow_eq hp.1 (a := 4) (b := 9 / 2) (c := 1) (by norm_num)
  have hinner_qram : IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) *
        qramStep (q_aho (p_ref p)))
      (fun p ↦ (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2) L_sd :=
    isSoftOCost_comp_p_ref (C_g := 100 ^ 3) (by positivity) hthm6_qram fun p _ _ _ _ _ _ ↦ by
      have heq : (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / (1 / 100 : ℝ) ^ 3 =
          (100 : ℝ) ^ 3 * ((p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2) := by ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]
  have hinner_arith : IsSoftOCost D_sd
      (fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) *
        arithStep (q_aho (p_ref p)))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L_sd :=
    isSoftOCost_comp_p_ref (C_g := 1) zero_lt_one hthm6_arith fun _ _ _ _ _ _ _ ↦ by rw [one_mul]
  have hir_qram := isSoftOCost_congr_g (isSoftOCost_mul (isSoftOCost_ir_const (c_m := c_m))
    hinner_qram) fun _ _ ↦ one_mul _
  have hir_arith := isSoftOCost_congr_g (isSoftOCost_mul (isSoftOCost_ir_const (c_m := c_m))
    hinner_arith) fun _ _ ↦ one_mul _
  have hir_ge1 : (1 : ℝ) ≤ (feasibleIrIterBound (1 / 100) (1 / 200) : ℝ) := by
    rw [feasibleIrIterBound_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog100 : 0 < Real.log 100 := Real.log_pos (by norm_num)
    have hlog200 : 0 < Real.log 200 := Real.log_pos (by norm_num)
    have hpos : 0 < Real.log (1 + Real.log (1 / (1 / 200 : ℝ)) /
        Real.log (1 / (1 / 100 : ℝ))) / Real.log 2 := by
      refine div_pos (Real.log_pos ?_) hlog2
      norm_num; linarith [div_pos hlog200 hlog100]
    exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  have hκ_ge1_1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ cκ * n * (1 : ℝ) ^ 2 * 1 / 1 := fun n hn1 ↦ by
    simpa using one_le_mul_of_one_le_of_one_le hcκ (Nat.one_le_cast.mpr hn1)
  have hκ_ge1_ref : ∀ n : ℕ, 1 ≤ n → 1 ≤ cκ * n * (1 : ℝ) ^ 2 * 1 / (1 / 100 : ℝ) := fun n hn1 ↦ by
    have h1 := one_le_mul_of_one_le_of_one_le hcκ (Nat.one_le_cast.mpr hn1)
    linarith [show cκ * n * (1 : ℝ) ^ 2 * 1 / (1 / 100 : ℝ) = 100 * (cκ * n) by ring]
  have hnot_thm6_qram := not_isSoftOCost_sd_qram_lit (c_m := c_m) (cκ := cκ) (δ := δ) (β := β)
    (μ₀ := μ₀) 1 1 hc_m hcκ hβδ hμ₀ zero_lt_one le_rfl zero_lt_one
    (cost := fun p ↦ (selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ p.2.2.2.2 : ℝ) * qramStep (q_aho p))
    (g_lit := fun p ↦ (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2 / p.2.2.2.2 ^ 3)
    (fun n _ ↦ by simp) fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hq := hqram_lb (q_aho (n, 0, 1, 1, 1)) hn1 (hκ_ge1_1 n hn1) zero_lt_one le_rfl
      have hr5 : (n : ℝ) ^ (3 : ℝ) * (cκ * n * (1 : ℝ) ^ 2 * 1 / 1) ^ 2 / 1 =
          cκ ^ 2 * (n : ℝ) ^ (5 : ℝ) := by
        have h1 : (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (5 : ℝ) := by
          rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add hn_pos]; norm_num
        rw [← h1]; ring
      rw [hr5] at hq
      exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have hnot_thm7_qram := not_isSoftOCost_sd_qram_lit (c_m := c_m) (cκ := cκ) (δ := δ) (β := β)
    (μ₀ := μ₀) (1 / 200) (1 / 100) hc_m hcκ hβδ hμ₀ (by norm_num) (by norm_num) (by norm_num)
    (cost := fun p ↦ (feasibleIrIterBound (1 / 100) p.2.2.2.2 : ℝ) *
      ((selfDualIfQipmIterBound p.1 p.2.1 δ β μ₀ (1 / 100) : ℝ) * qramStep (q_aho (p_ref p))))
    (g_lit := fun p ↦ (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.2.1 ^ 4 * p.2.2.2.1 ^ 2)
    (fun n _ ↦ by simp) fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hq := hqram_lb (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) hn1 (hκ_ge1_ref n hn1)
        (by norm_num) (by norm_num)
      have hr5 : (n : ℝ) ^ (3 : ℝ) * (cκ * n * (1 : ℝ) ^ 2 * 1 / (1 / 100 : ℝ)) ^ 2 /
          (1 / 100 : ℝ) = (100 : ℝ) ^ 3 * (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ)) := by
        have h1 : (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (5 : ℝ) := by
          rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add hn_pos]; norm_num
        rw [← h1]; ring
      have hq' : cκ ^ 2 * (n : ℝ) ^ (5 : ℝ) ≤ qramStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) := by
        have hle : cκ ^ 2 * (n : ℝ) ^ (5 : ℝ) ≤ (100 : ℝ) ^ 3 * (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ)) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        exact hle.trans (hr5 ▸ hq)
      have hq_nn : 0 ≤ qramStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) :=
        le_trans (by positivity) hq'
      calc (selfDualIfQipmIterBound n 0 δ β μ₀ (1 / 100) : ℝ) * (cκ ^ 2 * (n : ℝ) ^ (5 : ℝ))
        _ ≤ (selfDualIfQipmIterBound n 0 δ β μ₀ (1 / 100) : ℝ) *
              qramStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) :=
            mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)
        _ ≤ (feasibleIrIterBound (1 / 100) (1 / 200) : ℝ) *
              ((selfDualIfQipmIterBound n 0 δ β μ₀ (1 / 100) : ℝ) *
                qramStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200)))) :=
            le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hq_nn) hir_ge1
  refine ⟨hiter, hthm6_qram, hthm6_arith, hnot_thm6_qram, hir_qram, hir_arith, hnot_thm7_qram,
    not_isBigOCost_selfDualIfQipmIterBound_sq hβδ hμ₀,
    not_isSoftOCost_sd_arith_lit 1 1 hc_m hβδ hμ₀ zero_lt_one le_rfl zero_lt_one fun n hn1 ↦
      mul_le_mul_of_nonneg_left
        (harith_lb (q_aho (n, 0, 1, 1, 1)) hn1 (hκ_ge1_1 n hn1) zero_lt_one le_rfl)
        (Nat.cast_nonneg _),
    not_isSoftOCost_sd_arith_lit (1 / 200) (1 / 100) hc_m hβδ hμ₀ (by norm_num) (by norm_num)
      (by norm_num) fun n hn1 ↦ by
      have ha := harith_lb (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) hn1 (hκ_ge1_ref n hn1)
        (by norm_num) (by norm_num)
      have ha_nn : 0 ≤ arithStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) :=
        le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) 4) ha
      calc (selfDualIfQipmIterBound n 0 δ β μ₀ (1 / 100) : ℝ) * (n : ℝ) ^ (4 : ℝ)
        _ ≤ (selfDualIfQipmIterBound n 0 δ β μ₀ (1 / 100) : ℝ) *
              arithStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200))) :=
            mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
        _ ≤ (feasibleIrIterBound (1 / 100) (1 / 200) : ℝ) *
              ((selfDualIfQipmIterBound n 0 δ β μ₀ (1 / 100) : ℝ) *
                arithStep (q_aho (p_ref (n, 0, 1, 1, 1 / 200)))) :=
            le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) ha_nn) hir_ge1⟩

/-- **Cross-link to refining OSS conditioning blowup for Theorem 7 QRAM cost**: on the strictly
complementary `Fin 2` witness `exists_oss_ir_refining_cond_omega_sq_fin_two`, the refining OSS
condition number grows as `κ(η) = (√2 / εRef) * η^2 = Ω(η^2)`, so Corollary 2's per-step QRAM
complexity `n^3 * κ(η)^2 / εRef = 8 * κ(η)^2 / εRef` blows up as `Ω(η^4)` and is not `O(1)` as
`η → ∞` (refuting uniform per-step QRAM complexity in Theorem 7 without extra refining
conditioning assumptions). -/
theorem selfDualIrIfQipm_refining_qram_blowup_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (Q₂ : Matrix (UpperTriIdx 2) (Fin 2) ℝ) (εRef : ℝ)
      (Xk XHat SHat : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧
      IsSdoPrimalOptimal A b C 0 ∧ IsSdoDualOptimal A b C 0 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      (∃ hT : ((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂).PosDef, hT.spectralCond = 2) ∧
      εRef = 1 / 100 ∧
      (∀ η ∈ Set.Ici (1 : ℝ),
        IsSdoPrimalInterior A b (Xk η) ∧ 1 / (Xk η * 1).trace = η ∧
        ∃ hG : ((ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ *
            ossMatrixM A Q₂ 1 (XHat η) (SHat η)).PosDef,
          Real.sqrt hG.spectralCond = (Real.sqrt 2 / εRef) * η ^ 2) ∧
      ∀ κ : ℝ → ℝ,
        (∀ η ∈ Set.Ici (1 : ℝ),
          ∀ hG : ((ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ *
              ossMatrixM A Q₂ 1 (XHat η) (SHat η)).PosDef,
            κ η = Real.sqrt hG.spectralCond) →
        IsBigOmegaCost (Set.Ici (1 : ℝ)) κ (fun η ↦ η ^ 2) ∧
          ¬ IsBigOCost (Set.Ici (1 : ℝ)) κ (fun _ ↦ 1) ∧
        IsBigOmegaCost (Set.Ici (1 : ℝ)) (fun η ↦ (2 : ℝ) ^ (3 : ℝ) * (κ η) ^ 2 / εRef)
            (fun η ↦ η ^ 4) ∧
          ¬ IsBigOCost (Set.Ici (1 : ℝ)) (fun η ↦ (2 : ℝ) ^ (3 : ℝ) * (κ η) ^ 2 / εRef)
            (fun _ ↦ 1) := by
  obtain ⟨A, b, C, Q₂, εRef, Xk, XHat, SHat, hA, hC, hAli, hipc, hPopt, hDopt, hQ2o, hQ2, hTc,
    hεR, hper, hbl⟩ := exists_oss_ir_refining_cond_omega_sq_fin_two
  refine ⟨A, b, C, Q₂, εRef, Xk, XHat, SHat, hA, hC, hAli, hipc, hPopt, hDopt, hQ2o, hQ2, hTc,
    hεR, fun η hη ↦ let ⟨hp, _, htr, _, _, _, hG, hsc⟩ := hper η hη; ⟨hp, htr, hG, hsc⟩,
    fun κ hκ ↦ ?_⟩
  obtain ⟨hOm_k, hnotO_k⟩ := hbl κ hκ
  have hval : ∀ η ∈ Set.Ici (1 : ℝ),
      (2 : ℝ) ^ (3 : ℝ) * (κ η) ^ 2 / εRef = 16000000 * η ^ 4 := fun η hη ↦ by
    obtain ⟨_, _, _, _, _, _, hG, hsc⟩ := hper η hη
    rw [hκ η hη hG, hsc, hεR, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, mul_pow, div_pow,
      Real.sq_sqrt zero_le_two]
    ring
  refine ⟨hOm_k, hnotO_k, isBigOmegaCost_iff.mpr ⟨16000000, by norm_num, fun η hη ↦ ?_⟩,
    fun hbad ↦ ?_⟩
  · rw [hval η hη, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  · obtain ⟨c, hc, hb⟩ := isBigOCost_iff.mp hbad
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (c / 16000000))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
    have hbound := hb (N : ℝ) hN1
    rw [hval (N : ℝ) hN1, abs_of_nonneg (by positivity), abs_one, mul_one] at hbound
    have hN_le_pow : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      have : (N : ℝ) ^ 1 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
      simpa only [pow_one] using this
    have hc_lt : c < 16000000 * (N : ℝ) := by
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 16000000)).mp
        ((le_max_right _ _).trans_lt hN)
      linarith
    nlinarith

end CoupledIrIfQipm

end Papers.arxiv_2312_11253
