module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.CostBounds
public import Papers.arxiv_2312_00646.DescentLemmas

/-!
# Epoch Constant Positivity Bounds and $\gamma_{\max}$ Algebra

Positivity and range bounds for $D_\ell, E_\ell, F_\ell, G_\ell, c_\ell, \rho_\ell, a_0, b_0, b,
V_\ell$,
unpacking of $\gamma_{\max,\ell}$ (`\eqref{eq:bigone_gmax}`), quadratic root bounds, and the
overlap-margin inequality $\gamma_\ell E_\ell / D_\ell < 1/14$ (`arXiv:2312.00646v1`, Section 5 and
Appendices B--C).

## Source correspondence

- `5-Convergence.tex` (`\eqref{eq:bigone_dande}`--`\eqref{eq:bigone_candrhoandbandd}`),
  `Lemmas/Thm1.tex`, `Lemmas/Thm2.tex` (`arXiv:2312.00646v1`)
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Constant Positivity and Range Bounds -/

section ConstantBounds

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

/-- Positivity $E_\ell > 0$ under Assumptions 1, 2, and $B > 0$. -/
theorem FeedbackProblem.EAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} (hB : 0 < B) (hℓ : ℓ ≤ T) : 0 < P.EAt B ℓ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hLx := P.Lx_pos hConv hC hℓ; have hLy := (P.Ly_pos hConv hC hℓ).le
  rw [P.EAt_def, EConst_def]; positivity

/-- Explicit lower bound $13 \le F_\ell$ via $F_\ell = Q_\ell \ge Z_3 + 1 \ge 12 + 1$. -/
theorem FeedbackProblem.FAt_ge_thirteen {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} (hℓ : ℓ ≤ T) : (13 : ℝ) ≤ P.FAt p B ℓ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
  have hLx := (P.Lx_pos hConv hC hℓ).le; have hLy := (P.Ly_pos hConv hC hℓ).le
  have hLt := (P.Lt_pos hConv hC hℓ).le; have hlam := (P.errBoundLam_pos hConv hC hℓ).le
  rw [P.FAt_def, ← QConst_eq_FConst, QConst_def]
  have hZ1 : 0 ≤ Z1Const N (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ := by rw [Z1Const_def]; positivity
  have hZ2 : 0 ≤ Z2Const N (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ := by rw [Z2Const_def]; positivity
  have hZ4 : 0 ≤ Z4Const N B (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ) := by
    rw [Z4Const_def]; positivity
  have hA6 : 0 ≤ A6Const B (totalOutputDim mBlock) ‖P.C‖ := by rw [A6Const_def]; positivity
  have hZ3 : (12 : ℝ) ≤ Z3Const N B (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ) := by
    rw [Z3Const_def]
    calc (12 : ℝ) = (1 / 2) * 24 := by norm_num
      _ ≤ ((N : ℝ) / 2) * _ := mul_le_mul (by linarith only [hN1])
        (le_add_of_nonneg_left (by positivity)) (by norm_num) (by positivity)
  nlinarith only [hZ1, hZ2, hZ3, hZ4, hA6]

/-- Positivity $F_\ell > 0$ under Assumptions 1 and 2. -/
theorem FeedbackProblem.FAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} (hℓ : ℓ ≤ T) : 0 < P.FAt p B ℓ :=
  lt_of_lt_of_le (by norm_num) (P.FAt_ge_thirteen hConv hC hℓ)

/-- Positivity $G_\ell > 0$ via $G_\ell = R_\ell \ge A_5 > 0$. -/
theorem FeedbackProblem.GAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} (hB : 0 < B) (hℓ : ℓ ≤ T) : 0 < P.GAt p B ℓ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hLx := P.Lx_pos hConv hC hℓ; have hLy := (P.Ly_pos hConv hC hℓ).le
  have hLt := (P.Lt_pos hConv hC hℓ).le; have hlam := (P.errBoundLam_pos hConv hC hℓ).le
  rw [P.GAt_def, ← RConst_eq_GConst, RConst_def]
  have hZ1 : 0 ≤ Z1Const N (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ := by rw [Z1Const_def]; positivity
  have hZ2 : 0 ≤ Z2Const N (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ := by rw [Z2Const_def]; positivity
  have hZ4 : 0 ≤ Z4Const N B (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ) := by
    rw [Z4Const_def]; positivity
  have hA5 : 0 < A5Const N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ := by rw [A5Const_def]; positivity
  have hA6 : 0 ≤ A6Const B (totalOutputDim mBlock) ‖P.C‖ := by rw [A6Const_def]; positivity
  nlinarith only [hZ1, hZ2, hZ4, hA5, hA6]

/-- Positivity $D_\ell > 0$ under the second stepsize branch. -/
theorem FeedbackProblem.DAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} {γ : ℕ → ℝ} (hℓ : ℓ ≤ T)
    (hγ2 : γ ℓ < 2 / ((1 + (B : ℝ)) * P.Lx ℓ + (1 + (B : ℝ) * (N : ℝ)) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    0 < P.DAt B γ ℓ := by
  have hLx := P.Lx_pos hConv hC hℓ; have hLy := (P.Ly_pos hConv hC hℓ).le
  rw [P.DAt_def, DConst_def]
  linarith only [(lt_div_iff₀ (by positivity :
    0 < (1 + (B : ℝ)) * P.Lx ℓ + (1 + (B : ℝ) * (N : ℝ)) * ‖P.C‖ ^ 2 * P.Ly ℓ)).mp hγ2]

/-- Upper bound $D_\ell < 1$ whenever $\gamma_\ell > 0$. -/
theorem FeedbackProblem.DAt_lt_one {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} {γ : ℕ → ℝ} (hℓ : ℓ ≤ T) (hγ0 : 0 < γ ℓ) :
    P.DAt B γ ℓ < 1 := by
  have hLx := P.Lx_pos hConv hC hℓ; have hLy := (P.Ly_pos hConv hC hℓ).le
  rw [P.DAt_def, DConst_def]
  nlinarith only [hγ0, (by positivity :
    0 < (1 + (B : ℝ)) * P.Lx ℓ + (1 + (B : ℝ) * (N : ℝ)) * ‖P.C‖ ^ 2 * P.Ly ℓ)]

/-- Positivity $c_\ell > 0$. -/
theorem FeedbackProblem.cAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} {γ : ℕ → ℝ} (hℓ : ℓ ≤ T)
    (hD : 0 < P.DAt B γ ℓ) : 0 < P.cAt p B γ ℓ := by
  have hF := P.FAt_pos hConv hC hℓ (B := B); rw [P.cAt_def, cConst_def]; positivity

/-- Sharp upper bound $c_\ell < 1 / 26$ whenever $0 < D_\ell < 1$. -/
theorem FeedbackProblem.cAt_lt_one_div_twentySix {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {B ℓ : ℕ} {γ : ℕ → ℝ} (hℓ : ℓ ≤ T) (hD0 : 0 < P.DAt B γ ℓ) (hD1 : P.DAt B γ ℓ < 1) :
    P.cAt p B γ ℓ < 1 / 26 := by
  have hF13 := P.FAt_ge_thirteen hConv hC hℓ (B := B)
  rw [P.cAt_def, cConst_def, div_lt_div_iff₀ (by linarith only [hF13, hD0]) (by norm_num)]
  linarith only [hF13, hD0, hD1]

/-- Upper bound $c_\ell < 1 / 2$. -/
theorem FeedbackProblem.cAt_lt_half {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} {γ : ℕ → ℝ} (hℓ : ℓ ≤ T)
    (hD0 : 0 < P.DAt B γ ℓ) (hD1 : P.DAt B γ ℓ < 1) : P.cAt p B γ ℓ < 1 / 2 :=
  (P.cAt_lt_one_div_twentySix hConv hC hℓ hD0 hD1).trans (by norm_num)

/-- Lower bound $1 / 2 < \rho_\ell$ under $\gamma_\ell < 1 / (2 c_\ell)$. -/
theorem FeedbackProblem.rhoAt_gt_half {p : ℝ} {B ℓ : ℕ} {γ : ℕ → ℝ}
    (hc : 0 < P.cAt p B γ ℓ) (hγ5 : γ ℓ < 1 / (2 * P.cAt p B γ ℓ)) : 1 / 2 < P.rhoAt p B γ ℓ := by
  rw [P.rhoAt_def, rhoConst_def]
  linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * P.cAt p B γ ℓ)).mp hγ5]

/-- Positivity $0 < \rho_\ell$ under $\gamma_\ell < 1 / (2 c_\ell)$. -/
theorem FeedbackProblem.rhoAt_pos {p : ℝ} {B ℓ : ℕ} {γ : ℕ → ℝ}
    (hc : 0 < P.cAt p B γ ℓ) (hγ5 : γ ℓ < 1 / (2 * P.cAt p B γ ℓ)) : 0 < P.rhoAt p B γ ℓ :=
  lt_trans (by norm_num) (P.rhoAt_gt_half hc hγ5)

/-- Strict contraction $\rho_\ell < 1$ under $0 < \gamma_\ell$ and $0 < c_\ell$. -/
theorem FeedbackProblem.rhoAt_lt_one {p : ℝ} {B ℓ : ℕ} {γ : ℕ → ℝ}
    (hγ0 : 0 < γ ℓ) (hc : 0 < P.cAt p B γ ℓ) : P.rhoAt p B γ ℓ < 1 := by
  rw [P.rhoAt_def, rhoConst_def]; nlinarith only [hγ0, hc]

/-- Reciprocal bound $\rho_\ell^{-1} \le 1 + 2 c_\ell \gamma_\ell$. -/
theorem FeedbackProblem.inv_rhoAt_le {p : ℝ} {B ℓ : ℕ} {γ : ℕ → ℝ}
    (hγ0 : 0 < γ ℓ) (hc : 0 < P.cAt p B γ ℓ) (hγ5 : γ ℓ < 1 / (2 * P.cAt p B γ ℓ)) :
    (P.rhoAt p B γ ℓ)⁻¹ ≤ 1 + 2 * P.cAt p B γ ℓ * γ ℓ := by
  rw [inv_eq_one_div, div_le_iff₀ (P.rhoAt_pos hc hγ5), P.rhoAt_def, rhoConst_def]
  nlinarith only [mul_pos hγ0 hc, (lt_div_iff₀ (by positivity : 0 < 2 * P.cAt p B γ ℓ)).mp hγ5]

/-- Positivity $a_0 > 0$. -/
theorem FeedbackProblem.aZeroAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B : ℕ} {γ : ℕ → ℝ} : 0 < P.aZeroAt p B γ := by
  have hLJ := P.LJ_pos hConv hC (Nat.zero_le T); have hdiam := P.diam_xSet_pos hC
  rw [P.aZeroAt_def, aZero_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Positivity $b_0 > 0$ when $D_0 > 0$. -/
theorem FeedbackProblem.bZeroAt_pos {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B : ℕ} {γ : ℕ → ℝ} (hB : 0 < B)
    (hD0 : 0 < P.DAt B γ 0) : 0 < P.bZeroAt p B γ := by
  have hE := P.EAt_pos hConv hC hB (Nat.zero_le T)
  have hF := P.FAt_pos hConv hC (Nat.zero_le T) (B := B)
  have hG := P.GAt_pos hConv hC hB (Nat.zero_le T)
  have ha := P.aZeroAt_pos hConv hC (p := p) (B := B) (γ := γ)
  rw [P.bZeroAt_def, bZero_def]; positivity

/-- Positivity $b_\ell = B \mathrm{diam}(\mathcal{X})^2 > 0$. -/
theorem FeedbackProblem.bAt_pos (hC : P.HasPolyhedralConstraints) {B : ℕ} (hB : 0 < B) :
    0 < P.bAt B := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hdiam := P.diam_xSet_pos hC; rw [P.bAt_def, bConst_def]; positivity

/-- Positivity $V_\ell > 0$ under Assumptions 1--3 and $D_\ell > 0$. -/
theorem FeedbackProblem.VAt_pos {T : ℕ} {p LtTime Δ : ℝ} {σ : ℕ → ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariation T LtTime Δ σ) {B ℓ : ℕ} {γ : ℕ → ℝ}
    (hB : 0 < B) (hℓ : ℓ ≤ T) (hD : 0 < P.DAt B γ ℓ) : 0 < P.VAt p LtTime Δ σ B γ ℓ := by
  have hT := (P.hasBoundedTimeVariation_def T LtTime Δ σ).mp hTime
  have hLt := hT.1; have hΔ := hT.2.1; have hσ := hT.2.2.1 ℓ hℓ
  have hLJ := P.LJ_pos hConv hC hℓ; have hMx := P.Mx_pos hConv hC hℓ
  have hMy := P.My_pos hConv hC hℓ; have hLx := P.Lx_pos hConv hC hℓ
  have hLy := P.Ly_pos hConv hC hℓ; have hdiam := P.diam_xSet_pos hC
  have hE := P.EAt_pos hConv hC hB hℓ; have hF := P.FAt_pos hConv hC hℓ (B := B)
  have hG := P.GAt_pos hConv hC hB hℓ; rw [P.VAt_def, VConst_def]; positivity

end ConstantBounds

/-! ### Unpacking $\gamma_{\max}$ and Quadratic Stepsize Inequalities -/

section GammaMaxAlgebra

/-- Unpacks $\gamma < \gamma_{\max}$ into all eight upper bounds from `\eqref{eq:bigone_gmax}`. -/
theorem gammaMax_unpack {N B : ℕ} {Lx Ly Cnorm D E F G c a b γ : ℝ}
    (hγ : γ < gammaMax N B Lx Ly Cnorm D E F G c a b) :
    γ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * Lx + (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * Cnorm ^ 2 * Ly) ∧
    γ < 2 / ((1 + (B : ℝ)) * Lx + (1 + (B : ℝ) * (N : ℝ)) * Cnorm ^ 2 * Ly) ∧
    γ < D / E ∧ γ < (G / F + E / D)⁻¹ ∧ γ < 1 / (2 * c) ∧
    γ < D / (8 * F * (G / F + E / D) * c) ∧
    γ < (a / b + 2 * E + D * c -
      Real.sqrt ((a / b + 2 * E + D * c) ^ 2 - 4 * D * E * c)) / (2 * E * c) ∧
    γ < 1 / 2 := by
  rw [gammaMax_def] at hγ; simp only [lt_min_iff] at hγ
  exact ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, hγ.2.2.2.2.1, hγ.2.2.2.2.2.1,
    hγ.2.2.2.2.2.2.1, hγ.2.2.2.2.2.2.2⟩

/-- Strict positivity of the quadratic discriminant in `\eqref{eq:bigone_gmax}`. -/
theorem gammaMax_disc_pos {D E c a b : ℝ} (hD : 0 < D) (hE : 0 < E) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) : 0 < (a / b + 2 * E + D * c) ^ 2 - 4 * D * E * c := by
  rw [show (a / b + 2 * E + D * c) ^ 2 - 4 * D * E * c =
      (a / b) ^ 2 + 2 * (a / b) * (2 * E + D * c) + 4 * E ^ 2 + D ^ 2 * c ^ 2 by ring]
  positivity

/-- Quadratic contraction inequality $\gamma (a / b + E) \le (D - \gamma E)(1 - \gamma c)$
implied by the seventh branch of $\gamma_{\max}$. -/
theorem gamma_quad_le {D E c a b γ : ℝ} (hD : 0 < D) (hE : 0 < E) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b)
    (h7 : γ < (a / b + 2 * E + D * c -
      Real.sqrt ((a / b + 2 * E + D * c) ^ 2 - 4 * D * E * c)) / (2 * E * c)) :
    γ * (a / b + E) ≤ (D - γ * E) * (1 - γ * c) := by
  set Bcoef : ℝ := a / b + 2 * E + D * c
  have hlt : Real.sqrt (Bcoef ^ 2 - 4 * D * E * c) < Bcoef - 2 * E * c * γ := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * E * c)).mp h7]
  have hsq : Bcoef ^ 2 - 4 * D * E * c < (Bcoef - 2 * E * c * γ) ^ 2 := by
    have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (gammaMax_disc_pos hD hE hc ha hb).le] at this
  nlinarith only [hsq, (by positivity : 0 < 4 * E * c),
    show (Bcoef - 2 * E * c * γ) ^ 2 - (Bcoef ^ 2 - 4 * D * E * c) =
      4 * E * c * ((D - γ * E) * (1 - γ * c) - γ * (a / b + E)) by dsimp only [Bcoef]; ring]

/-- Key margin bound: under $b / a \le D / (8 E (G / F + E / D) F)$ and $\gamma < \gamma_{\max}$,
we have $\gamma E / D < 1 / 14$ and $(13 / 14) D < D^{\mathrm{rep}}$. -/
theorem gamma_mul_E_div_D_lt_one_fourteenth
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {B ℓ : ℕ} {γ : ℕ → ℝ} {a b : ℝ} (hB : 0 < B) (hℓ : ℓ ≤ T)
    (hγ0 : 0 < γ ℓ) (ha : 0 < a) (hb : 0 < b)
    (hγ : γ ℓ < gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (P.DAt B γ ℓ) (P.EAt B ℓ)
      (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ) a b)
    (hba : b / a ≤ P.DAt B γ ℓ /
      (8 * P.EAt B ℓ * (P.GAt p B ℓ / P.FAt p B ℓ + P.EAt B ℓ / P.DAt B γ ℓ) * P.FAt p B ℓ)) :
    γ ℓ * P.EAt B ℓ / P.DAt B γ ℓ < 1 / 14 ∧
      (13 / 14 : ℝ) * P.DAt B γ ℓ < P.DAtRepaired B γ ℓ := by
  obtain ⟨_, h2, h3, _, _, _, h7, h8⟩ := gammaMax_unpack hγ
  set D := P.DAt B γ ℓ; set E := P.EAt B ℓ; set F := P.FAt p B ℓ
  set G := P.GAt p B ℓ; set c := P.cAt p B γ ℓ; set g := γ ℓ
  have hD0 : 0 < D := P.DAt_pos hConv hC hℓ h2
  have hD1 : D < 1 := P.DAt_lt_one (B := B) hConv hC hℓ hγ0
  have hE0 : 0 < E := P.EAt_pos hConv hC hB hℓ
  have hF13 : 13 ≤ F := P.FAt_ge_thirteen hConv hC hℓ (B := B)
  have hF0 : 0 < F := lt_of_lt_of_le (by norm_num) hF13
  have hG0 : 0 < G := P.GAt_pos hConv hC hB hℓ; have hc0 : 0 < c := P.cAt_pos hConv hC hℓ hD0
  have hDE : 0 < D - g * E := by linarith only [(lt_div_iff₀ hE0).mp h3]
  have hgab : g * (a / b) < D := by
    nlinarith only [gamma_quad_le hD0 hE0 hc0 ha hb h7, hDE, mul_pos hγ0 hE0, mul_pos hγ0 hc0]
  have hab_gt : 8 * E ^ 2 * F / D ^ 2 < a / b := by
    have hab_ge : 8 * E * (G / F + E / D) * F / D ≤ a / b := by
      rw [div_le_div_iff₀ hD0 hb]
      linarith only [(div_le_div_iff₀ ha (by positivity : 0 < 8 * E * (G / F + E / D) * F)).mp hba]
    have hH : E / D < G / F + E / D := lt_add_of_pos_left _ (div_pos hG0 hF0)
    have hlt : 8 * E * (E / D) * F / D < 8 * E * (G / F + E / D) * F / D := by gcongr
    linarith only [hlt, hab_ge,
      show 8 * E * (E / D) * F / D = 8 * E ^ 2 * F / D ^ 2 by field_simp [hD0.ne']]
  have hsq : (g * E / D) ^ 2 < (1 / 14 : ℝ) ^ 2 := by
    have h1 : g * (8 * E ^ 2 * F / D ^ 2) < D := (mul_lt_mul_of_pos_left hab_gt hγ0).trans hgab
    have h3' : g * (g * (8 * E ^ 2 * F / D ^ 2)) / (8 * F) < g * D / (8 * F) := by gcongr
    have h4' : g * D / (8 * F) < (1 / 2) * 1 / (8 * 13) :=
      (div_lt_div_of_pos_right (by nlinarith only [hγ0, h8, hD0, hD1] : g * D < 1 / 2 * 1)
        (by positivity)).trans_le (by gcongr)
    linarith only [h3', h4', show (g * E / D) ^ 2 = g * (g * (8 * E ^ 2 * F / D ^ 2)) / (8 * F) by
      field_simp [hD0.ne', hF0.ne']]
  have hrat : g * E / D < 1 / 14 := by nlinarith only [hsq, div_pos (mul_pos hγ0 hE0) hD0]
  exact ⟨hrat, by
    linarith only [P.DAt_sub_mul_EAt_le_DAtRepaired B hγ0.le (γ := γ) (ℓ := ℓ),
      (div_lt_iff₀ hD0).mp hrat]⟩

end GammaMaxAlgebra

end Papers.arxiv_2312_00646
