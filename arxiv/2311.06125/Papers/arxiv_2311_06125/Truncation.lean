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

public import Papers.arxiv_2311_06125.BilinearLoewner

/-!
# Truncation of Bilinear Loewner Functions and $\kappa$-Loewner Equivalence

This file formalizes Section 3.2 of Kergus, Gosea, and Petreczky,
*Loewner functions for bilinear systems* (`arXiv:2311.06125v2`).

## Main declarations

- `Papers.arxiv_2311_06125.BilinearSystem.controllabilityTrunc`: the order-$\kappa$ truncated
  controllability function $\hat{X}(\zeta_r) = \sum_{k=1}^\kappa \Phi_k \zeta_r^k$ (Eq. (33)).
- `Papers.arxiv_2311_06125.BilinearSystem.truncLeftLoewnerFun`,
  `Papers.arxiv_2311_06125.BilinearSystem.truncRightLoewnerFun`,
  `Papers.arxiv_2311_06125.BilinearSystem.truncLeftLoewnerFun_solves_pde`,
  `Papers.arxiv_2311_06125.BilinearSystem.truncRightLoewnerFun_eq_rightLoewnerFun`: the
  truncated left and right Loewner functions (repaired Eqs. (34)–(35),
  `\label{eq:left_Loewner_fun_trunc}`–`\label{eq:right_Loewner_fun_trunc}`), together with the
  exact global left-Loewner PDE proof and right-Loewner decomposition identity.
- `Papers.arxiv_2311_06125.BilinearSystem.truncModelLHS`,
  `Papers.arxiv_2311_06125.BilinearSystem.truncModelRHS`,
  `Papers.arxiv_2311_06125.BilinearSystem.truncModelOutput`,
  `Papers.arxiv_2311_06125.BilinearSystem.truncModel_eq_loewnerReducedSystem`: the explicit
  truncated reduced model Eq. (36) and its equivalence with the
  Section 2.1 `loewnerReducedSystem` evaluated on the truncated Loewner functions.
- `Papers.arxiv_2311_06125.AreKappaLoewnerEquivalentAt`,
  `Papers.arxiv_2311_06125.AreMultiKappaLoewnerEquivalentAt`: Definition 2
  (`\label{kappa_Loewner_eq}`, Eq. (37)), requiring smoothness (`ContDiffAt 𝕜 (⊤ : ℕ∞)`) at $0$
  and equality of all derivatives of order $k \le \kappa$ at $0$ (both scalar and multivariate).
- `Papers.arxiv_2311_06125.BilinearSystem.truncated_loewnerFuns_isKappaLoewnerEquivalent` and
  `BilinearSystem.truncated_model_isKappaLoewnerEquivalent`: Theorem 3, proving both that the
  truncated Loewner functions agree with
  the series Loewner functions to order $\kappa$ and that the truncated reduced model Eq. (36)
  itself has observability function $Y_r = -\hat{\mathcal{L}}$, controllability map agreeing with
  $\mathrm{id}$ to order $\kappa$ at $0$, and Loewner functions $\kappa$-Loewner equivalent to
  those of the original bilinear system.

## Source correspondence

- `main.tex`, lines 384–445 (`arXiv:2311.06125v2`).
- Equations (33)–(37), Definition 2, and Theorem 3.
-/

public section

namespace Papers.arxiv_2311_06125

open Matrix Filter Topology FormalMultilinearSeries
open scoped Matrix ENNReal

section TruncationAndKappaEquivalence

variable {𝕜 : Type*}
variable {n : Type*}

/-! ### Equations (33)–(35): Truncated controllability and Loewner functions -/

/-- The order-$\kappa$ truncated controllability function
$\hat{X}(\zeta_r) = \sum_{k=1}^\kappa \Phi_k \zeta_r^k$ (Eq. (33)). Since $\Phi_0 = 0$, summing
over `Finset.range (κ + 1)`
gives the exact polynomial. -/
noncomputable def BilinearSystem.controllabilityTrunc [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) : n → 𝕜 :=
  fun i ↦ ∑ k ∈ Finset.range (κ + 1), bil.phiCoeff lam R_val k i * (ζ_r 0) ^ k

lemma BilinearSystem.controllabilityTrunc_apply [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) (i : n) :
    bil.controllabilityTrunc lam R_val κ ζ_r i =
      ∑ k ∈ Finset.range (κ + 1), bil.phiCoeff lam R_val k i * (ζ_r 0) ^ k := by
  rfl

@[simp]
lemma BilinearSystem.controllabilityTrunc_zero [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (κ : ℕ) :
    bil.controllabilityTrunc lam R_val κ 0 = 0 := by
  ext i
  rw [BilinearSystem.controllabilityTrunc_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ m => simp

/-- The truncated left Loewner function $\hat{\mathcal{L}}^l(\zeta_r) =
\sum_{k=1}^{\kappa+1} \psi^l_k \zeta_r^k$ (repaired Eq. (34),
carrying the minus sign from Eq. (8)). -/
noncomputable def BilinearSystem.truncLeftLoewnerFun [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦ ∑ k ∈ Finset.range (κ + 2), bil.psiLeftCoeff lam R_val mu L_val k * (ζ_r 0) ^ k

lemma BilinearSystem.truncLeftLoewnerFun_def [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) :
    bil.truncLeftLoewnerFun lam R_val mu L_val κ ζ_r =
      fun _ ↦ ∑ k ∈ Finset.range (κ + 2),
        bil.psiLeftCoeff lam R_val mu L_val k * (ζ_r 0) ^ k := by
  rfl

/-- The truncated right Loewner function
$\hat{\mathcal{L}}^r(\zeta_r) = \sum_{k=1}^\kappa \psi^r_k \zeta_r^k -
\psi^l_{\kappa+1} \zeta_r^{\kappa+1}$ (repaired Eq. (35),
matching $\hat{\mathcal{L}}(\zeta_r) - \hat{\mathcal{L}}^l(\zeta_r)$). -/
noncomputable def BilinearSystem.truncRightLoewnerFun [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) : Fin 1 → 𝕜 :=
  fun _ ↦
    (∑ k ∈ Finset.range (κ + 1), bil.psiRightCoeff lam R_val mu L_val k * (ζ_r 0) ^ k) -
      bil.psiLeftCoeff lam R_val mu L_val (κ + 1) * (ζ_r 0) ^ (κ + 1)

lemma BilinearSystem.truncRightLoewnerFun_def [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) :
    bil.truncRightLoewnerFun lam R_val mu L_val κ ζ_r =
      fun _ ↦
        (∑ k ∈ Finset.range (κ + 1), bil.psiRightCoeff lam R_val mu L_val k * (ζ_r 0) ^ k) -
          bil.psiLeftCoeff lam R_val mu L_val (κ + 1) * (ζ_r 0) ^ (κ + 1) := by
  rfl

/-! ### Private derivative and polynomial-representation helpers -/

private lemma hasDerivAt_finset_pow_sum [NontriviallyNormedField 𝕜]
    (c : ℕ → 𝕜) (N : ℕ) (z : 𝕜) :
    HasDerivAt (fun w : 𝕜 ↦ ∑ k ∈ Finset.range N, c k * w ^ k)
      (∑ k ∈ Finset.range N, c k * ((k : 𝕜) * z ^ (k - 1))) z :=
  HasDerivAt.fun_sum fun k _ ↦ by
    have hpow : ∀ m : ℕ, HasDerivAt (fun w : 𝕜 ↦ w ^ m) ((m : 𝕜) * z ^ (m - 1)) z := by
      intro m
      induction m with
      | zero => simpa using hasDerivAt_const z (1 : 𝕜)
      | succ m ih =>
        have h1 := ih.mul (hasDerivAt_id z)
        have h_eq : ((fun w : 𝕜 ↦ w ^ m) * _root_.id) = fun w : 𝕜 ↦ w ^ (m + 1) := by
          ext w; exact (pow_succ w m).symm
        rw [h_eq] at h1
        refine h1.congr_deriv ?_
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, pow_succ, id_eq]
          ring
    simpa using (hpow k).const_mul (c k)

private lemma hasFDerivAt_fin_one_scalar [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {g' : 𝕜} {ζ_r : Fin 1 → 𝕜} (hg : HasDerivAt g g' (ζ_r 0)) :
    HasFDerivAt (fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ g (w 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        g' • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1))
      ζ_r := by
  refine hasFDerivAt_pi.mpr fun _ ↦ ?_
  have hproj : HasFDerivAt (fun w : Fin 1 → 𝕜 ↦ w 0)
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1)) ζ_r :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1)).hasFDerivAt
  have hcomp := hg.hasFDerivAt.comp ζ_r hproj
  have heq :
      (ContinuousLinearMap.toSpanSingleton 𝕜 g').comp
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1)) =
      g' • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1) := by
    ext v
    simp [mul_comm]
  rwa [heq] at hcomp

private lemma hasFDerivAt_fin_one_poly [NontriviallyNormedField 𝕜]
    (c : ℕ → 𝕜) (N : ℕ) (ζ_r : Fin 1 → 𝕜) :
    HasFDerivAt (fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ ∑ k ∈ Finset.range N, c k * (w 0) ^ k)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (∑ k ∈ Finset.range N, c k * ((k : 𝕜) * (ζ_r 0) ^ (k - 1))) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) (0 : Fin 1))
      ζ_r :=
  hasFDerivAt_fin_one_scalar (hasDerivAt_finset_pow_sum c N (ζ_r 0))

private lemma dotProduct_controllabilityTrunc [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (κ : ℕ) (w : n → 𝕜) (ζ_r : Fin 1 → 𝕜) :
    w ⬝ᵥ bil.controllabilityTrunc lam R_val κ ζ_r =
      ∑ k ∈ Finset.range (κ + 1), (w ⬝ᵥ bil.phiCoeff lam R_val k) * (ζ_r 0) ^ k := by
  simp only [dotProduct, BilinearSystem.controllabilityTrunc_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := Finset.range (κ + 1))]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_mulVec_controllabilityTrunc [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (κ : ℕ) (w : n → 𝕜) (M : Matrix n n 𝕜)
    (ζ_r : Fin 1 → 𝕜) :
    w ⬝ᵥ (M *ᵥ bil.controllabilityTrunc lam R_val κ ζ_r) =
      ∑ k ∈ Finset.range (κ + 1), (w ⬝ᵥ (M *ᵥ bil.phiCoeff lam R_val k)) * (ζ_r 0) ^ k := by
  rw [Matrix.dotProduct_mulVec w M, dotProduct_controllabilityTrunc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.dotProduct_mulVec w M]

private lemma trunc_loewnerFun_eq [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) :
    loewnerFun (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val) ζ_r =
      fun _ ↦ ∑ k ∈ Finset.range (κ + 1),
        (-L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          bil.phiCoeff lam R_val k)) * (ζ_r 0) ^ k := by
  ext i
  fin_cases i
  rw [loewnerFun_apply, Pi.neg_apply, BilinearSystem.observabilityLinear_apply,
    dotProduct_controllabilityTrunc, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma trunc_shiftedLoewnerFun_eq [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det) (ζ_r : Fin 1 → 𝕜) :
    shiftedLoewnerFun (scalarRightGenerator mu L_val)
      (loewnerFun (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val))
      (loewnerW bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)) ζ_r 0 =
      -L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.A *ᵥ bil.controllabilityTrunc lam R_val κ ζ_r)) := by
  simp only [shiftedLoewnerFun_apply, scalarRightGenerator_M_mulVec, scalarRightGenerator_L_mulVec,
    loewnerFun_apply, BilinearSystem.observabilityLinear_apply, loewnerW_apply,
    BilinearSystem.toInputAffineSystem_h, Pi.add_apply, Pi.neg_apply]
  set x := bil.controllabilityTrunc lam R_val κ ζ_r
  set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
  have hres : v ⬝ᵥ ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) = bil.C ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hmu,
      Matrix.vecMul_one]
  have hsplit : v ⬝ᵥ ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) =
      mu * (v ⬝ᵥ x) - v ⬝ᵥ (bil.A *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hsplit] at hres
  dsimp only [v, x] at hres
  linear_combination -L_val * hres

private lemma trunc_loewnerV_mulVec [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r u : Fin 1 → 𝕜) :
    (loewnerV bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)
      (bil.observabilityLinear mu L_val) ζ_r *ᵥ u) 0 =
      L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.B + bil.N *ᵥ bil.controllabilityTrunc lam R_val κ ζ_r)) * u 0 := by
  have hv := congrFun (loewnerV_mulVec bil.toInputAffineSystem
    (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val) ζ_r u) 0
  rw [hv, BilinearSystem.toInputAffineSystem_g_mulVec,
    (bil.hasFDerivAt_observabilityLinear mu L_val
      (bil.controllabilityTrunc lam R_val κ ζ_r)).fderiv]
  simp only [ContinuousLinearMap.pi_apply, sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Equation (34) repaired: `truncLeftLoewnerFun` is an exact
global polynomial solution of `SolvesLeftLoewnerPDE` for the truncated $\hat{\mathcal{V}}$ on
`Set.univ`. -/
theorem BilinearSystem.truncLeftLoewnerFun_solves_pde
    [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ)
    (h_nonres : ∀ k : ℕ, 1 ≤ k → k ≤ κ + 1 → ((k : ℕ) : 𝕜) * lam - mu ≠ 0) :
    SolvesLeftLoewnerPDE (scalarLeftGenerator lam R_val) (scalarRightGenerator mu L_val)
      (loewnerV bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)
        (bil.observabilityLinear mu L_val))
      (bil.truncLeftLoewnerFun lam R_val mu L_val κ) Set.univ := by
  rw [solvesLeftLoewnerPDE_iff]
  refine ⟨?_, fun ζ_r _ ↦ ?_⟩
  · ext i
    fin_cases i
    simp only [BilinearSystem.truncLeftLoewnerFun, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp
  · set z := ζ_r 0
    set c := bil.psiLeftCoeff lam R_val mu L_val
    set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
    have hfun_eq : bil.truncLeftLoewnerFun lam R_val mu L_val κ =
        fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ ∑ k ∈ Finset.range (κ + 2), c k * (w 0) ^ k := rfl
    have hfd := hasFDerivAt_fin_one_poly c (κ + 2) ζ_r
    rw [hfun_eq]
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    ext i
    fin_cases i
    have hV_mul :
        (loewnerV bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)
          (bil.observabilityLinear mu L_val) ζ_r *ᵥ
            ((scalarLeftGenerator lam R_val).R *ᵥ ζ_r)) 0 =
          L_val * (v ⬝ᵥ (bil.B + bil.N *ᵥ bil.controllabilityTrunc lam R_val κ ζ_r)) *
            (R_val * z) := by
      simpa [v] using trunc_loewnerV_mulVec bil lam R_val mu L_val κ ζ_r
        ((scalarLeftGenerator lam R_val).R *ᵥ ζ_r)
    simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, scalarLeftGenerator_Λ_mulVec, scalarRightGenerator_M_mulVec,
      Pi.sub_apply, smul_eq_mul, hV_mul]
    have hlhs :
        (∑ k ∈ Finset.range (κ + 2), c k * ((k : 𝕜) * z ^ (k - 1))) * (lam * z) =
          ∑ k ∈ Finset.range (κ + 2), ((k : 𝕜) * lam) * c k * z ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [hlhs]
    have hN_sum :
        L_val * (v ⬝ᵥ (bil.N *ᵥ bil.controllabilityTrunc lam R_val κ ζ_r)) * (R_val * z) =
          ∑ m ∈ Finset.range κ,
            L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1))) * z ^ (m + 2) := by
      rw [dotProduct_mulVec_controllabilityTrunc, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_range_succ']
      simp only [BilinearSystem.phiCoeff_zero, Matrix.mulVec_zero, dotProduct_zero, zero_mul,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ]
      ring
    have hV_split :
        L_val * (v ⬝ᵥ (bil.B + bil.N *ᵥ bil.controllabilityTrunc lam R_val κ ζ_r)) * (R_val * z) =
          L_val * R_val * (v ⬝ᵥ bil.B) * z +
            ∑ m ∈ Finset.range κ,
              L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1))) * z ^ (m + 2) := by
      rw [dotProduct_add, mul_add, add_mul, hN_sum]
      ring
    rw [hV_split]
    have hdiff :
        (∑ k ∈ Finset.range (κ + 2), ((k : 𝕜) * lam) * c k * z ^ k) -
          mu * (∑ k ∈ Finset.range (κ + 2), c k * z ^ k) =
          ∑ k ∈ Finset.range (κ + 2), (((k : 𝕜) * lam - mu) * c k) * z ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsum_eval :
        ∑ k ∈ Finset.range (κ + 2), (((k : 𝕜) * lam - mu) * c k) * z ^ k =
          -(L_val * R_val * (v ⬝ᵥ bil.B) * z +
            ∑ m ∈ Finset.range κ,
              L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1))) * z ^ (m + 2)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : (((0 : ℕ) : 𝕜) * lam - mu) * c 0 * z ^ 0 = 0 := by simp [c]
      have h1 : (((1 : ℕ) : 𝕜) * lam - mu) * c 1 * z ^ 1 = -(L_val * R_val * (v ⬝ᵥ bil.B) * z) := by
        have hne := h_nonres 1 le_rfl (by omega)
        simp only [Nat.cast_one, one_mul, pow_one, c, BilinearSystem.psiLeftCoeff_one, v]
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (by simpa using hne), one_mul, neg_mul]
      rw [h0, add_zero, h1, neg_add, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < κ := Finset.mem_range.mp hm
      have hne := h_nonres (m + 2) (by omega) (by omega)
      simp only [c, BilinearSystem.psiLeftCoeff_succ_succ, v]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, neg_mul]
    linear_combination hdiff + hsum_eval

/-- Equation (35) repaired: `truncRightLoewnerFun` equals
$\hat{\mathcal{L}}(\zeta_r) - \hat{\mathcal{L}}^l(\zeta_r)$ globally for all $\zeta_r$. -/
theorem BilinearSystem.truncRightLoewnerFun_eq_rightLoewnerFun
    [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) :
    bil.truncRightLoewnerFun lam R_val mu L_val κ ζ_r =
      rightLoewnerFun
        (loewnerFun (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val))
        (bil.truncLeftLoewnerFun lam R_val mu L_val κ) ζ_r := by
  ext i
  fin_cases i
  rw [BilinearSystem.truncRightLoewnerFun_def, rightLoewnerFun_apply, Pi.sub_apply,
    trunc_loewnerFun_eq, BilinearSystem.truncLeftLoewnerFun_def,
    Finset.sum_range_succ (f := fun k ↦ bil.psiLeftCoeff lam R_val mu L_val k * (ζ_r 0) ^ k)
      (κ + 1),
    sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  refine congrArg (· - _) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [BilinearSystem.psiRightCoeff_def]
  ring

/-! ### Equation (36): Truncated Loewner equivalent model -/

/-- Left-hand side $\sum_{k=1}^\kappa k L_{\mathrm{val}} C(\mu I - A)^{-1} \Phi_k r^{k-1} \dot{r}$
of the truncated reduced model Eq. (36). -/
noncomputable def BilinearSystem.truncModelLHS [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (r r_dot : 𝕜) : 𝕜 :=
  (∑ k ∈ Finset.range (κ + 1),
    (k : 𝕜) * (L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      bil.phiCoeff lam R_val k)) * r ^ (k - 1)) * r_dot

/-- Right-hand side of the truncated reduced model Eq. (36). -/
noncomputable def BilinearSystem.truncModelRHS [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (r u_r : 𝕜) : 𝕜 :=
  (∑ k ∈ Finset.range (κ + 1),
    L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      (bil.A *ᵥ bil.phiCoeff lam R_val k)) * r ^ k) +
    (∑ k ∈ Finset.range (κ + 1),
      L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
        (bil.N *ᵥ bil.phiCoeff lam R_val k)) * r ^ k) * u_r +
    L_val * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ bil.B) * u_r

/-- Output $y_r = \sum_{k=1}^\kappa C \Phi_k r^k$ of the truncated reduced model Eq. (36). -/
noncomputable def BilinearSystem.truncModelOutput [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val : 𝕜) (κ : ℕ) (r : 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.range (κ + 1), (bil.C ⬝ᵥ bil.phiCoeff lam R_val k) * r ^ k

/-- Equation (36): the explicit truncated polynomial model is
equivalent to the Section 2.1 `loewnerReducedSystem` built from the truncated Loewner functions
$\hat{\mathcal{L}}, \hat{\mathcal{L}}_s, \hat{\mathcal{V}}, \hat{\mathcal{W}}$. -/
theorem BilinearSystem.truncModel_eq_loewnerReducedSystem
    [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ) (r r_dot u_r : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det) :
    let X_hat := bil.controllabilityTrunc lam R_val κ
    let Y_hat := bil.observabilityLinear mu L_val
    let L_hat := loewnerFun X_hat Y_hat
    let V_hat := loewnerV bil.toInputAffineSystem X_hat Y_hat
    let W_hat := loewnerW bil.toInputAffineSystem X_hat
    let L_s_hat := shiftedLoewnerFun (scalarRightGenerator mu L_val) L_hat W_hat
    bil.truncModelLHS lam R_val mu L_val κ r r_dot =
      -(fderiv 𝕜 L_hat (fun _ ↦ r) (fun _ ↦ r_dot)) 0 ∧
    bil.truncModelRHS lam R_val mu L_val κ r u_r =
      -(L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) 0 ∧
    bil.truncModelOutput lam R_val κ r = W_hat (fun _ ↦ r) 0 ∧
    ∀ (J_inv : (Fin 1 → 𝕜) → ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))),
      (J_inv (fun _ ↦ r)).comp (fderiv 𝕜 L_hat (fun _ ↦ r)) = .id 𝕜 (Fin 1 → 𝕜) →
      (fderiv 𝕜 L_hat (fun _ ↦ r)).comp (J_inv (fun _ ↦ r)) = .id 𝕜 (Fin 1 → 𝕜) →
      (bil.truncModelLHS lam R_val mu L_val κ r r_dot =
          bil.truncModelRHS lam R_val mu L_val κ r u_r ↔
        r_dot = (loewnerReducedSystem J_inv L_s_hat V_hat W_hat).velocity
          (fun _ ↦ r) (fun _ ↦ u_r) 0) := by
  intro X_hat Y_hat L_hat V_hat W_hat L_s_hat
  set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
  have hL_poly : L_hat = fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦
      ∑ k ∈ Finset.range (κ + 1), (-L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) * (w 0) ^ k :=
    funext fun w ↦ trunc_loewnerFun_eq bil lam R_val mu L_val κ w
  have hLHS : bil.truncModelLHS lam R_val mu L_val κ r r_dot =
      -(fderiv 𝕜 L_hat (fun _ ↦ r) (fun _ ↦ r_dot)) 0 := by
    rw [hL_poly, (hasFDerivAt_fin_one_poly
      (fun k ↦ -L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) (κ + 1) (fun _ ↦ r)).fderiv]
    simp only [BilinearSystem.truncModelLHS, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, v]
    rw [← neg_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hW : bil.truncModelOutput lam R_val κ r = W_hat (fun _ ↦ r) 0 := by
    dsimp only [W_hat]
    rw [BilinearSystem.truncModelOutput, loewnerW_apply, BilinearSystem.toInputAffineSystem_h,
      dotProduct_controllabilityTrunc]
  have hsum_mat : ∀ M : Matrix n n 𝕜,
      (∑ k ∈ Finset.range (κ + 1), L_val * (v ⬝ᵥ (M *ᵥ bil.phiCoeff lam R_val k)) * r ^ k) =
        L_val * (v ⬝ᵥ (M *ᵥ X_hat (fun _ ↦ r))) := by
    intro M
    rw [dotProduct_mulVec_controllabilityTrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hRHS : bil.truncModelRHS lam R_val mu L_val κ r u_r =
      -(L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) 0 := by
    dsimp only [L_s_hat, V_hat]
    rw [BilinearSystem.truncModelRHS, hsum_mat bil.A, hsum_mat bil.N, Pi.sub_apply,
      trunc_shiftedLoewnerFun_eq bil lam R_val mu L_val κ hmu,
      trunc_loewnerV_mulVec bil lam R_val mu L_val κ]
    simp only [v, dotProduct_add]
    ring
  refine ⟨hLHS, hRHS, hW, fun J_inv hJl hJr ↦ ?_⟩
  rw [hLHS, hRHS, neg_inj]
  have hvel :
      (loewnerReducedSystem J_inv L_s_hat V_hat W_hat).velocity (fun _ ↦ r) (fun _ ↦ u_r) =
        J_inv (fun _ ↦ r) (L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) := by
    rw [InputAffineSystem.velocity_def, loewnerReducedSystem_f, loewnerReducedSystem_g_mulVec,
      ← sub_eq_add_neg, ← map_sub]
  rw [hvel]
  constructor
  · intro heq
    have hvec : fderiv 𝕜 L_hat (fun _ ↦ r) (fun _ ↦ r_dot) =
        L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ (fun _ ↦ u_r) := by
      ext i; fin_cases i; exact heq
    have happ := congrArg (J_inv (fun _ ↦ r)) hvec
    have hid := ContinuousLinearMap.ext_iff.mp hJl (fun _ ↦ r_dot)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid] at happ
    exact congrFun happ 0
  · intro heq
    have hvec : (fun _ : Fin 1 ↦ r_dot) =
        J_inv (fun _ ↦ r) (L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ (fun _ ↦ u_r)) := by
      ext i; fin_cases i; exact heq
    have happ := congrArg (fderiv 𝕜 L_hat (fun _ ↦ r)) hvec
    have hid := ContinuousLinearMap.ext_iff.mp hJr
      (L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ (fun _ ↦ u_r))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid] at happ
    exact congrFun happ 0

/-! ### Definition 2 (`\label{kappa_Loewner_eq}`, Eq. (37)) -/

/-- Definition 2 (`\label{kappa_Loewner_eq}`, Eq. (37)) in the 1D setting: two pairs of scalar
Loewner functions $(\mathcal{L}^l, \mathcal{L}^r)$ and $(\hat{\mathcal{L}}^l, \hat{\mathcal{L}}^r)$
are $\kappa$-Loewner equivalent at $0$ if all four functions are smooth (`ContDiffAt 𝕜 (⊤ : ℕ∞)`)
at $0$ and their $k$-th derivatives at $0$ agree for every $k \le \kappa$. -/
def AreKappaLoewnerEquivalentAt [NontriviallyNormedField 𝕜] (κ : ℕ)
    (L_left L_right L_left_hat L_right_hat : 𝕜 → 𝕜) : Prop :=
  ContDiffAt 𝕜 (⊤ : ℕ∞) L_left 0 ∧ ContDiffAt 𝕜 (⊤ : ℕ∞) L_right 0 ∧
    ContDiffAt 𝕜 (⊤ : ℕ∞) L_left_hat 0 ∧ ContDiffAt 𝕜 (⊤ : ℕ∞) L_right_hat 0 ∧
    ∀ k ≤ κ,
      iteratedDeriv k L_right 0 = iteratedDeriv k L_right_hat 0 ∧
        iteratedDeriv k L_left 0 = iteratedDeriv k L_left_hat 0

lemma areKappaLoewnerEquivalentAt_iff [NontriviallyNormedField 𝕜] (κ : ℕ)
    (L_left L_right L_left_hat L_right_hat : 𝕜 → 𝕜) :
    AreKappaLoewnerEquivalentAt κ L_left L_right L_left_hat L_right_hat ↔
      ContDiffAt 𝕜 (⊤ : ℕ∞) L_left 0 ∧ ContDiffAt 𝕜 (⊤ : ℕ∞) L_right 0 ∧
        ContDiffAt 𝕜 (⊤ : ℕ∞) L_left_hat 0 ∧ ContDiffAt 𝕜 (⊤ : ℕ∞) L_right_hat 0 ∧
        ∀ k ≤ κ,
          iteratedDeriv k L_right 0 = iteratedDeriv k L_right_hat 0 ∧
            iteratedDeriv k L_left 0 = iteratedDeriv k L_left_hat 0 := by
  rfl

/-- General multivariate Definition 2 (`\label{kappa_Loewner_eq}`, Eq. (37)): two pairs of
vector-valued Loewner functions $(\rho \to \mathbb{k}) \to (\nu \to \mathbb{k})$ are
$\kappa$-Loewner equivalent at $0$ if all four functions are smooth (`ContDiffAt 𝕜 (⊤ : ℕ∞)`) at
$0$ and their $k$-th Fréchet derivatives at $0$ agree for all $k \le \kappa$. -/
def AreMultiKappaLoewnerEquivalentAt [NontriviallyNormedField 𝕜] {ρ ν : Type*}
    [Fintype ρ] [Fintype ν]
    (κ : ℕ) (L_left L_right L_left_hat L_right_hat : (ρ → 𝕜) → (ν → 𝕜)) : Prop :=
  ContDiffAt 𝕜 (⊤ : ℕ∞) L_left 0 ∧ ContDiffAt 𝕜 (⊤ : ℕ∞) L_right 0 ∧
    ContDiffAt 𝕜 (⊤ : ℕ∞) L_left_hat 0 ∧ ContDiffAt 𝕜 (⊤ : ℕ∞) L_right_hat 0 ∧
    ∀ k ≤ κ,
      iteratedFDeriv 𝕜 k L_right 0 = iteratedFDeriv 𝕜 k L_right_hat 0 ∧
        iteratedFDeriv 𝕜 k L_left 0 = iteratedFDeriv 𝕜 k L_left_hat 0

lemma AreKappaLoewnerEquivalentAt.trans [NontriviallyNormedField 𝕜] {κ : ℕ}
    {L_l₁ L_r₁ L_l₂ L_r₂ L_l₃ L_r₃ : 𝕜 → 𝕜}
    (h₁₂ : AreKappaLoewnerEquivalentAt κ L_l₁ L_r₁ L_l₂ L_r₂)
    (h₂₃ : AreKappaLoewnerEquivalentAt κ L_l₂ L_r₂ L_l₃ L_r₃) :
    AreKappaLoewnerEquivalentAt κ L_l₁ L_r₁ L_l₃ L_r₃ :=
  ⟨h₁₂.1, h₁₂.2.1, h₂₃.2.2.1, h₂₃.2.2.2.1, fun k hk ↦
    ⟨(h₁₂.2.2.2.2 k hk).1.trans (h₂₃.2.2.2.2 k hk).1,
     (h₁₂.2.2.2.2 k hk).2.trans (h₂₃.2.2.2.2 k hk).2⟩⟩

/-! ### Smoothness and iterated-derivative helpers for polynomials and compositions -/

private lemma le_coe_top (k : ℕ) : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

private lemma contDiffAt_finset_pow_sum [NontriviallyNormedField 𝕜] (c : ℕ → 𝕜) (N : ℕ) (x : 𝕜) :
    ContDiffAt 𝕜 (⊤ : ℕ∞) (fun z : 𝕜 ↦ ∑ j ∈ Finset.range N, c j * z ^ j) x :=
  ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (contDiffAt_id.pow j)

private lemma eventually_differentiableAt_of_contDiffAt_top [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 (⊤ : ℕ∞) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  ((hf.of_le (le_coe_top 1)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt one_ne_zero

private lemma iteratedDeriv_finset_pow_sum_zero [NontriviallyNormedField 𝕜]
    (c : ℕ → 𝕜) (N k : ℕ) :
    iteratedDeriv k (fun z : 𝕜 ↦ ∑ j ∈ Finset.range N, c j * z ^ j) 0 =
      if k < N then (k.factorial : 𝕜) * c k else 0 := by
  have hsum :
      iteratedDeriv k (fun z : 𝕜 ↦ ∑ j ∈ Finset.range N, c j * z ^ j) 0 =
        ∑ j ∈ Finset.range N, iteratedDeriv k (fun z : 𝕜 ↦ c j * z ^ j) 0 := by
    have hfun : (fun z : 𝕜 ↦ ∑ j ∈ Finset.range N, c j * z ^ j) =
        ∑ j ∈ Finset.range N, fun z : 𝕜 ↦ c j * z ^ j := by ext z; simp
    rw [hfun]
    exact iteratedDeriv_sum (I := Finset.range N) (n := k) (x := (0 : 𝕜))
      (f := fun j (z : 𝕜) ↦ c j * z ^ j)
      fun j _ ↦ (contDiffAt_const.mul (contDiffAt_id.pow j)).of_le (le_coe_top k)
  rw [hsum]
  have hterm : ∀ j : ℕ,
      iteratedDeriv k (fun z : 𝕜 ↦ c j * z ^ j) 0 =
        if k = j then (j.factorial : 𝕜) * c j else 0 := by
    intro j
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk_not; exact (hk_not (Finset.mem_range.mpr hk)).elim
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hne : k ≠ j := by omega
    simp [hne]

private lemma iteratedDeriv_id_mul_zero [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} (hg : ContDiffAt 𝕜 (⊤ : ℕ∞) g 0) (j : ℕ) :
    iteratedDeriv (j + 1) (fun z : 𝕜 ↦ z * g z) 0 =
      ((j + 1 : ℕ) : 𝕜) * iteratedDeriv j g 0 := by
  have hmul : (fun z : 𝕜 ↦ z * g z) = (id : 𝕜 → 𝕜) * g := rfl
  rw [hmul, iteratedDeriv_mul (contDiffAt_id.of_le (le_coe_top (j + 1)))
      (hg.of_le (le_coe_top (j + 1))),
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel]
  have h0 : ((j + 1).choose 0 : 𝕜) * iteratedDeriv 0 (id : 𝕜 → 𝕜) 0 *
      iteratedDeriv (j + 1) g 0 = 0 := by simp
  have h1 : ((j + 1).choose 1 : 𝕜) * iteratedDeriv 1 (id : 𝕜 → 𝕜) 0 *
      iteratedDeriv j g 0 = ((j + 1 : ℕ) : 𝕜) * iteratedDeriv j g 0 := by
    simp [iteratedDeriv_one]
  have hrest :
      ∑ i ∈ Finset.range j,
        ((j + 1).choose (i + 2) : 𝕜) * iteratedDeriv (i + 2) (id : 𝕜 → 𝕜) 0 *
          iteratedDeriv (j + 1 - (i + 2)) g 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpow : (id : 𝕜 → 𝕜) = fun z : 𝕜 ↦ z ^ 1 := by ext z; simp
    rw [hpow, iteratedDeriv_fun_pow_zero]
    have hne : i + 2 ≠ 1 := by omega
    simp [hne]
  rw [h0, add_zero, h1, hrest, zero_add]

private lemma contDiffAt_deriv_top [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 (⊤ : ℕ∞) f x) : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv f) x := by
  have h1 : ContDiffAt 𝕜 (⊤ : ℕ∞) (fderiv 𝕜 f) x :=
    hf.fderiv_right (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
  have h2 : ContDiffAt 𝕜 (⊤ : ℕ∞) (fun L : 𝕜 →L[𝕜] 𝕜 ↦ L 1) (fderiv 𝕜 f x) :=
    (ContinuousLinearMap.apply 𝕜 𝕜 (1 : 𝕜)).contDiff.contDiffAt
  exact h2.comp x h1

private lemma iteratedDeriv_comp_eq_of_le [NontriviallyNormedField 𝕜] :
    ∀ (m : ℕ) {φ f g : 𝕜 → 𝕜},
      ContDiffAt 𝕜 (⊤ : ℕ∞) φ 0 →
      ContDiffAt 𝕜 (⊤ : ℕ∞) f 0 →
      ContDiffAt 𝕜 (⊤ : ℕ∞) g 0 →
      f 0 = 0 → g 0 = 0 →
      (∀ i ≤ m, iteratedDeriv i f 0 = iteratedDeriv i g 0) →
      iteratedDeriv m (φ ∘ f) 0 = iteratedDeriv m (φ ∘ g) 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      intro φ f g _ _ _ hf0 hg0 _
      simp [hf0, hg0]
    | succ k =>
      intro φ f g hφ hf hg hf0 hg0 hfg
      have hφ_ev := eventually_differentiableAt_of_contDiffAt_top hφ
      have hf_ev := eventually_differentiableAt_of_contDiffAt_top hf
      have hg_ev := eventually_differentiableAt_of_contDiffAt_top hg
      have hd_f : deriv (φ ∘ f) =ᶠ[𝓝 0] (deriv φ ∘ f) * deriv f :=
        ((hf.continuousAt.eventually (by simpa [hf0] using hφ_ev)).and hf_ev).mono
          fun z ⟨h1, h2⟩ ↦ deriv_comp z h1 h2
      have hd_g : deriv (φ ∘ g) =ᶠ[𝓝 0] (deriv φ ∘ g) * deriv g :=
        ((hg.continuousAt.eventually (by simpa [hg0] using hφ_ev)).and hg_ev).mono
          fun z ⟨h1, h2⟩ ↦ deriv_comp z h1 h2
      rw [iteratedDeriv_succ', hd_f.iteratedDeriv_eq k,
        iteratedDeriv_succ', hd_g.iteratedDeriv_eq k]
      have hdφ : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv φ) 0 := contDiffAt_deriv_top hφ
      have hdf : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv f) 0 := contDiffAt_deriv_top hf
      have hdg : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv g) 0 := contDiffAt_deriv_top hg
      have hdφ_f : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv φ) (f 0) := by simpa [hf0] using hdφ
      have hdφ_g : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv φ) (g 0) := by simpa [hg0] using hdφ
      rw [iteratedDeriv_mul ((hdφ_f.comp 0 hf).of_le (le_coe_top k)) (hdf.of_le (le_coe_top k)),
        iteratedDeriv_mul ((hdφ_g.comp 0 hg).of_le (le_coe_top k)) (hdg.of_le (le_coe_top k))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcomp_i : iteratedDeriv i (deriv φ ∘ f) 0 = iteratedDeriv i (deriv φ ∘ g) 0 :=
        ih i (by omega) hdφ hf hg hf0 hg0 fun j hj ↦ hfg j (by omega)
      have hder_i : iteratedDeriv (k - i) (deriv f) 0 = iteratedDeriv (k - i) (deriv g) 0 := by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
        exact hfg (k - i + 1) (by omega)
      rw [hcomp_i, hder_i]

private lemma iteratedDeriv_comp_sub_of_lt [NontriviallyNormedField 𝕜]
    {j : ℕ} {φ f g : 𝕜 → 𝕜}
    (hφ : ContDiffAt 𝕜 (⊤ : ℕ∞) φ 0)
    (hf : ContDiffAt 𝕜 (⊤ : ℕ∞) f 0)
    (hg : ContDiffAt 𝕜 (⊤ : ℕ∞) g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfg : ∀ m < j + 1, iteratedDeriv m f 0 = iteratedDeriv m g 0) :
    iteratedDeriv (j + 1) (φ ∘ f) 0 - iteratedDeriv (j + 1) (φ ∘ g) 0 =
      deriv φ 0 * (iteratedDeriv (j + 1) f 0 - iteratedDeriv (j + 1) g 0) := by
  have hφ_ev := eventually_differentiableAt_of_contDiffAt_top hφ
  have hf_ev := eventually_differentiableAt_of_contDiffAt_top hf
  have hg_ev := eventually_differentiableAt_of_contDiffAt_top hg
  have hd_f : deriv (φ ∘ f) =ᶠ[𝓝 0] (deriv φ ∘ f) * deriv f :=
    ((hf.continuousAt.eventually (by simpa [hf0] using hφ_ev)).and hf_ev).mono
      fun z ⟨h1, h2⟩ ↦ deriv_comp z h1 h2
  have hd_g : deriv (φ ∘ g) =ᶠ[𝓝 0] (deriv φ ∘ g) * deriv g :=
    ((hg.continuousAt.eventually (by simpa [hg0] using hφ_ev)).and hg_ev).mono
      fun z ⟨h1, h2⟩ ↦ deriv_comp z h1 h2
  rw [iteratedDeriv_succ', hd_f.iteratedDeriv_eq j,
    iteratedDeriv_succ', hd_g.iteratedDeriv_eq j]
  have hdφ : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv φ) 0 := contDiffAt_deriv_top hφ
  have hdf : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv f) 0 := contDiffAt_deriv_top hf
  have hdg : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv g) 0 := contDiffAt_deriv_top hg
  have hdφ_f : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv φ) (f 0) := by simpa [hf0] using hdφ
  have hdφ_g : ContDiffAt 𝕜 (⊤ : ℕ∞) (deriv φ) (g 0) := by simpa [hg0] using hdφ
  rw [iteratedDeriv_mul ((hdφ_f.comp 0 hf).of_le (le_coe_top j)) (hdf.of_le (le_coe_top j)),
    iteratedDeriv_mul ((hdφ_g.comp 0 hg).of_le (le_coe_top j)) (hdg.of_le (le_coe_top j)),
    Finset.sum_range_succ', Finset.sum_range_succ']
  have htail :
      ∑ i ∈ Finset.range j,
        (j.choose (i + 1) : 𝕜) * iteratedDeriv (i + 1) (deriv φ ∘ f) 0 *
          iteratedDeriv (j - (i + 1)) (deriv f) 0 =
      ∑ i ∈ Finset.range j,
        (j.choose (i + 1) : 𝕜) * iteratedDeriv (i + 1) (deriv φ ∘ g) 0 *
          iteratedDeriv (j - (i + 1)) (deriv g) 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < j := Finset.mem_range.mp hi
    have hcomp_i : iteratedDeriv (i + 1) (deriv φ ∘ f) 0 =
        iteratedDeriv (i + 1) (deriv φ ∘ g) 0 :=
      iteratedDeriv_comp_eq_of_le (i + 1) hdφ hf hg hf0 hg0 fun m hm ↦ hfg m (by omega)
    have hder_i : iteratedDeriv (j - (i + 1)) (deriv f) 0 =
        iteratedDeriv (j - (i + 1)) (deriv g) 0 := by
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      exact hfg (j - (i + 1) + 1) (by omega)
    rw [hcomp_i, hder_i]
  rw [htail]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
    Function.comp_apply, hf0, hg0, Nat.sub_zero, ← iteratedDeriv_succ']
  ring

/-! ### Theorem 3: $\kappa$-Loewner equivalence -/

/-- Part 1 of Theorem 3 (`\label{thm:kappa_Loewner_model}`, proof line 444): when the
bilinear Loewner power series have positive radii of convergence, the truncated Loewner functions
Eqs. (34)–(35) are $\kappa$-Loewner equivalent to the original series Loewner functions
Eqs. (30)–(31) at $(\lambda, R_{\mathrm{val}}, \mu, L_{\mathrm{val}})$. -/
theorem BilinearSystem.truncated_loewnerFuns_isKappaLoewnerEquivalent
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ)
    (h_rad_l : 0 < (ofScalars 𝕜 (bil.psiLeftCoeff lam R_val mu L_val)).radius)
    (h_rad_r : 0 < (ofScalars 𝕜 (bil.psiRightCoeff lam R_val mu L_val)).radius) :
    AreKappaLoewnerEquivalentAt κ
      (fun z ↦ bil.bilinearLeftLoewnerFun lam R_val mu L_val (fun _ ↦ z) 0)
      (fun z ↦ bil.bilinearRightLoewnerFun lam R_val mu L_val (fun _ ↦ z) 0)
      (fun z ↦ bil.truncLeftLoewnerFun lam R_val mu L_val κ (fun _ ↦ z) 0)
      (fun z ↦ bil.truncRightLoewnerFun lam R_val mu L_val κ (fun _ ↦ z) 0) := by
  have h_ana_l : AnalyticAt 𝕜 (ofScalarsSum (E := 𝕜) (bil.psiLeftCoeff lam R_val mu L_val)) 0 :=
    ((ofScalars 𝕜 (bil.psiLeftCoeff lam R_val mu L_val)).hasFPowerSeriesOnBall h_rad_l).analyticAt
  have h_ana_r : AnalyticAt 𝕜 (ofScalarsSum (E := 𝕜) (bil.psiRightCoeff lam R_val mu L_val)) 0 :=
    ((ofScalars 𝕜 (bil.psiRightCoeff lam R_val mu L_val)).hasFPowerSeriesOnBall h_rad_r).analyticAt
  have h_sm_tl :
      ContDiffAt 𝕜 (⊤ : ℕ∞)
        (fun z : 𝕜 ↦ ∑ j ∈ Finset.range (κ + 2),
          bil.psiLeftCoeff lam R_val mu L_val j * z ^ j) 0 :=
    contDiffAt_finset_pow_sum _ _ 0
  have h_sm_tr :
      ContDiffAt 𝕜 (⊤ : ℕ∞)
        (fun z : 𝕜 ↦
          (∑ j ∈ Finset.range (κ + 1), bil.psiRightCoeff lam R_val mu L_val j * z ^ j) -
            bil.psiLeftCoeff lam R_val mu L_val (κ + 1) * z ^ (κ + 1)) 0 :=
    (contDiffAt_finset_pow_sum _ _ 0).sub
      (contDiffAt_const.mul (contDiffAt_id.pow (κ + 1)))
  rw [areKappaLoewnerEquivalentAt_iff]
  simp only [BilinearSystem.bilinearLeftLoewnerFun_def, BilinearSystem.bilinearRightLoewnerFun_def,
    BilinearSystem.truncLeftLoewnerFun_def, BilinearSystem.truncRightLoewnerFun_def]
  refine ⟨h_ana_l.contDiffAt, h_ana_r.contDiffAt, h_sm_tl, h_sm_tr, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [iteratedDeriv_ofScalarsSum_zero _ h_rad_r k]
    have hrem_sm :
        ContDiffAt 𝕜 (⊤ : ℕ∞)
          (fun z : 𝕜 ↦ bil.psiLeftCoeff lam R_val mu L_val (κ + 1) * z ^ (κ + 1)) 0 :=
      contDiffAt_const.mul (contDiffAt_id.pow (κ + 1))
    have hsub := iteratedDeriv_fun_sub (n := k)
      ((contDiffAt_finset_pow_sum (bil.psiRightCoeff lam R_val mu L_val) (κ + 1) 0).of_le
        (le_coe_top k))
      (hrem_sm.of_le (le_coe_top k))
    rw [hsub, iteratedDeriv_finset_pow_sum_zero, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    have hlt : k < κ + 1 := Nat.lt_succ_of_le hk
    have hne : k ≠ κ + 1 := Nat.ne_of_lt hlt
    simp [hlt, hne]
  · rw [iteratedDeriv_ofScalarsSum_zero _ h_rad_l k, iteratedDeriv_finset_pow_sum_zero]
    have hlt : k < κ + 2 := by omega
    simp [hlt]

/-- Theorem 3 (`\label{thm:kappa_Loewner_model}`, lines 440–444): the truncated reduced model
Eq. (36) (`loewnerReducedSystem` built from $\hat{\mathcal{L}}, \hat{\mathcal{L}}_s,
\hat{\mathcal{V}}, \hat{\mathcal{W}}$) has exact observability function
$Y_r(x_r) = -\hat{\mathcal{L}}(x_r)$ on $U$, its smooth controllability function $X_r$ agrees with
the identity to order $\kappa$ at $0$, and its Loewner functions $(\mathcal{L}^l_{\mathrm{red}},
\mathcal{L}^r_{\mathrm{red}})$ are $\kappa$-Loewner equivalent to the original bilinear system's
Loewner functions $(\mathcal{L}^l, \mathcal{L}^r)$ at $(\lambda, R_{\mathrm{val}}, \mu,
L_{\mathrm{val}})$. -/
theorem BilinearSystem.truncated_model_isKappaLoewnerEquivalent
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_val mu L_val : 𝕜) (κ : ℕ)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_inv : ∀ k : ℕ, 1 ≤ k → k ≤ κ →
      IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_nonres : ∀ k : ℕ, 1 ≤ k → k ≤ κ + 1 → ((k : ℕ) : 𝕜) * lam - mu ≠ 0)
    {J_inv : (Fin 1 → 𝕜) → ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))}
    {U : Set (Fin 1 → 𝕜)} (hU : U ∈ 𝓝 (0 : Fin 1 → 𝕜))
    (hJ_right : ∀ r ∈ U,
      (fderiv 𝕜 (loewnerFun (bil.controllabilityTrunc lam R_val κ)
        (bil.observabilityLinear mu L_val)) r).comp (J_inv r) = .id 𝕜 (Fin 1 → 𝕜))
    (h_nonres_red : ∀ k : ℕ, 1 ≤ k → k ≤ κ →
      ((k : ℕ) : 𝕜) * lam *
        deriv (fun z : 𝕜 ↦ loewnerFun (bil.controllabilityTrunc lam R_val κ)
          (bil.observabilityLinear mu L_val) (fun _ ↦ z) 0) 0 -
        deriv (fun z : 𝕜 ↦ shiftedLoewnerFun (scalarRightGenerator mu L_val)
          (loewnerFun (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val))
          (loewnerW bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ))
          (fun _ ↦ z) 0) 0 ≠ 0)
    {X_r L_l_red : (Fin 1 → 𝕜) → (Fin 1 → 𝕜)}
    (hXr_pde : SolvesControllabilityPDE
      (loewnerReducedSystem J_inv
        (shiftedLoewnerFun (scalarRightGenerator mu L_val)
          (loewnerFun (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val))
          (loewnerW bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)))
        (loewnerV bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)
          (bil.observabilityLinear mu L_val))
        (loewnerW bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)))
      (scalarLeftGenerator lam R_val) X_r U)
    (hXr_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) (fun z : 𝕜 ↦ X_r (fun _ ↦ z) 0) 0)
    (hLl_pde : SolvesLeftLoewnerPDE (scalarLeftGenerator lam R_val)
      (scalarRightGenerator mu L_val)
      (loewnerV
        (loewnerReducedSystem J_inv
          (shiftedLoewnerFun (scalarRightGenerator mu L_val)
            (loewnerFun (bil.controllabilityTrunc lam R_val κ) (bil.observabilityLinear mu L_val))
            (loewnerW bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)))
          (loewnerV bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)
            (bil.observabilityLinear mu L_val))
          (loewnerW bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)))
        X_r
        (fun x_r ↦ -loewnerFun (bil.controllabilityTrunc lam R_val κ)
          (bil.observabilityLinear mu L_val) x_r))
      L_l_red U)
    (hLl_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) (fun z : 𝕜 ↦ L_l_red (fun _ ↦ z) 0) 0)
    (h_rad_l : 0 < (ofScalars 𝕜 (bil.psiLeftCoeff lam R_val mu L_val)).radius)
    (h_rad_r : 0 < (ofScalars 𝕜 (bil.psiRightCoeff lam R_val mu L_val)).radius) :
    let X_hat := bil.controllabilityTrunc lam R_val κ
    let Y_hat := bil.observabilityLinear mu L_val
    let L_hat := loewnerFun X_hat Y_hat
    let V_hat := loewnerV bil.toInputAffineSystem X_hat Y_hat
    let W_hat := loewnerW bil.toInputAffineSystem X_hat
    let L_s_hat := shiftedLoewnerFun (scalarRightGenerator mu L_val) L_hat W_hat
    let red := loewnerReducedSystem J_inv L_s_hat V_hat W_hat
    let Y_r : (Fin 1 → 𝕜) → (Fin 1 → 𝕜) := fun x_r ↦ -L_hat x_r
    let L_r_red := rightLoewnerFun (loewnerFun X_r Y_r) L_l_red
    SolvesObservabilityPDE red (scalarRightGenerator mu L_val) Y_r U ∧
      (∀ k ≤ κ, iteratedDeriv k (fun z : 𝕜 ↦ X_r (fun _ ↦ z) 0) 0 =
        iteratedDeriv k (id : 𝕜 → 𝕜) 0) ∧
      AreKappaLoewnerEquivalentAt κ
        (fun z ↦ bil.bilinearLeftLoewnerFun lam R_val mu L_val (fun _ ↦ z) 0)
        (fun z ↦ bil.bilinearRightLoewnerFun lam R_val mu L_val (fun _ ↦ z) 0)
        (fun z ↦ L_l_red (fun _ ↦ z) 0)
        (fun z ↦ L_r_red (fun _ ↦ z) 0) := by
  intro X_hat Y_hat L_hat V_hat W_hat L_s_hat red Y_r L_r_red
  set v := bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹
  let lHat : 𝕜 → 𝕜 := fun z ↦ L_hat (fun _ ↦ z) 0
  let lsHat : 𝕜 → 𝕜 := fun z ↦ L_s_hat (fun _ ↦ z) 0
  let vHat : 𝕜 → 𝕜 := fun z ↦ V_hat (fun _ ↦ z) 0 0
  let xr : 𝕜 → 𝕜 := fun z ↦ X_r (fun _ ↦ z) 0
  let llr : 𝕜 → 𝕜 := fun z ↦ L_l_red (fun _ ↦ z) 0
  let tl : 𝕜 → 𝕜 := fun z ↦ bil.truncLeftLoewnerFun lam R_val mu L_val κ (fun _ ↦ z) 0
  let tr : 𝕜 → 𝕜 := fun z ↦ bil.truncRightLoewnerFun lam R_val mu L_val κ (fun _ ↦ z) 0
  have hXr_pde' := (solvesControllabilityPDE_iff _ _ _ _).mp hXr_pde
  have hLl_pde' := (solvesLeftLoewnerPDE_iff _ _ _ _ _).mp hLl_pde
  have hlHat_poly : lHat = fun z ↦
      ∑ k ∈ Finset.range (κ + 1), (-L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) * z ^ k :=
    funext fun z ↦ congrFun (trunc_loewnerFun_eq bil lam R_val mu L_val κ (fun _ ↦ z)) 0
  have hlsHat_poly : lsHat = fun z ↦
      ∑ k ∈ Finset.range (κ + 1),
        (-L_val * (v ⬝ᵥ (bil.A *ᵥ bil.phiCoeff lam R_val k))) * z ^ k := by
    ext z
    change L_s_hat (fun _ ↦ z) 0 = _
    dsimp only [L_s_hat]
    rw [trunc_shiftedLoewnerFun_eq bil lam R_val mu L_val κ hmu,
      dotProduct_mulVec_controllabilityTrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hvHat_poly : vHat = fun z ↦
      L_val * (v ⬝ᵥ bil.B) +
        ∑ k ∈ Finset.range (κ + 1),
          (L_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val k))) * z ^ k := by
    ext z
    have hv := trunc_loewnerV_mulVec bil lam R_val mu L_val κ (fun _ ↦ z) (fun _ ↦ 1)
    have hveq : (loewnerV bil.toInputAffineSystem (bil.controllabilityTrunc lam R_val κ)
        (bil.observabilityLinear mu L_val) (fun _ ↦ z) *ᵥ fun _ ↦ 1) 0 = vHat z := by
      simp [vHat, V_hat, X_hat, Y_hat, Matrix.mulVec, dotProduct]
    rw [hveq] at hv
    rw [hv, mul_one, dotProduct_add, mul_add, dotProduct_mulVec_controllabilityTrunc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hlHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) lHat 0 := by
    rw [hlHat_poly]; exact contDiffAt_finset_pow_sum _ _ 0
  have hlsHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) lsHat 0 := by
    rw [hlsHat_poly]; exact contDiffAt_finset_pow_sum _ _ 0
  have hvHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) vHat 0 := by
    rw [hvHat_poly]; exact contDiffAt_const.add (contDiffAt_finset_pow_sum _ _ 0)
  have htl_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) tl 0 := contDiffAt_finset_pow_sum _ (κ + 2) 0
  have hid_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (fun z : 𝕜 ↦ z) 0 := contDiffAt_id
  -- Step 1: Y_r = -L_hat solves SolvesObservabilityPDE red (scalarRightGenerator mu L_val) Y_r U
  have hL_hat_poly_vec : L_hat = fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦
      ∑ k ∈ Finset.range (κ + 1), (-L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) * (w 0) ^ k :=
    funext fun w ↦ trunc_loewnerFun_eq bil lam R_val mu L_val κ w
  have hL_hat_diff : ∀ x : Fin 1 → 𝕜, DifferentiableAt 𝕜 L_hat x := by
    intro x
    rw [hL_hat_poly_vec]
    exact (hasFDerivAt_fin_one_poly _ (κ + 1) x).differentiableAt
  have hYr_pde : SolvesObservabilityPDE red (scalarRightGenerator mu L_val) Y_r U := by
    rw [solvesObservabilityPDE_iff]
    refine ⟨by ext i; simp [Y_r, L_hat, loewnerFun_apply, X_hat, Y_hat],
      fun x hx ↦ ⟨(hL_hat_diff x).neg, ?_⟩⟩
    have hf : fderiv 𝕜 Y_r x = -fderiv 𝕜 L_hat x := by
      change fderiv 𝕜 (fun z ↦ -L_hat z) x = _
      exact fderiv_fun_neg
    rw [hf, _root_.neg_apply, loewnerReducedSystem_f]
    have hid := ContinuousLinearMap.ext_iff.mp (hJ_right x hx) (L_s_hat x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid]
    dsimp only [L_s_hat]
    rw [shiftedLoewnerFun_apply, loewnerReducedSystem_h]
    simp only [Y_r, Matrix.mulVec_neg]
    abel
  -- Step 2: Polynomial identity for lHat when κ ≥ 1 (matches the controllability PDE up to order κ)
  have h_poly_pde : 1 ≤ κ → ∀ z : 𝕜,
      lam * z * deriv lHat z =
        lsHat z - R_val * z * vHat z +
          L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1) := by
    intro hκ_pos z
    have hd_lHat : deriv lHat z =
        ∑ k ∈ Finset.range (κ + 1),
          (-L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) * ((k : 𝕜) * z ^ (k - 1)) := by
      rw [hlHat_poly]
      exact (hasDerivAt_finset_pow_sum _ (κ + 1) z).deriv
    rw [hd_lHat, hlsHat_poly, hvHat_poly]
    have hlhs :
        lam * z * (∑ k ∈ Finset.range (κ + 1),
            (-L_val * (v ⬝ᵥ bil.phiCoeff lam R_val k)) * ((k : 𝕜) * z ^ (k - 1))) =
          ∑ k ∈ Finset.range (κ + 1),
            (-L_val * (v ⬝ᵥ (((k : 𝕜) * lam) • bil.phiCoeff lam R_val k))) * z ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, pow_succ, dotProduct_smul, smul_eq_mul]; ring
    rw [hlhs]
    have hV_shift :
        R_val * z * (L_val * (v ⬝ᵥ bil.B) +
          ∑ k ∈ Finset.range (κ + 1),
            (L_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val k))) * z ^ k) =
          L_val * R_val * (v ⬝ᵥ bil.B) * z +
            (∑ k ∈ Finset.range κ,
              L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val k)) * z ^ (k + 1)) +
            L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1) := by
      rw [mul_add, Finset.mul_sum, Finset.sum_range_succ (n := κ)]
      have hterm : ∀ k : ℕ,
          R_val * z * ((L_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val k))) * z ^ k) =
            L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val k)) * z ^ (k + 1) := by
        intro k; rw [pow_succ]; ring
      simp_rw [hterm]
      ring
    rw [hV_shift]
    obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
    have hrhs_comb :
        (∑ k ∈ Finset.range (κ' + 2),
            (-L_val * (v ⬝ᵥ (bil.A *ᵥ bil.phiCoeff lam R_val k))) * z ^ k) -
          (L_val * R_val * (v ⬝ᵥ bil.B) * z +
            ∑ k ∈ Finset.range (κ' + 1),
              L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val k)) * z ^ (k + 1)) =
          ∑ k ∈ Finset.range (κ' + 2),
            (-L_val * (v ⬝ᵥ (((k : 𝕜) * lam) • bil.phiCoeff lam R_val k))) * z ^ k := by
      rw [Finset.sum_range_succ' (n := κ' + 1), Finset.sum_range_succ' (n := κ' + 1),
        Finset.sum_range_succ' (n := κ')]
      simp only [BilinearSystem.phiCoeff_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
        zero_mul, add_zero, smul_zero]
      rw [Finset.sum_range_succ' (n := κ'), Finset.sum_range_succ' (n := κ')]
      have h1_phi : lam • bil.phiCoeff lam R_val 1 - bil.A *ᵥ bil.phiCoeff lam R_val 1 =
          R_val • bil.B := by
        have h1 := h_inv 1 le_rfl (by omega)
        have hmul : (lam • (1 : Matrix n n 𝕜) - bil.A) *ᵥ bil.phiCoeff lam R_val 1 =
            R_val • bil.B := by
          rw [BilinearSystem.phiCoeff_one, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ (by simpa using h1), Matrix.one_mulVec]
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hmul
      have h1_eq :
          (-L_val * (v ⬝ᵥ (bil.A *ᵥ bil.phiCoeff lam R_val 1))) * z ^ 1 -
            L_val * R_val * (v ⬝ᵥ bil.B) * z =
            (-L_val * (v ⬝ᵥ ((((1 : ℕ) : 𝕜) * lam) • bil.phiCoeff lam R_val 1))) * z ^ 1 := by
        have hdot := congrArg (fun w : n → 𝕜 ↦ v ⬝ᵥ w) h1_phi
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
        simp only [Nat.cast_one, one_mul, pow_one, dotProduct_smul, smul_eq_mul]
        linear_combination L_val * z * hdot
      have htail_eq :
          (∑ m ∈ Finset.range κ',
              (-L_val * (v ⬝ᵥ (bil.A *ᵥ bil.phiCoeff lam R_val (m + 2)))) * z ^ (m + 2)) -
            (∑ m ∈ Finset.range κ',
              L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1))) * z ^ (m + 2)) =
            ∑ m ∈ Finset.range κ',
              (-L_val * (v ⬝ᵥ ((((m + 2 : ℕ) : 𝕜) * lam) •
                bil.phiCoeff lam R_val (m + 2)))) * z ^ (m + 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < κ' := Finset.mem_range.mp hm
        have h_m := h_inv (m + 2) (by omega) (by omega)
        have hmul : ((((m + 2 : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A) *ᵥ
            bil.phiCoeff lam R_val (m + 2) =
            R_val • (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1)) := by
          rw [BilinearSystem.phiCoeff_succ_succ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ h_m, Matrix.one_mulVec]
        have hsub : ((((m + 2 : ℕ) : 𝕜) * lam) • bil.phiCoeff lam R_val (m + 2)) -
            bil.A *ᵥ bil.phiCoeff lam R_val (m + 2) =
            R_val • (bil.N *ᵥ bil.phiCoeff lam R_val (m + 1)) := by
          simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hmul
        have hdot := congrArg (fun w : n → 𝕜 ↦ v ⬝ᵥ w) hsub
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
        simp only [dotProduct_smul, smul_eq_mul]
        linear_combination L_val * z ^ (m + 2) * hdot
      simp only [BilinearSystem.phiCoeff_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
        zero_mul, add_zero]
      linear_combination h1_eq + htail_eq
    linear_combination -hrhs_comb
  -- Step 3: Controllability PDE for X_r implies scalar PDE near 0
  have hxr0 : xr 0 = 0 := congrFun hXr_pde'.1 0
  have hU_scalar : ∀ᶠ z in 𝓝 (0 : 𝕜), (fun _ : Fin 1 ↦ z) ∈ U :=
    (continuous_pi fun _ : Fin 1 ↦ continuous_id).continuousAt.eventually
      (by simpa [show (fun _ : Fin 1 ↦ (0 : 𝕜)) = 0 from rfl] using hU)
  have hXr_in_U : ∀ᶠ z in 𝓝 (0 : 𝕜), X_r (fun _ ↦ z) ∈ U := by
    have hcont : ContinuousAt (fun z : 𝕜 ↦ X_r (fun _ ↦ z)) 0 := by
      have hfun : (fun z : 𝕜 ↦ X_r (fun _ ↦ z)) = fun z _ ↦ xr z := by
        ext z i; fin_cases i; rfl
      rw [hfun]
      exact continuousAt_pi.mpr fun _ ↦ hXr_smooth.continuousAt
    exact hcont.eventually
      (by simpa [show (fun _ : Fin 1 ↦ (0 : 𝕜)) = 0 from rfl, hXr_pde'.1] using hU)
  have hXr_eq_pde : ∀ᶠ z in 𝓝 (0 : 𝕜),
      lam * z * deriv (lHat ∘ xr) z = lsHat (xr z) - R_val * z * vHat (xr z) := by
    have hxr_diff_ev : ∀ᶠ z in 𝓝 (0 : 𝕜), DifferentiableAt 𝕜 xr z :=
      eventually_differentiableAt_of_contDiffAt_top hXr_smooth
    filter_upwards [hU_scalar, hXr_in_U, hxr_diff_ev] with z hzU hXzU hdxr
    have h_pde_z := (hXr_pde'.2 (fun _ ↦ z) hzU).2
    have hXr_fun : X_r = fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ xr (w 0) := by
      ext w i; fin_cases i; exact congrFun (congrArg X_r (by ext j; fin_cases j; rfl)) 0
    have hfd_Xr :
        fderiv 𝕜 X_r (fun _ ↦ z) (fun _ ↦ lam * z) = fun _ ↦ deriv xr z * (lam * z) := by
      rw [hXr_fun, (hasFDerivAt_fin_one_scalar (ζ_r := fun _ ↦ z) hdxr.hasDerivAt).fderiv]
      ext i; fin_cases i; simp
    have h_app := congrArg (fderiv 𝕜 L_hat (X_r (fun _ ↦ z))) h_pde_z
    have h_rhs :
        fderiv 𝕜 L_hat (X_r (fun _ ↦ z))
          (red.f (X_r (fun _ ↦ z)) +
            red.g (X_r (fun _ ↦ z)) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z)) =
          L_s_hat (X_r (fun _ ↦ z)) -
            V_hat (X_r (fun _ ↦ z)) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z) := by
      rw [loewnerReducedSystem_f, loewnerReducedSystem_g_mulVec, ← sub_eq_add_neg, ← map_sub]
      have hid := ContinuousLinearMap.ext_iff.mp (hJ_right (X_r (fun _ ↦ z)) hXzU)
        (L_s_hat (X_r (fun _ ↦ z)) -
          V_hat (X_r (fun _ ↦ z)) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z))
      simpa [ContinuousLinearMap.comp_apply] using hid
    have h_lhs :
        (fderiv 𝕜 L_hat (X_r (fun _ ↦ z))
          (fderiv 𝕜 X_r (fun _ ↦ z) ((scalarLeftGenerator lam R_val).Λ *ᵥ fun _ ↦ z))) 0 =
          lam * z * deriv (lHat ∘ xr) z := by
      have h_gen : (scalarLeftGenerator lam R_val).Λ *ᵥ (fun _ ↦ z) = fun _ ↦ lam * z := by
        ext i; fin_cases i; simp
      rw [h_gen, hfd_Xr]
      have hd_lHat : HasDerivAt lHat (deriv lHat (xr z)) (xr z) := by
        rw [hlHat_poly]
        exact (hasDerivAt_finset_pow_sum _ (κ + 1) (xr z)).differentiableAt.hasDerivAt
      have hLhat_fun : L_hat = fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ lHat (w 0) := by
        ext w i; fin_cases i; exact congrFun (congrArg L_hat (by ext j; fin_cases j; rfl)) 0
      have hXeq : X_r (fun _ ↦ z) = fun _ ↦ xr z := by ext j; fin_cases j; rfl
      rw [hXeq, hLhat_fun,
        (hasFDerivAt_fin_one_scalar (ζ_r := fun _ ↦ xr z) hd_lHat).fderiv,
        deriv_comp z hd_lHat.differentiableAt hdxr]
      simp only [ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      ring
    have h_eq0 := congrFun h_app 0
    rw [h_lhs, h_rhs] at h_eq0
    have hXeq : X_r (fun _ ↦ z) = fun _ ↦ xr z := by ext j; fin_cases j; rfl
    rw [hXeq] at h_eq0
    simpa [lsHat, vHat, Matrix.mulVec, dotProduct, scalarLeftGenerator_R_mulVec, mul_comm,
      mul_left_comm, mul_assoc] using h_eq0
  -- Step 4: Strong induction on j ≤ κ showing iteratedDeriv j xr 0 = iteratedDeriv j id 0
  have hXr_derivs : ∀ j ≤ κ, iteratedDeriv j xr 0 = iteratedDeriv j (id : 𝕜 → 𝕜) 0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero => simpa using hxr0
      | succ m =>
        have hlt : ∀ i < m + 1, iteratedDeriv i xr 0 = iteratedDeriv i (id : 𝕜 → 𝕜) 0 :=
          fun i hi ↦ ih i hi (by omega)
        have hlx_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (lHat ∘ xr) 0 :=
          (by simpa [hxr0] using hlHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) lHat (xr 0)).comp 0 hXr_smooth
        have hlsx_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (lsHat ∘ xr) 0 :=
          (by simpa [hxr0] using hlsHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) lsHat (xr 0)).comp 0
            hXr_smooth
        have hvx_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (vHat ∘ xr) 0 :=
          (by simpa [hxr0] using hvHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) vHat (xr 0)).comp 0
            hXr_smooth
        have h_lhs1 :
            iteratedDeriv (m + 1) (fun z : 𝕜 ↦ lam * z * deriv (lHat ∘ xr) z) 0 =
              ((m + 1 : ℕ) : 𝕜) * lam * iteratedDeriv (m + 1) (lHat ∘ xr) 0 := by
          have hfun : (fun z : 𝕜 ↦ lam * z * deriv (lHat ∘ xr) z) =
              fun z : 𝕜 ↦ lam * (z * deriv (lHat ∘ xr) z) := by ext z; ring
          rw [hfun, iteratedDeriv_const_mul_field,
            iteratedDeriv_id_mul_zero (contDiffAt_deriv_top hlx_sm) m, ← iteratedDeriv_succ']
          ring
        have h_lhs2 :
            iteratedDeriv (m + 1) (fun z : 𝕜 ↦ lam * z * deriv lHat z) 0 =
              ((m + 1 : ℕ) : 𝕜) * lam * iteratedDeriv (m + 1) lHat 0 := by
          have hfun : (fun z : 𝕜 ↦ lam * z * deriv lHat z) =
              fun z : 𝕜 ↦ lam * (z * deriv lHat z) := by ext z; ring
          rw [hfun, iteratedDeriv_const_mul_field,
            iteratedDeriv_id_mul_zero (contDiffAt_deriv_top hlHat_smooth) m, ← iteratedDeriv_succ']
          ring
        have h_rhs1 :
            iteratedDeriv (m + 1) (fun z : 𝕜 ↦ lsHat (xr z) - R_val * z * vHat (xr z)) 0 =
              iteratedDeriv (m + 1) (lsHat ∘ xr) 0 -
                R_val * ((m + 1 : ℕ) : 𝕜) * iteratedDeriv m (vHat ∘ xr) 0 := by
          have hfun : (fun z : 𝕜 ↦ lsHat (xr z) - R_val * z * vHat (xr z)) =
              fun z : 𝕜 ↦ (lsHat ∘ xr) z - R_val * (z * (vHat ∘ xr) z) := by
            ext z; simp [mul_assoc]
          rw [hfun, iteratedDeriv_fun_sub (hlsx_sm.of_le (le_coe_top (m + 1)))
              ((contDiffAt_const.mul (hid_sm.mul hvx_sm)).of_le (le_coe_top (m + 1))),
            iteratedDeriv_const_mul_field, iteratedDeriv_id_mul_zero hvx_sm m]
          ring
        have h_rhs2 :
            iteratedDeriv (m + 1)
                (fun z : 𝕜 ↦ lsHat z - R_val * z * vHat z +
                  L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1)) 0 =
              iteratedDeriv (m + 1) lsHat 0 -
                R_val * ((m + 1 : ℕ) : 𝕜) * iteratedDeriv m vHat 0 := by
          have hfun :
              (fun z : 𝕜 ↦ lsHat z - R_val * z * vHat z +
                  L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1)) =
                fun z : 𝕜 ↦ (lsHat z - R_val * (z * vHat z)) +
                  L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1) := by
            ext z; simp [mul_assoc]
          have hrem_sm :
              ContDiffAt 𝕜 (⊤ : ℕ∞)
                (fun z : 𝕜 ↦ L_val * R_val *
                  (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1)) 0 :=
            contDiffAt_const.mul (hid_sm.pow (κ + 1))
          have hmain_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (fun z : 𝕜 ↦ lsHat z - R_val * (z * vHat z)) 0 :=
            hlsHat_smooth.sub (contDiffAt_const.mul (hid_sm.mul hvHat_smooth))
          rw [hfun, iteratedDeriv_fun_add (hmain_sm.of_le (le_coe_top (m + 1)))
              (hrem_sm.of_le (le_coe_top (m + 1))),
            iteratedDeriv_fun_sub (hlsHat_smooth.of_le (le_coe_top (m + 1)))
              ((contDiffAt_const.mul (hid_sm.mul hvHat_smooth)).of_le (le_coe_top (m + 1))),
            iteratedDeriv_const_mul_field, iteratedDeriv_id_mul_zero hvHat_smooth m,
            iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
          have hne : m ≠ κ := by omega
          simp [hne, mul_assoc]
        have heq1 := Filter.EventuallyEq.iteratedDeriv_eq (m + 1) hXr_eq_pde
        rw [h_lhs1, h_rhs1] at heq1
        have heq2 :
            iteratedDeriv (m + 1) (fun z : 𝕜 ↦ lam * z * deriv lHat z) 0 =
              iteratedDeriv (m + 1)
                (fun z : 𝕜 ↦ lsHat z - R_val * z * vHat z +
                  L_val * R_val * (v ⬝ᵥ (bil.N *ᵥ bil.phiCoeff lam R_val κ)) * z ^ (κ + 1)) 0 :=
          Filter.EventuallyEq.iteratedDeriv_eq (m + 1)
            (Filter.Eventually.of_forall (h_poly_pde (by omega)))
        rw [h_lhs2, h_rhs2] at heq2
        have hv_eq : iteratedDeriv m (vHat ∘ xr) 0 = iteratedDeriv m vHat 0 :=
          iteratedDeriv_comp_eq_of_le m hvHat_smooth hXr_smooth contDiffAt_id hxr0 rfl
            fun i hi ↦ hlt i (by omega)
        have hl_sub :=
          iteratedDeriv_comp_sub_of_lt hlHat_smooth hXr_smooth contDiffAt_id hxr0 rfl hlt
        have hls_sub :=
          iteratedDeriv_comp_sub_of_lt hlsHat_smooth hXr_smooth contDiffAt_id hxr0 rfl hlt
        rw [Function.comp_id] at hl_sub hls_sub
        have hprod :
            (((m + 1 : ℕ) : 𝕜) * lam * deriv lHat 0 - deriv lsHat 0) *
              (iteratedDeriv (m + 1) xr 0 - iteratedDeriv (m + 1) (id : 𝕜 → 𝕜) 0) = 0 := by
          linear_combination heq1 - heq2 - ((m + 1 : ℕ) : 𝕜) * lam * hl_sub + hls_sub -
            R_val * ((m + 1 : ℕ) : 𝕜) * hv_eq
        have hne_nr := h_nonres_red (m + 1) (by omega) hj
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne_nr)
  -- Step 5: Match V_red(z) = vHat(xr z) near 0 and deduce iteratedDeriv k llr 0 = tl 0
  have hV_red_eq : ∀ᶠ z in 𝓝 (0 : 𝕜),
      (loewnerV red X_r Y_r (fun _ ↦ z) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z)) 0 =
        R_val * z * vHat (xr z) := by
    filter_upwards [hXr_in_U] with z hXzU
    have hv := congrFun (loewnerV_mulVec red X_r Y_r (fun _ ↦ z)
      ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z)) 0
    rw [hv]
    have hf : fderiv 𝕜 Y_r (X_r (fun _ ↦ z)) = -fderiv 𝕜 L_hat (X_r (fun _ ↦ z)) := by
      change fderiv 𝕜 (fun w ↦ -L_hat w) (X_r (fun _ ↦ z)) = _
      exact fderiv_fun_neg
    rw [hf, loewnerReducedSystem_g_mulVec, _root_.neg_apply, map_neg, neg_neg]
    have hid := ContinuousLinearMap.ext_iff.mp (hJ_right (X_r (fun _ ↦ z)) hXzU)
      (V_hat (X_r (fun _ ↦ z)) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid]
    have hXeq : X_r (fun _ ↦ z) = fun _ ↦ xr z := by ext j; fin_cases j; rfl
    rw [hXeq, Matrix.mulVec, dotProduct, Fin.sum_univ_one, scalarLeftGenerator_R_mulVec]
    dsimp only [vHat]
    ring
  have hllr_pde_ev : ∀ᶠ z in 𝓝 (0 : 𝕜),
      lam * z * deriv llr z = mu * llr z - R_val * z * vHat (xr z) := by
    have hllr_diff_ev : ∀ᶠ z in 𝓝 (0 : 𝕜), DifferentiableAt 𝕜 llr z :=
      eventually_differentiableAt_of_contDiffAt_top hLl_smooth
    filter_upwards [hU_scalar, hV_red_eq, hllr_diff_ev] with z hzU hVz hdllr
    have h_pde_z := congrFun (hLl_pde'.2 (fun _ ↦ z) hzU).2 0
    have hLl_fun : L_l_red = fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ llr (w 0) := by
      ext w i; fin_cases i; exact congrFun (congrArg L_l_red (by ext j; fin_cases j; rfl)) 0
    have hfd_Ll :
        fderiv 𝕜 L_l_red (fun _ ↦ z) ((scalarLeftGenerator lam R_val).Λ *ᵥ fun _ ↦ z) =
          fun _ ↦ lam * z * deriv llr z := by
      rw [hLl_fun, (hasFDerivAt_fin_one_scalar (ζ_r := fun _ ↦ z) hdllr.hasDerivAt).fderiv]
      ext i; fin_cases i; simp [mul_comm]
    rw [hfd_Ll] at h_pde_z
    change lam * z * deriv llr z =
      ((scalarRightGenerator mu L_val).M *ᵥ L_l_red (fun _ ↦ z)) 0 -
        (loewnerV red X_r Y_r (fun _ ↦ z) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z)) 0
      at h_pde_z
    rw [hVz, scalarRightGenerator_M_mulVec] at h_pde_z
    exact h_pde_z
  have htl_pde : ∀ z : 𝕜, lam * z * deriv tl z = mu * tl z - R_val * z * vHat z := by
    intro z
    have hpde_tl := (solvesLeftLoewnerPDE_iff _ _ _ _ _).mp
      (bil.truncLeftLoewnerFun_solves_pde lam R_val mu L_val κ h_nonres)
    have h_z := congrFun (hpde_tl.2 (fun _ ↦ z) (Set.mem_univ _)).2 0
    have hfd_tl := hasFDerivAt_fin_one_poly (bil.psiLeftCoeff lam R_val mu L_val) (κ + 2)
      (fun _ ↦ z)
    have hd_tl : deriv tl z =
        ∑ k ∈ Finset.range (κ + 2),
          bil.psiLeftCoeff lam R_val mu L_val k * ((k : 𝕜) * z ^ (k - 1)) :=
      (hasDerivAt_finset_pow_sum _ (κ + 2) z).deriv
    rw [show bil.truncLeftLoewnerFun lam R_val mu L_val κ =
        fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦
          ∑ k ∈ Finset.range (κ + 2), bil.psiLeftCoeff lam R_val mu L_val k * (w 0) ^ k from rfl,
      hfd_tl.fderiv] at h_z
    simp only [ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      scalarLeftGenerator_Λ_mulVec, scalarRightGenerator_M_mulVec, Pi.sub_apply, smul_eq_mul] at h_z
    rw [hd_tl]
    have hV_z :
        (V_hat (fun _ ↦ z) *ᵥ ((scalarLeftGenerator lam R_val).R *ᵥ fun _ ↦ z)) 0 =
          R_val * z * vHat z := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, scalarLeftGenerator_R_mulVec]
      dsimp only [vHat]
      ring
    change lam * z * _ = mu * tl z - R_val * z * vHat z
    rw [← hV_z]
    dsimp only [tl, BilinearSystem.truncLeftLoewnerFun]
    linear_combination h_z
  have hllr_derivs : ∀ k ≤ κ, iteratedDeriv k llr 0 = iteratedDeriv k tl 0 := by
    intro k hk
    cases k with
    | zero =>
      have h0_llr : llr 0 = 0 := congrFun hLl_pde'.1 0
      have h0_tl : tl 0 = 0 := by
        simp only [tl, BilinearSystem.truncLeftLoewnerFun]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        cases j <;> simp
      simp [h0_llr, h0_tl]
    | succ m =>
      have h1 :
          iteratedDeriv (m + 1) (fun z : 𝕜 ↦ lam * z * deriv llr z) 0 =
            ((m + 1 : ℕ) : 𝕜) * lam * iteratedDeriv (m + 1) llr 0 := by
        have hfun : (fun z : 𝕜 ↦ lam * z * deriv llr z) = fun z : 𝕜 ↦ lam * (z * deriv llr z) := by
          ext z; ring
        rw [hfun, iteratedDeriv_const_mul_field,
          iteratedDeriv_id_mul_zero (contDiffAt_deriv_top hLl_smooth) m, ← iteratedDeriv_succ']
        ring
      have h2 :
          iteratedDeriv (m + 1) (fun z : 𝕜 ↦ lam * z * deriv tl z) 0 =
            ((m + 1 : ℕ) : 𝕜) * lam * iteratedDeriv (m + 1) tl 0 := by
        have hfun : (fun z : 𝕜 ↦ lam * z * deriv tl z) = fun z : 𝕜 ↦ lam * (z * deriv tl z) := by
          ext z; ring
        rw [hfun, iteratedDeriv_const_mul_field,
          iteratedDeriv_id_mul_zero (contDiffAt_deriv_top htl_smooth) m, ← iteratedDeriv_succ']
        ring
      have hvx_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (vHat ∘ xr) 0 :=
        (by simpa [hxr0] using hvHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) vHat (xr 0)).comp 0 hXr_smooth
      have hr1 :
          iteratedDeriv (m + 1) (fun z : 𝕜 ↦ mu * llr z - R_val * z * vHat (xr z)) 0 =
            mu * iteratedDeriv (m + 1) llr 0 -
              R_val * ((m + 1 : ℕ) : 𝕜) * iteratedDeriv m (vHat ∘ xr) 0 := by
        have hfun : (fun z : 𝕜 ↦ mu * llr z - R_val * z * vHat (xr z)) =
            fun z : 𝕜 ↦ mu * llr z - R_val * (z * (vHat ∘ xr) z) := by ext z; simp [mul_assoc]
        rw [hfun,
          iteratedDeriv_fun_sub ((contDiffAt_const.mul hLl_smooth).of_le (le_coe_top (m + 1)))
            ((contDiffAt_const.mul (hid_sm.mul hvx_sm)).of_le (le_coe_top (m + 1))),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          iteratedDeriv_id_mul_zero hvx_sm m]
        ring
      have hr2 :
          iteratedDeriv (m + 1) (fun z : 𝕜 ↦ mu * tl z - R_val * z * vHat z) 0 =
            mu * iteratedDeriv (m + 1) tl 0 -
              R_val * ((m + 1 : ℕ) : 𝕜) * iteratedDeriv m vHat 0 := by
        have hfun : (fun z : 𝕜 ↦ mu * tl z - R_val * z * vHat z) =
            fun z : 𝕜 ↦ mu * tl z - R_val * (z * vHat z) := by ext z; simp [mul_assoc]
        rw [hfun,
          iteratedDeriv_fun_sub ((contDiffAt_const.mul htl_smooth).of_le (le_coe_top (m + 1)))
            ((contDiffAt_const.mul (hid_sm.mul hvHat_smooth)).of_le (le_coe_top (m + 1))),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          iteratedDeriv_id_mul_zero hvHat_smooth m]
        ring
      have heq1 := Filter.EventuallyEq.iteratedDeriv_eq (m + 1) hllr_pde_ev
      rw [h1, hr1] at heq1
      have heq2 : iteratedDeriv (m + 1) (fun z ↦ lam * z * deriv tl z) 0 =
          iteratedDeriv (m + 1) (fun z ↦ mu * tl z - R_val * z * vHat z) 0 :=
        congrArg (fun f ↦ iteratedDeriv (m + 1) f 0) (funext htl_pde)
      rw [h2, hr2] at heq2
      have hv_eq : iteratedDeriv m (vHat ∘ xr) 0 = iteratedDeriv m vHat 0 :=
        iteratedDeriv_comp_eq_of_le m hvHat_smooth hXr_smooth contDiffAt_id hxr0 rfl
          fun i hi ↦ hXr_derivs i (by omega)
      have hprod :
          (((m + 1 : ℕ) : 𝕜) * lam - mu) *
            (iteratedDeriv (m + 1) llr 0 - iteratedDeriv (m + 1) tl 0) = 0 := by
        linear_combination heq1 - heq2 - R_val * ((m + 1 : ℕ) : 𝕜) * hv_eq
      have hne := h_nonres (m + 1) (by omega) (by omega)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  -- Step 6: Conclude AreKappaLoewnerEquivalentAt κ via transitivity
  have htr_eq : tr = fun z ↦ lHat z - tl z := by
    ext z
    have h := congrFun (bil.truncRightLoewnerFun_eq_rightLoewnerFun lam R_val mu L_val κ
      (fun _ ↦ z)) 0
    simpa only [tr, lHat, tl, L_hat, X_hat, Y_hat, rightLoewnerFun_apply, Pi.sub_apply] using h
  have hlr_red_eq : (fun z : 𝕜 ↦ L_r_red (fun _ ↦ z) 0) = fun z ↦ (lHat ∘ xr) z - llr z := by
    ext z
    have hXeq : X_r (fun _ ↦ z) = fun _ ↦ xr z := by ext j; fin_cases j; rfl
    simp [L_r_red, rightLoewnerFun_apply, loewnerFun_apply, Y_r, lHat, llr, hXeq]
  have h_trunc_to_red :
      AreKappaLoewnerEquivalentAt κ tl tr llr (fun z ↦ L_r_red (fun _ ↦ z) 0) := by
    rw [areKappaLoewnerEquivalentAt_iff]
    have htr_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) tr 0 := by
      rw [htr_eq]; exact hlHat_smooth.sub htl_smooth
    have hlx_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (lHat ∘ xr) 0 :=
      (by simpa [hxr0] using hlHat_smooth : ContDiffAt 𝕜 (⊤ : ℕ∞) lHat (xr 0)).comp 0 hXr_smooth
    have hlr_red_sm : ContDiffAt 𝕜 (⊤ : ℕ∞) (fun z ↦ L_r_red (fun _ ↦ z) 0) 0 := by
      rw [hlr_red_eq]; exact hlx_sm.sub hLl_smooth
    refine ⟨htl_smooth, htr_sm, hLl_smooth, hlr_red_sm, fun k hk ↦ ⟨?_, (hllr_derivs k hk).symm⟩⟩
    rw [htr_eq, hlr_red_eq,
      iteratedDeriv_fun_sub (hlHat_smooth.of_le (le_coe_top k)) (htl_smooth.of_le (le_coe_top k)),
      iteratedDeriv_fun_sub (hlx_sm.of_le (le_coe_top k)) (hLl_smooth.of_le (le_coe_top k)),
      iteratedDeriv_comp_eq_of_le k hlHat_smooth hXr_smooth contDiffAt_id hxr0 rfl
        fun i hi ↦ hXr_derivs i (by omega),
      Function.comp_id, hllr_derivs k hk]
  exact ⟨hYr_pde, hXr_derivs,
    (bil.truncated_loewnerFuns_isKappaLoewnerEquivalent lam R_val mu L_val κ h_rad_l h_rad_r).trans
      h_trunc_to_red⟩

end TruncationAndKappaEquivalence

end Papers.arxiv_2311_06125
