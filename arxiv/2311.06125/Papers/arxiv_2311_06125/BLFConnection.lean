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

public import Papers.arxiv_2311_06125.Truncation

/-!
# Connection to the Bilinear Loewner Framework and Extension to Higher-Order Generators

This file formalizes Sections 3.3 and 3.4 of Kergus, Gosea, and Petreczky, *Loewner functions for
bilinear systems* (`arXiv:2311.06125v2`).

## Main declarations

- `Papers.arxiv_2311_06125.descendingMultiples`,
  `Papers.arxiv_2311_06125.momentMatchingLeftTuple`,
  `Papers.arxiv_2311_06125.momentMatchingRightTuple`,
  `monomialVec`: moment-matching interpolation tuples (Eq. (38)) and monomial vector
  $\mathbf{v}(\zeta_r)$ (Eq. (41)).
- `Papers.arxiv_2311_06125.BilinearSystem.reachabilityVec_descendingMultiples_eq_phiCoeff`,
  `Papers.arxiv_2311_06125.BilinearSystem.controllabilityTrunc_eq_reachabilityMatrix_mulVec`,
  `Papers.arxiv_2311_06125.BilinearSystem.observabilityLinear_eq_observabilityMatrix_mulVec`,
  `Papers.arxiv_2311_06125.BilinearSystem.momentMatching_loewner_identities`: factoring the
  truncated controllability, observability, and Loewner functions through the BLF matrices
  $\mathcal{R}, \mathcal{O}, \mathbb{L}, \mathbb{L}_s, \mathbf{V}, \mathbf{W}, \mathbf{T}$
  (Eqs. (39)–(43), `\label{eq:R_BLF}`–`\label{eq:loewner_functions_BLF}`).
- `Papers.arxiv_2311_06125.BilinearSystem.kappa_one_models_coincide`: exact equivalence of the
  $\kappa = 1$ BLF descriptor model `blfReducedSystem` (repaired Eq. (44), matching Eq. (22)) and
  the $\kappa = 1$ truncated Loewner-function model (Eq. (36) / repaired Eq. (45)), both at the
  descriptor-equation level and as standard `InputAffineSystem`s when $-\mathbb{L}$ is invertible.
- `Papers.arxiv_2311_06125.BilinearSystem.momentMatching_blf_pencil_nontrivial_ker`: proof that
  for $\kappa \ge 2$, the $1 \times \kappa$ BLF pencil $-s\mathbb{L} + \mathbb{L}_s$ from Eq. (38)
  always has a nonzero kernel and no left inverse (obstruction for literal Eq. (44), Eq. (46), and
  Remark 2).
- `Papers.arxiv_2311_06125.BilinearSystem.psiLeftCoeff_eq_gtf`,
  `Papers.arxiv_2311_06125.BilinearSystem.psiRightCoeff_eq_gtf`,
  `Papers.arxiv_2311_06125.BilinearSystem.blfReducedSystem_isKappaLoewnerEquivalent`,
  `Papers.arxiv_2311_06125.BilinearSystem.momentMatching_kappa_one_blf_isKappaLoewnerEquivalent`:
  generalized transfer function expressions for $\psi^l_k, \psi^r_k$ and Theorem 4 wired end-to-end
  through Lemma 1 (`blfReducedSystem_interpolates_gtf`) and descriptor-to-standard conversion
  (`toStandard`) with zero assumed interpolation hypotheses.
- `Papers.arxiv_2311_06125.diagonalLeftGenerator`,
  `Papers.arxiv_2311_06125.diagonalRightGenerator`,
  `Papers.arxiv_2311_06125.BilinearSystem.multiControllabilityColumn_solves_pde`,
  `Papers.arxiv_2311_06125.BilinearSystem.multiObservabilityFun_solves_pde` (Theorem 6,
  Eq. (51)), `Papers.arxiv_2311_06125.blockMonomialMatrix`,
  `Papers.arxiv_2311_06125.BilinearSystem.multiGenerator_blf_identities` (repaired Eq. (54)).

## Source correspondence

- `main.tex`, lines 480–690 (`arXiv:2311.06125v2`).
- Equations (38)–(54) (`\label{eq:tuples_moment_matching}`–`\label{eq:loewner_functions_BLF_gen}`),
  Remark 2, Theorems 4, 5, and 6.
- Concrete complex Hurwitz/imaginary-axis counterexamples for Eqs. (43)–(47), Eq. (54), and the
  Case-2 refutation of Theorem 5 ($\rho \ge 2, N \ne 0$) live in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2311_06125

open Matrix Filter Topology FormalMultilinearSeries
open scoped Matrix ENNReal

/-! ### Section 3.3: Connection to the bilinear Loewner framework -/

section ConnectionToBLF

variable {𝕜 : Type*}
variable {n : Type*}

/-- The descending frequency list $[k\lambda, (k-1)\lambda, \dots, 2\lambda, \lambda]$ of length
$k$ appearing in the moment-matching right multi-tuple (Eq. (38)). -/
def descendingMultiples [Semiring 𝕜] (lam : 𝕜) : ℕ → List 𝕜 :=
  Nat.rec [] fun m ih ↦
    if m = 0 then [lam]
    else (((m + 1 : ℕ) : 𝕜) * lam) :: ih

lemma descendingMultiples_zero_def [Semiring 𝕜] (lam : 𝕜) :
    descendingMultiples lam 0 = [] := by
  rfl

@[simp]
lemma descendingMultiples_zero [Semiring 𝕜] (lam : 𝕜) :
    descendingMultiples lam 0 = [] := by
  rw [descendingMultiples_zero_def]

lemma descendingMultiples_one_def [Semiring 𝕜] (lam : 𝕜) :
    descendingMultiples lam 1 = [lam] := by
  rfl

@[simp]
lemma descendingMultiples_one [Semiring 𝕜] (lam : 𝕜) :
    descendingMultiples lam 1 = [lam] := by
  rw [descendingMultiples_one_def]

lemma descendingMultiples_succ_succ_def [Semiring 𝕜] (lam : 𝕜) (k : ℕ) :
    descendingMultiples lam (k + 2) =
      (((k + 2 : ℕ) : 𝕜) * lam) :: descendingMultiples lam (k + 1) := by
  rfl

@[simp]
lemma descendingMultiples_succ_succ [Semiring 𝕜] (lam : 𝕜) (k : ℕ) :
    descendingMultiples lam (k + 2) =
      (((k + 2 : ℕ) : 𝕜) * lam) :: descendingMultiples lam (k + 1) := by
  rw [descendingMultiples_succ_succ_def]

lemma descendingMultiples_succ_ne_nil [Semiring 𝕜] (lam : 𝕜) (k : ℕ) :
    descendingMultiples lam (k + 1) ≠ [] := by
  cases k <;> simp

/-- The singleton left interpolation tuple $\boldsymbol{\mu}^{(1)} = \{\mu\}$ in Eq. (38). -/
def momentMatchingLeftTuple (mu : 𝕜) : Fin 1 → List 𝕜 :=
  fun _ ↦ [mu]

@[simp]
lemma momentMatchingLeftTuple_apply (mu : 𝕜) (i : Fin 1) :
    momentMatchingLeftTuple mu i = [mu] := by
  rfl

lemma isPrefixClosed_momentMatchingLeftTuple (mu : 𝕜) :
    IsPrefixClosed (momentMatchingLeftTuple mu) := by
  rw [isPrefixClosed_def]
  refine ⟨fun _ ↦ List.cons_ne_nil _ _, fun i L s hL h ↦ ?_⟩
  simp only [momentMatchingLeftTuple_apply] at h
  cases L with
  | nil => exact (hL rfl).elim
  | cons a rest =>
    simp only [List.cons_append] at h
    injection h with _ hnil
    exact (List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil s []) hnil.symm).elim

/-- The order-$\kappa$ right interpolation multi-tuple
$\boldsymbol{\lambda}^{(1)} = \{\{\lambda\}, \{2\lambda, \lambda\}, \dots,
\{\kappa\lambda, \dots, 2\lambda, \lambda\}\}$ in Eq. (38). -/
def momentMatchingRightTuple [Semiring 𝕜] (lam : 𝕜) {κ : ℕ} (j : Fin κ) : List 𝕜 :=
  descendingMultiples lam (j.1 + 1)

lemma momentMatchingRightTuple_def [Semiring 𝕜] (lam : 𝕜) {κ : ℕ} (j : Fin κ) :
    momentMatchingRightTuple lam j = descendingMultiples lam (j.1 + 1) := by
  rfl

@[simp]
lemma momentMatchingRightTuple_apply [Semiring 𝕜] (lam : 𝕜) {κ : ℕ} (j : Fin κ) :
    momentMatchingRightTuple lam j = descendingMultiples lam (j.1 + 1) := by
  rw [momentMatchingRightTuple_def]

lemma isSuffixClosed_momentMatchingRightTuple [Semiring 𝕜] (lam : 𝕜) {κ : ℕ} :
    IsSuffixClosed (momentMatchingRightTuple (κ := κ) lam) := by
  rw [isSuffixClosed_def]
  refine ⟨fun j ↦ descendingMultiples_succ_ne_nil lam j.1, fun j s₁ s₂ t h ↦ ?_⟩
  simp only [momentMatchingRightTuple_apply] at h
  rcases j with ⟨m, hm⟩
  cases m with
  | zero =>
    simp only [Nat.zero_add, descendingMultiples_one] at h
    cases h
  | succ m' =>
    simp only [descendingMultiples_succ_succ] at h
    injection h with _ htail
    refine ⟨⟨m', by omega⟩, ?_⟩
    simp [momentMatchingRightTuple_apply, htail]

/-- The monomial vector $\mathbf{v}(\zeta_r) = [\zeta_r, \zeta_r^2, \dots, \zeta_r^\kappa]^T \in
\mathbb{k}^\kappa$ in Eq. (41). -/
def monomialVec [Monoid 𝕜] {κ : ℕ} (z : 𝕜) (j : Fin κ) : 𝕜 :=
  z ^ (j.1 + 1)

lemma monomialVec_def [Monoid 𝕜] {κ : ℕ} (z : 𝕜) (j : Fin κ) :
    monomialVec z j = z ^ (j.1 + 1) := by
  rfl

@[simp]
lemma monomialVec_apply [Monoid 𝕜] {κ : ℕ} (z : 𝕜) (j : Fin κ) :
    monomialVec z j = z ^ (j.1 + 1) := by
  rw [monomialVec_def]

/-- Equation (39): for a standard bilinear system with $E = I$, the BLF
reachability vector along $[k\lambda, \dots, 2\lambda, \lambda]$ equals the $k$-th power-series
coefficient vector $\Phi_k$ (`phiCoeff lam 1 k`). -/
theorem BilinearSystem.reachabilityVec_descendingMultiples_eq_phiCoeff
    [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam : 𝕜) (k : ℕ) :
    bil.reachabilityVec (descendingMultiples lam k) = bil.phiCoeff lam 1 k := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp [BilinearSystem.resolvent_def, hE]
    | succ m' =>
      rw [descendingMultiples_succ_succ]
      cases hlist : descendingMultiples lam (m' + 1) with
      | nil => exact (descendingMultiples_succ_ne_nil lam m' hlist).elim
      | cons s rest =>
        rw [BilinearSystem.reachabilityVec_cons_cons, ← hlist, ih,
          BilinearSystem.phiCoeff_succ_succ, BilinearSystem.resolvent_def, hE, one_smul]

/-- Equation (39): the columns of the BLF reachability matrix
$\mathcal{R} \in \mathbb{k}^{n \times \kappa}$ for `momentMatchingRightTuple lam` are
$\Phi_1, \dots, \Phi_\kappa$. -/
lemma BilinearSystem.reachabilityMatrix_momentMatchingRightTuple_apply
    [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam : 𝕜) {κ : ℕ} (i : n) (j : Fin κ) :
    bil.reachabilityMatrix (momentMatchingRightTuple lam) i j =
      bil.phiCoeff lam 1 (j.1 + 1) i := by
  rw [BilinearSystem.reachabilityMatrix_apply, momentMatchingRightTuple_apply,
    bil.reachabilityVec_descendingMultiples_eq_phiCoeff hE]

/-- Equation (40): the order-$\kappa$ truncated controllability
function factors as $\hat{X}_\kappa(\zeta_r) = \mathcal{R} \mathbf{v}(\zeta_r)$. -/
theorem BilinearSystem.controllabilityTrunc_eq_reachabilityMatrix_mulVec
    [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam : 𝕜) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) :
    bil.controllabilityTrunc lam 1 κ ζ_r =
      bil.reachabilityMatrix (momentMatchingRightTuple (κ := κ) lam) *ᵥ monomialVec (ζ_r 0) := by
  ext i
  rw [BilinearSystem.controllabilityTrunc_apply, Finset.sum_range_succ']
  simp only [Matrix.mulVec, dotProduct, bil.reachabilityMatrix_momentMatchingRightTuple_apply hE,
    monomialVec_apply, BilinearSystem.phiCoeff_zero, Pi.zero_apply, zero_mul, add_zero]
  exact (Fin.sum_univ_eq_sum_range
    (fun k ↦ bil.phiCoeff lam 1 (k + 1) i * ζ_r 0 ^ (k + 1)) κ).symm

/-- Equation (42): for $E = I$, the generalized observability function
$Y(x) = C(\mu I - A)^{-1} x$ factors as $Y(x) = \mathcal{O} x$. -/
theorem BilinearSystem.observabilityLinear_eq_observabilityMatrix_mulVec
    [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (mu : 𝕜) (x : n → 𝕜) :
    bil.observabilityLinear mu 1 x =
      bil.observabilityMatrix (momentMatchingLeftTuple mu) *ᵥ x := by
  ext i
  fin_cases i
  simp [Matrix.mulVec, BilinearSystem.resolvent_def, hE]

/-- Repaired Equation (43): the Loewner functions associated
with the truncated controllability function
$\hat{X}_\kappa(\zeta_r) = \mathcal{R}\mathbf{v}(\zeta_r)$ and observability function
$Y(x) = \mathcal{O} x$ are expressed in terms of the BLF matrices
$\mathbb{L} = -\mathcal{O}\mathcal{R}$, $\mathbb{L}_s = -\mathcal{O} A \mathcal{R}$,
$\mathbf{V} = \mathcal{O} B$, $\mathbf{W} = C \mathcal{R}$, and
$\mathbf{T} = \mathcal{O} N \mathcal{R}$ (note $\mathcal{L}(\zeta_r) =
-\mathcal{O}\mathcal{R}\mathbf{v} = +\mathbb{L}\mathbf{v}$, repairing the sign slip
$-\mathbb{L}\mathbf{v}$ printed in `main.tex:521`). -/
theorem BilinearSystem.momentMatching_loewner_identities
    [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam mu : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det) (κ : ℕ) (ζ_r : Fin 1 → 𝕜) :
    let leftT := momentMatchingLeftTuple mu
    let rightT := momentMatchingRightTuple (κ := κ) lam
    let X_hat := bil.controllabilityTrunc lam 1 κ
    let Y_fun := bil.observabilityLinear mu 1
    let v := monomialVec (κ := κ) (ζ_r 0)
    loewnerFun X_hat Y_fun ζ_r = bil.loewnerMatrix leftT rightT *ᵥ v ∧
      (∀ u : Fin 1 → 𝕜,
        loewnerV bil.toInputAffineSystem X_hat Y_fun ζ_r *ᵥ u =
          u 0 • (bil.blfV leftT + bil.blfT leftT rightT *ᵥ v)) ∧
      (loewnerW bil.toInputAffineSystem X_hat ζ_r 0 = bil.blfW rightT ⬝ᵥ v) ∧
      shiftedLoewnerFun (scalarRightGenerator mu 1)
        (loewnerFun X_hat Y_fun) (loewnerW bil.toInputAffineSystem X_hat) ζ_r =
          bil.shiftedLoewnerMatrix leftT rightT *ᵥ v := by
  intro leftT rightT X_hat Y_fun v
  have hX : X_hat ζ_r = bil.reachabilityMatrix rightT *ᵥ v :=
    bil.controllabilityTrunc_eq_reachabilityMatrix_mulVec hE lam κ ζ_r
  have hY : ∀ x : n → 𝕜, Y_fun x = bil.observabilityMatrix leftT *ᵥ x :=
    bil.observabilityLinear_eq_observabilityMatrix_mulVec hE mu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loewnerFun_apply, hY, hX, BilinearSystem.loewnerMatrix_def, hE, Matrix.mul_one,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  · intro u
    rw [loewnerV_mulVec, BilinearSystem.toInputAffineSystem_g_mulVec,
      (bil.hasFDerivAt_observabilityLinear mu 1 (X_hat ζ_r)).fderiv]
    ext i
    fin_cases i
    have hsum :
        ∀ w : n → 𝕜,
          (∑ j : n, 1 * (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) j * w j) =
            (bil.observabilityMatrix leftT *ᵥ w) 0 := by
      intro w
      simp [leftT, Matrix.mulVec, dotProduct, BilinearSystem.resolvent_def, hE]
    simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.pi_apply, sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, hsum (u 0 • (bil.N *ᵥ X_hat ζ_r + bil.B))]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hX, BilinearSystem.blfV_def,
      BilinearSystem.blfT_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp [add_comm]
  · rw [loewnerW_apply, BilinearSystem.toInputAffineSystem_h, hX, BilinearSystem.blfW_def,
      Matrix.dotProduct_mulVec]
  · rw [shiftedLoewnerFun_apply, loewnerFun_apply, loewnerW_apply,
      BilinearSystem.toInputAffineSystem_h, hX]
    ext i
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Y_fun, scalarRightGenerator_M_mulVec,
      scalarRightGenerator_L_mulVec, BilinearSystem.observabilityLinear_apply, Pi.add_apply,
      Pi.neg_apply, one_mul, BilinearSystem.shiftedLoewnerMatrix_def, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec]
    set x := bil.reachabilityMatrix rightT *ᵥ v
    have hO :
        (bil.observabilityMatrix leftT *ᵥ (bil.A *ᵥ x)) 0 =
          (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ (bil.A *ᵥ x) := by
      simp [leftT, Matrix.mulVec, BilinearSystem.resolvent_def, hE]
    rw [hO]
    have hres :
        (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) = bil.C ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hmu,
        Matrix.vecMul_one]
    have hsplit :
        (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          ((mu • (1 : Matrix n n 𝕜) - bil.A) *ᵥ x) =
          mu * ((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x) -
            (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ (bil.A *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    rw [hsplit] at hres
    linear_combination -hres

/-- Exact $\kappa = 1$ model coincidence (lines 547–559, connecting Eq. (36) / repaired Eq. (45) to
the $\kappa = 1$ BLF descriptor model `blfReducedSystem` from Eq. (22) / repaired Eq. (44)):
1. At the descriptor-equation level, `truncModelLHS`, `truncModelRHS`, and `truncModelOutput` for
   $\kappa = 1, R_{\mathrm{val}} = L_{\mathrm{val}} = 1$ equal the exact LHS, RHS, and output of
   `blf := bil.blfReducedSystem (momentMatchingLeftTuple mu)
   (momentMatchingRightTuple (κ := 1) lam)`.
2. When `blf.E = -IL` is invertible, the `loewnerReducedSystem` built from the $\kappa = 1$
   truncated Loewner functions with inverse Jacobian `J_inv := -(blf.E⁻¹)` is identical as an
   `InputAffineSystem` to `blf.toStandard.toInputAffineSystem`. -/
theorem BilinearSystem.kappa_one_models_coincide
    [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam mu : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det) :
    let leftT := momentMatchingLeftTuple mu
    let rightT := momentMatchingRightTuple (κ := 1) lam
    let blf := bil.blfReducedSystem leftT rightT
    let X_hat := bil.controllabilityTrunc lam 1 1
    let Y_fun := bil.observabilityLinear mu 1
    let L_hat := loewnerFun X_hat Y_fun
    let V_hat := loewnerV bil.toInputAffineSystem X_hat Y_fun
    let W_hat := loewnerW bil.toInputAffineSystem X_hat
    let L_s_hat := shiftedLoewnerFun (scalarRightGenerator mu 1) L_hat W_hat
    (∀ r r_dot u_r : 𝕜,
      bil.truncModelLHS lam 1 mu 1 1 r r_dot = (blf.E *ᵥ fun _ ↦ r_dot) 0 ∧
      bil.truncModelRHS lam 1 mu 1 1 r u_r =
        (blf.A *ᵥ (fun _ ↦ r) + u_r • (blf.N *ᵥ (fun _ ↦ r) + blf.B)) 0 ∧
      bil.truncModelOutput lam 1 1 r = blf.C ⬝ᵥ fun _ ↦ r) ∧
    (IsUnit blf.E.det →
      let J_inv : (Fin 1 → 𝕜) → ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) := fun _ ↦
        ContinuousLinearMap.pi fun _ ↦
          (-(blf.E⁻¹ 0 0)) • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) 0
      (∀ r : Fin 1 → 𝕜,
        (J_inv r).comp (fderiv 𝕜 L_hat r) = .id 𝕜 (Fin 1 → 𝕜) ∧
        (fderiv 𝕜 L_hat r).comp (J_inv r) = .id 𝕜 (Fin 1 → 𝕜)) ∧
      loewnerReducedSystem J_inv L_s_hat V_hat W_hat = blf.toStandard.toInputAffineSystem) := by
  intro leftT rightT blf X_hat Y_fun L_hat V_hat W_hat L_s_hat
  have hnegE : bil.loewnerMatrix leftT rightT 0 0 = -blf.E 0 0 := by
    simp [blf, BilinearSystem.blfReducedSystem_E, BilinearSystem.loewnerMatrix_def]
  have hnegA : bil.shiftedLoewnerMatrix leftT rightT 0 0 = -blf.A 0 0 := by
    simp [blf, BilinearSystem.blfReducedSystem_A, BilinearSystem.shiftedLoewnerMatrix_def]
  have hL_lin : L_hat = fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ (-blf.E 0 0) * w 0 := by
    ext w i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h1 := congrFun (bil.momentMatching_loewner_identities hE lam mu hmu 1 w).1 0
    have h1' : L_hat w 0 = (bil.loewnerMatrix leftT rightT *ᵥ monomialVec (κ := 1) (w 0)) 0 := h1
    rw [h1']
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, monomialVec_apply, Fin.val_zero,
      Nat.zero_add, pow_one, hnegE]
  have hfd_L : ∀ r : Fin 1 → 𝕜,
      fderiv 𝕜 L_hat r =
        ContinuousLinearMap.pi fun _ ↦
          (-blf.E 0 0) • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) 0 := by
    intro r
    rw [hL_lin]
    have hclm : (fun w : Fin 1 → 𝕜 ↦ fun _ : Fin 1 ↦ (-blf.E 0 0) * w 0) =
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (-blf.E 0 0) • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 1 ↦ 𝕜) 0) := by
      ext w i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
    rw [hclm]
    exact ContinuousLinearMap.fderiv _
  have hLs_lin : ∀ x : Fin 1 → 𝕜, L_s_hat x 0 = (-blf.A 0 0) * x 0 := by
    intro x
    have h1 := congrFun (bil.momentMatching_loewner_identities hE lam mu hmu 1 x).2.2.2 0
    have h1' : L_s_hat x 0 =
        (bil.shiftedLoewnerMatrix leftT rightT *ᵥ monomialVec (κ := 1) (x 0)) 0 := h1
    rw [h1']
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, monomialVec_apply, Fin.val_zero,
      Nat.zero_add, pow_one, hnegA]
  have hV_lin : ∀ x : Fin 1 → 𝕜, V_hat x 0 0 = blf.B 0 + blf.N 0 0 * x 0 := by
    intro x
    have h1 := congrFun
      ((bil.momentMatching_loewner_identities hE lam mu hmu 1 x).2.1 (fun _ ↦ 1)) 0
    simpa [V_hat, X_hat, Y_fun, blf, leftT, rightT, BilinearSystem.blfReducedSystem_B,
      BilinearSystem.blfReducedSystem_N, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      monomialVec_apply] using h1
  have hW_lin : ∀ x : Fin 1 → 𝕜, W_hat x 0 = blf.C 0 * x 0 := by
    intro x
    have h1 := (bil.momentMatching_loewner_identities hE lam mu hmu 1 x).2.2.1
    have h1' : W_hat x 0 = bil.blfW rightT ⬝ᵥ monomialVec (κ := 1) (x 0) := h1
    rw [h1']
    simp only [dotProduct, Fin.sum_univ_one, monomialVec_apply, Fin.val_zero, Nat.zero_add, pow_one,
      blf, BilinearSystem.blfReducedSystem_C]
  refine ⟨fun r r_dot u_r ↦ ?_, fun hdet ↦ ?_⟩
  · have htr := bil.truncModel_eq_loewnerReducedSystem lam 1 mu 1 1 r r_dot u_r hmu
    refine ⟨?_, ?_, ?_⟩
    · rw [htr.1, hfd_L (fun _ ↦ r)]
      simp [Matrix.mulVec, dotProduct]
    · rw [htr.2.1]
      have hLs_r : L_s_hat (fun _ ↦ r) 0 = (-blf.A 0 0) * r := hLs_lin (fun _ ↦ r)
      have hV_r : V_hat (fun _ ↦ r) 0 0 = blf.B 0 + blf.N 0 0 * r := hV_lin (fun _ ↦ r)
      change -(L_s_hat (fun _ ↦ r) - V_hat (fun _ ↦ r) *ᵥ fun _ ↦ u_r) 0 = _
      simp only [Pi.sub_apply, hLs_r, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hV_r,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [htr.2.2.1]
      change W_hat (fun _ ↦ r) 0 = _
      rw [hW_lin]
      simp [dotProduct]
  · intro J_inv
    have hmul_inv : blf.E⁻¹ 0 0 * blf.E 0 0 = 1 := by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul blf.E hdet) 0) 0
      simpa [Matrix.mul_apply] using h
    refine ⟨fun r ↦ ⟨?_, ?_⟩, ?_⟩
    · ext v i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfd_L r]
      simp only [J_inv, ContinuousLinearMap.pi_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      calc -(blf.E⁻¹ 0 0) * (-(blf.E 0 0) * v 0) = (blf.E⁻¹ 0 0 * blf.E 0 0) * v 0 := by ring
        _ = v 0 := by rw [hmul_inv, one_mul]
    · ext v i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfd_L r]
      simp only [J_inv, ContinuousLinearMap.pi_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      calc -(blf.E 0 0) * (-(blf.E⁻¹ 0 0) * v 0) = (blf.E⁻¹ 0 0 * blf.E 0 0) * v 0 := by ring
        _ = v 0 := by rw [hmul_inv, one_mul]
    · refine InputAffineSystem.ext ?_ ?_ ?_
      · ext x i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [loewnerReducedSystem_f, J_inv, ContinuousLinearMap.pi_apply, _root_.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, BilinearSystem.toInputAffineSystem_f,
          BilinearSystem.toStandard_A, hLs_lin, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.mul_apply]
        ring
      · ext x i j
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hV' := hV_lin x
        have hg_lhs : (loewnerReducedSystem J_inv L_s_hat V_hat W_hat).g x 0 0 =
            blf.E⁻¹ 0 0 * (blf.B 0 + blf.N 0 0 * x 0) := by
          have h1 := congrFun (loewnerReducedSystem_g_mulVec J_inv L_s_hat V_hat W_hat x
            (fun _ ↦ 1)) 0
          simp only [J_inv, ContinuousLinearMap.pi_apply, _root_.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_one, mul_one, Pi.neg_apply, hV'] at h1
          linear_combination h1
        have hg_rhs : blf.toStandard.toInputAffineSystem.g x 0 0 =
            blf.E⁻¹ 0 0 * (blf.B 0 + blf.N 0 0 * x 0) := by
          have h1 := congrFun (blf.toStandard.toInputAffineSystem_g_mulVec x (fun _ ↦ 1)) 0
          simp only [BilinearSystem.toStandard_N, BilinearSystem.toStandard_B, Matrix.mulVec,
            dotProduct, Fin.sum_univ_one, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mul_apply] at h1
          linear_combination h1
        exact hg_lhs.trans hg_rhs.symm
      · ext x i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [loewnerReducedSystem_h, BilinearSystem.toInputAffineSystem_h,
          BilinearSystem.toStandard_C, hW_lin, dotProduct, Fin.sum_univ_one]

/-- Non-squareness obstruction for Eq. (44), Eq. (46), and Remark 2 (`main.tex:531-589`):
for the asymmetric moment-matching tuples Eq. (38) (`Fin 1` left, `Fin κ` right) with
$\kappa \ge 2$, the $1 \times \kappa$ BLF pencil $-s\mathbb{L} + \mathbb{L}_s$ always has a
nonzero right kernel vector and therefore NEVER admits a left inverse over any field
$\mathbb{k}$. -/
theorem BilinearSystem.momentMatching_blf_pencil_nontrivial_ker
    [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam mu s : 𝕜) {κ : ℕ} (hκ : 2 ≤ κ) :
    let leftT := momentMatchingLeftTuple mu
    let rightT := momentMatchingRightTuple (κ := κ) lam
    let P : Matrix (Fin 1) (Fin κ) 𝕜 :=
      -(s • bil.loewnerMatrix leftT rightT) + bil.shiftedLoewnerMatrix leftT rightT
    (∃ v : Fin κ → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0) ∧
      ¬ ∃ Q : Matrix (Fin κ) (Fin 1) 𝕜, Q * P = 1 := by
  intro leftT rightT P
  let j₀ : Fin κ := ⟨0, by omega⟩
  let j₁ : Fin κ := ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    simp [j₀, j₁] at this
  have hker : ∃ v : Fin κ → 𝕜, v ≠ 0 ∧ P *ᵥ v = 0 := by
    by_cases ha : P 0 j₀ = 0
    · refine ⟨Pi.single j₀ (1 : 𝕜), ?_, ?_⟩
      · intro h0
        have := congrFun h0 j₀
        simp at this
      · ext i
        fin_cases i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, ha]
    · let v : Fin κ → 𝕜 := P 0 j₁ • Pi.single j₀ 1 - P 0 j₀ • Pi.single j₁ 1
      refine ⟨v, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 j₁
        simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hjne.symm, mul_zero, mul_one, zero_sub,
          neg_eq_zero] at h1
        exact ha h1
      · ext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
          Matrix.col_apply]
        ring
  refine ⟨hker, ?_⟩
  rintro ⟨Q, hQP⟩
  rcases hker with ⟨v, hv_ne, hPv⟩
  have h1 : (Q * P) *ᵥ v = v := by rw [hQP, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero] at h1
  exact hv_ne h1.symm

/-- Divided-difference identity for the bilinear resolvent chain (lines 592–602):
when $E = I$, $\mu I - A$ and $s I - A$ are nonsingular, and $s - \mu \ne 0$,
$C(\mu I - A)^{-1} (s I - A)^{-1} w = \frac{C(\mu I - A)^{-1} w - C(s I - A)^{-1} w}{s - \mu}$. -/
lemma BilinearSystem.resolvent_divided_diff [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) {mu s : 𝕜}
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det)
    (hs : IsUnit (s • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_ne : s - mu ≠ 0) (w : n → 𝕜) :
    (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
      ((s • (1 : Matrix n n 𝕜) - bil.A)⁻¹ *ᵥ w) =
      (s - mu)⁻¹ *
        (((bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ w) -
          ((bil.C ᵥ* (s • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ w)) := by
  set M_mu := mu • (1 : Matrix n n 𝕜) - bil.A
  set M_s := s • (1 : Matrix n n 𝕜) - bil.A
  have h_diff : M_s - M_mu = (s - mu) • (1 : Matrix n n 𝕜) := by
    dsimp [M_mu, M_s]
    rw [sub_sub_sub_cancel_right, ← sub_smul]
  have h_vec :
      (bil.C ᵥ* M_mu⁻¹) ⬝ᵥ w - (bil.C ᵥ* M_s⁻¹) ⬝ᵥ w =
        (s - mu) * ((bil.C ᵥ* M_mu⁻¹) ⬝ᵥ (M_s⁻¹ *ᵥ w)) := by
    have h1 : (bil.C ᵥ* M_mu⁻¹) ⬝ᵥ w = ((bil.C ᵥ* M_mu⁻¹) ᵥ* M_s) ⬝ᵥ (M_s⁻¹ *ᵥ w) := by
      rw [← Matrix.dotProduct_mulVec (bil.C ᵥ* M_mu⁻¹) M_s, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hs, Matrix.one_mulVec]
    have h2 : (bil.C ᵥ* M_s⁻¹) ⬝ᵥ w = ((bil.C ᵥ* M_mu⁻¹) ᵥ* M_mu) ⬝ᵥ (M_s⁻¹ *ᵥ w) := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hmu, Matrix.vecMul_one,
        Matrix.dotProduct_mulVec]
    rw [h1, h2, ← sub_dotProduct, ← Matrix.vecMul_sub, h_diff,
      Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
  rw [h_vec, ← mul_assoc, inv_mul_cancel₀ h_ne, one_mul]

/-- The repaired left Loewner power-series coefficients $\psi^l_k$ ($k \ge 1$) of a standard
bilinear system ($E = I$) are determined by the generalized transfer function values
$-(\lambda - \mu)^{-1} H_1(\mu)$ (for $k = 1$) and
$-((m+2)\lambda - \mu)^{-1} H_{m+2}(\mu, (m+1)\lambda, \dots, \lambda)$ (for $k = m + 2$). -/
theorem BilinearSystem.psiLeftCoeff_eq_gtf [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam mu : 𝕜) :
    bil.psiLeftCoeff lam 1 mu 1 1 =
      -(lam - mu)⁻¹ * bil.generalizedTransferFun [mu] ∧
      ∀ m : ℕ,
        bil.psiLeftCoeff lam 1 mu 1 (m + 2) =
          -(((m + 2 : ℕ) : 𝕜) * lam - mu)⁻¹ *
            bil.generalizedTransferFun (mu :: descendingMultiples lam (m + 1)) := by
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [BilinearSystem.psiLeftCoeff_one, mul_one, one_mul,
      BilinearSystem.generalizedTransferFun_singleton, BilinearSystem.resolvent_def, hE,
      Matrix.dotProduct_mulVec]
    ring
  · rw [BilinearSystem.psiLeftCoeff_succ_succ, mul_one, one_mul,
      ← bil.reachabilityVec_descendingMultiples_eq_phiCoeff hE lam (m + 1)]
    have h_obs :
        bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹ = bil.observabilityVec [mu] := by
      simp [BilinearSystem.resolvent_def, hE]
    rw [h_obs,
      bil.observabilityVec_dotProduct_N_reachabilityVec (List.cons_ne_nil _ _)
        (descendingMultiples_succ_ne_nil lam m),
      List.singleton_append]
    ring

/-- The right Loewner power-series coefficients $\psi^r_k$ ($k \ge 1$, matching Eq. (31)) of a
standard bilinear system ($E = I$) simplify via the resolvent divided-difference identity to
$+(\lambda - \mu)^{-1} H_1(\lambda)$ (for $k = 1$) and
$+((m+2)\lambda - \mu)^{-1} H_{m+2}((m+2)\lambda, \dots, \lambda)$ (for $k = m + 2$). -/
theorem BilinearSystem.psiRightCoeff_eq_gtf [Field 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam mu : 𝕜)
    (hmu : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_inv : ∀ k : ℕ, k ≠ 0 → IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_nonres : ∀ k : ℕ, k ≠ 0 → ((k : ℕ) : 𝕜) * lam - mu ≠ 0) :
    bil.psiRightCoeff lam 1 mu 1 1 =
      (lam - mu)⁻¹ * bil.generalizedTransferFun [lam] ∧
      ∀ m : ℕ,
        bil.psiRightCoeff lam 1 mu 1 (m + 2) =
          (((m + 2 : ℕ) : 𝕜) * lam - mu)⁻¹ *
            bil.generalizedTransferFun (descendingMultiples lam (m + 2)) := by
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [BilinearSystem.psiRightCoeff_def, BilinearSystem.phiCoeff_one, one_smul,
      bil.resolvent_divided_diff hmu (by simpa using h_inv 1 one_ne_zero)
        (by simpa using h_nonres 1 one_ne_zero),
      (bil.psiLeftCoeff_eq_gtf hE lam mu).1]
    simp only [BilinearSystem.generalizedTransferFun_singleton, BilinearSystem.resolvent_def, hE,
      Matrix.dotProduct_mulVec]
    ring
  · rw [BilinearSystem.psiRightCoeff_def, BilinearSystem.phiCoeff_succ_succ, one_smul,
      ← bil.reachabilityVec_descendingMultiples_eq_phiCoeff hE lam (m + 1),
      bil.resolvent_divided_diff hmu (h_inv (m + 2) (Nat.succ_ne_zero _))
        (h_nonres (m + 2) (Nat.succ_ne_zero _)),
      (bil.psiLeftCoeff_eq_gtf hE lam mu).2 m]
    have h_mu :
        (bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          (bil.N *ᵥ bil.reachabilityVec (descendingMultiples lam (m + 1))) =
          bil.generalizedTransferFun (mu :: descendingMultiples lam (m + 1)) := by
      have h_obs :
          bil.C ᵥ* (mu • (1 : Matrix n n 𝕜) - bil.A)⁻¹ = bil.observabilityVec [mu] := by
        simp [BilinearSystem.resolvent_def, hE]
      rw [h_obs,
        bil.observabilityVec_dotProduct_N_reachabilityVec (List.cons_ne_nil _ _)
          (descendingMultiples_succ_ne_nil lam m),
        List.singleton_append]
    have h_lam :
        (bil.C ᵥ* ((((m + 2 : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ
          (bil.N *ᵥ bil.reachabilityVec (descendingMultiples lam (m + 1))) =
          bil.generalizedTransferFun (descendingMultiples lam (m + 2)) := by
      rw [← Matrix.dotProduct_mulVec, BilinearSystem.generalizedTransferFun_def,
        descendingMultiples_succ_succ]
      cases hlist : descendingMultiples lam (m + 1) with
      | nil => exact (descendingMultiples_succ_ne_nil lam m hlist).elim
      | cons s rest =>
        rw [BilinearSystem.reachabilityVec_cons_cons, BilinearSystem.resolvent_def, hE]
    rw [h_mu, h_lam]
    ring

/-- Theorem 4 (`main.tex:574-602`, repaired for any square regular BLF realization with invertible
$E_{\mathrm{red}} = -\mathbb{L}$): let `leftTuples` and `rightTuples` be square ($\iota$-indexed)
prefix-closed and suffix-closed multi-tuple families containing $[\mu]$ on the left and
$[k\lambda, \dots, \lambda]$ for every $1 \le k \le \kappa$ on the right. Then the standard form
`red := (bil.blfReducedSystem leftTuples rightTuples).toStandard` derives all required generalized
transfer function interpolations directly from Lemma 1 (`blfReducedSystem_interpolates_gtf`) and is
$\kappa$-Loewner equivalent to `bil` at $(\lambda, 1, \mu, 1)$. -/
theorem BilinearSystem.blfReducedSystem_isKappaLoewnerEquivalent
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (bil : BilinearSystem 𝕜 n) (hE_bil : bil.E = 1)
    (leftTuples rightTuples : ι → List 𝕜)
    (h_pre : IsPrefixClosed leftTuples)
    (h_suf : IsSuffixClosed rightTuples)
    (lam mu : 𝕜) (κ : ℕ)
    (h_has_mu : ∃ i₀ : ι, leftTuples i₀ = [mu])
    (h_has_lam : ∀ k : ℕ, 1 ≤ k → k ≤ κ → ∃ j : ι, rightTuples j = descendingMultiples lam k)
    (h_bil_inv : ∀ s : 𝕜, (∃ j, s ∈ rightTuples j) ∨ (∃ i, s ∈ leftTuples i) →
      IsUnit (s • bil.E - bil.A).det)
    (h_blf_inv : ∀ s : 𝕜, (∃ j, s ∈ rightTuples j) ∨ (∃ i, s ∈ leftTuples i) →
      IsUnit (s • (bil.blfReducedSystem leftTuples rightTuples).E -
        (bil.blfReducedSystem leftTuples rightTuples).A).det)
    (hE_blf : IsUnit (bil.blfReducedSystem leftTuples rightTuples).E.det)
    (h_inv_bil : ∀ k : ℕ, k ≠ 0 → IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_inv_red : ∀ k : ℕ, k ≠ 0 →
      IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix ι ι 𝕜) -
        (bil.blfReducedSystem leftTuples rightTuples).toStandard.A).det)
    (h_nonres : ∀ k : ℕ, k ≠ 0 → ((k : ℕ) : 𝕜) * lam - mu ≠ 0)
    (h_rad_l_bil : 0 < (ofScalars 𝕜 (bil.psiLeftCoeff lam 1 mu 1)).radius)
    (h_rad_r_bil : 0 < (ofScalars 𝕜 (bil.psiRightCoeff lam 1 mu 1)).radius)
    (h_rad_l_red :
      0 < (ofScalars 𝕜
        ((bil.blfReducedSystem leftTuples rightTuples).toStandard.psiLeftCoeff lam 1 mu 1)).radius)
    (h_rad_r_red :
      0 < (ofScalars 𝕜
        ((bil.blfReducedSystem leftTuples rightTuples).toStandard.psiRightCoeff
          lam 1 mu 1)).radius) :
    let red := (bil.blfReducedSystem leftTuples rightTuples).toStandard
    AreKappaLoewnerEquivalentAt κ
      (fun z ↦ bil.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
      (fun z ↦ bil.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
      (fun z ↦ red.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
      (fun z ↦ red.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0) := by
  intro red
  set blf := bil.blfReducedSystem leftTuples rightTuples
  have hE_red : red.E = 1 := blf.toStandard_E
  obtain ⟨i₀, hi₀⟩ := h_has_mu
  have hmu_in : (∃ j, mu ∈ rightTuples j) ∨ (∃ i, mu ∈ leftTuples i) :=
    Or.inr ⟨i₀, by simp [hi₀]⟩
  have hmu_bil : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det := by
    simpa [hE_bil] using h_bil_inv mu hmu_in
  have hmu_red : IsUnit (mu • (1 : Matrix ι ι 𝕜) - red.A).det := by
    simpa [red, blf] using (blf.toStandard_pencil_det_isUnit hE_blf mu).mpr (h_blf_inv mu hmu_in)
  have h_lemma1 := bil.blfReducedSystem_interpolates_gtf leftTuples rightTuples
    h_pre h_suf
    (fun i s hs ↦ h_bil_inv s (Or.inr ⟨i, hs⟩))
    (fun j s hs ↦ h_bil_inv s (Or.inl ⟨j, hs⟩))
    (fun i s hs ↦ h_blf_inv s (Or.inr ⟨i, hs⟩))
    (fun j s hs ↦ h_blf_inv s (Or.inl ⟨j, hs⟩))
  have h_toStd_gtf : ∀ ts : List 𝕜,
      (∀ s ∈ ts, IsUnit (s • blf.E - blf.A).det) →
      red.generalizedTransferFun ts = blf.generalizedTransferFun ts := fun ts hts ↦
    blf.toStandard_generalizedTransferFun hE_blf hts
  have h_interp_mu : red.generalizedTransferFun [mu] = bil.generalizedTransferFun [mu] := by
    have h1 := h_toStd_gtf [mu] fun s hs ↦ by
      simp only [List.mem_singleton] at hs
      rw [hs]
      exact h_blf_inv mu hmu_in
    have h2 := h_lemma1.2.2.2.1 i₀
    rw [hi₀] at h2
    exact h1.trans h2
  have h_interp_lam : ∀ k : ℕ, 1 ≤ k → k ≤ κ →
      red.generalizedTransferFun (descendingMultiples lam k) =
        bil.generalizedTransferFun (descendingMultiples lam k) := by
    intro k hk1 hkκ
    obtain ⟨j, hj⟩ := h_has_lam k hk1 hkκ
    have h1 := h_toStd_gtf (descendingMultiples lam k) fun s hs ↦
      h_blf_inv s (Or.inl ⟨j, hj.symm ▸ hs⟩)
    have h2 := h_lemma1.2.2.1 j
    rw [hj] at h2
    exact h1.trans h2
  have h_interp_mixed : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ κ →
      red.generalizedTransferFun (mu :: descendingMultiples lam k) =
        bil.generalizedTransferFun (mu :: descendingMultiples lam k) := by
    intro k hk1 hkκ
    obtain ⟨j, hj⟩ := h_has_lam k hk1 (by omega)
    have h1 := h_toStd_gtf (mu :: descendingMultiples lam k) fun s hs ↦ by
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact h_blf_inv s hmu_in
      · exact h_blf_inv s (Or.inl ⟨j, hj.symm ▸ hs'⟩)
    have h2 := h_lemma1.2.2.2.2 i₀ j
    rw [hi₀, hj, List.singleton_append] at h2
    exact h1.trans h2
  have h_coeff : ∀ k ≤ κ,
      red.psiLeftCoeff lam 1 mu 1 k = bil.psiLeftCoeff lam 1 mu 1 k ∧
        red.psiRightCoeff lam 1 mu 1 k = bil.psiRightCoeff lam 1 mu 1 k := by
    intro k hk
    rcases k with _ | _ | m'
    · simp
    · have hl_bil := (bil.psiLeftCoeff_eq_gtf hE_bil lam mu).1
      have hl_red := (red.psiLeftCoeff_eq_gtf hE_red lam mu).1
      have hr_bil := (bil.psiRightCoeff_eq_gtf hE_bil lam mu hmu_bil h_inv_bil h_nonres).1
      have hr_red := (red.psiRightCoeff_eq_gtf hE_red lam mu hmu_red h_inv_red h_nonres).1
      have h_lam1 : red.generalizedTransferFun [lam] = bil.generalizedTransferFun [lam] := by
        simpa using h_interp_lam 1 le_rfl hk
      exact ⟨by rw [hl_red, hl_bil, h_interp_mu], by rw [hr_red, hr_bil, h_lam1]⟩
    · have hl_bil := (bil.psiLeftCoeff_eq_gtf hE_bil lam mu).2 m'
      have hl_red := (red.psiLeftCoeff_eq_gtf hE_red lam mu).2 m'
      have hr_bil := (bil.psiRightCoeff_eq_gtf hE_bil lam mu hmu_bil h_inv_bil h_nonres).2 m'
      have hr_red := (red.psiRightCoeff_eq_gtf hE_red lam mu hmu_red h_inv_red h_nonres).2 m'
      have h_mix := h_interp_mixed (m' + 1) (Nat.succ_pos _) hk
      have h_lam_m := h_interp_lam (m' + 2) (by omega) hk
      exact ⟨by rw [hl_red, hl_bil, h_mix], by rw [hr_red, hr_bil, h_lam_m]⟩
  have h_ana_l_bil : AnalyticAt 𝕜 (ofScalarsSum (E := 𝕜) (bil.psiLeftCoeff lam 1 mu 1)) 0 :=
    ((ofScalars 𝕜 (bil.psiLeftCoeff lam 1 mu 1)).hasFPowerSeriesOnBall h_rad_l_bil).analyticAt
  have h_ana_r_bil : AnalyticAt 𝕜 (ofScalarsSum (E := 𝕜) (bil.psiRightCoeff lam 1 mu 1)) 0 :=
    ((ofScalars 𝕜 (bil.psiRightCoeff lam 1 mu 1)).hasFPowerSeriesOnBall h_rad_r_bil).analyticAt
  have h_ana_l_red : AnalyticAt 𝕜 (ofScalarsSum (E := 𝕜) (red.psiLeftCoeff lam 1 mu 1)) 0 :=
    ((ofScalars 𝕜 (red.psiLeftCoeff lam 1 mu 1)).hasFPowerSeriesOnBall h_rad_l_red).analyticAt
  have h_ana_r_red : AnalyticAt 𝕜 (ofScalarsSum (E := 𝕜) (red.psiRightCoeff lam 1 mu 1)) 0 :=
    ((ofScalars 𝕜 (red.psiRightCoeff lam 1 mu 1)).hasFPowerSeriesOnBall h_rad_r_red).analyticAt
  rw [areKappaLoewnerEquivalentAt_iff]
  simp only [BilinearSystem.bilinearLeftLoewnerFun_def, BilinearSystem.bilinearRightLoewnerFun_def]
  refine ⟨h_ana_l_bil.contDiffAt, h_ana_r_bil.contDiffAt,
    h_ana_l_red.contDiffAt, h_ana_r_red.contDiffAt, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [iteratedDeriv_ofScalarsSum_zero _ h_rad_r_bil k,
      iteratedDeriv_ofScalarsSum_zero _ h_rad_r_red k, (h_coeff k hk).2]
  · rw [iteratedDeriv_ofScalarsSum_zero _ h_rad_l_bil k,
      iteratedDeriv_ofScalarsSum_zero _ h_rad_l_red k, (h_coeff k hk).1]

/-- Corollary of Theorem 4 for the literal square $\kappa = 1$ moment-matching BLF model built from
`momentMatchingLeftTuple mu` and `momentMatchingRightTuple (κ := 1) lam`: its standard form is
$1$-Loewner equivalent to `bil` at $(\lambda, 1, \mu, 1)$. -/
theorem BilinearSystem.momentMatching_kappa_one_blf_isKappaLoewnerEquivalent
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (hE_bil : bil.E = 1) (lam mu : 𝕜)
    (hmu_bil : IsUnit (mu • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_inv_bil : ∀ k : ℕ, k ≠ 0 → IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix n n 𝕜) - bil.A).det)
    (h_blf_lam : IsUnit (lam • (bil.blfReducedSystem (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple (κ := 1) lam)).E -
      (bil.blfReducedSystem (momentMatchingLeftTuple mu)
        (momentMatchingRightTuple (κ := 1) lam)).A).det)
    (h_blf_mu : IsUnit (mu • (bil.blfReducedSystem (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple (κ := 1) lam)).E -
      (bil.blfReducedSystem (momentMatchingLeftTuple mu)
        (momentMatchingRightTuple (κ := 1) lam)).A).det)
    (hE_blf : IsUnit (bil.blfReducedSystem (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple (κ := 1) lam)).E.det)
    (h_inv_red : ∀ k : ℕ, k ≠ 0 →
      IsUnit ((((k : ℕ) : 𝕜) * lam) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) -
        (bil.blfReducedSystem (momentMatchingLeftTuple mu)
          (momentMatchingRightTuple (κ := 1) lam)).toStandard.A).det)
    (h_nonres : ∀ k : ℕ, k ≠ 0 → ((k : ℕ) : 𝕜) * lam - mu ≠ 0)
    (h_rad_l_bil : 0 < (ofScalars 𝕜 (bil.psiLeftCoeff lam 1 mu 1)).radius)
    (h_rad_r_bil : 0 < (ofScalars 𝕜 (bil.psiRightCoeff lam 1 mu 1)).radius)
    (h_rad_l_red :
      0 < (ofScalars 𝕜
        ((bil.blfReducedSystem (momentMatchingLeftTuple mu)
          (momentMatchingRightTuple (κ := 1) lam)).toStandard.psiLeftCoeff lam 1 mu 1)).radius)
    (h_rad_r_red :
      0 < (ofScalars 𝕜
        ((bil.blfReducedSystem (momentMatchingLeftTuple mu)
          (momentMatchingRightTuple (κ := 1) lam)).toStandard.psiRightCoeff lam 1 mu 1)).radius) :
    let red := (bil.blfReducedSystem (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple (κ := 1) lam)).toStandard
    AreKappaLoewnerEquivalentAt 1
      (fun z ↦ bil.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
      (fun z ↦ bil.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
      (fun z ↦ red.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
      (fun z ↦ red.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0) :=
  bil.blfReducedSystem_isKappaLoewnerEquivalent hE_bil
    (momentMatchingLeftTuple mu) (momentMatchingRightTuple (κ := 1) lam)
    (isPrefixClosed_momentMatchingLeftTuple mu)
    (isSuffixClosed_momentMatchingRightTuple lam)
    lam mu 1 ⟨0, rfl⟩
    (fun k hk1 hk2 ↦ ⟨0, by
      have hk : k = 1 := by omega
      subst hk; rfl⟩)
    (fun s hs ↦ by
      rcases hs with ⟨j, hj⟩ | ⟨i, hi⟩
      · fin_cases j
        simp only [momentMatchingRightTuple_apply, Nat.zero_add,
          descendingMultiples_one, List.mem_singleton] at hj
        subst hj
        simpa [hE_bil] using h_inv_bil 1 one_ne_zero
      · simp only [momentMatchingLeftTuple_apply, List.mem_singleton] at hi
        subst hi
        simpa [hE_bil] using hmu_bil)
    (fun s hs ↦ by
      rcases hs with ⟨j, hj⟩ | ⟨i, hi⟩
      · fin_cases j
        simp only [momentMatchingRightTuple_apply, Nat.zero_add,
          descendingMultiples_one, List.mem_singleton] at hj
        subst hj
        exact h_blf_lam
      · simp only [momentMatchingLeftTuple_apply, List.mem_singleton] at hi
        subst hi
        exact h_blf_mu)
    hE_blf h_inv_bil h_inv_red h_nonres h_rad_l_bil h_rad_r_bil h_rad_l_red h_rad_r_red

end ConnectionToBLF

/-! ### Section 3.4: Extension to higher-order generators -/

section HigherOrderGenerators

variable {𝕜 : Type*}
variable {n ρ : Type*}

/-- Diagonal left signal generator of order $\rho$ with eigenvalues $\lambda_1, \dots, \lambda_\rho$
on the diagonal of $\Lambda$ and output row vector $R = [R_1, \dots, R_\rho]$ (Section 3.4,
line 606). -/
def diagonalLeftGenerator [Zero 𝕜] [DecidableEq ρ] (lam R_vec : ρ → 𝕜) :
    LeftGenerator 𝕜 ρ (Fin 1) where
  Λ := Matrix.diagonal lam
  R := Matrix.of fun _ i ↦ R_vec i

@[simp]
lemma diagonalLeftGenerator_Λ_mulVec [CommRing 𝕜] [Fintype ρ] [DecidableEq ρ]
    (lam R_vec : ρ → 𝕜) (ζ_r : ρ → 𝕜) (i : ρ) :
    ((diagonalLeftGenerator lam R_vec).Λ *ᵥ ζ_r) i = lam i * ζ_r i := by
  simp [diagonalLeftGenerator, Matrix.mulVec_diagonal]

@[simp]
lemma diagonalLeftGenerator_R_mulVec [CommRing 𝕜] [Fintype ρ] [DecidableEq ρ]
    (lam R_vec : ρ → 𝕜) (ζ_r : ρ → 𝕜) :
    (diagonalLeftGenerator lam R_vec).R *ᵥ ζ_r = fun _ ↦ ∑ i : ρ, R_vec i * ζ_r i := by
  ext j
  fin_cases j
  simp [diagonalLeftGenerator, Matrix.mulVec, dotProduct]

/-- Diagonal right signal generator of order $\rho$ with eigenvalues $\mu_1, \dots, \mu_\rho$ on
the diagonal of $M$ and input column vector $L = [L_1, \dots, L_\rho]^T$ (Section 3.4, line 606). -/
def diagonalRightGenerator [Zero 𝕜] [DecidableEq ρ] (mu L_vec : ρ → 𝕜) :
    RightGenerator 𝕜 ρ (Fin 1) where
  M := Matrix.diagonal mu
  L := Matrix.of fun i _ ↦ L_vec i

@[simp]
lemma diagonalRightGenerator_M_mulVec [CommRing 𝕜] [Fintype ρ] [DecidableEq ρ]
    (mu L_vec : ρ → 𝕜) (y : ρ → 𝕜) (i : ρ) :
    ((diagonalRightGenerator mu L_vec).M *ᵥ y) i = mu i * y i := by
  simp [diagonalRightGenerator, Matrix.mulVec_diagonal]

@[simp]
lemma diagonalRightGenerator_L_mulVec [CommRing 𝕜] [DecidableEq ρ]
    (mu L_vec : ρ → 𝕜) (u : Fin 1 → 𝕜) (i : ρ) :
    ((diagonalRightGenerator mu L_vec).L *ᵥ u) i = L_vec i * u 0 := by
  simp [diagonalRightGenerator, Matrix.mulVec, dotProduct]

/-- The $i$-th column $X^{(i)}(\zeta_{r,i}) = \sum_{k=1}^\infty \Phi_k^{(i)} \zeta_{r,i}^k$ of the
higher-order controllability ansatz (Eqs. (48)–(50)). -/
noncomputable def BilinearSystem.multiControllabilityColumn [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_vec : ρ → 𝕜) (i : ρ) (z : Fin 1 → 𝕜) : n → 𝕜 :=
  bil.controllabilitySeries (lam i) (R_vec i) z

lemma BilinearSystem.multiControllabilityColumn_def [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_vec : ρ → 𝕜) (i : ρ) (z : Fin 1 → 𝕜) :
    bil.multiControllabilityColumn lam R_vec i z =
      bil.controllabilitySeries (lam i) (R_vec i) z := by
  rfl

/-- Valid 1D columnwise part of Theorem 5 (lines 630–631): each individual column
$X^{(i)}(\zeta_{r,i})$ solves the 1D tangential generalized controllability PDE for the $i$-th
generator pair $(\lambda_i, R_i)$. Note that for $\rho \ge 2$ and $N \ne 0$, the multi-generator
PDE claim of Theorem 5 is irreparably false; see `theorem5_decoupled_controllability_disproof` in
`Counterexamples.lean`. -/
theorem BilinearSystem.multiControllabilityColumn_solves_pde
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_vec : ρ → 𝕜) (i : ρ)
    (h_inv : ∀ k : ℕ, k ≠ 0 → IsUnit ((((k : ℕ) : 𝕜) * lam i) • (1 : Matrix n n 𝕜) - bil.A).det)
    {U : Set (Fin 1 → 𝕜)}
    (hU : ∀ z ∈ U, ∀ x : n,
      ‖z 0‖ₑ < (ofScalars 𝕜 (fun k ↦ bil.phiCoeff (lam i) (R_vec i) k x)).radius) :
    SolvesControllabilityPDE bil.toInputAffineSystem (scalarLeftGenerator (lam i) (R_vec i))
      (bil.multiControllabilityColumn lam R_vec i) U :=
  bil.controllabilitySeries_solves_pde (lam i) (R_vec i) h_inv hU

/-- The higher-order tangential observability function
$Y(x) = [Y^{(1)}(x), \dots, Y^{(\rho)}(x)]^T : \mathbb{k}^n \to \mathbb{k}^\rho$ with
$Y^{(i)}(x) = L_i C(\mu_i I - A)^{-1} x$ (Eq. (51)). -/
noncomputable def BilinearSystem.multiObservabilityFun [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_vec : ρ → 𝕜) (x : n → 𝕜) : ρ → 𝕜 :=
  fun i ↦ bil.observabilityLinear (mu i) (L_vec i) x 0

lemma BilinearSystem.multiObservabilityFun_def [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_vec : ρ → 𝕜) (x : n → 𝕜) :
    bil.multiObservabilityFun mu L_vec x =
      fun i ↦ bil.observabilityLinear (mu i) (L_vec i) x 0 := by
  rfl

@[simp]
lemma BilinearSystem.multiObservabilityFun_apply [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (mu L_vec : ρ → 𝕜) (x : n → 𝕜) (i : ρ) :
    bil.multiObservabilityFun mu L_vec x i =
      L_vec i * ((bil.C ᵥ* (mu i • (1 : Matrix n n 𝕜) - bil.A)⁻¹) ⬝ᵥ x) := by
  simp [BilinearSystem.multiObservabilityFun_def]

/-- Theorem 6 (Eq. (51), lines 635–649): when $\mu_i I - A$ is
nonsingular for every $i \in \rho$, the higher-order tangential observability function
$Y(x) = [Y^{(1)}(x), \dots, Y^{(\rho)}(x)]^T$ solves the tangential generalized observability PDE
(Eq. (5)) on the entire state space $\mathbb{k}^n$. -/
theorem BilinearSystem.multiObservabilityFun_solves_pde
    [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n] [Fintype ρ] [DecidableEq ρ]
    (bil : BilinearSystem 𝕜 n) (mu L_vec : ρ → 𝕜)
    (hmu : ∀ i : ρ, IsUnit (mu i • (1 : Matrix n n 𝕜) - bil.A).det) :
    SolvesObservabilityPDE bil.toInputAffineSystem (diagonalRightGenerator mu L_vec)
      (bil.multiObservabilityFun mu L_vec) Set.univ := by
  rw [solvesObservabilityPDE_iff]
  refine ⟨by ext i; simp, fun x _ ↦ ?_⟩
  have hfd_each : ∀ i : ρ,
      HasFDerivAt (fun y : n → 𝕜 ↦ bil.multiObservabilityFun mu L_vec y i)
        (∑ j : n, (L_vec i * (bil.C ᵥ* (mu i • (1 : Matrix n n 𝕜) - bil.A)⁻¹) j) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ 𝕜) j) x := by
    intro i
    have h1 := hasFDerivAt_pi.mp (bil.hasFDerivAt_observabilityLinear (mu i) (L_vec i) x) 0
    simpa [BilinearSystem.multiObservabilityFun_def] using h1
  have hfd := hasFDerivAt_pi.mpr hfd_each
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  ext i
  have h_one := (solvesObservabilityPDE_iff _ _ _ _).mp
    (bil.observabilityLinear_solves_pde (mu i) (L_vec i) (hmu i))
  have h_eq := congrFun (h_one.2 x (Set.mem_univ x)).2 0
  rw [(bil.hasFDerivAt_observabilityLinear (mu i) (L_vec i) x).fderiv] at h_eq
  simpa [BilinearSystem.multiObservabilityFun_apply, diagonalRightGenerator_M_mulVec,
    diagonalRightGenerator_L_mulVec] using h_eq

/-- Multi-generator left interpolation tuples $\boldsymbol{\mu}^{(i)} = \{\mu_i\}$ in Eq. (53). -/
def multiMomentMatchingLeftTuple (mu : ρ → 𝕜) (i : ρ) : List 𝕜 :=
  [mu i]

@[simp]
lemma multiMomentMatchingLeftTuple_apply (mu : ρ → 𝕜) (i : ρ) :
    multiMomentMatchingLeftTuple mu i = [mu i] := by
  rfl

/-- Multi-generator right interpolation tuples
$\boldsymbol{\lambda}^{(i)}_k = \{(k+1)\lambda_i, \dots, 2\lambda_i, \lambda_i\}$ indexed by
$(i, k) \in \rho \times \mathrm{Fin}\ \kappa$ in Eq. (53). -/
def multiMomentMatchingRightTuple [Semiring 𝕜] (lam : ρ → 𝕜) {κ : ℕ} (ik : ρ × Fin κ) : List 𝕜 :=
  descendingMultiples (lam ik.1) (ik.2.1 + 1)

/-- The block-diagonal monomial matrix
$\mathbf{w}(\zeta_r) = \mathrm{diag}(\mathbf{v}(\zeta_{r,1}), \dots, \mathbf{v}(\zeta_{r,\rho})) \in
\mathbb{k}^{(\rho \times \mathrm{Fin}\ \kappa) \times \rho}$ in Eq. (54)
(`\label{eq:loewner_functions_BLF_gen}`, lines 678–687). -/
def blockMonomialMatrix [Semiring 𝕜] [DecidableEq ρ] {κ : ℕ} (ζ_r : ρ → 𝕜) :
    Matrix (ρ × Fin κ) ρ 𝕜 :=
  Matrix.of fun ik j ↦ if ik.1 = j then (ζ_r j) ^ (ik.2.1 + 1) else 0

@[simp]
lemma blockMonomialMatrix_apply [Semiring 𝕜] [DecidableEq ρ] {κ : ℕ}
    (ζ_r : ρ → 𝕜) (ik : ρ × Fin κ) (j : ρ) :
    blockMonomialMatrix ζ_r ik j = if ik.1 = j then (ζ_r j) ^ (ik.2.1 + 1) else 0 := by
  rfl

/-- The $n \times \rho$ matrix of order-$\kappa$ truncated controllability columns
$\hat{X}(\zeta_r) = [\hat{X}^{(1)}(\zeta_{r,1}) \ \dots \ \hat{X}^{(\rho)}(\zeta_{r,\rho})]$ in
Eqs. (48) and (52). -/
noncomputable def BilinearSystem.multiControllabilityTruncMatrix [CommRing 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_vec : ρ → 𝕜) (κ : ℕ) (ζ_r : ρ → 𝕜) : Matrix n ρ 𝕜 :=
  Matrix.of fun x j ↦ bil.controllabilityTrunc (lam j) (R_vec j) κ (fun _ ↦ ζ_r j) x

@[simp]
lemma BilinearSystem.multiControllabilityTruncMatrix_apply [CommRing 𝕜]
    [Fintype n] [DecidableEq n]
    (bil : BilinearSystem 𝕜 n) (lam R_vec : ρ → 𝕜) (κ : ℕ) (ζ_r : ρ → 𝕜) (x : n) (j : ρ) :
    bil.multiControllabilityTruncMatrix lam R_vec κ ζ_r x j =
      bil.controllabilityTrunc (lam j) (R_vec j) κ (fun _ ↦ ζ_r j) x := by
  rfl

/-- Repaired Equation (54) (`\label{eq:loewner_functions_BLF_gen}`, lines 668–687): for $E = I$ and
$R_i = 1$, the multi-generator truncated controllability matrix factors as
$\hat{X}(\zeta_r) = \mathcal{R} \mathbf{w}(\zeta_r)$, and the corresponding block Loewner matrices
satisfy $-\mathcal{O} \hat{X}(\zeta_r) = +\mathbb{L} \mathbf{w}(\zeta_r)$,
$\mathcal{O} N \hat{X}(\zeta_r) = \mathbf{T} \mathbf{w}(\zeta_r)$,
$C \hat{X}(\zeta_r) = \mathbf{W} \mathbf{w}(\zeta_r)$, and
$-\mathcal{O} A \hat{X}(\zeta_r) = +\mathbb{L}_s \mathbf{w}(\zeta_r)$ (repairing the printed signs
$-\mathbb{L}\mathbf{w}$ and $-\mathbb{L}_s\mathbf{w}$ in `main.tex:670, 673`, and noting that
$\mathbf{V} \in \mathbb{k}^\rho$ has vector shape while $\mathbf{T}\mathbf{w} \in
\mathbb{k}^{\rho \times \rho}$). -/
theorem BilinearSystem.multiGenerator_blf_identities
    [CommRing 𝕜] [Fintype n] [DecidableEq n] [Fintype ρ] [DecidableEq ρ]
    (bil : BilinearSystem 𝕜 n) (hE : bil.E = 1) (lam mu : ρ → 𝕜) (κ : ℕ) (ζ_r : ρ → 𝕜) :
    let leftT := multiMomentMatchingLeftTuple mu
    let rightT := multiMomentMatchingRightTuple (κ := κ) lam
    let X_mat := bil.multiControllabilityTruncMatrix lam (fun _ ↦ 1) κ ζ_r
    let w := blockMonomialMatrix (κ := κ) ζ_r
    X_mat = bil.reachabilityMatrix rightT * w ∧
      -(bil.observabilityMatrix leftT * X_mat) = bil.loewnerMatrix leftT rightT * w ∧
      bil.observabilityMatrix leftT * bil.N * X_mat = bil.blfT leftT rightT * w ∧
      bil.C ᵥ* X_mat = bil.blfW rightT ᵥ* w ∧
      -(bil.observabilityMatrix leftT * bil.A * X_mat) =
        bil.shiftedLoewnerMatrix leftT rightT * w := by
  intro leftT rightT X_mat w
  have hX : X_mat = bil.reachabilityMatrix rightT * w := by
    ext x j
    simp only [X_mat, w, rightT, BilinearSystem.multiControllabilityTruncMatrix,
      Matrix.of_apply, Matrix.mul_apply, BilinearSystem.reachabilityMatrix_apply,
      multiMomentMatchingRightTuple, blockMonomialMatrix_apply,
      bil.reachabilityVec_descendingMultiples_eq_phiCoeff hE]
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 := congrFun (bil.controllabilityTrunc_eq_reachabilityMatrix_mulVec hE (lam j) κ
      (fun _ ↦ ζ_r j)) x
    simpa [Matrix.mulVec, dotProduct,
      bil.reachabilityVec_descendingMultiples_eq_phiCoeff hE] using h1
  refine ⟨hX, ?_, ?_, ?_, ?_⟩
  · simp only [hX, BilinearSystem.loewnerMatrix_def, hE, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_assoc]
  · simp only [hX, BilinearSystem.blfT_def, Matrix.mul_assoc]
  · rw [hX, BilinearSystem.blfW_def, Matrix.vecMul_vecMul]
  · simp only [hX, BilinearSystem.shiftedLoewnerMatrix_def, Matrix.neg_mul, Matrix.mul_assoc]

end HigherOrderGenerators

end Papers.arxiv_2311_06125
