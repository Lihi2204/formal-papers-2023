module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PeanoDissipative
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Fractional Matrix Powers, Signed Powers, and Lyapunov Flow Convergence on `V → ℝ`

This module develops the real-analytic, matrix-spectral, and ordinary differential equation
machinery underlying the combinatorial Calabi flow, fractional combinatorial Calabi flow, and
combinatorial $p$-th Calabi flow for generalized hyperbolic circle packings in Lean with standard
axioms:

1. **Positive-definite symmetric real matrix fractional powers (`M ^ s`)**:
   Using the continuous functional calculus and matrix logarithm/exponential theory from
   `TauCeti.Analysis.Matrix.Exponential.Log`, we prove positive definiteness (`posDef_rpow`),
   symmetry (`isSymm_rpow`), special exponents (`rpow_zero_of_posDef`, `rpow_one_of_posDef`),
   multiplicative power identities (`mul_rpow_eq_rpow_add_one`, `rpow_mul_eq_rpow_add_one`),
   explicit orthogonal eigenvalue diagonalization (`exists_orthogonal_diag_rpow`), $C^\infty$
   smoothness of fractional matrix entries and matrix-vector products (`contDiff_matrix_rpow`,
   `contDiff_matrix_rpow_apply`, `contDiff_matrix_rpow_mulVec`), and uniform positive quadratic
   lower bounds on compact sets (`exists_pos_dotProduct_mulVec_ge_on_compact`).
2. **Signed power nonlinearity (`signedPow p x = |x| ^ (p - 2) * x`)**:
   Basic algebraic identities, continuity for $p > 1$ (`continuous_signedPow`), and $C^1$
   regularity for $p \ge 2$ (`contDiff_signedPow_of_two_le`), governing the discrete $p$-Laplace
   operator.
3. **Autonomous finite-dimensional flows, Lyapunov invariance, and convergence on `V → ℝ`**:
   We define global $[0, \infty)$ solutions (`IsGlobalFlowSol`) and exponential convergence in
   squared Euclidean error (`ConvergesExponentially`), establish Mean Value Theorem asymptotic
   stationarity (`exists_seq_deriv_tendsto_zero`, `apply_limit_eq_zero_of_isGlobalFlowSol_tendsto`),
   prove Lyapunov energy monotonicity (`lyapunov_antitoneOn_of_isGlobalFlowSol`), global existence
   and uniqueness for $C^1$ fields with compact Lyapunov sublevel sets
   (`existsUnique_isGlobalFlowSol_of_contDiff_lyapunov`), global Cauchy–Peano existence by uniform
   time-stepping for continuous fields with compact Lyapunov sublevel sets
   (`exists_isGlobalFlowSol_of_continuous_lyapunov`), the Lin–Zhang strict-Lyapunov global
   convergence criterion (`tendsto_of_isGlobalFlowSol_strict_lyapunov`), and exponential
   convergence from combinatorial Calabi energy decay
   (`convergesExponentially_of_calabiEnergy_decay`).

## Main declarations

* `Papers.arxiv_2309_08901.posDef_rpow`, `Papers.arxiv_2309_08901.isSymm_rpow`:
  positive definiteness and symmetry of `M ^ s` for positive-definite `M : Matrix V V ℝ`.
* `Papers.arxiv_2309_08901.rpow_zero_of_posDef`, `Papers.arxiv_2309_08901.rpow_one_of_posDef`,
  `Papers.arxiv_2309_08901.mul_rpow_eq_rpow_add_one`,
  `Papers.arxiv_2309_08901.rpow_mul_eq_rpow_add_one`: special exponents and product rules.
* `Papers.arxiv_2309_08901.exists_orthogonal_diag_rpow`: orthogonal spectral diagonalization of
  `M` and `M ^ s` simultaneously with strictly positive eigenvalues.
* `Papers.arxiv_2309_08901.contDiff_matrix_rpow`,
  `Papers.arxiv_2309_08901.contDiff_matrix_rpow_apply`,
  `Papers.arxiv_2309_08901.contDiff_matrix_rpow_mulVec`: $C^\infty$ smoothness of `M K ^ s`
  and `(M K ^ s) *ᵥ g K` on `V → ℝ`.
* `Papers.arxiv_2309_08901.exists_pos_dotProduct_mulVec_ge_on_compact`: uniform Rayleigh lower
  bound `lam₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M K *ᵥ x)` over compact parameter sets.
* `Papers.arxiv_2309_08901.signedPow`, `Papers.arxiv_2309_08901.continuous_signedPow`,
  `Papers.arxiv_2309_08901.contDiff_signedPow_of_two_le`: signed power nonlinearity for the
  discrete $p$-Laplacian.
* `Papers.arxiv_2309_08901.IsGlobalFlowSol`,
  `Papers.arxiv_2309_08901.ConvergesExponentially`: global forward flow solutions and
  exponential convergence on `V → ℝ`.
* `Papers.arxiv_2309_08901.exists_seq_deriv_tendsto_zero`,
  `Papers.arxiv_2309_08901.apply_limit_eq_zero_of_isGlobalFlowSol_tendsto`: unit-interval Mean
  Value Theorem sequence extraction and equilibrium stationarity of convergent trajectories.
* `Papers.arxiv_2309_08901.lyapunov_antitoneOn_of_isGlobalFlowSol`,
  `Papers.arxiv_2309_08901.existsUnique_isGlobalFlowSol_of_contDiff_lyapunov`,
  `Papers.arxiv_2309_08901.exists_isGlobalFlowSol_of_continuous_lyapunov`: Lyapunov energy decay,
  $C^1$ global existence and uniqueness, and continuous Cauchy–Peano global existence.
* `Papers.arxiv_2309_08901.tendsto_of_isGlobalFlowSol_strict_lyapunov`,
  `Papers.arxiv_2309_08901.convergesExponentially_of_calabiEnergy_decay`: Lin–Zhang global
  convergence and Calabi-energy exponential convergence.

## Source correspondence

* `paper_0915.tex`, Section 1.3 (`\label{Eq: fractional Laplace}`, Definitions 1.2–1.5):
  fractional matrix power spectral representation
  and discrete $p$-Laplace signed power nonlinearity.
* `paper_0915.tex`, Section 3 (`\label{Thm: main 2}`, Remark 3.3): Mean Value Theorem
  stationarity on
  `(n, n + 1)`, compact Lyapunov sublevel global existence, Calabi-energy exponential decay, and
  Lin–Zhang subsequence/ball contradiction convergence argument.

## Formalization Notes

None in the analytical and matrix-spectral infrastructure of this module.
-/

@[expose] public section

open Filter Function Matrix Metric Real Set Topology
open scoped ContDiff MatrixOrder NNReal

namespace Papers.arxiv_2309_08901

/-! ### 1. Positive-Definite Symmetric Real Matrix Fractional Powers and Spectral Bounds -/

section MatrixRpow

/-- For a positive-definite real matrix `M` and any real exponent `s`, the continuous functional
calculus fractional power `M ^ s` is positive definite. -/
theorem posDef_rpow {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (s : ℝ) : (M ^ s).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  rw [hM.rpow_eq_exp_smul_cfc_log s]
  have hlog : (cfc Real.log M).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)
  have hsmul : (s • cfc Real.log M).IsHermitian := by
    simpa [Matrix.IsHermitian] using congrArg (s • ·) hlog.eq
  exact hsmul.posDef_exp

/-- For a positive-definite real matrix `M` and any real exponent `s`, `M ^ s` is symmetric. -/
theorem isSymm_rpow {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (s : ℝ) : (M ^ s).IsSymm :=
  (posDef_rpow hM s).isHermitian.isSymm

/-- Zeroth real power of a positive-definite real matrix is the identity matrix. -/
@[simp, grind =]
theorem rpow_zero_of_posDef {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) : M ^ (0 : ℝ) = 1 :=
  CFC.rpow_zero M hM.posSemidef.nonneg

/-- First real power of a positive-definite real matrix is the matrix itself. -/
@[simp, grind =]
theorem rpow_one_of_posDef {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) : M ^ (1 : ℝ) = M :=
  CFC.rpow_one M hM.posSemidef.nonneg

/-- Left multiplication of `M ^ s` by `M` shifts the exponent by `1`. -/
theorem mul_rpow_eq_rpow_add_one {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (s : ℝ) : M * (M ^ s) = M ^ (1 + s) := by
  rw [CFC.rpow_add hM.isUnit, rpow_one_of_posDef hM]

/-- Right multiplication of `M ^ s` by `M` shifts the exponent by `1`. -/
theorem rpow_mul_eq_rpow_add_one {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (s : ℝ) : (M ^ s) * M = M ^ (s + 1) := by
  rw [CFC.rpow_add hM.isUnit, rpow_one_of_posDef hM]

/-- Simultaneous orthogonal diagonalization of a positive-definite real matrix `M` and its real
power `M ^ s`: there exist an orthogonal matrix `Q` and strictly positive eigenvalues `lam` such
that `M = Qᵀ * diagonal lam * Q` and `M ^ s = Qᵀ * diagonal (fun i ↦ lam i ^ s) * Q`. -/
theorem exists_orthogonal_diag_rpow {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (s : ℝ) :
    ∃ Q : Matrix V V ℝ, ∃ lam : V → ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (∀ i, 0 < lam i) ∧
      M = Qᵀ * Matrix.diagonal lam * Q ∧
      M ^ s = Qᵀ * Matrix.diagonal (fun i ↦ lam i ^ s) * Q := by
  let hH := hM.isHermitian
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let Q : Matrix V V ℝ := Uᵀ
  let lam : V → ℝ := hH.eigenvalues
  have hUstar_eq : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQtQ : Qᵀ * Q = 1 := by
    dsimp [Q]; rw [Matrix.transpose_transpose, ← hUstar_eq]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    dsimp [Q]; rw [Matrix.transpose_transpose, ← hUstar_eq]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hM_eq : M = Qᵀ * Matrix.diagonal lam * Q := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change M = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U at hspec
    rw [hUstar_eq] at hspec; simpa [Q, Function.comp_def] using hspec
  have hMs_eq : M ^ s = Qᵀ * Matrix.diagonal (fun i ↦ lam i ^ s) * Q := by
    rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, hH.cfc_eq]
    unfold Matrix.IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]
    change U * Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ x ^ s) ∘ lam) * star U =
      Qᵀ * Matrix.diagonal (fun i ↦ lam i ^ s) * Q
    rw [hUstar_eq]; simp [Q, Function.comp_def]
  exact ⟨Q, lam, hQtQ, hQQt, fun i ↦ hM.eigenvalues_pos i, hM_eq, hMs_eq⟩

/-- Every matrix entry `(i, j)` of the fractional power `K ↦ (M K) ^ s` is $C^\infty$ on `V → ℝ`
whenever `M` has $C^\infty$ entries and `M K` is positive definite for every `K`. -/
theorem contDiff_matrix_rpow_apply {V : Type*} [Fintype V] [DecidableEq V]
    {M : (V → ℝ) → Matrix V V ℝ} (hM : ContDiff ℝ ⊤ (fun K i j ↦ M K i j))
    (hpos : ∀ K, (M K).PosDef) (s : ℝ) (i j : V) :
    ContDiff ℝ ⊤ (fun K ↦ (M K ^ s) i j) := by
  open scoped Matrix.Norms.L2Operator in
  let toMatCLM : (V → V → ℝ) →L[ℝ] Matrix V V ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrpow_l2 : ContDiff ℝ ⊤ (fun K ↦ (M K) ^ s) :=
    (Matrix.contDiffOn_rpow (𝕜 := ℝ) (n := V) s (k := ⊤)).comp_contDiff
      (toMatCLM.contDiff.comp hM) hpos
  let evalCLM : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun A ↦ by
        change ‖A i j‖ ≤ 1 * ‖A‖
        simpa only [one_mul] using Matrix.norm_apply_le_l2_opNorm A i j
  exact evalCLM.contDiff.comp hrpow_l2

/-- If `M : (V → ℝ) → Matrix V V ℝ` has $C^\infty$ entries with `(M K).PosDef` everywhere and
`g : (V → ℝ) → (V → ℝ)` is $C^\infty$, then `K ↦ (M K ^ s) *ᵥ g K` is $C^\infty$ on `V → ℝ`
(with its standard `Pi` norm). -/
theorem contDiff_matrix_rpow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {M : (V → ℝ) → Matrix V V ℝ} {g : (V → ℝ) → (V → ℝ)}
    (hM : ContDiff ℝ ⊤ (fun K i j ↦ M K i j)) (hpos : ∀ K, (M K).PosDef)
    (hg : ContDiff ℝ ⊤ g) (s : ℝ) :
    ContDiff ℝ ⊤ (fun K ↦ (M K ^ s) *ᵥ g K) := by
  rw [contDiff_pi]; intro i
  change ContDiff ℝ ⊤ (fun K ↦ ∑ j : V, (M K ^ s) i j * g K j)
  exact ContDiff.sum fun j _ ↦
    (contDiff_matrix_rpow_apply hM hpos s i j).mul ((contDiff_apply ℝ (fun _ : V ↦ ℝ) j).comp hg)

open scoped Matrix.Norms.L2Operator in
/-- Under the scoped Euclidean operator norm on `Matrix V V ℝ`, if `M : (V → ℝ) → Matrix V V ℝ` is
$C^\infty$ and `(M K).PosDef` holds everywhere, then `K ↦ (M K) ^ s` is $C^\infty$. -/
theorem contDiff_matrix_rpow {V : Type*} [Fintype V] [DecidableEq V]
    {M : (V → ℝ) → Matrix V V ℝ} (hcont : ContDiff ℝ ⊤ M) (hpos : ∀ K, (M K).PosDef) (s : ℝ) :
    ContDiff ℝ ⊤ (fun K ↦ (M K) ^ s) :=
  (Matrix.contDiffOn_rpow (𝕜 := ℝ) (n := V) s (k := ⊤)).comp_contDiff hcont hpos

/-- Uniform quadratic lower bound for a continuous family of positive-definite real matrices over
a compact parameter set `S ⊆ (V → ℝ)`. -/
theorem exists_pos_dotProduct_mulVec_ge_on_compact {V : Type*} [Fintype V]
    {S : Set (V → ℝ)} (hS : IsCompact S) {M : (V → ℝ) → Matrix V V ℝ}
    (hcont : Continuous (fun K i j ↦ M K i j)) (hpos : ∀ K ∈ S, (M K).PosDef) :
    ∃ lam₀ > 0, ∀ K ∈ S, ∀ x : V → ℝ, lam₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M K *ᵥ x) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, zero_lt_one, fun _ hK ↦ False.elim hK⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, zero_lt_one, fun _ _ x ↦ by simp [Subsingleton.elim x 0]⟩
  classical
  let U : Set (V → ℝ) := {u : V → ℝ | u ⬝ᵥ u = 1}
  have hU_closed : IsClosed U :=
    isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  have hU_bdd : Bornology.IsBounded U := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun u hu ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    have hsq : u i ^ 2 ≤ ∑ j : V, u j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
    have hsum1 : ∑ j : V, u j ^ 2 = 1 := by change u ⬝ᵥ u = 1 at hu; simpa [dotProduct, sq] using hu
    rw [hsum1] at hsq; rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  have hU_compact : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  have hU_ne : U.Nonempty := ⟨Pi.single (Classical.arbitrary V) 1, by
    change Pi.single _ 1 ⬝ᵥ Pi.single _ 1 = (1 : ℝ); simp⟩
  let q : (V → ℝ) × (V → ℝ) → ℝ := fun p ↦ ∑ i : V, ∑ j : V, p.2 i * M p.1 i j * p.2 j
  have hq_eq : ∀ K u, q (K, u) = u ⬝ᵥ (M K *ᵥ u) := fun K u ↦ by
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_cont : Continuous q := by fun_prop
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    (hS.prod hU_compact).exists_isMinOn (hSne.prod hU_ne) hq_cont.continuousOn
  have hp₀_ne : p₀.2 ≠ 0 := fun h0 ↦ by have h1 : p₀.2 ⬝ᵥ p₀.2 = 1 := hp₀_mem.2; simp [h0] at h1
  have hlam_pos : 0 < q p₀ := by
    rw [show p₀ = (p₀.1, p₀.2) from rfl, hq_eq]
    simpa using (hpos p₀.1 hp₀_mem.1).dotProduct_mulVec_pos hp₀_ne
  refine ⟨q p₀, hlam_pos, fun K hK x ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx0
    have hxx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    let r : ℝ := Real.sqrt (x ⬝ᵥ x)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hxx_pos
    have hr_sq : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hxx_pos.le
    let u : V → ℝ := r⁻¹ • x
    have hu_mem : u ∈ U := by
      change u ⬝ᵥ u = 1
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hr_sq]; field_simp [hr_pos.ne']
    have hmin_u : q p₀ ≤ u ⬝ᵥ (M K *ᵥ u) := hq_eq K u ▸ hp₀_min ⟨hK, hu_mem⟩
    have hscale : u ⬝ᵥ (M K *ᵥ u) = (r * r)⁻¹ * (x ⬝ᵥ (M K *ᵥ x)) := by
      simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        _root_.mul_inv_rev]
      ring
    rw [hscale, hr_sq] at hmin_u
    linarith [(le_inv_mul_iff₀ hxx_pos).mp hmin_u]

end MatrixRpow

/-! ### 2. Signed Power Nonlinearity for the Discrete $p$-Laplacian -/

section SignedPow

/-- The signed power function `|x| ^ (p - 2) * x` appearing in the discrete $p$-Laplace operator
for $p > 1$. -/
noncomputable def signedPow (p x : ℝ) : ℝ := |x| ^ (p - 2) * x

/-- Defining formula of `signedPow`. -/
theorem signedPow_def (p x : ℝ) : signedPow p x = |x| ^ (p - 2) * x := rfl

/-- `signedPow p 0 = 0` for every exponent `p : ℝ`. -/
@[simp, grind =]
theorem signedPow_zero (p : ℝ) : signedPow p 0 = 0 := by simp [signedPow]

/-- At `p = 2`, `signedPow 2` is the identity map on `ℝ`. -/
@[simp, grind =]
theorem signedPow_two (x : ℝ) : signedPow 2 x = x := by simp [signedPow]

/-- `signedPow p` is odd (`signedPow p (-x) = -signedPow p x`). -/
theorem signedPow_neg (p x : ℝ) : signedPow p (-x) = -signedPow p x := by simp [signedPow]

/-- For `1 < p`, `x * signedPow p x = |x| ^ p`. -/
theorem mul_signedPow_eq_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    x * signedPow p x = |x| ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul, abs_zero, Real.zero_rpow (by linarith)]
  · have habs : 0 < |x| := abs_pos.mpr hx
    calc
      x * signedPow p x = |x| ^ (p - 2) * (x ^ 2) := by rw [signedPow]; ring
      _ = |x| ^ (p - 2) * |x| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
      _ = |x| ^ (p - 2 + 2) := (Real.rpow_add habs (p - 2) 2).symm
      _ = |x| ^ p := by ring_nf

/-- Commuted form `signedPow p x * x = |x| ^ p` for `1 < p`. -/
theorem signedPow_mul_eq_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    signedPow p x * x = |x| ^ p := by
  rw [mul_comm, mul_signedPow_eq_abs_rpow hp x]

/-- Norm identity `|signedPow p x| = |x| ^ (p - 1)` for `1 < p` and all `x : ℝ`. -/
private lemma abs_signedPow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |signedPow p x| = |x| ^ (p - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [signedPow_zero, abs_zero, Real.zero_rpow (by linarith)]
  · have habs : 0 < |x| := abs_pos.mpr hx
    rw [signedPow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos habs (p - 2)),
      ← Real.rpow_add_one habs.ne' (p - 2)]
    ring_nf

/-- For every `p > 1`, `signedPow p` is continuous on `ℝ`. -/
theorem continuous_signedPow {p : ℝ} (hp : 1 < p) : Continuous (signedPow p) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]; intro ε hε
    have hp1 : 0 < p - 1 := by linarith
    refine ⟨ε ^ (1 / (p - 1)), Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq, signedPow_zero, sub_zero, abs_signedPow hp y]
    calc
      |y| ^ (p - 1) < (ε ^ (1 / (p - 1))) ^ (p - 1) := Real.rpow_lt_rpow (abs_nonneg y) hy hp1
      _ = ε ^ ((1 / (p - 1)) * (p - 1)) := (Real.rpow_mul hε.le _ _).symm
      _ = ε := by rw [one_div_mul_cancel hp1.ne', Real.rpow_one]
  · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx))).mul continuousAt_id

/-- Derivative of `signedPow p` for `2 < p`: at every `x : ℝ` (including `x = 0`), `signedPow p`
has derivative `(p - 1) * |x| ^ (p - 2)`. -/
private lemma hasDerivAt_signedPow_of_two_lt {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (signedPow p) ((p - 1) * |x| ^ (p - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ (-y) ^ (p - 2)) ((p - 2) * (-x) ^ (p - 3) * (-1)) x := by
      simpa [Function.comp_def, mul_comm, show p - 2 - 1 = p - 3 by ring] using
        (Real.hasDerivAt_rpow_const (x := -x) (p := p - 2) (Or.inl hpos.ne')).comp x
          (hasDerivAt_id x).neg
    have hev : signedPow p =ᶠ[𝓝 x] fun y ↦ (-y) ^ (p - 2) * y := by
      filter_upwards [Iio_mem_nhds hx] with y hy; simp [signedPow, abs_of_neg hy]
    refine ((hd1.mul (hasDerivAt_id x)).congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : (-x) ^ (p - 3) * (-x) = (-x) ^ (p - 2) := by
      rw [← Real.rpow_add_one hpos.ne' (p - 3)]; ring_nf
    rw [abs_of_neg hx]
    calc
      (p - 2) * (-x) ^ (p - 3) * -1 * x + (-x) ^ (p - 2) * 1
          = (p - 2) * ((-x) ^ (p - 3) * (-x)) + (-x) ^ (p - 2) := by ring
      _ = (p - 1) * (-x) ^ (p - 2) := by rw [hpow]; ring
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont0 : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 2)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr (by linarith))
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 2 ≠ 0)] using
        hcont0.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    symm
    rw [zero_add, signedPow_zero, sub_zero, signedPow_def, smul_eq_mul]
    field_simp [ht]
  · have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (p - 2)) ((p - 2) * x ^ (p - 3)) x := by
      simpa [show p - 2 - 1 = p - 3 by ring] using
        Real.hasDerivAt_rpow_const (x := x) (p := p - 2) (Or.inl hx.ne')
    have hev : signedPow p =ᶠ[𝓝 x] fun y ↦ y ^ (p - 2) * y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; simp [signedPow, abs_of_pos hy]
    refine ((hd1.mul (hasDerivAt_id x)).congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : x ^ (p - 3) * x = x ^ (p - 2) := by
      rw [← Real.rpow_add_one hx.ne' (p - 3)]; ring_nf
    rw [abs_of_pos hx]
    calc
      (p - 2) * x ^ (p - 3) * x + x ^ (p - 2) * 1
          = (p - 2) * (x ^ (p - 3) * x) + x ^ (p - 2) := by ring
      _ = (p - 1) * x ^ (p - 2) := by rw [hpow]; ring

/-- For every `p ≥ 2`, `signedPow p` is $C^1$ on `ℝ`. -/
theorem contDiff_signedPow_of_two_le {p : ℝ} (hp : 2 ≤ p) : ContDiff ℝ 1 (signedPow p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [show signedPow 2 = id from funext signedPow_two]; exact contDiff_id
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_signedPow_of_two_lt hp_lt x).differentiableAt, ?_⟩
    rw [show deriv (signedPow p) = fun x : ℝ ↦ (p - 1) * |x| ^ (p - 2) from
      funext fun x ↦ (hasDerivAt_signedPow_of_two_lt hp_lt x).deriv]
    exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))

end SignedPow

/-! ### 3. Autonomous Flows, Asymptotic Stationarity, Global Existence, and Convergence -/

section FlowConvergence

/-- Carathéodory compactness for `V → ℝ`: the convex hull of a compact subset of `V → ℝ` is
compact. -/
private lemma isCompact_convexHull_pi {V : Type*} [Finite V]
    {S : Set (V → ℝ)} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  let n : ℕ := Module.finrank ℝ (V → ℝ) + 1
  let Δ : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed Δ := by
      rw [show Δ = (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} by ext w; simp [Δ]]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine hbox.of_isClosed_subset hclosed fun w hw i _ ↦ ⟨hw.1 i, ?_⟩
    linarith [hw.2, Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)]
  let Φ : (Fin n → ℝ) × (Fin n → V → ℝ) → (V → ℝ) := fun wp ↦ ∑ i, wp.1 i • wp.2 i
  have hΦ_cont : Continuous Φ := by fun_prop
  suffices heq : convexHull ℝ S = Φ '' (Δ ×ˢ Set.pi Set.univ fun _ : Fin n ↦ S) by
    rw [heq]; exact (hΔ_compact.prod (isCompact_univ_pi fun _ ↦ hS)).image hΦ_cont
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι, hfin, z, w, hz, haff, hw_pos, hw_sum, hx_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    let _ : Fintype ι := hfin
    have hcard : Fintype.card ι ≤ n :=
      haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let e : ι ↪ Fin n := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    let w' : Fin n → ℝ := fun j ↦ ∑ i : ι, if e i = j then w i else 0
    let z' : Fin n → V → ℝ := fun j ↦ if h : ∃ i, e i = j then z h.choose else z₀
    refine ⟨(w', z'), ⟨⟨fun _ ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩, fun j _ ↦ ?_⟩, ?_⟩
    · split_ifs <;> [exact (hw_pos i).le; exact le_rfl]
    · dsimp only [w']; rw [Finset.sum_comm]; simpa using hw_sum
    · dsimp only [z']; split_ifs with hj <;> [exact hz ⟨hj.choose, rfl⟩; exact hz₀]
    · dsimp only [Φ, w', z']
      have hterm : ∀ j : Fin n,
          (∑ i : ι, if e i = j then w i else 0) •
              (if h : ∃ i, e i = j then z h.choose else z₀) =
            ∑ i : ι, if e i = j then w i • z i else 0 := fun j ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with heij hj
        · rw [e.injective (hj.choose_spec.trans heij.symm)]
        · exact absurd ⟨i, heij⟩ hj
        · exact zero_smul ℝ _
        · exact zero_smul ℝ _
      simp_rw [hterm]; rw [Finset.sum_comm]; simpa using hx_eq
  · rintro _ ⟨⟨w', z'⟩, ⟨hw', hz'⟩, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw'.1 i) hw'.2
      fun i _ ↦ subset_convexHull ℝ S (hz' i (Set.mem_univ i))

/-- A curve `K : ℝ → V → ℝ` is a global forward solution on `[0, ∞)` of the autonomous ODE
`K' = F(K)` starting at `K₀` if `K 0 = K₀` and `K` has derivative `F (K t)` within `Set.Ici 0`
at every `t ≥ 0`. -/
def IsGlobalFlowSol {V : Type*} (F : (V → ℝ) → (V → ℝ)) (K₀ : V → ℝ)
    (K : ℝ → V → ℝ) : Prop :=
  K 0 = K₀ ∧ ∀ t ≥ 0, HasDerivWithinAt K (F (K t)) (Set.Ici 0) t

/-- Defining equality of `IsGlobalFlowSol`. -/
theorem isGlobalFlowSol_def {V : Type*} (F : (V → ℝ) → (V → ℝ)) (K₀ : V → ℝ)
    (K : ℝ → V → ℝ) :
    IsGlobalFlowSol F K₀ K = (K 0 = K₀ ∧ ∀ t ≥ 0, HasDerivWithinAt K (F (K t)) (Set.Ici 0) t) :=
  rfl

/-- Initial value `K 0 = K₀` of a global forward flow solution. -/
theorem IsGlobalFlowSol.init {V : Type*} {F : (V → ℝ) → (V → ℝ)} {K₀ : V → ℝ}
    {K : ℝ → V → ℝ} (h : IsGlobalFlowSol F K₀ K) : K 0 = K₀ := h.1

/-- Derivative within `Set.Ici 0` of a global forward flow solution at `t ≥ 0`. -/
theorem IsGlobalFlowSol.hasDerivWithinAt {V : Type*} {F : (V → ℝ) → (V → ℝ)}
    {K₀ : V → ℝ} {K : ℝ → V → ℝ} (h : IsGlobalFlowSol F K₀ K) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt K (F (K t)) (Set.Ici 0) t := h.2 t ht

/-- Continuity on `[0, ∞)` of a global forward flow solution. -/
theorem IsGlobalFlowSol.continuousOn {V : Type*} [Finite V] {F : (V → ℝ) → (V → ℝ)} {K₀ : V → ℝ}
    {K : ℝ → V → ℝ} (h : IsGlobalFlowSol F K₀ K) : ContinuousOn K (Set.Ici 0) := by
  cases nonempty_fintype V
  exact fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

/-- Two-sided derivative `HasDerivAt K (F (K t)) t` at every strictly positive time `0 < t`. -/
theorem IsGlobalFlowSol.hasDerivAt_of_pos {V : Type*} [Finite V] {F : (V → ℝ) → (V → ℝ)}
    {K₀ : V → ℝ} {K : ℝ → V → ℝ} (h : IsGlobalFlowSol F K₀ K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt K (F (K t)) t := by
  cases nonempty_fintype V
  exact (h.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Coordinatewise derivative within `Set.Ici 0` of a global forward flow solution. -/
theorem IsGlobalFlowSol.coord_hasDerivWithinAt {V : Type*} [Finite V] {F : (V → ℝ) → (V → ℝ)}
    {K₀ : V → ℝ} {K : ℝ → V → ℝ} (h : IsGlobalFlowSol F K₀ K) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ K s i) (F (K t) i) (Set.Ici 0) t := by
  cases nonempty_fintype V
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
      (h.hasDerivWithinAt ht)

/-- Exponential convergence of a trajectory `K : ℝ → V → ℝ` to an equilibrium `Khat : V → ℝ` in
squared Euclidean distance on `V → ℝ`. -/
def ConvergesExponentially {V : Type*} [Fintype V] (K : ℝ → V → ℝ) (Khat : V → ℝ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ t ≥ 0, (∑ i : V, (K t i - Khat i) ^ 2) ≤ C * Real.exp (-c * t)

/-- Defining equality of `ConvergesExponentially`. -/
theorem convergesExponentially_def {V : Type*} [Fintype V] (K : ℝ → V → ℝ) (Khat : V → ℝ) :
    ConvergesExponentially K Khat =
      (∃ C > 0, ∃ c > 0, ∀ t ≥ 0, (∑ i : V, (K t i - Khat i) ^ 2) ≤ C * Real.exp (-c * t)) :=
  rfl

/-- Every exponentially convergent trajectory on `V → ℝ` converges to `Khat` as `t → +∞`. -/
theorem ConvergesExponentially.tendsto {V : Type*} [Fintype V] {K : ℝ → V → ℝ} {Khat : V → ℝ}
    (h : ConvergesExponentially K Khat) : Tendsto K atTop (𝓝 Khat) := by
  obtain ⟨C, _, c, hc, hbd⟩ := h
  rw [tendsto_pi_nhds]; intro i
  have hsq_tendsto : Tendsto (fun t : ℝ ↦ C * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hi_sq : Tendsto (fun t : ℝ ↦ (K t i - Khat i) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_tendsto
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (K t j - Khat j))
      (Finset.mem_univ i)).trans (hbd t ht)
  have habs : Tendsto (fun t : ℝ ↦ |K t i - Khat i|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hi_sq
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [habs.eventually (gt_mem_nhds hε)] with t ht
  simpa [Real.dist_eq] using ht

/-- **Mean Value Theorem asymptotic stationarity**: if `g : ℝ → ℝ` has derivative `g'` within
`Set.Ici 0` on `[0, ∞)` and converges to a finite limit `L` as `t → +∞`, then there exists a
sequence `ξ n ∈ (n, n + 1)` such that `g' (ξ n) → 0` as `n → ∞`. -/
theorem exists_seq_deriv_tendsto_zero {g g' : ℝ → ℝ} {L : ℝ}
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hlim : Tendsto g atTop (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, (∀ n : ℕ, ξ n ∈ Set.Ioo (n : ℝ) (n + 1)) ∧
      Tendsto (fun n ↦ g' (ξ n)) atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ c ∈ Set.Ioo (n : ℝ) (n + 1), g' c = g (n + 1) - g n := fun n ↦ by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcont : ContinuousOn g (Set.Icc (n : ℝ) (n + 1)) :=
      fun t ht ↦ (hg t (hn0.trans ht.1)).continuousWithinAt.mono (fun _ hs ↦ hn0.trans hs.1)
    have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt g (g' t) t :=
      fun t ht ↦ (hg t (hn0.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hn0.trans_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (lt_add_one (n : ℝ)) hcont hderiv
    exact ⟨c, hc, by rw [hslope, add_sub_cancel_left, div_one]⟩
  choose ξ hξ_mem hξ_eq using hex
  have hgn : Tendsto (fun n : ℕ ↦ g (n : ℝ)) atTop (𝓝 L) := hlim.comp tendsto_natCast_atTop_atTop
  have hgn1 : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1)) atTop (𝓝 L) := by
    rw [show (fun n : ℕ ↦ g ((n : ℝ) + 1)) = fun n : ℕ ↦ g ((n + 1 : ℕ) : ℝ) by
      funext n; push_cast; rfl]
    exact hgn.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1) - g (n : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self] using hgn1.sub hgn
  exact ⟨ξ, hξ_mem, hdiff.congr fun n ↦ (hξ_eq n).symm⟩

/-- If `F : (V → ℝ) → (V → ℝ)` is continuous and a global forward solution `K` of `K' = F(K)`
converges to `Khat` as `t → +∞`, then `F Khat = 0`. -/
theorem apply_limit_eq_zero_of_isGlobalFlowSol_tendsto {V : Type*} [Finite V]
    {F : (V → ℝ) → (V → ℝ)} {K₀ Khat : V → ℝ} {K : ℝ → V → ℝ}
    (hF : Continuous F) (hsol : IsGlobalFlowSol F K₀ K)
    (hlim : Tendsto K atTop (𝓝 Khat)) :
    F Khat = 0 := by
  funext i
  obtain ⟨ξ, hξ_mem, hξ_deriv0⟩ := exists_seq_deriv_tendsto_zero
    (fun t ht ↦ hsol.coord_hasDerivWithinAt i ht)
    ((continuous_apply i).continuousAt.tendsto.comp hlim)
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  have hF_lim : Tendsto (fun n ↦ F (K (ξ n)) i) atTop (𝓝 (F Khat i)) :=
    (((continuous_apply i).comp hF).continuousAt.tendsto.comp hlim).comp hξ_top
  exact tendsto_nhds_unique hF_lim hξ_deriv0

/-- **Lyapunov monotonicity along a global forward flow solution**: if `E : (V → ℝ) → ℝ` has
Fréchet derivative `∑ i, gradE x i • proj i` with `∑ i, gradE x i * F x i ≤ 0`, then `E ∘ K` is
differentiable within `Set.Ici 0`, antitone on `[0, ∞)`, and bounded above by `E K₀`. -/
theorem lyapunov_antitoneOn_of_isGlobalFlowSol {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} {E : (V → ℝ) → ℝ} {gradE : (V → ℝ) → (V → ℝ)}
    {K₀ : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsGlobalFlowSol F K₀ K)
    (hE : ∀ x, HasFDerivAt E
      (∑ i : V, gradE x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x)
    (hdiss : ∀ x, (∑ i : V, gradE x i * F x i) ≤ 0) :
    (∀ t ≥ 0, HasDerivWithinAt (E ∘ K) (∑ i : V, gradE (K t) i * F (K t) i) (Set.Ici 0) t) ∧
      AntitoneOn (E ∘ K) (Set.Ici 0) ∧
      (∀ t ≥ 0, E (K t) ≤ E K₀) := by
  have hderiv : ∀ t ≥ 0,
      HasDerivWithinAt (E ∘ K) (∑ i : V, gradE (K t) i * F (K t) i) (Set.Ici 0) t := fun t ht ↦
    ((hE (K t)).comp_hasDerivWithinAt t (hsol.hasDerivWithinAt ht)).congr_deriv
      (by simp [smul_eq_mul])
  have hcont : ContinuousOn (E ∘ K) (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hanti : AntitoneOn (E ∘ K) (Set.Ici 0) := fun a ha _ _ hab ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hcont.mono (Ici_subset_Ici.mpr ha))
      (fun s hs ↦ (hderiv s (ha.trans hs)).mono (Ici_subset_Ici.mpr (ha.trans hs)))
      (fun s _ ↦ by simpa using hdiss (K s)) hab
  refine ⟨hderiv, hanti, fun t ht ↦ ?_⟩
  simpa [Function.comp_apply, hsol.init] using hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht

/-- Any $C^1$ map `F : (V → ℝ) → (V → ℝ)` is Lipschitz on every closed ball `closedBall 0 r`. -/
private lemma exists_lipschitzOnWith_closedBall_of_contDiff {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} (hF : ContDiff ℝ 1 F) (r : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L F (Metric.closedBall 0 r) := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : V → ℝ) r).image (hF.continuous_fderiv one_ne_zero)).isBounded
      |>.exists_norm_le
  refine ⟨(max C 0).toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (hF.differentiable one_ne_zero).differentiableAt) (fun x hx ↦ ?_)
    (convex_closedBall 0 r)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
  exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left C 0)

/-- **Global existence and uniqueness on `[0, ∞)` for $C^1$ Lyapunov flows**: if `F` is $C^1$,
`E` has Fréchet gradient `gradE` with `gradE x ⬝ᵥ F x ≤ 0`, and the initial Lyapunov sublevel set
`{x | E x ≤ E K₀}` is compact, then `K' = F(K)` with `K(0) = K₀` admits a global forward solution
staying in `{x | E x ≤ E K₀}` that is unique on `[0, ∞)`. -/
theorem existsUnique_isGlobalFlowSol_of_contDiff_lyapunov {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} {E : (V → ℝ) → ℝ} {gradE : (V → ℝ) → (V → ℝ)} {K₀ : V → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hE : ∀ x, HasFDerivAt E
      (∑ i : V, gradE x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x)
    (hK_compact : IsCompact {x : V → ℝ | E x ≤ E K₀})
    (hdiss : ∀ x, (∑ i : V, gradE x i * F x i) ≤ 0) :
    ∃ K : ℝ → V → ℝ, IsGlobalFlowSol F K₀ K ∧ (∀ t ≥ 0, E (K t) ≤ E K₀) ∧
      ∀ K' : ℝ → V → ℝ, IsGlobalFlowSol F K₀ K' → ∀ t ≥ 0, K' t = K t := by
  obtain ⟨R₀, hR₀⟩ := hK_compact.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hsub_R : {x : V → ℝ | E x ≤ E K₀} ⊆ Metric.closedBall 0 R := fun x hx ↦
    mem_closedBall_zero_iff.mpr
      ((hR₀ x hx).trans ((le_max_left R₀ 0).trans (by dsimp [R]; linarith)))
  have hR1_nonneg : 0 ≤ R + 1 := by linarith
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall_of_contDiff hF (R + 1)
  let ret : (V → ℝ) → (V → ℝ) := TauCeti.centeredRadialRetraction 0 (R + 1)
  let Fret : (V → ℝ) → (V → ℝ) := F ∘ ret
  have hFret_lip : LipschitzWith (L * 2) Fret := hL.comp_centeredRadialRetraction hR1_nonneg
  let K : ℝ → V → ℝ := fun t ↦ TauCeti.flowOfLipschitz Fret hFret_lip t K₀
  have hK0 : K 0 = K₀ := Flow.map_zero_apply _ K₀
  have hK_deriv_ret : ∀ t : ℝ, HasDerivAt K (Fret (K t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hFret_lip K₀
  have hK_cont : Continuous K :=
    continuous_iff_continuousAt.mpr fun t ↦ (hK_deriv_ret t).continuousAt
  have hK_in_ball : ∀ t ≥ 0, ‖K t‖ < R + 1 / 2 := by
    intro t ht; by_contra hnot
    let Bset : Set ℝ := {s ∈ Set.Icc 0 t | R + 1 / 2 ≤ ‖K s‖}
    have hB_closed : IsClosed Bset :=
      isClosed_Icc.inter (isClosed_le continuous_const hK_cont.norm)
    let tstar : ℝ := sInf Bset
    have htstar_mem : tstar ∈ Bset :=
      hB_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, not_lt.mp hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hK0_norm : ‖K 0‖ ≤ R := hK0 ▸ mem_closedBall_zero_iff.mp (hsub_R (le_rfl : E K₀ ≤ E K₀))
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
      linarith [show R + 1 / 2 ≤ ‖K 0‖ from h0 ▸ htstar_mem.2]
    have hbefore : ∀ s ∈ Set.Icc 0 tstar, K s ∈ Metric.closedBall 0 (R + 1) := by
      intro s hs; rw [mem_closedBall_zero_iff]
      rcases lt_or_eq_of_le hs.2 with hslt | rfl
      · have hs_lt_norm : ‖K s‖ < R + 1 / 2 := by
          by_contra hs_ge
          exact (not_le_of_gt hslt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hs.1, hslt.le.trans htstar_mem.1.2⟩, not_lt.mp hs_ge⟩)
        linarith
      · have hsub_lt : ∀ u ∈ Set.Ico 0 tstar, ‖K u‖ ≤ R + 1 / 2 := fun u hu ↦ by
          by_contra hu_gt
          exact (not_le_of_gt hu.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, (not_le.mp hu_gt).le⟩)
        have hne_nhds : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
        linarith [le_of_tendsto (hK_cont.norm.continuousWithinAt (x := tstar))
          (eventually_nhdsWithin_of_forall hsub_lt)]
    have hEK_deriv : ∀ s ∈ Set.Icc 0 tstar,
        HasDerivWithinAt (E ∘ K) (∑ i : V, gradE (K s) i * F (K s) i) (Set.Ici s) s := by
      intro s hs
      have hF_eq : Fret (K s) = F (K s) := by
        dsimp [Fret, ret]; rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (hbefore s hs)]
      exact ((hE (K s)).comp_hasDerivWithinAt s
        (hF_eq ▸ (hK_deriv_ret s).hasDerivWithinAt)).congr_deriv (by simp [smul_eq_mul])
    have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE x).continuousAt
    have hEK_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hE_cont.comp hK_cont).continuousOn (fun s hs ↦ hEK_deriv s (Ico_subset_Icc_self hs))
      (fun s _ ↦ by simpa using hdiss (K s)) ⟨htstar_pos.le, le_rfl⟩
    simp only [Function.comp_apply, hK0, zero_mul, neg_zero, Real.exp_zero, mul_one] at hEK_le
    linarith [htstar_mem.2, mem_closedBall_zero_iff.mp (hsub_R hEK_le)]
  have hK_sol : IsGlobalFlowSol F K₀ K := ⟨hK0, fun t ht ↦ by
    have hmem : K t ∈ Metric.closedBall 0 (R + 1) :=
      mem_closedBall_zero_iff.mpr (by linarith [hK_in_ball t ht])
    have hF_eq : Fret (K t) = F (K t) := by
      dsimp [Fret, ret]; rw [TauCeti.centeredRadialRetraction_of_mem_closedBall hmem]
    exact hF_eq ▸ (hK_deriv_ret t).hasDerivWithinAt⟩
  obtain ⟨-, -, hK_energy⟩ := lyapunov_antitoneOn_of_isGlobalFlowSol hK_sol hE hdiss
  refine ⟨K, hK_sol, hK_energy, fun K' hK' t ht ↦ ?_⟩
  obtain ⟨-, -, hK'_energy⟩ := lyapunov_antitoneOn_of_isGlobalFlowSol hK' hE hdiss
  have hK'_ret : IsIntegralCurveOn K' (fun _ y ↦ Fret y) (Set.Icc 0 t) := fun s hs ↦ by
    have hs_mem : K' s ∈ Metric.closedBall 0 (R + 1) := mem_closedBall_zero_iff.mpr
      (by linarith [mem_closedBall_zero_iff.mp (hsub_R (hK'_energy s hs.1))])
    have hF_eq : Fret (K' s) = F (K' s) := by
      dsimp [Fret, ret]; rw [TauCeti.centeredRadialRetraction_of_mem_closedBall hs_mem]
    change HasDerivWithinAt K' (Fret (K' s)) (Set.Icc 0 t) s
    exact hF_eq.symm ▸ (hK'.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hFret_lip hK'_ret
    (by rw [Set.uIcc_of_le ht])
  rwa [hK'.init] at heq

/-- Single uniform Cauchy–Peano step inside a compact Lyapunov sublevel set. -/
private lemma exists_peano_lyapunov_step {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} {E : (V → ℝ) → ℝ} {gradE : (V → ℝ) → (V → ℝ)}
    {K₀ : V → ℝ} {R M τ : ℝ}
    (hF : Continuous F)
    (hE : ∀ x, HasFDerivAt E
      (∑ i : V, gradE x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x)
    (hdiss : ∀ x, (∑ i : V, gradE x i * F x i) ≤ 0)
    (hsub_R : {x : V → ℝ | E x ≤ E K₀} ⊆ Metric.closedBall 0 R)
    (hM_ge : 1 ≤ M) (hM_bd : ∀ x ∈ Metric.closedBall (0 : V → ℝ) (R + 1), ‖F x‖ ≤ M)
    (hτ : τ = 1 / M) {y : V → ℝ} (hy : E y ≤ E K₀) (t₀ : ℝ) :
    ∃ α : ℝ → V → ℝ, Continuous α ∧ α t₀ = y ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + τ), E (α t) ≤ E K₀) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + τ), HasDerivWithinAt α (F (α t)) (Set.Icc t₀ (t₀ + τ)) t) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hτ_pos : 0 < τ := by rw [hτ]; positivity
  have hy_norm : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hsub_R hy)
  have hball_sub : Metric.closedBall y 1 ⊆ Metric.closedBall 0 (R + 1) := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_closedBall_zero_iff]
    calc ‖z‖ = ‖(z - y) + y‖ := by abel_nf
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have hmul : M * max (t₀ + τ - t₀) (t₀ - t₀) ≤ 1 := by
    rw [add_sub_cancel_left, sub_self, max_eq_left hτ_pos.le, hτ, mul_one_div_cancel hM_pos.ne']
  have hf_cont : ContinuousOn (uncurry fun _ : ℝ ↦ F)
      (Set.Icc t₀ (t₀ + τ) ×ˢ Metric.closedBall y 1) := (hF.comp continuous_snd).continuousOn
  obtain ⟨α, hα_cont, hα_t₀, _, hα_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      ⟨le_rfl, by linarith⟩ zero_le_one hM_pos.le hmul hf_cont
      (fun _ _ x hx ↦ hM_bd x (hball_sub hx))
  refine ⟨α, hα_cont, hα_t₀, fun t ht ↦ ?_, hα_deriv⟩
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE x).continuousAt
  have hEα_deriv : ∀ s ∈ Set.Ico t₀ (t₀ + τ),
      HasDerivWithinAt (E ∘ α) (∑ i : V, gradE (α s) i * F (α s) i) (Set.Ici s) s := fun s hs ↦
    ((hE (α s)).comp_hasDerivWithinAt s
      ((hα_deriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))).congr_deriv (by simp [smul_eq_mul])
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hE_cont.comp hα_cont).continuousOn hEα_deriv (fun s _ ↦ by simpa using hdiss (α s)) ht
  simp only [Function.comp_apply, hα_t₀, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  exact hle.trans hy

/-- **Global Cauchy–Peano existence on `[0, ∞)` for continuous Lyapunov flows**: if `F` is
continuous, `E` has Fréchet gradient `gradE` with `gradE x ⬝ᵥ F x ≤ 0`, and `{x | E x ≤ E K₀}` is
compact, then `K' = F(K)` with `K(0) = K₀` admits a global forward solution on `[0, ∞)` staying
in `{x | E x ≤ E K₀}`. -/
theorem exists_isGlobalFlowSol_of_continuous_lyapunov {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} {E : (V → ℝ) → ℝ} {gradE : (V → ℝ) → (V → ℝ)} {K₀ : V → ℝ}
    (hF : Continuous F)
    (hE : ∀ x, HasFDerivAt E
      (∑ i : V, gradE x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x)
    (hK_compact : IsCompact {x : V → ℝ | E x ≤ E K₀})
    (hdiss : ∀ x, (∑ i : V, gradE x i * F x i) ≤ 0) :
    ∃ K : ℝ → V → ℝ, IsGlobalFlowSol F K₀ K ∧ ∀ t ≥ 0, E (K t) ≤ E K₀ := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK_compact.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hsub_R : {x : V → ℝ | E x ≤ E K₀} ⊆ Metric.closedBall 0 R := fun x hx ↦
    mem_closedBall_zero_iff.mpr
      ((hR₀ x hx).trans ((le_max_left R₀ 0).trans (by dsimp [R]; linarith)))
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall (0 : V → ℝ) (R + 1)).image hF).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0 + 1
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [le_max_right M₀ 0]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hM_bd : ∀ x ∈ Metric.closedBall (0 : V → ℝ) (R + 1), ‖F x‖ ≤ M :=
    fun x hx ↦ (hM₀ (F x) ⟨x, hx, rfl⟩).trans ((le_max_left M₀ 0).trans (by dsimp [M]; linarith))
  let τ : ℝ := 1 / M
  have hτ_pos : 0 < τ := div_pos zero_lt_one hM_pos
  let StepType := {y : V → ℝ // E y ≤ E K₀}
  have hstep : ∀ (n : ℕ) (y : StepType),
      ∃ α : ℝ → V → ℝ, Continuous α ∧ α ((n : ℝ) * τ) = y.1 ∧
        (∀ t ∈ Set.Icc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ), E (α t) ≤ E K₀) ∧
        (∀ t ∈ Set.Icc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ),
          HasDerivWithinAt α (F (α t)) (Set.Icc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ)) t) := by
    intro n y
    have hadd : (n : ℝ) * τ + τ = ((n : ℝ) + 1) * τ := by ring
    have hraw := exists_peano_lyapunov_step (τ := τ) hF hE hdiss hsub_R hM_ge hM_bd rfl
      y.2 ((n : ℝ) * τ)
    rwa [hadd] at hraw
  choose stepCurve _ hstep_init hstep_E hstep_deriv using hstep
  let stateSeq : ℕ → StepType :=
    Nat.rec ⟨K₀, le_rfl⟩ fun n y ↦
      ⟨stepCurve n y (((n : ℝ) + 1) * τ), hstep_E n y (((n : ℝ) + 1) * τ) ⟨by linarith, le_rfl⟩⟩
  let seg : ℕ → ℝ → V → ℝ := fun n ↦ stepCurve n (stateSeq n)
  have hseg_init : ∀ n : ℕ, seg n ((n : ℝ) * τ) = (stateSeq n).1 :=
    fun n ↦ hstep_init n (stateSeq n)
  have hseg_seam : ∀ n : ℕ, seg n (((n : ℝ) + 1) * τ) = seg (n + 1) (((n : ℝ) + 1) * τ) := by
    intro n
    have hcast : (((n + 1 : ℕ) : ℝ) * τ) = ((n : ℝ) + 1) * τ := by push_cast; rfl
    exact (hcast ▸ hseg_init (n + 1)).symm
  let idxOf (t : ℝ) : ℕ := ⌊t / τ⌋₊
  let K : ℝ → V → ℝ := fun t ↦ if 0 ≤ t then seg (idxOf t) t else K₀
  have hK_on_Ico : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Ico ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) →
      K t = seg n t := fun n t ht ↦ by
    have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hτ_pos.le).trans ht.1
    have hfloor : idxOf t = n := Nat.floor_eq_iff (div_nonneg ht0 hτ_pos.le) |>.mpr
      ⟨(le_div_iff₀ hτ_pos).mpr ht.1, (div_lt_iff₀ hτ_pos).mpr ht.2⟩
    simp [K, ht0, hfloor]
  have hK_on_Icc : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) →
      K t = seg n t := by
    intro n t ht
    rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · exact hK_on_Ico n ⟨ht.1, ht_lt⟩
    · have hcast : ((n + 1 : ℕ) : ℝ) * τ = ((n : ℝ) + 1) * τ := by push_cast; rfl
      have hcast2 : (((n + 1 : ℕ) : ℝ) + 1) * τ = ((n : ℝ) + 2) * τ := by push_cast; ring
      have hmem_next : ((n : ℝ) + 1) * τ ∈ Set.Ico (((n + 1 : ℕ) : ℝ) * τ)
          ((((n + 1 : ℕ) : ℝ) + 1) * τ) := by rw [hcast, hcast2]; exact ⟨le_rfl, by linarith⟩
      rw [hK_on_Ico (n + 1) hmem_next, ← hseg_seam n]
  have hK0 : K 0 = K₀ := by
    rw [hK_on_Icc 0 (by simp [hτ_pos.le])]
    have h0_init := hseg_init 0; simp only [Nat.cast_zero, zero_mul] at h0_init; exact h0_init
  have hK_energy : ∀ t ≥ 0, E (K t) ≤ E K₀ := fun t ht ↦ by
    let n : ℕ := idxOf t
    have hn_le : (n : ℝ) * τ ≤ t :=
      (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg ht hτ_pos.le))
    have ht_lt : t < ((n : ℝ) + 1) * τ := (div_lt_iff₀ hτ_pos).mp (Nat.lt_floor_add_one (t / τ))
    rw [hK_on_Ico n ⟨hn_le, ht_lt⟩]; exact hstep_E n (stateSeq n) t ⟨hn_le, ht_lt.le⟩
  refine ⟨K, ⟨hK0, fun t ht ↦ ?_⟩, hK_energy⟩
  let n : ℕ := idxOf t
  have hn_le : (n : ℝ) * τ ≤ t :=
    (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg ht hτ_pos.le))
  have ht_lt : t < ((n : ℝ) + 1) * τ := (div_lt_iff₀ hτ_pos).mp (Nat.lt_floor_add_one (t / τ))
  rcases lt_or_eq_of_le hn_le with hn_lt | hnt_eq
  · have hd_seg : HasDerivAt (seg n) (F (seg n t)) t :=
      (hstep_deriv n (stateSeq n) t ⟨hn_lt.le, ht_lt.le⟩).hasDerivAt (Icc_mem_nhds hn_lt ht_lt)
    have hev : K =ᶠ[𝓝 t] seg n := by
      filter_upwards [Ioo_mem_nhds hn_lt ht_lt] with s hs; exact hK_on_Icc n ⟨hs.1.le, hs.2.le⟩
    rw [hK_on_Icc n ⟨hn_lt.le, ht_lt.le⟩]; exact (hd_seg.congr_of_eventuallyEq hev).hasDerivWithinAt
  · rcases eq_or_ne n 0 with hn0 | hn_pos
    · have ht0_eq : t = 0 := by rw [← hnt_eq, hn0]; simp
      subst ht0_eq
      have h0_Icc : Set.Icc (0 : ℝ) τ ∈ 𝓝[Set.Ici 0] (0 : ℝ) := Icc_mem_nhdsGE hτ_pos
      have hd_seg0 : HasDerivWithinAt (seg 0) (F (seg 0 0)) (Set.Icc 0 τ) 0 := by
        simpa using hstep_deriv 0 (stateSeq 0) 0 (by simp [hτ_pos.le])
      have hev : K =ᶠ[𝓝[Set.Ici 0] 0] seg 0 := by
        filter_upwards [h0_Icc] with s hs; exact hK_on_Icc 0 (by simpa using hs)
      have hK0_seg : K 0 = seg 0 0 := hK_on_Icc 0 (by simp [hτ_pos.le])
      rw [hK0_seg]
      exact (hd_seg0.mono_of_mem_nhdsWithin h0_Icc).congr_of_eventuallyEq hev hK0_seg
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos
      have hm_seam : ((m + 1 : ℕ) : ℝ) * τ = ((m : ℝ) + 1) * τ := by push_cast; rfl
      have hnt_eq' : ((m + 1 : ℕ) : ℝ) * τ = t := by simpa [hm] using hnt_eq
      have ht_eq : t = ((m : ℝ) + 1) * τ := by linarith [hnt_eq', hm_seam]
      have hd_left : HasDerivWithinAt K (F (K t)) (Set.Iic t) t := by
        have hleft_nhds : Set.Icc ((m : ℝ) * τ) (((m : ℝ) + 1) * τ) ∈ 𝓝[Set.Iic t] t :=
          ht_eq ▸ Icc_mem_nhdsLE (by linarith)
        have hd_m := (hstep_deriv m (stateSeq m) t
          (by rw [ht_eq]; exact ⟨by linarith, le_rfl⟩)).mono_of_mem_nhdsWithin hleft_nhds
        have hev_m : K =ᶠ[𝓝[Set.Iic t] t] seg m := by
          filter_upwards [hleft_nhds] with s hs; exact hK_on_Icc m hs
        have hKt_m : K t = seg m t := hK_on_Icc m (by rw [ht_eq]; exact ⟨by linarith, le_rfl⟩)
        rw [hKt_m]; exact hd_m.congr_of_eventuallyEq hev_m hKt_m
      have hd_right : HasDerivWithinAt K (F (K t)) (Set.Ici t) t := by
        have hright_nhds :
            Set.Icc (((m + 1 : ℕ) : ℝ) * τ) ((((m + 1 : ℕ) : ℝ) + 1) * τ) ∈ 𝓝[Set.Ici t] t := by
          rw [ht_eq, hm_seam]; exact Icc_mem_nhdsGE (by linarith)
        have hd_m1 := (hstep_deriv (m + 1) (stateSeq (m + 1)) t
          (by rw [ht_eq, hm_seam]; exact ⟨le_rfl, by linarith⟩)).mono_of_mem_nhdsWithin hright_nhds
        have hev_m1 : K =ᶠ[𝓝[Set.Ici t] t] seg (m + 1) := by
          filter_upwards [hright_nhds] with s hs; exact hK_on_Icc (m + 1) hs
        have hKt_m1 : K t = seg (m + 1) t :=
          hK_on_Icc (m + 1) (by rw [ht_eq, hm_seam]; exact ⟨le_rfl, by linarith⟩)
        rw [hKt_m1]; exact hd_m1.congr_of_eventuallyEq hev_m1 hKt_m1
      have hd_two : HasDerivAt K (F (K t)) t := by
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hd_left.union hd_right
      exact hd_two.hasDerivWithinAt

/-- **Lin–Zhang global convergence theorem for strict Lyapunov flows**: if `K` is a global forward
solution of `K' = F(K)` with continuous `F` and `gradE`, `E` is nonnegative with unique zero at
`Khat`, `{x | E x ≤ E K₀}` is compact, `gradE x ⬝ᵥ F x ≤ 0` everywhere, and `gradE x ⬝ᵥ F x = 0`
implies `x = Khat`, then `K t → Khat` as `t → +∞`. -/
theorem tendsto_of_isGlobalFlowSol_strict_lyapunov {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} {E : (V → ℝ) → ℝ} {gradE : (V → ℝ) → (V → ℝ)}
    {K₀ Khat : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsGlobalFlowSol F K₀ K)
    (hF : Continuous F)
    (hE : ∀ x, HasFDerivAt E
      (∑ i : V, gradE x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x)
    (hgradE : Continuous gradE)
    (hE_hat : E Khat = 0)
    (hE_pos : ∀ x, x ≠ Khat → 0 < E x)
    (hK_compact : IsCompact {x : V → ℝ | E x ≤ E K₀})
    (hdiss : ∀ x, (∑ i : V, gradE x i * F x i) ≤ 0)
    (hdiss_eq_zero : ∀ x, (∑ i : V, gradE x i * F x i) = 0 → x = Khat) :
    Tendsto K atTop (𝓝 Khat) := by
  obtain ⟨hEK_deriv, hEK_anti, hEK_le⟩ := lyapunov_antitoneOn_of_isGlobalFlowSol hsol hE hdiss
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x ↦ by
    by_cases hx : x = Khat <;> [rw [hx, hE_hat]; exact (hE_pos x hx).le]
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE x).continuousAt
  let Einf : ℝ := sInf ((E ∘ K) '' Set.Ici 0)
  have hEK_bdd : BddBelow ((E ∘ K) '' Set.Ici 0) := ⟨0, fun _ ⟨t, _, hyt⟩ ↦ hyt ▸ hE_nonneg (K t)⟩
  have hEK_tendsto : Tendsto (E ∘ K) atTop (𝓝 Einf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hne : ((E ∘ K) '' Set.Ici (0 : ℝ)).Nonempty := ⟨E (K 0), 0, le_rfl, rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right Einf hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hEK_bdd ⟨s, hs0, rfl⟩))]
    linarith [hEK_anti hT0 hs0 ((le_max_left T 0).trans hs)]
  obtain ⟨ξ, hξ_mem, hξ_d0⟩ := exists_seq_deriv_tendsto_zero hEK_deriv hEK_tendsto
  have hξ_nonneg : ∀ n : ℕ, 0 ≤ ξ n := fun n ↦ (Nat.cast_nonneg n).trans (hξ_mem n).1.le
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  obtain ⟨Kstar, -, φ, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq (fun n : ℕ ↦ hEK_le (ξ n) (hξ_nonneg n))
  let D : (V → ℝ) → ℝ := fun x ↦ ∑ i : V, gradE x i * F x i
  have hD_cont : Continuous D := by fun_prop
  have hKstar_eq : Kstar = Khat := hdiss_eq_zero Kstar
    (tendsto_nhds_unique (hD_cont.continuousAt.tendsto.comp hφ_lim)
      (hξ_d0.comp hφ_mono.tendsto_atTop))
  have hEinf_zero : Einf = 0 := by
    rw [tendsto_nhds_unique (hEK_tendsto.comp (hξ_top.comp hφ_mono.tendsto_atTop))
      (hE_cont.continuousAt.tendsto.comp hφ_lim), hKstar_eq, hE_hat]
  rw [hEinf_zero] at hEK_tendsto
  by_contra hnot_conv
  rw [Metric.tendsto_atTop] at hnot_conv; push Not at hnot_conv
  obtain ⟨δ, hδ_pos, hbad⟩ := hnot_conv
  let S_out : Set (V → ℝ) := {x : V → ℝ | E x ≤ E K₀} \ Metric.ball Khat δ
  have hS_out_compact : IsCompact S_out := hK_compact.diff Metric.isOpen_ball
  by_cases hS_out_empty : S_out = ∅
  · obtain ⟨T, hT0, hKT⟩ := hbad 0
    have hmem_out : K T ∈ S_out := ⟨hEK_le T hT0, by simpa [Metric.mem_ball] using hKT⟩
    rw [hS_out_empty] at hmem_out; exact hmem_out
  · obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hS_out_compact.exists_isMinOn
      (Set.nonempty_iff_ne_empty.mpr hS_out_empty) hE_cont.continuousOn
    have hEx_pos : 0 < E x_min :=
      hE_pos x_min fun heq ↦ hx_min_mem.2 (heq ▸ Metric.mem_ball_self hδ_pos)
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hEK_tendsto (E x_min / 2) (half_pos hEx_pos)
    obtain ⟨T, hT_ge, hKT_dist⟩ := hbad (max T₁ 0)
    have hT0 : 0 ≤ T := (le_max_right T₁ 0).trans hT_ge
    have hE_ge : E x_min ≤ E (K T) :=
      hx_min_le ⟨hEK_le T hT0, by simpa [Metric.mem_ball] using hKT_dist⟩
    have hE_lt : |E (K T) - 0| < E x_min / 2 := hT₁ T ((le_max_left T₁ 0).trans hT_ge)
    rw [sub_zero, abs_of_nonneg (hE_nonneg (K T))] at hE_lt
    linarith

/-- **Calabi-energy exponential convergence criterion**: if `K` is a global forward solution of
`K' = F(K)` staying in a compact set `S` containing `Khat`, `L : (V → ℝ) → (V → ℝ)` has continuous
everywhere positive-definite Jacobian matrix `Λ`, `L Khat = Lhat`, and the Calabi energy
`∑ i, (L x i - Lhat i) ^ 2` decays at rate `-2 * lam₀` along `F` on `S`, then `K` converges
exponentially to `Khat` on `[0, ∞)`. -/
theorem convergesExponentially_of_calabiEnergy_decay {V : Type*} [Fintype V]
    {F : (V → ℝ) → (V → ℝ)} {L : (V → ℝ) → (V → ℝ)} {Λ : (V → ℝ) → Matrix V V ℝ}
    {S : Set (V → ℝ)} {K₀ Khat Lhat : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsGlobalFlowSol F K₀ K)
    (hS : IsCompact S)
    (hK_mem : ∀ t ≥ 0, K t ∈ S)
    (hKhat_mem : Khat ∈ S)
    (hL_deriv : ∀ x i, HasFDerivAt (fun y ↦ L y i)
      (∑ j : V, Λ x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) x)
    (hΛ_cont : Continuous (fun x i j ↦ Λ x i j))
    (hΛ_pos : ∀ x, (Λ x).PosDef)
    (hLhat : L Khat = Lhat)
    (hcalabi_decay : ∃ lam₀ > 0, ∀ x ∈ S,
      (∑ i : V, (L x i - Lhat i) * (∑ j : V, Λ x i j * F x j)) ≤
        -lam₀ * ∑ i : V, (L x i - Lhat i) ^ 2) :
    ConvergesExponentially K Khat := by
  obtain ⟨lam₀, hlam₀_pos, hdecay⟩ := hcalabi_decay
  let calE : ℝ → ℝ := fun t ↦ ∑ i : V, (L (K t) i - Lhat i) ^ 2
  let calE' : ℝ → ℝ := fun t ↦
    2 * ∑ i : V, (L (K t) i - Lhat i) * (∑ j : V, Λ (K t) i j * F (K t) j)
  have hcalE_deriv : ∀ t ≥ 0, HasDerivWithinAt calE (calE' t) (Set.Ici 0) t := by
    intro t ht
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i : V, (L (K s) i - Lhat i) ^ 2)
        (∑ i : V, 2 * (L (K t) i - Lhat i) * (∑ j : V, Λ (K t) i j * F (K t) j))
        (Set.Ici 0) t := by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
      have hLi : HasDerivWithinAt (fun s ↦ L (K s) i)
          (∑ j : V, Λ (K t) i j * F (K t) j) (Set.Ici 0) t :=
        ((hL_deriv (K t) i).comp_hasDerivWithinAt t (hsol.hasDerivWithinAt ht)).congr_deriv
          (by simp [smul_eq_mul])
      exact ((hLi.sub_const (Lhat i)).pow 2).congr_deriv (by norm_num)
    exact hsum.congr_deriv (by
      dsimp [calE']; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hcalE_cont : ContinuousOn calE (Set.Ici 0) :=
    fun _ ht ↦ (hcalE_deriv _ ht).continuousWithinAt
  have hcalE_le : ∀ t ≥ 0, calE t ≤ calE 0 * Real.exp (-(2 * lam₀) * t) := fun t ht ↦ by
    simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * lam₀)
      hcalE_cont (fun s hs ↦ (hcalE_deriv s hs).mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ by have hd := hdecay (K s) (hK_mem s hs); dsimp [calE', calE]; linarith) ht
  let H : Set (V → ℝ) := convexHull ℝ S
  have hS_sub_H : S ⊆ H := subset_convexHull ℝ S
  obtain ⟨μ, hμ_pos, hμ_lb⟩ := exists_pos_dotProduct_mulVec_ge_on_compact
    (isCompact_convexHull_pi hS) hΛ_cont (fun x _ ↦ hΛ_pos x)
  have hquad_lb : ∀ t ≥ 0, μ ^ 2 * (∑ i : V, (K t i - Khat i) ^ 2) ≤ calE t := by
    intro t ht
    let v : V → ℝ := K t - Khat
    let seg : ℝ → V → ℝ := fun τ ↦ (1 - τ) • Khat + τ • K t
    have hseg_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, seg τ ∈ H := fun τ hτ ↦
      (convex_convexHull ℝ S) (hS_sub_H hKhat_mem) (hS_sub_H (hK_mem t ht))
        (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
    have hseg_deriv : ∀ τ : ℝ, HasDerivAt seg v τ := fun τ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • Khat) ((-1 : ℝ) • Khat) τ :=
        (((hasDerivAt_id τ).const_sub 1).smul_const Khat).congr_deriv (by simp)
      exact (hd1.add ((hasDerivAt_id τ).smul_const (K t))).congr_deriv
        (by simp [v, sub_eq_add_neg, add_comm])
    let φ : ℝ → ℝ := fun τ ↦ ∑ i : V, v i * L (seg τ) i
    let φ' : ℝ → ℝ := fun τ ↦ v ⬝ᵥ (Λ (seg τ) *ᵥ v)
    have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
      have hsum : HasDerivAt φ (∑ i : V, v i * (∑ j : V, Λ (seg τ) i j * v j)) τ :=
        HasDerivAt.fun_sum fun i _ ↦ by
          have hLi : HasDerivAt (fun s ↦ L (seg s) i) (∑ j : V, Λ (seg τ) i j * v j) τ :=
            ((hL_deriv (seg τ) i).comp_hasDerivAt τ (hseg_deriv τ)).congr_deriv
              (by simp [smul_eq_mul])
          exact hLi.const_mul (v i)
      exact hsum.congr_deriv (by simp [φ', dotProduct, mulVec])
    have hφ'_cont : Continuous φ' := by
      change Continuous (fun τ : ℝ ↦ ∑ i : V, v i * ∑ j : V, Λ (seg τ) i j * v j); fun_prop
    have hftc : ∫ τ in (0 : ℝ)..1, φ' τ = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hφ_deriv τ)
        (hφ'_cont.intervalIntegrable _ _)
    have hφ_diff : φ 1 - φ 0 = ∑ i : V, v i * (L (K t) i - Lhat i) := by
      simp only [φ, show seg 1 = K t by simp [seg], show seg 0 = Khat by simp [seg],
        hLhat, ← Finset.sum_sub_distrib, mul_sub]
    have hint_ge : μ * (v ⬝ᵥ v) ≤ ∫ τ in (0 : ℝ)..1, φ' τ := by
      rw [← show ∫ _τ in (0 : ℝ)..1, μ * (v ⬝ᵥ v) = μ * (v ⬝ᵥ v) by simp]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hφ'_cont.intervalIntegrable _ _) fun τ hτ ↦ hμ_lb (seg τ) (hseg_mem τ hτ) v
    have hinner_ge : μ * (∑ i : V, v i ^ 2) ≤ ∑ i : V, v i * (L (K t) i - Lhat i) := by
      have hvv : v ⬝ᵥ v = ∑ i : V, v i ^ 2 := by simp [dotProduct, sq]
      rwa [hvv, hftc, hφ_diff] at hint_ge
    have hcs : (∑ i : V, v i * (L (K t) i - Lhat i)) ^ 2 ≤
        (∑ i : V, v i ^ 2) * (∑ i : V, (L (K t) i - Lhat i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i ↦ L (K t) i - Lhat i)
    have hv_sq_nn : 0 ≤ ∑ i : V, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
    have hsq_le : (μ * ∑ i : V, v i ^ 2) ^ 2 ≤ (∑ i : V, v i ^ 2) * calE t :=
      (pow_le_pow_left₀ (mul_nonneg hμ_pos.le hv_sq_nn) hinner_ge 2).trans hcs
    rw [show ∑ i : V, (K t i - Khat i) ^ 2 = ∑ i : V, v i ^ 2 from rfl]
    by_cases hv0 : ∑ i : V, v i ^ 2 = 0
    · rw [hv0, mul_zero]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · have hv_pos : 0 < ∑ i : V, v i ^ 2 := lt_of_le_of_ne hv_sq_nn (Ne.symm hv0)
      nlinarith
  let C : ℝ := (calE 0 + 1) / (μ ^ 2)
  have hcalE0_nn : 0 ≤ calE 0 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨C, div_pos (by linarith) (sq_pos_of_pos hμ_pos), 2 * lam₀, by positivity, fun t ht ↦ ?_⟩
  have h1 : μ ^ 2 * (∑ i : V, (K t i - Khat i) ^ 2) ≤
      (calE 0 + 1) * Real.exp (-(2 * lam₀) * t) :=
    (hquad_lb t ht).trans ((hcalE_le t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  rw [show C * Real.exp (-(2 * lam₀) * t) =
      ((calE 0 + 1) * Real.exp (-(2 * lam₀) * t)) / (μ ^ 2) by dsimp [C]; ring]
  exact (le_div_iff₀ (sq_pos_of_pos hμ_pos)).mpr (by linarith)

end FlowConvergence

end Papers.arxiv_2309_08901
